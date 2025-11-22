# ===============================================================
# MHill cipher dengan menu input key, cippher text, dan plaintext
# ===============================================================

from hashlib import sha256
import hmac
import os
from typing import List, Tuple

# ---------------- HKDF-expand (simple) ----------------
def hkdf_expand(prk: bytes, info: bytes, length: int) -> bytes:
    out = b''
    prev = b''
    i = 1
    while len(out) < length:
        prev = hmac.new(prk, prev + info + bytes([i]), sha256).digest()
        out += prev
        i += 1
    return out[:length]

# ---------------- S-box generator (deterministic) ----------------
def make_sbox(seed: bytes) -> Tuple[List[int], List[int]]:
    arr = list(range(256))
    ctr = 0
    stream = b''
    while len(stream) < 1024:
        stream += hmac.new(seed, bytes([ctr]), sha256).digest()
        ctr += 1
    j = 0
    for i in range(255, 0, -1):
        r = stream[j]
        j += 1
        k = r % (i + 1)
        arr[i], arr[k] = arr[k], arr[i]
    sbox = arr[:]
    inv = [0]*256
    for i,v in enumerate(sbox):
        inv[v] = i
    return sbox, inv

# ---------------- Matrix utilities mod 256 ----------------
def matrix_mod_mul(K, vec, modulus: int = 256):
    n = len(K)
    out = [0]*n
    for i in range(n):
        s = 0
        row = K[i]
        for j in range(n):
            s += row[j] * vec[j]
        out[i] = s % modulus
    return out

def matrix_minor(M, i, j):
    return [[M[r][c] for c in range(len(M)) if c != j] for r in range(len(M)) if r != i]

def matrix_determinant(M, modulus: int = 256):
    n = len(M)
    if n == 1:
        return M[0][0] % modulus
    if n == 2:
        return (M[0][0]*M[1][1] - M[0][1]*M[1][0]) % modulus
    det = 0
    for c in range(n):
        sign = -1 if (c % 2 == 1) else 1
        sub = matrix_minor(M, 0, c)
        det += sign * M[0][c] * matrix_determinant(sub, modulus)
        det %= modulus
    return det % modulus

def egcd(a:int, b:int):
    if b == 0:
        return (a, 1, 0)
    g, x1, y1 = egcd(b, a % b)
    return (g, y1, x1 - (a // b) * y1)

def modinv(a: int, modulus: int = 256):
    a = a % modulus
    g, x, y = egcd(a, modulus)
    if g != 1:
        return None
    return x % modulus

def matrix_adjugate(M):
    n = len(M)
    cof = [[0]*n for _ in range(n)]
    for i in range(n):
        for j in range(n):
            minor = matrix_minor(M, i, j)
            sign = -1 if ((i+j) % 2 == 1) else 1
            cof[i][j] = (sign * matrix_determinant(minor)) % 256
    adj = [[cof[j][i] % 256 for j in range(n)] for i in range(n)]
    return adj

def matrix_inverse_mod256(M):
    det = matrix_determinant(M, 256)
    if det % 2 == 0:
        raise ValueError(f"Determinant {det} not invertible mod 256.")
    inv_det = modinv(det, 256)
    adj = matrix_adjugate(M)
    n = len(M)
    invM = [[(inv_det * adj[i][j]) % 256 for j in range(n)] for i in range(n)]
    return invM

# ---------------- MHill class ----------------
class MHill:
    def __init__(self, master_key: bytes, n: int = 4, R: int = 10):
        if n < 2 or n > 8:
            raise ValueError("n must be 2..8")
        self.master_key = master_key
        self.n = n
        self.R = R

        needed = 32 + R * (n*n) + R * n
        prk = hmac.new(b"mhill-salt", master_key, sha256).digest()
        seed = hkdf_expand(prk, b"MHill key material", needed)
        sbox_seed = seed[:32]
        self.sbox, self.inv_sbox = make_sbox(sbox_seed)

        offset = 32
        self.K_list = []
        self.rk_list = []

        for i in range(R):
            counter = 0
            while True:
                stream = b''
                block_ctr = 0
                while len(stream) < n*n:
                    stream += hmac.new(prk, bytes([i, counter, block_ctr]), sha256).digest()
                    block_ctr += 1
                mat_bytes = list(stream[:n*n])
                Kcand = [mat_bytes[r*n:(r+1)*n] for r in range(n)]
                if matrix_determinant(Kcand) % 2 == 1:
                    K = Kcand
                    break
                counter += 1
            self.K_list.append(K)

            rk = list(seed[offset:offset+n])
            offset += n
            self.rk_list.append(rk)

        self.Kinv_list = [matrix_inverse_mod256(K) for K in self.K_list]

    # block
    def encrypt_block(self, block: bytes) -> bytes:
        v = list(block)
        for i in range(self.R):
            v = [self.sbox[b] for b in v]
            v = matrix_mod_mul(self.K_list[i], v, 256)
            v = [v[j] ^ self.rk_list[i][j] for j in range(self.n)]
        v = [self.sbox[b] for b in v]
        return bytes(v)

    def decrypt_block(self, block: bytes) -> bytes:
        v = [self.inv_sbox[b] for b in block]
        for i in range(self.R-1, -1, -1):
            v = [v[j] ^ self.rk_list[i][j] for j in range(self.n)]
            v = matrix_mod_mul(self.Kinv_list[i], v, 256)
            v = [self.inv_sbox[b] for b in v]
        return bytes(v)

    # PKCS#7
    @staticmethod
    def pkcs7_pad(data: bytes, block_size: int):
        pad_len = block_size - (len(data) % block_size)
        return data + bytes([pad_len])*pad_len

    @staticmethod
    def pkcs7_unpad(data: bytes):
        pad_len = data[-1]
        return data[:-pad_len]

    # CBC
    def encrypt_cbc(self, plaintext: bytes, iv: bytes = None) -> bytes:
        if iv is None:
            iv = os.urandom(self.n)
        pt = self.pkcs7_pad(plaintext, self.n)
        ciphertext = iv
        prev = list(iv)
        for i in range(0, len(pt), self.n):
            block = list(pt[i:i+self.n])
            xor_block = [block[j] ^ prev[j] for j in range(self.n)]
            enc = self.encrypt_block(bytes(xor_block))
            ciphertext += enc
            prev = list(enc)
        mac = hmac.new(self.master_key, ciphertext, sha256).digest()
        return ciphertext + mac

    def decrypt_cbc(self, data: bytes):
        mac = data[-32:]
        ciphertext = data[:-32]

        if not hmac.compare_digest(hmac.new(self.master_key, ciphertext, sha256).digest(), mac):
            raise ValueError("HMAC Invalid")

        iv = ciphertext[:self.n]
        ct = ciphertext[self.n:]
        prev = list(iv)
        plaintext = b''
        for i in range(0, len(ct), self.n):
            block = ct[i:i+self.n]
            dec = self.decrypt_block(block)
            pt_block = bytes([dec[j] ^ prev[j] for j in range(self.n)])
            plaintext += pt_block
            prev = list(block)
        return self.pkcs7_unpad(plaintext)

# ==========================
#        MENU + INPUT
# ==========================
if __name__ == "__main__":
    print("=== MHill Modern Cipher ===")
    print("1. Encrypt")
    print("2. Decrypt")
    choice = input("Pilih menu (1/2): ")

    master_key = input("Masukkan master key: ").encode()

    cipher = MHill(master_key, n=4, R=10)

    if choice == "1":
        plaintext = input("Masukkan plaintext: ").encode()
        ct = cipher.encrypt_cbc(plaintext)
        print("\nCiphertext (hex):")
        print(ct.hex())

    elif choice == "2":
        hex_ct = input("Masukkan ciphertext (hex): ")
        try:
            ct_bytes = bytes.fromhex(hex_ct)
            pt = cipher.decrypt_cbc(ct_bytes)
            print("\nPlaintext hasil dekripsi:")
            print(pt.decode(errors="ignore"))
        except Exception as e:
            print("\n[ERROR]", e)

    else:
        print("Menu tidak valid")
