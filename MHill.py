# ------------------------------------------------------
# ---------------- Tanpa Inputan ----------------
# ------------------------------------------------------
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
def matrix_mod_mul(K: List[List[int]], vec: List[int], modulus: int = 256) -> List[int]:
    n = len(K)
    out = [0]*n
    for i in range(n):
        s = 0
        row = K[i]
        for j in range(n):
            s += row[j] * vec[j]
        out[i] = s % modulus
    return out

def matrix_minor(M: List[List[int]], i: int, j: int) -> List[List[int]]:
    return [[M[r][c] for c in range(len(M)) if c != j] for r in range(len(M)) if r != i]

def matrix_determinant(M: List[List[int]], modulus: int = 256) -> int:
    # Recursive minor expansion (adequate for n <= 8)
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

def modinv(a: int, modulus: int = 256) -> int:
    a = a % modulus
    g, x, y = egcd(a, modulus)
    if g != 1:
        return None
    return x % modulus

def matrix_adjugate(M: List[List[int]]) -> List[List[int]]:
    n = len(M)
    cof = [[0]*n for _ in range(n)]
    for i in range(n):
        for j in range(n):
            minor = matrix_minor(M, i, j)
            sign = -1 if ((i+j) % 2 == 1) else 1
            cof[i][j] = (sign * matrix_determinant(minor)) % 256
    # transpose cof to get adjugate
    adj = [[cof[j][i] % 256 for j in range(n)] for i in range(n)]
    return adj

def matrix_inverse_mod256(M: List[List[int]]) -> List[List[int]]:
    det = matrix_determinant(M, 256)
    if det % 2 == 0 or det % 256 == 0:
        raise ValueError(f"Determinant {det} not invertible mod 256 (must be odd).")
    inv_det = modinv(det, 256)
    if inv_det is None:
        raise ValueError("Determinant has no inverse modulo 256.")
    adj = matrix_adjugate(M)
    n = len(M)
    invM = [[(inv_det * adj[i][j]) % 256 for j in range(n)] for i in range(n)]
    return invM

# ---------------- MHill class (key schedule, encrypt/decrypt) ----------------
class MHill:
    def __init__(self, master_key: bytes, n: int = 4, R: int = 10):
        if n < 2 or n > 8:
            raise ValueError("n should be between 2 and 8 for practicality.")
        self.master_key = master_key
        self.n = n
        self.R = R

        # Estimate needed bytes (S-box seed + matrices + round keys)
        needed = 32 + R * (n*n) + R * n
        prk = hmac.new(b"mhill-salt", master_key, sha256).digest()
        seed = hkdf_expand(prk, b"MHill key material", needed)
        sbox_seed = seed[:32]
        self.sbox, self.inv_sbox = make_sbox(sbox_seed)

        offset = 32
        self.K_list = []
        self.rk_list = []

        # For each round, deterministically generate matrix bytes until invertible (det odd)
        for i in range(R):
            # use a PRF stream per-round to generate candidate matrices
            counter = 0
            K = None
            while True:
                # build n*n bytes using HMAC-PRF with (round, counter)
                stream = b''
                block_ctr = 0
                while len(stream) < n*n:
                    stream += hmac.new(prk, bytes([i % 256, counter % 256, block_ctr % 256]), sha256).digest()
                    block_ctr += 1
                mat_bytes = list(stream[:n*n])
                Kcand = [mat_bytes[r*n:(r+1)*n] for r in range(n)]
                det = matrix_determinant(Kcand, 256)
                if det % 2 == 1:
                    K = Kcand
                    break
                counter += 1
                # counter will eventually change PRF output => eventually odd det is extremely likely
            self.K_list.append(K)
            # get round key bytes from the overall seed (fallback if seed shorter)
            rk = list(seed[offset:offset + n])
            offset += n
            self.rk_list.append(rk)

        # compute inverses
        self.Kinv_list = [matrix_inverse_mod256(K) for K in self.K_list]

    # block-level encrypt/decrypt
    def encrypt_block(self, block: bytes) -> bytes:
        if len(block) != self.n:
            raise ValueError("Block length must equal n")
        v = list(block)
        for i in range(self.R):
            v = [self.sbox[b] for b in v]
            v = matrix_mod_mul(self.K_list[i], v, 256)
            v = [v[j] ^ self.rk_list[i][j] for j in range(self.n)]
        v = [self.sbox[b] for b in v]
        return bytes(v)

    def decrypt_block(self, block: bytes) -> bytes:
        if len(block) != self.n:
            raise ValueError("Block length must equal n")
        v = list(block)
        v = [self.inv_sbox[b] for b in v]
        for i in range(self.R-1, -1, -1):
            v = [v[j] ^ self.rk_list[i][j] for j in range(self.n)]
            v = matrix_mod_mul(self.Kinv_list[i], v, 256)
            v = [self.inv_sbox[b] for b in v]
        return bytes(v)

    # PKCS#7 padding
    @staticmethod
    def pkcs7_pad(data: bytes, block_size: int) -> bytes:
        pad_len = block_size - (len(data) % block_size)
        return data + bytes([pad_len]) * pad_len

    @staticmethod
    def pkcs7_unpad(data: bytes) -> bytes:
        if not data:
            raise ValueError("Invalid padding")
        pad_len = data[-1]
        if pad_len < 1 or pad_len > len(data):
            raise ValueError("Invalid padding length")
        if data[-pad_len:] != bytes([pad_len]) * pad_len:
            raise ValueError("Invalid padding bytes")
        return data[:-pad_len]

    # CBC mode with HMAC-SHA256 authentication
    def encrypt_cbc(self, plaintext: bytes, iv: bytes = None) -> bytes:
        if iv is None:
            iv = os.urandom(self.n)
        if len(iv) != self.n:
            raise ValueError("IV length must equal block size n")
        pt = self.pkcs7_pad(plaintext, self.n)
        ciphertext = iv
        prev = list(iv)
        for i in range(0, len(pt), self.n):
            block = list(pt[i:i+self.n])
            xor_block = [block[j] ^ prev[j] for j in range(self.n)]
            enc = self.encrypt_block(bytes(xor_block))
            ciphertext += enc
            prev = list(enc)
        # HMAC for integrity (use master_key as HMAC key for simplicity)
        mac = hmac.new(self.master_key, ciphertext, sha256).digest()
        return ciphertext + mac

    def decrypt_cbc(self, data: bytes) -> bytes:
        if len(data) < self.n + 32:
            raise ValueError("Ciphertext too short")
        mac = data[-32:]
        ciphertext = data[:-32]
        # verify HMAC
        if not hmac.compare_digest(hmac.new(self.master_key, ciphertext, sha256).digest(), mac):
            raise ValueError("HMAC verification failed")
        iv = ciphertext[:self.n]
        ct = ciphertext[self.n:]
        if len(ct) % self.n != 0:
            raise ValueError("Ciphertext not block-aligned")
        prev = list(iv)
        plaintext = b''
        for i in range(0, len(ct), self.n):
            block = ct[i:i+self.n]
            dec = self.decrypt_block(block)
            plain_block = bytes([dec[j] ^ prev[j] for j in range(self.n)])
            plaintext += plain_block
            prev = list(block)
        return self.pkcs7_unpad(plaintext)

# ---------------- Example usage ----------------
if __name__ == "__main__":
    master_key = b"my secret passphrase for mhill example 2025"
    cipher = MHill(master_key, n=4, R=10)   # recommended: n=4, R=10 for assignment
    msg = b"TEST MESSAGE - contoh Hill Modern"
    print("Plaintext:", msg)
    ct = cipher.encrypt_cbc(msg)
    print("Ciphertext (hex):", ct.hex())
    pt = cipher.decrypt_cbc(ct)
    print("Decrypted:", pt)
    assert pt == msg
    print("S-box sample (0..15):", cipher.sbox[:16])
    print("K0 (round 0 matrix):", cipher.K_list[0])
    print("rk0 (round key 0):", cipher.rk_list[0])
