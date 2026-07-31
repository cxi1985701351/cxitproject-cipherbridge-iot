import os
import json
import base64
import struct
import socket
import threading
import tkinter as tk
from tkinter import ttk, scrolledtext, messagebox, filedialog
from datetime import datetime
import pandas as pd
import secrets  # 密码学安全随机数

# ==================== AES-128 实现 ====================
class AES128:
    SBOX = [
        0x63, 0x7c, 0x77, 0x7b, 0xf2, 0x6b, 0x6f, 0xc5, 0x30, 0x01, 0x67, 0x2b, 0xfe, 0xd7, 0xab, 0x76,
        0xca, 0x82, 0xc9, 0x7d, 0xfa, 0x59, 0x47, 0xf0, 0xad, 0xd4, 0xa2, 0xaf, 0x9c, 0xa4, 0x72, 0xc0,
        0xb7, 0xfd, 0x93, 0x26, 0x36, 0x3f, 0xf7, 0xcc, 0x34, 0xa5, 0xe5, 0xf1, 0x71, 0xd8, 0x31, 0x15,
        0x04, 0xc7, 0x23, 0xc3, 0x18, 0x96, 0x05, 0x9a, 0x07, 0x12, 0x80, 0xe2, 0xeb, 0x27, 0xb2, 0x75,
        0x09, 0x83, 0x2c, 0x1a, 0x1b, 0x6e, 0x5a, 0xa0, 0x52, 0x3b, 0xd6, 0xb3, 0x29, 0xe3, 0x2f, 0x84,
        0x53, 0xd1, 0x00, 0xed, 0x20, 0xfc, 0xb1, 0x5b, 0x6a, 0xcb, 0xbe, 0x39, 0x4a, 0x4c, 0x58, 0xcf,
        0xd0, 0xef, 0xaa, 0xfb, 0x43, 0x4d, 0x33, 0x85, 0x45, 0xf9, 0x02, 0x7f, 0x50, 0x3c, 0x9f, 0xa8,
        0x51, 0xa3, 0x40, 0x8f, 0x92, 0x9d, 0x38, 0xf5, 0xbc, 0xb6, 0xda, 0x21, 0x10, 0xff, 0xf3, 0xd2,
        0xcd, 0x0c, 0x13, 0xec, 0x5f, 0x97, 0x44, 0x17, 0xc4, 0xa7, 0x7e, 0x3d, 0x64, 0x5d, 0x19, 0x73,
        0x60, 0x81, 0x4f, 0xdc, 0x22, 0x2a, 0x90, 0x88, 0x46, 0xee, 0xb8, 0x14, 0xde, 0x5e, 0x0b, 0xdb,
        0xe0, 0x32, 0x3a, 0x0a, 0x49, 0x06, 0x24, 0x5c, 0xc2, 0xd3, 0xac, 0x62, 0x91, 0x95, 0xe4, 0x79,
        0xe7, 0xc8, 0x37, 0x6d, 0x8d, 0xd5, 0x4e, 0xa9, 0x6c, 0x56, 0xf4, 0xea, 0x65, 0x7a, 0xae, 0x08,
        0xba, 0x78, 0x25, 0x2e, 0x1c, 0xa6, 0xb4, 0xc6, 0xe8, 0xdd, 0x74, 0x1f, 0x4b, 0xbd, 0x8b, 0x8a,
        0x70, 0x3e, 0xb5, 0x66, 0x48, 0x03, 0xf6, 0x0e, 0x61, 0x35, 0x57, 0xb9, 0x86, 0xc1, 0x1d, 0x9e,
        0xe1, 0xf8, 0x98, 0x11, 0x69, 0xd9, 0x8e, 0x94, 0x9b, 0x1e, 0x87, 0xe9, 0xce, 0x55, 0x28, 0xdf,
        0x8c, 0xa1, 0x89, 0x0d, 0xbf, 0xe6, 0x42, 0x68, 0x41, 0x99, 0x2d, 0x0f, 0xb0, 0x54, 0xbb, 0x16
    ]

    INV_SBOX = [
        0x52, 0x09, 0x6a, 0xd5, 0x30, 0x36, 0xa5, 0x38, 0xbf, 0x40, 0xa3, 0x9e, 0x81, 0xf3, 0xd7, 0xfb,
        0x7c, 0xe3, 0x39, 0x82, 0x9b, 0x2f, 0xff, 0x87, 0x34, 0x8e, 0x43, 0x44, 0xc4, 0xde, 0xe9, 0xcb,
        0x54, 0x7b, 0x94, 0x32, 0xa6, 0xc2, 0x23, 0x3d, 0xee, 0x4c, 0x95, 0x0b, 0x42, 0xfa, 0xc3, 0x4e,
        0x08, 0x2e, 0xa1, 0x66, 0x28, 0xd9, 0x24, 0xb2, 0x76, 0x5b, 0xa2, 0x49, 0x6d, 0x8b, 0xd1, 0x25,
        0x72, 0xf8, 0xf6, 0x64, 0x86, 0x68, 0x98, 0x16, 0xd4, 0xa4, 0x5c, 0xcc, 0x5d, 0x65, 0xb6, 0x92,
        0x6c, 0x70, 0x48, 0x50, 0xfd, 0xed, 0xb9, 0xda, 0x5e, 0x15, 0x46, 0x57, 0xa7, 0x8d, 0x9d, 0x84,
        0x90, 0xd8, 0xab, 0x00, 0x8c, 0xbc, 0xd3, 0x0a, 0xf7, 0xe4, 0x58, 0x05, 0xb8, 0xb3, 0x45, 0x06,
        0xd0, 0x2c, 0x1e, 0x8f, 0xca, 0x3f, 0x0f, 0x02, 0xc1, 0xaf, 0xbd, 0x03, 0x01, 0x13, 0x8a, 0x6b,
        0x3a, 0x91, 0x11, 0x41, 0x4f, 0x67, 0xdc, 0xea, 0x97, 0xf2, 0xcf, 0xce, 0xf0, 0xb4, 0xe6, 0x73,
        0x96, 0xac, 0x74, 0x22, 0xe7, 0xad, 0x35, 0x85, 0xe2, 0xf9, 0x37, 0xe8, 0x1c, 0x75, 0xdf, 0x6e,
        0x47, 0xf1, 0x1a, 0x71, 0x1d, 0x29, 0xc5, 0x89, 0x6f, 0xb7, 0x62, 0x0e, 0xaa, 0x18, 0xbe, 0x1b,
        0xfc, 0x56, 0x3e, 0x4b, 0xc6, 0xd2, 0x79, 0x20, 0x9a, 0xdb, 0xc0, 0xfe, 0x78, 0xcd, 0x5a, 0xf4,
        0x1f, 0xdd, 0xa8, 0x33, 0x88, 0x07, 0xc7, 0x31, 0xb1, 0x12, 0x10, 0x59, 0x27, 0x80, 0xec, 0x5f,
        0x60, 0x51, 0x7f, 0xa9, 0x19, 0xb5, 0x4a, 0x0d, 0x2d, 0xe5, 0x7a, 0x9f, 0x93, 0xc9, 0x9c, 0xef,
        0xa0, 0xe0, 0x3b, 0x4d, 0xae, 0x2a, 0xf5, 0xb0, 0xc8, 0xeb, 0xbb, 0x3c, 0x83, 0x53, 0x99, 0x61,
        0x17, 0x2b, 0x04, 0x7e, 0xba, 0x77, 0xd6, 0x26, 0xe1, 0x69, 0x14, 0x63, 0x55, 0x21, 0x0c, 0x7d
    ]

    RCON = [0x01, 0x02, 0x04, 0x08, 0x10, 0x20, 0x40, 0x80, 0x1b, 0x36]

    def __init__(self, key: bytes):
        if len(key) != 16:
            raise ValueError("AES-128密钥必须是16字节")
        self.key = key
        self.round_keys = self._key_expansion(key)

    def _sub_bytes(self, state):
        for i in range(4):
            for j in range(4):
                state[i][j] = self.SBOX[state[i][j]]
        return state

    def _inv_sub_bytes(self, state):
        for i in range(4):
            for j in range(4):
                state[i][j] = self.INV_SBOX[state[i][j]]
        return state

    def _shift_rows(self, state):
        state[1] = state[1][1:] + state[1][:1]
        state[2] = state[2][2:] + state[2][:2]
        state[3] = state[3][3:] + state[3][:3]
        return state

    def _inv_shift_rows(self, state):
        state[1] = state[1][-1:] + state[1][:-1]
        state[2] = state[2][-2:] + state[2][:-2]
        state[3] = state[3][-3:] + state[3][:-3]
        return state

    def _mul(self, a, b):
        p = 0
        for _ in range(8):
            if b & 1:
                p ^= a
            hi = a & 0x80
            a <<= 1
            if hi:
                a ^= 0x1b
            b >>= 1
        return p & 0xff

    def _mix_columns(self, state):
        for j in range(4):
            col = [state[i][j] for i in range(4)]
            state[0][j] = self._mul(0x02, col[0]) ^ self._mul(0x03, col[1]) ^ col[2] ^ col[3]
            state[1][j] = col[0] ^ self._mul(0x02, col[1]) ^ self._mul(0x03, col[2]) ^ col[3]
            state[2][j] = col[0] ^ col[1] ^ self._mul(0x02, col[2]) ^ self._mul(0x03, col[3])
            state[3][j] = self._mul(0x03, col[0]) ^ col[1] ^ col[2] ^ self._mul(0x02, col[3])
        return state

    def _inv_mix_columns(self, state):
        for j in range(4):
            col = [state[i][j] for i in range(4)]
            state[0][j] = self._mul(0x0e, col[0]) ^ self._mul(0x0b, col[1]) ^ self._mul(0x0d, col[2]) ^ self._mul(0x09, col[3])
            state[1][j] = self._mul(0x09, col[0]) ^ self._mul(0x0e, col[1]) ^ self._mul(0x0b, col[2]) ^ self._mul(0x0d, col[3])
            state[2][j] = self._mul(0x0d, col[0]) ^ self._mul(0x09, col[1]) ^ self._mul(0x0e, col[2]) ^ self._mul(0x0b, col[3])
            state[3][j] = self._mul(0x0b, col[0]) ^ self._mul(0x0d, col[1]) ^ self._mul(0x09, col[2]) ^ self._mul(0x0e, col[3])
        return state

    def _add_round_key(self, state, round_key):
        for i in range(4):
            for j in range(4):
                state[i][j] ^= round_key[i][j]
        return state

    def _key_expansion(self, key):
        w = []
        for i in range(4):
            w.append([key[4*i], key[4*i+1], key[4*i+2], key[4*i+3]])
        for i in range(4, 44):
            temp = w[i-1][:]
            if i % 4 == 0:
                temp = [temp[1], temp[2], temp[3], temp[0]]
                temp = [self.SBOX[b] for b in temp]
                temp[0] ^= self.RCON[(i//4) - 1]
            new_word = [w[i-4][j] ^ temp[j] for j in range(4)]
            w.append(new_word)
        round_keys = []
        for r in range(11):
            rk = [[0]*4 for _ in range(4)]
            for col in range(4):
                for row in range(4):
                    rk[row][col] = w[r*4 + col][row]
            round_keys.append(rk)
        return round_keys

    def _block_to_state(self, block):
        return [[block[col*4 + row] for col in range(4)] for row in range(4)]

    def _state_to_block(self, state):
        return bytes(state[row][col] for col in range(4) for row in range(4))

    def _encrypt_block(self, block):
        state = self._block_to_state(block)
        state = self._add_round_key(state, self.round_keys[0])
        for round_num in range(1, 10):
            state = self._sub_bytes(state)
            state = self._shift_rows(state)
            state = self._mix_columns(state)
            state = self._add_round_key(state, self.round_keys[round_num])
        state = self._sub_bytes(state)
        state = self._shift_rows(state)
        state = self._add_round_key(state, self.round_keys[10])
        return self._state_to_block(state)

    def _decrypt_block(self, block):
        state = self._block_to_state(block)
        state = self._add_round_key(state, self.round_keys[10])
        for round_num in range(9, 0, -1):
            state = self._inv_shift_rows(state)
            state = self._inv_sub_bytes(state)
            state = self._add_round_key(state, self.round_keys[round_num])
            state = self._inv_mix_columns(state)
        state = self._inv_shift_rows(state)
        state = self._inv_sub_bytes(state)
        state = self._add_round_key(state, self.round_keys[0])
        return self._state_to_block(state)

    def encrypt(self, plaintext: bytes, iv: bytes = None) -> bytes:
        if iv is None:
            iv = os.urandom(16)
        pad_len = 16 - (len(plaintext) % 16)
        if pad_len == 0:
            pad_len = 16
        plaintext = plaintext + bytes([pad_len] * pad_len)
        ciphertext = iv
        prev_block = iv
        for i in range(0, len(plaintext), 16):
            block = plaintext[i:i+16]
            xored = bytes(a ^ b for a, b in zip(block, prev_block))
            encrypted = self._encrypt_block(xored)
            ciphertext += encrypted
            prev_block = encrypted
        return ciphertext

    def decrypt(self, ciphertext: bytes) -> bytes:
        iv = ciphertext[:16]
        ciphertext = ciphertext[16:]
        plaintext = b""
        prev_block = iv
        for i in range(0, len(ciphertext), 16):
            block = ciphertext[i:i+16]
            decrypted = self._decrypt_block(block)
            xored = bytes(a ^ b for a, b in zip(decrypted, prev_block))
            plaintext += xored
            prev_block = block
        pad_len = plaintext[-1]
        if pad_len > 16 or pad_len == 0:
            return plaintext
        return plaintext[:-pad_len]

# ==================== RSA 实现 ====================
class RSA:
    def __init__(self, key_size=1024):  # 修复：512 -> 1024
        self.key_size = key_size
        self.public_key = None
        self.private_key = None
        self._generate_keypair()

    def _gcd(self, a, b):
        while b:
            a, b = b, a % b
        return a

    def _mod_inv(self, a, m):
        def extended_gcd(a, b):
            if a == 0:
                return b, 0, 1
            gcd, x1, y1 = extended_gcd(b % a, a)
            x = y1 - (b // a) * x1
            y = x1
            return gcd, x, y
        _, x, _ = extended_gcd(a % m, m)
        return (x % m + m) % m

    def _is_prime(self, n, k=10):
        if n < 2:
            return False
        if n in (2, 3):
            return True
        if n % 2 == 0:
            return False
        r, d = 0, n - 1
        while d % 2 == 0:
            r += 1
            d //= 2
        for _ in range(k):
            # 修复：使用密码学安全随机数生成底数
            a = secrets.randbelow(n - 3) + 2
            x = pow(a, d, n)
            if x == 1 or x == n - 1:
                continue
            for _ in range(r - 1):
                x = pow(x, 2, n)
                if x == n - 1:
                    break
            else:
                return False
        return True

    def _generate_prime(self, bits):
        while True:
            # 修复：使用 secrets 替代 random
            n = secrets.randbits(bits)
            n |= (1 << bits - 1) | 1
            if self._is_prime(n):
                return n

    def _generate_keypair(self):
        # 修复：删除固定的 random.seed(42)
        p = self._generate_prime(self.key_size // 2)
        q = self._generate_prime(self.key_size // 2)
        n = p * q
        phi = (p - 1) * (q - 1)
        e = 65537
        while self._gcd(e, phi) != 1:
            e += 2
        d = self._mod_inv(e, phi)
        self.public_key = (e, n)
        self.private_key = (d, n)

    def encrypt(self, message: bytes, public_key=None) -> bytes:
        if public_key is None:
            public_key = self.public_key
        e, n = public_key
        m = int.from_bytes(message, 'big')
        if m >= n:
            raise ValueError("消息太长")
        c = pow(m, e, n)
        cipher_bytes = c.to_bytes((n.bit_length() + 7) // 8, 'big')
        return cipher_bytes

    def decrypt(self, ciphertext: bytes) -> bytes:
        d, n = self.private_key
        c = int.from_bytes(ciphertext, 'big')
        m = pow(c, d, n)
        # 修复：使用模数字节长度补齐，避免丢失前导零
        length = (n.bit_length() + 7) // 8
        msg_bytes = m.to_bytes(length, 'big')
        return msg_bytes.lstrip(b'\x00') or b'\x00'

    def get_public_key_pem(self) -> str:
        e, n = self.public_key
        key_data = f"{e},{n}"
        return base64.b64encode(key_data.encode()).decode()

    def load_public_key_pem(self, pem_str: str):
        key_data = base64.b64decode(pem_str).decode()
        e, n = map(int, key_data.split(','))
        return (e, n)

    def get_private_key_pem(self) -> str:
        d, n = self.private_key
        key_data = f"{d},{n}"
        return base64.b64encode(key_data.encode()).decode()

    def load_private_key_pem(self, pem_str: str):
        key_data = base64.b64decode(pem_str).decode()
        d, n = map(int, key_data.split(','))
        return (d, n)

# ==================== SHA-256 / HMAC 实现 ====================
class SHA256:
    K = [
        0x428a2f98, 0x71374491, 0xb5c0fbcf, 0xe9b5dba5, 0x3956c25b, 0x59f111f1, 0x923f82a4, 0xab1c5ed5,
        0xd807aa98, 0x12835b01, 0x243185be, 0x550c7dc3, 0x72be5d74, 0x80deb1fe, 0x9bdc06a7, 0xc19bf174,
        0xe49b69c1, 0xefbe4786, 0x0fc19dc6, 0x240ca1cc, 0x2de92c6f, 0x4a7484aa, 0x5cb0a9dc, 0x76f988da,
        0x983e5152, 0xa831c66d, 0xb00327c8, 0xbf597fc7, 0xc6e00bf3, 0xd5a79147, 0x06ca6351, 0x14292967,
        0x27b70a85, 0x2e1b2138, 0x4d2c6dfc, 0x53380d13, 0x650a7354, 0x766a0abb, 0x81c2c92e, 0x92722c85,
        0xa2bfe8a1, 0xa81a664b, 0xc24b8b70, 0xc76c51a3, 0xd192e819, 0xd6990624, 0xf40e3585, 0x106aa070,
        0x19a4c116, 0x1e376c08, 0x2748774c, 0x34b0bcb5, 0x391c0cb3, 0x4ed8aa4a, 0x5b9cca4f, 0x682e6ff3,
        0x748f82ee, 0x78a5636f, 0x84c87814, 0x8cc70208, 0x90befffa, 0xa4506ceb, 0xbef9a3f7, 0xc67178f2
    ]

    # 修复：提取初始哈希值为类常量，避免实例状态污染
    _INITIAL_H = [
        0x6a09e667, 0xbb67ae85, 0x3c6ef372, 0xa54ff53a,
        0x510e527f, 0x9b05688c, 0x1f83d9ab, 0x5be0cd19
    ]

    def __init__(self):
        self.H = list(self._INITIAL_H)

    def _rotr(self, x, n):
        return ((x >> n) | (x << (32 - n))) & 0xffffffff

    def _ch(self, x, y, z):
        return (x & y) ^ (~x & z)

    def _maj(self, x, y, z):
        return (x & y) ^ (x & z) ^ (y & z)

    def _sigma0(self, x):
        return self._rotr(x, 2) ^ self._rotr(x, 13) ^ self._rotr(x, 22)

    def _sigma1(self, x):
        return self._rotr(x, 6) ^ self._rotr(x, 11) ^ self._rotr(x, 25)

    def _gamma0(self, x):
        return self._rotr(x, 7) ^ self._rotr(x, 18) ^ (x >> 3)

    def _gamma1(self, x):
        return self._rotr(x, 17) ^ self._rotr(x, 19) ^ (x >> 10)

    def hash(self, message: bytes) -> bytes:
        # 修复：每次调用使用独立的局部状态，避免多次调用互相污染
        H = list(self._INITIAL_H)

        original_len = len(message) * 8
        message += b'\x80'
        while (len(message) * 8 + 64) % 512 != 0:
            message += b'\x00'
        message += original_len.to_bytes(8, 'big')
        for chunk_start in range(0, len(message), 64):
            chunk = message[chunk_start:chunk_start+64]
            W = [0] * 64
            for i in range(16):
                W[i] = int.from_bytes(chunk[i*4:(i+1)*4], 'big')
            for i in range(16, 64):
                W[i] = (self._gamma1(W[i-2]) + W[i-7] + self._gamma0(W[i-15]) + W[i-16]) & 0xffffffff
            a, b, c, d, e, f, g, h = H
            for i in range(64):
                T1 = (h + self._sigma1(e) + self._ch(e, f, g) + self.K[i] + W[i]) & 0xffffffff
                T2 = (self._sigma0(a) + self._maj(a, b, c)) & 0xffffffff
                h = g; g = f; f = e; e = (d + T1) & 0xffffffff
                d = c; c = b; b = a; a = (T1 + T2) & 0xffffffff
            H[0] = (H[0] + a) & 0xffffffff
            H[1] = (H[1] + b) & 0xffffffff
            H[2] = (H[2] + c) & 0xffffffff
            H[3] = (H[3] + d) & 0xffffffff
            H[4] = (H[4] + e) & 0xffffffff
            H[5] = (H[5] + f) & 0xffffffff
            H[6] = (H[6] + g) & 0xffffffff
            H[7] = (H[7] + h) & 0xffffffff
        return b''.join(h.to_bytes(4, 'big') for h in H)

class HMAC:
    def __init__(self, key: bytes = None):
        if key is None:
            key = os.urandom(32)
        self.key = key

    def compute(self, message: bytes) -> bytes:
        if len(self.key) > 64:
            sha = SHA256()
            self.key = sha.hash(self.key)
        key_padded = self.key.ljust(64, b'\x00')
        o_key_pad = bytes(b ^ 0x5c for b in key_padded)
        i_key_pad = bytes(b ^ 0x36 for b in key_padded)
        sha = SHA256()
        inner_hash = sha.hash(i_key_pad + message)
        sha = SHA256()
        return sha.hash(o_key_pad + inner_hash)

    def verify(self, message: bytes, hmac_value: bytes) -> bool:
        return self.compute(message) == hmac_value

# ==================== 发送端GUI ====================
class SenderGUI:
    def __init__(self, root):
        self.root = root
        self.root.title("IoT安全实验 - 数据发送端 (修复版)")
        self.root.geometry("900x700")
        self.root.configure(bg='#f0f0f0')

        # 初始化密码学组件
        self.rsa = RSA(key_size=1024)
        self.receiver_public_key = None  # 新增：接收端公钥
        self.aes_key = None
        self.hmac_key = None
        self.csv_data = None
        self.encrypted_data = None
        self.hmac_value = None

        self._create_ui()
        self._log("系统初始化完成")
        self._log(f"RSA密钥对已生成 (key_size=1024)")
        self._log(f"发送端公钥PEM: {self.rsa.get_public_key_pem()[:50]}...")

    def _create_ui(self):
        # 标题
        title = tk.Label(self.root, text="IoT传感器数据安全发送端", 
                        font=("Arial", 16, "bold"), bg='#f0f0f0', fg='#2c3e50')
        title.pack(pady=10)

        # 主框架
        main_frame = ttk.Frame(self.root)
        main_frame.pack(fill=tk.BOTH, expand=True, padx=10, pady=5)

        # 左侧面板 - 操作区
        left_frame = ttk.LabelFrame(main_frame, text="操作面板", width=400)
        left_frame.pack(side=tk.LEFT, fill=tk.BOTH, expand=True, padx=5, pady=5)

        # 1. 加载CSV
        ttk.Label(left_frame, text="1. 加载传感器数据", font=("Arial", 10, "bold")).pack(anchor=tk.W, padx=5, pady=5)
        btn_load = ttk.Button(left_frame, text="选择CSV文件", command=self._load_csv)
        btn_load.pack(fill=tk.X, padx=5, pady=2)
        self.lbl_file = ttk.Label(left_frame, text="未选择文件")
        self.lbl_file.pack(anchor=tk.W, padx=5)

        # 2. 生成密钥
        ttk.Separator(left_frame, orient=tk.HORIZONTAL).pack(fill=tk.X, padx=5, pady=5)
        ttk.Label(left_frame, text="2. 生成加密密钥", font=("Arial", 10, "bold")).pack(anchor=tk.W, padx=5, pady=5)
        btn_key = ttk.Button(left_frame, text="生成AES密钥", command=self._generate_key)
        btn_key.pack(fill=tk.X, padx=5, pady=2)
        self.lbl_key = ttk.Label(left_frame, text="未生成密钥")
        self.lbl_key.pack(anchor=tk.W, padx=5)

        # 3. 加密数据
        ttk.Separator(left_frame, orient=tk.HORIZONTAL).pack(fill=tk.X, padx=5, pady=5)
        ttk.Label(left_frame, text="3. 加密数据", font=("Arial", 10, "bold")).pack(anchor=tk.W, padx=5, pady=5)
        btn_encrypt = ttk.Button(left_frame, text="执行加密", command=self._encrypt_data)
        btn_encrypt.pack(fill=tk.X, padx=5, pady=2)

        # 4. 计算HMAC
        ttk.Separator(left_frame, orient=tk.HORIZONTAL).pack(fill=tk.X, padx=5, pady=5)
        ttk.Label(left_frame, text="4. 消息认证", font=("Arial", 10, "bold")).pack(anchor=tk.W, padx=5, pady=5)
        btn_hmac = ttk.Button(left_frame, text="计算HMAC", command=self._compute_hmac)
        btn_hmac.pack(fill=tk.X, padx=5, pady=2)

        # 5. 发送数据
        ttk.Separator(left_frame, orient=tk.HORIZONTAL).pack(fill=tk.X, padx=5, pady=5)
        ttk.Label(left_frame, text="5. 网络传输", font=("Arial", 10, "bold")).pack(anchor=tk.W, padx=5, pady=5)

        send_frame = ttk.Frame(left_frame)
        send_frame.pack(fill=tk.X, padx=5, pady=2)
        ttk.Label(send_frame, text="接收端IP:").pack(side=tk.LEFT)
        self.entry_ip = ttk.Entry(send_frame, width=15)
        self.entry_ip.insert(0, "127.0.0.1")
        self.entry_ip.pack(side=tk.LEFT, padx=5)
        ttk.Label(send_frame, text="端口:").pack(side=tk.LEFT)
        self.entry_port = ttk.Entry(send_frame, width=6)
        self.entry_port.insert(0, "8888")
        self.entry_port.pack(side=tk.LEFT, padx=5)

        btn_send = ttk.Button(left_frame, text="发送加密数据", command=self._send_data)
        btn_send.pack(fill=tk.X, padx=5, pady=2)

        # 6. 密钥分发（修正逻辑）
        ttk.Separator(left_frame, orient=tk.HORIZONTAL).pack(fill=tk.X, padx=5, pady=5)
        ttk.Label(left_frame, text="6. 密钥分发", font=("Arial", 10, "bold")).pack(anchor=tk.W, padx=5, pady=5)

        # 新增：导入接收端公钥（用于加密会话密钥）
        btn_import = ttk.Button(left_frame, text="导入接收端公钥", command=self._import_receiver_public_key)
        btn_import.pack(fill=tk.X, padx=5, pady=2)
        self.lbl_receiver_key = ttk.Label(left_frame, text="未导入接收端公钥")
        self.lbl_receiver_key.pack(anchor=tk.W, padx=5)

        # 保留：导出发送端公钥（供接收端验证身份或备用）
        btn_export = ttk.Button(left_frame, text="导出发送端公钥", command=self._export_public_key)
        btn_export.pack(fill=tk.X, padx=5, pady=2)

        # 右侧面板 - 显示区
        right_frame = ttk.LabelFrame(main_frame, text="数据显示", width=450)
        right_frame.pack(side=tk.RIGHT, fill=tk.BOTH, expand=True, padx=5, pady=5)

        # 原始数据
        ttk.Label(right_frame, text="原始传感器数据:", font=("Arial", 9, "bold")).pack(anchor=tk.W, padx=5, pady=2)
        self.txt_original = scrolledtext.ScrolledText(right_frame, height=8, wrap=tk.WORD)
        self.txt_original.pack(fill=tk.BOTH, expand=True, padx=5, pady=2)

        # 加密后数据
        ttk.Label(right_frame, text="加密后数据:", font=("Arial", 9, "bold")).pack(anchor=tk.W, padx=5, pady=2)
        self.txt_encrypted = scrolledtext.ScrolledText(right_frame, height=8, wrap=tk.WORD)
        self.txt_encrypted.pack(fill=tk.BOTH, expand=True, padx=5, pady=2)

        # HMAC值
        ttk.Label(right_frame, text="HMAC认证码:", font=("Arial", 9, "bold")).pack(anchor=tk.W, padx=5, pady=2)
        self.txt_hmac = scrolledtext.ScrolledText(right_frame, height=3, wrap=tk.WORD)
        self.txt_hmac.pack(fill=tk.X, padx=5, pady=2)

        # 日志区
        bottom_frame = ttk.LabelFrame(self.root, text="系统日志")
        bottom_frame.pack(fill=tk.BOTH, expand=False, padx=10, pady=5)
        self.txt_log = scrolledtext.ScrolledText(bottom_frame, height=6, wrap=tk.WORD)
        self.txt_log.pack(fill=tk.BOTH, expand=True, padx=5, pady=5)

    def _log(self, msg):
        timestamp = datetime.now().strftime("%H:%M:%S")
        self.txt_log.insert(tk.END, f"[{timestamp}] {msg}\n")
        self.txt_log.see(tk.END)

    def _load_csv(self):
        filepath = filedialog.askopenfilename(filetypes=[("CSV files", "*.csv")])
        if not filepath:
            return
        try:
            try:
                df = pd.read_csv(filepath, encoding='utf-8')
            except:
                df = pd.read_csv(filepath, encoding='gbk')

            self.csv_data = df.to_csv(index=False).encode('utf-8')
            self.lbl_file.config(text=f"已加载: {os.path.basename(filepath)} ({len(df)}条记录)")
            self.txt_original.delete(1.0, tk.END)
            self.txt_original.insert(tk.END, df.to_csv(index=False))
            self._log(f"成功加载CSV文件: {filepath}")
            self._log(f"数据记录数: {len(df)}")
            self._log(f"数据大小: {len(self.csv_data)} bytes")
        except Exception as e:
            messagebox.showerror("错误", f"加载CSV失败: {str(e)}")
            self._log(f"加载CSV失败: {str(e)}")

    def _generate_key(self):
        self.aes_key = os.urandom(16)
        self.hmac_key = os.urandom(32)
        self.lbl_key.config(text=f"AES密钥: {self.aes_key.hex()[:20]}...")
        self._log(f"生成AES密钥: {self.aes_key.hex()}")
        self._log(f"生成HMAC密钥: {self.hmac_key.hex()}")

    def _encrypt_data(self):
        if self.csv_data is None:
            messagebox.showwarning("警告", "请先加载CSV文件")
            return
        if self.aes_key is None:
            messagebox.showwarning("警告", "请先生成AES密钥")
            return

        try:
            aes = AES128(self.aes_key)
            self.encrypted_data = aes.encrypt(self.csv_data)
            self.txt_encrypted.delete(1.0, tk.END)
            self.txt_encrypted.insert(tk.END, self.encrypted_data.hex())
            self._log(f"AES加密完成")
            self._log(f"原始数据: {len(self.csv_data)} bytes")
            self._log(f"加密数据: {len(self.encrypted_data)} bytes")
        except Exception as e:
            messagebox.showerror("错误", f"加密失败: {str(e)}")
            self._log(f"加密失败: {str(e)}")

    def _compute_hmac(self):
        if self.encrypted_data is None:
            messagebox.showwarning("警告", "请先加密数据")
            return
        if self.hmac_key is None:
            messagebox.showwarning("警告", "请先生成密钥")
            return

        try:
            hmac_obj = HMAC(self.hmac_key)
            self.hmac_value = hmac_obj.compute(self.encrypted_data)
            self.txt_hmac.delete(1.0, tk.END)
            self.txt_hmac.insert(tk.END, self.hmac_value.hex())
            self._log(f"HMAC计算完成: {self.hmac_value.hex()}")
        except Exception as e:
            messagebox.showerror("错误", f"HMAC计算失败: {str(e)}")
            self._log(f"HMAC计算失败: {str(e)}")

    def _import_receiver_public_key(self):
        """新增：导入接收端公钥，用于加密会话密钥"""
        filepath = filedialog.askopenfilename(filetypes=[("PEM files", "*.pem"), ("All files", "*.*")])
        if filepath:
            with open(filepath, 'r') as f:
                pem = f.read()
            self.receiver_public_key = self.rsa.load_public_key_pem(pem)
            self.lbl_receiver_key.config(text=f"已导入: {filepath[-30:]}")
            self._log(f"导入接收端公钥: {filepath}")
            self._log("现在可以使用该公钥加密AES/HMAC密钥并发送")

    def _send_data(self):
        if self.encrypted_data is None or self.hmac_value is None:
            messagebox.showwarning("警告", "请先完成加密和HMAC计算")
            return
        if self.receiver_public_key is None:
            messagebox.showwarning("警告", "请先导入接收端公钥\n(接收端需先导出公钥)")
            return

        try:
            # 修正：用接收端RSA公钥加密AES密钥和HMAC密钥（数字信封）
            encrypted_aes_key = self.rsa.encrypt(self.aes_key, public_key=self.receiver_public_key)
            encrypted_hmac_key = self.rsa.encrypt(self.hmac_key, public_key=self.receiver_public_key)

            # 构建数据包
            packet = {
                'encrypted_aes_key': base64.b64encode(encrypted_aes_key).decode(),
                'encrypted_hmac_key': base64.b64encode(encrypted_hmac_key).decode(),
                'encrypted_data': base64.b64encode(self.encrypted_data).decode(),
                'hmac_value': base64.b64encode(self.hmac_value).decode(),
                'sender_public_key_pem': self.rsa.get_public_key_pem()  # 用于身份标识
            }

            json_data = json.dumps(packet).encode('utf-8')

            # 发送数据
            host = self.entry_ip.get()
            port = int(self.entry_port.get())

            with socket.socket(socket.AF_INET, socket.SOCK_STREAM) as s:
                s.settimeout(10)
                s.connect((host, port))
                s.sendall(struct.pack('>I', len(json_data)))
                s.sendall(json_data)

            self._log(f"数据发送成功")
            self._log(f"目标: {host}:{port}")
            self._log(f"数据包大小: {len(json_data)} bytes")
            self._log(f"AES/HMAC密钥已用接收端RSA公钥加密（数字信封）")
            messagebox.showinfo("成功", "数据发送成功！")

        except Exception as e:
            messagebox.showerror("错误", f"发送失败: {str(e)}")
            self._log(f"发送失败: {str(e)}")

    def _export_public_key(self):
        pem = self.rsa.get_public_key_pem()
        filepath = filedialog.asksaveasfilename(defaultextension=".pem", 
                                               filetypes=[("PEM files", "*.pem"), ("All files", "*.*")])
        if filepath:
            with open(filepath, 'w') as f:
                f.write(pem)
            self._log(f"发送端公钥已导出: {filepath}")
            messagebox.showinfo("成功", f"公钥已导出到:\n{filepath}")

if __name__ == "__main__":
    root = tk.Tk()
    app = SenderGUI(root)
    root.mainloop()
