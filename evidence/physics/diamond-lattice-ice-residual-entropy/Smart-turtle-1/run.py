# SPDX-License-Identifier: Apache-2.0
"""Cubic ice upper bound by comparing two powers of a helical transfer.

Adapted from TheBeems, PR #270725 at 75caac428c85cd1df0f0c1b6605ee341db31240b,
and jaykobdetar, PR #268281 at 8e8c1b7ea630325322eae292280931e5ad7f9f8c.
Adapted by Smart-turtle from rongou #295892, 6a11f0ba24e57b4be537a7e251054d7b3ea803b2.
New: scratch reuse, population-dependent rank grouping and an exact positive pair potential.
Changes by rongou include a different sweep layout and precision policy,
a streamed integer comparison of 18 and 9 steps and a bound on products
of ratios along compatible sequences of word populations.
"""

import hashlib
import json
import os
import sys
import time
from fractions import Fraction
from functools import lru_cache
from itertools import product
from math import comb

for var in (
    "OPENBLAS_NUM_THREADS",
    "MKL_NUM_THREADS",
    "OMP_NUM_THREADS",
    "BLIS_NUM_THREADS",
    "VECLIB_MAXIMUM_THREADS",
    "NUMEXPR_NUM_THREADS",
):
    os.environ[var] = "1"
import numpy as np

start = time.monotonic()


def check(x):
    if not x:
        raise ArithmeticError("failed ice certificate")


B = 9
A = 4
K = (3 * B + A + 2) // 2
N = 1 << A
NB = 1 << B
C = [comb(B, p) for p in range(B + 1)]


@lru_cache(None)
def short(s):
    return [(i, z) for i in range(N) for z in range(3) if i.bit_count() + z == s]


@lru_cache(None)
def words(p):
    return [j for j in range(NB) if j.bit_count() == p]


def adj(i, z, j):
    x = i >> (A - 1)
    y = j >> (B - 1)
    for e in (0, 1):
        for Y in (0, 1):
            X = y + z - e - Y
            if 0 <= X <= 1 and 0 <= z - Y <= 1:
                yield (2 * i + X) % N, x + e, (2 * j + Y) % NB


class Local:
    def __init__(self, r):
        base = []
        self.sl = {}
        for p in range(B + 1):
            t = len(base)
            base.extend((i, z, j) for i, z in short(r - p) for j in words(p))
            if len(base) > t:
                self.sl[p] = slice(t, len(base))
        self.n = len(base)
        # Group by out-degree. Column 1 occurs on every row.
        # Columns 2 and 3 each occur on a suffix in this order.
        starts = [list(adj(*s)) for s in base]
        self.order = np.argsort([len(t) for t in starts], kind="stable")
        index = {base[i]: k for k, i in enumerate(self.order)}
        self.back = np.argsort(self.order)
        check(len(index) == self.n)
        check(all(1 <= len(row) <= 3 for row in starts))
        self.cols = [
            np.array(
                [index[starts[i][j]] for i in self.order if j < len(starts[i])], np.intp
            )
            for j in range(3)
        ]
        check(len(self.cols[0]) == self.n and max(map(len, starts), default=0) <= 3)

    def multiply(self, u):
        # Reuse contiguous scratch storage throughout the sweeps.
        x, y, tmp = [v[:u.size].reshape(u.shape) for v in work(u.dtype)]
        np.take(u, self.order, axis=0, out=x, mode="clip")
        c0, c1, c2 = self.cols
        for _ in range(B):
            np.take(x, c0, axis=0, out=y, mode="clip")
            for c in (c1, c2):
                if len(c):
                    np.take(x, c, axis=0, out=tmp[:len(c)], mode="clip")
                    y[-len(c):] += tmp[:len(c)]
            x, y = y, x
        np.take(x, self.back, axis=0, out=u, mode="clip")


CAP = 660000


@lru_cache(None)
def work(dtype):
    return [np.empty(CAP, dtype) for _ in range(3)]


@lru_cache(None)
def loc(r):
    return Local(r)


# A heuristic table of trial values. Only the positive checked
# integers INT will be used in the proof.
ZERO = 109
LUT = np.geomspace(2.0**-18, 2.0**3, 65536, dtype=np.float32)
INT = (LUT.astype(np.float64) * 2**36).astype(np.uint64)
check(INT.dtype == np.uint64 and int(INT.min()) >= 1024 and int(INT.max()) < (1 << 43))


def map_codes():
    v = np.arange((109 << 14), (130 << 14) + 1, dtype=np.uint32)
    floats = (v << 9).view(np.float32)
    return np.searchsorted((LUT[:-1] + LUT[1:]) * 0.5, floats).astype(np.uint16)


MAP = map_codes()


def allocate():
    n = 0
    grid = {}
    for i, j, k in product(range(B + 1), repeat=3):
        l = len(short(K - i - j - k))
        if l:
            grid[i, j, k] = np.full(
                (l, C[i], C[j], C[k]), int(np.searchsorted(LUT, 1.0)), np.uint16
            )
            n += grid[i, j, k].size
    check(n == sum(comb(A + 3 * B, K - z) for z in range(3)))
    check(n == 866262915)
    return grid, n


def batches(f, grid, size):
    # Keep the two spectator words in physical storage order. These
    # floating sweeps only propose the codes for the exact verifier.
    for i in range(B + 1):
        for j in range(B + 1):
            r = K - i - j
            if r < 0 or r > A + 2 + B:
                continue
            l = loc(r)
            step = max(1, size // C[j])
            tiles = {}
            for p in l.sl:
                b = [i, j]
                b.insert(f, p)
                v = grid[tuple(b)].transpose(
                    0, f + 1, *[v for v in range(1, 4) if v != f + 1]
                )
                check(v.shape[1:] == (C[p], C[i], C[j]))
                tiles[p] = v
            for lo in range(0, C[i], step):
                hi = min(C[i], lo + step)
                yield l, i, j, lo, hi, tiles


def say(*x):
    print(round(time.monotonic() - start, 2), *x, file=sys.stderr, flush=True)


def propose(grid, laps):
    scale = np.float32(1 / 1.510214**18)
    indices = np.empty(CAP, np.intp)
    codes = np.empty(CAP, np.uint16)
    floats = np.empty(CAP, np.float32)
    for lap in range(1, laps + 1):
        for f in (2, 1, 0):
            for l, i, j, lo, hi, tiles in batches(f, grid, 134):
                width = (hi - lo) * C[j]
                n = l.n * width
                idx = indices[:n].reshape(l.n, width)
                u = floats[:n].reshape(l.n, width)
                out = codes[:n].reshape(l.n, width)
                for p, sl in l.sl.items():
                    src = tiles[p][:, :, lo:hi, :]
                    idx[sl].reshape(src.shape)[:] = src
                np.take(LUT, idx, out=u, mode="clip")
                l.multiply(u)
                u *= scale
                np.add(u.view(np.int32), 256, out=idx, dtype=np.intp)
                idx >>= 9
                idx -= ZERO << 14
                np.take(MAP, idx, out=out, mode="clip")
                for p, sl in l.sl.items():
                    dst = tiles[p][:, :, lo:hi, :]
                    dst[:] = out[sl].reshape(dst.shape)
        say("proposal pass", lap)
    work.cache_clear()


MASK = (1 << 64) - 1


def fixed_word(grid, j, rank):
    """Compute exact S^2 v and S v with one fixed spectator word V."""
    # The shape depends on popcounts p of W and i of U.
    # First evaluate S v(short,U,V,W') for all U,W'.
    temp = {}
    for p in range(B + 1):
        r = K - j - p
        if not 0 <= r <= A + B + 2:
            continue
        l = loc(r)
        u = np.empty((l.n, C[p]), np.uint64)
        for i, sl in l.sl.items():
            # physical input (short,V,W',U')
            view = grid[j, p, i][:, rank, :, :].transpose(0, 2, 1)
            u[sl].reshape(view.shape)[:] = INT.take(view, mode="clip")
        l.multiply(u)
        check(int(u.max()) <= MASK // (3**B))
        for i, sl in l.sl.items():
            # expose (short,W',U) for the second local multiply
            temp[p, i] = u[sl].reshape(-1, C[i], C[p]).transpose(0, 2, 1)
    for i in range(B + 1):
        r = K - j - i
        if not 0 <= r <= A + B + 2:
            continue
        l = loc(r)
        u = np.empty((l.n, C[i]), np.uint64)
        t = np.empty_like(u)
        for p, sl in l.sl.items():
            view = grid[i, j, p][:, :, rank, :].transpose(0, 2, 1)
            t[sl].reshape(view.shape)[:] = INT.take(view, mode="clip")
            u[sl].reshape(view.shape)[:] = temp[p, i]
        l.multiply(t)
        l.multiply(u)
        yield i, l, u, t


SCALE = 16384
CHUNK = [1, 1, 2, 7, 12, 12, 7, 2, 1, 1]
START = [0]
POP = []
for pop, count in enumerate(C):
    labels = (count + CHUNK[pop] - 1) // CHUNK[pop]
    POP.extend([pop] * labels)
    START.append(len(POP))
SIZE = len(POP)


@lru_cache(None)
def groups(p):
    """Partition each sorted population class into consecutive rank intervals."""
    tags = START[p] + np.arange(C[p], dtype=np.intp) // CHUNK[p]
    first = np.arange(0, C[p], CHUNK[p], dtype=np.intp)
    labels = tags[first]
    check(np.all(labels[1:] > labels[:-1]))
    return tags, first, labels


def rates(grid, n):
    total = 0
    maxima = np.zeros((SIZE, SIZE, SIZE), dtype=np.uint64)
    for j in range(B + 1):
        for pos in range(C[j]):
            c = int(groups(j)[0][pos])
            for i, l, u, t in fixed_word(grid, j, pos):
                check(0 < int(t.min()) <= int(t.max()) <= MASK // (3**B))
                check(int(u.min()) > 0)
                base, rem = np.divmod(u, t)
                check(int(base.max()) < MASK // SCALE)
                level = base * SCALE + (rem * SCALE + t - 1) // t
                del base, rem
                _, starts_b, labels_b = groups(i)
                for p, sl in l.sl.items():
                    # axes: short, W, U. V is already fixed.
                    tile = level[sl].reshape(-1, C[p], C[i]).max(axis=0)
                    _, starts_a, labels_a = groups(p)
                    tile = np.maximum.reduceat(tile, starts_a, axis=0)
                    tile = np.maximum.reduceat(tile, starts_b, axis=1)
                    idx = (labels_a[:, None], labels_b[None, :], c)
                    maxima[idx] = np.maximum(maxima[idx], tile)
                total += t.size
                del level
        say("verified last word population", j, total)
    check(total == n)
    valid = [int(a) for p in range(B + 1) for a in groups(p)[2]]
    count = 0
    for a, b, c in product(valid, repeat=3):
        if 0 <= K - POP[a] - POP[b] - POP[c] <= A + 2:
            check(int(maxima[a, b, c]) > 0)
            count += 1
    check(count == np.count_nonzero(maxima))
    say("edge count", count, "SHA256", hashlib.sha256(maxima.tobytes()).hexdigest())
    return maxima


def potential(maxima, target):
    # Positive subeigenvector test on the overlap graph, in Python integers.
    num = target.numerator ** (2 * B) * SCALE
    den = target.denominator ** (2 * B)
    rows = {}
    for a, b, c in zip(*maxima.nonzero()):
        a, b, c = int(a), int(b), int(c)
        rows.setdefault(a * SIZE + b, []).append((b * SIZE + c, int(maxima[a, b, c])))
    v = [1 << 100] * (SIZE * SIZE)
    for it in range(128):
        changed = False
        for s, edges in rows.items():
            need = max(v[t] * coef for t, coef in edges) * den
            if v[s] * num < need:
                v[s] = (need + num - 1) // num
                changed = True
        if not changed:
            break
    check(min(v) > 0)
    for s, edges in rows.items():
        for t, coef in edges:
            check(coef * den * v[t] <= num * v[s])
    say("potential verified", len(rows), "vertices", it + 1, "passes")
    return target

def main():
    grid, n = allocate()
    propose(grid, 13)
    maxima = rates(grid, n)
    del grid
    upper = potential(maxima, Fraction("1.510215251"))
    print(json.dumps({"interval": ["3/2", str(upper)]}))


if __name__ == "__main__":
    main()
