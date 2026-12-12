"""Brute-force check of the hard classes (depth-0 failures) for given k, by the exact Rav test
with ALL divisors of b (independent of Theorem 3.1).  Prints, for each class, the number of
primes p <= N with positive depth and the smallest one.   Usage: python hardcheck.py N k1,k2,..."""
import sys, math
import numpy as np

N = int(sys.argv[1])
KS = [int(t) for t in sys.argv[2].split(",")]
X = N // min(KS) + 100
spf = np.zeros(X + 1, dtype=np.int32)
for i in range(2, int(X ** .5) + 1):
    if spf[i] == 0:
        blk = spf[i * i::i]
        blk[blk == 0] = i
isp = np.ones(N + 1, dtype=bool); isp[:2] = False
for i in range(2, int(N ** .5) + 1):
    if isp[i]:
        isp[i * i::i] = False
primes = [int(p) for p in np.nonzero(isp)[0]]


def factor(n):
    f = {}
    while n > 1:
        q = int(spf[n]) or n
        e = 0
        while n % q == 0:
            n //= q; e += 1
        f[q] = e
    return f


def depth0_fails(k, p):
    r = (-p) % k
    if r == 0:
        return False
    x = (p + r) // k
    g = math.gcd(r, x)
    a = r // g
    if a == 1:
        return False
    D = {1}
    for q, e in factor(x // g).items():
        D = {d * pow(q, i, a) % a for d in D for i in range(e + 1)}
    D = D | {d * p % a for d in D}
    return not any((-d) % a in D for d in D)


W = {}
for k in KS:
    cnt, first = {}, {}
    for p in primes:
        if p <= 2 * k:
            continue
        if depth0_fails(k, p):
            c = p % k
            cnt[c] = cnt.get(c, 0) + 1
            first.setdefault(c, p)
    print(f"k={k}: observed hard classes {sorted(cnt)}")
    print("      smallest witnesses:", {c: first[c] for c in sorted(first)})
    W[k] = {c: first[c] for c in sorted(first)}
import json; json.dump({str(k): v for k, v in W.items()}, open("witnesses.json", "w"))
