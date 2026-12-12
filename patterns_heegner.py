"""Heegner effect at depth 0.  For k = r + 1 and p = 1 (mod k) the depth-0 shift is r.
Depth 0 fails iff no two divisors u, v of b = p x / gcd(r, x) have u + v = 0 (mod a), a = r/gcd.
Prediction: primes r = 3 (mod 4) for which all small primes are non-residues (Heegner numbers
19, 43, 67, 163) fail much more often than primes r of similar size.
Usage: python patterns_heegner.py N"""
import sys, math
import numpy as np

N = int(sys.argv[1])
RS = [19, 23, 43, 47, 67, 71, 79, 163, 167, 179]
X = N // 20 + 400
spf = np.zeros(X + 1, dtype=np.int32)
for i in range(2, int(X ** .5) + 1):
    if spf[i] == 0:
        blk = spf[i * i::i]
        blk[blk == 0] = i
isp = np.ones(N + 1, dtype=bool); isp[:2] = False
for i in range(2, int(N ** .5) + 1):
    if isp[i]:
        isp[i * i::i] = False


def factor(n):
    f = {}
    while n > 1:
        q = int(spf[n]) or n
        e = 0
        while n % q == 0:
            n //= q; e += 1
        f[q] = e
    return f


def fails(k, p):
    r = (-p) % k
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


def leg(a, q):
    return 1 if pow(a, (q - 1) // 2, q) == 1 else -1


print("   r  first QR prime   residues among 2..13      failing fraction: all p  |  p QR mod 3,5,7,11  |  p NR mod 3")
for r in RS:
    k = r + 1
    ps = np.nonzero(isp)[0]
    ps = ps[(ps % k == 1) & (ps > 2 * k)]
    res = [(int(p), fails(k, int(p))) for p in ps]
    f = sum(b for _, b in res)
    sel = [b for p, b in res if all(leg(p, q) == 1 for q in (3, 5, 7, 11))]
    nr3 = [b for p, b in res if leg(p, 3) == -1]
    fq = next(q for q in range(2, r) if all(q % d for d in range(2, q)) and leg(q, r) == 1)
    qr = [q for q in (2, 3, 5, 7, 11, 13) if leg(q, r) == 1]
    print(f"{r:4d}  {fq:6d}         {str(qr):24s}  {f/len(ps):.3f}   |  {sum(sel)/len(sel):.3f} (n={len(sel)})  |  {(sum(nr3)/len(nr3) if nr3 else float("nan")):.3f}")
