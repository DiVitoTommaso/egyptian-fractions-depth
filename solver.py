"""
Joint experiment on three open problems about  k/n = 1/x + 1/y + 1/z :
  k=4  Erdos-Straus conjecture
  k=5  Sierpinski conjecture
  k>=6 Schinzel conjecture (true for n large enough, for every fixed k)

For prime p (the only case that matters: a solution for p gives one for every multiple),
we search x = floor(p/k)+1+t for t = 0,1,2,... and, for each x, decide whether
  r = k/p - 1/x = a/b  is a sum of two unit fractions, using
  1/y + 1/z = a/b  <=>  (a*y - b)(a*z - b) = b^2,
i.e. a divisor d of b^2 with d <= b and d = -b (mod a).
The "depth" of p is the smallest t that works. Small depth = easy prime.
"""
import sys, math, time
from collections import defaultdict, Counter

LIMIT = int(sys.argv[1]) if len(sys.argv) > 1 else 200_000
KS = [int(s) for s in sys.argv[2].split(",")] if len(sys.argv) > 2 else [4, 5, 6, 7, 8]

SIEVE = LIMIT + 10
spf = list(range(SIEVE))
for i in range(2, int(SIEVE ** 0.5) + 1):
    if spf[i] == i:
        for j in range(i * i, SIEVE, i):
            if spf[j] == j:
                spf[j] = i
primes = [p for p in range(2, LIMIT) if spf[p] == p]


def factor_small(m):
    f = {}
    while m > 1:
        q = spf[m]
        f[q] = f.get(q, 0) + 1
        m //= q
    return f


def two_unit(a, b, primes_of_b):
    """Return (y,z) with 1/y+1/z = a/b or None."""
    # factorization of b
    fb = {}
    m = b
    for q in primes_of_b:
        e = 0
        while m % q == 0:
            m //= q
            e += 1
        if e:
            fb[q] = e
    assert m == 1
    # divisors of b^2 that are <= b, test d == -b mod a
    divs = [1]
    for q, e in fb.items():
        divs = [d * q ** i for d in divs for i in range(2 * e + 1)]
    target = (-b) % a
    b2 = b * b
    best = None
    for d in divs:
        if d <= b and d % a == target:
            y = (d + b) // a
            z = (b2 // d + b) // a
            if best is None or y > best[0]:
                best = (y, z)
    return best


def solve(k, p, tmax=10_000):
    x0 = p // k + 1
    for t in range(tmax):
        x = x0 + t
        num = k * x - p
        den = p * x
        g = math.gcd(num, den)
        a, b = num // g, den // g
        if a == 1:
            return t, (x, b, None)  # 1/x + 1/b, two terms (split b = 1/(b+1)+1/(b(b+1)))
        ps = set(factor_small(x)) | {p}
        sol = two_unit(a, b, ps)
        if sol:
            return t, (x, sol[0], sol[1])
    return None, None


if __name__ == "__main__":
    for k in KS:
        t0 = time.time()
        depth = {}
        for p in primes:
            if p <= k:
                continue
            t, sol = solve(k, p)
            if t is None:
                print(f"k={k}: NO SOLUTION FOUND for p={p}")
                continue
            depth[p] = t
            if sol[2] is not None:
                x, y, z = sol
                assert k * x * y * z == p * (y * z + x * z + x * y), (k, p, sol)
        hist = Counter(depth.values())
        # record-setters
        rec, recs = -1, []
        for p in sorted(depth):
            if depth[p] > rec:
                rec = depth[p]
                recs.append((p, rec))
        print(f"\n=== k={k}  primes<{LIMIT}  ({time.time()-t0:.1f}s)")
        print("depth histogram:", dict(sorted(hist.items())))
        print("records (p, depth):", recs)
        hard = [p for p in depth if depth[p] >= 2]
        print("residues mod 840 of depth>=2 primes:",
              Counter(p % 840 for p in hard).most_common(12))
        with open(f"depth_k{k}.txt", "w") as fh:
            for p in sorted(depth):
                fh.write(f"{p} {depth[p]}\n")
