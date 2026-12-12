"""Hierarchical search for a Stewart-type covering of k/n = 1/x + 1/y + 1/z.

A class c mod M is *covered* if a pair of polynomial divisor templates (Table.lean: one, pp, xx,
dv d, dp d, xd d, pxd d) works at some shift r, identically in j for n = c + M j.
Uncovered classes are refined: c mod M  ->  c + M i mod M Q (i < Q), choosing Q greedily from a
candidate list, recursively up to a depth limit.  The class n = 1 is never covered (Prop. 4.7);
its branch is refined along with the others and its residual sub-class 1 is reported.

Optional (--nt): also allow the x = n t family (k/n - 1/(nt) = (kt-1)/(nt); divisors d1, d2 n of
n t with (kt-1) | d1 + d2 n identically), which Table.lean does not yet support.

Usage: python stewart_hier.py k M1 depth [--nt] [--T 200] [--Q 2,3,5,7,11,13,...]
"""
import sys, math, time
from functools import lru_cache

args = sys.argv[1:]
k, M1, DEPTH = int(args[0]), int(args[1]), int(args[2])
NT = "--nt" in args
T = int(args[args.index("--T") + 1]) if "--T" in args else 200
QS = ([int(t) for t in args[args.index("--Q") + 1].split(",")] if "--Q" in args
      else [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47])


def divisors(n):
    s, d = [], 1
    while d * d <= n:
        if n % d == 0:
            s.append(d)
            if d * d != n:
                s.append(n // d)
        d += 1
    return s


@lru_cache(maxsize=None)
def divs(n):
    return tuple(divisors(n))


def covered_lin(P, M):
    Qk = M // k
    r0 = (-P) % k
    for t in range(T + 1):
        r = r0 + k * t
        if r == 0:
            continue
        X = (P + r) // k
        g = math.gcd(X, Qk)
        tm = [(1, 0, 0), (P % r, M % r, 0), (X % r, Qk % r, 0)]
        for d in divs(g):
            if d > 1:
                tm += [(d % r, 0, 0), (d * P % r, d * M % r, 0), (X // d % r, Qk // d % r, 0)]
            tm.append((P * (X // d) % r, (P * (Qk // d) + M * (X // d)) % r, M * (Qk // d) % r))
        seen = set(tm)
        for a in tm:
            if ((-a[0]) % r, (-a[1]) % r, (-a[2]) % r) in seen:
                return ("lin", r)
    return None


def covered_nt(P, M, TT=60):
    for t in range(1, TT + 1):
        m = k * t - 1
        for d2 in divs(t):
            if (d2 * M) % m:
                continue
            for d1 in divs(t):
                if (d1 + d2 * P) % m == 0:
                    return ("nt", t)
    return None


@lru_cache(maxsize=None)
def covered(P, M):
    c = covered_lin(P, M)
    if c is None and NT:
        c = covered_nt(P, M)
    return c


def subclasses(c, M, Q):
    MQ = M * Q
    return [c + M * i for i in range(Q) if math.gcd(c + M * i, MQ) == 1]


def uncovered_sub(c, M, Q):
    return [s for s in subclasses(c, M, Q) if s != 1 and covered(s, M * Q) is None]


stats = {"nodes": 0}
MODE = args[args.index("--mode") + 1] if "--mode" in args else "opt"


@lru_cache(maxsize=None)
def solve(c, M, depth):
    """Best refinement below (c, M): returns (density, residual tuple of (class, modulus)).
    Density = sum of 1/modulus over residual classes (the 1-branch keeps its class 1)."""
    stats["nodes"] += 1
    if c != 1 and covered(c, M) is not None:
        return (0.0, ())
    if depth == 0:
        return (1.0 / M, ((c, M),))
    best = (1.0 / M, ((c, M),))
    for Q in QS:
        u = uncovered_sub(c, M, Q)
        dens = 1.0 / (M * Q) if c == 1 else 0.0
        if dens + len(u) / (M * Q) * 0 >= best[0] and c == 1 and not u:
            pass
        res = [(1, M * Q)] if c == 1 else []
        for sc in u:
            d, r = solve(sc, M * Q, depth - 1)
            dens += d
            res += r
            if dens >= best[0]:
                break
        if dens < best[0] - 1e-18:
            best = (dens, tuple(res))
        if dens == 0.0 or (c == 1 and not u and dens <= 1.0 / (M * Q)):
            if MODE == "greedy":
                break
    return best


L = int(args[args.index("--L") + 1]) if "--L" in args else None


@lru_cache(maxsize=None)
def solveL(c, M, depth):
    """Target mode: classes = 1 mod L (with L | M) are allowed exceptions.  Returns the tuple of
    failures (class, modulus) for the best refinement found, () if the branch closes."""
    stats["nodes"] += 1
    if M % L == 0 and c % L == 1:
        return ()
    if covered(c, M) is not None:
        return ()
    if depth == 0:
        return ((c, M),)
    best = None
    g = M // math.gcd(M, L) if False else None
    need = L // math.gcd(L, M)
    cand = sorted(set(QS), key=lambda q: (need % q != 0, q))
    for Q in cand:
        res = []
        for sc in subclasses(c, M, Q):
            res += solveL(sc, M * Q, depth - 1)
            if best is not None and len(res) >= len(best):
                break
        if best is None or len(res) < len(best):
            best = tuple(res)
        if not best:
            break
    return best


t0 = time.time()
base = [P for P in range(1, M1) if math.gcd(P, M1) == 1 and (P == 1 or covered(P, M1) is None)]
print(f"k={k} M1={M1} T={T} nt={NT} L={L}: base exceptions ({len(base)}) {base[:20]}", flush=True)
total = []
for e in base:
    if L:
        r = list(solveL(e, M1, DEPTH))
    else:
        d, r = solve(e, M1, DEPTH)
        r = list(r)
    total += r
    print(f"  class {e}: residual {len(r)} {r[:6]}  [{time.time()-t0:.0f}s]", flush=True)
print(f"TOTAL residual {len(total)} density {sum(1/m for _, m in total):.3e}; nodes {stats['nodes']}")
for c, m in sorted(total, key=lambda t: t[1])[:40]:
    print(f"   {c} mod {m}  (1 mod {math.gcd(c-1, m)})")
