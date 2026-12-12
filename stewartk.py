"""Search for a Stewart-type covering for k/n: a base table mod M1 (multiple of k), then each
exceptional base class e != 1 refined by a factor Q (sub-table e + M1*i, i < Q).
Goal: the only uncovered sub-class is n = 1 (mod M1*Q).   Usage: python stewartk.py k M1 Q1,Q2,..."""
import sys, math
k, M1 = int(sys.argv[1]), int(sys.argv[2])
QS = [int(t) for t in sys.argv[3].split(",")]


def templates(P, X, M):
    Qk = M // k
    out = [(".one", 1, 0, 0), (".pp", P, M, 0), (".xx", X, Qk, 0)]
    for d in range(1, Qk + 1):
        if Qk % d or X % d:
            continue
        if d > 1:
            out += [(f"(.dv {d})", d, 0, 0), (f"(.dp {d})", d * P, d * M, 0),
                    (f"(.xd {d})", X // d, Qk // d, 0)]
        out.append((f"(.pxd {d})", P * (X // d), P * (Qk // d) + M * (X // d), M * (Qk // d)))
    return out


def entry(P, M, T=400):
    r0 = (-P) % k
    for t in range(T + 1):
        r = r0 + k * t
        if r == 0 or (P + r) % k:
            continue
        X = (P + r) // k
        L = templates(P, X, M)
        for i, a in enumerate(L):
            for b in L[i:]:
                if all((a[m] + b[m]) % r == 0 for m in (1, 2, 3)):
                    return (r, a[0], b[0])
    return None


base = [P for P in range(1, M1) if math.gcd(P, M1) == 1 and entry(P, M1) is None]
print(f"k={k} M1={M1}: base exceptions {base}")
for Q in QS:
    M2 = M1 * Q
    left = {}
    for e in base:
        bad = [e + M1 * i for i in range(Q) if math.gcd(e + M1 * i, M2) == 1 and entry(e + M1 * i, M2) is None]
        left[e] = bad
    tot = sum(len(v) for v in left.values())
    print(f"  Q={Q} (M2={M2}): uncovered sub-classes {tot}: { {e: v[:4] for e, v in left.items() if v} }", flush=True)
