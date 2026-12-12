"""Conditional failure rate at step t, f_t(N) = C(N, t+1) / C(N, t), for k = 4, against the
'fresh / old' classification of the shift r_t = 4t + 3.
A step is OLD if r_t has a prime factor q = 3 (mod 4) that divides an earlier shift r_s (s < t):
then a quadratic character chi mod r_t with chi(-1) = -1 is inherited, and survivors already
satisfy the condition on p.  Otherwise the step is FRESH and failure also needs (p/q) = +1
for a new prime q, which has probability 1/2.  Prediction: f_t(old) ~ 2 f_t(fresh)."""
import pickle


def pf(n):
    f, q = [], 2
    while q * q <= n:
        if n % q == 0:
            f.append(q)
            while n % q == 0:
                n //= q
        q += 1
    if n > 1:
        f.append(n)
    return f


C = pickle.load(open("fastdepth/CNT.pkl", "rb"))
Ns = [10**8, 10**9, 10**10]
seen = set()
print(" t   r_t  factors   type    f_t at 1e8   1e9    1e10")
rows = []
for t in range(0, 17):
    r = 4 * t + 3
    fs = pf(r)
    old = any(q % 4 == 3 and q in seen for q in fs)
    for q in fs:
        seen.add(q)
    if t == 0:
        continue
    fr = []
    for N in Ns:
        a, b = C.get((N, t), 0), C.get((N, t + 1), 0)
        fr.append(b / a if a >= 30 else float('nan'))
    rows.append((t, old, fr[-1]))
    print(f"{t:2d}  {r:4d}  {str(fs):9s}  {'OLD  ' if old else 'fresh'}   " +
          "  ".join(f"{x:6.3f}" for x in fr))
import math
o = [f for t, old, f in rows if old and not math.isnan(f)]
n = [f for t, old, f in rows if not old and not math.isnan(f)]
print(f"\nmean failure rate at 1e10: OLD {sum(o)/len(o):.3f} (n={len(o)}), fresh {sum(n)/len(n):.3f} (n={len(n)}), ratio {sum(o)/len(o)/(sum(n)/len(n)):.2f}")
