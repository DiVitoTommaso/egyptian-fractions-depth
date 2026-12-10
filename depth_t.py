"""Joint behaviour of depth-t failures.
fail_t(p) = True iff  k/p - 1/(x0+t)  is NOT a sum of two unit fractions.
Questions: is P(fail_0 & fail_1 & ...) ~ product of marginals (independence)?
What is the max-depth growth law?"""
import sys, math
from collections import Counter
from solver import primes, factor_small, two_unit

K = int(sys.argv[3]) if len(sys.argv) > 3 else 4
T = 8

def fails_at(k, p, x):
    num, den = k * x - p, p * x
    g = math.gcd(num, den); a, b = num // g, den // g
    if a == 1: return False
    return two_unit(a, b, set(factor_small(x)) | {p}) is None

vecs = []
for p in primes:
    if p <= 2 * K: continue
    x0 = p // K + 1
    v = []
    for t in range(T):
        f = fails_at(K, p, x0 + t)
        v.append(f)
        if not f: break
    vecs.append((p, v))

n = len(vecs)
# marginal failure rate at depth t among ALL primes (need to compute even after success)
marg = Counter(); joint = Counter()
sample = [p for p, _ in vecs][::7]           # subsample for full marginals
for p in sample:
    x0 = p // K + 1
    f = [fails_at(K, p, x0 + t) for t in range(T)]
    for t in range(T): marg[t] += f[t]
    for t in range(T - 1): joint[t] += f[t] and f[t + 1]
ns = len(sample)
print(f"k={K}  primes={n}  subsample={ns}")
print("marginal P(fail_t):", [round(marg[t] / ns, 4) for t in range(T)])
print("P(fail_t & fail_t+1) / (P_t P_t+1):",
      [round((joint[t] / ns) / ((marg[t] / ns) * (marg[t + 1] / ns)), 2) if marg[t] and marg[t+1] else None for t in range(T - 1)])
# survival: P(depth >= T) observed vs independent product
surv = Counter()
for p, v in vecs:
    d = len(v) - 1 if not v[-1] else len(v)
    for t in range(d + 1): surv[t] += 1
prod = 1.0
print("depth>=T : observed fraction   vs   product of marginals")
for t in range(1, T):
    prod *= marg[t - 1] / ns
    print(f"  T={t}: {surv[t] / n:.2e}   vs   {prod:.2e}   ratio {surv[t] / n / prod if prod else float('nan'):.2f}")
