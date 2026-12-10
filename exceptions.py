"""Exhaustive search of the exceptional set E(k) = { n : k/n is NOT a sum of 3 unit fractions },
for all n < N (not only primes), k/n reduced irrelevant (we keep k/n as given, k < n).
Exhaustive because the smallest denominator x satisfies n/k < x <= 3n/k."""
import sys, math
from solver import factor_small, two_unit

N = int(sys.argv[1]); K = int(sys.argv[2])

def representable(k, n):
    g = math.gcd(k, n); k //= g; n //= g
    if k == 1: return True
    for x in range(n // k + 1, 3 * n // k + 1):
        num, den = k * x - n, n * x
        g = math.gcd(num, den); a, b = num // g, den // g
        if a == 1: return True
        if two_unit(a, b, set(factor_small(n)) | set(factor_small(x))): return True
    return False

for k in range(4, K + 1):
    E = [n for n in range(k + 1, N) if not representable(k, n)]
    print(f"k={k:2d} |E|={len(E):3d} max={max(E) if E else '-':>6}  E={E[:40]}{' ...' if len(E)>40 else ''}")
