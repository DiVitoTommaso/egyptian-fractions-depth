"""Improved sieve exponent for #{p <= N : d_4(p) >= T}.
At shift r = r_t = 4t+3, x = x_t = (p + r)/4, so x = p * 4^{-1} (mod r).  If a prime q | x has
q = -a/b (mod r) with a in {1, p, x, p x} and b in {1, p}, then u = q b, v = a divide p x and
r | u + v, so depth t succeeds (Rav, sufficiency).  F_t(c) = {-a/b} for p = c (mod r).
kappa*_T = 1 + sum_{t<T} m_t / phi(r_t),  m_t = min over units c mod r_t of |F_t(c)|."""
import math
def phi(n): return sum(1 for a in range(1, n + 1) if math.gcd(a, n) == 1)
def F(c, r):
    inv4 = pow(4, -1, r); x = c * inv4 % r
    A = [1, c, x, c * x % r]; B = [1, c]
    return {(-a * pow(b, -1, r)) % r for a in A for b in B}
old, new = 1.0, 1.0
rows = []
for t in range(30):
    r = 4 * t + 3
    units = [c for c in range(1, r) if math.gcd(c, r) == 1]
    def forced(c):
        x = c * pow(4, -1, r) % r
        A = [1, c, x, c * x % r]
        return any((a1 + a2) % r == 0 for a1 in A for a2 in A)
    alive = [c for c in units if not forced(c)]
    m = min(len(F(c, r)) for c in alive) if alive else 10**9
    old += 1 / phi(r); new += (m / phi(r) if alive else 0)  # no alive class: step always won (cannot happen for T>t)
    rows.append((t, r, phi(r), m, old, new))
print(" t   r  phi  m_t   kappa_T(old)  kappa*_T(new)   (exponent of C/pi: old-1, new-1)")
for t, r, ph, m, o, n in rows[:16]:
    print(f"{t:2d} {r:3d} {ph:4d} {m:4d}   {o:8.3f}     {n:8.3f}        {o-1:6.3f}  {n-1:6.3f}")
