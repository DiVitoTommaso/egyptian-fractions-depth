"""Shared helpers: factorisation by trial division and a certificate k/n = 1/x+1/y+1/z."""
import math
def _sieve(n):
    b = bytearray([1]) * (n + 1)
    b[0] = b[1] = 0
    for i in range(2, int(n ** .5) + 1):
        if b[i]:
            b[i * i::i] = bytearray(len(b[i * i::i]))
    return [i for i in range(n + 1) if b[i]]


SP = _sieve(200000)
def fac(n):
    f = {}
    for p in SP:
        if p * p > n: break
        while n % p == 0: f[p] = f.get(p, 0) + 1; n //= p
    if n > 1: f[n] = f.get(n, 0) + 1
    return f
def divisors(f):
    ds = [1]
    for p, e in f.items():
        ds = [d * p ** i for d in ds for i in range(e + 1)]
    return ds
def rep(k, n):
    if n <= 3 * k:
        for x in range(1, 4 * n + 1):
            for y in range(x, 8 * n * n + 1):
                num = k * x * y - n * (x + y)
                if num > 0 and (n * x * y) % num == 0:
                    return (x, y, n * x * y // num)
        raise ValueError(n)
    fn = fac(n)
    for x in range(n // k + 1, 3 * n // k + 2):
        num, den = k * x - n, n * x
        g = math.gcd(num, den); a, b = num // g, den // g
        if a == 1: return (x, b + 1, b * (b + 1))
        f = dict(fn)
        for p, e in fac(x).items(): f[p] = f.get(p, 0) + e
        for p in list(f):
            while g % p == 0 and f[p] > 0: g //= p; f[p] -= 1
        D = divisors({p: e for p, e in f.items() if e})
        res = {}
        for d in D: res.setdefault(d % a, d)
        for u in D:
            v = res.get((-u) % a)
            if v is not None:
                w = (u + v) // a
                return (x, (b // u) * w, (b // v) * w)
    raise ValueError(n)
