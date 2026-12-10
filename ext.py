import sys
from solver import solve, primes
K=[int(s) for s in sys.argv[2].split(",")]
for k in K:
    E=[p for p in primes if p>k and solve(k,p,tmax=2*p//k+3)[0] is None]
    big=[p for p in E if p>1000]
    print(f"k={k} |E primes<{primes[-1]+1}|={len(E)} max={max(E) if E else '-'} large={big} (p-1)%k:{[p%k for p in big]}", flush=True)
