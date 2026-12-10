"""Conditional independence: condition on the QR profile of p at small primes, then compare
P(depth >= T) with the product of conditional marginals P(fail_t | profile)."""
import sys, math
from collections import Counter, defaultdict
from solver import primes, factor_small, two_unit
K = int(sys.argv[3]); T = 7; Q = [int(q) for q in sys.argv[4].split(",")]
def fails_at(k,p,x):
    num,den=k*x-p,p*x; g=math.gcd(num,den); a,b=num//g,den//g
    if a==1: return False
    return two_unit(a,b,set(factor_small(x))|{p}) is None
def leg(a,q): return pow(a%q,(q-1)//2,q)==1
groups=defaultdict(list)
for p in primes:
    if p<=100: continue
    prof=(p%8,)+tuple(leg(p,q) for q in Q)
    groups[prof].append(p)
tot_obs=defaultdict(float); tot_ind=defaultdict(float); tot_n=0
for prof,L in groups.items():
    F=[[fails_at(K,p,p//K+1+t) for t in range(T)] for p in L]
    n=len(L); marg=[sum(f[t] for f in F)/n for t in range(T)]
    for Tt in range(1,T+1):
        obs=sum(all(f[:Tt]) for f in F)
        ind=n*math.prod(marg[:Tt])
        tot_obs[Tt]+=obs; tot_ind[Tt]+=ind
print(f"k={K}, conditioning on p mod 8 and (p/q) for q in {Q}  ({len(groups)} profiles)")
for Tt in range(1,T+1):
    print(f"  depth>={Tt}: observed {int(tot_obs[Tt]):6d}   conditional-independence model {tot_ind[Tt]:9.1f}   ratio {tot_obs[Tt]/tot_ind[Tt]:.2f}")
