"""Type-I family for 4/p, p = 1 mod 4:  m = 3 + 4s,  a = (m p + 1)/4,  4/p = 1/(p a) + m/a.
gcd(m, a) = 1 automatically; m/a = 1/y + 1/z  <=>  divisors u, v of a with m | u + v (Rav).
typeI depth = least s that works.  Compare with the type-II depth d_4(p) from fastdepth."""
import sys, math
from collections import Counter, defaultdict
def factor(n):
    f=[]; d=2
    while d*d<=n:
        if n%d==0:
            e=0
            while n%d==0: n//=d; e+=1
            f.append((d,e))
        d+=1 if d==2 else 2
    if n>1: f.append((n,1))
    return f
def ok(m,a):
    S={1%m}
    for q,e in factor(a):
        new=set(S)
        for v in S:
            c=v
            for _ in range(e): c=c*q%m; new.add(c)
        S=new
    return any((m-v)%m in S for v in S)
def typeI_depth(p, cap=200):
    for s in range(cap):
        m=3+4*s; a=(m*p+1)//4
        if ok(m,a): return s
    return None
if __name__ == "__main__":
    rows=[tuple(map(int,l.split())) for l in open('fastdepth/out_4e8.txt')]
    deep=[(p,d) for p,d in rows if d>=int(sys.argv[1])]
    joint=Counter(); worst=defaultdict(int); wit={}
    for p,d in deep:
        s=typeI_depth(p)
        joint[(min(d,12),min(s,12))]+=1
        if s>worst[d]: worst[d]=s; wit[d]=p
    print(f"{len(deep)} primes with type-II depth >= {sys.argv[1]}")
    print("type-II depth : max type-I depth among them (witness)")
    for d in sorted(worst): print(f"  {d:3d} : {worst[d]:3d}  ({wit[d]})")
    tot=Counter()
    for (d,s),c in joint.items(): tot[s]+=c
    print("distribution of type-I depth among these deep primes:", sorted(tot.items()))
