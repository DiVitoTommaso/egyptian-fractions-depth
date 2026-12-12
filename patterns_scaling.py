"""C(N,T) = #{13 <= p <= N : d_4(p) >= T} from fastdepth/out_1e10.txt, and the scaling of
C/pi(N) with log N compared with the sieve exponent kappa_T - 1 = sum_{t<T} 1/phi(4t+3)."""
import math, bisect, pickle, os
Ns = [10**6, 3*10**6, 10**7, 3*10**7, 10**8, 3*10**8, 10**9, 3*10**9, 10**10]
TMAX = 21
cache = "fastdepth/CNT.pkl"
if os.path.exists(cache):
    C = pickle.load(open(cache, "rb"))
else:
    C = {(N, T): 0 for N in Ns for T in range(1, TMAX)}
    for line in open("fastdepth/out_1e10.txt"):
        p, d = line.split()[:2]; p = int(p); d = int(d)
        i = bisect.bisect_left(Ns, p)
        for N in Ns[i:]:
            for T in range(1, min(d, TMAX - 1) + 1):
                C[(N, T)] += 1
    pickle.dump(C, open(cache, "wb"))
def phi(n): return sum(1 for a in range(1, n + 1) if math.gcd(a, n) == 1)
kap = [0.0]
for t in range(TMAX): kap.append(kap[-1] + 1 / phi(4 * t + 3))
def li(x):  # pi(x) approx via offset log integral
    return x / math.log(x) * (1 + 1 / math.log(x) + 2 / math.log(x) ** 2)
print(" T | sieve exp | fitted slope of log(C/pi) vs loglogN | C at 1e6 .. 1e10")
for T in range(1, 16):
    xs, ys = [], []
    for N in Ns:
        c = C[(N, T)]
        if c >= 20:
            xs.append(math.log(math.log(N))); ys.append(math.log(c / li(N)))
    if len(xs) >= 3:
        n = len(xs); mx = sum(xs)/n; my = sum(ys)/n
        sl = sum((a-mx)*(b-my) for a, b in zip(xs, ys)) / sum((a-mx)**2 for a in xs)
    else: sl = float('nan')
    print(f"{T:2d} | {-kap[T]:8.3f}  | {sl:8.3f}   | " + " ".join(f"{C[(N, T)]:>9d}" for N in Ns[::2]))
