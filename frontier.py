import sys, math, subprocess
sys.argv = ["x", "5", "2520", "2"]
def run(k, M, T):
    import importlib, io, contextlib
    sys.argv = ["tablegen.py", str(k), str(M), str(T)]
    g = {"__name__": "tg"}
    buf = io.StringIO()
    with contextlib.redirect_stdout(buf):
        exec(open("tablegen.py", encoding="utf-8").read(), g)
    return g["exc"]
for (M, T) in [(2520, 2), (2520, 4), (2520, 8), (27720, 3), (27720, 6), (360360, 3), (360360, 6)]:
    exc = run(5, M, T)
    sq = {(a * a) % M for a in range(M) if math.gcd(a, M) == 1}
    ns = [c for c in exc if c not in sq]
    print(f"M={M:7d} T={T}: exceptions {len(exc):4d}, squares {len(exc)-len(ns):4d} / {len(sq)} unit squares, NON-squares {len(ns):4d}: {ns[:8]}")
