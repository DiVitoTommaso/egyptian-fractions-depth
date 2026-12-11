"""forced.py + type-I family for k = 4:  x = p a,  a = (m p + 1)/4,  m = 3 + 4 s,  need u + v = 0 mod m
for divisors u, v of a.  Known divisors: 1, a (a = 4^{-1} mod m), forced small prime powers q^e | a
and a / q^e when the residues are determined by p mod M."""
import sys, math
from forced import covered

def typeI_covered(P, M, S, smallq):
    for s in range(S + 1):
        m = 3 + 4 * s
        if math.gcd(m, 2) != 1: continue
        # a mod (M) : a = (m P + 1)/4 ; known modulo M//4 when 4 | m P + 1 (mod M)
        if (m * P + 1) % 4: continue
        Mq = M // 4
        A = ((m * P + 1) // 4) % Mq
        inv4 = pow(4, -1, m)
        divs = {1 % m, inv4}
        for q in smallq:
            if A % q: continue
            qe = 1; e = 0
            while Mq % (qe * q) == 0 and A % (qe * q) == 0:
                qe *= q; e += 1
            for j in range(1, e + 1):
                d = q ** j
                divs.add(d % m)
                divs.add(inv4 * pow(d, -1, m) % m if math.gcd(d, m) == 1 else 0)
        if any((m - u) % m in divs for u in divs if u):
            return True
    return False

if __name__ == "__main__":
    M, T, S = int(sys.argv[1]), int(sys.argv[2]), int(sys.argv[3])
    smallq = [q for q in [2, 3, 5, 7, 11, 13, 17, 19, 23] if M % q == 0]
    sq = {(a * a) % M for a in range(M) if math.gcd(a, M) == 1}
    hard = [P for P in range(1, M) if math.gcd(P, M) == 1
            and not covered(4, P, M, T, smallq) and not typeI_covered(P, M, S, smallq)]
    h = set(hard)
    print(f"M={M} typeII T={T} + typeI S={S}: uncovered {len(h)}; squares {len(sq)}; squares covered {len(sq - h)} (Mordell: 0); non-squares left {len(h - sq)}")
    open(f"forced2_M{M}.txt", "w").write("\n".join(map(str, hard)))
