# Three Egyptian-fraction conjectures attacked at once
### Erdős–Straus (k = 4), Sierpiński (k = 5), Schinzel (general k): experiments, a covering lemma, and new conjectures

*Exploratory research notes, 2026-12-10. Everything labelled **Theorem/Proposition** is proved here (elementary); everything labelled **Conjecture** is supported only by the computations described. Nothing here settles any of the three open problems.*

---

## 0. The problems

For integers k ≥ 4 and n > k, ask whether

$$\frac{k}{n} = \frac1x + \frac1y + \frac1z,\qquad x,y,z\in\mathbb Z_{>0}. \tag{$\ast$}$$

* **Erdős–Straus (1948):** (∗) is solvable for k = 4 and every n ≥ 2. *Open.*
* **Sierpiński (1956):** same for k = 5. *Open.*
* **Schinzel:** for every fixed k, (∗) is solvable for all n ≥ N(k). *Open* (it is false that N(k) = k+1 in general; see §3).

A solution for n gives one for every multiple of n, so it is enough to study prime n = p. Instead of attacking one k, we treat **k as a variable** and look for structure that holds across all k at once.

## 1. Method

**Rav's criterion (1966).** For coprime a, b: a/b = 1/y + 1/z has a solution if and only if b has divisors u, v with a | u + v.
*Sufficiency, which is all we use and which holds without coprimality:* if u, v | b and m = (u+v)/a, then a/b = 1/(bm/u) + 1/(bm/v).

**Depth.** For prime p, set x₀ = ⌊p/k⌋ + 1 and try x = x₀ + t for t = 0, 1, 2, …. For each x, reduce r = k/p − 1/x = a/b and check Rav's criterion by listing the divisors of b² (equivalently, (ay−b)(az−b) = b²). The **depth** d_k(p) is the smallest t that works. When the x-range is pushed to 3p/k the search is exhaustive, because the smallest denominator always lies in (p/k, 3p/k].

Code: `solver.py` (depths), `exceptions.py` and `ext.py` (exhaustive search for exceptions), `characters.py` (quadratic-residue tests), `covering.py` (covering-lemma predictions). Every solution found was checked exactly with integer arithmetic.

## 2. Data on depth (all primes p < 10⁶)

| k | #primes with depth 0 / ≥1 | record-depth primes (p, depth) |
|---|---|---|
| 4 | 73 956 / 4 540 | (73,1) (1129,2) (1201,5) (21169,7) (118801,14) |
| 5 | 75 890 / 2 605 | (61,1) (181,2) (6301,3) (109621,5) |
| 6 | 77 033 / 1 462 | (61,1) (2521,2) (16381,5) (16561,9) |
| 7 | 75 336 / 3 158 | (43,3) (631,8) (368551,10) |
| 8 | 72 993 / 5 497 | (83,1) (113,3) (1249,8) (3361,21) |
| 10 | 70 230 / 8 264 | (41,1) (127,11) (1451,25) (2341,29) |
| 12 | 70 138 / 8 343 | … (727,47) (3529,61) (19441,**496**) |

Sample certificates (`certificates.txt`):

```
4/118801 = 1/29715 + 1/59875704 + 1/84724121160      (depth 14)
5/109621 = 1/21930 + 1/117842575 + 1/279533550       (depth 5)
7/368551 = 1/52661 + 1/255405843 + 1/1921418156889   (depth 10)
12/19441 = 1/2117 + 1/6902 + 1/9795270086            (depth 496)
```

**Observation (k = 4).** Every prime with depth ≥ 2 lies in one of the six classes 1, 121, 169, 289, 361, 529 (mod 840), which are exactly the squares mod 840. This reproduces Mordell's classical obstruction: polynomial identities cannot cover square classes.

## 3. Exceptional sets E(k) = { n : k/n is not a sum of three unit fractions }

Exhaustive over all n < 30 000, then over primes p < 300 000:

| k | \|E(k)\| (n<3·10⁴) | max E(k) found | members of E(k), smallest first |
|---|---|---|---|
| 4–7 | 0 | – | – |
| 8 | 4 | 241 | 11, 17, 131, 241 |
| 9 | 2 | 19 | 11, 19 |
| 10 | 5 | 181 | 11, 43, 61, 67, 181 |
| 11 | 1 | 37 | 37 |
| 12 | 19 | 12 241 | …, 2521, 2593, 3433, 10369, 12049, 12241 |
| 13 | 7 | 281 | 14, 53, 61, 67, 79, 211, 281 |
| 14 | 7 | 841 | 17, 19, 29, 59, 257, 353, 841 = 29² |
| 15 | 27 | 20 521 | … 4201, 6301, 12601, 16831, 20521 |
| 16 | 34 | **83 449** | … 33601, 36529, 78721, 83449 |
| 17 | 12 | 2 081 | |
| 18 | 44 | 35 281 | |
| 19 | 13 | 353 | |
| 20 | 67 | **90 001** | … 33601, 87961, 90001 |
| 21 | 25 | 14 051 | |
| 22 | 55 | 14 543 | |
| 23 | 51 | 31 771 | |
| 24 | 160 | **≥ 230 281** | 147 primes < 3·10⁵ |

**Two regimes jump out.**

1. **Prime k is easy, highly composite k is hard.** Compare k = 11, 13, 17, 19 (max E ≤ 2 081) with k = 12, 16, 20, 24 (max E between 12 241 and at least 230 281).
2. **The tail of E(k) sits in the class 1 (mod k).** For k ∈ {12, 15, 16, 18, 20, 24}, almost every large exception satisfies p ≡ 1 (mod k), and the tail exceptions are overwhelmingly quadratic residues mod 3, 5 and 7. For k = 24: 28/29 of them are QR mod 3, 25/29 mod 5, and 24/29 mod 7. The bias fades for larger moduli (13/29 mod 23).

## 4. A covering lemma, and a sharpness phenomenon

**Proposition 1 (coarse covering).** Let p be a prime with p ∤ k, let r ∈ {1,…,k−1} satisfy r ≡ −p (mod k), and set x = (p+r)/k. Then k/p = 1/x + r/(px). So (∗) holds with depth 0 whenever two elements u, v of the "coarse divisor set"

D = {1, p, x, px} ∪ ({2, 2p} if x is even)

satisfy r | u + v. *Proof:* Rav's sufficiency direction from §1, with b = px.

Because x mod 2r is determined by p mod 2kr, membership of a whole class p ≡ c (mod k) can be decided by a **finite** computation (`covering.py`).

**Theorem 2 (classical content, proved cleanly).** For k = 5 and k = 7, every prime p ≢ 1 (mod k) with p > k satisfies (∗) at depth 0.

*Proof for k = 7, one class r at a time.* Here x = (p+r)/7.
* r = 1: k/p = 1/x + 1/(px), and 1/(px) splits into two unit fractions.
* r = 2: take u = v = 1.
* r = 3: since p is odd, 7x = p + 3 is even, so x is even and 2 ∈ D. Also x ≡ p (mod 3). If p ≡ 2 (mod 3), use 1 + p. If p ≡ 1 (mod 3), use 1 + 2.
* r = 4: now x is odd. If p ≡ 3 (mod 4), use 1 + p. If p ≡ 1 (mod 4), then 7x ≡ 1 (mod 4), so x ≡ 3 (mod 4); use 1 + x.
* r = 5: x is even and x ≡ 3p (mod 5). Use 1 + p if p ≡ 4, 2 + p if p ≡ 3, 1 + 2p if p ≡ 2, and 2 + x if p ≡ 1 (mod 5).

The proof for k = 5 is the same with r ∈ {1, 2, 3}. ∎

This explains a striking feature of the data: **all 2 605 primes below 10⁶ with d₅(p) ≥ 1 are ≡ 1 (mod 5), and all 3 158 with d₇(p) ≥ 1 are ≡ 1 (mod 7).**

**The sharpness phenomenon.** For prime k, compare the classes Proposition 1 proves easy with the classes that actually contain a prime of depth ≥ 1:

| k | classes proved easy by Prop. 1 | classes with some depth ≥ 1 prime | left unexplained |
|---|---|---|---|
| 5 | 2,3,4 | 1 | – |
| 7 | 2,…,6 | 1 | – |
| 11 | 5,7,8,9,10 | 1,3,4 | 2, 6 |
| 13 | 4,6,10,11,12 | 1,2,3,5,7,8,9 | – |
| 17 | 8,10,11,12,14,15,16 | 1,…,7,9,13 | – |
| 19 | 6,9,14,…,18 | 1,2,3,4,5,7,10,11,13 | 8, 12 |
| 23 | 11,15,17,19,20,21,22 | the other 15 | – |

The two columns never overlap (as they must not). For k = 5, 7, 13, 17 and 23 they are **exact complements**.

## 5. Conjectures

**Conjecture A (sharpness of coarse covering).** *[Update: reduced to Dickson's conjecture in §8. One direction is proved, and the corrected criterion matches the data exactly for 22 values of k.]* For every prime k, a residue class c (mod k) contains infinitely many primes of positive depth if and only if it is not covered by Proposition 1, once that proposition is refined to reduce r/(px) to lowest terms before applying Rav's criterion. *The refinement should account for k = 11 (classes 2, 6) and k = 19 (classes 8, 12). For example, for k = 11 and r = 9 the factor 3 can divide x and cut a down to 3.*

**Conjecture B (logarithmic depth).** For each fixed k there is a constant C_k with d_k(p) ≤ C_k · log p for all primes p ∉ E(k). For k = 4 the record 14 at p = 118 801 gives d/log p ≈ 1.2.
*Why it matters:* together with a uniform lower bound on the number of good x in a window of length C·log p, Conjecture B would give a deterministic algorithm with polylogarithmic search, and, when made effective, a route to finiteness of E(k).

**Conjecture C (the tail lives in the trivial class).** If k is divisible by 4, or by 3·5, then all sufficiently large elements of E(k) are ≡ 1 (mod k). More generally, the tail of E(k) is contained in the intersection of the "square classes" for all small moduli q with q ≤ some Q(k).
*This would be the Schinzel analogue of Mordell's obstruction. Data: k = 12 (9/9 large exceptions ≡ 1), k = 16 (14/16), k = 20 (most), k = 24 (all of the largest 30).*

**Conjecture D (arithmetic size of N(k)).** max E(k) grows with the "multiplicative richness" of k: it is small (≤ 10³-ish) for prime k and large for k with many small prime factors. Heuristically, log max E(k) ≍ (number of divisors of k) × (something slowly growing).
*Reason:* when k has many divisors, more residue classes mod k behave like squares under every coarse identity, so fewer classes are killed by depth-0 identities and more primes depend on "luck" at higher x.

**Conjecture E (unified finiteness).** E(k) is finite for every k. Moreover E(k) ⊂ [1, exp(c · τ(k) · log k)] for some absolute c, where τ(k) is the number of divisors of k.
*Status:* E(4) = E(5) = ∅ is the Erdős–Straus/Sierpiński pair, and finiteness of E(k) for every k is Schinzel's conjecture. Conjecture E adds a quantitative shape that the table in §3 can falsify.

## 6. Attack paths worth pursuing

1. **Prove Conjecture A for prime k.** It reduces to a finite group-theory question about the coarse divisor set D modulo r, for r < k. A proof would classify exactly which classes are "easy for structural reasons".
2. **Count good x in short windows.** Elsholtz–Tao show that the number of solutions f₄(p) is, on average over p, about log³p. A *pointwise* lower bound on the number of good x in [p/k, p/k + C log p] for p in a fixed square class is precisely what Conjecture B needs. Sieve methods (Brun–Titchmarsh type for the divisors of p·x) look like the natural tool.
3. **Change k to change the problem.** If k | k', then representability of k'/n relates to that of k/(n·k'/k). The data show prime k behaves far better than composite k. Is there a reduction from k = 4 to a *prime* k' with good covering? (A natural first test: k' = 4m + 1.)
4. **Formal verification.** The finite statements (the exceptions 8/11, 8/17, …, the covering lemma, Theorem 2) are well suited to Lean 4 + Mathlib; see §7.

## 7. Formalization status

Project `egyptlean/` (Lean 4.36.0 + Mathlib), file `Egyptlean/Basic.lean`. It builds with `lake build`, has no `sorry`, and every theorem depends only on the standard axioms `propext`, `Classical.choice` and `Quot.sound`.

| Lean name | Statement | Status |
|---|---|---|
| `rav_suff` | if u, v divide b and u + v = a·m, then a/b = 1/y + 1/z for some positive y, z | ✅ proved |
| `five_div_prime` | Theorem 2 for k = 5: every prime p > 5 with p ≢ 1 (mod 5) has 5/p = 1/x + 1/y + 1/z | ✅ proved |
| `eight_eleven` | 8/11 ≠ 1/x + 1/y + 1/z for all positive integers x, y, z | ✅ proved |
| `rav_nec` | if a·y·z = b·(y+z) with gcd(a, b) = 1, then b has divisors u, v with a ∣ u + v (needed for Theorem 4(ii)) | ✅ proved |

`eight_eleven` is the first formally verified element of a Schinzel exceptional set. Its proof bounds the smallest denominator (2 ≤ x ≤ 4) and then the middle one (y ≤ 8), and finishes with a finite case split in which `omega` handles each linear equation in z.

**Next formalization targets:** the k = 7 case of Theorem 2; Proposition 1 for general k, with the class-by-class check (`covering.py`) turned into a decision procedure; and the remaining small exceptions (8/17, 9/11, 11/37, …).


---

## 8. Attacking Conjecture A: an exact criterion and a reduction to Dickson's conjecture

### 8.1 The prime-shape criterion

Fix k. For a prime p > 2k, let r ∈ [1, k−1] satisfy r ≡ −p (mod k), and set x = (p + r)/k. Recall that **depth 0** means r/(px) is a sum of two unit fractions. Let S be the set of primes dividing 2r, and write

  x = s · m,  where s is the S-part of x and gcd(m, 2r) = 1,
  g = gcd(r, px) = gcd(r, s),  a = r/g,  b = p · (s/g) · m,  so r/(px) = a/b in lowest terms.

Define the **prime-shape set**

$$\mathcal D(p) = \{\, d\, p^{e} m^{f} \bmod a \;:\; d \mid s/g,\ e, f \in \{0, 1\} \,\}.$$

It depends only on the **configuration** (s, m mod 2r), because p ≡ k·s·m − r. When a = 1 the representation is immediate, so assume a > 1.

**Theorem 4 (shape criterion).**
1. If some u, v ∈ 𝒟(p) satisfy u + v ≡ 0 (mod a), then d_k(p) = 0. This holds **unconditionally**.
2. If no such u, v exist and m is 1 or prime, then d_k(p) ≥ 1.

*Proof.* Every divisor of b has the form d·p^e·t with d | s/g and t | m, and the divisors of m always include 1 and m. So 𝒟(p) is a subset of the residues of divisors of b, and (1) follows from Rav's sufficiency direction (`rav_suff`). If m is 1 or prime, 𝒟(p) is exactly the set of those residues. Since gcd(a, b) = 1, Rav's necessity direction (`rav_nec`) turns "no pair sums to 0 (mod a)" into "no two-term representation". ∎

**Corollary 5 (one direction of Conjecture A, unconditional).** Call a configuration *failing* if its prime-shape set has no pair u, v with u + v ≡ 0 (mod a). If a class c (mod k) has no failing configuration, then **every** prime p ≡ c (mod k) with p > 2k has depth 0.
*Proof:* by Theorem 4(1), the configuration of any such prime is not failing. ∎

Failing configurations form a **finite**, computable list. The exponent of each q ∈ S can be capped, because powers of q mod a are eventually periodic. This is what `predictor.py` computes.

**Corollary 6 (other direction, conditional).** Assume Dickson's conjecture for the two linear forms m and k·s·m − r. Then every class c with a failing configuration contains **infinitely many** primes of positive depth.
*Proof.* Both forms are admissible: for a prime ℓ ∤ 2r at most two residues of m are excluded mod ℓ, at least one remains, and the case ℓ | k is automatic. Pairs with m and p = k·s·m − r both prime then have exactly that configuration, and Theorem 4(2) applies. ∎

So **Conjecture A, in its corrected form, is a theorem in one direction and follows from Dickson's conjecture in the other.** The two classes per k that the coarse lemma left unexplained (k = 11: 2, 6; k = 19: 8, 12) came from forgetting the divisors of s/g, such as x/2 when x is even. The prime-shape set accounts for them.

### 8.2 Testing it against the data

`predictor.py` compares the predicted hard classes with every positive-depth prime found, for 22 values of k: 4–24 except 23 handled at 3·10⁵, plus 30. Primes go up to 10⁶ for k ≤ 13 and up to 3·10⁵ otherwise.

* **Theorem check:** across all positive-depth primes, Theorem 4(1) has **0 violations**. This is an independent check of the code against the brute-force solver.
* **Class-level match:** for **all 22** values of k, the predicted hard classes **equal** the observed ones, composite k included. Examples:
  * k = 16: {1, 3, 5, …, 13}
  * k = 24: {1, 5, 7, 11, 13, 17}
  * k = 30: {1, 7, 11, 13, 17, 19, 23}
* **Configuration level:** every failing configuration with s ≤ 64 was observed, apart from a few with s ∈ {16, 32, 64}, which are rare because 64 | x is uncommon. For six of these (k = 17 and 23) we searched directly for prime pairs (m, p) and found one each, for example k = 17, s = 64, m = 619, p = 673 457. The brute-force solver confirms positive depth (1–3) in every case, as Theorem 4(2) predicts.

### 8.3 How many primes have positive depth?

For k = 5, Theorem 4 says positive depth means p ≡ 1 (mod 4) and every prime factor of x = (p+4)/5 is ≡ 1 (mod 4). That is a Landau–Ramanujan condition, so the expected count is ≍ X/(log X)^{3/2}. The data agree:

| X | 10⁴ | 3·10⁴ | 10⁵ | 3·10⁵ | 10⁶ |
|---|---|---|---|---|---|
| k = 4: N·(log X)^{3/2}/X | 0.235 | 0.234 | 0.237 | 0.235 | 0.233 |
| k = 5 | 0.137 | 0.139 | 0.134 | 0.135 | 0.134 |
| k = 7 | 0.168 | 0.170 | 0.168 | 0.164 | 0.162 |

By contrast, N·log X/X drifts steadily downward (k = 5: 0.045 → 0.036).

**Conjecture F.** For each k ≥ 4, #{p ≤ X : d_k(p) ≥ 1} ~ C_k · X/(log X)^{1 + δ_k}, with δ_4 = δ_5 = δ_7 = 1/2. In general δ_k = 1 − (largest proportion of residues mod a, over failing configurations, that the prime factors of m may occupy). This is the standard prediction of sieve theory of dimension below 1.

### 8.4 What remains for an unconditional proof

* **Infinitude without Dickson.** Prime m is not needed: Theorem 4(2) holds whenever every prime factor of m lies in a subgroup G of (ℤ/a)* that keeps −1 out of the ratio set. For k = 5 this asks for infinitely many primes p with (p + 4)/5 a *primitive* sum of two squares. That is a Linnik / Motohashi / Iwaniec-type problem ("p = φ(u, v) + A" with φ a binary quadratic form), and the dispersion method should handle it. **Next step:** check whether Iwaniec's 1972 theorem on primes of the form φ(u, v) + A, together with a primitivity sieve, covers the needed congruence conditions. If it does, Conjecture A becomes unconditional for every k whose failing configurations come from index-2 subgroups.
* **What this means for Erdős–Straus.** Theorem 4 deals only with depth 0. The primes of positive depth for k = 4 are exactly the depth-0-failing ones, a density-zero set of size about X/(log X)^{3/2}. This is where all the difficulty of Erdős–Straus lives. Iterating the shape criterion at depth t (with x = x₀ + t) gives, for each prime, a sequence of "multiplicative coin flips". A proof would need these flips to be dependent in a controlled way. That is the next natural object to study, a "depth-t shape criterion" in which r_t = r + k·t.
