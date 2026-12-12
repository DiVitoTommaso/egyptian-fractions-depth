# The arithmetic of depth in Egyptian-fraction problems
## An exact local criterion for the Erdős–Straus, Sierpiński and Schinzel problems, with machine-checked proofs

*December 2026*

---

### Abstract

For integers k ≥ 4 and primes p we study the equation k/p = 1/x + 1/y + 1/z, which is the subject of three classical open problems: the Erdős–Straus conjecture (k = 4), Sierpiński's conjecture (k = 5) and Schinzel's conjecture (any fixed k, for all large p). We do not settle any of them. Instead we treat k as a variable and study the **depth** of p: how far past the smallest possible first denominator one must go before a representation appears.

Our main result, Theorem 3.1, is an **exact local criterion for depth 0**. It is stated in terms of a finite, computable set of *configurations*, determined by the S-smooth part of (p + r)/k, where S is the set of primes dividing 2r. It has two consequences:

* **Unconditionally,** it classifies the residue classes mod k in which every prime has depth 0 (Corollary 3.2). The classification has a closed form, valid for every k (Theorem 3.5): the class −r mod k is easy if and only if r | k + 1, or r and k are odd and r | 2k + 1 or r | 4k + 1. Both directions are machine-checked for every k. In particular, almost all classes are hard.
* **Assuming Dickson's prime-pairs conjecture,** every other class contains infinitely many primes of positive depth (Corollary 3.3). Unconditionally, this holds whenever the class admits an odd quadratic character (Theorem 4.3).

For 27 values of k, including composite ones, the predicted and observed sets of hard classes agree exactly on all primes up to 10⁶, 3·10⁵ or 2·10⁷. For 5 ≤ k ≤ 30 the split into easy and hard classes is machine-checked in Lean.

For k = 4, 5, 7 (including the Erdős–Straus and Sierpiński cases) we prove more:
* an **exact description** of the primes of positive depth (machine-checked for k = 4);
* the **order of magnitude** #{p ≤ N : depth ≥ 1} ≍ N/(log N)^{3/2}, by combining Rav's criterion with Iwaniec's half-dimensional sieve.

For every k, the same sieve removes Dickson's conjecture in every hard class that admits an odd quadratic character. This happens for 397 of the 840 hard classes with k ≤ 60, and for all of them when k ∈ {4, 5, 7, 9}.

On the side of identities, Stewart's theorem for 5/n has analogues for 6/n and 7/n: they are representable for every n ≢ 1 (mod 180), resp. every n ≢ 1 (mod 210) with n ≢ 2 (mod 420). Both are kernel-checked (Theorem 4.9). Schinzel's obstruction and an evaluation argument show that such a theorem can exist only for k ∈ {5, 6, 7} among 4 ≤ k ≤ 16 (§4.6).

We also report three further results:

* The number of primes of positive depth up to X closely follows C_k · X/(log X)^{3/2}.
* After conditioning on the quadratic characters of p at a few small primes, the failures at successive depths are **approximately independent**. Without the conditioning they are correlated by a factor of up to 120.
* The exceptional sets of Schinzel's problem are listed exhaustively for 4 ≤ k ≤ 24 and n < 3·10⁴.

Formal verification in Lean 4 with Mathlib covers nine general theorems and certified finite results: Erdős–Straus for all n ≤ 10⁸ (hierarchical tables, §7.3), Sierpiński for all n ≤ 10¹⁰ (through a kernel-checked proof of Stewart's 1964 covering theorem mod 278460), Stewart-type theorems for 6/n and 7/n (moduli 180 and 210), 6/n and 7/n up to 10⁷, and exact Schinzel exceptional sets for k = 8, 9, 10, 11, 13 on [k + 1, 3000]. The general theorems are the shape criterion (Theorem 3.1) for every k, its closed form (Theorem 3.5, both directions, every k), Corollary 3.2 for every easy class with k ≤ 30, both directions of Rav's criterion, the bridge lemma, the depth-0 theorems for k = 5 and k = 7, the exact depth-0 characterization for Erdős–Straus, a sharp form of Mordell's theorem (depth ≤ 1 outside the square classes mod 840), and the impossibility of 8/11 = 1/x + 1/y + 1/z. Exact Erdős–Straus depths were computed for all 4.55·10⁸ primes up to 10¹⁰; the maximum is 26.

---

## 1. Introduction

For k ≥ 4 and n > k, consider

<p align="center"><i>k</i>/<i>n</i> = 1/<i>x</i> + 1/<i>y</i> + 1/<i>z</i>, &nbsp;&nbsp; <i>x</i>, <i>y</i>, <i>z</i> ∈ ℤ<sub>&gt;0</sub>. &nbsp;&nbsp;&nbsp; (1)</p>

* **Erdős–Straus (1948):** (1) is solvable for k = 4 and every n ≥ 2.
* **Sierpiński (1956):** the same for k = 5.
* **Schinzel:** for every fixed k, (1) is solvable for all n ≥ N(k).

A solution for n gives one for every multiple of n, so it suffices to treat primes n = p. Known results include:

* **Mordell:** polynomial identities solve the Erdős–Straus equation for every n outside the six square classes 1, 121, 169, 289, 361, 529 (mod 840), and no polynomial identity can cover a square class.
* **Vaughan:** the exceptions to each of these conjectures have density zero.
* **Elsholtz–Tao [ET]:** sharp bounds on the number of solutions, including an average of about log³p over primes.
* **Computation:** the Erdős–Straus conjecture has been checked up to 10¹⁷.

**What is new here.** We organize the problem around a single integer per prime, the depth, and we analyse depth 0 *exactly* for every k at once. The analysis uses Rav's criterion in both directions together with a "prime-shape" reduction. The criterion explains which residue classes are hard, and why. The remaining difficulty is then isolated in a density-zero set of size about X/(log X)^{3/2}. Inside that set, the Mordell obstruction appears as a correlation between depths, which disappears once the local quadratic data of p are fixed.

## 2. Depth and Rav's criterion

**Theorem 2.1 (Rav, 1966).** Let gcd(a, b) = 1. Then a/b = 1/y + 1/z for some positive integers y, z if and only if b has divisors u, v with a | u + v.

*Proof.*
* (⇐) Let m = (u + v)/a. Then a/b = 1/(bm/u) + 1/(bm/v).
* (⇒) Write y = dy′ and z = dz′ with gcd(y′, z′) = 1. Clearing denominators gives a·d·y′z′ = b(y′ + z′). Since gcd(y′z′, y′ + z′) = 1, we get y′z′ | b; write b = y′z′t. Then a·d = t(y′ + z′). Because t | b and gcd(a, b) = 1, also gcd(a, t) = 1, so a | y′ + z′. Take u = y′ and v = z′. ∎

*Both directions are machine-checked (`rav_suff`, `rav_nec`).*

**Definition 2.2 (depth).** For a prime p > k, let x₀ = ⌊p/k⌋ + 1. The depth d_k(p) is the least t ≥ 0 such that k/p − 1/(x₀ + t) is a sum of two unit fractions.

Since the smallest denominator of any solution lies in (p/k, 3p/k], (1) is solvable for p if and only if d_k(p) < ∞, and searching t up to 2p/k + 1 is exhaustive.

At depth 0, let r ∈ {1, …, k−1} be the residue with r ≡ −p (mod k), and set x = (p + r)/k. Then

<p align="center"><i>k</i>/<i>p</i> = 1/<i>x</i> + <i>r</i>/(<i>px</i>). &nbsp;&nbsp;&nbsp; (2)</p>

**Lemma 2.3 (bridge).** If p + r = kx and two divisors u, v of px satisfy u + v = r·m for some positive integer m, then k/p = 1/x + 1/y + 1/z for some positive integers y, z. *Machine-checked: `three_of_rav`.*

## 3. The exact criterion for depth 0

Fix k and a prime p > 2k, with r and x as above. Let S be the set of primes dividing 2r, and write

<p align="center"><i>x</i> = <i>s</i>·<i>m</i>, &nbsp; <i>s</i> = ∏<sub><i>q</i>∈<i>S</i></sub> <i>q</i><sup><i>v<sub>q</sub></i>(<i>x</i>)</sup>, &nbsp; gcd(<i>m</i>, 2<i>r</i>) = 1; &nbsp;&nbsp; <i>g</i> = gcd(<i>r</i>, <i>s</i>), &nbsp; <i>a</i> = <i>r</i>/<i>g</i>, &nbsp; <i>b</i> = <i>p</i> · (<i>s</i>/<i>g</i>) · <i>m</i>.</p>

Then r/(px) = a/b in lowest terms. The **configuration** of p is the pair (s, m mod 2r); note that p ≡ k·s·m − r (mod 2r) is then determined. Define the **prime-shape set**

<p align="center">𝒟 = { <i>d</i> · <i>p</i><sup><i>e</i></sup> · <i>m</i><sup><i>f</i></sup> mod <i>a</i> &nbsp;:&nbsp; <i>d</i> | <i>s</i>/<i>g</i>, &nbsp; <i>e</i>, <i>f</i> ∈ {0, 1} }.</p>

A configuration is **failing** if a > 1 and no u, v ∈ 𝒟 satisfy u + v ≡ 0 (mod a).

**Theorem 3.1 (shape criterion).**
1. If the configuration of p is not failing, then d_k(p) = 0.
2. If the configuration of p is failing and m is 1 or a prime, then d_k(p) ≥ 1.

*Proof.* Every divisor of b has the form d·p^e·t with d | s/g and t | m. Here p does not divide x, because x < p, and m is coprime to s. The divisors of m always include 1 and m, so the residues mod a of the divisors of b contain 𝒟. Part (1) then follows from Rav's criterion, direction (⇐). If m is 1 or prime, the divisor residues are *exactly* 𝒟, and part (2) follows from direction (⇒), which applies because gcd(a, b) = 1. ∎

*Machine-checked for every k: `shape_suff` (part 1) and `shape_nec` (part 2). The formal version has weaker hypotheses: part (2) needs only p prime, 0 < r < p, x = s·m with gcd(m, r) = 1, and m = 1 or prime; neither x < p nor gcd(m, s) = 1 is used. `depth73` is an instance: d₄(73) ≥ 1.*

Only finitely many configurations matter. The exponent of each q ∈ S can be capped, because powers of q mod a are eventually periodic, and m only matters through its class mod 2r.

**Corollary 3.2 (unconditional classification of easy classes).** If no configuration with r ≡ −c (mod k) is failing, then **every** prime p ≡ c (mod k) with p > 2k has depth 0.

*Kernel-checked for every k ≤ 30.* For each k from 5 to 30 and each easy class c, `Depth0_<k>.class<c>` states: for every n ≡ c (mod k) coprime to an explicit modulus M (at most 870), k/n = 1/((n + r)/k) + 1/y + 1/z, with the first denominator fixed to x₀. For a prime n this is depth 0. The proof is a depth-0 table along the class (`DepthZero.lean`: `chkS0`, `depth0_of_table`), whose entries are exactly the prime-shape pairs of Theorem 3.1(1). For every k ≤ 30 the classes whose table does not close with M ≤ 150 000 are exactly the hard classes predicted by Theorem 3.1 (`gendepth0.py`). Conversely, each of the 175 hard classes with 5 ≤ k ≤ 30 has a kernel-checked witness: a prime p in the class with depth ≥ 1 (`HardClasses.lean`, from `shape_nec` with the trivial decomposition x = x·1; the witnesses are the smallest ones found by `hardcheck.py`). So for 5 ≤ k ≤ 30 the split of the classes mod k into easy (every prime p ∤ M has depth 0) and hard (some prime has positive depth) is **fully machine-checked**.

**Corollary 3.3 (hard classes, assuming Dickson).** Suppose the configuration (s, m₀) is failing. Assume Dickson's conjecture for the pair of linear forms (m, k·s·m − r), with m ≡ m₀ (mod 2r) and v_q(m) = 0 for q ∈ S. Then infinitely many primes in the class have positive depth.
*Proof.* The pair is admissible. For a prime ℓ ∤ 2r, at most two residues of m mod ℓ are excluded, so one remains, and the case ℓ | k is automatic. Now apply Theorem 3.1(2). ∎

**Corollary 3.4 (k = 5 and k = 7).** For k ∈ {5, 7}, every prime p > k with p ≢ 1 (mod k) has depth 0. *Machine-checked: `five_div_prime`, `seven_div_prime`.*

For example, for k = 7 and r = 5, the number x is even and x ≡ 3p (mod 5). The pairs (1, p), (2, p), (1, 2p) and (2, x) sum to 0 mod 5 when p ≡ 4, 3, 2, 1 (mod 5) respectively.

**Theorem 3.5 (closed form of the easy classes, every k).** Let k ≥ 3, 1 ≤ r < k with gcd(r, k) = 1, and let c ≡ −r (mod k). The class c is easy if and only if

  **r | k + 1**,  or  **r and k are odd and r | 2k + 1 or r | 4k + 1**.

More precisely, writing x = (n + r)/k:
1. *(easy, unconditional, every n)* If the condition holds, then k/n = 1/x + 1/y + 1/z for every n ≡ c (mod k), odd in the second case. So every prime of the class has depth 0.
2. *(hard)* If it fails, then r ≥ 3, and the following primes have depth ≥ 1. If r and k have opposite parity: every prime p = km − r with m a prime ≡ 1 (mod r). If both are odd: every prime p = 2km − r with m a prime ≡ 1 (mod r). Under Dickson's conjecture for the pair (m, km − r) or (m, 2km − r), there are infinitely many such p.

*Proof.* (1) Since kx = n + r, we have n ≡ kx (mod r). If r | k + 1, the divisors u = n and v = x of nx give u + v ≡ (k + 1)x ≡ 0 (mod r), and Rav's criterion applies. If r, k, n are odd, then kx = n + r is even and k is odd, so x is even. If r | 2k + 1, take u = 2n and v = x, so u + v ≡ (2k + 1)x ≡ 0. If r | 4k + 1, take u = 2n and v = x/2, so 2(u + v) ≡ (4k + 1)x ≡ 0, and r is odd.
(2) Apply Theorem 3.1(2). With opposite parity, take x = m: the divisors of px are 1, p, m, pm ≡ 1, k, 1, k (mod r), and their pairwise sums 2, k + 1, 2k are all nonzero mod r. With both odd, take x = 2m: the divisors reduce to 1, 2, 2k, 4k (mod r). Their pairwise sums are 2, 3, 4, 2k + 1, 4k + 1, 2(k + 1), 2(2k + 1), 4k, 6k, 8k, and none is 0 mod r. Here r = 3 is impossible, since every odd k coprime to 3 has 3 | k + 1 or 3 | 2k + 1. ∎

*Machine-checked for every k:* `Classify.easy_classify` (part 1), `Classify.hard_opp` and `Classify.hard_odd` (part 2, the depth ≥ 1 statement). As a sanity check, `hard_opp` with k = 4, r = 3, m = 19 gives back p = 73.

*Tests.* The rule agrees with the configuration table of Theorem 3.1 on all 2172 pairs (r, k mod 2r) with r ≤ 59 (`universal_rule.py`). It was then tested, as a prediction fixed in advance, against the exact depth-0 test on all primes up to 3·10⁶ for the new values k = 31, …, 60: the hard classes agree for all 30 values of k (`hardcheck.py`).

*Consequences.* The easy classes mod k correspond to the divisors r < k of k + 1 and, for odd k, of 2k + 1 and 4k + 1. So there are at most d(k + 1) + d(2k + 1) + d(4k + 1) = k^{o(1)} of them, and **the proportion of hard classes tends to 1**. For k = 4 this gives the classical picture: the only easy class is 3 mod 4, and 1 mod 4 is hard. For k = 13: k + 1 = 14 gives r ∈ {1, 2, 7}, 2k + 1 = 27 gives r ∈ {3, 9}, and 4k + 1 = 53 gives nothing new. The easy classes are {12, 11, 6, 10, 4}, matching the table below.

*Novelty.* Each identity in part 1 is a classical Mordell-type polynomial identity. To our knowledge the exact classification, with the converse in part 2, is new; a literature search found no statement of it.

### 3.1 Test against the data

`predictor.py` lists the failing configurations for each k. It then compares them with every prime of positive depth found by brute force: primes p < 10⁶ for k ≤ 13, and p < 3·10⁵ otherwise.

| k | hard classes predicted by Theorem 3.1 | hard classes observed |
|---|---|---|
| 4, 5, 6, 7 | {1} | {1} |
| 8 | {1, 3} | {1, 3} |
| 9 | {1, 2, 5} | {1, 2, 5} |
| 10 | {1, 3, 7} | {1, 3, 7} |
| 11 | {1, 3, 4} | {1, 3, 4} |
| 12 | {1, 5, 7} | {1, 5, 7} |
| 13 | {1, 2, 3, 5, 7, 8, 9} | identical |
| 14 | {1, 3, 5} | identical |
| 15 | {1, 2, 4, 8} | identical |
| 16 | {1, 3, 5, 7, 9, 11, 13} | identical |
| 17 | {1, 2, 3, 4, 5, 6, 7, 9, 13} | identical |
| 18 | {1, 5, 7, 11, 13} | identical |
| 19 | {1, 2, 3, 4, 5, 7, 10, 11, 13} | identical |
| 20 | {1, 3, 7, 9, 11} | identical |
| 21 | {1, 2, 5, 8, 11, 13, 17} | identical |
| 22 | {1, 3, 5, 7, 9, 13, 15, 17, 19} | identical |
| 23 | all classes except {11, 15, 17, 19, 20, 21, 22} | identical |
| 24 | {1, 5, 7, 11, 13, 17} | identical |
| 30 | {1, 7, 11, 13, 17, 19, 23} | identical |
| 25 | {1, 2, 3, 4, 6, 7, 9, 11, 13, 14, 16, 17, 18, 19, 21} | identical |
| 26 | {1, 3, 5, 7, 9, 11, 15, 19, 21} | identical |
| 27 | {1, 2, 4, 5, 7, 8, 10, 11, 14, 17, 19} | identical |
| 28 | {1, 3, 5, 9, 11, 13, 15, 17, 19, 23, 25} | identical |
| 29 | all classes except {14, 16, 19, 20, 23, 24, 26, 27, 28} | identical |

* For k = 25–29 the brute-force check covers all primes p ≤ 2·10⁷ (`hardcheck.py`), so the prediction is exact for 27 values of k.
* Across all positive-depth primes there are **no violations** of Theorem 3.1(1).
* For six failing configurations that were absent from the data (s ∈ {32, 64}, k ∈ {17, 23}), a direct search found prime pairs, for example k = 17, s = 64, m = 619, p = 673 457. Brute force confirms positive depth (1 to 3) in every case.

## 4. The exceptional set at depth 0 for k = 4, 5, 7: exact description and order of magnitude

### 4.1 Exact characterization

**Proposition 4.1.** Let p > 2k be prime.

* **k = 4 (Erdős–Straus):** d₄(p) ≥ 1 if and only if p ≡ 1 (mod 12) and every prime factor of (p + 3)/4 is ≡ 1 (mod 3). This forces (p + 3)/4 to be odd, so in fact p ≡ 1 (mod 24).
* **k = 5 (Sierpiński):** d₅(p) ≥ 1 if and only if p ≡ 1 (mod 20) and every prime factor of (p + 4)/5 is ≡ 1 (mod 4).
* **k = 7:** d₇(p) ≥ 1 if and only if p ≡ 1 (mod 42) and every prime factor of (p + 6)/7 is ≡ 1 (mod 3).

*Proof for k = 4.* If p ≡ 3 (mod 4), then r = 1 and depth 0 is immediate. So let p ≡ 1 (mod 4), r = 3 and x = (p + 3)/4, so that 4/p = 1/x + 3/(px).
* If 3 | x, take u = v = 3 in Rav's criterion.
* If p ≡ 2 (mod 3), take u = 1, v = p.
* If some prime q ≡ 2 (mod 3) divides x, take u = 1, v = q.

In each case depth 0 succeeds. Conversely, suppose p ≡ 1 (mod 3) and every prime factor of x is ≡ 1 (mod 3). Then gcd(3, px) = 1 and every divisor of px is ≡ 1 (mod 3). So no two divisors sum to 0 mod 3, and by Rav's criterion (⇒) depth 0 fails. The cases k = 5 and k = 7 are identical, using −1 ≡ 3 (mod 4) and −1 ≡ 5 (mod 6) respectively. ∎

*The case k = 4 is machine-checked in both directions (`erdos_straus_depth0`).* Proposition 4.1 also agrees with the brute-force depths of all 78 494 primes below 10⁶, for each of k = 4, 5, 7, with **0 mismatches**.

### 4.2 Order of magnitude

**Theorem 4.2.** For k ∈ {4, 5, 7},

<p align="center"><i>E<sub>k</sub></i>(<i>N</i>) := #{ <i>p</i> ≤ <i>N</i> : <i>d<sub>k</sub></i>(<i>p</i>) ≥ 1 } &nbsp;≍&nbsp; <i>N</i> / (log <i>N</i>)<sup>3/2</sup>.</p>

The data in §4.3 are consistent with an asymptotic E_k(N) ~ C_k N/(log N)^{3/2}.

We write the proof for k = 4. Put χ = χ₋₃ (the nontrivial character mod 3), and call a prime q **bad** if χ(q) = −1, i.e. q ≡ 2 (mod 3), including q = 2.

*Upper bound.* By Proposition 4.1, E₄(N) is at most the number of n ≤ N/4 such that 4n − 3 is prime and n has no bad prime factor. Apply Selberg's upper-bound sieve to the values n(4n − 3), sifting by primes up to N^{1/10}. A bad prime q excludes 2 residue classes of n (n ≡ 0 and 4n ≡ 3), and a good prime excludes 1 (4n ≡ 3). Since bad and good primes each have relative density 1/2, the sieve dimension is κ = 2·(1/2) + 1·(1/2) = 3/2, which gives E₄(N) ≪ N/(log N)^{3/2}.

*Lower bound.* Fix 0 < δ < 1/6 and let

𝒜 = { x = (p + 3)/4 : p ≤ N prime, p ≡ 1 (mod 24) }.

Every x ∈ 𝒜 is odd and ≡ 1 (mod 3). Set z = N^{1/2−δ} and D = N^{1/2}(log N)^{−B}, and sift 𝒜 by the bad primes q < z (q ≠ 2, since every x is odd).

1. *Sieve axioms.* For squarefree d coprime to 6, |𝒜_d| = π(N; 24d, c_d) = X/φ(d) + r_d, where X = li(N)/φ(24). By Bombieri–Vinogradov, Σ_{d<D} |r_d| ≪ N/(log N)^A. Bad primes have relative density 1/2 among all primes, so the sieve dimension is κ = 1/2.
2. *Half-dimensional sieve* [Iw76]. S(𝒜, z) ≥ X·V(z)·(f(s) − o(1)) − Σ_{d<D} |r_d|, where s = log D/log z → 1/(1 − 2δ) > 1 and V(z) ≍ (log N)^{−1/2}. The lower-bound function of the semi-linear sieve satisfies f(s) > 0 for s > 1, with f(s) ≍ √(s − 1) as s → 1⁺. Hence S(𝒜, z) ≥ c₁·√δ · N/(log N)^{3/2} for N ≥ N₀(δ).
3. *Survivors.* A surviving x ≤ N has no bad prime factor below z, so it has at most two bad prime factors, all ≥ z = N^{1/2−δ}, because 3(1/2 − δ) > 1. Since x ≡ 1 (mod 3) and every good prime has χ = 1, we get χ(x) = 1. So the number of bad factors, counted with multiplicity, is even: 0 or 2. With 0 bad factors, Proposition 4.1 gives d₄(p) ≥ 1.
4. *Discarding two large bad factors.* Write x = l·q₁·q₂ with z ≤ q₁ ≤ q₂ (q₁ = q₂ allowed). Then l ≤ N^{2δ} and l has only good prime factors. Selberg's bound for prime pairs gives, for fixed l and q₁, #{q₂ : q₂ and 4lq₁q₂ − 3 both prime} ≪ (N/(lq₁))·(log N)^{−2}·𝔖(lq₁). Summing over z ≤ q₁ ≤ √N contributes a factor ≪ δ (from Σ 1/q₁). Summing over good l ≤ N^{2δ} contributes a factor ≪ (δ log N)^{1/2}, because good integers have density zero with exponent 1/2. Altogether this exceptional count is ≪ δ^{3/2}·N/(log N)^{3/2}.
5. *Conclusion.* E₄(N) ≥ (c₁√δ − C·δ^{3/2})·N/(log N)^{3/2}. Choosing δ small enough gives E₄(N) ≫ N/(log N)^{3/2}.

For k = 5 use χ₋₄ with 𝒜 = {(p + 4)/5 : p ≡ 1 (mod 20)}. For k = 7 use χ₋₃ with 𝒜 = {(p + 6)/7 : p ≡ 1 (mod 42), p ≡ 1 (mod 4)}; the last condition makes x odd. ∎

*Remark.* The only analytic inputs are Bombieri–Vinogradov, Selberg's upper-bound sieve and the lower bound of Iwaniec's half-dimensional sieve just above its sifting limit β = 1. Step 2 uses only the qualitative shape f(s) ≍ √(s − 1). The exact form of f should be checked against [Iw76] or [FI10] when this argument is written up in full.

### 4.3 Numerical confirmation of Theorem 4.2

| X | 10⁴ | 3·10⁴ | 10⁵ | 3·10⁵ | 10⁶ |
|---|---|---|---|---|---|
| k = 4: E₄(X)·(log X)^{3/2}/X | 0.235 | 0.234 | 0.237 | 0.235 | 0.233 |
| k = 5 | 0.137 | 0.139 | 0.134 | 0.135 | 0.134 |
| k = 7 | 0.168 | 0.170 | 0.168 | 0.164 | 0.162 |

The ordinary prime normalization E·log X/X drifts steadily, for example from 0.045 to 0.036 for k = 5.

### 4.4 All k: removing Dickson's conjecture where an odd character exists

**Theorem 4.3.** Let k ≥ 4 and let (s, m₀) be a failing configuration in the class c (mod k). Let p₀ be its residue of p mod 2r, and put g = gcd(r, s), a = r/g. Suppose there is a real character χ mod a with

χ(−1) = −1, χ(p₀) = χ(m₀) = 1, and χ(q) = 1 for every prime q | s/g.

Then at least ≫ N/(log N)^{3/2} primes p ≤ N with p ≡ c (mod k) have positive depth. In particular there are infinitely many, **unconditionally**.

*Proof.* Every divisor of b = p·(s/g)·m whose prime factors in m all lie in ker χ belongs to ker χ. Since −1 ∉ ker χ, no two such divisors sum to 0 mod a, and Rav's criterion (⇒) gives depth ≥ 1. The count of such p is bounded below exactly as in the proof of Theorem 4.2, with "bad" meaning χ(q) = −1. ∎

Such a χ exists exactly when −1 ∉ ⟨p₀, m₀, primes q | s/g, (ℤ/a)^{*2}⟩, which is a finite computation (`charcover.py`). Of the **840** predicted-hard classes with 4 ≤ k ≤ 60, **397** admit such a configuration. For **k ∈ {4, 5, 7, 9}** every hard class does.

**Corollary 4.4.** Conjecture A, in the corrected form of Theorem 3.1, holds **unconditionally** for k ∈ {4, 5, 7, 9}. The hard classes are exactly the predicted ones, and each contains ≫ N/(log N)^{3/2} primes of positive depth up to N. For other k it holds unconditionally for the 397 covered classes and assuming Dickson's conjecture for the rest.

The closed-form families of Theorem 3.5 (x = m or x = 2m, m ≡ 1 mod r) give exactly the same 397 classes, so 397 is the limit of the odd-character method. When no odd real character exists (for example k = 6, where −1 is a square mod 5), any subgroup avoiding −1 has index at least 4. The resulting sieve has dimension at least 3/4, which is beyond what Bombieri–Vinogradov can handle.

*Numerical check of Theorem 4.3:* among all primes below 10⁶ with 4 ≤ k ≤ 13 whose m has every prime factor in ker χ, **36 767** primes, none has depth 0.

### 4.5 Mordell's theorem in sharp form

**Theorem 4.5 (sharp Mordell).** Let p > 7 be a prime outside the six square classes 1, 121, 169, 289, 361, 529 (mod 840). Then 4/p = 1/x + 1/y + 1/z with p < 4x ≤ p + 7, so the first denominator is one of the two smallest admissible values. Equivalently, d₄(p) ≤ 1. *Machine-checked: `mordell_sharp`.*

*Proof.* Apply Rav's criterion with x₀ = (p + 3)/4 (r = 3) or x₁ = (p + 7)/4 (r = 7):
* **p ≡ 3 (mod 4):** r = 1.
* **p ≡ 2 (mod 3):** (1, p) at x₀.
* **p ≡ 5 (mod 8):** x₀ is even; use (1, 2) at x₀.
* **p ≡ 2 (mod 5):** 5 | x₀; use (1, 5) at x₀.
* **p ≡ 3 (mod 5):** 2 and 5 both divide x₁; use (2, 5) at x₁.
* **p ≡ 6, 3, 5 (mod 7):** use (1, p), (1, x₁), (2, p) respectively at x₁. Here x₁ ≡ 2p (mod 7) and x₁ is even.

The primes that remain satisfy p ≡ 1 (mod 24), p ≡ ±1 (mod 5) and p ≡ 1, 2, 4 (mod 7), which are exactly the square classes mod 840. ∎

Mordell showed that polynomial identities solve every class except these six and that no identity can solve a square class. Theorem 4.5 adds that **two consecutive first denominators already suffice** outside the square classes. Inside them, depth ≥ 2 does occur; the first example is p = 1129 ≡ 289 (mod 840).

### 4.6 Which classes can identities cover? Schinzel's obstruction and Stewart-type theorems

A table entry for the class P mod M (Table.lean) is a polynomial identity k/(P + Mj) = 1/x(j) + 1/y(j) + 1/z(j), with x, y, z ∈ ℤ[j] of degree ≤ 2 and positive coefficients. Two facts explain which classes such identities can cover.

**Remark 4.6 (Schinzel's obstruction for 4 | k).** Schinzel proved that 4/(at + b) = 1/F₁(t) + 1/F₂(t) + 1/F₃(t) has no solution in integer polynomials with positive leading coefficients when b is a quadratic residue mod a [Sc00]. The same holds for **every k ≡ 0 (mod 4)**. Indeed, an identity for k/(at + b) with k = 4j gives 4/(at + b) = 1/(jF₁) + 1/(jF₂) + 1/(jF₃). The data shows the contrast: with depth ≤ 300 and M = mcm(k, 840), no square class is covered for k = 4, 8, 12, 16, 20, 24, 28, while for every k ≢ 0 (mod 4) tested (5 ≤ k ≤ 23) most square classes are covered.

**Proposition 4.7 (evaluation at j = 0).** If a table entry covers the class P mod M, then k/P is a sum of three unit fractions. Hence a class whose least residue P lies in {1} ∪ E(k) is never covered, for any M and any depth. Conversely, if P is prime and k/P is a sum of three unit fractions, the class P mod M is covered for every M divisible by a suitable M_P.
*Proof.* Put j = 0: all template values are positive, so the identity gives a representation of k/P. For the converse, take the Rav pair (u, v) of a representation with first denominator X = (P + r)/k. Since P is prime, u and v have the form d·P^e with d | X, which are the templates `dv d` and `dp d`. If M is divisible by k·r·d₁·d₂, the coefficients of j and j² vanish mod r. ∎

In the data, the classes that stay uncovered as the depth and the modulus grow are exactly these: 19 for k = 9; 37 for k = 11; 43, 61, 67, 181 for k = 10; 53, 61, 67, 79 for k = 13. They coincide with the sets E(k) of §6. A few further classes (41 and 137 for k = 9, 127 for k = 10, 163 for k = 13) were not resolved at the moduli tried (M ≤ 360 360).

**Corollary 4.8 (when can Stewart's theorem generalize?).** Suppose that for some M every n ≥ 2 with n ≢ 1 (mod M) is covered by table entries modulo M. Then 4 ∤ k (Remark 4.6, applied to a square class q² ≢ 1), and every element of E(k) is ≡ 1 (mod M) (Proposition 4.7). Among 4 ≤ k ≤ 16 this leaves only **k ∈ {5, 6, 7}**. For k = 5 this is Stewart's theorem (§7.4). For k = 6 and k = 7 the answer is Theorem 4.9.

**Theorem 4.9 (Stewart-type theorems for 6/n and 7/n).**
1. 6/n is a sum of three unit fractions for every n ≥ 2 with n ≢ 1 (mod 180).
2. 7/n is a sum of three unit fractions for every n ≥ 2 with n ≢ 1 (mod 210) and n ≢ 2 (mod 420).

*Proof.* A table mod 27 720 covers every class coprime to 27 720 except those ≡ 1 (mod L), with L = 180 for k = 6 and L = 210 for k = 7. For k = 6 this needs the quadratic templates of Table.lean; 120 classes stay open. For k = 7 the depth-≤ 3 table `Tab7_27720` already suffices. Now let n ≢ 1 (mod L). A product of primes ≡ 1 (mod L) is ≡ 1 (mod L), so n has a prime factor p ≢ 1 (mod L). If p ∤ 27 720, the table covers p. The primes 2, 3, 5, 7, 11 are checked directly. In both cases k/n follows from k/p by scaling the denominators. For k = 7 the prime 2 is the exception, since 7/2 > 3 is not a sum of three unit fractions. If 4 | n we use 7/4 = 1 + 1/2 + 1/4. If n = 2m with m odd, then m ≢ 1 (mod 210) unless n ≡ 2 (mod 420), and we induct on m. ∎

Lean: `StewartSmall.six` and `StewartSmall.seven`, standard axioms only. The second exceptional class for k = 7 cannot be removed by identities: its least residue is 2, and 7/2 has no representation, so Proposition 4.7 applies. Its members are representable individually, e.g. every n ≤ 10⁷ by §7.1. The moduli 180 and 210 are much smaller than Stewart's 278 460 for k = 5. We have not found either statement in the literature, but they are elementary consequences of the tables and may be known.

**Observation 4.10 (Stewart's modulus is rediscovered; k = 6, 7 do not improve).** A *covering tree* (`Tree.lean`) refines an uncovered class c mod M into the classes c + Mi mod MQ (i < Q), to any depth. A single checker, proved sound once in Lean, handles a whole tree. We refined every uncovered class by Q = 13, 17, 19, 23 in turn. The table gives the number of classes still open and the gcd of c − 1 over them (`stewart_hier.py`, `gentree.py`).

| k | open at the start | open after ×13, ×17, ×19, ×23 | gcd of c − 1 over open classes |
|---|---|---|---|
| 5 | 2 (mod 2520) | 2, 2, 10, 29 | 278 460 = 4·9·5·7·13·17 |
| 6 | 9 (mod 27 720) | 30, 91, 656, 4 493 | 180 |
| 7 | 22 (mod 27 720) | 74, 230, 792, 2 910 | 210 |

For k = 5 the procedure finds Stewart's modulus by itself: every open class is ≡ 1 (mod 278 460). The tree `Tree5.cover` re-proves Stewart's covering in this form, with 5 refinement nodes and a kernel check of 50 s.

For k = 6 and 7 the open classes multiply by about 3 per prime. They lie in no class finer than 1 mod 180 (resp. 210). The following variants all behave the same way:
* refining by 2, 3, 5, 7 instead;
* choosing Q separately for each class, to minimize the number of open sub-classes;
* a ten-times larger bound on the shift;
* adding the family x = nt (k/n − 1/(nt) = (kt − 1)/(nt)), which covers prime n with x divisible by n;
* for k = 7, excluding only n ≡ 1 mod 420, 630 or 2310.

The reason appears to be local. A new prime q in the modulus helps only for a few residues of n mod q: tabulated by the index of n mod q (q = 29, 31, 43), the open classes show no character pattern, only a few helped residues per q. So the open fraction falls more slowly than the number of sub-classes grows. This is evidence, not a proof, that Theorem 4.9 cannot be strengthened with identities of this kind.

## 5. Beyond depth 0: local–global independence

Let F_t be the event that depth t fails, i.e. that k/p − 1/(x₀ + t) is not a sum of two unit fractions. For k = 4 and primes below 10⁶, the events F_t are **strongly positively correlated**:

| T | 2 | 3 | 4 | 5 | 6 | 7 |
|---|---|---|---|---|---|---|
| P(depth ≥ T), observed ÷ product of marginals | 2.6 | 5.5 | 16 | 42 | 46 | 121 |

This is Mordell's obstruction showing up dynamically: a prime that is a square modulo many small numbers fails at many depths. Now condition on the local profile of p, meaning p mod 8 and the Legendre symbols (p/q) for small q, and recompute within each profile:

| conditioning on (p/q) for q ∈ | T = 4 | T = 5 | T = 6 | T = 7 |
|---|---|---|---|---|
| nothing | 16 | 42 | 46 | 121 |
| {3} | 2.7 | 2.3 | 3.9 | 4.6 |
| {3, 5, 7} | 1.12 | 1.04 | 1.20 | 1.21 |
| {3, 5, 7, 11, 13} | 0.93 | 0.88 | 0.99 | 0.94 |

**Exact computation to 10¹⁰.** A Rust implementation (`fastdepth/`) computes d₄(p) exactly for all 455 052 506 primes 13 ≤ p ≤ 10¹⁰, using Proposition 4.1 at depth 0 and Rav's criterion on residue sets mod a at depth t ≥ 1. It agrees with the Python solver on every prime below 10⁶ and runs in 9 minutes.

| depth | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11–15 | 16–20 | 26 |
|---|---|---|---|---|---|---|---|---|---|---|---|---|---|---|
| primes ≤ 10¹⁰ | 434 743 767 | 16 951 625 | 2 325 588 | 487 889 | 322 871 | 150 828 | 27 000 | 30 222 | 4 775 | 4 307 | 1 131 | 2 419 | 83 | 1 |

* The record depths are 1, 2, 5, 7, 14, 26, attained at p = 73, 1129, 1201, 21169, 118801, 8803369.
* **No prime between 8.8·10⁶ and 10¹⁰ exceeds depth 20.** So every prime p ≤ 10¹⁰ has a solution with first denominator at most ⌈p/4⌉ + 26, which independently confirms Erdős–Straus up to 10¹⁰.
* The record holder p = 8 803 369 is a quadratic residue modulo **every** prime from 3 to 37, i.e. it is pseudosquare-like. The twelve deepest primes all begin with residue runs of length at least 5.

**Which local conditions are forced.** Over all failures at depths t < d₄(p) for p ≤ 4·10⁸, and primes q | 4t + 3 with q ∤ x_t:
* for q = 3, 5, 7 the prime p is **always** a quadratic residue mod q (over 1.2·10⁶ cases);
* for q = 11, 19 and 43, about 9 %, 22 % and 37 % of the cases are non-residues.

So failure forces quadratic-residue conditions exactly at the primes of Mordell's modulus 840 and nowhere else, which matches Theorem 4.5.

**A second, dual family of solutions.** The depth uses solutions with p ∤ x ("type II"). Solutions with p | x ("type I") have the form x = pa with p | 4a − 1. Writing m = 3 + 4s and a = (mp + 1)/4 gives 4/p = 1/(pa) + m/a, and by Rav's criterion a representation exists iff a has divisors u, v with m | u + v.

The two families test **different integers**: p(p + r)/4 for type II and (rp + 1)/4 for type I. Let the *type-I depth* be the least s that works, and the *combined depth* D(p) = min(type II, type I).
* For p ≤ 4·10⁸, the combined depth is at most **14**, against 26 for type II alone. The type-II record p = 8 803 369 has type-I depth 3, and only p = 118 801 is deep in both families (14 and 19).
* The failures of the two families are **positively correlated**. Among primes of type-II depth ≥ 10, P(type I ≥ 4) = 0.18, against 0.069 for a random prime in the square classes mod 840. This is the same local–global effect as in Conjecture 5.1: the quadratic profile of p hurts both families.

**The least quadratic non-residue does not control the depth.** Group the primes by their least odd prime non-residue q = n(p). For q ∈ {5, 7} the depth is at most 1, which is Theorem 4.5. For q = 11, depth 17 already occurs (p = 332 709 841), while q = 41 gives the record 26. So a reduction of Erdős–Straus to bounds on n(p), such as n(p) ≪ (log p)² under GRH, would have to use the **whole** quadratic profile of p, not just its first non-residue.

**Conjecture 5.1 (local–global independence).** Conditionally on p mod 8 and on the quadratic characters of p at the primes q ≤ Q, the failure events F₀, …, F_{T−1} are asymptotically independent as Q → ∞.

**Supporting observation.** The average length of the initial run of quadratic residues (p a residue mod 3, 5, 7, … consecutively) grows with depth:

| depth | 0 | 1 | 2 | 3 | 4 | 5 | ≥ 6 |
|---|---|---|---|---|---|---|---|
| k = 4 | 0.91 | 1.84 | 3.53 | 4.68 | 4.73 | 4.96 | 5.13 |
| k = 5 | 0.92 | 3.17 | 3.35 | 4.14 | – | 5.00 | – |

The three largest records for k = 4 (1201, 21169, 118801) and the largest records for k = 5 and k = 7 (109621, 368551) are all residues modulo 3, 5 and 7. For example, 118 801 has depth 14 for k = 4 and residue pattern + + + + at 3, 5, 7, 11.

**Threshold law (empirical, with a heuristic explanation).** Let t_q be the least t ≥ 0 with q | 4t + 3. Among the primes p ≤ 4·10⁸ of positive depth, the fraction that are quadratic non-residues mod q is close to 1/2 for depths ≤ t_q. It drops sharply once the depth exceeds t_q:

| q | q mod 4 | t_q | non-residues, depth in [t_q−2, t_q] | non-residues, depth in [t_q+1, t_q+3] |
|---|---|---|---|---|
| 11 | 3 | 2 | 0.468 (n = 968 398) | 0.089 (n = 56 951) |
| 19 | 3 | 4 | 0.493 (n = 170 178) | 0.220 (n = 14 455) |
| 23 | 3 | 5 | 0.517 (n = 56 951) | 0.034 (n = 4 503) |
| 31 | 3 | 7 | 0.506 (n = 14 455) | 0.115 (n = 791) |
| 43 | 3 | 10 | 0.479 (n = 791) | 0.360 (n = 225) |
| 47 | 3 | 11 | 0.585 (n = 629) | 0.128 (n = 78) |

Primes with large t_q show no bias up to the depths observed, even though they are small: for q = 37, 53, 61, 73 the fraction stays within 0.46–0.51 at every depth up to 12.

*Heuristic.* For q ≡ 3 (mod 4) we have t_q = (q − 3)/4 and r_{t_q} = q. Since 4x ≡ p (mod q), x has the same quadratic character as p. Suppose p is a residue and x = x_{t_q} is prime. Then the divisors 1, p, x, px are all residues, and −1 is not, so no two of them satisfy u + v ≡ 0 (mod q). This is the configuration of Theorem 3.1(2) at depth t_q, and depth t_q fails for every such p. If p is a non-residue, only a few residue classes fail. So the primes surviving past depth t_q are biased toward (p/q) = +1.

For q ≡ 1 (mod 4) a second mechanism acts earlier. If p ≡ −(4t + 3) (mod q), then q | x_t, and the divisor q can complete a pair mod r_t. Only these classes are depleted: for q = 13 and 17 the depleted residues at each depth are always among the classes −(4t + 3) mod q with t below the depth. For example, at depths 7–9 for q = 17 they are 6, 7, 10, 11, 14, all of the form −(4t + 3) with t < 7.

So both mechanisms are instances of the shape criterion (Theorem 3.1) applied at depth t. The only genuinely random input is the factorization of the large part of x_t. This is the structure that a depth-t version of Theorem 3.1 (open direction 3 in §8) would make precise.

**Theorem 5.2 (deep failures are rare).** For every T ≥ 1,

<p align="center">#{ <i>p</i> ≤ <i>N</i> : <i>d</i><sub>4</sub>(<i>p</i>) ≥ <i>T</i> } &nbsp;≪<sub><i>T</i></sub>&nbsp; <i>N</i> / (log <i>N</i>)<sup>κ<sub><i>T</i></sub></sup>, &nbsp;&nbsp; κ<sub><i>T</i></sub> = 1 + Σ<sub>0≤<i>t</i>&lt;<i>T</i></sub> 1/φ(4<i>t</i> + 3).</p>

Since Σ 1/φ(n) over n ≡ 3 (mod 4) diverges, κ_T → ∞. **Hence for every A > 0 there is a T(A) such that #{p ≤ N : d₄(p) ≥ T(A)} ≪ N/(log N)^A.**

*Proof.* Write n = x₀ = (p + 3)/4 and, for t ≥ 0, x_t = n + t and r_t = 4x_t − p = 3 + 4t. Then 4/p = 1/x_t + r_t/(p·x_t).
* If a prime q divides x_t and q ≡ −1 (mod r_t), Rav's criterion (⇐) with u = 1, v = q (both divide p·x_t, and r_t | u + v) gives a representation at depth t. This direction needs no reduction to lowest terms.
* So d₄(p) ≥ T implies that, for every t < T, n + t has no prime factor q ≡ −1 (mod r_t).
* Hence for each prime q ∤ 6·∏_{t<T} r_t with q > 4T, the integer n avoids the residue classes 3·4⁻¹ (because 4n − 3 = p is prime) and −t mod q for every t < T with q ≡ −1 (mod r_t). These classes are distinct, so their number ω(q) satisfies Σ_{q≤w} ω(q) log q / q = κ_T log w + O_T(1), by the prime number theorem in progressions.
* Selberg's upper-bound sieve in fixed dimension κ_T, sifting n ≤ N/4 up to z = N^{1/10}, gives ≪_T N ∏_{q<z}(1 − ω(q)/q) ≍_T N/(log N)^{κ_T}. ∎

**Theorem 5.3 (more forbidden classes).** For every T ≥ 1,

<p align="center">#{ <i>p</i> ≤ <i>N</i> : <i>d</i><sub>4</sub>(<i>p</i>) ≥ <i>T</i> } &nbsp;≪<sub><i>T</i></sub>&nbsp; <i>N</i> / (log <i>N</i>)<sup>κ*<sub><i>T</i></sub></sup>, &nbsp;&nbsp; κ*<sub><i>T</i></sub> = 3/2 + Σ<sub>1≤<i>t</i>&lt;<i>T</i></sub> 2/φ(4<i>t</i> + 3).</p>

*Proof.* Keep the notation of Theorem 5.2 and write c for the class of p mod r_t. Since 4x_t = p + r_t, we have x_t ≡ p·4⁻¹ (mod r_t).
* Let q be a prime factor of x_t with q ≡ −a·b⁻¹ (mod r_t), for some a ∈ {1, p, x_t, p·x_t} and b ∈ {1, p}. Then u = q·b and v = a both divide p·x_t, and r_t | u + v. So depth t succeeds, by Rav's criterion (⇐).
* Hence x_t has no prime factor in the set F_t(c) = {−a b⁻¹} of residue classes mod r_t, which depends only on c.
* If {1, p, x_t, p x_t} already contains a pair summing to 0 mod r_t, then every prime of the class has depth ≤ t. Call such a class *won*.
* For a class c that is not won at any step, the sieve of Theorem 5.2 runs with ω(q) = 1 + #{t < T : q mod r_t ∈ F_t(c)}, so its dimension is 1 + Σ_t |F_t(c)|/φ(r_t).
* F_t(c) always contains −1 (take a = b) and −4⁻¹ (take a = x_t, b = p, using x_t ≡ p·4⁻¹). These are distinct unless r_t | 3, so |F_t(c)| ≥ 2 for every t ≥ 1 and every c, and |F_t(c)| ≥ 1 for t = 0. The bound is attained at c ≡ 1, where F_t = {−1, −4⁻¹}; `kappa_star.py` confirms that 2 is the minimum for t ≤ 29.
* Summing over the finitely many classes c gives the bound. ∎

For example, κ*₄ = 2.28 against κ₄ = 1.89 in Theorem 5.2.

**The data: each step costs (log N)^{−1/2}.** Write C(N, T) = #{13 ≤ p ≤ N : d₄(p) ≥ T}, using all primes up to 10¹⁰ (`patterns_scaling.py`). The slope of log(C/π(N)) against log log N, fitted over N = 10⁶, 3·10⁶, …, 10¹⁰, is:

| T | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 9 | 11 |
|---|---|---|---|---|---|---|---|---|---|
| measured | −0.51 | −1.04 | −1.57 | −2.08 | −2.53 | −2.93 | −3.36 | −4.09 | −4.89 |
| −T/2 | −0.5 | −1 | −1.5 | −2 | −2.5 | −3 | −3.5 | −4.5 | −5.5 |
| Theorem 5.3, −(κ*_T − 1) | −0.5 | −0.83 | −1.03 | −1.28 | −1.39 | −1.49 | −1.60 | −1.75 | −1.88 |

For T = 1 the measured exponent matches Theorem 4.2. Up to T = 6 it matches T/2 to within 3 %. The sieve bounds, Theorem 5.2 and Theorem 5.3, are far from sharp for T ≥ 2.

**Conjecture 5.4 (half-dimensional law).** For each fixed T, #{p ≤ N : d₄(p) ≥ T} ≍_T N/(log N)^{1+T/2}.

*Heuristic.* Depth t fails only if no two divisors of p·x_t satisfy u ≡ −v (mod r_t). When x_t has many prime factors, their residues generate a subgroup G of (ℤ/r_t)^×, and failure requires −1 ∉ G. For k = 4 every r_t ≡ 3 (mod 4), so −1 is not a square mod r_t. The kernel of a quadratic character χ mod r_t with χ(−1) = −1 then has index 2 and avoids −1, and it is the largest subgroup that does. So the prime factors of x_t are confined to half of the classes, and each step is a half-dimensional sieve condition. The threshold law above is the special case r_t = q.

**Which steps are hard (empirical).** Let f_t = C(N, t+1)/C(N, t) be the probability of failing at step t, given depth ≥ t (`patterns_fresh.py`). Call a step *old* if r_t has a prime factor q ≡ 3 (mod 4) that already divides an earlier shift; otherwise call it *fresh*. At an old step the character mod q is inherited: survivors already satisfy the condition on p, and only the condition on the factors of x_t is new. At N = 10¹⁰:

| t | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 | 13 | 14 | 15 | 16 |
|---|---|---|---|---|---|---|---|---|---|---|---|---|---|---|---|---|
| r_t | 7 | 11 | 15 | 19 | 23 | 27 | 31 | 35 | 39 | 43 | 47 | 51 | 55 | 59 | 63 | 67 |
| type | fresh | fresh | old | fresh | fresh | old | fresh | old | old | fresh | fresh | old | old | fresh | old | fresh |
| f_t | 0.17 | 0.31 | 0.53 | 0.41 | 0.32 | 0.61 | 0.30 | 0.62 | 0.46 | 0.69 | 0.34 | 0.72 | 0.56 | 0.42 | 0.60 | 0.79 |

* Old steps fail with probability 0.46–0.72 and fresh steps with 0.17–0.42, with two exceptions, r = 43 and r = 67. This explains why the depth histogram is not monotone (more primes of depth 7 than of depth 6, of depth 11 than 10, of depth 17 than 16): r₆ = 27, r₁₀ = 43 and r₁₆ = 67 are hard steps, followed by easy fresh steps r₇ = 31, r₁₁ = 47 and r₁₇ = 71.
* The classification is stable: the same pattern holds at N = 10⁸ and 10⁹.

*The two exceptions.* At a fresh step r = 31 or 47, survivors with (p/r) = −1 almost always pass (failure 0.07 and 0.06), while survivors with (p/r) = +1 fail about half the time. At r = 43 and r = 67, non-residues also fail often (0.56 and 0.77). The cheapest certificates for non-residue p at r = 31 and 47 use small prime factors of x_t that are *quadratic residues* mod r: 2, 5, 7 for r = 31 and 2, 3, 7 for r = 47, in about 90 % of a sample of 400. For r = 43 and r = 67, every prime up to 7 (respectively up to 13) is a non-residue. This is the Heegner property of 43 and 67: small primes are inert in ℚ(√−r). So the cheap certificates do not exist, and the step stays hard for every p. Among fresh steps, those where 0 of the primes 2, 3, 5, 7 are residues mod r fail with probability 0.69–0.79; those where 2 or 3 of them are residues fail with probability 0.30–0.42.

*Test at depth 0 (`patterns_heegner.py`).* For k = r + 1 and p ≡ 1 (mod k) the depth-0 shift is r itself, so Heegner shifts can be tested directly, including r = 163. On all such primes p ≤ 2·10⁸, Heegner shifts are **easier** than their neighbours: failure 0.38 at r = 43 against 0.50 at r = 47, and 0.64 at r = 163 against 0.75 at r = 167. So hardness is not a property of r alone. Restricted to primes p that are residues mod 3, 5, 7 and 11, which is the profile of deep survivors (threshold law), the effect reappears:

| r | 43 | 47 | 67 | 71 | 79 | 163 | 167 | 179 |
|---|---|---|---|---|---|---|---|---|
| Heegner | yes | no | yes | no | no | yes | no | no |
| failure | 0.643 | 0.593 | 0.758 | 0.627 | 0.746 | 0.886 | 0.801 | 0.804 |

So the effect is an interaction. For primes that are residues mod the small primes, a shift r is hard when the small primes are non-residues mod r, and the Heegner numbers are the extreme case. The comparison is not perfectly monotone: r = 19, a Heegner number, is easy (0.36), and r = 79, where 3 and 7 are non-residues, is nearly as hard as a Heegner shift. The unrestricted comparison is also confounded, because p ≡ 1 (mod k) forces residues at the prime factors of k, which differ between neighbouring k.


*The same heuristic for other k (partial support only).* It predicts that a step with shift r costs (log N)^{−δ(r)}, where δ(r) = 1 − |G_max|/φ(r) and G_max is the largest subgroup of (ℤ/r)^× not containing −1. For instance δ = 1/2 when −1 is a non-square mod r, but δ(5) = δ(13) = 3/4 and δ(17) = 15/16. Exponents of the depth-0 exceptional set, fitted for p ≤ 2·10⁸ (`patterns_delta.py`):

| k, class | r | δ(r) predicted | measured |
|---|---|---|---|
| 4, p ≡ 1 | 3 | 0.50 | 0.50 |
| 8, p ≡ 3 | 5 | 0.75 | 0.74 |
| 18, p ≡ 1 | 17 | 0.94 | 0.90 |
| 8, p ≡ 1 | 7 | 0.50 | 0.60 |
| 10, p ≡ 1 | 9 | 0.50 | 0.67 |
| 6, p ≡ 1 | 5 | 0.75 | 0.86 |
| 14, p ≡ 1 | 13 | 0.75 | 0.97 |

The ordering is right: shifts with −1 a square mod r give steeper decay. Three cases agree closely. The others are off by up to 0.2, and the same r = 5 gives different values for k = 6 and k = 8, so at this height the exponent is not a function of r alone. A plausible reason is that the subgroup mechanism is asymptotic: it needs x to have many prime factors, while below 2·10⁸ a typical x has about log log N ≈ 3. We record the prediction as a heuristic, not a conjecture supported by the data.

*Comparison.* Vaughan's theorem bounds the full exceptional set (d₄ = ∞) by N exp(−c(log N)^{2/3}). Theorem 5.2 is about *finite* depth. Its implied constant depends on T, so it does not yet bound the depth of every prime. A version uniform in T up to T ≈ (log N)^{θ} would be a genuinely new step toward Conjecture 5.1.

**Consequence (heuristic).** The worst primes up to X behave like **pseudosquares**: primes that are residues modulo all small primes. Since a run of length ℓ has probability about 2^{−ℓ}, the maximal run among primes up to X is about log₂ X. Conjecture 5.1 then predicts max_{p≤X} d_4(p) = O(log X), consistent with the records 1, 2, 5, 7, 14 at p = 73, 1129, 1201, 21169, 118801. A proof of Conjecture 5.1 with any uniformity in T would give the Erdős–Straus conjecture for all p outside a set of density zero that is explicitly described by local data.

## 6. Exceptional sets of Schinzel's problem

Let E(k) = {n : k/n is not a sum of three unit fractions}. An exhaustive search over n < 3·10⁴, extended to primes up to 3·10⁵, gives:

| k | E(k) |
|---|---|
| 4–7 | ∅ |
| 8 | {11, 17, 131, 241} |
| 9 | {11, 19} |
| 10 | {11, 43, 61, 67, 181} |
| 11 | {37} |
| 13 | {14, 53, 61, 67, 79, 211, 281} |
| 14 | {17, 19, 29, 59, 257, 353, 841} |
| 12, 15, 16, 18, 20, 24 | larger sets, with maxima 12 241; 20 521; 83 449; 35 281; 90 001; at least 230 281 |

**Theorem 6.1.** 8/11 is not a sum of three unit fractions. *Machine-checked: `eight_eleven`.* The proof shows the smallest denominator satisfies 2 ≤ x ≤ 4 and the middle one y ≤ 8, then checks each remaining linear equation in z.

**Observation 6.2.** For k divisible by 4, or by 15, almost all large elements of E(k) are ≡ 1 (mod k), which by Theorem 3.1 is the hardest class. Prime k has far smaller exceptional sets than highly composite k.

## 7. Formal verification

Lean 4.36.0 with Mathlib; project `egyptlean/`, file `Egyptlean/Basic.lean`. The build is clean, there is no `sorry`, and each theorem depends only on the standard axioms `propext`, `Classical.choice` and `Quot.sound`.

| Lean name | Result |
|---|---|
| `rav_suff` | Theorem 2.1, direction (⇐) |
| `rav_nec` | Theorem 2.1, direction (⇒) |
| `three_of_rav` | Lemma 2.3 (bridge) |
| `five_div_prime` | Corollary 3.4, k = 5 |
| `seven_div_prime` | Corollary 3.4, k = 7 |
| `erdos_straus_depth0` | Proposition 4.1, k = 4, both directions |
| `mordell_sharp` | Theorem 4.5 |
| `eight_eleven` | Theorem 6.1 |


### 7.1 Formally verified finite results

A certified checker (`Checker.lean`, `NoRep.lean`) turns computations into Lean theorems:
* `okList k n L` checks a list of certificates (x, y, z). Its soundness theorem `rep_of_okList` gives k/m = 1/x + 1/y + 1/z for every m in the range covered.
* `noRep k n` scans the finite box n < kx ≤ 3n, x ≤ y, (kx − n)y ≤ 2nx, in which every sorted solution must lie. Its soundness theorem `not_rep_of_noRep` (proved for **all** k, n) gives the **non-existence** of any representation.
* The concrete instances are evaluated by the Lean kernel (`decide +kernel`). There is no `native_decide`, and every theorem below depends only on `propext`, `Classical.choice` and `Quot.sound`.

| Lean name | Statement |
|---|---|
| `ESHier.es_le_N` | **Erdős–Straus for every 2 ≤ n ≤ 10⁸** (§7.3) |
| `ESBig.es_le_N` | Erdős–Straus for every 2 ≤ n ≤ 10⁷ |
| `Certs4.all_rep` | Erdős–Straus for every 2 ≤ n ≤ 20 000 (direct certificates) |
| `Certs5.all_rep` | Sierpiński: the same for 5/n, 2 ≤ n ≤ 20 000 |
| `Exact8.exact_set` | for 9 ≤ n ≤ 3000: 8/n is representable **iff** n ∉ {11, 17, 131, 241} |
| `Exact9.exact_set` | for 10 ≤ n ≤ 3000: iff n ∉ {11, 19} |
| `Exact10.exact_set` | for 11 ≤ n ≤ 3000: iff n ∉ {11, 43, 61, 67, 181} |
| `Exact11.exact_set` | for 12 ≤ n ≤ 3000: iff n ≠ 37 |
| `Exact13.exact_set` | for 14 ≤ n ≤ 3000: iff n ∉ {14, 53, 61, 67, 79, 211, 281} |

The certificates are produced by `gencerts.py` and `genexact.py`. The ranges are limited only by compile time: 20 000 certificates take about 2 minutes.


**Theorems as compression of certificates.** `ESBig.es_le_N` combines the general theorems with the kernel.
* By `Egypt.es_upto` (in `Reduce.lean`), it is enough to treat a prime factor p of n: a representation of 4/p gives one of 4/(pm), by `rep_mul`.
* The primes 2, 3, 5, 7 are explicit. Every other prime outside the six square classes mod 840 is covered by `mordell_sharp`.
* Only the n ≤ N in the square classes need certificates, about N/140 of them. These are checked along the six progressions mod 840 by `okAP`.

For N = 10⁷ this takes 71 429 certificates instead of 10⁷, and the kernel checks them in about 4 minutes.

**The forced-certificate frontier.** `forced.py` decides, for every residue class of p mod M, whether a representation at depth ≤ T is forced by congruences alone. It uses only divisors of p·x_t that are determined by p mod M.
* **k = 4, M = 840, T = 1:** it recovers **exactly** Mordell's six square classes.
* **k = 4, M = 120 120 = 840·11·13, T ≤ 5:** 333 classes remain. All 180 square classes are among them, and no square class is ever covered, as Mordell's theorem requires. This is a falsification test the search passes. The other 153 remain uncovered even when the type-I family is added, so adding primes to the modulus does not enlarge the frontier for free.
* **k = 5 (Sierpiński):** the uncovered fraction of unit classes is 1.15 % at depth ≤ 1 (M = 720 720), 0.23 % at depth ≤ 2, and 0.073 % at depth ≤ 3 (M = 13 693 680). Unlike k = 4, the uncovered classes are **not** all squares, so Sierpiński's obstruction has a different shape from Mordell's.
* For every computed depth, every prime of larger depth found by brute force lies in an uncovered class, with **0 violations**.

**Why finite certificates cannot simply be extended.** A certificate whose divisors are forced by congruences of p (for example q | x_t ⇔ p ≡ −(4t+3) (mod q)) is a polynomial identity on a residue class. By Mordell's theorem such certificates can never cover the square classes mod 840, so Theorem 4.5 is already optimal for them. Every prime in a square class is solved by an *unforced* divisor, a prime factor of some x_t that happens to lie in a good class. A general proof must therefore show that among x₀, …, x_T some x_t has such a factor. That is a simultaneous sieve on T + 1 consecutive integers, the lower-bound counterpart of Theorem 5.2.

### 7.2 Sharp theorems from symbolic tables

`Table.lean` turns a congruence certificate into a theorem about a **whole residue class**, for any k and M. Write p = P + Mj and x = X + Qj, with kX = P + r and kQ = M. Then kx = p + r, so k/p = 1/x + r/(px).

A *template* is a divisor of px that is linear in j:
* 1, p, x;
* a fixed d with d | X and d | Q;
* dp;
* x/d.

If two templates u, v have r dividing both the constant term and the j-coefficient of u + v, then r | u + v for **every** j, and Rav's criterion gives a representation. The checker `chk` verifies a table with one entry per residue class mod M. Its soundness theorem `rep_of_chk` is proved once for all k and M: every n coprime to M whose class is not in the exceptional list E is representable. `TableReduce.lean` then reduces "every 2 ≤ n ≤ N" to the primes, the table, and explicit certificates for the classes in E (`genbig2.py`). The tables are produced by `tablegen.py`.

Kernel-checked results (standard axioms only):

| Lean name | Statement |
|---|---|
| `Tab4_840.sharp` | 4/n representable for n coprime to 840 outside the 6 square classes: an **independent proof** of Theorem 4.5 |
| `Tab5_2520.sharp` | 5/n representable for every n coprime to 2520 with n mod 2520 ∉ {1, 1261} (weaker than Stewart's theorem, §7.4) |
| `Tab5_27720.sharp` | the same mod 27 720, with 12 exceptional classes |
| `Tab6_27720.sharp`, `Tab7_27720.sharp` | the same for k = 6 (132 classes) and k = 7 (72 classes) |
| `StewartSmall.six`, `StewartSmall.seven` | **6/n representable for every n ≥ 2 with n ≢ 1 (mod 180); 7/n for every n ≥ 2 with n ≢ 1 (mod 210), n ≢ 2 (mod 420)** (Theorem 4.9) |
| `Tree5.cover`, `Tree6.cover` | covering trees (`Tree.lean`): Stewart's covering mod 278460 for k = 5, and the k = 6 table with exceptions ≡ 1 (mod 180) |
| `Big5.rep_le_N` | **Sierpiński: 5/n is a sum of three unit fractions for every 2 ≤ n ≤ 10⁸** |
| `Big6.rep_le_N` | 6/n for every 2 ≤ n ≤ 10⁷ |
| `Big7.rep_le_N` | 7/n for every 3 ≤ n ≤ 10⁷ (7/2 > 3 is impossible) |

By construction, the certificate used for a class in `Tab5_2520` has x = (n + r)/5 with r < 15, so x ∈ {x₀, x₀ + 1, x₀ + 2}. The Lean statement itself asserts only that a representation exists. **This is not new as a covering result:** Stewart (1964) proved that 5/n is representable for every n ≢ 1 (mod 278460), which is stronger. §7.4 reproduces his theorem in Lean.

**The shape of the obstruction.** For k = 4 the table generator recovers exactly Mordell's six square classes mod 840, with or without the x/d template and up to depth 3. For k = 5 the picture is different:
* the squares are **not** the obstruction: 17 of the 18 unit squares mod 2520 are covered, while 1261 (≡ 1 mod 315, ≡ 5 mod 8) is not a square and is not covered;
* when the modulus is refined by a new prime q ∈ {11, 13}, about 70 % of the lifts of an exceptional class survive, and the surviving residues mod q mix quadratic residues and non-residues.

So for k ≥ 5 the frontier of congruence certificates has no quadratic-character structure. This also explains why a single table reaches 10⁸ for Sierpiński but stops at Mordell's modulus for Erdős–Straus.

### 7.3 Hierarchical tables: Erdős–Straus to 10⁸

No template covers a square class mod 840. A square class can still be **refined**: modulo a further prime q, roughly half of its lifts are non-squares mod q, and these are usually covered at a larger shift r (for example r = 39 = 3·13 when q = 13).

`Table2.lean` provides two tools:
* `chkS`, a table along the progression e, e + M₁, e + 2M₁, …, with soundness theorem `rep_of_sub`. It refines one class mod M₁ to the modulus M₁Q.
* `okCls`, a single checker for certificates of every 2 ≤ n ≤ N in a list of classes, with soundness theorem `okCls_sound`. It avoids a case split over thousands of classes.

For M₁ = 840 and Q = 11·13·17:
* the six sub-tables (6 × 2431 entries, depth ≤ 40) leave **1745** exceptional classes mod 2 042 040;
* this is a density of 8.6·10⁻⁴ instead of 6/840 = 7.1·10⁻³, roughly 57 % surviving for each new prime.

The kernel-checked theorem `ESHier.es_le_N` states that **Erdős–Straus holds for every 2 ≤ n ≤ 10⁸**. It combines:
* `mordell_sharp`, for the non-square classes;
* the sub-tables, for the covered lifts of the square classes;
* 85 463 class-wise certificates, for the rest.

A consistency check is independent of Lean: of the 185 686 primes p ≤ 4·10⁸ with d₄(p) ≥ 2, the 147 078 that lie in covered classes all have exact depth (computed by the Rust engine) within the bound the table guarantees, with **0 exceptions**.

### 7.4 Stewart's theorem, kernel-checked, and Sierpiński to 10¹⁰

Stewart [St64] proved, by polynomial identities, that 5/n is a sum of three unit fractions for every n ≢ 1 (mod 278460), with 278460 = 4·9·5·7·13·17. He also verified the conjecture for all n ≤ 1 057 438 801. The table method reproduces this theorem.

The two exceptional classes of `Tab5_2520` are refined by 13·17 to the modulus 556 920, using `chkS`. With the linear templates and depth ≤ 300, six sub-classes remain:
* n ≡ 1 (mod 278460), Stewart's class, in two lifts;
* two more classes mod 278460, 98281 and 114661, in two lifts each.

These last four are covered by one **quadratic** template, p·(x/7), at shift r = 34: 34 divides 1 + p·x/7 identically in j. `Table.lean` therefore allows templates of degree 2 in j (`Tm.pxd`, with a third coefficient `Tm.ga` in the criterion). With it, the uncovered set is **exactly Stewart's class**.

Kernel-checked theorems (standard axioms only):
* `Stewart.stewart`: for every n ≥ 2 with n mod 278460 ≠ 1, 5/n is a sum of three unit fractions. The proof inducts on n through a prime factor, using the base table mod 2520, the two sub-tables, and explicit representations for the primes 2, 3, 5, 7, 13, 17.
* `Stewart.sierpinski_le_N`: **Sierpiński's conjecture holds for every 2 ≤ n ≤ 10¹⁰**. Only n ≡ 1 (mod 278460) need certificates: 35 912 of them, checked in 100 sub-classes mod 278460·100 by `okCls`.

As far as the sources consulted say, 10¹⁰ is beyond Stewart's computational bound. Larger computations, not formally verified, may exist.

## 8. Summary and open directions

**Proved.**
* An exact criterion for depth 0 (Theorem 3.1).
* An unconditional classification of the classes in which every prime has depth 0 (Corollary 3.2), in closed form for every k: r | k + 1, or r, k odd and r | 2k + 1 or r | 4k + 1 (Theorem 3.5, machine-checked for every k).
* The same for k = 5 and 7 in explicit form, together with Rav's criterion, the bridge lemma, the sharp Mordell theorem (Theorem 4.5) and 8/11 ∉ 3-term, all machine-checked.
* A general table-soundness theorem in Lean, valid for every k, turning congruence certificates (linear or quadratic in the class parameter) into theorems about whole residue classes (§7.2–7.4). With it, Stewart's 1964 theorem (5/n representable for n ≢ 1 mod 278460) is kernel-checked. Covering trees extend it to refinements of any depth, with one soundness proof (`Tree.lean`).
* Stewart-type theorems for 6/n (every n ≢ 1 mod 180) and 7/n (every n ≢ 1 mod 210, n ≢ 2 mod 420), kernel-checked (Theorem 4.9).
* Formally verified finite results (§7.1–7.4): **Erdős–Straus for all n ≤ 10⁸, Sierpiński for all n ≤ 10¹⁰**, 6/n for n ≤ 10⁷, 7/n for 3 ≤ n ≤ 10⁷, and the exact exceptional sets of Schinzel's problem for k = 8, 9, 10, 11, 13 on [k + 1, 3000].

**Proved, using standard sieve theorems as cited inputs.**
* Primes of depth ≥ T are ≪_T N/(log N)^{κ_T} with κ_T → ∞ (Theorem 5.2).
* A sharper exponent κ*_T = 3/2 + Σ_{1≤t<T} 2/φ(4t+3) (Theorem 5.3).
* E_k(N) ≍ N/(log N)^{3/2} for k = 4, 5, 7 (Theorem 4.2).
* Conjecture A holds unconditionally for k ∈ {4, 5, 7, 9}, and for 397 of the 840 hard classes with k ≤ 60 (Theorem 4.3, Corollary 4.4); 397 is the limit of the odd-character method.

**Observed and explained.** Schinzel's quadratic-residue obstruction extends to every k ≡ 0 (mod 4), and classes whose least residue is in E(k) can never be covered by identities. So a Stewart-type covering can exist only for k ∈ {5, 6, 7} among 4 ≤ k ≤ 16 (§4.6). For k = 6 and 7 we prove Stewart-type theorems with moduli 180 and 210 (Theorem 4.9). Refinement rediscovers Stewart's modulus 278 460 for k = 5 but finds no improvement for k = 6 or 7 (Observation 4.10).

**Proved assuming Dickson's conjecture.** The remaining hard classes contain infinitely many primes of positive depth (Corollary 3.3).

**Strongly supported by data.**
* The class-level prediction is exact for 27 values of k (and machine-checked for 5 ≤ k ≤ 30).
* An asymptotic E_k(N) ~ C_k · N/(log N)^{3/2}, beyond the order of magnitude proved in Theorem 4.2.
* Local–global independence across depths (Conjecture 5.1).
* The half-dimensional law #{p ≤ N : d₄(p) ≥ T} ≍_T N/(log N)^{1+T/2} (Conjecture 5.4; within 3 % for T ≤ 6 on all primes up to 10¹⁰).
* The threshold law: the bias toward (p/q) = +1 switches on when the depth exceeds t_q (§5).
* Old and fresh steps: the failure probability at step t roughly doubles when r_t inherits a character from an earlier shift; for primes that are residues mod the small primes, shifts r modulo which the small primes are non-residues (Heegner shifts 43, 67, 163) are hard (§5).

**Next steps.**
1. Cover the classes without an odd character, which needs a sieve of dimension at least 3/4 and a level of distribution beyond 1/2, or Dickson's conjecture itself.
2. Prove a weak form of Conjecture 5.1, for instance for T = 2, with a sieve whose level of distribution is controlled.
3. Extend the shape criterion to depth t, where r_t = r + kt and S_t is the set of primes dividing 2r_t, and use it to describe the primes of depth ≥ T explicitly.

---

### References

* [ET] C. Elsholtz, T. Tao, *Counting the number of solutions to the Erdős–Straus equation on unit fractions*, J. Aust. Math. Soc. 94 (2013). [arXiv:1107.1010](https://arxiv.org/abs/1107.1010)
* [I72] H. Iwaniec, *Primes of the type φ(x, y) + A where φ is a quadratic form*, Acta Arith. 21 (1972), 203–234. [EuDML](https://eudml.org/doc/205106)
* [JLL26] Y. Jiang, Y.-K. Lau, G. Lü, *An asymptotic formula for primes of the form u² + v² + 1*, arXiv:2611.12467 (2026). [arXiv](https://arxiv.org/abs/2611.12467)
* [Iw76] H. Iwaniec, *The half dimensional sieve*, Acta Arith. 29 (1976), 69–95.
* [FI10] J. Friedlander, H. Iwaniec, *Opera de Cribro*, AMS Colloquium Publications 57 (2010).
* [EP18] C. Elsholtz, S. Planitzer, *The number of solutions of the Erdős–Straus equation and sums of k unit fractions*. [arXiv:1805.02945](https://arxiv.org/abs/1805.02945)
* L. J. Mordell, *Diophantine Equations*, Academic Press (1969), §30.
* Y. Rav, *On the representation of rational numbers as a sum of a fixed number of unit fractions*, J. Reine Angew. Math. 222 (1966).
* R. C. Vaughan, *On a problem of Erdős, Straus and Schinzel*, Mathematika 17 (1970).
* [Sc00] A. Schinzel, *On sums of three unit fractions with polynomial denominators*, Funct. Approx. Comment. Math. 28 (2000), 187–194. The statement is cited from secondary sources (Bloom–Elsholtz, *Egyptian fractions*, Nieuw Arch. Wisk. 2022; Integers 26 (2026) A42). The original was not consulted.
* [St64] B. M. Stewart, *Theory of Numbers*, 2nd ed., Macmillan (1964). The covering mod 278460 and the bound 1 057 438 801 are cited here from secondary sources (K. Gong, *Egyptian Fractions*, UC Berkeley Math 196 notes, 1992; Prime Curios, entry 1057438801). The original was not consulted.

### Appendix: reproducibility

| file | purpose |
|---|---|
| `solver.py` | depth of every prime, writes `depth_k*.txt` |
| `exceptions.py`, `ext.py` | exhaustive search for E(k) |
| `predictor.py` | failing configurations; the comparison of §3.1 |
| `charcover.py` | odd-character configurations for Theorem 4.3 |
| `typeI.py` | type-I family and combined depth (§5) |
| `gencerts.py`, `genexact.py`, `genbig.py` | Lean certificate generators (§7.1) |
| `forced.py`, `forced2.py` | forced-certificate frontier (§7.1) |
| `genstewart.py` | Stewart's theorem and Sierpiński to 10¹⁰ (§7.4) |
| `gentree.py`, `stewart_hier.py` | covering trees (`Tree.lean`) and the refinement experiments of §4.6 |
| `genhier.py`, `certlib.py` | hierarchical tables and class-wise certificates (§7.3) |
| `tablegen.py`, `genbig2.py` | symbolic tables and certificates for sharp theorems (§7.2) |
| `depth_t.py`, `condind.py` | correlation and independence statistics of §5 |
| `fastdepth/main.rs` | exact d₄(p) for all p ≤ 10¹⁰ (Rust) |
| `certificates.txt` | explicit solutions for record primes, e.g. 4/118801 = 1/29715 + 1/59875704 + 1/84724121160 |
| `egyptlean/` | the Lean 4 + Mathlib formalization |
