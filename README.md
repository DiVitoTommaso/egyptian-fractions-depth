# The arithmetic of depth in Egyptian-fraction problems

Research on the equation **k/p = 1/x + 1/y + 1/z**: the Erdős–Straus (k = 4), Sierpiński (k = 5) and Schinzel conjectures.
None of these conjectures is solved here. The repository contains new partial results, machine-checked proofs and large-scale computations.

📄 **Paper:** [`PAPER.pdf`](PAPER.pdf) · source [`PAPER.md`](PAPER.md)

## Main results

- **Exact depth-0 criterion** (Theorem 3.1). Whether a prime has *depth 0* is decided by a finite, computable list of configurations. The predicted hard classes match the data exactly for all 27 values of k tested, and for 5 ≤ k ≤ 30 the easy/hard split is machine-checked.
- **Exact description of the Erdős–Straus depth-0 exceptions** (Proposition 4.1, machine-checked). A prime p ≡ 1 (mod 4) fails at the smallest first denominator x = (p+3)/4 **iff** p ≡ 1 (mod 3) and every prime factor of x is ≡ 1 (mod 3).
- **Order of magnitude** (Theorem 4.2). #{p ≤ N : depth ≥ 1} ≍ N/(log N)^{3/2} for k = 4, 5, 7. The proof combines Rav's criterion with Iwaniec's half-dimensional sieve.
- **Sharp Mordell theorem** (Theorem 4.5, machine-checked). Outside the six square classes mod 840, 4/p already has a solution with first denominator ⌈p/4⌉ or ⌈p/4⌉ + 1.
- **Deep failures are rare** (Theorem 5.2). For every A there is a T with #{p ≤ N : depth ≥ T} ≪ N/(log N)^A.
- **Computation.** Exact Erdős–Straus depths for all 455 million primes up to 10¹⁰. The maximum depth is 26, at p = 8 803 369, a pseudosquare-like prime.

## Formal verification (Lean 4 + Mathlib)

`egyptlean/Egyptlean/Basic.lean` contains no `sorry` and depends only on the standard axioms:
`rav_suff`, `rav_nec`, `three_of_rav`, `five_div_prime`, `seven_div_prime`, `erdos_straus_depth0`, `mordell_sharp`, `eight_eleven`.

There are also **certified finite results**, checked by the Lean kernel from computer-generated certificates (`Checker.lean`, `NoRep.lean`):
- `ESHier.es_le_N`: **Erdős–Straus for every 2 ≤ n ≤ 10⁸**. Sub-tables refine Mordell's square classes mod 840 to the modulus 840·11·13·17, and 85 463 kernel-checked certificates cover the remaining 1745 classes (`Table2.lean`, `genhier.py`).
- `ESBig.es_le_N`: Erdős–Straus for every 2 ≤ n ≤ 10⁷. The general theorem `mordell_sharp` covers every prime outside the 6 square classes mod 840; 71 429 kernel-checked certificates cover the rest.
- `shape_suff`, `shape_nec`: **Theorem 3.1 (shape criterion) for every k**, with the instance `depth73` (d₄(73) ≥ 1).
- `Depth0_<k>.class<c>` (k = 5…30): **Corollary 3.2 kernel-checked**. Every n in an easy class c mod k, coprime to a small modulus, has a representation with first denominator (n + r)/k, i.e. depth 0.
- `Classify.easy_classify`, `hard_opp`, `hard_odd`: **closed-form classification, every k** (Theorem 3.5). The class −r mod k is easy iff r | k+1, or r, k odd and r | 2k+1 or r | 4k+1. In the other classes, explicit families of primes have depth ≥ 1.
- `stewartk.py` (§4.6): Schinzel's obstruction extends to 4 | k, and classes whose least residue is in E(k) can never be covered by identities. So a Stewart-type covering can exist only for k ∈ {5, 6, 7} among k ≤ 16.
- `StewartSmall.lean` (Theorem 4.9, kernel-checked): 6/n is a sum of three unit fractions for every n ≥ 2 with n ≢ 1 (mod 180), and 7/n for every n ≥ 2 with n ≢ 1 (mod 210), n ≢ 2 (mod 420).
- `Tree.lean`, `gentree.py`, `stewart_hier.py` (§4.6): covering trees of any depth with one soundness proof; `Tree5.cover` re-proves Stewart's covering. Refinement rediscovers Stewart's modulus 278460 for k = 5 but finds no improvement of 180 / 210 for k = 6, 7.
- `HardClasses.k<k>_c<c>`: a kernel-checked prime of positive depth in each of the 175 hard classes (5 ≤ k ≤ 30). Together with `Depth0_<k>`, the easy/hard split of the classes mod k is fully machine-checked.
- `Stewart.stewart`: **Stewart's theorem (1964), kernel-checked**. 5/n is representable for every n ≥ 2 with n mod 278460 ≠ 1, with linear and quadratic congruence templates.
- `Stewart.sierpinski_le_N`: **Sierpiński for every 2 ≤ n ≤ 10¹⁰** (35 912 certificates for n ≡ 1 mod 278460).
- `Tab5_2520.sharp`: 5/n is representable for every n coprime to 2520 with n mod 2520 ∉ {1, 1261}; it comes from a symbolic table checked by the kernel (`Table.lean`, sound for every k).
- `Tab4_840.sharp`: an independent, table-based proof of the sharp Mordell theorem.
- `Big5.rep_le_N`: **Sierpiński for every 2 ≤ n ≤ 10⁸**. `Big6.rep_le_N`: 6/n for 2 ≤ n ≤ 10⁷. `Big7.rep_le_N`: 7/n for 3 ≤ n ≤ 10⁷.
- `Certs4.all_rep`: Erdős–Straus for every 2 ≤ n ≤ 20 000 (direct certificates).
- `Certs5.all_rep`: Sierpiński for every 2 ≤ n ≤ 20 000.
- `Exact8/9/10/11/13.exact_set`: the **exact** exceptional sets of Schinzel's problem on [k+1, 3000]. For example, 8/n is a sum of three unit fractions iff n ∉ {11, 17, 131, 241}.

```
cd egyptlean
lake exe cache get
lake build
```

## Code

| file | purpose |
|---|---|
| `solver.py` | depth of every prime for any k; writes `depth_k*.txt` |
| `predictor.py` | prime-shape criterion and comparison with the data |
| `charcover.py` | odd-character configurations (Theorem 4.3) |
| `exceptions.py`, `ext.py` | exceptional sets of Schinzel's problem |
| `depth_t.py`, `condind.py`, `characters.py`, `covering.py` | statistics for §5 |
| `fastdepth/main.rs` | exact d₄(p) for all p ≤ N, in Rust (`rustc -O main.rs`) |
| `render.py` | renders `PAPER.md` to HTML; the PDF is printed from that HTML |

`RESEARCH_LOG.md` is the earlier exploratory draft.
