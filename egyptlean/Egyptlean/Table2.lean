import Egyptlean.Table
import Egyptlean.Reduce

/-!
# Hierarchical tables and class-wise certificates

* `chkS`: a table along the progression c, c + s, c + 2s, … (a sub-table refining one class
  mod M₁ to the modulus M = M₁ Q, with stride s = M₁).  `rep_of_sub` is its soundness.
* `okCls`: certificates for every 2 ≤ n ≤ N in a list of classes mod M, one `okAP` list per
  class; `okCls_sound` turns it into representability of every such n.
-/

namespace Egypt

def chkS (k M s : ℕ) (E : List ℕ) : ℕ → List (Option (ℕ × Tm × Tm)) → Bool
  | _, [] => true
  | c, none :: t => (Nat.gcd c M != 1 || E.contains c) && chkS k M s E (c + s) t
  | c, some (r, a, b) :: t => okEntry k M c r a b && chkS k M s E (c + s) t

theorem chkS_sound (k M s : ℕ) (E : List ℕ) : ∀ (c : ℕ) (L : List (Option (ℕ × Tm × Tm))),
    chkS k M s E c L = true → ∀ i, i < L.length → Nat.gcd (c + s * i) M = 1 →
    c + s * i ∉ E → ∀ j, EgRep k (c + s * i + M * j) := by
  intro c L
  induction L generalizing c with
  | nil => intro _ i hi; simp at hi
  | cons e t ih =>
    intro h i hi hg hE j
    rcases i with _ | i
    · cases e with
      | none =>
        simp only [chkS, Bool.and_eq_true, Bool.or_eq_true, bne_iff_ne, ne_eq,
          List.contains_iff_mem] at h
        simp only [mul_zero, Nat.add_zero] at hg hE
        rcases h.1 with h1 | h1
        · exact absurd hg h1
        · exact absurd h1 hE
      | some v =>
        obtain ⟨r, a, b⟩ := v
        simp only [chkS, Bool.and_eq_true] at h
        simpa using okEntry_sound k M c r a b h.1 j
    · have h2 : chkS k M s E (c + s) t = true := by
        cases e with
        | none => simp only [chkS, Bool.and_eq_true] at h; exact h.2
        | some v => obtain ⟨r, a, b⟩ := v; simp only [chkS, Bool.and_eq_true] at h; exact h.2
      have e1 : c + s + s * i = c + s * (i + 1) := by ring
      have := ih (c + s) h2 i (by simp at hi; omega) (by rw [e1]; exact hg)
        (by rw [e1]; exact hE) j
      rwa [e1] at this

/-- Soundness of a sub-table refining the class e mod M₁ to the modulus M₁ Q. -/
theorem rep_of_sub (k M₁ Q : ℕ) (hQ : 0 < Q) (E : List ℕ) (e : ℕ)
    (L : List (Option (ℕ × Tm × Tm))) (h : chkS k (M₁ * Q) M₁ E e L = true) (hl : L.length = Q)
    (n : ℕ) (hn : Nat.Coprime n (M₁ * Q)) (he : n % M₁ = e) (hE : n % (M₁ * Q) ∉ E) :
    EgRep k n := by
  have hmod : n % (M₁ * Q) = e + M₁ * (n / M₁ % Q) := by rw [Nat.mod_mul, he]
  have hg : Nat.gcd (e + M₁ * (n / M₁ % Q)) (M₁ * Q) = 1 := by
    rw [← hmod, ← Nat.gcd_rec]
    exact hn.symm
  have := chkS_sound k (M₁ * Q) M₁ E e L h (n / M₁ % Q) (by rw [hl]; exact Nat.mod_lt _ hQ) hg
    (by rw [← hmod]; exact hE) (n / (M₁ * Q))
  rwa [← hmod, Nat.mod_add_div] at this

/-- Certificates per class: for class c the list starts at s = c (or c + M when c < 2) and
must reach every n ≤ N of the class. -/
def okCls (k M N : ℕ) : List (ℕ × List (ℕ × ℕ × ℕ)) → Bool
  | [] => true
  | (c, C) :: t =>
    okAP k M (if c < 2 then c + M else c) C &&
      (decide (N < (if c < 2 then c + M else c)) ||
        C.length == (N - (if c < 2 then c + M else c)) / M + 1) &&
      okCls k M N t

theorem okCls_append (k M N : ℕ) (A B : List (ℕ × List (ℕ × ℕ × ℕ))) :
    okCls k M N (A ++ B) = (okCls k M N A && okCls k M N B) := by
  induction A with
  | nil => simp [okCls]
  | cons a t ih =>
    obtain ⟨c, C⟩ := a
    simp only [List.cons_append, okCls, ih, Bool.and_assoc]

theorem okCls_sound (k M N : ℕ) (hM : 0 < M) : ∀ L : List (ℕ × List (ℕ × ℕ × ℕ)),
    okCls k M N L = true → ∀ n, 2 ≤ n → n ≤ N → n % M ∈ L.map Prod.fst → EgRep k n := by
  intro L
  induction L with
  | nil => intro _ n _ _ h; simp at h
  | cons a t ih =>
    obtain ⟨c, C⟩ := a
    intro h n h2 hN hmem
    simp only [okCls, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, beq_iff_eq] at h
    obtain ⟨⟨hap, hlen⟩, ht⟩ := h
    simp only [List.map_cons, List.mem_cons] at hmem
    rcases hmem with hc | hmem
    · -- n is in class c
      have hdecomp : c + M * (n / M) = n := by rw [← hc]; exact Nat.mod_add_div n M
      have hcn : c ≤ n := by rw [← hc]; exact Nat.mod_le n M
      by_cases hc2 : c < 2
      · simp only [hc2, if_true] at hap hlen
        have hq : 1 ≤ n / M := by
          rcases Nat.eq_zero_or_pos (n / M) with h0 | h0
          · rw [h0, mul_zero, Nat.add_zero] at hdecomp; omega
          · exact h0
        have hsN : c + M ≤ N := by
          have : M ≤ M * (n / M) := Nat.le_mul_of_pos_right M hq
          omega
        rcases hlen with hlt | hlen
        · omega
        · have hi : n / M - 1 < C.length := by
            rw [hlen, Nat.lt_succ_iff, Nat.le_div_iff_mul_le hM]
            have e1 : (n / M - 1) * M = M * (n / M) - M := by
              rw [Nat.sub_mul, one_mul, mul_comm]
            omega
          have := rep_of_okAP k M (c + M) C hap (n / M - 1) hi
          have e2 : c + M + M * (n / M - 1) = n := by
            have : M * (n / M - 1) = M * (n / M) - M := by
              rw [Nat.mul_sub, mul_one]
            have : M ≤ M * (n / M) := Nat.le_mul_of_pos_right M hq
            omega
          rwa [e2] at this
      · simp only [hc2, if_false] at hap hlen
        rcases hlen with hlt | hlen
        · omega
        · have hi : n / M < C.length := by
            rw [hlen, Nat.lt_succ_iff, Nat.le_div_iff_mul_le hM, mul_comm]
            omega
          have := rep_of_okAP k M c C hap (n / M) hi
          rwa [hdecomp] at this
    · exact ih ht n h2 hN hmem

end Egypt
