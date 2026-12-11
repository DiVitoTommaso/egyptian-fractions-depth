import Egyptlean.Reduce
import Egyptlean.Table

/-!
# From a sharp table to "k/n is representable for every 2 ≤ n ≤ N"

Every n ≥ 2 has a prime factor p, and `rep_mul` lifts a representation of k/p to k/n.
Primes dividing M are handled by `small`; primes coprime to M outside the exceptional
classes by the checked table (`rep_of_chk`); the exceptional classes up to N by
explicit certificates (`hexc`).
-/

namespace Egypt

theorem upto_of_table (k M N : ℕ) (hM : 0 < M) (E : List ℕ) (L : List (Option (ℕ × Tm × Tm)))
    (h : chk k M E 0 L = true) (hl : L.length = M)
    (small : ∀ p, p.Prime → ¬ Nat.Coprime p M → EgRep k p)
    (hexc : ∀ n, 2 ≤ n → n ≤ N → n % M ∈ E → EgRep k n) :
    ∀ n, 2 ≤ n → n ≤ N → EgRep k n := by
  intro n h2 hN
  obtain ⟨p, hp, hpn⟩ := Nat.exists_prime_and_dvd (by omega : n ≠ 1)
  obtain ⟨m, rfl⟩ := hpn
  have hm : 0 < m := by
    rcases Nat.eq_zero_or_pos m with h0 | h0
    · subst h0; omega
    · exact h0
  have hpN : p ≤ N := le_trans (Nat.le_mul_of_pos_right p hm) hN
  apply rep_mul k p m hm
  by_cases hc : Nat.Coprime p M
  · by_cases hE : p % M ∈ E
    · exact hexc p hp.two_le hpN hE
    · exact rep_of_chk k M hM E L h hl p hc hE
  · exact small p hp hc

/-- Variant for k ≥ 7, where k/2 > 3 is not representable: n ≥ 3, the prime 2 is replaced by 4. -/
theorem upto_of_table_odd (k M N : ℕ) (hM : 0 < M) (E : List ℕ)
    (L : List (Option (ℕ × Tm × Tm))) (h : chk k M E 0 L = true) (hl : L.length = M)
    (small : ∀ p, p.Prime → p ≠ 2 → ¬ Nat.Coprime p M → EgRep k p) (h4 : EgRep k 4)
    (hexc : ∀ n, 2 ≤ n → n ≤ N → n % M ∈ E → EgRep k n) :
    ∀ n, 3 ≤ n → n ≤ N → EgRep k n := by
  -- every n ≥ 3 has an odd prime factor or is divisible by 4
  have key : ∀ n, 3 ≤ n → (∃ p, p.Prime ∧ p ≠ 2 ∧ p ∣ n) ∨ 4 ∣ n := by
    intro n hn
    rcases Nat.even_or_odd n with ⟨m, hm⟩ | hodd
    · rcases Nat.even_or_odd m with ⟨l, hl⟩ | hmo
      · right; exact ⟨l, by omega⟩
      · left
        obtain ⟨p, hp, hpm⟩ := Nat.exists_prime_and_dvd (by obtain ⟨t, ht⟩ := hmo; omega : m ≠ 1)
        refine ⟨p, hp, ?_, Dvd.dvd.mul_left hpm 2 |>.trans (by rw [hm]; exact ⟨1, by ring⟩)⟩
        rintro rfl
        obtain ⟨t, ht⟩ := hmo
        omega
    · left
      obtain ⟨p, hp, hpn⟩ := Nat.exists_prime_and_dvd (by omega : n ≠ 1)
      refine ⟨p, hp, ?_, hpn⟩
      rintro rfl
      obtain ⟨t, ht⟩ := hodd
      omega
  intro n h3 hN
  rcases key n h3 with ⟨p, hp, hp2, m, rfl⟩ | ⟨m, rfl⟩
  · have hm : 0 < m := by
      rcases Nat.eq_zero_or_pos m with h0 | h0
      · subst h0; omega
      · exact h0
    have hpN : p ≤ N := le_trans (Nat.le_mul_of_pos_right p hm) hN
    apply rep_mul k p m hm
    by_cases hc : Nat.Coprime p M
    · by_cases hE : p % M ∈ E
      · exact hexc p hp.two_le hpN hE
      · exact rep_of_chk k M hM E L h hl p hc hE
    · exact small p hp hp2 hc
  · have hm : 0 < m := by
      rcases Nat.eq_zero_or_pos m with h0 | h0
      · subst h0; omega
      · exact h0
    exact rep_mul k 4 m hm h4

end Egypt
