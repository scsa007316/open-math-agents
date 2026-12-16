import OMAReductions.R_oeis_a218086_R1
import Mathlib
set_option maxRecDepth 100000 in
section

open OMA.S_oeis_a218086

theorem card_div_prime {m : ℕ} (hm : m.Prime) : m.divisors.card = 2 := by
  rw [Nat.Prime.divisors hm, Finset.card_pair hm.one_lt.ne]

theorem term_of {n k : ℕ}
    (h2 : (2 ^ k - 1).Prime ∨ 2 ^ k - 1 = 1) (h1 : (2 ^ n - 1).Prime := by norm_num) (hk : Nat.primeCounting n = k := by decide +kernel) : IsTerm n := by
  refine ⟨by rw [card_div_prime h1]; norm_num, by rw [card_div_prime h1]; norm_num, ?_, ?_⟩ <;>
  · rw [hk]
    rcases h2 with h2 | h2
    · rw [card_div_prime h2]; norm_num
    · rw [h2]; decide

theorem m127 : (2 ^ 127 - 1).Prime := by
  have := lucas_lehmer_sufficiency 127 (by norm_num) (by norm_num)
  simpa [mersenne] using this

theorem OMA.solution : OMA.R_oeis_a218086_R1.H2 := by
  intro n hn
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hn
  show IsTerm n
  rcases hn with rfl | rfl | rfl | rfl | rfl
  · exact term_of (k := 1) (Or.inr (by norm_num))
  · exact term_of (k := 2) (Or.inl (by norm_num))
  · exact term_of (k := 3) (Or.inl (by norm_num))
  · exact term_of (k := 7) (Or.inl (by norm_num))
  · exact term_of (k := 31) (Or.inl (by norm_num)) m127
