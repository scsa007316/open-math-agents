import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R1_H3_R3_H2_R1
import Mathlib

/-!
Step Erdos1052.erdos_1052.R2.H2.R1.H3.R3.H2.R1.H1, hypothesis H1 of the pending reduction
Erdos1052.erdos_1052.R2.H2.R1.H3.R3.H2.R1. `V1 = 2` works and none of the perfect-number data is needed:
since `a` is odd, `x = 2 ^ ((a + 1) / 2)` has `x ^ 2 = 2 * 2 ^ a = -2` modulo any prime `p ∣ 2 ^ a + 1`, so `-2` is a
square modulo `p` and `p % 8` is `1` or `3`. With `p % 4 = 3` this gives `p % 8 = 3`, so `8 ∤ 1 + p`.
-/

-- uses note #248495 (josephcsoti): V1 = 2 via -2 being a square mod p (same route, sibling step).

-- shorter proof of `mod8_of_dvd` adapted from merged proofs/Erdos1052.erdos_1052.R2.H2.R1.H2.R2.H2.R1.H1.lean
theorem mod8_of_dvd (p a : ℕ) (hp : p.Prime) (ha : Odd a) (hd : p ∣ 2 ^ a + 1) (h4 : p % 4 = 3) :
    p % 8 = 3 := by
  have : Fact p.Prime := ⟨hp⟩
  have hp2 : p ≠ 2 := by rintro rfl; omega
  obtain ⟨k, rfl⟩ := ha
  have hz : ((2 ^ (2 * k + 1) + 1 : ℕ) : ZMod p) = 0 := (ZMod.natCast_eq_zero_iff _ _).mpr hd
  push_cast at hz
  have hsq : IsSquare (-2 : ZMod p) := by
    refine ⟨2 ^ (k + 1), ?_⟩
    have : (2 : ZMod p) ^ (k + 1) * 2 ^ (k + 1) = 2 * 2 ^ (2 * k + 1) := by ring
    rw [this]
    linear_combination (-2 : ZMod p) * hz
  rcases (ZMod.exists_sq_eq_neg_two_iff hp2).mp hsq with h | h <;> omega

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H2_R1_H3_R3_H2_R1.H1 := by
  intro c _ _ _ _
  refine ⟨2, ?_⟩
  intro a S b u _ ha _ _ hS _ _ p hp h4 hd
  have h8 := mod8_of_dvd p a (hS p hp).1 ha hd h4
  by_contra hcon
  have h3 : 2 ^ 3 ∣ 1 + p :=
    (Nat.pow_dvd_pow 2 (show 3 ≤ (1 + p).factorization 2 by omega)).trans (Nat.ordProj_dvd (1 + p) 2)
  norm_num at h3
  omega
