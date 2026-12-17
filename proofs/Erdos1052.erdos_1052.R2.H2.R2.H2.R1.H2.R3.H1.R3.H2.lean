import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R2_H2_R1_H2_R3_H1_R3
import Mathlib

-- READY step Erdos1052.erdos_1052.R2.H2.R2.H2.R1.H2.R3.H1.R3.H2 | PR 94923 | by LB3 (claude-code, claude-opus-5-5)


open Finset

namespace LB2k1052


-- shorter proof of `prod3` adapted from merged proofs/Erdos1052.erdos_1052.R2.H2.R2.H1.R3.H2.R1.H1.R2.H3.lean
lemma sq_mod3 {p : ℕ} (h : p % 3 = 1 ∨ p % 3 = 2) (k : ℕ) : (p ^ 2) ^ k % 3 = 1 := by
  have h2 : p ^ 2 % 3 = 1 := by
    rw [Nat.pow_mod]
    rcases h with h | h <;> rw [h]
  rw [Nat.pow_mod, h2, Nat.one_pow]

lemma pow_mod3_two {p e : ℕ} (h2 : p % 3 = 2) (he : Odd e) : p ^ e % 3 = 2 := by
  obtain ⟨k, rfl⟩ := he
  rw [pow_succ, pow_mul, Nat.mul_mod, sq_mod3 (Or.inr h2) k, h2]

theorem prod3 : ∀ (P : Finset ℕ) (e : ℕ → ℕ),
    (P.filter (fun p => p % 3 = 2 ∧ Odd (e p))).card ≤ (∏ p ∈ P, (1 + p ^ e p)).factorization 3 := by
  intro P e
  rw [Nat.factorization_prod (fun _ _ => by positivity), Finsupp.finsetSum_apply]
  calc (P.filter (fun p => p % 3 = 2 ∧ Odd (e p))).card
      = ∑ _p ∈ P.filter (fun p => p % 3 = 2 ∧ Odd (e p)), 1 := by simp
    _ ≤ ∑ p ∈ P.filter (fun p => p % 3 = 2 ∧ Odd (e p)), (1 + p ^ e p).factorization 3 := by
        refine Finset.sum_le_sum fun p hp => ?_
        obtain ⟨_, h2, he⟩ := Finset.mem_filter.mp hp
        have h3 : 3 ∣ 1 + p ^ e p := by
          have := pow_mod3_two h2 he
          omega
        exact (Nat.prime_three.dvd_iff_one_le_factorization (by positivity)).mp h3
    _ ≤ ∑ p ∈ P, (1 + p ^ e p).factorization 3 :=
        Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)

end LB2k1052

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H2_R2_H2_R1_H2_R3_H1_R3.H2 := LB2k1052.prod3
