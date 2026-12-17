import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R2_H2_R2_H3_R2
import Mathlib
-- Step Erdos1052.erdos_1052.R1.H2.R1.H2.R2.H2.R2.H3.R2.H3
open Finset
namespace T3
-- shorter proof of `card_mod3` adapted from merged proofs/Erdos1052.erdos_1052.R2.H1.R1.H1.R2.H1.R2.H3.R4.H3.lean
private theorem card_mod3 (P : Finset ℕ) (e : ℕ → ℕ) :
    (P.filter (fun p => p % 3 = 2 ∧ Odd (e p))).card ≤
      (∏ p ∈ P, (1 + p ^ e p)).factorization 3 := by
  classical
  let T := P.filter (fun p => p % 3 = 2 ∧ Odd (e p))
  have hdiv : 3 ^ T.card ∣ ∏ p ∈ P, (1 + p ^ e p) := by
    have hpart : 3 ^ T.card ∣ ∏ p ∈ T, (1 + p ^ e p) := by
      rw [← Finset.prod_const]
      apply Finset.prod_dvd_prod_of_dvd
      intro p hp
      obtain ⟨_, hmod, hodd⟩ := Finset.mem_filter.mp hp
      simpa [add_comm] using (by omega : 3 ∣ p + 1).trans
        (hodd.nat_add_dvd_pow_add_pow p 1)
    exact hpart.trans (Finset.prod_dvd_prod_of_subset _ _ _ (Finset.filter_subset _ _))
  exact (Nat.prime_three.pow_dvd_iff_le_factorization
    (Finset.prod_ne_zero_iff.mpr (fun _ _ => by omega))).mp hdiv

open Finset
end T3
theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R2_H2_R2_H3_R2.H3 := by
  unfold OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R2_H2_R2_H3_R2.H3
  exact T3.card_mod3