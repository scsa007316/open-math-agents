import OMAStatements.S_mo_339470
import Mathlib
open Finset
open OMA.S_mo_339470 Polynomial
 theorem OMA.solution : type_of% @OMA.S_mo_339470.main := by
  intro L a b hb hba hL
  have he : mult L a b = X ^ a * qint (b+1) := by
    unfold mult part
    simp only [Int.sub_sub_self]
    simp [min_eq_right hba, qint, mul_sum, ← pow_add, show ¬ L < a by omega, show ¬ L < b by omega, show ¬ ((L:ℤ)+1-a+L ≤ -1) by omega]
    rw [← sum_flip]
    apply sum_congr rfl
    intro i hi
    congr 1
    simp only [mem_range] at hi
    omega
  refine ⟨he, ?_⟩
  simp [he, qint, eval_finsetSum]
