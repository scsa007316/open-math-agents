import OMAStatements.S_mo_446408
import Mathlib
open Finset

theorem OMA.solution : type_of% @OMA.S_mo_446408.main := by
  intro n V _ _ e d h A B
  rw [add_sub_right_comm, ← sum_sub_distrib]
  have key : ∀ i j, A i j • (e i * d j) - (A i j / 2) • (e i * d j - d j * e i) =
      (A i j / 2) • (if i = j then (1 : Module.End ℂ V) else 0) := fun i j => by
    rw [← h i j]; module
  simp_rw [← sum_sub_distrib, key, smul_ite, smul_zero, sum_ite_eq, mem_univ,
    if_true, ← sum_smul, Matrix.trace, Matrix.diag, sum_div]
