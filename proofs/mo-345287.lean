import OMAStatements.S_mo_345287
import Mathlib
-- Credit: @pankajarm
open OMA.S_mo_345287 Finsupp

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_345287.main) := by
  intro h
  have e : (1 : ℂˣ) = -1 := by
    apply (single_left_inj (by norm_num : (1 : ℤ) ≠ 0)).mp
    apply h
    simp [ccMap]
  have := congrArg (fun u : ℂˣ => (u : ℂ)) e
  norm_num at this
