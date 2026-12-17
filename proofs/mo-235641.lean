import OMAStatements.S_mo_235641
open Finset

theorem OMA.solution : type_of% @OMA.S_mo_235641.main := by
  intro I J K _ _ _ p q A C B h k
  rw [sum_comm]
  conv_rhs => rw [sum_comm]
  refine sum_congr rfl (fun j _ => ?_)
  rw [← sum_mul, ← sum_mul, h j]
