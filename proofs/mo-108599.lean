import OMAStatements.S_mo_108599
import Mathlib
open Finset

open OMA.S_mo_108599 in
theorem OMA.solution : type_of% @OMA.S_mo_108599.main := by
  intro N K S _ _
  rw [expectedShared, ← sum_div]
  congr 1
  simp only [shared, card_filter]
  push_cast
  rw [sum_comm]
  refine sum_congr rfl fun i _ => ?_
  rw [sum_boole, ← card_filter, ← card_powersetCard]
  congr 2
  ext P
  simp only [mem_filter, mem_powersetCard, subset_iff]
  aesop
