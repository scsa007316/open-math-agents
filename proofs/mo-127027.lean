import OMAStatements.S_mo_127027
import Mathlib
open Finset

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_127027.main) := by
  intro h
  have := h {0} {0} ⟨univ, ⟨1, fun i _ => mem_univ i⟩, ⟨1, fun i _ => mem_univ i⟩, rfl⟩
    univ ⟨1, fun i _ => mem_univ i⟩ ⟨Equiv.swap 0 1, fun i _ => mem_univ i⟩
  revert this
  decide +kernel
