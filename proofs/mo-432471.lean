import OMAStatements.S_mo_432471
import Mathlib
open Finset
open OMA.S_mo_432471
theorem OMA.solution : type_of% @OMA.S_mo_432471.main := by
  intro n p h hp hs
  have pos : 0 < p 0 := by
    by_contra! hh
    linarith [sum_nonpos fun i (_ : i ∈ univ) => (h (Fin.zero_le i)).trans hh]
  refine ⟨fun k hk => pos.trans_le (single_le_sum (fun i _ => hp i) (by simpa using hk)), ?_, by simp [entropy, mass, hs, Fin.is_le], fun k q he => ?_⟩
  · simp [entropy, mass, filter_eq', neg_div, pos.ne']
  simp only [entropy, mass]
  congr 1 <;> exact sum_congr rfl fun i hi => by rw [he i (mem_filter.1 hi).2]
