import OMAStatements.S_mo_378857
import Mathlib
open Finset

open Matrix OMA.S_mo_378857

theorem OMA.solution : type_of% @OMA.S_mo_378857.main := by
  classical
  refine ⟨fun ι R _ _ _ U => ?_, ⟨!![2, 2; -2, 2], by decide, ?_, by decide⟩⟩
  · have h1 : U.permanent = ∑ σ : Equiv.Perm ι, ∏ j, U (σ j) j := by
      rw [permanent]
    rw [h1, matchings]
    convert (sum_filter_of_ne (s := univ) (f := fun σ : Equiv.Perm ι => ∏ j, U (σ j) j)
      (p := fun σ => ∀ j, U (σ j) j ≠ 0) ?_).symm
    intro σ _ hne j hj
    exact hne (prod_eq_zero (mem_univ j) hj)
  · rw [matchings]; convert (by decide : (univ.filter (fun σ : Equiv.Perm (Fin 2) => ∀ j, (!![2, 2; -2, 2] : Matrix (Fin 2) (Fin 2) (ZMod 7)) (σ j) j ≠ 0)).card = 2)
