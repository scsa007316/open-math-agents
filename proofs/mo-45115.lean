import OMAStatements.S_mo_45115
import Mathlib
open Set
open Metric
open MvPolynomial

open OMA.S_mo_45115

theorem OMA.solution : type_of% @OMA.S_mo_45115.main := by
  intro k hk d hd
  refine ⟨fun q _ ε _ μ => μ.mono inter_subset_right, ?_⟩
  let i : Fin k := ⟨0, hk⟩
  let p : MvPolynomial (Fin k × Fin 2) ℝ :=
    MvPolynomial.X (i, 0) ^ 2 + MvPolynomial.X (i, 1) ^ 2 - 1
  have hT : ∀ ε : ℝ, 0 < ε →
      thickening ε {x : Ambient k | MvPolynomial.eval (fun j => x j) p = 0}
        ∩ torus k = torus k := fun ε hε =>
    inter_eq_right.2 fun x hx =>
      self_subset_thickening hε _ (by simp [p, hx i])
  refine ⟨p, fun h => ?_, ?_, fun ε hε => ⟨hT ε hε, fun μ => by rw [hT ε hε]⟩⟩
  · have := congrArg (MvPolynomial.eval (0 : Fin k × Fin 2 → ℝ)) h
    simp [p] at this
  · refine (totalDegree_sub _ _).trans (max_le ((totalDegree_add _ _).trans
      (max_le ?_ ?_)) (by simp)) |>.trans hd <;>
      exact (totalDegree_pow _ _).trans (by simp [totalDegree_X])
