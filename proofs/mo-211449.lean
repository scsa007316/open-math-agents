import OMAStatements.S_mo_211449
import Mathlib
open Module
open LinearMap
theorem OMA.solution : type_of% @OMA.S_mo_211449.main := by
  intro F _ n C K _ _ _ _ _ _ dC dK _ _ D
  refine ⟨fun f => ?_, ?_⟩
  · rw [mem_ker]
    constructor
    · intro h i
      have := congrFun h i
      exact sub_eq_zero.mp this
    · intro h
      funext i
      exact sub_eq_zero.mpr (h i)
  · have h := finrank_range_add_finrank_ker D
    have hdom : finrank F (∀ i, C i →ₗ[F] K i) =
        ∑ i, finrank F (C i) * finrank F (K i) := by
      rw [finrank_pi_fintype]
      simp [finrank_linearMap]
    omega
