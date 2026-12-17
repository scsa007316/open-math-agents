import OMAStatements.S_mo_430877
import Mathlib
open Real
theorem OMA.solution : type_of% @OMA.S_mo_430877.main := by
  refine ⟨fun t => ⟨cos_sq_add_sin_sq t, hasDerivAt_cos t, hasDerivAt_sin t⟩, ?_⟩
  have h : ∀ t : ℝ, sqrt ((-sin t) ^ 2 + (cos t) ^ 2) = 1 := by
    intro t
    rw [neg_sq, sin_sq_add_cos_sq, sqrt_one]
  simp [h]
