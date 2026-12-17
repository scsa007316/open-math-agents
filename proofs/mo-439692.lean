import OMAStatements.S_mo_439692
import Mathlib
open Polynomial

theorem OMA.solution : type_of% @OMA.S_mo_439692.main := by
  refine ⟨0, ⟨leval 0, leval 0 + lcoeff ℚ 1,
    lcoeff ℚ 0, ?_⟩, ?_, ?_⟩
  · intro p
    simp [coeff_derivative]
  · intro p
    simp
  · rintro ⟨q, -, hq⟩
    have h1 := hq Polynomial.X
    have h2 := hq (Polynomial.X ^ 2)
    simp [coeff_X_pow, coeff_X_one] at h1 h2
    rw [← h1] at h2
    norm_num at h2
