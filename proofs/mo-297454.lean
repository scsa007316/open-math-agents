import OMAStatements.S_mo_297454
import Mathlib
open Real
theorem OMA.solution : type_of% @OMA.S_mo_297454.main := by
  intro x
  refine ⟨?_, ?_⟩
  · rw [sin_two_mul, sin_arctan, cos_arctan]
    have h : 0 < 1 + x ^ 2 := by positivity
    have hs : sqrt (1 + x ^ 2) ^ 2 = 1 + x ^ 2 := sq_sqrt h.le
    have hs0 : sqrt (1 + x ^ 2) ≠ 0 := (sqrt_pos.mpr h).ne'
    field_simp
    rw [hs]
  · rw [Complex.ofReal_arctan, Complex.arctan]
