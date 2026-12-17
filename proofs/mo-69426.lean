import OMAStatements.S_mo_69426
import Mathlib
open Real
open OMA.S_mo_69426 MvPolynomial

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_69426.main) := by
  rintro ⟨I,s,hs,h,r⟩
  have e := r (-X 1) (X 0)
  rw [h,h] at e
  simp [pull] at e
  have h₁ : period (-X 1) (X 0) = 2*Real.pi := by
    unfold period
    simp [← sq, sin_sq_add_cos_sq]
  have h₂ : period (X 1) (-X 0) = -(2*Real.pi) := by
    unfold period
    have hh : ∀ t : ℝ, -(sin t * sin t) + -(cos t * cos t) = -1 := by
      intro t
      nlinarith [sin_sq_add_cos_sq t]
    simp [hh]
  rw [h₁,h₂] at e
  rcases hs with rfl | rfl <;> rcases e with he | he <;> linarith [pi_pos]
