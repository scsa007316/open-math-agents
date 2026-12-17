import OMAStatements.S_mo_410566
import Mathlib
open Function

open Matrix OMA.S_mo_410566

theorem OMA.solution : type_of% @OMA.S_mo_410566.main := by
  intro m A b c d ha hs v
  classical
  letI : Invertible A := ((isUnit_iff_isUnit_det A).2 (isUnit_iff_ne_zero.2 ha)).invertible
  unfold blockA at hs ⊢
  rw [det_fromBlocks₁₁, mul_eq_zero] at hs
  have hh := hs.resolve_left ha
  rw [det_eq_elem_of_subsingleton _ ()] at hh
  rw [fromBlocks_mulVec]
  constructor
  · intro h
    funext i
    have e := congrFun h (Sum.inl i)
    simpa [mulVec, dotProduct, comp_def] using e
  · intro h
    have hb : replicateCol Unit b = -(A * replicateCol Unit v) := by
      ext i j
      have e := congrFun h i
      simp [mulVec, dotProduct] at e
      simp [Matrix.mul_apply]; linarith
    rw [hb, Matrix.mul_neg, ← Matrix.mul_assoc, Matrix.mul_assoc (replicateRow Unit c), invOf_mul_self, Matrix.mul_one] at hh
    funext i
    cases i with
    | inl i => simpa [mulVec, dotProduct, comp_def] using congrFun h i
    | inr j => cases j; simpa [mulVec, dotProduct, Matrix.mul_apply, comp_def, add_comm] using hh
