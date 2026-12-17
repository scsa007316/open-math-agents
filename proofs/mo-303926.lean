import OMAStatements.S_mo_303926
import Mathlib
open Real

open OMA.S_mo_303926 in
-- Differentiate termwise; the identity is cos^2 + sin^2 = 1.
theorem OMA.solution : type_of% @OMA.S_mo_303926.main := by
  intro a b t
  refine ⟨?_, ?_, ?_⟩
  · have h := ((hasDerivAt_cos t).const_mul a).add ((hasDerivAt_sin t).const_mul b)
    have e : fp a b t = a * -sin t + b * cos t := by unfold fp; ring
    rw [e]; exact h
  · have h := ((hasDerivAt_sin t).const_mul (-a)).add ((hasDerivAt_cos t).const_mul b)
    have e : -f a b t = -a * cos t + b * -sin t := by unfold f; ring
    rw [e]; exact h
  · unfold f fp
    nlinarith [sin_sq_add_cos_sq t]
