import OMAStatements.S_mo_371999
open Real

theorem OMA.solution : type_of% @OMA.S_mo_371999.main := by
  intro a b
  have h (t : ℝ) := ((hasDerivAt_cos t).const_mul a).add ((hasDerivAt_sin t).const_mul b)
  have he : deriv (fun t : ℝ => a * cos t + b * sin t) =
      fun t => a * -sin t + b * cos t := funext fun t => (h t).deriv
  rw [he]
  refine ⟨fun t => ?_, by simp, by simp⟩
  have h₂ : HasDerivAt (fun t : ℝ => a * -sin t + b * cos t) _ t :=
    ((hasDerivAt_sin t).neg.const_mul a).add ((hasDerivAt_cos t).const_mul b)
  rw [h₂.deriv]
  ring
