import OMAStatements.S_mo_408624

open MeasureTheory OMA.S_mo_408624

theorem OMA.solution : type_of% @OMA.S_mo_408624.main := by
  intro Ω _ dx n stat carrier theta psi hstat hcarrier
  dsimp only
  constructor
  · intro S hS
    rw [Measure.map_apply hstat hS, withDensity_apply _ (hstat hS)]
  · have hweight : Measurable (fun x => ENNReal.ofReal (Real.exp (carrier x))) := by
      fun_prop
    have htilt : Measurable (tilt theta psi) := by
      unfold tilt
      fun_prop
    refine Measure.ext fun S hS => ?_
    rw [Measure.map_apply hstat hS, withDensity_apply _ (hstat hS),
      withDensity_apply _ hS, setLIntegral_map hS htilt hstat]
    erw [setLIntegral_withDensity_eq_setLIntegral_mul dx hweight (htilt.comp hstat) (hstat hS)]
    apply lintegral_congr
    intro x
    simp only [Pi.mul_apply, Function.comp_apply, tilt, ← ENNReal.ofReal_mul (Real.exp_nonneg _), ← Real.exp_add]
    congr 2
    ring
