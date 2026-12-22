import OMAStatements.S_mo_187645

-- Shortening of @pankajarm's fibre integration proof via the Haar pushforward formula.
open MeasureTheory

theorem OMA.solution : type_of% @OMA.S_mo_187645.main := by
  intro n M f hM
  let L := Matrix.toLin' M.transpose⁻¹
  have hd : LinearMap.det L = M.det⁻¹ := by
    unfold L
    rw [LinearMap.det_toLin', Matrix.det_nonsing_inv, Matrix.det_transpose, Ring.inverse_eq_inv]
  have hn : LinearMap.det L ≠ 0 := hd.symm ▸ inv_ne_zero hM
  let e := (L.equivOfDetNeZero hn).toContinuousLinearEquiv.toHomeomorph.toMeasurableEquiv
  have h : Measure.map e volume = ENNReal.ofReal |M.det| • volume := by
    change Measure.map L volume = _
    rw [Measure.map_linearMap_addHaar_eq_smul_addHaar volume hn, hd, inv_inv]
  have hi := integral_map_equiv e f (μ := volume)
  rw [h, integral_smul_measure, ENNReal.toReal_ofReal (abs_nonneg _), smul_eq_mul] at hi
  exact hi.symm
