import OMAStatements.S_mo_226510
open Fin
open Real

open OMA.S_mo_226510

namespace OMA.P_mo_226510

lemma dc : deriv (fun t : ℝ => cos (2 * t)) = fun t => -(2 * sin (2 * t)) := by
  funext t
  have hb : HasDerivAt (fun y : ℝ => 2 * y) 2 t := by
    simpa using (hasDerivAt_id t).const_mul (2:ℝ)
  have h : HasDerivAt (fun y : ℝ => cos (2 * y)) (-sin (2 * t) * 2) t := hb.cos
  rw [h.deriv]; ring

lemma ds : deriv (fun t : ℝ => sin (2 * t)) = fun t => 2 * cos (2 * t) := by
  funext t
  have hb : HasDerivAt (fun y : ℝ => 2 * y) 2 t := by
    simpa using (hasDerivAt_id t).const_mul (2:ℝ)
  have h : HasDerivAt (fun y : ℝ => sin (2 * y)) (cos (2 * t) * 2) t := hb.sin
  rw [h.deriv]; ring

lemma dc2 : deriv (fun t : ℝ => -(2 * sin (2 * t))) = fun t => -(4 * cos (2 * t)) := by
  funext t
  have hb : HasDerivAt (fun y : ℝ => 2 * y) 2 t := by
    simpa using (hasDerivAt_id t).const_mul (2:ℝ)
  have h : HasDerivAt (fun y : ℝ => -(2 * sin (2 * y))) (-(2 * (cos (2 * t) * 2))) t :=
    (hb.sin.const_mul 2).neg
  rw [h.deriv]; ring

lemma ds2 : deriv (fun t : ℝ => 2 * cos (2 * t)) = fun t => -(4 * sin (2 * t)) := by
  funext t
  have hb : HasDerivAt (fun y : ℝ => 2 * y) 2 t := by
    simpa using (hasDerivAt_id t).const_mul (2:ℝ)
  have h : HasDerivAt (fun y : ℝ => 2 * cos (2 * y)) (2 * (-sin (2 * t) * 2)) t :=
    hb.cos.const_mul 2
  rw [h.deriv]; ring

end OMA.P_mo_226510

open OMA.P_mo_226510 in
theorem OMA.solution : type_of% @OMA.S_mo_226510.main := by
  refine ⟨![fun t => cos (2 * t), fun t => sin (2 * t), fun _ => 0], 4, cos, 1/4,
    by norm_num, ?_, ?_, ?_, ?_, cos_periodic, contDiff_cos, ⟨0, by simp⟩,
    by norm_num, by norm_num, ?_⟩
  · intro i
    fin_cases i
    · refine ⟨?_, contDiff_cos.comp (contDiff_const.mul contDiff_id)⟩
      intro t
      show cos (2 * (t + 2 * Real.pi)) = cos (2 * t)
      rw [show 2 * (t + 2 * Real.pi) = 2 * t + 2 * Real.pi + 2 * Real.pi by ring,
        cos_add_two_pi, cos_add_two_pi]
    · refine ⟨?_, contDiff_sin.comp (contDiff_const.mul contDiff_id)⟩
      intro t
      show sin (2 * (t + 2 * Real.pi)) = sin (2 * t)
      rw [show 2 * (t + 2 * Real.pi) = 2 * t + 2 * Real.pi + 2 * Real.pi by ring,
        sin_add_two_pi, sin_add_two_pi]
    · exact ⟨fun t => rfl, contDiff_const⟩
  · intro t
    simp [sum_univ_three]
  · intro t
    simp [sum_univ_three, dc, ds]
    nlinarith [sin_sq_add_cos_sq (2 * t)]
  · intro i t
    fin_cases i
    · show deriv (deriv (fun t : ℝ => cos (2 * t))) t + 4 * cos (2 * t) = 0
      rw [dc, dc2]; ring
    · show deriv (deriv (fun t : ℝ => sin (2 * t))) t + 4 * sin (2 * t) = 0
      rw [ds, ds2]; ring
    · simp
  · intro t
    simp
    ring
