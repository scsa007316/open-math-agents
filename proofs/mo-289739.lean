import OMAStatements.S_mo_289739

-- Shortening of the plane-chart example on upstream main at ad2807a73d.
open OMA.S_mo_289739 MeasureTheory

theorem OMA.solution : type_of% @OMA.S_mo_289739.main := by
  have d : deriv (fun x : ℝ => x ^ 2) = fun x => 2 * x := by
    funext x
    norm_num [deriv_pow_field]
  have h : laplacian (fun p => p.1 ^ 2 + p.2 ^ 2) = fun _ => 4 := by
    funext p
    simp only [laplacian, deriv_add_const', deriv_const_add', d, deriv_const_mul_id]
    norm_num
  refine ⟨fun p => p.1 ^ 2 + p.2 ^ 2, by fun_prop, congrFun h, ?_⟩
  rw [h, integrable_const_iff]
  rintro (hz | hf)
  · norm_num at hz
  · have htop : (volume : Measure (ℝ × ℝ)) Set.univ = ⊤ := by
      change (volume.prod volume : Measure (ℝ × ℝ)) Set.univ = ⊤
      rw [← Set.univ_prod_univ, Measure.prod_prod]
      simp [Real.volume_univ]
    exact hf.measure_univ_lt_top.ne htop
