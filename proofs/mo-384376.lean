import OMAStatements.S_mo_384376

theorem OMA.solution : type_of% @OMA.S_mo_384376.main := by
  refine ⟨⟨Homeomorph.prodCongr Real.expOrderIso.toHomeomorph.symm (Homeomorph.refl ℝ)⟩,
    fun r => r ^ 2, by fun_prop, fun r hr => by positivity, ?_⟩
  intro δ hδ B hB
  have d : deriv (fun x : ℝ => x ^ 2) = fun x => 2 * x := by
    funext x
    norm_num [deriv_pow_field]
  let r := min (δ / 2) (1 / (B + 1))
  have hr : 0 < r := lt_min (by positivity) (by positivity)
  have h : r * (B + 1) ≤ 1 := (le_div_iff₀ (by positivity)).mp (min_le_right _ _)
  refine ⟨r, ⟨hr, (min_le_left _ _).trans_lt (by linarith)⟩, ?_⟩
  rw [d, deriv_const_mul_id, neg_div, neg_lt_neg_iff, lt_div_iff₀ (by positivity)]
  nlinarith [mul_pos hr hB, mul_le_mul_of_nonneg_left h hr.le]
