import OMAStatements.S_mo_181695

theorem OMA.solution : type_of% @OMA.S_mo_181695.main := by
  intro E ι _ _ _ R S hs b eig he v μ δ hv hS t hd hg
  set w := (R - S) v with hw
  have hwn : ‖w‖ ≤ ‖R - S‖ := by
    simpa only [hv, mul_one] using (R - S).le_opNorm v
  have hc : ∀ i, inner ℝ (b i) w = (eig i - μ) * inner ℝ (b i) v := by
    intro i
    rw [hw, ContinuousLinearMap.sub_apply, inner_sub_right, hS, inner_smul_right]
    have : inner ℝ (b i) (R v) = inner ℝ (R (b i)) v := (hs (b i) v).symm
    rw [this, he, inner_smul_left]
    simp
    ring
  have hB := b.orthonormal.sum_inner_products_le (s := t) w
  rw [Real.sqrt_le_iff]
  refine ⟨div_nonneg (norm_nonneg _) hd.le, ?_⟩
  rw [div_pow, le_div_iff₀ (by positivity), mul_comm, Finset.mul_sum]
  refine le_trans ?_ (hB.trans (pow_le_pow_left₀ (norm_nonneg _) hwn 2))
  apply Finset.sum_le_sum
  intro i hi
  rw [Real.norm_eq_abs, sq_abs, hc, mul_pow, ← sq_abs (eig i - μ)]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hd.le (hg i hi) 2) (sq_nonneg _)
