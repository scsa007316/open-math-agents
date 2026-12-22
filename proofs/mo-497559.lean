import OMAStatements.S_mo_497559

open OMA.S_mo_497559 Filter

theorem OMA.solution : type_of% @OMA.S_mo_497559.main := by
  have pole : ∀ t, Real.sin (t / 2) = 0 →
      Tendsto (fun k => fejer k t) atTop atTop := by
    intro t ht
    simpa [fejer, ht] using (tendsto_natCast_atTop_atTop :
      Tendsto (fun k : ℕ => (k : ℝ)) atTop atTop)
  refine ⟨?_, pole, ?_⟩
  · intro t ht
    have lim := (tendsto_const_div_atTop_nhds_zero_nat (1 : ℝ)).mul_const
      (1 / Real.sin (t / 2) ^ 2)
    rw [zero_mul] at lim
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds lim ?_ ?_
    · intro k
      simp only [fejer, if_neg ht]
      positivity
    · intro k
      simp only [fejer, if_neg ht, div_pow]
      exact mul_le_mul_of_nonneg_left
        (div_le_div_of_nonneg_right (Real.sin_sq_le_one _) (sq_nonneg _)) (by positivity)
  · rintro ⟨F, hF⟩
    exact not_tendsto_nhds_of_tendsto_atTop (pole 0 (by simp)) _ (hF 0)
