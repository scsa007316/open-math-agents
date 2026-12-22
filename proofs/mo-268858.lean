import OMAStatements.S_mo_268858

open MeasureTheory Filter Topology OMA.S_mo_268858

-- Same counterexample as #88972. At αₙ = 2n the integrand is at most
-- exp(2n), whereas even exp(-1) times the proposed scale is exp(4n-1).
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_268858.main) := by
  intro h
  have ht := h (fun n : ℕ ↦ 2 * (n : ℝ)) (tendsto_natCast_atTop_atTop.const_mul_atTop (by norm_num))
  obtain ⟨k, hk⟩ := (ht.eventually (lt_mem_nhds
    (Real.exp_lt_one_iff.mpr (by norm_num : (-1 : ℝ) < 0)))).exists
  simp only [Nat.cast_add, Nat.cast_one] at hk
  rw [lt_div_iff₀ (Real.exp_pos _), ← Real.exp_add] at hk
  apply hk.not_ge
  unfold moment
  refine le_trans (b := ∫ _ : Sphere k, Real.exp (2 * ((k : ℝ) + 1))
    ∂(uniformSphere k : Measure (Sphere k))) ?_ (by simp; field_simp; nlinarith)
  refine integral_mono_of_nonneg (Eventually.of_forall fun _ => (Real.exp_pos _).le)
    (integrable_const _) (Eventually.of_forall fun x => Real.exp_le_exp.mpr ?_)
  apply mul_le_of_le_one_right (by positivity)
  have hc := PiLp.norm_apply_le x.val (0 : Fin (k + 1))
  rw [Real.norm_eq_abs, show ‖x.val‖ = 1 by simp] at hc
  exact (le_abs_self _).trans hc
