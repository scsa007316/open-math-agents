import OMAStatements.S_mo_307574

open OMA.S_mo_307574
open scoped InnerProductSpace

theorem OMA.solution : type_of% @OMA.S_mo_307574.main := by
  intro n k s p _ A U _ _
  let T := correction p A U
  let R := residual A U
  let S := LinearMap.range T
  obtain ⟨W, hW⟩ := S.starProjection_apply_mem R
  refine ⟨W, ?_⟩
  change (∀ B, ⟪R - T W, T B⟫_ℝ = 0) ∧ _ ∧ _
  have horth : ∀ z ∈ S, ⟪R - T W, z⟫_ℝ = 0 := by
    intro z hz
    rw [hW]
    exact Submodule.starProjection_inner_eq_zero R z hz
  have hpyth (B) : ‖R - T B‖ ^ 2 = ‖R - T W‖ ^ 2 + ‖T W - T B‖ ^ 2 := by
    have ho := horth _ (S.sub_mem (LinearMap.mem_range_self T W) (LinearMap.mem_range_self T B))
    simpa only [sub_add_sub_cancel, pow_two] using
      (norm_add_sq_eq_norm_sq_add_norm_sq_iff_real_inner_eq_zero _ _).2 ho
  refine ⟨fun B => horth _ (LinearMap.mem_range_self T B), hpyth, ?_⟩
  change ‖R - T W‖ < ‖R‖ ↔ T W ≠ 0
  have h0 := hpyth 0
  simp only [map_zero, sub_zero] at h0
  rw [← sq_lt_sq₀ (norm_nonneg _) (norm_nonneg _), h0, lt_add_iff_pos_right,
    sq_pos_iff, norm_ne_zero_iff]
