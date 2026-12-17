import OMAReductions.R_Erdos142_erdos_142_variants_lower_R3_H2_R3_H2_R1_H2_R1_H3_R1

-- Step Erdos142.erdos_142.variants.lower.R3.H2.R3.H2.R1.H2.R1.H3.R1.H2
-- X(p) = log (log p) ^ (1 + η) tends to infinity, so eventually C ≤ exp ((c/2) X), which absorbs C.

open Filter Real

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R3_H2_R3_H2_R1_H2_R1_H3_R1.H2 := by
  intro C c η hC hc hη
  have hX : Tendsto (fun p : ℕ => log (log (p : ℝ)) ^ (1 + η)) atTop atTop :=
    (tendsto_rpow_atTop (by linarith)).comp
      (tendsto_log_atTop.comp (tendsto_log_atTop.comp tendsto_natCast_atTop_atTop))
  filter_upwards [hX.eventually_ge_atTop (2 / c * log C)] with p hp
  generalize log (log (p : ℝ)) ^ (1 + η) = X at hp ⊢
  have h1 : log C ≤ c / 2 * X := by
    have := mul_le_mul_of_nonneg_left hp (by positivity : (0:ℝ) ≤ c / 2)
    rwa [← mul_assoc, show c / 2 * (2 / c) = (1:ℝ) by field_simp, one_mul] at this
  have h2 : C ≤ exp (c / 2 * X) :=
    calc C = exp (log C) := (exp_log hC).symm
      _ ≤ _ := exp_le_exp.mpr h1
  have h3 : exp (-c * X) = (exp (c / 2 * X))⁻¹ * exp (-(c / 2) * X) := by
    rw [← exp_neg, ← exp_add]; congr 1; ring
  rw [h3, ← mul_assoc]
  have h4 : C * (exp (c / 2 * X))⁻¹ ≤ 1 := by
    rw [← div_eq_mul_inv, div_le_one (exp_pos _)]; exact h2
  calc C * (exp (c / 2 * X))⁻¹ * exp (-(c / 2) * X)
      ≤ 1 * exp (-(c / 2) * X) := mul_le_mul_of_nonneg_right h4 (exp_pos _).le
    _ = _ := one_mul _
