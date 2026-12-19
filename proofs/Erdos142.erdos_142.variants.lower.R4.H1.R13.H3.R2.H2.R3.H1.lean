import OMAReductions.R_Erdos142_erdos_142_variants_lower_R4_H1_R13_H3_R2_H2_R3
open Real (exp log)
open Filter
theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R4_H1_R13_H3_R2_H2_R3.H1 := by
  intro C δ hC hδ
  have hL : Filter.Tendsto (fun p : ℕ => log (p : ℝ) ^ (δ / 2)) atTop atTop :=
    (tendsto_rpow_atTop (by positivity)).comp
      (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
  filter_upwards [eventually_ge_atTop 3, hL.eventually_ge_atTop C] with p hp3 hLC
  have hpR : (3 : ℝ) ≤ (p : ℝ) := mod_cast hp3
  have hexp1 : exp 1 < (p : ℝ) := lt_of_lt_of_le (lt_trans Real.exp_one_lt_d9 (by norm_num)) hpR
  have hlog_pos : 0 < log (p : ℝ) := lt_trans zero_lt_one ((Real.lt_log_iff_exp_lt (by linarith)).mpr hexp1)
  have hsplit : log (p : ℝ) ^ (1 + δ) =
      log (p : ℝ) ^ (1 + δ / 2) * log (p : ℝ) ^ (δ / 2) := by
    rw [← Real.rpow_add hlog_pos]; congr 1; ring
  have hA : 0 < log (p : ℝ) ^ (1 + δ / 2) := Real.rpow_pos_of_pos hlog_pos _
  have hB : 0 < log (p : ℝ) ^ (δ / 2) := Real.rpow_pos_of_pos hlog_pos _
  calc C * (p : ℝ) / log (p : ℝ) ^ (1 + δ)
      = ((p : ℝ) / log (p : ℝ) ^ (1 + δ / 2)) * (C / log (p : ℝ) ^ (δ / 2)) := by
        rw [hsplit, div_mul_div_comm, mul_comm (p : ℝ) C]
    _ ≤ (p : ℝ) / log (p : ℝ) ^ (1 + δ / 2) := by
        apply mul_le_of_le_one_right (by positivity)
        rwa [div_le_one hB]
