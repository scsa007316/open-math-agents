import OMAReductions.R_Erdos821_erdos_821_variants_erdos_R1_H1_R1
open Real

/-! A logarithmic power is eventually bounded by the square root of the parameter. -/


open Filter

theorem OMA.solution : OMA.R_Erdos821_erdos_821_variants_erdos_R1_H1_R1.H2 := by
  intro C
  have htendsto : Tendsto (fun t : ℕ => (t : ℝ) ^ 6) atTop atTop :=
    (tendsto_pow_atTop (by decide : (6 : ℕ) ≠ 0)).comp tendsto_natCast_atTop_atTop
  have hbound := ((isLittleO_log_rpow_rpow_atTop C
    (by norm_num : (0 : ℝ) < 1 / 12)).comp_tendsto htendsto).bound
      (by norm_num : (0 : ℝ) < 1)
  filter_upwards [hbound] with t ht
  have ht_nonneg : 0 ≤ (t : ℝ) := Nat.cast_nonneg t
  have hroot :
      ((t : ℝ) ^ 6) ^ (1 / 12 : ℝ) = sqrt (t : ℝ) := by
    rw [sqrt_eq_rpow, ← rpow_natCast, ← rpow_mul ht_nonneg]
    norm_num
  change ‖log ((t : ℝ) ^ 6) ^ C‖ ≤ 1 * ‖((t : ℝ) ^ 6) ^ (1 / 12 : ℝ)‖ at ht
  rw [hroot, norm_of_nonneg (sqrt_nonneg _), one_mul] at ht
  have hlog : log ((t : ℝ) ^ 6) ^ C ≤ sqrt (t : ℝ) :=
    (le_norm_self _).trans ht
  have hsquare : (t.sqrt : ℝ) ^ 2 ≤ (t : ℝ) := mod_cast Nat.sqrt_le' t
  have hsqrt : (t.sqrt : ℝ) ≤ sqrt (t : ℝ) := le_sqrt_of_sq_le hsquare
  push_cast
  calc
    (t : ℝ) ^ 5 * (t.sqrt : ℝ) * log ((t : ℝ) ^ 6) ^ C
        ≤ (t : ℝ) ^ 5 * (t.sqrt : ℝ) * sqrt (t : ℝ) :=
      mul_le_mul_of_nonneg_left hlog (by positivity)
    _ ≤ (t : ℝ) ^ 5 * sqrt (t : ℝ) * sqrt (t : ℝ) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hsqrt (by positivity))
        (sqrt_nonneg _)
    _ = (t : ℝ) ^ 6 := by
      rw [mul_assoc, ← pow_two, sq_sqrt ht_nonneg, ← pow_succ]
