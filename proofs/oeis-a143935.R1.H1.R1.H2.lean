import OMAReductions.R_oeis_a143935_R1_H1_R1

-- Step oeis-a143935.R1.H1.R1.H2
-- Method: clear denominators; the claim is 127 ^ 1768 ≤ 16 ^ 3089, checked in the kernel.

theorem OMA.solution : OMA.R_oeis_a143935_R1_H1_R1.H2 := by
  unfold OMA.R_oeis_a143935_R1_H1_R1.H2
  have hnat : (127 : ℕ) ^ 1768 ≤ 16 ^ 3089 := by decide +kernel
  have hr : ((127 : ℝ)) ^ 1768 ≤ (16 : ℝ) ^ 3089 := by exact_mod_cast hnat
  have hl := Real.log_le_log (by positivity) hr
  rw [Real.log_pow, Real.log_pow] at hl
  push_cast at hl
  rw [div_le_div_iff₀ (Real.log_pos (by norm_num)) (by norm_num)]
  linarith
