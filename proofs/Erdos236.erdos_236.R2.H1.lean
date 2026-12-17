import OMAReductions.R_Erdos236_erdos_236_R2
import Mathlib
open Real

-- Step Erdos236.erdos_236.R2.H1: hypothesis H1 of reduction Erdos236.erdos_236.R2
-- Take c > 0, pick 1/(m+1) < c and apply the core with M = 2(m+1); use ⌊log₂ n⌋ log 2 ≤ log n, log 2 > 1/2.

open Filter Asymptotics

theorem OMA.solution : OMA.R_Erdos236_erdos_236_R2.H1 := by
  intro h
  refine isLittleO_iff.mpr ?_
  intro c hc
  obtain ⟨m, hm⟩ := exists_nat_one_div_lt hc
  obtain ⟨N, hN⟩ := h (2 * (m + 1))
  filter_upwards [eventually_ge_atTop (max N 1)] with n hn
  have hnN : N ≤ n := le_of_max_le_left hn
  have hn1 : 1 ≤ n := le_of_max_le_right hn
  have key := hN n hnN
  have key' : (2 * ((m : ℝ) + 1)) * (Erdos236.f n : ℝ) ≤ (Nat.log 2 n : ℝ) :=
    mod_cast key
  have hlog : (Nat.log 2 n : ℝ) * log 2 ≤ log n := by
    have h1 : ((2 : ℝ) ^ (Nat.log 2 n)) ≤ (n : ℝ) := by
      exact_mod_cast Nat.pow_log_le_self 2 (by omega)
    have h2 := log_le_log (by positivity) h1
    rwa [log_pow] at h2
  have hl2 : (1 / 2 : ℝ) < log 2 := by
    have := log_two_gt_d9
    norm_num at this ⊢
    linarith
  have hL0 : (0 : ℝ) ≤ (Nat.log 2 n : ℝ) := Nat.cast_nonneg _
  have hf0 : (0 : ℝ) ≤ (Erdos236.f n : ℝ) := Nat.cast_nonneg _
  have hlogn : 0 ≤ log (n : ℝ) := log_natCast_nonneg n
  have hL : (Nat.log 2 n : ℝ) ≤ 2 * log n := by nlinarith
  have hf : ((m : ℝ) + 1) * (Erdos236.f n : ℝ) ≤ log n := by nlinarith
  have hm1 : (0 : ℝ) < (m : ℝ) + 1 := by positivity
  have hcm : 1 < c * ((m : ℝ) + 1) := by
    rw [div_lt_iff₀ hm1] at hm
    linarith
  rw [Real.norm_natCast, norm_of_nonneg hlogn]
  nlinarith [mul_le_mul_of_nonneg_left hf hc.le]
