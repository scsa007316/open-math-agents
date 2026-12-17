import OMAReductions.R_Erdos89_erdos_89_R3
import Mathlib
open Real

open Filter EuclideanGeometry

theorem OMA.solution : OMA.R_Erdos89_erdos_89_R3.H1 := by
  rintro ⟨C, N₀, hb⟩
  refine Asymptotics.IsBigO.of_bound (2 * (C : ℝ)) ?_
  rw [eventually_atTop]
  refine ⟨max N₀ 2, fun n hn => ?_⟩
  have hN0 : N₀ ≤ n := le_trans (le_max_left _ _) hn
  have hn2 : 2 ≤ n := le_trans (le_max_right _ _) hn
  have hnR : (2 : ℝ) ≤ n := mod_cast hn2
  set g : ℝ := (minimalDistinctDistances ℝ² n : ℝ) with hg
  have hg0 : 0 ≤ g := Nat.cast_nonneg _
  have hlog : 0 < log (n : ℝ) := log_pos (by linarith)
  set L : ℕ := Nat.log 2 n with hL
  have hpowL : 2 ^ L ≤ n := Nat.pow_log_le_self 2 (by omega)
  have hLlog : (L : ℝ) * log 2 ≤ log n := by
    rw [← log_pow]
    exact log_le_log (by positivity) (by exact_mod_cast hpowL)
  have hL2 : (L : ℝ) ≤ 2 * log n := by
    have hL0 : (0 : ℝ) ≤ L := Nat.cast_nonneg _
    nlinarith [log_two_gt_d9]
  have hb' : ((n : ℝ)) ^ 2 ≤ (C : ℝ) ^ 2 * g ^ 2 * L := by
    have := hb n hN0
    rw [hg]; exact_mod_cast this
  have hsq : (n : ℝ) ^ 2 ≤ (2 * (C : ℝ) * g * sqrt (log n)) ^ 2 := by
    rw [mul_pow, sq_sqrt hlog.le]
    have hCg : 0 ≤ (C : ℝ) ^ 2 * g ^ 2 := by positivity
    nlinarith
  have hs0 : 0 < sqrt (log n) := sqrt_pos.mpr hlog
  have hle := (pow_le_pow_iff_left₀ (by positivity) (by positivity) two_ne_zero).1 hsq
  rw [norm_of_nonneg (div_nonneg (Nat.cast_nonneg _) hs0.le), norm_of_nonneg hg0]
  rw [div_le_iff₀ hs0]
  linarith
