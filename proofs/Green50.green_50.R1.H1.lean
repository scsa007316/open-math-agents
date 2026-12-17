import OMAReductions.R_Green50_green_50_R1
open Real
open Finset

open scoped Pointwise

theorem OMA.solution :
    OMA.R_Green50_green_50_R1.H1 := by
  rintro ⟨C, hC, hcore⟩
  refine ⟨(C : ℝ), Nat.cast_pos.mpr hC, fun n A hAne => ?_⟩
  obtain ⟨W, v, hsub, hbound⟩ := hcore n A hAne
  refine ⟨W, v, hsub, ?_⟩
  have hApos : (0 : ℝ) < (A.card : ℝ) := Nat.cast_pos.mpr hAne.card_pos
  have h2pos : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
  have hdens : (A.dens : ℝ) = (A.card : ℝ) / (2 : ℝ) ^ n := by
    simp [dens, Fintype.card_pi, ZMod.card]
  have hlog_inv : logb 2 (1 / (A.dens : ℝ)) = (n : ℝ) - logb 2 (A.card : ℝ) := by
    rw [hdens, one_div_div, logb_div h2pos.ne' hApos.ne', logb_pow, logb_self_eq_one (by norm_num), mul_one]
  have hboundR : (2 : ℝ) ^ n * (A.card : ℝ) ^ C ≤ (2 : ℝ) ^ (Module.finrank (ZMod 2) W + C * n) :=
    mod_cast hbound
  have hlog_le : logb 2 ((2 : ℝ) ^ n * (A.card : ℝ) ^ C) ≤
      logb 2 ((2 : ℝ) ^ (Module.finrank (ZMod 2) W + C * n)) :=
    logb_le_logb_of_le (by norm_num) (mul_pos h2pos (pow_pos hApos C)) hboundR
  rw [logb_mul h2pos.ne' (pow_pos hApos C).ne', logb_pow, logb_pow,
    logb_pow, logb_self_eq_one (by norm_num), mul_one, mul_one] at hlog_le
  push_cast at hlog_le
  rw [hlog_inv]
  linarith
