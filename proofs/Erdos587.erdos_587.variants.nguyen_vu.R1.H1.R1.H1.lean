import OMAReductions.R_Erdos587_erdos_587_variants_nguyen_vu_R1_H1_R1
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Tactic
open Filter
open Real

theorem OMA.solution : OMA.R_Erdos587_erdos_587_variants_nguyen_vu_R1_H1_R1.H1 := by
  intro h
  obtain ⟨D, C, hD, hC, hev⟩ := h
  refine ⟨D, hD, (C : ℝ), by exact_mod_cast hC, ?_⟩
  filter_upwards [hev, eventually_ge_atTop 1] with N hN hN1
  intro p hp B hB h1 h2 h3
  have hnat := hN p hp B hB h1 h2 h3
  have hNreal : (1 : ℝ) ≤ (N : ℝ) := mod_cast hN1
  have hlogN : 0 ≤ log (N : ℝ) := log_nonneg hNreal
  have hlog3 : (1 : ℝ) ≤ log 3 := by
    rw [le_log_iff_exp_le (by norm_num)]
    exact exp_one_lt_three.le
  have hnatlog : (Nat.log 3 N : ℝ) ≤ log (N : ℝ) := by
    have ha := natLog_le_logb N 3
    have hb : logb 3 (N : ℝ) ≤ log (N : ℝ) := by
      rw [logb]
      exact div_le_self hlogN hlog3
    have ha2 : (Nat.log 3 N : ℝ) ≤ logb 3 (N : ℝ) := by
      push_cast at ha ⊢
      exact ha
    exact ha2.trans hb
  have hroot_nonneg : 0 ≤ nthRoot 3 (N : ℝ) := by
    rw [nthRoot_of_nonneg (Nat.cast_nonneg N)]
    exact rpow_nonneg (Nat.cast_nonneg N) _
  have hroot_pow : (nthRoot 3 (N : ℝ)) ^ 3 = (N : ℝ) :=
    pow_nthRoot _ (Or.inl ⟨by norm_num, Nat.cast_nonneg _⟩)
  have hRHS : 0 ≤ (C : ℝ) * nthRoot 3 (N : ℝ) * (log (N : ℝ)) ^ D :=
    mul_nonneg (mul_nonneg (Nat.cast_nonneg C) hroot_nonneg) (pow_nonneg hlogN D)
  have hcast : (B.card : ℝ) ^ 3 ≤ (C : ℝ) ^ 3 * (N : ℝ) * (log (N : ℝ)) ^ (3 * D) := by
    have step1 : (B.card : ℝ) ^ 3 ≤ (C : ℝ) ^ 3 * (N : ℝ) * (Nat.log 3 N : ℝ) ^ (3 * D) :=
      mod_cast hnat
    refine step1.trans ?_
    exact mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (Nat.cast_nonneg _) hnatlog _)
      (by positivity)
  have hcube_eq : ((C : ℝ) * nthRoot 3 (N : ℝ) * (log (N : ℝ)) ^ D) ^ 3
      = (C : ℝ) ^ 3 * (N : ℝ) * (log (N : ℝ)) ^ (3 * D) := by
    have hlogpow : ((log (N : ℝ)) ^ D) ^ 3 = (log (N : ℝ)) ^ (3 * D) := by
      rw [← pow_mul, Nat.mul_comm]
    rw [mul_pow, mul_pow, hroot_pow, hlogpow]
  apply le_of_pow_le_pow_left₀ (by norm_num : (3 : ℕ) ≠ 0) hRHS
  rw [hcube_eq]
  exact hcast
