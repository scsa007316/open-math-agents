import OMAReductions.R_Erdos142_erdos_142_variants_lower_R4_H1_R6_H2_R1_H1_R1_H1_R2
import Mathlib
open Real (exp log)
open Filter

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R4_H1_R6_H2_R1_H1_R1_H1_R2.H1 := by
  intro C c A hc hA
  let M : ℝ := max C 1
  have hM_pos : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_right C 1)
  have ht : Filter.Tendsto (fun N : ℕ => (c / 2) * log (log (N : ℝ)) ^ A)
      atTop atTop :=
    Filter.Tendsto.const_mul_atTop (half_pos hc)
      ((_root_.tendsto_rpow_atTop hA).comp
        (Real.tendsto_log_atTop.comp (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)))
  filter_upwards [ht.eventually (eventually_ge_atTop (log M))] with N hN
  change log M ≤ (c / 2) * log (log (N : ℝ)) ^ A at hN
  set u : ℝ := log (log (N : ℝ)) ^ A
  have hM_le : M ≤ exp ((c / 2) * u) := by
    simpa [Real.exp_log hM_pos] using Real.exp_le_exp.mpr hN
  have hC_le : C ≤ exp ((c / 2) * u) := (le_max_left C 1).trans hM_le
  have hexp : C * exp (-c * u) ≤ exp (-(c / 2) * u) := by
    calc C * exp (-c * u)
        ≤ exp ((c / 2) * u) * exp (-c * u) :=
          mul_le_mul_of_nonneg_right hC_le (Real.exp_pos _).le
      _ = exp (-(c / 2) * u) := by
          rw [← Real.exp_add]
          congr 1
          ring
  calc C * (N : ℝ) * exp (-c * u)
      = (N : ℝ) * (C * exp (-c * u)) := by ring
    _ ≤ (N : ℝ) * exp (-(c / 2) * u) :=
        mul_le_mul_of_nonneg_left hexp (Nat.cast_nonneg N)
