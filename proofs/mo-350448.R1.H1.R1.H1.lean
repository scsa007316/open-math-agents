import OMAReductions.R_mo_350448_R1_H1_R1
open Real

-- Step mo-350448.R1.H1.R1.H1: hypothesis H1 of reduction mo-350448.R1.H1.R1

open OMA.S_mo_350448 in
theorem OMA.solution : OMA.R_mo_350448_R1_H1_R1.H1 := by
  rintro ⟨k, hk, hb⟩
  have hkpos : (0:ℝ) < sqrt k := sqrt_pos.mpr (by exact_mod_cast hk)
  refine ⟨1 / sqrt k, div_pos one_pos hkpos, ?_⟩
  intro G _ _ hcomm
  have h := hb G hcomm
  have hS : (0:ℝ) ≤ (Sid G : ℝ) := Nat.cast_nonneg _
  have hle : sqrt (Fintype.card G) ≤ sqrt k * (Sid G : ℝ) := by
    rw [← sqrt_sq hS, ← sqrt_mul (Nat.cast_nonneg k)]
    apply sqrt_le_sqrt
    exact_mod_cast h
  rw [div_mul_eq_mul_div, one_mul, div_le_iff₀ hkpos]
  linarith [mul_comm (sqrt k) (Sid G : ℝ)]
