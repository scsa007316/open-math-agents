import OMAReductions.R_Erdos912_erdos_912_variants_tao_R2
import Mathlib
open Real

open Filter Asymptotics

namespace OMA.P_Erdos912TaoR2H3

theorem h3 : OMA.R_Erdos912_erdos_912_variants_tao_R2.H3 := by
  intro hup hlow
  rw [Asymptotics.IsEquivalent, Asymptotics.isLittleO_iff]
  intro c hc
  have hk : 0 < sqrt (2 * Real.pi) := sqrt_pos.mpr (by positivity)
  filter_upwards [hup (c * sqrt (2 * Real.pi)) (by positivity),
    hlow (c * sqrt (2 * Real.pi)) (by positivity)] with n h1 h2
  have hs : 0 ≤ ((n : ℝ) / log (n : ℝ)) ^ (1 / 2 : ℝ) :=
    rpow_nonneg (div_nonneg (Nat.cast_nonneg n) (log_natCast_nonneg n)) _
  set s := ((n : ℝ) / log (n : ℝ)) ^ (1 / 2 : ℝ)
  rw [Pi.sub_apply, norm_eq_abs, norm_eq_abs,
    abs_of_nonneg (mul_nonneg hk.le hs), abs_le]
  constructor <;> nlinarith

end OMA.P_Erdos912TaoR2H3

theorem OMA.solution : OMA.R_Erdos912_erdos_912_variants_tao_R2.H3 :=
  OMA.P_Erdos912TaoR2H3.h3
