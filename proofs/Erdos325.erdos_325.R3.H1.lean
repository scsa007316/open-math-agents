import OMAReductions.R_Erdos325_erdos_325_R3
open Real
open Nat

open Asymptotics Filter

theorem OMA.solution :
    OMA.R_Erdos325_erdos_325_R3.H1 := by
  intro hcore k hk
  obtain ⟨C, N₀, _, hN₀⟩ := hcore k hk
  have hk_posR : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
  rw [Asymptotics.isBigO_iff]
  refine ⟨(C : ℝ) ^ ((1 : ℝ) / (k : ℝ)), eventually_atTop.mpr ⟨N₀, fun x hx => ?_⟩⟩
  rw [norm_of_nonneg (rpow_nonneg (cast_nonneg x) _),
    norm_of_nonneg (cast_nonneg _)]
  have h1 : (x : ℝ) ^ ((3 : ℕ) : ℝ) ≤ (C : ℝ) * (Erdos325.cardIsSumThreePowerBelow k x : ℝ) ^ (k : ℝ) := by
    rw [rpow_natCast, rpow_natCast]
    exact_mod_cast hN₀ x hx
  have hpow := rpow_le_rpow (rpow_nonneg (cast_nonneg x) ((3 : ℕ) : ℝ)) h1
    (by positivity : (0 : ℝ) ≤ 1 / (k : ℝ))
  rw [← rpow_mul (cast_nonneg x), mul_rpow (cast_nonneg C)
    (rpow_nonneg (cast_nonneg _) _), ← rpow_mul (cast_nonneg _),
    mul_one_div_cancel hk_posR.ne', rpow_one] at hpow
  have hexp : ((3 : ℕ) : ℝ) * (1 / (k : ℝ)) = 3 / (k : ℝ) := by norm_num; ring
  rw [hexp] at hpow
  exact hpow
