import OMAReductions.R_Erdos813_erdos_813_variants_erdos_hajnal_R2
open Real
open Nat

open Filter Asymptotics

theorem OMA.solution :
    OMA.R_Erdos813_erdos_813_variants_erdos_hajnal_R2.H1 := by
  rintro ⟨C, N₀, _, hN₀⟩
  constructor
  · rw [Asymptotics.isBigO_iff]
    refine ⟨(C : ℝ) ^ (1 / 3 : ℝ), eventually_atTop.mpr ⟨N₀, fun n hn => ?_⟩⟩
    rw [norm_of_nonneg (rpow_nonneg (cast_nonneg n) _),
      norm_of_nonneg (cast_nonneg _)]
    have h1 : (n : ℝ) ≤ (C : ℝ) * (Erdos813.h n : ℝ) ^ ((3 : ℕ) : ℝ) := by
      rw [rpow_natCast]
      exact_mod_cast (hN₀ n hn).1
    have hpow := rpow_le_rpow (cast_nonneg n) h1 (by norm_num : (0 : ℝ) ≤ 1 / 3)
    rw [mul_rpow (cast_nonneg C) (rpow_nonneg (cast_nonneg _) _),
      ← rpow_mul (cast_nonneg _)] at hpow
    norm_num at hpow
    exact hpow
  · rw [Asymptotics.isBigO_iff]
    refine ⟨(C : ℝ) ^ (1 / 2 : ℝ), eventually_atTop.mpr ⟨N₀, fun n hn => ?_⟩⟩
    rw [norm_of_nonneg (cast_nonneg _),
      norm_of_nonneg (rpow_nonneg (cast_nonneg n) _)]
    have h1 : (Erdos813.h n : ℝ) ^ ((2 : ℕ) : ℝ) ≤ (C : ℝ) * (n : ℝ) := by
      rw [rpow_natCast]
      exact_mod_cast (hN₀ n hn).2
    have hpow := rpow_le_rpow (rpow_nonneg (cast_nonneg _) _) h1 (by norm_num : (0 : ℝ) ≤ 1 / 2)
    rw [← rpow_mul (cast_nonneg _), mul_rpow (cast_nonneg C) (cast_nonneg n)] at hpow
    norm_num at hpow
    exact hpow
