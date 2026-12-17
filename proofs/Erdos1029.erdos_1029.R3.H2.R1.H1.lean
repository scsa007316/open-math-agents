import OMAReductions.R_Erdos1029_erdos_1029_R3_H2_R1
import Mathlib
open SimpleGraph
open Filter
open Real

open Filter in
theorem OMA.solution : OMA.R_Erdos1029_erdos_1029_R3_H2_R1.H1 := by
  rintro ⟨K, hK⟩
  rw [eventually_atTop]
  refine ⟨K, fun k hk => ?_⟩
  have h := hK k hk
  have h' : (2 : ℝ) * (classicalRamsey (k + 1) k : ℝ) ^ 4 ≤
      (classicalRamsey (k + 1) (k + 1) : ℝ) ^ 4 := mod_cast h
  have hs : (sqrt (sqrt 2)) ^ 4 = 2 := by
    rw [show (4 : ℕ) = 2 * 2 from rfl, pow_mul, sq_sqrt (sqrt_nonneg _),
      sq_sqrt (by norm_num)]
  apply (pow_le_pow_iff_left₀ (by positivity) (by positivity) (by norm_num : (4 : ℕ) ≠ 0)).mp
  rw [mul_pow, hs]
  exact h'
