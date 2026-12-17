import OMAStatements.S_mse_5091826
import Mathlib
open Set
open Real
open intervalIntegral

open OMA.S_mse_5091826

theorem a (x : ℝ) (b : 0 ≤ x) : imageOfOne x = 2 * sqrt x := by
  unfold imageOfOne
  rw [integral_comp_sub_left (fun u => (sqrt u)⁻¹) x]
  simp only [sub_self, sub_zero]
  have h : ∫ u in (0:ℝ)..x, (sqrt u)⁻¹ = ∫ u in (0:ℝ)..x, u ^ (-(1:ℝ) / 2) := by
    apply integral_congr
    intro u c
    rw [uIcc_of_le b] at c
    simp only
    rw [sqrt_eq_rpow, ← rpow_neg c.1]
    norm_num
  rw [h, integral_rpow (Or.inl (by norm_num))]
  rw [zero_rpow (by norm_num), sqrt_eq_rpow]
  norm_num
  ring

theorem OMA.solution : type_of% @OMA.S_mse_5091826.main := by
  refine ⟨a, ?_⟩
  have h : ∫ x in (0:ℝ)..1, (imageOfOne x) ^ 2 = ∫ x in (0:ℝ)..1, 4 * x := by
    apply integral_congr
    intro x d
    rw [uIcc_of_le zero_le_one] at d
    simp only
    rw [a x d.1, mul_pow, sq_sqrt d.1]
    norm_num
  rw [h, integral_const_mul, integral_id]
  norm_num
