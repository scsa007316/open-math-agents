import OMAStatements.S_mo_41062
import Mathlib
open Real
open ENNReal
open Module
open MeasureTheory Set Filter
open scoped Topology

theorem OMA.solution : type_of% @OMA.S_mo_41062.main := by
  refine ⟨fun t x => exp t * x, by fun_prop, by simp, fun s t x => by simp [exp_add, mul_assoc], fun x r hr => ?_⟩
  simp only [mul_left_iterate]
  simp only [← smul_eq_mul, image_smul, Measure.addHaar_smul, volume_ball, finrank_self, pow_one, ← exp_nat_mul, abs_of_pos (exp_pos _), volume_univ]
  simp only [smul_eq_mul, mul_one, mul_neg_one, ← ofReal_mul (exp_pos _).le]
  exact ⟨tendsto_ofReal_atTop.comp ((tendsto_exp_atTop.comp tendsto_natCast_atTop_atTop).atTop_mul_const (by positivity)), by simpa using ENNReal.tendsto_ofReal ((tendsto_exp_neg_atTop_nhds_zero.comp tendsto_natCast_atTop_atTop).mul_const (2*r))⟩
