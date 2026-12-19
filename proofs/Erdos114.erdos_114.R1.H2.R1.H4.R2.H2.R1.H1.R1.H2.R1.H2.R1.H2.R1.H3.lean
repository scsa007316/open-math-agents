import OMAReductions.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1
import Mathlib
open Complex (I_im I_re add_im add_re im mul_im mul_re neg_im neg_re ofReal_im ofReal_re re sub_re zero_re)
open Real

-- Reused by lts-wiki: OMA.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.H3 states the same proposition as OMA.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H2_R1_H2_R1_H1_R1_H1_R1.H3,
-- solved in proofs/Erdos114.erdos_114.R1.H2.R1.H4.R2.H2.R1.H2.R1.H1.R1.H1.R1.H3.lean (LTS c09ffbc). Not compiled here: LTS CI decides.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/c09ffbc500fa8680d3ab452df2485ec9079f6324/proofs/Erdos114.erdos_114.R1.H2.R1.H4.R2.H2.R1.H2.R1.H1.R1.H1.R1.H3.lean (via LTS Wiki)

theorem OMA.solution : OMA.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.H3 := by
  unfold OMA.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.H3
  intro t ht
  obtain ⟨h0, h1⟩ := ht
  have hR0 : 0 ≤ sqrt (1 + (1 - t ^ 2) + (1 - t ^ 2) ^ 2) := sqrt_nonneg _
  have ht2 : t ^ 2 ≤ 1 := by nlinarith
  have hpos : 0 < 2 * sqrt (1 + (1 - t ^ 2) + (1 - t ^ 2) ^ 2) + 3 - t ^ 2 := by nlinarith
  have hU0 := sqrt_pos.mpr hpos
  have hUsq := sq_sqrt hpos.le
  have hUt : t < sqrt (2 * sqrt (1 + (1 - t ^ 2) + (1 - t ^ 2) ^ 2) + 3 - t ^ 2) := by
    nlinarith
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩
  · have hre := congrArg re h
    simp only [add_re, ofReal_re, zero_re] at hre
    linarith
  · have hre := congrArg re h
    simp only [sub_re, ofReal_re, zero_re] at hre
    linarith
  · have hre := congrArg re h
    have him := congrArg im h
    simp only [add_re, neg_re, ofReal_re, mul_re, I_re,
      I_im, ofReal_im, zero_re, zero_mul, one_mul, sub_zero, mul_zero,
      add_zero, neg_eq_zero] at hre
    simp only [add_im, neg_im, ofReal_im, mul_im, I_re,
      I_im, ofReal_re, Complex.zero_im, zero_mul, one_mul, neg_zero, zero_add,
      mul_zero, add_zero] at him
    subst hre
    have h3 : (0 : ℝ) < sqrt 3 := sqrt_pos.mpr (by norm_num)
    have : (0 : ℝ) < sqrt 3 * (1 - 0 ^ 2) /
        sqrt (2 * sqrt (1 + (1 - 0 ^ 2) + (1 - 0 ^ 2) ^ 2) + 3 - 0 ^ 2) := by
      apply div_pos _ hU0
      norm_num
    linarith
