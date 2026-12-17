import OMAReductions.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1
open Real

-- Step WeierstrassCurve.Affine.Rat.weakBSD.R3.H1.R3.H1.R1.H1.R1.H1.R1.H2.R1.H3: hypothesis H3 of reduction WeierstrassCurve.Affine.Rat.weakBSD.R3.H1.R3.H1.R1.H1.R1.H1.R1.H2.R1
-- H3 := ∀ (q : ℕ) (t : ℤ), (∀ m n : ℤ, 0 ≤ m^2 - t*m*n + (q : ℤ)*n^2) → |(t : ℝ)| ≤ 2 * Real.sqrt (q : ℝ)

/-- A positive semidefinite form `m ^ 2 - t m n + q n ^ 2` has `t ^ 2 ≤ 4 q`:
evaluate at `(m, n) = (t, 2)`. -/
theorem OMA.solution : OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.H3 := by
  intro q t h
  have h1 := h t 2
  have h2 : t ^ 2 ≤ 4 * (q : ℤ) := by nlinarith [h1]
  have h3 : (t : ℝ) ^ 2 ≤ 4 * (q : ℝ) := mod_cast h2
  have h4 := abs_le_sqrt h3
  have h5 : sqrt (4 * (q : ℝ)) = 2 * sqrt (q : ℝ) := by
    rw [show (4 : ℝ) * (q : ℝ) = 2 ^ 2 * (q : ℝ) by norm_num,
      sqrt_mul (by positivity), sqrt_sq (by norm_num)]
  rw [h5] at h4
  exact h4
