import OMAStatements.S_arxiv_2610_12169
import Mathlib
open Matrix

/-!
With `C = V⁻¹ B U⁻¹` one has `diag(factors) * C = U (A B) U⁻¹ = d • 1`. The entry `(0, 0)` reads
`factors 0 * C 0 0 = d`.
-/

theorem OMA.solution : type_of% @OMA.S_arxiv_2610_12169.main := by
  intro r A B U V factors d _ _ _ hUAV hAB
  have h : diagonal factors * (V⁻¹.val * B * U⁻¹.val)
      = diagonal (fun _ => d) := by
    rw [← hUAV]
    calc U.val * A * V.val * (V⁻¹.val * B * U⁻¹.val)
        = U.val * (A * (V.val * V⁻¹.val) * B) * U⁻¹.val := by
          simp only [Matrix.mul_assoc]
      _ = U.val * (A * B) * U⁻¹.val := by rw [Units.mul_inv, Matrix.mul_one]
      _ = diagonal (fun _ => d) := by
          rw [hAB, ← smul_one_eq_diagonal, Matrix.mul_smul, Matrix.mul_one,
            smul_mul, Units.mul_inv]
  have h00 := congrFun (congrFun h 0) 0
  rw [diagonal_mul, diagonal_apply_eq] at h00
  exact Dvd.intro _ h00
