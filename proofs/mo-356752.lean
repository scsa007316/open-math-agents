import OMAStatements.S_mo_356752
import Mathlib
open Fin
open Matrix

theorem OMA.solution : type_of% @OMA.S_mo_356752.main := by
  intro Cx Cy dC ax ay da omega degL degV hda htr
  intro Ax Ay FA Bx By FB
  have ht : dC 0 0 + dC 1 1 = (degV : ℂ) * omega := by
    simpa [trace, sum_univ_two] using htr
  have h2 : FB = FA - (((degL : ℂ) * omega) • 1) + (((degV : ℂ) / 2 * omega) • 1) := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [FA, FB, Ax, Ay, Bx, By, Matrix.mul_apply, sum_univ_two, Matrix.one_apply,
        trace, hda] <;>
      first | ring1 | linear_combination ht | linear_combination (1/2 : ℂ) * ht | linear_combination (-1/2 : ℂ) * ht | linear_combination (-1 : ℂ) * ht
  refine ⟨?_, h2, ?_⟩
  · simp [FA, Ax, Ay, trace, sum_univ_two, Matrix.mul_apply, Matrix.one_apply]
    ring
  · intro s
    rw [h2]
    ext i
    fin_cases i <;> simp [mulVec, dotProduct, sum_univ_two, Matrix.one_apply, vecHead, vecTail] <;> ring
