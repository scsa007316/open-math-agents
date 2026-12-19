import OMAReductions.R_Transcendental_rlog_rlog_two_transcendental_R1
import Mathlib
open Real (exp_log log)
open Polynomial

/-!
Step `Transcendental.rlog_rlog_two_transcendental.R1.H1`: `exp (exp (log (log 2))) = 2` since `log 2 > 0`. If `x` is algebraic over `ℚ` it is
algebraic over `ℤ` (`IsFractionRing.isAlgebraic_iff`); an integer polynomial of degree at most one
vanishing at `x` makes `x` rational (or is zero), so a nonzero one has degree at least two.
-/

namespace OMA.TranscOfNoLowDegree

theorem transc (x : ℝ) (hq : ∀ q : ℚ, (q : ℝ) ≠ x)
    (hP : ∀ P : Polynomial ℤ, P ≠ 0 → 2 ≤ P.natDegree → aeval x P ≠ 0) :
    Transcendental ℚ x := by
  intro halg
  obtain ⟨p, hp0, hpx⟩ := (IsFractionRing.isAlgebraic_iff ℤ ℚ ℝ).2 halg
  by_cases hd : 2 ≤ p.natDegree
  · exact hP p hp0 hd hpx
  · have hpe := eq_X_add_C_of_natDegree_le_one (by omega : p.natDegree ≤ 1)
    rw [hpe] at hpx hp0
    have h' : (p.coeff 1 : ℝ) * x + (p.coeff 0 : ℝ) = 0 := by simpa using hpx
    by_cases ha : p.coeff 1 = 0
    · exact hp0 (by simp [ha, (by simpa [ha] using h' : p.coeff 0 = 0)])
    · apply hq (-(p.coeff 0 : ℚ) / (p.coeff 1 : ℚ))
      push_cast
      field_simp [show (p.coeff 1 : ℝ) ≠ 0 by exact_mod_cast ha]
      linarith

end OMA.TranscOfNoLowDegree

theorem OMA.solution : OMA.R_Transcendental_rlog_rlog_two_transcendental_R1.H1 :=
  ⟨by
    have h2 : (0 : ℝ) < log 2 := Real.log_pos (by norm_num)
    rw [exp_log h2, exp_log (by norm_num)], OMA.TranscOfNoLowDegree.transc⟩
