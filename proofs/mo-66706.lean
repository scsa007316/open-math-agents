import OMAStatements.S_mo_66706
import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.Tactic.NormNum

-- Shortening of the reflected exponential counterexample on main at 45a8ef7697.
open OMA.S_mo_66706

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_66706.main) := by
  intro h
  have d : deriv (fun x : ℝ => Real.exp (-x)) = fun x => -Real.exp (-x) := by
    funext x
    rw [deriv_comp_neg, Real.deriv_exp]
  have hu : IsLHarmonicOnDisc (fun x _ => Real.exp (-x)) := by
    intro x y _
    simp only [driftedLaplacian]
    rw [d]
    have dd : deriv (fun x : ℝ => -Real.exp (-x)) x = Real.exp (-x) := by
      simpa using ((hasDerivAt_neg x).exp.neg).deriv
    rw [dd]
    simp
  have := h _ hu 0 0 (by norm_num)
  simp only [driftedLaplacian, rot90, neg_neg] at this
  simp [Real.deriv_exp] at this
