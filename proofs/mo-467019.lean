import OMAStatements.S_mo_467019
import Mathlib

/-!
u(x) = exp(x^2) has u' = 2 x u and u'' = (2 + 4 x^2) u, both smoothness claims follow from
`fun_prop`. If -u'' = c u everywhere, then x = 0 gives c = -2 and x = 1 gives c = -6.
-/

open OMA.S_mo_467019 in
theorem OMA.solution : type_of% @OMA.S_mo_467019.main := by
  have hd1 : ∀ x : ℝ, HasDerivAt u (2 * x * u x) x := fun x =>
    (hasDerivAt_pow 2 x).exp.congr_deriv (by
      simp only [u, Nat.cast_ofNat, Nat.reduceSub, pow_one]
      ring)
  have hderiv : deriv u = fun x => 2 * x * u x := funext fun x => (hd1 x).deriv
  have hdd : ∀ x : ℝ, deriv (deriv u) x = (2 + 4 * x ^ 2) * u x := by
    intro x
    rw [hderiv]
    exact (((hasDerivAt_id' x).const_mul 2).mul (hd1 x)).deriv.trans (by ring)
  refine ⟨?_, ?_, ?_, ?_⟩
  · show ContDiff ℝ ⊤ (fun x : ℝ => Real.exp (x ^ 2))
    fun_prop
  · fun_prop
  · intro x
    rw [hdd]
    ring
  · rintro ⟨c, hc⟩
    have eq (x : ℝ) : -(2 + 4*x^2) = c := by
      apply mul_right_cancel₀ (show u x ≠ 0 from (Real.exp_pos _).ne')
      rw [← hc, hdd, neg_mul]
    linarith [eq 0, eq 1]
