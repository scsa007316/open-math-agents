import OMAStatements.S_mo_505990
open Real

open OMA.S_mo_505990

namespace OMA.P_mo_505990

lemma d1 : deriv (fun x : ℝ => 2 + cos x) = fun x => -sin x := by
  funext x
  exact ((hasDerivAt_cos x).const_add 2).deriv

lemma d2 : deriv (fun x : ℝ => -sin x) = fun x => -cos x := by
  funext x
  exact (hasDerivAt_sin x).neg.deriv

end OMA.P_mo_505990

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_505990.main) := by
  intro h
  have hpos : ∀ x : ℝ, 0 < 2 + cos x := fun x => by
    have := neg_one_le_cos x; linarith
  have hcd : ContDiff ℝ ⊤ (fun x : ℝ => 2 + cos x) :=
    contDiff_const.add contDiff_cos
  have hper : Function.Periodic (fun x : ℝ => 2 + cos x) (2 * Real.pi) := by
    intro x; simp [cos_add_two_pi]
  have key := h _ hcd hper hpos 0
  have hfun : (fun t => (2 + cos t) * (deriv (fun x : ℝ => 2 + cos x) t / (2 + cos t)))
      = fun t => -sin t := by
    funext t
    rw [OMA.P_mo_505990.d1]
    have := (hpos t).ne'
    field_simp
  unfold codiffLee ddCtop thetaX at key
  beta_reduce at key
  rw [hfun, OMA.P_mo_505990.d1, OMA.P_mo_505990.d2] at key
  simp at key
  norm_num at key
