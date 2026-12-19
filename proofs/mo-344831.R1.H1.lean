import OMAReductions.R_mo_344831_R1
open Real (cosh sinh tanh)
open Function
open Set
open intervalIntegral

-- Step mo-344831.R1.H1: hypothesis H1 of reduction mo-344831.R1
-- H1 := ∀ L:ℝ, 0<L → ∀ u:ℝ→ℝ, ContDiff ℝ 1 u → bulk L u = alpha L*ends L u + defect L u

namespace OMA.P_mo_344831_R1_H1

open OMA.S_mo_344831

private lemma hasDerivAt_tanh (x : ℝ) :
    HasDerivAt tanh (1 - tanh x ^ 2) x := by
  have hc : cosh x ≠ 0 := (Real.cosh_pos x).ne'
  have hdiv : HasDerivAt (fun z => sinh z / cosh z)
      ((cosh x * cosh x - sinh x * sinh x) / cosh x ^ 2) x :=
    (Real.hasDerivAt_sinh x).div (Real.hasDerivAt_cosh x) hc
  have htanh : HasDerivAt tanh
      ((cosh x * cosh x - sinh x * sinh x) / cosh x ^ 2) x :=
    hdiv.congr_of_eventuallyEq (Filter.Eventually.of_forall fun z => @Real.tanh_eq_sinh_div_cosh z)
  refine htanh.congr_deriv ?_
  rw [Real.tanh_eq_sinh_div_cosh]
  field_simp [hc]

private lemma continuous_tanh : Continuous tanh :=
  continuous_iff_continuousAt.mpr fun x => (hasDerivAt_tanh x).continuousAt

end OMA.P_mo_344831_R1_H1

theorem OMA.solution : OMA.R_mo_344831_R1.H1 := by
  intro L _ u hu
  have htanh : Continuous fun x => tanh (x - L / 2) :=
    OMA.P_mo_344831_R1_H1.continuous_tanh.comp (continuous_id.sub continuous_const)
  have h1 : IntervalIntegrable (fun x => deriv u x ^ 2 + u x ^ 2) MeasureTheory.volume 0 L :=
    ((hu.continuous_deriv_one.pow 2).add (hu.continuous.pow 2)).intervalIntegrable 0 L
  have h2 : IntervalIntegrable (fun x => (deriv u x - tanh (x - L / 2) * u x) ^ 2)
      MeasureTheory.volume 0 L :=
    ((hu.continuous_deriv_one.sub (htanh.mul hu.continuous)).pow 2).intervalIntegrable 0 L
  have hderiv : ∀ x ∈ uIcc (0 : ℝ) L,
      HasDerivAt (fun z => tanh (z - L / 2) * u z ^ 2)
        ((deriv u x ^ 2 + u x ^ 2) - (deriv u x - tanh (x - L / 2) * u x) ^ 2) x := by
    intro x _
    have ht := (OMA.P_mo_344831_R1_H1.hasDerivAt_tanh (x - L / 2)).comp x
      ((hasDerivAt_id x).sub_const (L / 2))
    have hu_d : HasDerivAt u (deriv u x) x := (hu.differentiable_one x).hasDerivAt
    have hd : HasDerivAt (fun z => tanh (z - L / 2) * u z ^ 2)
        ((1 - tanh (x - L / 2) ^ 2) * 1 * (u x * u x) +
          tanh (x - L / 2) * (deriv u x * u x + u x * deriv u x)) x := by
      refine (ht.mul (hu_d.mul hu_d)).congr_of_eventuallyEq (Filter.Eventually.of_forall fun z => ?_)
      simp only [Pi.mul_apply, comp_apply, id_eq, sq]
    exact hd.congr_deriv (by ring)
  have hftc := integral_eq_sub_of_hasDerivAt hderiv (h1.sub h2)
  rw [integral_sub h1 h2] at hftc
  change OMA.S_mo_344831.bulk L u - OMA.S_mo_344831.defect L u = _ at hftc
  have hrhs : tanh (L - L / 2) * u L ^ 2 - tanh (0 - L / 2) * u 0 ^ 2 =
      OMA.S_mo_344831.alpha L * OMA.S_mo_344831.ends L u := by
    have hL2 : L - L / 2 = L / 2 := by ring
    have h02 : (0 : ℝ) - L / 2 = -(L / 2) := by ring
    rw [hL2, h02, Real.tanh_neg]
    dsimp only [OMA.S_mo_344831.alpha, OMA.S_mo_344831.ends]
    ring
  linarith
