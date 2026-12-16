import OMAReductions.R_mo_153420_R1
import Mathlib

-- Problem: mo-153420
-- Upstream: https://mathoverflow.net/questions/153420

noncomputable section

namespace OMA.Aux_mo_153420
open OMA.S_mo_153420 MeasureTheory Set Filter
open scoped Interval NNReal ENNReal BigOperators Topology

private theorem term_hasDeriv (A : ℝ → V →L[ℝ] V) (hA : Continuous A) (v : V) :
    ∀ n, Continuous (term A v n) ∧
      ∀ x, HasDerivAt (term A v (n+1)) (A x (term A v n x)) x := by
  have step (n : ℕ) (hn : Continuous (term A v n)) (x : ℝ) :
      HasDerivAt (term A v (n+1)) (A x (term A v n x)) x := by
    have hc : Continuous (fun t => A t (term A v n t)) := hA.clm_apply hn
    exact intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable _ _)
      hc.aestronglyMeasurable.stronglyMeasurableAtFilter hc.continuousAt
  intro n
  induction n with
  | zero => exact ⟨continuous_const, step 0 continuous_const⟩
  | succ n ih =>
    have hc : Continuous (term A v (n+1)) :=
      continuous_iff_continuousAt.mpr fun x => (ih.2 x).continuousAt
    exact ⟨hc, step (n+1) hc⟩

private theorem bound_on (A : ℝ → V →L[ℝ] V) (hA : Continuous A) (R : ℝ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ x, |x| ≤ R → ‖A x‖ ≤ K := by
  obtain ⟨K, hK⟩ := (isCompact_Icc.image hA.norm).bddAbove
  exact ⟨max K 0, le_max_right _ _, fun x hx =>
    (hK ⟨x, abs_le.mp hx, rfl⟩).trans (le_max_left _ _)⟩

-- The absolute endpoint handles intervals on either side of the origin.
private theorem term_bound {A : ℝ → V →L[ℝ] V} (hA : Continuous A) (v : V)
    {R K : ℝ} (hK : 0 ≤ K) (hAR : ∀ x, |x| ≤ R → ‖A x‖ ≤ K) :
    ∀ n x, |x| ≤ R → ‖term A v n x‖ ≤ ‖v‖ * K^n / n.factorial * |x|^n := by
  intro n
  induction n with
  | zero => simp [term]
  | succ n ih =>
    intro x hx
    rw [term]
    apply intervalIntegral.norm_integral_le_integral_norm_uIoc.trans
    have hc := (hA.clm_apply (term_hasDeriv A hA v n).1).norm
    have hm : Continuous (fun t : ℝ => (K * (‖v‖ * K^n / n.factorial)) * |t|^n) := by
      fun_prop
    calc
      _ ≤ ∫ t in Ι (0 : ℝ) x, (K * (‖v‖ * K^n / n.factorial)) * |t|^n := by
        apply setIntegral_mono_on ((hc.intervalIntegrable 0 x).def')
          ((hm.intervalIntegrable 0 x).def') measurableSet_uIoc
        intro t ht
        have ht' : |t| ≤ R := by
          have hm := uIoc_subset_uIcc ht
          rcases le_total 0 x with h | h
          · rw [uIcc_of_le h] at hm
            exact by simpa only [abs_of_nonneg hm.1] using hm.2.trans (by simpa [abs_of_nonneg h] using hx)
          · rw [uIcc_of_ge h] at hm
            rw [abs_of_nonpos hm.2]
            exact (neg_le_neg hm.1).trans (by simpa [abs_of_nonpos h] using hx)
        calc
          _ ≤ ‖A t‖ * ‖term A v n t‖ := (A t).le_opNorm _
          _ ≤ K * (‖v‖ * K^n / n.factorial * |t|^n) :=
            mul_le_mul (hAR t ht') (ih t ht') (norm_nonneg _) hK
          _ = _ := by ring
      _ = _ := by
        rw [integral_const_mul]
        have hi : (∫ t in Ι (0 : ℝ) x, |t|^n) = |x|^(n+1) / (n+1 : ℝ) := by
          simpa only [sub_zero, Nat.cast_succ] using
            (integral_pow_abs_sub_uIoc (a := 0) (b := x) (n := n))
        rw [hi, Nat.factorial_succ, Nat.cast_mul, Nat.cast_succ, pow_succ K]
        simp only [div_eq_mul_inv, mul_inv]
        ring

private theorem series_bound {A : ℝ → V →L[ℝ] V} (hA : Continuous A) (v : V)
    {R K : ℝ} (hK : 0 ≤ K) (hAR : ∀ x, |x| ≤ R → ‖A x‖ ≤ K)
    (n : ℕ) (x : ℝ) (hx : |x| ≤ R) :
    ‖term A v n x‖ ≤ ‖v‖ * ((K * R)^n / n.factorial) := by
  refine (term_bound hA v hK hAR n x hx).trans ?_
  rw [mul_pow]
  calc
    _ ≤ ‖v‖ * K^n / n.factorial * R^n :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) hx _) (by positivity)
    _ = _ := by ring

private theorem series_local {A : ℝ → V →L[ℝ] V} (hA : Continuous A) (v : V)
    {R : ℝ} (_hR : 0 ≤ R := by dsimp [R]; positivity) :
    ∃ C : ℝ, 0 ≤ C ∧
      (∀ m x, |x| ≤ R → ‖∑ n ∈ Finset.range m, term A v n x‖ ≤ C) ∧
      (∀ x, |x| ≤ R → Summable (fun n => term A v n x)) ∧
      TendstoUniformlyOn (fun m x => ∑ n ∈ Finset.range m, A x (term A v n x))
        (fun x => A x (wave A v x)) atTop {x | |x| ≤ R} := by
  obtain ⟨K, hK, hAR⟩ := bound_on A hA R
  let c (n : ℕ) : ℝ := ‖v‖ * ((K * R)^n / n.factorial)
  have hc : Summable c := (Real.summable_pow_div_factorial (K * R)).mul_left _
  have hn (n : ℕ) : 0 ≤ c n := by dsimp [c]; positivity
  have hb := series_bound hA v hK hAR
  have hs (x : ℝ) (hx : |x| ≤ R) : Summable (fun n => term A v n x) :=
    .of_norm_bounded hc (fun n => hb n x hx)
  refine ⟨∑' n, c n, tsum_nonneg hn, ?_, hs, ?_⟩
  · intro m x hx
    exact (norm_sum_le _ _).trans ((Finset.sum_le_sum fun n _ => hb n x hx).trans
      (hc.sum_le_tsum _ (fun n _ => hn n)))
  have ht := tendstoUniformlyOn_tsum_nat (f := fun n x => A x (term A v n x)) (s := {x | |x| ≤ R})
    (hc.mul_left K) (fun n x hx => ((A x).le_opNorm _).trans
      (mul_le_mul (hAR x hx) (hb n x hx) (norm_nonneg _) hK))
  refine ht.congr_right ?_
  intro x hx
  exact ((A x).map_tsum (hs x hx)).symm

private theorem wave_deriv {A : ℝ → V →L[ℝ] V} (hA : Continuous A) (v : V) (x : ℝ) :
    HasDerivAt (wave A v) (A x (wave A v x)) x := by
  let R := |x| + 1
  obtain ⟨_, _, _, hs, ht⟩ := series_local hA v (R := R)
  have hx : x ∈ Ioo (-R) R := by
    apply abs_lt.mp
    dsimp [R]
    linarith
  refine hasDerivAt_of_tendstoUniformlyOn (f := fun m y =>
    v + ∑ n ∈ Finset.range m, term A v (n+1) y) isOpen_Ioo
    (ht.mono fun y hy => abs_le.mpr ⟨hy.1.le, hy.2.le⟩) (Eventually.of_forall ?_) ?_ hx
  · intro m y _
    have hd := HasDerivAt.fun_sum (u := Finset.range m) (fun n _ => (term_hasDeriv A hA v n).2 y)
    simpa using hd.const_add v
  · intro y hy
    have hl := (hs y (abs_le.mpr ⟨hy.1.le, hy.2.le⟩)).hasSum.tendsto_sum_nat
    have hshift : Tendsto (fun m : ℕ => m + 1) atTop atTop := tendsto_add_atTop_nat 1
    simpa only [Function.comp_def, Finset.sum_range_succ', term, add_comm, wave] using hl.comp hshift

private theorem wave_zero (A : ℝ → V →L[ℝ] V) (v : V) :
    wave A v 0 = v := by
  unfold wave
  rw [tsum_eq_single 0]
  · rfl
  · intro n hn
    cases n with
    | zero => exact (hn rfl).elim
    | succ n => exact intervalIntegral.integral_same

-- The integer cells partition the real line.
end OMA.Aux_mo_153420

-- Step H1 of mo-153420.R1: the Volterra series solves the system and its first components converge
-- uniformly on every closed unit cell.  The first two conjuncts are the accepted proof's own
-- `wave_zero` / `wave_deriv`; the third is the Weierstrass M-test on `series_bound`.
open OMA.Aux_mo_153420 OMA.S_mo_153420 MeasureTheory Set Filter Topology in
theorem OMA.solution : OMA.R_mo_153420_R1.H1 := by
  intro A hA v
  refine ⟨wave_zero A v, fun x => wave_deriv hA v x, fun k => ?_⟩
  obtain ⟨K, hK, hAR⟩ := bound_on A hA (|(k : ℝ)| + 1)
  have hb := series_bound hA v hK hAR
  have hc : Summable (fun n : ℕ => ‖v‖ * ((K * (|(k : ℝ)| + 1)) ^ n / n.factorial)) :=
    (Real.summable_pow_div_factorial (K * (|(k : ℝ)| + 1))).mul_left _
  have ht : TendstoUniformlyOn (fun (m : ℕ) (x : ℝ) => ∑ n ∈ Finset.range m, term A v n x)
      (fun x => ∑' n, term A v n x) atTop (Icc (k : ℝ) ((k : ℝ) + 1)) := by
    refine tendstoUniformlyOn_tsum_nat hc ?_
    intro n x hx
    apply hb n x
    exact abs_le.mpr ⟨by linarith [neg_abs_le (k : ℝ), hx.1],
      by linarith [le_abs_self (k : ℝ), hx.2]⟩
  exact UniformContinuous.comp_tendstoUniformlyOn uniformContinuous_fst ht
