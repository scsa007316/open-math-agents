import OMAReductions.R_mo_365240_R1
import Mathlib.Topology.UrysohnsLemma
import Mathlib.Analysis.SpecificLimits.Normed

-- Step mo-365240.R1.H2 of reduction mo-365240.R1.
-- The body below is the ACCEPTED root proof proofs/mo-365240.lean vendored verbatim, except: line 1 is the
-- reduction import (the root imported OMAStatements.S_mo_365240, which the reduction imports), its Mathlib
-- imports follow it; and its final theorem is renamed (OMA.solution -> oma_root_main_mo_365240).
-- The step is derived from the root proof in the tail after it. All credit for the proof goes

open ZeroAtInfty Topology Filter
open OMA.S_mo_365240

namespace OMA.P_mo_365240

section BasicHelpers

variable {X : Type} [TopologicalSpace X]
variable {A : Type} [NonUnitalCStarAlgebra A]

private lemma norm_eval_le (f : C₀(X, A)) (x : X) : ‖f x‖ ≤ ‖f‖ := by
  rw [← ZeroAtInftyContinuousMap.norm_toBCF_eq_norm]
  exact f.toBCF.norm_coe_le_norm x

private lemma norm_le_of_forall {f : C₀(X, A)} {C : ℝ} (hC : 0 ≤ C) (h : ∀ x : X, ‖f x‖ ≤ C) :
    ‖f‖ ≤ C := by
  rw [← ZeroAtInftyContinuousMap.norm_toBCF_eq_norm]
  exact (BoundedContinuousFunction.norm_le hC).mpr h

private lemma continuous_eval_c0 (x : X) : Continuous (fun f : C₀(X, A) => f x) := by
  refine Metric.continuous_iff.mpr fun f ε hε => ⟨ε, hε, fun g hfg => ?_⟩
  rw [dist_eq_norm] at hfg ⊢
  calc ‖g x - f x‖ = ‖(g - f) x‖ := rfl
    _ ≤ ‖g - f‖ := norm_eval_le (g - f) x
    _ < ε := hfg

private def mulBump (φ : C(X, ℝ)) (hφ : HasCompactSupport φ) (g : C₀(X, A)) : C₀(X, A) where
  toFun t := (φ t : ℂ) • g t
  continuous_toFun := (Complex.continuous_ofReal.comp φ.continuous).smul g.continuous
  zero_at_infty' := by
    have hmem : (tsupport φ)ᶜ ∈ cocompact X :=
      mem_cocompact.mpr ⟨tsupport φ, hφ, Set.Subset.rfl⟩
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [hmem] with t ht
    have h0 : φ t = 0 := image_eq_zero_of_notMem_tsupport ht
    simp [h0]

@[simp]
private lemma mulBump_apply (φ : C(X, ℝ)) (hφ : HasCompactSupport φ) (g : C₀(X, A)) (t : X) :
    mulBump φ hφ g t = (φ t : ℂ) • g t := rfl

private def constBump (φ : C(X, ℝ)) (hφ : HasCompactSupport φ) (a : A) : C₀(X, A) where
  toFun t := (φ t : ℂ) • a
  continuous_toFun := (Complex.continuous_ofReal.comp φ.continuous).smul continuous_const
  zero_at_infty' := by
    have hmem : (tsupport φ)ᶜ ∈ cocompact X :=
      mem_cocompact.mpr ⟨tsupport φ, hφ, Set.Subset.rfl⟩
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [hmem] with t ht
    have h0 : φ t = 0 := image_eq_zero_of_notMem_tsupport ht
    simp [h0]

@[simp]
private lemma constBump_apply (φ : C(X, ℝ)) (hφ : HasCompactSupport φ) (a : A) (t : X) :
    constBump φ hφ a t = (φ t : ℂ) • a := rfl

private lemma isCompact_norm_ge (f : C₀(X, A)) {r : ℝ} (hr : 0 < r) :
    IsCompact {x : X | r ≤ ‖f x‖} := by
  have hball : Metric.ball (0 : A) r ∈ 𝓝 (0 : A) := Metric.ball_mem_nhds 0 hr
  have hpre : f ⁻¹' Metric.ball (0 : A) r ∈ cocompact X := f.zero_at_infty' hball
  obtain ⟨K, hK_comp, hK_sub⟩ := mem_cocompact.mp hpre
  have hsub : {x : X | r ≤ ‖f x‖} ⊆ K := by
    intro x hx
    by_contra hxK
    have hlt : dist (f x) 0 < r := hK_sub hxK
    rw [dist_zero_right] at hlt
    linarith [show r ≤ ‖f x‖ from hx]
  have hclosed : IsClosed {x : X | r ≤ ‖f x‖} :=
    isClosed_le continuous_const (continuous_norm.comp f.continuous)
  exact hK_comp.of_isClosed_subset hclosed hsub

end BasicHelpers

section Helpers

variable {X : Type} [TopologicalSpace X] [LocallyCompactSpace X] [T2Space X]
variable {A : Type} [NonUnitalCStarAlgebra A]

private lemma exists_bump_at (x : X) {U : Set X} (hU : IsOpen U) (hxU : x ∈ U) :
    ∃ φ : C(X, ℝ), φ x = 1 ∧ (∀ t, t ∉ U → φ t = 0) ∧ HasCompactSupport φ ∧
      ∀ t, φ t ∈ Set.Icc (0 : ℝ) 1 := by
  have hdisj : Disjoint ({x} : Set X) Uᶜ := by
    simp [hxU]
  obtain ⟨φ, h1, h0, hsupp, hIcc⟩ :=
    exists_continuous_one_zero_of_isCompact (isCompact_singleton (x := x)) hU.isClosed_compl hdisj
  exact ⟨φ, h1 (Set.mem_singleton x), fun t ht => h0 ht, hsupp, hIcc⟩

private lemma exists_eval_eq (x : X) (a : A) : ∃ f : C₀(X, A), f x = a := by
  obtain ⟨φ, h1, _, hsupp, _⟩ := exists_bump_at x isOpen_univ (Set.mem_univ x)
  refine ⟨constBump φ hsupp a, ?_⟩
  simp [h1]

private lemma sum_mem_ideal {R : Type*} [NonUnitalRing R] (I : TwoSidedIdeal R)
    {ι : Type*} [DecidableEq ι] (s : Finset ι) (f : ι → R)
    (hf : ∀ i ∈ s, f i ∈ I) : ∑ i ∈ s, f i ∈ I := by
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty]
    exact I.zero_mem
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact I.add_mem (hf a (Finset.mem_insert_self a s))
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

private lemma telescoping_sum {m : ℕ} (a : Fin m → ℝ) :
    (∑ k : Fin m, (∏ j : Fin m with j.val < k.val, (1 - a j)) * a k) +
      ∏ j : Fin m, (1 - a j) = 1 := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Fin.sum_univ_castSucc, Fin.prod_univ_castSucc]
    have hcast : ∀ k : Fin m,
        (∏ j : Fin (m + 1) with j.val < k.castSucc.val, (1 - a j)) =
          ∏ j : Fin m with j.val < k.val, (1 - a j.castSucc) := by
      intro k
      refine Finset.prod_bij (fun j hj => ⟨j.val, lt_trans (Finset.mem_filter.mp hj).2 k.is_lt⟩) ?_ ?_ ?_ ?_
      · intro j hj
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
        exact hj
      · intro j₁ _ j₂ _ h
        exact Fin.ext (congrArg (fun x : Fin m => x.val) h)
      · intro j hj
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
        exact ⟨j.castSucc, by simp [hj], rfl⟩
      · intro j _; rfl
    have hlast : (∏ j : Fin (m + 1) with j.val < (Fin.last m).val, (1 - a j)) =
        ∏ j : Fin m, (1 - a j.castSucc) := by
      refine Finset.prod_bij (fun j _ => ⟨j.val, by simp_all⟩) ?_ ?_ ?_ ?_
      · intro j _; exact Finset.mem_univ _
      · intro j₁ _ j₂ _ h; exact Fin.ext (congrArg (fun x : Fin m => x.val) h)
      · intro j _
        exact ⟨j.castSucc, by simp [Fin.is_lt], rfl⟩
      · intro j _; rfl
    simp_rw [hcast, hlast]
    have hih := ih (fun j => a j.castSucc)
    linarith

/-! ### 1. Fiberwise representation of closed `C_c(X, ℝ)`-invariant ideals of `C₀(X, A)` -/

private def fiberIdeal (I : TwoSidedIdeal C₀(X, A)) (x : X) : TwoSidedIdeal A :=
  TwoSidedIdeal.mk' {a : A | ∃ f : C₀(X, A), f ∈ I ∧ f x = a}
    ⟨0, I.zero_mem, rfl⟩
    (fun {a b} ⟨f, hf, hfx⟩ ⟨g, hg, hgx⟩ => ⟨f + g, I.add_mem hf hg, by simp [hfx, hgx]⟩)
    (fun {a} ⟨f, hf, hfx⟩ => ⟨-f, I.neg_mem hf, by simp [hfx]⟩)
    (fun {a b} ⟨g, hg, hgx⟩ => by
      obtain ⟨f, hfx⟩ := exists_eval_eq (X := X) x a
      exact ⟨f * g, I.mul_mem_left f g hg, by simp [hfx, hgx]⟩)
    (fun {a b} ⟨f, hf, hfx⟩ => by
      obtain ⟨g, hgx⟩ := exists_eval_eq (X := X) x b
      exact ⟨f * g, I.mul_mem_right f g hf, by simp [hfx, hgx]⟩)

private lemma mem_fiberIdeal_iff (I : TwoSidedIdeal C₀(X, A)) (x : X) (a : A) :
    a ∈ fiberIdeal I x ↔ ∃ f : C₀(X, A), f ∈ I ∧ f x = a :=
  TwoSidedIdeal.mem_mk' _ _ _ _ _ _ a

private lemma fiber_lift_bound (I : TwoSidedIdeal C₀(X, A))
    (hI_inv : ∀ (φ : C(X, ℝ)) (hφ : HasCompactSupport φ) (g : C₀(X, A)),
      g ∈ I → mulBump φ hφ g ∈ I)
    (x : X) {b : A} (hb : b ∈ fiberIdeal I x) {δ : ℝ} (hδ : 0 < δ) :
    ∃ h : C₀(X, A), h ∈ I ∧ h x = b ∧ ‖h‖ ≤ ‖b‖ + δ := by
  obtain ⟨g, hgI, hgx⟩ := (mem_fiberIdeal_iff I x b).mp hb
  let U : Set X := {t : X | ‖g t‖ < ‖b‖ + δ}
  have hU : IsOpen U := isOpen_lt (continuous_norm.comp g.continuous) continuous_const
  have hxU : x ∈ U := by
    change ‖g x‖ < ‖b‖ + δ
    rw [hgx]; linarith
  obtain ⟨φ, hφx, hφ0, hsupp, hIcc⟩ := exists_bump_at x hU hxU
  refine ⟨mulBump φ hsupp g, hI_inv φ hsupp g hgI, by simp [hφx, hgx], ?_⟩
  apply norm_le_of_forall (by linarith [norm_nonneg b])
  intro t
  simp only [mulBump_apply, norm_smul, Complex.norm_real, Real.norm_eq_abs]
  have h01 := hIcc t
  rw [abs_of_nonneg h01.1]
  by_cases ht : t ∈ U
  · have hlt : ‖g t‖ < ‖b‖ + δ := ht
    calc φ t * ‖g t‖ ≤ 1 * ‖g t‖ := mul_le_mul_of_nonneg_right h01.2 (norm_nonneg _)
      _ = ‖g t‖ := one_mul _
      _ ≤ ‖b‖ + δ := hlt.le
  · rw [hφ0 t ht, zero_mul]
    linarith [norm_nonneg b]

private lemma fiberIdeal_isClosed (I : TwoSidedIdeal C₀(X, A))
    (hI_closed : IsClosed (I : Set C₀(X, A)))
    (hI_inv : ∀ (φ : C(X, ℝ)) (hφ : HasCompactSupport φ) (g : C₀(X, A)),
      g ∈ I → mulBump φ hφ g ∈ I)
    (x : X) : IsClosed (fiberIdeal I x : Set A) := by
  rw [← closure_subset_iff_isClosed]
  intro a ha
  have hex : ∀ n : ℕ, ∃ b : A, b ∈ fiberIdeal I x ∧ ‖a - b‖ < (2 : ℝ)⁻¹ ^ (n + 2) := by
    intro n
    have hpos : (0 : ℝ) < (2 : ℝ)⁻¹ ^ (n + 2) := pow_pos (by norm_num) _
    obtain ⟨b, hb, hdist⟩ := Metric.mem_closure_iff.mp ha _ hpos
    exact ⟨b, hb, by rwa [dist_eq_norm] at hdist⟩
  choose seq hseq_mem hseq_dist using hex
  have hstep_lift : ∀ n : ℕ, ∃ h : C₀(X, A),
      h ∈ I ∧ h x = seq (n + 1) - seq n ∧ ‖h‖ ≤ (2 : ℝ)⁻¹ ^ n := by
    intro n
    have hmem : seq (n + 1) - seq n ∈ fiberIdeal I x := by
      rw [sub_eq_add_neg]
      exact (fiberIdeal I x).add_mem (hseq_mem (n + 1)) ((fiberIdeal I x).neg_mem (hseq_mem n))
    have hnorm : ‖seq (n + 1) - seq n‖ < (2 : ℝ)⁻¹ ^ (n + 1) := by
      have htri : ‖seq (n + 1) - seq n‖ ≤ ‖a - seq n‖ + ‖a - seq (n + 1)‖ := by
        have : seq (n + 1) - seq n = (a - seq n) - (a - seq (n + 1)) := by abel
        rw [this]
        exact norm_sub_le _ _
      have h1 := hseq_dist n
      have h2 := hseq_dist (n + 1)
      have hpow : (2 : ℝ)⁻¹ ^ (n + 2) + (2 : ℝ)⁻¹ ^ (n + 3) ≤ (2 : ℝ)⁻¹ ^ (n + 1) := by
        have hpos : (0 : ℝ) ≤ (2 : ℝ)⁻¹ ^ (n + 1) := pow_nonneg (by norm_num) _
        have e1 : (2 : ℝ)⁻¹ ^ (n + 2) = (2 : ℝ)⁻¹ ^ (n + 1) * (2 : ℝ)⁻¹ := pow_succ _ _
        have e2 : (2 : ℝ)⁻¹ ^ (n + 3) = (2 : ℝ)⁻¹ ^ (n + 1) * (2 : ℝ)⁻¹ * (2 : ℝ)⁻¹ := by
          rw [pow_succ, pow_succ]
        linarith
      linarith
    have hpos : (0 : ℝ) < (2 : ℝ)⁻¹ ^ (n + 1) := pow_pos (by norm_num) _
    obtain ⟨h, hhI, hhx, hhnorm⟩ := fiber_lift_bound I hI_inv x hmem hpos
    refine ⟨h, hhI, hhx, ?_⟩
    have hpow2 : (2 : ℝ)⁻¹ ^ (n + 1) + (2 : ℝ)⁻¹ ^ (n + 1) = (2 : ℝ)⁻¹ ^ n := by
      rw [pow_succ]; ring
    linarith
  choose hstep hhstepI hhstepx hhstep_norm using hstep_lift
  obtain ⟨h0, hh0I, hh0x⟩ := (mem_fiberIdeal_iff I x (seq 0)).mp (hseq_mem 0)
  have hsumm : Summable hstep := by
    refine Summable.of_norm_bounded (g := fun n : ℕ => (2 : ℝ)⁻¹ ^ n)
      (summable_geometric_of_lt_one (by norm_num) (by norm_num)) hhstep_norm
  let F : C₀(X, A) := h0 + ∑' n : ℕ, hstep n
  have hFI : F ∈ I := by
    have hsumI : (∑' n : ℕ, hstep n) ∈ I := by
      have htend : Tendsto (fun N : ℕ => ∑ n ∈ Finset.range N, hstep n) atTop
          (𝓝 (∑' n : ℕ, hstep n)) := hsumm.hasSum.tendsto_sum_nat
      refine hI_closed.mem_of_tendsto htend (Eventually.of_forall fun N => ?_)
      exact sum_mem_ideal I (Finset.range N) hstep fun n _ => hhstepI n
    exact I.add_mem hh0I hsumI
  have hFx : F x = a := by
    have hpart : ∀ N : ℕ, (h0 + ∑ n ∈ Finset.range N, hstep n) x = seq N := by
      intro N
      induction N with
      | zero => simp [hh0x]
      | succ N ih =>
        rw [Finset.sum_range_succ, ← add_assoc]
        change (h0 + ∑ n ∈ Finset.range N, hstep n) x + hstep N x = seq (N + 1)
        rw [ih, hhstepx N]
        abel
    have htendF : Tendsto (fun N : ℕ => h0 + ∑ n ∈ Finset.range N, hstep n) atTop (𝓝 F) := by
      simpa [F] using (hsumm.hasSum.tendsto_sum_nat).const_add h0
    have htend1 : Tendsto seq atTop (𝓝 (F x)) := by
      have := (continuous_eval_c0 (X := X) (A := A) x).continuousAt.tendsto.comp htendF
      simpa [Function.comp_def, hpart] using this
    have htend2 : Tendsto seq atTop (𝓝 a) := by
      refine Metric.tendsto_atTop.mpr fun ε hε => ?_
      have hgeo : Tendsto (fun n : ℕ => (2 : ℝ)⁻¹ ^ (n + 2)) atTop (𝓝 0) :=
        (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)).comp
          (tendsto_add_atTop_nat 2)
      obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp hgeo) ε hε
      refine ⟨N, fun n hn => ?_⟩
      rw [dist_comm, dist_eq_norm]
      have hlt := hN n hn
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (pow_nonneg (by norm_num) _)] at hlt
      exact lt_trans (hseq_dist n) hlt
    exact tendsto_nhds_unique htend1 htend2
  exact (mem_fiberIdeal_iff I x a).mpr ⟨F, hFI, hFx⟩

private lemma mem_iff_forall_mem_fiber (I : TwoSidedIdeal C₀(X, A))
    (hI_closed : IsClosed (I : Set C₀(X, A)))
    (hI_inv : ∀ (φ : C(X, ℝ)) (hφ : HasCompactSupport φ) (g : C₀(X, A)),
      g ∈ I → mulBump φ hφ g ∈ I)
    (f : C₀(X, A)) :
    f ∈ I ↔ ∀ x : X, f x ∈ fiberIdeal I x := by
  constructor
  · intro hf x
    exact (mem_fiberIdeal_iff I x (f x)).mpr ⟨f, hf, rfl⟩
  · intro hforall
    change f ∈ (I : Set C₀(X, A))
    rw [← hI_closed.closure_eq]
    refine Metric.mem_closure_iff.mpr fun ε hε => ?_
    let K : Set X := {x : X | ε / 2 ≤ ‖f x‖}
    have hK_comp : IsCompact K := isCompact_norm_ge f (by linarith)
    have hcov : ∀ x ∈ K, ∃ (g : C₀(X, A)) (U V : Set X),
        g ∈ I ∧ IsOpen U ∧ IsCompact V ∧ V ⊆ U ∧ x ∈ interior V ∧
        ∀ t ∈ U, ‖f t - g t‖ < ε / 2 := by
      intro x _
      obtain ⟨g, hgI, hgx⟩ := (mem_fiberIdeal_iff I x (f x)).mp (hforall x)
      let U : Set X := {t : X | ‖f t - g t‖ < ε / 2}
      have hU : IsOpen U := isOpen_lt (continuous_norm.comp (f.continuous.sub g.continuous)) continuous_const
      have hxU : x ∈ U := by
        change ‖f x - g x‖ < ε / 2
        rw [hgx, sub_self, norm_zero]
        linarith
      obtain ⟨V, hV_comp, _, hxV, hVU⟩ :=
        exists_compact_closed_between (isCompact_singleton (x := x)) hU
          (Set.singleton_subset_iff.mpr hxU)
      exact ⟨g, U, V, hgI, hU, hV_comp, hVU, hxV (Set.mem_singleton x), fun t ht => ht⟩
    choose gOf UOf VOf hgOf hUOf hVOf hVUOf hxVOf hboundOf using fun x : K => hcov x.1 x.2
    obtain ⟨s, hs⟩ := hK_comp.elim_finite_subcover (fun x : K => interior (VOf x))
      (fun x => isOpen_interior) (fun x hx => Set.mem_iUnion.mpr ⟨⟨x, hx⟩, hxVOf ⟨x, hx⟩⟩)
    let e := s.equivFin
    let m := s.card
    let idx : Fin m → K := fun i => (e.symm i).1
    have hpsi : ∀ i : Fin m, ∃ ψ : C(X, ℝ),
        Set.EqOn ψ 1 (VOf (idx i)) ∧ Set.EqOn ψ 0 (UOf (idx i))ᶜ ∧
        HasCompactSupport ψ ∧ ∀ t, ψ t ∈ Set.Icc (0 : ℝ) 1 := by
      intro i
      have hdisj : Disjoint (VOf (idx i)) (UOf (idx i))ᶜ :=
        Set.disjoint_compl_right_iff_subset.mpr (hVUOf (idx i))
      exact exists_continuous_one_zero_of_isCompact (hVOf (idx i)) (hUOf (idx i)).isClosed_compl hdisj
    choose ψ hψ1 hψ0 hψsupp hψIcc using hpsi
    let φ : Fin m → C(X, ℝ) := fun k =>
      ⟨fun t => (∏ j : Fin m with j.val < k.val, (1 - ψ j t)) * ψ k t, by
        refine Continuous.mul ?_ (ψ k).continuous
        exact continuous_finsetProd _ fun j _ => continuous_const.sub (ψ j).continuous⟩
    have hφ_supp : ∀ k : Fin m, HasCompactSupport (φ k) := by
      intro k
      refine (hψsupp k).mono fun t ht => ?_
      simp only [Function.mem_support, ne_eq] at ht ⊢
      intro h0
      apply ht
      change (∏ j : Fin m with j.val < k.val, (1 - ψ j t)) * ψ k t = 0
      rw [h0, mul_zero]
    have hφ_nonneg : ∀ (k : Fin m) (t : X), 0 ≤ φ k t := by
      intro k t
      apply mul_nonneg
      · exact Finset.prod_nonneg fun j _ => by linarith [(hψIcc j t).2]
      · exact (hψIcc k t).1
    let G : C₀(X, A) := ∑ k : Fin m, mulBump (φ k) (hφ_supp k) (gOf (idx k))
    have hGI : G ∈ I :=
      sum_mem_ideal I Finset.univ _ fun k _ => hI_inv (φ k) (hφ_supp k) (gOf (idx k)) (hgOf (idx k))
    refine ⟨G, hGI, ?_⟩
    rw [dist_eq_norm]
    have hle : ‖f - G‖ ≤ ε / 2 := by
      apply norm_le_of_forall (by linarith)
      intro t
      let r : ℝ := ∏ j : Fin m, (1 - ψ j t)
      have hr_nonneg : 0 ≤ r := Finset.prod_nonneg fun j _ => by linarith [(hψIcc j t).2]
      have htel : (∑ k : Fin m, φ k t) + r = 1 := telescoping_sum (fun j => ψ j t)
      have htelC : ((∑ k : Fin m, (φ k t : ℂ)) + (r : ℂ)) = 1 := by
        exact_mod_cast htel
      have hdecomp : (f - G) t = (r : ℂ) • f t + ∑ k : Fin m, (φ k t : ℂ) • (f t - gOf (idx k) t) := by
        have hGt : G t = ∑ k : Fin m, (φ k t : ℂ) • gOf (idx k) t := by
          let ev : C₀(X, A) →+ A := AddMonoidHom.mk' (fun h => h t) (fun _ _ => rfl)
          exact map_sum ev (fun k : Fin m => mulBump (φ k) (hφ_supp k) (gOf (idx k))) Finset.univ
        change f t - G t = _
        rw [hGt]
        have h1 : f t = ((∑ k : Fin m, (φ k t : ℂ)) + (r : ℂ)) • f t := by
          rw [htelC, one_smul]
        conv_lhs => rw [h1]
        rw [add_smul, Finset.sum_smul]
        simp_rw [smul_sub, Finset.sum_sub_distrib]
        abel
      rw [hdecomp]
      have hterm_le : ∀ k : Fin m, ‖(φ k t : ℂ) • (f t - gOf (idx k) t)‖ ≤ φ k t * (ε / 2) := by
        intro k
        rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hφ_nonneg k t)]
        by_cases htU : t ∈ UOf (idx k)
        · exact mul_le_mul_of_nonneg_left (hboundOf (idx k) t htU).le (hφ_nonneg k t)
        · have hψ0t : ψ k t = 0 := hψ0 k htU
          have hφ0t : φ k t = 0 := by
            change (∏ j : Fin m with j.val < k.val, (1 - ψ j t)) * ψ k t = 0
            rw [hψ0t, mul_zero]
          rw [hφ0t, zero_mul, zero_mul]
      have hr_le : ‖(r : ℂ) • f t‖ ≤ r * (ε / 2) := by
        rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hr_nonneg]
        by_cases htK : t ∈ K
        · have hmemU := hs htK
          simp only [Set.mem_iUnion] at hmemU
          rcases hmemU with ⟨x, hxs, htx⟩
          let k0 : Fin m := e ⟨x, hxs⟩
          have hidx : idx k0 = x := by simp [idx, k0]
          have htV : t ∈ VOf (idx k0) := by
            rw [hidx]; exact interior_subset htx
          have hψ1t : ψ k0 t = 1 := hψ1 k0 htV
          have hr0 : r = 0 := Finset.prod_eq_zero (Finset.mem_univ k0) (by rw [hψ1t, sub_self])
          rw [hr0, zero_mul, zero_mul]
        · have hlt : ‖f t‖ < ε / 2 := not_le.mp htK
          exact mul_le_mul_of_nonneg_left hlt.le hr_nonneg
      calc ‖(r : ℂ) • f t + ∑ k : Fin m, (φ k t : ℂ) • (f t - gOf (idx k) t)‖
          ≤ ‖(r : ℂ) • f t‖ + ‖∑ k : Fin m, (φ k t : ℂ) • (f t - gOf (idx k) t)‖ := norm_add_le _ _
        _ ≤ r * (ε / 2) + ∑ k : Fin m, ‖(φ k t : ℂ) • (f t - gOf (idx k) t)‖ :=
            add_le_add hr_le (norm_sum_le _ _)
        _ ≤ r * (ε / 2) + ∑ k : Fin m, φ k t * (ε / 2) :=
            add_le_add le_rfl (Finset.sum_le_sum fun k _ => hterm_le k)
        _ = ((∑ k : Fin m, φ k t) + r) * (ε / 2) := by rw [← Finset.sum_mul]; ring
        _ = ε / 2 := by rw [htel, one_mul]
    linarith

/-! ### 2. Primitive ideals of `C₀(X, A)` -/

/-! ### 3. Structure of closed modular ideals of `C₀(X, A)` -/

end Helpers

end OMA.P_mo_365240

theorem OMA.solution : OMA.R_mo_365240_R1.H2 := by
  intro X _ _ _ _ A _ ⟨e⟩ I hI
  have hu (a : A) : e.symm 1 * a = a := by
    apply e.injective
    simp
  have hinv : ∀ (φ : C(X, ℝ)) (hφ : HasCompactSupport φ) (g : C₀(X, A)),
      g ∈ I → OMA.P_mo_365240.mulBump φ hφ g ∈ I := by
    intro φ hφ g hg
    have heq : OMA.P_mo_365240.mulBump φ hφ g =
        OMA.P_mo_365240.constBump φ hφ (e.symm 1) * g := by
      ext t
      rw [ZeroAtInftyContinuousMap.mul_apply, OMA.P_mo_365240.mulBump_apply,
        OMA.P_mo_365240.constBump_apply, smul_mul_assoc, hu]
    rw [heq]
    exact I.mul_mem_left _ _ hg
  refine ⟨fun x => OMA.P_mo_365240.fiberIdeal I x, fun x => ?_,
    fun f => OMA.P_mo_365240.mem_iff_forall_mem_fiber I hI hinv f⟩
  have hc := OMA.P_mo_365240.fiberIdeal_isClosed I hI hinv x
  have hset : (OMA.P_mo_365240.fiberIdeal I x : Set A) =
      (fun f : C₀(X, A) => f x) '' (I : Set C₀(X, A)) := by
    ext a
    constructor
    · intro ha
      obtain ⟨f, hf, hfx⟩ := (OMA.P_mo_365240.mem_fiberIdeal_iff I x a).mp ha
      exact ⟨f, hf, hfx⟩
    · rintro ⟨f, hf, hfx⟩
      exact (OMA.P_mo_365240.mem_fiberIdeal_iff I x a).mpr ⟨f, hf, hfx⟩
  rw [← hset]
  exact hc.closure_eq.symm
