import OMAReductions.R_mo_423714_R1
import Mathlib

open TensorProduct
open scoped TensorProduct

namespace OMA.S_mo_423714

noncomputable section

section PartA

variable {A W L : Type} [CommRing A] [Algebra ℂ A]
  [AddCommGroup W] [Module ℂ W] [LieRing L] [LieAlgebra ℂ L]

theorem fiber_tmul (e : A →ₐ[ℂ] ℂ) (a : A) (w : W) :
    fiber (W := W) e (a ⊗ₜ w) = e a • w := by
  simp [fiber]

theorem fiber_smul (e : A →ₐ[ℂ] ℂ) (a : A) (v : Bundle A W) :
    fiber e (a • v) = e a • fiber e v := by
  induction v using TensorProduct.induction_on with
  | zero => simp
  | tmul a' w =>
    rw [TensorProduct.smul_tmul', fiber_tmul, fiber_tmul, smul_eq_mul, map_mul, mul_smul]
  | add x y hx hy => rw [smul_add, map_add, map_add, hx, hy, smul_add]

theorem presents_fiber (e : A →ₐ[ℂ] ℂ) : PresentsFiber e (fiber (W := W) e) := by
  refine ⟨?_, fiber_smul e, ?_⟩
  · intro w
    exact ⟨1 ⊗ₜ w, by rw [fiber_tmul, map_one, one_smul]⟩
  · intro m
    constructor
    · intro hm
      have key : ∀ v : Bundle A W, v - (1 : A) ⊗ₜ fiber e v ∈
          RingHom.ker e.toRingHom • (⊤ : Submodule A (Bundle A W)) := by
        intro v
        induction v using TensorProduct.induction_on with
        | zero => simp
        | tmul a w =>
          rw [fiber_tmul, ← TensorProduct.smul_tmul, ← sub_tmul]
          have h1 : (a - e a • (1 : A)) ⊗ₜ[ℂ] w = (a - e a • (1 : A)) • ((1 : A) ⊗ₜ[ℂ] w) := by
            rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
          rw [h1]
          apply Submodule.smul_mem_smul _ Submodule.mem_top
          rw [RingHom.mem_ker]
          simp [Algebra.smul_def]
        | add y z hy hz =>
          have := Submodule.add_mem _ hy hz
          rw [map_add, tmul_add]
          convert this using 1
          abel
      have := key m
      rwa [hm, tmul_zero, sub_zero] at this
    · intro hm
      refine Submodule.smul_induction_on hm ?_ ?_
      · intro a ha n _
        rw [fiber_smul]
        have ha' : e a = 0 := ha
        rw [ha', zero_smul]
      · intro x y hx hy
        rw [map_add, hx, hy, add_zero]

end PartA

section PartB

variable {A M W L : Type} [CommRing A] [Algebra ℂ A]
  [AddCommGroup M] [Module A M] [Module ℂ M] [IsScalarTower ℂ A M]
  [AddCommGroup W] [Module ℂ W] [LieRing L] [LieAlgebra ℂ L]

omit [Module ℂ M] [IsScalarTower ℂ A M] [Algebra ℂ A] in
theorem coord_mem {K : Type} (bM : Module.Basis K A M) (J : Ideal A) (v : M)
    (hv : v ∈ J • (⊤ : Submodule A M)) (k : K) : bM.repr v k ∈ J := by
  refine Submodule.smul_induction_on hv ?_ ?_
  · intro a ha n _
    rw [map_smul, Finsupp.smul_apply, smul_eq_mul]
    exact J.mul_mem_right _ ha
  · intro x y hx hy
    rw [map_add, Finsupp.add_apply]
    exact J.add_mem hx hy

omit [IsScalarTower ℂ A M] in
theorem q_lc {K : Type} (e : A →ₐ[ℂ] ℂ) (q : M →ₗ[ℂ] W)
    (hq : ∀ a m, q (a • m) = e a • q m) (bM : Module.Basis K A M) (c : K →₀ ℂ) :
    q (Finsupp.linearCombination A bM (c.mapRange (algebraMap ℂ A) (map_zero _))) =
      Finsupp.linearCombination ℂ (fun k => q (bM k)) c := by
  rw [Finsupp.linearCombination_apply, Finsupp.linearCombination_apply,
    Finsupp.sum_mapRange_index (fun i => zero_smul A (bM i)), map_finsuppSum]
  refine Finsupp.sum_congr fun k _ => ?_
  rw [hq, AlgHom.commutes, Algebra.algebraMap_self, RingHom.id_apply]

/-- The fiber basis. -/
def fiberBasis {K : Type} (e : A →ₐ[ℂ] ℂ) (q : M →ₗ[ℂ] W) (hq : PresentsFiber e q)
    (bM : Module.Basis K A M) : Module.Basis K ℂ W :=
  Module.Basis.mk (v := fun k => q (bM k))
    (by
      rw [linearIndependent_iff]
      intro l hl
      rw [← q_lc e q hq.2.1 bM l] at hl
      have hm := (hq.2.2 _).mp hl
      ext k
      have hk := coord_mem bM _ _ hm k
      rw [Module.Basis.repr_linearCombination, Finsupp.mapRange_apply, RingHom.mem_ker] at hk
      have : e (algebraMap ℂ A (l k)) = l k := by
        rw [AlgHom.commutes, Algebra.algebraMap_self, RingHom.id_apply]
      rw [Finsupp.zero_apply, ← this]
      exact hk)
    (by
      intro w _
      obtain ⟨m, rfl⟩ := hq.1 w
      have hm : m ∈ Submodule.span A (Set.range bM) := by rw [bM.span_eq]; trivial
      refine Submodule.span_induction ?_ ?_ ?_ ?_ hm
      · rintro _ ⟨k, rfl⟩
        exact Submodule.subset_span ⟨k, rfl⟩
      · rw [map_zero]; exact Submodule.zero_mem _
      · intro x y _ _ hx hy
        rw [map_add]; exact Submodule.add_mem _ hx hy
      · intro a x _ hx
        rw [hq.2.1]
        exact Submodule.smul_mem _ _ hx)

omit [IsScalarTower ℂ A M] in
theorem fiberBasis_apply {K : Type} (e : A →ₐ[ℂ] ℂ) (q : M →ₗ[ℂ] W) (hq : PresentsFiber e q)
    (bM : Module.Basis K A M) (k : K) : fiberBasis e q hq bM k = q (bM k) := by
  simp [fiberBasis]

/-- The trivialization. -/
def triv {K : Type} (e : A →ₐ[ℂ] ℂ) (q : M →ₗ[ℂ] W) (hq : PresentsFiber e q)
    (bM : Module.Basis K A M) : M ≃ₗ[A] Bundle A W :=
  bM.equiv (Algebra.TensorProduct.basis A (fiberBasis e q hq bM)) (Equiv.refl K)

omit [IsScalarTower ℂ A M] in
theorem fiber_triv {K : Type} (e : A →ₐ[ℂ] ℂ) (q : M →ₗ[ℂ] W) (hq : PresentsFiber e q)
    (bM : Module.Basis K A M) (m : M) : fiber e (triv e q hq bM m) = q m := by
  have hm : m ∈ Submodule.span A (Set.range bM) := by rw [bM.span_eq]; trivial
  refine Submodule.span_induction ?_ ?_ ?_ ?_ hm
  · rintro _ ⟨k, rfl⟩
    rw [triv, Module.Basis.equiv_apply, Equiv.refl_apply, Algebra.TensorProduct.basis_apply,
      fiber_tmul, map_one, one_smul, fiberBasis_apply]
  · simp
  · intro x y _ _ hx hy
    rw [map_add, map_add, hx, hy, map_add]
  · intro a x _ hx
    rw [map_smul, fiber_smul, hx, hq.2.1]

end PartB

section PartB2

variable {A M W L : Type} [CommRing A] [Algebra ℂ A]
  [AddCommGroup M] [Module A M] [Module ℂ M] [IsScalarTower ℂ A M]
  [AddCommGroup W] [Module ℂ W] [LieRing L] [LieAlgebra ℂ L]

end PartB2

end

end OMA.S_mo_423714

-- Step H1 of mo-423714.R1: the accepted proof's `presents_fiber` and the trivialization `triv` /
-- `fiber_triv` built from a basis of the free module (the root's PartB).
theorem OMA.solution : OMA.R_mo_423714_R1.H1 := by
  intro A W _ _ _ _ e
  refine ⟨OMA.S_mo_423714.presents_fiber e, ?_⟩
  intro M _ _ _ _ _ q hq
  exact ⟨OMA.S_mo_423714.triv e q hq (Module.Free.chooseBasis A M),
    OMA.S_mo_423714.fiber_triv e q hq (Module.Free.chooseBasis A M)⟩
