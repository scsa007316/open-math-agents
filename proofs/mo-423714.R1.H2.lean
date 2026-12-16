import OMAReductions.R_mo_423714_R1
import Mathlib

open TensorProduct
open scoped TensorProduct

namespace OMA.S_mo_423714

noncomputable section

theorem end_lie {M : Type} [AddCommGroup M] [Module ℂ M] (f g : Module.End ℂ M) :
    ⁅f, g⁆ = f * g - g * f := rfl

section PartA

variable {A W L : Type} [CommRing A] [Algebra ℂ A]
  [AddCommGroup W] [Module ℂ W] [LieRing L] [LieAlgebra ℂ L]

theorem fiber_tmul (e : A →ₐ[ℂ] ℂ) (a : A) (w : W) :
    fiber (W := W) e (a ⊗ₜ w) = e a • w := by
  simp [fiber]

theorem diagonal_tmul (d : L →ₗ⁅ℂ⁆ Derivation ℂ A A) (s : L →ₗ⁅ℂ⁆ Module.End ℂ W)
    (x : L) (a : A) (w : W) :
    diagonal d s x (a ⊗ₜ w) = d x a ⊗ₜ w + a ⊗ₜ s x w := by
  simp [diagonal]

theorem diagonal_leibniz (d : L →ₗ⁅ℂ⁆ Derivation ℂ A A) (s : L →ₗ⁅ℂ⁆ Module.End ℂ W)
    (x : L) (a : A) (v : Bundle A W) :
    diagonal d s x (a • v) = d x a • v + a • diagonal d s x v := by
  induction v using TensorProduct.induction_on with
  | zero => simp
  | tmul a' w =>
    rw [TensorProduct.smul_tmul', smul_eq_mul, diagonal_tmul, diagonal_tmul, Derivation.leibniz,
      smul_add, TensorProduct.smul_tmul', TensorProduct.smul_tmul', TensorProduct.smul_tmul',
      smul_eq_mul, smul_eq_mul, smul_eq_mul, add_tmul, mul_comm a' (d x a)]
    abel
  | add y z hy hz => rw [smul_add, map_add, map_add, hy, hz, smul_add, smul_add]; abel

theorem diagonal_lie (d : L →ₗ⁅ℂ⁆ Derivation ℂ A A) (s : L →ₗ⁅ℂ⁆ Module.End ℂ W)
    (x y : L) : diagonal d s ⁅x, y⁆ = ⁅diagonal d s x, diagonal d s y⁆ := by
  apply TensorProduct.ext'
  intro a w
  rw [end_lie, LinearMap.sub_apply, Module.End.mul_apply, Module.End.mul_apply,
    diagonal_tmul, diagonal_tmul, diagonal_tmul, map_add, map_add, diagonal_tmul,
    diagonal_tmul, diagonal_tmul, diagonal_tmul, LieHom.map_lie, LieHom.map_lie,
    Derivation.commutator_apply, end_lie, LinearMap.sub_apply, Module.End.mul_apply,
    Module.End.mul_apply, sub_tmul, tmul_sub]
  abel

theorem fiber_diagonal (e : A →ₐ[ℂ] ℂ) (d : L →ₗ⁅ℂ⁆ Derivation ℂ A A)
    (s : L →ₗ⁅ℂ⁆ Module.End ℂ W) (hd : ∀ x a, e (d x a) = 0) (x : L) (v : Bundle A W) :
    fiber e (diagonal d s x v) = s x (fiber e v) := by
  induction v using TensorProduct.induction_on with
  | zero => simp
  | tmul a w =>
    rw [diagonal_tmul, map_add, fiber_tmul, fiber_tmul, fiber_tmul, hd, zero_smul, zero_add,
      map_smul]
  | add y z hy hz => rw [map_add, map_add, hy, hz, map_add, map_add]

theorem forget_apply (f : Module.End A (Bundle A W)) (v : Bundle A W) : forget f v = f v := rfl

theorem twisted_apply (d : L →ₗ⁅ℂ⁆ Derivation ℂ A A) (s : L →ₗ⁅ℂ⁆ Module.End ℂ W)
    (b : L →ₗ[ℂ] Module.End A (Bundle A W)) (x : L) (v : Bundle A W) :
    twisted d s b x v = diagonal d s x v + b x v := rfl

/-- The Lie homomorphism attached to a cocycle. -/
def twistedHom {e : A →ₐ[ℂ] ℂ} (d : L →ₗ⁅ℂ⁆ Derivation ℂ A A) (s : L →ₗ⁅ℂ⁆ Module.End ℂ W)
    (b : Cocycles e d s) : L →ₗ⁅ℂ⁆ Module.End ℂ (Bundle A W) where
  toFun x := twisted d s b.oneForm x
  map_add' x y := by
    refine LinearMap.ext fun v => ?_
    simp only [twisted_apply, LinearMap.add_apply, map_add]
    abel
  map_smul' c x := by
    refine LinearMap.ext fun v => ?_
    simp only [twisted_apply, LinearMap.smul_apply, map_smul, RingHom.id_apply, smul_add]
  map_lie' := by
    intro x y
    have hf := b.flat x y
    have e1 : twisted d s b.oneForm ⁅x, y⁆ = diagonal d s ⁅x, y⁆ + forget (b.oneForm ⁅x, y⁆) := rfl
    have e2 : ∀ z, twisted d s b.oneForm z = diagonal d s z + forget (b.oneForm z) :=
      fun _ => rfl
    rw [e1, e2 x, e2 y, hf, diagonal_lie]
    simp only [end_lie]
    noncomm_ring

/-- Action attached to a cocycle. -/
def toAction {e : A →ₐ[ℂ] ℂ} (d : L →ₗ⁅ℂ⁆ Derivation ℂ A A) (s : L →ₗ⁅ℂ⁆ Module.End ℂ W)
    (hd : ∀ x a, e (d x a) = 0) (b : Cocycles e d s) : Action e d s where
  rep := twistedHom d s b
  leibniz x a v := by
    show diagonal d s x (a • v) + b.oneForm x (a • v) =
      d x a • v + a • (diagonal d s x v + b.oneForm x v)
    rw [diagonal_leibniz, map_smul, smul_add, add_assoc]
  reduction x v := by
    change fiber e (twisted d s b.oneForm x v) = _
    rw [twisted_apply, map_add, b.vanishes, add_zero, fiber_diagonal e d s hd]

/-- One-form attached to an action. -/
def ofActionForm {e : A →ₐ[ℂ] ℂ} {d : L →ₗ⁅ℂ⁆ Derivation ℂ A A} {s : L →ₗ⁅ℂ⁆ Module.End ℂ W}
    (p : Action e d s) : L →ₗ[ℂ] Module.End A (Bundle A W) where
  toFun x :=
    { toFun := fun v => p.rep x v - diagonal d s x v
      map_add' := fun v w => by rw [map_add, map_add]; abel
      map_smul' := fun a v => by
        rw [p.leibniz, diagonal_leibniz, RingHom.id_apply, smul_sub]
        abel }
  map_add' x y := by
    refine LinearMap.ext fun v => ?_
    show p.rep (x + y) v - diagonal d s (x + y) v =
      (p.rep x v - diagonal d s x v) + (p.rep y v - diagonal d s y v)
    simp only [map_add, LinearMap.add_apply]
    abel
  map_smul' c x := by
    refine LinearMap.ext fun v => ?_
    show p.rep (c • x) v - diagonal d s (c • x) v = c • (p.rep x v - diagonal d s x v)
    simp only [map_smul, LinearMap.smul_apply, smul_sub]

theorem ofActionForm_apply {e : A →ₐ[ℂ] ℂ} {d : L →ₗ⁅ℂ⁆ Derivation ℂ A A}
    {s : L →ₗ⁅ℂ⁆ Module.End ℂ W} (p : Action e d s) (x : L) (v : Bundle A W) :
    ofActionForm p x v = p.rep x v - diagonal d s x v := rfl

/-- Cocycle attached to an action. -/
def ofAction {e : A →ₐ[ℂ] ℂ} (d : L →ₗ⁅ℂ⁆ Derivation ℂ A A) (s : L →ₗ⁅ℂ⁆ Module.End ℂ W)
    (hd : ∀ x a, e (d x a) = 0) (p : Action e d s) : Cocycles e d s where
  oneForm := ofActionForm p
  vanishes x v := by
    rw [ofActionForm_apply, map_sub, p.reduction, fiber_diagonal e d s hd, sub_self]
  flat x y := by
    refine LinearMap.ext fun v => ?_
    rw [forget_apply, ofActionForm_apply, LieHom.map_lie, diagonal_lie]
    simp only [end_lie, LinearMap.add_apply, LinearMap.sub_apply, Module.End.mul_apply,
      forget_apply, ofActionForm_apply, map_sub]
    abel

theorem twisted_ofAction {e : A →ₐ[ℂ] ℂ} (d : L →ₗ⁅ℂ⁆ Derivation ℂ A A)
    (s : L →ₗ⁅ℂ⁆ Module.End ℂ W) (hd : ∀ x a, e (d x a) = 0) (p : Action e d s) (x : L)
    (v : Bundle A W) : twisted d s (ofAction d s hd p).oneForm x v = p.rep x v := by
  rw [twisted_apply]
  change diagonal d s x v + (p.rep x v - diagonal d s x v) = _
  abel

theorem cocycles_ext {e : A →ₐ[ℂ] ℂ} {d : L →ₗ⁅ℂ⁆ Derivation ℂ A A}
    {s : L →ₗ⁅ℂ⁆ Module.End ℂ W} (b c : Cocycles e d s) (h : b.oneForm = c.oneForm) : b = c := by
  cases b; cases c; cases h; rfl

theorem action_ext {e : A →ₐ[ℂ] ℂ} {d : L →ₗ⁅ℂ⁆ Derivation ℂ A A}
    {s : L →ₗ⁅ℂ⁆ Module.End ℂ W} (b c : Action e d s) (h : b.rep = c.rep) : b = c := by
  cases b; cases c; cases h; rfl

/-- The equivalence between cocycles and actions. -/
def cocycleEquiv {e : A →ₐ[ℂ] ℂ} (d : L →ₗ⁅ℂ⁆ Derivation ℂ A A) (s : L →ₗ⁅ℂ⁆ Module.End ℂ W)
    (hd : ∀ x a, e (d x a) = 0) : Cocycles e d s ≃ Action e d s where
  toFun := toAction d s hd
  invFun := ofAction d s hd
  left_inv b := by
    apply cocycles_ext
    refine LinearMap.ext fun x => LinearMap.ext fun v => ?_
    change (twisted d s b.oneForm x v) - diagonal d s x v = b.oneForm x v
    rw [twisted_apply]
    abel
  right_inv p := by
    apply action_ext
    refine LieHom.ext fun x => LinearMap.ext fun v => ?_
    exact twisted_ofAction d s hd p x v

end PartA

section PartB

variable {A M W L : Type} [CommRing A] [Algebra ℂ A]
  [AddCommGroup M] [Module A M] [Module ℂ M] [IsScalarTower ℂ A M]
  [AddCommGroup W] [Module ℂ W] [LieRing L] [LieAlgebra ℂ L]

end PartB

section PartB2

variable {A M W L : Type} [CommRing A] [Algebra ℂ A]
  [AddCommGroup M] [Module A M] [Module ℂ M] [IsScalarTower ℂ A M]
  [AddCommGroup W] [Module ℂ W] [LieRing L] [LieAlgebra ℂ L]

end PartB2

end

end OMA.S_mo_423714

-- Step H2 of mo-423714.R1: the accepted proof's `cocycleEquiv` (the root's PartA uses `fun _ _ _ => rfl`).
theorem OMA.solution : OMA.R_mo_423714_R1.H2 := by
  intro A W L _ _ _ _ _ _ e d s hd
  exact ⟨OMA.S_mo_423714.cocycleEquiv d s hd, fun _ _ _ => rfl⟩
