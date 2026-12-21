import OMAStatements.S_mo_424869
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.GroupTheory.FiniteAbelian.Basic
import Mathlib.GroupTheory.Solvable
import Mathlib.LinearAlgebra.Determinant
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.PiTensorProduct.Basic
import Mathlib.LinearAlgebra.Trace
import Mathlib.RingTheory.HopfAlgebra.Convolution
import Mathlib.RingTheory.HopfAlgebra.MonoidAlgebra
import Mathlib.RingTheory.HopfAlgebra.TensorProduct

/-!
# Hopf Algebra, Weak Hopf Algebra, Fusion Ring, and Verlinde Structures on Intertwiner Algebras

Complete formal resolution of MathOverflow question 424869 (Jeanne Scott, 2022) on Hopf algebra,
Bohm-Nill-Szlachanyi weak Hopf algebra, dimension-preserving fusion ring, and orthogonal Verlinde
character table structures for mixed general-linear intertwiner algebras (including Okada's
120-dimensional fifth algebra), generic blob algebras, and generic Temperley-Lieb algebras over
fields of characteristic zero.
-/

section Helpers

open scoped TensorProduct

universe u v v' w w'

private noncomputable abbrev coRep (k : Type u) {A : Type v} [CommSemiring k] [AddCommMonoid A]
    [Module k A] [CoalgebraStruct k A] (a : A) :=
  Coalgebra.Repr.arbitrary k a

private lemma sum_counit_left {k : Type u} {A : Type v} [CommSemiring k] [AddCommMonoid A]
    [Module k A] [Coalgebra k A] (a : A) : ∑ i ∈ (coRep k a).index,
      Coalgebra.counit (R := k) ((coRep k a).left i) • (coRep k a).right i = a := by
  have h := congrArg (TensorProduct.lid k A) (Coalgebra.rTensor_counit_comul (R := k) a)
  rw [← (coRep k a).eq, map_sum, map_sum] at h; simpa using h

private lemma sum_counit_right {k : Type u} {A : Type v} [CommSemiring k] [AddCommMonoid A]
    [Module k A] [Coalgebra k A] (a : A) : ∑ i ∈ (coRep k a).index,
      Coalgebra.counit (R := k) ((coRep k a).right i) • (coRep k a).left i = a := by
  have h := congrArg (TensorProduct.rid k A) (Coalgebra.lTensor_counit_comul (R := k) a)
  rw [← (coRep k a).eq, map_sum, map_sum] at h; simpa using h

private lemma sum_coassoc {k : Type u} {A : Type v} {M : Type w} [CommSemiring k] [AddCommMonoid A]
    [Module k A] [Coalgebra k A] [AddCommMonoid M] [Module k M] (T : A ⊗[k] (A ⊗[k] A) →ₗ[k] M)
    (a : A) : (∑ i ∈ (coRep k a).index, ∑ j ∈ (coRep k ((coRep k a).left i)).index,
        T ((coRep k ((coRep k a).left i)).left j ⊗ₜ[k]
          ((coRep k ((coRep k a).left i)).right j ⊗ₜ[k] (coRep k a).right i))) =
      ∑ i ∈ (coRep k a).index, ∑ j ∈ (coRep k ((coRep k a).right i)).index,
        T ((coRep k a).left i ⊗ₜ[k] ((coRep k ((coRep k a).right i)).left j ⊗ₜ[k]
          (coRep k ((coRep k a).right i)).right j)) := by
  open LinearMap TensorProduct in
  have h := congrArg T (LinearMap.congr_fun (Coalgebra.coassoc (R := k) (A := A)) a)
  simp only [comp_apply, ← (coRep k a).eq, map_sum, rTensor_tmul, lTensor_tmul] at h
  simp_rw [← (coRep k _).eq, sum_tmul, tmul_sum, map_sum] at h; exact h

private theorem hopfTransportCore {k : Type u} {A : Type v} {B : Type w}
    [CommSemiring k] [Semiring A] [Semiring B] [instA : Algebra k A] [HopfAlgebra k B]
    (e : A ≃ₐ[k] B) : ∃ H : HopfAlgebra k A, H.toAlgebra = instA ∧
      (∀ x : A, @HopfAlgebra.antipode k A _ _ H.toHopfAlgebraStruct x =
        e.symm (HopfAlgebra.antipode k (e x))) ∧
      (∀ z : B, @TensorProduct.comm k _ _ _ _ _ H.toModule H.toModule
          (@Coalgebra.comul k _ _ _ H.toModule H.toCoalgebraStruct (e.symm z)) =
        @Coalgebra.comul k _ _ _ H.toModule H.toCoalgebraStruct (e.symm z) →
        TensorProduct.comm k B B (Coalgebra.comul (R := k) z) =
          Coalgebra.comul (R := k) z) := by
  open LinearMap TensorProduct Coalgebra HopfAlgebra in
  let es := e.symm.toLinearMap; let S : A →ₗ[k] A := es ∘ₗ antipode k ∘ₗ e.toLinearMap
  let cmA : A →ₐ[k] A ⊗[k] A := ((Algebra.TensorProduct.congr e e).symm.toAlgHom.comp
    (Bialgebra.comulAlgHom k B)).comp e.toAlgHom
  let cuA : A →ₐ[k] k := (Bialgebra.counitAlgHom k B).comp e.toAlgHom
  have hcm (a : A) : cmA a =
      ∑ i ∈ (coRep k (e a)).index, es ((coRep k (e a)).left i) ⊗ₜ[k] es ((coRep k (e a)).right i) :=
    by change (Algebra.TensorProduct.congr e e).symm (comul (e a)) = _
       rw [← (coRep k (e a)).eq, map_sum]; rfl
  have hcm_s (b : B) : cmA.toLinearMap (es b) =
      ∑ i ∈ (coRep k b).index, es ((coRep k b).left i) ⊗ₜ[k] es ((coRep k b).right i) :=
    (hcm (e.symm b)).trans (by rw [e.apply_symm_apply])
  have hcu (b : B) : cuA.toLinearMap (es b) = counit b := congrArg counit (e.apply_symm_apply b)
  have hcu1 (b c : B) : cuA.toLinearMap (es b) ⊗ₜ[k] es c =
      (1 : k) ⊗ₜ[k] es (counit (R := k) b • c) := by
    rw [hcu, es.map_smul, ← smul_tmul, smul_eq_mul, mul_one]
  have hcu2 (b c : B) : es b ⊗ₜ[k] cuA.toLinearMap (es c) =
      es (counit (R := k) c • b) ⊗ₜ[k] (1 : k) := by
    rw [hcu, es.map_smul, smul_tmul, smul_eq_mul, mul_one]
  have hS (b : B) : S (es b) = es (antipode k b) :=
    congrArg (es ∘ antipode k) (e.apply_symm_apply b)
  let instCo : Coalgebra k A :=
    { comul := cmA.toLinearMap, counit := cuA.toLinearMap
      coassoc := ext fun a => by
        change TensorProduct.assoc k A A A (cmA.toLinearMap.rTensor A (cmA a)) =
          cmA.toLinearMap.lTensor A (cmA a)
        rw [hcm, map_sum, map_sum, map_sum]
        simp_rw [rTensor_tmul, lTensor_tmul, hcm_s, sum_tmul, tmul_sum, map_sum]
        exact sum_coassoc (map es (map es es)) (e a)
      rTensor_counit_comp_comul := ext fun a => by
        change cuA.toLinearMap.rTensor A (cmA a) = (1 : k) ⊗ₜ[k] a
        rw [hcm, map_sum]; simp_rw [rTensor_tmul, hcu1, ← tmul_sum, ← map_sum es, sum_counit_left]
        exact congrArg _ (e.symm_apply_apply a)
      lTensor_counit_comp_comul := ext fun a => by
        change cuA.toLinearMap.lTensor A (cmA a) = a ⊗ₜ[k] (1 : k)
        rw [hcm, map_sum]; simp_rw [lTensor_tmul, hcu2, ← sum_tmul, ← map_sum es, sum_counit_right]
        exact congrArg (· ⊗ₜ[k] (1 : k)) (e.symm_apply_apply a) }
  exact ⟨{ instCo, instA with
    counit_one := map_one cuA, mul_compr₂_counit := ext₂ (map_mul cuA)
    comul_one := map_one cmA, mul_compr₂_comul := ext₂ (map_mul cmA), antipode := S
    mul_antipode_rTensor_comul := ext fun a => by
      change mul' k A (S.rTensor A (cmA a)) = algebraMap k A (cuA a)
      simp only [hcm, map_sum, rTensor_tmul, mul'_apply, hS]
      simp_rw [es, AlgEquiv.toLinearMap_apply, ← map_mul, ← map_sum e.symm,
        sum_antipode_mul_eq_algebraMap_counit, e.symm.commutes]; rfl
    mul_antipode_lTensor_comul := ext fun a => by
      change mul' k A (S.lTensor A (cmA a)) = algebraMap k A (cuA a)
      simp only [hcm, map_sum, lTensor_tmul, mul'_apply, hS]
      simp_rw [es, AlgEquiv.toLinearMap_apply, ← map_mul, ← map_sum e.symm,
        sum_mul_antipode_eq_algebraMap_counit, e.symm.commutes]; rfl },
    rfl, fun _ => rfl, fun z h => by
      let e2 := Algebra.TensorProduct.congr e e
      have hc (q) : TensorProduct.comm k A A (e2.symm q) = e2.symm (TensorProduct.comm k B B q) :=
        TensorProduct.induction_on q (by simp) (fun _ _ => rfl) fun _ _ a b => by simp [a, b]
      change TensorProduct.comm k A A (e2.symm (comul (e (e.symm z)))) =
        e2.symm (comul (e (e.symm z))) at h
      rw [e.apply_symm_apply, hc] at h; exact e2.symm.injective h⟩

private abbrev MultiMat (k : Type u) {r : ℕ} (d : Fin r → ℕ) : Type u :=
  ∀ i : Fin r, Matrix (Fin (d i)) (Fin (d i)) k

private def mmEU {k : Type u} [CommSemiring k] {r : ℕ} {d : Fin r → ℕ}
    (i : Fin r) (p q : Fin (d i)) : MultiMat k d :=
  Pi.single i (Matrix.single p q (1 : k))

private lemma mmEU_apply_same {k : Type u} [CommSemiring k] {r : ℕ} {d : Fin r → ℕ}
    (i : Fin r) (p q : Fin (d i)) :
    mmEU (k := k) (d := d) i p q i = Matrix.single p q (1 : k) := Pi.single_eq_same i _

private lemma mmEU_apply_ne {k : Type u} [CommSemiring k] {r : ℕ} {d : Fin r → ℕ}
    {i j : Fin r} (h : j ≠ i) (p q : Fin (d i)) :
    mmEU (k := k) (d := d) i p q j = 0 := Pi.single_eq_of_ne h _

private lemma mmEU_mul_same {k : Type u} [CommSemiring k] {r : ℕ} {d : Fin r → ℕ}
    (i : Fin r) (p q s t : Fin (d i)) :
    mmEU (k := k) (d := d) i p q * mmEU (k := k) (d := d) i s t =
      if q = s then mmEU (k := k) (d := d) i p t else 0 := by
  rw [mmEU, mmEU, ← Pi.single_mul]; split_ifs with h
  · rw [h, Matrix.single_mul_single_same, one_mul]; rfl
  · rw [Matrix.single_mul_single_of_ne _ _ _ _ h, Pi.single_zero]

private lemma mmEU_mul_ne {k : Type u} [CommSemiring k] {r : ℕ} {d : Fin r → ℕ} {i j : Fin r}
    (h : i ≠ j) (p q : Fin (d i)) (s t : Fin (d j)) :
    mmEU (k := k) (d := d) i p q * mmEU (k := k) (d := d) j s t = 0 := by
  ext l; by_cases hl : l = i <;> simp [hl, mmEU, h.symm]

private lemma mm_eq_sum_mmEU {k : Type u} [CommSemiring k] {r : ℕ} {d : Fin r → ℕ}
    (x : MultiMat k d) :
    x = ∑ i : Fin r, ∑ p : Fin (d i), ∑ q : Fin (d i),
      x i p q • mmEU (k := k) (d := d) i p q := by
  open Finset in
  ext j a b
  simp only [Finset.sum_apply, Pi.smul_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
  rw [sum_eq_single j (fun i _ hi => by simp [mmEU_apply_ne hi.symm]) (by simp)]
  simp only [mmEU_apply_same, Matrix.single_apply, mul_ite, mul_one, mul_zero]; symm
  refine (sum_eq_single a (fun p _ hp => sum_eq_zero fun _ _ => if_neg fun h => hp h.1)
    (by simp)).trans ?_
  rw [sum_eq_single b (fun q _ hq => if_neg fun h => hq h.2) (by simp), if_pos ⟨rfl, rfl⟩]

private lemma mm_one_eq_sum {k : Type u} [CommSemiring k] {r : ℕ} {d : Fin r → ℕ} :
    (1 : MultiMat k d) = ∑ i, ∑ p, mmEU i p p := by
  ext j a b; simp only [Pi.one_apply, Finset.sum_apply, Matrix.sum_apply, Matrix.one_apply]
  rw [Finset.sum_eq_single j (fun i _ hi => by simp [mmEU_apply_ne hi.symm]) (by simp)]
  simp only [mmEU_apply_same, Matrix.single_apply]
  rw [Finset.sum_eq_single a (fun p _ hp => if_neg fun h => hp h.1) (by simp)]; simp

private lemma mm_finrank (k : Type u) [Field k] {r : ℕ} (d : Fin r → ℕ) :
    Module.finrank k (MultiMat k d) = ∑ i : Fin r, d i ^ 2 := by
  simp [Module.finrank_pi_fintype, Module.finrank_matrix, sq]

private def mmEvalHom (k : Type u) [CommSemiring k] {r : ℕ} (d : Fin r → ℕ)
    (s : {i : Fin r // d i = 1}) : MultiMat k d →ₐ[k] k where
  toFun x := x s.1 ⟨0, s.2.symm ▸ Nat.one_pos⟩ ⟨0, s.2.symm ▸ Nat.one_pos⟩
  map_one' := rfl
  map_zero' := rfl
  map_add' _ _ := rfl
  map_mul' x y := by
    let p0 : Fin (d s.1) := ⟨0, s.2.symm ▸ Nat.one_pos⟩
    exact Finset.sum_eq_single (f := fun j => x s.1 p0 j * y s.1 j p0) p0
      (fun _ _ hp => (hp (Fin.ext (by omega))).elim) fun h => (h (Finset.mem_univ _)).elim
  commutes' _ := by simp [Algebra.algebraMap_eq_smul_one]

private lemma mm_algHom_exists (k : Type u) [CommRing k] [IsDomain k] {r : ℕ} (d : Fin r → ℕ)
    (g : MultiMat k d →ₐ[k] k) : ∃ s, ∀ x, g x = mmEvalHom k d s x := by
  open Finset in
  obtain ⟨i, _, hi⟩ := exists_ne_zero_of_sum_ne_zero (f := fun i => g (∑ p, mmEU i p p))
    (by rw [← map_sum, ← mm_one_eq_sum, map_one]; exact one_ne_zero)
  have hpos : 0 < d i := Nat.pos_of_ne_zero fun h0 =>
    hi (by rw [sum_eq_zero fun p _ => Fin.elim0 (h0 ▸ p), map_zero])
  have hdi : d i = 1 := by_contra fun _ => by
    let p0 : Fin (d i) := ⟨0, hpos⟩; let p1 : Fin (d i) := ⟨1, by omega⟩
    have h01 : g (mmEU i p0 p1) = 0 := mul_self_eq_zero.mp
      (by rw [← map_mul, mmEU_mul_same, if_neg (Fin.ne_of_val_ne one_ne_zero), map_zero])
    exact hi <| (map_sum g _ _).trans <| sum_eq_zero fun p _ => by
      rw [(by simp [mmEU_mul_same] : mmEU (k := k) i p p =
        mmEU i p p0 * (mmEU i p0 p1 * mmEU i p1 p0) * mmEU i p0 p)]; simp [map_mul, h01]
  let p0 : Fin (d i) := ⟨0, hdi.symm ▸ Nat.one_pos⟩
  have hsub (p : Fin (d i)) : p = p0 := Fin.ext (by omega)
  have hgi : g (mmEU i p0 p0) = 1 := mul_left_cancel₀
    (fun h0 => hi (by rwa [sum_eq_single p0 (fun p _ hp => (hp (hsub p)).elim) (by simp)]))
    (by rw [← map_mul, mmEU_mul_same, if_pos rfl, mul_one])
  refine ⟨⟨i, hdi⟩, fun x => ?_⟩; conv_lhs => rw [mm_eq_sum_mmEU x]
  simp only [map_sum, map_smul, smul_eq_mul]
  rw [sum_eq_single i (fun j _ hj => sum_eq_zero fun p _ => sum_eq_zero fun q _ => by
        rw [← one_mul (g (mmEU j p q)), ← hgi, ← map_mul, mmEU_mul_ne hj.symm, map_zero, mul_zero])
      (by simp), sum_eq_single p0 (fun p _ hp => (hp (hsub p)).elim) (by simp),
    sum_eq_single p0 (fun q _ hq => (hq (hsub q)).elim) (by simp), hgi, mul_one]; rfl

private noncomputable def mmAlgHomEquiv (k : Type u) [CommRing k] [IsDomain k] {r : ℕ}
    (d : Fin r → ℕ) : (MultiMat k d →ₐ[k] k) ≃ {i : Fin r // d i = 1} where
  toFun g := (mm_algHom_exists k d g).choose
  invFun := mmEvalHom k d
  left_inv g := AlgHom.ext fun x => ((mm_algHom_exists k d g).choose_spec x).symm
  right_inv s := Subtype.ext <| by_contra fun hne => by
    let p0 : Fin (d s.1) := ⟨0, s.2.symm ▸ Nat.one_pos⟩
    have ht := (mm_algHom_exists k d (mmEvalHom k d s)).choose_spec (mmEU (k := k) s.1 p0 p0)
    change mmEU (k := k) s.1 p0 p0 s.1 p0 p0 = mmEU (k := k) s.1 p0 p0 _ _ _ at ht
    rw [mmEU_apply_same, mmEU_apply_ne hne] at ht; simp at ht

private noncomputable instance mmAlgHomFintype (k : Type u) [CommRing k] [IsDomain k]
    {r : ℕ} (d : Fin r → ℕ) : Fintype (MultiMat k d →ₐ[k] k) :=
  Fintype.ofEquiv _ (mmAlgHomEquiv k d).symm

private structure ActMod {k : Type u} {A : Type v} {V : Type w} [CommRing k] [Ring A] [Algebra k A]
    [AddCommGroup V] [Module k V] (ρ : A →ₐ[k] Module.End k V) where val : V

private instance actModAddGroup {k : Type u} {A : Type v} {V : Type w} [CommRing k] [Ring A]
    [Algebra k A] [AddCommGroup V] [Module k V] (ρ : A →ₐ[k] Module.End k V) :
    AddCommGroup (ActMod ρ) where
  zero := ⟨0⟩
  add x y := ⟨x.1 + y.1⟩
  neg x := ⟨-x.1⟩
  sub x y := ⟨x.1 - y.1⟩
  nsmul n x := ⟨n • x.1⟩
  zsmul n x := ⟨n • x.1⟩
  add_assoc a b c := congrArg ActMod.mk (add_assoc a.1 b.1 c.1)
  zero_add a := congrArg ActMod.mk (zero_add a.1)
  add_zero a := congrArg ActMod.mk (add_zero a.1)
  add_comm a b := congrArg ActMod.mk (add_comm a.1 b.1)
  sub_eq_add_neg a b := congrArg ActMod.mk (sub_eq_add_neg a.1 b.1)
  neg_add_cancel a := congrArg ActMod.mk (neg_add_cancel a.1)
  nsmul_zero a := congrArg ActMod.mk (zero_nsmul a.1)
  nsmul_succ n a := congrArg ActMod.mk (succ_nsmul a.1 n)
  zsmul_zero' a := congrArg ActMod.mk (zero_zsmul a.1)
  zsmul_succ' n a := congrArg ActMod.mk (SubNegMonoid.zsmul_succ' n a.1)
  zsmul_neg' n a := congrArg ActMod.mk (SubNegMonoid.zsmul_neg' n a.1)

private instance actModModuleK {k : Type u} {A : Type v} {V : Type w} [CommRing k] [Ring A]
    [Algebra k A] [AddCommGroup V] [Module k V] (ρ : A →ₐ[k] Module.End k V) :
    Module k (ActMod ρ) where
  smul c x := ⟨c • x.1⟩
  one_smul x := congrArg ActMod.mk (one_smul k x.1)
  mul_smul c d x := congrArg ActMod.mk (mul_smul c d x.1)
  smul_zero c := congrArg ActMod.mk (smul_zero c)
  smul_add c x y := congrArg ActMod.mk (smul_add c x.1 y.1)
  add_smul c d x := congrArg ActMod.mk (add_smul c d x.1)
  zero_smul x := congrArg ActMod.mk (zero_smul k x.1)

private def actModEquiv {k : Type u} {A : Type v} {V : Type w} [CommRing k] [Ring A] [Algebra k A]
    [AddCommGroup V] [Module k V] (ρ : A →ₐ[k] Module.End k V) : ActMod ρ ≃ₗ[k] V :=
  ⟨⟨⟨ActMod.val, fun _ _ => rfl⟩, fun _ _ => rfl⟩, ActMod.mk, fun ⟨_⟩ => rfl, fun _ => rfl⟩

private instance actModFinite {k : Type u} {A : Type v} {V : Type w} [CommRing k] [Ring A]
    [Algebra k A] [AddCommGroup V] [Module k V] [Module.Finite k V] (ρ : A →ₐ[k] Module.End k V) :
    Module.Finite k (ActMod ρ) := .equiv (actModEquiv ρ).symm

private instance actModModuleA {k : Type u} {A : Type v} {V : Type w} [CommRing k] [Ring A]
    [Algebra k A] [AddCommGroup V] [Module k V] (ρ : A →ₐ[k] Module.End k V) :
    Module A (ActMod ρ) where
  smul a x := ⟨ρ a x.1⟩
  one_smul x := congrArg ActMod.mk (LinearMap.congr_fun (map_one ρ) x.1)
  mul_smul a b x := congrArg ActMod.mk (LinearMap.congr_fun (map_mul ρ a b) x.1)
  smul_zero a := congrArg ActMod.mk (map_zero (ρ a))
  smul_add a x y := congrArg ActMod.mk (map_add (ρ a) x.1 y.1)
  add_smul a b x := congrArg ActMod.mk (LinearMap.congr_fun (map_add ρ a b) x.1)
  zero_smul x := congrArg ActMod.mk (LinearMap.congr_fun (map_zero ρ) x.1)

private instance actModTower {k : Type u} {A : Type v} {V : Type w} [CommRing k] [Ring A]
    [Algebra k A] [AddCommGroup V] [Module k V] (ρ : A →ₐ[k] Module.End k V) :
    IsScalarTower k A (ActMod ρ) :=
  ⟨fun c a x => congrArg ActMod.mk (LinearMap.congr_fun (map_smul ρ c a) x.1)⟩

private structure FRing (r : ℕ) where
  mul : Fin r → Fin r → Fin r → ℕ
  one : Fin r
  dual : Fin r → Fin r
  mul_assoc : ∀ i j l m,
    ∑ s : Fin r, mul i j s * mul s l m = ∑ s : Fin r, mul i s m * mul j l s
  one_mul : ∀ j m, mul one j m = if m = j then 1 else 0
  mul_one : ∀ i m, mul i one m = if m = i then 1 else 0
  dual_invol : ∀ i, dual (dual i) = i
  dual_left : ∀ i j, mul (dual i) j one = if i = j then 1 else 0
  dual_right : ∀ i j, mul i (dual j) one = if i = j then 1 else 0

private class PlainHopf (k : Type u) (A : Type v) [CommRing k] [Ring A] [Algebra k A]
    extends Coalgebra k A where
  antipode : A →ₗ[k] A
  hcu : counit 1 = 1 ∧ ∀ a b, counit (a * b) = counit a * counit b
  hcm : comul 1 = 1 ∧ ∀ a b, comul (a * b) = comul a * comul b
  antipode_l : LinearMap.mul' k A ∘ₗ antipode.rTensor A ∘ₗ comul = Algebra.linearMap k A ∘ₗ counit
  antipode_r : LinearMap.mul' k A ∘ₗ antipode.lTensor A ∘ₗ comul = Algebra.linearMap k A ∘ₗ counit

private instance plainHopfInst {k : Type u} [CommRing k] {r : ℕ} {d : Fin r → ℕ}
    [H : PlainHopf k (MultiMat k d)] : HopfAlgebra k (MultiMat k d) :=
  { H.toCoalgebra, (inferInstance : Algebra k (MultiMat k d)) with
    counit_one := H.hcu.1, mul_compr₂_counit := LinearMap.ext₂ H.hcu.2, antipode := H.antipode
    comul_one := H.hcm.1, mul_compr₂_comul := LinearMap.ext₂ H.hcm.2
    mul_antipode_rTensor_comul := H.antipode_l, mul_antipode_lTensor_comul := H.antipode_r }

private noncomputable def hopfCharMul {k : Type u} {A : Type v} [CommRing k] [Ring A]
    [Bialgebra k A] (g h : A →ₐ[k] k) : A →ₐ[k] k :=
  (Algebra.TensorProduct.lmul' k (S := k)).comp
    ((Algebra.TensorProduct.map g h).comp (Bialgebra.comulAlgHom k A))

private lemma hopfChar_mul_apply {k : Type u} {A : Type v} [CommRing k] [Ring A] [Bialgebra k A]
    (g h : A →ₐ[k] k) (a : A) : hopfCharMul g h a =
      ∑ i ∈ (coRep k a).index, g ((coRep k a).left i) * h ((coRep k a).right i) := by
  change Algebra.TensorProduct.lmul' k ((Algebra.TensorProduct.map g h) (Coalgebra.comul a)) = _
  rw [← (coRep k a).eq, map_sum, map_sum]; rfl

private noncomputable instance hopfCharGroup {k : Type u} {A : Type v} [CommRing k] [Ring A]
    [HopfAlgebra k A] : Group (A →ₐ[k] k) :=
  let toC (g : A →ₐ[k] k) : WithConv (A →ₗ[k] k) := .toConv g.toLinearMap
  have hmul (g h) : toC (hopfCharMul g h) = toC g * toC h :=
    LinearMap.convMul_def (toC g) (toC h) ▸
    congrArg WithConv.toConv (LinearMap.ext fun a => (hopfChar_mul_apply g h a).trans <| by
      rw [LinearMap.comp_apply, LinearMap.comp_apply, ← (coRep k a).eq, map_sum, map_sum]; rfl)
  have hone : toC (Bialgebra.counitAlgHom k A) = 1 :=
    LinearMap.convOne_def (R := k) (C := A) (A := k) ▸ congrArg WithConv.toConv (by ext; simp)
  have hinj {g h} (e : toC g = toC h) : g = h :=
    AlgHom.ext (LinearMap.congr_fun (congrArg WithConv.ofConv e))
  let invFn (g : A →ₐ[k] k) : A →ₐ[k] k :=
    { (g.toLinearMap ∘ₗ HopfAlgebra.antipode k).toAddMonoidHom with
      map_one' := by simp, commutes' := fun _ => by simp [Algebra.algebraMap_eq_smul_one]
      map_mul' := fun _ _ => by simp [HopfAlgebra.antipode_mul_antidistrib, mul_comm] }
  { mul := hopfCharMul, one := Bialgebra.counitAlgHom k A, inv := invFn
    mul_assoc := fun a b c => hinj <| by
      change toC (hopfCharMul (hopfCharMul a b) c) = toC (hopfCharMul a (hopfCharMul b c))
      simp only [hmul, mul_assoc]
    one_mul := fun a => hinj <| (hmul (Bialgebra.counitAlgHom k A) a).trans (by rw [hone, one_mul])
    mul_one := fun a => hinj <| (hmul a (Bialgebra.counitAlgHom k A)).trans (by rw [hone, mul_one])
    inv_mul_cancel := fun g => AlgHom.ext fun a => (hopfChar_mul_apply (invFn g) g a).trans <| by
      change ∑ i ∈ _, g (HopfAlgebra.antipode k _) * g _ = Coalgebra.counit a
      simp_rw [← map_mul, ← map_sum, HopfAlgebra.sum_antipode_mul_eq_algebraMap_counit, g.commutes]
      rfl }

private structure MatchedPair (B : Type v) (A : Type w) [Group B] [Group A] where
  lact : A → B → B
  ract : A → B → A
  lact_one : ∀ x, lact 1 x = x
  lact_mul : ∀ a a' x, lact (a * a') x = lact a (lact a' x)
  lact_unit : ∀ a, lact a 1 = 1
  ract_one : ∀ a, ract a 1 = a
  ract_mul : ∀ a x y, ract a (x * y) = ract (ract a x) y
  ract_unit : ∀ x, ract 1 x = 1
  compat_left : ∀ a x y, lact a (x * y) = lact a x * lact (ract a x) y
  compat_right : ∀ a a' x, ract (a * a') x = ract a (lact a' x) * ract a' x
private lemma mp_linv {B A} [Group B] [Group A] (M : MatchedPair B A) (a : A) (x : B) :
    M.lact a⁻¹ (M.lact a x) = x ∧ M.lact a (M.lact a⁻¹ x) = x :=
  ⟨by rw [← M.lact_mul, inv_mul_cancel, M.lact_one],
   by rw [← M.lact_mul, mul_inv_cancel, M.lact_one]⟩
private lemma mp_linj {B A} [Group B] [Group A] (M : MatchedPair B A) (a : A) :
    Function.Injective (M.lact a) := fun x y h => by
  rw [← (mp_linv M a x).1, h, (mp_linv M a y).1]
private lemma mp_iact {B A} [Group B] [Group A] (M : MatchedPair B A) (a : A) (x : B) :
    M.lact (M.ract a x) x⁻¹ = (M.lact a x)⁻¹ ∧ M.ract a⁻¹ x = (M.ract a (M.lact a⁻¹ x))⁻¹ :=
  ⟨mul_left_cancel <| by rw [← M.compat_left, mul_inv_cancel, M.lact_unit, mul_inv_cancel],
   mul_left_cancel <| by rw [← M.compat_right, mul_inv_cancel, M.ract_unit, mul_inv_cancel]⟩
private abbrev mpTw {B A} [Group B] [Group A] (M : MatchedPair B A) (a : A) (x : B) :=
  M.ract a (M.lact a⁻¹ x)
private def mpOfFact {G B A} [Group G] [Group B] [Group A] (ιB : B →* G) (ιA : A →* G)
    (f : G ≃ B × A) (hf : ∀ p, f.symm p = ιB p.1 * ιA p.2) : MatchedPair B A :=
  have hr (a x) : ιB (f (ιA a * ιB x)).1 * ιA (f (ιA a * ιB x)).2 = ιA a * ιB x := by
    rw [← hf, f.symm_apply_apply]
  have hu {x y a b} (h : ιB x * ιA a = ιB y * ιA b) : x = y ∧ a = b :=
    Prod.mk.inj <| f.symm.injective <| by rw [hf, hf, h]
  have h1 (x) := hu ((hr 1 x).trans (by simp)); have ha (a) := hu ((hr a 1).trans (by simp))
  have hL (a b x) : _ ∧ _ := by
    let p := f (ιA b * ιB x); let q := f (ιA a * ιB p.1)
    exact hu (y := q.1) (b := q.2 * p.2) <| (hr (a * b) x).trans <| by
      rw [ιA.map_mul, mul_assoc, ← hr b x, ← mul_assoc, ← hr a p.1, mul_assoc, ← ιA.map_mul]
  have hR (a x y) : _ ∧ _ := by
    let p := f (ιA a * ιB x); let q := f (ιA p.2 * ιB y)
    exact hu (y := p.1 * q.1) (b := q.2) <| (hr a (x * y)).trans <| by
      rw [ιB.map_mul, ← mul_assoc, ← hr a x, mul_assoc, ← hr p.2 y, ← mul_assoc, ← ιB.map_mul]
  ⟨fun a x => (f (ιA a * ιB x)).1, fun a x => (f (ιA a * ιB x)).2, fun x => (h1 x).1,
   fun a b x => (hL a b x).1, fun a => (ha a).1, fun a => (ha a).2, fun a x y => (hR a x y).2,
   fun x => (h1 x).2, fun a x y => (hR a x y).1, fun a b x => (hL a b x).2⟩
private structure Bicross (k : Type u) {B : Type v} {A : Type w} [Group B] [Group A]
    (M : MatchedPair B A) where
  val : B × A → k
private lemma bc_ext {k : Type u} {B : Type v} {A : Type w} [Group B] [Group A]
    {M : MatchedPair B A} {f g : Bicross k M} (h : f.val = g.val) : f = g := by
  cases f; cases g; exact congrArg Bicross.mk h
private instance bcAddCommGroup (k : Type u) {B : Type v} {A : Type w} [Group B] [Group A]
    (M : MatchedPair B A) [CommRing k] : AddCommGroup (Bicross k M) where
  zero := ⟨0⟩; add f g := ⟨f.val + g.val⟩; neg f := ⟨-f.val⟩; sub f g := ⟨f.val - g.val⟩
  nsmul n f := ⟨n • f.val⟩; zsmul n f := ⟨n • f.val⟩
  add_assoc _ _ _ := bc_ext (add_assoc _ _ _); zero_add _ := bc_ext (zero_add _)
  add_zero _ := bc_ext (add_zero _); add_comm _ _ := bc_ext (add_comm _ _)
  neg_add_cancel _ := bc_ext (neg_add_cancel _); sub_eq_add_neg _ _ := bc_ext (sub_eq_add_neg _ _)
  nsmul_zero _ := bc_ext (zero_smul _ _); nsmul_succ n f := bc_ext (succ_nsmul f.val n)
  zsmul_zero' _ := bc_ext (zero_smul _ _)
  zsmul_succ' n f := bc_ext (SubNegMonoid.zsmul_succ' n f.val)
  zsmul_neg' n f := bc_ext (SubNegMonoid.zsmul_neg' n f.val)
private instance bcFintype {k : Type u} {B : Type v} {A : Type w} [Group B] [Group A]
    {M : MatchedPair B A} [CommRing k] [Fintype B] [DecidableEq B] [Fintype A] [DecidableEq A] :
    Ring (Bicross k M) :=
  let c (r : k) : Bicross k M := ⟨fun p => if p.2 = 1 then r else 0⟩
  { bcAddCommGroup k M with
    one := c 1, natCast n := c n, intCast n := c n
    mul f g := ⟨fun p => ∑ a, f.val (p.1, a) * g.val (M.lact a⁻¹ p.1, a⁻¹ * p.2)⟩
    left_distrib f g h := bc_ext <| funext fun _ => by
      change ∑ a, f.val _ * (g.val _ + h.val _) = _; simp_rw [mul_add, Finset.sum_add_distrib]; rfl
    right_distrib f g h := bc_ext <| funext fun _ => by
      change ∑ a, (f.val _ + g.val _) * h.val _ = _; simp_rw [add_mul, Finset.sum_add_distrib]; rfl
    zero_mul _ := bc_ext <| funext fun _ => Finset.sum_eq_zero fun _ _ => zero_mul _
    mul_zero _ := bc_ext <| funext fun _ => Finset.sum_eq_zero fun _ _ => mul_zero _
    one_mul _ := bc_ext <| funext fun _ => by
      change ∑ a : A, (if a = 1 then (1 : k) else 0) * _ = _; simp [M.lact_one]
    mul_one _ := bc_ext <| funext fun _ => by
      change ∑ a : A, _ * (if a⁻¹ * _ = 1 then (1 : k) else 0) = _; simp [inv_mul_eq_one]
    mul_assoc _ _ _ := bc_ext <| funext fun _ => by
      change (∑ _, (∑ _, _) * _) = ∑ _, _ * ∑ _, _
      simp_rw [Finset.sum_mul, Finset.mul_sum, mul_assoc]; rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun a _ => Fintype.sum_equiv (.mulLeft a⁻¹) _ _ fun _ => by
        simp [← M.lact_mul, mul_assoc]
    natCast_zero := bc_ext <| funext fun _ => by simp only [c, Nat.cast_zero, ite_self]; rfl
    natCast_succ n := bc_ext <| funext fun p => by
      change (c _).val p = (c n).val p + (c 1).val p; dsimp [c]; split_ifs <;> simp
    intCast_ofNat n := bc_ext <| funext fun p => by
      change (c _).val p = (c (n : ℕ)).val p; simp [c]
    intCast_negSucc n := bc_ext <| funext fun p => by
      change (c _).val p = -(c (n + 1 : ℕ)).val p; dsimp [c]; split_ifs <;> simp }
private instance bcModule (k : Type u) {B : Type v} {A : Type w} [Group B] [Group A]
    (M : MatchedPair B A) [CommRing k] [Fintype B] [DecidableEq B] [Fintype A] [DecidableEq A] :
    Module k (Bicross k M) where
  smul c f := ⟨c • f.val⟩; one_smul f := bc_ext (one_smul k f.val)
  mul_smul c d f := bc_ext (mul_smul c d f.val); smul_zero c := bc_ext (smul_zero c)
  smul_add c f g := bc_ext (smul_add c f.val g.val); add_smul c d f := bc_ext (add_smul c d f.val)
  zero_smul f := bc_ext (zero_smul k f.val)
private instance bcAlgebra (k : Type u) {B : Type v} {A : Type w} [Group B] [Group A]
    (M : MatchedPair B A) [CommRing k] [Fintype B] [DecidableEq B] [Fintype A] [DecidableEq A] :
    Algebra k (Bicross k M) :=
  Algebra.ofModule
    (fun c f g => bc_ext <| funext fun _ => by
      change ∑ a, c * f.val _ * g.val _ = c * ∑ a, _; simp_rw [Finset.mul_sum, mul_assoc])
    (fun c f g => bc_ext <| funext fun _ => by
      change ∑ a, f.val _ * (c * g.val _) = c * ∑ a, _; simp_rw [Finset.mul_sum, mul_left_comm])
private def bcE {k : Type u} {B : Type v} {A : Type w} [Group B] [Group A]
    {M : MatchedPair B A} [CommRing k] [DecidableEq B] [DecidableEq A]
    (x : B) (a : A) : Bicross k M := ⟨Pi.single (x, a) 1⟩
private lemma bc_val_sum {k : Type u} {B : Type v} {A : Type w} [Group B] [Group A]
    {M : MatchedPair B A} [CommRing k] {ι : Type v'} (s : Finset ι) (g : ι → Bicross k M) (p) :
    (∑ i ∈ s, g i).val p = ∑ i ∈ s, (g i).val p :=
  map_sum (AddMonoidHom.mk' (fun q : Bicross k M => q.val p) fun _ _ => rfl) g s
private def bcLin {k B A} {W : Type v'} [Group B] [Group A] {M : MatchedPair B A} [CommRing k]
    [AddCommGroup W] [Module k W] [Fintype B] [DecidableEq B] [Fintype A] [DecidableEq A]
    (φ : B → A → W) : Bicross k M →ₗ[k] W where
  toFun f := ∑ x, ∑ a, f.val (x, a) • φ x a
  map_add' f g := by
    change ∑ x, ∑ a, (f.val _ + g.val _) • _ = _; simp only [add_smul, Finset.sum_add_distrib]
  map_smul' _ _ := by simp only [RingHom.id_apply, Finset.smul_sum, ← mul_smul]; rfl
private lemma bcLin_bcE {k B A} {W : Type v'} [Group B] [Group A] {M : MatchedPair B A}
    [CommRing k] [AddCommGroup W] [Module k W] [Fintype B] [DecidableEq B] [Fintype A]
    [DecidableEq A] (φ : B → A → W) (x : B) (a : A) :
    bcLin (k := k) (M := M) φ (bcE x a) = φ x a := by
  simp [bcLin, bcE, Pi.single_apply, Prod.ext_iff, ite_and]
private lemma bc_eq_sum {k : Type u} {B : Type v} {A : Type w} [Group B] [Group A]
    {M : MatchedPair B A} [CommRing k] [Fintype B] [DecidableEq B] [Fintype A] [DecidableEq A]
    (f : Bicross k M) : f = ∑ x : B, ∑ a : A, f.val (x, a) • bcE x a :=
  bc_ext <| funext fun p => by
    simp_rw [bc_val_sum]; change f.val p = ∑ x, ∑ a, f.val (x, a) * (bcE x a).val p
    rcases p with ⟨_, _⟩; simp [bcE, Pi.single_apply, Prod.ext_iff, ite_and]
private lemma bcE_mul {k B A} [Group B] [Group A] {M : MatchedPair B A} [CommRing k] [Fintype B]
    [DecidableEq B] [Fintype A] [DecidableEq A] (x y : B) (a b : A) :
    bcE (k := k) (M := M) x a * bcE y b = if x = M.lact a y then bcE x (a * b) else 0 :=
  bc_ext <| funext fun ⟨z, c⟩ => by
    have hl : M.lact a⁻¹ x = y ↔ x = M.lact a y :=
      ⟨fun h => h ▸ (mp_linv M a x).2.symm, fun h => h.symm ▸ (mp_linv M a y).1⟩
    change ∑ d, (bcE x a).val (z, d) * (bcE y b).val (M.lact d⁻¹ z, d⁻¹ * c) = _
    rw [Finset.sum_eq_single a (fun _ _ h => by simp [bcE, Pi.single_apply, Prod.ext_iff, h])
      (by simp)]
    by_cases hz : z = x <;> by_cases h : x = M.lact a y
    · subst z; simp [bcE, Pi.single_apply, Prod.ext_iff, inv_mul_eq_iff_eq_mul, h,
        (mp_linv M a y).1]
    · subst z; simp only [bcE, Pi.single_apply, Prod.ext_iff, inv_mul_eq_iff_eq_mul, mt hl.mp h,
        h, false_and, ↓reduceIte, mul_zero]; rfl
    · simp [bcE, Pi.single_apply, Prod.ext_iff, h, h.symm ▸ hz]
    · simp only [bcE, Pi.single_apply, Prod.ext_iff, hz, h, false_and, ↓reduceIte, zero_mul]; rfl
private def bcAntipode (k : Type u) {B : Type v} {A : Type w} [Group B] [Group A]
    (M : MatchedPair B A) [CommRing k] [Fintype B] [DecidableEq B] [Fintype A] [DecidableEq A] :
    Bicross k M →ₗ[k] Bicross k M := bcLin fun y a => bcE (M.lact a⁻¹ y)⁻¹ (mpTw M a y)⁻¹
private lemma bc_lin_ext {k B A} {W : Type v'} [Group B] [Group A] {M : MatchedPair B A}
    [CommRing k] [AddCommGroup W] [Module k W] [Fintype B] [DecidableEq B] [Fintype A]
    [DecidableEq A] {F G : Bicross k M →ₗ[k] W} (h : ∀ x a, F (bcE x a) = G (bcE x a)) :
    F = G := LinearMap.ext fun f => by rw [bc_eq_sum f]; simp only [map_sum, map_smul, h]
private lemma bcAntipode_involutive (k : Type u) {B : Type v} {A : Type w} [Group B] [Group A]
    (M : MatchedPair B A) [CommRing k] [Fintype B] [DecidableEq B] [Fintype A] [DecidableEq A]
    (f : Bicross k M) : bcAntipode k M (bcAntipode k M f) = f :=
  LinearMap.congr_fun (bc_lin_ext (F := bcAntipode k M ∘ₗ bcAntipode k M) (G := .id) fun y a => by
    simp only [LinearMap.comp_apply, LinearMap.id_apply, bcAntipode, bcLin_bcE, inv_inv,
      (mp_iact M a _).1, (mp_linv M a y).2]
    refine congrArg (bcE y) ?_; dsimp only [mpTw]
    rw [inv_inv, (mp_iact M _ _).2, (mp_linv M _ _).1, ← M.ract_mul, mul_inv_cancel,
      M.ract_one, inv_inv]) f
private instance bcHopfAlgebra (k : Type u) {B : Type v} {A : Type w} [Group B] [Group A]
    (M : MatchedPair B A) [CommRing k] [Fintype B] [DecidableEq B] [Fintype A] [DecidableEq A] :
    HopfAlgebra k (Bicross k M) :=
  let Δ : Bicross k M →ₗ[k] Bicross k M ⊗[k] Bicross k M :=
    bcLin fun z a => ∑ x, bcE x a ⊗ₜ[k] bcE (x⁻¹ * z) (mpTw M a x)
  let ε : Bicross k M →ₗ[k] k :=
    ⟨⟨fun f => ∑ a, f.val (1, a), fun _ _ => Finset.sum_add_distrib⟩,
      fun c f => (Finset.mul_sum Finset.univ (fun a => f.val (1, a)) c).symm⟩
  have hΔ (z a) : Δ (bcE z a) = ∑ x, bcE x a ⊗ₜ[k] bcE (x⁻¹ * z) (mpTw M a x) := bcLin_bcE _ z a
  have hε (z a) : ε (bcE z a) = if z = 1 then 1 else 0 := by
    change ∑ b, (bcE z a).val _ = _; simp [bcE, Pi.single_apply, Prod.ext_iff, ite_and, eq_comm]
  have h1 : (1 : Bicross k M) = ∑ x, bcE x 1 := bc_ext <| funext fun p => by
    rw [bc_val_sum]; change (if p.2 = 1 then _ else _) = _
    simp [bcE, Pi.single_apply, Prod.ext_iff, ite_and]
  have htr (a u v) : mpTw M (mpTw M a u) v = mpTw M a (u * v) := by
    simp only [mpTw, M.compat_left, M.ract_mul, (mp_iact M a u).2]
  { comul := Δ, counit := ε, antipode := bcAntipode k M
    coassoc := bc_lin_ext fun z a => by
      simp only [LinearMap.comp_apply, hΔ, map_sum, LinearMap.rTensor_tmul, LinearMap.lTensor_tmul,
        TensorProduct.sum_tmul, TensorProduct.tmul_sum, LinearEquiv.coe_coe,
        TensorProduct.assoc_tmul]
      exact Finset.sum_comm.trans <| Finset.sum_congr rfl fun u _ =>
        Fintype.sum_equiv (Equiv.mulLeft u⁻¹) _ _ fun _ => by
          simp only [Equiv.coe_mulLeft, htr, mul_inv_cancel_left, mul_inv_rev, inv_inv, mul_assoc]
    rTensor_counit_comp_comul := bc_lin_ext fun _ _ => by
      rw [LinearMap.comp_apply, hΔ, map_sum, Finset.sum_eq_single 1
        (fun _ _ h => by simp [hε, h]) (by simp)]; simp [hε, mpTw, M.lact_unit, M.ract_one]
    lTensor_counit_comp_comul := bc_lin_ext fun z _ => by
      rw [LinearMap.comp_apply, hΔ, map_sum, Finset.sum_eq_single z
        (fun _ _ h => by simp [hε, inv_mul_eq_one, h]) (by simp)]; simp [hε]
    counit_one := by change ∑ a : A, (if a = 1 then (1 : k) else 0) = 1; simp
    mul_compr₂_counit := bc_lin_ext fun x a => bc_lin_ext fun y _ => by
      simp only [LinearMap.compr₂_apply, LinearMap.mul_apply', LinearMap.compl₁₂_apply, bcE_mul, hε]
      by_cases hy : y = 1
      · subst y; rw [M.lact_unit]; by_cases hx : x = 1 <;> simp [hx, hε]
      · by_cases hx : x = M.lact a y
        exacts [by rw [if_pos hx, hε, if_neg hy, mul_zero, if_neg fun h =>
          hy (mp_linj M a ((hx.symm.trans h).trans (M.lact_unit a).symm))], by simp [hx, hy]]
    comul_one := by
      change Δ 1 = (1 : Bicross k M) ⊗ₜ[k] 1; simp_rw [h1, map_sum, TensorProduct.sum_tmul, hΔ,
        mpTw, M.ract_unit, TensorProduct.tmul_sum]
      exact Finset.sum_comm.trans <| Finset.sum_congr rfl fun x _ =>
        Fintype.sum_equiv (Equiv.mulLeft x⁻¹) _ _ fun _ => rfl
    mul_compr₂_comul := bc_lin_ext fun x a => bc_lin_ext fun y b => by
      simp only [LinearMap.compr₂_apply, LinearMap.mul_apply', LinearMap.compl₁₂_apply,
        bcE_mul, hΔ, Finset.sum_mul, Finset.mul_sum, Algebra.TensorProduct.tmul_mul_tmul]
      rw [Finset.sum_comm, Finset.sum_congr rfl fun u _ => Finset.sum_eq_single (M.lact a⁻¹ u)
        (fun v _ hv => by rw [if_neg fun h : u = _ => hv (h ▸ (mp_linv M a v).1.symm),
          TensorProduct.zero_tmul]) (by simp)]
      have hq (u) : u⁻¹ * x = M.lact (mpTw M a u) ((M.lact a⁻¹ u)⁻¹ * y) ↔ x = M.lact a y := by
        rw [inv_mul_eq_iff_eq_mul]; conv_lhs => arg 2; arg 1; rw [← (mp_linv M a u).2]
        rw [← M.compat_left, mul_inv_cancel_left]
      have ht (u) : mpTw M a u * mpTw M b (M.lact a⁻¹ u) = mpTw M (a * b) u := by
        simp only [mpTw, M.compat_right, mul_inv_rev, M.lact_mul, (mp_linv M b _).2]
      simp_rw [if_pos (mp_linv M a _).2.symm, hq, ht]
      by_cases h : x = M.lact a y <;> simp [h, hΔ]
    mul_antipode_rTensor_comul := bc_lin_ext fun z a => by
      have hc (x) : (M.lact a⁻¹ x)⁻¹ = M.lact (mpTw M a x)⁻¹ (x⁻¹ * z) ↔ z = 1 := by
        rw [← (mp_linj M _).eq_iff, (mp_linv M _ _).2, (mp_iact M a _).1,
          (mp_linv M a x).2, eq_comm, inv_mul_eq_iff_eq_mul, mul_inv_cancel]
      simp only [LinearMap.comp_apply, hΔ, hε, map_sum, LinearMap.rTensor_tmul,
        LinearMap.mul'_apply, bcAntipode, bcLin_bcE, bcE_mul, hc]
      rcases eq_or_ne z 1 with rfl | hz; swap; · simp [hz]
      simp only [↓reduceIte, inv_mul_cancel, Algebra.linearMap_apply, map_one, h1]
      exact Fintype.sum_equiv ⟨fun x => (M.lact a⁻¹ x)⁻¹, fun y => M.lact a y⁻¹,
        fun x => by simp [(mp_linv M a x).2], fun y => by simp [(mp_linv M a _).1]⟩ _ _
        fun _ => rfl
    mul_antipode_lTensor_comul := bc_lin_ext fun z a => by
      have hc (x) : x = M.lact a (M.lact (mpTw M a x)⁻¹ (x⁻¹ * z))⁻¹ ↔ z = 1 := by
        rw [← (mp_linj M a⁻¹).eq_iff, (mp_linv M a _).1, eq_inv_iff_mul_eq_one,
          ← (mp_iact M a x).2, ← M.compat_left, mul_inv_cancel_left]
        conv_lhs => arg 2; rw [← M.lact_unit a⁻¹]
        exact (mp_linj M a⁻¹).eq_iff
      simp only [LinearMap.comp_apply, hΔ, hε, map_sum, LinearMap.lTensor_tmul,
        LinearMap.mul'_apply, bcAntipode, bcLin_bcE, bcE_mul, hc]
      by_cases hz : z = 1 <;> simp [hz, h1, htr, mpTw, M.lact_unit, M.ract_one] }
private def zmodOpt (m : ℕ) : Option (Fin (m + 1)) ≃ ZMod (m + 2) where
  toFun | none => 0 | some i => (i.1 + 1 : ℕ)
  invFun z := if h : z.val = 0 then none else some ⟨z.val - 1, by have := ZMod.val_lt z; omega⟩
  left_inv
    | none => by simp
    | some i => by simp only [ZMod.val_natCast_of_lt (by omega : i.1 + 1 < m + 2),
        Nat.add_one_ne_zero, ↓reduceDIte, Nat.add_sub_cancel, Fin.eta]
  right_inv z := by
    by_cases h : z.val = 0
    exacts [by simp [h, ((ZMod.val_eq_zero z).mp h).symm],
      by simp [h, Nat.sub_add_cancel (Nat.pos_of_ne_zero h)]]
private def zmodStab (m : ℕ) : Equiv.Perm (Fin (m + 1)) →* Equiv.Perm (ZMod (m + 2)) :=
  let e := zmodOpt m
  ⟨⟨fun τ => e.symm.trans ((Equiv.optionCongr τ).trans e), Equiv.ext fun _ => by simp⟩,
   fun _ _ => Equiv.ext fun z => by
     change e _ = e (Equiv.optionCongr _ (e.symm (e _))); rw [e.symm_apply_apply]
     cases e.symm z <;> rfl⟩
private lemma zmodStab_app {m} (τ : Equiv.Perm (Fin (m + 1))) :
    zmodStab m τ 0 = 0 ∧
      ∀ i, zmodStab m τ (zmodOpt m (some i)) = zmodOpt m (some (τ i)) :=
  let h (o) := congrArg (zmodOpt m <| Equiv.optionCongr τ ·)
    ((zmodOpt m).symm_apply_apply o)
  ⟨h none, fun i => h (some i)⟩
private def zmodRot (m : ℕ) : Multiplicative (ZMod (m + 2)) →* Equiv.Perm (ZMod (m + 2)) :=
  ⟨⟨fun x => Equiv.addLeft x.toAdd, Equiv.ext zero_add⟩,
   fun x y => Equiv.ext (add_assoc x.toAdd y.toAdd)⟩
private noncomputable def symFactEquiv (m : ℕ) :
    Equiv.Perm (ZMod (m + 2)) ≃ Multiplicative (ZMod (m + 2)) × Equiv.Perm (Fin (m + 1)) :=
  let e := zmodOpt m
  let dO : Equiv.Perm (Option (Fin (m + 1))) ≃ _ := Equiv.Perm.decomposeOption
  let res (σ : Equiv.Perm (ZMod (m + 2))) := (dO (e.trans (σ.trans e.symm))).2
  have hres (σ : Equiv.Perm (ZMod (m + 2))) (h0 : σ 0 = 0) : zmodStab m (res σ) = σ := by
    let α := e.trans (σ.trans e.symm); have hn : (dO α).1 = none := e.symm_apply_eq.mpr h0
    have h := dO.symm_apply_apply α
    rw [← Prod.eta (dO α), hn, Equiv.Perm.decomposeOption_symm_apply, Equiv.swap_self] at h
    exact Equiv.ext fun z => by
      change e (Equiv.optionCongr (res σ) (e.symm z)) = _; rw [(one_mul _).symm.trans h]; simp [α]
  ⟨fun σ => (.ofAdd (σ 0), res (σ.trans (Equiv.addLeft (-σ 0)))),
   fun p => zmodRot m p.1 * zmodStab m p.2,
   fun σ => Equiv.ext fun z => by
     change σ 0 + zmodStab m _ z = _; rw [hres _ (neg_add_cancel _)]
     exact add_neg_cancel_left (σ 0) (σ z),
   fun ⟨x, τ⟩ => by
     have hx : (zmodRot m x * zmodStab m τ) 0 = x.toAdd := by
       change x.toAdd + zmodStab m τ 0 = _; rw [(zmodStab_app τ).1, add_zero]
     refine Prod.ext (Multiplicative.toAdd.injective hx)
       (Equiv.ext fun i => Option.some.inj <| e.injective ?_)
     rw [← (zmodStab_app _).2, hres _ (neg_add_cancel _)]
     change -(x.toAdd + zmodStab m τ 0) + (x.toAdd + _) = _
     rw [(zmodStab_app τ).1, add_zero, neg_add_cancel_left]; exact (zmodStab_app τ).2 i⟩
private noncomputable def symMatchedPair (m : ℕ) :
    MatchedPair (Multiplicative (ZMod (m + 2))) (Equiv.Perm (Fin (m + 1))) :=
  mpOfFact (zmodRot m) (zmodStab m) (symFactEquiv m) (fun _ => rfl)
private lemma sym_lact_some {m} (τ : Equiv.Perm (Fin (m + 1))) (i : Fin (m + 1)) :
    (symMatchedPair m).lact τ (.ofAdd (zmodOpt m (some i))) =
      .ofAdd (zmodOpt m (some (τ i))) :=
  congrArg Multiplicative.ofAdd <| by
    change zmodStab m τ (zmodOpt m (some i) + 0) = _; rw [add_zero, (zmodStab_app τ).2]
private abbrev SymBicross (k : Type u) (m : ℕ) := Bicross k (symMatchedPair m)
private theorem symBicross_not_isCocomm (k : Type u) [CommRing k] [Nontrivial k]
    {m : ℕ} (hm : 2 ≤ m) :
    ∃ z : SymBicross k m,
      TensorProduct.comm k (SymBicross k m) (SymBicross k m) (Coalgebra.comul (R := k) z) ≠
        Coalgebra.comul (R := k) z := by
  let e := zmodOpt m; let zS (i) := Multiplicative.ofAdd (e (some i))
  let i0 : Fin (m + 1) := ⟨0, by omega⟩; let i1 : Fin (m + 1) := ⟨1, by omega⟩
  let τ := Equiv.swap i0 i1; let x := zS i0; let t := mpTw (symMatchedPair m) τ x
  refine ⟨bcE (x * x) τ, fun heq => ?_⟩
  have hne : t ≠ τ := fun htw => by
    dsimp only [t, x, mpTw] at htw
    rw [Equiv.swap_inv, sym_lact_some, Equiv.swap_apply_left] at htw
    let ia : Fin (m + 1) := ⟨m - 1, by omega⟩; let ib : Fin (m + 1) := ⟨m, by omega⟩
    have hf := Equiv.congr_fun ((symFactEquiv m).symm_apply_apply
      (zmodStab m τ * zmodRot m (zS i1))) (e (some ia))
    change (zmodRot m ((symMatchedPair m).lact τ (zS i1)) *
      zmodStab m ((symMatchedPair m).ract τ (zS i1))) _ =
      zmodStab m τ (e (some i1) + e (some ia)) at hf
    have hz (a b : Fin (m + 1)) (h : a.1 + 1 + (b.1 + 1) = m + 2) : e (some a) + e (some b) = 0 :=
      (Nat.cast_add _ _).symm.trans (h ▸ ZMod.natCast_self _)
    rw [sym_lact_some, Equiv.swap_apply_right, htw] at hf
    change e (some i0) + zmodStab m τ _ = _ at hf
    rw [(zmodStab_app τ).2, hz i1 ia (by dsimp [i1, ia]; omega), (zmodStab_app τ).1,
      ← hz i0 ib (by dsimp [i0, ib]; omega),
      ← Equiv.swap_apply_of_ne_of_ne (a := i0) (b := i1) (x := ib)
        (mt (congrArg Fin.val) (by dsimp [ib, i0]; omega))
        (mt (congrArg Fin.val) (by dsimp [ib, i1]; omega))] at hf
    exact absurd (congrArg Fin.val <| τ.injective <| Option.some.inj <| e.injective <|
      add_left_cancel hf) (by dsimp [ia, ib]; omega)
  let p : SymBicross k m ⊗[k] SymBicross k m →ₗ[k] k := TensorProduct.lift <| LinearMap.mk₂ k
    (fun f g => f.val (x, τ) * g.val (x, t)) (fun _ _ _ => add_mul _ _ _)
    (fun _ _ _ => mul_assoc _ _ _) (fun _ _ _ => mul_add _ _ _) (fun _ _ _ => mul_left_comm _ _ _)
  have hp := congrArg p heq
  change p (TensorProduct.comm k _ _ (bcLin _ _)) = p (bcLin _ _) at hp
  rw [bcLin_bcE, map_sum, map_sum, map_sum, Finset.sum_eq_zero fun _ _ => by
    simp [p, bcE, Pi.single_apply, hne], Finset.sum_eq_single x (fun _ _ hy => by
    simp [p, bcE, Pi.single_apply, hy.symm]) (by simp)] at hp
  simp [p, bcE, t, inv_mul_cancel_left] at hp
private noncomputable def maSum {k G} [CommRing k] [Fintype G] (u : G → k) : MonoidAlgebra k G :=
  ∑ g, u g • MonoidAlgebra.single g 1
private lemma maSum_repr {k G} [CommRing k] [Fintype G] (u : G → k) (g : G) :
    (MonoidAlgebra.basis G k).repr (maSum u) g = u g := by
  have := Classical.decEq G; let b := MonoidAlgebra.basis G k
  change b.repr (∑ h, u h • b h) g = u g
  simp [map_sum, Finsupp.finsetSum_apply, b.repr_self, Finsupp.single_apply]
private lemma maSum_mul {k G} [CommRing k] [Group G] [Fintype G] (u v : G → k) :
    maSum u * maSum v = maSum fun g => ∑ h, u h * v (h⁻¹ * g) := by
  simp_rw [maSum, Finset.sum_mul, Finset.mul_sum, smul_mul_assoc, mul_smul_comm, smul_smul,
    MonoidAlgebra.single_mul_single, one_mul, Finset.sum_smul]
  exact (Finset.sum_congr rfl fun h _ => (Fintype.sum_equiv (Equiv.mulLeft h⁻¹) _ _ fun _ => by
    simp [mul_inv_cancel_left]).symm).trans Finset.sum_comm
private def symOrbMk (m : ℕ) (i j : Fin (m + 1)) (π : Equiv.Perm (Fin m)) :
    Equiv.Perm (Fin (m + 1)) :=
  Equiv.swap i 0 * Equiv.Perm.decomposeFin.symm (0, π) * Equiv.swap j 0
private def symOrbSplit (m : ℕ) (i : Fin (m + 1)) :
    Equiv.Perm (Fin (m + 1)) ≃ Fin (m + 1) × Equiv.Perm (Fin m) :=
  let dF := Equiv.Perm.decomposeFin (n := m)
  have hc (a b : Fin (m + 1)) (τ) :
      Equiv.swap a 0 * (Equiv.swap a 0 * τ * Equiv.swap b 0) * Equiv.swap b 0 = τ := by
    simp only [← mul_assoc, Equiv.swap_mul_self, one_mul]; simp [mul_assoc]
  have hpR (τ) (h0 : τ 0 = 0) : dF.symm (0, (dF τ).2) = τ :=
    (congrArg (fun a => dF.symm (a, (dF τ).2))
      (((Equiv.Perm.decomposeFin_symm_apply_zero _ _).symm.trans
        (Equiv.congr_fun (dF.symm_apply_apply τ) 0)).trans h0).symm).trans (dF.symm_apply_apply τ)
  have ha (j π) : symOrbMk m i j π j = i := by
    change Equiv.swap i 0 (dF.symm (0, π) (Equiv.swap j 0 j)) = i; simp [dF]
  have hi (j π) : (symOrbMk m i j π)⁻¹ i = j := Equiv.Perm.inv_eq_iff_eq.mpr (ha j π).symm
  ⟨fun τ => (τ⁻¹ i, (dF (Equiv.swap i 0 * τ * Equiv.swap (τ⁻¹ i) 0)).2),
   fun p => symOrbMk m i p.1 p.2,
   fun τ => by change Equiv.swap i 0 * dF.symm _ * Equiv.swap (τ⁻¹ i) 0 = τ
               rw [hpR _ (by change Equiv.swap i 0 (τ (Equiv.swap (τ⁻¹ i) 0 0)) = 0; simp), hc],
   fun ⟨j, π⟩ => Prod.ext (hi j π) (by
     dsimp only; rw [hi]; exact (congrArg (fun t => (dF t).2) (hc i j _)).trans
       (congrArg Prod.snd (dF.apply_symm_apply (0, π))))⟩
private lemma symOrbProps {m} (i j : Fin (m + 1)) :
    (∀ l π₁ π₂, (symOrbMk m i l π₁)⁻¹ * symOrbMk m i j π₂ = symOrbMk m l j (π₁⁻¹ * π₂)) ∧
    (∀ π, (symOrbMk m i j π)⁻¹ i = j) ∧ (∀ π, symOrbMk m i j π = 1 ↔ i = j ∧ π = 1) := by
  let ι : Equiv.Perm (Fin m) →* Equiv.Perm (Fin (m + 1)) :=
    ⟨⟨fun π => Equiv.Perm.decomposeFin.symm (0, π), Equiv.ext <| Fin.cases (by simp) (by simp)⟩,
     fun _ _ => Equiv.ext <| Fin.cases (by simp) (by simp)⟩
  have h2 (x) (u : Equiv.Perm (Fin (m + 1))) : Equiv.swap x 0 * (Equiv.swap x 0 * u) = u := by
    rw [← mul_assoc, Equiv.swap_mul_self, one_mul]
  have hi (π) : (symOrbMk m i j π)⁻¹ i = j := (Prod.mk.inj ((symOrbSplit m i).right_inv (j, π))).1
  refine ⟨fun l π₁ π₂ => ?_, hi, fun π => ⟨fun h => ?_, fun ⟨e1, e2⟩ => by
    subst e1 e2; change _ * ι 1 * _ = 1; simp [ι.map_one]⟩⟩
  · change (_ * ι π₁ * _)⁻¹ * (_ * ι π₂ * _) = _ * ι (π₁⁻¹ * π₂) * _
    simp only [mul_inv_rev, Equiv.swap_inv, ← map_inv, map_mul, mul_assoc, h2]
  · obtain rfl : i = j := by simpa [h] using hi π
    refine ⟨rfl, (Prod.mk.inj <| Equiv.Perm.decomposeFin.symm.injective
      (a₁ := (0, π)) (a₂ := (0, 1)) ?_).2⟩
    have hq := congrArg (fun u => Equiv.swap i 0 * (u * Equiv.swap i 0)) h
    rw [symOrbMk, mul_assoc, mul_assoc, h2, Equiv.swap_mul_self, mul_one, one_mul,
      Equiv.swap_mul_self] at hq; exact hq.trans ι.map_one.symm
private noncomputable def symBicrossOrbitEquiv (k : Type u) [CommRing k] (m : ℕ) :
    SymBicross k m ≃ₐ[k]
      MonoidAlgebra k (Equiv.Perm (Fin (m + 1))) ×
        Matrix (Fin (m + 1)) (Fin (m + 1)) (MonoidAlgebra k (Equiv.Perm (Fin m))) :=
  let e := zmodOpt m; let zS (i) := Multiplicative.ofAdd (e (some i))
  let rep {G : Type} [Fintype G] := (MonoidAlgebra.basis G k).repr
  have hma {G : Type} [Fintype G] (u v : G → k) : maSum (fun x => u x + v x) = maSum u + maSum v :=
    by simp only [maSum, add_smul, Finset.sum_add_distrib]
  have hm1 {G : Type} [Group G] [Fintype G] [DecidableEq G] (c : k) :
      maSum (fun x : G => c * if x = 1 then 1 else 0) = c • 1 := by
    simp only [maSum, mul_ite, mul_one, mul_zero, ite_smul, zero_smul, Finset.sum_ite_eq',
      Finset.mem_univ, ↓reduceIte]; rfl
  { toFun f := (maSum fun τ => f.val (1, τ),
      fun i j => maSum fun π => f.val (zS i, symOrbMk m i j π))
    invFun p := ⟨fun ⟨x, τ⟩ => match e.symm x.toAdd with
      | none => rep p.1 τ | some i => rep (p.2 i (symOrbSplit m i τ).1) (symOrbSplit m i τ).2⟩
    left_inv f := bc_ext <| funext fun ⟨x, τ⟩ => by
      have hx := e.apply_symm_apply x.toAdd; dsimp only [rep]
      cases h : e.symm x.toAdd <;> rw [h] at hx
      · exact (maSum_repr _ _).trans (by rw [← Multiplicative.toAdd.injective hx]; rfl)
      · dsimp only; rw [maSum_repr, ← Multiplicative.toAdd.injective hx]
        exact congrArg (fun t => f.val (zS _, t)) ((symOrbSplit m _).left_inv τ)
    right_inv := fun ⟨u, N⟩ => Prod.ext
      (rep.injective <| Finsupp.ext fun _ => (maSum_repr _ _).trans <| by
        have h0 : e.symm (Multiplicative.toAdd 1) = none := e.symm_apply_apply none
        dsimp only; rw [h0])
      (funext fun i => funext fun j => rep.injective <| Finsupp.ext fun π =>
        (maSum_repr _ _).trans <| by
          have hi : e.symm (zS i).toAdd = some i := e.symm_apply_apply (some i)
          dsimp only; rw [hi]
          exact congrArg (fun q : _ × _ => rep (N i q.1) q.2) ((symOrbSplit m i).right_inv (j, π)))
    map_add' _ _ := Prod.ext (hma _ _) (funext fun _ => funext fun _ => hma _ _)
    map_mul' f g := Prod.ext
      (by change maSum _ = maSum _ * maSum _; rw [maSum_mul]; exact congrArg maSum (funext fun _ =>
          Finset.sum_congr rfl fun _ _ => by rw [(symMatchedPair m).lact_unit]))
      (funext fun i => funext fun j => rep.injective <| Finsupp.ext fun π => by
        change rep (maSum _) π = rep (∑ _, maSum _ * maSum _) π
        rw [maSum_repr, map_sum, Finsupp.finsetSum_apply,
          Finset.sum_congr rfl fun _ _ => by rw [maSum_mul, maSum_repr]]
        change (∑ τ, f.val _ * g.val (_, τ⁻¹ * _)) = _
        rw [← Equiv.sum_comp (symOrbSplit m i).symm, Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun π₁ _ => ?_
        change f.val _ * g.val ((symMatchedPair m).lact (symOrbMk m i l π₁)⁻¹ (zS i),
          (symOrbMk m i l π₁)⁻¹ * symOrbMk m i j π) = _
        rw [sym_lact_some, (symOrbProps i l).2.1, (symOrbProps i j).1]; rfl)
    commutes' c := by
      simp_rw [Algebra.algebraMap_eq_smul_one]
      refine Prod.ext (hm1 c) (funext fun i => funext fun j => ?_)
      change maSum (fun π => c * if symOrbMk m i j π = 1 then 1 else 0) = c • (1 : Matrix _ _ _) i j
      simp_rw [(symOrbProps i j).2.2, Matrix.one_apply]
      by_cases h : i = j; exacts [by simp only [h, true_and, ↓reduceIte, hm1], by simp [h, maSum]] }
private def permStdRep (k : Type u) [CommRing k] (m : ℕ) :
    Equiv.Perm (Fin (m + 1)) →* Matrix (Fin m) (Fin m) k where
  toFun σ i j := (if σ j.castSucc = i.castSucc then 1 else 0) -
    if σ (.last m) = i.castSucc then 1 else 0
  map_one' := Matrix.ext fun i _ => by
    simp [Fin.castSucc_inj, (Fin.castSucc_ne_last i).symm, Matrix.one_apply, eq_comm]
  map_mul' σ _ := Matrix.ext fun i _ => by
    have hs (x : Fin (m + 1)) : (∑ l : Fin m, ((if σ l.castSucc = i.castSucc then (1 : k) else 0) -
        if σ (.last m) = i.castSucc then 1 else 0) * if x = l.castSucc then 1 else 0) =
        (if σ x = i.castSucc then 1 else 0) - if σ (.last m) = i.castSucc then 1 else 0 :=
      Fin.lastCases (by simp [(Fin.castSucc_ne_last _).symm]) (fun _ => by simp) x
    change _ = ∑ l : Fin m, _ * (_ - _); simp_rw [mul_sub, Finset.sum_sub_distrib, hs]; abel
private lemma permStdRep_tr {k : Type u} [CommRing k] {m} (σ : Equiv.Perm (Fin (m + 1))) :
    (permStdRep k m σ).trace =
      ((Finset.univ.filter fun x : Fin (m + 1) => σ x = x).card : k) - 1 := by
  have h1 (p : Fin (m + 1) → Prop) [DecidablePred p] :
      (∑ i : Fin m, if p i.castSucc then (1 : k) else 0) =
        ((Finset.univ.filter p).card : k) - if p (.last m) then 1 else 0 := by
    rw [Finset.card_filter, Fin.sum_univ_castSucc]; push_cast; simp
  change (∑ i : Fin m, ((if σ i.castSucc = i.castSucc then (1 : k) else 0) -
    if σ (.last m) = i.castSucc then 1 else 0)) = _
  rw [Finset.sum_sub_distrib, h1 (fun x => σ x = x), h1 (σ (.last m) = ·), Finset.filter_eq]
  simp only [Finset.mem_univ, ↓reduceIte, Finset.card_singleton, Nat.cast_one]; ring
private noncomputable def groupAlgToMM {k : Type u} [Field k] [CharZero k] {G : Type v}
    [Group G] [Fintype G] [DecidableEq G] {r} (d : Fin r → ℕ)
    (ρ : ∀ i, G →* Matrix (Fin (d i)) (Fin (d i)) k) (hc : Fintype.card G = ∑ i, d i ^ 2)
    (ho : ∀ g, (∑ i, (d i : k) * (ρ i g).trace) = if g = 1 then (Fintype.card G : k) else 0) :
    MonoidAlgebra k G ≃ₐ[k] MultiMat k d :=
  let Φ : MonoidAlgebra k G →ₐ[k] MultiMat k d := MonoidAlgebra.lift k _ G
    ⟨⟨fun g i => ρ i g, funext fun i => (ρ i).map_one⟩,
     fun _ _ => funext fun i => (ρ i).map_mul _ _⟩
  let b := MonoidAlgebra.basis G k
  have hs (x f g) : b.repr (MonoidAlgebra.single x⁻¹ 1 * f) g = b.repr f (x * g) := by
    have hb (y) : MonoidAlgebra.single x⁻¹ (1 : k) * b y = b (x⁻¹ * y) := by
      simp [b, MonoidAlgebra.single_mul_single]
    conv_lhs => rw [← b.sum_repr f, Finset.mul_sum, map_sum, Finsupp.finsetSum_apply]
    simp_rw [mul_smul_comm, hb, map_smul, b.repr_self, Finsupp.smul_apply, Finsupp.single_apply,
      inv_mul_eq_iff_eq_mul, smul_eq_mul, mul_ite, mul_one, mul_zero]; simp
  have hi : Function.Injective Φ.toLinearMap :=
    (injective_iff_map_eq_zero _).mpr fun f hf => b.repr.injective <| Finsupp.ext fun x => by
      have h0 : (∑ i, (d i : k) * (Φ (MonoidAlgebra.single x⁻¹ 1 * f) i).trace) = 0 := by
        have e : Φ f = 0 := hf; simp [map_mul, e]
      have hΦ (u i) : Φ u i = ∑ g, b.repr u g • ρ i g := by
        conv_lhs => rw [← b.sum_repr u]; simp [b, Φ, Finset.sum_apply]
      simp_rw [hΦ, Matrix.trace_sum, Matrix.trace_smul, smul_eq_mul, hs, Finset.mul_sum] at h0
      rw [Finset.sum_comm] at h0
      simp_rw [mul_left_comm (d _ : k), ← Finset.mul_sum, ho, mul_ite, mul_zero,
        Finset.sum_ite_eq', if_pos (Finset.mem_univ _), mul_one] at h0
      simpa using (mul_eq_zero.mp h0).resolve_right (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)
  .ofBijective Φ ⟨hi, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (by rw [Module.finrank_eq_card_basis b, mm_finrank, hc])).mp hi⟩
private def oneDimRep {k G} [CommRing k] [Group G] (χ : G →* k) : G →* Matrix (Fin 1) (Fin 1) k :=
  ⟨⟨fun g _ _ => χ g, Matrix.ext fun i j => by rw [Fin.eq_zero i, Fin.eq_zero j, map_one]; rfl⟩,
   fun _ _ => Matrix.ext fun _ _ => by change χ _ = ∑ _ : Fin 1, _; rw [Fin.sum_univ_one, map_mul]⟩
private lemma oneDimRep_tr {k G} [CommRing k] [Group G] (χ : G →* k) (g) :
    (oneDimRep χ g).trace = χ g := Fin.sum_univ_one _
private def permSgn (k : Type u) [CommRing k] (n : ℕ) : Equiv.Perm (Fin n) →* k :=
  (Int.castRingHom k).toMonoidHom.comp ((Units.coeHom ℤ).comp Equiv.Perm.sign)
private lemma mset_ge2_le4 {s : Multiset ℕ} (h2 : ∀ x ∈ s, 2 ≤ x) (hs : s.sum ≤ 4) :
    s = 0 ∨ s = {2} ∨ s = {3} ∨ s = {4} ∨ s = {2, 2} := by
  induction s using Multiset.induction_on with
  | empty => exact .inl rfl
  | cons a s ih =>
    rw [Multiset.sum_cons] at hs; have := h2 a (Multiset.mem_cons_self a s)
    rcases ih (fun _ h => h2 _ (Multiset.mem_cons_of_mem h)) (by omega) with
      rfl | rfl | rfl | rfl | rfl <;> simp only [Multiset.insert_eq_cons, Multiset.sum_cons,
        Multiset.sum_singleton, Multiset.sum_zero] at hs
    · rcases (by omega : a = 2 ∨ a = 3 ∨ a = 4) with rfl | rfl | rfl <;> simp
    · obtain rfl : a = 2 := by omega
      simp
    all_goals omega
private lemma perm_fix_sum {n} (σ : Equiv.Perm (Fin n)) :
    (Finset.univ.filter fun x => σ x = x).card + σ.cycleType.sum = n := by
  rw [Equiv.Perm.sum_cycleType, (by ext; simp : σ.support = Finset.univ.filter fun x => ¬σ x = x),
    Finset.card_filter_add_card_filter_not, Finset.card_univ, Fintype.card_fin]
private lemma perm3_cases (τ : Equiv.Perm (Fin 3)) :
    let c := (Finset.univ.filter fun x => τ x = x).card
    (τ = 1 ∧ τ.sign = 1 ∧ c = 3) ∨ (τ.sign = -1 ∧ c = 1) ∨ (τ ≠ 1 ∧ τ.sign = 1 ∧ c = 0) := by
  have h := perm_fix_sum τ; have hs := Equiv.Perm.sign_of_cycleType τ
  rcases mset_ge2_le4 (fun _ => Equiv.Perm.two_le_of_mem_cycleType)
    (by omega : τ.cycleType.sum ≤ 4) with hc | hc | hc | hc | hc
  · have e := Equiv.Perm.cycleType_eq_zero.mp hc
    exact .inl ⟨e, by simp [e], by rw [hc, Multiset.sum_zero] at h; exact h⟩
  · exact .inr <| .inl ⟨by rwa [hc] at hs, by rw [hc, Multiset.sum_singleton] at h; omega⟩
  · exact .inr <| .inr ⟨fun e => by simp [e] at hc, by rwa [hc] at hs,
      by rw [hc, Multiset.sum_singleton] at h; omega⟩
  all_goals simp [hc, Multiset.insert_eq_cons] at h
private noncomputable def s3Equiv (k : Type u) [Field k] [CharZero k] :
    MonoidAlgebra k (Equiv.Perm (Fin 3)) ≃ₐ[k] MultiMat k ![1, 1, 2] :=
  groupAlgToMM ![1, 1, 2]
    (fun | ⟨0, _⟩ => oneDimRep 1 | ⟨1, _⟩ => oneDimRep (permSgn k 3) | ⟨2, _⟩ => permStdRep k 2)
    (by simp [Fintype.card_perm]; rfl) fun σ => by
      rw [Fin.sum_univ_three, Fintype.card_perm, Fintype.card_fin]
      change ((1 : ℕ) : k) * (oneDimRep 1 σ).trace + (1 : ℕ) * (oneDimRep (permSgn k 3) σ).trace +
        (2 : ℕ) * (permStdRep k 2 σ).trace = _
      simp only [oneDimRep_tr, MonoidHom.one_apply, permStdRep_tr]
      rcases perm3_cases σ with ⟨rfl, hs, hc⟩ | ⟨hs, hc⟩ | ⟨hn, hs, hc⟩
      · rw [if_pos rfl, hc]; simp [permSgn, hs]; norm_num [Nat.factorial]
      · rw [if_neg fun e => by simp [e] at hs, hc]; simp [permSgn, hs]
      · rw [if_neg hn, hc]; simp [permSgn, hs]; norm_num
private def s4V : Fin 3 → Equiv.Perm (Fin 4)
  | ⟨0, _⟩ => Equiv.swap 0 1 * Equiv.swap 2 3
  | ⟨1, _⟩ => Equiv.swap 0 2 * Equiv.swap 1 3
  | ⟨2, _⟩ => Equiv.swap 0 3 * Equiv.swap 1 2
private def s4VIdx (π : Equiv.Perm (Fin 4)) : Fin 3 :=
  if π 0 = 1 then 0 else if π 0 = 2 then 1 else 2
private lemma s4V_conj (σ : Equiv.Perm (Fin 4)) :
    ∀ i, s4V (s4VIdx (σ * s4V i * σ⁻¹)) = σ * s4V i * σ⁻¹ :=
  Equiv.Perm.swap_induction_on σ (fun i => by fin_cases i <;> rfl) fun τ a b hab ih i => by
    have hs (j) : s4V (s4VIdx (Equiv.swap a b * s4V j * (Equiv.swap a b)⁻¹)) =
        Equiv.swap a b * s4V j * (Equiv.swap a b)⁻¹ := by
      fin_cases a <;> fin_cases b <;> first | exact absurd rfl hab |
        (fin_cases j <;> exact Equiv.ext fun x => by fin_cases x <;> rfl)
    have h := hs (s4VIdx (τ * s4V i * τ⁻¹)); rw [ih i] at h
    simpa only [mul_inv_rev, mul_assoc] using h
private def s4Klein : Equiv.Perm (Fin 4) →* Equiv.Perm (Fin 3) :=
  let f (σ) (i) := s4VIdx (σ * s4V i * σ⁻¹)
  have h1 (i) : f 1 i = i := by fin_cases i <;> rfl
  have hm (σ τ i) : f (σ * τ) i = f σ (f τ i) :=
    have hv : Function.Injective s4V := fun a b h => by
      have e := Equiv.congr_fun h 0; fin_cases a <;> fin_cases b <;> first | rfl | cases e
    hv <| by dsimp only [f]; rw [s4V_conj, s4V_conj, s4V_conj]; simp only [mul_inv_rev, mul_assoc]
  ⟨⟨fun σ => ⟨f σ, f σ⁻¹, fun i => by rw [← hm, inv_mul_cancel, h1],
      fun i => by rw [← hm, mul_inv_cancel, h1]⟩, Equiv.ext h1⟩, fun σ τ => Equiv.ext (hm σ τ)⟩
private lemma s4Klein_sgn (σ : Equiv.Perm (Fin 4)) : (s4Klein σ).sign = σ.sign :=
  Equiv.Perm.swap_induction_on σ rfl fun _ a b hab ih => by
    obtain ⟨i, j, hi, hj⟩ : ∃ i j, s4Klein (Equiv.swap a b) i = i ∧
        s4Klein (Equiv.swap a b) j ≠ j := by
      fin_cases a <;> fin_cases b <;> first
        | exact absurd rfl hab | exact ⟨0, 1, rfl, nofun⟩
        | exact ⟨1, 0, rfl, nofun⟩ | exact ⟨2, 0, rfl, nofun⟩
    rw [map_mul, map_mul, map_mul, ih, Equiv.Perm.sign_swap hab]; congr 1
    rcases perm3_cases (s4Klein (Equiv.swap a b)) with ⟨h, _⟩ | ⟨hs, _⟩ | ⟨_, _, c0⟩
    exacts [absurd (Equiv.congr_fun h j) hj, hs,
      absurd hi (Finset.filter_eq_empty_iff.mp (Finset.card_eq_zero.mp c0) (Finset.mem_univ i))]
private noncomputable def s4Equiv (k : Type u) [Field k] [CharZero k] :
    MonoidAlgebra k (Equiv.Perm (Fin 4)) ≃ₐ[k] MultiMat k ![1, 1, 2, 3, 3] :=
  let sgnStd : Equiv.Perm (Fin 4) →* Matrix (Fin 3) (Fin 3) k :=
    ⟨⟨fun σ => permSgn k 4 σ • permStdRep k 3 σ, by simp⟩, fun _ _ => by
      simp [map_mul, Algebra.mul_smul_comm, Algebra.smul_mul_assoc, smul_smul, mul_comm]⟩
  groupAlgToMM ![1, 1, 2, 3, 3]
    (fun | ⟨0, _⟩ => oneDimRep 1 | ⟨1, _⟩ => oneDimRep (permSgn k 4)
         | ⟨2, _⟩ => (permStdRep k 2).comp s4Klein | ⟨3, _⟩ => permStdRep k 3 | ⟨4, _⟩ => sgnStd)
    (by simp [Fintype.card_perm]; rfl) fun σ => by
      rw [Fin.sum_univ_five, Fintype.card_perm, Fintype.card_fin]
      change ((1 : ℕ) : k) * (oneDimRep 1 σ).trace + (1 : ℕ) * (oneDimRep (permSgn k 4) σ).trace +
        (2 : ℕ) * (permStdRep k 2 (s4Klein σ)).trace + (3 : ℕ) * (permStdRep k 3 σ).trace +
        (3 : ℕ) * (permSgn k 4 σ • permStdRep k 3 σ).trace = _
      simp only [oneDimRep_tr, MonoidHom.one_apply, Matrix.trace_smul, smul_eq_mul, permStdRep_tr]
      have hsum := perm_fix_sum σ; have hsgn := Equiv.Perm.sign_of_cycleType σ
      have hkp := perm3_cases (s4Klein σ); rw [s4Klein_sgn] at hkp
      rcases Int.units_eq_one_or σ.sign with hs | hs
      · rw [(by simp [permSgn, hs] : permSgn k 4 σ = 1)]
        rcases mset_ge2_le4 (fun _ => Equiv.Perm.two_le_of_mem_cycleType)
          (by omega : σ.cycleType.sum ≤ 4) with hc | hc | hc | hc | hc
        · obtain rfl := Equiv.Perm.cycleType_eq_zero.mp hc
          rw [if_pos rfl, s4Klein.map_one]; norm_num [Nat.factorial]
        · rw [hc] at hsgn; exact absurd (hs.symm.trans hsgn) nofun
        · have hf1 : (Finset.univ.filter fun x => σ x = x).card = 1 := by
            rw [hc, Multiset.sum_singleton] at hsum; omega
          rcases hkp with ⟨hk1, _⟩ | ⟨h, _⟩ | ⟨_, _, hk0⟩
          · obtain ⟨x, hx⟩ := Finset.card_pos.mp (hf1 ▸ Nat.one_pos)
            have hfx := (Finset.mem_filter.mp hx).2
            have hv (i) : σ (s4V i x) = s4V i x := by
              simpa [Equiv.Perm.mul_apply, σ.symm_apply_eq.mpr hfx.symm] using Equiv.congr_fun
                ((s4V_conj σ i).symm.trans (congrArg s4V (Equiv.congr_fun hk1 i))) x
            have : σ = 1 := Equiv.ext fun y => by fin_cases x <;> fin_cases y <;>
              first | exact hfx | exact hv 0 | exact hv 1 | exact hv 2
            simp [this] at hc
          · exact absurd (hs.symm.trans h) nofun
          · rw [if_neg fun e => by simp [e] at hc, hf1, hk0]; norm_num
        · rw [hc] at hsgn; exact absurd (hs.symm.trans hsgn) nofun
        · have hf0 : (Finset.univ.filter fun x => σ x = x).card = 0 := by
            rw [hc, Multiset.insert_eq_cons, Multiset.sum_cons, Multiset.sum_singleton] at hsum
            omega
          have nof {n} {τ : Equiv.Perm (Fin n)}
              (h : (Finset.univ.filter fun x => τ x = x).card = 0) (x) : τ x ≠ x :=
            Finset.filter_eq_empty_iff.mp (Finset.card_eq_zero.mp h) (Finset.mem_univ x)
          rcases hkp with ⟨_, _, hk3⟩ | ⟨h, _⟩ | ⟨_, _, hk0⟩
          · rw [if_neg fun e => by simp [e] at hc, hf0, hk3]; norm_num
          · exact absurd (hs.symm.trans h) nofun
          · have h2 : σ.symm 0 = σ 0 := σ.symm_apply_eq.mpr <| (Equiv.congr_fun (by
              rw [← sq, (by simp [← Equiv.Perm.lcm_cycleType, hc, Multiset.insert_eq_cons] :
                2 = orderOf σ), pow_orderOf_eq_one] : σ * σ = 1) 0).symm
            have h0 : s4V (s4VIdx σ) (σ 0) = 0 := by
              have hn := nof hf0 0; dsimp [s4VIdx]; generalize σ 0 = z at hn ⊢
              fin_cases z <;> first | contradiction | rfl
            have e : (σ * s4V (s4VIdx σ) * σ⁻¹) 0 = σ 0 := by
              change σ (s4V _ (σ.symm 0)) = _; rw [h2, h0]
            exact (nof hk0 (s4VIdx σ) <| by
              change (if (σ * s4V (s4VIdx σ) * σ⁻¹) 0 = 1 then 0 else
                if (σ * s4V (s4VIdx σ) * σ⁻¹) 0 = 2 then 1 else 2) = s4VIdx σ; rw [e]; rfl).elim
      · rcases hkp with ⟨_, h, _⟩ | ⟨_, hk1⟩ | ⟨_, h, _⟩ <;>
          first | exact absurd (hs.symm.trans h) nofun | skip
        have hps : permSgn k 4 σ = -1 := by simp [permSgn, hs]
        rw [if_neg fun e : σ = 1 => by simp [e] at hs, hk1, hps]; push_cast; ring
private def matrixToMM {k : Type u} [CommSemiring k] (n : ℕ) {r} (d : Fin r → ℕ) :
    Matrix (Fin n) (Fin n) (MultiMat k d) ≃ₐ[k] MultiMat k (fun i => n * d i) :=
  let sw : Matrix (Fin n) (Fin n) (MultiMat k d) ≃ₐ[k]
      ∀ i, Matrix (Fin n) (Fin n) (Matrix (Fin (d i)) (Fin (d i)) k) :=
    ⟨⟨fun M i p q => M p q i, fun N p q i => N i p q, fun _ => rfl, fun _ => rfl⟩,
     fun _ _ => funext fun _ => Matrix.ext fun _ _ => by
       simp only [Matrix.mul_apply, Finset.sum_apply]; rfl, fun _ _ => rfl,
     fun _ => funext fun _ => Matrix.ext fun p q => by
       by_cases h : p = q <;> simp [Algebra.algebraMap_eq_smul_one, h]⟩
  sw.trans <| AlgEquiv.piCongrRight fun i => (Matrix.compAlgEquiv (Fin n) (Fin (d i)) k k).trans
    (Matrix.reindexAlgEquiv k k finProdFinEquiv)
private def prodToMM {k : Type u} [CommSemiring k] {r₁ r₂}
    (d₁ : Fin r₁ → ℕ) (d₂ : Fin r₂ → ℕ) :
    (MultiMat k d₁ × MultiMat k d₂) ≃ₐ[k] MultiMat k (Sum.elim d₁ d₂ ∘ finSumFinEquiv.symm) :=
  let A (s : Fin r₁ ⊕ Fin r₂) := Matrix (Fin (Sum.elim d₁ d₂ s)) (Fin (Sum.elim d₁ d₂ s)) k
  let e : (MultiMat k d₁ × MultiMat k d₂) ≃ₐ[k] ∀ s, A s :=
    ⟨⟨fun p => Sum.rec p.1 p.2, fun f => (fun i => f (.inl i), fun j => f (.inr j)), fun _ => rfl,
      fun _ => funext fun s => by cases s <;> rfl⟩,
     fun _ _ => funext fun s => by cases s <;> rfl, fun _ _ => funext fun s => by cases s <;> rfl,
     fun _ => funext fun s => by cases s <;> rfl⟩
  e.trans (AlgEquiv.piCongrLeft' k A finSumFinEquiv)
private def mmCongr {k : Type u} [CommSemiring k] {r₁ r₂} {d₁ : Fin r₁ → ℕ} {d₂ : Fin r₂ → ℕ}
    (e : Fin r₁ ≃ Fin r₂) (hd : ∀ i, d₁ i = d₂ (e i)) : MultiMat k d₁ ≃ₐ[k] MultiMat k d₂ :=
  (AlgEquiv.piCongrRight fun i => Matrix.reindexAlgEquiv k k (finCongr (hd i))).trans
    (AlgEquiv.piCongrLeft k (fun j => Matrix (Fin (d₂ j)) (Fin (d₂ j)) k) e)
private noncomputable def bicrossToMM {k : Type u} [Field k] [CharZero k] (m : ℕ) {r₁ r₂}
    {d₁ : Fin r₁ → ℕ} {d₂ : Fin r₂ → ℕ} (d : Fin (r₁ + r₂) → ℕ)
    (e₁ : MonoidAlgebra k (Equiv.Perm (Fin (m + 1))) ≃ₐ[k] MultiMat k d₁)
    (e₂ : MonoidAlgebra k (Equiv.Perm (Fin m)) ≃ₐ[k] MultiMat k d₂)
    (hd : ∀ i, (Sum.elim d₁ (fun j => (m + 1) * d₂ j) ∘ finSumFinEquiv.symm) i = d i) :
    SymBicross k m ≃ₐ[k] MultiMat k d :=
  (symBicrossOrbitEquiv k m).trans <| (e₁.prodCongr (e₂.mapMatrix.trans
    (matrixToMM (m + 1) d₂))).trans <| (prodToMM d₁ _).trans
      (mmCongr (.refl _) hd)
private def okada5Dims : Fin 8 → ℕ := ![1, 1, 2, 3, 3, 4, 4, 8]
private noncomputable def symBicross5Wedderburn (k : Type u) [Field k] [CharZero k] :
    SymBicross k 3 ≃ₐ[k] MultiMat k okada5Dims :=
  bicrossToMM 3 okada5Dims (s4Equiv k) (s3Equiv k) fun i => by fin_cases i <;> rfl
private def commSubalg {k : Type u} {W : Type v} {ι : Sort w} [CommRing k]
    [AddCommGroup W] [Module k W] (α : ι → Module.End k W) :
    Subalgebra k (Module.End k W) where
  carrier := {f | ∀ s : ι, f ∘ₗ α s = α s ∘ₗ f}
  one_mem' _ := rfl
  mul_mem' {a b} ha hb s := LinearMap.ext fun x =>
    (congrArg a (LinearMap.congr_fun (hb s) x)).trans (LinearMap.congr_fun (ha s) (b x))
  zero_mem' s := LinearMap.ext fun _ => (map_zero (α s)).symm
  add_mem' {a b} ha hb s := LinearMap.ext fun x =>
    (congrArg₂ (· + ·) (LinearMap.congr_fun (ha s) x) (LinearMap.congr_fun (hb s) x)).trans
      (map_add (α s) (a x) (b x)).symm
  algebraMap_mem' c s := LinearMap.ext fun x => (map_smul (α s) c x).symm

private def commSubalgCongr {k : Type u} {W₁ : Type v} {W₂ : Type v'} {ι₁ : Sort w} {ι₂ : Sort w'}
    [CommRing k] [AddCommGroup W₁] [Module k W₁] [AddCommGroup W₂] [Module k W₂]
    {α₁ : ι₁ → Module.End k W₁} {α₂ : ι₂ → Module.End k W₂} (e : W₁ ≃ₗ[k] W₂)
    (h12 : ∀ s₂, ∃ s₁, ∀ x, e (α₁ s₁ x) = α₂ s₂ (e x))
    (h21 : ∀ s₁, ∃ s₂, ∀ x, e (α₁ s₁ x) = α₂ s₂ (e x)) :
    commSubalg α₁ ≃ₐ[k] commSubalg α₂ where
  toFun f := ⟨e.toLinearMap ∘ₗ f.1 ∘ₗ e.symm.toLinearMap, fun s₂ => LinearMap.ext fun y => by
    obtain ⟨s₁, hs⟩ := h12 s₂
    have hy : e.symm (α₂ s₂ y) = α₁ s₁ (e.symm y) := e.injective (by simp [hs])
    simpa [hy] using (congrArg e (LinearMap.congr_fun (f.2 s₁) (e.symm y))).trans (hs _)⟩
  invFun f := ⟨e.symm.toLinearMap ∘ₗ f.1 ∘ₗ e.toLinearMap, fun s₁ => LinearMap.ext fun x => by
    obtain ⟨s₂, hs⟩ := h21 s₁
    exact e.injective (by simpa [hs] using LinearMap.congr_fun (f.2 s₂) (e x))⟩
  left_inv _ := Subtype.ext (by ext; simp); right_inv _ := Subtype.ext (by ext; simp)
  map_add' _ _ := Subtype.ext (by ext; simp); map_mul' _ _ := Subtype.ext (by ext; simp)
  commutes' _ := Subtype.ext (by ext; simp [Algebra.algebraMap_eq_smul_one])

private lemma sum_single_univ {α : Type v} {M : Type u} [Fintype α] [AddCommMonoid M]
    (a : α) {f : α → M} (h : ∀ b, b ≠ a → f b = 0) : ∑ b, f b = f a :=
  Finset.sum_eq_single a (fun b _ => h b) fun ha => absurd (Finset.mem_univ a) ha

private lemma fun_eq_sum_single {k : Type u} {α : Type v} [Semiring k] [Fintype α] [DecidableEq α]
    (f : α → k) : f = ∑ a, f a • Pi.single a (1 : k) := funext fun _ => by simp [Pi.single_apply]

private lemma lin_eq_zero_of_single {k : Type u} {α : Type v} {W : Type w} [Semiring k]
    [Finite α] [DecidableEq α] [AddCommMonoid W] [Module k W] {T : (α → k) →ₗ[k] W}
    (h : ∀ a, T (Pi.single a 1) = 0) : T = 0 := by
  cases nonempty_fintype α
  exact LinearMap.ext fun f => by rw [fun_eq_sum_single f, map_sum]; simp [h]

private def linOfMat {k : Type u} {α : Type v} {β : Type w} [CommSemiring k] [Fintype α]
    (M : β → α → k) : (α → k) →ₗ[k] (β → k) where
  toFun f b := ∑ a, M b a * f a
  map_add' _ _ := funext fun _ => by simp_rw [Pi.add_apply, mul_add, Finset.sum_add_distrib]
  map_smul' c _ := funext fun _ => by
    simp_rw [Pi.smul_apply, smul_eq_mul, mul_left_comm _ c, ← Finset.mul_sum, RingHom.id_apply]

private lemma linOfMat_single {k : Type u} {α : Type v} {β : Type w} [CommSemiring k] [Fintype α]
    [DecidableEq α] (M : β → α → k) (a : α) (b : β) :
    linOfMat M (Pi.single a 1) b = M b a := by simp [linOfMat, Pi.single_apply]

private noncomputable def tensorFunEquiv (k : Type u) [CommRing k] (α : Type v) (β : Type w)
    [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β] :
    ((α → k) ⊗[k] (β → k)) ≃ₗ[k] (α × β → k) :=
  LinearEquiv.ofLinearMap
    (TensorProduct.lift (LinearMap.mk₂ k (fun f u q => f q.1 * u q.2)
      (fun _ _ _ => funext fun _ => add_mul _ _ _) (fun _ _ _ => funext fun _ => mul_assoc _ _ _)
      (fun _ _ _ => funext fun _ => mul_add _ _ _)
      (fun _ _ _ => funext fun _ => mul_left_comm _ _ _)))
    { toFun := fun h => ∑ a, ∑ b, h (a, b) • (Pi.single a 1 ⊗ₜ[k] Pi.single b 1)
      map_add' := fun _ _ => by simp_rw [Pi.add_apply, add_smul, Finset.sum_add_distrib]
      map_smul' := fun _ _ => by simp_rw [Pi.smul_apply, smul_eq_mul, ← smul_smul,
        ← Finset.smul_sum, RingHom.id_apply] }
    (LinearMap.ext fun _ => funext fun ⟨_, _⟩ => by
      simp [map_sum, Finset.sum_apply, Pi.single_apply])
    (TensorProduct.ext' fun f u => by
      conv_rhs => rw [fun_eq_sum_single f, fun_eq_sum_single u]
      simp_rw [TensorProduct.sum_tmul, TensorProduct.tmul_sum, TensorProduct.tmul_smul,
        TensorProduct.smul_tmul', smul_smul, mul_comm]; rfl)

private lemma prod_single_eq {k : Type u} [CommSemiring k] {d n : ℕ} (I J : Fin n → Fin d) :
    (∏ t, (Pi.single (I t) (1 : k) : Fin d → k) (J t)) = if J = I then 1 else 0 :=
  if h : J = I then by subst h; simp else let ⟨t, ht⟩ := Function.ne_iff.mp h
    (Finset.prod_eq_zero (Finset.mem_univ t) (Pi.single_eq_of_ne ht _)).trans (if_neg h).symm

private noncomputable def piTensorCoord (k : Type u) [CommRing k] (d n : ℕ) :
    PiTensorProduct k (fun _ : Fin n => Fin d → k) ≃ₗ[k] ((Fin n → Fin d) → k) :=
  let ml : MultilinearMap k (fun _ : Fin n => Fin d → k) ((Fin n → Fin d) → k) :=
    { toFun := fun v I => ∏ s, v s (I s)
      map_update_add' := fun v t _ _ => funext fun I => by
        simp only [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ t), Function.update_self,
          Pi.add_apply, add_mul, Finset.prod_congr rfl fun s hs =>
            congrFun (Function.update_of_ne (Finset.ne_of_mem_erase hs) _ v) (I s)]
      map_update_smul' := fun v t _ _ => funext fun I => by
        simp only [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ t), Function.update_self,
          Pi.smul_apply, smul_eq_mul, mul_assoc, Finset.prod_congr rfl fun s hs =>
            congrFun (Function.update_of_ne (Finset.ne_of_mem_erase hs) _ v) (I s)] }
  LinearEquiv.ofLinearMap (PiTensorProduct.lift ml)
    { toFun := fun f => ∑ I, f I • PiTensorProduct.tprod k fun t => Pi.single (I t) (1 : k)
      map_add' := fun _ _ => by simp_rw [Pi.add_apply, add_smul, Finset.sum_add_distrib]
      map_smul' := fun _ _ => by simp_rw [Pi.smul_apply, smul_eq_mul, ← smul_smul,
        ← Finset.smul_sum, RingHom.id_apply] }
    (LinearMap.ext fun _ => funext fun _ => by simp [ml, Finset.sum_apply, prod_single_eq])
    (PiTensorProduct.ext (MultilinearMap.ext fun v => by
      simp only [LinearMap.comp_apply, LinearMap.compMultilinearMap_apply, LinearMap.id_apply,
        PiTensorProduct.lift.tprod, LinearMap.coe_mk, AddHom.coe_mk, ml, MultilinearMap.coe_mk]
      conv_rhs => rw [funext fun t => fun_eq_sum_single (v t)]
      rw [MultilinearMap.map_sum_finset]
      exact Finset.sum_congr rfl fun _ _ => (MultilinearMap.map_smul_univ _ _ _).symm))

private lemma piTensorCoord_tprod {k : Type u} [CommRing k] {d n : ℕ}
    (v : Fin n → Fin d → k) (I : Fin n → Fin d) :
    piTensorCoord k d n (PiTensorProduct.tprod k v) I = ∏ t, v t (I t) :=
  congrFun (PiTensorProduct.lift.tprod v) I

private lemma piTensorMap_comp {k : Type u} {V₁ : Type v} {V₂ : Type v'} {V₃ : Type w} [CommRing k]
    [AddCommGroup V₁] [Module k V₁] [AddCommGroup V₂] [Module k V₂] [AddCommGroup V₃] [Module k V₃]
    {n : ℕ} (f : V₂ →ₗ[k] V₃) (g : V₁ →ₗ[k] V₂) :
    PiTensorProduct.map (fun _ : Fin n => f) ∘ₗ PiTensorProduct.map (fun _ => g) =
      PiTensorProduct.map (fun _ => f ∘ₗ g) :=
  PiTensorProduct.ext (MultilinearMap.ext fun _ => by simp)

private def matTensorAct {k : Type u} [CommRing k] {d n : ℕ} (g : Matrix (Fin d) (Fin d) k) :
    Module.End k ((Fin n → Fin d) → k) :=
  linOfMat fun I J => ∏ t, g (I t) (J t)

private lemma piTensorCoord_map {k : Type u} [CommRing k] {d n : ℕ}
    (g : Matrix (Fin d) (Fin d) k) (x : PiTensorProduct k (fun _ : Fin n => Fin d → k)) :
    piTensorCoord k d n (PiTensorProduct.map (fun _ => g.mulVecLin) x) =
      matTensorAct g (piTensorCoord k d n x) :=
  LinearMap.congr_fun (f := (piTensorCoord k d n).toLinearMap ∘ₗ
      PiTensorProduct.map fun _ => g.mulVecLin)
    (g := matTensorAct g ∘ₗ (piTensorCoord k d n).toLinearMap)
    (PiTensorProduct.ext (MultilinearMap.ext fun _ => funext fun _ => by
      simp only [LinearMap.comp_apply, LinearMap.compMultilinearMap_apply, LinearEquiv.coe_coe,
        PiTensorProduct.map_tprod, piTensorCoord_tprod, matTensorAct, linOfMat, LinearMap.coe_mk,
        AddHom.coe_mk, Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, Fintype.prod_sum]
      exact Finset.sum_congr rfl fun _ _ => Finset.prod_mul_distrib)) x

private noncomputable def piTensorBasisEquiv {k : Type u} {V : Type v} [CommRing k]
    [AddCommGroup V] [Module k V] {d : ℕ} (eV : V ≃ₗ[k] (Fin d → k)) (n : ℕ) :
    PiTensorProduct k (fun _ : Fin n => V) ≃ₗ[k] ((Fin n → Fin d) → k) :=
  let e0 : PiTensorProduct k (fun _ : Fin n => V) ≃ₗ[k]
      PiTensorProduct k (fun _ : Fin n => Fin d → k) :=
    LinearEquiv.ofLinearMap (PiTensorProduct.map fun _ => eV.toLinearMap)
      (PiTensorProduct.map fun _ => eV.symm.toLinearMap)
      (PiTensorProduct.ext (MultilinearMap.ext fun _ => by simp))
      (PiTensorProduct.ext (MultilinearMap.ext fun _ => by simp))
  e0.trans (piTensorCoord k d n)

private lemma piTensorBasisEquiv_map {k : Type u} {V : Type v} [CommRing k]
    [AddCommGroup V] [Module k V] {d n : ℕ} (eV : V ≃ₗ[k] (Fin d → k)) (g : V →ₗ[k] V)
    (m : Matrix (Fin d) (Fin d) k) (hgm : eV.toLinearMap ∘ₗ g = m.mulVecLin ∘ₗ eV.toLinearMap)
    (x : PiTensorProduct k (fun _ : Fin n => V)) :
    piTensorBasisEquiv eV n (PiTensorProduct.map (fun _ => g) x) =
      matTensorAct m (piTensorBasisEquiv eV n x) :=
  (congrArg (piTensorCoord k d n) (LinearMap.congr_fun
    ((piTensorMap_comp (n := n) eV.toLinearMap g).trans
      (hgm ▸ (piTensorMap_comp m.mulVecLin eV.toLinearMap).symm)) x)).trans (piTensorCoord_map m _)

private lemma permRepr_single {k : Type u} [Semiring k] {n : ℕ} (σ τ : Equiv.Perm (Fin n)) :
    (MonoidAlgebra.basis (Equiv.Perm (Fin n)) k).repr (MonoidAlgebra.single σ 1) τ =
      if σ = τ then 1 else 0 := by
  change (MonoidAlgebra.basis _ k).repr (MonoidAlgebra.basis _ k σ) τ = _
  rw [Module.Basis.repr_self, Finsupp.single_apply]

private def permEnd (k : Type u) [CommRing k] (d r : ℕ) :
    Equiv.Perm (Fin r) →* Module.End k ((Fin r → Fin d) → k) where
  toFun σ := { toFun := fun f I => f (I ∘ σ), map_add' := fun _ _ => rfl,
               map_smul' := fun _ _ => rfl }
  map_one' := rfl; map_mul' _ _ := rfl

private lemma permEnd_comm {k : Type u} [CommRing k] {d r : ℕ} (σ : Equiv.Perm (Fin r))
    (g : Matrix (Fin d) (Fin d) k) :
    permEnd k d r σ ∘ₗ matTensorAct g = matTensorAct g ∘ₗ permEnd k d r σ :=
  LinearMap.ext fun f => funext fun I =>
    Fintype.sum_equiv (Equiv.arrowCongr σ (.refl _)) _ _ fun J => by
      change (∏ t, g (I (σ t)) (J t)) * f J =
        (∏ t, g (I t) (J (σ.symm t))) * f (fun t => J (σ.symm (σ t)))
      simp only [Equiv.symm_apply_apply]; congr 1
      rw [← Equiv.prod_comp σ fun t => g (I t) (J (σ.symm t))]; simp

private lemma permLift_eval {k : Type u} [CommRing k] {d r : ℕ} (hrd : r ≤ d)
    (x : MonoidAlgebra k (Equiv.Perm (Fin r))) (σ : Equiv.Perm (Fin r)) :
    MonoidAlgebra.lift k _ _ (permEnd k d r) x (Pi.single (Fin.castLE hrd) 1)
      (Fin.castLE hrd ∘ σ.symm) = (MonoidAlgebra.basis _ k).repr x σ := by
  induction x using MonoidAlgebra.induction_linear with
  | zero => simp
  | add _ _ h1 h2 => simp [h1, h2]
  | single τ c =>
    rw [MonoidAlgebra.lift_single, LinearMap.smul_apply, Pi.smul_apply, smul_eq_mul,
      (by simp : MonoidAlgebra.single τ c = c • MonoidAlgebra.single τ 1),
      map_smul, Finsupp.smul_apply, smul_eq_mul, permRepr_single]
    refine congrArg (c * ·) (by
      change (Pi.single (Fin.castLE hrd) (1 : k) : _ → k) (Fin.castLE hrd ∘ σ.symm ∘ τ) = _
      rw [Pi.single_apply]; exact if_congr ⟨fun h => Equiv.ext fun t => by
        simpa using congrArg σ (Fin.castLE_injective hrd (congrFun h t)), fun h => by
          subst h; exact funext fun t => congrArg (Fin.castLE hrd) (τ.symm_apply_apply t)⟩ rfl rfl)

private abbrev GLComm (k : Type u) [CommRing k] (d r : ℕ) :=
  @commSubalg k ((Fin r → Fin d) → k) (Matrix (Fin d) (Fin d) k)ˣ _ _ _
    fun g => matTensorAct (k := k) (d := d) (n := r) g.val

private lemma glComm_mat {k : Type u} [Field k] [CharZero k] {d r : ℕ}
    (S : GLComm k d r) (A : Matrix (Fin d) (Fin d) k) (I J : Fin r → Fin d) :
    S.1 (matTensorAct A (Pi.single I 1)) J = matTensorAct A (S.1 (Pi.single I 1)) J := by
  let _ := Classical.decEq k
  let g (c : k) := Matrix.scalar (Fin d) c + A
  let ep (a b) : Polynomial k := (if a = b then Polynomial.X else 0) + Polynomial.C (A a b)
  let q : Polynomial k := ∑ K : Fin r → Fin d, (Polynomial.C (S.1 (Pi.single K 1) J) *
    (∏ t, ep (K t) (I t)) - Polynomial.C (S.1 (Pi.single I 1) K) * ∏ t, ep (J t) (K t))
  have hq (c : k) : q.eval c =
      S.1 (matTensorAct (g c) (Pi.single I 1)) J - matTensorAct (g c) (S.1 (Pi.single I 1)) J := by
    have hep (a b) : (ep a b).eval c = g c a b := by
      by_cases h : a = b <;> simp [ep, g, Matrix.scalar_apply, h]
    conv_rhs => rw [fun_eq_sum_single (matTensorAct (g c) (Pi.single I 1))]
    simp only [q, Polynomial.eval_finsetSum, Polynomial.eval_sub, Polynomial.eval_mul,
      Polynomial.eval_prod, Polynomial.eval_C, hep, map_sum, map_smul, Finset.sum_apply,
      Pi.smul_apply, smul_eq_mul, matTensorAct, linOfMat_single, Finset.sum_sub_distrib,
      mul_comm (S.1 _ _)]; rfl
  have hq0 : q = 0 := by_contra fun hqn => by
    let p := (-A).charpoly * q
    have hpn := mul_ne_zero (-A).charpoly_monic.ne_zero hqn
    have h1 := (Finset.card_le_card (s := (Finset.range (p.natDegree + 1)).image (Nat.cast : ℕ → k))
      (t := p.roots.toFinset) fun _ hc => by
        obtain ⟨n, _, rfl⟩ := Finset.mem_image.mp hc
        rw [Multiset.mem_toFinset, Polynomial.mem_roots hpn, Polynomial.IsRoot, Polynomial.eval_mul]
        rcases eq_or_ne ((-A).charpoly.eval (n : k)) 0 with hd | hd
        · rw [hd, zero_mul]
        · rw [Matrix.eval_charpoly, sub_neg_eq_add] at hd
          have hu := (Matrix.isUnit_iff_isUnit_det (g n)).mpr (IsUnit.mk0 _ hd)
          have hs : S.1 (matTensorAct (g n) (Pi.single I 1)) J =
              matTensorAct (g n) (S.1 (Pi.single I 1)) J := by
            simpa [hu.unit_spec] using
              congrFun (LinearMap.congr_fun (S.2 hu.unit) (Pi.single I 1)) J
          rw [hq, sub_eq_zero.mpr hs, mul_zero]).trans
      ((Multiset.toFinset_card_le _).trans (Polynomial.card_roots' p))
    rw [Finset.card_image_of_injective _ Nat.cast_injective, Finset.card_range] at h1; omega
  exact sub_eq_zero.mp (by simpa [hq0, g] using (hq 0).symm)

private noncomputable def glSchurWeyl (k : Type u) [Field k] [CharZero k] {d r : ℕ} (hrd : r ≤ d) :
    MonoidAlgebra k (Equiv.Perm (Fin r)) ≃ₐ[k] GLComm k d r := by
  let Φ : MonoidAlgebra k (Equiv.Perm (Fin r)) →ₐ[k] GLComm k d r := MonoidAlgebra.lift k _ _
    { toFun := fun σ => ⟨permEnd k d r σ, fun g => permEnd_comm σ g.val⟩
      map_one' := Subtype.ext rfl, map_mul' := fun _ _ => Subtype.ext rfl }
  have hΦ (x) : (Φ x).1 = MonoidAlgebra.lift k _ _ (permEnd k d r) x := by
    induction x using MonoidAlgebra.induction_linear <;> simp_all [Φ]
  let I₀ : Fin r → Fin d := Fin.castLE hrd
  have hI₀ := Fin.castLE_injective hrd
  refine AlgEquiv.ofBijective Φ ⟨fun x y h => (MonoidAlgebra.basis _ k).repr.injective
    (Finsupp.ext fun σ => by
      rw [← permLift_eval hrd x σ, ← permLift_eval hrd y σ, ← hΦ, ← hΦ, h]), fun T => ?_⟩
  let x : MonoidAlgebra k (Equiv.Perm (Fin r)) :=
    ∑ σ, T.1 (Pi.single I₀ 1) (I₀ ∘ σ.symm) • MonoidAlgebra.single σ 1
  refine ⟨x, Subtype.ext (sub_eq_zero.mp ?_).symm⟩
  set S : GLComm k d r := T - Φ x
  have hS0 : S.1 (Pi.single I₀ 1) = 0 := funext fun J => by_contra fun hne => by
    have hrg (a : Fin d) : (∃ t, I₀ t = a) ↔ ∃ t, J t = a := by
      let P : Matrix (Fin d) (Fin d) k := Matrix.diagonal fun b => if b = a then 0 else 1
      have hP (f : (Fin r → Fin d) → k) (K) :
          matTensorAct P f K = (∏ t, if K t = a then (0 : k) else 1) * f K :=
        (sum_single_univ K fun L h => mul_eq_zero_of_left (let ⟨t, ht⟩ := Function.ne_iff.mp h.symm
          Finset.prod_eq_zero (Finset.mem_univ t) (Matrix.diagonal_apply_ne _ ht)) _).trans
          (by simp [P])
      have hc := glComm_mat S P I₀ J
      rw [(funext fun K => by rw [hP]; by_cases h : K = I₀ <;> simp [h] :
        matTensorAct P (Pi.single I₀ 1) = (∏ t, if I₀ t = a then (0 : k) else 1) • Pi.single I₀ 1),
        map_smul, Pi.smul_apply, smul_eq_mul, hP] at hc
      simpa [Finset.prod_eq_zero_iff] using congrArg (· = 0) (mul_right_cancel₀ hne hc)
    choose τ hτ using fun s => (hrg (J s)).mpr ⟨s, rfl⟩
    have hs : Function.Surjective τ := fun t =>
      let ⟨s, h⟩ := (hrg (I₀ t)).mp ⟨t, rfl⟩; ⟨s, hI₀ ((hτ s).trans h)⟩
    let σ := (Equiv.ofBijective τ ⟨Finite.injective_iff_surjective.mpr hs, hs⟩).symm
    refine hne ((funext fun s => (hτ s).symm : J = I₀ ∘ σ.symm) ▸ sub_eq_zero.mpr ?_)
    change T.1 (Pi.single I₀ 1) (I₀ ∘ σ.symm) = (Φ x).1 (Pi.single I₀ 1) (I₀ ∘ σ.symm)
    rw [hΦ, permLift_eval hrd x σ]
    simp only [x, map_sum, map_smul, Finsupp.finsetSum_apply, Finsupp.smul_apply, smul_eq_mul,
      permRepr_single]; simp
  change S.1 = 0; refine lin_eq_zero_of_single fun I => funext fun J => ?_
  let A : Matrix (Fin d) (Fin d) k := fun a b => if ∃ t, I₀ t = b ∧ I t = a then 1 else 0
  have hAI : matTensorAct A (Pi.single I₀ 1) = Pi.single I 1 := funext fun K => by
    rw [matTensorAct, linOfMat_single, Pi.single_apply, ← prod_single_eq I K]
    refine Finset.prod_congr rfl fun t _ => ?_
    dsimp only [A]; by_cases h : K t = I t
    · rw [if_pos ⟨t, rfl, h.symm⟩, h, Pi.single_eq_same]
    · rw [if_neg fun ⟨s, hs, ha⟩ => h (ha.symm.trans (congrArg I (hI₀ hs))), Pi.single_eq_of_ne h]
  simpa [hAI, hS0] using glComm_mat S A I₀ J

private lemma mem_comm_linOfMat {k : Type u} {α : Type v} {ι : Type w} [CommRing k] [Fintype α]
    [DecidableEq α] (A : ι → α → α → k) (F : Module.End k (α → k)) :
    F ∈ commSubalg (fun g => linOfMat (A g)) ↔ ∀ g x y,
      (∑ z, F (Pi.single z 1) x * A g z y) = ∑ z, A g x z * F (Pi.single y 1) z := by
  have hlhs (g x y) : F (linOfMat (A g) (Pi.single y 1)) x = ∑ z, F (Pi.single z 1) x * A g z y :=
    by conv_lhs => rw [fun_eq_sum_single (linOfMat (A g) (Pi.single y 1))]
       simp [map_sum, map_smul, Finset.sum_apply, linOfMat_single, mul_comm]
  refine ⟨fun hF g x y => (hlhs g x y).symm.trans
      (congrFun (LinearMap.congr_fun (hF g) (Pi.single y 1)) x),
    fun h g => LinearMap.ext fun f => funext fun x => ?_⟩
  conv_lhs => rw [fun_eq_sum_single f]
  conv_rhs => rw [fun_eq_sum_single f]
  simp only [LinearMap.comp_apply, map_sum, map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  exact Finset.sum_congr rfl fun y _ => congrArg (f y * ·) ((hlhs g x y).trans (h g x y))

private def matMixedAct {k : Type u} [CommRing k] {d r : ℕ} (g : (Matrix (Fin d) (Fin d) k)ˣ) :
    Module.End k (((Fin r → Fin d) × Fin d) → k) :=
  linOfMat fun p q => (∏ t, g.val (p.1 t) (q.1 t)) * (↑g⁻¹ : Matrix (Fin d) (Fin d) k) q.2 p.2

private abbrev GLMixedComm (k : Type u) [CommRing k] (d r : ℕ) :=
  @commSubalg k (((Fin r → Fin d) × Fin d) → k) (Matrix (Fin d) (Fin d) k)ˣ _ _ _
    (matMixedAct (k := k) (d := d) (r := r))

private lemma glMixedComm_finrank_le (k : Type u) [Field k] [CharZero k] {d r : ℕ}
    (hd : r + 1 ≤ d) : Module.finrank k (GLMixedComm k d r) ≤ (r + 1).factorial := by
  let sn : (Fin r → Fin d) × Fin d ≃ (Fin (r + 1) → Fin d) :=
    (Equiv.prodComm _ _).trans (Fin.snocEquiv fun _ => Fin d)
  let pt : GLMixedComm k d r →ₗ[k] GLComm k d (r + 1) :=
    { toFun := fun F => ⟨linOfMat fun P Q =>
        F.1 (Pi.single ((sn.symm Q).1, (sn.symm P).2) 1) ((sn.symm P).1, (sn.symm Q).2),
        (mem_comm_linOfMat (fun (g : (Matrix (Fin d) (Fin d) k)ˣ) (P Q : Fin (r + 1) → Fin d) =>
          ∏ t, g.val (P t) (Q t)) _).mpr fun g P Q => by
          obtain ⟨⟨I, v⟩, rfl⟩ := sn.surjective P; obtain ⟨⟨J, u⟩, rfl⟩ := sn.surjective Q
          let M (p q) := F.1 (Pi.single q 1) p
          let pr (A B : Fin r → Fin d) := ∏ t, g.1 (A t) (B t)
          let X : Matrix (Fin d) (Fin d) k := fun a c => ∑ K, M (I, a) (K, c) * pr K J
          let Y : Matrix (Fin d) (Fin d) k := fun c b => ∑ K, pr I K * M (K, c) (J, b)
          let gt : Matrix (Fin d) (Fin d) k := g.1.transpose
          let git : Matrix (Fin d) (Fin d) k := (↑g⁻¹ : Matrix (Fin d) (Fin d) k).transpose
          have hxy : X * git = git * Y := Matrix.ext fun a b => by
            have hf := (mem_comm_linOfMat _ F.1).mp F.2 g (I, a) (J, b)
            simp only [Fintype.sum_prod_type] at hf
            rw [Matrix.mul_apply, Matrix.mul_apply]
            simp only [X, Y, git, Matrix.transpose_apply, Finset.sum_mul, Finset.mul_sum]
            rw [Finset.sum_comm, Eq.comm, Finset.sum_comm, Eq.comm]
            simpa only [pr, mul_assoc, mul_left_comm ((↑g⁻¹ : Matrix (Fin d) (Fin d) k) _ a)]
              using hf
          have h1 : gt * git = 1 := by
            rw [← Matrix.transpose_mul, Units.inv_mul, Matrix.transpose_one]
          have h2 : git * gt = 1 := by
            rw [← Matrix.transpose_mul, Units.mul_inv, Matrix.transpose_one]
          have hyx : (gt * X) u v = (Y * gt) u v := congrFun (congrFun (by
            rw [← Matrix.mul_one (gt * X), ← h2, ← Matrix.mul_assoc, Matrix.mul_assoc gt X, hxy,
              ← Matrix.mul_assoc, h1, Matrix.one_mul] : gt * X = Y * gt) u) v
          rw [Matrix.mul_apply, Matrix.mul_apply] at hyx
          simp only [X, Y, gt, Matrix.transpose_apply, Finset.sum_mul, Finset.mul_sum] at hyx
          rw [Finset.sum_comm, Eq.comm, Finset.sum_comm, Eq.comm] at hyx
          simp only [linOfMat_single, ← sn.sum_comp, Fintype.sum_prod_type, Equiv.symm_apply_apply,
            (fun A B a b => by simp [sn, pr, Fin.prod_univ_castSucc] :
              ∀ A B a b, (∏ t, g.1 (sn (A, a) t) (sn (B, b) t)) = pr A B * g.1 a b)]
          exact (Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring).trans
            (hyx.trans (Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring))⟩
      map_add' := fun _ _ => Subtype.ext (by ext; simp [linOfMat, add_mul, Finset.sum_add_distrib])
      map_smul' := fun _ _ => Subtype.ext (by ext; simp [linOfMat, mul_assoc, ← Finset.mul_sum]) }
  refine (LinearMap.finrank_le_finrank_of_injective (fun F G (h : pt F = pt G) => Subtype.ext
    (Module.Basis.ext (Pi.basisFun k _) fun q => funext fun p => by
      simpa [pt, linOfMat_single, Pi.basisFun_apply] using congrFun (LinearMap.congr_fun
        (congrArg Subtype.val h) (Pi.single (sn (q.1, p.2)) 1)) (sn (p.1, q.2))))).trans_eq ?_
  rw [← (glSchurWeyl k hd).toLinearEquiv.finrank_eq,
    Module.finrank_eq_card_basis (MonoidAlgebra.basis _ k), Fintype.card_perm, Fintype.card_fin]

private lemma gramMat_inv (k : Type u) [Field k] [CharZero k] {d m : ℕ} (hd : m + 2 ≤ d)
    (πij : ∀ i j : Fin (m + 1), i ≠ j → Equiv.Perm (Fin m)) :
    let gMat : Matrix (Fin (m + 1)) (Fin (m + 1)) (MonoidAlgebra k (Equiv.Perm (Fin m))) :=
      fun i j => if h : i = j then (d : k) • 1 else MonoidAlgebra.single (πij i j h) 1
    ∃ hMat, gMat * hMat = 1 ∧ hMat * gMat = 1 := by
  let gQ : Matrix (Fin (m + 1)) (Fin (m + 1)) (MonoidAlgebra ℚ (Equiv.Perm (Fin m))) :=
    fun i j => if h : i = j then (d : ℚ) • 1 else MonoidAlgebra.single (πij i j h) 1
  have hinj : Function.Injective (LinearMap.mulLeft ℚ gQ) :=
    (injective_iff_map_eq_zero _).mpr fun X hX => by_contra fun hne => by
      let bS := MonoidAlgebra.basis (Equiv.Perm (Fin m)) ℚ
      obtain ⟨⟨i₀, l₀, τ₀⟩, _, hmax⟩ := Finset.univ.exists_max_image
        (fun p : Fin _ × Fin _ × _ => |bS.repr (X p.1 p.2.1) p.2.2|) ⟨(0, 0, 1), by simp⟩
      have hpos : 0 < |bS.repr (X i₀ l₀) τ₀| := by_contra fun h => hne <| Matrix.ext fun i l =>
        bS.repr.injective <| Finsupp.ext fun τ => abs_eq_zero.mp <| le_antisymm
          ((hmax (i, l, τ) (Finset.mem_univ _)).trans (not_lt.mp h)) (abs_nonneg _)
      have hrow : (d : ℚ) * bS.repr (X i₀ l₀) τ₀ =
          -∑ j ∈ Finset.univ.erase i₀, bS.repr (gQ i₀ j * X j l₀) τ₀ :=
        eq_neg_of_add_eq_zero_left <| by
          rw [← (by simp [gQ] : bS.repr (gQ i₀ i₀ * X i₀ l₀) τ₀ = d * bS.repr (X i₀ l₀) τ₀),
            Finset.add_sum_erase _ (fun j => bS.repr (gQ i₀ j * X j l₀) τ₀) (Finset.mem_univ i₀)]
          simpa [Matrix.mul_apply, map_sum, Finsupp.finsetSum_apply] using
            congrArg (fun Y => bS.repr (Y i₀ l₀) τ₀) hX
      have hs (π w) : bS.repr (MonoidAlgebra.single π 1 * w) τ₀ = bS.repr w (π⁻¹ * τ₀) := by
        induction w using MonoidAlgebra.induction_linear with
        | zero => simp
        | add _ _ h1 h2 => simp [mul_add, h1, h2]
        | single σ c =>
          rw [(by simp : MonoidAlgebra.single σ c = c • MonoidAlgebra.single σ 1),
            Algebra.mul_smul_comm, MonoidAlgebra.single_mul_single, one_mul, map_smul, map_smul,
            Finsupp.smul_apply, Finsupp.smul_apply, permRepr_single, permRepr_single]
          exact congrArg (c • ·) (if_congr ⟨fun h => by rw [← h, inv_mul_cancel_left],
            fun h => by rw [h, mul_inv_cancel_left]⟩ rfl rfl)
      have hbd : (d : ℚ) * |bS.repr (X i₀ l₀) τ₀| ≤ m * |bS.repr (X i₀ l₀) τ₀| := by
        rw [← abs_of_nonneg (Nat.cast_nonneg (α := ℚ) d), ← abs_mul, hrow, abs_neg]
        refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun j hj => ?_).trans
          (by rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ i₀),
            Finset.card_univ, Fintype.card_fin, Nat.add_sub_cancel, nsmul_eq_mul]))
        simpa [gQ, dif_neg (Finset.ne_of_mem_erase hj).symm, hs] using hmax (j, l₀, _) (by simp)
      have : (m : ℚ) + 2 ≤ d := by exact_mod_cast hd
      nlinarith
  obtain ⟨hQ, hGH⟩ := LinearMap.injective_iff_surjective.mp hinj 1
  change gQ * hQ = 1 at hGH
  have hHG : hQ * gQ = 1 := sub_eq_zero.mp <| hinj <| by
    change gQ * (hQ * gQ - 1) = gQ * 0
    rw [mul_sub, ← Matrix.mul_assoc, hGH, Matrix.one_mul, Matrix.mul_one, sub_self, mul_zero]
  let qk := (MonoidAlgebra.lift ℚ _ _ (MonoidAlgebra.of k (Equiv.Perm (Fin m)))).toRingHom
  intro gMat
  have hgk : qk.mapMatrix gQ = gMat := Matrix.ext fun i j => by
    change qk (gQ i j) = _; by_cases h : i = j <;> simp [qk, gQ, gMat, h, Nat.cast_smul_eq_nsmul]
  exact ⟨qk.mapMatrix hQ, by rw [← hgk, ← map_mul, hGH, map_one],
    by rw [← hgk, ← map_mul, hHG, map_one]⟩

private noncomputable def succAbovePerm {m : ℕ} (σ : Equiv.Perm (Fin (m + 1))) (i : Fin (m + 1)) :
    Equiv.Perm (Fin m) :=
  have h (t) := Fin.exists_succAbove_eq (σ.injective.ne (i.succAbove_ne t))
  Equiv.ofBijective (fun t => (h t).choose) (Finite.injective_iff_bijective.mp fun _ _ e =>
    Fin.succAbove_right_injective <| σ.injective <|
      (h _).choose_spec.symm.trans ((congrArg _ e).trans (h _).choose_spec))

private lemma succAbovePerm_spec {m : ℕ} (σ : Equiv.Perm (Fin (m + 1))) (i : Fin (m + 1))
    (t : Fin m) : (σ i).succAbove (succAbovePerm σ i t) = σ (i.succAbove t) :=
  (Fin.exists_succAbove_eq (σ.injective.ne (i.succAbove_ne t))).choose_spec

private def mixedContract {k : Type u} [CommRing k] {d m : ℕ} (i : Fin (m + 1)) :
    (((Fin (m + 1) → Fin d) × Fin d) → k) →ₗ[k] ((Fin m → Fin d) → k) where
  toFun f I := ∑ a, f (i.insertNth a I, a)
  map_add' _ _ := funext fun _ => Finset.sum_add_distrib
  map_smul' _ _ := funext fun _ => by
    simp_rw [Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum, RingHom.id_apply]

private def mixedInclude {k : Type u} [CommRing k] {d m : ℕ} (i : Fin (m + 1)) :
    ((Fin m → Fin d) → k) →ₗ[k] (((Fin (m + 1) → Fin d) × Fin d) → k) where
  toFun u p := if p.1 i = p.2 then u (p.1 ∘ i.succAbove) else 0
  map_add' _ _ := funext fun _ => by dsimp; split_ifs <;> simp
  map_smul' _ _ := funext fun _ => by dsimp; split_ifs <;> simp

private lemma mixedContract_equiv {k : Type u} [CommRing k] {d m : ℕ} (i : Fin (m + 1))
    (g : (Matrix (Fin d) (Fin d) k)ˣ) :
    mixedContract i ∘ₗ matMixedAct g = matTensorAct g.val ∘ₗ mixedContract (m := m) i :=
  LinearMap.ext fun f => funext fun I => by
    have hinv (b c) : (∑ a, (↑g⁻¹ : Matrix (Fin d) (Fin d) k) b a * g.val a c) =
        if b = c then 1 else 0 := by
      simpa [Matrix.mul_apply, Matrix.one_apply] using congrFun (congrFun g.inv_val b) c
    simp only [LinearMap.comp_apply, mixedContract, matMixedAct, matTensorAct, linOfMat,
      LinearMap.coe_mk, AddHom.coe_mk, Fintype.sum_prod_type, Finset.mul_sum]
    rw [Finset.sum_comm, ← (i.insertNthEquiv fun _ : Fin (m + 1) => Fin d).sum_comp,
      Fintype.sum_prod_type, Finset.sum_comm]
    refine Finset.sum_congr rfl fun K _ => Finset.sum_congr rfl fun c _ => ?_
    rw [Finset.sum_comm]
    have hb (b) : (∑ a, (∏ t, g.val (i.insertNth (α := fun _ => Fin d) a I t)
        (i.insertNth (α := fun _ => Fin d) c K t)) * (↑g⁻¹ : Matrix (Fin d) (Fin d) k) b a *
        f (i.insertNth c K, b)) =
        if b = c then (∏ t, g.val (I t) (K t)) * f (i.insertNth c K, b) else 0 := by
      trans (∏ t, g.val (I t) (K t)) * f (i.insertNth c K, b) *
        ∑ a, (↑g⁻¹ : Matrix (Fin d) (Fin d) k) b a * g.val a c
      · rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ => ?_
        rw [Fin.prod_univ_succAbove _ i]; simp only [Fin.insertNth_apply_same,
          Fin.insertNth_apply_succAbove]; ring
      · rw [hinv b c]; split_ifs <;> [exact mul_one _; exact mul_zero _]
    exact (Finset.sum_congr rfl fun b _ => hb b).trans (by simp)

private lemma mixedInclude_equiv {k : Type u} [CommRing k] {d m : ℕ} (i : Fin (m + 1))
    (g : (Matrix (Fin d) (Fin d) k)ˣ) :
    mixedInclude i ∘ₗ matTensorAct g.val = matMixedAct g ∘ₗ mixedInclude (m := m) i :=
  LinearMap.ext fun u => funext fun ⟨I, a⟩ => by
    have hinv : (∑ c, g.val (I i) c * (↑g⁻¹ : Matrix (Fin d) (Fin d) k) c a) =
        if I i = a then 1 else 0 := by
      simpa [Matrix.mul_apply, Matrix.one_apply] using congrFun (congrFun g.val_inv (I i)) a
    simp only [LinearMap.comp_apply, mixedInclude, matMixedAct, matTensorAct, linOfMat,
      LinearMap.coe_mk, AddHom.coe_mk, Fintype.sum_prod_type]
    trans (∑ c, g.val (I i) c * (↑g⁻¹ : Matrix (Fin d) (Fin d) k) c a) *
      ∑ K, (∏ t, g.val (I (i.succAbove t)) (K t)) * u K
    · rw [hinv]; split_ifs <;> [exact (one_mul _).symm; exact (zero_mul _).symm]
    rw [Finset.sum_mul]; symm
    rw [← (i.insertNthEquiv fun _ : Fin (m + 1) => Fin d).sum_comp, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun K _ => ?_
    change (∑ b, (∏ t, g.val (I t) (i.insertNth (α := fun _ => Fin d) c K t)) * _ *
      if i.insertNth (α := fun _ => Fin d) c K i = b then
        u (i.insertNth (α := fun _ => Fin d) c K ∘ i.succAbove) else 0) = _
    simp only [Fin.insertNth_apply_same, mul_ite, mul_zero, Finset.sum_ite_eq, Finset.mem_univ,
      ↓reduceIte, Fin.prod_univ_succAbove _ i, Fin.insertNth_apply_succAbove]
    rw [(funext fun t => i.insertNth_apply_succAbove (α := fun _ => Fin d) c K t :
      i.insertNth (α := fun _ => Fin d) c K ∘ i.succAbove = K)]; ring

private lemma mixedContract_include_ne {k : Type u} [CommRing k] {d m : ℕ} {i j : Fin (m + 1)}
    (hij : i ≠ j) :
    ∃ π : Equiv.Perm (Fin m), mixedContract i ∘ₗ mixedInclude j = permEnd k d m π := by
  obtain ⟨s, hs⟩ := Fin.exists_succAbove_eq hij.symm
  let π := succAbovePerm (Equiv.swap i j) j
  refine ⟨π, LinearMap.ext fun u => funext fun I => ?_⟩
  have hj (a) : i.insertNth (α := fun _ => Fin d) a I j = I s := by
    rw [← hs, Fin.insertNth_apply_succAbove]
  simp only [LinearMap.comp_apply, mixedContract, mixedInclude, LinearMap.coe_mk, AddHom.coe_mk,
    hj, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
  refine congrArg u (funext fun t => ?_)
  have hsp : i.succAbove (π t) = Equiv.swap i j (j.succAbove t) := by
    simpa [π] using succAbovePerm_spec (Equiv.swap i j) j t
  change i.insertNth (α := fun _ => Fin d) (I s) I (j.succAbove t) = I (π t)
  by_cases h : j.succAbove t = i
  · rw [h, Fin.insertNth_apply_same, (Fin.succAbove_right_injective
      (by rw [h, Equiv.swap_apply_left, ← hs] at hsp; exact hsp) : π t = s)]
  · have he : i.succAbove (π t) = j.succAbove t := by
      simpa [Equiv.swap_apply_of_ne_of_ne h (j.succAbove_ne t)] using hsp
    rw [← he, Fin.insertNth_apply_succAbove]

private def mixedPermAct (k : Type u) [Field k] (d m : ℕ) :
    Equiv.Perm (Fin (m + 1)) →* GLMixedComm k d (m + 1) where
  toFun σ := ⟨{ toFun := fun f p => f (p.1 ∘ σ, p.2), map_add' := fun _ _ => rfl,
                map_smul' := fun _ _ => rfl },
    fun g => LinearMap.ext fun f => funext fun ⟨I, a⟩ => by
      simp only [LinearMap.comp_apply, LinearMap.coe_mk, AddHom.coe_mk, matMixedAct, linOfMat,
        Fintype.sum_prod_type]
      refine Fintype.sum_equiv (Equiv.arrowCongr σ (.refl _)) _ _ fun J =>
        Finset.sum_congr rfl fun b _ => ?_
      change (∏ t, g.val (I (σ t)) (J t)) * _ * f (J, b) =
        (∏ t, g.val (I t) (J (σ.symm t))) * _ * f (fun t => J (σ.symm (σ t)), b)
      simp only [Equiv.symm_apply_apply]; congr 2
      rw [← Equiv.prod_comp σ fun t => g.val (I t) (J (σ.symm t))]; simp⟩
  map_one' := Subtype.ext rfl; map_mul' _ _ := Subtype.ext rfl

private lemma mixedPerm_intertwine {k : Type u} [Field k] {d m : ℕ}
    (σ : Equiv.Perm (Fin (m + 1))) :
    (∀ l f, mixedContract l ((mixedPermAct k d m σ).1 f) =
      permEnd k d m (succAbovePerm σ (σ.symm l)) (mixedContract (σ.symm l) f)) ∧
    (∀ j v, (mixedPermAct k d m σ).1 (mixedInclude j v) =
      mixedInclude (σ j) (permEnd k d m (succAbovePerm σ j) v)) :=
  ⟨fun l f => funext fun I => by
      change (∑ a : Fin d, _) = ∑ a : Fin d, _
      exact Finset.sum_congr rfl fun a _ => congrArg (fun z => f (z, a)) <| funext fun s => by
        change l.insertNth (α := fun _ => Fin d) a I (σ s) =
          (σ.symm l).insertNth (α := fun _ => Fin d) a (I ∘ succAbovePerm σ (σ.symm l)) s
        by_cases hs : s = σ.symm l
        · subst hs; simp
        · obtain ⟨t, rfl⟩ := Fin.exists_succAbove_eq hs
          simp [← (by simpa using succAbovePerm_spec σ (σ.symm l) t :
            l.succAbove (succAbovePerm σ (σ.symm l) t) = σ ((σ.symm l).succAbove t))],
   fun j v => funext fun ⟨I, a⟩ => by
      change (if I (σ j) = a then v fun t => I (σ (j.succAbove t)) else 0) =
        if I (σ j) = a then v fun t => I ((σ j).succAbove (succAbovePerm σ j t)) else 0
      simp_rw [succAbovePerm_spec]⟩

private noncomputable def glMixedFinish (k : Type u) [Field k] [CharZero k] {d m : ℕ}
    (hd : m + 2 ≤ d) (Eop : Fin (m + 1) → Fin (m + 1) →
      MonoidAlgebra k (Equiv.Perm (Fin m)) →ₗ[k] GLMixedComm k d (m + 1))
    (hker : ∀ f, (∀ l, mixedContract (m := m) l f = 0) → ∀ i j x, (Eop i j x).1 f = 0)
    (hprj : ∀ M : Matrix (Fin (m + 1)) (Fin (m + 1)) _, (∑ i, ∑ j, (Eop i j (M i j)).1) = 0 →
      ∀ i j, MonoidAlgebra.lift k _ _ (permEnd k d m) (M i j) = 0)
    (hEm : ∀ i j i' j' x y, Eop i j x * Eop i' j' y = if j = i' then Eop i j' (x * y) else 0)
    (hec : ∀ u, (∑ i, Eop i i 1) * MonoidAlgebra.lift k _ _ (mixedPermAct k d m) u =
      MonoidAlgebra.lift k _ _ (mixedPermAct k d m) u * ∑ i, Eop i i 1) :
    (MonoidAlgebra k (Equiv.Perm (Fin (m + 1))) ×
      Matrix (Fin (m + 1)) (Fin (m + 1)) (MonoidAlgebra k (Equiv.Perm (Fin m)))) ≃ₐ[k]
      GLMixedComm k d (m + 1) := by
  let _ : Ring (GLMixedComm k d (m + 1)) := Subalgebra.toRing _
  let ρ1 := MonoidAlgebra.lift k _ _ (mixedPermAct k d m)
  let φ (M : Matrix (Fin (m + 1)) (Fin (m + 1)) _) := ∑ i, ∑ j, Eop i j (M i j)
  let e1 := ∑ i, Eop i i 1
  have he0c (u) : (1 - e1) * ρ1 u = ρ1 u * (1 - e1) := by
    rw [sub_mul, mul_sub, one_mul, mul_one, hec]
  have h2L (M) : (1 - e1) * φ M = 0 := by simp [φ, e1, sub_mul, Finset.mul_sum, Finset.sum_mul, hEm]
  have h2R (M) : φ M * (1 - e1) = 0 := by
    simp only [φ, e1, mul_sub, mul_one, Finset.mul_sum, Finset.sum_mul, hEm, Finset.sum_ite_eq',
      Finset.mem_univ, ↓reduceIte]; rw [Finset.sum_comm, sub_self]
  have hes : φ 1 = e1 := by simp [φ, e1, Matrix.one_apply, apply_ite (Eop _ _)]
  let Ψ : (MonoidAlgebra k (Equiv.Perm (Fin (m + 1))) ×
      Matrix (Fin (m + 1)) (Fin (m + 1)) (MonoidAlgebra k (Equiv.Perm (Fin m)))) →ₐ[k]
      GLMixedComm k d (m + 1) :=
    { toFun := fun p => (1 - e1) * ρ1 p.1 + φ p.2
      map_one' := by simp [hes], map_zero' := by simp [φ, Matrix.zero_apply]
      map_add' := fun _ _ => by simp [φ, mul_add, Finset.sum_add_distrib]; abel
      map_mul' := fun p q => by
        have he1 : e1 * e1 = e1 := by simp [e1, Finset.sum_mul, Finset.mul_sum, hEm]
        have h4 : φ p.2 * φ q.2 = φ (p.2 * q.2) := by
          simp_rw [φ, Finset.sum_mul, Finset.mul_sum, hEm, Matrix.mul_apply, map_sum]
          exact Finset.sum_congr rfl fun _ _ => (Finset.sum_congr rfl fun _ _ =>
            Finset.sum_comm).trans (Finset.sum_comm.trans (by simp))
        simp only [Prod.fst_mul, Prod.snd_mul, add_mul, mul_add, he0c p.1, mul_assoc (ρ1 p.1), h2L,
          ← mul_assoc (φ _), h2R, mul_zero, zero_mul, add_zero, zero_add, h4]
        rw [← mul_assoc (1 - e1), (by rw [mul_sub, mul_one, sub_mul, one_mul, he1, sub_self,
          sub_zero] : (1 - e1) * (1 - e1) = 1 - e1), ← mul_assoc, ← he0c, mul_assoc, ← map_mul]
      commutes' := fun _ => by
        simp [φ, Algebra.algebraMap_eq_smul_one, ← Finset.smul_sum, hes, ← smul_add] }
  have hinj : Function.Injective Ψ.toLinearMap := (injective_iff_map_eq_zero _).mpr fun ⟨u, M⟩ h0 =>
    by
      let I₀ : Fin (m + 1) → Fin d := Fin.castLE (by omega)
      let v₀ : ((Fin (m + 1) → Fin d) × Fin d) → k := Pi.single (I₀, ⟨m + 1, hd⟩) 1
      have hcu (w l) : mixedContract (m := m) l ((ρ1 w).1 v₀) = 0 := by
        induction w using MonoidAlgebra.induction_linear with
        | zero => simp
        | add _ _ h1 h2 => simp [h1, h2]
        | single τ c =>
          rw [MonoidAlgebra.lift_single, Subalgebra.coe_smul, LinearMap.smul_apply, map_smul]
          refine smul_eq_zero_of_right c (funext fun I => Finset.sum_eq_zero (s := Finset.univ)
            fun a _ => (Pi.single_eq_of_ne (fun h => by
              have h1 := congrArg Fin.val (congrFun (Prod.mk.inj h).1 (τ.symm l))
              have h2 : a = ⟨m + 1, hd⟩ := (Prod.mk.inj h).2
              simp [Fin.insertNth_apply_same, h2, I₀] at h1; omega) 1 :
              v₀ (l.insertNth a I ∘ τ, a) = 0))
      have hev (w σ) : (ρ1 w).1 v₀ (I₀ ∘ σ.symm, ⟨m + 1, hd⟩) =
          (MonoidAlgebra.basis _ k).repr w σ := by
        induction w using MonoidAlgebra.induction_linear with
        | zero => simp
        | add _ _ h1 h2 => simp [h1, h2]
        | single τ c =>
          rw [MonoidAlgebra.lift_single, Subalgebra.coe_smul, LinearMap.smul_apply, Pi.smul_apply,
            smul_eq_mul, (by simp : MonoidAlgebra.single τ c = c • MonoidAlgebra.single τ 1),
            map_smul, Finsupp.smul_apply, smul_eq_mul, permRepr_single]
          exact congrArg (c * ·) (by
            dsimp only [mixedPermAct, MonoidHom.coe_mk, OneHom.coe_mk, LinearMap.coe_mk,
              AddHom.coe_mk, v₀]
            rw [Pi.single_apply]; exact if_congr ⟨fun h => Equiv.ext fun t => by
              simpa using congrArg σ (Fin.castLE_injective _ (congrFun (Prod.mk.inj h).1 t)),
              fun h => by subst h; exact Prod.ext (funext fun t =>
                congrArg I₀ (τ.symm_apply_apply t)) rfl⟩ rfl rfl)
      have hu0 : u = 0 := (MonoidAlgebra.basis _ k).repr.injective <| Finsupp.ext fun σ => by
        have h1 : ((ρ1 u).1 v₀ - e1.1 ((ρ1 u).1 v₀) + (φ M).1 v₀) (I₀ ∘ σ.symm, ⟨m + 1, hd⟩) = 0 :=
          by simpa [Ψ, sub_mul] using congrFun (LinearMap.congr_fun (congrArg Subtype.val h0) v₀) _
        have hc0 (l) : mixedContract (m := m) l v₀ = 0 := by simpa using hcu 1 l
        simpa only [e1, φ, AddSubmonoidClass.coe_finsetSum, LinearMap.sum_apply, hker _ hc0,
          hker _ (hcu u), Finset.sum_const_zero, sub_zero, add_zero, hev, map_zero,
          Finsupp.zero_apply] using h1
      subst hu0; refine Prod.ext rfl (Matrix.ext fun i j =>
        (MonoidAlgebra.basis _ k).repr.injective <| Finsupp.ext fun π => ?_)
      have hM : (∑ i', ∑ j', (Eop i' j' (M i' j')).1) = 0 := by
        simpa [Ψ, φ, AddSubmonoidClass.coe_finsetSum] using congrArg Subtype.val h0
      simpa [← permLift_eval (by omega : m ≤ d) (M i j) π] using
        congrFun (LinearMap.congr_fun (hprj M hM i j) _) (Fin.castLE (by omega) ∘ π.symm)
  exact AlgEquiv.ofBijective Ψ ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank <|
    le_antisymm (LinearMap.finrank_le_finrank_of_injective hinj) <|
      (glMixedComm_finrank_le k hd).trans_eq <| Eq.symm <| by
        rw [Module.finrank_prod, Module.finrank_matrix]
        simp_rw [Module.finrank_eq_card_basis (MonoidAlgebra.basis _ k), Fintype.card_perm,
          Fintype.card_fin]
        rw [Nat.factorial_succ (m + 1), Nat.factorial_succ m]; ring).mp hinj⟩

private noncomputable def glMixedSchurWeyl (k : Type u) [Field k] [CharZero k] {d m : ℕ}
    (hd : m + 2 ≤ d) :
    (MonoidAlgebra k (Equiv.Perm (Fin (m + 1))) ×
      Matrix (Fin (m + 1)) (Fin (m + 1)) (MonoidAlgebra k (Equiv.Perm (Fin m)))) ≃ₐ[k]
      GLMixedComm k d (m + 1) := by
  let cOp := mixedContract (k := k) (d := d) (m := m)
  let iOp := mixedInclude (k := k) (d := d) (m := m)
  let πij (i j : Fin (m + 1)) (h : i ≠ j) := (mixedContract_include_ne (k := k) (d := d) h).choose
  let gMat : Matrix (Fin (m + 1)) (Fin (m + 1)) (MonoidAlgebra k (Equiv.Perm (Fin m))) :=
    fun i j => if h : i = j then (d : k) • 1 else MonoidAlgebra.single (πij i j h) 1
  have hinv := gramMat_inv k hd πij; let hMat := hinv.choose; obtain ⟨hGH, hHG⟩ := hinv.choose_spec
  let ρm := MonoidAlgebra.lift k (Module.End k ((Fin m → Fin d) → k)) _ (permEnd k d m)
  have hci (i j u) : cOp i (iOp j u) = ρm (gMat i j) u :=
    if h : i = j then by subst h; ext; simp [gMat, cOp, iOp, mixedContract, mixedInclude]
    else by simpa [gMat, dif_neg h, ρm] using
      LinearMap.congr_fun (mixedContract_include_ne (k := k) (d := d) h).choose_spec u
  have hρm (x) (g : (Matrix (Fin d) (Fin d) k)ˣ) (u) :
      ρm x (matTensorAct g.val u) = matTensorAct g.val (ρm x u) := by
    induction x using MonoidAlgebra.induction_linear with
    | zero => simp
    | add _ _ h1 h2 => simp [h1, h2]
    | single σ c =>
      simpa [ρm] using congrArg (c • ·) (LinearMap.congr_fun (permEnd_comm σ g.val) u)
  let jOp (j) := ∑ l, ρm (hMat j l) ∘ₗ cOp l
  have hji (j i u) : jOp j (iOp i u) = if j = i then u else 0 :=
    (by simp [jOp, Matrix.mul_apply, map_sum, LinearMap.sum_apply, hci] :
      _ = ρm ((hMat * gMat) j i) u).trans (by rw [hHG, Matrix.one_apply]; split_ifs <;> simp)
  let Eop (i j : Fin (m + 1)) :
      MonoidAlgebra k (Equiv.Perm (Fin m)) →ₗ[k] GLMixedComm k d (m + 1) :=
    { toFun := fun x => ⟨iOp i ∘ₗ ρm x ∘ₗ jOp j, fun g => LinearMap.ext fun f => by
        have hj : jOp j (matMixedAct g f) = matTensorAct g.val (jOp j f) := by
          simp only [jOp, LinearMap.sum_apply, LinearMap.comp_apply, map_sum]
          exact Finset.sum_congr rfl fun l _ => (congrArg _
            (LinearMap.congr_fun (mixedContract_equiv l g) f)).trans (hρm _ g _)
        simpa only [LinearMap.comp_apply, hj, hρm] using
          LinearMap.congr_fun (mixedInclude_equiv i g) (ρm x (jOp j f))⟩
      map_add' := fun _ _ => Subtype.ext (by ext; simp)
      map_smul' := fun _ _ => Subtype.ext (by ext; simp) }
  let e1 := ∑ i, Eop i i 1
  have he1 (f) : e1.1 f = ∑ j, iOp j (jOp j f) := by
    simp [e1, Eop, AddSubmonoidClass.coe_finsetSum, LinearMap.sum_apply]
  have he1_c (i f) : cOp i (e1.1 f) = cOp i f := by
    simp only [he1, jOp, LinearMap.sum_apply, LinearMap.comp_apply, map_sum]; rw [Finset.sum_comm]
    have hl (l) : (∑ j, cOp i (iOp j (ρm (hMat j l) (cOp l f)))) =
        if i = l then cOp l f else 0 :=
      (by simp [Matrix.mul_apply, map_sum, LinearMap.sum_apply, hci] :
        _ = ρm ((gMat * hMat) i l) (cOp l f)).trans
        (by rw [hGH, Matrix.one_apply]; split_ifs <;> simp)
    exact (Finset.sum_congr rfl fun l _ => hl l).trans (by simp)
  have he1_i (i u) : e1.1 (iOp i u) = iOp i u := by
    simp only [he1, hji, apply_ite (iOp _), map_zero, Finset.sum_ite_eq', Finset.mem_univ,
      ↓reduceIte]
  refine glMixedFinish k hd Eop (fun _ hf _ _ _ => by simp [Eop, jOp, cOp, hf])
    (fun M hM i₀ j₀ => LinearMap.ext fun v => by
      simpa only [Eop, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.sum_apply, LinearMap.comp_apply,
        map_sum, hji, apply_ite (iOp _), apply_ite (jOp _), apply_ite (ρm _), map_zero,
        Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, LinearMap.zero_apply]
        using (by simp [hM] : jOp i₀ ((∑ i, ∑ j, (Eop i j (M i j)).1) (iOp j₀ v)) = 0))
    (fun _ _ _ _ _ _ => Subtype.ext <| LinearMap.ext fun _ => by
      simp only [Subalgebra.coe_mul, Eop, LinearMap.coe_mk, AddHom.coe_mk, Module.End.mul_apply,
        LinearMap.comp_apply, hji, map_mul]; split_ifs <;> simp)
    fun u => by
      change e1 * _ = _ * e1
      induction u using MonoidAlgebra.induction_linear with
      | zero => simp
      | add _ _ h1 h2 => simp [mul_add, add_mul, h1, h2]
      | single σ c =>
        simp only [MonoidAlgebra.lift_single, Algebra.mul_smul_comm, Algebra.smul_mul_assoc]
        refine congrArg (c • ·) (Subtype.ext <| LinearMap.ext fun f => ?_)
        obtain ⟨h1, h2⟩ := mixedPerm_intertwine (k := k) (d := d) σ
        have hA : e1.1 ((mixedPermAct k d m σ).1 (e1.1 f)) = e1.1 ((mixedPermAct k d m σ).1 f) := by
          simp only [he1 ((mixedPermAct k d m σ).1 _), jOp, LinearMap.sum_apply,
            LinearMap.comp_apply, cOp, h1, he1_c]
        exact hA.symm.trans (by
          change _ = (mixedPermAct k d m σ).1 (e1.1 f)
          rw [he1 f]; simp only [map_sum, iOp, h2, he1_i])

private noncomputable def mixedAlgEquivBicross (k : Type u) (V : Type v) [Field k] [CharZero k]
    [AddCommGroup V] [Module k V] [Module.Finite k V] (m : ℕ) (hV : m + 2 ≤ Module.finrank k V) :
    commSubalg (fun g : V ≃ₗ[k] V =>
      TensorProduct.map (PiTensorProduct.map (fun _ : Fin (m + 1) => g.toLinearMap))
        (Module.Dual.transpose (R := k) g.symm.toLinearMap)) ≃ₐ[k]
    SymBicross k m := by
  let bV := Module.finBasis k V; let eV := bV.equivFun
  let eR : Module.Dual k V ≃ₗ[k] (Fin (Module.finrank k V) → k) :=
    { toFun := fun φ a => φ (bV a), invFun := fun u => ∑ a, u a • bV.coord a
      left_inv := fun _ => bV.ext fun _ => by simp
      right_inv := fun _ => funext fun _ => by simp [Finsupp.single_apply]
      map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
  let eM := (TensorProduct.congr (piTensorBasisEquiv eV (m + 1)) eR).trans (tensorFunEquiv k _ _)
  have htw (g : V ≃ₗ[k] V) (mu : (Matrix (Fin (Module.finrank k V)) (Fin _) k)ˣ)
      (hg : eV.toLinearMap ∘ₗ g.toLinearMap = mu.val.mulVecLin ∘ₗ eV.toLinearMap)
      (hgi : eV.toLinearMap ∘ₗ g.symm.toLinearMap =
        (↑mu⁻¹ : Matrix _ _ k).mulVecLin ∘ₗ eV.toLinearMap) (z) :
      eM (TensorProduct.map (PiTensorProduct.map fun _ => g.toLinearMap)
        (Module.Dual.transpose (R := k) g.symm.toLinearMap) z) = matMixedAct mu (eM z) :=
    TensorProduct.induction_on z (by simp) (fun x φ => funext fun ⟨I, a⟩ => by
      have hv : g.symm (bV a) = ∑ b, (↑mu⁻¹ : Matrix _ _ k) b a • bV b := eV.injective <|
        funext fun c => by
          simpa [eV, Matrix.mulVec, dotProduct, Finsupp.single_apply] using
            congrFun (LinearMap.congr_fun hgi (bV a)) c
      change piTensorBasisEquiv eV (m + 1) _ I * φ (g.symm (bV a)) = _
      rw [piTensorBasisEquiv_map eV g.toLinearMap mu.val hg, hv, map_sum]
      simp only [map_smul, smul_eq_mul, matTensorAct, matMixedAct, linOfMat, LinearMap.coe_mk,
        AddHom.coe_mk, Fintype.sum_prod_type, Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun J _ => Finset.sum_congr rfl fun b _ => by
        change _ * _ * ((↑mu⁻¹ : Matrix (Fin _) (Fin _) k) b a * _) =
          _ * _ * (piTensorBasisEquiv eV (m + 1) x J * φ (bV b)); ring)
      fun _ _ h1 h2 => by simp only [map_add, h1, h2]
  refine (commSubalgCongr (α₂ := matMixedAct) eM (fun mu => ?_) fun g => ?_).trans
    ((glMixedSchurWeyl k hV).symm.trans (symBicrossOrbitEquiv k m).symm)
  · let gE : (Fin _ → k) ≃ₗ[k] (Fin _ → k) := LinearEquiv.ofLinearMap mu.val.mulVecLin
      (↑mu⁻¹ : Matrix _ _ k).mulVecLin (LinearMap.ext fun _ => by simp [Matrix.mulVec_mulVec])
      (LinearMap.ext fun _ => by simp [Matrix.mulVec_mulVec])
    exact ⟨eV.trans (gE.trans eV.symm), htw _ mu (LinearMap.ext fun _ => eV.apply_symm_apply _)
      (LinearMap.ext fun _ => eV.apply_symm_apply _)⟩
  · have ha (f : V →ₗ[k] V) :
        eV.toLinearMap ∘ₗ f = (LinearMap.toMatrix bV bV f).mulVecLin ∘ₗ eV.toLinearMap :=
      LinearMap.ext fun v => (LinearMap.toMatrix_mulVec_repr bV bV f v).symm
    exact ⟨⟨LinearMap.toMatrix bV bV g.toLinearMap, LinearMap.toMatrix bV bV g.symm.toLinearMap,
      by rw [← LinearMap.toMatrix_comp, g.comp_symm, LinearMap.toMatrix_id],
      by rw [← LinearMap.toMatrix_comp, g.symm_comp, LinearMap.toMatrix_id]⟩,
      htw g _ (ha _) (ha _)⟩

private structure WHA (k : Type u) (A : Type v) [CommRing k] [Ring A] [Algebra k A] where
  comul : A →ₗ[k] A ⊗[k] A
  counit : A →ₗ[k] k
  antipode : A →ₗ[k] A
  coassoc : TensorProduct.assoc k A A A ∘ₗ comul.rTensor A ∘ₗ comul = comul.lTensor A ∘ₗ comul
  left_counit : TensorProduct.lid k A ∘ₗ counit.rTensor A ∘ₗ comul = LinearMap.id
  right_counit : TensorProduct.rid k A ∘ₗ counit.lTensor A ∘ₗ comul = LinearMap.id
  comul_mul : ∀ x y : A, comul (x * y) = comul x * comul y
  comul_one_left :
    (TensorProduct.assoc k A A A) (comul 1 ⊗ₜ[k] (1 : A)) * ((1 : A) ⊗ₜ[k] comul 1) =
      comul.lTensor A (comul 1)
  comul_one_right :
    ((1 : A) ⊗ₜ[k] comul 1) * (TensorProduct.assoc k A A A) (comul 1 ⊗ₜ[k] (1 : A)) =
      comul.lTensor A (comul 1)
  counit_mul_left : ∀ x y z : A, counit (x * y * z) =
    LinearMap.mul' k k (TensorProduct.map
      (counit ∘ₗ LinearMap.mulLeft k x) (counit ∘ₗ LinearMap.mulRight k z) (comul y))
  counit_mul_right : ∀ x y z : A, counit (x * y * z) =
    LinearMap.mul' k k (TensorProduct.map
      (counit ∘ₗ LinearMap.mulRight k z) (counit ∘ₗ LinearMap.mulLeft k x) (comul y))
  mul_antipode_right : ∀ x : A, LinearMap.mul' k A (antipode.lTensor A (comul x)) =
    (TensorProduct.lid k A) ((counit ∘ₗ LinearMap.mulRight k x).rTensor A (comul 1))
  mul_antipode_left : ∀ x : A, LinearMap.mul' k A (antipode.rTensor A (comul x)) =
    (TensorProduct.rid k A) ((counit ∘ₗ LinearMap.mulLeft k x).lTensor A (comul 1))
  antipode_triple : ∀ x : A, LinearMap.mul' k A ((LinearMap.mul' k A).rTensor A
      ((TensorProduct.assoc k A A A).symm
        (TensorProduct.map antipode (TensorProduct.map LinearMap.id antipode)
          (comul.lTensor A (comul x))))) = antipode x

private structure VTable (r : ℕ) where
  X : Fin r → Fin r → ℂ
  z : Fin r → ℝ
  K : Fin r → Fin r → Fin r → ℕ
  one : Fin r
  dual : Fin r → Fin r
  z_pos : ∀ v, 0 < z v
  one_row : ∀ v, X one v = 1
  dual_row : ∀ u v, X (dual u) v = star (X u v)
  col_orth : ∀ v w, ∑ u, X u v * star (X u w) = if v = w then (z v : ℂ) else 0
  verlinde : ∀ a b c, (K a b c : ℂ) = ∑ v, X a v * X b v * star (X c v) / (z v : ℂ)

private theorem hopfTransportInv {k : Type u} {A : Type v} {B : Type w}
    [CommRing k] [Ring A] [Ring B] [instA : Algebra k A] [HopfAlgebra k B]
    (e : A ≃ₐ[k] B) (hinv : ∀ b : B, HopfAlgebra.antipode k (HopfAlgebra.antipode k b) = b) :
    ∃ H : HopfAlgebra k A, H.toAlgebra = instA ∧
      (∀ x : A, @HopfAlgebra.antipode k A _ _ H.toHopfAlgebraStruct
        (@HopfAlgebra.antipode k A _ _ H.toHopfAlgebraStruct x) = x) ∧
      (∀ z : B, TensorProduct.comm k B B (Coalgebra.comul (R := k) z) ≠
          Coalgebra.comul (R := k) z →
        @TensorProduct.comm k _ _ _ _ _ H.toModule H.toModule
          (@Coalgebra.comul k _ _ _ H.toModule H.toCoalgebraStruct (e.symm z)) ≠
          @Coalgebra.comul k _ _ _ H.toModule H.toCoalgebraStruct (e.symm z)) := by
  obtain ⟨H, hA, hS, hC⟩ := hopfTransportCore e
  exact ⟨H, hA, fun x => by rw [hS, hS, e.apply_symm_apply, hinv, e.symm_apply_apply],
    fun z hz h => hz (hC z h)⟩

private theorem hopfTransportFull {k : Type u} {A : Type v} {B : Type w}
    [CommRing k] [Ring A] [Ring B] [instA : Algebra k A] [HopfAlgebra k B]
    (e : A ≃ₐ[k] B) (hinv : ∀ b : B, HopfAlgebra.antipode k (HopfAlgebra.antipode k b) = b)
    (hnc : ∃ z : B, TensorProduct.comm k B B (Coalgebra.comul (R := k) z) ≠
      Coalgebra.comul (R := k) z) :
    ∃ H : HopfAlgebra k A, H.toAlgebra = instA ∧
      (∀ x : A, @HopfAlgebra.antipode k A _ _ H.toHopfAlgebraStruct
        (@HopfAlgebra.antipode k A _ _ H.toHopfAlgebraStruct x) = x) ∧
      ∃ x : A, @TensorProduct.comm k _ _ _ _ _ H.toModule H.toModule
        (@Coalgebra.comul k _ _ _ H.toModule H.toCoalgebraStruct x) ≠
        @Coalgebra.comul k _ _ _ H.toModule H.toCoalgebraStruct x := by
  obtain ⟨H, hA, hi, hn⟩ := hopfTransportInv e hinv; obtain ⟨z, hz⟩ := hnc
  exact ⟨H, hA, hi, e.symm z, hn z hz⟩

end Helpers

universe u v w

open scoped TensorProduct

namespace Mathoverflow424869

/-- A `k`-algebra `A` admits a Hopf algebra structure over `k` extending its given ring and
`k`-algebra structures. -/
def AdmitsHopfAlgebra (k : Type u) (A : Type v) [CommSemiring k] [Semiring A] [Algebra k A] :
    Prop :=
  ∃ H : HopfAlgebra k A, H.toAlgebra = ‹Algebra k A›

/-- Finite direct product `∏ᵢ M_{dᵢ}(k)` of matrix algebras over `k`. -/
abbrev MultiMatrix (k : Type u) {r : ℕ} (d : Fin r → ℕ) : Type u :=
  ∀ i : Fin r, Matrix (Fin (d i)) (Fin (d i)) k

/-- A finite-rank unital transitive rigid based ring (fusion ring) of rank `r` with nonnegative
integer structure constants `N_{i,j}^l`, unit index `one`, and involutive duality `dual`. -/
structure FusionRing (r : ℕ) where
  mul : Fin r → Fin r → Fin r → ℕ
  one : Fin r
  dual : Fin r → Fin r
  mul_assoc : ∀ i j l m : Fin r,
    ∑ s : Fin r, mul i j s * mul s l m = ∑ s : Fin r, mul i s m * mul j l s
  one_mul : ∀ j m : Fin r, mul one j m = if m = j then 1 else 0
  mul_one : ∀ i m : Fin r, mul i one m = if m = i then 1 else 0
  dual_invol : ∀ i : Fin r, dual (dual i) = i
  dual_left : ∀ i j : Fin r, mul (dual i) j one = if i = j then 1 else 0
  dual_right : ∀ i j : Fin r, mul i (dual j) one = if i = j then 1 else 0

/-- Wedderburn block sizes `[1, 1, 2, 3, 3, 4, 4, 8]` of Okada's fifth algebra (`dim = 120`). -/
def okadaFifthDim : Fin 8 → ℕ := ![1, 1, 2, 3, 3, 4, 4, 8]

/-- Mixed `GL(V)`-intertwiner subalgebra `End_{GL(V)}(V^{⊗ m} ⊗ V*)` of walled Brauer
`(m, 1)`-intertwiners. -/
noncomputable def MixedIntertwinerAlgebra (k : Type u) (V : Type v) [CommRing k]
    [AddCommGroup V] [Module k V] (m : ℕ) :
    Subalgebra k (Module.End k
      (PiTensorProduct k (fun _ : Fin m => V) ⊗[k] Module.Dual k V)) where
  carrier := {f | ∀ g : V ≃ₗ[k] V,
    f ∘ₗ TensorProduct.map (PiTensorProduct.map (fun _ : Fin m => g.toLinearMap))
        (Module.Dual.transpose (R := k) g.symm.toLinearMap) =
      TensorProduct.map (PiTensorProduct.map (fun _ : Fin m => g.toLinearMap))
        (Module.Dual.transpose (R := k) g.symm.toLinearMap) ∘ₗ f}
  one_mem' _ := rfl
  mul_mem' ha hb g := (LinearMap.comp_assoc _ _ _).trans
    ((congrArg (_ ∘ₗ ·) (hb g)).trans ((LinearMap.comp_assoc _ _ _).symm.trans
      ((congrArg (· ∘ₗ _) (ha g)).trans (LinearMap.comp_assoc _ _ _))))
  zero_mem' _ := (LinearMap.zero_comp _).trans (LinearMap.comp_zero _).symm
  add_mem' ha hb g := (LinearMap.add_comp _ _ _).trans
    ((congrArg₂ (· + ·) (ha g) (hb g)).trans (LinearMap.comp_add _ _ _).symm)
  algebraMap_mem' c g := LinearMap.ext fun x =>
    (map_smul (TensorProduct.map (PiTensorProduct.map (fun _ : Fin m => g.toLinearMap))
      (Module.Dual.transpose (R := k) g.symm.toLinearMap)) c x).symm

/-- Okada's fifth algebra `O_5 ≅ B_{4,1}(dim V)`, realized canonically as the `120`-dimensional
mixed `GL(V)`-intertwiner algebra `End_{GL(V)}(V^{⊗ 4} ⊗ V*)` for `dim_k V ≥ 5`. -/
noncomputable abbrev OkadaFifthAlgebra (k : Type u) (V : Type v) [CommRing k]
    [AddCommGroup V] [Module k V] :
    Subalgebra k (Module.End k
      (PiTensorProduct k (fun _ : Fin 4 => V) ⊗[k] Module.Dual k V)) :=
  MixedIntertwinerAlgebra k V 4

/-- A Bohm-Nill-Szlachanyi (1999) weak Hopf algebra structure on a `k`-algebra `A`, extending its
given ring and `k`-algebra structures. -/
structure WeakHopfAlgebra (k : Type u) (A : Type v) [CommSemiring k] [Semiring A]
    [Algebra k A] where
  comul : A →ₗ[k] A ⊗[k] A
  counit : A →ₗ[k] k
  antipode : A →ₗ[k] A
  coassoc : TensorProduct.assoc k A A A ∘ₗ comul.rTensor A ∘ₗ comul = comul.lTensor A ∘ₗ comul
  left_counit : (TensorProduct.lid k A).toLinearMap ∘ₗ counit.rTensor A ∘ₗ comul = LinearMap.id
  right_counit : (TensorProduct.rid k A).toLinearMap ∘ₗ counit.lTensor A ∘ₗ comul = LinearMap.id
  comul_mul : ∀ x y : A, comul (x * y) = comul x * comul y
  comul_one_left :
    (TensorProduct.assoc k A A A) (comul 1 ⊗ₜ[k] (1 : A)) * ((1 : A) ⊗ₜ[k] comul 1) =
      comul.lTensor A (comul 1)
  comul_one_right :
    ((1 : A) ⊗ₜ[k] comul 1) * (TensorProduct.assoc k A A A) (comul 1 ⊗ₜ[k] (1 : A)) =
      comul.lTensor A (comul 1)
  counit_mul_left : ∀ x y z : A, counit (x * y * z) =
    LinearMap.mul' k k (TensorProduct.map (counit ∘ₗ LinearMap.mulLeft k x)
      (counit ∘ₗ LinearMap.mulRight k z) (comul y))
  counit_mul_right : ∀ x y z : A, counit (x * y * z) =
    LinearMap.mul' k k (TensorProduct.map (counit ∘ₗ LinearMap.mulRight k z)
      (counit ∘ₗ LinearMap.mulLeft k x) (comul y))
  mul_antipode_right : ∀ x : A, LinearMap.mul' k A (antipode.lTensor A (comul x)) =
    TensorProduct.lid k A ((counit ∘ₗ LinearMap.mulRight k x).rTensor A (comul 1))
  mul_antipode_left : ∀ x : A, LinearMap.mul' k A (antipode.rTensor A (comul x)) =
    TensorProduct.rid k A ((counit ∘ₗ LinearMap.mulLeft k x).lTensor A (comul 1))
  antipode_triple : ∀ x : A, LinearMap.mul' k A ((LinearMap.mul' k A).rTensor A
    ((TensorProduct.assoc k A A A).symm
      (TensorProduct.map antipode (antipode.lTensor A ∘ₗ comul) (comul x)))) = antipode x

/-- A rank-`r` unital Hermitian Verlinde character table: an `r × r` complex matrix `X` with
strictly positive column codegrees `codegree v > 0`, unit row `1`, conjugate-closed dual rows,
exact Hermitian column orthogonality `Xᴴ X = diag(codegree)`, and nonnegative integer Verlinde
fusion multiplicities `mult a b c = ∑_v X_{a,v} X_{b,v} conj(X_{c,v}) / codegree v`. -/
structure VerlindeTable (r : ℕ) where
  X : Fin r → Fin r → ℂ
  codegree : Fin r → ℝ
  mult : Fin r → Fin r → Fin r → ℕ
  one : Fin r
  dual : Fin r → Fin r
  codegree_pos : ∀ v : Fin r, 0 < codegree v
  one_row : ∀ v : Fin r, X one v = 1
  dual_row : ∀ u v : Fin r, X (dual u) v = star (X u v)
  col_orth : ∀ v w : Fin r,
    ∑ u : Fin r, X u v * star (X u w) = if v = w then (codegree v : ℂ) else 0
  verlinde : ∀ a b c : Fin r,
    (mult a b c : ℂ) = ∑ v : Fin r, X a v * X b v * star (X c v) / (codegree v : ℂ)

/-- **Theorem 1 (Non-cocommutative involutive Hopf structure on Okada's fifth algebra `O_5`).**
Over any field `k` of characteristic zero and any `k`-vector space `V` with `5 ≤ dim_k V`,
`OkadaFifthAlgebra k V = End_{GL(V)}(V^{⊗ 4} ⊗ V*)` has dimension `120`, Wedderburn decomposition
`k × k × M₂(k) × M₃(k) × M₃(k) × M₄(k) × M₄(k) × M₈(k)`, and admits a non-commutative,
non-cocommutative Hopf algebra structure with involutive antipode `S ∘ S = id` (realized via the
Kac-Takeuchi matched-pair bicrossed product `k^{C₅} ⋈ k[S₄]` of `S₅ = C₅ · S₄`). -/
theorem okadaFifth_hopf_and_wedderburn (k : Type u) (V : Type v) [Field k] [CharZero k]
    [AddCommGroup V] [Module k V] [Module.Finite k V] (hV : 5 ≤ Module.finrank k V) :
    AdmitsHopfAlgebra k (OkadaFifthAlgebra k V) ∧
      Module.finrank k (OkadaFifthAlgebra k V) = 120 ∧
      Nonempty (OkadaFifthAlgebra k V ≃ₐ[k] MultiMatrix k okadaFifthDim) ∧
      (∃ a b : OkadaFifthAlgebra k V, a * b ≠ b * a) ∧
      ∃ H : HopfAlgebra k (OkadaFifthAlgebra k V),
        H.toAlgebra = (inferInstance : Algebra k (OkadaFifthAlgebra k V)) ∧
        (∀ x : OkadaFifthAlgebra k V,
          @HopfAlgebra.antipode k (OkadaFifthAlgebra k V) _ _ H.toHopfAlgebraStruct
            (@HopfAlgebra.antipode k (OkadaFifthAlgebra k V) _ _ H.toHopfAlgebraStruct x) = x) ∧
        ∃ x : OkadaFifthAlgebra k V,
          @TensorProduct.comm k _ _ _ _ _ H.toModule H.toModule
            (@Coalgebra.comul k _ _ _ H.toModule H.toCoalgebraStruct x) ≠
            @Coalgebra.comul k _ _ _ H.toModule H.toCoalgebraStruct x := by
  let eB : OkadaFifthAlgebra k V ≃ₐ[k] SymBicross k 3 := mixedAlgEquivBicross k V 3 hV
  let eM : OkadaFifthAlgebra k V ≃ₐ[k] MultiMatrix k okadaFifthDim :=
    eB.trans (symBicross5Wedderburn k)
  let _ : Ring (OkadaFifthAlgebra k V) := @Subalgebra.toRing k _ _
    (@Module.End.instRing k _ _ TensorProduct.addCommGroup _) _ (OkadaFifthAlgebra k V)
  obtain ⟨H, hA, hinv, hnc⟩ := hopfTransportFull eB
    (bcAntipode_involutive k (symMatchedPair 3))
    (symBicross_not_isCocomm k (by omega : 2 ≤ 3))
  have hdim : Module.finrank k (OkadaFifthAlgebra k V) = 120 := by
    rw [eM.toLinearEquiv.finrank_eq, mm_finrank]
    simp [Fin.sum_univ_eight, okadaFifthDim]
  have hnoncomm : ∃ a b : OkadaFifthAlgebra k V, a * b ≠ b * a := by
    have h02 : 0 < okadaFifthDim 2 := by simp [okadaFifthDim]
    have h12 : 1 < okadaFifthDim 2 := by simp [okadaFifthDim]
    let u : MultiMatrix k okadaFifthDim := mmEU (d := okadaFifthDim) 2 ⟨0, h02⟩ ⟨1, h12⟩
    let v : MultiMatrix k okadaFifthDim := mmEU (d := okadaFifthDim) 2 ⟨1, h12⟩ ⟨0, h02⟩
    refine ⟨eM.symm u, eM.symm v, fun h => ?_⟩
    have huv : u * v = v * u := by
      have h1 := congrArg eM h
      rwa [map_mul, map_mul, eM.apply_symm_apply, eM.apply_symm_apply] at h1
    have h00 := congrFun (congrFun (congrFun huv 2) ⟨0, h02⟩) ⟨0, h02⟩
    rw [mmEU_mul_same, mmEU_mul_same, if_pos rfl, if_pos rfl] at h00
    simp [mmEU] at h00
  obtain ⟨x, hx⟩ := hnc
  exact ⟨⟨H, hA⟩, hdim, ⟨eM⟩, hnoncomm, H, hA, hinv, x, by exact hx⟩

end Mathoverflow424869

theorem OMA.solution : type_of% @OMA.S_mo_424869.main := by
  intro k V _ _ _ _ _ hV
  exact (Mathoverflow424869.okadaFifth_hopf_and_wedderburn k V hV).1
