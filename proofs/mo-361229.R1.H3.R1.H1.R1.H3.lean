import OMAReductions.R_mo_361229_R1_H3_R1_H1_R1
set_option maxHeartbeats 8000000 in
section
set_option synthInstance.maxHeartbeats 200000 in
section
open OMA.R_mo_361229_R1 (isDomain_iff_reduced_one_component)
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/9c5b7d4d3e1365210e0e6f44abff2bc7586eea5c/proofs/mo-361229.R1.H3.R1.H2.lean (via LTS Wiki)

noncomputable section

namespace ProfiniteDomain.Decomposition

open OMA.S_mo_361229

variable {R : Type} [CommRing R]

abbrev Stalk (m : MaximalSpectrum R) := Localization.AtPrime m.1
variable [IsNoetherianRing R] (hres : ∀ m : MaximalSpectrum R, Finite (R ⧸ m.1))

end ProfiniteDomain.Decomposition

namespace ProfiniteDomain.Decomposition

open OMA.S_mo_361229

end ProfiniteDomain.Decomposition

namespace ProfiniteDomain.Decomposition

open OMA.S_mo_361229

end ProfiniteDomain.Decomposition

namespace ProfiniteDomain.Decomposition

end ProfiniteDomain.Decomposition

namespace ProfiniteDomain.Decomposition

open OMA.S_mo_361229

variable {R : Type} [CommRing R] [IsNoetherianRing R]
variable (hres : ∀ m : MaximalSpectrum R, Finite (R ⧸ m.1))

end ProfiniteDomain.Decomposition

namespace ProfiniteDomain.Decomposition

variable {R : Type} [CommRing R] [IsNoetherianRing R]

end ProfiniteDomain.Decomposition

namespace ProfiniteDomain.Arithmetic

theorem int_jacobson_bot : Ideal.jacobson (⊥ : Ideal ℤ) = ⊥ := by
  apply le_antisymm ?_ bot_le
  intro x hx
  change x = 0
  have hu := (Ideal.mem_jacobson_bot.mp hx) x
  rcases Int.isUnit_iff.mp hu with h | h <;> nlinarith [sq_nonneg x]

theorem int_isJacobsonRing : IsJacobsonRing ℤ := by
  apply isJacobsonRing_iff_prime_eq.mpr
  intro P hP
  by_cases h : P = ⊥
  · subst P
    exact int_jacobson_bot
  · let : P.IsMaximal := hP.isMaximal_of_ne_bot h
    exact Ideal.jacobson_eq_self_of_isMaximal

/-- A field which is a finite integer module must be a finite field. -/
theorem finite_field_of_finite_int_module (K : Type*) [Field K] [Module.Finite ℤ K] :
    Finite K := by
  have hchar : ringChar K ≠ 0 := by
    intro h
    let : CharP K 0 := h ▸ (inferInstance : CharP K (ringChar K))
    let : CharZero K := CharP.charP_to_charZero K
    exact Int.not_isField
      (isField_of_isIntegral_of_isField (FaithfulSMul.algebraMap_injective ℤ K)
        (Field.toIsField K))
  let : NeZero (ringChar K) := ⟨hchar⟩
  let : Algebra (ZMod (ringChar K)) K := ZMod.algebra K (ringChar K)
  let : Module.Finite (ZMod (ringChar K)) K :=
    Module.Finite.of_restrictScalars_finite ℤ (ZMod (ringChar K)) K
  exact Module.finite_of_finite (ZMod (ringChar K))

/-- The arithmetic Nullstellensatz in the finite-field form needed by the completion argument. -/
theorem finite_field_of_finiteType_int (K : Type*) [Field K] [Algebra.FiniteType ℤ K] :
    Finite K := by
  let : IsJacobsonRing ℤ := int_isJacobsonRing
  let : Module.Finite ℤ K := finite_of_finite_type_of_isJacobsonRing ℤ K
  exact finite_field_of_finite_int_module K

/-- Every closed residue field of a finite-type integer algebra is finite. -/
theorem finite_closed_residue (R : Type*) [CommRing R] [Algebra.FiniteType ℤ R]
    (m : MaximalSpectrum R) : Finite (R ⧸ m.1) := by
  let := Ideal.Quotient.field m.1
  refine @finite_field_of_finiteType_int (R ⧸ m.1) (Ideal.Quotient.field m.1) ?_
  exact Algebra.FiniteType.of_surjective (Ideal.Quotient.mk m.1).toIntAlgHom
    Ideal.Quotient.mk_surjective

end ProfiniteDomain.Arithmetic

/-!
# Reading local factors from an abstract product-ring isomorphism

This verifies the local-factor step of the w02 proof for MO 361229. The index
types of the two products can be infinite or empty.
-/

namespace ProfiniteDomain.LocalFactors

/-- An atom among the nonzero idempotents, ordered by multiplication. -/
def Primitive {A : Type*} [CommRing A] (e : A) : Prop :=
  e ≠ 0 ∧ IsIdempotentElem e ∧
    ∀ f : A, IsIdempotentElem f → e * f = f → f = 0 ∨ f = e

variable {ι κ : Type*}
variable (R : ι → Type*) (S : κ → Type*)
variable [∀ i, CommRing (R i)] [∀ j, CommRing (S j)]

/-- The idempotent of a single coordinate. -/
noncomputable def coordinate (i : ι) : ∀ k, R k := by
  classical exact Pi.single i 1

@[simp] theorem coordinate_same (i : ι) : coordinate R i i = 1 := by
  classical simp [coordinate]

variable [∀ i, IsLocalRing (R i)] [∀ j, IsLocalRing (S j)]

section Transport

variable {A B : Type*} [CommRing A] [CommRing B]

theorem Primitive.map (f : A ≃+* B) {e : A} (h : Primitive e) : Primitive (f e) := by
  refine ⟨fun hz => h.1 (f.injective (by simpa using hz)), ?_, ?_⟩
  · change f e * f e = f e
    rw [← map_mul, h.2.1.eq]
  · intro a ha hef
    have hpre : IsIdempotentElem (f.symm a) := by
      change f.symm a * f.symm a = f.symm a
      rw [← map_mul, ha.eq]
    have hfix : e * f.symm a = f.symm a := by
      apply f.injective
      simpa using hef
    rcases h.2.2 _ hpre hfix with hz | he
    · exact Or.inl (by simpa using congrArg f hz)
    · exact Or.inr (by simpa using congrArg f he)

end Transport

variable (φ : (∀ i, R i) ≃+* (∀ j, S j))

end ProfiniteDomain.LocalFactors

namespace ProfiniteDomain.Decomposition

/-- Homomorphisms into a finite target are determined by their values on a
finite set of algebra generators. -/
theorem finite_homs_to_finite (R K : Type*) [CommRing R] [CommRing K]
    [Algebra.FiniteType ℤ R] [Finite K] : Finite (R →+* K) := by
  classical
  obtain ⟨s, hs⟩ := (Algebra.FiniteType.out : (⊤ : Subalgebra ℤ R).FG)
  let eval (f : R →+* K) (i : s) := f i.1
  apply Finite.of_injective eval
  intro f g he
  apply RingHom.toIntAlgHom_injective
  apply AlgHom.ext_of_adjoin_eq_top hs
  intro x hx
  exact congrFun he ⟨x, hx⟩

end ProfiniteDomain.Decomposition

namespace ProfiniteDomain.Decomposition

open OMA.S_mo_361229

variable {R S : Type} [CommRing R] [CommRing S] [hNR : IsNoetherianRing R] [hNS : IsNoetherianRing S]
variable (hR : ∀ m : MaximalSpectrum R, Finite (R ⧸ m.1))
variable (hS : ∀ m : MaximalSpectrum S, Finite (S ⧸ m.1))

include hR hS hNR hNS

end ProfiniteDomain.Decomposition

namespace ProfiniteDomain.Decomposition

open OMA.S_mo_361229

end ProfiniteDomain.Decomposition

namespace ProfiniteDomain.Decomposition

open OMA.S_mo_361229

variable {R S : Type} [CommRing R] [CommRing S] [Algebra.FiniteType ℤ R] [Algebra.FiniteType ℤ S]

end ProfiniteDomain.Decomposition

namespace ProfiniteDomain.Components

end ProfiniteDomain.Components

namespace ProfiniteDomain.Components

/-- The maximal ideals of the integer principal open D(z) all have height one.
The element z² + 1 remains a nonunit in the localization. -/
theorem height_maximal_integer_away (z : ℤ) (hz : z ≠ 0) (P : Ideal (Localization.Away z))
    [P.IsMaximal] : P.height = 1 := by
  let C := Localization.Away z
  have hpow : Submonoid.powers z ≤ nonZeroDivisors ℤ := powers_le_nonZeroDivisors_of_noZeroDivisors hz
  let : IsDomain C := IsLocalization.isDomain_of_le_nonZeroDivisors C hpow
  let : IsPrincipalIdealRing C := ⟨fun I => by
    rw [← IsLocalization.map_under (Submonoid.powers z) C I]
    infer_instance⟩
  have hinj : Function.Injective (algebraMap ℤ C) := IsLocalization.injective C hpow
  apply IsPrincipalIdealRing.height_eq_one_of_isMaximal P
  intro hf
  -- The nonunit z² + 1 is coprime to every power of z.
  have hx : z * z + 1 ≠ 0 := by nlinarith [sq_nonneg z]
  have hmap : algebraMap ℤ C (z * z + 1) ≠ 0 := by
    intro h
    apply hx
    apply hinj
    simpa using h
  have hu : IsUnit (algebraMap ℤ C (z * z + 1)) :=
    isUnit_iff_exists_inv.mpr (hf.mul_inv_cancel hmap)
  obtain ⟨k, hk⟩ := (IsLocalization.Away.algebraMap_isUnit_iff (S := C) z).mp hu
  have hc : IsCoprime (z * z + 1) z := ⟨1, -z, by ring⟩
  have hunit : IsUnit (z * z + 1) := (hc.pow_right (n := k)).isUnit_of_dvd hk
  rcases Int.isUnit_iff.mp hunit with h | h
  · have hzz : z * z = 0 := by linarith
    exact (mul_eq_zero.mp hzz).elim hz hz
  · nlinarith [sq_nonneg z]

end ProfiniteDomain.Components

namespace ProfiniteDomain.Components

/-- A finite collection of elements integral after base and target localization
has a single denominator which makes every element integral in the original algebra. -/
theorem exists_common_integral_multiple {C A C' A' : Type*} [CommRing C] [CommRing A]
    [CommRing C'] [CommRing A'] [Algebra C A] [Algebra C C'] [Algebra A A']
    [Algebra C A'] [Algebra C' A'] [IsScalarTower C A A'] [IsScalarTower C C' A']
    (M : Submonoid C) [IsLocalization M C']
    [IsLocalization (Algebra.algebraMapSubmonoid A M) A']
    (t : Finset A) (h : ∀ x ∈ t, IsIntegral C' (algebraMap A A' x)) :
    ∃ c : M, ∀ x ∈ t, IsIntegral C ((c : C) • x) := by
  classical
  have single (x : A) (hx : IsIntegral C' (algebraMap A A' x)) :
      ∃ c : M, IsIntegral C ((c : C) • x) := by
    obtain ⟨u, hu⟩ := IsIntegral.exists_multiple_integral_of_isLocalization M (algebraMap A A' x) hx
    have hux : IsIntegral C (algebraMap A A' ((u : C) • x)) := by
      simpa only [Submonoid.smul_def, Algebra.smul_def, map_mul, ← IsScalarTower.algebraMap_apply] using hu
    obtain ⟨v, hv, hint⟩ := IsLocalization.exists_isIntegral_smul_of_isIntegral_map
      (Sₘ := A') M hux
    exact ⟨⟨v * u, M.mul_mem hv u.property⟩, by simpa only [mul_smul] using hint⟩
  induction t using Finset.induction_on with
  | empty => exact ⟨1, by simp⟩
  | @insert a t hat ih =>
    obtain ⟨u, hu⟩ := single a (h a (Finset.mem_insert_self _ _))
    obtain ⟨v, hv⟩ := ih fun x hx => h x (Finset.mem_insert_of_mem hx)
    refine ⟨u * v, fun x hx => ?_⟩
    rcases Finset.mem_insert.mp hx with rfl | hx
    · simpa only [Submonoid.coe_mul, mul_comm (u : C) (v : C), mul_smul] using
        IsIntegral.smul (v : C) hu
    · simpa only [Submonoid.coe_mul, mul_smul] using IsIntegral.smul (u : C) (hv x hx)

/-- Applied to the finite-type generators, one denominator suffices for all
the monic polynomial relations in a generic Noether normalization. -/
theorem exists_integral_multiple_generators {C A C' A' : Type*} [CommRing C] [CommRing A]
    [CommRing C'] [CommRing A'] [Algebra C A] [Algebra C C'] [Algebra A A']
    [Algebra C A'] [Algebra C' A'] [IsScalarTower C A A'] [IsScalarTower C C' A']
    [Algebra.FiniteType C A] [Algebra.IsIntegral C' A'] (M : Submonoid C) [IsLocalization M C']
    [IsLocalization (Algebra.algebraMapSubmonoid A M) A'] :
    ∃ (t : Finset A) (c : M), Algebra.adjoin C (t : Set A) = ⊤ ∧
      ∀ x ∈ t, IsIntegral C ((c : C) • x) := by
  obtain ⟨t, ht⟩ := (Algebra.FiniteType.out : (⊤ : Subalgebra C A).FG)
  obtain ⟨c, hc⟩ := exists_common_integral_multiple (C' := C') (A' := A') M t
    (fun x _ => Algebra.IsIntegral.isIntegral (algebraMap A A' x))
  exact ⟨t, c, ht, hc⟩

/-- After the common denominator is inverted, each original generator becomes
integral over the corresponding localized base. -/
theorem integral_image_of_unit_multiple {C A L B : Type*}
    [CommRing C] [CommRing A] [CommRing L] [CommRing B]
    [Algebra C A] [Algebra C L] [Algebra C B] [Algebra A B] [Algebra L B]
    [IsScalarTower C A B] [IsScalarTower C L B]
    {c : C} {x : A} (hc : IsUnit (algebraMap C L c)) (hx : IsIntegral C (c • x)) :
    IsIntegral L (algebraMap A B x) := by
  obtain ⟨t, ht⟩ := isUnit_iff_exists_inv'.mp hc
  have hu : algebraMap L B t * algebraMap C B c = 1 := by
    simpa only [map_mul, map_one, ← IsScalarTower.algebraMap_apply] using congrArg (algebraMap L B) ht
  apply IsIntegral.of_mul_unit (x := algebraMap A B x) (y := algebraMap C B c) (r := t) hu
  have h := (hx.map (IsScalarTower.toAlgHom C A B)).tower_top (A := L)
  simpa only [IsScalarTower.toAlgHom_apply, Algebra.smul_def, map_mul,
    ← IsScalarTower.algebraMap_apply, mul_comm (algebraMap C B c) _] using h

end ProfiniteDomain.Components

namespace ProfiniteDomain.Components

/-- The localized target is integral once a common denominator for integral
multiples of a finite algebra generating set is inverted. -/
theorem integral_on_one_open_of_generator_multiples {C A L B : Type*}
    [CommRing C] [CommRing A] [CommRing L] [CommRing B]
    [Algebra C A] [Algebra C L] [Algebra C B] [Algebra A B] [Algebra L B]
    [IsScalarTower C A B] [IsScalarTower C L B]
    (c : C) [IsLocalization.Away (algebraMap C A c) B]
    (unit : IsUnit (algebraMap C L c)) (t : Finset A) (ht : Algebra.adjoin C (t : Set A) = ⊤)
    (hm : ∀ x ∈ t, IsIntegral C (c • x)) : Algebra.IsIntegral L B := by
  let f := IsScalarTower.toAlgHom C A B
  let I := (integralClosure L B).restrictScalars C
  have hle : Algebra.adjoin C (t : Set A) ≤ I.comap f := by
    apply Algebra.adjoin_le
    intro x hx
    exact integral_image_of_unit_multiple (A := A) (B := B) unit (hm x hx)
  rw [ht] at hle
  have halg (x : A) : IsIntegral L (algebraMap A B x) := hle (show x ∈ (⊤ : Subalgebra C A) from trivial)
  constructor
  intro b
  obtain ⟨⟨x, ⟨s, hs⟩⟩, hb⟩ := IsLocalization.surj (Submonoid.powers (algebraMap C A c)) b
  obtain ⟨k, hk⟩ := (Submonoid.mem_powers_iff s (algebraMap C A c)).mp hs
  obtain ⟨v, hv⟩ := isUnit_iff_exists_inv'.mp (unit.pow k)
  apply IsIntegral.of_mul_unit (y := algebraMap A B s) (r := v)
  · rw [← hk, map_pow, ← IsScalarTower.algebraMap_apply C A B]
    simpa only [map_mul, map_pow, map_one, ← IsScalarTower.algebraMap_apply C L B] using
      congrArg (algebraMap L B) hv
  · exact hb.symm ▸ halg x

/-- An integral localization of a finite-type map spreads to one principal
open. The statement records the denominator before choosing its two localizations. -/
theorem exists_one_integral_open {C A C' A' : Type*} [CommRing C] [CommRing A]
    [CommRing C'] [CommRing A'] [Algebra C A] [Algebra C C'] [Algebra A A']
    [Algebra C A'] [Algebra C' A'] [IsScalarTower C A A'] [IsScalarTower C C' A']
    [Algebra.FiniteType C A] [Algebra.IsIntegral C' A'] (M : Submonoid C) [IsLocalization M C']
    [IsLocalization (Algebra.algebraMapSubmonoid A M) A'] :
    ∃ c : M, ∀ (L B : Type) [CommRing L] [CommRing B] [Algebra C L] [Algebra C B]
      [Algebra A B] [Algebra L B] [IsScalarTower C A B] [IsScalarTower C L B]
      [IsLocalization.Away (algebraMap C A (c : C)) B],
      IsUnit (algebraMap C L (c : C)) → Algebra.IsIntegral L B := by
  obtain ⟨t, c, ht, hm⟩ := exists_integral_multiple_generators (A := A) (C' := C') (A' := A') M
  refine ⟨c, ?_⟩
  intro L B _ _ _ _ _ _ _ _ _ hc
  exact integral_on_one_open_of_generator_multiples (c : C) hc t ht hm

end ProfiniteDomain.Components

namespace ProfiniteDomain.Components

/-- Rescaling all affine coordinates by a unit is an automorphism. -/
noncomputable def dilateCoordinates (K : Type*) [CommRing K] (ι : Type*) (u : Kˣ) :
    MvPolynomial ι K ≃ₐ[K] MvPolynomial ι K :=
  AlgEquiv.ofAlgHom
    (MvPolynomial.aeval fun i : ι => MvPolynomial.C (u : K) * MvPolynomial.X i)
    (MvPolynomial.aeval fun i : ι => MvPolynomial.C (↑u⁻¹ : K) * MvPolynomial.X i)
    (by
      apply MvPolynomial.algHom_ext
      intro i
      simp only [AlgHom.comp_apply, AlgHom.id_apply, map_mul, MvPolynomial.aeval_X,
        MvPolynomial.aeval_C, MvPolynomial.algebraMap_eq]
      rw [← mul_assoc, ← MvPolynomial.C_mul]
      simp)
    (by
      apply MvPolynomial.algHom_ext
      intro i
      simp only [AlgHom.comp_apply, AlgHom.id_apply, map_mul, MvPolynomial.aeval_X,
        MvPolynomial.aeval_C, MvPolynomial.algebraMap_eq]
      rw [← mul_assoc, ← MvPolynomial.C_mul]
      simp)

/-- Normalization of the rational generic fiber can be chosen so that all of
its independent coordinates are images of elements of the original algebra. -/
theorem exists_lifted_generic_normalization (A B : Type*) [CommRing A] [CommRing B]
    [Algebra A B] [Algebra ℚ B] [Algebra.FiniteType ℚ B] [Nontrivial B]
    [IsLocalization (Algebra.algebraMapSubmonoid A (nonZeroDivisors ℤ)) B] :
    ∃ (n : ℕ) (g : MvPolynomial (Fin n) ℚ →ₐ[ℚ] B), Function.Injective g ∧ g.IsIntegral ∧
      ∀ i : Fin n, ∃ x : A, algebraMap A B x = g (MvPolynomial.X i) := by
  obtain ⟨n, h, hinj, hint⟩ := exists_integral_inj_algHom_of_fg ℚ B
  let M := Algebra.algebraMapSubmonoid A (nonZeroDivisors ℤ)
  obtain ⟨b, hb⟩ := IsLocalization.exist_integer_multiples_of_finite M
    (fun i : Fin n => h (MvPolynomial.X i))
  obtain ⟨z, hz, heq⟩ := b.property
  have hz0 : z ≠ 0 := mem_nonZeroDivisors_iff_ne_zero.mp hz
  let u : ℚˣ := Units.mk0 (z : ℚ) (Int.cast_ne_zero.mpr hz0)
  let d := dilateCoordinates ℚ (Fin n) u
  let g := h.comp d.toAlgHom
  refine ⟨n, g, hinj.comp d.injective, ?_, ?_⟩
  · exact RingHom.IsIntegral.trans d.toRingEquiv.toRingHom h.toRingHom
      (RingHom.isIntegral_of_surjective _ d.surjective) hint
  · intro i
    obtain ⟨x, hx⟩ := hb i
    have hval : (b : A) = (z : A) := by simpa using heq.symm
    refine ⟨x, hx.trans ?_⟩
    change (b : A) • h (MvPolynomial.X i) = g (MvPolynomial.X i)
    rw [hval]
    simp [g, d, dilateCoordinates, u, Algebra.smul_def, MvPolynomial.C_eq_algebraMap,
      -MvPolynomial.algebraMap_eq]

end ProfiniteDomain.Components

namespace ProfiniteDomain.Components

/-- Rational normalization with lifted coordinates descends to one integer open. -/
theorem exists_integer_open_normalization_of_generic (A B : Type)
    [CommRing A] [CommRing B] [Algebra.FiniteType ℤ A]
    [Algebra A B] [Algebra ℚ B] [Algebra.FiniteType ℚ B] [Nontrivial B]
    [IsLocalization (Algebra.algebraMapSubmonoid A (nonZeroDivisors ℤ)) B] :
    ∃ z : ℤ, z ≠ 0 ∧ ∃ n : ℕ,
      ∃ f : MvPolynomial (Fin n) (Localization.Away z) →+* Localization.Away (z : A),
        Function.Injective f ∧ RingHom.IsIntegral
          (R := MvPolynomial (Fin n) (Localization.Away z))
          (A := Localization.Away (z : A)) f := by
  classical
  obtain ⟨n, g, hg, hgi, hx⟩ := exists_lifted_generic_normalization A B
  choose x hx using hx
  let C := MvPolynomial (Fin n) ℤ
  let C' := MvPolynomial (Fin n) ℚ
  let h : C →ₐ[ℤ] A := MvPolynomial.aeval x
  let : Algebra C C' := MvPolynomial.algebraMvPolynomial
  have hcomm : (algebraMap A B).comp h.toRingHom =
      g.toRingHom.comp (algebraMap C C') := by
    apply MvPolynomial.ringHom_ext'
    · exact Subsingleton.elim _ _
    · intro i
      change (algebraMap A B) ((MvPolynomial.aeval (R := ℤ) x) (MvPolynomial.X i)) =
        g ((MvPolynomial.map (algebraMap ℤ ℚ)) (MvPolynomial.X i))
      rw [MvPolynomial.aeval_X, MvPolynomial.map_X]
      exact hx i
  have hh : Function.Injective h := by
    intro p q hpq
    apply MvPolynomial.map_injective (algebraMap ℤ ℚ) Int.cast_injective
    apply hg
    change g (algebraMap C C' p) = g (algebraMap C C' q)
    exact (DFunLike.congr_fun hcomm p).symm.trans
      ((congrArg (algebraMap A B) hpq).trans (DFunLike.congr_fun hcomm q))
  let : Algebra C A := h.toRingHom.toAlgebra
  let : Algebra C B := ((algebraMap A B).comp h.toRingHom).toAlgebra
  let : Algebra C' B := g.toRingHom.toAlgebra
  let : IsScalarTower C A B := IsScalarTower.of_algebraMap_eq' rfl
  let : IsScalarTower C C' B := IsScalarTower.of_algebraMap_eq' hcomm
  let : Algebra.FiniteType C A := Algebra.FiniteType.of_restrictScalars_finiteType ℤ C A
  let : Algebra.IsIntegral C' B := ⟨hgi⟩
  let M := Algebra.algebraMapSubmonoid C (nonZeroDivisors ℤ)
  let : IsLocalization M C' := by
    change IsLocalization ((nonZeroDivisors ℤ).map MvPolynomial.C) C'
    infer_instance
  have hM : Algebra.algebraMapSubmonoid A M =
      Algebra.algebraMapSubmonoid A (nonZeroDivisors ℤ) := by
    ext a
    simp only [M, Algebra.algebraMapSubmonoid, Submonoid.mem_map]
    constructor
    · rintro ⟨_, ⟨z, hz, rfl⟩, hza⟩
      exact ⟨z, hz, by simpa only [← IsScalarTower.algebraMap_apply] using hza⟩
    · rintro ⟨z, hz, rfl⟩
      exact ⟨algebraMap ℤ C z, ⟨z, hz, rfl⟩, (IsScalarTower.algebraMap_apply ℤ C A z).symm⟩
  let : IsLocalization (Algebra.algebraMapSubmonoid A M) B := hM.symm ▸ inferInstance
  obtain ⟨c, hc⟩ := exists_one_integral_open (A := A) (C' := C') (A' := B) M
  obtain ⟨z, hz, hzc⟩ := c.property
  have hz0 : z ≠ 0 := mem_nonZeroDivisors_iff_ne_zero.mp hz
  let L := MvPolynomial (Fin n) (Localization.Away z)
  let T := Localization.Away (z : A)
  let : Algebra C L := MvPolynomial.algebraMvPolynomial
  have hcA : algebraMap C A (c : C) = (z : A) := by
    rw [← hzc]
    exact (IsScalarTower.algebraMap_apply ℤ C A z).symm
  let : IsLocalization.Away (c : C) L := by
    rw [← hzc]
    change IsLocalization (Submonoid.powers (MvPolynomial.C z)) L
    rw [← Submonoid.map_powers]
    infer_instance
  let : IsLocalization.Away (algebraMap C A (c : C)) T := hcA.symm ▸ inferInstance
  let : Algebra L T := localizationAlgebra (Submonoid.powers (c : C)) A
  let : IsScalarTower C L T :=
    isScalarTower_localizationAlgebra (Submonoid.powers (c : C)) A
  have hu : IsUnit (algebraMap C L (c : C)) :=
    IsLocalization.Away.algebraMap_isUnit (S := L) (c : C)
  let : Algebra.IsIntegral L T := hc L T hu
  refine ⟨z, hz0, n, algebraMap L T, ?_, ?_⟩
  · exact localizationAlgebra_injective (M := Submonoid.powers (c : C)) (S := A) L T hh
  · exact fun t => Algebra.IsIntegral.isIntegral t

open scoped TensorProduct

/-- A characteristic-zero affine integral integer algebra has an injective
integral polynomial normalization after inverting a nonzero integer. -/
theorem exists_integer_open_normalization (A : Type) [CommRing A] [IsDomain A]
    [CharZero A] [Algebra.FiniteType ℤ A] :
    ∃ z : ℤ, z ≠ 0 ∧ ∃ n : ℕ,
      ∃ f : MvPolynomial (Fin n) (Localization.Away z) →+* Localization.Away (z : A),
        Function.Injective f ∧ RingHom.IsIntegral
          (R := MvPolynomial (Fin n) (Localization.Away z))
          (A := Localization.Away (z : A)) f := by
  letI : Algebra A (ℚ ⊗[ℤ] A) := Algebra.TensorProduct.rightAlgebra
  let B := ℚ ⊗[ℤ] A
  have hM : Algebra.algebraMapSubmonoid A (nonZeroDivisors ℤ) ≤ nonZeroDivisors A := by
    rintro r ⟨z, hz, rfl⟩
    exact mem_nonZeroDivisors_of_ne_zero
      (Int.cast_ne_zero.mpr (mem_nonZeroDivisors_iff_ne_zero.mp hz))
  let : IsDomain B := IsLocalization.isDomain_of_le_nonZeroDivisors B hM
  exact exists_integer_open_normalization_of_generic A B

end ProfiniteDomain.Components

namespace ProfiniteDomain.Components

variable {A : Type*} [CommRing A]

end ProfiniteDomain.Components

namespace ProfiniteDomain.Components

variable {A : Type*} [CommRing A]

end ProfiniteDomain.Components

namespace ProfiniteDomain.Components

open IsLocalRing

/-- A system of at most `n` parameters, expressed solely in the local ring. -/
def ParameterCover (A : Type*) [CommRing A] [IsLocalRing A] (n : ℕ) : Prop :=
  ∃ s : Finset A, s.card ≤ n ∧ Ideal.span (s : Set A) ≤ maximalIdeal A ∧
    ∃ k : ℕ, maximalIdeal A ^ k ≤ Ideal.span (s : Set A)

/-- Extending the maximal ideal carries every parameter cover forward. -/
theorem ParameterCover.map {A B : Type*} [CommRing A] [CommRing B] [IsLocalRing A] [IsLocalRing B]
    (f : A →+* B) (hm : (maximalIdeal A).map f = maximalIdeal B) {n : ℕ}
    (h : ParameterCover A n) : ParameterCover B n := by
  classical
  obtain ⟨s, hs, hsm, k, hk⟩ := h
  refine ⟨s.image f, Finset.card_image_le.trans hs, ?_, k, ?_⟩
  · simpa only [← hm, Finset.coe_image, ← Ideal.map_span] using Ideal.map_mono (f := f) hsm
  · simpa only [← hm, Finset.coe_image, ← Ideal.map_span, ← Ideal.map_pow] using
      Ideal.map_mono (f := f) hk

end ProfiniteDomain.Components

namespace ProfiniteDomain.Components

open IsLocalRing

end ProfiniteDomain.Components

namespace ProfiniteDomain.Decomposition

open OMA.S_mo_361229

variable {R S : Type} [CommRing R] [CommRing S] [Algebra.FiniteType ℤ R] [Algebra.FiniteType ℤ S]

end ProfiniteDomain.Decomposition

namespace ProfiniteDomain.Decomposition

open OMA.S_mo_361229

variable (A : Type) [CommRing A] [Algebra.FiniteType ℤ A] (x : A)

private theorem localized_maximal_under (M : MaximalSpectrum (Localization.Away x)) :
    (M.1.under A).IsMaximal := by
  let C := Localization.Away x
  let alg : Algebra ℤ C := inferInstance
  have fg : @Algebra.FiniteType ℤ C _ _ alg := Algebra.FiniteType.trans (S := A) inferInstance inferInstance
  have forAlg (a : Algebra ℤ C) : @Algebra.FiniteType ℤ C _ _ a := by
    exact (Subsingleton.elim alg a) ▸ fg
  let : Finite (C ⧸ M.1) := @Arithmetic.finite_closed_residue C _ (forAlg _) M
  let : Finite (A ⧸ M.1.under A) :=
    Finite.of_injective (Ideal.quotientMap M.1 (algebraMap A C) le_rfl) Ideal.quotientMap_injective
  exact Ideal.Quotient.maximal_of_isField _ (Finite.isField_of_domain _)

/-- Closed points of the localized finite-type integer algebra are exactly the
closed points of the starting algebra belonging to D(x). -/
noncomputable def closedPointsLocalizedEquiv :
    MaximalSpectrum (Localization.Away x) ≃ {r : MaximalSpectrum A // x ∉ r.1} where
  toFun M := ⟨⟨M.1.under A, localized_maximal_under A x M⟩,
    (Ideal.disjoint_powers_iff_notMem_of_isPrime x).mp
      ((IsLocalization.disjoint_under_iff (Submonoid.powers x) (Localization.Away x) M.1).mpr M.isMaximal.ne_top)⟩
  invFun r := by
    let C := Localization.Away x
    let J := r.1.asIdeal.map (algebraMap A C)
    have hcon : J.under A = r.1.asIdeal := IsLocalization.under_map_of_isPrime_disjoint
      (Submonoid.powers x) C r.1.isMaximal.isPrime ((Ideal.disjoint_powers_iff_notMem_of_isPrime x).mpr r.2)
    let : (J.under A).IsMaximal := hcon.symm ▸ r.1.isMaximal
    exact ⟨J, Ideal.IsMaximal.of_isLocalization_of_disjoint (Submonoid.powers x)⟩
  left_inv M := by
    apply MaximalSpectrum.ext
    exact IsLocalization.map_under (Submonoid.powers x) (Localization.Away x) M.1
  right_inv r := by
    apply Subtype.ext
    apply MaximalSpectrum.ext
    exact IsLocalization.under_map_of_isPrime_disjoint (Submonoid.powers x) (Localization.Away x)
      r.1.isMaximal.isPrime ((Ideal.disjoint_powers_iff_notMem_of_isPrime x).mpr r.2)

/-- The identification of closed points above preserves the full residue field. -/
noncomputable def localizedResidueEquiv (M : MaximalSpectrum (Localization.Away x)) :
    (A ⧸ ((closedPointsLocalizedEquiv A x M).1.asIdeal)) ≃+* ((Localization.Away x) ⧸ M.asIdeal) :=
  RingEquiv.ofBijective (Ideal.quotientMap M.1 (algebraMap A (Localization.Away x)) le_rfl)
    ⟨Ideal.quotientMap_injective, IsLocalization.surjective_quotientMap_of_maximal_of_localization
      (Submonoid.powers x) (Localization.Away x) (localized_maximal_under A x M)⟩

/-- Localizing at x also leaves the dimension of each retained closed stalk unchanged. -/
theorem localizedClosedDimension (M : MaximalSpectrum (Localization.Away x)) :
    ringKrullDim (Stalk M) = ringKrullDim (Stalk (closedPointsLocalizedEquiv A x M).1) := by
  rw [IsLocalization.AtPrime.ringKrullDim_eq_height M.1,
      IsLocalization.AtPrime.ringKrullDim_eq_height ((closedPointsLocalizedEquiv A x M).1.asIdeal)]
  exact congrArg (fun h : ℕ∞ => (h : WithBot ℕ∞))
    (IsLocalization.height_under (Submonoid.powers x) M.1).symm

variable {R S : Type} [CommRing R] [CommRing S] [Algebra.FiniteType ℤ R] [Algebra.FiniteType ℤ S]

end ProfiniteDomain.Decomposition

namespace ProfiniteDomain.Decomposition

open OMA.S_mo_361229

variable {R S : Type} [CommRing R] [CommRing S] [Algebra.FiniteType ℤ R] [Algebra.FiniteType ℤ S]

end ProfiniteDomain.Decomposition

namespace ProfiniteDomain.PointBounds

open Module

/-- Distinct algebra maps to a field remain linearly independent on a finite family
that spans the source as a module. -/
theorem independent_restrictions {B A K : Type*} [CommRing B] [CommRing A] [Field K]
    [Algebra B A] [Algebra B K] {m : ℕ} (t : Fin m → A)
    (ht : Submodule.span B (Set.range t) = ⊤) :
    LinearIndependent K (fun f : A →ₐ[B] K => fun i => f (t i)) := by
  classical
  let u : (A →ₐ[B] K) → (A →* K) := fun f => f.toRingHom.toMonoidHom
  have hu : Function.Injective u := fun f g e => AlgHom.ext fun a => DFunLike.congr_fun e a
  have chars : LinearIndependent K (fun f : A →ₐ[B] K => fun a => f a) :=
    (linearIndependent_monoidHom A K).comp u hu
  apply linearIndependent_iff'.mpr
  intro s c h i hi
  apply (linearIndependent_iff'.mp chars) s c _ i hi
  let L : A →ₗ[B] K := ∑ f ∈ s, c f • f.toLinearMap
  have hspan : Submodule.span B (Set.range t) ≤ LinearMap.ker L := by
    apply Submodule.span_le.mpr
    rintro _ ⟨j, rfl⟩
    change L (t j) = 0
    simpa [L, LinearMap.sum_apply, Finset.sum_apply] using congrFun h j
  funext a
  have ha : L a = 0 := hspan (by rw [ht]; trivial : a ∈ Submodule.span B (Set.range t))
  simpa [L, LinearMap.sum_apply, Finset.sum_apply] using ha

/-- A finite algebra map with m module generators has at most m points over
each field-valued base point. This bound is uniform under all field extensions. -/
theorem pointFiber_card_le {B A K : Type*} [CommRing B] [CommRing A] [Field K]
    [Algebra B A] [Algebra B K] {m : ℕ} (t : Fin m → A)
    (ht : Submodule.span B (Set.range t) = ⊤) : Nat.card (A →ₐ[B] K) ≤ m := by
  classical
  have h := independent_restrictions (K := K) t ht
  let : Finite (A →ₐ[B] K) := h.finite
  let := Fintype.ofFinite (A →ₐ[B] K)
  simpa [Nat.card_eq_fintype_card] using h.fintype_card_le_finrank

end ProfiniteDomain.PointBounds

namespace ProfiniteDomain.PointBounds

/-- An injective integral algebra map preserves absolute Krull dimension by
incomparability, going up, and lying over. No domain hypothesis is needed. -/
theorem ringKrullDim_eq_of_injective_integral (B A : Type*) [CommRing B] [CommRing A]
    [Algebra B A] [Algebra.IsIntegral B A] (inj : Function.Injective (algebraMap B A)) :
    ringKrullDim A = ringKrullDim B := by
  let f := PrimeSpectrum.comap (algebraMap B A)
  have hstrict : StrictMono f := fun _ _ h => Ideal.IsIntegral.comap_lt_comap h
  have onto : Function.Surjective f := by
    intro b
    have hk : RingHom.ker (algebraMap B A) = ⊥ := (RingHom.injective_iff_ker_eq_bot _).mp inj
    obtain ⟨Q, _, hQ, hcomap⟩ :=
      Ideal.exists_ideal_over_prime_of_isIntegral b.asIdeal (⊥ : Ideal A)
        (by rw [← RingHom.ker_eq_comap_bot, hk]; exact bot_le)
    exact ⟨⟨Q, hQ⟩, PrimeSpectrum.ext_iff.mpr hcomap⟩
  have lift : ∀ a : PrimeSpectrum A, ∀ b : PrimeSpectrum B,
      f a < b → ∃ a' : PrimeSpectrum A, a < a' ∧ f a' = b := by
    intro a b hab
    obtain ⟨Q, haQ, hQ, hcomap⟩ :=
      Ideal.exists_ideal_over_prime_of_isIntegral_of_isPrime b.asIdeal a.asIdeal hab.le
    let q : PrimeSpectrum A := ⟨Q, hQ⟩
    have hq : f q = b := PrimeSpectrum.ext_iff.mpr hcomap
    refine ⟨q, lt_of_le_of_ne haQ ?_, hq⟩
    exact fun heq => hab.ne ((congrArg f heq).trans hq)
  change Order.krullDim (PrimeSpectrum A) = Order.krullDim (PrimeSpectrum B)
  apply le_antisymm (Order.krullDim_le_of_strictMono f hstrict)
  rw [Order.krullDim_eq_iSup_coheight (α := PrimeSpectrum B)]
  apply iSup_le
  intro b
  obtain ⟨a, rfl⟩ := onto b
  rw [← Order.coheight_eq_of_strictMono f hstrict lift a]
  exact Order.coheight_le_krullDim a

end ProfiniteDomain.PointBounds

namespace ProfiniteDomain.Components

/-- The integral polynomial normalization on one integer open is a finite
module extension, since the target remains of finite type over the integers. -/
theorem exists_integer_open_finite_normalization (A : Type) [CommRing A] [IsDomain A]
    [CharZero A] [Algebra.FiniteType ℤ A] :
    ∃ z : ℤ, z ≠ 0 ∧ ∃ n : ℕ,
      ∃ f : MvPolynomial (Fin n) (Localization.Away z) →+* Localization.Away (z : A),
        Function.Injective f ∧ RingHom.Finite
          (A := MvPolynomial (Fin n) (Localization.Away z))
          (B := Localization.Away (z : A)) f := by
  obtain ⟨z, hz, n, f, hf, hfi⟩ := exists_integer_open_normalization A
  let D := MvPolynomial (Fin n) (Localization.Away z)
  let T := Localization.Away (z : A)
  have hcomp : RingHom.FiniteType (A := ℤ) (B := T)
      (f.comp (algebraMap ℤ D)) := by
    rw [show f.comp (algebraMap ℤ D) = algebraMap ℤ T from Subsingleton.elim _ _]
    exact RingHom.finiteType_algebraMap.mpr inferInstance
  have hft : RingHom.FiniteType (A := D) (B := T) f :=
    RingHom.FiniteType.of_comp_finiteType (A := ℤ) (B := D) (C := T)
      (f := algebraMap ℤ D) (g := f) hcomp
  exact ⟨z, hz, n, f, hf, hfi.to_finite hft⟩

end ProfiniteDomain.Components

namespace ProfiniteDomain.Decomposition

open OMA.S_mo_361229

end ProfiniteDomain.Decomposition

namespace ProfiniteDomain.PointBounds

/-- Finite polynomial maps give uniform point bounds over every finite target
field; the coefficient ring need only be a commutative ring. -/
theorem finite_polynomial_map_bound_base {k A : Type*} [CommRing k] [CommRing A]
    [Algebra k A] (d : ℕ) (g : MvPolynomial (Fin d) k →ₐ[k] A) (hg : g.Finite) :
    ∃ m : ℕ, ∀ (K : Type) [Field K] [Algebra k K] [Finite K],
      Finite (A →ₐ[k] K) ∧ Nat.card (A →ₐ[k] K) ≤ m * Nat.card K ^ d := by
  classical
  let B := MvPolynomial (Fin d) k
  let : Algebra B A := g.toRingHom.toAlgebra
  let : Module.Finite B A := hg
  obtain ⟨m, t, ht⟩ := Module.Finite.exists_fin (R := B) (M := A)
  refine ⟨m, ?_⟩
  intro K _ _ _
  let := Fintype.ofFinite K
  let r : (A →ₐ[k] K) → (Fin d → K) := fun f i => f (g (MvPolynomial.X i))
  let fiber (v : Fin d → K) := {f : A →ₐ[k] K // r f = v}
  have hfiber (v : Fin d → K) : Finite (fiber v) ∧ Nat.card (fiber v) ≤ m := by
    let p : B →ₐ[k] K := MvPolynomial.aeval v
    let : Algebra B K := p.toRingHom.toAlgebra
    let lift : fiber v → (A →ₐ[B] K) := fun x =>
      { x.1.toRingHom with
        commutes' := fun b => by
          have he : x.1.comp g = p := MvPolynomial.algHom_ext fun i => by
            simpa [p, r] using congrFun x.2 i
          exact DFunLike.congr_fun he b }
    have hinj : Function.Injective lift := by
      intro x y h
      exact Subtype.ext (AlgHom.ext fun a => DFunLike.congr_fun h a)
    let : Finite (A →ₐ[B] K) := (independent_restrictions (K := K) t ht).finite
    exact ⟨Finite.of_injective lift hinj,
      (Nat.card_le_card_of_injective lift hinj).trans (pointFiber_card_le (K := K) t ht)⟩
  let (v : Fin d → K) : Finite (fiber v) := (hfiber v).1
  refine ⟨Finite.of_equiv ((v : Fin d → K) × fiber v) (Equiv.sigmaFiberEquiv r), ?_⟩
  calc
    Nat.card (A →ₐ[k] K) = Nat.card ((v : Fin d → K) × fiber v) :=
      Nat.card_congr (Equiv.sigmaFiberEquiv r).symm
    _ = ∑ v : Fin d → K, Nat.card (fiber v) := Nat.card_sigma
    _ ≤ ∑ _v : Fin d → K, m := Finset.sum_le_sum fun v _ => (hfiber v).2
    _ = m * Nat.card K ^ d := by simp [Nat.card_eq_fintype_card, Nat.mul_comm]

/-- Ring maps out of a principal localization of the integers are unique. -/
theorem integerOpen_ringHom_unique (z : ℤ) (K : Type*) [CommRing K]
    (f g : Localization.Away z →+* K) : f = g := by
  apply IsLocalization.ringHom_ext (Submonoid.powers z)
  exact Subsingleton.elim _ _

/-- A finite polynomial cover on an integer open bounds the points of the
original ring in every finite field in which the chosen integer is nonzero. -/
theorem integer_open_polynomial_map_bound {A : Type} [CommRing A] (z : ℤ) (d : ℕ)
    (f : MvPolynomial (Fin d) (Localization.Away z) →+* Localization.Away (z : A))
    (hf : RingHom.Finite
      (A := MvPolynomial (Fin d) (Localization.Away z))
      (B := Localization.Away (z : A)) f) :
    ∃ m : ℕ, ∀ (K : Type) [Field K] [Finite K], (z : K) ≠ 0 →
      Finite (A →+* K) ∧ Nat.card (A →+* K) ≤ m * Nat.card K ^ d := by
  classical
  let C := Localization.Away z
  let T := Localization.Away (z : A)
  let D := MvPolynomial (Fin d) C
  let : Algebra C T := localizationAlgebra (Submonoid.powers z) A
  let g : D →ₐ[C] T :=
    { f with
      commutes' := fun c => DFunLike.congr_fun
        (integerOpen_ringHom_unique z T (f.comp (algebraMap C D)) (algebraMap C T)) c }
  obtain ⟨m, hm⟩ := finite_polynomial_map_bound_base d g hf
  refine ⟨m, ?_⟩
  intro K _ _ hz
  have hu : IsUnit ((Int.castRingHom K) z) := isUnit_iff_ne_zero.mpr hz
  let q : C →+* K := IsLocalization.Away.lift (S := C) (g := Int.castRingHom K) z hu
  let : Algebra C K := q.toAlgebra
  have hu' (h : A →+* K) : IsUnit (h (z : A)) := by
    rw [map_intCast]
    exact isUnit_iff_ne_zero.mpr hz
  let j (h : A →+* K) : T →+* K :=
    IsLocalization.Away.lift (S := T) (g := h) (z : A) (hu' h)
  let lift : (A →+* K) → (T →ₐ[C] K) := fun h =>
    { j h with
      commutes' := fun c => DFunLike.congr_fun
        (integerOpen_ringHom_unique z K ((j h).comp (algebraMap C T)) (algebraMap C K)) c }
  have hi : Function.Injective lift := by
    intro a b hab
    apply RingHom.ext
    intro x
    have he := DFunLike.congr_fun hab (algebraMap A T x)
    simpa [lift, j, IsLocalization.Away.lift_eq] using he
  have hpoints := hm K
  let : Finite (T →ₐ[C] K) := hpoints.1
  exact ⟨Finite.of_injective lift hi,
    (Nat.card_le_card_of_injective lift hi).trans hpoints.2⟩

/-- The principal open of the integers has Krull dimension one. -/
theorem integerOpen_ringKrullDim (z : ℤ) (hz : z ≠ 0) :
    ringKrullDim (Localization.Away z) = 1 := by
  let C := Localization.Away z
  let : IsDomain C := IsLocalization.isDomain_of_le_nonZeroDivisors C
    (powers_le_nonZeroDivisors_of_noZeroDivisors hz)
  apply le_antisymm
  · apply (ringKrullDim_le_iff_isMaximal_height_le _).mpr
    intro P hP
    let : P.IsMaximal := hP
    simpa only [Components.height_maximal_integer_away z hz P, WithBot.coe_one] using
      (le_refl (1 : WithBot ℕ∞))
  · obtain ⟨P, hP, _⟩ := Ideal.exists_le_maximal (⊥ : Ideal C) bot_ne_top
    let : P.IsMaximal := hP
    simpa only [Components.height_maximal_integer_away z hz P, WithBot.coe_one] using
      (Ideal.height_le_ringKrullDim_of_ne_top hP.ne_top)

/-- The normalization exponent is exactly one less than the absolute
Krull dimension of an arithmetic integer open. -/
theorem integer_open_polynomial_dimension (z : ℤ) (hz : z ≠ 0) (d : ℕ)
    (T : Type) [CommRing T]
    [Algebra (MvPolynomial (Fin d) (Localization.Away z)) T]
    [Algebra.IsIntegral (MvPolynomial (Fin d) (Localization.Away z)) T]
    (hinj : Function.Injective
      (algebraMap (MvPolynomial (Fin d) (Localization.Away z)) T)) :
    ringKrullDim T = (d + 1 : ℕ) := by
  let C := Localization.Away z
  let : IsNoetherianRing C := Algebra.FiniteType.isNoetherianRing ℤ C
  have hC : ringKrullDim C = 1 := integerOpen_ringKrullDim z hz
  refine (ringKrullDim_eq_of_injective_integral
    (MvPolynomial (Fin d) C) T hinj).trans ?_
  simp only [MvPolynomial.ringKrullDim_of_isNoetherianRing,
    hC, Nat.card_fin, Nat.cast_add, Nat.cast_one, add_comm]

/-- The actual integer open has a uniform point bound over all finite fields.
At the excluded characteristics the point set is empty. -/
theorem integer_open_all_field_point_bound {A : Type} [CommRing A] (z : ℤ) (d : ℕ)
    (f : MvPolynomial (Fin d) (Localization.Away z) →+* Localization.Away (z : A))
    (hf : RingHom.Finite
      (A := MvPolynomial (Fin d) (Localization.Away z))
      (B := Localization.Away (z : A)) f) :
    ∃ m : ℕ, ∀ (K : Type) [Field K] [Finite K],
      Finite (Localization.Away (z : A) →+* K) ∧
        Nat.card (Localization.Away (z : A) →+* K) ≤ m * Nat.card K ^ d := by
  obtain ⟨m, hm⟩ := integer_open_polynomial_map_bound z d f hf
  refine ⟨m, ?_⟩
  intro K _ _
  let T := Localization.Away (z : A)
  by_cases hz : (z : K) ≠ 0
  · have hA := hm K hz
    let : Finite (A →+* K) := hA.1
    let restrict : (T →+* K) → (A →+* K) := fun h => h.comp (algebraMap A T)
    have hi : Function.Injective restrict := by
      intro u v huv
      apply IsLocalization.ringHom_ext (Submonoid.powers (z : A))
      exact huv
    exact ⟨Finite.of_injective restrict hi,
      (Nat.card_le_card_of_injective restrict hi).trans hA.2⟩
  · have hz0 : (z : K) = 0 := not_ne_iff.mp hz
    let : IsEmpty (T →+* K) := ⟨fun h => by
      have hu := (IsLocalization.Away.algebraMap_isUnit (S := T) (z : A)).map h
      apply hu.ne_zero
      simp [hz0]⟩
    exact ⟨inferInstance, by simp⟩

/-- The point bound on a normalized integer open is uniform in all finite
fields and has exponent exactly one less than its absolute dimension. -/
theorem intrinsic_integer_open_point_bound (A : Type) [CommRing A] [IsDomain A]
    [CharZero A] [Algebra.FiniteType ℤ A] :
    ∃ z : ℤ, z ≠ 0 ∧ ∃ d m : ℕ,
      ringKrullDim (Localization.Away (z : A)) = (d + 1 : ℕ) ∧
      ∀ (K : Type) [Field K] [Finite K],
        Finite (Localization.Away (z : A) →+* K) ∧
          Nat.card (Localization.Away (z : A) →+* K) ≤ m * Nat.card K ^ d := by
  obtain ⟨z, hz, d, f, hi, hf⟩ := Components.exists_integer_open_finite_normalization A
  obtain ⟨m, hm⟩ := integer_open_all_field_point_bound z d f hf
  let D := MvPolynomial (Fin d) (Localization.Away z)
  let T := Localization.Away (z : A)
  let : Algebra D T := f.toAlgebra
  let : Module.Finite D T := hf
  exact ⟨z, hz, d, m, integer_open_polynomial_dimension z hz d T hi, hm⟩

end ProfiniteDomain.PointBounds

namespace ProfiniteDomain.Decomposition

open OMA.S_mo_361229

end ProfiniteDomain.Decomposition

namespace ProfiniteDomain.Decomposition

open OMA.S_mo_361229

end ProfiniteDomain.Decomposition

namespace ProfiniteDomain.ArithmeticCoefficientFibers

open NumberField IsDedekindDomain

variable (K A : Type*) [Field K] [NumberField K] [CommRing A]
variable [Algebra (RingOfIntegers K) A] [Algebra.FiniteType ℤ A]

omit [NumberField K] in
/-- The contraction of a closed point to the coefficient ring is maximal. -/
theorem coefficientIdeal_isMaximal (m : MaximalSpectrum A) :
    (m.asIdeal.comap (algebraMap (RingOfIntegers K) A)).IsMaximal := by
  let : Finite (A ⧸ m.asIdeal) := Arithmetic.finite_closed_residue A m
  let : Finite (RingOfIntegers K ⧸
      m.asIdeal.comap (algebraMap (RingOfIntegers K) A)) :=
    Finite.of_injective
      (Ideal.quotientMap m.asIdeal (algebraMap (RingOfIntegers K) A) le_rfl)
      Ideal.quotientMap_injective
  exact Ideal.Quotient.maximal_of_isField _ (Finite.isField_of_domain _)

/-- Every closed point has an actual nonzero coefficient prime. -/
noncomputable def coefficientPrime (m : MaximalSpectrum A) :
    HeightOneSpectrum (RingOfIntegers K) :=
  ⟨m.asIdeal.comap (algebraMap (RingOfIntegers K) A),
    (coefficientIdeal_isMaximal K A m).isPrime,
    Ring.ne_bot_of_isMaximal_of_not_isField (coefficientIdeal_isMaximal K A m)
      (RingOfIntegers.not_isField K)⟩

@[simp]
theorem coefficientPrime_asIdeal (m : MaximalSpectrum A) :
    (coefficientPrime K A m).asIdeal =
      m.asIdeal.comap (algebraMap (RingOfIntegers K) A) := rfl

/-- The canonical embedding of the coefficient residue field into the closed residue field. -/
noncomputable def coefficientResidueMap (m : MaximalSpectrum A) :
    (RingOfIntegers K ⧸ (coefficientPrime K A m).asIdeal) →+* (A ⧸ m.asIdeal) :=
  Ideal.quotientMap m.asIdeal (algebraMap (RingOfIntegers K) A) le_rfl

@[simp]
theorem coefficientResidueMap_mk (m : MaximalSpectrum A) (x : RingOfIntegers K) :
    coefficientResidueMap K A m (Ideal.Quotient.mk (coefficientPrime K A m).asIdeal x) =
      Ideal.Quotient.mk m.asIdeal (algebraMap (RingOfIntegers K) A x) := rfl

end ProfiniteDomain.ArithmeticCoefficientFibers

namespace ProfiniteDomain.ArithmeticCoefficientFibers

open NumberField IsDedekindDomain

/-- Closed points of a quotient are exactly the closed points containing its defining ideal. -/
noncomputable def quotientClosedPointsEquiv (A : Type*) [CommRing A] (I : Ideal A) :
    MaximalSpectrum (A ⧸ I) ≃ {m : MaximalSpectrum A // I ≤ m.asIdeal} where
  toFun M :=
    ⟨⟨M.asIdeal.comap (Ideal.Quotient.mk I),
      Ideal.comap_isMaximal_of_surjective (Ideal.Quotient.mk I)
        Ideal.Quotient.mk_surjective⟩, by
      intro x hx
      change Ideal.Quotient.mk I x ∈ M.asIdeal
      rw [Ideal.Quotient.eq_zero_iff_mem.mpr hx]
      exact M.asIdeal.zero_mem⟩
  invFun m :=
    ⟨m.1.asIdeal.map (Ideal.Quotient.mk I),
      Ideal.IsMaximal.map_of_surjective_of_ker_le
        (f := Ideal.Quotient.mk I) Ideal.Quotient.mk_surjective
        (by simpa only [Ideal.mk_ker] using m.2)⟩
  left_inv M := by
    apply MaximalSpectrum.ext
    exact Ideal.map_comap_of_surjective (Ideal.Quotient.mk I)
      Ideal.Quotient.mk_surjective M.asIdeal
  right_inv m := by
    apply Subtype.ext
    apply MaximalSpectrum.ext
    exact Ideal.comap_map_mk m.2

/-- The residue-field identification across a quotient retains the coefficient quotient algebra. -/
noncomputable def quotientResidueAlgEquiv (R A : Type*) [CommRing R] [CommRing A]
    [Algebra R A] (p : Ideal R) (m : Ideal A)
    (h : p ≤ m.comap (algebraMap R A)) :
    let : Algebra (R ⧸ p) (A ⧸ m) := Ideal.Quotient.algebraQuotientOfLEComap h
    ((A ⧸ p.map (algebraMap R A)) ⧸
      m.map (Ideal.Quotient.mk (p.map (algebraMap R A)))) ≃ₐ[R ⧸ p] (A ⧸ m) := by
  let : Algebra (R ⧸ p) (A ⧸ m) := Ideal.Quotient.algebraQuotientOfLEComap h
  refine
    { __ := (DoubleQuot.quotQuotEquivQuotOfLE (Ideal.map_le_iff_le_comap.mpr h))
      commutes' := ?_ }
  rintro ⟨r⟩
  rfl

variable (K A : Type*) [Field K] [NumberField K] [CommRing A]
variable [Algebra (RingOfIntegers K) A] [Algebra.FiniteType ℤ A]

/-- The finite-field fiber ring over the actual coefficient prime. -/
abbrev coefficientQuotientRing (p : HeightOneSpectrum (RingOfIntegers K)) :=
  A ⧸ p.asIdeal.map (algebraMap (RingOfIntegers K) A)

omit [NumberField K] in
theorem coefficientQuotientRing_finiteType (p : HeightOneSpectrum (RingOfIntegers K)) :
    Algebra.FiniteType (RingOfIntegers K ⧸ p.asIdeal) (coefficientQuotientRing K A p) := by
  let : Algebra.FiniteType (RingOfIntegers K) A :=
    Algebra.FiniteType.of_restrictScalars_finiteType ℤ (RingOfIntegers K) A
  exact Algebra.FiniteType.of_restrictScalars_finiteType (RingOfIntegers K)
    (RingOfIntegers K ⧸ p.asIdeal) (coefficientQuotientRing K A p)

theorem coefficientPrime_eq_iff_map_le (p : HeightOneSpectrum (RingOfIntegers K))
    (m : MaximalSpectrum A) :
    coefficientPrime K A m = p ↔
      p.asIdeal.map (algebraMap (RingOfIntegers K) A) ≤ m.asIdeal := by
  constructor
  · intro h
    apply Ideal.map_le_iff_le_comap.mpr
    change p.asIdeal ≤ (coefficientPrime K A m).asIdeal
    rw [h]
  · intro h
    apply HeightOneSpectrum.ext
    exact (p.isMaximal.eq_of_le (coefficientPrime K A m).isPrime.ne_top
      (Ideal.map_le_iff_le_comap.mp h)).symm

abbrev CoefficientPrimeFiber (p : HeightOneSpectrum (RingOfIntegers K)) :=
  {m : MaximalSpectrum A // coefficientPrime K A m = p}

/-- The actual quotient spectrum coincides with the arithmetic coefficient-prime fiber. -/
noncomputable def coefficientQuotientEquiv (p : HeightOneSpectrum (RingOfIntegers K)) :
    MaximalSpectrum (coefficientQuotientRing K A p) ≃ CoefficientPrimeFiber K A p :=
  (quotientClosedPointsEquiv A (p.asIdeal.map (algebraMap (RingOfIntegers K) A))).trans
    { toFun := fun m => ⟨m.1, (coefficientPrime_eq_iff_map_le K A p m.1).mpr m.2⟩
      invFun := fun m => ⟨m.1, (coefficientPrime_eq_iff_map_le K A p m.1).mp m.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }

@[simp]
theorem coefficientQuotientEquiv_asIdeal (p : HeightOneSpectrum (RingOfIntegers K))
    (M : MaximalSpectrum (coefficientQuotientRing K A p)) :
    (coefficientQuotientEquiv K A p M).1.asIdeal =
      M.asIdeal.comap (Ideal.Quotient.mk (p.asIdeal.map (algebraMap (RingOfIntegers K) A))) :=
  rfl

/-- The coefficient residue algebra at a point in a fixed prime fiber. -/
noncomputable abbrev coefficientPrimeFiberResidueAlgebra
    (p : HeightOneSpectrum (RingOfIntegers K)) (m : CoefficientPrimeFiber K A p) :
    Algebra (RingOfIntegers K ⧸ p.asIdeal) (A ⧸ m.1.asIdeal) :=
  Ideal.Quotient.algebraQuotientOfLEComap
    (Ideal.map_le_iff_le_comap.mp ((coefficientPrime_eq_iff_map_le K A p m.1).mp m.2))

/-- The quotient-spectrum equivalence preserves the full residue algebra over O_K/p. -/
noncomputable def coefficientQuotientResidueEquiv
    (p : HeightOneSpectrum (RingOfIntegers K)) (m : CoefficientPrimeFiber K A p) :
    let : Algebra (RingOfIntegers K ⧸ p.asIdeal) (A ⧸ m.1.asIdeal) :=
      coefficientPrimeFiberResidueAlgebra K A p m
    ((coefficientQuotientRing K A p) ⧸
      ((coefficientQuotientEquiv K A p).symm m).asIdeal) ≃ₐ[RingOfIntegers K ⧸ p.asIdeal]
        (A ⧸ m.1.asIdeal) :=
  quotientResidueAlgEquiv (RingOfIntegers K) A p.asIdeal m.1.asIdeal
    (Ideal.map_le_iff_le_comap.mp ((coefficientPrime_eq_iff_map_le K A p m.1).mp m.2))

theorem coefficientQuotientResidue_card
    (p : HeightOneSpectrum (RingOfIntegers K))
    (M : MaximalSpectrum (coefficientQuotientRing K A p)) :
    Nat.card ((coefficientQuotientRing K A p) ⧸ M.asIdeal) =
      Nat.card (A ⧸ (coefficientQuotientEquiv K A p M).1.asIdeal) := by
  let : Algebra (RingOfIntegers K ⧸ p.asIdeal)
    (A ⧸ (coefficientQuotientEquiv K A p M).1.asIdeal) :=
    coefficientPrimeFiberResidueAlgebra K A p (coefficientQuotientEquiv K A p M)
  simpa only [Equiv.symm_apply_apply] using
    Nat.card_congr (coefficientQuotientResidueEquiv K A p
      (coefficientQuotientEquiv K A p M)).toEquiv

end ProfiniteDomain.ArithmeticCoefficientFibers

namespace ProfiniteDomain.ClosedPointDegree

/-- The residue extension degree of an actual closed point over the given field. -/
noncomputable def degree (k A : Type*) [Field k] [CommRing A] [Algebra k A]
    (m : MaximalSpectrum A) : ℕ :=
  Module.finrank k (A ⧸ m.1)

theorem degree_pos (k A : Type*) [Field k] [CommRing A] [Algebra k A]
    [Algebra.FiniteType k A] (m : MaximalSpectrum A) : 0 < degree k A m := by
  letI := Ideal.Quotient.field m.1
  letI : Module.Finite k (A ⧸ m.1) := finite_of_finite_type_of_isJacobsonRing k _
  exact Module.finrank_pos

theorem residue_card_eq (k A : Type*) [Field k] [Finite k] [CommRing A]
    [Algebra k A] [Algebra.FiniteType k A] (m : MaximalSpectrum A) :
    Nat.card (A ⧸ m.1) = Nat.card k ^ degree k A m := by
  letI := Ideal.Quotient.field m.1
  letI : Module.Finite k (A ⧸ m.1) := finite_of_finite_type_of_isJacobsonRing k _
  letI : Finite (A ⧸ m.1) := Module.finite_of_finite k
  exact Module.natCard_eq_pow_finrank

/-- Finite type gives a finite set of maps into every finite coefficient algebra. -/
theorem finite_algHom (k A K : Type*) [CommRing k] [CommRing A] [CommRing K]
    [Algebra k A] [Algebra k K] [Algebra.FiniteType k A] [Finite K] :
    Finite (A →ₐ[k] K) := by
  classical
  obtain ⟨n, g, hg⟩ := Algebra.FiniteType.iff_quotient_mvPolynomial''.mp
    (inferInstance : Algebra.FiniteType k A)
  let restriction : (A →ₐ[k] K) → (Fin n → K) :=
    fun f i => f (g (MvPolynomial.X i))
  apply Finite.of_injective restriction
  intro f h he
  have hc : f.comp g = h.comp g := MvPolynomial.algHom_ext fun i =>
    congrFun he i
  apply AlgHom.ext
  intro a
  obtain ⟨p, rfl⟩ := hg a
  exact DFunLike.congr_fun hc p

/-- Closed points of a fixed residue degree inject into points over an extension
of that degree. No choice of embeddings changes the recovered closed kernel. -/
theorem card_degree_le_points (k A K : Type*) [Field k] [CommRing A] [Field K]
    [Algebra k A] [Algebra k K] [Algebra.FiniteType k A] [Finite K]
    (n : ℕ) (hK : Module.finrank k K = n) :
    Finite {m : MaximalSpectrum A // degree k A m = n} ∧
      Nat.card {m : MaximalSpectrum A // degree k A m = n} ≤ Nat.card (A →ₐ[k] K) := by
  classical
  letI : Finite (A →ₐ[k] K) := finite_algHom k A K
  let point := {m : MaximalSpectrum A // degree k A m = n}
  have chooseHom (m : point) : Nonempty ((A ⧸ m.1.1) →ₐ[k] K) := by
    letI := Ideal.Quotient.field m.1.1
    apply FiniteField.nonempty_algHom_of_finrank_dvd
    change degree k A m.1 ∣ Module.finrank k K
    rw [m.2, hK]
  let f (m : point) : A →ₐ[k] K :=
    (Classical.choice (chooseHom m)).comp (Ideal.Quotient.mkₐ k m.1.1)
  have hker (m : point) : RingHom.ker (f m).toRingHom = m.1.1 := by
    letI := Ideal.Quotient.field m.1.1
    exact (RingHom.ker_comp_of_injective _
      (Classical.choice (chooseHom m)).injective).trans Ideal.mk_ker
  have hi : Function.Injective f := by
    intro m l he
    apply Subtype.ext
    apply MaximalSpectrum.ext
    exact (hker m).symm.trans
      ((congrArg (fun h : A →ₐ[k] K => RingHom.ker h.toRingHom) he).trans (hker l))
  exact ⟨Finite.of_injective f hi, Nat.card_le_card_of_injective f hi⟩

end ProfiniteDomain.ClosedPointDegree

namespace ProfiniteDomain.FiniteExtensions

/-- Every positive degree occurs over the actual given finite coefficient field.
The algebra structure is constructed, rather than replacing the coefficient field
by an abstract field of the same cardinality. -/
theorem exists_extension (k : Type) [Field k] [Finite k] (n : ℕ) (hn : 0 < n) :
    ∃ (K : Type) (_field : Field K) (_algebra : Algebra k K),
      Finite K ∧ Module.finrank k K = n ∧ Nat.card K = Nat.card k ^ n := by
  classical
  letI := Fintype.ofFinite k
  obtain ⟨p, hchar, _r, hp, _hc⟩ := FiniteField.card' k
  letI : CharP k p := hchar
  letI : Fact p.Prime := ⟨hp⟩
  letI : Algebra (ZMod p) k := ZMod.algebra k p
  let r := Module.finrank (ZMod p) k
  have hr : 0 < r := Module.finrank_pos
  let K := GaloisField p (r * n)
  have hK : Module.finrank (ZMod p) K = r * n :=
    GaloisField.finrank p (mul_ne_zero (Nat.ne_of_gt hr) (Nat.ne_of_gt hn))
  obtain ⟨f⟩ := FiniteField.nonempty_algHom_of_finrank_dvd
    (F := ZMod p) (K := k) (L := K) (by rw [hK]; exact dvd_mul_right r n)
  letI : Algebra k K := f.toRingHom.toAlgebra
  letI : IsScalarTower (ZMod p) k K :=
    IsScalarTower.of_algebraMap_eq fun x => (f.commutes x).symm
  have hdegree : Module.finrank k K = n := by
    have hmul := Module.finrank_mul_finrank (ZMod p) k K
    rw [hK] at hmul
    exact Nat.eq_of_mul_eq_mul_left hr hmul
  refine ⟨K, inferInstance, inferInstance, inferInstance, hdegree, ?_⟩
  rw [Module.natCard_eq_pow_finrank (K := k), hdegree]

end ProfiniteDomain.FiniteExtensions

namespace ProfiniteDomain.ClosedPointCounts

open ProfiniteDomain.ClosedPointDegree

theorem finite_degree_stratum (k A : Type) [Field k] [Finite k] [CommRing A]
    [Algebra k A] [Algebra.FiniteType k A] (n : ℕ) :
    Finite {m : MaximalSpectrum A // degree k A m = n} := by
  classical
  by_cases hn : n = 0
  · subst n
    haveI : IsEmpty {m : MaximalSpectrum A // degree k A m = 0} :=
      ⟨fun m => (Nat.ne_of_gt (degree_pos k A m.1)) m.2⟩
    infer_instance
  · obtain ⟨K, hField, hAlg, hFinite, hdegree, _hcard⟩ :=
      FiniteExtensions.exists_extension k n (Nat.pos_of_ne_zero hn)
    letI : Field K := hField
    letI : Algebra k K := hAlg
    letI : Finite K := hFinite
    exact (card_degree_le_points k A K n hdegree).1

theorem card_degree_zero (k A : Type) [Field k] [CommRing A]
    [Algebra k A] [Algebra.FiniteType k A] :
    Nat.card {m : MaximalSpectrum A // degree k A m = 0} = 0 := by
  classical
  haveI : IsEmpty {m : MaximalSpectrum A // degree k A m = 0} :=
    ⟨fun m => (Nat.ne_of_gt (degree_pos k A m.1)) m.2⟩
  letI := Fintype.ofFinite {m : MaximalSpectrum A // degree k A m = 0}
  simp [Nat.card_eq_fintype_card]

/-- A uniform point bound over all finite extensions bounds every actual
closed-point degree stratum, with the same exponent and constant. -/
theorem degree_count_upper (k A : Type) [Field k] [Finite k] [CommRing A]
    [Algebra k A] [Algebra.FiniteType k A] (d M : ℕ)
    (pointBound : ∀ (K : Type) [Field K] [Algebra k K] [Finite K],
      Nat.card (A →ₐ[k] K) ≤ M * Nat.card K ^ d) (n : ℕ) :
    Nat.card {m : MaximalSpectrum A // degree k A m = n} ≤ M * Nat.card k ^ (n * d) := by
  by_cases hn : n = 0
  · subst n
    rw [card_degree_zero k A]
    exact Nat.zero_le _
  · obtain ⟨K, hField, hAlg, hFinite, hdegree, hcard⟩ :=
      FiniteExtensions.exists_extension k n (Nat.pos_of_ne_zero hn)
    letI : Field K := hField
    letI : Algebra k K := hAlg
    letI : Finite K := hFinite
    calc
      _ ≤ Nat.card (A →ₐ[k] K) := (card_degree_le_points k A K n hdegree).2
      _ ≤ M * Nat.card K ^ d := pointBound K
      _ = _ := by rw [hcard, pow_mul]

/-- The leading-dimensional normalization of the actual closed-point degree count. -/
noncomputable def coefficient (k A : Type) [Field k] [CommRing A] [Algebra k A]
    (d n : ℕ) : ℝ :=
  (Nat.card {m : MaximalSpectrum A // degree k A m = n} : ℝ) /
    ((Nat.card k : ℝ) ^ d) ^ n

theorem coefficient_zero (k A : Type) [Field k] [CommRing A] [Algebra k A]
    [Algebra.FiniteType k A] (d : ℕ) : coefficient k A d 0 = 0 := by
  simp only [coefficient, card_degree_zero k A, Nat.cast_zero, zero_div]

theorem coefficient_bounds (k A : Type) [Field k] [Finite k] [CommRing A]
    [Algebra k A] [Algebra.FiniteType k A] (d M : ℕ)
    (pointBound : ∀ (K : Type) [Field K] [Algebra k K] [Finite K],
      Nat.card (A →ₐ[k] K) ≤ M * Nat.card K ^ d) (n : ℕ) :
    0 ≤ coefficient k A d n ∧ coefficient k A d n ≤ (M : ℝ) := by
  have hq : 0 < (Nat.card k : ℝ) := by exact_mod_cast (Nat.card_pos : 0 < Nat.card k)
  have hd : 0 < ((Nat.card k : ℝ) ^ d) ^ n := pow_pos (pow_pos hq d) n
  refine ⟨div_nonneg (Nat.cast_nonneg _) hd.le, (div_le_iff₀ hd).2 ?_⟩
  have h : (Nat.card {m : MaximalSpectrum A // degree k A m = n} : ℝ) ≤
      (M : ℝ) * (Nat.card k : ℝ) ^ (n * d) := by
    exact_mod_cast degree_count_upper k A d M pointBound n
  have hp : (Nat.card k : ℝ) ^ (n * d) = ((Nat.card k : ℝ) ^ d) ^ n := by
    rw [Nat.mul_comm n d, pow_mul]
  rwa [hp] at h

/-- An actual closed-point norm weight is exactly the geometric weight at its
positive residue extension degree. -/
theorem residue_weight_eq (k A : Type) [Field k] [Finite k] [CommRing A]
    [Algebra k A] [Algebra.FiniteType k A] (s : ℝ) (m : MaximalSpectrum A) :
    (Nat.card (A ⧸ m.1) : ℝ) ^ s =
      ((Nat.card k : ℝ) ^ s) ^ degree k A m := by
  rw [residue_card_eq k A m, Nat.cast_pow]
  exact (Real.rpow_pow_comm (Nat.cast_nonneg _) s (degree k A m)).symm

/-- Normalizing the count cancels precisely the leading-dimensional part of the
actual residue-norm exponent. -/
theorem coefficient_weight (k A : Type) [Field k] [Finite k] [CommRing A]
    [Algebra k A] (d n : ℕ) (t : ℝ) :
    (Nat.card {m : MaximalSpectrum A // degree k A m = n} : ℝ) *
        ((Nat.card k : ℝ) ^ (-((d : ℝ) + 1 + t))) ^ n =
      coefficient k A d n * ((Nat.card k : ℝ) ^ (-(1 + t))) ^ n := by
  let q := (Nat.card k : ℝ)
  have hq : 0 < q := by
    change 0 < (Nat.card k : ℝ)
    exact_mod_cast (Nat.card_pos : 0 < Nat.card k)
  have hscale : q ^ d * q ^ (-((d : ℝ) + 1 + t)) = q ^ (-(1 + t)) := by
    rw [← Real.rpow_natCast, ← Real.rpow_add hq]
    congr 1
    ring
  have hden : (q ^ d) ^ n ≠ 0 := pow_ne_zero n (pow_ne_zero d hq.ne')
  change _ * (q ^ (-((d : ℝ) + 1 + t))) ^ n =
    _ / (q ^ d) ^ n * (q ^ (-(1 + t))) ^ n
  rw [← hscale, mul_pow, ← mul_assoc, div_mul_cancel₀ _ hden]

end ProfiniteDomain.ClosedPointCounts

namespace ProfiniteDomain.DegreeMass

/-- Summation by a discrete degree is legitimate once the finite strata have a
summable nonnegative total. This records convergence before reindexing. -/
theorem sum_by_degree {ι : Type*} (degree : ι → ℕ)
    (finiteStratum : ∀ n, Finite {i : ι // degree i = n})
    (w : ℕ → ℝ) (hw : ∀ n, 0 ≤ w n)
    (hs : Summable (fun n : ℕ => (Nat.card {i : ι // degree i = n} : ℝ) * w n)) :
    Summable (fun i : ι => w (degree i)) ∧
      (∑' i : ι, w (degree i)) =
        ∑' n : ℕ, (Nat.card {i : ι // degree i = n} : ℝ) * w n := by
  classical
  letI (n : ℕ) : Finite {i : ι // degree i = n} := finiteStratum n
  have stratum (n : ℕ) :
      (∑' i : {i : ι // degree i = n}, w (degree i.1)) =
        (Nat.card {i : ι // degree i = n} : ℝ) * w n := by
    letI := Fintype.ofFinite {i : ι // degree i = n}
    simp only [show (fun i : {i : ι // degree i = n} => w (degree i.1)) =
      (fun _ => w n) from funext fun i => congrArg w i.2]
    simp [tsum_fintype, Nat.card_eq_fintype_card]
  have summable : Summable (fun i : ι => w (degree i)) := by
    apply (summable_partition (fun i => hw (degree i))
      (s := fun n => {i : ι | degree i = n}) ?_).2
    · refine ⟨?_, ?_⟩
      · intro n
        change Summable (fun i : {i : ι // degree i = n} => w (degree i.1))
        letI : Finite {i : ι // degree i = n} := finiteStratum n
        exact Summable.of_finite
      · change Summable (fun n : ℕ => ∑' i : {i : ι // degree i = n}, w (degree i.1))
        simpa only [stratum] using hs
    · intro i
      exact ⟨degree i, rfl, fun n hn => hn.symm⟩
  refine ⟨summable, ?_⟩
  calc
    _ = ∑' n : ℕ, ∑' i : {i : ι // degree i = n}, w (degree i.1) :=
      (summable.hasSum.tsum_fiberwise degree).tsum_eq.symm
    _ = _ := tsum_congr stratum

end ProfiniteDomain.DegreeMass

/-
Adapted from AxiomMath/RiemannJensen, commit 99f4e82d63ea2decb9a671d7e49595b7f79dcee6.
Original file: RiemannJensen/Dedekind/EulerProductBridge.lean.
Released under Apache-2.0; full license and original source are preserved with this packet.
Changes: retain the Dirichlet-series Euler identity and prime-log summability only;
replace the newer finite norm-fiber API with the pinned Mathlib theorem.
-/

namespace RiemannJensen

noncomputable section

open NumberField Filter Complex
open scoped Topology Classical

namespace EulerProductBridge

namespace P6B

namespace ZetaNeZero

universe u

variable (K : Type u) [Field K] [NumberField K]

/-- The number of ideals of `𝓞 K` of absolute norm `n`. -/
def idealCount (n : ℕ) : ℕ := Nat.card {I : Ideal (𝓞 K) // Ideal.absNorm I = n}

/-- There are finitely many ideals of `𝓞 K` of a given absolute norm. -/
scoped instance finite_fiber (n : ℕ) : Finite {I : Ideal (𝓞 K) // Ideal.absNorm I = n} :=
  (Ideal.finite_setOfPred_absNorm_eq n).to_subtype

/-- There is exactly one ideal of absolute norm `0`, the zero ideal. -/
@[simp]
theorem idealCount_zero : idealCount K 0 = 1 := by
  rw [idealCount]
  have : Unique {I : Ideal (𝓞 K) // Ideal.absNorm I = 0} :=
    { default := ⟨⊥, Ideal.absNorm_eq_zero_iff.mpr rfl⟩
      uniq := fun I => Subtype.ext (Ideal.absNorm_eq_zero_iff.mp I.2) }
  exact Nat.card_unique

/-- The number of nonzero ideals of norm at most `n`, divided by `n`, tends to the residue
`dedekindZeta_residue K`. -/
theorem tendsto_sum_idealCount_div :
    Tendsto (fun n : ℕ => (∑ k ∈ Finset.Icc 1 n, (idealCount K k : ℝ)) / n) atTop
      (𝓝 (dedekindZeta_residue K)) := by
  rw [dedekindZeta_residue]
  refine ((NumberField.Ideal.tendsto_norm_le_div_atTop₀ K).comp tendsto_natCast_atTop_atTop).congr
    fun n => ?_
  simp only [Function.comp_apply, Nat.cast_le, ← Nat.cast_sum]
  congr
  rw [← add_left_inj 1, ← Ideal.card_norm_le_eq_card_norm_le_add_one,
    show Finset.Icc 1 n = Finset.Ioc 0 n from Finset.Icc_succ_left_eq_Ioc _ _,
    show 1 = idealCount K 0 from (idealCount_zero K).symm,
    Finset.sum_Ioc_add_eq_sum_Icc (n.zero_le)]
  simp only [idealCount]
  rw [← Finset.card_preimage_eq_sum_card_image_eq (fun k _ => Ideal.finite_setOfPred_absNorm_eq k)]
  simp [Set.coe_eq_subtype]

/-- The number of nonzero ideals of norm at most `n` is `O(n)`. -/
theorem isBigO_sum_idealCount :
    (fun n : ℕ => ∑ k ∈ Finset.Icc 1 n, (idealCount K k : ℝ)) =O[atTop]
      fun n => (n : ℝ) ^ (1 : ℝ) := by
  have h1 : (fun n : ℕ => ∑ k ∈ Finset.Icc 1 n, (idealCount K k : ℝ)) =O[atTop]
      fun n => (n : ℝ) := by
    refine Asymptotics.isBigO_of_div_tendsto_nhds ?_ _ (tendsto_sum_idealCount_div K)
    filter_upwards [eventually_ne_atTop 0] with n hn h0
    exact absurd h0 (Nat.cast_ne_zero.mpr hn)
  exact h1.congr_right fun n => (Real.rpow_one _).symm

/-- The L-series of `idealCount K` converges absolutely for `Re z > 1`. -/
theorem LSeriesSummable_idealCount {z : ℂ} (hz : 1 < z.re) :
    LSeriesSummable (fun n => (idealCount K n : ℂ)) z := by
  simpa only [Complex.ofReal_natCast] using
    LSeriesSummable_of_sum_norm_bigO_and_nonneg (f := fun n => (idealCount K n : ℝ))
      (isBigO_sum_idealCount K) (fun n => Nat.cast_nonneg _) zero_le_one hz

/-- For real `σ > 1`, the series `∑ N(I)^(-σ)` over the ideals of `𝓞 K` converges. -/
theorem summable_absNorm_rpow {σ : ℝ} (hσ : 1 < σ) :
    Summable fun I : Ideal (𝓞 K) => (Ideal.absNorm I : ℝ) ^ (-σ) := by
  set e := Equiv.sigmaFiberEquiv (Ideal.absNorm : Ideal (𝓞 K) → ℕ) with he
  rw [← e.summable_iff]
  have hnn : ∀ p, 0 ≤ ((fun I : Ideal (𝓞 K) => (Ideal.absNorm I : ℝ) ^ (-σ)) ∘ e) p := fun p =>
    Real.rpow_nonneg (Nat.cast_nonneg _) _
  have hfib : ∀ (n : ℕ) (c : {I : Ideal (𝓞 K) // Ideal.absNorm I = n}),
      ((fun I : Ideal (𝓞 K) => (Ideal.absNorm I : ℝ) ^ (-σ)) ∘ e) ⟨n, c⟩ = (n : ℝ) ^ (-σ) :=
    fun n c => by simp only [Function.comp_apply, he, Equiv.sigmaFiberEquiv, Equiv.coe_fn_mk, c.2]
  refine (summable_sigma_of_nonneg hnn).mpr ⟨fun _ => Summable.of_finite, ?_⟩
  simp_rw [hfib, tsum_const, nsmul_eq_mul]
  have hL : Summable fun n => ‖LSeries.term (fun n => (idealCount K n : ℂ)) σ n‖ :=
    summable_norm_iff.mpr (LSeriesSummable_idealCount K (z := σ) (by simpa using hσ))
  refine hL.congr fun n => ?_
  rw [LSeries.norm_term_eq]
  split_ifs with h0
  · rw [h0, Nat.cast_zero, Real.zero_rpow (neg_ne_zero.mpr (by linarith : σ ≠ 0)), mul_zero]
  · rw [Complex.norm_natCast, Complex.ofReal_re, Real.rpow_neg (Nat.cast_nonneg n),
      div_eq_mul_inv]
    rfl

/-- The prime ideals of `𝓞 K`. -/
abbrev Primes : Type u := {Q : Ideal (𝓞 K) // Prime Q}

/-- The nonzero ideals of `𝓞 K` all of whose prime divisors lie in the finite set `T`. -/
def primeSet (T : Finset (Primes K)) : Set (Ideal (𝓞 K)) :=
  {I | I ≠ 0 ∧ ∀ Q : Primes K, Q.1 ∣ I → Q ∈ T}

omit [NumberField K] in
/-- An ideal lies in `primeSet K T` iff it is nonzero and all its prime divisors lie in `T`. -/
@[simp]
theorem mem_primeSet_iff {T : Finset (Primes K)} {I : Ideal (𝓞 K)} :
    I ∈ primeSet K T ↔ I ≠ 0 ∧ ∀ Q : Primes K, Q.1 ∣ I → Q ∈ T := Iff.rfl

end P6B.ZetaNeZero

end EulerProductBridge

/-- The height-one primes of `𝓞 K` are equivalent to its prime ideals. -/
def dedekindPrimesEquiv (K : Type) [Field K] [NumberField K] :
    IsDedekindDomain.HeightOneSpectrum (𝓞 K) ≃ EulerProductBridge.P6B.ZetaNeZero.Primes K where
  toFun v := ⟨v.asIdeal, v.prime⟩
  invFun Q := ⟨Q.1, Ideal.isPrime_of_prime Q.2, fun h =>
    Q.2.ne_zero (by rwa [Ideal.zero_eq_bot])⟩
  left_inv v := rfl
  right_inv Q := rfl

/-- The ideal underlying `dedekindPrimesEquiv K v` is `v.asIdeal`. -/
@[simp]
theorem dedekindPrimesEquiv_apply_coe (K : Type) [Field K] [NumberField K]
    (v : IsDedekindDomain.HeightOneSpectrum (𝓞 K)) : (dedekindPrimesEquiv K v).1 = v.asIdeal :=
  rfl

/-- The ideal of the height-one prime `(dedekindPrimesEquiv K).symm Q` is `Q`. -/
@[simp]
theorem dedekindPrimesEquiv_symm_apply_asIdeal (K : Type) [Field K] [NumberField K]
    (Q : EulerProductBridge.P6B.ZetaNeZero.Primes K) :
    ((dedekindPrimesEquiv K).symm Q).asIdeal = Q.1 :=
  rfl

end

end RiemannJensen

namespace ProfiniteDomain.PrimeIdealMass

open Filter Topology IsDedekindDomain
open RiemannJensen.EulerProductBridge.P6B.ZetaNeZero

theorem primeIdeal_injective (K : Type) [Field K] [NumberField K] :
    Function.Injective
      (fun p : HeightOneSpectrum (NumberField.RingOfIntegers K) => p.asIdeal) := by
  intro p q h
  cases p
  cases q
  cases h
  rfl

theorem primeSquareMajorant_summable (K : Type) [Field K] [NumberField K] :
    Summable (fun p : HeightOneSpectrum (NumberField.RingOfIntegers K) =>
      (Ideal.absNorm p.asIdeal : ℝ) ^ (-2 : ℝ)) :=
  (summable_absNorm_rpow K (σ := 2) (by norm_num)).comp_injective
    (primeIdeal_injective K)

end ProfiniteDomain.PrimeIdealMass

namespace ProfiniteDomain.MassEstimates

open Filter Topology IsDedekindDomain
open ProfiniteDomain.PrimeIdealMass
open RiemannJensen.EulerProductBridge.P6B.ZetaNeZero

/-- A single summable error majorant preserves the logarithmic mass limit. -/
theorem tendsto_normalized_tsum_of_summable_error {ι : Type*}
    (x y : ℝ → ι → ℝ) (b : ι → ℝ) (c : ℝ) (hb : Summable b)
    (hy : ∀ t > 0, Summable (y t))
    (herror : ∀ t > 0, ∀ i, |x t i - y t i| ≤ b i)
    (hlim : Tendsto (fun t : ℝ => (∑' i, y t i) / Real.log (1 / t))
      (𝓝[>] 0) (𝓝 c)) :
    Tendsto (fun t : ℝ => (∑' i, x t i) / Real.log (1 / t))
      (𝓝[>] 0) (𝓝 c) := by
  have hd (t : ℝ) (ht : 0 < t) : Summable (fun i => x t i - y t i) := by
    apply Summable.of_norm
    exact Summable.of_nonneg_of_le (fun _ => norm_nonneg _)
      (fun i => by simpa only [Real.norm_eq_abs] using herror t ht i) hb
  have hx (t : ℝ) (ht : 0 < t) : Summable (x t) :=
    ((hd t ht).add (hy t ht)).congr (fun i => sub_add_cancel (x t i) (y t i))
  have hbound (t : ℝ) (ht : 0 < t) :
      |(∑' i, x t i) - ∑' i, y t i| ≤ ∑' i, b i := by
    calc
      _ ≤ ∑' i, |x t i - y t i| := by
        simpa only [Real.norm_eq_abs, (hx t ht).tsum_sub (hy t ht)] using
          norm_tsum_le_tsum_norm ((hd t ht).norm)
      _ ≤ ∑' i, b i := by
        have hn := (hd t ht).norm
        simpa only [Real.norm_eq_abs] using
          hn.tsum_le_tsum
            (fun i => by simpa only [Real.norm_eq_abs] using herror t ht i) hb
  have hlog : Tendsto (fun t : ℝ => Real.log (1 / t)) (𝓝[>] 0) atTop := by
    simpa only [one_div, Real.log_inv, Function.comp_def] using
      (tendsto_neg_atBot_atTop.comp Real.tendsto_log_nhdsGT_zero)
  have hu : Tendsto (fun t : ℝ => (∑' i, b i) / Real.log (1 / t))
      (𝓝[>] 0) (𝓝 0) := tendsto_const_nhds.div_atTop hlog
  have he : ∀ᶠ t : ℝ in 𝓝[>] 0,
      |((∑' i, x t i) - ∑' i, y t i) / Real.log (1 / t)| ≤
        (∑' i, b i) / Real.log (1 / t) := by
    filter_upwards [self_mem_nhdsWithin, hlog.eventually (eventually_gt_atTop 0)] with t ht hl
    rw [abs_div, abs_of_pos hl]
    exact div_le_div_of_nonneg_right (hbound t ht) hl.le
  have herr : Tendsto
      (fun t : ℝ => ((∑' i, x t i) - ∑' i, y t i) / Real.log (1 / t))
      (𝓝[>] 0) (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
      (by simpa only [neg_zero] using hu.neg) hu ?_ ?_
    · exact he.mono fun t h => (abs_le.mp h).1
    · exact he.mono fun t h => (abs_le.mp h).2
  have h := herr.add hlim
  rw [zero_add] at h
  apply h.congr
  intro t
  ring

end ProfiniteDomain.MassEstimates

namespace ProfiniteDomain.ArithmeticGlobalMass

open NumberField IsDedekindDomain Filter Topology
open ProfiniteDomain.ArithmeticCoefficientFibers
open ProfiniteDomain.PrimeIdealMass

noncomputable def pointWeight (A : Type) [CommRing A] (d : ℕ) (t : ℝ)
    (m : MaximalSpectrum A) : ℝ :=
  (Nat.card (A ⧸ m.1) : ℝ) ^ (-((d : ℝ) + 1 + t))

variable (K A : Type) [Field K] [NumberField K] [CommRing A]
variable [Algebra (RingOfIntegers K) A] [Algebra.FiniteType ℤ A]

noncomputable def primeFiberMass (d : ℕ) (t : ℝ)
    (p : HeightOneSpectrum (RingOfIntegers K)) : ℝ :=
  ∑' M : MaximalSpectrum (coefficientQuotientRing K A p),
    pointWeight (coefficientQuotientRing K A p) d t M

theorem primeFiberMass_eq_fiber (d : ℕ) (t : ℝ)
    (p : HeightOneSpectrum (RingOfIntegers K)) :
    primeFiberMass K A d t p =
      ∑' m : CoefficientPrimeFiber K A p, pointWeight A d t m.1 := by
  let e := coefficientQuotientEquiv K A p
  unfold primeFiberMass
  calc
    _ = ∑' M : MaximalSpectrum (coefficientQuotientRing K A p),
        pointWeight A d t (e M).1 := by
      apply tsum_congr
      intro M
      simp only [e, Function.comp_apply, pointWeight, coefficientQuotientResidue_card K A p M]
    _ = _ := e.tsum_eq (fun m => pointWeight A d t m.1)

theorem coefficient_fiber_summable (d : ℕ) (t : ℝ)
    (p : HeightOneSpectrum (RingOfIntegers K))
    (hs : Summable (fun M : MaximalSpectrum (coefficientQuotientRing K A p) =>
      pointWeight (coefficientQuotientRing K A p) d t M)) :
    Summable (fun m : CoefficientPrimeFiber K A p => pointWeight A d t m.1) := by
  let e := coefficientQuotientEquiv K A p
  apply e.summable_iff.mp
  exact hs.congr fun M => by
    simp only [e, Function.comp_apply, pointWeight, coefficientQuotientResidue_card K A p M]

/-- The convergent global closed-point sum is the sum of the actual finite-field
fiber sums. Neither reindexing nor convergence is hidden in a formal Euler product. -/
theorem sum_by_coefficient_primes (d : ℕ) (t : ℝ)
    (hf : ∀ p : HeightOneSpectrum (RingOfIntegers K),
      Summable (fun M : MaximalSpectrum (coefficientQuotientRing K A p) =>
        pointWeight (coefficientQuotientRing K A p) d t M))
    (hp : Summable (primeFiberMass K A d t)) :
    Summable (pointWeight A d t) ∧
      (∑' m : MaximalSpectrum A, pointWeight A d t m) =
        ∑' p : HeightOneSpectrum (RingOfIntegers K), primeFiberMass K A d t p := by
  classical
  have hs : Summable (pointWeight A d t) := by
    apply (summable_partition (f := pointWeight A d t)
      (s := fun p : HeightOneSpectrum (RingOfIntegers K) =>
        {m : MaximalSpectrum A | coefficientPrime K A m = p})
      (fun m : MaximalSpectrum A =>
        show 0 ≤ pointWeight A d t m from
          Real.rpow_nonneg (Nat.cast_nonneg (Nat.card (A ⧸ m.1))) _) ?_).2
    · refine ⟨?_, ?_⟩
      · intro p
        change Summable (fun m : CoefficientPrimeFiber K A p => pointWeight A d t m.1)
        exact coefficient_fiber_summable K A d t p (hf p)
      · change Summable (fun p : HeightOneSpectrum (RingOfIntegers K) =>
          ∑' m : CoefficientPrimeFiber K A p, pointWeight A d t m.1)
        simpa only [← primeFiberMass_eq_fiber K A d t] using hp
    · intro m
      exact ⟨coefficientPrime K A m, rfl, fun p h => h.symm⟩
  refine ⟨hs, ?_⟩
  calc
    _ = ∑' p : HeightOneSpectrum (RingOfIntegers K),
        ∑' m : CoefficientPrimeFiber K A p, pointWeight A d t m.1 :=
      (hs.hasSum.tsum_fiberwise (coefficientPrime K A)).tsum_eq.symm
    _ = _ := tsum_congr fun p => (primeFiberMass_eq_fiber K A d t p).symm

end ProfiniteDomain.ArithmeticGlobalMass

namespace ProfiniteDomain.LowerDimensionalMass

open ProfiniteDomain.ClosedPointDegree ProfiniteDomain.ClosedPointCounts

theorem positive_geometric_bound (x M : ℝ) (hx : 0 ≤ x) (hx' : x ≤ 1 / 2)
    (hM : 0 ≤ M) (a : ℕ → ℝ) (ha : ∀ n, 0 ≤ a n ∧ a n ≤ M) (ha0 : a 0 = 0) :
    Summable (fun n : ℕ => a n * x ^ n) ∧
      0 ≤ (∑' n : ℕ, a n * x ^ n) ∧
      (∑' n : ℕ, a n * x ^ n) ≤ 2 * M * x := by
  have hnorm : ‖x‖ < 1 := by
    rw [Real.norm_eq_abs, abs_of_nonneg hx]
    linarith
  have hs : Summable (fun n : ℕ => a n * x ^ n) :=
    Summable.of_nonneg_of_le
      (fun n => mul_nonneg (ha n).1 (pow_nonneg hx n))
      (fun n => mul_le_mul_of_nonneg_right (ha n).2 (pow_nonneg hx n))
      ((summable_geometric_of_norm_lt_one hnorm).mul_left M)
  have hgeom : Summable (fun n : ℕ => M * x ^ (n + 1)) := by
    simpa only [pow_succ] using
      ((summable_geometric_of_norm_lt_one hnorm).mul_right x).mul_left M
  have hinv : (1 - x)⁻¹ ≤ 2 :=
    (inv_le_iff_one_le_mul₀ (by linarith)).2 (by linarith)
  refine ⟨hs, tsum_nonneg (fun n => mul_nonneg (ha n).1 (pow_nonneg hx n)), ?_⟩
  calc
    _ = ∑' n : ℕ, a (n + 1) * x ^ (n + 1) := by
      have h := hs.sum_add_tsum_nat_add 1
      simpa only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty,
        zero_add, ha0, zero_mul] using h.symm
    _ ≤ ∑' n : ℕ, M * x ^ (n + 1) :=
      ((summable_nat_add_iff 1).2 hs).tsum_le_tsum
        (fun n => mul_le_mul_of_nonneg_right (ha (n + 1)).2 (pow_nonneg hx _)) hgeom
    _ = M * ((1 - x)⁻¹ * x) := by
      simp_rw [pow_succ]
      rw [tsum_mul_left, tsum_mul_right, tsum_geometric_of_norm_lt_one hnorm]
    _ ≤ M * (2 * x) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hinv hx) hM
    _ = _ := by ring

/-- One extra norm power makes a finite-field fiber uniformly bounded by a
square-norm majorant. This estimate needs only a point upper bound. -/
theorem actual_fiber_mass_bound (k A : Type) [Field k] [Finite k] [CommRing A]
    [Algebra k A] [Algebra.FiniteType k A] (d M : ℕ) (t : ℝ) (ht : 0 < t)
    (pointBound : ∀ (K : Type) [Field K] [Algebra k K] [Finite K],
      Nat.card (A →ₐ[k] K) ≤ M * Nat.card K ^ d) :
    Summable (fun m : MaximalSpectrum A =>
      (Nat.card (A ⧸ m.1) : ℝ) ^ (-((d : ℝ) + 1 + (1 + t)))) ∧
    0 ≤ (∑' m : MaximalSpectrum A,
      (Nat.card (A ⧸ m.1) : ℝ) ^ (-((d : ℝ) + 1 + (1 + t)))) ∧
    (∑' m : MaximalSpectrum A,
      (Nat.card (A ⧸ m.1) : ℝ) ^ (-((d : ℝ) + 1 + (1 + t)))) ≤
        2 * (M : ℝ) * (Nat.card k : ℝ) ^ (-2 : ℝ) := by
  classical
  let q := (Nat.card k : ℝ)
  let a : ℕ → ℝ := coefficient k A d
  let x := q ^ (-(1 + (1 + t)))
  let y := q ^ (-((d : ℝ) + 1 + (1 + t)))
  have hq : (2 : ℝ) ≤ q := by
    letI := Fintype.ofFinite k
    have hn : 2 ≤ Nat.card k := by
      simpa only [Nat.card_eq_fintype_card] using
        (Nat.succ_le_of_lt (Fintype.one_lt_card (α := k)))
    change (2 : ℝ) ≤ (Nat.card k : ℝ)
    exact_mod_cast hn
  have hqpos : 0 < q := by linarith
  have hx : 0 ≤ x := Real.rpow_nonneg hqpos.le _
  have hxinv : x ≤ q ^ (-1 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
  have hxhalf : x ≤ 1 / 2 := by
    calc
      _ ≤ q ^ (-1 : ℝ) := hxinv
      _ = q⁻¹ := Real.rpow_neg_one _
      _ ≤ 1 / 2 := (inv_le_iff_one_le_mul₀ hqpos).2 (by nlinarith)
  have hx2 : x ≤ q ^ (-2 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
  obtain ⟨hs, hs0, hsbound⟩ := positive_geometric_bound x (M : ℝ) hx hxhalf
    (Nat.cast_nonneg M) a (coefficient_bounds k A d M pointBound) (coefficient_zero k A d)
  have heq (n : ℕ) :
      (Nat.card {m : MaximalSpectrum A // degree k A m = n} : ℝ) * y ^ n =
        a n * x ^ n :=
    coefficient_weight k A d n (1 + t)
  have hseq : Summable (fun n : ℕ =>
      (Nat.card {m : MaximalSpectrum A // degree k A m = n} : ℝ) * y ^ n) :=
    hs.congr fun n => (heq n).symm
  have hy : 0 ≤ y := Real.rpow_nonneg (Nat.cast_nonneg _) _
  obtain ⟨hpoints, hsum⟩ := DegreeMass.sum_by_degree (degree k A)
    (finite_degree_stratum k A) (fun n => y ^ n) (fun n => pow_nonneg hy n) hseq
  have hw (m : MaximalSpectrum A) :
      (Nat.card (A ⧸ m.1) : ℝ) ^ (-((d : ℝ) + 1 + (1 + t))) =
        y ^ degree k A m :=
    residue_weight_eq k A (-((d : ℝ) + 1 + (1 + t))) m
  have hsum' :
      (∑' m : MaximalSpectrum A,
        (Nat.card (A ⧸ m.1) : ℝ) ^ (-((d : ℝ) + 1 + (1 + t)))) =
        ∑' n : ℕ, a n * x ^ n := by
    calc
      _ = ∑' m : MaximalSpectrum A, y ^ degree k A m := tsum_congr hw
      _ = ∑' n : ℕ,
          (Nat.card {m : MaximalSpectrum A // degree k A m = n} : ℝ) * y ^ n := hsum
      _ = _ := tsum_congr heq
  refine ⟨hpoints.congr (fun m => (hw m).symm), ?_, ?_⟩
  · rw [hsum']
    exact hs0
  · rw [hsum']
    exact hsbound.trans
      (mul_le_mul_of_nonneg_left hx2 (mul_nonneg (by norm_num) (Nat.cast_nonneg M)))

end ProfiniteDomain.LowerDimensionalMass

namespace ProfiniteDomain.ArithmeticGlobalMass

open NumberField IsDedekindDomain Filter Topology
open ProfiniteDomain.ArithmeticCoefficientFibers
open ProfiniteDomain.PrimeIdealMass

variable (K A : Type) [Field K] [NumberField K] [CommRing A]
variable [Algebra (RingOfIntegers K) A] [Algebra.FiniteType ℤ A]

/-- Restriction embeds the points of each coefficient fiber into the ordinary
finite-field points of the entire arithmetic algebra. Thus a point bound from
integer-open normalization works uniformly at every coefficient prime. -/
theorem coefficient_points_le_ambient (p : HeightOneSpectrum (RingOfIntegers K))
    (F : Type) [Field F] [Algebra (RingOfIntegers K ⧸ p.asIdeal) F] [Finite F] :
    Nat.card (coefficientQuotientRing K A p →ₐ[RingOfIntegers K ⧸ p.asIdeal] F) ≤
      Nat.card (A →+* F) := by
  let I := p.asIdeal.map (algebraMap (RingOfIntegers K) A)
  let restrict (f : coefficientQuotientRing K A p →ₐ[RingOfIntegers K ⧸ p.asIdeal] F) :
      A →+* F := f.toRingHom.comp (Ideal.Quotient.mk I)
  letI : Finite (A →+* F) := Decomposition.finite_homs_to_finite A F
  apply Nat.card_le_card_of_injective restrict
  intro f g h
  have heq : f.toRingHom = g.toRingHom :=
    (RingHom.cancel_right (f := Ideal.Quotient.mk I) Ideal.Quotient.mk_surjective).mp h
  exact AlgHom.ext fun x => DFunLike.congr_fun heq x

/-- A relative-dimension-`d` point-growth bound makes the entire arithmetic
closed-point mass negligible at exponent `d + 2 + t`. This controls closed
boundaries of codimension at least one in the leading term. -/
theorem lower_dimensional_mass_order_zero (d M : ℕ)
    (pointBound : ∀ p : HeightOneSpectrum (RingOfIntegers K),
      ∀ (F : Type) [Field F] [Algebra (RingOfIntegers K ⧸ p.asIdeal) F] [Finite F],
        Nat.card (coefficientQuotientRing K A p →ₐ[RingOfIntegers K ⧸ p.asIdeal] F) ≤
          M * Nat.card F ^ d) :
    (∀ t > 0, Summable (pointWeight A d (1 + t))) ∧
    Tendsto (fun t : ℝ => (∑' m : MaximalSpectrum A, pointWeight A d (1 + t) m) /
      Real.log (1 / t)) (𝓝[>] 0) (𝓝 (0 : ℝ)) := by
  let b (p : HeightOneSpectrum (RingOfIntegers K)) :=
    2 * (M : ℝ) * (Ideal.absNorm p.asIdeal : ℝ) ^ (-2 : ℝ)
  have hb : Summable b := (primeSquareMajorant_summable K).mul_left (2 * (M : ℝ))
  have hf (t : ℝ) (ht : 0 < t) (p : HeightOneSpectrum (RingOfIntegers K)) :
      Summable (fun m => pointWeight (coefficientQuotientRing K A p) d (1 + t) m) ∧
      0 ≤ primeFiberMass K A d (1 + t) p ∧ primeFiberMass K A d (1 + t) p ≤ b p := by
    letI : p.asIdeal.IsMaximal := p.isMaximal
    letI := Ideal.Quotient.field p.asIdeal
    letI : Finite (RingOfIntegers K ⧸ p.asIdeal) := inferInstance
    letI : Algebra.FiniteType (RingOfIntegers K ⧸ p.asIdeal)
        (coefficientQuotientRing K A p) := coefficientQuotientRing_finiteType K A p
    simpa only [pointWeight, primeFiberMass, b, Ideal.absNorm_apply, Submodule.cardQuot_apply] using
      LowerDimensionalMass.actual_fiber_mass_bound (RingOfIntegers K ⧸ p.asIdeal)
        (coefficientQuotientRing K A p) d M t ht (pointBound p)
  have hg (t : ℝ) (ht : 0 < t) := sum_by_coefficient_primes K A d (1 + t)
    (fun p => (hf t ht p).1)
    (Summable.of_nonneg_of_le (fun p => (hf t ht p).2.1) (fun p => (hf t ht p).2.2) hb)
  refine ⟨fun t ht => (hg t ht).1, ?_⟩
  have hz := MassEstimates.tendsto_normalized_tsum_of_summable_error
    (fun t p => primeFiberMass K A d (1 + t) p) (fun _ _ => 0) b 0 hb
    (fun _ _ => summable_zero) (fun t ht p => by
      simpa only [sub_zero, abs_of_nonneg (hf t ht p).2.1] using (hf t ht p).2.2)
    (by simpa only [tsum_zero, zero_div] using
      (tendsto_const_nhds : Tendsto (fun _ : ℝ => (0 : ℝ)) (𝓝[>] 0) (𝓝 0)))
  apply hz.congr'
  filter_upwards [self_mem_nhdsWithin] with t ht
  rw [(hg t ht).2]

end ProfiniteDomain.ArithmeticGlobalMass

namespace ProfiniteDomain.ArithmeticGlobalMass

open NumberField Filter Topology

/-- Every characteristic-zero integral affine scheme of finite type over the
integers has a nonempty principal integer open whose logarithmically normalized
closed-point mass is zero one exponent above its absolute dimension. -/
theorem exists_integer_open_negligible_mass (A : Type) [CommRing A] [IsDomain A]
    [CharZero A] [Algebra.FiniteType ℤ A] :
    ∃ z : ℤ, z ≠ 0 ∧ ∃ d : ℕ,
      ringKrullDim (Localization.Away (z : A)) = (d + 1 : ℕ) ∧
      (∀ t > 0, Summable (pointWeight (Localization.Away (z : A)) d (1 + t))) ∧
      Tendsto (fun t : ℝ => (∑' m : MaximalSpectrum (Localization.Away (z : A)),
        pointWeight (Localization.Away (z : A)) d (1 + t) m) / Real.log (1 / t))
        (𝓝[>] 0) (𝓝 (0 : ℝ)) := by
  obtain ⟨z, hz, d, M, hdim, hbound⟩ := PointBounds.intrinsic_integer_open_point_bound A
  let T := Localization.Away (z : A)
  let alg : Algebra ℤ T := inferInstance
  have fg : @Algebra.FiniteType ℤ T _ _ alg :=
    Algebra.FiniteType.trans (S := A) inferInstance inferInstance
  have forAlg (u : Algebra ℤ T) : @Algebra.FiniteType ℤ T _ _ u := by
    exact (Subsingleton.elim alg u) ▸ fg
  letI : Algebra (RingOfIntegers ℚ) T :=
    ((algebraMap ℤ T).comp Rat.ringOfIntegersEquiv.toRingHom).toAlgebra
  refine ⟨z, hz, d, hdim, @lower_dimensional_mass_order_zero ℚ T _ _ _ _ (forAlg _) d M ?_⟩
  intro p F _ _ _
  exact (@coefficient_points_le_ambient ℚ T _ _ _ _ (forAlg _) p F _ _ _).trans (hbound F).2

end ProfiniteDomain.ArithmeticGlobalMass

namespace ProfiniteDomain.NumberFieldClosedPointMass

open Filter Topology IsDedekindDomain

end ProfiniteDomain.NumberFieldClosedPointMass

namespace ProfiniteDomain.NumberFieldClosedPointMass

open NumberField Filter Topology

end ProfiniteDomain.NumberFieldClosedPointMass

namespace ProfiniteDomain.FiniteProductMass

open Filter Topology

noncomputable def closedEquiv {A B : Type} [CommRing A] [CommRing B] (e : A ≃+* B) :
    MaximalSpectrum A ≃ MaximalSpectrum B where
  toFun m := ⟨m.asIdeal.map e, inferInstance⟩
  invFun n := ⟨n.asIdeal.map e.symm, inferInstance⟩
  left_inv m := MaximalSpectrum.ext (by
    simp only [Ideal.map_symm]
    exact Ideal.comap_map_of_bijective e e.bijective)
  right_inv n := MaximalSpectrum.ext (by
    simp only [Ideal.map_symm]
    exact Ideal.map_comap_of_surjective e e.surjective _)

variable {ι : Type} [Fintype ι] (A : ι → Type) [∀ i, CommRing (A i)]

open NumberField ProfiniteDomain.NumberFieldClosedPointMass

open OMA.S_mo_361229 ProfiniteDomain.Decomposition

end ProfiniteDomain.FiniteProductMass

namespace ProfiniteDomain.RealPointMass

open OMA.S_mo_361229 ProfiniteDomain.Decomposition Filter Topology

/-- The first-order terms of the Euler logarithm, evaluated on the real axis. -/
noncomputable def normalizedMass (A : Type) [CommRing A] (d : ℕ) (t : ℝ) : ℝ :=
  (∑' m : MaximalSpectrum A, (Nat.card (A ⧸ m.1) : ℝ) ^ (-((d : ℝ) + t))) /
    Real.log (1 / t)

variable {R S : Type} [CommRing R] [CommRing S]
  [Algebra.FiniteType ℤ R] [Algebra.FiniteType ℤ S]

end ProfiniteDomain.RealPointMass

namespace ProfiniteDomain.TwoComponentMass

open OMA.S_mo_361229 ProfiniteDomain.Decomposition
open ProfiniteDomain.ArithmeticCoefficientFibers ProfiniteDomain.RealPointMass
open Filter Topology

noncomputable def pointWeight (A : Type) [CommRing A] (d : ℕ) (t : ℝ)
    (m : MaximalSpectrum A) : ℝ :=
  (Nat.card (A ⧸ m.asIdeal) : ℝ) ^ (-((d : ℝ) + t))

/-- Restriction of a closed point along a quotient preserves its residue field. -/
noncomputable def quotientPointResidue (A : Type) [CommRing A] (I : Ideal A)
    (m : MaximalSpectrum (A ⧸ I)) :
    (A ⧸ ((quotientClosedPointsEquiv A I m).1.asIdeal)) ≃+* ((A ⧸ I) ⧸ m.asIdeal) :=
  RingEquiv.ofBijective (Ideal.quotientMap m.asIdeal (Ideal.Quotient.mk I) le_rfl)
    ⟨Ideal.quotientMap_injective, Ideal.quotientMap_surjective Ideal.Quotient.mk_surjective⟩

/-- A positive leading mass already supplies the eventual convergence needed
for comparison of the series. -/
theorem eventually_summable_of_positive_mass (A : Type) [CommRing A] (d : ℕ)
    {c : ℝ} (hc : 0 < c) (h : Tendsto (normalizedMass A d) (𝓝[>] 0) (𝓝 c)) :
    ∀ᶠ t in 𝓝[>] (0 : ℝ), Summable (pointWeight A d t) := by
  filter_upwards [h.eventually (eventually_gt_nhds hc)] with t ht
  by_contra hn
  change 0 < tsum (pointWeight A d t) / _ at ht
  simp [tsum_eq_zero_of_not_summable hn] at ht

end ProfiniteDomain.TwoComponentMass

namespace ProfiniteDomainResearch

open OMA.S_mo_361229

end ProfiniteDomainResearch

namespace ProfiniteDomain.TwoComponentMass

open OMA.S_mo_361229 ProfiniteDomain.Decomposition ProfiniteDomain.Components
open ProfiniteDomain.ArithmeticCoefficientFibers ProfiniteDomain.RealPointMass
open Filter Topology

/-- Integer algebra structures are unique; finite generation can be transported to
the canonical structure used in a theorem quantified over arbitrary rings. -/
theorem canonical_int_finiteType (A : Type) [CommRing A] (u : Algebra ℤ A)
    (h : @Algebra.FiniteType ℤ A _ _ u) :
    @Algebra.FiniteType ℤ A _ _ (Ring.toIntAlgebra A) :=
  (Subsingleton.elim u (Ring.toIntAlgebra A)) ▸ h

/-- A quotient of a finite-type integer algebra is finite type for its unique
integer algebra structure, including localized models with multiple instances. -/
theorem quotient_int_finiteType (A : Type) [CommRing A] [Algebra.FiniteType ℤ A]
    (I : Ideal A) (u : Algebra ℤ (A ⧸ I)) : @Algebra.FiniteType ℤ (A ⧸ I) _ _ u := by
  let v : Algebra ℤ (A ⧸ I) := Ring.toIntAlgebra (A ⧸ I)
  have h : @Algebra.FiniteType ℤ (A ⧸ I) _ _ v :=
    Algebra.FiniteType.of_surjective (Ideal.Quotient.mk I).toIntAlgHom Ideal.Quotient.mk_surjective
  exact (Subsingleton.elim v u) ▸ h

end ProfiniteDomain.TwoComponentMass

namespace ProfiniteDomain.Spreading

end ProfiniteDomain.Spreading

namespace ProfiniteDomain.TwoComponentMass

open ProfiniteDomain.Decomposition ProfiniteDomain.RealPointMass
open ProfiniteDomain.ArithmeticCoefficientFibers ProfiniteDomain.FiniteProductMass
open OMA.S_mo_361229 Filter Topology

/-- Closed-point mass at every exponent is preserved by an abstract ring equivalence. -/
theorem normalizedMass_congr {A B : Type} [CommRing A] [CommRing B] (e : A ≃+* B) (d : ℕ) :
    normalizedMass A d = normalizedMass B d := by
  funext t
  change tsum (pointWeight A d t) / _ = tsum (pointWeight B d t) / _
  congr 1
  calc
    _ = ∑' m : MaximalSpectrum A, pointWeight B d t (closedEquiv e m) := by
      apply tsum_congr
      intro m
      unfold pointWeight
      rw [Nat.card_congr (Ideal.quotientEquiv m.asIdeal (closedEquiv e m).asIdeal e rfl).toEquiv]
    _ = _ := (closedEquiv e).tsum_eq (pointWeight B d t)

/-- On the positive series the weight of any principal open is bounded by
the weight of the original ring, including opens in an already punctured
component. -/
theorem open_weight_le (A : Type) [CommRing A] [Algebra.FiniteType ℤ A]
    (a : A) (d : ℕ) (t : ℝ) (hs : Summable (pointWeight A d t)) :
    Summable (pointWeight (Localization.Away a) d t) ∧
      tsum (pointWeight (Localization.Away a) d t) ≤ tsum (pointWeight A d t) := by
  let u := closedPointsLocalizedEquiv A a
  let j := fun m : MaximalSpectrum (Localization.Away a) => (u m).1
  have hj : Function.Injective j := Subtype.val_injective.comp u.injective
  have hw (m : MaximalSpectrum (Localization.Away a)) :
      (pointWeight A d t ∘ j) m = pointWeight (Localization.Away a) d t m := by
    change (Nat.card (A ⧸ (j m).asIdeal) : ℝ) ^ _ = _
    rw [Nat.card_congr (localizedResidueEquiv A a m).toEquiv]
    rfl
  refine ⟨(hs.comp_injective hj).congr hw, ?_⟩
  exact (tsum_congr hw).symm.le.trans (tsum_comp_le_tsum_of_inj hs
    (fun m => Real.rpow_nonneg (Nat.cast_nonneg _) _) hj)

end ProfiniteDomain.TwoComponentMass

namespace ProfiniteDomain.TwoComponentMass

open ProfiniteDomain.Decomposition ProfiniteDomain.RealPointMass
open ProfiniteDomain.ArithmeticCoefficientFibers Filter Topology

/-- Splitting closed points between D(a) and V(a) gives the two entire
Dirichlet series, with their original residue cardinalities. -/
theorem principal_boundary_partition (A : Type) [CommRing A] [Algebra.FiniteType ℤ A]
    (a : A) (d : ℕ) (t : ℝ)
    (hclosed : Summable (pointWeight (A ⧸ Ideal.span {a}) d t))
    (hopen : Summable (pointWeight (Localization.Away a) d t)) :
    Summable (pointWeight A d t) ∧
      normalizedMass A d t = normalizedMass (A ⧸ Ideal.span {a}) d t +
        normalizedMass (Localization.Away a) d t := by
  classical
  let I := Ideal.span {a}
  let p := fun m : MaximalSpectrum A => a ∈ m.asIdeal
  let q := quotientClosedPointsEquiv A I
  let l : MaximalSpectrum (A ⧸ I) ≃ {m : MaximalSpectrum A // p m} :=
    q.trans (Equiv.subtypeEquivRight (fun m => Ideal.span_singleton_le_iff_mem m.asIdeal))
  let u := closedPointsLocalizedEquiv A a
  let e := (l.sumCongr u).trans (Equiv.sumCompl p)
  let w := pointWeight A d t
  have hL (x : MaximalSpectrum (A ⧸ I)) : w (e (Sum.inl x)) = pointWeight (A ⧸ I) d t x := by
    change (Nat.card (A ⧸ (q x).1.asIdeal) : ℝ) ^ _ = _
    rw [Nat.card_congr (quotientPointResidue A I x).toEquiv]
    rfl
  have hR (x : MaximalSpectrum (Localization.Away a)) :
      w (e (Sum.inr x)) = pointWeight (Localization.Away a) d t x := by
    change (Nat.card (A ⧸ (u x).1.asIdeal) : ℝ) ^ _ = _
    rw [Nat.card_congr (localizedResidueEquiv A a x).toEquiv]
    rfl
  have hsl : Summable ((w ∘ e) ∘ Sum.inl) := hclosed.congr fun x => (hL x).symm
  have hsr : Summable ((w ∘ e) ∘ Sum.inr) := hopen.congr fun x => (hR x).symm
  refine ⟨e.summable_iff.mp (Summable.sum _ hsl hsr), ?_⟩
  change tsum w / _ = tsum (pointWeight _ d t) / _ + tsum (pointWeight _ d t) / _
  rw [← add_div]
  congr 1
  calc
    _ = tsum (w ∘ e) := (e.tsum_eq w).symm
    _ = _ := (Summable.tsum_sum (f := w ∘ e) hsl hsr).trans (congrArg₂ (· + ·) (tsum_congr hL) (tsum_congr hR))

/-- An order-one dense open and a summable boundary of order zero give
order one for the original ring. Ambient summability follows from the two pieces. -/
theorem mass_one_of_negligible_boundary (A : Type) [CommRing A] [Algebra.FiniteType ℤ A]
    (a : A) (d : ℕ)
    (hs : ∀ᶠ t in 𝓝[>] (0 : ℝ), Summable (pointWeight (A ⧸ Ideal.span {a}) d t))
    (hz : Tendsto (normalizedMass (A ⧸ Ideal.span {a}) d) (𝓝[>] (0 : ℝ)) (𝓝 0))
    (ho : Tendsto (normalizedMass (Localization.Away a) d) (𝓝[>] (0 : ℝ)) (𝓝 1)) :
    Tendsto (normalizedMass A d) (𝓝[>] (0 : ℝ)) (𝓝 1) := by
  have h := hz.add ho
  rw [zero_add] at h
  apply h.congr'
  filter_upwards [hs, eventually_summable_of_positive_mass _ d zero_lt_one ho] with t hclosed hopen
  exact (principal_boundary_partition A a d t hclosed hopen).2.symm

end ProfiniteDomain.TwoComponentMass

namespace ProfiniteDomain.TwoComponentMass

open ProfiniteDomain.ArithmeticCoefficientFibers ProfiniteDomain.RealPointMass
open Filter Topology

end ProfiniteDomain.TwoComponentMass

namespace ProfiniteDomain.TwoComponentMass

open ProfiniteDomain.Decomposition ProfiniteDomain.RealPointMass
open ProfiniteDomain.ArithmeticCoefficientFibers Filter Topology

/-- Over the product integer, every remaining closed point belongs to at
least one of the prescribed integer opens on the components. Each chosen
lift has the same residue field as the original closed point. -/
theorem integer_open_cover_weight_le {ι : Type} [Fintype ι]
    (A : Type) [CommRing A] [Algebra.FiniteType ℤ A] (I : ι → Ideal A)
    (cover : ∀ m : MaximalSpectrum A, ∃ i, I i ≤ m.asIdeal)
    (z : ι → ℤ) (n : ℤ) (hn : ∀ i, z i ∣ n) (d : ℕ) (t : ℝ)
    (hs : ∀ i, Summable (pointWeight (Localization.Away (z i : A ⧸ I i)) d t)) :
    Summable (pointWeight (Localization.Away (n : A)) d t) ∧
      tsum (pointWeight (Localization.Away (n : A)) d t) ≤
        ∑ i, tsum (pointWeight (Localization.Away (z i : A ⧸ I i)) d t) := by
  classical
  let B := fun i => A ⧸ I i
  let C := fun i => Localization.Away (z i : B i)
  let V := Localization.Away (n : A)
  letI ft (i : ι) : Algebra.FiniteType ℤ (B i) :=
    quotient_int_finiteType A (I i) _
  letI (i : ι) : @Algebra.FiniteType ℤ (B i) _ _ (Ring.toIntAlgebra (B i)) :=
    canonical_int_finiteType (B i) _ (ft i)
  let v := closedPointsLocalizedEquiv A (n : A)
  let q := fun i => quotientClosedPointsEquiv A (I i)
  let u := fun i => closedPointsLocalizedEquiv (B i) (z i : B i)
  let X := Σ i, MaximalSpectrum (C i)
  let f := fun x : X => pointWeight (C x.1) d t x.2
  let g := fun x : X => (q x.1 ((u x.1) x.2).1).1
  have lift (m : MaximalSpectrum V) : ∃ x : X, g x = (v m).1 := by
    obtain ⟨i, him⟩ := cover (v m).1
    let m₀ := (v m).1
    let y := (q i).symm ⟨m₀, him⟩
    have hy : (q i y).1 = m₀ := congrArg Subtype.val ((q i).apply_symm_apply ⟨m₀, him⟩)
    have hyz : (z i : B i) ∉ y.asIdeal := by
      intro hz
      obtain ⟨k, hnk⟩ := hn i
      have hmem : (z i : A) ∈ (q i y).1.asIdeal := by
        change Ideal.Quotient.mk (I i) (z i : A) ∈ y.asIdeal
        simpa only [map_intCast] using hz
      rw [hy] at hmem
      apply (v m).2
      have hval : (n : A) = (z i : A) * (k : A) := by rw [hnk, Int.cast_mul]
      exact (congrArg (fun b : A => b ∈ m₀.asIdeal) hval).mpr (m₀.asIdeal.mul_mem_right (k : A) hmem)
    let x := (u i).symm ⟨y, hyz⟩
    have hx : ((u i) x).1 = y := congrArg Subtype.val ((u i).apply_symm_apply ⟨y, hyz⟩)
    exact ⟨⟨i, x⟩, (congrArg (fun r => (q i r).1) hx).trans hy⟩
  choose j hj using lift
  have hi : Function.Injective j := by
    intro x y h
    apply v.injective
    apply Subtype.ext
    exact (hj x).symm.trans ((congrArg g h).trans (hj y))
  have wg (x : X) : pointWeight A d t (g x) = f x := by
    let r := ((u x.1) x.2).1
    have er := (quotientPointResidue A (I x.1) r).trans
      (localizedResidueEquiv (B x.1) (z x.1 : B x.1) x.2)
    change (Nat.card (A ⧸ (g x).asIdeal) : ℝ) ^ _ = _
    rw [Nat.card_congr er.toEquiv]
    rfl
  have wv (m : MaximalSpectrum V) : pointWeight A d t (v m).1 = pointWeight V d t m := by
    unfold pointWeight
    rw [Nat.card_congr (localizedResidueEquiv A (n : A) m).toEquiv]
  have hw (m : MaximalSpectrum V) : (f ∘ j) m = pointWeight V d t m :=
    (wg (j m)).symm.trans ((congrArg (pointWeight A d t) (hj m)).trans (wv m))
  have hf : Summable f := (summable_sigma_of_nonneg
    (show ∀ x, 0 ≤ f x from fun x => Real.rpow_nonneg (Nat.cast_nonneg _) _)).2
    ⟨hs, Summable.of_finite⟩
  refine ⟨(hf.comp_injective hi).congr hw, ?_⟩
  calc
    _ = tsum (f ∘ j) := (tsum_congr hw).symm
    _ ≤ tsum f := tsum_comp_le_tsum_of_inj hf (fun x => Real.rpow_nonneg (Nat.cast_nonneg _) _) hi
    _ = _ := by simpa only [tsum_fintype] using hf.tsum_sigma' hs

/-- A finite set of independently chosen component opens with order zero
produces a single nonzero integer open of the whole boundary with order zero. -/
theorem exists_zero_mass_integer_open_of_component_opens (A : Type) [CommRing A]
    [Algebra.FiniteType ℤ A] (d : ℕ)
    (h : ∀ P : minimalPrimes A, ∃ z : ℤ, z ≠ 0 ∧
      (∀ᶠ t in 𝓝[>] (0 : ℝ), Summable (pointWeight (Localization.Away (z : A ⧸ P.1)) d t)) ∧
      Tendsto (normalizedMass (Localization.Away (z : A ⧸ P.1)) d) (𝓝[>] (0 : ℝ)) (𝓝 0)) :
    ∃ n : ℤ, n ≠ 0 ∧ ∀ m : ℤ, n ∣ m →
      (∀ᶠ t in 𝓝[>] (0 : ℝ), Summable (pointWeight (Localization.Away (m : A)) d t)) ∧
      Tendsto (normalizedMass (Localization.Away (m : A)) d) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
  classical
  letI : IsNoetherianRing A := Algebra.FiniteType.isNoetherianRing ℤ A
  letI := (minimalPrimes.finite_of_isNoetherianRing A).fintype
  choose z hnz hs hz using h
  let n := ∏ P, z P
  have hn : n ≠ 0 := Finset.prod_ne_zero_iff.mpr (fun P _ => hnz P)
  have hdvd (P : minimalPrimes A) : z P ∣ n := Finset.dvd_prod_of_mem z (Finset.mem_univ P)
  have cover (m : MaximalSpectrum A) : ∃ P : minimalPrimes A, P.1 ≤ m.asIdeal := by
    obtain ⟨P, hP, hPm⟩ := Ideal.exists_minimalPrimes_le (I := (⊥ : Ideal A)) (J := m.asIdeal) bot_le
    exact ⟨⟨P, hP⟩, hPm⟩
  have hall := Filter.eventually_all.mpr hs
  refine ⟨n, hn, fun m hnm => ?_⟩
  have hb := fun t => integer_open_cover_weight_le A (fun P : minimalPrimes A => P.1) cover z m (fun P => (hdvd P).trans hnm) d t
  refine ⟨hall.mono (fun t ht => (hb t ht).1), ?_⟩
  have hupper : Tendsto (fun t : ℝ => ∑ P, normalizedMass (Localization.Away (z P : A ⧸ P.1)) d t)
      (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    simpa using tendsto_finsetSum (s := Finset.univ) (fun i _ => hz i)
  have hlog : ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 ≤ Real.log (1 / t) := by
    filter_upwards [self_mem_nhdsWithin,
      (eventually_lt_nhds (show (0 : ℝ) < 1 by norm_num)).filter_mono nhdsWithin_le_nhds] with t h0 h1
    exact Real.log_nonneg ((one_le_div (show 0 < t from h0)).mpr h1.le)
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hupper
  · filter_upwards [hlog] with t ht
    exact div_nonneg (tsum_nonneg fun m => Real.rpow_nonneg (Nat.cast_nonneg _) _) ht
  · filter_upwards [hlog, hall] with t ht hst
    unfold normalizedMass
    rw [← Finset.sum_div]
    exact div_le_div_of_nonneg_right (hb t hst).2 ht

end ProfiniteDomain.TwoComponentMass

namespace ProfiniteDomain.TwoComponentMass

open ProfiniteDomain.Decomposition ProfiniteDomain.RealPointMass
open Filter Topology

/-- Raising the real Dirichlet exponent preserves an order-zero estimate
because every finite residue field has at least one element. -/
theorem negligible_of_larger_exponent (A : Type) [CommRing A] [Algebra.FiniteType ℤ A]
    (k D : ℕ) (hk : k ≤ D)
    (hs : ∀ᶠ t in 𝓝[>] (0 : ℝ), Summable (pointWeight A k t))
    (hz : Tendsto (normalizedMass A k) (𝓝[>] (0 : ℝ)) (𝓝 0)) :
    (∀ᶠ t in 𝓝[>] (0 : ℝ), Summable (pointWeight A D t)) ∧
      Tendsto (normalizedMass A D) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
  have hweight (t : ℝ) (m : MaximalSpectrum A) : pointWeight A D t m ≤ pointWeight A k t m := by
    letI : Finite (A ⧸ m.asIdeal) := Arithmetic.finite_closed_residue A m
    have hcard : (1 : ℝ) ≤ (Nat.card (A ⧸ m.asIdeal) : ℝ) := by
      exact_mod_cast (Nat.one_le_iff_ne_zero.mpr (Nat.card_pos (α := A ⧸ m.asIdeal)).ne')
    apply Real.rpow_le_rpow_of_exponent_le hcard
    have hcast : (k : ℝ) ≤ (D : ℝ) := by exact_mod_cast hk
    linarith
  have hsum (t : ℝ) (hst : Summable (pointWeight A k t)) :
      Summable (pointWeight A D t) := Summable.of_nonneg_of_le
    (fun m => Real.rpow_nonneg (Nat.cast_nonneg _) _) (hweight t) hst
  refine ⟨hs.mono hsum, ?_⟩
  have hlog : ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 ≤ Real.log (1 / t) := by
    filter_upwards [self_mem_nhdsWithin,
      (eventually_lt_nhds (show (0 : ℝ) < 1 by norm_num)).filter_mono nhdsWithin_le_nhds] with t h0 h1
    exact Real.log_nonneg ((one_le_div (show 0 < t from h0)).mpr h1.le)
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hz
  · filter_upwards [hlog] with t ht
    exact div_nonneg (tsum_nonneg fun m => Real.rpow_nonneg (Nat.cast_nonneg _) _) ht
  · filter_upwards [hlog, hs] with t ht hst
    exact div_le_div_of_nonneg_right ((hsum t hst).tsum_le_tsum (hweight t) hst) ht

/-- The dimension of a principal open is bounded by that of the original
finite-type integer algebra. -/
theorem dimension_principal_open_le (A : Type) [CommRing A] [Algebra.FiniteType ℤ A]
    (a : A) : ringKrullDim (Localization.Away a) ≤ ringKrullDim A := by
  apply (ringKrullDim_le_iff_isMaximal_height_le _).mpr
  intro I hI
  let m : MaximalSpectrum (Localization.Away a) := ⟨I, hI⟩
  letI : I.IsPrime := hI.isPrime
  let r := (closedPointsLocalizedEquiv A a m).1
  exact (IsLocalization.AtPrime.ringKrullDim_eq_height I (Stalk m)).symm.le.trans
    ((localizedClosedDimension A a m).le.trans
      ((IsLocalization.AtPrime.ringKrullDim_eq_height r.asIdeal (Stalk r)).le.trans
        (Ideal.height_le_ringKrullDim_of_ne_top r.isMaximal.ne_top)))

/-- Every finite-type arithmetic ring of dimension strictly below D has a
single nonzero integer after whose inversion its order-D point mass is zero.
All further integer restrictions work as well. -/
theorem exists_negligible_integer_open_of_dimension_gap (A : Type) [CommRing A]
    [Algebra.FiniteType ℤ A] (D : ℕ) (gap : ringKrullDim A + 1 ≤ (D : WithBot ℕ∞)) :
    ∃ n : ℤ, n ≠ 0 ∧ ∀ m : ℤ, n ∣ m →
      (∀ᶠ t in 𝓝[>] (0 : ℝ), Summable (pointWeight (Localization.Away (m : A)) D t)) ∧
      Tendsto (normalizedMass (Localization.Away (m : A)) D) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
  apply exists_zero_mass_integer_open_of_component_opens A D
  intro P
  let B := A ⧸ P.1
  letI : P.1.IsPrime := P.property.1.1
  letI ftB : Algebra.FiniteType ℤ B :=
    quotient_int_finiteType A P.1 _
  letI : @Algebra.FiniteType ℤ B _ _ (Ring.toIntAlgebra B) := canonical_int_finiteType B _ ftB
  rcases CharP.exists' B with hzero | ⟨p, hprime, hchar⟩
  · letI : CharZero B := hzero
    obtain ⟨z, hz, k, hdim, hs, hm⟩ := ArithmeticGlobalMass.exists_integer_open_negligible_mass B
    let T := Localization.Away (z : B)
    letI ftT : Algebra.FiniteType ℤ T := Algebra.FiniteType.trans (S := B) inferInstance inferInstance
    letI : @Algebra.FiniteType ℤ T _ _ (Ring.toIntAlgebra T) := canonical_int_finiteType T _ ftT
    have hbound : ringKrullDim T ≤ ringKrullDim A :=
      (dimension_principal_open_le B (z : B)).trans (ringKrullDim_quotient_le P.1)
    have hdimle : ((k + 1 : ℕ) : WithBot ℕ∞) + 1 ≤ (D : WithBot ℕ∞) := by
      rw [← hdim]
      exact (add_le_add hbound le_rfl).trans gap
    have hk : k + 2 ≤ D := by exact_mod_cast hdimle
    have hw (t : ℝ) : ArithmeticGlobalMass.pointWeight T k (1 + t) = pointWeight T (k + 2) t := by
      funext m
      unfold ArithmeticGlobalMass.pointWeight pointWeight
      push_cast
      congr 1
      ring
    refine ⟨z, hz, negligible_of_larger_exponent T (k + 2) D hk ?_ ?_⟩
    · filter_upwards [self_mem_nhdsWithin] with t ht
      rw [← hw]
      exact hs t ht
    · apply hm.congr
      intro t
      change tsum (ArithmeticGlobalMass.pointWeight T k (1 + t)) / _ = tsum (pointWeight T (k + 2) t) / _
      rw [hw]
  · letI : CharP B p := hchar
    have hp0 : (p : ℤ) ≠ 0 := by exact_mod_cast hprime.out.ne_zero
    let T := Localization.Away ((p : ℤ) : B)
    let u := closedPointsLocalizedEquiv B ((p : ℤ) : B)
    have hpB : ((p : ℤ) : B) = 0 := by simpa only [Int.cast_natCast] using CharP.cast_eq_zero B p
    letI : IsEmpty (MaximalSpectrum T) := ⟨fun r => (u r).2
      ((congrArg (fun b : B => b ∈ (u r).1.asIdeal) hpB).mpr (u r).1.asIdeal.zero_mem)⟩
    refine ⟨(p : ℤ), hp0, ?_, ?_⟩
    · change ∀ᶠ t in 𝓝[>] (0 : ℝ), Summable (pointWeight T D t)
      refine Filter.Eventually.of_forall fun t => ?_
      have hzero : pointWeight T D t = fun _ => 0 := funext fun x => isEmptyElim x
      rw [hzero]
      exact summable_zero
    · have hmass : normalizedMass T D = fun _ => (0 : ℝ) := by
        funext t
        unfold normalizedMass
        rw [tsum_empty, zero_div]
      change Tendsto (normalizedMass T D) (𝓝[>] (0 : ℝ)) (𝓝 0)
      rw [hmass]
      exact tendsto_const_nhds

end ProfiniteDomain.TwoComponentMass

namespace ProfiniteDomain.Spreading

variable (A Q : Type*) [CommRing A] [CommRing Q] [Algebra A Q]
variable [IsLocalization (Algebra.algebraMapSubmonoid A (nonZeroDivisors ℤ)) Q]

/-- Nonzero integer scalars become units in the generic localization. -/
theorem integer_generic_image_isUnit (z : ℤ) (hz : z ≠ 0) :
    IsUnit (algebraMap A Q (z : A)) :=
  IsLocalization.map_units Q
    (⟨(z : A), ⟨z, mem_nonZeroDivisors_of_ne_zero hz, rfl⟩⟩ :
      Algebra.algebraMapSubmonoid A (nonZeroDivisors ℤ))

/-- The canonical map from one integer open to the generic localization,
viewed as an integer-algebra map. -/
noncomputable def integerOpenToGeneric (z : ℤ) (hz : z ≠ 0) :
    Localization.Away (z : A) →ₐ[ℤ] Q := by
  let L := Localization.Away (z : A)
  let f : L →+* Q := IsLocalization.Away.lift (S := L)
    (g := algebraMap A Q) (z : A) (integer_generic_image_isUnit A Q z hz)
  exact { f with
    commutes' := fun n => DFunLike.congr_fun
      (Subsingleton.elim (f.comp (algebraMap ℤ L)) (algebraMap ℤ Q)) n }

@[simp]
theorem integerOpenToGeneric_algebraMap (z : ℤ) (hz : z ≠ 0) (a : A) :
    integerOpenToGeneric A Q z hz (algebraMap A (Localization.Away (z : A)) a) =
      algebraMap A Q a :=
  IsLocalization.Away.lift_eq (S := Localization.Away (z : A))
    (g := algebraMap A Q) (z : A) (integer_generic_image_isUnit A Q z hz) a

end ProfiniteDomain.Spreading

namespace ProfiniteDomain.Spreading

variable (A T : Type*) [CommRing A] [CommRing T] [Algebra A T]
  [IsLocalization (Algebra.algebraMapSubmonoid A (nonZeroDivisors ℤ)) T]

end ProfiniteDomain.Spreading

namespace ProfiniteDomain.Spreading

end ProfiniteDomain.Spreading

namespace ProfiniteDomain.Spreading

open scoped TensorProduct
end ProfiniteDomain.Spreading

namespace ProfiniteDomain.TwoComponentMass

open NumberField ProfiniteDomain.RealPointMass ProfiniteDomain.Spreading
open OMA.S_mo_361229 Filter Topology

end ProfiniteDomain.TwoComponentMass

namespace ProfiniteDomain.TwoComponentMass

open ProfiniteDomain.RealPointMass Filter Topology

/-- Removing a negligible principal boundary from an order-one ring
retains order one. Positive ambient mass supplies convergence of both
restricted positive sums. -/
theorem mass_one_on_open_of_negligible_boundary (A : Type) [CommRing A] [Algebra.FiniteType ℤ A]
    (a : A) (d : ℕ)
    (hz : Tendsto (normalizedMass (A ⧸ Ideal.span {a}) d) (𝓝[>] (0 : ℝ)) (𝓝 0))
    (ha : Tendsto (normalizedMass A d) (𝓝[>] (0 : ℝ)) (𝓝 1)) :
    Tendsto (normalizedMass (Localization.Away a) d) (𝓝[>] (0 : ℝ)) (𝓝 1) := by
  have h := ha.sub hz
  rw [sub_zero] at h
  apply h.congr'
  filter_upwards [eventually_summable_of_positive_mass A d zero_lt_one ha] with t ht
  let I : Ideal A := Ideal.span {a}
  let j := fun m : MaximalSpectrum (A ⧸ I) => (ArithmeticCoefficientFibers.quotientClosedPointsEquiv A I m).1
  have hj : Function.Injective j := Subtype.val_injective.comp
    (ArithmeticCoefficientFibers.quotientClosedPointsEquiv A I).injective
  have hclosed : Summable (pointWeight (A ⧸ I) d t) := (ht.comp_injective hj).congr <| by
    intro m
    change (Nat.card (A ⧸ (j m).asIdeal) : ℝ) ^ _ = _
    rw [Nat.card_congr (quotientPointResidue A I m).toEquiv]
    rfl
  have hpartition := (principal_boundary_partition A a d t hclosed (open_weight_le A a d t ht).1).2
  change normalizedMass A d t - normalizedMass (A ⧸ I) d t = normalizedMass (Localization.Away a) d t
  linarith

/-- An isomorphism of principal opens transports order one between two
models whenever the complementary boundary masses are negligible. Only
the receiving ring needs an explicit boundary summability hypothesis. -/
theorem mass_one_of_equiv_principal_opens {A B : Type} [CommRing A] [CommRing B]
    [Algebra.FiniteType ℤ A] [Algebra.FiniteType ℤ B] (a : A) (b : B)
    (e : Localization.Away a ≃+* Localization.Away b) (d : ℕ)
    (hA : Tendsto (normalizedMass A d) (𝓝[>] (0 : ℝ)) (𝓝 1))
    (hzA : Tendsto (normalizedMass (A ⧸ Ideal.span {a}) d) (𝓝[>] (0 : ℝ)) (𝓝 0))
    (hsB : ∀ᶠ t in 𝓝[>] (0 : ℝ), Summable (pointWeight (B ⧸ Ideal.span {b}) d t))
    (hzB : Tendsto (normalizedMass (B ⧸ Ideal.span {b}) d) (𝓝[>] (0 : ℝ)) (𝓝 0)) :
    Tendsto (normalizedMass B d) (𝓝[>] (0 : ℝ)) (𝓝 1) := by
  have ho := mass_one_on_open_of_negligible_boundary A a d hzA hA
  rw [normalizedMass_congr e d] at ho
  exact mass_one_of_negligible_boundary B b d hsB hzB ho

end ProfiniteDomain.TwoComponentMass
namespace ProfiniteDomain.TwoComponentMass

open OMA.S_mo_361229 ProfiniteDomain.Decomposition ProfiniteDomain.Components
open ProfiniteDomain.RealPointMass ProfiniteDomain.ArithmeticCoefficientFibers Filter Topology
/-- Combining a principal open with another principal open of the base ring
amounts to inverting the product. -/
noncomputable def twoPrincipalOpenEquiv (A : Type) [CommRing A] (x y : A) :
    Localization.Away (x * y) ≃+* Localization.Away (algebraMap A (Localization.Away x) y) := by
  let B := Localization.Away x
  let C := Localization.Away (algebraMap A B y)
  letI : IsLocalization.Away (x * y) C := IsLocalization.Away.mul' B C x y
  exact (IsLocalization.algEquiv (Submonoid.powers (x*y)) _ C).toRingEquiv

noncomputable def principalIntegerOpenEquiv (A : Type) [CommRing A] (x : A) (w : ℤ) :
    Localization.Away (x * (w : A)) ≃+* Localization.Away (w : Localization.Away x) := by
  let B := Localization.Away x
  let C := Localization.Away (w : B)
  letI : IsLocalization.Away (algebraMap A B (w : A)) C := by
    rw [map_intCast]
    infer_instance
  letI : IsLocalization.Away (x * (w : A)) C := IsLocalization.Away.mul' B C x (w : A)
  exact (IsLocalization.algEquiv (Submonoid.powers (x * (w : A))) _ C).toRingEquiv
end ProfiniteDomain.TwoComponentMass
end
-- Localize both rings at a common integer to make both boundaries negligible.
open Filter Topology
namespace ProfiniteDomain.TwoComponentMass
open ProfiniteDomain.RealPointMass ProfiniteDomain.FiniteProductMass

private noncomputable def cutEquiv (A : Type) [CommRing A] (x : A) (w : ℤ) :
    (Localization.Away (w : A) ⧸ Ideal.span {algebraMap A (Localization.Away (w : A)) x}) ≃+*
      Localization.Away (w : (A ⧸ Ideal.span {x})) := by
  let I := Ideal.span {x}
  let S := Localization.Away (w : A)
  have hi : Ideal.span {algebraMap A S x} = I.map (algebraMap A S) := by
    simp [I, Ideal.map_span]
  rw [hi]
  haveI hl : IsLocalization (Algebra.algebraMapSubmonoid (A ⧸ I) (Submonoid.powers (w : A)))
      (S ⧸ I.map (algebraMap A S)) := inferInstance
  rw [Algebra.algebraMapSubmonoid_powers, map_intCast] at hl
  exact (IsLocalization.algEquiv (Submonoid.powers (w : A ⧸ I))
    (S ⧸ I.map (algebraMap A S)) (Localization.Away (w : A ⧸ I))).toRingEquiv

private theorem boundary (A : Type) [CommRing A] [IsDomain A] [Algebra.FiniteType ℤ A]
    (D : ℕ) (hD : ringKrullDim A = D) (x : A) (hx : x ≠ 0) :
    ∃ n : ℤ, n ≠ 0 ∧ ∀ w : ℤ, n ∣ w →
      let S := Localization.Away (w : A)
      let T := S ⧸ Ideal.span {algebraMap A S x}
      (∀ᶠ t in 𝓝[>] (0 : ℝ), Summable (pointWeight T D t)) ∧
      Tendsto (normalizedMass T D) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
  let ft0 : Algebra.FiniteType ℤ (A ⧸ Ideal.span {x}) := Algebra.FiniteType.trans (S := A) inferInstance inferInstance
  let : @Algebra.FiniteType ℤ (A ⧸ Ideal.span {x}) _ _ (Ring.toIntAlgebra (A ⧸ Ideal.span {x})) := by
    exact (Subsingleton.elim (inferInstance : Algebra ℤ (A ⧸ Ideal.span {x})) (Ring.toIntAlgebra (A ⧸ Ideal.span {x}))) ▸ ft0
  have gap := ringKrullDim_quotient_succ_le_of_nonZeroDivisor
    (mem_nonZeroDivisors_of_ne_zero hx)
  obtain ⟨n, hn, h⟩ := exists_negligible_integer_open_of_dimension_gap
    (A ⧸ Ideal.span {x}) D (gap.trans hD.le)
  refine ⟨n, hn, ?_⟩
  intro w hw S T
  obtain ⟨hs, hz⟩ := h w hw
  let e := cutEquiv A x w
  refine ⟨?_, ?_⟩
  · filter_upwards [hs] with t ht
    apply (ht.comp_injective (closedEquiv e).injective).congr
    intro m
    simp only [Function.comp_apply, pointWeight]
    rw [Nat.card_congr (Ideal.quotientEquiv m.asIdeal (closedEquiv e m).asIdeal e rfl).toEquiv]
  · rw [normalizedMass_congr e D]
    exact hz

private noncomputable def switchOpen (A : Type) [CommRing A] (x : A) (w : ℤ) :
    Localization.Away (algebraMap A (Localization.Away (w : A)) x) ≃+*
      Localization.Away (w : Localization.Away x) := by
  have h := twoPrincipalOpenEquiv A (w : A) x
  rw [mul_comm] at h
  exact h.symm.trans (principalIntegerOpenEquiv A x w)

end ProfiniteDomain.TwoComponentMass
open ProfiniteDomain.TwoComponentMass
theorem OMA.solution : OMA.R_mo_361229_R1_H3_R1_H1_R1.H3 := by
  intro B A _ _ _ _ _ _ D hB hA b a hb ha e h
  obtain ⟨u, hu, ub⟩ := boundary B D hB b hb
  obtain ⟨v, hv, va⟩ := boundary A D hA a ha
  let w := u * v
  have hw : w ≠ 0 := mul_ne_zero hu hv
  have eb := ub w (dvd_mul_right u v)
  have ea := va w (dvd_mul_left v u)
  let ew : Localization.Away (w : Localization.Away b) ≃+* Localization.Away (w : Localization.Away a) :=
    IsLocalization.ringEquivOfRingEquiv _ _ e (M := Submonoid.powers (w : Localization.Away b))
      (T := Submonoid.powers (w : Localization.Away a)) (by simp [Submonoid.map_powers])
  let ft1 : Algebra.FiniteType ℤ (Localization.Away (w : B)) := Algebra.FiniteType.trans (S := B) inferInstance inferInstance
  let : @Algebra.FiniteType ℤ (Localization.Away (w : B)) _ _ (Ring.toIntAlgebra (Localization.Away (w : B))) := by
    exact (Subsingleton.elim (inferInstance : Algebra ℤ (Localization.Away (w : B))) (Ring.toIntAlgebra (Localization.Away (w : B)))) ▸ ft1
  let ft2 : Algebra.FiniteType ℤ (Localization.Away (w : A)) := Algebra.FiniteType.trans (S := A) inferInstance inferInstance
  let : @Algebra.FiniteType ℤ (Localization.Away (w : A)) _ _ (Ring.toIntAlgebra (Localization.Away (w : A))) := by
    exact (Subsingleton.elim (inferInstance : Algebra ℤ (Localization.Away (w : A))) (Ring.toIntAlgebra (Localization.Away (w : A)))) ▸ ft2
  refine ⟨w, hw, ?_⟩
  exact mass_one_of_equiv_principal_opens _ _
    (((switchOpen B b w).trans ew).trans (switchOpen A a w).symm) D (h w hw) eb.2 ea.1 ea.2
