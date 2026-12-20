import OMAStatements.S_mo_436946
import Mathlib.Analysis.Normed.Field.Instances
import Mathlib.Analysis.Normed.Module.Completion
import Mathlib.Analysis.Normed.Unbundled.SpectralNorm
import Mathlib.NumberTheory.Padics.PadicIntegers
import Mathlib.RingTheory.AlgebraicIndependent.TranscendenceBasis
import Mathlib.RingTheory.PowerSeries.Inverse
open OMA.S_mo_436946 (IsHuberRing)

namespace Mathoverflow436946

/-- In a topological commutative ring `A`, `A₀` is an open ring of definition with ideal of
definition `I` if `A` is a topological ring, `A₀` is open in `A`, and the subspace topology on
`A₀` is the `I`-adic topology (without yet requiring `I` to be finitely generated). -/
def IsRingOfDefinitionWithIdeal (A : Type*) [CommRing A] [τ : TopologicalSpace A]
    (A₀ : Subring A) (I : Ideal A₀) : Prop :=
  IsTopologicalRing A ∧ IsOpen (A₀ : Set A) ∧ @IsAdic A₀ _ (τ.induced A₀.subtype) I

/-- A topological commutative ring `A` is a Tate ring if it is a Huber ring containing a
topologically nilpotent unit (a pseudo-uniformizer). -/
def IsTateRing (A : Type*) [CommRing A] [TopologicalSpace A] : Prop :=
  IsHuberRing A ∧ ∃ u : Aˣ, IsTopologicallyNilpotent (u : A)

/-- A topological commutative ring `A` is linearly adic if it has an open subring `A₀` carrying
the `I`-adic topology for some (not necessarily finitely generated) ideal `I` of `A₀`. -/
def IsLinearlyAdicRing (A : Type*) [CommRing A] [τ : TopologicalSpace A] : Prop :=
  IsTopologicalRing A ∧
    ∃ (A₀ : Subring A) (I : Ideal A₀),
      IsOpen (A₀ : Set A) ∧ @IsAdic A₀ _ (τ.induced A₀.subtype) I

/-- A uniform structure `u` on a commutative ring `A` defines a complete separated Huber ring
(following the convention of Huber and Scholze-Weinstein that complete Huber rings are both
complete and Hausdorff) if `u` is a complete Hausdorff additive-group uniformity whose topology
makes `A` a Huber ring. -/
def IsCompleteHuberUniformity {A : Type*} [CommRing A] (u : UniformSpace A) : Prop :=
  @IsUniformAddGroup A u _ ∧
    @CompleteSpace A u ∧
    @T2Space A u.toTopologicalSpace ∧
    @IsHuberRing A _ u.toTopologicalSpace

/-- A uniform structure `u` on a commutative ring `A` defines a complete separated linearly adic
ring if `u` is a complete Hausdorff additive-group uniformity whose topology makes `A` linearly
adic. -/
def IsCompleteLinearlyAdicUniformity {A : Type*} [CommRing A] (u : UniformSpace A) : Prop :=
  @IsUniformAddGroup A u _ ∧
    @CompleteSpace A u ∧
    @T2Space A u.toTopologicalSpace ∧
    @IsLinearlyAdicRing A _ u.toTopologicalSpace

/-! ### Section 1. General Huber Topology, Localization, and Automatic Tate Reduction -/

private def idealImage {A : Type*} [CommRing A] (A₀ : Subring A) (J : Ideal A₀) : Set A :=
  Subtype.val '' (J : Set A₀)

private def scaledSubring {A : Type*} [CommRing A] (A₀ : Subring A) (π : A) (m : ℕ) : Set A :=
  {a : A | ∃ y ∈ A₀, a = π ^ m * y}

private lemma scaledSubring_zero {A : Type*} [CommRing A] (A₀ : Subring A) (π : A) :
    scaledSubring A₀ π 0 = (A₀ : Set A) := by
  ext a
  simp [scaledSubring]

private lemma zero_mem_scaledSubring {A : Type*} [CommRing A] (A₀ : Subring A) (π : A) (m : ℕ) :
    (0 : A) ∈ scaledSubring A₀ π m :=
  ⟨0, A₀.zero_mem, by simp⟩

private lemma add_mem_scaledSubring {A : Type*} [CommRing A] {A₀ : Subring A} {π : A} {m : ℕ}
    {a b : A} (ha : a ∈ scaledSubring A₀ π m) (hb : b ∈ scaledSubring A₀ π m) :
    a + b ∈ scaledSubring A₀ π m := by
  rcases ha with ⟨x, hx, rfl⟩
  rcases hb with ⟨y, hy, rfl⟩
  exact ⟨x + y, A₀.add_mem hx hy, (mul_add (π ^ m) x y).symm⟩

private lemma neg_mem_scaledSubring {A : Type*} [CommRing A] {A₀ : Subring A} {π : A} {m : ℕ}
    {a : A} (ha : a ∈ scaledSubring A₀ π m) : -a ∈ scaledSubring A₀ π m := by
  rcases ha with ⟨x, hx, rfl⟩
  exact ⟨-x, A₀.neg_mem hx, (mul_neg (π ^ m) x).symm⟩

private lemma sub_mem_scaledSubring {A : Type*} [CommRing A] {A₀ : Subring A} {π : A} {m : ℕ}
    {a b : A} (ha : a ∈ scaledSubring A₀ π m) (hb : b ∈ scaledSubring A₀ π m) :
    a - b ∈ scaledSubring A₀ π m := by
  rw [sub_eq_add_neg]
  exact add_mem_scaledSubring ha (neg_mem_scaledSubring hb)

private lemma scaledSubring_anti {A : Type*} [CommRing A] {A₀ : Subring A} {π : A}
    (hπ : π ∈ A₀) {m n : ℕ} (hmn : m ≤ n) :
    scaledSubring A₀ π n ⊆ scaledSubring A₀ π m := by
  rintro a ⟨y, hy, rfl⟩
  refine ⟨π ^ (n - m) * y, A₀.mul_mem (A₀.pow_mem hπ _) hy, ?_⟩
  rw [← mul_assoc, ← pow_add, Nat.add_sub_of_le hmn]

private lemma pow_mem_scaledSubring {A : Type*} [CommRing A] {A₀ : Subring A} {π : A} (m : ℕ) :
    π ^ m ∈ scaledSubring A₀ π m :=
  ⟨1, A₀.one_mem, (mul_one _).symm⟩

private lemma span_singleton_pow_image {A : Type*} [CommRing A] (A₀ : Subring A) (x : A₀)
    (m : ℕ) :
    idealImage A₀ ((Ideal.span ({x} : Set A₀)) ^ m) = scaledSubring A₀ (x : A) m := by
  rw [Ideal.span_singleton_pow]
  ext a
  constructor
  · rintro ⟨z, hz, rfl⟩
    rcases Ideal.mem_span_singleton.mp hz with ⟨y, rfl⟩
    exact ⟨(y : A), y.2, rfl⟩
  · rintro ⟨y, hy, rfl⟩
    refine ⟨x ^ m * ⟨y, hy⟩, Ideal.mem_span_singleton.mpr ⟨⟨y, hy⟩, rfl⟩, rfl⟩

private lemma idealImage_pow_isOpen {A : Type*} [CommRing A] [τ : TopologicalSpace A]
    {A₀ : Subring A} {I : Ideal A₀} (h : IsRingOfDefinitionWithIdeal A A₀ I) (m : ℕ) :
    IsOpen (idealImage A₀ (I ^ m)) := by
  rcases h with ⟨hTR, hOpen, hAdic⟩
  have hSubOpen :
      @IsOpen A₀ (τ.induced A₀.subtype) (((I ^ m : Ideal A₀) : Set A₀)) := by
    have _ : IsTopologicalRing A := hTR
    let _ : TopologicalSpace A₀ := τ.induced A₀.subtype
    have _ : IsTopologicalRing A₀ := Subring.instIsTopologicalRing A₀
    exact (isAdic_iff.mp hAdic).1 m
  rw [isOpen_induced_iff] at hSubOpen
  rcases hSubOpen with ⟨V, hV, hpre⟩
  have heq : idealImage A₀ (I ^ m) = V ∩ (A₀ : Set A) := by
    ext a
    constructor
    · rintro ⟨z, hz, rfl⟩
      have hzV : z ∈ A₀.subtype ⁻¹' V := hpre.symm ▸ hz
      exact ⟨hzV, z.2⟩
    · rintro ⟨haV, haA⟩
      have hz : (⟨a, haA⟩ : A₀) ∈ ((I ^ m : Ideal A₀) : Set A₀) := hpre ▸ haV
      exact ⟨⟨a, haA⟩, hz, rfl⟩
  rw [heq]
  exact hV.inter hOpen

private lemma idealImage_pow_basis {A : Type*} [CommRing A] [τ : TopologicalSpace A]
    {A₀ : Subring A} {I : Ideal A₀} (h : IsRingOfDefinitionWithIdeal A A₀ I)
    {U : Set A} (hU : U ∈ nhds (0 : A)) :
    ∃ m : ℕ, idealImage A₀ (I ^ m) ⊆ U := by
  rcases h with ⟨hTR, _, hAdic⟩
  have _ : IsTopologicalRing A := hTR
  let _ : TopologicalSpace A₀ := τ.induced A₀.subtype
  have _ : IsTopologicalRing A₀ := Subring.instIsTopologicalRing A₀
  have hpre : A₀.subtype ⁻¹' U ∈ nhds (0 : A₀) :=
    continuous_induced_dom.continuousAt.preimage_mem_nhds (by simpa using hU)
  rcases (isAdic_iff.mp hAdic).2 _ hpre with ⟨m, hm⟩
  refine ⟨m, ?_⟩
  rintro a ⟨z, hz, rfl⟩
  exact hm hz

private lemma isRingOfDefinition_of_open_basis {A : Type*} [CommRing A] [τ : TopologicalSpace A]
    [IsTopologicalRing A] (A₀ : Subring A) (I : Ideal A₀)
    (hOpen : ∀ m : ℕ, IsOpen (idealImage A₀ (I ^ m)))
    (hBasis : ∀ U ∈ nhds (0 : A), ∃ m : ℕ, idealImage A₀ (I ^ m) ⊆ U) :
    IsRingOfDefinitionWithIdeal A A₀ I := by
  have hA₀ : IsOpen (A₀ : Set A) := by
    have heq : idealImage A₀ (I ^ 0) = (A₀ : Set A) := by
      ext a
      constructor
      · rintro ⟨z, _, rfl⟩; exact z.2
      · intro ha; exact ⟨⟨a, ha⟩, by simp [Ideal.one_eq_top], rfl⟩
    exact heq ▸ hOpen 0
  refine ⟨inferInstance, hA₀, ?_⟩
  let _ : TopologicalSpace A₀ := τ.induced A₀.subtype
  have _ : IsTopologicalRing A₀ := Subring.instIsTopologicalRing A₀
  rw [isAdic_iff]
  refine ⟨fun m => ?_, fun s hs => ?_⟩
  · rw [isOpen_induced_iff]
    refine ⟨idealImage A₀ (I ^ m), hOpen m, ?_⟩
    ext z
    constructor
    · rintro ⟨w, hw, hwz⟩
      have hzw : w = z := Subtype.ext hwz
      exact hzw ▸ hw
    · intro hz
      exact ⟨z, hz, rfl⟩
  · rw [nhds_induced, Filter.mem_comap] at hs
    rcases hs with ⟨U, hU, hUs⟩
    rcases hBasis U hU with ⟨m, hm⟩
    refine ⟨m, fun z hz => hUs (hm ⟨z, hz, rfl⟩)⟩

private lemma isHuberRing_of_isRingOfDefinition {A : Type*} [CommRing A] [TopologicalSpace A]
    {A₀ : Subring A} {I : Ideal A₀} (h : IsRingOfDefinitionWithIdeal A A₀ I) (hFG : I.FG) :
    IsHuberRing A :=
  ⟨h.1, A₀, I, h.2.1, hFG, h.2.2⟩

private lemma isLinearlyAdic_of_isHuber {A : Type*} [CommRing A] [TopologicalSpace A]
    (h : IsHuberRing A) : IsLinearlyAdicRing A := by
  rcases h with ⟨hTR, A₀, I, hOpen, _, hAdic⟩
  exact ⟨hTR, A₀, I, hOpen, hAdic⟩

private lemma isCompleteLinearlyAdic_of_isCompleteHuber {A : Type*} [CommRing A]
    {u : UniformSpace A} (h : IsCompleteHuberUniformity u) :
    IsCompleteLinearlyAdicUniformity u :=
  ⟨h.1, h.2.1, h.2.2.1, @isLinearlyAdic_of_isHuber A _ u.toTopologicalSpace h.2.2.2⟩

/-- **Localization Lemma for Unit-Adic Rings of Definition.** If `A₀` is an open subring of a
topological commutative ring `A` carrying the principal `(x)`-adic topology for an element
`x ∈ A₀` that becomes a unit in `A`, then `A = A₀[x⁻¹]`: every `a ∈ A` satisfies `x ^ m * a ∈ A₀`
for some `m : ℕ`. -/
theorem unit_adic_ringOfDefinition_localization {A : Type*} [CommRing A] [TopologicalSpace A]
    {A₀ : Subring A} {x : A₀}
    (hDef : IsRingOfDefinitionWithIdeal A A₀ (Ideal.span ({x} : Set A₀)))
    (_hx : IsUnit (x : A)) (a : A) :
    ∃ m : ℕ, (x : A) ^ m * a ∈ A₀ := by
  have _ : IsTopologicalRing A := hDef.1
  have hmul : Continuous fun z : A => a * z := continuous_const.mul continuous_id
  have hpre : (fun z : A => a * z) ⁻¹' (A₀ : Set A) ∈ nhds (0 : A) :=
    hmul.continuousAt.preimage_mem_nhds
      (by simpa using hDef.2.1.mem_nhds A₀.zero_mem)
  rcases idealImage_pow_basis hDef hpre with ⟨m, hm⟩
  refine ⟨m, ?_⟩
  rw [mul_comm]
  apply hm
  rw [span_singleton_pow_image]
  exact pow_mem_scaledSubring m

/-- **Automatic Tate Reduction.** Let `K` be a nontrivially normed field, `A` a topological
commutative `K`-algebra with continuous `algebraMap K A`, `A₀` an open subring of `A` carrying
the `I`-adic topology for any ideal `I` (finitely generated or not), and `ϖ ∈ K` an element with
`0 < ‖ϖ‖ < 1`. Then there exists `k ≥ 1` such that `π = algebraMap K A (ϖ ^ k)` lies in `I` (hence
in `A₀`), the scaled subrings `π ^ m A₀` are open and form a neighborhood basis of `0` in `A`,
`A₀` carries the principal `(π)`-adic topology, `A = A₀[π⁻¹]`, and `A` is in fact a Tate ring. -/
theorem huber_automatic_tate_reduction {K A : Type*} [NontriviallyNormedField K] [CommRing A]
    [Algebra K A] [τ : TopologicalSpace A] {A₀ : Subring A} {I : Ideal A₀}
    (hDef : IsRingOfDefinitionWithIdeal A A₀ I)
    (hCont : Continuous (algebraMap K A)) {ϖ : K} (hϖ0 : 0 < ‖ϖ‖) (hϖ1 : ‖ϖ‖ < 1) :
    ∃ (k : ℕ) (hπA : algebraMap K A (ϖ ^ k) ∈ A₀),
      1 ≤ k ∧
      (⟨algebraMap K A (ϖ ^ k), hπA⟩ : A₀) ∈ I ∧
      (∀ m : ℕ, IsOpen {a : A | ∃ y ∈ A₀, a = algebraMap K A (ϖ ^ k) ^ m * y}) ∧
      (∀ U ∈ nhds (0 : A),
        ∃ m : ℕ, {a : A | ∃ y ∈ A₀, a = algebraMap K A (ϖ ^ k) ^ m * y} ⊆ U) ∧
      IsRingOfDefinitionWithIdeal A A₀
        (Ideal.span ({(⟨algebraMap K A (ϖ ^ k), hπA⟩ : A₀)} : Set A₀)) ∧
      (∀ a : A, ∃ m : ℕ, algebraMap K A (ϖ ^ k) ^ m * a ∈ A₀) ∧
      IsTateRing A := by
  have _ : IsTopologicalRing A := hDef.1
  have hϖ_ne : ϖ ≠ 0 := norm_pos_iff.mp hϖ0
  have htend : Filter.Tendsto (fun n : ℕ => algebraMap K A (ϖ ^ n)) Filter.atTop (nhds 0) := by
    have h0 : Filter.Tendsto (fun n : ℕ => ϖ ^ n) Filter.atTop (nhds 0) :=
      tendsto_pow_atTop_nhds_zero_of_norm_lt_one hϖ1
    have hc := (hCont.tendsto 0).comp h0
    rwa [map_zero] at hc
  have hI1 : idealImage A₀ (I ^ 1) ∈ nhds (0 : A) :=
    (idealImage_pow_isOpen hDef 1).mem_nhds ⟨0, (I ^ 1).zero_mem, rfl⟩
  rcases Filter.eventually_atTop.mp (htend.eventually hI1) with ⟨N, hN⟩
  let k : ℕ := max N 1
  have hk1 : 1 ≤ k := le_max_right N 1
  rcases hN k (le_max_left N 1) with ⟨π₀, hπ₀I1, hπ₀eq⟩
  rw [pow_one] at hπ₀I1
  let π : A := algebraMap K A (ϖ ^ k)
  have hπ₀val : (π₀ : A) = π := hπ₀eq
  have hπA : π ∈ A₀ := hπ₀val ▸ π₀.2
  have hπ₀_eq : (⟨π, hπA⟩ : A₀) = π₀ := Subtype.ext hπ₀val.symm
  have hπI : (⟨π, hπA⟩ : A₀) ∈ I := hπ₀_eq.symm ▸ hπ₀I1
  let πinv : A := algebraMap K A ((ϖ ^ k)⁻¹)
  have hπ_inv : πinv * π = 1 := by
    rw [← map_mul, inv_mul_cancel₀ (pow_ne_zero k hϖ_ne), map_one]
  have hπ_inv' : π * πinv = 1 := mul_comm πinv π ▸ hπ_inv
  have hScOpen : ∀ m : ℕ, IsOpen (scaledSubring A₀ π m) := fun m => by
    have heq : scaledSubring A₀ π m = (fun z : A => πinv ^ m * z) ⁻¹' (A₀ : Set A) := by
      ext z
      constructor
      · rintro ⟨y, hy, rfl⟩
        change πinv ^ m * (π ^ m * y) ∈ A₀
        rwa [← mul_assoc, ← mul_pow, hπ_inv, one_pow, one_mul]
      · intro hz
        refine ⟨πinv ^ m * z, hz, ?_⟩
        rw [← mul_assoc, ← mul_pow, hπ_inv', one_pow, one_mul]
    rw [heq]
    exact hDef.2.1.preimage (continuous_const.mul continuous_id)
  have hpreInv : (fun z : A => πinv * z) ⁻¹' (A₀ : Set A) ∈ nhds (0 : A) :=
    (continuous_const.mul continuous_id).continuousAt.preimage_mem_nhds
      (by simpa using hDef.2.1.mem_nhds A₀.zero_mem)
  rcases idealImage_pow_basis hDef hpreInv with ⟨d, hd⟩
  have hId_sub : ∀ m : ℕ, idealImage A₀ (I ^ (d * m)) ⊆ scaledSubring A₀ π m := by
    intro m
    induction m with
    | zero =>
      rw [scaledSubring_zero]
      rintro a ⟨z, _, rfl⟩
      exact z.2
    | succ m ih =>
      rintro a ⟨z, hz, rfl⟩
      have hpow : I ^ (d * (m + 1)) = I ^ d * I ^ (d * m) := by
        rw [← pow_add]; congr 1; ring
      rw [hpow] at hz
      refine Submodule.mul_induction_on hz (fun r hr s hs => ?_) (fun x y hx hy => ?_)
      · have hr' : πinv * (r : A) ∈ A₀ := hd ⟨r, hr, rfl⟩
        rcases ih ⟨s, hs, rfl⟩ with ⟨y, hy, hsy⟩
        refine ⟨(πinv * (r : A)) * y, A₀.mul_mem hr' hy, ?_⟩
        change (r : A) * (s : A) = π ^ (m + 1) * ((πinv * (r : A)) * y)
        rw [hsy, pow_succ']
        calc (r : A) * (π ^ m * y)
            = 1 * (r : A) * (π ^ m * y) := by ring
          _ = (π * πinv) * (r : A) * (π ^ m * y) := by rw [hπ_inv']
          _ = π * π ^ m * (πinv * (r : A) * y) := by ring
      · exact add_mem_scaledSubring hx hy
  have hScBasis : ∀ U ∈ nhds (0 : A), ∃ m : ℕ, scaledSubring A₀ π m ⊆ U := by
    intro U hU
    rcases idealImage_pow_basis hDef hU with ⟨n, hn⟩
    refine ⟨n, fun a ha => hn ?_⟩
    rcases ha with ⟨y, hy, rfl⟩
    exact ⟨(⟨π, hπA⟩ : A₀) ^ n * ⟨y, hy⟩,
      (I ^ n).mul_mem_right ⟨y, hy⟩ (Ideal.pow_mem_pow hπI n), rfl⟩
  let x₀ : A₀ := ⟨π, hπA⟩
  have hPrincDef : IsRingOfDefinitionWithIdeal A A₀ (Ideal.span ({x₀} : Set A₀)) :=
    isRingOfDefinition_of_open_basis A₀ (Ideal.span ({x₀} : Set A₀))
      (fun m => by rw [span_singleton_pow_image]; exact hScOpen m)
      (fun U hU => by
        rcases hScBasis U hU with ⟨m, hm⟩
        exact ⟨m, by rwa [span_singleton_pow_image]⟩)
  let uπ : Aˣ := ⟨π, πinv, hπ_inv', hπ_inv⟩
  have hLoc : ∀ a : A, ∃ m : ℕ, π ^ m * a ∈ A₀ :=
    unit_adic_ringOfDefinition_localization hPrincDef uπ.isUnit
  have hNilp : IsTopologicallyNilpotent (uπ : A) := by
    rw [IsTopologicallyNilpotent, Filter.tendsto_atTop']
    intro U hU
    rcases hScBasis U hU with ⟨m, hm⟩
    exact ⟨m, fun n hn => hm (scaledSubring_anti hπA hn (pow_mem_scaledSubring n))⟩
  have hTate : IsTateRing A :=
    ⟨isHuberRing_of_isRingOfDefinition hPrincDef (Submodule.fg_span_singleton x₀), uπ, hNilp⟩
  have _ := hId_sub
  exact ⟨k, hπA, hk1, hπI, hScOpen, hScBasis, hPrincDef, hLoc, hTate⟩

private lemma exists_norm_pos_lt_one (K : Type*) [NontriviallyNormedField K] :
    ∃ ϖ : K, 0 < ‖ϖ‖ ∧ ‖ϖ‖ < 1 := by
  rcases NormedField.exists_one_lt_norm K with ⟨x, hx⟩
  have hxpos : 0 < ‖x‖ := lt_trans zero_lt_one hx
  refine ⟨x⁻¹, ?_, ?_⟩
  · rw [norm_inv]; exact inv_pos.mpr hxpos
  · rw [norm_inv]; exact inv_lt_one_of_one_lt₀ hx

/-! ### Section 2. Automatic Continuity, Nested-Coset Baire Lemma, and Main Impossibility -/

private lemma seq_tendsto_of_scaledSubring_cauchy {A : Type*} [CommRing A]
    [u : UniformSpace A] [IsUniformAddGroup A] [CompleteSpace A]
    {A₀ : Subring A} {π : A}
    (hBasis : ∀ U ∈ nhds (0 : A), ∃ m : ℕ, scaledSubring A₀ π m ⊆ U)
    {s : ℕ → A}
    (hs : ∀ m : ℕ, ∃ N : ℕ, ∀ i ≥ N, ∀ j ≥ N, s i - s j ∈ scaledSubring A₀ π m) :
    ∃ a : A, Filter.Tendsto s Filter.atTop (nhds a) := by
  have hcauchy : CauchySeq s := by
    rw [CauchySeq, cauchy_map_iff]
    refine ⟨Filter.atTop_neBot, fun E hE => ?_⟩
    rw [uniformity_eq_comap_nhds_zero A] at hE
    rcases Filter.mem_comap.mp hE with ⟨U, hU, hUE⟩
    rcases hBasis U hU with ⟨m, hm⟩
    rcases hs m with ⟨N, hN⟩
    exact Filter.mem_prod_self_iff.mpr
      ⟨Set.Ici N, Filter.mem_atTop N, fun ij hij => hUE (hm (hN ij.2 hij.2 ij.1 hij.1))⟩
  exact cauchySeq_tendsto_of_complete hcauchy

private lemma scaledSubring_isClosed {A : Type*} [CommRing A] [TopologicalSpace A]
    [IsTopologicalAddGroup A] {A₀ : Subring A} {π : A} {m : ℕ}
    (hOpen : IsOpen (scaledSubring A₀ π m)) :
    IsClosed (scaledSubring A₀ π m) := by
  let G : AddSubgroup A :=
    { carrier := scaledSubring A₀ π m
      add_mem' := add_mem_scaledSubring
      zero_mem' := zero_mem_scaledSubring A₀ π m
      neg_mem' := neg_mem_scaledSubring }
  exact G.isClosed_of_isOpen hOpen

private lemma series_converges_in_A₀ {A : Type*} [CommRing A]
    [u : UniformSpace A] [IsTopologicalRing A] [IsUniformAddGroup A] [CompleteSpace A]
    {A₀ : Subring A} {π : A} (hπA : π ∈ A₀)
    (hOpen : ∀ m : ℕ, IsOpen (scaledSubring A₀ π m))
    (hBasis : ∀ U ∈ nhds (0 : A), ∃ m : ℕ, scaledSubring A₀ π m ⊆ U)
    (b : ℕ → A) (hb : ∀ j : ℕ, b j ∈ A₀) :
    ∃ w ∈ A₀,
      Filter.Tendsto (fun N : ℕ => ∑ j ∈ Finset.range N, π ^ j * b j)
        Filter.atTop (nhds w) := by
  let s : ℕ → A := fun N => ∑ j ∈ Finset.range N, π ^ j * b j
  have hdiff : ∀ N M : ℕ, N ≤ M → s M - s N ∈ scaledSubring A₀ π N := by
    intro N M hNM
    induction hNM with
    | refl =>
      rw [sub_self]
      exact zero_mem_scaledSubring A₀ π N
    | @step M hNM ih =>
      have hstep : s (M + 1) - s N = (s M - s N) + π ^ M * b M := by
        simp only [s, Finset.sum_range_succ]
        ring
      rw [hstep]
      exact add_mem_scaledSubring ih
        (scaledSubring_anti hπA hNM ⟨b M, hb M, rfl⟩)
  have hcauchy : ∀ m : ℕ, ∃ N : ℕ, ∀ i ≥ N, ∀ j ≥ N, s i - s j ∈ scaledSubring A₀ π m := by
    intro m
    refine ⟨m, fun i hi j hj => ?_⟩
    rcases le_total j i with hji | hij
    · exact scaledSubring_anti hπA hj (hdiff j i hji)
    · have h1 : s j - s i ∈ scaledSubring A₀ π m :=
        scaledSubring_anti hπA hi (hdiff i j hij)
      simpa using neg_mem_scaledSubring h1
  rcases seq_tendsto_of_scaledSubring_cauchy hBasis hcauchy with ⟨w, hw⟩
  have hA₀_closed : IsClosed (A₀ : Set A) := by
    rw [← scaledSubring_zero A₀ π]
    exact scaledSubring_isClosed (hOpen 0)
  have hs_mem : ∀ N : ℕ, s N ∈ (A₀ : Set A) := fun N =>
    A₀.sum_mem fun j _ => A₀.mul_mem (A₀.pow_mem hπA j) (hb j)
  exact ⟨w, hA₀_closed.mem_of_tendsto hw (Filter.Eventually.of_forall hs_mem), hw⟩

private lemma isUnit_one_sub_pi_mul {A : Type*} [CommRing A]
    [u : UniformSpace A] [IsTopologicalRing A] [IsUniformAddGroup A]
    [CompleteSpace A] [T2Space A]
    {A₀ : Subring A} {π : A} (hπA : π ∈ A₀)
    (hOpen : ∀ m : ℕ, IsOpen (scaledSubring A₀ π m))
    (hBasis : ∀ U ∈ nhds (0 : A), ∃ m : ℕ, scaledSubring A₀ π m ⊆ U)
    {a : A} (ha : a ∈ A₀) :
    IsUnit (1 - π * a) := by
  rcases series_converges_in_A₀ hπA hOpen hBasis (fun j => a ^ j) (fun j => A₀.pow_mem ha j)
    with ⟨w, _, hw⟩
  have hgeom : ∀ N : ℕ,
      (1 - π * a) * (∑ j ∈ Finset.range N, π ^ j * a ^ j) = 1 - π ^ N * a ^ N := by
    intro N
    induction N with
    | zero => simp
    | succ N ih =>
      rw [Finset.sum_range_succ, mul_add, ih]
      ring
  have hrem : Filter.Tendsto (fun N : ℕ => π ^ N * a ^ N) Filter.atTop (nhds 0) := by
    rw [Filter.tendsto_atTop']
    intro U hU
    rcases hBasis U hU with ⟨m, hm⟩
    exact ⟨m, fun N hN => hm (scaledSubring_anti hπA hN ⟨a ^ N, A₀.pow_mem ha N, rfl⟩)⟩
  have h1 : Filter.Tendsto
      (fun N : ℕ => (1 - π * a) * (∑ j ∈ Finset.range N, π ^ j * a ^ j))
      Filter.atTop (nhds 1) := by
    simpa [hgeom] using tendsto_const_nhds.sub hrem
  have h2 : Filter.Tendsto
      (fun N : ℕ => (1 - π * a) * (∑ j ∈ Finset.range N, π ^ j * a ^ j))
      Filter.atTop (nhds ((1 - π * a) * w)) :=
    (continuous_const.mul continuous_id).continuousAt.tendsto.comp hw
  have heq : (1 - π * a) * w = 1 := tendsto_nhds_unique h2 h1
  exact isUnit_iff_exists_inv.mpr ⟨w, heq⟩

private lemma automatic_continuous_augmentation {K A : Type*} [NontriviallyNormedField K]
    [CommRing A] [Algebra K A] [u : UniformSpace A] [IsTopologicalRing A]
    [IsUniformAddGroup A] [CompleteSpace A] [T2Space A]
    {A₀ : Subring A} {I : Ideal A₀}
    (hDef : IsRingOfDefinitionWithIdeal A A₀ I)
    (hCont : Continuous (algebraMap K A))
    (φ : A →+* K) (hφ_id : ∀ c : K, φ (algebraMap K A c) = c)
    (hφ_nonunit : ∀ f : A, φ f = 0 → ¬ IsUnit f) :
    Continuous φ := by
  rcases exists_norm_pos_lt_one K with ⟨ϖ, hϖ0, hϖ1⟩
  rcases huber_automatic_tate_reduction hDef hCont hϖ0 hϖ1 with
    ⟨k, hπA, hk1, _, hOpen, hBasis, _, _, _⟩
  let π : A := algebraMap K A (ϖ ^ k)
  have hA₀_pre : algebraMap K A ⁻¹' (A₀ : Set A) ∈ nhds (0 : K) :=
    hCont.continuousAt.preimage_mem_nhds (by simpa using hDef.2.1.mem_nhds A₀.zero_mem)
  rcases Metric.mem_nhds_iff.mp hA₀_pre with ⟨δ, hδ, hδ_sub⟩
  have hrk1 : ‖ϖ ^ k‖ < 1 := by
    rw [norm_pow]
    exact pow_lt_one₀ hϖ0.le hϖ1 (Nat.one_le_iff_ne_zero.mp hk1)
  have hcont0 : ContinuousAt φ 0 := by
    rw [ContinuousAt, map_zero, Metric.tendsto_nhds]
    intro ε hε
    have hpow0 : Filter.Tendsto (fun m : ℕ => ‖ϖ ^ k‖ ^ m) Filter.atTop (nhds 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg _) hrk1
    rcases Filter.eventually_atTop.mp (hpow0.eventually (gt_mem_nhds (mul_pos hε hδ))) with
      ⟨m, hm⟩
    refine Filter.mem_of_superset
      ((hOpen (m + 1)).mem_nhds (zero_mem_scaledSubring A₀ π (m + 1))) fun f hf => ?_
    change dist (φ f) 0 < ε
    rw [dist_zero_right]
    by_contra hge
    have hle : ε ≤ ‖φ f‖ := le_of_not_gt hge
    have hc_pos : 0 < ‖φ f‖ := lt_of_lt_of_le hε hle
    have hc_ne : φ f ≠ 0 := norm_pos_iff.mp hc_pos
    have hsmall : ‖(ϖ ^ k) ^ m * (φ f)⁻¹‖ < δ := by
      rw [norm_mul, norm_pow, norm_inv, ← div_eq_mul_inv, div_lt_iff₀ hc_pos]
      exact lt_of_lt_of_le (hm m le_rfl) (by nlinarith)
    have hbA : algebraMap K A ((ϖ ^ k) ^ m * (φ f)⁻¹) ∈ A₀ := by
      apply hδ_sub
      rwa [Metric.mem_ball, dist_zero_right]
    rcases hf with ⟨g, hg, hfg⟩
    have hrew :
        algebraMap K A (φ f)⁻¹ * f =
          π * (algebraMap K A ((ϖ ^ k) ^ m * (φ f)⁻¹) * g) := by
      simp only [hfg, π, map_mul, map_pow]
      ring
    have hunit : IsUnit (1 - algebraMap K A (φ f)⁻¹ * f) := by
      rw [hrew]
      exact isUnit_one_sub_pi_mul hπA hOpen hBasis (A₀.mul_mem hbA hg)
    have hzero : φ (1 - algebraMap K A (φ f)⁻¹ * f) = 0 := by
      rw [map_sub, map_one, map_mul, hφ_id, inv_mul_cancel₀ hc_ne, sub_self]
    exact hφ_nonunit _ hzero hunit
  exact continuous_of_continuousAt_zero φ.toAddMonoidHom hcont0

/-- Self-contained nested-coset Baire category lemma on a closed additive subgroup `H` of a
complete topological ring with descending open subgroup neighborhood basis `scaledSubring A₀ π m`:
if `H` is covered by countably many subsets `E M`, some `E M` is dense in a `π ^ L`-coset of `H`. -/
private lemma nested_coset_baire {A : Type*} [CommRing A]
    [u : UniformSpace A] [IsTopologicalRing A] [IsUniformAddGroup A] [CompleteSpace A]
    {A₀ : Subring A} {π : A} (hπA : π ∈ A₀)
    (hOpen : ∀ m : ℕ, IsOpen (scaledSubring A₀ π m))
    (hBasis : ∀ U ∈ nhds (0 : A), ∃ m : ℕ, scaledSubring A₀ π m ⊆ U)
    {H : AddSubgroup A} (hH_closed : IsClosed (H : Set A))
    (E : ℕ → AddSubgroup A) (hcover : ∀ y ∈ H, ∃ M : ℕ, y ∈ E M) :
    ∃ (M L : ℕ),
      ∀ z ∈ H, z ∈ scaledSubring A₀ π L →
        ∀ r : ℕ, ∃ w ∈ E M, w ∈ H ∧ z - w ∈ scaledSubring A₀ π r := by
  let E' : ℕ → AddSubgroup A := fun M => E M ⊓ H
  have hdense : ∃ (M L : ℕ) (y₀ : A), y₀ ∈ H ∧
      ∀ y ∈ H, y - y₀ ∈ scaledSubring A₀ π L →
        ∀ r : ℕ, ∃ w ∈ E' M, y - w ∈ scaledSubring A₀ π r := by
    by_contra hno
    have hstep : ∀ (M L : ℕ) (y₀ : A), y₀ ∈ H →
        ∃ (y₁ : A) (L₁ : ℕ),
          y₁ ∈ H ∧ y₁ - y₀ ∈ scaledSubring A₀ π L ∧ max L (M + 1) ≤ L₁ ∧
          ∀ w ∈ E' M, y₁ - w ∉ scaledSubring A₀ π L₁ := by
      intro M L y₀ hy₀
      have h1 : ¬ ∀ y ∈ H, y - y₀ ∈ scaledSubring A₀ π L →
          ∀ r : ℕ, ∃ w ∈ E' M, y - w ∈ scaledSubring A₀ π r :=
        fun hall => hno ⟨M, L, y₀, hy₀, hall⟩
      have hex : ∃ y, y ∈ H ∧ y - y₀ ∈ scaledSubring A₀ π L ∧
          ∃ r : ℕ, ∀ w ∈ E' M, y - w ∉ scaledSubring A₀ π r := by
        by_contra h2
        apply h1
        intro y hy hyL r
        by_contra h3
        exact h2 ⟨y, hy, hyL, r, fun w hw hmw => h3 ⟨w, hw, hmw⟩⟩
      rcases hex with ⟨y₁, hy₁, hy₁L, r, hr⟩
      let L₁ : ℕ := max (max L (M + 1)) r
      refine ⟨y₁, L₁, hy₁, hy₁L, le_max_left _ _, fun w hw hmw => hr w hw ?_⟩
      exact scaledSubring_anti hπA (le_max_right _ _) hmw
    choose nextY nextL hnext using hstep
    let seq : ℕ → {p : A × ℕ // p.1 ∈ H} :=
      Nat.rec ⟨(0, 0), H.zero_mem⟩ fun M cur =>
        ⟨(nextY M cur.1.2 cur.1.1 cur.2, nextL M cur.1.2 cur.1.1 cur.2),
          (hnext M cur.1.2 cur.1.1 cur.2).1⟩
    let y : ℕ → A := fun M => (seq M).1.1
    let L : ℕ → ℕ := fun M => (seq M).1.2
    have hyH : ∀ M : ℕ, y M ∈ H := fun M => (seq M).2
    have hL_mono : ∀ M : ℕ, L M ≤ L (M + 1) := fun M =>
      le_trans (le_max_left _ _) (hnext M (L M) (y M) (hyH M)).2.2.1
    have hL_ge : ∀ M : ℕ, M ≤ L M := by
      intro M
      cases M with
      | zero => exact Nat.zero_le _
      | succ M =>
        exact le_trans (le_max_right _ _) (hnext M (L M) (y M) (hyH M)).2.2.1
    have hL_le : ∀ M N : ℕ, M ≤ N → L M ≤ L N := by
      intro M N hMN
      induction hMN with
      | refl => exact le_rfl
      | @step N _ ih => exact le_trans ih (hL_mono N)
    have hnest : ∀ M N : ℕ, M ≤ N → y N - y M ∈ scaledSubring A₀ π (L M) := by
      intro M N hMN
      induction hMN with
      | refl =>
        rw [sub_self]
        exact zero_mem_scaledSubring A₀ π (L M)
      | @step N hMN ih =>
        have hst : y (N + 1) - y N ∈ scaledSubring A₀ π (L M) :=
          scaledSubring_anti hπA (hL_le M N hMN) (hnext N (L N) (y N) (hyH N)).2.1
        have hsum : y (N + 1) - y M = (y (N + 1) - y N) + (y N - y M) := by ring
        rw [hsum]
        exact add_mem_scaledSubring hst ih
    have hcauchy : ∀ m : ℕ, ∃ N : ℕ, ∀ i ≥ N, ∀ j ≥ N, y i - y j ∈ scaledSubring A₀ π m := by
      intro m
      refine ⟨m, fun i hi j hj => ?_⟩
      have h1 : y i - y m ∈ scaledSubring A₀ π m :=
        scaledSubring_anti hπA (hL_ge m) (hnest m i hi)
      have h2 : y j - y m ∈ scaledSubring A₀ π m :=
        scaledSubring_anti hπA (hL_ge m) (hnest m j hj)
      have hsub : y i - y j = (y i - y m) - (y j - y m) := by ring
      rw [hsub]
      exact sub_mem_scaledSubring h1 h2
    rcases seq_tendsto_of_scaledSubring_cauchy hBasis hcauchy with ⟨yinf, hyinf⟩
    have hyinfH : yinf ∈ H := hH_closed.mem_of_tendsto hyinf (Filter.Eventually.of_forall hyH)
    rcases hcover yinf hyinfH with ⟨M, hMEM⟩
    have hcoset_closed : IsClosed {x : A | x - y (M + 1) ∈ scaledSubring A₀ π (L (M + 1))} :=
      (scaledSubring_isClosed (hOpen (L (M + 1)))).preimage (continuous_id.sub continuous_const)
    have hev : ∀ᶠ N : ℕ in Filter.atTop,
        y N ∈ {x : A | x - y (M + 1) ∈ scaledSubring A₀ π (L (M + 1))} := by
      filter_upwards [Filter.eventually_ge_atTop (M + 1)] with N hN
      exact hnest (M + 1) N hN
    have hmem : yinf - y (M + 1) ∈ scaledSubring A₀ π (L (M + 1)) :=
      hcoset_closed.mem_of_tendsto hyinf hev
    have hneg : y (M + 1) - yinf ∈ scaledSubring A₀ π (L (M + 1)) := by
      simpa using neg_mem_scaledSubring hmem
    exact (hnext M (L M) (y M) (hyH M)).2.2.2 yinf ⟨hMEM, hyinfH⟩ hneg
  rcases hdense with ⟨M, L, y₀, hy₀, hdenseM⟩
  refine ⟨M, L, fun z hzH hzL r => ?_⟩
  have h1 : (y₀ + z) - y₀ ∈ scaledSubring A₀ π L := by simpa using hzL
  have h0 : y₀ - y₀ ∈ scaledSubring A₀ π L := by
    rw [sub_self]; exact zero_mem_scaledSubring A₀ π L
  rcases hdenseM (y₀ + z) (H.add_mem hy₀ hzH) h1 r with ⟨w₁, hw₁, hzw₁⟩
  rcases hdenseM y₀ hy₀ h0 r with ⟨w₂, hw₂, hzw₂⟩
  refine ⟨w₁ - w₂, (E M).sub_mem hw₁.1 hw₂.1, H.sub_mem hw₁.2 hw₂.2, ?_⟩
  have heq : z - (w₁ - w₂) = ((y₀ + z) - w₁) - (y₀ - w₂) := by ring
  rw [heq]
  exact sub_mem_scaledSubring hzw₁ hzw₂

/-- Finite-generator Banach-Schauder open decomposition lemma: if a closed additive subgroup `H`
of a complete Hausdorff `π`-adically topologized ring `A` (with `π ∈ A₀ ∩ Aˣ` and `A = A₀[π⁻¹]`)
is the image of `(ι → A)` under `g ↦ ∑ i, e i * g i` (for finite `ι`) and invariant under `π` and
`π⁻¹`, then there exists `C : ℕ` such that every `z ∈ H ∩ π ^ (C + m) A₀` decomposes as
`∑ i, e i * G i` with each `G i ∈ π ^ m A₀`. -/
private lemma baire_open_decomposition {A ι : Type*} [CommRing A] [Fintype ι]
    [u : UniformSpace A] [IsTopologicalRing A] [IsUniformAddGroup A]
    [CompleteSpace A] [T2Space A]
    {A₀ : Subring A} {π πinv : A} (hπA : π ∈ A₀) (hπinv : πinv * π = 1)
    (hOpen : ∀ m : ℕ, IsOpen (scaledSubring A₀ π m))
    (hBasis : ∀ U ∈ nhds (0 : A), ∃ m : ℕ, scaledSubring A₀ π m ⊆ U)
    (hLoc : ∀ a : A, ∃ m : ℕ, π ^ m * a ∈ A₀)
    {H : AddSubgroup A} (hH_closed : IsClosed (H : Set A))
    (hH_pi : ∀ y ∈ H, π * y ∈ H) (hH_piinv : ∀ y ∈ H, πinv * y ∈ H)
    (e : ι → A) (he : ∀ i : ι, ∀ a : A, e i * a ∈ H)
    (hsurj : ∀ y ∈ H, ∃ g : ι → A, y = ∑ i : ι, e i * g i) :
    ∃ C : ℕ, ∀ (m : ℕ) (z : A), z ∈ H → z ∈ scaledSubring A₀ π (C + m) →
      ∃ G : ι → A, (∀ i : ι, G i ∈ scaledSubring A₀ π m) ∧ z = ∑ i : ι, e i * G i := by
  have hπinv' : π * πinv = 1 := mul_comm πinv π ▸ hπinv
  have hH_pipow : ∀ (n : ℕ) {y : A}, y ∈ H → π ^ n * y ∈ H := by
    intro n
    induction n with
    | zero => intro y hy; simpa using hy
    | succ n ih => intro y hy; rw [pow_succ', mul_assoc]; exact hH_pi _ (ih hy)
  have hH_piinvpow : ∀ (n : ℕ) {y : A}, y ∈ H → πinv ^ n * y ∈ H := by
    intro n
    induction n with
    | zero => intro y hy; simpa using hy
    | succ n ih => intro y hy; rw [pow_succ', mul_assoc]; exact hH_piinv _ (ih hy)
  let E : ℕ → AddSubgroup A := fun M =>
    { carrier := {y : A | ∃ g : ι → A, (∀ i, π ^ M * g i ∈ A₀) ∧ y = ∑ i, e i * g i}
      zero_mem' := ⟨0, fun _ => by simp [A₀.zero_mem], by simp⟩
      add_mem' := by
        rintro _ _ ⟨g₁, hg₁, rfl⟩ ⟨g₂, hg₂, rfl⟩
        refine ⟨g₁ + g₂, fun i => ?_, ?_⟩
        · change π ^ M * (g₁ i + g₂ i) ∈ A₀
          rw [mul_add]; exact A₀.add_mem (hg₁ i) (hg₂ i)
        · simp [Pi.add_apply, mul_add, Finset.sum_add_distrib]
      neg_mem' := by
        rintro _ ⟨g, hg, rfl⟩
        refine ⟨-g, fun i => ?_, ?_⟩
        · change π ^ M * (-g i) ∈ A₀
          rw [mul_neg]; exact A₀.neg_mem (hg i)
        · simp [Pi.neg_apply, mul_neg, Finset.sum_neg_distrib] }
  have hcover : ∀ y ∈ H, ∃ M : ℕ, y ∈ E M := by
    intro y hy
    rcases hsurj y hy with ⟨g, rfl⟩
    choose idx hidx using fun i : ι => hLoc (g i)
    let M : ℕ := Finset.univ.sup idx
    refine ⟨M, g, fun i => ?_, rfl⟩
    have hle : idx i ≤ M := Finset.le_sup (Finset.mem_univ i)
    have hrew : π ^ M * g i = π ^ (M - idx i) * (π ^ idx i * g i) := by
      rw [← mul_assoc, ← pow_add, Nat.sub_add_cancel hle]
    rw [hrew]
    exact A₀.mul_mem (A₀.pow_mem hπA _) (hidx i)
  rcases nested_coset_baire hπA hOpen hBasis hH_closed E hcover with ⟨M, L, happrox⟩
  let State : ℕ → Type _ := fun j => {r : A // r ∈ H ∧ r ∈ scaledSubring A₀ π (L + j)}
  have hstep : ∀ (j : ℕ) (s : State j),
      ∃ g : ι → A, (∀ i, π ^ M * g i ∈ A₀) ∧
        s.1 - π ^ j * (∑ i, e i * g i) ∈ H ∧
        s.1 - π ^ j * (∑ i, e i * g i) ∈ scaledSubring A₀ π (L + (j + 1)) := by
    intro j s
    let z' : A := πinv ^ j * s.1
    have hz'H : z' ∈ H := hH_piinvpow j s.2.1
    have hz'L : z' ∈ scaledSubring A₀ π L := by
      rcases s.2.2 with ⟨y, hy, hy_eq⟩
      refine ⟨y, hy, ?_⟩
      change πinv ^ j * s.1 = π ^ L * y
      rw [hy_eq, pow_add, mul_comm (π ^ L) (π ^ j), mul_assoc (π ^ j),
        ← mul_assoc (πinv ^ j), ← mul_pow, hπinv, one_pow, one_mul]
    rcases happrox z' hz'H hz'L (L + 1) with ⟨w, ⟨g, hg, rfl⟩, _, hdiff⟩
    refine ⟨g, hg, ?_, ?_⟩
    · exact H.sub_mem s.2.1 (hH_pipow j (H.sum_mem fun i _ => he i (g i)))
    · rcases hdiff with ⟨y, hy, hy_eq⟩
      refine ⟨y, hy, ?_⟩
      have hmul := congrArg (fun t => π ^ j * t) hy_eq
      dsimp only [z'] at hmul
      have hlhs : π ^ j * (πinv ^ j * s.1 - ∑ i, e i * g i) =
          s.1 - π ^ j * ∑ i, e i * g i := by
        rw [mul_sub, ← mul_assoc, ← mul_pow, hπinv', one_pow, one_mul]
      rw [hlhs, ← mul_assoc, ← pow_add] at hmul
      have hexp : j + (L + 1) = L + (j + 1) := by omega
      rwa [hexp] at hmul
  choose stepG hstepG using hstep
  have hexact : ∀ z ∈ H, z ∈ scaledSubring A₀ π L →
      ∃ G : ι → A, (∀ i, π ^ M * G i ∈ A₀) ∧ z = ∑ i, e i * G i := by
    intro z hzH hzL
    let st : (j : ℕ) → State j :=
      @Nat.rec State ⟨z, hzH, hzL⟩ fun j cur =>
        ⟨cur.1 - π ^ j * ∑ i, e i * stepG j cur i,
          (hstepG j cur).2.1, (hstepG j cur).2.2⟩
    let b : ι → ℕ → A := fun i j => π ^ M * stepG j (st j) i
    have hb : ∀ i j, b i j ∈ A₀ := fun i j => (hstepG j (st j)).1 i
    choose w hwA hwTend using fun i : ι =>
      series_converges_in_A₀ hπA hOpen hBasis (b i) (hb i)
    let G : ι → A := fun i => πinv ^ M * w i
    have hGM : ∀ i : ι, π ^ M * G i ∈ A₀ := fun i => by
      dsimp only [G]
      rw [← mul_assoc, ← mul_pow, hπinv', one_pow, one_mul]
      exact hwA i
    have htel : ∀ N : ℕ,
        z - (st N).1 =
          ∑ i : ι, e i * (πinv ^ M * ∑ j ∈ Finset.range N, π ^ j * b i j) := by
      intro N
      induction N with
      | zero => simp [st]
      | succ N ih =>
        have hst : (st (N + 1)).1 = (st N).1 - π ^ N * ∑ i, e i * stepG N (st N) i := rfl
        have hsub : z - (st (N + 1)).1 = (z - (st N).1) + π ^ N * ∑ i, e i * stepG N (st N) i := by
          rw [hst]; ring
        rw [hsub, ih, Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.sum_range_succ, mul_add, mul_add]
        congr 1
        dsimp only [b]
        calc π ^ N * (e i * stepG N (st N) i)
            = e i * (π ^ N * (1 * stepG N (st N) i)) := by ring
          _ = e i * (π ^ N * ((πinv ^ M * π ^ M) * stepG N (st N) i)) := by
                rw [← mul_pow, hπinv, one_pow]
          _ = e i * (πinv ^ M * (π ^ N * (π ^ M * stepG N (st N) i))) := by ring
    have hrem0 : Filter.Tendsto (fun N : ℕ => (st N).1) Filter.atTop (nhds 0) := by
      rw [Filter.tendsto_atTop']
      intro U hU
      rcases hBasis U hU with ⟨r, hr⟩
      exact ⟨r, fun N hN => hr (scaledSubring_anti hπA (by omega) (st N).2.2)⟩
    have hlhs : Filter.Tendsto (fun N : ℕ => z - (st N).1) Filter.atTop (nhds z) := by
      simpa using tendsto_const_nhds.sub hrem0
    have hrhs : Filter.Tendsto
        (fun N : ℕ => ∑ i : ι, e i * (πinv ^ M * ∑ j ∈ Finset.range N, π ^ j * b i j))
        Filter.atTop (nhds (∑ i : ι, e i * G i)) :=
      tendsto_finsetSum Finset.univ fun i _ =>
        ((continuous_const.mul (continuous_const.mul continuous_id)).continuousAt.tendsto.comp
          (hwTend i))
    have hlhs' : Filter.Tendsto
        (fun N : ℕ => ∑ i : ι, e i * (πinv ^ M * ∑ j ∈ Finset.range N, π ^ j * b i j))
        Filter.atTop (nhds z) := by
      simpa only [← htel] using hlhs
    exact ⟨G, hGM, tendsto_nhds_unique hlhs' hrhs⟩
  refine ⟨L + M, fun m z hzH hzC => ?_⟩
  let z' : A := πinv ^ (M + m) * z
  have hz'H : z' ∈ H := hH_piinvpow (M + m) hzH
  have hz'L : z' ∈ scaledSubring A₀ π L := by
    rcases hzC with ⟨y, hy, rfl⟩
    refine ⟨y, hy, ?_⟩
    change πinv ^ (M + m) * (π ^ (L + M + m) * y) = π ^ L * y
    have hexp : L + M + m = (M + m) + L := by omega
    rw [hexp, pow_add π (M + m) L]
    calc πinv ^ (M + m) * (π ^ (M + m) * π ^ L * y)
        = (πinv * π) ^ (M + m) * (π ^ L * y) := by ring
      _ = π ^ L * y := by rw [hπinv, one_pow, one_mul]
  rcases hexact z' hz'H hz'L with ⟨G', hG'M, hz'eq⟩
  refine ⟨fun i => π ^ (M + m) * G' i, fun i => ?_, ?_⟩
  · refine ⟨π ^ M * G' i, hG'M i, ?_⟩
    rw [← mul_assoc, ← pow_add, add_comm m M]
  · have hmul := congrArg (fun t => π ^ (M + m) * t) hz'eq
    dsimp only [z'] at hmul
    rw [← mul_assoc, ← mul_pow, hπinv', one_pow, one_mul, Finset.mul_sum] at hmul
    rw [hmul]
    refine Finset.sum_congr rfl fun i _ => by ring

private lemma mvCoeff_X_mul {σ K : Type*} [CommRing K] (i : σ) (β : σ →₀ ℕ)
    (g : MvPowerSeries σ K) :
    MvPowerSeries.coeff β (MvPowerSeries.X i * g) =
      if Finsupp.single i 1 ≤ β then MvPowerSeries.coeff (β - Finsupp.single i 1) g else 0 := by
  classical
  rw [MvPowerSeries.coeff_mul]
  by_cases hle : Finsupp.single i 1 ≤ β
  · rw [if_pos hle, Finset.sum_eq_single (Finsupp.single i 1, β - Finsupp.single i 1)]
    · simp [MvPowerSeries.coeff_X]
    · intro ab hab hne
      rw [MvPowerSeries.coeff_X]
      split_ifs with h1
      · exfalso; apply hne
        have hsum : ab.1 + ab.2 = β := Finset.mem_antidiagonal.mp hab
        have h2 : ab.2 = β - Finsupp.single i 1 := by
          ext s; have hs := congrArg (fun f : σ →₀ ℕ => f s) hsum
          rw [h1] at hs; simp at hs ⊢; omega
        exact Prod.ext h1 h2
      · simp
    · intro hmem
      exfalso; apply hmem
      rw [Finset.mem_antidiagonal, add_tsub_cancel_of_le hle]
  · rw [if_neg hle, Finset.sum_eq_zero]
    intro ab hab
    rw [MvPowerSeries.coeff_X]
    split_ifs with h1
    · exfalso; apply hle
      have hsum : ab.1 + ab.2 = β := Finset.mem_antidiagonal.mp hab
      rw [← hsum, h1]
      intro s; simp
    · simp

private lemma mvPowerSeries_decomp_ker {σ K : Type*} [Fintype σ] [CommRing K]
    (f : MvPowerSeries σ K) (hf : MvPowerSeries.constantCoeff f = 0) :
    ∃ g : σ → MvPowerSeries σ K, f = ∑ i : σ, MvPowerSeries.X i * g i := by
  let eqv : σ ≃ Fin (Fintype.card σ) := Fintype.equivFin σ
  let g : σ → MvPowerSeries σ K := fun (i : σ) (α : σ →₀ ℕ) =>
    if ∀ j : σ, eqv j < eqv i → ((α + Finsupp.single i 1 : σ →₀ ℕ) j) = 0
    then MvPowerSeries.coeff (α + Finsupp.single i 1) f
    else 0
  refine ⟨g, MvPowerSeries.ext fun β => ?_⟩
  rw [map_sum]
  by_cases hβ : β = 0
  · subst hβ
    have h0 : MvPowerSeries.coeff 0 f = 0 := hf
    rw [h0, Finset.sum_eq_zero]
    intro i _
    rw [MvPowerSeries.coeff_zero_X_mul]
  · have hne : (β.support.image eqv).Nonempty :=
      Finset.Nonempty.image (Finsupp.support_nonempty_iff.mpr hβ) eqv
    let kmin : Fin (Fintype.card σ) := (β.support.image eqv).min' hne
    let i₀ : σ := eqv.symm kmin
    have hi₀_mem : i₀ ∈ β.support := by
      rcases Finset.mem_image.mp (Finset.min'_mem _ hne) with ⟨j, hj, hjeq⟩
      have hji : j = i₀ := by
        dsimp only [i₀, kmin]; rw [← hjeq, Equiv.symm_apply_apply]
      exact hji ▸ hj
    have hi₀_pos : 1 ≤ β i₀ :=
      Nat.one_le_iff_ne_zero.mpr (Finsupp.mem_support_iff.mp hi₀_mem)
    have hi₀_min : ∀ j : σ, eqv j < eqv i₀ → β j = 0 := by
      intro j hj
      rw [Equiv.apply_symm_apply] at hj
      by_contra hne0
      have hmem : eqv j ∈ β.support.image eqv :=
        Finset.mem_image_of_mem eqv (Finsupp.mem_support_iff.mpr hne0)
      exact not_le_of_gt hj (Finset.min'_le _ _ hmem)
    rw [Finset.sum_eq_single i₀]
    · have hle : Finsupp.single i₀ 1 ≤ β := by
        intro s
        by_cases hs : s = i₀
        · subst hs; simpa using hi₀_pos
        · simp [Finsupp.single_eq_of_ne hs]
      have hadd : β - Finsupp.single i₀ 1 + Finsupp.single i₀ 1 = β := tsub_add_cancel_of_le hle
      rw [mvCoeff_X_mul]
      simp only [hle, ↓reduceIte]
      change MvPowerSeries.coeff β f = g i₀ (β - Finsupp.single i₀ 1)
      dsimp only [g]
      rw [hadd, if_pos hi₀_min]
    · intro i _ hine
      rw [mvCoeff_X_mul]
      by_cases hle : Finsupp.single i 1 ≤ β
      · simp only [hle, ↓reduceIte]
        have hadd : β - Finsupp.single i 1 + Finsupp.single i 1 = β := tsub_add_cancel_of_le hle
        change g i (β - Finsupp.single i 1) = 0
        dsimp only [g]
        rw [hadd, if_neg]
        intro hmin
        have hlt : eqv i₀ < eqv i := by
          have hne_eqv : eqv i₀ ≠ eqv i := eqv.injective.ne hine.symm
          have hle_eqv : eqv i₀ ≤ eqv i := by
            rw [Equiv.apply_symm_apply]
            refine Finset.min'_le _ _ (Finset.mem_image_of_mem eqv ?_)
            rw [Finsupp.mem_support_iff]
            have h1 : 1 ≤ β i := by simpa using hle i
            omega
          exact lt_of_le_of_ne hle_eqv hne_eqv
        have h0 := hmin i₀ hlt
        omega
      · simp [hle]
    · intro hmem; exact (hmem (Finset.mem_univ i₀)).elim

private lemma automatic_continuous_mvCoeff {σ K : Type*} [Finite σ] [NontriviallyNormedField K]
    (u : UniformSpace (MvPowerSeries σ K))
    (hLin : IsCompleteLinearlyAdicUniformity u)
    (hCont : @Continuous K (MvPowerSeries σ K) inferInstance u.toTopologicalSpace
      (MvPowerSeries.C : K →+* MvPowerSeries σ K))
    (α : σ →₀ ℕ) :
    @Continuous (MvPowerSeries σ K) K u.toTopologicalSpace inferInstance
      (MvPowerSeries.coeff α) := by
  cases nonempty_fintype σ
  let _ : UniformSpace (MvPowerSeries σ K) := u
  rcases hLin with ⟨hUG, hComp, hT2, hTR, A₀, I, hA₀open, hAdic⟩
  have hDef : IsRingOfDefinitionWithIdeal (MvPowerSeries σ K) A₀ I := ⟨hTR, hA₀open, hAdic⟩
  have hφ : Continuous (MvPowerSeries.constantCoeff : MvPowerSeries σ K →+* K) :=
    automatic_continuous_augmentation hDef hCont MvPowerSeries.constantCoeff
      (fun c => MvPowerSeries.constantCoeff_C c)
      (fun f hf hu => by
        have hcu : IsUnit (MvPowerSeries.constantCoeff f) :=
          MvPowerSeries.isUnit_iff_constantCoeff.mp hu
        rw [hf] at hcu
        exact not_isUnit_zero hcu)
  rcases exists_norm_pos_lt_one K with ⟨ϖ, hϖ0, hϖ1⟩
  rcases huber_automatic_tate_reduction hDef hCont hϖ0 hϖ1 with
    ⟨k, hπA, _, _, hOpen, hBasis, _, hLoc, _⟩
  have hϖ_ne : ϖ ≠ 0 := norm_pos_iff.mp hϖ0
  let π : MvPowerSeries σ K := MvPowerSeries.C (ϖ ^ k)
  let πinv : MvPowerSeries σ K := MvPowerSeries.C ((ϖ ^ k)⁻¹)
  have hπinv : πinv * π = 1 := by
    rw [← map_mul, inv_mul_cancel₀ (pow_ne_zero k hϖ_ne), map_one]
  let H : AddSubgroup (MvPowerSeries σ K) :=
    (MvPowerSeries.constantCoeff : MvPowerSeries σ K →+* K).toAddMonoidHom.ker
  have hH_closed : IsClosed (H : Set (MvPowerSeries σ K)) :=
    isClosed_singleton.preimage hφ
  have hH_mul : ∀ (c : MvPowerSeries σ K) (y : MvPowerSeries σ K), y ∈ H → c * y ∈ H := by
    intro c y hy
    have hy0 : MvPowerSeries.constantCoeff y = 0 := hy
    change MvPowerSeries.constantCoeff (c * y) = 0
    rw [map_mul, hy0, mul_zero]
  have he : ∀ (i : σ) (a : MvPowerSeries σ K), MvPowerSeries.X i * a ∈ H := fun i a => by
    change MvPowerSeries.constantCoeff (MvPowerSeries.X i * a) = 0
    simp [MvPowerSeries.constantCoeff_X]
  rcases baire_open_decomposition hπA hπinv hOpen hBasis hLoc hH_closed
    (hH_mul π) (hH_mul πinv) MvPowerSeries.X he mvPowerSeries_decomp_ker with ⟨C, hDecomp⟩
  have hCφ : Continuous fun f : MvPowerSeries σ K =>
      MvPowerSeries.C (MvPowerSeries.constantCoeff f) := hCont.comp hφ
  have hdeg : ∀ d : ℕ, ∀ β : σ →₀ ℕ, (β.sum fun _ n => n) = d →
      Continuous (MvPowerSeries.coeff β : MvPowerSeries σ K → K) := by
    intro d
    induction d with
    | zero =>
      intro β hβ
      have hβ0 : β = 0 := by
        ext i
        by_contra hne
        have hmem : i ∈ β.support := Finsupp.mem_support_iff.mpr hne
        have hle : β i ≤ β.sum fun _ n => n :=
          Finset.single_le_sum (f := fun s => β s) (fun _ _ => Nat.zero_le _) hmem
        have hpos : 0 < β i := Nat.pos_of_ne_zero hne
        rw [hβ] at hle
        omega
      subst hβ0
      exact hφ
    | succ d ih =>
      intro β hβ
      have hcard_pos : 0 < Fintype.card σ := by
        have hne : β ≠ 0 := by rintro rfl; simp at hβ
        rcases Finsupp.support_nonempty_iff.mpr hne with ⟨i, _⟩
        exact Fintype.card_pos_iff.mpr ⟨i⟩
      have hcont0 : ContinuousAt (MvPowerSeries.coeff β : MvPowerSeries σ K → K) 0 := by
        rw [ContinuousAt, map_zero, Metric.tendsto_nhds]
        intro ε hε
        let δ : ℝ := ε / ((Fintype.card σ : ℝ) + 1)
        have hδ : 0 < δ := div_pos hε (by positivity)
        have hprev : ∀ i : σ, ∃ mi : ℕ,
            ∀ g ∈ scaledSubring A₀ π mi,
              (Finsupp.single i 1 ≤ β → ‖MvPowerSeries.coeff (β - Finsupp.single i 1) g‖ < δ) := by
          intro i
          by_cases hle : Finsupp.single i 1 ≤ β
          · have hsub_deg : ((β - Finsupp.single i 1).sum fun _ n => n) = d := by
              have hadd : β - Finsupp.single i 1 + Finsupp.single i 1 = β :=
                tsub_add_cancel_of_le hle
              have hs : (β.sum fun _ n => n) =
                  ((β - Finsupp.single i 1).sum fun _ n => n) +
                    ((Finsupp.single i 1).sum fun _ n => n) := by
                conv_lhs => rw [← hadd]
                exact Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl)
              simp at hs
              omega
            have hci := (ih (β - Finsupp.single i 1) hsub_deg).continuousAt (x := 0)
            have hmem : (MvPowerSeries.coeff (β - Finsupp.single i 1)) ⁻¹'
                Metric.ball (0 : K) δ ∈ nhds (0 : MvPowerSeries σ K) :=
              hci.preimage_mem_nhds (by simpa using Metric.ball_mem_nhds (0 : K) hδ)
            rcases hBasis _ hmem with ⟨mi, hmi⟩
            refine ⟨mi, fun g hg _ => ?_⟩
            have hball : MvPowerSeries.coeff (β - Finsupp.single i 1) g ∈ Metric.ball (0 : K) δ :=
              hmi hg
            rwa [Metric.mem_ball, dist_zero_right] at hball
          · exact ⟨0, fun _ _ h => (hle h).elim⟩
        choose mi hmi using hprev
        let m : ℕ := Finset.univ.sup mi
        have hpreC : (fun f : MvPowerSeries σ K =>
            MvPowerSeries.C (MvPowerSeries.constantCoeff f)) ⁻¹'
            scaledSubring A₀ π (C + m) ∈ nhds (0 : MvPowerSeries σ K) :=
          hCφ.continuousAt.preimage_mem_nhds (by
            rw [map_zero, map_zero]
            exact (hOpen (C + m)).mem_nhds (zero_mem_scaledSubring A₀ π (C + m)))
        rcases hBasis _ hpreC with ⟨m', hm'⟩
        let m₀ : ℕ := max (C + m) m'
        refine Filter.mem_of_superset
          ((hOpen m₀).mem_nhds (zero_mem_scaledSubring A₀ π m₀)) fun f hf => ?_
        change dist (MvPowerSeries.coeff β f) 0 < ε
        rw [dist_zero_right]
        let z : MvPowerSeries σ K := f - MvPowerSeries.C (MvPowerSeries.constantCoeff f)
        have hzH : z ∈ H := by
          change MvPowerSeries.constantCoeff z = 0
          simp [z]
        have hzC : z ∈ scaledSubring A₀ π (C + m) :=
          sub_mem_scaledSubring
            (scaledSubring_anti hπA (le_max_left _ _) hf)
            (hm' (scaledSubring_anti hπA (le_max_right _ _) hf))
        rcases hDecomp m z hzH hzC with ⟨G, hG, hzeq⟩
        have hβ_ne : β ≠ 0 := by rintro rfl; simp at hβ
        have hfz : MvPowerSeries.coeff β f = MvPowerSeries.coeff β z := by
          classical
          dsimp only [z]
          rw [map_sub, MvPowerSeries.coeff_C, if_neg hβ_ne, sub_zero]
        rw [hfz, hzeq, map_sum]
        have hsum_le : ‖∑ i : σ, MvPowerSeries.coeff β (MvPowerSeries.X i * G i)‖ ≤
            ∑ _i : σ, δ := by
          refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
          rw [mvCoeff_X_mul]
          by_cases hle : Finsupp.single i 1 ≤ β
          · simp only [hle, ↓reduceIte]
            exact (hmi i (G i)
              (scaledSubring_anti hπA (Finset.le_sup (Finset.mem_univ i)) (hG i)) hle).le
          · simp [hle, hδ.le]
        refine lt_of_le_of_lt hsum_le ?_
        simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, δ]
        rw [mul_div_assoc', div_lt_iff₀ (by positivity)]
        linarith
      exact continuous_of_continuousAt_zero (MvPowerSeries.coeff β).toAddMonoidHom hcont0
  exact hdeg (α.sum fun _ n => n) α rfl

/-- **Automatic Continuity of All Power-Series Coefficients.** For any nontrivially normed field
`K`, every complete separated linearly adic ring uniformity on `PowerSeries K` with continuous
`PowerSeries.C : K →+* PowerSeries K` makes `PowerSeries.coeff n : PowerSeries K → K` continuous
for every `n : ℕ`. -/
theorem automatic_continuous_coeff {K : Type*} [NontriviallyNormedField K]
    (u : UniformSpace (PowerSeries K))
    (hLin : IsCompleteLinearlyAdicUniformity u)
    (hCont : @Continuous K (PowerSeries K) inferInstance u.toTopologicalSpace
      (PowerSeries.C : K →+* PowerSeries K))
    (n : ℕ) :
    @Continuous (PowerSeries K) K u.toTopologicalSpace inferInstance (PowerSeries.coeff n) :=
  automatic_continuous_mvCoeff (σ := Unit) u hLin hCont (Finsupp.single () n)

/-- Diagonal obstruction for multivariate formal power series: no linearly adic topology on
`MvPowerSeries σ K` (for nonempty `σ` and nontrivially normed `K`, with no completeness or
separation assumed) can make both `MvPowerSeries.C` and all pure-variable coefficient maps
`MvPowerSeries.coeff (Finsupp.single i₀ n)` continuous. -/
private lemma no_linearlyAdic_mvPowerSeries_continuous_coeff {σ K : Type*}
    [NontriviallyNormedField K] (i₀ : σ)
    [τ : TopologicalSpace (MvPowerSeries σ K)]
    (hLin : IsLinearlyAdicRing (MvPowerSeries σ K))
    (hContC : Continuous (MvPowerSeries.C : K →+* MvPowerSeries σ K))
    (hContCoeff : ∀ n : ℕ, Continuous (MvPowerSeries.coeff (Finsupp.single i₀ n) :
      MvPowerSeries σ K → K)) :
    False := by
  rcases hLin with ⟨hTR, A₀, I, hOpenA, hAdic⟩
  rcases exists_norm_pos_lt_one K with ⟨ϖ, hϖ0, hϖ1⟩
  have hϖ_ne : ϖ ≠ 0 := norm_pos_iff.mp hϖ0
  rcases huber_automatic_tate_reduction ⟨hTR, hOpenA, hAdic⟩ hContC hϖ0 hϖ1 with
    ⟨k, _, _, _, _, hBasis, _, hLoc, _⟩
  let q : K := ϖ ^ k
  have hq_ne : q ≠ 0 := pow_ne_zero k hϖ_ne
  let π : MvPowerSeries σ K := MvPowerSeries.C q
  have hbound : ∀ n : ℕ, ∃ m : ℕ,
      ∀ f ∈ scaledSubring A₀ π m,
        ‖MvPowerSeries.coeff (Finsupp.single i₀ n) f‖ < 1 := by
    intro n
    have hpre : (MvPowerSeries.coeff (Finsupp.single i₀ n)) ⁻¹' Metric.ball (0 : K) 1 ∈
        nhds (0 : MvPowerSeries σ K) :=
      (hContCoeff n).continuousAt.preimage_mem_nhds
        (by simpa using Metric.ball_mem_nhds (0 : K) zero_lt_one)
    rcases hBasis _ hpre with ⟨m, hm⟩
    exact ⟨m, fun f hf => by simpa using hm hf⟩
  choose m hm using hbound
  classical
  let fStar : MvPowerSeries σ K := fun α =>
    if α.support ⊆ {i₀} then q⁻¹ ^ (m (α i₀) + α i₀) * ϖ⁻¹ else 0
  rcases hLoc fStar with ⟨N, hN⟩
  have hmem : π ^ m N * (π ^ N * fStar) ∈ scaledSubring A₀ π (m N) := ⟨π ^ N * fStar, hN, rfl⟩
  have hlt : ‖MvPowerSeries.coeff (Finsupp.single i₀ N) (π ^ m N * (π ^ N * fStar))‖ < 1 :=
    hm N _ hmem
  have hsub : (Finsupp.single i₀ N).support ⊆ {i₀} := Finsupp.support_single_subset
  have hcoeff_star : MvPowerSeries.coeff (Finsupp.single i₀ N) fStar =
      q⁻¹ ^ (m N + N) * ϖ⁻¹ := by
    change fStar (Finsupp.single i₀ N) = _
    simp only [fStar, if_pos hsub, Finsupp.single_eq_same]
  have hval : MvPowerSeries.coeff (Finsupp.single i₀ N) (π ^ m N * (π ^ N * fStar)) = ϖ⁻¹ := by
    rw [← mul_assoc, ← pow_add]
    simp only [π, ← map_pow, MvPowerSeries.coeff_C_mul, hcoeff_star, ← mul_assoc, ← mul_pow,
      mul_inv_cancel₀ hq_ne, one_pow, one_mul]
  rw [hval, norm_inv] at hlt
  have hgt : 1 < ‖ϖ‖⁻¹ := (one_lt_inv₀ hϖ0).mpr hϖ1
  exact not_lt_of_gt hgt hlt

/-- **Univariate Linearly-Adic Impossibility Theorem.** For every nontrivially normed field `K`
(complete or not), `PowerSeries K` admits no complete separated topological ring uniformity having
an open `I`-adic subring (for any ideal `I`, finitely generated or not) and continuous
`PowerSeries.C : K →+* PowerSeries K`. -/
theorem no_complete_linearlyAdic_topology_valued (K : Type*) [NontriviallyNormedField K] :
    ¬ ∃ u : UniformSpace (PowerSeries K),
        IsCompleteLinearlyAdicUniformity u ∧
        @Continuous K (PowerSeries K) inferInstance u.toTopologicalSpace
          (PowerSeries.C : K →+* PowerSeries K) := by
  rintro ⟨u, hLin, hCont⟩
  exact @no_linearlyAdic_mvPowerSeries_continuous_coeff Unit K _ () u.toTopologicalSpace
    hLin.2.2.2 hCont (fun n => automatic_continuous_coeff u hLin hCont n)

/-- **Univariate Huber Impossibility Theorem over Nontrivially Normed Fields.** For every
nontrivially normed field `K` (complete or not), `PowerSeries K` admits no complete separated
Huber ring uniformity making `PowerSeries.C : K →+* PowerSeries K` continuous. -/
theorem no_complete_huber_topology_valued (K : Type*) [NontriviallyNormedField K] :
    ¬ ∃ u : UniformSpace (PowerSeries K),
        IsCompleteHuberUniformity u ∧
        @Continuous K (PowerSeries K) inferInstance u.toTopologicalSpace
          (PowerSeries.C : K →+* PowerSeries K) := by
  rintro ⟨u, hHub, hCont⟩
  exact no_complete_linearlyAdic_topology_valued K
    ⟨u, isCompleteLinearlyAdic_of_isCompleteHuber hHub, hCont⟩

/-- **Main Theorem (Negative Resolution of MathOverflow 436946).** For every prime `p`, the formal
power series ring `ℚ_p[[X]]` admits no complete separated Huber (or `f`-adic) ring uniformity for
which the coefficient inclusion `PowerSeries.C : ℚ_p →+* ℚ_p[[X]]` is continuous. -/
theorem no_complete_huber_topology_padic (p : ℕ) [Fact p.Prime] :
    ¬ ∃ u : UniformSpace (PowerSeries ℚ_[p]),
        IsCompleteHuberUniformity u ∧
        @Continuous ℚ_[p] (PowerSeries ℚ_[p]) inferInstance u.toTopologicalSpace
          (PowerSeries.C : ℚ_[p] →+* PowerSeries ℚ_[p]) :=
  no_complete_huber_topology_valued ℚ_[p]

/-! ### Section 3. Completeness-Free Obstructions and the Coefficientwise Product Topology -/

/-! ### Section 4. Exact Three-Way Sharpness and Complete Sixteen-Case Classification -/

/-- Reusable ultrametric norm-to-Tate constructor: any non-archimedean submultiplicative norm `ν`
on a commutative `ℚ_p`-algebra `B` with `ν 1 = 1` and homogeneous `p`-scaling `ν (p • b) = p⁻¹ ν b`
induces a metric uniformity making `B` a separated Tate (hence Huber) ring with open ring of
definition `{b | ν b ≤ 1}` and principal ideal of definition `(p)`, and makes `B` complete whenever
`ν` is sequentially Cauchy-complete. -/
private structure UltrametricPadicAlgNorm (p : ℕ) [Fact p.Prime] (B : Type*) [CommRing B] where
  toFun : B → ℝ
  nonneg : ∀ b, 0 ≤ toFun b
  map_zero : toFun 0 = 0
  eq_zero : ∀ b, toFun b = 0 → b = 0
  map_neg : ∀ b, toFun (-b) = toFun b
  add_le : ∀ a b, toFun (a + b) ≤ max (toFun a) (toFun b)
  mul_le : ∀ a b, toFun (a * b) ≤ toFun a * toFun b
  map_one : toFun 1 = 1
  emb : ℚ_[p] →+* B
  map_emb : ∀ c : ℚ_[p], toFun (emb c) = ‖c‖
  map_emb_mul : ∀ (c : ℚ_[p]) (b : B), toFun (emb c * b) = ‖c‖ * toFun b

private structure MetricBox (B : Type*) where
  ms : MetricSpace B

/-! ### Section 5. Subring Obstructions and Complete Huber Subrings of `ℚ_p[[X]]` -/

end Mathoverflow436946

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_436946.main) := by
  rintro ⟨p, hp, u, hUG, hComp, hT2, hHub, hCont⟩
  exact @Mathoverflow436946.no_complete_huber_topology_padic p hp
    ⟨u, ⟨hUG, hComp, hT2, hHub⟩, hCont⟩
