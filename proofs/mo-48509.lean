import OMAStatements.S_mo_48509
open Ideal.Quotient (algebraQuotientOfLEComap eq_zero_iff_mem factorₐ mk_surjective)
open Algebra (intTrace lmul trace_apply)
open Multiset (mem_toFinset sum_add)
open Ideal (dvd_iff_le isUnit_iff mul_le_right mul_top)
open Submodule (liftQ mem_sup mem_top mkQ)
open LinearMap (comp_add comp_apply comp_assoc comp_id id_apply id_comp ker ker_eq_bot mem_ker mulLeft mul_apply' range range_eq_top trace trace_comp_comm')

open OMA.S_mo_48509

namespace MO48509

/-- The trace is additive along a short exact sequence of finite-dimensional vector spaces
with compatible endomorphisms. -/
theorem trace_ses {k U V W : Type*} [Field k] [AddCommGroup U] [Module k U] [AddCommGroup V]
    [Module k V] [AddCommGroup W] [Module k W] [FiniteDimensional k U] [FiniteDimensional k V]
    [FiniteDimensional k W] (i : U →ₗ[k] V) (q : V →ₗ[k] W) (hi : Function.Injective i)
    (hq : Function.Surjective q) (hex : ∀ v, q v = 0 → ∃ u, i u = v) (hqi : ∀ u, q (i u) = 0)
    (fU : U →ₗ[k] U) (fV : V →ₗ[k] V) (fW : W →ₗ[k] W)
    (h1 : fV ∘ₗ i = i ∘ₗ fU) (h2 : q ∘ₗ fV = fW ∘ₗ q) :
    trace k V fV = trace k U fU + trace k W fW := by
  obtain ⟨s, hs⟩ := q.exists_rightInverse_of_surjective (range_eq_top.mpr hq)
  obtain ⟨r, hr⟩ := i.exists_leftInverse_of_injective (ker_eq_bot.mpr hi)
  set r' : V →ₗ[k] U := r ∘ₗ (LinearMap.id - s ∘ₗ q) with hr'def
  have hr' : r' ∘ₗ i = LinearMap.id := by
    ext u
    have : r (i u) = u := by rw [← comp_apply r i, hr, id_apply]
    simp [r', hqi u, this]
  have hsplit : i ∘ₗ r' + s ∘ₗ q = LinearMap.id := by
    ext v
    have hv : q (v - s (q v)) = 0 := by
      rw [map_sub, ← comp_apply q s, hs, id_apply, sub_self]
    obtain ⟨u, hu⟩ := hex _ hv
    have : r' v = u := by
      simp only [r', comp_apply, LinearMap.sub_apply, id_apply]
      rw [← hu, ← comp_apply r i, hr, id_apply]
    simp only [LinearMap.add_apply, comp_apply, id_apply, this, hu]
    abel
  have e1 : trace k V (fV ∘ₗ i ∘ₗ r') = trace k U fU := by
    rw [← comp_assoc, trace_comp_comm' r' (fV ∘ₗ i), h1,
      ← comp_assoc, hr', id_comp]
  have e2 : trace k V (fV ∘ₗ s ∘ₗ q) = trace k W fW := by
    rw [← comp_assoc, trace_comp_comm' q (fV ∘ₗ s), ← comp_assoc,
      h2, comp_assoc, hs, comp_id]
  calc trace k V fV = trace k V (fV ∘ₗ (i ∘ₗ r' + s ∘ₗ q)) := by
        rw [hsplit, comp_id]
    _ = _ := by rw [comp_add, map_add, e1, e2]


section Ideals

variable {R S : Type*} [CommRing R] [CommRing S] [Algebra R S]

open scoped Classical in
/-- The trace of `x mod I` over `R ⧸ p`, when `S ⧸ I` is an `R ⧸ p`-algebra (junk `0` otherwise). -/
noncomputable def T (p : Ideal R) (I : Ideal S) (x : S) : R ⧸ p :=
  if h : p ≤ I.comap (algebraMap R S) then
    @Algebra.trace (R ⧸ p) (S ⧸ I) _ _ (algebraQuotientOfLEComap h)
      (Ideal.Quotient.mk I x)
  else 0

theorem T_eq (p : Ideal R) (I : Ideal S) (h : p ≤ I.comap (algebraMap R S)) (x : S) :
    T p I x = @Algebra.trace (R ⧸ p) (S ⧸ I) _ _ (algebraQuotientOfLEComap h)
      (Ideal.Quotient.mk I x) := dif_pos h

theorem T_top (p : Ideal R) (x : S) : T p (⊤ : Ideal S) x = 0 := by
  have h : p ≤ (⊤ : Ideal S).comap (algebraMap R S) := by simp
  rw [T_eq p ⊤ h, eq_zero_iff_mem.mpr mem_top, map_zero]

theorem le_sup_of_notMem [IsDedekindDomain S] {P J : Ideal S} (hP : Irreducible P)
    (hJ : J ≠ ⊥) {a : S} (haJ : a ∈ J) (ha : a ∉ P * J) : J ≤ Ideal.span {a} ⊔ P * J := by
  set K := Ideal.span {a} ⊔ P * J with hK
  have hKJ : K ≤ J := sup_le ((Ideal.span_singleton_le_iff_mem _).mpr haJ) mul_le_right
  have hPJK : P * J ≤ K := le_sup_right
  obtain ⟨M, hM⟩ := dvd_iff_le.mpr hKJ
  obtain ⟨N, hN⟩ := dvd_iff_le.mpr hPJK
  have hPMN : P = M * N := by
    have h1 : J * P = J * (M * N) := by rw [mul_comm J P, hN, hM, mul_assoc]
    exact mul_left_cancel₀ hJ h1
  rcases hP.isUnit_or_isUnit hPMN with hMu | hNu
  · rw [isUnit_iff] at hMu
    rw [hM, hMu, mul_top]
  · rw [isUnit_iff] at hNu
    exfalso
    apply ha
    rw [hN, hNu, mul_top]
    exact Ideal.mem_sup_left (Ideal.mem_span_singleton_self a)

theorem T_mul [IsDedekindDomain S] [Module.Finite R S] (p : Ideal R) [p.IsMaximal]
    (P J : Ideal S) [hPm : P.IsMaximal] (hP0 : P ≠ ⊥) (hJ0 : J ≠ ⊥)
    (h : p ≤ (P * J).comap (algebraMap R S)) (x : S) :
    T p (P * J) x = T p P x + T p J x := by
  have hJ : p ≤ J.comap (algebraMap R S) := h.trans (Ideal.comap_mono mul_le_right)
  have hP : p ≤ P.comap (algebraMap R S) := h.trans (Ideal.comap_mono Ideal.mul_le_left)
  rw [T_eq p _ h, T_eq p _ hJ, T_eq p _ hP]
  let : Field (R ⧸ p) := Ideal.Quotient.field p
  let A1 := algebraQuotientOfLEComap h
  let A2 := algebraQuotientOfLEComap hJ
  let A3 := algebraQuotientOfLEComap hP
  have : IsScalarTower R (R ⧸ p) (S ⧸ (P * J)) := IsScalarTower.of_algebraMap_eq' rfl
  have : IsScalarTower R (R ⧸ p) (S ⧸ J) := IsScalarTower.of_algebraMap_eq' rfl
  have : IsScalarTower R (R ⧸ p) (S ⧸ P) := IsScalarTower.of_algebraMap_eq' rfl
  have : Module.Finite (R ⧸ p) (S ⧸ (P * J)) := Module.Finite.of_restrictScalars_finite R _ _
  have : Module.Finite (R ⧸ p) (S ⧸ J) := Module.Finite.of_restrictScalars_finite R _ _
  have : Module.Finite (R ⧸ p) (S ⧸ P) := Module.Finite.of_restrictScalars_finite R _ _
  have hsurj : Function.Surjective (algebraMap R (R ⧸ p)) := mk_surjective
  have hPirr : Irreducible P :=
    ((Ideal.prime_iff_isPrime hP0).mpr hPm.isPrime).irreducible
  obtain ⟨a, haJ, haPJ⟩ : ∃ a ∈ J, a ∉ P * J := by
    have hlt : P * J < J := by
      refine lt_of_le_of_ne mul_le_right (fun heq => ?_)
      have : J * P = J * ⊤ := by rw [mul_comm J P, heq, mul_top]
      exact hPm.ne_top (mul_left_cancel₀ hJ0 this)
    exact SetLike.exists_of_lt hlt
  let f0 : S →ₗ[S] S ⧸ (P * J) := (mkQ (P * J)) ∘ₗ (mulLeft S a)
  have hf0 : P ≤ ker f0 := by
    intro t ht
    simp only [f0, mem_ker, comp_apply, LinearMap.mulLeft_apply,
      Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
    rw [mul_comm a t]
    exact Ideal.mul_mem_mul ht haJ
  let iS : S ⧸ P →ₗ[S] S ⧸ (P * J) := liftQ P f0 hf0
  let i : S ⧸ P →ₗ[R ⧸ p] S ⧸ (P * J) := (iS.restrictScalars R).extendScalarsOfSurjective hsurj
  have hi_mk : ∀ t : S, i (Ideal.Quotient.mk P t) = Ideal.Quotient.mk (P * J) (a * t) :=
    fun t => rfl
  let q : S ⧸ (P * J) →ₗ[R ⧸ p] S ⧸ J :=
    ((factorₐ R (mul_le_right : P * J ≤ J)).toLinearMap).extendScalarsOfSurjective
      hsurj
  have hq_mk : ∀ t : S, q (Ideal.Quotient.mk (P * J) t) = Ideal.Quotient.mk J t := fun t => rfl
  have hqi : ∀ u, q (i u) = 0 := by
    intro u
    obtain ⟨t, rfl⟩ := mk_surjective u
    rw [hi_mk, hq_mk]
    exact eq_zero_iff_mem.mpr (J.mul_mem_right t haJ)
  have hqs : Function.Surjective q := by
    intro w
    obtain ⟨t, rfl⟩ := mk_surjective w
    exact ⟨_, hq_mk t⟩
  have hiinj : Function.Injective i := by
    rw [← ker_eq_bot, LinearMap.ker_eq_bot']
    intro u hu
    obtain ⟨t, rfl⟩ := mk_surjective u
    rw [hi_mk, eq_zero_iff_mem] at hu
    rw [eq_zero_iff_mem]
    by_contra htP
    obtain ⟨y, z, hz, hyz⟩ := hPm.exists_inv htP
    apply haPJ
    have hae : a = y * (a * t) + z * a := by linear_combination (-a) * hyz
    rw [hae]
    exact add_mem (Ideal.mul_mem_left _ y hu) (Ideal.mul_mem_mul hz haJ)
  have hex : ∀ v, q v = 0 → ∃ u, i u = v := by
    intro v hv
    obtain ⟨t, rfl⟩ := mk_surjective v
    rw [hq_mk, eq_zero_iff_mem] at hv
    have ht := le_sup_of_notMem hPirr hJ0 haJ haPJ hv
    obtain ⟨y, hy, z, hz, hyz⟩ := mem_sup.mp ht
    obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton'.mp hy
    refine ⟨Ideal.Quotient.mk P c, ?_⟩
    rw [hi_mk, Ideal.Quotient.eq]
    have hc : a * c - t = -z := by rw [← hyz]; ring
    rw [hc]
    exact neg_mem hz
  have h1 : (lmul (R ⧸ p) (S ⧸ (P * J)) (Ideal.Quotient.mk _ x)) ∘ₗ i =
      i ∘ₗ (lmul (R ⧸ p) (S ⧸ P) (Ideal.Quotient.mk _ x)) := by
    apply LinearMap.ext
    intro u
    obtain ⟨t, rfl⟩ := mk_surjective u
    simp only [comp_apply, Algebra.coe_lmul_eq_mul, mul_apply']
    rw [← map_mul, hi_mk, hi_mk, ← map_mul]
    congr 1
    ring
  have h2 : q ∘ₗ (lmul (R ⧸ p) (S ⧸ (P * J)) (Ideal.Quotient.mk _ x)) =
      (lmul (R ⧸ p) (S ⧸ J) (Ideal.Quotient.mk _ x)) ∘ₗ q := by
    apply LinearMap.ext
    intro u
    obtain ⟨t, rfl⟩ := mk_surjective u
    simp only [comp_apply, Algebra.coe_lmul_eq_mul, mul_apply']
    rw [← map_mul, hq_mk, hq_mk, ← map_mul]
  rw [trace_apply, trace_apply, trace_apply]
  exact trace_ses i q hiinj hqs hex hqi _ _ _ h1 h2

theorem T_formula [IsDedekindDomain R] [IsDedekindDomain S] [Module.IsTorsionFree R S]
    [Module.Finite R S] (p : Ideal R) [p.IsMaximal] (hp : p ≠ ⊥) (x : S) (I : Ideal S) :
    p.map (algebraMap R S) ≤ I →
      T p I x = ((UniqueFactorizationMonoid.normalizedFactors I).map (fun Q => T p Q x)).sum := by
  have hpS : p.map (algebraMap R S) ≠ ⊥ :=
    (Ideal.map_eq_bot_iff_of_injective (FaithfulSMul.algebraMap_injective R S)).not.mpr hp
  induction I using UniqueFactorizationMonoid.induction_on_prime with
  | h₁ =>
    intro h
    exact absurd (le_bot_iff.mp (h.trans (le_of_eq Submodule.zero_eq_bot))) hpS
  | h₂ I hI =>
    intro _
    rw [UniqueFactorizationMonoid.normalizedFactors_of_isUnit hI, isUnit_iff.mp hI,
      T_top]
    simp
  | h₃ a P ha hP ih =>
    intro h
    have ha' : p.map (algebraMap R S) ≤ a := h.trans mul_le_right
    have hP0 : P ≠ ⊥ := hP.ne_zero
    have hPm : P.IsMaximal := ((Ideal.isPrime_of_prime hP).isMaximal hP0)
    have ha0 : a ≠ ⊥ := ha
    rw [UniqueFactorizationMonoid.normalizedFactors_mul hP.ne_zero ha,
      UniqueFactorizationMonoid.normalizedFactors_irreducible hP.irreducible, normalize_eq,
      Multiset.map_add, sum_add, Multiset.map_singleton, Multiset.sum_singleton,
      ← ih ha', T_mul p P a hP0 ha0 (Ideal.map_le_iff_le_comap.mp h) x]

end Ideals

end MO48509

theorem OMA.solution : type_of% @OMA.S_mo_48509.main := by
  intro R S K L _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hR
  classical
  have key : ∀ (p : Ideal R) [p.IsMaximal] (x : S),
      Ideal.Quotient.mk p (intTrace R S x) =
        ∑ Q ∈ (UniqueFactorizationMonoid.normalizedFactors (p.map (algebraMap R S))).toFinset,
          (UniqueFactorizationMonoid.normalizedFactors (p.map (algebraMap R S))).count Q •
            MO48509.T p Q x := by
    intro p hpmax x
    have hp : p ≠ ⊥ := Ring.ne_bot_of_isMaximal_of_not_isField hpmax hR
    rw [← Algebra.trace_quotient_eq_of_isDedekindDomain S p x, ← Finset.sum_multiset_map_count,
      ← MO48509.T_formula p hp x _ le_rfl]
    exact (MO48509.T_eq p _ Ideal.le_comap_map x).symm
  constructor
  · intro hsurj p hpmax
    by_contra hcon
    push Not at hcon
    have hp : p ≠ ⊥ := Ring.ne_bot_of_isMaximal_of_not_isField hpmax hR
    have hpS : p.map (algebraMap R S) ≠ ⊥ :=
      (Ideal.map_eq_bot_iff_of_injective (FaithfulSMul.algebraMap_injective R S)).not.mpr hp
    obtain ⟨x, hx⟩ := hsurj 1
    have h := key p x
    rw [hx, map_one] at h
    apply one_ne_zero (α := R ⧸ p)
    rw [h]
    apply Finset.sum_eq_zero
    intro Q hQ
    rw [mem_toFinset, Ideal.mem_normalizedFactors_iff hpS] at hQ
    obtain ⟨hQprime, hQle⟩ := hQ
    have hQ0 : Q ≠ ⊥ := fun h0 => hpS (le_bot_iff.mp (h0 ▸ hQle))
    have hQmax : Q.IsMaximal := hQprime.isMaximal hQ0
    have hcomap : p ≤ Q.comap (algebraMap R S) := Ideal.map_le_iff_le_comap.mp hQle
    have hlies : Q.LiesOver p :=
      ⟨hpmax.eq_of_le (hQprime.comap (algebraMap R S)).ne_top hcomap⟩
    rw [← Ideal.IsDedekindDomain.ramificationIdx_eq_normalizedFactors_count p Q hpS,
      nsmul_eq_mul]
    by_cases hdiv : ringChar (R ⧸ p) ∣ Q.ramificationIdx R
    · rw [(ringChar.spec (R ⧸ p) _).mpr hdiv, zero_mul]
    · have hns := hcon Q hQprime hlies hdiv
      let : Field (R ⧸ p) := Ideal.Quotient.field p
      let : Field (S ⧸ Q) := Ideal.Quotient.field Q
      rw [MO48509.T_eq p Q hcomap x, Algebra.trace_eq_zero_of_not_isSeparable hns,
        LinearMap.zero_apply, mul_zero]
  · intro h
    have hne : ∀ p : Ideal R, p.IsMaximal → ∃ x, intTrace R S x ∉ p := by
      intro p hpmax
      have hp : p ≠ ⊥ := Ring.ne_bot_of_isMaximal_of_not_isField hpmax hR
      have hpS : p.map (algebraMap R S) ≠ ⊥ :=
        (Ideal.map_eq_bot_iff_of_injective (FaithfulSMul.algebraMap_injective R S)).not.mpr hp
      obtain ⟨P0, hP0prime, hP0lies, htame, hsep⟩ := h p hpmax
      have hP0ne : P0 ≠ ⊥ := Ideal.ne_bot_of_liesOver_of_ne_bot hp P0
      have hP0max : P0.IsMaximal := hP0prime.isMaximal hP0ne
      have hle : p ≤ P0.comap (algebraMap R S) := le_of_eq (Ideal.over_def P0 p)
      obtain ⟨Q, hsup, hfac⟩ := Ideal.eq_prime_pow_mul_coprime hpS P0
      obtain ⟨a, ha, b, hb, hab⟩ :=
        mem_sup.mp (hsup ▸ mem_top : (1 : S) ∈ P0 ⊔ Q)
      let : Field (R ⧸ p) := Ideal.Quotient.field p
      let : Field (S ⧸ P0) := Ideal.Quotient.field P0
      have : IsScalarTower R (R ⧸ p) (S ⧸ P0) := IsScalarTower.of_algebraMap_eq' rfl
      have : Module.Finite (R ⧸ p) (S ⧸ P0) := Module.Finite.of_restrictScalars_finite R _ _
      obtain ⟨z, hz⟩ : ∃ z : S ⧸ P0, Algebra.trace (R ⧸ p) (S ⧸ P0) z ≠ 0 := by
        simpa [LinearMap.ext_iff] using Algebra.trace_ne_zero (R ⧸ p) (S ⧸ P0)
      obtain ⟨y, rfl⟩ := mk_surjective z
      refine ⟨b * y, fun hmem => ?_⟩
      have hk := key p (b * y)
      rw [eq_zero_iff_mem.mpr hmem] at hk
      have hP0mem : P0 ∈ (UniqueFactorizationMonoid.normalizedFactors
          (p.map (algebraMap R S))).toFinset := by
        rw [mem_toFinset, Ideal.mem_normalizedFactors_iff hpS]
        exact ⟨hP0prime, Ideal.map_le_iff_le_comap.mpr hle⟩
      have h0 : ∀ Q' ∈ (UniqueFactorizationMonoid.normalizedFactors
          (p.map (algebraMap R S))).toFinset, Q' ≠ P0 →
          (UniqueFactorizationMonoid.normalizedFactors (p.map (algebraMap R S))).count Q' •
            MO48509.T p Q' (b * y) = 0 := by
        intro Q' hQ' hQ'ne
        rw [mem_toFinset, Ideal.mem_normalizedFactors_iff hpS] at hQ'
        obtain ⟨hQ'prime, hQ'le⟩ := hQ'
        have hle' : p ≤ Q'.comap (algebraMap R S) := Ideal.map_le_iff_le_comap.mp hQ'le
        have hbQ' : b ∈ Q' := by
          rw [hfac] at hQ'le
          rcases hQ'prime.mul_le.mp hQ'le with h1 | h1
          · exfalso
            apply hQ'ne
            exact (hP0max.eq_of_le hQ'prime.ne_top (hQ'prime.le_of_pow_le h1)).symm
          · exact h1 hb
        rw [MO48509.T_eq p Q' hle' (b * y),
          eq_zero_iff_mem.mpr (Q'.mul_mem_right y hbQ'), map_zero, smul_zero]
      rw [Finset.sum_eq_single P0 h0 (fun h' => absurd hP0mem h'),
        ← Ideal.IsDedekindDomain.ramificationIdx_eq_normalizedFactors_count p P0 hpS,
        nsmul_eq_mul] at hk
      have hmk : Ideal.Quotient.mk P0 (b * y) = Ideal.Quotient.mk P0 y := by
        rw [Ideal.Quotient.eq]
        have hby : b * y - y = -(a * y) := by linear_combination y * hab
        rw [hby]
        exact neg_mem (P0.mul_mem_right y ha)
      have hT : MO48509.T p P0 (b * y) =
          Algebra.trace (R ⧸ p) (S ⧸ P0) (Ideal.Quotient.mk P0 y) := by
        rw [MO48509.T_eq p P0 hle (b * y), hmk]
      rw [hT] at hk
      have he : ((P0.ramificationIdx R : ℕ) : R ⧸ p) ≠ 0 :=
        fun h0 => htame ((ringChar.spec _ _).mp h0)
      exact mul_ne_zero he hz hk.symm
    rw [← range_eq_top]
    by_contra hrange
    obtain ⟨m, hm, hle⟩ := Ideal.exists_le_maximal (range (intTrace R S)) hrange
    obtain ⟨x, hx⟩ := hne m hm
    exact hx (hle (LinearMap.mem_range_self _ x))
