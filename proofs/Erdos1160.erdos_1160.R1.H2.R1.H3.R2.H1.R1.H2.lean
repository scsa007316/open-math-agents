import OMAReductions.R_Erdos1160_erdos_1160_R1_H2_R1_H3_R2_H1_R1
import Mathlib.Algebra.Group.Fin.Basic
import Mathlib.Algebra.Group.TransferInstance
import Mathlib.Data.Set.Finite.Range
import Mathlib.Data.Setoid.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Group.Hom.Instances
import Mathlib.GroupTheory.Commutator.Basic
import Mathlib.GroupTheory.Abelianization.Defs
import Mathlib.GroupTheory.Sylow
import Mathlib.GroupTheory.SchurZassenhaus
import Mathlib.GroupTheory.PGroup
import Mathlib.GroupTheory.SpecificGroups.Cyclic
import Mathlib.GroupTheory.SemidirectProduct
import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.GroupTheory.Index
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.ZMod.Units
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Algebra.BigOperators.Pi
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FinCases

/-!
# Proof of `Erdos1160.erdos_1160.R1.H2.R1.H3.R2.H1.R1.H2`

Proves `g (2 * (p * r)) ≤ g (2 ^ m)` for all odd primes `3 ≤ p < r` and every `m ≥ 5`
with `2 ^ (m - 1) < 2 * (p * r) < 2 ^ m` (no asymptotic threshold on `m`).

Every group `G` of order `2 * (p * r)` has an index-2 subgroup `K` of order `p * r`
(via `index_two_model`), giving `G ≃* K ⋊ C₂`. Inside `K`, the Sylow `r`-subgroup is normal
and complemented, so `K` is either:
* abelian `ℤ/r × ℤ/p`, admitting `2 × 2 = 4` involutive automorphisms `(x, y) ↦ (±x, ±y)`; or
* the unique non-abelian semidirect product `ℤ/r ⋊_{u₀} ℤ/p` (when `p ∣ r - 1`), admitting
  at most `2` conjugacy classes of involutive automorphisms (`id` and `(x, y) ↦ (-x, y)`),
  after inner conjugation by `(-b, 0)` with `b = a / (2 * (u₀ - 1))`.
Thus `g (2 * (p * r)) ≤ 4 + 2 = 6 ≤ 7 ≤ g (2 ^ m)`.
-/

namespace Erdos1160R1H2R1H3R2H1R1Core

open CategoryTheory

/-- Convert a `MulEquiv` between bundled `FiniteGrp.{0}` objects to a categorical isomorphism. -/
noncomputable def mulEquivToIso {G H : FiniteGrp.{0}} (e : G ≃* H) : G ≅ H where
  hom := FiniteGrp.ofHom e.toMonoidHom
  inv := FiniteGrp.ofHom e.symm.toMonoidHom
  hom_inv_id := by
    ext x
    exact e.symm_apply_apply x
  inv_hom_id := by
    ext x
    exact e.apply_symm_apply x

/-- Convert a categorical isomorphism between bundled `FiniteGrp.{0}` objects to a `MulEquiv`. -/
noncomputable def isoToMulEquiv {G H : FiniteGrp.{0}} (e : G ≅ H) : G ≃* H where
  toFun := e.hom
  invFun := e.inv
  left_inv x := by
    have h := congrFun (congrArg (fun f : G ⟶ G => (f : G → G)) e.hom_inv_id) x
    simpa using h
  right_inv x := by
    have h := congrFun (congrArg (fun f : H ⟶ H => (f : H → H)) e.inv_hom_id) x
    simpa using h
  map_mul' := fun x y => map_mul e.hom.hom.hom x y

/-- Quotient classes of groups of order `n`. -/
def classesOfOrder (n : ℕ) : Set (Quotient (isIsomorphicSetoid FiniteGrp.{0})) :=
  Quotient.mk (isIsomorphicSetoid FiniteGrp.{0}) '' {G : FiniteGrp.{0} | Nat.card G = n}

lemma g_eq_ncard (n : ℕ) : Erdos1160.g n = (classesOfOrder n).ncard := rfl

/-- `classesOfOrder n` is finite for every `n : ℕ` (injects into binary tables on `Fin n`). -/
lemma classesOfOrder_finite (n : ℕ) : (classesOfOrder n).Finite := by
  classical
  let rep : classesOfOrder n → FiniteGrp.{0} := fun c => c.property.choose
  have hrep_card : ∀ c, Nat.card (rep c) = n := fun c => c.property.choose_spec.1
  have hrep_mk : ∀ c, Quotient.mk (isIsomorphicSetoid FiniteGrp.{0}) (rep c) = c.val :=
    fun c => c.property.choose_spec.2
  let eqv : ∀ c, rep c ≃ Fin n := fun c =>
    (Finite.equivFinOfCardEq (hrep_card c))
  let tab : classesOfOrder n → (Fin n → Fin n → Fin n) := fun c i j =>
    eqv c ((eqv c).symm i * (eqv c).symm j)
  have hinj : Function.Injective tab := by
    intro c₁ c₂ htab
    let e : rep c₁ ≃* rep c₂ :=
      { toEquiv := (eqv c₁).trans (eqv c₂).symm
        map_mul' := fun x y => by
          have h := congrFun (congrFun htab (eqv c₁ x)) (eqv c₁ y)
          dsimp only [tab] at h
          simp only [Equiv.symm_apply_apply] at h
          have h' := congrArg (eqv c₂).symm h
          simpa using h' }
    apply Subtype.ext
    rw [← hrep_mk c₁, ← hrep_mk c₂]
    exact Quotient.sound ⟨mulEquivToIso e⟩
  haveI : Finite (classesOfOrder n) := Finite.of_injective tab hinj
  exact Set.toFinite _

lemma g_eq_natCard (n : ℕ) : Erdos1160.g n = Nat.card (classesOfOrder n) := by
  rw [g_eq_ncard, ← Nat.card_coe_set_eq]

/-- Covering bound into `Nat.card ι`. -/
lemma g_le_of_inj {n : ℕ} {ι : Type*} [Finite ι]
    (f : classesOfOrder n → ι) (hf : Function.Injective f) :
    Erdos1160.g n ≤ Nat.card ι := by
  rw [g_eq_natCard n]
  exact Nat.card_le_card_of_injective f hf

/-- In a finite cyclic group `C`, at most `d` elements satisfy `x ^ d = 1` (for `d ≥ 1`). -/
lemma card_pow_eq_one_le_of_cyclic {C : Type*} [Group C] [Finite C] [IsCyclic C]
    {d : ℕ} (hd : 0 < d) :
    Nat.card {x : C // x ^ d = 1} ≤ d := by
  classical
  haveI : Fintype C := Fintype.ofFinite C
  let m := Nat.card C
  have hm : 0 < m := Nat.card_pos
  rcases IsCyclic.exists_generator (α := C) with ⟨g, hg⟩
  have hord : orderOf g = m := orderOf_eq_card_of_forall_mem_zpowers hg
  let g_d := Nat.gcd m d
  have hgd_pos : 0 < g_d := Nat.gcd_pos_of_pos_left d hm
  have hgd_le : g_d ≤ d := Nat.gcd_le_right m hd
  let q := m / g_d
  have hmq : q * g_d = m := Nat.div_mul_cancel (Nat.gcd_dvd_left m d)
  let r := d / g_d
  have hdr : r * g_d = d := Nat.div_mul_cancel (Nat.gcd_dvd_right m d)
  have hcop : Nat.Coprime q r := by
    rw [show q = m / Nat.gcd m d from rfl, show r = d / Nat.gcd m d from rfl]
    exact Nat.coprime_div_gcd_div_gcd hgd_pos
  have hex_k : ∀ x : C, ∃ k : ℕ, k < m ∧ g ^ k = x := fun x => by
    rcases mem_powers_iff_mem_zpowers.mpr (hg x) with ⟨k, hk⟩
    refine ⟨k % m, Nat.mod_lt k hm, ?_⟩
    have hgm : g ^ m = 1 := by rw [← hord]; exact pow_orderOf_eq_one g
    calc
      g ^ (k % m) = (g ^ m) ^ (k / m) * g ^ (k % m) := by simp [hgm]
      _ = g ^ (m * (k / m) + k % m) := by rw [pow_add, pow_mul]
      _ = g ^ k := by rw [Nat.div_add_mod]
      _ = x := hk
  let idx : {x : C // x ^ d = 1} → Fin g_d := fun x =>
    let k := (hex_k x.1).choose
    ⟨k / q, by
      have hklt : k < m := (hex_k x.1).choose_spec.1
      rw [← hmq] at hklt
      exact Nat.div_lt_of_lt_mul hklt⟩
  have hinj : Function.Injective idx := by
    intro x₁ x₂ h
    have hq_dvd : ∀ x : {x : C // x ^ d = 1}, q ∣ (hex_k x.1).choose := fun x => by
      have hk := (hex_k x.1).choose_spec.2
      have h1 : g ^ ((hex_k x.1).choose * d) = 1 := by rw [pow_mul, hk, x.2]
      have hdvd0 : orderOf g ∣ (hex_k x.1).choose * d := orderOf_dvd_iff_pow_eq_one.mpr h1
      have hdvd : m ∣ (hex_k x.1).choose * d := by
        rcases hdvd0 with ⟨t, ht⟩
        exact ⟨t, ht.trans (congrArg (· * t) hord)⟩
      have hdvd_mul : q * g_d ∣ ((hex_k x.1).choose * r) * g_d := by
        rcases hdvd with ⟨t, ht⟩
        refine ⟨t, ?_⟩
        calc
          (hex_k x.1).choose * r * g_d = (hex_k x.1).choose * (r * g_d) := by ring
          _ = (hex_k x.1).choose * d := congrArg ((hex_k x.1).choose * ·) hdr
          _ = m * t := ht
          _ = q * g_d * t := congrArg (· * t) hmq.symm
      have hdvd' : q ∣ (hex_k x.1).choose * r :=
        (Nat.mul_dvd_mul_iff_right hgd_pos).mp hdvd_mul
      exact hcop.dvd_of_dvd_mul_right hdvd'
    have hdiv_eq : (hex_k x₁.1).choose / q = (hex_k x₂.1).choose / q := congrArg Fin.val h
    have hk_eq : (hex_k x₁.1).choose = (hex_k x₂.1).choose := by
      have h1 := Nat.mul_div_cancel' (hq_dvd x₁)
      have h2 := Nat.mul_div_cancel' (hq_dvd x₂)
      rw [← h1, ← h2, hdiv_eq]
    apply Subtype.ext
    rw [← (hex_k x₁.1).choose_spec.2, ← (hex_k x₂.1).choose_spec.2, hk_eq]
  exact (Nat.card_le_card_of_injective idx hinj).trans (by rw [Nat.card_fin]; exact hgd_le)

/-- For any finite abelian group `A` and any finite cyclic group `C`, `|Hom(A, C)| ≤ |A|`. -/
lemma card_hom_cyclic_le_of_comm.{u, v} {A : Type u} {C : Type v}
    [CommGroup A] [Finite A] [Group C] [Finite C] [IsCyclic C] :
    Nat.card (A →* C) ≤ Nat.card A := by
  classical
  letI : CommGroup C := IsCyclic.commGroup
  suffices h : ∀ n : ℕ, ∀ (B : Type u) [CommGroup B] [Finite B],
      Nat.card B = n → Nat.card (B →* C) ≤ n from h (Nat.card A) A rfl
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro B _ _ hB
    have hpos : 0 < n := hB ▸ Nat.card_pos
    by_cases hn1 : n = 1
    · haveI : Subsingleton B := Finite.card_le_one_iff_subsingleton.mp (by omega)
      haveI : Subsingleton (B →* C) := ⟨fun f g => by ext x; rw [Subsingleton.elim x 1, map_one, map_one]⟩
      rw [hn1]
      exact Finite.card_le_one_iff_subsingleton.mpr inferInstance
    · have hgt1 : 1 < n := by omega
      let p := n.minFac
      have hp : p.Prime := Nat.minFac_prime (by omega)
      have : Fact p.Prime := ⟨hp⟩
      letI : Fintype B := Fintype.ofFinite B
      have hdvd : p ∣ Fintype.card B := by
        rw [← Nat.card_eq_fintype_card, hB]
        exact Nat.minFac_dvd n
      rcases exists_prime_orderOf_dvd_card p hdvd with ⟨x, hx⟩
      let N : Subgroup B := Subgroup.zpowers x
      have hNcard : Nat.card N = p := by rw [Nat.card_zpowers, hx]
      have hQmul : Nat.card N * Nat.card (B ⧸ N) = n := by
        change Nat.card N * N.index = n
        rw [Subgroup.card_mul_index, hB]
      have hQlt : Nat.card (B ⧸ N) < n := by
        have hp2 : 2 ≤ p := hp.two_le
        have hqpos : 0 < Nat.card (B ⧸ N) := Nat.card_pos
        rw [hNcard] at hQmul
        nlinarith
      have hQbound : Nat.card (B ⧸ N →* C) ≤ Nat.card (B ⧸ N) :=
        ih (Nat.card (B ⧸ N)) hQlt (B ⧸ N) rfl
      have hNbound : Nat.card (N →* C) ≤ p := by
        let ev : (N →* C) → {c : C // c ^ p = 1} := fun φ =>
          ⟨φ ⟨x, Subgroup.mem_zpowers x⟩, by
            rw [← map_pow]
            have : (⟨x, Subgroup.mem_zpowers x⟩ : N) ^ p = 1 := by
              ext; simp [← hx, pow_orderOf_eq_one]
            rw [this, map_one]⟩
        have hev : Function.Injective ev := by
          intro f g hfg
          ext ⟨y, hy⟩
          rcases Subgroup.mem_zpowers_iff.mp hy with ⟨k, rfl⟩
          have heq : f ⟨x, Subgroup.mem_zpowers x⟩ = g ⟨x, Subgroup.mem_zpowers x⟩ :=
            congrArg Subtype.val hfg
          have hmem : (⟨x ^ k, Subgroup.mem_zpowers_iff.mpr ⟨k, rfl⟩⟩ : N) =
              (⟨x, Subgroup.mem_zpowers x⟩ : N) ^ k := by ext; simp
          rw [hmem, map_zpow, map_zpow, heq]
        exact (Nat.card_le_card_of_injective ev hev).trans (card_pow_eq_one_le_of_cyclic hp.pos)
      let res : (B →* C) → (N →* C) := fun φ => φ.comp N.subtype
      have : Finite (B →* C) := Finite.of_injective DFunLike.coe DFunLike.coe_injective
      have : Finite (N →* C) := Finite.of_injective DFunLike.coe DFunLike.coe_injective
      have : Finite (B ⧸ N →* C) := Finite.of_injective DFunLike.coe DFunLike.coe_injective
      letI : Fintype (B →* C) := Fintype.ofFinite _
      letI : Fintype (N →* C) := Fintype.ofFinite _
      letI : Fintype (B ⧸ N →* C) := Fintype.ofFinite _
      have hfib : ∀ ψ : N →* C,
          Nat.card {φ : B →* C // res φ = ψ} ≤ Nat.card (B ⧸ N →* C) := by
        intro ψ
        by_cases hne : Nonempty {φ : B →* C // res φ = ψ}
        · rcases hne with ⟨⟨φ₀, hφ₀⟩⟩
          let diff : {φ : B →* C // res φ = ψ} → (B ⧸ N →* C) := fun φ =>
            QuotientGroup.lift N
              { toFun := fun b => φ.1 b * (φ₀ b)⁻¹
                map_one' := by simp
                map_mul' := fun u v => by
                  simp only [map_mul, mul_inv]
                  exact mul_mul_mul_comm _ _ _ _ }
              (fun b hb => by
                have h1 : φ.1 b = ψ ⟨b, hb⟩ := congrArg (fun f => f ⟨b, hb⟩) φ.2
                have h2 : φ₀ b = ψ ⟨b, hb⟩ := congrArg (fun f => f ⟨b, hb⟩) hφ₀
                simp [h1, h2])
          have hdiff : Function.Injective diff := by
            intro φ₁ φ₂ h
            apply Subtype.ext
            ext b
            have hb := congrArg (fun f : B ⧸ N →* C => f (b : B ⧸ N)) h
            simp only [diff, QuotientGroup.lift_mk, MonoidHom.coe_mk, OneHom.coe_mk] at hb
            exact mul_right_cancel hb
          exact Nat.card_le_card_of_injective diff hdiff
        · haveI : IsEmpty {φ : B →* C // res φ = ψ} := not_nonempty_iff.mp hne
          simp
      calc
        Nat.card (B →* C)
          = Nat.card ((ψ : N →* C) × {φ : B →* C // res φ = ψ}) := by
              refine Nat.card_congr ?_
              exact
                { toFun := fun φ => ⟨res φ, ⟨φ, rfl⟩⟩
                  invFun := fun p => p.2.1
                  left_inv := fun _ => rfl
                  right_inv := fun ⟨ψ, ⟨φ, h⟩⟩ => by subst h; rfl }
        _ = Fintype.card ((ψ : N →* C) × {φ : B →* C // res φ = ψ}) := Nat.card_eq_fintype_card
        _ = ∑ ψ : N →* C, Fintype.card {φ : B →* C // res φ = ψ} := Fintype.card_sigma
        _ ≤ ∑ _ψ : N →* C, Nat.card (B ⧸ N →* C) := by
            refine Finset.sum_le_sum fun ψ _ => ?_
            rw [← Nat.card_eq_fintype_card]
            exact hfib ψ
        _ = Nat.card (N →* C) * Nat.card (B ⧸ N →* C) := by
            simp [Nat.card_eq_fintype_card]
        _ ≤ p * Nat.card (B ⧸ N) := Nat.mul_le_mul hNbound hQbound
        _ = n := by rw [← hNcard, hQmul]

/-- Explicit isomorphism `MulAut (Multiplicative (ZMod n)) ≃* (ZMod n)ˣ` for `n ≠ 0`. -/
def mulAutZModEquivUnits (n : ℕ) [NeZero n] :
    MulAut (Multiplicative (ZMod n)) ≃* (ZMod n)ˣ where
  toFun φ :=
    { val := (φ (Multiplicative.ofAdd 1)).toAdd
      inv := (φ.symm (Multiplicative.ofAdd 1)).toAdd
      val_inv := by
        have h : ∀ k : ZMod n,
            (φ (Multiplicative.ofAdd k)).toAdd = k * (φ (Multiplicative.ofAdd 1)).toAdd := by
          intro k
          have hk : Multiplicative.ofAdd k = (Multiplicative.ofAdd (1 : ZMod n)) ^ k.val := by
            rw [← ofAdd_nsmul, nsmul_eq_mul, mul_one, ZMod.natCast_zmod_val]
          rw [hk, map_pow, toAdd_pow, nsmul_eq_mul, ZMod.natCast_zmod_val]
        have h1 := h (φ.symm (Multiplicative.ofAdd 1)).toAdd
        simp only [ofAdd_toAdd, MulEquiv.apply_symm_apply, toAdd_ofAdd] at h1
        rw [mul_comm]
        exact h1.symm
      inv_val := by
        have h : ∀ k : ZMod n,
            (φ.symm (Multiplicative.ofAdd k)).toAdd =
              k * (φ.symm (Multiplicative.ofAdd 1)).toAdd := by
          intro k
          have hk : Multiplicative.ofAdd k = (Multiplicative.ofAdd (1 : ZMod n)) ^ k.val := by
            rw [← ofAdd_nsmul, nsmul_eq_mul, mul_one, ZMod.natCast_zmod_val]
          rw [hk, map_pow, toAdd_pow, nsmul_eq_mul, ZMod.natCast_zmod_val]
        have h1 := h (φ (Multiplicative.ofAdd 1)).toAdd
        simp only [ofAdd_toAdd, MulEquiv.symm_apply_apply, toAdd_ofAdd] at h1
        rw [mul_comm]
        exact h1.symm }
  invFun u :=
    { toFun := fun x => Multiplicative.ofAdd (x.toAdd * (u : ZMod n))
      invFun := fun x => Multiplicative.ofAdd (x.toAdd * (u⁻¹ : (ZMod n)ˣ))
      left_inv := fun x => by simp [mul_assoc]
      right_inv := fun x => by simp [mul_assoc]
      map_mul' := fun x y => by simp [add_mul, ofAdd_add] }
  left_inv φ := by
    ext x
    have hk : x = (Multiplicative.ofAdd (1 : ZMod n)) ^ x.toAdd.val := by
      rw [← ofAdd_nsmul, nsmul_eq_mul, mul_one, ZMod.natCast_zmod_val, ofAdd_toAdd]
    change (Multiplicative.ofAdd (x.toAdd * (φ (Multiplicative.ofAdd 1)).toAdd)) = φ x
    conv_rhs => rw [hk, map_pow]
    apply Multiplicative.toAdd.injective
    simp [toAdd_pow, nsmul_eq_mul, ZMod.natCast_zmod_val]
  right_inv u := by
    ext
    simp
  map_mul' φ ψ := by
    ext
    change (φ (ψ (Multiplicative.ofAdd 1))).toAdd =
      (φ (Multiplicative.ofAdd 1)).toAdd * (ψ (Multiplicative.ofAdd 1)).toAdd
    have hk : ψ (Multiplicative.ofAdd 1) =
        (Multiplicative.ofAdd (1 : ZMod n)) ^ (ψ (Multiplicative.ofAdd 1)).toAdd.val := by
      rw [← ofAdd_nsmul, nsmul_eq_mul, mul_one, ZMod.natCast_zmod_val, ofAdd_toAdd]
    conv_lhs => rw [hk, map_pow]
    simp [toAdd_pow, nsmul_eq_mul, ZMod.natCast_zmod_val, mul_comm]

/-- Any group of order `h * p ^ e` with `p` prime, `1 ≤ e`, and `0 < h < p` splits as a
semidirect product `P ⋊ H` with `|P| = p ^ e` and `|H| = h`. -/
lemma split_unique_sylow {G : Type} [Group G] [Finite G] {h p e : ℕ}
    (hp : p.Prime) (_he : 1 ≤ e) (hh : 0 < h) (hlt : h < p)
    (hcard : Nat.card G = h * p ^ e) :
    ∃ (P H : Subgroup G) (_ : P.Normal),
      Nat.card P = p ^ e ∧ Nat.card H = h ∧ P.IsComplement' H := by
  classical
  haveI : Fact p.Prime := ⟨hp⟩
  haveI : Fintype G := Fintype.ofFinite G
  let P : Sylow p G := default
  have hcop : Nat.Coprime h p := (hp.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt hh hlt)).symm
  have hfac : (Nat.card G).factorization p = e := by
    rw [hcard, Nat.factorization_mul hh.ne' (pow_ne_zero e hp.ne_zero),
      Finsupp.coe_add, Pi.add_apply, hp.factorization_pow, Finsupp.single_eq_same]
    have hnd : ¬ p ∣ h := Nat.not_dvd_of_pos_of_lt hh hlt
    rw [Nat.factorization_eq_zero_of_not_dvd hnd, zero_add]
  have hPcard : Nat.card P = p ^ e := by
    rw [P.card_eq_multiplicity, hfac]
  have hPidx : P.toSubgroup.index = h := by
    have hm := P.toSubgroup.card_mul_index
    rw [hPcard, hcard, mul_comm h (p ^ e)] at hm
    exact Nat.eq_of_mul_eq_mul_left (pow_pos hp.pos e) hm
  have hns_dvd : Nat.card (Sylow p G) ∣ h := by
    rw [← hPidx]
    exact P.card_dvd_index
  have hns_mod : Nat.card (Sylow p G) ≡ 1 [MOD p] := card_sylow_modEq_one p G
  have hns_pos : 0 < Nat.card (Sylow p G) := Nat.card_pos
  have hns_le : Nat.card (Sylow p G) ≤ h := Nat.le_of_dvd hh hns_dvd
  have hns_eq : Nat.card (Sylow p G) = 1 := by
    rw [Nat.ModEq] at hns_mod
    have h1 : Nat.card (Sylow p G) % p = Nat.card (Sylow p G) := Nat.mod_eq_of_lt (by omega)
    have h2 : 1 % p = 1 := Nat.mod_eq_of_lt hp.one_lt
    omega
  haveI : Subsingleton (Sylow p G) := Finite.card_le_one_iff_subsingleton.mp hns_eq.le
  haveI : P.toSubgroup.Normal := P.normal_of_subsingleton
  have hcop_idx : Nat.Coprime (Nat.card P.toSubgroup) P.toSubgroup.index := by
    rw [hPcard, hPidx]
    exact hcop.symm.pow_left e
  rcases Subgroup.exists_right_complement'_of_coprime hcop_idx with ⟨H, hcomp⟩
  have hHcard : Nat.card H = h := by
    have hm := hcomp.card_mul_card
    rw [hPcard, hcard, mul_comm h (p ^ e)] at hm
    exact Nat.eq_of_mul_eq_mul_left (pow_pos hp.pos e) hm
  exact ⟨P.toSubgroup, H, inferInstance, hPcard, hHcard, hcomp⟩

/-- Conjugating the action of a semidirect product by `c : MulAut N` yields an isomorphic group. -/
def semidirectConjEquiv {N H : Type*} [Group N] [Group H]
    {φ₁ φ₂ : H →* MulAut N} (c : MulAut N)
    (hc : ∀ h : H, φ₂ h = c * φ₁ h * c⁻¹) :
    SemidirectProduct N H φ₁ ≃* SemidirectProduct N H φ₂ where
  toFun x := ⟨c x.left, x.right⟩
  invFun x := ⟨c.symm x.left, x.right⟩
  left_inv x := by ext <;> simp
  right_inv x := by ext <;> simp
  map_mul' x y := by
    ext
    · simp [SemidirectProduct.mul_left, hc x.right, MulAut.mul_apply]
    · simp

end Erdos1160R1H2R1H3R2H1R1Core

namespace Erdos1160R1H2R1H3R2H1R1H2

open Erdos1160R1H2R1H3R2H1R1Core
open CategoryTheory

/-- Element-order counting invariant `c_k(G) = |{x : G // x ^ k = 1}|`. -/
noncomputable def cPow (k : ℕ) (G : Type*) [Group G] : ℕ :=
  Nat.card {x : G // x ^ k = 1}

lemma cPow_congr {k : ℕ} {G H : Type*} [Group G] [Group H] (e : G ≃* H) :
    cPow k G = cPow k H :=
  Nat.card_congr
    { toFun := fun x => ⟨e x.1, by rw [← map_pow, x.2, map_one]⟩
      invFun := fun y => ⟨e.symm y.1, by rw [← map_pow, y.2, map_one]⟩
      left_inv := fun x => Subtype.ext (e.symm_apply_apply x.1)
      right_inv := fun y => Subtype.ext (e.apply_symm_apply y.1) }

lemma cPow_prod {k : ℕ} {G H : Type*} [Group G] [Group H] :
    cPow k (G × H) = cPow k G * cPow k H := by
  rw [cPow, cPow, cPow, ← Nat.card_prod]
  exact Nat.card_congr
    { toFun := fun x => (⟨x.1.1, congrArg Prod.fst x.2⟩, ⟨x.1.2, congrArg Prod.snd x.2⟩)
      invFun := fun p => ⟨(p.1.1, p.2.1), Prod.ext p.1.2 p.2.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }

lemma cPow_zmod_pow_two (e j : ℕ) :
    cPow (2 ^ j) (Multiplicative (ZMod (2 ^ e))) = 2 ^ min e j := by
  have : NeZero (2 ^ e) := ⟨by positivity⟩
  let s := e - min e j
  have hadd : min e j + s = e := by omega
  let toSub : Fin (2 ^ min e j) → {x : Multiplicative (ZMod (2 ^ e)) // x ^ (2 ^ j) = 1} :=
    fun t => ⟨Multiplicative.ofAdd ((t.1 * 2 ^ s : ℕ) : ZMod (2 ^ e)), by
      apply Multiplicative.toAdd.injective
      rw [toAdd_pow, toAdd_ofAdd, toAdd_one, nsmul_eq_mul, ← Nat.cast_mul,
        ZMod.natCast_eq_zero_iff]
      have hd : 2 ^ e ∣ 2 ^ j * 2 ^ s := by
        rw [← pow_add]
        exact Nat.pow_dvd_pow 2 (by omega)
      rw [show 2 ^ j * (t.1 * 2 ^ s) = t.1 * (2 ^ j * 2 ^ s) by ring]
      exact dvd_mul_of_dvd_right hd t.1⟩
  have hbij : Function.Bijective toSub := by
    constructor
    · intro t₁ t₂ h
      have hv := congrArg (fun z => z.1.toAdd.val) h
      simp only [toSub, toAdd_ofAdd] at hv
      have hlt₁ : t₁.1 * 2 ^ s < 2 ^ e :=
        calc
          t₁.1 * 2 ^ s < 2 ^ min e j * 2 ^ s := Nat.mul_lt_mul_of_pos_right t₁.2 (by positivity)
          _ = 2 ^ (min e j + s) := (pow_add _ _ _).symm
          _ = 2 ^ e := congrArg (2 ^ ·) hadd
      have hlt₂ : t₂.1 * 2 ^ s < 2 ^ e :=
        calc
          t₂.1 * 2 ^ s < 2 ^ min e j * 2 ^ s := Nat.mul_lt_mul_of_pos_right t₂.2 (by positivity)
          _ = 2 ^ (min e j + s) := (pow_add _ _ _).symm
          _ = 2 ^ e := congrArg (2 ^ ·) hadd
      rw [ZMod.val_natCast_of_lt hlt₁, ZMod.val_natCast_of_lt hlt₂] at hv
      exact Fin.ext (Nat.eq_of_mul_eq_mul_right (by positivity) hv)
    · rintro ⟨x, hx⟩
      have h0 : 2 ^ e ∣ 2 ^ j * x.toAdd.val := by
        have hx' := congrArg Multiplicative.toAdd hx
        rw [toAdd_pow, toAdd_one, nsmul_eq_mul, ← ZMod.natCast_zmod_val x.toAdd,
          ← Nat.cast_mul, ZMod.natCast_eq_zero_iff] at hx'
        exact hx'
      have hsdvd : 2 ^ s ∣ x.toAdd.val := by
        by_cases hle : e ≤ j
        · have hs0 : s = 0 := by omega
          simp [hs0]
        · have hm : min e j = j := by omega
          have heq : 2 ^ j * 2 ^ s = 2 ^ e := by
            rw [← pow_add, ← hm]; exact congrArg (2 ^ ·) hadd
          have h0' : 2 ^ j * 2 ^ s ∣ 2 ^ j * x.toAdd.val := by
            rcases h0 with ⟨q, hq⟩
            exact ⟨q, hq.trans (congrArg (· * q) heq.symm)⟩
          exact (Nat.mul_dvd_mul_iff_left (by positivity)).mp h0'
      rcases hsdvd with ⟨k, hk⟩
      have hklt : k < 2 ^ min e j := by
        have hxlt : x.toAdd.val < 2 ^ e := ZMod.val_lt x.toAdd
        rw [hk, ← hadd, pow_add, mul_comm (2 ^ min e j)] at hxlt
        exact Nat.lt_of_mul_lt_mul_left hxlt
      refine ⟨⟨k, hklt⟩, Subtype.ext (Multiplicative.toAdd.injective ?_)⟩
      simp only [toSub, toAdd_ofAdd, mul_comm k, ← hk, ZMod.natCast_zmod_val]
  rw [cPow, ← Nat.card_congr (Equiv.ofBijective toSub hbij), Nat.card_fin]

/-- Explicit lower bound `7 ≤ g (2 ^ m)` for all `m ≥ 5` via 7 abelian groups `Gᵢ × C_{2^(m-5)}`,
separated by `(c₂, c₄, c₈)` after cancelling the positive factor `c_{2^j}(C_{2^(m-5)})`. -/
lemma seven_le_g_two_pow {m : ℕ} (hm : 5 ≤ m) : 7 ≤ Erdos1160.g (2 ^ m) := by
  let d := m - 5
  have hmd : 5 + d = m := by omega
  let C : ℕ → Type := fun e => Multiplicative (ZMod (2 ^ e))
  let B : Fin 7 → FiniteGrp.{0}
    | ⟨0, _⟩ => FiniteGrp.of (C 5)
    | ⟨1, _⟩ => FiniteGrp.of (C 4 × C 1)
    | ⟨2, _⟩ => FiniteGrp.of (C 3 × C 2)
    | ⟨3, _⟩ => FiniteGrp.of (C 3 × C 1 × C 1)
    | ⟨4, _⟩ => FiniteGrp.of (C 2 × C 2 × C 1)
    | ⟨5, _⟩ => FiniteGrp.of (C 2 × C 1 × C 1 × C 1)
    | ⟨6, _⟩ => FiniteGrp.of (C 1 × C 1 × C 1 × C 1 × C 1)
  let G : Fin 7 → FiniteGrp.{0} := fun i => FiniteGrp.of (B i × C d)
  have hC : ∀ e, Nat.card (C e) = 2 ^ e := fun e => by
    rw [show C e = Multiplicative (ZMod (2 ^ e)) from rfl,
      Nat.card_congr Multiplicative.toAdd, Nat.card_zmod]
  have hof : ∀ (X : Type) [Group X] [Finite X], Nat.card (FiniteGrp.of X) = Nat.card X :=
    fun _ => rfl
  have hcof : ∀ k (X : Type) [Group X] [Finite X], cPow k (FiniteGrp.of X) = cPow k X :=
    fun _ _ => rfl
  have hBord : ∀ i : Fin 7, Nat.card (B i) = 2 ^ 5 := fun i => by
    fin_cases i <;> simp only [B, hof, Nat.card_prod, hC] <;> norm_num
  have hord : ∀ i : Fin 7, Nat.card (G i) = 2 ^ m := fun i => by
    dsimp only [G]
    rw [hof, Nat.card_prod, hBord i, hC d, ← pow_add, hmd]
  let inv : Fin 7 → ℕ × ℕ × ℕ := fun i =>
    (cPow (2 ^ 1) (B i), cPow (2 ^ 2) (B i), cPow (2 ^ 3) (B i))
  have hinv_inj : Function.Injective inv := by
    intro i j hij
    fin_cases i <;> fin_cases j <;>
      simp only [inv, B, C, hcof, cPow_prod, cPow_zmod_pow_two] at hij <;>
      first | rfl | norm_num at hij
  let mk : Fin 7 → classesOfOrder (2 ^ m) := fun i =>
    ⟨Quotient.mk (isIsomorphicSetoid FiniteGrp.{0}) (G i), ⟨G i, hord i, rfl⟩⟩
  have hmk : Function.Injective mk := by
    intro i j hij
    rcases Quotient.exact (congrArg Subtype.val hij) with ⟨iso⟩
    let e := isoToMulEquiv iso
    have hcancel : ∀ k : ℕ, cPow (2 ^ k) (B i) = cPow (2 ^ k) (B j) := fun k => by
      have hc := cPow_congr (k := 2 ^ k) e
      change cPow (2 ^ k) (B i × C d) = cPow (2 ^ k) (B j × C d) at hc
      have hcd : cPow (2 ^ k) (C d) = 2 ^ min d k := cPow_zmod_pow_two d k
      rw [cPow_prod, cPow_prod, hcd] at hc
      exact Nat.eq_of_mul_eq_mul_right (by positivity) hc
    exact hinv_inj (Prod.ext (hcancel 1) (Prod.ext (hcancel 2) (hcancel 3)))
  have : Finite (classesOfOrder (2 ^ m)) := (classesOfOrder_finite _).to_subtype
  rw [g_eq_natCard]
  simpa [Nat.card_fin] using Nat.card_le_card_of_injective mk hmk

private instance instFiniteSemidirect {N H : Type*} [Group N] [Group H] [Finite N] [Finite H]
    (φ : H →* MulAut N) : Finite (SemidirectProduct N H φ) :=
  Finite.of_equiv (N × H)
    ⟨fun x => ⟨x.1, x.2⟩, fun x => (x.left, x.right), fun _ => rfl, fun _ => rfl⟩

private lemma c2_cases (x : Multiplicative (ZMod 2)) :
    x = 1 ∨ x = Multiplicative.ofAdd (1 : ZMod 2) := by
  rcases (by decide : ∀ u : ZMod 2, u = 0 ∨ u = 1) (Multiplicative.toAdd x) with h0 | h1
  · left; exact Multiplicative.toAdd.injective h0
  · right; exact Multiplicative.toAdd.injective h1

private lemma unit_sq_eq_one_cases {q : ℕ} [Fact q.Prime] (u : (ZMod q)ˣ) (hu : u ^ 2 = 1) :
    u = 1 ∨ u = -1 := by
  have hsq : (u : ZMod q) ^ 2 = 1 := congrArg Units.val hu
  have h0 : ((u : ZMod q) - 1) * ((u : ZMod q) + 1) = 0 := by linear_combination hsq
  rcases mul_eq_zero.mp h0 with h1 | h1
  · left; exact Units.ext (sub_eq_zero.mp h1)
  · right; exact Units.ext (eq_neg_of_add_eq_zero_left h1)

private def mkC2Aut {K : Type*} [Group K] (τ : MulAut K) (hτ2 : τ * τ = 1) :
    Multiplicative (ZMod 2) →* MulAut K where
  toFun k := τ ^ (Multiplicative.toAdd k).val
  map_one' := by simp
  map_mul' x y := by
    rw [show Multiplicative.toAdd (x * y) =
      Multiplicative.toAdd x + Multiplicative.toAdd y from toAdd_mul x y]
    have hsq : ∀ u v : ZMod 2, τ ^ (u + v).val = τ ^ u.val * τ ^ v.val := by
      intro u v
      fin_cases u <;> fin_cases v
      · change τ ^ ((0 : ZMod 2) + 0).val = τ ^ (0 : ZMod 2).val * τ ^ (0 : ZMod 2).val; simp
      · change τ ^ ((0 : ZMod 2) + 1).val = τ ^ (0 : ZMod 2).val * τ ^ (1 : ZMod 2).val; simp
      · change τ ^ ((1 : ZMod 2) + 0).val = τ ^ (1 : ZMod 2).val * τ ^ (0 : ZMod 2).val; simp
      · change τ ^ ((1 : ZMod 2) + 1).val = τ ^ (1 : ZMod 2).val * τ ^ (1 : ZMod 2).val
        rw [show ((1 : ZMod 2) + 1).val = 0 by decide, show (1 : ZMod 2).val = 1 by decide]
        simp [hτ2]
    exact hsq (Multiplicative.toAdd x) (Multiplicative.toAdd y)

private def actRP {p r : ℕ} [NeZero p] [NeZero r] (u : (ZMod r)ˣ) (hup : u ^ p = 1) :
    Multiplicative (ZMod p) →* MulAut (Multiplicative (ZMod r)) :=
  (mulAutZModEquivUnits r).symm.toMonoidHom.comp
    { toFun := fun y => u ^ (Multiplicative.toAdd y).val
      map_one' := by simp
      map_mul' := fun x y => by
        rw [show Multiplicative.toAdd (x * y) =
          Multiplicative.toAdd x + Multiplicative.toAdd y from toAdd_mul x y, ZMod.val_add]
        let s := (Multiplicative.toAdd x).val + (Multiplicative.toAdd y).val
        calc
          u ^ (s % p) = (u ^ p) ^ (s / p) * u ^ (s % p) := by simp [hup]
          _ = u ^ (p * (s / p) + s % p) := by rw [pow_add, pow_mul]
          _ = u ^ s := by rw [Nat.div_add_mod]
          _ = u ^ (Multiplicative.toAdd x).val * u ^ (Multiplicative.toAdd y).val :=
              pow_add u _ _ }

private lemma actRP_apply {p r : ℕ} [NeZero p] [NeZero r] (u : (ZMod r)ˣ) (hup : u ^ p = 1)
    (y : Multiplicative (ZMod p)) (x : Multiplicative (ZMod r)) :
    Multiplicative.toAdd (actRP u hup y x) =
      ((u : ZMod r) ^ (Multiplicative.toAdd y).val) * Multiplicative.toAdd x := by
  change Multiplicative.toAdd x * ((u ^ (Multiplicative.toAdd y).val : (ZMod r)ˣ) : ZMod r) = _
  rw [Units.val_pow_eq_pow_val, mul_comm]

private def invLeftAut {p r : ℕ} [NeZero p] [NeZero r] (u : (ZMod r)ˣ) (hup : u ^ p = 1) :
    MulAut (SemidirectProduct (Multiplicative (ZMod r)) (Multiplicative (ZMod p)) (actRP u hup))
    where
  toFun z := ⟨z.left⁻¹, z.right⟩
  invFun z := ⟨z.left⁻¹, z.right⟩
  left_inv z := by cases z; simp
  right_inv z := by cases z; simp
  map_mul' z₁ z₂ := by
    apply SemidirectProduct.ext
    · change (z₁.left * actRP u hup z₁.right z₂.left)⁻¹ =
        z₁.left⁻¹ * actRP u hup z₁.right z₂.left⁻¹
      rw [mul_inv, map_inv, mul_comm]
    · rfl

private lemma invLeftAut_sq {p r : ℕ} [NeZero p] [NeZero r] (u : (ZMod r)ˣ) (hup : u ^ p = 1) :
    invLeftAut u hup * invLeftAut u hup = 1 := by
  ext z
  · change (z.left⁻¹)⁻¹ = z.left; exact inv_inv _
  · rfl

private def signPairAut {p r : ℕ} [NeZero p] [NeZero r] (b₁ b₂ : Bool) :
    MulAut (Multiplicative (ZMod r) × Multiplicative (ZMod p)) where
  toFun z := (if b₁ then z.1 else z.1⁻¹, if b₂ then z.2 else z.2⁻¹)
  invFun z := (if b₁ then z.1 else z.1⁻¹, if b₂ then z.2 else z.2⁻¹)
  left_inv z := by cases b₁ <;> cases b₂ <;> simp
  right_inv z := by cases b₁ <;> cases b₂ <;> simp
  map_mul' z₁ z₂ := by
    apply Prod.ext
    · cases b₁ <;> simp [mul_comm]
    · cases b₂ <;> simp [mul_comm]

private lemma signPairAut_sq {p r : ℕ} [NeZero p] [NeZero r] (b₁ b₂ : Bool) :
    signPairAut (p := p) (r := r) b₁ b₂ * signPairAut b₁ b₂ = 1 := by
  ext z
  · cases b₁ <;> simp [signPairAut]
  · cases b₂ <;> simp [signPairAut]

private lemma exists_pow_eq_of_prime_order {p r : ℕ} [Fact r.Prime] (hp : p.Prime)
    (u₀ u : (ZMod r)ˣ) (hu₀p : u₀ ^ p = 1) (hu₀1 : u₀ ≠ 1) (hup : u ^ p = 1) (hu1 : u ≠ 1) :
    ∃ k : ℕ, 1 ≤ k ∧ k < p ∧ u₀ ^ k = u := by
  let S := {v : (ZMod r)ˣ // v ^ p = 1}
  have hS_le : Nat.card S ≤ p := card_pow_eq_one_le_of_cyclic hp.pos
  have hord : orderOf u₀ = p := by
    rcases hp.eq_one_or_self_of_dvd _ (orderOf_dvd_of_pow_eq_one hu₀p) with h1 | hself
    · exact absurd (orderOf_eq_one_iff.mp h1) hu₀1
    · exact hself
  let g : Fin p → S := fun j => ⟨u₀ ^ j.1, by rw [← pow_mul, mul_comm, pow_mul, hu₀p, one_pow]⟩
  have hginj : Function.Injective g := by
    intro a b hab
    have hpow : u₀ ^ a.1 = u₀ ^ b.1 := congrArg Subtype.val hab
    have hmod : a.1 % orderOf u₀ = b.1 % orderOf u₀ := pow_inj_mod.mp hpow
    rw [Nat.mod_eq_of_lt (hord.symm ▸ a.2), Nat.mod_eq_of_lt (hord.symm ▸ b.2)] at hmod
    exact Fin.ext hmod
  let : Fintype S := Fintype.ofFinite S
  have hcard_ge : p ≤ Fintype.card S := by
    simpa [Fintype.card_fin] using Fintype.card_le_of_injective g hginj
  have hcard_eq : Fintype.card (Fin p) = Fintype.card S := by
    rw [Fintype.card_fin]; have : Fintype.card S = Nat.card S := Nat.card_eq_fintype_card.symm
    omega
  have hgsurj : Function.Surjective g :=
    ((Fintype.bijective_iff_injective_and_card g).mpr ⟨hginj, hcard_eq⟩).2
  rcases hgsurj ⟨u, hup⟩ with ⟨⟨k, hk⟩, hgk⟩
  have hkeq : u₀ ^ k = u := congrArg Subtype.val hgk
  have hkpos : 1 ≤ k := by
    by_contra h0
    have hk0 : k = 0 := by omega
    rw [hk0, pow_zero] at hkeq
    exact hu1 hkeq.symm
  exact ⟨k, hkpos, hk, hkeq⟩

/-- Classification of involutive automorphisms of the non-abelian group `ℤ/r ⋊_{u₀} ℤ/p`:
every `τ` with `τ * τ = 1` is either `1` or conjugate by an inner automorphism to `invLeftAut`. -/
private lemma nonab_c2_conj {p r : ℕ} [Fact p.Prime] [Fact (1 < p)] [Fact r.Prime]
    [NeZero p] [NeZero r] (hp : p.Prime) (hcop : Nat.Coprime p r) (h2r : (2 : ZMod r) ≠ 0)
    (u₀ : (ZMod r)ˣ) (hu₀p : u₀ ^ p = 1) (hu₀1 : u₀ ≠ 1)
    (τ₀ : MulAut (SemidirectProduct (Multiplicative (ZMod r)) (Multiplicative (ZMod p))
      (actRP u₀ hu₀p)))
    (hτ₀2 : τ₀ * τ₀ = 1) :
    τ₀ = 1 ∨ ∃ cAut : MulAut (SemidirectProduct (Multiplicative (ZMod r)) (Multiplicative (ZMod p))
      (actRP u₀ hu₀p)), cAut * τ₀ * cAut⁻¹ = invLeftAut u₀ hu₀p := by
  let Cr := Multiplicative (ZMod r)
  let Cp := Multiplicative (ZMod p)
  let K₀ := SemidirectProduct Cr Cp (actRP u₀ hu₀p)
  have h1val_p : (1 : ZMod p).val = 1 := ZMod.val_one p
  have hτ₀_inv : ∀ z : K₀, τ₀ (τ₀ z) = z := fun z =>
    congrArg (fun f : MulAut K₀ => f z) hτ₀2
  have hτ₀_r : ∀ x : Cr, (τ₀ (SemidirectProduct.inl x)).right = 1 := fun x => by
    have hxr : x ^ r = 1 := by
      apply Multiplicative.toAdd.injective
      rw [toAdd_pow, toAdd_one, nsmul_eq_mul, ZMod.natCast_self, zero_mul]
    have h1 : (τ₀ (SemidirectProduct.inl x)).right ^ r = 1 := by
      change (SemidirectProduct.rightHom (τ₀ (SemidirectProduct.inl x))) ^ r = 1
      rw [← map_pow, ← map_pow, ← map_pow, hxr, map_one, map_one, map_one]
    have h2 : (τ₀ (SemidirectProduct.inl x)).right ^ p = 1 := by
      apply Multiplicative.toAdd.injective
      rw [toAdd_pow, toAdd_one, nsmul_eq_mul, ZMod.natCast_self, zero_mul]
    exact orderOf_eq_one_iff.mp (Nat.eq_one_of_dvd_one (hcop.gcd_eq_one ▸ Nat.dvd_gcd
      (orderOf_dvd_of_pow_eq_one h2) (orderOf_dvd_of_pow_eq_one h1)))
  have hτ₀_inl : ∀ x : Cr, τ₀ (SemidirectProduct.inl x) =
      SemidirectProduct.inl (τ₀ (SemidirectProduct.inl x)).left := fun x =>
    SemidirectProduct.ext rfl (hτ₀_r x)
  let τr : MulAut Cr :=
    { toFun := fun x => (τ₀ (SemidirectProduct.inl x)).left
      invFun := fun x => (τ₀ (SemidirectProduct.inl x)).left
      left_inv := fun x => by
        have := congrArg (fun z => (τ₀ z).left) (hτ₀_inl x).symm
        simpa [hτ₀_inv] using this
      right_inv := fun x => by
        have := congrArg (fun z => (τ₀ z).left) (hτ₀_inl x).symm
        simpa [hτ₀_inv] using this
      map_mul' := fun x₁ x₂ => by
        have h1 : τ₀ (SemidirectProduct.inl (x₁ * x₂)) =
            SemidirectProduct.inl (τ₀ (SemidirectProduct.inl x₁)).left *
            SemidirectProduct.inl (τ₀ (SemidirectProduct.inl x₂)).left := by
          rw [map_mul, map_mul, ← hτ₀_inl x₁, ← hτ₀_inl x₂]
        have h2 : (τ₀ (SemidirectProduct.inl (x₁ * x₂))).left =
            (τ₀ (SemidirectProduct.inl x₁)).left *
              actRP u₀ hu₀p 1 (τ₀ (SemidirectProduct.inl x₂)).left :=
          congrArg SemidirectProduct.left h1
        rwa [map_one, MulAut.one_apply] at h2 }
  let α : (ZMod r)ˣ := mulAutZModEquivUnits r τr
  have hα2 : α ^ 2 = 1 := by
    dsimp only [α]; rw [← map_pow, sq]
    have : τr * τr = 1 := by ext x; exact τr.left_inv x
    rw [this, map_one]
  have hτ₀_left_eq : ∀ x : Cr, τ₀ (SemidirectProduct.inl x) =
      SemidirectProduct.inl (Multiplicative.ofAdd ((α : ZMod r) * Multiplicative.toAdd x)) :=
    fun x => by
      rw [hτ₀_inl x]; apply congrArg SemidirectProduct.inl
      have h1 : τr = (mulAutZModEquivUnits r).symm α :=
        (mulAutZModEquivUnits r).injective (by simp [α])
      have h2 : Multiplicative.toAdd (τr x) = Multiplicative.toAdd x * (α : ZMod r) := by
        rw [h1]; rfl
      exact Multiplicative.toAdd.injective (by
        change Multiplicative.toAdd (τr x) = (α : ZMod r) * Multiplicative.toAdd x
        rw [h2, mul_comm])
  let g : Cp := Multiplicative.ofAdd (1 : ZMod p)
  have hinr_inl : ∀ x : ZMod r,
      (SemidirectProduct.inr g : K₀) * SemidirectProduct.inl (Multiplicative.ofAdd x) =
      SemidirectProduct.inl (Multiplicative.ofAdd ((u₀ : ZMod r) * x)) *
        SemidirectProduct.inr g := fun x => by
    apply SemidirectProduct.ext
    · apply Multiplicative.toAdd.injective
      change Multiplicative.toAdd (1 * actRP u₀ hu₀p g (Multiplicative.ofAdd x)) =
        Multiplicative.toAdd (Multiplicative.ofAdd ((u₀ : ZMod r) * x) * actRP u₀ hu₀p 1 1)
      rw [one_mul, map_one, mul_one, actRP_apply,
        show Multiplicative.toAdd g = 1 from rfl, toAdd_ofAdd, toAdd_ofAdd, h1val_p, pow_one]
    · change g * 1 = 1 * g; rw [one_mul, mul_one]
  have hinl_add : ∀ x y : ZMod r,
      (SemidirectProduct.inl (Multiplicative.ofAdd x) : K₀) *
        SemidirectProduct.inl (Multiplicative.ofAdd y) =
      SemidirectProduct.inl (Multiplicative.ofAdd (x + y)) := fun x y => by
    rw [← map_mul SemidirectProduct.inl]; rfl
  let a : ZMod r := Multiplicative.toAdd (τ₀ (SemidirectProduct.inr g)).left
  let ε : ZMod p := Multiplicative.toAdd (τ₀ (SemidirectProduct.inr g)).right
  have hτ₀_g : τ₀ (SemidirectProduct.inr g) =
      ⟨Multiplicative.ofAdd a, Multiplicative.ofAdd ε⟩ := rfl
  have hε : ε = 1 := by
    have hrel := hinr_inl 1
    rw [mul_one] at hrel
    have h1 : Multiplicative.toAdd (τ₀ ((SemidirectProduct.inr g : K₀) *
        SemidirectProduct.inl (Multiplicative.ofAdd 1))).left =
      Multiplicative.toAdd (τ₀ (SemidirectProduct.inl (Multiplicative.ofAdd (u₀ : ZMod r)) *
        SemidirectProduct.inr g)).left :=
      congrArg (fun z => Multiplicative.toAdd (τ₀ z).left) hrel
    rw [map_mul, map_mul, hτ₀_g, hτ₀_left_eq, hτ₀_left_eq] at h1
    have h2 : a + (u₀ : ZMod r) ^ ε.val * (α : ZMod r) =
        (α : ZMod r) * (u₀ : ZMod r) + a := by
      change Multiplicative.toAdd (Multiplicative.ofAdd a *
          actRP u₀ hu₀p (Multiplicative.ofAdd ε)
            (Multiplicative.ofAdd ((α : ZMod r) * 1))) =
        Multiplicative.toAdd (Multiplicative.ofAdd ((α : ZMod r) * (u₀ : ZMod r)) *
          actRP u₀ hu₀p 1 (Multiplicative.ofAdd a)) at h1
      rw [toAdd_mul, toAdd_mul, actRP_apply, map_one, MulAut.one_apply,
        toAdd_ofAdd, toAdd_ofAdd, toAdd_ofAdd, toAdd_ofAdd, mul_one] at h1
      exact h1
    have h3 : (u₀ : ZMod r) ^ ε.val = (u₀ : ZMod r) := by
      have hsub : ((u₀ : ZMod r) ^ ε.val - (u₀ : ZMod r)) * (α : ZMod r) = 0 := by
        linear_combination h2
      exact sub_eq_zero.mp ((mul_eq_zero.mp hsub).resolve_right α.ne_zero)
    have hord : orderOf u₀ = p := by
      rcases hp.eq_one_or_self_of_dvd _ (orderOf_dvd_of_pow_eq_one hu₀p) with h1' | hs
      · exact absurd (orderOf_eq_one_iff.mp h1') hu₀1
      · exact hs
    have heq_u : u₀ ^ ε.val = u₀ ^ 1 := Units.ext (by simpa using h3)
    have hval : ε.val = 1 := by
      have hmod : ε.val % orderOf u₀ = 1 % orderOf u₀ := pow_inj_mod.mp heq_u
      rwa [Nat.mod_eq_of_lt (hord.symm ▸ ZMod.val_lt ε),
        Nat.mod_eq_of_lt (hord.symm ▸ hp.one_lt)] at hmod
    rw [← ZMod.natCast_zmod_val ε, hval]; simp
  have hτ₀_g' : τ₀ (SemidirectProduct.inr g) =
      SemidirectProduct.inl (Multiplicative.ofAdd a) * SemidirectProduct.inr g := by
    rw [hτ₀_g, hε]; apply SemidirectProduct.ext <;> simp [g]
  have hK0_ext : ∀ (f₁ f₂ : MulAut K₀),
      f₁ (SemidirectProduct.inl (Multiplicative.ofAdd 1)) =
        f₂ (SemidirectProduct.inl (Multiplicative.ofAdd 1)) →
      f₁ (SemidirectProduct.inr g) = f₂ (SemidirectProduct.inr g) → f₁ = f₂ := by
    intro f₁ f₂ hgen1 hgen2
    apply MulEquiv.ext; intro z
    have hz : z = (SemidirectProduct.inl (Multiplicative.ofAdd 1)) ^
          (Multiplicative.toAdd z.left).val *
        (SemidirectProduct.inr g) ^ (Multiplicative.toAdd z.right).val := by
      have hl : z.left = (Multiplicative.ofAdd (1 : ZMod r)) ^
          (Multiplicative.toAdd z.left).val := by
        apply Multiplicative.toAdd.injective
        rw [toAdd_pow, toAdd_ofAdd, nsmul_eq_mul, mul_one, ZMod.natCast_zmod_val]
      have hr' : z.right = g ^ (Multiplicative.toAdd z.right).val := by
        apply Multiplicative.toAdd.injective
        rw [toAdd_pow, toAdd_ofAdd, nsmul_eq_mul, mul_one, ZMod.natCast_zmod_val]
      rw [← map_pow SemidirectProduct.inl, ← map_pow SemidirectProduct.inr, ← hl, ← hr']
      apply SemidirectProduct.ext
      · change z.left = z.left * actRP u₀ hu₀p 1 1; rw [map_one, mul_one]
      · change z.right = 1 * z.right; rw [one_mul]
    rw [hz, map_mul, map_mul, map_pow, map_pow, map_pow, map_pow, hgen1, hgen2]
  rcases unit_sq_eq_one_cases α hα2 with hα1 | hαm1
  · left
    have ha0 : a = 0 := by
      have hsq : τ₀ (τ₀ (SemidirectProduct.inr g)) = SemidirectProduct.inr g :=
        hτ₀_inv (SemidirectProduct.inr g)
      rw [hτ₀_g', map_mul, hτ₀_left_eq, hτ₀_g', hα1, Units.val_one, one_mul,
        ← mul_assoc, hinl_add] at hsq
      have hadd : a + a = 0 := by
        have := congrArg (fun z => Multiplicative.toAdd z.left) hsq
        change Multiplicative.toAdd (Multiplicative.ofAdd (a + a) * actRP u₀ hu₀p 1 1) = 0 at this
        simpa using this
      have h2a : (2 : ZMod r) * a = 0 := by linear_combination hadd
      exact (mul_eq_zero.mp h2a).resolve_left h2r
    exact hK0_ext τ₀ 1
      (by rw [hτ₀_left_eq, hα1]; simp)
      (by rw [hτ₀_g', ha0]; apply SemidirectProduct.ext <;> simp)
  · right
    have hu₀_sub : (u₀ : ZMod r) - 1 ≠ 0 :=
      sub_ne_zero.mpr fun h0 => hu₀1 (Units.ext h0)
    let b : ZMod r := a * (2 * ((u₀ : ZMod r) - 1))⁻¹
    let cAut : MulAut K₀ := MulAut.conj (SemidirectProduct.inl (Multiplicative.ofAdd b))
    have hinvb : (SemidirectProduct.inl (Multiplicative.ofAdd b) : K₀)⁻¹ =
        SemidirectProduct.inl (Multiplicative.ofAdd (-b)) :=
      (map_inv SemidirectProduct.inl (Multiplicative.ofAdd b)).symm
    have hcAut_eq : ∀ z : K₀, cAut z =
        SemidirectProduct.inl (Multiplicative.ofAdd b) * z *
          SemidirectProduct.inl (Multiplicative.ofAdd (-b)) := fun z => by
      show SemidirectProduct.inl (Multiplicative.ofAdd b) * z *
        (SemidirectProduct.inl (Multiplicative.ofAdd b))⁻¹ = _
      rw [hinvb]
    have hcAut_symm_eq : ∀ z : K₀, cAut.symm z =
        SemidirectProduct.inl (Multiplicative.ofAdd (-b)) * z *
          SemidirectProduct.inl (Multiplicative.ofAdd b) := fun z => by
      show (SemidirectProduct.inl (Multiplicative.ofAdd b))⁻¹ * z *
        SemidirectProduct.inl (Multiplicative.ofAdd b) = _
      rw [hinvb]
    have hcAut_inl : ∀ x : ZMod r,
        cAut (SemidirectProduct.inl (Multiplicative.ofAdd x)) =
          SemidirectProduct.inl (Multiplicative.ofAdd x) := fun x => by
      rw [hcAut_eq, hinl_add, hinl_add, show b + x + -b = x by ring]
    have hcAut_symm_inl : ∀ x : ZMod r,
        cAut.symm (SemidirectProduct.inl (Multiplicative.ofAdd x)) =
          SemidirectProduct.inl (Multiplicative.ofAdd x) := fun x =>
      cAut.injective (by rw [MulEquiv.apply_symm_apply, hcAut_inl])
    refine ⟨cAut, hK0_ext _ _ ?_ ?_⟩
    · rw [MulAut.mul_apply, MulAut.mul_apply]
      change cAut (τ₀ (cAut.symm (SemidirectProduct.inl (Multiplicative.ofAdd 1)))) =
        SemidirectProduct.inl (Multiplicative.ofAdd (-1))
      rw [hcAut_symm_inl, hτ₀_left_eq, hαm1, toAdd_ofAdd, Units.val_neg, Units.val_one,
        show (-1 : ZMod r) * 1 = -1 by ring, hcAut_inl]
    · rw [MulAut.mul_apply, MulAut.mul_apply]
      have h1 : cAut.symm (SemidirectProduct.inr g) =
          SemidirectProduct.inl (Multiplicative.ofAdd (-b + (u₀ : ZMod r) * b)) *
            SemidirectProduct.inr g := by
        rw [hcAut_symm_eq, mul_assoc, hinr_inl, ← mul_assoc, hinl_add]
      have hzero : b + ((-1 : ZMod r) * (-b + (u₀ : ZMod r) * b) + a) + (u₀ : ZMod r) * -b = 0 := by
        have hden : 2 * ((u₀ : ZMod r) - 1) ≠ 0 := mul_ne_zero h2r hu₀_sub
        have heq : b + ((-1 : ZMod r) * (-b + (u₀ : ZMod r) * b) + a) + (u₀ : ZMod r) * -b =
            a * (1 - (2 * ((u₀ : ZMod r) - 1)) * (2 * ((u₀ : ZMod r) - 1))⁻¹) := by
          dsimp only [b]; ring
        rw [heq, mul_inv_cancel₀ hden, sub_self, mul_zero]
      change cAut (τ₀ (cAut.symm (SemidirectProduct.inr g))) = ⟨(1 : Cr)⁻¹, g⟩
      rw [h1, map_mul, hτ₀_left_eq, hτ₀_g', hαm1, toAdd_ofAdd, Units.val_neg, Units.val_one,
        ← mul_assoc, hinl_add, hcAut_eq,
        ← mul_assoc (SemidirectProduct.inl (Multiplicative.ofAdd b)), hinl_add,
        mul_assoc, hinr_inl, ← mul_assoc, hinl_add, hzero]
      apply SemidirectProduct.ext
      · change Multiplicative.ofAdd (0 : ZMod r) * actRP u₀ hu₀p 1 1 = (1 : Cr)⁻¹
        rw [map_one, mul_one, inv_one]; rfl
      · change (1 : Cp) * g = g; rw [one_mul]

/-- Sharp elementary bound `g (2 * (p * r)) ≤ 6` for all odd primes `3 ≤ p < r`. -/
lemma g_two_mul_prime_mul_prime_le {p r : ℕ} (hp : p.Prime) (hr : r.Prime)
    (hp3 : 3 ≤ p) (hpr : p < r) : Erdos1160.g (2 * (p * r)) ≤ 6 := by
  classical
  have : Fact p.Prime := ⟨hp⟩
  have : Fact (1 < p) := ⟨hp.one_lt⟩
  have : Fact r.Prime := ⟨hr⟩
  have : NeZero p := ⟨hp.ne_zero⟩
  have : NeZero r := ⟨hr.ne_zero⟩
  have hodd_p : Odd p := hp.odd_of_ne_two (by omega)
  have hodd_r : Odd r := hr.odd_of_ne_two (by omega)
  have hcop : Nat.Coprime p r := (Nat.coprime_primes hp hr).mpr (by omega)
  have h2r : (2 : ZMod r) ≠ 0 := fun h0 => by
    have := Nat.le_of_dvd (by decide) ((ZMod.natCast_eq_zero_iff 2 r).mp h0); omega
  let C2 := Multiplicative (ZMod 2)
  let Cp := Multiplicative (ZMod p)
  let Cr := Multiplicative (ZMod r)
  let Code := (Bool × Bool) ⊕ Bool
  have hCode_card : Nat.card Code = 6 := by
    rw [Nat.card_eq_fintype_card]; decide
  let repAb : Bool × Bool → FiniteGrp.{0} := fun b =>
    FiniteGrp.of (SemidirectProduct (Cr × Cp) C2 (mkC2Aut (signPairAut b.1 b.2) (signPairAut_sq b.1 b.2)))
  let repGrp : Code → FiniteGrp.{0}
    | Sum.inl b => repAb b
    | Sum.inr b =>
        if h : ∃ u : (ZMod r)ˣ, u ^ p = 1 ∧ u ≠ 1 then
          let u₀ := h.choose
          let hu₀p := h.choose_spec.1
          let τ : MulAut (SemidirectProduct Cr Cp (actRP u₀ hu₀p)) :=
            if b then 1 else invLeftAut u₀ hu₀p
          have hτ2 : τ * τ = 1 := by
            cases b
            · exact invLeftAut_sq u₀ hu₀p
            · exact one_mul 1
          FiniteGrp.of (SemidirectProduct (SemidirectProduct Cr Cp (actRP u₀ hu₀p)) C2
            (mkC2Aut τ hτ2))
        else repAb (true, true)
  have hcov : ∀ G : FiniteGrp.{0}, Nat.card G = 2 * (p * r) →
      ∃ x : Code, Nonempty (G ≃* repGrp x) := by
    intro G hG
    rcases OMA.R_Erdos1160_erdos_1160_R1_H2_R1_H3_R2.index_two_model G (hodd_p.mul hodd_r) hG
      with ⟨K, A, hKcard, ⟨eG⟩⟩
    have hKcard' : Nat.card K = p * r ^ 1 := by simpa using hKcard
    rcases split_unique_sylow hr (by decide) hp.pos hpr hKcard'
      with ⟨R, P, hRN, hRcard, hPcard, hcomp⟩
    have : R.Normal := hRN
    have hRcard' : Nat.card R = r := by simpa using hRcard
    have hCr : Nat.card Cr = r := by
      rw [show Cr = Multiplicative (ZMod r) from rfl,
        Nat.card_congr Multiplicative.toAdd, Nat.card_zmod]
    have hCp : Nat.card Cp = p := by
      rw [show Cp = Multiplicative (ZMod p) from rfl,
        Nat.card_congr Multiplicative.toAdd, Nat.card_zmod]
    let eR : R ≃* Cr := mulEquivOfPrimeCardEq hRcard' hCr
    let eP : P ≃* Cp := mulEquivOfPrimeCardEq hPcard hCp
    have hexφ : ∃ φ : Cp →* MulAut Cr, Nonempty (K ≃* SemidirectProduct Cr Cp φ) :=
      ⟨_, ⟨(SemidirectProduct.mulEquivSubgroup hcomp).symm.trans
        (SemidirectProduct.congr' eR eP)⟩⟩
    rcases hexφ with ⟨φ, ⟨eK⟩⟩
    let u : (ZMod r)ˣ := mulAutZModEquivUnits r (φ (Multiplicative.ofAdd 1))
    have hup : u ^ p = 1 := by
      dsimp only [u]; rw [← map_pow, ← map_pow]
      have : (Multiplicative.ofAdd (1 : ZMod p)) ^ p = 1 := by
        apply Multiplicative.toAdd.injective
        rw [toAdd_pow, toAdd_ofAdd, toAdd_one, nsmul_eq_mul, mul_one, ZMod.natCast_self]
      rw [this, map_one, map_one]
    have hφ_eq : φ = actRP u hup := by
      apply DFunLike.ext; intro y
      have hy : y = (Multiplicative.ofAdd (1 : ZMod p)) ^ (Multiplicative.toAdd y).val := by
        apply Multiplicative.toAdd.injective
        rw [toAdd_pow, toAdd_ofAdd, nsmul_eq_mul, mul_one, ZMod.natCast_zmod_val]
      conv_lhs => rw [hy, map_pow]
      apply (mulAutZModEquivUnits r).injective
      simp [actRP, u, map_pow]
    let eK' : K ≃* SemidirectProduct Cr Cp (actRP u hup) :=
      eK.trans (semidirectConjEquiv 1 fun y => by rw [one_mul, inv_one, mul_one, hφ_eq])
    have transport : ∀ {M : Type} [Group M], (K ≃* M) →
        ∃ B : C2 →* MulAut M, Nonempty (G ≃* SemidirectProduct M C2 B) := by
      intro M _ e
      let B : C2 →* MulAut M :=
        { toFun := fun k => (e.symm.trans (A k)).trans e
          map_one' := by ext m; simp
          map_mul' := fun k₁ k₂ => by ext m; simp [map_mul] }
      refine ⟨B, ⟨eG.trans (SemidirectProduct.congr e (MulEquiv.refl C2) fun k => ?_)⟩⟩
      ext x; simp [B]; rfl
    by_cases hu1 : u = 1
    · let eAb : SemidirectProduct Cr Cp (actRP u hup) ≃* Cr × Cp :=
        { toFun := fun z => (z.left, z.right)
          invFun := fun z => ⟨z.1, z.2⟩
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl
          map_mul' := fun z₁ z₂ => by
            apply Prod.ext
            · change z₁.left * actRP u hup z₁.right z₂.left = z₁.left * z₂.1
              have : actRP u hup z₁.right = 1 := by
                apply (mulAutZModEquivUnits r).injective
                simp [actRP, hu1]
              rw [this]; rfl
            · rfl }
      rcases transport (eK'.trans eAb) with ⟨B, ⟨eGB⟩⟩
      let τ : MulAut (Cr × Cp) := B (Multiplicative.ofAdd 1)
      have hτ2 : τ * τ = 1 := by
        dsimp only [τ]; rw [← map_mul]
        have : Multiplicative.ofAdd (1 : ZMod 2) * Multiplicative.ofAdd 1 = 1 :=
          Multiplicative.toAdd.injective (by decide)
        rw [this, map_one]
      have hτ_r : ∀ x : Cr, (τ (x, 1)).2 = 1 := fun x => by
        have hxr : x ^ r = 1 := by
          apply Multiplicative.toAdd.injective
          rw [toAdd_pow, toAdd_one, nsmul_eq_mul, ZMod.natCast_self, zero_mul]
        have h1 : (τ (x, 1)).2 ^ r = 1 := by
          have := congrArg Prod.snd (map_pow τ (x, 1) r)
          rw [show (x, (1 : Cp)) ^ r = 1 from Prod.ext hxr (one_pow r), map_one] at this
          simpa using this.symm
        have h2 : (τ (x, 1)).2 ^ p = 1 := by
          apply Multiplicative.toAdd.injective
          rw [toAdd_pow, toAdd_one, nsmul_eq_mul, ZMod.natCast_self, zero_mul]
        exact orderOf_eq_one_iff.mp (Nat.eq_one_of_dvd_one (hcop.gcd_eq_one ▸ Nat.dvd_gcd
          (orderOf_dvd_of_pow_eq_one h2) (orderOf_dvd_of_pow_eq_one h1)))
      have hτ_p : ∀ y : Cp, (τ (1, y)).1 = 1 := fun y => by
        have hyp : y ^ p = 1 := by
          apply Multiplicative.toAdd.injective
          rw [toAdd_pow, toAdd_one, nsmul_eq_mul, ZMod.natCast_self, zero_mul]
        have h1 : (τ (1, y)).1 ^ p = 1 := by
          have := congrArg Prod.fst (map_pow τ (1, y) p)
          rw [show ((1 : Cr), y) ^ p = 1 from Prod.ext (one_pow p) hyp, map_one] at this
          simpa using this.symm
        have h2 : (τ (1, y)).1 ^ r = 1 := by
          apply Multiplicative.toAdd.injective
          rw [toAdd_pow, toAdd_one, nsmul_eq_mul, ZMod.natCast_self, zero_mul]
        exact orderOf_eq_one_iff.mp (Nat.eq_one_of_dvd_one (hcop.gcd_eq_one ▸ Nat.dvd_gcd
          (orderOf_dvd_of_pow_eq_one h1) (orderOf_dvd_of_pow_eq_one h2)))
      have hτ_inv : ∀ z, τ (τ z) = z := fun z => by
        have := congrArg (fun f : MulAut (Cr × Cp) => f z) hτ2; exact this
      let τr : MulAut Cr :=
        { toFun := fun x => (τ (x, 1)).1
          invFun := fun x => (τ (x, 1)).1
          left_inv := fun x => by
            have he : τ (x, 1) = ((τ (x, 1)).1, 1) := Prod.ext rfl (hτ_r x)
            have := congrArg (fun z => (τ z).1) he.symm
            simpa [hτ_inv] using this
          right_inv := fun x => by
            have he : τ (x, 1) = ((τ (x, 1)).1, 1) := Prod.ext rfl (hτ_r x)
            have := congrArg (fun z => (τ z).1) he.symm
            simpa [hτ_inv] using this
          map_mul' := fun x₁ x₂ => by
            have := congrArg Prod.fst (map_mul τ (x₁, (1 : Cp)) (x₂, 1))
            simpa using this }
      let τp : MulAut Cp :=
        { toFun := fun y => (τ (1, y)).2
          invFun := fun y => (τ (1, y)).2
          left_inv := fun y => by
            have he : τ (1, y) = (1, (τ (1, y)).2) := Prod.ext (hτ_p y) rfl
            have := congrArg (fun z => (τ z).2) he.symm
            simpa [hτ_inv] using this
          right_inv := fun y => by
            have he : τ (1, y) = (1, (τ (1, y)).2) := Prod.ext (hτ_p y) rfl
            have := congrArg (fun z => (τ z).2) he.symm
            simpa [hτ_inv] using this
          map_mul' := fun y₁ y₂ => by
            have := congrArg Prod.snd (map_mul τ ((1 : Cr), y₁) (1, y₂))
            simpa using this }
      have hαr2 : (mulAutZModEquivUnits r τr) ^ 2 = 1 := by
        rw [← map_pow, sq]
        have : τr * τr = 1 := by ext x; exact τr.left_inv x
        rw [this, map_one]
      have hαp2 : (mulAutZModEquivUnits p τp) ^ 2 = 1 := by
        rw [← map_pow, sq]
        have : τp * τp = 1 := by ext y; exact τp.left_inv y
        rw [this, map_one]
      have hαr_b : ∃ b₁ : Bool, ∀ x : Cr, τr x = if b₁ then x else x⁻¹ := by
        rcases unit_sq_eq_one_cases _ hαr2 with h1 | h1
        · refine ⟨true, fun x => ?_⟩
          have : τr = 1 := (mulAutZModEquivUnits r).injective (by simpa using h1)
          simp [this]
        · refine ⟨false, fun x => ?_⟩
          have hmul : τr = (mulAutZModEquivUnits r).symm (-1) :=
            (mulAutZModEquivUnits r).injective (by simpa using h1)
          rw [hmul]; apply Multiplicative.toAdd.injective
          change Multiplicative.toAdd x * ((-1 : (ZMod r)ˣ) : ZMod r) = -Multiplicative.toAdd x
          simp
      have hαp_b : ∃ b₂ : Bool, ∀ y : Cp, τp y = if b₂ then y else y⁻¹ := by
        rcases unit_sq_eq_one_cases _ hαp2 with h1 | h1
        · refine ⟨true, fun y => ?_⟩
          have : τp = 1 := (mulAutZModEquivUnits p).injective (by simpa using h1)
          simp [this]
        · refine ⟨false, fun y => ?_⟩
          have hmul : τp = (mulAutZModEquivUnits p).symm (-1) :=
            (mulAutZModEquivUnits p).injective (by simpa using h1)
          rw [hmul]; apply Multiplicative.toAdd.injective
          change Multiplicative.toAdd y * ((-1 : (ZMod p)ˣ) : ZMod p) = -Multiplicative.toAdd y
          simp
      rcases hαr_b with ⟨b₁, hb₁⟩
      rcases hαp_b with ⟨b₂, hb₂⟩
      have hτ_eq : τ = signPairAut b₁ b₂ := by
        apply MulEquiv.ext; rintro ⟨x, y⟩; apply Prod.ext
        · have hsp : (x, y) = (x, (1 : Cp)) * (1, y) := by simp
          conv_lhs => rw [hsp, map_mul]
          change (τ (x, 1)).1 * (τ (1, y)).1 = if b₁ then x else x⁻¹
          rw [hτ_p y, mul_one]; exact hb₁ x
        · have hsp : (x, y) = (x, (1 : Cp)) * (1, y) := by simp
          conv_lhs => rw [hsp, map_mul]
          change (τ (x, 1)).2 * (τ (1, y)).2 = if b₂ then y else y⁻¹
          rw [hτ_r x, one_mul]; exact hb₂ y
      have hB_eq : B = mkC2Aut (signPairAut b₁ b₂) (signPairAut_sq b₁ b₂) := by
        apply DFunLike.ext; intro k
        rcases c2_cases k with rfl | rfl
        · simp
        · change τ = _
          rw [hτ_eq]; simp [mkC2Aut, show (1 : ZMod 2).val = 1 by decide]
      exact ⟨Sum.inl (b₁, b₂), ⟨eGB.trans (semidirectConjEquiv 1 fun k => by
        simp [hB_eq])⟩⟩
    · have hex : ∃ v : (ZMod r)ˣ, v ^ p = 1 ∧ v ≠ 1 := ⟨u, hup, hu1⟩
      let u₀ := hex.choose
      have hu₀p : u₀ ^ p = 1 := hex.choose_spec.1
      have hu₀1 : u₀ ≠ 1 := hex.choose_spec.2
      rcases exists_pow_eq_of_prime_order hp u₀ u hu₀p hu₀1 hup hu1 with ⟨k, hk1, hkp, hku⟩
      have hk_ne : (k : ZMod p) ≠ 0 := fun h0 => by
        have := Nat.le_of_dvd (by omega) ((ZMod.natCast_eq_zero_iff k p).mp h0); omega
      let ku : (ZMod p)ˣ := Units.mk0 (k : ZMod p) hk_ne
      have hpow_ku : ∀ y : Cp,
          (u₀ : ZMod r) ^ (ku.1 * Multiplicative.toAdd y).val =
          (u : ZMod r) ^ (Multiplicative.toAdd y).val := fun y => by
        have hmod : (ku.1 * Multiplicative.toAdd y).val =
            (k * (Multiplicative.toAdd y).val) % p := by
          change ((k : ZMod p) * Multiplicative.toAdd y).val = _
          rw [ZMod.val_mul, ZMod.val_natCast_of_lt hkp]
        rw [hmod]
        have hu₀p' : (u₀ : ZMod r) ^ p = 1 := congrArg Units.val hu₀p
        have hku' : (u₀ : ZMod r) ^ k = (u : ZMod r) := congrArg Units.val hku
        let s := k * (Multiplicative.toAdd y).val
        calc
          (u₀ : ZMod r) ^ (s % p) = ((u₀ : ZMod r) ^ p) ^ (s / p) * (u₀ : ZMod r) ^ (s % p) := by
            simp [hu₀p']
          _ = (u₀ : ZMod r) ^ (p * (s / p) + s % p) := by rw [pow_add, pow_mul]
          _ = (u₀ : ZMod r) ^ s := by rw [Nat.div_add_mod]
          _ = ((u₀ : ZMod r) ^ k) ^ (Multiplicative.toAdd y).val := pow_mul _ _ _
          _ = (u : ZMod r) ^ (Multiplicative.toAdd y).val := by rw [hku']
      let eU : SemidirectProduct Cr Cp (actRP u hup) ≃*
               SemidirectProduct Cr Cp (actRP u₀ hu₀p) :=
        { toFun := fun z => ⟨z.left, Multiplicative.ofAdd (ku.1 * Multiplicative.toAdd z.right)⟩
          invFun := fun z => ⟨z.left, Multiplicative.ofAdd (ku⁻¹.1 * Multiplicative.toAdd z.right)⟩
          left_inv := fun z => by
            apply SemidirectProduct.ext; · rfl
            · apply Multiplicative.toAdd.injective
              change ku⁻¹.1 * (ku.1 * Multiplicative.toAdd z.right) = Multiplicative.toAdd z.right
              rw [← mul_assoc, Units.inv_mul, one_mul]
          right_inv := fun z => by
            apply SemidirectProduct.ext; · rfl
            · apply Multiplicative.toAdd.injective
              change ku.1 * (ku⁻¹.1 * Multiplicative.toAdd z.right) = Multiplicative.toAdd z.right
              rw [← mul_assoc, Units.mul_inv, one_mul]
          map_mul' := fun z₁ z₂ => by
            apply SemidirectProduct.ext
            · apply Multiplicative.toAdd.injective
              change Multiplicative.toAdd (z₁.left * actRP u hup z₁.right z₂.left) =
                Multiplicative.toAdd (z₁.left *
                  actRP u₀ hu₀p (Multiplicative.ofAdd (ku.1 * Multiplicative.toAdd z₁.right))
                    z₂.left)
              rw [toAdd_mul, toAdd_mul, actRP_apply, actRP_apply, toAdd_ofAdd, hpow_ku]
            · apply Multiplicative.toAdd.injective
              change ku.1 * Multiplicative.toAdd (z₁.right * z₂.right) =
                ku.1 * Multiplicative.toAdd z₁.right + ku.1 * Multiplicative.toAdd z₂.right
              rw [toAdd_mul, mul_add] }
      rcases transport (eK'.trans eU) with ⟨B₀, ⟨eGB⟩⟩
      let K₀ := SemidirectProduct Cr Cp (actRP u₀ hu₀p)
      let τ₀ : MulAut K₀ := B₀ (Multiplicative.ofAdd 1)
      have hτ₀2 : τ₀ * τ₀ = 1 := by
        dsimp only [τ₀]; rw [← map_mul]
        have : Multiplicative.ofAdd (1 : ZMod 2) * Multiplicative.ofAdd 1 = 1 :=
          Multiplicative.toAdd.injective (by decide)
        rw [this, map_one]
      have hcast : ∀ {X Y : FiniteGrp.{0}}, X = Y →
          Nonempty (G ≃* X) → Nonempty (G ≃* Y) := fun h ⟨e⟩ => by subst h; exact ⟨e⟩
      rcases nonab_c2_conj hp hcop h2r u₀ hu₀p hu₀1 τ₀ hτ₀2 with hτ₀_id | ⟨cAut, hconj_τ⟩
      · refine ⟨Sum.inr true, ?_⟩
        have hreq : repGrp (Sum.inr true) =
            FiniteGrp.of (SemidirectProduct K₀ C2 (mkC2Aut 1 (one_mul 1))) := by
          dsimp only [repGrp]; rw [dif_pos hex]; rfl
        refine hcast hreq.symm ⟨eGB.trans (semidirectConjEquiv 1 fun k => ?_)⟩
        rcases c2_cases k with rfl | rfl
        · simp
        · change mkC2Aut 1 (one_mul 1) (Multiplicative.ofAdd 1) = 1 * τ₀ * 1⁻¹
          simp [mkC2Aut, hτ₀_id]
      · refine ⟨Sum.inr false, ?_⟩
        have hreq : repGrp (Sum.inr false) =
            FiniteGrp.of (SemidirectProduct K₀ C2
              (mkC2Aut (invLeftAut u₀ hu₀p) (invLeftAut_sq u₀ hu₀p))) := by
          dsimp only [repGrp]; rw [dif_pos hex]; rfl
        refine hcast hreq.symm ⟨eGB.trans (semidirectConjEquiv cAut fun k => ?_)⟩
        rcases c2_cases k with rfl | rfl
        · simp
        · change mkC2Aut (invLeftAut u₀ hu₀p) (invLeftAut_sq u₀ hu₀p)
            (Multiplicative.ofAdd 1) = cAut * τ₀ * cAut⁻¹
          simpa [mkC2Aut, show (1 : ZMod 2).val = 1 by decide] using hconj_τ.symm
  let f : classesOfOrder (2 * (p * r)) → Code := fun c =>
    (hcov c.property.choose c.property.choose_spec.1).choose
  have hf : Function.Injective f := by
    intro c₁ c₂ heq
    have haux : ∀ {x y : Code}, x = y →
        (c₁.property.choose ≃* repGrp x) → (c₂.property.choose ≃* repGrp y) →
        Nonempty (c₁.property.choose ≃* c₂.property.choose) := fun h e₁ e₂ => by
      cases h; exact ⟨e₁.trans e₂.symm⟩
    rcases haux heq
      (hcov c₁.property.choose c₁.property.choose_spec.1).choose_spec.some
      (hcov c₂.property.choose c₂.property.choose_spec.1).choose_spec.some with ⟨e⟩
    apply Subtype.ext
    rw [← c₁.property.choose_spec.2, ← c₂.property.choose_spec.2]
    exact Quotient.sound ⟨mulEquivToIso e⟩
  exact (g_le_of_inj f hf).trans hCode_card.le

theorem main_proof : OMA.R_Erdos1160_erdos_1160_R1_H2_R1_H3_R2_H1_R1.H2 := by
  intro p r m hp hr hp3 hpr hm _hlo _hhi
  exact (g_two_mul_prime_mul_prime_le hp hr hp3 hpr).trans
    ((by decide : 6 ≤ 7).trans (seven_le_g_two_pow hm))

end Erdos1160R1H2R1H3R2H1R1H2

theorem OMA.solution : OMA.R_Erdos1160_erdos_1160_R1_H2_R1_H3_R2_H1_R1.H2 :=
  Erdos1160R1H2R1H3R2H1R1H2.main_proof
