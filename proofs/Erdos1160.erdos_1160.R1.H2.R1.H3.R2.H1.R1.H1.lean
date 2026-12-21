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
# Proof of `Erdos1160.erdos_1160.R1.H2.R1.H3.R2.H1.R1.H1`

Proves `g (2 * p ^ 2) ≤ g (2 ^ m)` for every odd prime `p ≥ 3` and every `m ≥ 5`
with `2 ^ (m - 1) < 2 * p ^ 2 < 2 ^ m` (no asymptotic threshold on `m`).

Every group of order `2 * p ^ 2` (`p ≥ 3`) splits as `P ⋊ C₂` with unique normal Sylow
`p`-subgroup `P ≃ ℤ/p²` or `(ℤ/p)²`:
* For `P ≃ ℤ/p²`, reduction modulo `p` gives at most `2` actions of `C₂`.
* For `P ≃ (ℤ/p)²`, every involution in `GL₂(𝔽_p)` diagonalizes over `𝔽_p` to one of
  `diag(-1, -1)`, `diag(-1, 1)`, or `diag(1, 1)` up to conjugacy (`3` classes).
Thus `g (2 * p ^ 2) ≤ 2 + 3 = 5 ≤ 7 ≤ g (2 ^ m)`, where the lower bound uses the `7` abelian
groups `Bᵢ × C_{2^(m-5)}` separated by `(c₂, c₄, c₈)`.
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

/-- For any finite group `G` and finite cyclic group `C`, `|Hom(G, C)| ≤ |G ⧸ commutator G|`. -/
lemma card_hom_cyclic_le_abelianization {G C : Type*} [Group G] [Finite G]
    [Group C] [Finite C] [IsCyclic C] :
    Nat.card (G →* C) ≤ Nat.card (G ⧸ commutator G) := by
  classical
  letI : CommGroup C := IsCyclic.commGroup
  letI : CommGroup (G ⧸ commutator G) := Abelianization.commGroup G
  let liftF : (G →* C) → (G ⧸ commutator G →* C) := fun φ =>
    QuotientGroup.lift (commutator G) φ (by
      intro x hx
      rw [commutator_eq_closure] at hx
      refine Subgroup.closure_induction (p := fun y _ => φ y = 1)
        (fun y hy => by
          rcases hy with ⟨a, b, rfl⟩
          rw [commutatorElement_def]
          simp only [map_mul, map_inv]
          rw [mul_right_comm (φ a) (φ b), mul_inv_cancel, one_mul, mul_inv_cancel])
        (by simp) (fun a b _ _ ha hb => by simp [ha, hb])
        (fun a _ ha => by simp [ha]) hx)
  have hinj : Function.Injective liftF := by
    intro f g h
    ext x
    exact congrArg (fun k : G ⧸ commutator G →* C => k (x : G ⧸ commutator G)) h
  have : Finite (G ⧸ commutator G →* C) := Finite.of_injective DFunLike.coe DFunLike.coe_injective
  exact (Nat.card_le_card_of_injective liftF hinj).trans card_hom_cyclic_le_of_comm

/-- For any finite group `G` and finite cyclic group `C`, `|Hom(G, C)| ≤ |G|`. -/
lemma card_hom_cyclic_le {G C : Type*} [Group G] [Finite G]
    [Group C] [Finite C] [IsCyclic C] :
    Nat.card (G →* C) ≤ Nat.card G := by
  refine card_hom_cyclic_le_abelianization.trans ?_
  have h := Subgroup.card_mul_index (commutator G)
  have hpos : 0 < Nat.card (commutator G) := Nat.card_pos
  change Nat.card (G ⧸ commutator G) ≤ Nat.card G
  have hidx : (commutator G).index = Nat.card (G ⧸ commutator G) := rfl
  rw [hidx] at h
  exact Nat.le_of_mul_le_mul_left (by nlinarith) hpos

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

namespace Erdos1160R1H2R1H3R2H1R1H1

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

private lemma zmod_mulEquiv_of_orderOf_eq {G : Type*} [Group G] [Finite G]
    {n : ℕ} (hn : 0 < n) (hc : Nat.card G = n) {g : G} (ho : orderOf g = n) :
    Nonempty (G ≃* Multiplicative (ZMod n)) := by
  classical
  have : NeZero n := ⟨hn.ne'⟩
  let φ : Multiplicative (ZMod n) →* G :=
    { toFun := fun k => g ^ k.toAdd.val
      map_one' := by simp
      map_mul' := fun x y => by
        rw [toAdd_mul, ZMod.val_add]
        have hgn : g ^ n = 1 := by rw [← ho]; exact pow_orderOf_eq_one g
        let s := x.toAdd.val + y.toAdd.val
        calc
          g ^ (s % n) = (g ^ n) ^ (s / n) * g ^ (s % n) := by simp [hgn]
          _ = g ^ (n * (s / n) + s % n) := by rw [pow_add, pow_mul]
          _ = g ^ s := by rw [Nat.div_add_mod]
          _ = g ^ x.toAdd.val * g ^ y.toAdd.val := pow_add g _ _ }
  letI : Fintype G := Fintype.ofFinite G
  have hinj : Function.Injective φ := fun x y hxy => by
    have hmod : x.toAdd.val % orderOf g = y.toAdd.val % orderOf g := pow_inj_mod.mp hxy
    rw [ho, Nat.mod_eq_of_lt (ZMod.val_lt x.toAdd),
      Nat.mod_eq_of_lt (ZMod.val_lt y.toAdd)] at hmod
    exact Multiplicative.toAdd.injective (ZMod.val_injective n hmod)
  have hcard : Fintype.card (Multiplicative (ZMod n)) = Fintype.card G := by
    rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card,
      Nat.card_congr Multiplicative.toAdd, Nat.card_zmod, hc]
  exact ⟨(MulEquiv.ofBijective φ ((Fintype.bijective_iff_injective_and_card φ).mpr ⟨hinj, hcard⟩)).symm⟩

/-- Every group of order `p ^ 2` (`p` prime) is isomorphic to `ZMod (p ^ 2)` or `ZMod p × ZMod p`. -/
lemma card_prime_sq_cases {P : Type*} [Group P] [Finite P] {p : ℕ} (hp : p.Prime)
    (hcard : Nat.card P = p ^ 2) :
    Nonempty (P ≃* Multiplicative (ZMod (p ^ 2))) ∨
    Nonempty (P ≃* Multiplicative (ZMod p × ZMod p)) := by
  classical
  have : Fact p.Prime := ⟨hp⟩
  have : NeZero p := ⟨hp.ne_zero⟩
  letI : CommGroup P := IsPGroup.commGroupOfCardEqPrimeSq hcard
  by_cases hcyc : ∃ x : P, orderOf x = p ^ 2
  · rcases hcyc with ⟨x, hx⟩
    exact Or.inl (zmod_mulEquiv_of_orderOf_eq (pow_pos hp.pos 2) hcard hx)
  · right
    have hexp : ∀ x : P, x ^ p = 1 := by
      intro x
      have hd : orderOf x ∣ p ^ 2 := hcard ▸ orderOf_dvd_natCard x
      rcases (Nat.dvd_prime_pow hp).mp hd with ⟨k, hk, hok⟩
      have hk1 : k ≤ 1 := by
        by_contra hgt
        have : k = 2 := by omega
        subst this
        exact hcyc ⟨x, hok⟩
      exact orderOf_dvd_iff_pow_eq_one.mp (by rw [hok]; simpa using Nat.pow_dvd_pow p hk1)
    have hex1 : ∃ e₁ : P, e₁ ≠ 1 := by
      by_contra hall; push_neg at hall
      have : Subsingleton P := ⟨fun a b => by rw [hall a, hall b]⟩
      have := Finite.card_le_one_iff_subsingleton.mpr this
      have hp2 := hp.two_le
      nlinarith
    rcases hex1 with ⟨e₁, he₁⟩
    have ho₁ : orderOf e₁ = p := by
      have hd := orderOf_dvd_of_pow_eq_one (hexp e₁)
      rcases (Nat.dvd_prime hp).mp hd with h1 | h1
      · exact absurd (orderOf_eq_one_iff.mp h1) he₁
      · exact h1
    let H₁ := Subgroup.zpowers e₁
    have hH₁ : Nat.card H₁ = p := by rw [Nat.card_zpowers, ho₁]
    have hex2 : ∃ e₂ : P, e₂ ∉ H₁ := by
      by_contra hall; push_neg at hall
      have htop : H₁ = ⊤ := eq_top_iff.mpr fun x _ => hall x
      have hm := H₁.card_mul_index
      rw [hH₁, htop, Subgroup.index_top, mul_one, hcard] at hm
      have hp2 := hp.two_le
      nlinarith
    rcases hex2 with ⟨e₂, he₂⟩
    let φ : Multiplicative (ZMod p × ZMod p) →* P :=
      { toFun := fun v => e₁ ^ v.toAdd.1.val * e₂ ^ v.toAdd.2.val
        map_one' := by simp
        map_mul' := fun x y => by
          rcases hx : x.toAdd with ⟨a₁, a₂⟩
          rcases hy : y.toAdd with ⟨b₁, b₂⟩
          simp only [toAdd_mul, hx, hy, Prod.fst_add, Prod.snd_add]
          have hpow : ∀ (g : P) (u v : ZMod p), g ^ (u + v).val = g ^ u.val * g ^ v.val := by
            intro g u v
            rw [ZMod.val_add]
            let s := u.val + v.val
            calc
              g ^ (s % p) = (g ^ p) ^ (s / p) * g ^ (s % p) := by simp [hexp g]
              _ = g ^ (p * (s / p) + s % p) := by rw [pow_add, pow_mul]
              _ = g ^ s := by rw [Nat.div_add_mod]
              _ = g ^ u.val * g ^ v.val := pow_add g _ _
          rw [hpow e₁, hpow e₂]
          exact mul_mul_mul_comm _ _ _ _ }
    have hker : ∀ v, φ v = 1 → v = 1 := by
      intro v hv
      apply Multiplicative.toAdd.injective
      rcases hv' : v.toAdd with ⟨a, b⟩
      have hab : e₁ ^ a.val * e₂ ^ b.val = 1 := by simpa [φ, hv'] using hv
      have hb0 : b = 0 := by
        by_contra hbne
        have hblt : b.val < p := ZMod.val_lt b
        have hbpos : 0 < b.val := Nat.pos_of_ne_zero fun h => hbne ((ZMod.val_eq_zero b).mp h)
        have hcop : Nat.Coprime b.val p :=
          (hp.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt hbpos hblt)).symm
        have he2b : e₂ ^ b.val ∈ H₁ := by
          have : e₂ ^ b.val = (e₁ ^ a.val)⁻¹ := eq_inv_of_mul_eq_one_right hab
          rw [this]
          exact H₁.inv_mem (H₁.pow_mem (Subgroup.mem_zpowers e₁) _)
        have hbez : (b.val : ℤ) * Nat.gcdA b.val p + (p : ℤ) * Nat.gcdB b.val p = 1 := by
          have := Nat.gcd_eq_gcd_ab b.val p
          rw [hcop.gcd_eq_one, Nat.cast_one] at this
          linarith
        have he2_mem : e₂ ∈ H₁ := by
          have heq : e₂ = (e₂ ^ b.val) ^ (Nat.gcdA b.val p) * (e₂ ^ p) ^ (Nat.gcdB b.val p) := by
            rw [← zpow_natCast e₂ b.val, ← zpow_mul, ← zpow_natCast e₂ p, ← zpow_mul,
              ← zpow_add, hbez, zpow_one]
          rw [heq, hexp e₂, one_zpow, mul_one]
          exact H₁.zpow_mem he2b _
        exact he₂ he2_mem
      subst hb0
      have ha1 : e₁ ^ a.val = 1 := by simpa using hab
      have hdvd : p ∣ a.val := by
        rcases orderOf_dvd_of_pow_eq_one ha1 with ⟨t, ht⟩
        exact ⟨t, ht.trans (congrArg (· * t) ho₁)⟩
      have ha0 : a.val = 0 := Nat.eq_zero_of_dvd_of_lt hdvd (ZMod.val_lt a)
      exact Prod.ext ((ZMod.val_eq_zero a).mp ha0) rfl
    have hinj : Function.Injective φ := fun x y hxy =>
      eq_of_mul_inv_eq_one (hker (x * y⁻¹) (by simp [map_mul, map_inv, hxy]))
    letI : Fintype P := Fintype.ofFinite P
    have hcard_eq : Fintype.card (Multiplicative (ZMod p × ZMod p)) = Fintype.card P := by
      rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card,
        Nat.card_congr Multiplicative.toAdd, Nat.card_prod, Nat.card_zmod, hcard, sq]
    exact ⟨(MulEquiv.ofBijective φ
      ((Fintype.bijective_iff_injective_and_card φ).mpr ⟨hinj, hcard_eq⟩)).symm⟩

/-- `|Hom(S, MulAut (ZMod (p ^ 2)))| ≤ 2 ^ a` for every 2-group `S` of order `2 ^ a` and odd prime `p`.
Uses reduction mod `p` (whose kernel has odd order `p`) to avoid needing cyclicity of `(ZMod (p^2))ˣ`. -/
lemma card_hom_two_group_zmod_sq_le {S : Type*} [Group S] [Finite S] {a p : ℕ}
    (hp : p.Prime) (hodd : Odd p) (hS : Nat.card S = 2 ^ a) :
    Nat.card (S →* MulAut (Multiplicative (ZMod (p ^ 2)))) ≤ 2 ^ a := by
  classical
  have : Fact p.Prime := ⟨hp⟩
  have : NeZero p := ⟨hp.ne_zero⟩
  have : NeZero (p ^ 2) := ⟨pow_ne_zero 2 hp.ne_zero⟩
  let redRing : ZMod (p ^ 2) →+* ZMod p := ZMod.castHom (dvd_pow_self p (by decide : 2 ≠ 0)) (ZMod p)
  let red : (ZMod (p ^ 2))ˣ →* (ZMod p)ˣ := Units.map redRing.toMonoidHom
  let comp : (S →* MulAut (Multiplicative (ZMod (p ^ 2)))) → (S →* (ZMod p)ˣ) := fun φ =>
    red.comp ((mulAutZModEquivUnits (p ^ 2)).toMonoidHom.comp φ)
  have hker_pow : ∀ u : (ZMod (p ^ 2))ˣ, red u = 1 → u ^ p = 1 := by
    intro u hu
    have h0 : redRing (u : ZMod (p ^ 2)) = 1 := congrArg Units.val hu
    have hsub : redRing ((u : ZMod (p ^ 2)) - 1) = 0 := by rw [map_sub, h0, map_one, sub_self]
    have hdvd : p ∣ ((u : ZMod (p ^ 2)) - 1).val := by
      have : (((((u : ZMod (p ^ 2)) - 1).val : ℕ) : ZMod p)) = 0 := by
        simpa [redRing, map_natCast, ZMod.natCast_zmod_val] using hsub
      exact (ZMod.natCast_eq_zero_iff _ p).mp this
    rcases hdvd with ⟨k, hk⟩
    have hu_eq : (u : ZMod (p ^ 2)) = 1 + (p : ZMod (p ^ 2)) * (k : ZMod (p ^ 2)) := by
      have h1 : ((u : ZMod (p ^ 2)) - 1) = (p : ZMod (p ^ 2)) * (k : ZMod (p ^ 2)) := by
        rw [← ZMod.natCast_zmod_val ((u : ZMod (p ^ 2)) - 1), hk, Nat.cast_mul]
      linear_combination h1
    ext
    push_cast
    rw [hu_eq]
    have hpsq : (p : ZMod (p ^ 2)) * (p : ZMod (p ^ 2)) = 0 := by
      rw [← sq, ← Nat.cast_pow, ZMod.natCast_self]
    have hbin : ∀ m : ℕ, (1 + (p : ZMod (p ^ 2)) * (k : ZMod (p ^ 2))) ^ m =
        1 + (m : ZMod (p ^ 2)) * ((p : ZMod (p ^ 2)) * (k : ZMod (p ^ 2))) := by
      intro m
      induction m with
      | zero => simp
      | succ m ih =>
        have hps : (1 + (p : ZMod (p ^ 2)) * (k : ZMod (p ^ 2))) ^ (m + 1) =
            (1 + (p : ZMod (p ^ 2)) * (k : ZMod (p ^ 2))) ^ m *
            (1 + (p : ZMod (p ^ 2)) * (k : ZMod (p ^ 2))) := pow_succ _ m
        rw [hps, ih, Nat.cast_add, Nat.cast_one]
        calc
          (1 + (m : ZMod (p ^ 2)) * ((p : ZMod (p ^ 2)) * (k : ZMod (p ^ 2)))) *
              (1 + (p : ZMod (p ^ 2)) * (k : ZMod (p ^ 2)))
            = 1 + ((m : ZMod (p ^ 2)) + 1) * ((p : ZMod (p ^ 2)) * (k : ZMod (p ^ 2))) +
                (m : ZMod (p ^ 2)) * ((p : ZMod (p ^ 2)) * (p : ZMod (p ^ 2))) *
                  ((k : ZMod (p ^ 2)) * (k : ZMod (p ^ 2))) := by ring
          _ = 1 + ((m : ZMod (p ^ 2)) + 1) * ((p : ZMod (p ^ 2)) * (k : ZMod (p ^ 2))) := by
                rw [hpsq]; ring
    rw [hbin p]
    calc
      1 + (p : ZMod (p ^ 2)) * ((p : ZMod (p ^ 2)) * (k : ZMod (p ^ 2)))
        = 1 + ((p : ZMod (p ^ 2)) * (p : ZMod (p ^ 2))) * (k : ZMod (p ^ 2)) := by ring
      _ = 1 := by rw [hpsq]; ring
  have hinj : Function.Injective comp := by
    intro φ₁ φ₂ h
    apply DFunLike.ext; intro s
    let u₁ := mulAutZModEquivUnits (p ^ 2) (φ₁ s)
    let u₂ := mulAutZModEquivUnits (p ^ 2) (φ₂ s)
    suffices hu : u₁ = u₂ from (mulAutZModEquivUnits (p ^ 2)).injective hu
    let u := u₁ * u₂⁻¹
    have hred1 : red u = 1 := by
      have hs := congrArg (fun f : S →* (ZMod p)ˣ => f s) h
      simp only [comp, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom] at hs
      simp [u, u₁, u₂, map_mul, map_inv, hs]
    have hup : u ^ p = 1 := hker_pow u hred1
    have hu2a : u ^ (2 ^ a) = 1 := by
      have hspow : s ^ (2 ^ a) = 1 := by
        letI : Fintype S := Fintype.ofFinite S
        have hf : Fintype.card S = 2 ^ a := by rw [← Nat.card_eq_fintype_card]; exact hS
        rw [← hf]; exact pow_card_eq_one
      have h1 : u₁ ^ (2 ^ a) = 1 := by
        dsimp only [u₁]; rw [← map_pow, ← map_pow, hspow, map_one, map_one]
      have h2 : u₂ ^ (2 ^ a) = 1 := by
        dsimp only [u₂]; rw [← map_pow, ← map_pow, hspow, map_one, map_one]
      simp [u, mul_pow, inv_pow, h1, h2]
    have hcop : Nat.Coprime p (2 ^ a) := by
      have h2p : Nat.Coprime p 2 := by
        rw [Nat.coprime_two_right]; exact hodd
      exact h2p.pow_right a
    have hord_eq : orderOf u = 1 :=
      Nat.eq_one_of_dvd_one (hcop.gcd_eq_one ▸ Nat.dvd_gcd
        (orderOf_dvd_of_pow_eq_one hup) (orderOf_dvd_of_pow_eq_one hu2a))
    exact eq_of_mul_inv_eq_one (orderOf_eq_one_iff.mp hord_eq)
  have : Finite (S →* (ZMod p)ˣ) := Finite.of_injective DFunLike.coe DFunLike.coe_injective
  exact (Nat.card_le_card_of_injective comp hinj).trans (card_hom_cyclic_le.trans hS.le)

/-- Lightweight `2 × 2` matrix over a ring. -/
structure Mat2 (F : Type) where
  a : F
  b : F
  c : F
  d : F
  deriving DecidableEq

namespace Mat2

lemma ext {F : Type} {M N : Mat2 F} (ha : M.a = N.a) (hb : M.b = N.b)
    (hc : M.c = N.c) (hd : M.d = N.d) : M = N := by
  cases M; cases N; congr

def det {F : Type} [CommRing F] (M : Mat2 F) : F := M.a * M.d - M.b * M.c

def one {F : Type} [CommRing F] : Mat2 F := ⟨1, 0, 0, 1⟩

def mul {F : Type} [CommRing F] (M N : Mat2 F) : Mat2 F :=
  ⟨M.a * N.a + M.b * N.c, M.a * N.b + M.b * N.d,
   M.c * N.a + M.d * N.c, M.c * N.b + M.d * N.d⟩

def act {F : Type} [CommRing F] (M : Mat2 F) (v : F × F) : F × F :=
  (M.a * v.1 + M.b * v.2, M.c * v.1 + M.d * v.2)

lemma det_one {F : Type} [CommRing F] : (one : Mat2 F).det = 1 := by simp [det, one]

lemma det_mul {F : Type} [CommRing F] (M N : Mat2 F) : (mul M N).det = M.det * N.det := by
  simp only [det, mul]; ring

lemma mul_assoc' {F : Type} [CommRing F] (M N K : Mat2 F) :
    mul (mul M N) K = mul M (mul N K) := by
  apply Mat2.ext <;> simp only [mul] <;> ring

lemma one_mul' {F : Type} [CommRing F] (M : Mat2 F) : mul one M = M := by
  apply Mat2.ext <;> simp only [mul, one] <;> ring

lemma mul_one' {F : Type} [CommRing F] (M : Mat2 F) : mul M one = M := by
  apply Mat2.ext <;> simp only [mul, one] <;> ring

lemma act_mul {F : Type} [CommRing F] (M N : Mat2 F) (v : F × F) :
    act (mul M N) v = act M (act N v) := by
  ext <;> simp only [act, mul] <;> ring

lemma act_one {F : Type} [CommRing F] (v : F × F) : act one v = v := by
  ext <;> simp only [act, one] <;> ring

lemma act_add {F : Type} [CommRing F] (M : Mat2 F) (v w : F × F) :
    act M (v + w) = act M v + act M w := by
  ext <;> simp only [act, Prod.fst_add, Prod.snd_add] <;> ring

lemma act_smul {F : Type} [CommRing F] (M : Mat2 F) (r : F) (v : F × F) :
    act M (r * v.1, r * v.2) = (r * (act M v).1, r * (act M v).2) := by
  ext <;> simp only [act] <;> ring

def inv {F : Type} [Field F] (M : Mat2 F) : Mat2 F :=
  let di := M.det⁻¹
  ⟨M.d * di, -M.b * di, -M.c * di, M.a * di⟩

lemma inv_mul' {F : Type} [Field F] {M : Mat2 F} (h : M.det ≠ 0) : mul (inv M) M = one := by
  apply Mat2.ext <;> simp only [mul, inv, one]
  · have : M.d * M.det⁻¹ * M.a + -M.b * M.det⁻¹ * M.c = M.det * M.det⁻¹ := by
      simp only [det]; ring
    rw [this, mul_inv_cancel₀ h]
  · ring
  · ring
  · have : -M.c * M.det⁻¹ * M.b + M.a * M.det⁻¹ * M.d = M.det * M.det⁻¹ := by
      simp only [det]; ring
    rw [this, mul_inv_cancel₀ h]

lemma det_inv' {F : Type} [Field F] {M : Mat2 F} (h : M.det ≠ 0) : (inv M).det ≠ 0 := by
  intro h0
  have := det_mul (inv M) M
  rw [inv_mul' h, det_one, h0, zero_mul] at this
  exact one_ne_zero this

end Mat2

/-- Invertible `2 × 2` matrices over `ZMod p`. -/
def GL2 (p : ℕ) := {M : Mat2 (ZMod p) // M.det ≠ 0}

instance instGroupGL2 (p : ℕ) [Fact p.Prime] : Group (GL2 p) where
  one := ⟨Mat2.one, by rw [Mat2.det_one]; exact one_ne_zero⟩
  mul M N := ⟨Mat2.mul M.1 N.1, by rw [Mat2.det_mul]; exact mul_ne_zero M.2 N.2⟩
  inv M := ⟨Mat2.inv M.1, Mat2.det_inv' M.2⟩
  mul_assoc M N K := Subtype.ext (Mat2.mul_assoc' M.1 N.1 K.1)
  one_mul M := Subtype.ext (Mat2.one_mul' M.1)
  mul_one M := Subtype.ext (Mat2.mul_one' M.1)
  inv_mul_cancel M := Subtype.ext (Mat2.inv_mul' M.2)

@[simp] lemma GL2.one_val (p : ℕ) [Fact p.Prime] : (1 : GL2 p).1 = Mat2.one := rfl
@[simp] lemma GL2.mul_val {p : ℕ} [Fact p.Prime] (M N : GL2 p) : (M * N).1 = Mat2.mul M.1 N.1 := rfl
@[simp] lemma GL2.inv_val {p : ℕ} [Fact p.Prime] (M : GL2 p) : (M⁻¹).1 = Mat2.inv M.1 := rfl

private lemma finite_semidirect {N H : Type*} [Group N] [Group H] [Finite N] [Finite H]
    (φ : H →* MulAut N) : Finite (SemidirectProduct N H φ) :=
  Finite.of_equiv (N × H)
    ⟨fun x => ⟨x.1, x.2⟩, fun x => (x.left, x.right), fun _ => rfl, fun _ => rfl⟩

instance instFiniteSemidirect {N H : Type*} [Group N] [Group H] [Finite N] [Finite H]
    (φ : H →* MulAut N) : Finite (SemidirectProduct N H φ) :=
  Finite.of_equiv (N × H)
    ⟨fun p => ⟨p.1, p.2⟩, fun s => (s.left, s.right), fun _ => rfl, fun _ => rfl⟩

instance instFiniteGL2 (p : ℕ) [NeZero p] : Finite (GL2 p) := by
  let emb : GL2 p → ZMod p × ZMod p × ZMod p × ZMod p :=
    fun M => (M.1.a, M.1.b, M.1.c, M.1.d)
  exact Finite.of_injective emb fun M N h => by
    apply Subtype.ext
    rcases M with ⟨⟨a₁, b₁, c₁, d₁⟩, _⟩
    rcases N with ⟨⟨a₂, b₂, c₂, d₂⟩, _⟩
    simp only [emb, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl, rfl, rfl⟩
    rfl

/-- Explicit isomorphism `MulAut (Multiplicative (ZMod p × ZMod p)) ≃* GL2 p`. -/
def mulAutVecEquivGL2 (p : ℕ) [Fact p.Prime] :
    MulAut (Multiplicative (ZMod p × ZMod p)) ≃* GL2 p := by
  have hlin : ∀ (φ : Multiplicative (ZMod p × ZMod p) →* Multiplicative (ZMod p × ZMod p))
      (v : ZMod p × ZMod p),
      (φ (Multiplicative.ofAdd v)).toAdd =
        Mat2.act ⟨(φ (Multiplicative.ofAdd (1, 0))).toAdd.1,
                  (φ (Multiplicative.ofAdd (0, 1))).toAdd.1,
                  (φ (Multiplicative.ofAdd (1, 0))).toAdd.2,
                  (φ (Multiplicative.ofAdd (0, 1))).toAdd.2⟩ v := by
    intro φ v
    have hv : Multiplicative.ofAdd v =
        (Multiplicative.ofAdd ((1, 0) : ZMod p × ZMod p)) ^ v.1.val *
        (Multiplicative.ofAdd ((0, 1) : ZMod p × ZMod p)) ^ v.2.val := by
      apply Multiplicative.toAdd.injective
      ext <;> simp [toAdd_mul, toAdd_pow, nsmul_eq_mul, ZMod.natCast_zmod_val]
    rw [hv, map_mul, map_pow, map_pow, toAdd_mul, toAdd_pow, toAdd_pow]
    ext <;> simp [Mat2.act, nsmul_eq_mul, ZMod.natCast_zmod_val, mul_comm]
  let toM : (Multiplicative (ZMod p × ZMod p) →* Multiplicative (ZMod p × ZMod p)) →
      Mat2 (ZMod p) := fun φ =>
    ⟨(φ (Multiplicative.ofAdd (1, 0))).toAdd.1,
     (φ (Multiplicative.ofAdd (0, 1))).toAdd.1,
     (φ (Multiplicative.ofAdd (1, 0))).toAdd.2,
     (φ (Multiplicative.ofAdd (0, 1))).toAdd.2⟩
  have htoM_mul : ∀ φ ψ, toM (φ.comp ψ) = Mat2.mul (toM φ) (toM ψ) := by
    intro φ ψ
    apply Mat2.ext
    · have := congrArg Prod.fst (hlin φ (ψ (Multiplicative.ofAdd (1, 0))).toAdd)
      simpa [toM, Mat2.mul, Mat2.act] using this
    · have := congrArg Prod.fst (hlin φ (ψ (Multiplicative.ofAdd (0, 1))).toAdd)
      simpa [toM, Mat2.mul, Mat2.act] using this
    · have := congrArg Prod.snd (hlin φ (ψ (Multiplicative.ofAdd (1, 0))).toAdd)
      simpa [toM, Mat2.mul, Mat2.act] using this
    · have := congrArg Prod.snd (hlin φ (ψ (Multiplicative.ofAdd (0, 1))).toAdd)
      simpa [toM, Mat2.mul, Mat2.act] using this
  have htoM_one : toM (MonoidHom.id _) = Mat2.one := by apply Mat2.ext <;> simp [toM, Mat2.one]
  exact
    { toFun := fun φ => ⟨toM φ.toMonoidHom, fun h0 => by
        have hcomp : φ.toMonoidHom.comp φ.symm.toMonoidHom = MonoidHom.id _ :=
          MonoidHom.ext fun x => φ.apply_symm_apply x
        have hd := congrArg Mat2.det (htoM_mul φ.toMonoidHom φ.symm.toMonoidHom)
        rw [hcomp, htoM_one, Mat2.det_one, Mat2.det_mul, h0, zero_mul] at hd
        exact one_ne_zero hd⟩
      invFun := fun M =>
        { toFun := fun x => Multiplicative.ofAdd (Mat2.act M.1 x.toAdd)
          invFun := fun x => Multiplicative.ofAdd (Mat2.act (M⁻¹).1 x.toAdd)
          left_inv := fun x => by
            apply Multiplicative.toAdd.injective
            simp only [toAdd_ofAdd, ← Mat2.act_mul]
            change Mat2.act (M⁻¹ * M).1 x.toAdd = x.toAdd
            rw [inv_mul_cancel]; exact Mat2.act_one _
          right_inv := fun x => by
            apply Multiplicative.toAdd.injective
            simp only [toAdd_ofAdd, ← Mat2.act_mul]
            change Mat2.act (M * M⁻¹).1 x.toAdd = x.toAdd
            rw [mul_inv_cancel]; exact Mat2.act_one _
          map_mul' := fun x y => by
            apply Multiplicative.toAdd.injective
            simp only [toAdd_mul, toAdd_ofAdd, Mat2.act_add] }
      left_inv := fun φ => by
        apply DFunLike.ext; intro x
        apply Multiplicative.toAdd.injective
        simp only [MulEquiv.coe_mk, Equiv.coe_fn_mk, toAdd_ofAdd]
        rw [← hlin φ.toMonoidHom x.toAdd, ofAdd_toAdd]
        rfl
      right_inv := fun M => by
        apply Subtype.ext
        apply Mat2.ext <;> simp [toM, Mat2.act]
      map_mul' := fun φ ψ => Subtype.ext (htoM_mul φ.toMonoidHom ψ.toMonoidHom) }

/-- Helper: build invertible change-of-basis matrix from two linearly independent columns. -/
private def basisMat {p : ℕ} [Fact p.Prime] (v₁ v₂ : ZMod p × ZMod p)
    (hv₁ : v₁ ≠ (0, 0)) (hv₂ : ∀ r : ZMod p, v₂ ≠ (r * v₁.1, r * v₁.2)) : GL2 p :=
  ⟨⟨v₁.1, v₂.1, v₁.2, v₂.2⟩, fun hdet => by
    change v₁.1 * v₂.2 - v₂.1 * v₁.2 = 0 at hdet
    by_cases ha : v₁.1 ≠ 0
    · apply hv₂ (v₂.1 * v₁.1⁻¹)
      apply Prod.ext
      · rw [mul_assoc, inv_mul_cancel₀ ha, mul_one]
      · have h0 : v₁.1 * v₂.2 = v₂.1 * v₁.2 := sub_eq_zero.mp hdet
        have h1 := congrArg (v₁.1⁻¹ * ·) h0
        rw [← mul_assoc, inv_mul_cancel₀ ha, one_mul] at h1
        exact h1.trans (by ring)
    · push_neg at ha
      have hc : v₁.2 ≠ 0 := fun h => hv₁ (Prod.ext ha h)
      have hb0 : v₂.1 = 0 := (mul_eq_zero.mp (by simpa [ha] using hdet)).resolve_right hc
      apply hv₂ (v₂.2 * v₁.2⁻¹)
      apply Prod.ext
      · simp [ha, hb0]
      · dsimp only; rw [mul_assoc, inv_mul_cancel₀ hc, mul_one]⟩

private lemma exists_not_smul {p : ℕ} (hp : p.Prime) (v : ZMod p × ZMod p) :
    ∃ w : ZMod p × ZMod p, ∀ r : ZMod p, w ≠ (r * v.1, r * v.2) := by
  classical
  have : NeZero p := ⟨hp.ne_zero⟩
  let line : Finset (ZMod p × ZMod p) := Finset.univ.image (fun r : ZMod p => (r * v.1, r * v.2))
  have hlt : line.card < Fintype.card (ZMod p × ZMod p) := by
    have h1 : line.card ≤ p := by
      simpa [ZMod.card] using Finset.card_image_le (s := (Finset.univ : Finset (ZMod p)))
        (f := fun r : ZMod p => (r * v.1, r * v.2))
    rw [Fintype.card_prod, ZMod.card]
    have := hp.two_le; nlinarith
  have hex : ∃ w : ZMod p × ZMod p, w ∉ line := by
    by_contra hall; push_neg at hall
    have : line = Finset.univ := Finset.eq_univ_iff_forall.mpr hall
    rw [this, Finset.card_univ] at hlt; omega
  rcases hex with ⟨w, hw⟩
  exact ⟨w, fun r hr => hw (Finset.mem_image.mpr ⟨r, Finset.mem_univ r, hr.symm⟩)⟩

private lemma gl2_eq_conj {p : ℕ} [Fact p.Prime] {X Y Z : GL2 p}
    (hEq : X * Y = Y * Z) : Y⁻¹ * X * Y = Z := by
  rw [mul_assoc, hEq]; group

/-- Simultaneous diagonalization of two commuting involutions in `GL2 p` (`p ≥ 5`). -/
private lemma gl2_sim_diag {p : ℕ} [Fact p.Prime] [NeZero p] (hp : p.Prime)
    (h2ne0 : (2 : ZMod p) ≠ 0) (A B : GL2 p)
    (hA2 : A * A = 1) (hB2 : B * B = 1) (hAB : A * B = B * A) :
    ∃ (P : GL2 p) (e₁ d₁ e₂ d₂ : Bool),
      P⁻¹ * A * P = ⟨⟨if e₁ then 1 else -1, 0, 0, if e₂ then 1 else -1⟩, by
        cases e₁ <;> cases e₂ <;> simp [Mat2.det]⟩ ∧
      P⁻¹ * B * P = ⟨⟨if d₁ then 1 else -1, 0, 0, if d₂ then 1 else -1⟩, by
        cases d₁ <;> cases d₂ <;> simp [Mat2.det]⟩ := by
  let h : ZMod p := (2 : ZMod p)⁻¹
  have hh : h + h = 1 := by
    have : h + h = (2 : ZMod p) * (2 : ZMod p)⁻¹ := by dsimp only [h]; ring
    rw [this, mul_inv_cancel₀ h2ne0]
  have hAa : ∀ v, Mat2.act A.1 (Mat2.act A.1 v) = v := fun v => by
    rw [← Mat2.act_mul]; change Mat2.act (A * A).1 v = v; rw [hA2]; exact Mat2.act_one v
  have hBa : ∀ v, Mat2.act B.1 (Mat2.act B.1 v) = v := fun v => by
    rw [← Mat2.act_mul]; change Mat2.act (B * B).1 v = v; rw [hB2]; exact Mat2.act_one v
  have hABa : ∀ v, Mat2.act A.1 (Mat2.act B.1 v) = Mat2.act B.1 (Mat2.act A.1 v) := fun v => by
    rw [← Mat2.act_mul, ← Mat2.act_mul]
    change Mat2.act (A * B).1 v = Mat2.act (B * A).1 v; rw [hAB]
  let sm : ZMod p → ZMod p × ZMod p → ZMod p × ZMod p := fun r v => (r * v.1, r * v.2)
  let proj : Bool → Bool → ZMod p × ZMod p → ZMod p × ZMod p := fun e d v =>
    let w := sm h (v + if e then Mat2.act A.1 v else -Mat2.act A.1 v)
    sm h (w + if d then Mat2.act B.1 w else -Mat2.act B.1 w)
  have hsum : ∀ v, proj true true v + proj true false v +
      proj false true v + proj false false v = v := fun v => by
    have hpair : ∀ x y : ZMod p, h * (x + y) + h * (x + -y) = x := fun x y => by
      calc h * (x + y) + h * (x + -y) = (h + h) * x := by ring
        _ = x := by rw [hh, one_mul]
    apply Prod.ext
    · simp only [proj, sm, Prod.fst_add, Prod.fst_neg, ↓reduceIte, Bool.false_eq_true]
      rw [hpair, add_assoc, hpair]; exact hpair _ _
    · simp only [proj, sm, Prod.snd_add, Prod.snd_neg, ↓reduceIte, Bool.false_eq_true]
      rw [hpair, add_assoc, hpair]; exact hpair _ _
  have hact_neg : ∀ (M : Mat2 (ZMod p)) (v : ZMod p × ZMod p),
      Mat2.act M (-v) = -Mat2.act M v := fun M v => by ext <;> simp [Mat2.act] <;> ring
  have heigA : ∀ e d v,
      Mat2.act A.1 (proj e d v) = sm (if e then 1 else -1) (proj e d v) := by
    intro e d v
    let w := sm h (v + if e then Mat2.act A.1 v else -Mat2.act A.1 v)
    have hwA : Mat2.act A.1 w = sm (if e then 1 else -1) w := by
      cases e <;> simp only [w, sm, ↓reduceIte, Bool.false_eq_true]
      · rw [Mat2.act_smul, Mat2.act_add, hact_neg, hAa]
        ext <;> dsimp <;> ring
      · rw [Mat2.act_smul, Mat2.act_add, hAa]
        ext <;> dsimp <;> ring
    show Mat2.act A.1 (sm h (w + if d then Mat2.act B.1 w else -Mat2.act B.1 w)) =
      sm (if e then 1 else -1) (sm h (w + if d then Mat2.act B.1 w else -Mat2.act B.1 w))
    cases d <;> simp only [sm, ↓reduceIte, Bool.false_eq_true]
    · rw [Mat2.act_smul, Mat2.act_add, hact_neg, hABa, hwA]
      dsimp only [sm]; rw [Mat2.act_smul]
      cases e <;> apply Prod.ext <;> simp only [Prod.fst_add, Prod.snd_add,
        Prod.fst_neg, Prod.snd_neg, ↓reduceIte, Bool.false_eq_true] <;> ring
    · rw [Mat2.act_smul, Mat2.act_add, hABa, hwA]
      dsimp only [sm]; rw [Mat2.act_smul]
      cases e <;> apply Prod.ext <;> simp only [Prod.fst_add, Prod.snd_add,
        ↓reduceIte, Bool.false_eq_true] <;> ring
  have heigB : ∀ e d v,
      Mat2.act B.1 (proj e d v) = sm (if d then 1 else -1) (proj e d v) := by
    intro e d v
    dsimp only [proj]
    cases d <;> simp only [sm, ↓reduceIte, Bool.false_eq_true]
    · rw [Mat2.act_smul, Mat2.act_add, hact_neg, hBa]
      apply Prod.ext <;> simp only [Prod.fst_add, Prod.snd_add,
        Prod.fst_neg, Prod.snd_neg] <;> ring
    · rw [Mat2.act_smul, Mat2.act_add, hBa]
      apply Prod.ext <;> simp only [Prod.fst_add, Prod.snd_add] <;> ring
  have hv1_ex : ∃ e₁ d₁, proj e₁ d₁ (1, 0) ≠ (0, 0) := by
    by_contra hall; push_neg at hall
    have h0 := hsum (1, 0)
    rw [hall true true, hall true false, hall false true, hall false false] at h0
    have h1 : ((0 : ZMod p), (0 : ZMod p)).1 = (1, 0).1 := by
      simpa using congrArg Prod.fst h0
    exact one_ne_zero h1.symm
  rcases hv1_ex with ⟨e₁, d₁, hv1_ne⟩
  let v₁ := proj e₁ d₁ (1, 0)
  rcases exists_not_smul hp v₁ with ⟨u, hu⟩
  have hv2_ex : ∃ e₂ d₂, ∀ r : ZMod p, proj e₂ d₂ u ≠ (r * v₁.1, r * v₁.2) := by
    by_contra hall; push_neg at hall
    rcases hall true true with ⟨r₁, hr₁⟩
    rcases hall true false with ⟨r₂, hr₂⟩
    rcases hall false true with ⟨r₃, hr₃⟩
    rcases hall false false with ⟨r₄, hr₄⟩
    apply hu (r₁ + r₂ + r₃ + r₄)
    rw [← hsum u, hr₁, hr₂, hr₃, hr₄]
    ext <;> dsimp <;> ring
  rcases hv2_ex with ⟨e₂, d₂, hv2_ind⟩
  let v₂ := proj e₂ d₂ u
  let P := basisMat v₁ v₂ hv1_ne hv2_ind
  refine ⟨P, e₁, d₁, e₂, d₂, ?_, ?_⟩
  · apply gl2_eq_conj
    apply Subtype.ext
    change Mat2.mul A.1 P.1 = Mat2.mul P.1 _
    have h1 := heigA e₁ d₁ (1, 0)
    have h2 := heigA e₂ d₂ u
    apply Mat2.ext
    · exact (congrArg Prod.fst h1).trans (by
        change (if e₁ then (1 : ZMod p) else -1) * v₁.1 = v₁.1 * (if e₁ then 1 else -1) + v₂.1 * 0
        ring)
    · exact (congrArg Prod.fst h2).trans (by
        change (if e₂ then (1 : ZMod p) else -1) * v₂.1 = v₁.1 * 0 + v₂.1 * (if e₂ then 1 else -1)
        ring)
    · exact (congrArg Prod.snd h1).trans (by
        change (if e₁ then (1 : ZMod p) else -1) * v₁.2 = v₁.2 * (if e₁ then 1 else -1) + v₂.2 * 0
        ring)
    · exact (congrArg Prod.snd h2).trans (by
        change (if e₂ then (1 : ZMod p) else -1) * v₂.2 = v₁.2 * 0 + v₂.2 * (if e₂ then 1 else -1)
        ring)
  · apply gl2_eq_conj
    apply Subtype.ext
    change Mat2.mul B.1 P.1 = Mat2.mul P.1 _
    have h1 := heigB e₁ d₁ (1, 0)
    have h2 := heigB e₂ d₂ u
    apply Mat2.ext
    · exact (congrArg Prod.fst h1).trans (by
        change (if d₁ then (1 : ZMod p) else -1) * v₁.1 = v₁.1 * (if d₁ then 1 else -1) + v₂.1 * 0
        ring)
    · exact (congrArg Prod.fst h2).trans (by
        change (if d₂ then (1 : ZMod p) else -1) * v₂.1 = v₁.1 * 0 + v₂.1 * (if d₂ then 1 else -1)
        ring)
    · exact (congrArg Prod.snd h1).trans (by
        change (if d₁ then (1 : ZMod p) else -1) * v₁.2 = v₁.2 * (if d₁ then 1 else -1) + v₂.2 * 0
        ring)
    · exact (congrArg Prod.snd h2).trans (by
        change (if d₂ then (1 : ZMod p) else -1) * v₂.2 = v₁.2 * 0 + v₂.2 * (if d₂ then 1 else -1)
        ring)

/-- Sharp elementary bound `g (2 * p ^ 2) ≤ 5` for every odd prime `p ≥ 3`. -/
lemma g_two_mul_prime_sq_le {p : ℕ} (hp : p.Prime) (hp3 : 3 ≤ p) :
    Erdos1160.g (2 * p ^ 2) ≤ 5 := by
  classical
  have : Fact p.Prime := ⟨hp⟩
  have : NeZero p := ⟨hp.ne_zero⟩
  have : NeZero (p ^ 2) := ⟨pow_ne_zero 2 hp.ne_zero⟩
  have hodd : Odd p := hp.odd_of_ne_two (by omega)
  have h2ne0 : (2 : ZMod p) ≠ 0 := fun h0 => by
    have := Nat.le_of_dvd (by decide) ((ZMod.natCast_eq_zero_iff 2 p).mp h0); omega
  let C2 := Multiplicative (ZMod 2)
  let Q1 := Multiplicative (ZMod (p ^ 2))
  let Q2 := Multiplicative (ZMod p × ZMod p)
  let mkC2Hom : ∀ A : GL2 p, A * A = 1 → (C2 →* MulAut Q2) := fun A hA2 =>
    (mulAutVecEquivGL2 p).symm.toMonoidHom.comp
      { toFun := fun k => A ^ (Multiplicative.toAdd k).val
        map_one' := by simp
        map_mul' := fun x y => by
          rw [show Multiplicative.toAdd (x * y) =
            Multiplicative.toAdd x + Multiplicative.toAdd y from toAdd_mul x y]
          have hsq : ∀ u v : ZMod 2, A ^ (u + v).val = A ^ u.val * A ^ v.val := by
            intro u v
            fin_cases u <;> fin_cases v
            · change A ^ ((0 : ZMod 2) + 0).val = A ^ (0 : ZMod 2).val * A ^ (0 : ZMod 2).val; simp
            · change A ^ ((0 : ZMod 2) + 1).val = A ^ (0 : ZMod 2).val * A ^ (1 : ZMod 2).val; simp
            · change A ^ ((1 : ZMod 2) + 0).val = A ^ (1 : ZMod 2).val * A ^ (0 : ZMod 2).val; simp
            · change A ^ ((1 : ZMod 2) + 1).val = A ^ (1 : ZMod 2).val * A ^ (1 : ZMod 2).val
              rw [show ((1 : ZMod 2) + 1).val = 0 by decide, show (1 : ZMod 2).val = 1 by decide]
              simp [hA2]
          exact hsq (Multiplicative.toAdd x) (Multiplicative.toAdd y) }
  let swapM : GL2 p := ⟨⟨0, 1, 1, 0⟩, by simp [Mat2.det]⟩
  have hswap_inv : swapM⁻¹ = swapM := inv_eq_of_mul_eq_one_right (by
    apply Subtype.ext; change Mat2.mul swapM.1 swapM.1 = Mat2.one
    apply Mat2.ext <;> simp [swapM, Mat2.mul, Mat2.one])
  have hswap_diag : ∀ (u v : ZMod p)
      (h1 : (⟨u, 0, 0, v⟩ : Mat2 (ZMod p)).det ≠ 0)
      (h2 : (⟨v, 0, 0, u⟩ : Mat2 (ZMod p)).det ≠ 0),
      swapM⁻¹ * ⟨⟨u, 0, 0, v⟩, h1⟩ * swapM = ⟨⟨v, 0, 0, u⟩, h2⟩ := by
    intro u v _ _; rw [hswap_inv]; apply Subtype.ext
    change Mat2.mul (Mat2.mul swapM.1 ⟨u, 0, 0, v⟩) swapM.1 = ⟨v, 0, 0, u⟩
    apply Mat2.ext <;> simp [swapM, Mat2.mul]
  let diagPair : Fin 3 → Bool × Bool
    | ⟨0, _⟩ => (false, false)
    | ⟨1, _⟩ => (false, true)
    | ⟨2, _⟩ => (true, true)
  let diagGL : Fin 3 → GL2 p := fun idx =>
    let (e₁, e₂) := diagPair idx
    ⟨⟨if e₁ then 1 else -1, 0, 0, if e₂ then 1 else -1⟩, by
      cases e₁ <;> cases e₂ <;> simp [Mat2.det]⟩
  have hdiag2 : ∀ idx : Fin 3, diagGL idx * diagGL idx = 1 := fun idx => by
    fin_cases idx <;>
      (apply Subtype.ext; change Mat2.mul _ _ = Mat2.one
       apply Mat2.ext <;> simp [diagGL, diagPair, Mat2.mul, Mat2.one])
  let Code := (C2 →* MulAut Q1) ⊕ Fin 3
  have : Finite (C2 →* MulAut Q1) := Finite.of_injective DFunLike.coe DFunLike.coe_injective
  have hCode_card : Nat.card Code ≤ 5 := by
    let : Fintype (C2 →* MulAut Q1) := Fintype.ofFinite _
    rw [Nat.card_eq_fintype_card, Fintype.card_sum, Fintype.card_fin]
    have h1 : Fintype.card (C2 →* MulAut Q1) ≤ 2 := by
      rw [← Nat.card_eq_fintype_card]
      exact card_hom_two_group_zmod_sq_le (a := 1) hp hodd
        (by rw [show C2 = Multiplicative (ZMod 2) from rfl,
          Nat.card_congr Multiplicative.toAdd, Nat.card_zmod]; decide)
    omega
  have : ∀ φ : C2 →* MulAut Q1, Finite (SemidirectProduct Q1 C2 φ) := finite_semidirect
  have : ∀ φ : C2 →* MulAut Q2, Finite (SemidirectProduct Q2 C2 φ) := finite_semidirect
  let repGrp : Code → FiniteGrp.{0}
    | Sum.inl φ => FiniteGrp.of (SemidirectProduct Q1 C2 φ)
    | Sum.inr idx => FiniteGrp.of (SemidirectProduct Q2 C2 (mkC2Hom (diagGL idx) (hdiag2 idx)))
  have hcov : ∀ G : FiniteGrp.{0}, Nat.card G = 2 * p ^ 2 →
      ∃ x : Code, Nonempty (G ≃* repGrp x) := by
    intro G hG
    rcases split_unique_sylow hp (by decide) (by decide) (by omega) hG
      with ⟨P, S, hPN, hPcard, hScard, hcomp⟩
    have : P.Normal := hPN
    have hC2c : Nat.card C2 = 2 := by
      rw [show C2 = Multiplicative (ZMod 2) from rfl,
        Nat.card_congr Multiplicative.toAdd, Nat.card_zmod]
    let eS : S ≃* C2 := by
      have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
      exact mulEquivOfPrimeCardEq hScard hC2c
    rcases card_prime_sq_cases hp hPcard with hP | hP
    · rcases hP with ⟨eP⟩
      exact ⟨Sum.inl _, ⟨(SemidirectProduct.mulEquivSubgroup hcomp).symm.trans
        (SemidirectProduct.congr' eP eS)⟩⟩
    · rcases hP with ⟨eP⟩
      have hexφ : ∃ φ : C2 →* MulAut Q2, Nonempty (G ≃* SemidirectProduct Q2 C2 φ) :=
        ⟨_, ⟨(SemidirectProduct.mulEquivSubgroup hcomp).symm.trans
          (SemidirectProduct.congr' eP eS)⟩⟩
      rcases hexφ with ⟨φ, ⟨eq1⟩⟩
      let A : GL2 p := mulAutVecEquivGL2 p (φ (Multiplicative.ofAdd 1))
      have hA2 : A * A = 1 := by
        dsimp only [A]; rw [← map_mul, ← map_mul]
        have : Multiplicative.ofAdd (1 : ZMod 2) * Multiplicative.ofAdd 1 = 1 :=
          Multiplicative.toAdd.injective (by decide)
        rw [this, map_one, map_one]
      have hφ_eq : φ = mkC2Hom A hA2 := by
        apply DFunLike.ext; intro k
        have hk : k = 1 ∨ k = Multiplicative.ofAdd (1 : ZMod 2) := by
          rcases (by decide : ∀ u : ZMod 2, u = 0 ∨ u = 1) (Multiplicative.toAdd k) with h0 | h1
          · left; exact Multiplicative.toAdd.injective h0
          · right; exact Multiplicative.toAdd.injective h1
        rcases hk with rfl | rfl
        · simp
        · apply (mulAutVecEquivGL2 p).injective
          simp [mkC2Hom, A, show (1 : ZMod 2).val = 1 by decide]
      rcases gl2_sim_diag hp h2ne0 A 1 hA2 (mul_one 1) (by simp)
        with ⟨M, e₁, _, e₂, _, hMA, _⟩
      have hex_idx : ∃ (M' : GL2 p) (idx : Fin 3), M'⁻¹ * A * M' = diagGL idx := by
        cases e₁ <;> cases e₂
        · exact ⟨M, 0, hMA⟩
        · exact ⟨M, 1, hMA⟩
        · refine ⟨M * swapM, 1, ?_⟩
          rw [show (M * swapM)⁻¹ * A * (M * swapM) = swapM⁻¹ * (M⁻¹ * A * M) * swapM by group, hMA]
          exact hswap_diag _ _ _ _
        · exact ⟨M, 2, hMA⟩
      rcases hex_idx with ⟨M', idx, hM'⟩
      refine ⟨Sum.inr idx, ?_⟩
      let cAut : MulAut Q2 := (mulAutVecEquivGL2 p).symm M'⁻¹
      refine ⟨eq1.trans (semidirectConjEquiv cAut fun k => ?_)⟩
      rw [hφ_eq]
      apply (mulAutVecEquivGL2 p).injective
      simp only [mkC2Hom, cAut, map_mul, map_inv, MonoidHom.comp_apply,
        MulEquiv.coe_toMonoidHom, MulEquiv.apply_symm_apply, MonoidHom.coe_mk, OneHom.coe_mk,
        inv_inv]
      rw [← hM']
      have : (M'⁻¹ * A * M') ^ (Multiplicative.toAdd k).val =
          ((MulAut.conj M'⁻¹) A) ^ (Multiplicative.toAdd k).val := by simp
      rw [this, ← map_pow]; simp
  let f : classesOfOrder (2 * p ^ 2) → Code := fun c =>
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
  exact (g_le_of_inj f hf).trans hCode_card

theorem main_proof : OMA.R_Erdos1160_erdos_1160_R1_H2_R1_H3_R2_H1_R1.H1 := by
  intro p m hp hp3 hm _hlo _hhi
  exact (g_two_mul_prime_sq_le hp hp3).trans ((by decide : 5 ≤ 7).trans (seven_le_g_two_pow hm))

end Erdos1160R1H2R1H3R2H1R1H1

theorem OMA.solution : OMA.R_Erdos1160_erdos_1160_R1_H2_R1_H3_R2_H1_R1.H1 :=
  Erdos1160R1H2R1H3R2H1R1H1.main_proof
