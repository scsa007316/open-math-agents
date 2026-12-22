import OMAReductions.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1
import Mathlib
open Rat (cast_natCast)
open Bool (and_eq_true)
open Function (comp_apply comp_def)
open Complex (I_im I_re add_im add_re conj_im conj_re exp_ofReal_mul_I_im exp_ofReal_mul_I_re mul_conj' mul_im mul_re ofReal_im ofReal_neg ofReal_re star_def)
open List (mem_toFinset)
open Real (abs_cos_le_one abs_sin_le_one cos cos_add hasDerivAt_sin sin sin_add)
open Nat (cast_ofNat cast_sub factorial)
open Finset (range sum_congr)

-- Reused by lts-wiki: OMA.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1.H1 states the same proposition as OMA.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H2_R1_H2_R1_H1_R1_H1_R1_H4_R1_H3_R1_H4_R1_H1_R1.H1,
-- solved in proofs/Erdos114.erdos_114.R1.H2.R1.H4.R2.H2.R1.H2.R1.H1.R1.H1.R1.H4.R1.H3.R1.H4.R1.H1.R1.H1.lean (LTS 8351d4d). Not compiled here: LTS CI decides.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/8351d4db27690f6d5ecb09cb45fe94dbeebe2a11/proofs/Erdos114.erdos_114.R1.H2.R1.H4.R2.H2.R1.H2.R1.H1.R1.H1.R1.H4.R1.H3.R1.H4.R1.H1.R1.H1.lean (via LTS Wiki)

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/3a2fa1ceb04884600ef7048eb69a9703c663a784/proofs/Erdos114.erdos_114.R1.H2.R1.H4.R2.H2.R1.H1.R1.H2.R1.H2.R1.H1.R1.H4.R1.H3.R1.H1.lean (via LTS Wiki)
-- This reuses the merged dyadic verifier for Teng Zhang’s quartic chart estimates.
-- The enclosures and rectangle covers below were computed independently
-- for sheet 2 on [109/128, 111/128]. The kernel checks all 569 rectangles
-- and a separate strict area estimate on each closed subinterval.

noncomputable section
def dP (m p : Int) : Dyadic := Dyadic.ofIntWithPrec m p
instance : LinearOrder Dyadic where
  le_refl := Std.IsPreorder.le_refl
  le_trans := Std.IsPreorder.le_trans
  le_antisymm := Std.IsPartialOrder.le_antisymm
  lt_iff_le_not_ge := Std.LawfulOrderLT.lt_iff
  le_total := Std.IsLinearOrder.le_total
  toDecidableLE := Dyadic.instDecidableLE
instance : AddCommGroup Dyadic where
  nsmul := (· * ·)
  zsmul := (· * ·)
  add_zero := Dyadic.add_zero
  zero_add := Dyadic.zero_add
  add_assoc := Dyadic.add_assoc
  sub_eq_add_neg _ _ := rfl
  neg_add_cancel := Dyadic.neg_add_cancel
  add_comm := Dyadic.add_comm
  nsmul_zero := by grind
  nsmul_succ := by grind
  zsmul_zero' := by grind
  zsmul_succ' := by grind
  zsmul_neg' := by grind
namespace Dyadic
def step (prec : Int) : Dyadic := .ofOdd 1 prec (by decide)
theorem ofIntWithPrec_one (prec : Int) : ofIntWithPrec 1 prec = step prec := by
  simp [step, ofIntWithPrec, Int.trailingZeros_eq_zero_of_mod_eq (show 1 % 2 = 1 by decide)]
section Real
def toReal (d : Dyadic) : ℝ := d.toRat
@[simp]
lemma toReal_natCast (n : ℕ) : toReal (n : Dyadic) = (n : ℝ) := by simp [toReal]
@[simp]
lemma toReal_ofNat (n : ℕ) [n.AtLeastTwo] :
    toReal (ofNat(n) : Dyadic) = (ofNat(n) : ℝ) := by
  rw [← cast_ofNat (R := Dyadic), ← cast_ofNat (R := ℝ)]
  exact toReal_natCast n
@[simp]
lemma toReal_intCast (z : ℤ) : toReal (z : Dyadic) = (z : ℝ) := by simp [toReal]
@[simp]
lemma toReal_add (a b : Dyadic) : toReal (a + b) = toReal a + toReal b := by simp [toReal]
@[simp]
lemma toReal_mul (a b : Dyadic) : toReal (a * b) = toReal a * toReal b := by simp [toReal]
@[simp]
lemma toReal_pow (a : Dyadic) (n : ℕ) : toReal (a ^ n) = toReal a ^ n := by
  simpa [toReal] using map_pow (Rat.castHom ℝ) a.toRat n
def toRealAddMonoidHom : Dyadic →+ ℝ where
  toFun := toReal
  map_zero' := by simp [toReal]
  map_add' := toReal_add
@[simp]
lemma toReal_le_toReal {a b : Dyadic} : toReal a ≤ toReal b ↔ a ≤ b := by simp [toReal]
@[simp]
lemma toReal_lt_toReal {a b : Dyadic} : toReal a < toReal b ↔ a < b := by simp [toReal]
def toRealOrderEmbedding : Dyadic ↪o ℝ :=
  OrderEmbedding.ofStrictMono toReal fun _ _ h ↦ toReal_lt_toReal.2 h
end Real
end Dyadic
namespace Inclusion
class ToSet (Iα : Type*) (α : outParam Type*) where
    toSet : Iα → Set α
instance {Iα α : Type*} [ToSet Iα α] : Membership α Iα where
  mem s a := ToSet.toSet s a
lemma ToSet.mem_def {Iα α : Type*} [ToSet Iα α] (a : α) (s : Iα) :
    a ∈ s ↔ a ∈ ToSet.toSet s := Iff.rfl
lemma ToSet.mem_of_eq_of_mem {Iα α : Type*} [ToSet Iα α] {x y : α} {s : Iα}
    (hxy : x = y) (hy : y ∈ s) : x ∈ s := hxy ▸ hy
lemma ToSet.mem_of_mem_of_eq {Iα α : Type*} [ToSet Iα α] {x y : α} {s : Iα}
    (hxy : x = y) (hx : x ∈ s) : y ∈ s := hxy ▸ hx
class Univ (Iα α : Type*) [ToSet Iα α] where
    univ : Iα
    mem_univ (x : α) : x ∈ univ
class Refine (Iα α : Type*) [ToSet Iα α] where
    refine : Iα → Iα → Iα
    mem_refine {x : α} {s t : Iα} (hs : x ∈ s) (ht : x ∈ t) : x ∈ refine s t
class Coarsen (Iα α : Type*) [ToSet Iα α] where
    coarsen : Iα → Iα → Iα
    mem_coarsen_left {x : α} {s t : Iα} (hx : x ∈ s) : x ∈ coarsen s t
    mem_coarsen_right {x : α} {s t : Iα} (hx : x ∈ t) : x ∈ coarsen s t
universe u
structure Cover (Iα α : Type*) [ToSet Iα α] where
    coverMap {Iβ β : Type u} [ToSet Iβ β] [Coarsen Iβ β] (s : Iα) (F : Iα → Iβ) : Iβ
    mem_coverMap {Iβ β : Type u} [ToSet Iβ β] [Coarsen Iβ β] {s : Iα} {F : Iα → Iβ} {x : α} {y : β}
    (hx : x ∈ s) (hy : ∀ t, x ∈ t → y ∈ F t) : y ∈ coverMap s F
section IntervalBool
inductive IntervalBool
  | true
  | false
  | undetermined
def IntervalBool.toPropSet : IntervalBool → Set Prop
  | true => {True}
  | false => {False}
  | undetermined => {True, False}
instance : ToSet IntervalBool Prop := ⟨IntervalBool.toPropSet⟩
@[simp]
theorem IntervalBool.mem_true_iff {p : Prop} : p ∈ IntervalBool.true ↔ p := by
  simp [ToSet.mem_def, ToSet.toSet, IntervalBool.toPropSet]
@[simp]
theorem IntervalBool.mem_false_iff {p : Prop} : p ∈ IntervalBool.false ↔ ¬p := by
  simp [ToSet.mem_def, ToSet.toSet, IntervalBool.toPropSet]
theorem IntervalBool.mem_true {p : Prop} (hp : p) : p ∈ IntervalBool.true :=
  IntervalBool.mem_true_iff.2 hp
theorem IntervalBool.mem_false {p : Prop} (hp : ¬p) : p ∈ IntervalBool.false :=
  IntervalBool.mem_false_iff.2 hp
@[simp]
theorem IntervalBool.mem_undetermined (p : Prop) : p ∈ IntervalBool.undetermined := by
  simpa [ToSet.mem_def, ToSet.toSet, IntervalBool.toPropSet] using Classical.em p
def IntervalBool.not : IntervalBool → IntervalBool
  | .true => .false
  | .false => .true
  | .undetermined => .undetermined
theorem IntervalBool.not_mem {p : Prop} {a : IntervalBool}
    (hp : p ∈ a) : (¬p) ∈ a.not := by
  cases a <;> by_cases hp' : p <;> simp_all [IntervalBool.not]
def IntervalBool.and : IntervalBool → IntervalBool → IntervalBool
  | .true, .true => .true
  | .false, _ | _, .false => .false
  | _, _ => .undetermined
theorem IntervalBool.and_mem {p q : Prop} {a b : IntervalBool}
    (hp : p ∈ a) (hq : q ∈ b) : (p ∧ q) ∈ a.and b := by
  cases a <;> cases b <;> simp_all [IntervalBool.and]
def IntervalBool.or : IntervalBool → IntervalBool → IntervalBool
  | .true, _ | _, .true => .true
  | .false, .false => .false
  | _, _ => .undetermined
theorem IntervalBool.or_mem {p q : Prop} {a b : IntervalBool}
    (hp : p ∈ a) (hq : q ∈ b) : (p ∨ q) ∈ a.or b := by
  cases a <;> cases b <;> by_cases hp' : p <;> by_cases hq' : q <;>
    simp_all [IntervalBool.or]
theorem true_of_mem_intervalBool_true {p : Prop} (hp : p ∈ IntervalBool.true) : p :=
  IntervalBool.mem_true_iff.1 hp
theorem true_of_mem_intervalBool_eq_true {p : Prop} {b : IntervalBool} (hp : p ∈ b)
    (hb : b = IntervalBool.true) : p :=
  true_of_mem_intervalBool_true (hb ▸ hp)
def IntervalBool.isTrue : IntervalBool → Bool
  | .true => Bool.true
  | .false | .undetermined => Bool.false
theorem IntervalBool.eq_true_of_isTrue_eq_true {b : IntervalBool}
    (h : b.isTrue = Bool.true) : b = .true := by
  cases b <;> simp_all [IntervalBool.isTrue]
def IntervalBool.union : IntervalBool → IntervalBool → IntervalBool
  | .true, .true => .true
  | .false, .false => .false
  | _, _ => .undetermined
instance : Coarsen IntervalBool Prop where
  coarsen := IntervalBool.union
  mem_coarsen_left := by
    intro p s t hp
    cases s <;> cases t <;> simp_all [IntervalBool.union]
  mem_coarsen_right := by
    intro p s t hp
    cases s <;> cases t <;> simp_all [IntervalBool.union]
end IntervalBool
end Inclusion
namespace Inclusion
variable {α β : Type*}
structure DInterval (α : Type*) where
    lb : WithBot α
    ub : WithTop α
  deriving Inhabited
def DInterval.toSet [Preorder α] (I : DInterval α) : Set α := {a | I.lb ≤ a ∧ a ≤ I.ub}
instance [Preorder α] : ToSet (DInterval α) α := ⟨DInterval.toSet⟩
@[simp]
theorem DInterval.mem_def [Preorder α] {x : α} {I : DInterval α} :
    x ∈ I ↔ I.lb ≤ x ∧ x ≤ I.ub := Iff.rfl
def DInterval.map (I : DInterval α) (f : α → β) : DInterval β :=
  ⟨WithBot.map f I.lb, WithTop.map f I.ub⟩
theorem DInterval.map_map {γ : Type*} (I : DInterval α) (f : α → β) (g : β → γ) :
    (I.map f).map g = I.map (g ∘ f) := by
  simp [DInterval.map, WithBot.map_map, WithTop.map_map]
theorem DInterval.map_comp {γ : Type*} (I : DInterval α) (f : α → β) (g : β → γ) :
    I.map (g ∘ f) = (I.map f).map g := (I.map_map f g).symm
theorem DInterval.mem_map_iff [Preorder β] (f : α → β) {x : β} {I : DInterval α} :
    x ∈ I.map f ↔ (∀ a : α, I.lb = ↑a → f a ≤ x) ∧
      (∀ a : α, I.ub = ↑a → x ≤ f a) := by
  simp [DInterval.map, WithBot.le_coe_iff, WithTop.coe_le_iff,
    WithBot.map_eq_some_iff, WithTop.map_eq_some_iff]
def DInterval.univ (α : Type*) : DInterval α := ⟨⊥, ⊤⟩
instance [Preorder α] : Univ (DInterval α) α where
  univ := DInterval.univ α
  mem_univ _ := ⟨bot_le, le_top⟩
theorem DInterval.mem_map_univ [Preorder β] (f : α → β) (x : β) :
    x ∈ (DInterval.univ α).map f := ⟨bot_le, le_top⟩
def DInterval.singleton (a : α) : DInterval α := ⟨a, a⟩
theorem DInterval.mem_map_singleton [Preorder β] (a : α) (f : α → β) :
    f a ∈ (DInterval.singleton a).map f := ⟨le_rfl, le_rfl⟩
def DInterval.Icc (lb : WithBot α) (ub : WithTop α) : DInterval α := ⟨lb, ub⟩
theorem DInterval.mem_map_Icc [Preorder β] (f : α → β) {lb ub : α} {x : β}
    (hl : f lb ≤ x) (hu : x ≤ f ub) : x ∈ (DInterval.Icc lb ub).map f :=
  ⟨WithBot.coe_le_coe.2 hl, WithTop.coe_le_coe.2 hu⟩
theorem DInterval.map_lb_le [Preorder β] (f : α → β) {lb : α} {ub : WithTop α} {x : β}
    (hx : x ∈ (DInterval.Icc lb ub).map f) : f lb ≤ x :=
  WithBot.coe_le_coe.1 hx.1
theorem DInterval.le_map_ub [Preorder β] (f : α → β) {lb : WithBot α} {ub : α} {x : β}
    (hx : x ∈ (DInterval.Icc lb ub).map f) : x ≤ f ub :=
  WithTop.coe_le_coe.1 hx.2
def DInterval.Iic (ub : WithTop α) : DInterval α := ⟨⊥, ub⟩
def DInterval.Ici (lb : WithBot α) : DInterval α := ⟨lb, ⊤⟩
theorem DInterval.mem_Iic_of_le [Preorder α] {x y : α} {I : DInterval α}
    (hxy : x ≤ y) (hy : y ∈ I) : x ∈ DInterval.Iic I.ub :=
  ⟨bot_le, (WithTop.coe_le_coe.2 hxy).trans hy.2⟩
theorem DInterval.mem_Ici_of_le [Preorder α] {x y : α} {I : DInterval α}
    (hxy : x ≤ y) (hx : x ∈ I) : y ∈ DInterval.Ici I.lb :=
  ⟨hx.1.trans (WithBot.coe_le_coe.2 hxy), le_top⟩
theorem DInterval.mem_Icc_of_le [Preorder α] {a b x : α} {I J : DInterval α}
    (ha : a ∈ I) (hax : a ≤ x) (hxb : x ≤ b) (hb : b ∈ J) :
    x ∈ DInterval.Icc I.lb J.ub := by
  grind [WithBot.some, WithTop.some, ← WithBot.coe_zero, ← WithTop.coe_zero, ← WithBot.none_eq_bot, ← WithTop.none_eq_top, WithBot.coe_le_coe, WithTop.coe_le_coe, = WithBot.coe_le_iff, = WithTop.le_coe_iff, OrderEmbedding.le_iff_le, = DInterval.mem_map_iff, DInterval.mem_def, DInterval.Icc, WithBot.le_coe_iff, WithTop.coe_le_iff]
theorem DInterval.mem_Iic_of_lt [Preorder α] {x y : α} {I : DInterval α}
    (hxy : x < y) (hy : y ∈ I) : x ∈ DInterval.Iic I.ub :=
  DInterval.mem_Iic_of_le hxy.le hy
theorem DInterval.mem_Ici_of_lt [Preorder α] {x y : α} {I : DInterval α}
    (hxy : x < y) (hx : x ∈ I) : y ∈ DInterval.Ici I.lb :=
  DInterval.mem_Ici_of_le hxy.le hx
theorem DInterval.mem_Ici_of_mem_Ici [Preorder α] {a x : α} {I : DInterval α}
    (hx : x ∈ Set.Ici a) (ha : a ∈ I) : x ∈ DInterval.Ici I.lb :=
  DInterval.mem_Ici_of_le hx ha
theorem DInterval.mem_Ici_of_mem_Ioi [Preorder α] {a x : α} {I : DInterval α}
    (hx : x ∈ Set.Ioi a) (ha : a ∈ I) : x ∈ DInterval.Ici I.lb :=
  DInterval.mem_Ici_of_le hx.le ha
theorem DInterval.mem_Iic_of_mem_Iic [Preorder α] {b x : α} {I : DInterval α}
    (hx : x ∈ Set.Iic b) (hb : b ∈ I) : x ∈ DInterval.Iic I.ub :=
  DInterval.mem_Iic_of_le hx hb
theorem DInterval.mem_Iic_of_mem_Iio [Preorder α] {b x : α} {I : DInterval α}
    (hx : x ∈ Set.Iio b) (hb : b ∈ I) : x ∈ DInterval.Iic I.ub :=
  DInterval.mem_Iic_of_le hx.le hb
theorem DInterval.mem_Icc_of_mem_Ico [Preorder α] {a b x : α} {I J : DInterval α}
    (hx : x ∈ Set.Ico a b) (ha : a ∈ I) (hb : b ∈ J) :
    x ∈ DInterval.Icc I.lb J.ub :=
  DInterval.mem_Icc_of_le ha hx.1 hx.2.le hb
theorem DInterval.mem_Icc_of_mem_Ioc [Preorder α] {a b x : α} {I J : DInterval α}
    (hx : x ∈ Set.Ioc a b) (ha : a ∈ I) (hb : b ∈ J) :
    x ∈ DInterval.Icc I.lb J.ub :=
  DInterval.mem_Icc_of_le ha hx.1.le hx.2 hb
theorem DInterval.mem_Icc_of_mem_Icc [Preorder α] {a b x : α} {I J : DInterval α}
    (hx : x ∈ Set.Icc a b) (ha : a ∈ I) (hb : b ∈ J) :
    x ∈ DInterval.Icc I.lb J.ub :=
  DInterval.mem_Icc_of_le ha hx.1 hx.2 hb
theorem DInterval.mem_Icc_of_mem_Ioo [Preorder α] {a b x : α} {I J : DInterval α}
    (hx : x ∈ Set.Ioo a b) (ha : a ∈ I) (hb : b ∈ J) :
    x ∈ DInterval.Icc I.lb J.ub :=
  DInterval.mem_Icc_of_le ha hx.1.le hx.2.le hb
def DInterval.inter [LinearOrder α] (I J : DInterval α) : DInterval α :=
  ⟨max I.lb J.lb, min I.ub J.ub⟩
instance [LinearOrder α] : Refine (DInterval α) α where
  refine := DInterval.inter
  mem_refine hs ht := ⟨max_le hs.1 ht.1, le_min hs.2 ht.2⟩
@[simp]
theorem DInterval.map_inter [LinearOrder α] [LinearOrder β] (f : α ↪o β) (I J : DInterval α) :
    (I.inter J).map f = (I.map f).inter (J.map f) := by
  simp [f.monotone.withBot_map.map_max, f.monotone.withTop_map.map_min,
    DInterval.inter, DInterval.map]
theorem DInterval.inter_mem [LinearOrder α] [LinearOrder β] (f : α ↪o β)
    {x : β} {I J : DInterval α} (hxI : x ∈ I.map f) (hxJ : x ∈ J.map f) :
    x ∈ (I.inter J).map f := by
  grind [WithBot.some, WithTop.some, ← WithBot.coe_zero, ← WithTop.coe_zero, ← WithBot.none_eq_bot, ← WithTop.none_eq_top, WithBot.coe_le_coe, WithTop.coe_le_coe, = WithBot.coe_le_iff, = WithTop.le_coe_iff, OrderEmbedding.le_iff_le, = DInterval.mem_map_iff, DInterval.inter, max_le, le_min]
def DInterval.hull [LinearOrder α] (I J : DInterval α) : DInterval α :=
  ⟨min I.lb J.lb, max I.ub J.ub⟩
theorem DInterval.mem_hull_left [LinearOrder α] {x : α} {I J : DInterval α} (hx : x ∈ I) :
    x ∈ I.hull J := by
  grind [WithBot.some, WithTop.some, ← WithBot.coe_zero, ← WithTop.coe_zero, ← WithBot.none_eq_bot, ← WithTop.none_eq_top, WithBot.coe_le_coe, WithTop.coe_le_coe, = WithBot.coe_le_iff, = WithTop.le_coe_iff, OrderEmbedding.le_iff_le, = DInterval.mem_map_iff, DInterval.mem_def, DInterval.hull, min_le_left, le_max_left]
theorem DInterval.mem_hull_right [LinearOrder α] {x : α} {I J : DInterval α} (hx : x ∈ J) :
    x ∈ I.hull J := by
  grind [WithBot.some, WithTop.some, ← WithBot.coe_zero, ← WithTop.coe_zero, ← WithBot.none_eq_bot, ← WithTop.none_eq_top, WithBot.coe_le_coe, WithTop.coe_le_coe, = WithBot.coe_le_iff, = WithTop.le_coe_iff, OrderEmbedding.le_iff_le, = DInterval.mem_map_iff, DInterval.mem_def, DInterval.hull, min_le_right, le_max_right]
instance [LinearOrder α] : Coarsen (DInterval α) α where
  coarsen := DInterval.hull
  mem_coarsen_left := DInterval.mem_hull_left
  mem_coarsen_right := DInterval.mem_hull_right
@[simp]
theorem DInterval.map_hull [LinearOrder α] [LinearOrder β] (f : α ↪o β) (I J : DInterval α) :
    (I.hull J).map f = (I.map f).hull (J.map f) := by
  simp [f.monotone.withBot_map.map_min, f.monotone.withTop_map.map_max,
    DInterval.hull, DInterval.map]
theorem DInterval.hull_mem_left [LinearOrder α] [LinearOrder β] (f : α ↪o β)
    {x : β} {I J : DInterval α} (hx : x ∈ I.map f) : x ∈ (I.hull J).map f := by
  simpa using DInterval.mem_hull_left hx
theorem DInterval.hull_mem_right [LinearOrder α] [LinearOrder β] (f : α ↪o β)
    {x : β} {I J : DInterval α} (hx : x ∈ J.map f) : x ∈ (I.hull J).map f := by
  simpa using DInterval.mem_hull_right hx
def DInterval.add [Add α] (I J : DInterval α) : DInterval α where
  lb := match I.lb, J.lb with
    | some a, some b => some (a + b)
    | _, _ => ⊥
  ub := match I.ub, J.ub with
    | some a, some b => some (a + b)
    | _, _ => ⊤
@[simp]
theorem DInterval.add_lb [AddZero α] (I J : DInterval α) : (I.add J).lb = I.lb + J.lb := by
  rcases I with ⟨_ | il, iu⟩ <;> rcases J with ⟨_ | jl, ju⟩ <;> rfl
@[simp]
theorem DInterval.add_ub [AddZero α] (I J : DInterval α) : (I.add J).ub = I.ub + J.ub := by
  rcases I with ⟨il, _ | iu⟩ <;> rcases J with ⟨jl, _ | ju⟩ <;> rfl
theorem DInterval.add_mem [AddZero α] [AddCommMonoid β] [Preorder β] [IsOrderedAddMonoid β]
    (f : α →+ β) {x y : β} {I J : DInterval α} (hx : x ∈ I.map f) (hy : y ∈ J.map f) :
    x + y ∈ (I.add J).map f := by
  rw [DInterval.mem_map_iff] at hx hy ⊢
  refine ⟨fun a ha => ?_, fun a ha => ?_⟩
  · rw [DInterval.add_lb, WithBot.add_eq_coe] at ha
    obtain ⟨b, c, hb, hc, rfl⟩ := ha
    rw [map_add]
    exact add_le_add (hx.1 b hb.symm) (hy.1 c hc.symm)
  · rw [DInterval.add_ub, WithTop.add_eq_coe] at ha
    obtain ⟨b, c, hb, hc, rfl⟩ := ha
    rw [map_add]
    exact add_le_add (hx.2 b hb.symm) (hy.2 c hc.symm)
def DInterval.neg [Neg α] (I : DInterval α) : DInterval α where
  lb := match I.ub with
    | some a => some (-a)
    | ⊤ => ⊥
  ub := match I.lb with
    | some a => some (-a)
    | ⊥ => ⊤
theorem DInterval.neg_mem [AddGroup α] [AddCommGroup β] [Preorder β] [IsOrderedAddMonoid β]
    (f : α →+ β) {x : β} {I : DInterval α} (hx : x ∈ I.map f) : -x ∈ I.neg.map f := by
  rw [DInterval.mem_map_iff] at hx ⊢
  rcases I with ⟨_ | l, _ | u⟩ <;>
    refine ⟨fun a ha => ?_, fun a ha => ?_⟩ <;>
    simp only [DInterval.neg] at ha <;>
    first
    | exact absurd ha (by simp)
    | (obtain rfl := Option.some.inj ha
       first
       | (rw [map_neg]; exact neg_le_neg_iff.2 (hx.2 _ rfl))
       | (rw [map_neg]; exact neg_le_neg_iff.2 (hx.1 _ rfl)))
def DInterval.abs [Zero α] [Neg α] [LinearOrder α] (I : DInterval α) : DInterval α :=
  match I.lb with
  | some lb =>
    if 0 ≤ lb then
      I
    else
      match I.ub with
      | some ub => if ub ≤ 0 then  ⟨some (-ub), some (-lb)⟩ else ⟨0, some (max (-lb) ub)⟩
      | ⊤ => DInterval.Ici 0
  | ⊥ =>
    let lb := match I.ub with
      | some ub => if ub ≤ 0 then some (-ub) else 0
      | ⊤ => 0
    DInterval.Ici lb
def DInterval.sub [Sub α] (I J : DInterval α) : DInterval α where
  lb := match I.lb, J.ub with
    | some a, some b => some (a - b)
    | _, _ => ⊥
  ub := match I.ub, J.lb with
    | some a, some b => some (a - b)
    | _, _ => ⊤
theorem DInterval.sub_eq_add_neg [AddGroup α] (I J : DInterval α) : I.sub J = I.add J.neg := by
  rcases I with ⟨_ | il, _ | iu⟩ <;> rcases J with ⟨_ | jl, _ | ju⟩ <;>
    simp [DInterval.sub, DInterval.add, DInterval.neg, _root_.sub_eq_add_neg] <;> rfl
theorem DInterval.sub_mem [AddGroup α] [AddCommGroup β] [Preorder β] [IsOrderedAddMonoid β]
    (f : α →+ β) {x y : β} {I J : DInterval α}
    (hx : x ∈ I.map f) (hy : y ∈ J.map f) : x - y ∈ (I.sub J).map f := by
  rw [_root_.sub_eq_add_neg, DInterval.sub_eq_add_neg]
  exact DInterval.add_mem f hx (DInterval.neg_mem f hy)
def DInterval.mulBound [Mul α] [Zero α] [DecidableEq α] :
    Option α → Option α → Option α
  | some a, some b => some (a * b)
  | some a, none => if a = 0 then some 0 else none
  | none, some b => if b = 0 then some 0 else none
  | none, none => none
theorem DInterval.map_mulBound_le [Mul α] [Zero α] [DecidableEq α] [LE β]
    (f : α → β) (a b : Option α) {z : β}
    (hmul : ∀ x y, a = some x → b = some y → f (x * y) ≤ z)
    (hzero : (a = none ∧ b = some 0 ∨ a = some 0 ∧ b = none) → f 0 ≤ z) :
    WithBot.map f (DInterval.mulBound a b : WithBot α) ≤ z := by
  rcases a with _ | x <;> rcases b with _ | y
  · exact bot_le
  · by_cases hy : y = 0
    · subst hy
      simp only [DInterval.mulBound, if_pos (rfl : (0:α) = 0)]
      exact WithBot.coe_le_coe.2 (hzero (Or.inl ⟨rfl, rfl⟩))
    · simp only [DInterval.mulBound, if_neg hy]
      exact bot_le
  · by_cases hx : x = 0
    · subst hx
      simp only [DInterval.mulBound, if_pos (rfl : (0:α) = 0)]
      exact WithBot.coe_le_coe.2 (hzero (Or.inr ⟨rfl, rfl⟩))
    · simp only [DInterval.mulBound, if_neg hx]
      exact bot_le
  · exact WithBot.coe_le_coe.2 (hmul x y rfl rfl)
theorem DInterval.le_map_mulBound [Mul α] [Zero α] [DecidableEq α] [LE β]
    (f : α → β) (a b : Option α) {z : β}
    (hmul : ∀ x y, a = some x → b = some y → z ≤ f (x * y))
    (hzero : (a = none ∧ b = some 0 ∨ a = some 0 ∧ b = none) → z ≤ f 0) :
    z ≤ WithTop.map f (DInterval.mulBound a b : WithTop α) := by
  rcases a with _ | x <;> rcases b with _ | y
  · exact le_top
  · by_cases hy : y = 0
    · subst hy
      simp only [DInterval.mulBound, if_pos (rfl : (0:α) = 0)]
      exact WithTop.coe_le_coe.2 (hzero (Or.inl ⟨rfl, rfl⟩))
    · simp only [DInterval.mulBound, if_neg hy]
      exact le_top
  · by_cases hx : x = 0
    · subst hx
      simp only [DInterval.mulBound, if_pos (rfl : (0:α) = 0)]
      exact WithTop.coe_le_coe.2 (hzero (Or.inr ⟨rfl, rfl⟩))
    · simp only [DInterval.mulBound, if_neg hx]
      exact le_top
  · exact WithTop.coe_le_coe.2 (hmul x y rfl rfl)
def DInterval.mul [Mul α] [Zero α] [LinearOrder α] (I J : DInterval α) : DInterval α :=
  if 0 ≤ I.lb then
    if 0 ≤ J.lb then
      ⟨DInterval.mulBound I.lb J.lb, DInterval.mulBound I.ub J.ub⟩
    else if J.ub ≤ 0 then
      ⟨DInterval.mulBound I.ub J.lb, DInterval.mulBound I.lb J.ub⟩
    else
      ⟨DInterval.mulBound I.ub J.lb, DInterval.mulBound I.ub J.ub⟩
  else if I.ub ≤ 0 then
    if 0 ≤ J.lb then
      ⟨DInterval.mulBound I.lb J.ub, DInterval.mulBound I.ub J.lb⟩
    else if J.ub ≤ 0 then
      ⟨DInterval.mulBound I.ub J.ub, DInterval.mulBound I.lb J.lb⟩
    else
      ⟨DInterval.mulBound I.lb J.ub, DInterval.mulBound I.lb J.lb⟩
  else
    if 0 ≤ J.lb then
      ⟨DInterval.mulBound I.lb J.ub, DInterval.mulBound I.ub J.ub⟩
    else if J.ub ≤ 0 then
      ⟨DInterval.mulBound I.ub J.lb, DInterval.mulBound I.lb J.lb⟩
    else
      ⟨min (DInterval.mulBound I.lb J.ub) (DInterval.mulBound I.ub J.lb),
        max (DInterval.mulBound I.lb J.lb) (DInterval.mulBound I.ub J.ub)⟩
theorem DInterval.mul_mem [Mul α] [Zero α] [LinearOrder α] (f : α ↪o ℝ) (map_zero : f 0 = 0)
    (map_mul : ∀ a b, f (a * b) = f a * f b) {x y : ℝ} {I J : DInterval α}
    (hx : x ∈ I.map f) (hy : y ∈ J.map f) : x * y ∈ (I.mul J).map f := by
  have hz : ∀ e : α, (0 : α) ≤ e ↔ 0 ≤ f e := fun e => by rw [← map_zero, f.le_iff_le]
  have hz' : ∀ e : α, e ≤ (0 : α) ↔ f e ≤ 0 := fun e => by rw [← map_zero, f.le_iff_le]
  obtain ⟨hxl, hxu⟩ := (DInterval.mem_map_iff f).1 hx
  obtain ⟨hyl, hyu⟩ := (DInterval.mem_map_iff f).1 hy
  have hx0 : 0 ≤ I.lb → 0 ≤ x := fun h => by
    obtain ⟨l, hl, h0l⟩ := (WithBot.coe_le_iff (a := (0 : α))).1 h
    linarith [hxl l hl, (hz l).1 h0l]
  have hy0 : 0 ≤ J.lb → 0 ≤ y := fun h => by
    obtain ⟨l, hl, h0l⟩ := (WithBot.coe_le_iff (a := (0 : α))).1 h
    linarith [hyl l hl, (hz l).1 h0l]
  have hx0' : I.ub ≤ 0 → x ≤ 0 := fun h => by
    obtain ⟨l, hl, h0l⟩ := (WithTop.le_coe_iff (a := (0 : α))).1 h
    linarith [hxu l hl, (hz' l).1 h0l]
  have hy0' : J.ub ≤ 0 → y ≤ 0 := fun h => by
    obtain ⟨l, hl, h0l⟩ := (WithTop.le_coe_iff (a := (0 : α))).1 h
    linarith [hyu l hl, (hz' l).1 h0l]
  have sxl : ∀ a, I.lb = some a → (0 : WithBot α) ≤ I.lb → 0 ≤ f a := fun a ha h => by
    rw [ha] at h; exact (hz a).1 (WithBot.coe_le_coe.1 h)
  have syl : ∀ a, J.lb = some a → (0 : WithBot α) ≤ J.lb → 0 ≤ f a := fun a ha h => by
    rw [ha] at h; exact (hz a).1 (WithBot.coe_le_coe.1 h)
  have sxu : ∀ a, I.ub = some a → I.ub ≤ (0 : WithTop α) → f a ≤ 0 := fun a ha h => by
    rw [ha] at h; exact (hz' a).1 (WithTop.coe_le_coe.1 h)
  have syu : ∀ a, J.ub = some a → J.ub ≤ (0 : WithTop α) → f a ≤ 0 := fun a ha h => by
    rw [ha] at h; exact (hz' a).1 (WithTop.coe_le_coe.1 h)
  have nxl : ∀ a, I.lb = some a → ¬ (0 : WithBot α) ≤ I.lb → f a < 0 := fun a ha h => by
    rw [ha] at h; exact lt_of_not_ge fun h' => h (WithBot.coe_le_coe.2 ((hz a).2 h'))
  have nyl : ∀ a, J.lb = some a → ¬ (0 : WithBot α) ≤ J.lb → f a < 0 := fun a ha h => by
    rw [ha] at h; exact lt_of_not_ge fun h' => h (WithBot.coe_le_coe.2 ((hz a).2 h'))
  have nxu : ∀ a, I.ub = some a → ¬ I.ub ≤ (0 : WithTop α) → 0 < f a := fun a ha h => by
    rw [ha] at h; exact lt_of_not_ge fun h' => h (WithTop.coe_le_coe.2 ((hz' a).2 h'))
  have nyu : ∀ a, J.ub = some a → ¬ J.ub ≤ (0 : WithTop α) → 0 < f a := fun a ha h => by
    rw [ha] at h; exact lt_of_not_ge fun h' => h (WithTop.coe_le_coe.2 ((hz' a).2 h'))
  have hb1 : I.lb = none → ¬ (0 : WithBot α) ≤ I.lb := fun h h' => by
    rw [h] at h'; exact WithBot.not_coe_le_bot _ h'
  have hb2 : J.lb = none → ¬ (0 : WithBot α) ≤ J.lb := fun h h' => by
    rw [h] at h'; exact WithBot.not_coe_le_bot _ h'
  have ht1 : I.ub = none → ¬ I.ub ≤ (0 : WithTop α) := fun h h' => by
    rw [h] at h'; exact WithTop.not_top_le_coe _ h'
  have ht2 : J.ub = none → ¬ J.ub ≤ (0 : WithTop α) := fun h h' => by
    rw [h] at h'; exact WithTop.not_top_le_coe _ h'
  unfold DInterval.mul
  split_ifs with h1 h2 h3 h4 h5 h6 h7 h8 <;> first
    | refine ⟨DInterval.map_mulBound_le f _ _ ?_ ?_, DInterval.le_map_mulBound f _ _ ?_ ?_⟩
    | constructor
  all_goals try (first
    | (intro a b ha hb
       rw [map_mul]
       (try have := hxl a ha); (try have := hxu a ha); (try have := hyl b hb); (try have := hyu b hb); (try have := sxl a ha (by assumption)); (try have := sxu a ha (by assumption)); (try have := nxl a ha (by assumption)); (try have := nxu a ha (by assumption)); (try have := syl b hb (by assumption)); (try have := syu b hb (by assumption)); (try have := nyl b hb (by assumption)); (try have := nyu b hb (by assumption)); (try have := hx0 (by assumption)); (try have := hy0 (by assumption)); (try have := hx0' (by assumption)); (try have := hy0' (by assumption))
       nlinarith)
    | (rintro (⟨ha, hb⟩ | ⟨ha, hb⟩) <;>
       (first | exact absurd ‹(0 : WithBot α) ≤ I.lb› (hb1 ha) | exact absurd ‹I.ub ≤ (0 : WithTop α)› (ht1 ha) | exact absurd ‹(0 : WithBot α) ≤ J.lb› (hb2 hb) | exact absurd ‹J.ub ≤ (0 : WithTop α)› (ht2 hb) | ((try have := hxl 0 ha); (try have := hxu 0 ha); (try have := hyl 0 hb); (try have := hyu 0 hb); (try have := sxl 0 ha (by assumption)); (try have := sxu 0 ha (by assumption)); (try have := nxl 0 ha (by assumption)); (try have := nxu 0 ha (by assumption)); (try have := syl 0 hb (by assumption)); (try have := syu 0 hb (by assumption)); (try have := nyl 0 hb (by assumption)); (try have := nyu 0 hb (by assumption)); (try have := hx0 (by assumption)); (try have := hy0 (by assumption)); (try have := hx0' (by assumption)); (try have := hy0' (by assumption)); (try simp only [map_zero] at *); first | nlinarith | ((suffices hx00 : x = 0 by (subst hx00; simp)); linarith) | ((suffices hy00 : y = 0 by (subst hy00; simp)); linarith)))))
  · by_cases hy0 : 0 ≤ y
    · refine (f.monotone.withBot_map (min_le_left _ _)).trans ?_
      apply DInterval.map_mulBound_le <;> first
    | (intro a b ha hb
       rw [map_mul]
       (try have := hxl a ha); (try have := hxu a ha); (try have := hyl b hb); (try have := hyu b hb); (try have := sxl a ha (by assumption)); (try have := sxu a ha (by assumption)); (try have := nxl a ha (by assumption)); (try have := nxu a ha (by assumption)); (try have := syl b hb (by assumption)); (try have := syu b hb (by assumption)); (try have := nyl b hb (by assumption)); (try have := nyu b hb (by assumption)); (try have := hx0 (by assumption)); (try have := hy0 (by assumption)); (try have := hx0' (by assumption)); (try have := hy0' (by assumption))
       nlinarith)
    | (rintro (⟨ha, hb⟩ | ⟨ha, hb⟩) <;>
       (first | exact absurd ‹(0 : WithBot α) ≤ I.lb› (hb1 ha) | exact absurd ‹I.ub ≤ (0 : WithTop α)› (ht1 ha) | exact absurd ‹(0 : WithBot α) ≤ J.lb› (hb2 hb) | exact absurd ‹J.ub ≤ (0 : WithTop α)› (ht2 hb) | ((try have := hxl 0 ha); (try have := hxu 0 ha); (try have := hyl 0 hb); (try have := hyu 0 hb); (try have := sxl 0 ha (by assumption)); (try have := sxu 0 ha (by assumption)); (try have := nxl 0 ha (by assumption)); (try have := nxu 0 ha (by assumption)); (try have := syl 0 hb (by assumption)); (try have := syu 0 hb (by assumption)); (try have := nyl 0 hb (by assumption)); (try have := nyu 0 hb (by assumption)); (try have := hx0 (by assumption)); (try have := hy0 (by assumption)); (try have := hx0' (by assumption)); (try have := hy0' (by assumption)); (try simp only [map_zero] at *); first | nlinarith | ((suffices hx00 : x = 0 by (subst hx00; simp)); linarith) | ((suffices hy00 : y = 0 by (subst hy00; simp)); linarith))))
    · refine (f.monotone.withBot_map (min_le_right _ _)).trans ?_
      apply DInterval.map_mulBound_le <;> first
    | (intro a b ha hb
       rw [map_mul]
       (try have := hxl a ha); (try have := hxu a ha); (try have := hyl b hb); (try have := hyu b hb); (try have := sxl a ha (by assumption)); (try have := sxu a ha (by assumption)); (try have := nxl a ha (by assumption)); (try have := nxu a ha (by assumption)); (try have := syl b hb (by assumption)); (try have := syu b hb (by assumption)); (try have := nyl b hb (by assumption)); (try have := nyu b hb (by assumption)); (try have := hx0 (by assumption)); (try have := hy0 (by assumption)); (try have := hx0' (by assumption)); (try have := hy0' (by assumption))
       nlinarith)
    | (rintro (⟨ha, hb⟩ | ⟨ha, hb⟩) <;>
       (first | exact absurd ‹(0 : WithBot α) ≤ I.lb› (hb1 ha) | exact absurd ‹I.ub ≤ (0 : WithTop α)› (ht1 ha) | exact absurd ‹(0 : WithBot α) ≤ J.lb› (hb2 hb) | exact absurd ‹J.ub ≤ (0 : WithTop α)› (ht2 hb) | ((try have := hxl 0 ha); (try have := hxu 0 ha); (try have := hyl 0 hb); (try have := hyu 0 hb); (try have := sxl 0 ha (by assumption)); (try have := sxu 0 ha (by assumption)); (try have := nxl 0 ha (by assumption)); (try have := nxu 0 ha (by assumption)); (try have := syl 0 hb (by assumption)); (try have := syu 0 hb (by assumption)); (try have := nyl 0 hb (by assumption)); (try have := nyu 0 hb (by assumption)); (try have := hx0 (by assumption)); (try have := hy0 (by assumption)); (try have := hx0' (by assumption)); (try have := hy0' (by assumption)); (try simp only [map_zero] at *); first | nlinarith | ((suffices hx00 : x = 0 by (subst hx00; simp)); linarith) | ((suffices hy00 : y = 0 by (subst hy00; simp)); linarith))))
  · by_cases hy0 : 0 ≤ y
    · refine (f.monotone.withTop_map (le_max_right _ _)).trans' ?_
      apply DInterval.le_map_mulBound <;> first
    | (intro a b ha hb
       rw [map_mul]
       (try have := hxl a ha); (try have := hxu a ha); (try have := hyl b hb); (try have := hyu b hb); (try have := sxl a ha (by assumption)); (try have := sxu a ha (by assumption)); (try have := nxl a ha (by assumption)); (try have := nxu a ha (by assumption)); (try have := syl b hb (by assumption)); (try have := syu b hb (by assumption)); (try have := nyl b hb (by assumption)); (try have := nyu b hb (by assumption)); (try have := hx0 (by assumption)); (try have := hy0 (by assumption)); (try have := hx0' (by assumption)); (try have := hy0' (by assumption))
       nlinarith)
    | (rintro (⟨ha, hb⟩ | ⟨ha, hb⟩) <;>
       (first | exact absurd ‹(0 : WithBot α) ≤ I.lb› (hb1 ha) | exact absurd ‹I.ub ≤ (0 : WithTop α)› (ht1 ha) | exact absurd ‹(0 : WithBot α) ≤ J.lb› (hb2 hb) | exact absurd ‹J.ub ≤ (0 : WithTop α)› (ht2 hb) | ((try have := hxl 0 ha); (try have := hxu 0 ha); (try have := hyl 0 hb); (try have := hyu 0 hb); (try have := sxl 0 ha (by assumption)); (try have := sxu 0 ha (by assumption)); (try have := nxl 0 ha (by assumption)); (try have := nxu 0 ha (by assumption)); (try have := syl 0 hb (by assumption)); (try have := syu 0 hb (by assumption)); (try have := nyl 0 hb (by assumption)); (try have := nyu 0 hb (by assumption)); (try have := hx0 (by assumption)); (try have := hy0 (by assumption)); (try have := hx0' (by assumption)); (try have := hy0' (by assumption)); (try simp only [map_zero] at *); first | nlinarith | ((suffices hx00 : x = 0 by (subst hx00; simp)); linarith) | ((suffices hy00 : y = 0 by (subst hy00; simp)); linarith))))
    · refine (f.monotone.withTop_map (le_max_left _ _)).trans' ?_
      apply DInterval.le_map_mulBound <;> first
    | (intro a b ha hb
       rw [map_mul]
       (try have := hxl a ha); (try have := hxu a ha); (try have := hyl b hb); (try have := hyu b hb); (try have := sxl a ha (by assumption)); (try have := sxu a ha (by assumption)); (try have := nxl a ha (by assumption)); (try have := nxu a ha (by assumption)); (try have := syl b hb (by assumption)); (try have := syu b hb (by assumption)); (try have := nyl b hb (by assumption)); (try have := nyu b hb (by assumption)); (try have := hx0 (by assumption)); (try have := hy0 (by assumption)); (try have := hx0' (by assumption)); (try have := hy0' (by assumption))
       nlinarith)
    | (rintro (⟨ha, hb⟩ | ⟨ha, hb⟩) <;>
       (first | exact absurd ‹(0 : WithBot α) ≤ I.lb› (hb1 ha) | exact absurd ‹I.ub ≤ (0 : WithTop α)› (ht1 ha) | exact absurd ‹(0 : WithBot α) ≤ J.lb› (hb2 hb) | exact absurd ‹J.ub ≤ (0 : WithTop α)› (ht2 hb) | ((try have := hxl 0 ha); (try have := hxu 0 ha); (try have := hyl 0 hb); (try have := hyu 0 hb); (try have := sxl 0 ha (by assumption)); (try have := sxu 0 ha (by assumption)); (try have := nxl 0 ha (by assumption)); (try have := nxu 0 ha (by assumption)); (try have := syl 0 hb (by assumption)); (try have := syu 0 hb (by assumption)); (try have := nyl 0 hb (by assumption)); (try have := nyu 0 hb (by assumption)); (try have := hx0 (by assumption)); (try have := hy0 (by assumption)); (try have := hx0' (by assumption)); (try have := hy0' (by assumption)); (try simp only [map_zero] at *); first | nlinarith | ((suffices hx00 : x = 0 by (subst hx00; simp)); linarith) | ((suffices hy00 : y = 0 by (subst hy00; simp)); linarith))))
def DInterval.pow [Pow α ℕ] [Zero α] [One α] [Neg α] [LinearOrder α]
    (I : DInterval α) (n : ℕ) : DInterval α :=
  if n = 0 then
    DInterval.singleton 1
  else if n % 2 = 1 || 0 ≤ I.lb then
    I.map (· ^ n)
  else if I.ub ≤ 0 then
    let lb := match I.ub with | some ub => some (ub ^ n) | ⊤ => ⊥
    let ub := match I.lb with | some lb => some (lb ^ n) | ⊥ => ⊤
    ⟨lb, ub⟩
  else
    let ub := match I.lb, I.ub with
      | some lb, some ub => some (max (-lb) ub ^ n)
      | _, _ => ⊤
    ⟨0, ub⟩
theorem Even.pow_le_pow_of_nonpos {β : Type*} [Ring β] [LinearOrder β] [IsStrictOrderedRing β]
    {n : ℕ} (hn : Even n) {a b : β} (ha : a ≤ 0) (hab : b ≤ a) : a ^ n ≤ b ^ n := by
  rw [← hn.pow_abs a, ← hn.pow_abs b]
  refine pow_le_pow_left₀ (abs_nonneg a) ?_ n
  rw [abs_of_nonpos ha, abs_of_nonpos (hab.trans ha)]
  exact neg_le_neg hab
theorem DInterval.pow_mem [Pow α ℕ] [Zero α] [One α] [Neg α] [LinearOrder α]
    [Ring β] [LinearOrder β] [IsStrictOrderedRing β] (f : α ↪o β)
    (map_zero : f 0 = 0) (map_one : f 1 = 1) (map_neg : ∀ a, f (-a) = -f a)
    (map_pow : ∀ a n, f (a ^ n) = f a ^ n) (n : ℕ) {x : β} {I : DInterval α}
    (hx : x ∈ I.map f) : x ^ n ∈ (I.pow n).map f := by
  have ⟨hl, hu⟩ := (DInterval.mem_map_iff f).1 hx
  unfold DInterval.pow
  split_ifs with h0 hsign hneg
  · simp [h0, DInterval.singleton, DInterval.map, map_one]
  · simp only [DInterval.map_map, DInterval.mem_map_iff, comp_apply, map_pow]
    obtain hn | hpos : Odd n ∨ 0 ≤ I.lb := by simpa [Nat.odd_iff] using hsign
    · simpa [hn.pow_le_pow] using And.intro hl hu
    · have hx0 : 0 ≤ x := by simpa [map_zero] using (f.monotone.withBot_map hpos).trans hx.1
      constructor <;> intro a ha
      · apply pow_le_pow_left₀ _ (hl _ ha) n
        simpa [ha, map_zero] using f.monotone.withBot_map hpos
      · exact pow_le_pow_left₀ hx0 (hu _ ha) n
  all_goals obtain ⟨hn, _⟩ : Even n ∧ ¬0 ≤ I.lb := (by simp only [Bool.or_eq_true, decide_eq_true_eq, not_or] at hsign; exact ⟨Nat.even_iff.2 (by omega), hsign.2⟩)
  · obtain ⟨ub, hub, hub0⟩ := WithTop.le_coe_iff.1 hneg
    have hub0 : f ub ≤ 0 := by simpa [map_zero] using f.monotone hub0
    constructor
    · have H := Even.pow_le_pow_of_nonpos hn hub0 (hu _ hub)
      simp [hub, DInterval.map, WithBot.some_eq_coe, map_pow]
      exact_mod_cast H
    · cases h : I.lb with
      | bot => exact le_top
      | coe lb =>
        have H := Even.pow_le_pow_of_nonpos hn ((hu _ hub).trans hub0) (hl _ h)
        simp [DInterval.map, WithTop.some_eq_coe, map_pow]
        exact_mod_cast H
  · constructor
    · have h0x : (0 : β) ≤ x ^ n := hn.pow_nonneg x
      simp only [DInterval.map]
      rw [show (0 : WithBot α) = ((0 : α) : WithBot α) from rfl, WithBot.map_coe, map_zero]
      exact WithBot.coe_le_coe.2 h0x
    · rcases I with ⟨_ | lb, _ | ub⟩ <;> try exact le_top
      apply WithTop.coe_le_coe.2
      rw [map_pow, f.monotone.map_max, map_neg, ← hn.pow_abs x]
      apply pow_le_pow_left₀ (abs_nonneg x)
      rw [abs_le']
      simp [hl _ rfl, hu _ rfl]
def DInterval.orderRelFalse (r : α → α → Prop) [DecidableRel r]
    (I J : DInterval α) : IntervalBool :=
  match I.lb, J.ub with
  | some il, some ju => if r il ju then .undetermined else .false
  | _, _ => .undetermined
theorem DInterval.orderRelFalse_mem [Preorder β] {r : α → α → Prop} {s : β → β → Prop}
    [DecidableRel r] [Trans (· ≤ ·) s s] [Trans s (· ≤ ·) s] (f : r ↪r s)
    {x y : β} {I J : DInterval α} (hx : x ∈ I.map f) (hy : y ∈ J.map f) :
    s x y ∈ DInterval.orderRelFalse r I J := by
  rcases I with ⟨_ | il, iu⟩
  · simp [DInterval.orderRelFalse]
  rcases J with ⟨jl, _ | ju⟩
  · simp [DInterval.orderRelFalse]
  dsimp [DInterval.orderRelFalse]
  split_ifs with h
  · simp
  · exact IntervalBool.mem_false fun hxy ↦ h <| f.map_rel_iff.1 <|
      trans (DInterval.map_lb_le f hx) (trans hxy (DInterval.le_map_ub f hy))
def DInterval.orderRel (r : α → α → Prop) [DecidableRel r]
    (I J : DInterval α) : IntervalBool :=
  match I.ub, J.lb with
  | some iu, some jl =>
      if r iu jl then
        .true
      else
        DInterval.orderRelFalse r I J
  | _, _ => DInterval.orderRelFalse r I J
theorem DInterval.orderRel_mem [Preorder β] {r : α → α → Prop} {s : β → β → Prop}
    [DecidableRel r] [Trans (· ≤ ·) s s] [Trans s (· ≤ ·) s] (f : r ↪r s)
    {x y : β} {I J : DInterval α} (hx : x ∈ I.map f) (hy : y ∈ J.map f) :
    s x y ∈ DInterval.orderRel r I J := by
  have hFalse := DInterval.orderRelFalse_mem f hx hy
  rcases I with ⟨il, _ | iu⟩
  · exact hFalse
  rcases J with ⟨_ | jl, ju⟩
  · exact hFalse
  dsimp [DInterval.orderRel]
  split_ifs with h
  · apply IntervalBool.mem_true
    exact trans (DInterval.le_map_ub f hx) <| trans (f.map_rel_iff.2 h) (DInterval.map_lb_le f hy)
  · exact hFalse
def DInterval.le [LE α] [DecidableLE α] (I J : DInterval α) : IntervalBool :=
  match I.ub, J.lb with
  | some iu, some jl =>
      if iu ≤ jl then .true
      else
        match I.lb, J.ub with
        | some il, some ju => if il ≤ ju then .undetermined else .false
        | _, _ => .undetermined
  | _, _ =>
      match I.lb, J.ub with
      | some il, some ju => if il ≤ ju then .undetermined else .false
      | _, _ => .undetermined
theorem DInterval.le_mem [Preorder α] [Preorder β] [DecidableLE α] (f : α ↪o β)
    {x y : β} {I J : DInterval α} (hx : x ∈ I.map f) (hy : y ∈ J.map f) :
    (x ≤ y) ∈ I.le J :=
  DInterval.orderRel_mem f hx hy
def DInterval.lt [LT α] [DecidableLT α] (I J : DInterval α) : IntervalBool :=
  match I.ub, J.lb with
  | some iu, some jl =>
      if iu < jl then .true
      else
        match I.lb, J.ub with
        | some il, some ju => if il < ju then .undetermined else .false
        | _, _ => .undetermined
  | _, _ =>
      match I.lb, J.ub with
      | some il, some ju => if il < ju then .undetermined else .false
      | _, _ => .undetermined
theorem DInterval.lt_mem [Preorder α] [Preorder β] [DecidableLT α] (f : α ↪o β)
    {x y : β} {I J : DInterval α} (hx : x ∈ I.map f) (hy : y ∈ J.map f) :
    (x < y) ∈ I.lt J :=
  DInterval.orderRel_mem f.ltEmbedding hx hy
def DInterval.eq [LE α] [DecidableLE α] (I J : DInterval α) : IntervalBool :=
  (I.le J).and (J.le I)
theorem DInterval.eq_mem [Preorder α] [PartialOrder β] [DecidableLE α] (f : α ↪o β)
    {x y : β} {I J : DInterval α} (hx : x ∈ I.map f) (hy : y ∈ J.map f) :
    (x = y) ∈ I.eq J := by
  apply ToSet.mem_of_eq_of_mem (propext le_antisymm_iff)
  exact IntervalBool.and_mem (DInterval.le_mem f hx hy) (DInterval.le_mem f hy hx)
theorem DInterval.mem_Ici [Preorder α] [Preorder β] [DecidableLE α] (f : α ↪o β)
    {a x : β} {I J : DInterval α} (ha : a ∈ I.map f) (hx : x ∈ J.map f) :
    (x ∈ Set.Ici a) ∈ I.le J := DInterval.le_mem f ha hx
theorem DInterval.mem_Ioi [Preorder α] [Preorder β] [DecidableLT α] (f : α ↪o β)
    {a x : β} {I J : DInterval α} (ha : a ∈ I.map f) (hx : x ∈ J.map f) :
    (x ∈ Set.Ioi a) ∈ I.lt J := DInterval.lt_mem f ha hx
theorem DInterval.mem_Iic [Preorder α] [Preorder β] [DecidableLE α] (f : α ↪o β)
    {b x : β} {I J : DInterval α} (hx : x ∈ I.map f) (hb : b ∈ J.map f) :
    (x ∈ Set.Iic b) ∈ I.le J := DInterval.le_mem f hx hb
theorem DInterval.mem_Iio [Preorder α] [Preorder β] [DecidableLT α] (f : α ↪o β)
    {b x : β} {I J : DInterval α} (hx : x ∈ I.map f) (hb : b ∈ J.map f) :
    (x ∈ Set.Iio b) ∈ I.lt J := DInterval.lt_mem f hx hb
theorem DInterval.mem_Icc [Preorder α] [Preorder β] [DecidableLE α] (f : α ↪o β)
    {a b x : β} {I J K : DInterval α}
    (ha : a ∈ I.map f) (hx : x ∈ J.map f) (hb : b ∈ K.map f) :
    (x ∈ Set.Icc a b) ∈ (I.le J).and (J.le K) :=
  IntervalBool.and_mem (DInterval.le_mem f ha hx) (DInterval.le_mem f hx hb)
theorem DInterval.mem_Ico [Preorder α] [Preorder β] [DecidableLE α] [DecidableLT α]
    (f : α ↪o β) {a b x : β} {I J K : DInterval α}
    (ha : a ∈ I.map f) (hx : x ∈ J.map f) (hb : b ∈ K.map f) :
    (x ∈ Set.Ico a b) ∈ (I.le J).and (J.lt K) :=
  IntervalBool.and_mem (DInterval.le_mem f ha hx) (DInterval.lt_mem f hx hb)
theorem DInterval.mem_Ioc [Preorder α] [Preorder β] [DecidableLE α] [DecidableLT α]
    (f : α ↪o β) {a b x : β} {I J K : DInterval α}
    (ha : a ∈ I.map f) (hx : x ∈ J.map f) (hb : b ∈ K.map f) :
    (x ∈ Set.Ioc a b) ∈ (I.lt J).and (J.le K) :=
  IntervalBool.and_mem (DInterval.lt_mem f ha hx) (DInterval.le_mem f hx hb)
theorem DInterval.mem_Ioo [Preorder α] [Preorder β] [DecidableLT α] (f : α ↪o β)
    {a b x : β} {I J K : DInterval α} (ha : a ∈ I.map f) (hx : x ∈ J.map f)
    (hb : b ∈ K.map f) : (x ∈ Set.Ioo a b) ∈ (I.lt J).and (J.lt K) :=
  IntervalBool.and_mem (DInterval.lt_mem f ha hx) (DInterval.lt_mem f hx hb)
end Inclusion
namespace Inclusion
namespace IntervalDyadicReal
instance instToSetIntervalDyadicReal : ToSet (DInterval Dyadic) ℝ where
  toSet I := (I.map Dyadic.toReal).toSet
instance : Univ (DInterval Dyadic) ℝ where
  univ := DInterval.univ Dyadic
  mem_univ := DInterval.mem_map_univ Dyadic.toReal
instance : Refine (DInterval Dyadic) ℝ where
  refine := DInterval.inter
  mem_refine := DInterval.inter_mem Dyadic.toRealOrderEmbedding
instance : Coarsen (DInterval Dyadic) ℝ where
  coarsen := DInterval.hull
  mem_coarsen_left := DInterval.hull_mem_left Dyadic.toRealOrderEmbedding
  mem_coarsen_right := DInterval.hull_mem_right Dyadic.toRealOrderEmbedding
end IntervalDyadicReal
end Inclusion
namespace Inclusion
namespace IntervalDyadicReal
def midpoint (a b : Dyadic) : Dyadic :=
  match a + b with
  | .zero => .zero
  | .ofOdd n k hn => .ofOdd n (k + 1) hn
def binarySplitMap {Iβ β : Type*} [ToSet Iβ β] [Coarsen Iβ β] :
    ℕ → DInterval Dyadic → (DInterval Dyadic → Iβ) → Iβ
  | 0, I, F => F I
  | n + 1, I, F =>
      match I with
      | ⟨some l, some u⟩ =>
          let m := midpoint l u
          Coarsen.coarsen β (binarySplitMap n ⟨l, m⟩ F) (binarySplitMap n ⟨m, u⟩ F)
      | _ => F I
theorem mem_binarySplitMap {Iβ β : Type*} [ToSet Iβ β] [Coarsen Iβ β]
    (n : ℕ) {I : DInterval Dyadic} {F : DInterval Dyadic → Iβ} {y : β} {r : ℝ}
    (hr : r ∈ I) (hy : ∀ J, r ∈ J → y ∈ F J) : y ∈ binarySplitMap n I F := by
  induction n generalizing I with
  | zero => exact hy I hr
  | succ n ih => match I with
    | ⟨some l, some u⟩ =>
      let m := midpoint l u
      by_cases hl : r ≤ Dyadic.toReal m
      · exact Coarsen.mem_coarsen_left (ih ⟨hr.1, WithTop.coe_le_coe.2 hl⟩)
      · exact Coarsen.mem_coarsen_right (ih ⟨WithBot.coe_le_coe.2 (le_of_not_ge hl), hr.2⟩)
    | ⟨⊥, ⊤⟩ | ⟨⊥, some u⟩ | ⟨some l, ⊤⟩ => exact hy _ hr
def binarySplit (n : ℕ) : Cover (DInterval Dyadic) ℝ where
  coverMap := binarySplitMap n
  mem_coverMap := mem_binarySplitMap n
end IntervalDyadicReal
end Inclusion
namespace Inclusion
namespace IntervalDyadicReal
theorem mem_iff_mem_map {x : ℝ} {I : DInterval Dyadic} : x ∈ I ↔ x ∈ I.map Dyadic.toReal :=
  Iff.rfl
section Constants
theorem natCast_mem (n : ℕ) : (n : ℝ) ∈ DInterval.singleton (n : Dyadic) := by
  simpa [mem_iff_mem_map] using DInterval.mem_map_singleton (n : Dyadic) Dyadic.toReal
theorem ofNat_mem (n : ℕ) : (OfNat.ofNat n : ℝ) ∈ DInterval.singleton (n : Dyadic) := by
  rw [Semiring.toGrindSemiring_ofNat]
  exact natCast_mem n
theorem intCast_mem (z : ℤ) : (z : ℝ) ∈ DInterval.singleton (z : Dyadic) := by
  simpa [mem_iff_mem_map] using DInterval.mem_map_singleton (z : Dyadic) Dyadic.toReal
end Constants
section Arithmetic
theorem add_mem {x y : ℝ} {I J : DInterval Dyadic} (hx : x ∈ I) (hy : y ∈ J) : x + y ∈ I.add J :=
  DInterval.add_mem Dyadic.toRealAddMonoidHom hx hy
theorem neg_mem {x : ℝ} {I : DInterval Dyadic} (hx : x ∈ I) : -x ∈ I.neg :=
  DInterval.neg_mem Dyadic.toRealAddMonoidHom hx
theorem sub_mem {x y : ℝ} {I J : DInterval Dyadic} (hx : x ∈ I) (hy : y ∈ J) : x - y ∈ I.sub J :=
  DInterval.sub_mem Dyadic.toRealAddMonoidHom hx hy
theorem mul_mem {x y : ℝ} {I J : DInterval Dyadic} (hx : x ∈ I) (hy : y ∈ J) : x * y ∈ I.mul J :=
  DInterval.mul_mem Dyadic.toRealOrderEmbedding (map_zero Dyadic.toRealAddMonoidHom)
    Dyadic.toReal_mul hx hy
theorem pow_mem (n : ℕ) {x : ℝ} {I : DInterval Dyadic} (hx : x ∈ I) : x ^ n ∈ I.pow n :=
  DInterval.pow_mem Dyadic.toRealOrderEmbedding (map_zero Dyadic.toRealAddMonoidHom)
    (by exact map_one (Rat.castHom ℝ)) (map_neg Dyadic.toRealAddMonoidHom) Dyadic.toReal_pow n hx
end Arithmetic
section Props
theorem le_mem {x y : ℝ} {I J : DInterval Dyadic} (hx : x ∈ I) (hy : y ∈ J) :
    (x ≤ y) ∈ I.le J :=
  DInterval.le_mem Dyadic.toRealOrderEmbedding hx hy
theorem lt_mem {x y : ℝ} {I J : DInterval Dyadic} (hx : x ∈ I) (hy : y ∈ J) :
    (x < y) ∈ I.lt J :=
  DInterval.lt_mem Dyadic.toRealOrderEmbedding hx hy
theorem eq_mem {x y : ℝ} {I J : DInterval Dyadic} (hx : x ∈ I) (hy : y ∈ J) :
    (x = y) ∈ I.eq J :=
  DInterval.eq_mem Dyadic.toRealOrderEmbedding hx hy
theorem mem_Ici {a x : ℝ} {I J : DInterval Dyadic} (ha : a ∈ I) (hx : x ∈ J) :
    (x ∈ Set.Ici a) ∈ I.le J :=
  DInterval.mem_Ici Dyadic.toRealOrderEmbedding ha hx
theorem mem_Ioi {a x : ℝ} {I J : DInterval Dyadic} (ha : a ∈ I) (hx : x ∈ J) :
    (x ∈ Set.Ioi a) ∈ I.lt J :=
  DInterval.mem_Ioi Dyadic.toRealOrderEmbedding ha hx
theorem mem_Iic {b x : ℝ} {I J : DInterval Dyadic} (hx : x ∈ I) (hb : b ∈ J) :
    (x ∈ Set.Iic b) ∈ I.le J :=
  DInterval.mem_Iic Dyadic.toRealOrderEmbedding hx hb
theorem mem_Iio {b x : ℝ} {I J : DInterval Dyadic} (hx : x ∈ I) (hb : b ∈ J) :
    (x ∈ Set.Iio b) ∈ I.lt J :=
  DInterval.mem_Iio Dyadic.toRealOrderEmbedding hx hb
theorem mem_Icc {a b x : ℝ} {I J K : DInterval Dyadic} (ha : a ∈ I) (hx : x ∈ J) (hb : b ∈ K) :
    (x ∈ Set.Icc a b) ∈ (I.le J).and (J.le K) :=
  DInterval.mem_Icc Dyadic.toRealOrderEmbedding ha hx hb
theorem mem_Ico {a b x : ℝ} {I J K : DInterval Dyadic} (ha : a ∈ I) (hx : x ∈ J) (hb : b ∈ K) :
    (x ∈ Set.Ico a b) ∈ (I.le J).and (J.lt K) :=
  DInterval.mem_Ico Dyadic.toRealOrderEmbedding ha hx hb
theorem mem_Ioc {a b x : ℝ} {I J K : DInterval Dyadic} (ha : a ∈ I) (hx : x ∈ J) (hb : b ∈ K) :
    (x ∈ Set.Ioc a b) ∈ (I.lt J).and (J.le K) :=
  DInterval.mem_Ioc Dyadic.toRealOrderEmbedding ha hx hb
theorem mem_Ioo {a b x : ℝ} {I J K : DInterval Dyadic} (ha : a ∈ I) (hx : x ∈ J) (hb : b ∈ K) :
    (x ∈ Set.Ioo a b) ∈ (I.lt J).and (J.lt K) :=
  DInterval.mem_Ioo Dyadic.toRealOrderEmbedding ha hx hb
end Props
end IntervalDyadicReal
end Inclusion
namespace Inclusion
namespace IntervalDyadicReal
def rat (x : ℚ) (prec : ℕ) : DInterval Dyadic :=
  let lower := x.toDyadic prec
  let upper := if lower.toRat = x then lower else lower + Dyadic.step prec
  DInterval.Icc lower upper
theorem ratCast_mem (q : ℚ) (prec : ℕ) : (q : ℝ) ∈ rat q prec := by
  apply DInterval.mem_map_Icc Dyadic.toReal
  · exact Rat.cast_le.2 Rat.toRat_toDyadic_le
  · split_ifs with h
    · rw [Dyadic.toReal, h]
    · rw [← Dyadic.ofIntWithPrec_one]
      exact Rat.cast_lt.2 Rat.lt_toRat_toDyadic_add |>.le
def natDiv (m d prec : ℕ) : DInterval Dyadic :=
  let scaled := m <<< prec
  let quotient := scaled / d
  let lower := Dyadic.ofIntWithPrec quotient prec
  let upper := if quotient * d = scaled then lower else lower + Dyadic.step prec
  DInterval.Icc lower upper
theorem natDiv_eq_rat (m : ℕ) {d : ℕ} (prec : ℕ) (hd : 0 < d) :
    natDiv m d prec = rat (mkRat m d) prec := by
  rw [natDiv, rat]
  congr 2 <;>
    simp [Rat.toDyadic_mkRat, Dyadic.toRat_ofIntWithPrec_eq_mkRat, Rat.mkRat_eq_iff,
      Int.shiftLeft_eq, Nat.shiftLeft_eq, hd.ne']
  norm_cast
theorem natDiv_mem (m : ℕ) {d : ℕ} (prec : ℕ) (hd : 0 < d) :
    (m : ℝ) / d ∈ natDiv m d prec := by
  rw [natDiv_eq_rat m prec hd]
  simpa [Rat.cast_mkRat_of_ne_zero, hd.ne'] using ratCast_mem (mkRat m d) prec
def scientific (m : ℕ) (s : Bool) (e prec : ℕ) : DInterval Dyadic :=
  if s then
    natDiv m (10 ^ e) prec
  else
    DInterval.singleton (m * (10 : Dyadic) ^ e)
theorem scientific_mem (m : ℕ) (s : Bool) (e prec : ℕ) :
    (OfScientific.ofScientific (α := ℝ) m s e) ∈ scientific m s e prec := by
  cases s
  · simpa [scientific, NNRatCast.ofScientific_eq_ite, mem_iff_mem_map] using
      DInterval.mem_map_singleton (m * (10 : Dyadic) ^ e) Dyadic.toReal
  · simpa [scientific, NNRatCast.ofScientific_eq_ite] using
      natDiv_mem m prec (Nat.pow_pos (by decide : 0 < 10))
end IntervalDyadicReal
end Inclusion
section
open Polynomial
namespace EHP
def IsCentered (p : ℂ[X]) : Prop := p.coeff (p.natDegree - 1) = 0
end EHP
end
section
open Polynomial MeasureTheory Filter Metric
open scoped Topology ENNReal NNReal
namespace EHP
def affineLineTruncation (p : ℂ[X]) (w₀ u : ℂ) (R : ℝ) : Set ℂ :=
  p.eval ⁻¹' ((fun t : ℝ => w₀ + u * (t : ℂ)) ''
    Set.Icc (-(R ^ p.natDegree)) (R ^ p.natDegree))
end EHP
end
section
open Polynomial MeasureTheory Filter
open scoped Topology ENNReal NNReal
namespace EHP
def cubicSliceTest (E J : ℂ) (c h : ℝ) : ℝ :=
  (h * (E * star J).im + E.im * c) ^ 2 + (4 / 27 : ℝ) * E.im * J.im ^ 3 +
    h ^ 2 * (4 * h * E.re * c - (4 / 3 : ℝ) * J.im ^ 2 +
      4 * h ^ 2 * ((E * star J).re - h ^ 2))
end EHP
end
section
namespace EHP
theorem interpolation_lower_bound (f f₁ f₂ : ℝ → ℝ) (a b M t : ℝ)
    (hab : a ≤ b) (hM : 0 ≤ M) (ht : t ∈ Set.Icc (0 : ℝ) 1)
    (hc : ContinuousOn f (Set.Icc a b))
    (h₁ : ∀ x ∈ Set.Ioo a b, HasDerivAt f (f₁ x) x)
    (h₂ : ∀ x ∈ Set.Ioo a b, HasDerivAt f₁ (f₂ x) x)
    (hbound : ∀ x ∈ Set.Ioo a b, f₂ x ≤ M) :
    (1 - t) * f a + t * f b - M * (b - a) ^ 2 / 8 ≤
      f ((1 - t) * a + t * b) := by
  let g : ℝ → ℝ := fun x => M / 2 * x ^ 2 - f x
  have hgcont : ContinuousOn g (Set.Icc a b) :=
    ((continuous_const.mul (continuous_id.pow 2)).continuousOn).sub hc
  have hg : ConvexOn ℝ (Set.Icc a b) g := by
    apply convexOn_of_hasDerivWithinAt2_nonneg (convex_Icc a b) hgcont
      (f' := fun x => M * x - f₁ x) (f'' := fun x => M - f₂ x)
    · intro x hx
      have hx' : x ∈ Set.Ioo a b := by simpa only [interior_Icc] using hx
      have hd := (((hasDerivAt_id x).fun_pow 2).const_mul (M / 2)).fun_sub (h₁ x hx')
      have hd' : HasDerivAt g (M * x - f₁ x) x := by
        exact hd.congr_deriv (by simp only [id_eq]; push_cast; ring)
      exact hd'.hasDerivWithinAt
    · intro x hx
      have hx' : x ∈ Set.Ioo a b := by simpa only [interior_Icc] using hx
      simpa only [mul_one, id_eq] using
        (((hasDerivAt_id x).const_mul M).fun_sub (h₂ x hx')).hasDerivWithinAt
    · intro x hx
      have hx' : x ∈ Set.Ioo a b := by simpa only [interior_Icc] using hx
      exact sub_nonneg.2 (hbound x hx')
  have hchord := hg.2 (show a ∈ Set.Icc a b from ⟨le_rfl, hab⟩)
    (show b ∈ Set.Icc a b from ⟨hab, le_rfl⟩)
    (sub_nonneg.2 ht.2) ht.1 (by ring : 1 - t + t = (1 : ℝ))
  simp only [smul_eq_mul, g] at hchord
  have herr : 0 ≤ M * (b - a) ^ 2 * (2 * t - 1) ^ 2 :=
    mul_nonneg (mul_nonneg hM (sq_nonneg _)) (sq_nonneg _)
  nlinarith [hchord, herr]
end EHP
end
section
open Polynomial
namespace EHP
def sexticDeficit (a₀ a₁ a₂ a₃ a₄ h : ℝ) : ℝ :=
  a₀ + a₁ * h + a₂ * h ^ 2 + a₃ * h ^ 3 + a₄ * h ^ 4 - 4 * h ^ 6
def sexticDeficitFirst (a₁ a₂ a₃ a₄ h : ℝ) : ℝ :=
  a₁ + 2 * a₂ * h + 3 * a₃ * h ^ 2 + 4 * a₄ * h ^ 3 - 24 * h ^ 5
def sexticDeficitSecond (a₂ a₃ a₄ h : ℝ) : ℝ :=
  2 * a₂ + 6 * a₃ * h + 12 * a₄ * h ^ 2 - 120 * h ^ 4
theorem sexticDeficit_hasDerivAt (a₀ a₁ a₂ a₃ a₄ h : ℝ) :
    HasDerivAt (sexticDeficit a₀ a₁ a₂ a₃ a₄) (sexticDeficitFirst a₁ a₂ a₃ a₄ h) h := by
  let P : ℝ[X] := C a₀ + C a₁ * X + C a₂ * X ^ 2 + C a₃ * X ^ 3 + C a₄ * X ^ 4 - C 4 * X ^ 6
  have H := P.hasDerivAt h
  have he : (fun x : ℝ => P.eval x) = sexticDeficit a₀ a₁ a₂ a₃ a₄ := by
    funext x
    simp [P, sexticDeficit]
  rw [he] at H
  have hv : P.derivative.eval h = sexticDeficitFirst a₁ a₂ a₃ a₄ h := by
    simp [P, sexticDeficitFirst, derivative_add, derivative_sub, derivative_mul, derivative_pow]
    ring
  rwa [hv] at H
theorem sexticDeficitFirst_hasDerivAt (a₁ a₂ a₃ a₄ h : ℝ) :
    HasDerivAt (sexticDeficitFirst a₁ a₂ a₃ a₄) (sexticDeficitSecond a₂ a₃ a₄ h) h := by
  let P : ℝ[X] := C a₁ + C (2 * a₂) * X + C (3 * a₃) * X ^ 2 + C (4 * a₄) * X ^ 3 - C 24 * X ^ 5
  have H := P.hasDerivAt h
  have he : (fun x : ℝ => P.eval x) = sexticDeficitFirst a₁ a₂ a₃ a₄ := by
    funext x
    simp [P, sexticDeficitFirst]
  rw [he] at H
  have hv : P.derivative.eval h = sexticDeficitSecond a₂ a₃ a₄ h := by
    simp [P, sexticDeficitSecond, derivative_add, derivative_sub, derivative_mul, derivative_pow]
    ring
  rwa [hv] at H
theorem sexticDeficitSecond_upper_bound (a₂ a₃ a₄ f g r v h : ℝ)
    (hf : 0 ≤ f) (hg : 0 ≤ g) (hv : 0 ≤ v)
    (h₂ : a₂ ≤ f ^ 2) (h₃ : |a₃| ≤ 4 * g) (h₄ : a₄ ≤ 4 * f)
    (hlo : v ≤ |h|) (hhi : |h| ≤ r) :
    sexticDeficitSecond a₂ a₃ a₄ h ≤
      max 0 (48 * f * r ^ 2 + 24 * g * r + 2 * f ^ 2 - 120 * v ^ 4) := by
  have hr : 0 ≤ r := (abs_nonneg h).trans hhi
  have hs : h ^ 2 ≤ r ^ 2 := by nlinarith [abs_le.1 hhi]
  have hvs : v ^ 2 ≤ h ^ 2 := by
    have H := mul_self_le_mul_self hv hlo
    simpa only [← sq, sq_abs] using H
  have hv4 : v ^ 4 ≤ h ^ 4 := by nlinarith [sq_nonneg (h ^ 2 - v ^ 2)]
  have h3h : a₃ * h ≤ 4 * g * r := by
    calc
      a₃ * h ≤ |a₃ * h| := le_abs_self _
      _ = |a₃| * |h| := abs_mul _ _
      _ ≤ (4 * g) * r := mul_le_mul h₃ hhi (abs_nonneg _) (by positivity)
  have h4h : a₄ * h ^ 2 ≤ 4 * f * r ^ 2 := by
    calc
      a₄ * h ^ 2 ≤ (4 * f) * h ^ 2 := mul_le_mul_of_nonneg_right h₄ (sq_nonneg _)
      _ ≤ (4 * f) * r ^ 2 := mul_le_mul_of_nonneg_left hs (by positivity)
  apply le_trans _ (le_max_right _ _)
  dsimp [sexticDeficitSecond]
  nlinarith [h₂, h3h, h4h, hv4]
end EHP
end
section
open Polynomial
namespace EHP
def cubicPhaseTest (n α β f g θ h : ℝ) : ℝ :=
  g ^ 2 * sin (n * θ + α) ^ 2 * sin ((n - 3) * θ + α + β) ^ 2 +
  4 / 27 * f ^ 3 * sin (n * θ + α) * sin ((n - 2) * θ + α) ^ 3 +
  2 * h * f * g * sin (2 * θ) * sin (n * θ + α) * sin ((n - 3) * θ + α + β) +
  h ^ 2 * f ^ 2 * (sin (2 * θ) ^ 2 - 4 / 3 * sin ((n - 2) * θ + α) ^ 2) +
  4 * h ^ 3 * g * cos (n * θ + α) * sin ((n - 3) * θ + α + β) +
  4 * h ^ 4 * f * cos (2 * θ) - 4 * h ^ 6
theorem cubicSliceTest_phase_expansion (n α β f g θ h : ℝ) :
    cubicSliceTest
      (Complex.exp (((n * θ + α : ℝ) : ℂ) * Complex.I))
      ((f : ℂ) * Complex.exp ((((n - 2) * θ + α : ℝ) : ℂ) * Complex.I))
      (g * sin ((n - 3) * θ + α + β)) h = cubicPhaseTest n α β f g θ h := by
  let φ₀ := n * θ + α
  let φ₁ := (n - 2) * θ + α
  let E := Complex.exp ((φ₀ : ℂ) * Complex.I)
  let J := (f : ℂ) * Complex.exp ((φ₁ : ℂ) * Complex.I)
  have he : E.re = cos φ₀ := exp_ofReal_mul_I_re φ₀
  have hi : E.im = sin φ₀ := exp_ofReal_mul_I_im φ₀
  have hjr : J.re = f * cos φ₁ := by
    simp only [J, mul_re, ofReal_re, ofReal_im, zero_mul,
      sub_zero, exp_ofReal_mul_I_re]
  have hji : J.im = f * sin φ₁ := by
    simp only [J, mul_im, ofReal_re, ofReal_im, zero_mul,
      add_zero, exp_ofReal_mul_I_im]
  have hphase : φ₀ - φ₁ = 2 * θ := by dsimp [φ₀, φ₁]; ring
  have hzre : (E * star J).re = f * cos (2 * θ) := by
    rw [← hphase, Real.cos_sub]
    simp only [star_def, mul_re, conj_re, conj_im,
      he, hi, hjr, hji]
    ring
  have hzim : (E * star J).im = f * sin (2 * θ) := by
    rw [← hphase, Real.sin_sub]
    simp only [star_def, mul_im, conj_re, conj_im,
      he, hi, hjr, hji]
    ring
  change cubicSliceTest E J (g * sin ((n - 3) * θ + α + β)) h = _
  simp only [cubicSliceTest, he, hi, hji, hzre, hzim, cubicPhaseTest, φ₀, φ₁]
  ring
theorem cubicPhaseTest_as_sextic (n α β f g θ : ℝ) :
    cubicPhaseTest n α β f g θ =
      sexticDeficit
        (g ^ 2 * sin (n * θ + α) ^ 2 * sin ((n - 3) * θ + α + β) ^ 2 +
          4 / 27 * f ^ 3 * sin (n * θ + α) * sin ((n - 2) * θ + α) ^ 3)
        (2 * f * g * sin (2 * θ) * sin (n * θ + α) * sin ((n - 3) * θ + α + β))
        (f ^ 2 * (sin (2 * θ) ^ 2 - 4 / 3 * sin ((n - 2) * θ + α) ^ 2))
        (4 * g * cos (n * θ + α) * sin ((n - 3) * θ + α + β))
        (4 * f * cos (2 * θ)) := by
  funext h
  dsimp [cubicPhaseTest, sexticDeficit]
  ring
theorem cubicPhase_height_coeff_bounds (n α β f g θ : ℝ) (hf : 0 ≤ f) (hg : 0 ≤ g) :
    f ^ 2 * (sin (2 * θ) ^ 2 - 4 / 3 * sin ((n - 2) * θ + α) ^ 2) ≤ f ^ 2 ∧
    |4 * g * cos (n * θ + α) * sin ((n - 3) * θ + α + β)| ≤ 4 * g ∧
    4 * f * cos (2 * θ) ≤ 4 * f := by
  constructor
  · have hs : sin (2 * θ) ^ 2 ≤ 1 := by
      nlinarith [Real.sin_sq_add_cos_sq (2 * θ), sq_nonneg (cos (2 * θ))]
    calc
      _ ≤ f ^ 2 * 1 := mul_le_mul_of_nonneg_left
        (by nlinarith [sq_nonneg (sin ((n - 2) * θ + α))]) (sq_nonneg f)
      _ = _ := mul_one _
  constructor
  · rw [abs_mul, abs_mul, abs_of_nonneg (by positivity : 0 ≤ 4 * g)]
    calc
      4 * g * |cos (n * θ + α)| * |sin ((n - 3) * θ + α + β)| ≤
          (4 * g * 1) * 1 := mul_le_mul
            (mul_le_mul_of_nonneg_left (abs_cos_le_one _) (by positivity))
            (abs_sin_le_one _) (abs_nonneg _) (by positivity)
      _ = 4 * g := by ring
  · simpa using mul_le_mul_of_nonneg_left (Real.cos_le_one (2 * θ))
      (show 0 ≤ 4 * f by positivity)
end EHP
end
section
open scoped BigOperators
namespace EHP
def trigZeroCoeff : ℕ → ℤ × ℤ
  | 0 => (0, 1)
  | n + 1 => ((trigZeroCoeff n).2, -(trigZeroCoeff n).1)
theorem trigZeroCoeff_spec (n : ℕ) :
    iteratedDeriv n sin 0 = ((trigZeroCoeff n).1 : ℝ) ∧
    iteratedDeriv n cos 0 = ((trigZeroCoeff n).2 : ℝ) := by
  induction n with
  | zero => simp [trigZeroCoeff]
  | succ n ih =>
    simp only [Real.iteratedDeriv_add_one_sin, Real.iteratedDeriv_add_one_cos,
      Pi.neg_apply, trigZeroCoeff, Int.cast_neg]
    exact ⟨ih.2, congrArg Neg.neg ih.1⟩
def sinTaylor (n : ℕ) (x : ℝ) : ℝ :=
  ∑ k ∈ range (n + 1), ((trigZeroCoeff k).1 : ℝ) * x ^ k / (k.factorial : ℝ)
def cosTaylor (n : ℕ) (x : ℝ) : ℝ :=
  ∑ k ∈ range (n + 1), ((trigZeroCoeff k).2 : ℝ) * x ^ k / (k.factorial : ℝ)
theorem taylor_at_zero_bound (f : ℝ → ℝ) (n : ℕ) (x : ℝ)
    (hf : ContDiff ℝ ⊤ f) (hb : ∀ y, |iteratedDeriv (n + 1) f y| ≤ 1) :
    |f x - ∑ k ∈ range (n + 1),
      iteratedDeriv k f 0 * x ^ k / (k.factorial : ℝ)| ≤
        |x| ^ (n + 1) / ((n + 1).factorial : ℝ) := by
  by_cases hx : x = 0
  · subst x
    have hz : (∑ k ∈ range (n + 1),
        iteratedDeriv k f 0 * (0 : ℝ) ^ k / (k.factorial : ℝ)) = f 0 := by
      rw [Finset.sum_eq_single 0]
      · simp
      · intro k hk hk0
        simp [zero_pow hk0]
      · simp
    rw [hz]
    simp
  have hneq : (0 : ℝ) ≠ x := Ne.symm hx
  have hT := taylor_mean_remainder_lagrange_iteratedDeriv (n := n) hneq
    ((hf.of_le (by simp)).contDiffOn)
  obtain ⟨y, _, hy⟩ := hT
  have hpoly : taylorWithinEval f n (Set.uIcc 0 x) 0 x =
      ∑ k ∈ range (n + 1),
        iteratedDeriv k f 0 * x ^ k / (k.factorial : ℝ) := by
    rw [taylor_within_apply]
    apply sum_congr rfl
    intro k hk
    rw [iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_uIcc hneq)
      ((hf.of_le (by simp)).contDiffAt) (Set.left_mem_uIcc)]
    simp only [sub_zero, smul_eq_mul]
    ring
  rw [hpoly, sub_zero] at hy
  rw [hy, abs_div, abs_mul, abs_pow,
    abs_of_nonneg (Nat.cast_nonneg (n + 1).factorial : (0 : ℝ) ≤ _)]
  exact div_le_div_of_nonneg_right (mul_le_of_le_one_left (by positivity) (hb y))
    (Nat.cast_nonneg _)
theorem sinTaylor_error (n : ℕ) (x : ℝ) :
    |sin x - sinTaylor n x| ≤ |x| ^ (n + 1) / ((n + 1).factorial : ℝ) := by
  simpa only [sinTaylor, (trigZeroCoeff_spec _).1] using
    taylor_at_zero_bound sin n x Real.contDiff_sin
      (Real.abs_iteratedDeriv_sin_le_one (n + 1))
theorem cosTaylor_error (n : ℕ) (x : ℝ) :
    |cos x - cosTaylor n x| ≤ |x| ^ (n + 1) / ((n + 1).factorial : ℝ) := by
  simpa only [cosTaylor, (trigZeroCoeff_spec _).2] using
    taylor_at_zero_bound cos n x Real.contDiff_cos
      (Real.abs_iteratedDeriv_cos_le_one (n + 1))
theorem sin_mem_of_taylor_center (n : ℕ) (x y a b e δ : ℝ)
    (ha : a + e + δ ≤ sinTaylor n y) (hb : sinTaylor n y ≤ b - e - δ)
    (he : |y| ^ (n + 1) / ((n + 1).factorial : ℝ) ≤ e)
    (hδ : |x - y| ≤ δ) : sin x ∈ Set.Icc a b := by
  have happrox := abs_le.1 ((sinTaylor_error n y).trans he)
  have hnear := abs_le.1 ((Real.abs_sin_sub_sin_le x y).trans hδ)
  constructor <;> linarith
theorem cos_mem_of_taylor_center (n : ℕ) (x y a b e δ : ℝ)
    (ha : a + e + δ ≤ cosTaylor n y) (hb : cosTaylor n y ≤ b - e - δ)
    (he : |y| ^ (n + 1) / ((n + 1).factorial : ℝ) ≤ e)
    (hδ : |x - y| ≤ δ) : cos x ∈ Set.Icc a b := by
  have happrox := abs_le.1 ((cosTaylor_error n y).trans he)
  have hnear := abs_le.1 ((Real.abs_cos_sub_cos_le x y).trans hδ)
  constructor <;> linarith
end EHP
end
section
namespace EHP
theorem pi_grid_center_error :
    |Real.pi / 256 - (314159265358979323846 : ℝ) / 25600000000000000000000| ≤
      1 / 10000000000000000000000 := by
  rw [abs_le]
  constructor <;> linarith [Real.pi_gt_d20, Real.pi_lt_d20]
theorem sin_pi_div_256_enclosure :
    sin (Real.pi / 256) ∈ Set.Icc
      ((14148120384212744 : ℝ) / 1152921504606846976)
      ((14148120384212745 : ℝ) / 1152921504606846976) := by
  apply sin_mem_of_taylor_center 8 _
    ((314159265358979323846 : ℝ) / 25600000000000000000000) _ _
    (1 / 10000000000000000000000) (1 / 10000000000000000000000)
  · norm_num [sinTaylor, Finset.sum_range_succ, trigZeroCoeff, factorial]
  · norm_num [sinTaylor, Finset.sum_range_succ, trigZeroCoeff, factorial]
  · norm_num [factorial]
  · exact pi_grid_center_error
theorem cos_pi_div_256_enclosure :
    cos (Real.pi / 256) ∈ Set.Icc
      ((1152834691737939371 : ℝ) / 1152921504606846976)
      ((1152834691737939372 : ℝ) / 1152921504606846976) := by
  apply cos_mem_of_taylor_center 8 _
    ((314159265358979323846 : ℝ) / 25600000000000000000000) _ _
    (1 / 10000000000000000000000) (1 / 10000000000000000000000)
  · norm_num [cosTaylor, Finset.sum_range_succ, trigZeroCoeff, factorial]
  · norm_num [cosTaylor, Finset.sum_range_succ, trigZeroCoeff, factorial]
  · norm_num [factorial]
  · exact pi_grid_center_error
end EHP
end
section
open Inclusion
namespace EHP
def roundDyadicInterval (I : DInterval Dyadic) (prec : ℕ) : DInterval Dyadic :=
  match I.lb, I.ub with
  | some lo, some hi =>
      .Icc (IntervalDyadicReal.rat lo.toRat prec).lb
        (IntervalDyadicReal.rat hi.toRat prec).ub
  | _, _ => .univ _
theorem roundDyadicInterval_correct (I : DInterval Dyadic) (prec : ℕ)
    (x : ℝ) (hx : x ∈ I) : x ∈ roundDyadicInterval I prec := by
  rcases I with ⟨lo, hi⟩
  cases lo with
  | bot => exact DInterval.mem_map_univ Dyadic.toReal x
  | coe lo =>
    cases hi with
    | top => exact DInterval.mem_map_univ Dyadic.toReal x
    | coe hi =>
      have hb : lo.toReal ≤ x ∧ x ≤ hi.toReal := by
        simpa only [IntervalDyadicReal.mem_iff_mem_map, DInterval.mem_def, DInterval.map,
          WithBot.map_coe, WithTop.map_coe, WithBot.coe_le_coe, WithTop.coe_le_coe] using hx
      have hlo : lo.toReal ∈ (IntervalDyadicReal.rat lo.toRat prec).map Dyadic.toReal :=
        IntervalDyadicReal.ratCast_mem lo.toRat prec
      have hhi : hi.toReal ∈ (IntervalDyadicReal.rat hi.toRat prec).map Dyadic.toReal :=
        IntervalDyadicReal.ratCast_mem hi.toRat prec
      exact DInterval.mem_Icc_of_le hlo hb.1 hb.2 hhi
end EHP
end
section
open Inclusion
namespace EHP
def sineStepEnclosure : DInterval Dyadic :=
  .Icc (Dyadic.ofIntWithPrec 14148120384212744 60)
    (Dyadic.ofIntWithPrec 14148120384212745 60)
def cosineStepEnclosure : DInterval Dyadic :=
  .Icc (Dyadic.ofIntWithPrec 1152834691737939371 60)
    (Dyadic.ofIntWithPrec 1152834691737939372 60)
theorem sineStepEnclosure_correct : sin (Real.pi / 256) ∈ sineStepEnclosure := by
  apply DInterval.mem_map_Icc Dyadic.toReal
  · convert sin_pi_div_256_enclosure.1 using 1
    norm_num [Dyadic.toReal, Dyadic.toRat_ofIntWithPrec_eq_mul_two_pow]
  · convert sin_pi_div_256_enclosure.2 using 1
    norm_num [Dyadic.toReal, Dyadic.toRat_ofIntWithPrec_eq_mul_two_pow]
theorem cosineStepEnclosure_correct : cos (Real.pi / 256) ∈ cosineStepEnclosure := by
  apply DInterval.mem_map_Icc Dyadic.toReal
  · convert cos_pi_div_256_enclosure.1 using 1
    norm_num [Dyadic.toReal, Dyadic.toRat_ofIntWithPrec_eq_mul_two_pow]
  · convert cos_pi_div_256_enclosure.2 using 1
    norm_num [Dyadic.toReal, Dyadic.toRat_ofIntWithPrec_eq_mul_two_pow]
def trigGrid : ℕ → DInterval Dyadic × DInterval Dyadic
  | 0 => (.singleton 0, .singleton 1)
  | n + 1 =>
    let z := trigGrid n
    (roundDyadicInterval ((z.1.mul cosineStepEnclosure).add (z.2.mul sineStepEnclosure)) 60,
      roundDyadicInterval ((z.2.mul cosineStepEnclosure).sub (z.1.mul sineStepEnclosure)) 60)
theorem trigGrid_correct (n : ℕ) :
    sin ((n : ℝ) * Real.pi / 256) ∈ (trigGrid n).1 ∧
    cos ((n : ℝ) * Real.pi / 256) ∈ (trigGrid n).2 := by
  induction n with
  | zero =>
    simp only [Nat.cast_zero, zero_mul, zero_div, Real.sin_zero, Real.cos_zero, trigGrid]
    constructor
    · change (0 : ℝ) ∈ (DInterval.singleton (0 : Dyadic)).map Dyadic.toReal
      convert DInterval.mem_map_singleton (0 : Dyadic) Dyadic.toReal using 1
      norm_num [Dyadic.toReal]
    · change (1 : ℝ) ∈ (DInterval.singleton (1 : Dyadic)).map Dyadic.toReal
      convert DInterval.mem_map_singleton (1 : Dyadic) Dyadic.toReal using 1
      change (1 : ℝ) = ((1 : ℚ) : ℝ)
      norm_num
  | succ n ih =>
    have heq : ((n + 1 : ℕ) : ℝ) * Real.pi / 256 =
        (n : ℝ) * Real.pi / 256 + Real.pi / 256 := by push_cast; ring
    rw [heq, sin_add, cos_add]
    exact ⟨roundDyadicInterval_correct _ 60 _ (IntervalDyadicReal.add_mem
      (IntervalDyadicReal.mul_mem ih.1 cosineStepEnclosure_correct)
      (IntervalDyadicReal.mul_mem ih.2 sineStepEnclosure_correct)),
      roundDyadicInterval_correct _ 60 _ (IntervalDyadicReal.sub_mem
        (IntervalDyadicReal.mul_mem ih.2 cosineStepEnclosure_correct)
        (IntervalDyadicReal.mul_mem ih.1 sineStepEnclosure_correct))⟩
end EHP
end
section
open Inclusion
namespace EHP
structure ComplexDyadicInterval where
  re : DInterval Dyadic
  im : DInterval Dyadic
namespace ComplexDyadicInterval
def Contains (I : ComplexDyadicInterval) (z : ℂ) : Prop := z.re ∈ I.re ∧ z.im ∈ I.im
def mul (I J : ComplexDyadicInterval) : ComplexDyadicInterval :=
  ⟨(I.re.mul J.re).sub (I.im.mul J.im), (I.re.mul J.im).add (I.im.mul J.re)⟩
def conjugate (I : ComplexDyadicInterval) : ComplexDyadicInterval := ⟨I.re, I.im.neg⟩
theorem mul_correct (I J : ComplexDyadicInterval) (z w : ℂ)
    (hz : I.Contains z) (hw : J.Contains w) : (I.mul J).Contains (z * w) := by
  simp only [Contains, mul, mul_re, mul_im]
  exact ⟨IntervalDyadicReal.sub_mem (IntervalDyadicReal.mul_mem hz.1 hw.1)
      (IntervalDyadicReal.mul_mem hz.2 hw.2),
    IntervalDyadicReal.add_mem (IntervalDyadicReal.mul_mem hz.1 hw.2)
      (IntervalDyadicReal.mul_mem hz.2 hw.1)⟩
theorem conjugate_correct (I : ComplexDyadicInterval) (z : ℂ)
    (hz : I.Contains z) : I.conjugate.Contains (star z) :=
  ⟨hz.1, IntervalDyadicReal.neg_mem hz.2⟩
end ComplexDyadicInterval
end EHP
end
section
open Inclusion
namespace EHP
def rationalSqrtLower (x : ℚ) (prec : ℕ) : ℚ :=
  (Nat.sqrt ⌊x * ((2 : ℚ) ^ prec) ^ 2⌋₊ : ℚ) / (2 : ℚ) ^ prec
def rationalSqrtUpper (x : ℚ) (prec : ℕ) : ℚ :=
  ((Nat.sqrt ⌊x * ((2 : ℚ) ^ prec) ^ 2⌋₊ : ℚ) + 1) / (2 : ℚ) ^ prec
theorem rationalSqrt_bounds (x : ℚ) (hx : 0 ≤ x) (prec : ℕ) :
    (rationalSqrtLower x prec : ℝ) ≤ Real.sqrt (x : ℝ) ∧
      Real.sqrt (x : ℝ) ≤ (rationalSqrtUpper x prec : ℝ) := by
  let N := ⌊x * ((2 : ℚ) ^ prec) ^ 2⌋₊
  let m := Nat.sqrt N
  let S : ℝ := (2 : ℝ) ^ prec
  have hS : 0 < S := by dsimp [S]; positivity
  have hN : (N : ℝ) ≤ (x : ℝ) * S ^ 2 := by
    have H : (N : ℚ) ≤ x * ((2 : ℚ) ^ prec) ^ 2 :=
      Nat.floor_le (mul_nonneg hx (sq_nonneg ((2 : ℚ) ^ prec)))
    have H' : ((N : ℚ) : ℝ) ≤ ((x * ((2 : ℚ) ^ prec) ^ 2 : ℚ) : ℝ) := Rat.cast_le.2 H
    simpa only [S, cast_natCast, Rat.cast_mul, Rat.cast_pow, Rat.cast_ofNat] using H'
  have hN' : (x : ℝ) * S ^ 2 < (N : ℝ) + 1 := by
    have H : x * ((2 : ℚ) ^ prec) ^ 2 < (N : ℚ) + 1 :=
      Nat.lt_floor_add_one (x * ((2 : ℚ) ^ prec) ^ (2 : ℕ))
    have H' : ((x * ((2 : ℚ) ^ prec) ^ 2 : ℚ) : ℝ) < (((N : ℚ) + 1 : ℚ) : ℝ) := Rat.cast_lt.2 H
    simpa only [S, cast_natCast, Rat.cast_mul, Rat.cast_pow, Rat.cast_ofNat,
      Rat.cast_add, Rat.cast_one] using H'
  have hm : (m : ℝ) ^ 2 ≤ N := by exact_mod_cast Nat.sqrt_le' N
  have hm' : (N : ℝ) + 1 ≤ ((m : ℝ) + 1) ^ 2 := by
    exact_mod_cast Nat.succ_le_succ_sqrt' N
  constructor
  · simp only [rationalSqrtLower, Rat.cast_div, cast_natCast, Rat.cast_pow, Rat.cast_ofNat]
    change (m : ℝ) / S ≤ Real.sqrt (x : ℝ)
    apply Real.le_sqrt_of_sq_le
    rw [div_pow, div_le_iff₀ (sq_pos_of_pos hS)]
    exact hm.trans hN
  · simp only [rationalSqrtUpper, Rat.cast_div, Rat.cast_add, cast_natCast,
      Rat.cast_one, Rat.cast_pow, Rat.cast_ofNat]
    change Real.sqrt (x : ℝ) ≤ ((m : ℝ) + 1) / S
    apply (Real.sqrt_le_left (by positivity)).2
    rw [div_pow, le_div_iff₀ (sq_pos_of_pos hS)]
    exact hN'.le.trans hm'
def sqrtDyadicInterval (I : DInterval Dyadic) (prec : ℕ) : DInterval Dyadic :=
  match I.lb, I.ub with
  | some lo, some hi =>
      .Icc (IntervalDyadicReal.rat (rationalSqrtLower (max 0 lo.toRat) prec) prec).lb
        (IntervalDyadicReal.rat (rationalSqrtUpper (max 0 hi.toRat) prec) prec).ub
  | _, _ => .univ _
theorem sqrt_nonnegative_clamp (x : ℝ) : Real.sqrt (max 0 x) = Real.sqrt x := by
  by_cases hx : 0 ≤ x
  · rw [max_eq_right hx]
  · rw [max_eq_left (le_of_not_ge hx), Real.sqrt_zero,
      Real.sqrt_eq_zero_of_nonpos (le_of_not_ge hx)]
theorem sqrtDyadicInterval_correct (I : DInterval Dyadic) (prec : ℕ) (x : ℝ)
    (hx : x ∈ I) : Real.sqrt x ∈ sqrtDyadicInterval I prec := by
  rcases I with ⟨lo, hi⟩
  cases lo with
  | bot => exact DInterval.mem_map_univ Dyadic.toReal _
  | coe lo =>
    cases hi with
    | top => exact DInterval.mem_map_univ Dyadic.toReal _
    | coe hi =>
      have hb : lo.toReal ≤ x ∧ x ≤ hi.toReal := by
        simpa only [IntervalDyadicReal.mem_iff_mem_map, DInterval.mem_def, DInterval.map,
          WithBot.map_coe, WithTop.map_coe, WithBot.coe_le_coe, WithTop.coe_le_coe] using hx
      have hlo := (rationalSqrt_bounds (max 0 lo.toRat) (le_max_left _ _) prec).1
      have hhi := (rationalSqrt_bounds (max 0 hi.toRat) (le_max_left _ _) prec).2
      have hmaxlo : Real.sqrt ((max 0 lo.toRat : ℚ) : ℝ) = Real.sqrt lo.toReal := by
        simp only [Rat.cast_max, Rat.cast_zero]
        exact sqrt_nonnegative_clamp _
      have hmaxhi : Real.sqrt ((max 0 hi.toRat : ℚ) : ℝ) = Real.sqrt hi.toReal := by
        simp only [Rat.cast_max, Rat.cast_zero]
        exact sqrt_nonnegative_clamp _
      rw [hmaxlo] at hlo
      rw [hmaxhi] at hhi
      have hl := hlo.trans (Real.sqrt_le_sqrt hb.1)
      have hh := (Real.sqrt_le_sqrt hb.2).trans hhi
      exact DInterval.mem_Icc_of_le
        (IntervalDyadicReal.ratCast_mem (rationalSqrtLower (max 0 lo.toRat) prec) prec)
        hl hh
        (IntervalDyadicReal.ratCast_mem (rationalSqrtUpper (max 0 hi.toRat) prec) prec)
end EHP
end
section
open Inclusion
namespace EHP
def positiveInverseInterval (I : DInterval Dyadic) (prec : ℕ) : DInterval Dyadic :=
  match I.lb, I.ub with
  | some lo, some hi =>
      if 0 < lo.toRat then
        .Icc (IntervalDyadicReal.rat hi.toRat⁻¹ prec).lb
          (IntervalDyadicReal.rat lo.toRat⁻¹ prec).ub
      else .univ _
  | _, _ => .univ _
theorem positiveInverseInterval_correct (I : DInterval Dyadic) (prec : ℕ) (x : ℝ)
    (hx : x ∈ I) : x⁻¹ ∈ positiveInverseInterval I prec := by
  rcases I with ⟨lo, hi⟩
  cases lo with
  | bot => exact DInterval.mem_map_univ Dyadic.toReal _
  | coe lo =>
    cases hi with
    | top => exact DInterval.mem_map_univ Dyadic.toReal _
    | coe hi =>
      have hb : lo.toReal ≤ x ∧ x ≤ hi.toReal := by
        simpa only [IntervalDyadicReal.mem_iff_mem_map, DInterval.mem_def, DInterval.map,
          WithBot.map_coe, WithTop.map_coe, WithBot.coe_le_coe, WithTop.coe_le_coe] using hx
      dsimp only [positiveInverseInterval]
      split_ifs with hpos
      · have hlo : 0 < lo.toReal := Rat.cast_pos.2 hpos
        have hxpos : 0 < x := hlo.trans_le hb.1
        have hlow : ((hi.toRat⁻¹ : ℚ) : ℝ) ≤ x⁻¹ := by
          rw [Rat.cast_inv]
          exact inv_anti₀ hxpos hb.2
        have hupp : x⁻¹ ≤ ((lo.toRat⁻¹ : ℚ) : ℝ) := by
          rw [Rat.cast_inv]
          exact inv_anti₀ hlo hb.1
        exact DInterval.mem_Icc_of_le
          (IntervalDyadicReal.ratCast_mem hi.toRat⁻¹ prec) hlow hupp
          (IntervalDyadicReal.ratCast_mem lo.toRat⁻¹ prec)
      · exact DInterval.mem_map_univ Dyadic.toReal _
end EHP
end
section
open Inclusion
namespace EHP.ComplexDyadicInterval
def add (I J : ComplexDyadicInterval) : ComplexDyadicInterval :=
  ⟨I.re.add J.re, I.im.add J.im⟩
def sub (I J : ComplexDyadicInterval) : ComplexDyadicInterval :=
  ⟨I.re.sub J.re, I.im.sub J.im⟩
def neg (I : ComplexDyadicInterval) : ComplexDyadicInterval := ⟨I.re.neg, I.im.neg⟩
def real (I : DInterval Dyadic) : ComplexDyadicInterval := ⟨I, .singleton 0⟩
def scale (I : ComplexDyadicInterval) (a : DInterval Dyadic) : ComplexDyadicInterval :=
  ⟨a.mul I.re, a.mul I.im⟩
def norm (I : ComplexDyadicInterval) (prec : ℕ) : DInterval Dyadic :=
  sqrtDyadicInterval ((I.re.pow 2).add (I.im.pow 2)) prec
theorem add_correct (I J : ComplexDyadicInterval) (z w : ℂ)
    (hz : I.Contains z) (hw : J.Contains w) : (I.add J).Contains (z + w) :=
  ⟨IntervalDyadicReal.add_mem hz.1 hw.1, IntervalDyadicReal.add_mem hz.2 hw.2⟩
theorem sub_correct (I J : ComplexDyadicInterval) (z w : ℂ)
    (hz : I.Contains z) (hw : J.Contains w) : (I.sub J).Contains (z - w) :=
  ⟨IntervalDyadicReal.sub_mem hz.1 hw.1, IntervalDyadicReal.sub_mem hz.2 hw.2⟩
theorem neg_correct (I : ComplexDyadicInterval) (z : ℂ)
    (hz : I.Contains z) : I.neg.Contains (-z) :=
  ⟨IntervalDyadicReal.neg_mem hz.1, IntervalDyadicReal.neg_mem hz.2⟩
theorem real_correct (I : DInterval Dyadic) (x : ℝ) (hx : x ∈ I) :
    (real I).Contains (x : ℂ) := by
  refine ⟨hx, ?_⟩
  change (0 : ℝ) ∈ (DInterval.singleton (0 : Dyadic)).map Dyadic.toReal
  convert DInterval.mem_map_singleton (0 : Dyadic) Dyadic.toReal using 1 <;> norm_num [Dyadic.toReal]
theorem parts_correct (I J : DInterval Dyadic) (x y : ℝ) (hx : x ∈ I) (hy : y ∈ J) :
    (ComplexDyadicInterval.mk I J).Contains ((x : ℂ) + Complex.I * (y : ℂ)) := by
  simpa only [Contains, add_re, add_im, mul_re, mul_im,
    ofReal_re, ofReal_im, I_re, I_im, zero_mul,
    one_mul, sub_zero, add_zero, zero_add] using And.intro hx hy
theorem scale_correct (I : ComplexDyadicInterval) (J : DInterval Dyadic) (z : ℂ) (x : ℝ)
    (hz : I.Contains z) (hx : x ∈ J) : (I.scale J).Contains ((x : ℂ) * z) := by
  simpa only [Contains, scale, mul_re, mul_im, ofReal_re,
    ofReal_im, zero_mul, sub_zero, add_zero] using
    And.intro (IntervalDyadicReal.mul_mem hx hz.1) (IntervalDyadicReal.mul_mem hx hz.2)
theorem norm_correct (I : ComplexDyadicInterval) (z : ℂ) (hz : I.Contains z) (prec : ℕ) :
    ‖z‖ ∈ I.norm prec := by
  have H := sqrtDyadicInterval_correct ((I.re.pow 2).add (I.im.pow 2)) prec
    (z.re ^ 2 + z.im ^ 2)
    (IntervalDyadicReal.add_mem (IntervalDyadicReal.pow_mem 2 hz.1)
      (IntervalDyadicReal.pow_mem 2 hz.2))
  have hs : z.re ^ 2 + z.im ^ 2 = ‖z‖ ^ 2 := by
    simpa only [Complex.normSq_apply, pow_two] using (Complex.sq_norm z).symm
  rw [hs, Real.sqrt_sq (norm_nonneg z)] at H
  exact H
end EHP.ComplexDyadicInterval
end
section
open Inclusion
namespace EHP
def dyadicEnclosureCheck (I : DInterval Dyadic) (lo hi : Dyadic) : Bool :=
  match I.lb, I.ub with
  | some a, some b => decide (lo.toRat ≤ a.toRat ∧ b.toRat ≤ hi.toRat)
  | _, _ => false
theorem dyadicEnclosureCheck_sound (I : DInterval Dyadic) (lo hi : Dyadic)
    (hcheck : dyadicEnclosureCheck I lo hi = true) (x : ℝ) (hx : x ∈ I) :
    x ∈ (DInterval.Icc lo hi : DInterval Dyadic) := by
  rcases I with ⟨a, b⟩
  cases a with
  | bot => exact False.elim (Bool.false_ne_true hcheck)
  | coe a =>
    cases b with
    | top => exact False.elim (Bool.false_ne_true hcheck)
    | coe b =>
      have hab : a.toReal ≤ x ∧ x ≤ b.toReal := by
        simpa only [IntervalDyadicReal.mem_iff_mem_map, DInterval.mem_def, DInterval.map,
          WithBot.map_coe, WithTop.map_coe, WithBot.coe_le_coe, WithTop.coe_le_coe] using hx
      have hc : lo.toRat ≤ a.toRat ∧ b.toRat ≤ hi.toRat := of_decide_eq_true hcheck
      exact DInterval.mem_map_Icc Dyadic.toReal
        ((Rat.cast_le.2 hc.1).trans hab.1) (hab.2.trans (Rat.cast_le.2 hc.2))
def intervalEnclosureCheck (I J : DInterval Dyadic) : Bool :=
  match J.lb, J.ub with
  | some lo, some hi => dyadicEnclosureCheck I lo hi
  | _, _ => false
theorem intervalEnclosureCheck_sound (I J : DInterval Dyadic)
    (hcheck : intervalEnclosureCheck I J = true) (x : ℝ) (hx : x ∈ I) : x ∈ J := by
  rcases J with ⟨lo, hi⟩
  cases lo with
  | bot => exact False.elim (Bool.false_ne_true hcheck)
  | coe lo =>
    cases hi with
    | top => exact False.elim (Bool.false_ne_true hcheck)
    | coe hi => exact dyadicEnclosureCheck_sound I lo hi hcheck x hx
end EHP
end
section
open Inclusion
namespace EHP
def trigWitnessStepCheck (a b : DInterval Dyadic × DInterval Dyadic) : Bool :=
  intervalEnclosureCheck ((a.1.mul cosineStepEnclosure).add (a.2.mul sineStepEnclosure)) b.1 &&
  intervalEnclosureCheck ((a.2.mul cosineStepEnclosure).sub (a.1.mul sineStepEnclosure)) b.2
def TrigWitnessValid (k : ℕ) (a : DInterval Dyadic × DInterval Dyadic) : Prop :=
  sin ((k : ℝ) * Real.pi / 256) ∈ a.1 ∧
    cos ((k : ℝ) * Real.pi / 256) ∈ a.2
theorem trigWitness_step (k : ℕ) (a b : DInterval Dyadic × DInterval Dyadic)
    (ha : TrigWitnessValid k a) (hcheck : trigWitnessStepCheck a b = true) :
    TrigWitnessValid (k + 1) b := by
  simp only [trigWitnessStepCheck, and_eq_true] at hcheck
  have heq : ((k + 1 : ℕ) : ℝ) * Real.pi / 256 =
      (k : ℝ) * Real.pi / 256 + Real.pi / 256 := by push_cast; ring
  unfold TrigWitnessValid
  rw [heq, sin_add, cos_add]
  exact ⟨intervalEnclosureCheck_sound _ _ hcheck.1 _
      (IntervalDyadicReal.add_mem
        (IntervalDyadicReal.mul_mem ha.1 cosineStepEnclosure_correct)
        (IntervalDyadicReal.mul_mem ha.2 sineStepEnclosure_correct)),
    intervalEnclosureCheck_sound _ _ hcheck.2 _
      (IntervalDyadicReal.sub_mem
        (IntervalDyadicReal.mul_mem ha.2 cosineStepEnclosure_correct)
        (IntervalDyadicReal.mul_mem ha.1 sineStepEnclosure_correct))⟩
theorem trigWitness_zero : TrigWitnessValid 0 (.singleton 0, .singleton 1) := by
  exact trigGrid_correct 0
theorem complex_exp_from_trigWitness (k : ℕ) (a : DInterval Dyadic × DInterval Dyadic)
    (ha : TrigWitnessValid (k % 512) a) :
    (ComplexDyadicInterval.mk a.2 a.1).Contains
      (Complex.exp ((((k : ℝ) * Real.pi / 256 : ℝ) : ℂ) * Complex.I)) := by
  change _ ∈ a.2 ∧ _ ∈ a.1
  rw [exp_ofReal_mul_I_re, exp_ofReal_mul_I_im]
  have hk : (k : ℝ) = (k % 512 : ℕ) + 512 * (k / 512 : ℕ) := by
    exact_mod_cast (Nat.mod_add_div k 512).symm
  have he : (k : ℝ) * Real.pi / 256 =
      ((k % 512 : ℕ) : ℝ) * Real.pi / 256 + ((k / 512 : ℕ) : ℝ) * (2 * Real.pi) := by
    conv_lhs => rw [hk]
    ring
  rw [he, Real.cos_add_nat_mul_two_pi, Real.sin_add_nat_mul_two_pi]
  exact ⟨ha.2, ha.1⟩
end EHP
end
section
open Inclusion
namespace EHP.TrigTable
def te000 : DInterval Dyadic × DInterval Dyadic := (.singleton 0, .singleton 1)
theorem tv000 : TrigWitnessValid 0 te000 := trigWitness_zero
def te001 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP 14148120384212744 60) (dP 14148120384212745 60)), (.Icc (dP 1152834691737939371 60) (dP 1152834691737939372 60)))
theorem ckd1 (ν0 ν1 : _) (h : trigWitnessStepCheck ν0 ν1 = true := by decide +kernel) :
    trigWitnessStepCheck ν0 ν1 = true := h

def ts001 := ckd1 te000 te001
theorem tv001 : TrigWitnessValid 1 te001 :=
  trigWitness_step 0 te000 te001 tv000 ts001
def te002 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP 28294110113536502 60) (dP 28294110113536506 60)), (.Icc (dP 1152574266204915291 60) (dP 1152574266204915295 60)))
def ts002 := ckd1 te001 te002
theorem tv002 : TrigWitnessValid 2 te002 :=
  trigWitness_step 1 te001 te002 tv001 ts002
def te003 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP 42435838853951077 60) (dP 42435838853951084 60)), (.Icc (dP 1152140267226902090 60) (dP 1152140267226902097 60)))
def ts003 := ckd1 te002 te003
theorem tv003 : TrigWitnessValid 3 te003 :=
  trigWitness_step 2 te002 te003 tv002 ts003
def te004 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP 56571176913125529 60) (dP 56571176913125539 60)), (.Icc (dP 1151532760162549484 60) (dP 1151532760162549494 60)))
def ts004 := ckd1 te003 te004
theorem tv004 : TrigWitnessValid 4 te004 :=
  trigWitness_step 3 te003 te004 tv003 ts004
def te005 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP 70697995561142007 60) (dP 70697995561142020 60)), (.Icc (dP 1150751836500186776 60) (dP 1150751836500186789 60)))
def ts005 := ckd1 te004 te005
theorem tv005 : TrigWitnessValid 5 te005 :=
  trigWitness_step 4 te004 te005 tv004 ts005
def te006 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP 84814167351074642 60) (dP 84814167351074659 60)), (.Icc (dP 1149797613844045057 60) (dP 1149797613844045073 60)))
def ts006 := ckd1 te005 te006
theorem tv006 : TrigWitnessValid 6 te006 :=
  trigWitness_step 5 te005 te006 tv005 ts006
def te007 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP 98917566439375231 60) (dP 98917566439375251 60)), (.Icc (dP 1148670235896546434 60) (dP 1148670235896546453 60)))
def ts007 := ckd1 te006 te007
theorem tv007 : TrigWitnessValid 7 te007 :=
  trigWitness_step 6 te006 te007 tv006 ts007
def te008 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP 113006068906017455 60) (dP 113006068906017478 60)), (.Icc (dP 1147369872436662978 60) (dP 1147369872436663000 60)))
def ts008 := ckd1 te007 te008
theorem tv008 : TrigWitnessValid 8 te008 :=
  trigWitness_step 7 te007 te008 tv007 ts008
def te009 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP 127077553074351422 60) (dP 127077553074351448 60)), (.Icc (dP 1145896719294348635 60) (dP 1145896719294348660 60)))
def ts009 := ckd1 te008 te009
theorem tv009 : TrigWitnessValid 9 te009 :=
  trigWitness_step 8 te008 te009 tv008 ts009
def te010 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP 141129899830620368 60) (dP 141129899830620397 60)), (.Icc (dP 1144250998321047955 60) (dP 1144250998321047983 60)))
def ts010 := ckd1 te009 te010
theorem tv010 : TrigWitnessValid 10 te010 :=
  trigWitness_step 9 te009 te010 tv009 ts010
def te011 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP 155160992943091393 60) (dP 155160992943091425 60)), (.Icc (dP 1142432957356286079 60) (dP 1142432957356286111 60)))
def ts011 := ckd1 te010 te011
theorem tv011 : TrigWitnessValid 11 te011 :=
  trigWitness_step 10 te010 te011 tv010 ts011
def te012 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP 169168719380752174 60) (dP 169168719380752209 60)), (.Icc (dP 1140442870190345020 60) (dP 1140442870190345055 60)))
def ts012 := ckd1 te011 te012
theorem tv012 : TrigWitnessValid 12 te012 :=
  trigWitness_step 11 te011 te012 tv011 ts012
def te013 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP 183150969631525666 60) (dP 183150969631525706 60)), (.Icc (dP 1138281036523031853 60) (dP 1138281036523031892 60)))
def ts013 := ckd1 te012 te013
theorem tv013 : TrigWitnessValid 13 te013 :=
  trigWitness_step 12 te012 te013 tv012 ts013
def te014 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP 197105638019954863 60) (dP 197105638019954907 60)), (.Icc (dP 1135947781918545026 60) (dP 1135947781918545069 60)))
def ts014 := ckd1 te013 te014
theorem tv014 : TrigWitnessValid 14 te014 :=
  trigWitness_step 13 te013 te014 tv013 ts014
def te015 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP 211030623024309771 60) (dP 211030623024309819 60)), (.Icc (dP 1133443457756445590 60) (dP 1133443457756445636 60)))
def ts015 := ckd1 te014 te015
theorem tv015 : TrigWitnessValid 15 te015 :=
  trigWitness_step 14 te014 te015 tv014 ts015
end EHP.TrigTable
end
section
open Inclusion
namespace EHP.TrigTable
def te016 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP 224923827593068854 60) (dP 224923827593068906 60)), (.Icc (dP 1130768441178740729 60) (dP 1130768441178740778 60)))
def ts016 := ckd1 te015 te016
theorem tv016 : TrigWitnessValid 16 te016 :=
  trigWitness_step 15 te015 te016 tv015 ts016
def te017 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP 238783159460727281 60) (dP 238783159460727336 60)), (.Icc (dP 1127923135033087560 60) (dP 1127923135033087613 60)))
def ts017 := ckd1 te016 te017
theorem tv017 : TrigWitnessValid 17 te017 :=
  trigWitness_step 16 te016 te017 tv016 ts017
def te018 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP 252606531462884411 60) (dP 252606531462884469 60)), (.Icc (dP 1124907967812125762 60) (dP 1124907967812125819 60)))
def ts018 := ckd1 te017 te018
theorem tv018 : TrigWitnessValid 18 te018 :=
  trigWitness_step 17 te017 te018 tv017 ts018
def te019 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP 266391861850563076 60) (dP 266391861850563139 60)), (.Icc (dP 1121723393588948154 60) (dP 1121723393588948215 60)))
def ts019 := ckd1 te018 te019
theorem tv019 : TrigWitnessValid 19 te019 :=
  trigWitness_step 18 te018 te019 tv018 ts019
def te020 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP 280137074603713323 60) (dP 280137074603713391 60)), (.Icc (dP 1118369891948718961 60) (dP 1118369891948719026 60)))
def ts020 := ckd1 te019 te020
theorem tv020 : TrigWitnessValid 20 te020 :=
  trigWitness_step 19 te019 te020 tv019 ts020
def te021 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP 293840099743853394 60) (dP 293840099743853466 60)), (.Icc (dP 1114847967916450054 60) (dP 1114847967916450123 60)))
def ts021 := ckd1 te020 te021
theorem tv021 : TrigWitnessValid 21 te021 :=
  trigWitness_step 20 te020 te021 tv020 ts021
def te022 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP 307498873645800872 60) (dP 307498873645800948 60)), (.Icc (dP 1111158151880946038 60) (dP 1111158151880946111 60)))
def ts022 := ckd1 te021 te022
theorem tv022 : TrigWitnessValid 22 te022 :=
  trigWitness_step 21 te021 te022 tv021 ts022
def te023 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP 321111339348447042 60) (dP 321111339348447122 60)), (.Icc (dP 1107300999514929650 60) (dP 1107300999514929727 60)))
def ts023 := ckd1 te022 te023
theorem tv023 : TrigWitnessValid 23 te023 :=
  trigWitness_step 22 te022 te023 tv022 ts023
def te024 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP 334675446864527669 60) (dP 334675446864527753 60)), (.Icc (dP 1103277091691359490 60) (dP 1103277091691359571 60)))
def ts024 := ckd1 te023 te024
theorem tv024 : TrigWitnessValid 24 te024 :=
  trigWitness_step 23 te023 te024 tv023 ts024
def te025 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP 348189153489343540 60) (dP 348189153489343629 60)), (.Icc (dP 1099087034395952692 60) (dP 1099087034395952778 60)))
def ts025 := ckd1 te024 te025
theorem tv025 : TrigWitnessValid 25 te025 :=
  trigWitness_step 24 te024 te025 tv024 ts025
def te026 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP 361650424108384278 60) (dP 361650424108384371 60)), (.Icc (dP 1094731458635925702 60) (dP 1094731458635925793 60)))
def ts026 := ckd1 te025 te026
theorem tv026 : TrigWitnessValid 26 te026 :=
  trigWitness_step 25 te025 te026 tv025 ts026
def te027 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP 375057231503809100 60) (dP 375057231503809197 60)), (.Icc (dP 1090211020344966914 60) (dP 1090211020344967009 60)))
def ts027 := ckd1 te026 te027
theorem tv027 : TrigWitnessValid 27 te027 :=
  trigWitness_step 26 te026 te027 tv026 ts027
def te028 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP 388407556659738367 60) (dP 388407556659738470 60)), (.Icc (dP 1085526400284455466 60) (dP 1085526400284455566 60)))
def ts028 := ckd1 te027 te028
theorem tv028 : TrigWitnessValid 28 te028 :=
  trigWitness_step 27 te027 te028 tv027 ts028
def te029 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP 401699389066309953 60) (dP 401699389066310061 60)), (.Icc (dP 1080678303940941085 60) (dP 1080678303940941190 60)))
def ts029 := ckd1 te028 te029
theorem tv029 : TrigWitnessValid 29 te029 :=
  trigWitness_step 28 te028 te029 tv028 ts029
def te030 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP 414930727022454630 60) (dP 414930727022454742 60)), (.Icc (dP 1075667461419900405 60) (dP 1075667461419900515 60)))
def ts030 := ckd1 te029 te030
theorem tv030 : TrigWitnessValid 30 te030 :=
  trigWitness_step 29 te029 te030 tv029 ts030
def te031 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP 428099577937344888 60) (dP 428099577937345004 60)), (.Icc (dP 1070494627335785768 60) (dP 1070494627335785882 60)))
def ts031 := ckd1 te030 te031
theorem tv031 : TrigWitnessValid 31 te031 :=
  trigWitness_step 30 te030 te031 tv030 ts031
end EHP.TrigTable
end
section
open Inclusion
namespace EHP.TrigTable
def te032 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP 441203958630471785 60) (dP 441203958630471906 60)), (.Icc (dP 1065160580698383061 60) (dP 1065160580698383180 60)))
def ts032 := ckd1 te031 te032
theorem tv032 : TrigWitnessValid 32 te032 :=
  trigWitness_step 31 te031 te032 tv031 ts032
def te033 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP 454241895630304637 60) (dP 454241895630304763 60)), (.Icc (dP 1059666124795495712 60) (dP 1059666124795495836 60)))
def ts033 := ckd1 te032 te033
theorem tv033 : TrigWitnessValid 33 te033 :=
  trigWitness_step 32 te032 te033 tv032 ts033
def te034 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP 467211425471488570 60) (dP 467211425471488701 60)), (.Icc (dP 1054012087071972499 60) (dP 1054012087071972628 60)))
def ts034 := ckd1 te033 te034
theorem tv034 : TrigWitnessValid 34 te034 :=
  trigWitness_step 33 te033 te034 tv033 ts034
def te035 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP 480110594990535183 60) (dP 480110594990535318 60)), (.Icc (dP 1048199319005097398 60) (dP 1048199319005097532 60)))
def ts035 := ckd1 te034 te035
theorem tv035 : TrigWitnessValid 35 te035 :=
  trigWitness_step 34 te034 te035 tv034 ts035
def te036 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP 492937461619961781 60) (dP 492937461619961920 60)), (.Icc (dP 1042228695976360240 60) (dP 1042228695976360379 60)))
def ts036 := ckd1 te035 te036
theorem tv036 : TrigWitnessValid 36 te036 :=
  trigWitness_step 35 te035 te036 tv035 ts036
def te037 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP 505690093680834896 60) (dP 505690093680835039 60)), (.Icc (dP 1036101117139627476 60) (dP 1036101117139627619 60)))
def ts037 := ckd1 te036 te037
theorem tv037 : TrigWitnessValid 37 te037 :=
  trigWitness_step 36 te036 te037 tv036 ts037
def te038 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP 518366570673674027 60) (dP 518366570673674175 60)), (.Icc (dP 1029817505285732910 60) (dP 1029817505285733058 60)))
def ts038 := ckd1 te037 te038
theorem tv038 : TrigWitnessValid 38 te038 :=
  trigWitness_step 37 te037 te038 tv037 ts038
def te039 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP 530964983567671800 60) (dP 530964983567671953 60)), (.Icc (dP 1023378806703508799 60) (dP 1023378806703508952 60)))
def ts039 := ckd1 te038 te039
theorem tv039 : TrigWitnessValid 39 te039 :=
  trigWitness_step 38 te038 te039 tv038 ts039
def te040 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP 543483435088186983 60) (dP 543483435088187142 60)), (.Icc (dP 1016785991037278231 60) (dP 1016785991037278389 60)))
def ts040 := ckd1 te039 te040
theorem tv040 : TrigWitnessValid 40 te040 :=
  trigWitness_step 39 te039 te040 tv039 ts040
def te041 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP 555920040002467070 60) (dP 555920040002467235 60)), (.Icc (dP 1010040051140830259 60) (dP 1010040051140830421 60)))
def ts041 := ckd1 te040 te041
theorem tv041 : TrigWitnessValid 41 te041 :=
  trigWitness_step 40 te040 te041 tv040 ts041
def te042 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP 568272925403557399 60) (dP 568272925403557570 60)), (.Icc (dP 1003142002927899770 60) (dP 1003142002927899936 60)))
def ts042 := ckd1 te041 te042
theorem tv042 : TrigWitnessValid 42 te042 :=
  trigWitness_step 41 te041 te042 tv041 ts042
def te043 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP 580540230992354050 60) (dP 580540230992354226 60)), (.Icc (dP 996092885219174615 60) (dP 996092885219174787 60)))
def ts043 := ckd1 te042 te043
theorem tv043 : TrigWitnessValid 43 te043 :=
  trigWitness_step 42 te042 te043 tv042 ts043
def te044 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP 592720109357758045 60) (dP 592720109357758227 60)), (.Icc (dP 988893759585853037 60) (dP 988893759585853215 60)))
def ts044 := ckd1 te043 te044
theorem tv044 : TrigWitnessValid 44 te044 :=
  trigWitness_step 43 te043 te044 tv043 ts044
def te045 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP 604810726254888669 60) (dP 604810726254888857 60)), (.Icc (dP 981545710189774949 60) (dP 981545710189775132 60)))
def ts045 := ckd1 te044 te045
theorem tv045 : TrigWitnessValid 45 te045 :=
  trigWitness_step 44 te044 te045 tv044 ts045
def te046 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP 616810260881313997 60) (dP 616810260881314191 60)), (.Icc (dP 974049843620151149 60) (dP 974049843620151338 60)))
def ts046 := ckd1 te045 te046
theorem tv046 : TrigWitnessValid 46 te046 :=
  trigWitness_step 45 te045 te046 tv045 ts046
def te047 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP 628716906151257048 60) (dP 628716906151257248 60)), (.Icc (dP 966407288726915060 60) (dP 966407288726915255 60)))
def ts047 := ckd1 te046 te047
theorem tv047 : TrigWitnessValid 47 te047 :=
  trigWitness_step 46 te046 te047 tv046 ts047
end EHP.TrigTable
end
section
open Inclusion
namespace EHP.TrigTable
def te048 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP 640528868967736251 60) (dP 640528868967736457 60)), (.Icc (dP 958619196450722076 60) (dP 958619196450722276 60)))
def ts048 := ckd1 te047 te048
theorem tv048 : TrigWitnessValid 48 te048 :=
  trigWitness_step 47 te047 te048 tv047 ts048
def te049 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP 652244370492599258 60) (dP 652244370492599470 60)), (.Icc (dP 950686739649622137 60) (dP 950686739649622343 60)))
def ts049 := ckd1 te048 te049
theorem tv049 : TrigWitnessValid 49 te049 :=
  trigWitness_step 48 te048 te049 tv048 ts049
def te050 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP 663861646414409427 60) (dP 663861646414409644 60)), (.Icc (dP 942611112922431620 60) (dP 942611112922431832 60)))
def ts050 := ckd1 te049 te050
theorem tv050 : TrigWitnessValid 50 te050 :=
  trigWitness_step 49 te049 te050 tv049 ts050
def te051 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP 675378947214144631 60) (dP 675378947214144854 60)), (.Icc (dP 934393532428831149 60) (dP 934393532428831367 60)))
def ts051 := ckd1 te050 te051
theorem tv051 : TrigWitnessValid 51 te051 :=
  trigWitness_step 50 te050 te051 tv050 ts051
def te052 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP 686794538428668393 60) (dP 686794538428668621 60)), (.Icc (dP 926035235706216425 60) (dP 926035235706216649 60)))
def ts052 := ckd1 te051 te052
theorem tv052 : TrigWitnessValid 52 te052 :=
  trigWitness_step 51 te051 te052 tv051 ts052
def te053 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP 698106700911933649 60) (dP 698106700911933883 60)), (.Icc (dP 917537481483329641 60) (dP 917537481483329872 60)))
def ts053 := ckd1 te052 te053
theorem tv053 : TrigWitnessValid 53 te053 :=
  trigWitness_step 52 te052 te053 tv052 ts053
def te054 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP 709313731093879823 60) (dP 709313731093880064 60)), (.Icc (dP 908901549490699568 60) (dP 908901549490699806 60)))
def ts054 := ckd1 te053 te054
theorem tv054 : TrigWitnessValid 54 te054 :=
  trigWitness_step 53 te053 te054 tv053 ts054
def te055 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP 720413941236984212 60) (dP 720413941236984460 60)), (.Icc (dP 900128740267918842 60) (dP 900128740267919086 60)))
def ts055 := ckd1 te054 te055
theorem tv055 : TrigWitnessValid 55 te055 :=
  trigWitness_step 54 te054 te055 tv054 ts055
def te056 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP 731405659690429045 60) (dP 731405659690429300 60)), (.Icc (dP 891220374967787485 60) (dP 891220374967787735 60)))
def ts056 := ckd1 te055 te056
theorem tv056 : TrigWitnessValid 56 te056 :=
  trigWitness_step 55 te055 te056 tv055 ts056
def te057 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP 742287231141845952 60) (dP 742287231141846214 60)), (.Icc (dP 882177795157352154 60) (dP 882177795157352411 60)))
def ts057 := ckd1 te056 te057
theorem tv057 : TrigWitnessValid 57 te057 :=
  trigWitness_step 56 te056 te057 tv056 ts057
def te058 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP 753057016866599915 60) (dP 753057016866600184 60)), (.Icc (dP 873002362615871077 60) (dP 873002362615871341 60)))
def ts058 := ckd1 te057 te058
theorem tv058 : TrigWitnessValid 58 te058 :=
  trigWitness_step 57 te057 te058 tv057 ts058
def te059 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP 763713394974575172 60) (dP 763713394974575447 60)), (.Icc (dP 863695459129735109 60) (dP 863695459129735380 60)))
def ts059 := ckd1 te058 te059
theorem tv059 : TrigWitnessValid 59 te059 :=
  trigWitness_step 58 te058 te059 tv058 ts059
def te060 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP 774254760654425900 60) (dP 774254760654426181 60)), (.Icc (dP 854258486284375781 60) (dP 854258486284376058 60)))
def ts060 := ckd1 te059 te060
theorem tv060 : TrigWitnessValid 60 te060 :=
  trigWitness_step 59 te059 te060 tv059 ts060
def te061 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP 784679526415254904 60) (dP 784679526415255192 60)), (.Icc (dP 844692865253191689 60) (dP 844692865253191973 60)))
def ts061 := ckd1 te060 te061
theorem tv061 : TrigWitnessValid 61 te061 :=
  trigWitness_step 60 te060 te061 tv060 ts061
def te062 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP 794986122325683905 60) (dP 794986122325684200 60)), (.Icc (dP 835000036583525010 60) (dP 835000036583525300 60)))
def ts062 := ckd1 te061 te062
theorem tv062 : TrigWitnessValid 62 te062 :=
  trigWitness_step 61 te061 te062 tv061 ts062
def te063 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP 805172996250279432 60) (dP 805172996250279734 60)), (.Icc (dP 825181459979720369 60) (dP 825181459979720667 60)))
def ts063 := ckd1 te062 te063
theorem tv063 : TrigWitnessValid 63 te063 :=
  trigWitness_step 62 te062 te063 tv062 ts063
end EHP.TrigTable
end
section
open Inclusion
namespace EHP.TrigTable
def te064 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP 815238614083298707 60) (dP 815238614083299017 60)), (.Icc (dP 815238614083298737 60) (dP 815238614083299043 60)))
def ts064 := ckd1 te063 te064
theorem tv064 : TrigWitnessValid 64 te064 :=
  trigWitness_step 63 te063 te064 tv063 ts064
def te065 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP 825181459979720331 60) (dP 825181459979720649 60)), (.Icc (dP 805172996250279454 60) (dP 805172996250279767 60)))
def ts065 := ckd1 te064 te065
theorem tv065 : TrigWitnessValid 65 te065 :=
  trigWitness_step 64 te064 te065 tv064 ts065
def te066 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP 835000036583524964 60) (dP 835000036583525289 60)), (.Icc (dP 794986122325683919 60) (dP 794986122325684240 60)))
def ts066 := ckd1 te065 te066
theorem tv066 : TrigWitnessValid 66 te066 :=
  trigWitness_step 65 te065 te066 tv065 ts066
def te067 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP 844692865253191636 60) (dP 844692865253191968 60)), (.Icc (dP 784679526415254911 60) (dP 784679526415255240 60)))
def ts067 := ckd1 te066 te067
theorem tv067 : TrigWitnessValid 67 te067 :=
  trigWitness_step 66 te066 te067 tv066 ts067
def te068 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP 854258486284375722 60) (dP 854258486284376060 60)), (.Icc (dP 774254760654425900 60) (dP 774254760654426236 60)))
def ts068 := ckd1 te067 te068
theorem tv068 : TrigWitnessValid 68 te068 :=
  trigWitness_step 67 te067 te068 tv067 ts068
def te069 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP 863695459129735043 60) (dP 863695459129735389 60)), (.Icc (dP 763713394974575165 60) (dP 763713394974575509 60)))
def ts069 := ckd1 te068 te069
theorem tv069 : TrigWitnessValid 69 te069 :=
  trigWitness_step 68 te068 te069 tv068 ts069
def te070 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP 873002362615871004 60) (dP 873002362615871357 60)), (.Icc (dP 753057016866599902 60) (dP 753057016866600253 60)))
def ts070 := ckd1 te069 te070
theorem tv070 : TrigWitnessValid 70 te070 :=
  trigWitness_step 69 te069 te070 tv069 ts070
def te071 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP 882177795157352073 60) (dP 882177795157352434 60)), (.Icc (dP 742287231141845932 60) (dP 742287231141846290 60)))
def ts071 := ckd1 te070 te071
theorem tv071 : TrigWitnessValid 71 te071 :=
  trigWitness_step 70 te070 te071 tv070 ts071
def te072 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP 891220374967787397 60) (dP 891220374967787766 60)), (.Icc (dP 731405659690429018 60) (dP 731405659690429384 60)))
def ts072 := ckd1 te071 te072
theorem tv072 : TrigWitnessValid 72 te072 :=
  trigWitness_step 71 te071 te072 tv071 ts072
def te073 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP 900128740267918747 60) (dP 900128740267919124 60)), (.Icc (dP 720413941236984177 60) (dP 720413941236984552 60)))
def ts073 := ckd1 te072 te073
theorem tv073 : TrigWitnessValid 73 te073 :=
  trigWitness_step 72 te072 te073 tv072 ts073
def te074 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP 908901549490699465 60) (dP 908901549490699851 60)), (.Icc (dP 709313731093879780 60) (dP 709313731093880164 60)))
def ts074 := ckd1 te073 te074
theorem tv074 : TrigWitnessValid 74 te074 :=
  trigWitness_step 73 te073 te074 tv073 ts074
def te075 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP 917537481483329530 60) (dP 917537481483329924 60)), (.Icc (dP 698106700911933598 60) (dP 698106700911933990 60)))
def ts075 := ckd1 te074 te075
theorem tv075 : TrigWitnessValid 75 te075 :=
  trigWitness_step 74 te074 te075 tv074 ts075
def te076 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP 926035235706216306 60) (dP 926035235706216708 60)), (.Icc (dP 686794538428668334 60) (dP 686794538428668735 60)))
def ts076 := ckd1 te075 te076
theorem tv076 : TrigWitnessValid 76 te076 :=
  trigWitness_step 75 te075 te076 tv075 ts076
def te077 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP 934393532428831023 60) (dP 934393532428831433 60)), (.Icc (dP 675378947214144565 60) (dP 675378947214144975 60)))
def ts077 := ckd1 te076 te077
theorem tv077 : TrigWitnessValid 77 te077 :=
  trigWitness_step 76 te076 te077 tv076 ts077
def te078 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP 942611112922431486 60) (dP 942611112922431905 60)), (.Icc (dP 663861646414409354 60) (dP 663861646414409772 60)))
def ts078 := ckd1 te077 te078
theorem tv078 : TrigWitnessValid 78 te078 :=
  trigWitness_step 77 te077 te078 tv077 ts078
def te079 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP 950686739649621996 60) (dP 950686739649622423 60)), (.Icc (dP 652244370492599179 60) (dP 652244370492599606 60)))
def ts079 := ckd1 te078 te079
theorem tv079 : TrigWitnessValid 79 te079 :=
  trigWitness_step 78 te078 te079 tv078 ts079
end EHP.TrigTable
end
section
open Inclusion
namespace EHP.TrigTable
def te080 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP 958619196450721928 60) (dP 958619196450722364 60)), (.Icc (dP 640528868967736165 60) (dP 640528868967736600 60)))
def ts080 := ckd1 te079 te080
theorem tv080 : TrigWitnessValid 80 te080 :=
  trigWitness_step 79 te079 te080 tv079 ts080
def te081 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP 966407288726914905 60) (dP 966407288726915349 60)), (.Icc (dP 628716906151256955 60) (dP 628716906151257399 60)))
def ts081 := ckd1 te080 te081
theorem tv081 : TrigWitnessValid 81 te081 :=
  trigWitness_step 80 te080 te081 tv080 ts081
def te082 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP 974049843620150987 60) (dP 974049843620151439 60)), (.Icc (dP 616810260881313897 60) (dP 616810260881314350 60)))
def ts082 := ckd1 te081 te082
theorem tv082 : TrigWitnessValid 82 te082 :=
  trigWitness_step 81 te081 te082 tv081 ts082
def te083 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP 981545710189774779 60) (dP 981545710189775240 60)), (.Icc (dP 604810726254888561 60) (dP 604810726254889023 60)))
def ts083 := ckd1 te082 te083
theorem tv083 : TrigWitnessValid 83 te083 :=
  trigWitness_step 82 te082 te083 tv082 ts083
def te084 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP 988893759585852860 60) (dP 988893759585853330 60)), (.Icc (dP 592720109357757929 60) (dP 592720109357758401 60)))
def ts084 := ckd1 te083 te084
theorem tv084 : TrigWitnessValid 84 te084 :=
  trigWitness_step 83 te083 te084 tv083 ts084
def te085 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP 996092885219174431 60) (dP 996092885219174909 60)), (.Icc (dP 580540230992353926 60) (dP 580540230992354408 60)))
def ts085 := ckd1 te084 te085
theorem tv085 : TrigWitnessValid 85 te085 :=
  trigWitness_step 84 te084 te085 tv084 ts085
def te086 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP 1003142002927899578 60) (dP 1003142002927900065 60)), (.Icc (dP 568272925403557268 60) (dP 568272925403557759 60)))
def ts086 := ckd1 te085 te086
theorem tv086 : TrigWitnessValid 86 te086 :=
  trigWitness_step 85 te085 te086 tv085 ts086
def te087 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP 1010040051140830060 60) (dP 1010040051140830556 60)), (.Icc (dP 555920040002466931 60) (dP 555920040002467431 60)))
def ts087 := ckd1 te086 te087
theorem tv087 : TrigWitnessValid 87 te087 :=
  trigWitness_step 86 te086 te087 tv086 ts087
def te088 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP 1016785991037278026 60) (dP 1016785991037278531 60)), (.Icc (dP 543483435088186836 60) (dP 543483435088187346 60)))
def ts088 := ckd1 te087 te088
theorem tv088 : TrigWitnessValid 88 te088 :=
  trigWitness_step 87 te087 te088 tv087 ts088
def te089 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP 1023378806703508587 60) (dP 1023378806703509101 60)), (.Icc (dP 530964983567671645 60) (dP 530964983567672165 60)))
def ts089 := ckd1 te088 te089
theorem tv089 : TrigWitnessValid 89 te089 :=
  trigWitness_step 88 te088 te089 tv088 ts089
def te090 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP 1029817505285732690 60) (dP 1029817505285733214 60)), (.Icc (dP 518366570673673865 60) (dP 518366570673674395 60)))
def ts090 := ckd1 te089 te090
theorem tv090 : TrigWitnessValid 90 te090 :=
  trigWitness_step 89 te089 te090 tv089 ts090
def te091 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP 1036101117139627248 60) (dP 1036101117139627782 60)), (.Icc (dP 505690093680834727 60) (dP 505690093680835267 60)))
def ts091 := ckd1 te090 te091
theorem tv091 : TrigWitnessValid 91 te091 :=
  trigWitness_step 90 te090 te091 tv090 ts091
def te092 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP 1042228695976360005 60) (dP 1042228695976360549 60)), (.Icc (dP 492937461619961606 60) (dP 492937461619962156 60)))
def ts092 := ckd1 te091 te092
theorem tv092 : TrigWitnessValid 92 te092 :=
  trigWitness_step 91 te091 te092 tv091 ts092
def te093 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP 1048199319005097156 60) (dP 1048199319005097709 60)), (.Icc (dP 480110594990535002 60) (dP 480110594990535561 60)))
def ts093 := ckd1 te092 te093
theorem tv093 : TrigWitnessValid 93 te093 :=
  trigWitness_step 92 te092 te093 tv092 ts093
def te094 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP 1054012087071972249 60) (dP 1054012087071972812 60)), (.Icc (dP 467211425471488383 60) (dP 467211425471488951 60)))
def ts094 := ckd1 te093 te094
theorem tv094 : TrigWitnessValid 94 te094 :=
  trigWitness_step 93 te093 te094 tv093 ts094
def te095 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP 1059666124795495455 60) (dP 1059666124795496028 60)), (.Icc (dP 454241895630304443 60) (dP 454241895630305020 60)))
def ts095 := ckd1 te094 te095
theorem tv095 : TrigWitnessValid 95 te095 :=
  trigWitness_step 94 te094 te095 tv094 ts095
end EHP.TrigTable
end
section
open Inclusion
namespace EHP.TrigTable
def te096 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP 1065160580698382797 60) (dP 1065160580698383380 60)), (.Icc (dP 441203958630471584 60) (dP 441203958630472171 60)))
def ts096 := ckd1 te095 te096
theorem tv096 : TrigWitnessValid 96 te096 :=
  trigWitness_step 95 te095 te096 tv095 ts096
def te097 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP 1070494627335785497 60) (dP 1070494627335786090 60)), (.Icc (dP 428099577937344680 60) (dP 428099577937345277 60)))
def ts097 := ckd1 te096 te097
theorem tv097 : TrigWitnessValid 97 te097 :=
  trigWitness_step 96 te096 te097 tv096 ts097
def te098 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP 1075667461419900127 60) (dP 1075667461419900731 60)), (.Icc (dP 414930727022454415 60) (dP 414930727022455022 60)))
def ts098 := ckd1 te097 te098
theorem tv098 : TrigWitnessValid 98 te098 :=
  trigWitness_step 97 te097 te098 tv097 ts098
def te099 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP 1080678303940940799 60) (dP 1080678303940941414 60)), (.Icc (dP 401699389066309731 60) (dP 401699389066310348 60)))
def ts099 := ckd1 te098 te099
theorem tv099 : TrigWitnessValid 99 te099 :=
  trigWitness_step 98 te098 te099 tv098 ts099
def te100 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP 1085526400284455171 60) (dP 1085526400284455797 60)), (.Icc (dP 388407556659738138 60) (dP 388407556659738765 60)))
def ts100 := ckd1 te099 te100
theorem tv100 : TrigWitnessValid 100 te100 :=
  trigWitness_step 99 te099 te100 tv099 ts100
def te101 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP 1090211020344966610 60) (dP 1090211020344967247 60)), (.Icc (dP 375057231503808862 60) (dP 375057231503809501 60)))
def ts101 := ckd1 te100 te101
theorem tv101 : TrigWitnessValid 101 te101 :=
  trigWitness_step 100 te100 te101 tv100 ts101
def te102 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP 1094731458635925390 60) (dP 1094731458635926038 60)), (.Icc (dP 361650424108384032 60) (dP 361650424108384683 60)))
def ts102 := ckd1 te101 te102
theorem tv102 : TrigWitnessValid 102 te102 :=
  trigWitness_step 101 te101 te102 tv101 ts102
def te103 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP 1099087034395952372 60) (dP 1099087034395953031 60)), (.Icc (dP 348189153489343286 60) (dP 348189153489343948 60)))
def ts103 := ckd1 te102 te103
theorem tv103 : TrigWitnessValid 103 te103 :=
  trigWitness_step 102 te102 te103 tv102 ts103
def te104 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP 1103277091691359162 60) (dP 1103277091691359833 60)), (.Icc (dP 334675446864527407 60) (dP 334675446864528080 60)))
def ts104 := ckd1 te103 te104
theorem tv104 : TrigWitnessValid 104 te104 :=
  trigWitness_step 103 te103 te104 tv103 ts104
def te105 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP 1107300999514929314 60) (dP 1107300999514929997 60)), (.Icc (dP 321111339348446772 60) (dP 321111339348447457 60)))
def ts105 := ckd1 te104 te105
theorem tv105 : TrigWitnessValid 105 te105 :=
  trigWitness_step 104 te104 te105 tv104 ts105
def te106 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP 1111158151880945694 60) (dP 1111158151880946389 60)), (.Icc (dP 307498873645800595 60) (dP 307498873645801291 60)))
def ts106 := ckd1 te105 te106
theorem tv106 : TrigWitnessValid 106 te106 :=
  trigWitness_step 105 te105 te106 tv105 ts106
def te107 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP 1114847967916449702 60) (dP 1114847967916450409 60)), (.Icc (dP 293840099743853109 60) (dP 293840099743853818 60)))
def ts107 := ckd1 te106 te107
theorem tv107 : TrigWitnessValid 107 te107 :=
  trigWitness_step 106 te106 te107 tv106 ts107
def te108 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP 1118369891948718601 60) (dP 1118369891948719320 60)), (.Icc (dP 280137074603713030 60) (dP 280137074603713751 60)))
def ts108 := ckd1 te107 te108
theorem tv108 : TrigWitnessValid 108 te108 :=
  trigWitness_step 107 te107 te108 tv107 ts108
def te109 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP 1121723393588947786 60) (dP 1121723393588948517 60)), (.Icc (dP 266391861850562774 60) (dP 266391861850563507 60)))
def ts109 := ckd1 te108 te109
theorem tv109 : TrigWitnessValid 109 te109 :=
  trigWitness_step 108 te108 te109 tv108 ts109
def te110 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP 1124907967812125387 60) (dP 1124907967812126130 60)), (.Icc (dP 252606531462884100 60) (dP 252606531462884846 60)))
def ts110 := ckd1 te109 te110
theorem tv110 : TrigWitnessValid 110 te110 :=
  trigWitness_step 109 te109 te110 tv109 ts110
def te111 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP 1127923135033087178 60) (dP 1127923135033087933 60)), (.Icc (dP 238783159460726963 60) (dP 238783159460727721 60)))
def ts111 := ckd1 te110 te111
theorem tv111 : TrigWitnessValid 111 te111 :=
  trigWitness_step 110 te110 te111 tv110 ts111
end EHP.TrigTable
end
section
open Inclusion
namespace EHP.TrigTable
def te112 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP 1130768441178740338 60) (dP 1130768441178741106 60)), (.Icc (dP 224923827593068529 60) (dP 224923827593069299 60)))
def ts112 := ckd1 te111 te112
theorem tv112 : TrigWitnessValid 112 te112 :=
  trigWitness_step 111 te111 te112 tv111 ts112
def te113 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP 1133443457756445191 60) (dP 1133443457756445971 60)), (.Icc (dP 211030623024309438 60) (dP 211030623024310220 60)))
def ts113 := ckd1 te112 te113
theorem tv113 : TrigWitnessValid 113 te113 :=
  trigWitness_step 112 te112 te113 tv112 ts113
def te114 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP 1135947781918544619 60) (dP 1135947781918545411 60)), (.Icc (dP 197105638019954522 60) (dP 197105638019955316 60)))
def ts114 := ckd1 te113 te114
theorem tv114 : TrigWitnessValid 114 te114 :=
  trigWitness_step 113 te113 te114 tv113 ts114
def te115 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP 1138281036523031437 60) (dP 1138281036523032242 60)), (.Icc (dP 183150969631525317 60) (dP 183150969631526124 60)))
def ts115 := ckd1 te114 te115
theorem tv115 : TrigWitnessValid 115 te115 :=
  trigWitness_step 114 te114 te115 tv114 ts115
def te116 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP 1140442870190344596 60) (dP 1140442870190345414 60)), (.Icc (dP 169168719380751816 60) (dP 169168719380752637 60)))
def ts116 := ckd1 te115 te116
theorem tv116 : TrigWitnessValid 116 te116 :=
  trigWitness_step 115 te115 te116 tv115 ts116
def te117 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP 1142432957356285647 60) (dP 1142432957356286478 60)), (.Icc (dP 155160992943091028 60) (dP 155160992943091862 60)))
def ts117 := ckd1 te116 te117
theorem tv117 : TrigWitnessValid 117 te117 :=
  trigWitness_step 116 te116 te117 tv116 ts117
def te118 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP 1144250998321047514 60) (dP 1144250998321048359 60)), (.Icc (dP 141129899830619996 60) (dP 141129899830620843 60)))
def ts118 := ckd1 te117 te118
theorem tv118 : TrigWitnessValid 118 te118 :=
  trigWitness_step 117 te117 te118 tv117 ts118
def te119 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP 1145896719294348186 60) (dP 1145896719294349044 60)), (.Icc (dP 127077553074351043 60) (dP 127077553074351903 60)))
def ts119 := ckd1 te118 te119
theorem tv119 : TrigWitnessValid 119 te119 :=
  trigWitness_step 118 te118 te119 tv118 ts119
def te120 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP 1147369872436662520 60) (dP 1147369872436663392 60)), (.Icc (dP 113006068906017068 60) (dP 113006068906017941 60)))
def ts120 := ckd1 te119 te120
theorem tv120 : TrigWitnessValid 120 te120 :=
  trigWitness_step 119 te119 te120 tv119 ts120
def te121 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP 1148670235896545967 60) (dP 1148670235896546853 60)), (.Icc (dP 98917566439374836 60) (dP 98917566439375722 60)))
def ts121 := ckd1 te120 te121
theorem tv121 : TrigWitnessValid 121 te121 :=
  trigWitness_step 120 te120 te121 tv120 ts121
def te122 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP 1149797613844044582 60) (dP 1149797613844045481 60)), (.Icc (dP 84814167351074239 60) (dP 84814167351075139 60)))
def ts122 := ckd1 te121 te122
theorem tv122 : TrigWitnessValid 122 te122 :=
  trigWitness_step 121 te121 te122 tv121 ts122
def te123 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP 1150751836500186293 60) (dP 1150751836500187206 60)), (.Icc (dP 70697995561141595 60) (dP 70697995561142509 60)))
def ts123 := ckd1 te122 te123
theorem tv123 : TrigWitnessValid 123 te123 :=
  trigWitness_step 122 te122 te123 tv122 ts123
def te124 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP 1151532760162548992 60) (dP 1151532760162549919 60)), (.Icc (dP 56571176913125108 60) (dP 56571176913126037 60)))
def ts124 := ckd1 te123 te124
theorem tv124 : TrigWitnessValid 124 te124 :=
  trigWitness_step 123 te123 te124 tv123 ts124
def te125 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP 1152140267226901589 60) (dP 1152140267226902531 60)), (.Icc (dP 42435838853950647 60) (dP 42435838853951590 60)))
def ts125 := ckd1 te124 te125
theorem tv125 : TrigWitnessValid 125 te125 :=
  trigWitness_step 124 te124 te125 tv124 ts125
def te126 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP 1152574266204914781 60) (dP 1152574266204915738 60)), (.Icc (dP 28294110113536063 60) (dP 28294110113537021 60)))
def ts126 := ckd1 te125 te126
theorem tv126 : TrigWitnessValid 126 te126 :=
  trigWitness_step 125 te125 te126 tv125 ts126
def te127 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP 1152834691737938852 60) (dP 1152834691737939823 60)), (.Icc (dP 14148120384212297 60) (dP 14148120384213270 60)))
def ts127 := ckd1 te126 te127
theorem tv127 : TrigWitnessValid 127 te127 :=
  trigWitness_step 126 te126 te127 tv126 ts127
end EHP.TrigTable
end
section
open Inclusion
namespace EHP.TrigTable
def te128 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP 1152921504606846449 60) (dP 1152921504606847435 60)), (.Icc (dP (-454) 60) (dP 534 60)))
def ts128 := ckd1 te127 te128
theorem tv128 : TrigWitnessValid 128 te128 :=
  trigWitness_step 127 te127 te128 tv127 ts128
def te129 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP 1152834691737938838 60) (dP 1152834691737939838 60)), (.Icc (dP (-14148120384213205) 60) (dP (-14148120384212203) 60)))
def ts129 := ckd1 te128 te129
theorem tv129 : TrigWitnessValid 129 te129 :=
  trigWitness_step 128 te128 te129 tv128 ts129
def te130 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP 1152574266204914753 60) (dP 1152574266204915768 60)), (.Icc (dP (-28294110113536971) 60) (dP (-28294110113535954) 60)))
def ts130 := ckd1 te129 te130
theorem tv130 : TrigWitnessValid 130 te130 :=
  trigWitness_step 129 te129 te130 tv129 ts130
def te131 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP 1152140267226901546 60) (dP 1152140267226902577 60)), (.Icc (dP (-42435838853951554) 60) (dP (-42435838853950522) 60)))
def ts131 := ckd1 te130 te131
theorem tv131 : TrigWitnessValid 131 te131 :=
  trigWitness_step 130 te130 te131 tv130 ts131
def te132 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP 1151532760162548934 60) (dP 1151532760162549981 60)), (.Icc (dP (-56571176913126015) 60) (dP (-56571176913124968) 60)))
def ts132 := ckd1 te131 te132
theorem tv132 : TrigWitnessValid 132 te132 :=
  trigWitness_step 131 te131 te132 tv131 ts132
def te133 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP 1150751836500186220 60) (dP 1150751836500187283 60)), (.Icc (dP (-70697995561142502) 60) (dP (-70697995561141439) 60)))
def ts133 := ckd1 te132 te133
theorem tv133 : TrigWitnessValid 133 te133 :=
  trigWitness_step 132 te132 te133 tv132 ts133
def te134 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP 1149797613844044495 60) (dP 1149797613844045574 60)), (.Icc (dP (-84814167351075147) 60) (dP (-84814167351074068) 60)))
def ts134 := ckd1 te133 te134
theorem tv134 : TrigWitnessValid 134 te134 :=
  trigWitness_step 133 te133 te134 tv133 ts134
def te135 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP 1148670235896545866 60) (dP 1148670235896546961 60)), (.Icc (dP (-98917566439375745) 60) (dP (-98917566439374650) 60)))
def ts135 := ckd1 te134 te135
theorem tv135 : TrigWitnessValid 135 te135 :=
  trigWitness_step 134 te134 te135 tv134 ts135
def te136 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP 1147369872436662405 60) (dP 1147369872436663515 60)), (.Icc (dP (-113006068906017979) 60) (dP (-113006068906016867) 60)))
def ts136 := ckd1 te135 te136
theorem tv136 : TrigWitnessValid 136 te136 :=
  trigWitness_step 135 te135 te136 tv135 ts136
def te137 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP 1145896719294348056 60) (dP 1145896719294349183 60)), (.Icc (dP (-127077553074351956) 60) (dP (-127077553074350827) 60)))
def ts137 := ckd1 te136 te137
theorem tv137 : TrigWitnessValid 137 te137 :=
  trigWitness_step 136 te136 te137 tv136 ts137
def te138 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP 1144250998321047370 60) (dP 1144250998321048514 60)), (.Icc (dP (-141129899830620912) 60) (dP (-141129899830619766) 60)))
def ts138 := ckd1 te137 te138
theorem tv138 : TrigWitnessValid 138 te138 :=
  trigWitness_step 137 te137 te138 tv137 ts138
def te139 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP 1142432957356285488 60) (dP 1142432957356286649 60)), (.Icc (dP (-155160992943091946) 60) (dP (-155160992943090783) 60)))
def ts139 := ckd1 te138 te139
theorem tv139 : TrigWitnessValid 139 te139 :=
  trigWitness_step 138 te138 te139 tv138 ts139
def te140 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP 1140442870190344422 60) (dP 1140442870190345601 60)), (.Icc (dP (-169168719380752737) 60) (dP (-169168719380751557) 60)))
def ts140 := ckd1 te139 te140
theorem tv140 : TrigWitnessValid 140 te140 :=
  trigWitness_step 139 te139 te140 tv139 ts140
def te141 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP 1138281036523031249 60) (dP 1138281036523032445 60)), (.Icc (dP (-183150969631526241) 60) (dP (-183150969631525043) 60)))
def ts141 := ckd1 te140 te141
theorem tv141 : TrigWitnessValid 141 te141 :=
  trigWitness_step 140 te140 te141 tv140 ts141
def te142 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP 1135947781918544416 60) (dP 1135947781918545630 60)), (.Icc (dP (-197105638019955449) 60) (dP (-197105638019954233) 60)))
def ts142 := ckd1 te141 te142
theorem tv142 : TrigWitnessValid 142 te142 :=
  trigWitness_step 141 te141 te142 tv141 ts142
def te143 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP 1133443457756444973 60) (dP 1133443457756446205 60)), (.Icc (dP (-211030623024310368) 60) (dP (-211030623024309134) 60)))
def ts143 := ckd1 te142 te143
theorem tv143 : TrigWitnessValid 143 te143 :=
  trigWitness_step 142 te142 te143 tv142 ts143
end EHP.TrigTable
end
section
open Inclusion
namespace EHP.TrigTable
def te144 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP 1130768441178740105 60) (dP 1130768441178741355 60)), (.Icc (dP (-224923827593069462) 60) (dP (-224923827593068210) 60)))
def ts144 := ckd1 te143 te144
theorem tv144 : TrigWitnessValid 144 te144 :=
  trigWitness_step 143 te143 te144 tv143 ts144
def te145 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP 1127923135033086930 60) (dP 1127923135033088198 60)), (.Icc (dP (-238783159460727899) 60) (dP (-238783159460726629) 60)))
def ts145 := ckd1 te144 te145
theorem tv145 : TrigWitnessValid 145 te145 :=
  trigWitness_step 144 te144 te145 tv144 ts145
def te146 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP 1124907967812125125 60) (dP 1124907967812126412 60)), (.Icc (dP (-252606531462885040) 60) (dP (-252606531462883751) 60)))
def ts146 := ckd1 te145 te146
theorem tv146 : TrigWitnessValid 146 te146 :=
  trigWitness_step 145 te145 te146 tv145 ts146
def te147 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP 1121723393588947510 60) (dP 1121723393588948816 60)), (.Icc (dP (-266391861850563717) 60) (dP (-266391861850562409) 60)))
def ts147 := ckd1 te146 te147
theorem tv147 : TrigWitnessValid 147 te147 :=
  trigWitness_step 146 te146 te147 tv146 ts147
def te148 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP 1118369891948718310 60) (dP 1118369891948719636 60)), (.Icc (dP (-280137074603713977) 60) (dP (-280137074603712649) 60)))
def ts148 := ckd1 te147 te148
theorem tv148 : TrigWitnessValid 148 te148 :=
  trigWitness_step 147 te147 te148 tv147 ts148
def te149 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP 1114847967916449396 60) (dP 1114847967916450742 60)), (.Icc (dP (-293840099743854060) 60) (dP (-293840099743852712) 60)))
def ts149 := ckd1 te148 te149
theorem tv149 : TrigWitnessValid 149 te149 :=
  trigWitness_step 148 te148 te149 tv148 ts149
def te150 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP 1111158151880945373 60) (dP 1111158151880946738 60)), (.Icc (dP (-307498873645801550) 60) (dP (-307498873645800182) 60)))
def ts150 := ckd1 te149 te150
theorem tv150 : TrigWitnessValid 150 te150 :=
  trigWitness_step 149 te149 te150 tv149 ts150
def te151 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP 1107300999514928978 60) (dP 1107300999514930363 60)), (.Icc (dP (-321111339348447732) 60) (dP (-321111339348446343) 60)))
def ts151 := ckd1 te150 te151
theorem tv151 : TrigWitnessValid 151 te151 :=
  trigWitness_step 150 te150 te151 tv150 ts151
def te152 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP 1103277091691358811 60) (dP 1103277091691360216 60)), (.Icc (dP (-334675446864528371) 60) (dP (-334675446864526962) 60)))
def ts152 := ckd1 te151 te152
theorem tv152 : TrigWitnessValid 152 te152 :=
  trigWitness_step 151 te151 te152 tv151 ts152
def te153 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP 1099087034395952006 60) (dP 1099087034395953431 60)), (.Icc (dP (-348189153489344255) 60) (dP (-348189153489342825) 60)))
def ts153 := ckd1 te152 te153
theorem tv153 : TrigWitnessValid 153 te153 :=
  trigWitness_step 152 te152 te153 tv152 ts153
def te154 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP 1094731458635925009 60) (dP 1094731458635926454 60)), (.Icc (dP (-361650424108385005) 60) (dP (-361650424108383555) 60)))
def ts154 := ckd1 te153 te154
theorem tv154 : TrigWitnessValid 154 te154 :=
  trigWitness_step 153 te153 te154 tv153 ts154
def te155 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP 1090211020344966213 60) (dP 1090211020344967678 60)), (.Icc (dP (-375057231503809839) 60) (dP (-375057231503808368) 60)))
def ts155 := ckd1 te154 te155
theorem tv155 : TrigWitnessValid 155 te155 :=
  trigWitness_step 154 te154 te155 tv154 ts155
def te156 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP 1085526400284454757 60) (dP 1085526400284456244 60)), (.Icc (dP (-388407556659739120) 60) (dP (-388407556659737627) 60)))
def ts156 := ckd1 te155 te156
theorem tv156 : TrigWitnessValid 156 te156 :=
  trigWitness_step 155 te155 te156 tv155 ts156
def te157 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP 1080678303940940368 60) (dP 1080678303940941877 60)), (.Icc (dP (-401699389066310719) 60) (dP (-401699389066309204) 60)))
def ts157 := ckd1 te156 te157
theorem tv157 : TrigWitnessValid 157 te157 :=
  trigWitness_step 156 te156 te157 tv156 ts157
def te158 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP 1075667461419899680 60) (dP 1075667461419901211 60)), (.Icc (dP (-414930727022455409) 60) (dP (-414930727022453872) 60)))
def ts158 := ckd1 te157 te158
theorem tv158 : TrigWitnessValid 158 te158 :=
  trigWitness_step 157 te157 te158 tv157 ts158
def te159 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP 1070494627335785034 60) (dP 1070494627335786588 60)), (.Icc (dP (-428099577937345680) 60) (dP (-428099577937344121) 60)))
def ts159 := ckd1 te158 te159
theorem tv159 : TrigWitnessValid 159 te159 :=
  trigWitness_step 158 te158 te159 tv158 ts159
end EHP.TrigTable
end
section
open Inclusion
namespace EHP.TrigTable
def te160 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP 1065160580698382319 60) (dP 1065160580698383895 60)), (.Icc (dP (-441203958630472590) 60) (dP (-441203958630471009) 60)))
def ts160 := ckd1 te159 te160
theorem tv160 : TrigWitnessValid 160 te160 :=
  trigWitness_step 159 te159 te160 tv159 ts160
def te161 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP 1059666124795494962 60) (dP 1059666124795496560 60)), (.Icc (dP (-454241895630305456) 60) (dP (-454241895630303852) 60)))
def ts161 := ckd1 te160 te161
theorem tv161 : TrigWitnessValid 161 te161 :=
  trigWitness_step 160 te160 te161 tv160 ts161
def te162 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP 1054012087071971740 60) (dP 1054012087071973360 60)), (.Icc (dP (-467211425471489403) 60) (dP (-467211425471487776) 60)))
def ts162 := ckd1 te161 te162
theorem tv162 : TrigWitnessValid 162 te162 :=
  trigWitness_step 161 te161 te162 tv161 ts162
def te163 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP 1048199319005096630 60) (dP 1048199319005098274 60)), (.Icc (dP (-480110594990536029) 60) (dP (-480110594990534379) 60)))
def ts163 := ckd1 te162 te163
theorem tv163 : TrigWitnessValid 163 te163 :=
  trigWitness_step 162 te162 te163 tv162 ts163
def te164 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP 1042228695976359463 60) (dP 1042228695976361131 60)), (.Icc (dP (-492937461619962640) 60) (dP (-492937461619960967) 60)))
def ts164 := ckd1 te163 te164
theorem tv164 : TrigWitnessValid 164 te164 :=
  trigWitness_step 163 te163 te164 tv163 ts164
def te165 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP 1036101117139626690 60) (dP 1036101117139628381 60)), (.Icc (dP (-505690093680835768) 60) (dP (-505690093680834072) 60)))
def ts165 := ckd1 te164 te165
theorem tv165 : TrigWitnessValid 165 te165 :=
  trigWitness_step 164 te164 te165 tv164 ts165
def te166 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP 1029817505285732115 60) (dP 1029817505285733830 60)), (.Icc (dP (-518366570673674913) 60) (dP (-518366570673673194) 60)))
def ts166 := ckd1 te165 te166
theorem tv166 : TrigWitnessValid 166 te166 :=
  trigWitness_step 165 te165 te166 tv165 ts166
def te167 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP 1023378806703507995 60) (dP 1023378806703509734 60)), (.Icc (dP (-530964983567672701) 60) (dP (-530964983567670957) 60)))
def ts167 := ckd1 te166 te167
theorem tv167 : TrigWitnessValid 167 te167 :=
  trigWitness_step 166 te166 te167 tv166 ts167
def te168 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP 1016785991037277417 60) (dP 1016785991037279181 60)), (.Icc (dP (-543483435088187899) 60) (dP (-543483435088186130) 60)))
def ts168 := ckd1 te167 te168
theorem tv168 : TrigWitnessValid 168 te168 :=
  trigWitness_step 167 te167 te168 tv167 ts168
def te169 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP 1010040051140829435 60) (dP 1010040051140831224 60)), (.Icc (dP (-555920040002468002) 60) (dP (-555920040002466207) 60)))
def ts169 := ckd1 te168 te169
theorem tv169 : TrigWitnessValid 169 te169 :=
  trigWitness_step 168 te168 te169 tv168 ts169
def te170 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP 1003142002927898936 60) (dP 1003142002927900750 60)), (.Icc (dP (-568272925403558347) 60) (dP (-568272925403556526) 60)))
def ts170 := ckd1 te169 te170
theorem tv170 : TrigWitnessValid 170 te170 :=
  trigWitness_step 169 te169 te170 tv169 ts170
def te171 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP 996092885219173773 60) (dP 996092885219175611 60)), (.Icc (dP (-580540230992355013) 60) (dP (-580540230992353167) 60)))
def ts171 := ckd1 te170 te171
theorem tv171 : TrigWitnessValid 171 te171 :=
  trigWitness_step 170 te170 te171 tv170 ts171
def te172 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP 988893759585852185 60) (dP 988893759585854049 60)), (.Icc (dP (-592720109357759024) 60) (dP (-592720109357757153) 60)))
def ts172 := ckd1 te171 te172
theorem tv172 : TrigWitnessValid 172 te172 :=
  trigWitness_step 171 te171 te172 tv171 ts172
def te173 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP 981545710189774087 60) (dP 981545710189775977 60)), (.Icc (dP (-604810726254889664) 60) (dP (-604810726254887766) 60)))
def ts173 := ckd1 te172 te173
theorem tv173 : TrigWitnessValid 173 te173 :=
  trigWitness_step 172 te172 te173 tv172 ts173
def te174 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP 974049843620150277 60) (dP 974049843620152194 60)), (.Icc (dP (-616810260881315009) 60) (dP (-616810260881313084) 60)))
def ts174 := ckd1 te173 te174
theorem tv174 : TrigWitnessValid 174 te174 :=
  trigWitness_step 173 te173 te174 tv173 ts174
def te175 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP 966407288726914178 60) (dP 966407288726916122 60)), (.Icc (dP (-628716906151258076) 60) (dP (-628716906151256124) 60)))
def ts175 := ckd1 te174 te175
theorem tv175 : TrigWitnessValid 175 te175 :=
  trigWitness_step 174 te174 te175 tv174 ts175
end EHP.TrigTable
end
section
open Inclusion
namespace EHP.TrigTable
def te176 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP 958619196450721184 60) (dP 958619196450723155 60)), (.Icc (dP (-640528868967737296) 60) (dP (-640528868967735316) 60)))
def ts176 := ckd1 te175 te176
theorem tv176 : TrigWitnessValid 176 te176 :=
  trigWitness_step 175 te175 te176 tv175 ts176
def te177 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP 950686739649621235 60) (dP 950686739649623233 60)), (.Icc (dP (-652244370492600320) 60) (dP (-652244370492598312) 60)))
def ts177 := ckd1 te176 te177
theorem tv177 : TrigWitnessValid 177 te177 :=
  trigWitness_step 176 te176 te177 tv176 ts177
def te178 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP 942611112922430708 60) (dP 942611112922432733 60)), (.Icc (dP (-663861646414410505) 60) (dP (-663861646414408469) 60)))
def ts178 := ckd1 te177 te178
theorem tv178 : TrigWitnessValid 178 te178 :=
  trigWitness_step 177 te177 te178 tv177 ts178
def te179 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP 934393532428830227 60) (dP 934393532428832280 60)), (.Icc (dP (-675378947214145726) 60) (dP (-675378947214143662) 60)))
def ts179 := ckd1 te178 te179
theorem tv179 : TrigWitnessValid 179 te179 :=
  trigWitness_step 178 te178 te179 tv178 ts179
def te180 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP 926035235706215492 60) (dP 926035235706217574 60)), (.Icc (dP (-686794538428669504) 60) (dP (-686794538428667412) 60)))
def ts180 := ckd1 te179 te180
theorem tv180 : TrigWitnessValid 180 te180 :=
  trigWitness_step 179 te179 te180 tv179 ts180
def te181 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP 917537481483328698 60) (dP 917537481483330809 60)), (.Icc (dP (-698106700911934778) 60) (dP (-698106700911932656) 60)))
def ts181 := ckd1 te180 te181
theorem tv181 : TrigWitnessValid 181 te181 :=
  trigWitness_step 180 te180 te181 tv180 ts181
def te182 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP 908901549490698614 60) (dP 908901549490700755 60)), (.Icc (dP (-709313731093880970) 60) (dP (-709313731093878819) 60)))
def ts182 := ckd1 te181 te182
theorem tv182 : TrigWitnessValid 182 te182 :=
  trigWitness_step 181 te181 te182 tv181 ts182
def te183 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP 900128740267917877 60) (dP 900128740267920048 60)), (.Icc (dP (-720413941236985377) 60) (dP (-720413941236983196) 60)))
def ts183 := ckd1 te182 te183
theorem tv183 : TrigWitnessValid 183 te183 :=
  trigWitness_step 182 te182 te183 tv182 ts183
def te184 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP 891220374967786509 60) (dP 891220374967788710 60)), (.Icc (dP (-731405659690430229) 60) (dP (-731405659690428017) 60)))
def ts184 := ckd1 te183 te184
theorem tv184 : TrigWitnessValid 184 te184 :=
  trigWitness_step 183 te183 te184 tv183 ts184
def te185 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP 882177795157351167 60) (dP 882177795157353398 60)), (.Icc (dP (-742287231141847154) 60) (dP (-742287231141844912) 60)))
def ts185 := ckd1 te184 te185
theorem tv185 : TrigWitnessValid 185 te185 :=
  trigWitness_step 184 te184 te185 tv184 ts185
def te186 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP 873002362615870079 60) (dP 873002362615872341 60)), (.Icc (dP (-753057016866601136) 60) (dP (-753057016866598863) 60)))
def ts186 := ckd1 te185 te186
theorem tv186 : TrigWitnessValid 186 te186 :=
  trigWitness_step 185 te185 te186 tv185 ts186
def te187 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP 863695459129734099 60) (dP 863695459129736393 60)), (.Icc (dP (-763713394974576411) 60) (dP (-763713394974574107) 60)))
def ts187 := ckd1 te186 te187
theorem tv187 : TrigWitnessValid 187 te187 :=
  trigWitness_step 186 te186 te187 tv186 ts187
def te188 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP 854258486284374759 60) (dP 854258486284377084 60)), (.Icc (dP (-774254760654427157) 60) (dP (-774254760654424823) 60)))
def ts188 := ckd1 te187 te188
theorem tv188 : TrigWitnessValid 188 te188 :=
  trigWitness_step 187 te187 te188 tv187 ts188
def te189 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP 844692865253190655 60) (dP 844692865253193012 60)), (.Icc (dP (-784679526415256180) 60) (dP (-784679526415253814) 60)))
def ts189 := ckd1 te188 te189
theorem tv189 : TrigWitnessValid 189 te189 :=
  trigWitness_step 188 te188 te189 tv188 ts189
def te190 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP 835000036583523964 60) (dP 835000036583526353 60)), (.Icc (dP (-794986122325685200) 60) (dP (-794986122325682803) 60)))
def ts190 := ckd1 te189 te190
theorem tv190 : TrigWitnessValid 190 te190 :=
  trigWitness_step 189 te189 te190 tv189 ts190
def te191 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP 825181459979719312 60) (dP 825181459979721733 60)), (.Icc (dP (-805172996250280747) 60) (dP (-805172996250278317) 60)))
def ts191 := ckd1 te190 te191
theorem tv191 : TrigWitnessValid 191 te191 :=
  trigWitness_step 190 te190 te191 tv190 ts191
end EHP.TrigTable
end
section
open Inclusion
namespace EHP.TrigTable
def te192 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP 815238614083297669 60) (dP 815238614083300122 60)), (.Icc (dP (-815238614083300043) 60) (dP (-815238614083297580) 60)))
def ts192 := ckd1 te191 te192
theorem tv192 : TrigWitnessValid 192 te192 :=
  trigWitness_step 191 te191 te192 tv191 ts192
def te193 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP 805172996250278373 60) (dP 805172996250280860 60)), (.Icc (dP (-825181459979721688) 60) (dP (-825181459979719191) 60)))
def ts193 := ckd1 te192 te193
theorem tv193 : TrigWitnessValid 193 te193 :=
  trigWitness_step 192 te192 te193 tv192 ts193
def te194 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP 794986122325682827 60) (dP 794986122325685347 60)), (.Icc (dP (-835000036583526342) 60) (dP (-835000036583523811) 60)))
def ts194 := ckd1 te193 te194
theorem tv194 : TrigWitnessValid 194 te194 :=
  trigWitness_step 193 te193 te194 tv193 ts194
def te195 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP 784679526415253806 60) (dP 784679526415256361 60)), (.Icc (dP (-844692865253193035) 60) (dP (-844692865253190470) 60)))
def ts195 := ckd1 te194 te195
theorem tv195 : TrigWitnessValid 195 te195 :=
  trigWitness_step 194 te194 te195 tv194 ts195
def te196 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP 774254760654424782 60) (dP 774254760654427372 60)), (.Icc (dP (-854258486284377141) 60) (dP (-854258486284374542) 60)))
def ts196 := ckd1 te195 te196
theorem tv196 : TrigWitnessValid 196 te196 :=
  trigWitness_step 195 te195 te196 tv195 ts196
def te197 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP 763713394974574034 60) (dP 763713394974576660 60)), (.Icc (dP (-863695459129736484) 60) (dP (-863695459129733850) 60)))
def ts197 := ckd1 te196 te197
theorem tv197 : TrigWitnessValid 197 te197 :=
  trigWitness_step 196 te196 te197 tv196 ts197
def te198 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP 753057016866598757 60) (dP 753057016866601418 60)), (.Icc (dP (-873002362615872466) 60) (dP (-873002362615869797) 60)))
def ts198 := ckd1 te197 te198
theorem tv198 : TrigWitnessValid 198 te198 :=
  trigWitness_step 197 te197 te198 tv197 ts198
def te199 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP 742287231141844773 60) (dP 742287231141847470 60)), (.Icc (dP (-882177795157353557) 60) (dP (-882177795157350852) 60)))
def ts199 := ckd1 te198 te199
theorem tv199 : TrigWitnessValid 199 te199 :=
  trigWitness_step 198 te198 te199 tv198 ts199
def te200 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP 731405659690427845 60) (dP 731405659690430579 60)), (.Icc (dP (-891220374967788903) 60) (dP (-891220374967786162) 60)))
def ts200 := ckd1 te199 te200
theorem tv200 : TrigWitnessValid 200 te200 :=
  trigWitness_step 199 te199 te200 tv199 ts200
def te201 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP 720413941236982990 60) (dP 720413941236985761 60)), (.Icc (dP (-900128740267920276) 60) (dP (-900128740267917498) 60)))
def ts201 := ckd1 te200 te201
theorem tv201 : TrigWitnessValid 201 te201 :=
  trigWitness_step 200 te200 te201 tv200 ts201
def te202 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP 709313731093878579 60) (dP 709313731093881388 60)), (.Icc (dP (-908901549490701017) 60) (dP (-908901549490698203) 60)))
def ts202 := ckd1 te201 te202
theorem tv202 : TrigWitnessValid 202 te202 :=
  trigWitness_step 201 te201 te202 tv201 ts202
def te203 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP 698106700911932383 60) (dP 698106700911935230 60)), (.Icc (dP (-917537481483331105) 60) (dP (-917537481483328253) 60)))
def ts203 := ckd1 te202 te203
theorem tv203 : TrigWitnessValid 203 te203 :=
  trigWitness_step 202 te202 te203 tv202 ts203
def te204 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP 686794538428667106 60) (dP 686794538428669991 60)), (.Icc (dP (-926035235706217904) 60) (dP (-926035235706215014) 60)))
def ts204 := ckd1 te203 te204
theorem tv204 : TrigWitnessValid 204 te204 :=
  trigWitness_step 203 te203 te204 tv203 ts204
def te205 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP 675378947214143323 60) (dP 675378947214146247 60)), (.Icc (dP (-934393532428832644) 60) (dP (-934393532428829715) 60)))
def ts205 := ckd1 te204 te205
theorem tv205 : TrigWitnessValid 205 te205 :=
  trigWitness_step 204 te204 te205 tv204 ts205
def te206 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP 663861646414408097 60) (dP 663861646414411060 60)), (.Icc (dP (-942611112922433131) 60) (dP (-942611112922430163) 60)))
def ts206 := ckd1 te205 te206
theorem tv206 : TrigWitnessValid 206 te206 :=
  trigWitness_step 205 te205 te206 tv205 ts206
def te207 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP 652244370492597907 60) (dP 652244370492600909 60)), (.Icc (dP (-950686739649623665) 60) (dP (-950686739649620657) 60)))
def ts207 := ckd1 te206 te207
theorem tv207 : TrigWitnessValid 207 te207 :=
  trigWitness_step 206 te206 te207 tv206 ts207
end EHP.TrigTable
end
section
open Inclusion
namespace EHP.TrigTable
def te208 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP 640528868967734878 60) (dP 640528868967737920 60)), (.Icc (dP (-958619196450723621) 60) (dP (-958619196450720573) 60)))
def ts208 := ckd1 te207 te208
theorem tv208 : TrigWitnessValid 208 te208 :=
  trigWitness_step 207 te207 te208 tv207 ts208
def te209 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP 628716906151255652 60) (dP 628716906151258736 60)), (.Icc (dP (-966407288726916622) 60) (dP (-966407288726913534) 60)))
def ts209 := ckd1 te208 te209
theorem tv209 : TrigWitnessValid 209 te209 :=
  trigWitness_step 208 te208 te209 tv208 ts209
def te210 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP 616810260881312578 60) (dP 616810260881315704 60)), (.Icc (dP (-974049843620152729) 60) (dP (-974049843620149600) 60)))
def ts210 := ckd1 te209 te210
theorem tv210 : TrigWitnessValid 210 te210 :=
  trigWitness_step 209 te209 te210 tv209 ts210
def te211 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP 604810726254887226 60) (dP 604810726254890394 60)), (.Icc (dP (-981545710189776547) 60) (dP (-981545710189773376) 60)))
def ts211 := ckd1 te210 te211
theorem tv211 : TrigWitnessValid 211 te211 :=
  trigWitness_step 210 te210 te211 tv210 ts211
def te212 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP 592720109357756579 60) (dP 592720109357759789 60)), (.Icc (dP (-988893759585854654) 60) (dP (-988893759585851441) 60)))
def ts212 := ckd1 te211 te212
theorem tv212 : TrigWitnessValid 212 te212 :=
  trigWitness_step 211 te211 te212 tv211 ts212
def te213 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP 580540230992352560 60) (dP 580540230992355813 60)), (.Icc (dP (-996092885219176250) 60) (dP (-996092885219172995) 60)))
def ts213 := ckd1 te212 te213
theorem tv213 : TrigWitnessValid 213 te213 :=
  trigWitness_step 212 te212 te213 tv212 ts213
def te214 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP 568272925403555886 60) (dP 568272925403559182 60)), (.Icc (dP (-1003142002927901424) 60) (dP (-1003142002927898125) 60)))
def ts214 := ckd1 te213 te214
theorem tv214 : TrigWitnessValid 214 te214 :=
  trigWitness_step 213 te213 te214 tv213 ts214
def te215 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP 555920040002465533 60) (dP 555920040002468872 60)), (.Icc (dP (-1010040051140831933) 60) (dP (-1010040051140828591) 60)))
def ts215 := ckd1 te214 te215
theorem tv215 : TrigWitnessValid 215 te215 :=
  trigWitness_step 214 te214 te215 tv214 ts215
def te216 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP 543483435088185421 60) (dP 543483435088188804 60)), (.Icc (dP (-1016785991037279925) 60) (dP (-1016785991037276540) 60)))
def ts216 := ckd1 te215 te216
theorem tv216 : TrigWitnessValid 216 te216 :=
  trigWitness_step 215 te215 te216 tv215 ts216
def te217 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP 530964983567670214 60) (dP 530964983567673642 60)), (.Icc (dP (-1023378806703510513) 60) (dP (-1023378806703507084) 60)))
def ts217 := ckd1 te216 te217
theorem tv217 : TrigWitnessValid 217 te217 :=
  trigWitness_step 216 te216 te217 tv216 ts217
def te218 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP 518366570673672417 60) (dP 518366570673675890 60)), (.Icc (dP (-1029817505285734644) 60) (dP (-1029817505285731170) 60)))
def ts218 := ckd1 te217 te218
theorem tv218 : TrigWitnessValid 218 te218 :=
  trigWitness_step 217 te217 te218 tv217 ts218
def te219 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP 505690093680833261 60) (dP 505690093680836780 60)), (.Icc (dP (-1036101117139629230) 60) (dP (-1036101117139625710) 60)))
def ts219 := ckd1 te218 te219
theorem tv219 : TrigWitnessValid 219 te219 :=
  trigWitness_step 218 te218 te219 tv218 ts219
def te220 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP 492937461619960122 60) (dP 492937461619963687 60)), (.Icc (dP (-1042228695976362015) 60) (dP (-1042228695976358449) 60)))
def ts220 := ckd1 te219 te220
theorem tv220 : TrigWitnessValid 220 te220 :=
  trigWitness_step 219 te219 te220 tv219 ts220
def te221 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP 480110594990533500 60) (dP 480110594990537111 60)), (.Icc (dP (-1048199319005099194) 60) (dP (-1048199319005095581) 60)))
def ts221 := ckd1 te220 te221
theorem tv221 : TrigWitnessValid 221 te221 :=
  trigWitness_step 220 te220 te221 tv220 ts221
def te222 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP 467211425471486862 60) (dP 467211425471490521 60)), (.Icc (dP (-1054012087071974316) 60) (dP (-1054012087071970655) 60)))
def ts222 := ckd1 te221 te222
theorem tv222 : TrigWitnessValid 222 te222 :=
  trigWitness_step 221 te221 te222 tv221 ts222
def te223 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP 454241895630302903 60) (dP 454241895630306610 60)), (.Icc (dP (-1059666124795497551) 60) (dP (-1059666124795493842) 60)))
def ts223 := ckd1 te222 te223
theorem tv223 : TrigWitnessValid 223 te223 :=
  trigWitness_step 222 te222 te223 tv222 ts223
end EHP.TrigTable
end
section
open Inclusion
namespace EHP.TrigTable
def te224 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP 441203958630470025 60) (dP 441203958630473780 60)), (.Icc (dP (-1065160580698384922) 60) (dP (-1065160580698381165) 60)))
def ts224 := ckd1 te223 te224
theorem tv224 : TrigWitnessValid 224 te224 :=
  trigWitness_step 223 te223 te224 tv223 ts224
def te225 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP 428099577937343102 60) (dP 428099577937346906 60)), (.Icc (dP (-1070494627335787652) 60) (dP (-1070494627335783846) 60)))
def ts225 := ckd1 te224 te225
theorem tv225 : TrigWitnessValid 225 te225 :=
  trigWitness_step 224 te224 te225 tv224 ts225
def te226 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP 414930727022452818 60) (dP 414930727022456671 60)), (.Icc (dP (-1075667461419902313) 60) (dP (-1075667461419898456) 60)))
def ts226 := ckd1 te225 te226
theorem tv226 : TrigWitnessValid 226 te226 :=
  trigWitness_step 225 te225 te226 tv225 ts226
def te227 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP 401699389066308115 60) (dP 401699389066312018 60)), (.Icc (dP (-1080678303940943016) 60) (dP (-1080678303940939108) 60)))
def ts227 := ckd1 te226 te227
theorem tv227 : TrigWitnessValid 227 te227 :=
  trigWitness_step 226 te226 te227 tv226 ts227
def te228 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP 388407556659736502 60) (dP 388407556659740456 60)), (.Icc (dP (-1085526400284457420) 60) (dP (-1085526400284453461) 60)))
def ts228 := ckd1 te227 te228
theorem tv228 : TrigWitnessValid 228 te228 :=
  trigWitness_step 227 te227 te228 tv227 ts228
def te229 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP 375057231503807207 60) (dP 375057231503811213 60)), (.Icc (dP (-1090211020344968891) 60) (dP (-1090211020344964881) 60)))
def ts229 := ckd1 te228 te229
theorem tv229 : TrigWitnessValid 229 te229 :=
  trigWitness_step 228 te228 te229 tv228 ts229
def te230 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP 361650424108382357 60) (dP 361650424108386415 60)), (.Icc (dP (-1094731458635927703) 60) (dP (-1094731458635923641) 60)))
def ts230 := ckd1 te229 te230
theorem tv230 : TrigWitnessValid 230 te230 :=
  trigWitness_step 229 te229 te230 tv229 ts230
def te231 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP 348189153489341591 60) (dP 348189153489345702 60)), (.Icc (dP (-1099087034395954717) 60) (dP (-1099087034395950603) 60)))
def ts231 := ckd1 te230 te231
theorem tv231 : TrigWitnessValid 231 te231 :=
  trigWitness_step 230 te230 te231 tv230 ts231
def te232 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP 334675446864525692 60) (dP 334675446864529856 60)), (.Icc (dP (-1103277091691361540) 60) (dP (-1103277091691357372) 60)))
def ts232 := ckd1 te231 te232
theorem tv232 : TrigWitnessValid 232 te232 :=
  trigWitness_step 231 te231 te232 tv231 ts232
def te233 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP 321111339348445037 60) (dP 321111339348449255 60)), (.Icc (dP (-1107300999514931725) 60) (dP (-1107300999514927503) 60)))
def ts233 := ckd1 te232 te233
theorem tv233 : TrigWitnessValid 233 te233 :=
  trigWitness_step 232 te232 te233 tv232 ts233
def te234 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP 307498873645798838 60) (dP 307498873645803111 60)), (.Icc (dP (-1111158151880948139) 60) (dP (-1111158151880943862) 60)))
def ts234 := ckd1 te233 te234
theorem tv234 : TrigWitnessValid 234 te234 :=
  trigWitness_step 233 te233 te234 tv233 ts234
def te235 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP 293840099743851331 60) (dP 293840099743855659 60)), (.Icc (dP (-1114847967916452180) 60) (dP (-1114847967916447849) 60)))
def ts235 := ckd1 te234 te235
theorem tv235 : TrigWitnessValid 235 te235 :=
  trigWitness_step 234 te234 te235 tv234 ts235
def te236 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP 280137074603711231 60) (dP 280137074603715615 60)), (.Icc (dP (-1118369891948721113) 60) (dP (-1118369891948716726) 60)))
def ts236 := ckd1 te235 te236
theorem tv236 : TrigWitnessValid 236 te236 :=
  trigWitness_step 235 te235 te236 tv235 ts236
def te237 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP 266391861850560953 60) (dP 266391861850565394 60)), (.Icc (dP (-1121723393588950333) 60) (dP (-1121723393588945889) 60)))
def ts237 := ckd1 te236 te237
theorem tv237 : TrigWitnessValid 237 te237 :=
  trigWitness_step 236 te236 te237 tv236 ts237
def te238 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP 252606531462882258 60) (dP 252606531462886755 60)), (.Icc (dP (-1124907967812127969) 60) (dP (-1124907967812123467) 60)))
def ts238 := ckd1 te237 te238
theorem tv238 : TrigWitnessValid 238 te238 :=
  trigWitness_step 237 te237 te238 tv237 ts238
def te239 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP 238783159460725099 60) (dP 238783159460729654 60)), (.Icc (dP (-1127923135033089795) 60) (dP (-1127923135033085235) 60)))
def ts239 := ckd1 te238 te239
theorem tv239 : TrigWitnessValid 239 te239 :=
  trigWitness_step 238 te238 te239 tv238 ts239
end EHP.TrigTable
end
section
open Inclusion
namespace EHP.TrigTable
def te240 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP 224923827593066642 60) (dP 224923827593071256 60)), (.Icc (dP (-1130768441178742991) 60) (dP (-1130768441178738373) 60)))
def ts240 := ckd1 te239 te240
theorem tv240 : TrigWitnessValid 240 te240 :=
  trigWitness_step 239 te239 te240 tv239 ts240
def te241 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP 211030623024307527 60) (dP 211030623024312201 60)), (.Icc (dP (-1133443457756447880) 60) (dP (-1133443457756443203) 60)))
def ts241 := ckd1 te240 te241
theorem tv241 : TrigWitnessValid 241 te241 :=
  trigWitness_step 240 te240 te241 tv240 ts241
def te242 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP 197105638019952587 60) (dP 197105638019957322 60)), (.Icc (dP (-1135947781918547345) 60) (dP (-1135947781918542607) 60)))
def ts242 := ckd1 te241 te242
theorem tv242 : TrigWitnessValid 242 te242 :=
  trigWitness_step 241 te241 te242 tv241 ts242
def te243 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP 183150969631523358 60) (dP 183150969631528154 60)), (.Icc (dP (-1138281036523034201) 60) (dP (-1138281036523029402) 60)))
def ts243 := ckd1 te242 te243
theorem tv243 : TrigWitnessValid 243 te243 :=
  trigWitness_step 242 te242 te243 tv242 ts243
def te244 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP 169168719380749834 60) (dP 169168719380754690 60)), (.Icc (dP (-1140442870190347398) 60) (dP (-1140442870190342537) 60)))
def ts244 := ckd1 te243 te244
theorem tv244 : TrigWitnessValid 244 te244 :=
  trigWitness_step 243 te243 te244 tv243 ts244
def te245 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP 155160992943089021 60) (dP 155160992943093939 60)), (.Icc (dP (-1142432957356288487) 60) (dP (-1142432957356283563) 60)))
def ts245 := ckd1 te244 te245
theorem tv245 : TrigWitnessValid 245 te245 :=
  trigWitness_step 244 te244 te245 tv244 ts245
def te246 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP 141129899830617964 60) (dP 141129899830622946 60)), (.Icc (dP (-1144250998321050393) 60) (dP (-1144250998321045407) 60)))
def ts246 := ckd1 te245 te246
theorem tv246 : TrigWitnessValid 246 te246 :=
  trigWitness_step 245 te245 te246 tv245 ts246
def te247 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP 127077553074348986 60) (dP 127077553074354031 60)), (.Icc (dP (-1145896719294351104) 60) (dP (-1145896719294346054) 60)))
def ts247 := ckd1 te246 te247
theorem tv247 : TrigWitnessValid 247 te247 :=
  trigWitness_step 246 te246 te247 tv246 ts247
def te248 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP 113006068906014986 60) (dP 113006068906020096 60)), (.Icc (dP (-1147369872436665478) 60) (dP (-1147369872436660363) 60)))
def ts248 := ckd1 te247 te248
theorem tv248 : TrigWitnessValid 248 te248 :=
  trigWitness_step 247 te247 te248 tv247 ts248
def te249 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP 98917566439372728 60) (dP 98917566439377904 60)), (.Icc (dP (-1148670235896548965) 60) (dP (-1148670235896543785) 60)))
def ts249 := ckd1 te248 te249
theorem tv249 : TrigWitnessValid 249 te249 :=
  trigWitness_step 248 te248 te249 tv248 ts249
def te250 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP 84814167351072105 60) (dP 84814167351077347 60)), (.Icc (dP (-1149797613844047620) 60) (dP (-1149797613844042374) 60)))
def ts250 := ckd1 te249 te250
theorem tv250 : TrigWitnessValid 250 te250 :=
  trigWitness_step 249 te249 te250 tv249 ts250
def te251 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP 70697995561139436 60) (dP 70697995561144744 60)), (.Icc (dP (-1150751836500189372) 60) (dP (-1150751836500184059) 60)))
def ts251 := ckd1 te250 te251
theorem tv251 : TrigWitnessValid 251 te251 :=
  trigWitness_step 250 te250 te251 tv250 ts251
def te252 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP 56571176913122923 60) (dP 56571176913128299 60)), (.Icc (dP (-1151532760162552113) 60) (dP (-1151532760162546731) 60)))
def ts252 := ckd1 te251 te252
theorem tv252 : TrigWitnessValid 252 te252 :=
  trigWitness_step 251 te251 te252 tv251 ts252
def te253 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP 42435838853948436 60) (dP 42435838853953880 60)), (.Icc (dP (-1152140267226904753) 60) (dP (-1152140267226899303) 60)))
def ts253 := ckd1 te252 te253
theorem tv253 : TrigWitnessValid 253 te253 :=
  trigWitness_step 252 te252 te253 tv252 ts253
def te254 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP 28294110113533826 60) (dP 28294110113539339 60)), (.Icc (dP (-1152574266204917988) 60) (dP (-1152574266204912468) 60)))
def ts254 := ckd1 te253 te254
theorem tv254 : TrigWitnessValid 254 te254 :=
  trigWitness_step 253 te253 te254 tv253 ts254
def te255 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP 14148120384210033 60) (dP 14148120384215616 60)), (.Icc (dP (-1152834691737942102) 60) (dP (-1152834691737936512) 60)))
def ts255 := ckd1 te254 te255
theorem tv255 : TrigWitnessValid 255 te255 :=
  trigWitness_step 254 te254 te255 tv254 ts255
end EHP.TrigTable
end
section
open Inclusion
namespace EHP.TrigTable
def te256 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP (-2746) 60) (dP 2907 60)), (.Icc (dP (-1152921504606849743) 60) (dP (-1152921504606844081) 60)))
def ts256 := ckd1 te255 te256
theorem tv256 : TrigWitnessValid 256 te256 :=
  trigWitness_step 255 te255 te256 tv255 ts256
def te257 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP (-14148120384215525) 60) (dP (-14148120384209801) 60)), (.Icc (dP (-1152834691737942175) 60) (dP (-1152834691737936442) 60)))
def ts257 := ckd1 te256 te257
theorem tv257 : TrigWitnessValid 257 te257 :=
  trigWitness_step 256 te256 te257 tv256 ts257
def te258 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP (-28294110113539319) 60) (dP (-28294110113533523) 60)), (.Icc (dP (-1152574266204918134) 60) (dP (-1152574266204912328) 60)))
def ts258 := ckd1 te257 te258
theorem tv258 : TrigWitnessValid 258 te258 :=
  trigWitness_step 257 te257 te258 tv257 ts258
def te259 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP (-42435838853953932) 60) (dP (-42435838853948062) 60)), (.Icc (dP (-1152140267226904973) 60) (dP (-1152140267226899093) 60)))
def ts259 := ckd1 te258 te259
theorem tv259 : TrigWitnessValid 259 te259 :=
  trigWitness_step 258 te258 te259 tv258 ts259
def te260 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP (-56571176913128423) 60) (dP (-56571176913122479) 60)), (.Icc (dP (-1151532760162552407) 60) (dP (-1151532760162546452) 60)))
def ts260 := ckd1 te259 te260
theorem tv260 : TrigWitnessValid 260 te260 :=
  trigWitness_step 259 te259 te260 tv259 ts260
def te261 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP (-70697995561144940) 60) (dP (-70697995561138921) 60)), (.Icc (dP (-1150751836500189740) 60) (dP (-1150751836500183710) 60)))
def ts261 := ckd1 te260 te261
theorem tv261 : TrigWitnessValid 261 te261 :=
  trigWitness_step 260 te260 te261 tv260 ts261
def te262 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP (-84814167351077615) 60) (dP (-84814167351071519) 60)), (.Icc (dP (-1149797613844048062) 60) (dP (-1149797613844041955) 60)))
def ts262 := ckd1 te261 te262
theorem tv262 : TrigWitnessValid 262 te262 :=
  trigWitness_step 261 te261 te262 tv261 ts262
def te263 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP (-98917566439378244) 60) (dP (-98917566439372071) 60)), (.Icc (dP (-1148670235896549480) 60) (dP (-1148670235896543296) 60)))
def ts263 := ckd1 te262 te263
theorem tv263 : TrigWitnessValid 263 te263 :=
  trigWitness_step 262 te262 te263 tv262 ts263
def te264 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP (-113006068906020509) 60) (dP (-113006068906014257) 60)), (.Icc (dP (-1147369872436666066) 60) (dP (-1147369872436659804) 60)))
def ts264 := ckd1 te263 te264
theorem tv264 : TrigWitnessValid 264 te264 :=
  trigWitness_step 263 te263 te264 tv263 ts264
def te265 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP (-127077553074354517) 60) (dP (-127077553074348185) 60)), (.Icc (dP (-1145896719294351766) 60) (dP (-1145896719294345425) 60)))
def ts265 := ckd1 te264 te265
theorem tv265 : TrigWitnessValid 265 te265 :=
  trigWitness_step 264 te264 te265 tv264 ts265
def te266 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP (-141129899830623505) 60) (dP (-141129899830617092) 60)), (.Icc (dP (-1144250998321051129) 60) (dP (-1144250998321044707) 60)))
def ts266 := ckd1 te265 te266
theorem tv266 : TrigWitnessValid 266 te266 :=
  trigWitness_step 265 te265 te266 tv265 ts266
def te267 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP (-155160992943094570) 60) (dP (-155160992943088077) 60)), (.Icc (dP (-1142432957356289297) 60) (dP (-1142432957356282793) 60)))
def ts267 := ckd1 te266 te267
theorem tv267 : TrigWitnessValid 267 te267 :=
  trigWitness_step 266 te266 te267 tv266 ts267
def te268 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP (-169168719380755393) 60) (dP (-169168719380748818) 60)), (.Icc (dP (-1140442870190348282) 60) (dP (-1140442870190341696) 60)))
def ts268 := ckd1 te267 te268
theorem tv268 : TrigWitnessValid 268 te268 :=
  trigWitness_step 267 te267 te268 tv267 ts268
def te269 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP (-183150969631528928) 60) (dP (-183150969631522271) 60)), (.Icc (dP (-1138281036523035159) 60) (dP (-1138281036523028490) 60)))
def ts269 := ckd1 te268 te269
theorem tv269 : TrigWitnessValid 269 te269 :=
  trigWitness_step 268 te268 te269 tv268 ts269
def te270 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP (-197105638019958168) 60) (dP (-197105638019951427) 60)), (.Icc (dP (-1135947781918548378) 60) (dP (-1135947781918541624) 60)))
def ts270 := ckd1 te269 te270
theorem tv270 : TrigWitnessValid 270 te270 :=
  trigWitness_step 269 te269 te270 tv269 ts270
def te271 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP (-211030623024313120) 60) (dP (-211030623024306293) 60)), (.Icc (dP (-1133443457756448988) 60) (dP (-1133443457756442148) 60)))
def ts271 := ckd1 te270 te271
theorem tv271 : TrigWitnessValid 271 te271 :=
  trigWitness_step 270 te270 te271 tv270 ts271
end EHP.TrigTable
end
section
open Inclusion
namespace EHP.TrigTable
def te272 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP (-224923827593072248) 60) (dP (-224923827593065334) 60)), (.Icc (dP (-1130768441178744173) 60) (dP (-1130768441178737246) 60)))
def ts272 := ckd1 te271 te272
theorem tv272 : TrigWitnessValid 272 te272 :=
  trigWitness_step 271 te271 te272 tv271 ts272
def te273 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP (-238783159460730720) 60) (dP (-238783159460723718) 60)), (.Icc (dP (-1127923135033091051) 60) (dP (-1127923135033084037) 60)))
def ts273 := ckd1 te272 te273
theorem tv273 : TrigWitnessValid 273 te273 :=
  trigWitness_step 272 te272 te273 tv272 ts273
def te274 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP (-252606531462887896) 60) (dP (-252606531462880805) 60)), (.Icc (dP (-1124907967812129299) 60) (dP (-1124907967812122197) 60)))
def ts274 := ckd1 te273 te274
theorem tv274 : TrigWitnessValid 274 te274 :=
  trigWitness_step 273 te273 te274 tv273 ts274
def te275 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP (-266391861850566608) 60) (dP (-266391861850559428) 60)), (.Icc (dP (-1121723393588951738) 60) (dP (-1121723393588944547) 60)))
def ts275 := ckd1 te274 te275
theorem tv275 : TrigWitnessValid 275 te275 :=
  trigWitness_step 274 te274 te275 tv274 ts275
def te276 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP (-280137074603716902) 60) (dP (-280137074603709632) 60)), (.Icc (dP (-1118369891948722593) 60) (dP (-1118369891948715312) 60)))
def ts276 := ckd1 te275 te276
theorem tv276 : TrigWitnessValid 276 te276 :=
  trigWitness_step 275 te275 te276 tv275 ts276
def te277 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP (-293840099743857021) 60) (dP (-293840099743849659) 60)), (.Icc (dP (-1114847967916453735) 60) (dP (-1114847967916446362) 60)))
def ts277 := ckd1 te276 te277
theorem tv277 : TrigWitnessValid 277 te277 :=
  trigWitness_step 276 te276 te277 tv276 ts277
def te278 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP (-307498873645804547) 60) (dP (-307498873645797092) 60)), (.Icc (dP (-1111158151880949769) 60) (dP (-1111158151880942303) 60)))
def ts278 := ckd1 te277 te278
theorem tv278 : TrigWitnessValid 278 te278 :=
  trigWitness_step 277 te277 te278 tv277 ts278
def te279 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP (-321111339348450765) 60) (dP (-321111339348443217) 60)), (.Icc (dP (-1107300999514933431) 60) (dP (-1107300999514925871) 60)))
def ts279 := ckd1 te278 te279
theorem tv279 : TrigWitnessValid 279 te279 :=
  trigWitness_step 278 te278 te279 tv278 ts279
def te280 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP (-334675446864531442) 60) (dP (-334675446864523798) 60)), (.Icc (dP (-1103277091691363322) 60) (dP (-1103277091691355666) 60)))
def ts280 := ckd1 te279 te280
theorem tv280 : TrigWitnessValid 280 te280 :=
  trigWitness_step 279 te279 te280 tv279 ts280
def te281 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP (-348189153489347363) 60) (dP (-348189153489339623) 60)), (.Icc (dP (-1099087034395956575) 60) (dP (-1099087034395948823) 60)))
def ts281 := ckd1 te280 te281
theorem tv281 : TrigWitnessValid 281 te281 :=
  trigWitness_step 280 te280 te281 tv280 ts281
def te282 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP (-361650424108388152) 60) (dP (-361650424108380314) 60)), (.Icc (dP (-1094731458635929638) 60) (dP (-1094731458635921787) 60)))
def ts282 := ckd1 te281 te282
theorem tv282 : TrigWitnessValid 282 te282 :=
  trigWitness_step 281 te281 te282 tv281 ts282
def te283 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP (-375057231503813025) 60) (dP (-375057231503805088) 60)), (.Icc (dP (-1090211020344970902) 60) (dP (-1090211020344962953) 60)))
def ts283 := ckd1 te282 te283
theorem tv283 : TrigWitnessValid 283 te283 :=
  trigWitness_step 282 te282 te283 tv282 ts283
def te284 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP (-388407556659742344) 60) (dP (-388407556659734308) 60)), (.Icc (dP (-1085526400284459508) 60) (dP (-1085526400284451459) 60)))
def ts284 := ckd1 te283 te284
theorem tv284 : TrigWitnessValid 284 te284 :=
  trigWitness_step 283 te283 te284 tv283 ts284
def te285 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP (-401699389066313982) 60) (dP (-401699389066305845) 60)), (.Icc (dP (-1080678303940945182) 60) (dP (-1080678303940937032) 60)))
def ts285 := ckd1 te284 te285
theorem tv285 : TrigWitnessValid 285 te285 :=
  trigWitness_step 284 te284 te285 tv284 ts285
def te286 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP (-414930727022458712) 60) (dP (-414930727022450472) 60)), (.Icc (dP (-1075667461419904557) 60) (dP (-1075667461419896304) 60)))
def ts286 := ckd1 te285 te286
theorem tv286 : TrigWitnessValid 286 te286 :=
  trigWitness_step 285 te285 te286 tv285 ts286
def te287 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP (-428099577937349024) 60) (dP (-428099577937340680) 60)), (.Icc (dP (-1070494627335789974) 60) (dP (-1070494627335781618) 60)))
def ts287 := ckd1 te286 te287
theorem tv287 : TrigWitnessValid 287 te287 :=
  trigWitness_step 286 te286 te287 tv286 ts287
end EHP.TrigTable
end
section
open Inclusion
namespace EHP.TrigTable
def te288 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP (-441203958630475976) 60) (dP (-441203958630467526) 60)), (.Icc (dP (-1065160580698387323) 60) (dP (-1065160580698378861) 60)))
def ts288 := ckd1 te287 te288
theorem tv288 : TrigWitnessValid 288 te288 :=
  trigWitness_step 287 te287 te288 tv287 ts288
def te289 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP (-454241895630308884) 60) (dP (-454241895630300327) 60)), (.Icc (dP (-1059666124795500030) 60) (dP (-1059666124795491462) 60)))
def ts289 := ckd1 te288 te289
theorem tv289 : TrigWitnessValid 289 te289 :=
  trigWitness_step 288 te288 te289 tv288 ts289
def te290 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP (-467211425471492873) 60) (dP (-467211425471484208) 60)), (.Icc (dP (-1054012087071976874) 60) (dP (-1054012087071968198) 60)))
def ts290 := ckd1 te289 te290
theorem tv290 : TrigWitnessValid 290 te290 :=
  trigWitness_step 289 te289 te290 tv289 ts290
def te291 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP (-480110594990539542) 60) (dP (-480110594990530768) 60)), (.Icc (dP (-1048199319005101831) 60) (dP (-1048199319005093047) 60)))
def ts291 := ckd1 te290 te291
theorem tv291 : TrigWitnessValid 291 te291 :=
  trigWitness_step 290 te290 te291 tv290 ts291
def te292 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP (-492937461619966197) 60) (dP (-492937461619957312) 60)), (.Icc (dP (-1042228695976364732) 60) (dP (-1042228695976355838) 60)))
def ts292 := ckd1 te291 te292
theorem tv292 : TrigWitnessValid 292 te292 :=
  trigWitness_step 291 te291 te292 tv291 ts292
def te293 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP (-505690093680839370) 60) (dP (-505690093680830373) 60)), (.Icc (dP (-1036101117139632027) 60) (dP (-1036101117139623022) 60)))
def ts293 := ckd1 te292 te293
theorem tv293 : TrigWitnessValid 293 te293 :=
  trigWitness_step 292 te292 te293 tv292 ts293
def te294 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP (-518366570673678560) 60) (dP (-518366570673669450) 60)), (.Icc (dP (-1029817505285737522) 60) (dP (-1029817505285728404) 60)))
def ts294 := ckd1 te293 te294
theorem tv294 : TrigWitnessValid 294 te294 :=
  trigWitness_step 293 te293 te294 tv293 ts294
def te295 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP (-530964983567676392) 60) (dP (-530964983567667168) 60)), (.Icc (dP (-1023378806703513472) 60) (dP (-1023378806703504239) 60)))
def ts295 := ckd1 te294 te295
theorem tv295 : TrigWitnessValid 295 te295 :=
  trigWitness_step 294 te294 te295 tv294 ts295
def te296 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP (-543483435088191636) 60) (dP (-543483435088182296) 60)), (.Icc (dP (-1016785991037282966) 60) (dP (-1016785991037273617) 60)))
def ts296 := ckd1 te295 te296
theorem tv296 : TrigWitnessValid 296 te296 :=
  trigWitness_step 295 te295 te296 tv295 ts296
def te297 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP (-555920040002471785) 60) (dP (-555920040002462328) 60)), (.Icc (dP (-1010040051140835056) 60) (dP (-1010040051140825589) 60)))
def ts297 := ckd1 te296 te297
theorem tv297 : TrigWitnessValid 297 te297 :=
  trigWitness_step 296 te296 te297 tv296 ts297
def te298 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP (-568272925403562176) 60) (dP (-568272925403552600) 60)), (.Icc (dP (-1003142002927904630) 60) (dP (-1003142002927895044) 60)))
def ts298 := ckd1 te297 te298
theorem tv298 : TrigWitnessValid 298 te298 :=
  trigWitness_step 297 te297 te298 tv297 ts298
def te299 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP (-580540230992358890) 60) (dP (-580540230992349193) 60)), (.Icc (dP (-996092885219179540) 60) (dP (-996092885219169834) 60)))
def ts299 := ckd1 te298 te299
theorem tv299 : TrigWitnessValid 299 te299 :=
  trigWitness_step 298 te298 te299 tv298 ts299
def te300 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP (-592720109357762949) 60) (dP (-592720109357753130) 60)), (.Icc (dP (-988893759585858027) 60) (dP (-988893759585848199) 60)))
def ts300 := ckd1 te299 te300
theorem tv300 : TrigWitnessValid 300 te300 :=
  trigWitness_step 299 te299 te300 tv299 ts300
def te301 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP (-604810726254893638) 60) (dP (-604810726254883695) 60)), (.Icc (dP (-981545710189780004) 60) (dP (-981545710189770053) 60)))
def ts301 := ckd1 te300 te301
theorem tv301 : TrigWitnessValid 301 te301 :=
  trigWitness_step 300 te300 te301 tv300 ts301
def te302 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP (-616810260881319032) 60) (dP (-616810260881308964) 60)), (.Icc (dP (-974049843620156271) 60) (dP (-974049843620146195) 60)))
def ts302 := ckd1 te301 te302
theorem tv302 : TrigWitnessValid 302 te302 :=
  trigWitness_step 301 te301 te302 tv301 ts302
def te303 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP (-628716906151262148) 60) (dP (-628716906151251955) 60)), (.Icc (dP (-966407288726920248) 60) (dP (-966407288726910046) 60)))
def ts303 := ckd1 te302 te303
theorem tv303 : TrigWitnessValid 303 te303 :=
  trigWitness_step 302 te302 te303 tv302 ts303
end EHP.TrigTable
end
section
open Inclusion
namespace EHP.TrigTable
def te304 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP (-640528868967741417) 60) (dP (-640528868967731097) 60)), (.Icc (dP (-958619196450727332) 60) (dP (-958619196450717002) 60)))
def ts304 := ckd1 te303 te304
theorem tv304 : TrigWitnessValid 304 te304 :=
  trigWitness_step 303 te303 te304 tv303 ts304
def te305 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP (-652244370492604491) 60) (dP (-652244370492594043) 60)), (.Icc (dP (-950686739649627462) 60) (dP (-950686739649617003) 60)))
def ts305 := ckd1 te304 te305
theorem tv305 : TrigWitnessValid 305 te305 :=
  trigWitness_step 304 te304 te305 tv304 ts305
def te306 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP (-663861646414414728) 60) (dP (-663861646414404149) 60)), (.Icc (dP (-942611112922437014) 60) (dP (-942611112922426424) 60)))
def ts306 := ckd1 te305 te306
theorem tv306 : TrigWitnessValid 306 te306 :=
  trigWitness_step 305 te305 te306 tv305 ts306
def te307 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP (-675378947214150001) 60) (dP (-675378947214139289) 60)), (.Icc (dP (-934393532428836614) 60) (dP (-934393532428825892) 60)))
def ts307 := ckd1 te306 te307
theorem tv307 : TrigWitnessValid 307 te307 :=
  trigWitness_step 306 te306 te307 tv306 ts307
def te308 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP (-686794538428673832) 60) (dP (-686794538428662986) 60)), (.Icc (dP (-926035235706221962) 60) (dP (-926035235706211106) 60)))
def ts308 := ckd1 te307 te308
theorem tv308 : TrigWitnessValid 308 te308 :=
  trigWitness_step 307 te307 te308 tv307 ts308
def te309 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP (-698106700911939159) 60) (dP (-698106700911928177) 60)), (.Icc (dP (-917537481483335251) 60) (dP (-917537481483324259) 60)))
def ts309 := ckd1 te308 te309
theorem tv309 : TrigWitnessValid 309 te309 :=
  trigWitness_step 308 te308 te309 tv308 ts309
def te310 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP (-709313731093885406) 60) (dP (-709313731093874286) 60)), (.Icc (dP (-908901549490705252) 60) (dP (-908901549490694122) 60)))
def ts310 := ckd1 te309 te310
theorem tv310 : TrigWitnessValid 310 te310 :=
  trigWitness_step 309 te309 te310 tv309 ts310
def te311 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP (-720413941236989867) 60) (dP (-720413941236978609) 60)), (.Icc (dP (-900128740267924600) 60) (dP (-900128740267913331) 60)))
def ts311 := ckd1 te310 te311
theorem tv311 : TrigWitnessValid 311 te311 :=
  trigWitness_step 310 te310 te311 tv310 ts311
def te312 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP (-731405659690434775) 60) (dP (-731405659690423376) 60)), (.Icc (dP (-891220374967793318) 60) (dP (-891220374967781908) 60)))
def ts312 := ckd1 te311 te312
theorem tv312 : TrigWitnessValid 312 te312 :=
  trigWitness_step 311 te311 te312 tv311 ts312
def te313 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP (-742287231141851757) 60) (dP (-742287231141840215) 60)), (.Icc (dP (-882177795157358062) 60) (dP (-882177795157346510) 60)))
def ts313 := ckd1 te312 te313
theorem tv313 : TrigWitnessValid 313 te313 :=
  trigWitness_step 312 te312 te313 tv312 ts313
def te314 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP (-753057016866605796) 60) (dP (-753057016866594109) 60)), (.Icc (dP (-873002362615877063) 60) (dP (-873002362615865366) 60)))
def ts314 := ckd1 te313 te314
theorem tv314 : TrigWitnessValid 314 te314 :=
  trigWitness_step 313 te313 te314 tv313 ts314
def te315 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP (-763713394974581129) 60) (dP (-763713394974569296) 60)), (.Icc (dP (-863695459129741173) 60) (dP (-863695459129729330) 60)))
def ts315 := ckd1 te314 te315
theorem tv315 : TrigWitnessValid 315 te315 :=
  trigWitness_step 314 te314 te315 tv314 ts315
def te316 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP (-774254760654431934) 60) (dP (-774254760654419953) 60)), (.Icc (dP (-854258486284381923) 60) (dP (-854258486284369932) 60)))
def ts316 := ckd1 te315 te316
theorem tv316 : TrigWitnessValid 316 te316 :=
  trigWitness_step 315 te315 te316 tv315 ts316
def te317 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP (-784679526415261016) 60) (dP (-784679526415248886) 60)), (.Icc (dP (-844692865253197910) 60) (dP (-844692865253185769) 60)))
def ts317 := ckd1 te316 te317
theorem tv317 : TrigWitnessValid 317 te317 :=
  trigWitness_step 316 te316 te317 tv316 ts317
def te318 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP (-794986122325690096) 60) (dP (-794986122325677815) 60)), (.Icc (dP (-835000036583531311) 60) (dP (-835000036583519019) 60)))
def ts318 := ckd1 te317 te318
theorem tv318 : TrigWitnessValid 318 te318 :=
  trigWitness_step 317 te317 te318 tv317 ts318
def te319 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP (-805172996250285703) 60) (dP (-805172996250273268) 60)), (.Icc (dP (-825181459979726752) 60) (dP (-825181459979714307) 60)))
def ts319 := ckd1 te318 te319
theorem tv319 : TrigWitnessValid 319 te319 :=
  trigWitness_step 318 te318 te319 tv318 ts319
end EHP.TrigTable
end
section
open Inclusion
namespace EHP.TrigTable
def te320 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP (-815238614083305060) 60) (dP (-815238614083292470) 60)), (.Icc (dP (-815238614083305203) 60) (dP (-815238614083292603) 60)))
def ts320 := ckd1 te319 te320
theorem tv320 : TrigWitnessValid 320 te320 :=
  trigWitness_step 319 te319 te320 tv319 ts320
def te321 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP (-825181459979726766) 60) (dP (-825181459979714020) 60)), (.Icc (dP (-805172996250286003) 60) (dP (-805172996250273247) 60)))
def ts321 := ckd1 te320 te321
theorem tv321 : TrigWitnessValid 321 te321 :=
  trigWitness_step 320 te320 te321 tv320 ts321
def te322 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP (-835000036583531483) 60) (dP (-835000036583518578) 60)), (.Icc (dP (-794986122325690553) 60) (dP (-794986122325677638) 60)))
def ts322 := ckd1 te321 te322
theorem tv322 : TrigWitnessValid 322 te322 :=
  trigWitness_step 321 te321 te322 tv321 ts322
def te323 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP (-844692865253198240) 60) (dP (-844692865253185174) 60)), (.Icc (dP (-784679526415261630) 60) (dP (-784679526415248554) 60)))
def ts323 := ckd1 te322 te323
theorem tv323 : TrigWitnessValid 323 te323 :=
  trigWitness_step 322 te322 te323 tv322 ts323
def te324 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP (-854258486284382411) 60) (dP (-854258486284369182) 60)), (.Icc (dP (-774254760654432706) 60) (dP (-774254760654419467) 60)))
def ts324 := ckd1 te323 te324
theorem tv324 : TrigWitnessValid 324 te324 :=
  trigWitness_step 323 te323 te324 tv323 ts324
def te325 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP (-863695459129741818) 60) (dP (-863695459129728425) 60)), (.Icc (dP (-763713394974582058) 60) (dP (-763713394974568655) 60)))
def ts325 := ckd1 te324 te325
theorem tv325 : TrigWitnessValid 325 te325 :=
  trigWitness_step 324 te324 te325 tv324 ts325
def te326 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP (-873002362615877866) 60) (dP (-873002362615864306) 60)), (.Icc (dP (-753057016866606883) 60) (dP (-753057016866593313) 60)))
def ts326 := ckd1 te325 te326
theorem tv326 : TrigWitnessValid 326 te326 :=
  trigWitness_step 325 te325 te326 tv325 ts326
def te327 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP (-882177795157359024) 60) (dP (-882177795157345295) 60)), (.Icc (dP (-742287231141853002) 60) (dP (-742287231141839263) 60)))
def ts327 := ckd1 te326 te327
theorem tv327 : TrigWitnessValid 327 te327 :=
  trigWitness_step 326 te326 te327 tv326 ts327
def te328 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP (-891220374967794438) 60) (dP (-891220374967780538) 60)), (.Icc (dP (-731405659690436178) 60) (dP (-731405659690422268) 60)))
def ts328 := ckd1 te327 te328
theorem tv328 : TrigWitnessValid 328 te328 :=
  trigWitness_step 327 te327 te328 tv327 ts328
def te329 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP (-900128740267925878) 60) (dP (-900128740267911805) 60)), (.Icc (dP (-720413941236991429) 60) (dP (-720413941236977345) 60)))
def ts329 := ckd1 te328 te329
theorem tv329 : TrigWitnessValid 329 te329 :=
  trigWitness_step 328 te328 te329 tv328 ts329
def te330 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP (-908901549490706689) 60) (dP (-908901549490692441) 60)), (.Icc (dP (-709313731093887125) 60) (dP (-709313731093872867) 60)))
def ts330 := ckd1 te329 te330
theorem tv330 : TrigWitnessValid 330 te330 :=
  trigWitness_step 329 te329 te330 tv329 ts330
def te331 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP (-917537481483336847) 60) (dP (-917537481483322422) 60)), (.Icc (dP (-698106700911941037) 60) (dP (-698106700911926602) 60)))
def ts331 := ckd1 te330 te331
theorem tv331 : TrigWitnessValid 331 te331 :=
  trigWitness_step 330 te330 te331 tv330 ts331
def te332 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP (-926035235706223718) 60) (dP (-926035235706209113) 60)), (.Icc (dP (-686794538428675868) 60) (dP (-686794538428661254) 60)))
def ts332 := ckd1 te331 te332
theorem tv332 : TrigWitnessValid 332 te332 :=
  trigWitness_step 331 te331 te332 tv331 ts332
def te333 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP (-934393532428838531) 60) (dP (-934393532428823744) 60)), (.Icc (dP (-675378947214152195) 60) (dP (-675378947214137400) 60)))
def ts333 := ckd1 te332 te333
theorem tv333 : TrigWitnessValid 333 te333 :=
  trigWitness_step 332 te332 te333 tv332 ts333
def te334 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP (-942611112922439090) 60) (dP (-942611112922424120) 60)), (.Icc (dP (-663861646414417081) 60) (dP (-663861646414402102) 60)))
def ts334 := ckd1 te333 te334
theorem tv334 : TrigWitnessValid 334 te334 :=
  trigWitness_step 333 te333 te334 tv333 ts334
def te335 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP (-950686739649629698) 60) (dP (-950686739649614542) 60)), (.Icc (dP (-652244370492607004) 60) (dP (-652244370492591839) 60)))
def ts335 := ckd1 te334 te335
theorem tv335 : TrigWitnessValid 335 te335 :=
  trigWitness_step 334 te334 te335 tv334 ts335
end EHP.TrigTable
end
section
open Inclusion
namespace EHP.TrigTable
def te336 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP (-958619196450729729) 60) (dP (-958619196450714384) 60)), (.Icc (dP (-640528868967744090) 60) (dP (-640528868967728736) 60)))
def ts336 := ckd1 te335 te336
theorem tv336 : TrigWitnessValid 336 te336 :=
  trigWitness_step 335 te335 te336 tv335 ts336
def te337 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP (-966407288726922806) 60) (dP (-966407288726907270) 60)), (.Icc (dP (-628716906151264981) 60) (dP (-628716906151249436) 60)))
def ts337 := ckd1 te336 te337
theorem tv337 : TrigWitnessValid 337 te337 :=
  trigWitness_step 336 te336 te337 tv336 ts337
def te338 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP (-974049843620158990) 60) (dP (-974049843620143260) 60)), (.Icc (dP (-616810260881322025) 60) (dP (-616810260881306287) 60)))
def ts338 := ckd1 te337 te338
theorem tv338 : TrigWitnessValid 338 te338 :=
  trigWitness_step 337 te337 te338 tv337 ts338
def te339 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP (-981545710189782884) 60) (dP (-981545710189766960) 60)), (.Icc (dP (-604810726254896792) 60) (dP (-604810726254880859) 60)))
def ts339 := ckd1 te338 te339
theorem tv339 : TrigWitnessValid 339 te339 :=
  trigWitness_step 338 te338 te339 tv338 ts339
def te340 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP (-988893759585861069) 60) (dP (-988893759585844947) 60)), (.Icc (dP (-592720109357766265) 60) (dP (-592720109357750135) 60)))
def ts340 := ckd1 te339 te340
theorem tv340 : TrigWitnessValid 340 te340 :=
  trigWitness_step 339 te339 te340 tv339 ts340
def te341 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP (-996092885219182745) 60) (dP (-996092885219166422) 60)), (.Icc (dP (-580540230992362368) 60) (dP (-580540230992346038) 60)))
def ts341 := ckd1 te340 te341
theorem tv341 : TrigWitnessValid 341 te341 :=
  trigWitness_step 340 te340 te341 tv340 ts341
def te342 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP (-1003142002927907998) 60) (dP (-1003142002927891473) 60)), (.Icc (dP (-568272925403565817) 60) (dP (-568272925403549284) 60)))
def ts342 := ckd1 te341 te342
theorem tv342 : TrigWitnessValid 342 te342 :=
  trigWitness_step 341 te341 te342 tv341 ts342
def te343 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP (-1010040051140838588) 60) (dP (-1010040051140821858) 60)), (.Icc (dP (-555920040002475589) 60) (dP (-555920040002458850) 60)))
def ts343 := ckd1 te342 te343
theorem tv343 : TrigWitnessValid 343 te343 :=
  trigWitness_step 342 te342 te343 tv342 ts343
def te344 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP (-1016785991037286663) 60) (dP (-1016785991037269725) 60)), (.Icc (dP (-543483435088195604) 60) (dP (-543483435088178657) 60)))
def ts344 := ckd1 te343 te344
theorem tv344 : TrigWitnessValid 344 te344 :=
  trigWitness_step 343 te343 te344 tv343 ts344
def te345 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP (-1023378806703517334) 60) (dP (-1023378806703500186) 60)), (.Icc (dP (-530964983567680524) 60) (dP (-530964983567663367) 60)))
def ts345 := ckd1 te344 te345
theorem tv345 : TrigWitnessValid 345 te345 :=
  trigWitness_step 344 te344 te345 tv344 ts345
def te346 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP (-1029817505285741550) 60) (dP (-1029817505285724189) 60)), (.Icc (dP (-518366570673682856) 60) (dP (-518366570673665487) 60)))
def ts346 := ckd1 te345 te346
theorem tv346 : TrigWitnessValid 346 te346 :=
  trigWitness_step 345 te345 te346 tv345 ts346
def te347 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP (-1036101117139636221) 60) (dP (-1036101117139618645) 60)), (.Icc (dP (-505690093680843831) 60) (dP (-505690093680826248) 60)))
def ts347 := ckd1 te346 te347
theorem tv347 : TrigWitnessValid 347 te347 :=
  trigWitness_step 346 te346 te347 tv346 ts347
def te348 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP (-1042228695976369093) 60) (dP (-1042228695976351299) 60)), (.Icc (dP (-492937461619970824) 60) (dP (-492937461619953024) 60)))
def ts348 := ckd1 te347 te348
theorem tv348 : TrigWitnessValid 348 te348 :=
  trigWitness_step 347 te347 te348 tv347 ts348
def te349 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP (-1048199319005106359) 60) (dP (-1048199319005088344) 60)), (.Icc (dP (-480110594990544335) 60) (dP (-480110594990526315) 60)))
def ts349 := ckd1 te348 te349
theorem tv349 : TrigWitnessValid 349 te349 :=
  trigWitness_step 348 te348 te349 tv348 ts349
def te350 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP (-1054012087071981570) 60) (dP (-1054012087071963331) 60)), (.Icc (dP (-467211425471497832) 60) (dP (-467211425471479589) 60)))
def ts350 := ckd1 te349 te350
theorem tv350 : TrigWitnessValid 350 te350 :=
  trigWitness_step 349 te349 te350 tv349 ts350
def te351 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP (-1059666124795504895) 60) (dP (-1059666124795486430) 60)), (.Icc (dP (-454241895630314010) 60) (dP (-454241895630295541) 60)))
def ts351 := ckd1 te350 te351
theorem tv351 : TrigWitnessValid 351 te351 :=
  trigWitness_step 350 te350 te351 tv350 ts351
end EHP.TrigTable
end
section
open Inclusion
namespace EHP.TrigTable
def te352 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP (-1065160580698392357) 60) (dP (-1065160580698373663) 60)), (.Icc (dP (-441203958630481271) 60) (dP (-441203958630462574) 60)))
def ts352 := ckd1 te351 te352
theorem tv352 : TrigWitnessValid 352 te352 :=
  trigWitness_step 351 te351 te352 tv351 ts352
def te353 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP (-1070494627335795178) 60) (dP (-1070494627335776252) 60)), (.Icc (dP (-428099577937354488) 60) (dP (-428099577937335560) 60)))
def ts353 := ckd1 te352 te353
theorem tv353 : TrigWitnessValid 353 te353 :=
  trigWitness_step 352 te352 te353 tv352 ts353
def te354 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP (-1075667461419909931) 60) (dP (-1075667461419890771) 60)), (.Icc (dP (-414930727022464346) 60) (dP (-414930727022445184) 60)))
def ts354 := ckd1 te353 te354
theorem tv354 : TrigWitnessValid 354 te354 :=
  trigWitness_step 353 te353 te354 tv353 ts354
def te355 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP (-1080678303940950727) 60) (dP (-1080678303940931331) 60)), (.Icc (dP (-401699389066319786) 60) (dP (-401699389066300388) 60)))
def ts355 := ckd1 te354 te355
theorem tv355 : TrigWitnessValid 355 te355 :=
  trigWitness_step 354 te354 te355 tv354 ts355
def te356 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP (-1085526400284465225) 60) (dP (-1085526400284445590) 60)), (.Icc (dP (-388407556659748319) 60) (dP (-388407556659728681) 60)))
def ts356 := ckd1 te355 te356
theorem tv356 : TrigWitnessValid 356 te356 :=
  trigWitness_step 355 te355 te356 tv355 ts356
def te357 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP (-1090211020344976793) 60) (dP (-1090211020344956914) 60)), (.Icc (dP (-375057231503819172) 60) (dP (-375057231503799291) 60)))
def ts357 := ckd1 te356 te357
theorem tv357 : TrigWitnessValid 357 te357 :=
  trigWitness_step 356 te356 te357 tv356 ts357
def te358 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP (-1094731458635935703) 60) (dP (-1094731458635915578) 60)), (.Icc (dP (-361650424108394472) 60) (dP (-361650424108374345) 60)))
def ts358 := ckd1 te357 te358
theorem tv358 : TrigWitnessValid 358 te358 :=
  trigWitness_step 357 te357 te358 tv357 ts358
def te359 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP (-1099087034395962816) 60) (dP (-1099087034395942442) 60)), (.Icc (dP (-348189153489353858) 60) (dP (-348189153489333482) 60)))
def ts359 := ckd1 te358 te359
theorem tv359 : TrigWitnessValid 359 te359 :=
  trigWitness_step 358 te358 te359 tv358 ts359
def te360 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP (-1103277091691369738) 60) (dP (-1103277091691349113) 60)), (.Icc (dP (-334675446864538111) 60) (dP (-334675446864517483) 60)))
def ts360 := ckd1 te359 te360
theorem tv360 : TrigWitnessValid 360 te360 :=
  trigWitness_step 359 te359 te360 tv359 ts360
def te361 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP (-1107300999514940024) 60) (dP (-1107300999514919144) 60)), (.Icc (dP (-321111339348457610) 60) (dP (-321111339348436727) 60)))
def ts361 := ckd1 te360 te361
theorem tv361 : TrigWitnessValid 361 te361 :=
  trigWitness_step 360 te360 te361 tv360 ts361
def te362 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP (-1111158151880956540) 60) (dP (-1111158151880935402) 60)), (.Icc (dP (-307498873645811569) 60) (dP (-307498873645790428) 60)))
def ts362 := ckd1 te361 te362
theorem tv362 : TrigWitnessValid 362 te362 :=
  trigWitness_step 361 te361 te362 tv361 ts362
def te363 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP (-1114847967916460685) 60) (dP (-1114847967916439286) 60)), (.Icc (dP (-293840099743864221) 60) (dP (-293840099743842819) 60)))
def ts363 := ckd1 te362 te363
theorem tv363 : TrigWitnessValid 363 te363 :=
  trigWitness_step 362 te362 te363 tv362 ts363
def te364 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP (-1118369891948729722) 60) (dP (-1118369891948708059) 60)), (.Icc (dP (-280137074603724281) 60) (dP (-280137074603702614) 60)))
def ts364 := ckd1 te363 te364
theorem tv364 : TrigWitnessValid 364 te364 :=
  trigWitness_step 363 te363 te364 tv363 ts364
def te365 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP (-1121723393588959047) 60) (dP (-1121723393588937117) 60)), (.Icc (dP (-266391861850574166) 60) (dP (-266391861850552232) 60)))
def ts365 := ckd1 te364 te365
theorem tv365 : TrigWitnessValid 365 te365 :=
  trigWitness_step 364 te364 te365 tv364 ts365
def te366 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP (-1124907967812136790) 60) (dP (-1124907967812114589) 60)), (.Icc (dP (-252606531462895635) 60) (dP (-252606531462873430) 60)))
def ts366 := ckd1 te365 te366
theorem tv366 : TrigWitnessValid 366 te366 :=
  trigWitness_step 365 te365 te366 tv365 ts366
def te367 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP (-1127923135033098724) 60) (dP (-1127923135033076250) 60)), (.Icc (dP (-238783159460738642) 60) (dP (-238783159460716162) 60)))
def ts367 := ckd1 te366 te367
theorem tv367 : TrigWitnessValid 367 te367 :=
  trigWitness_step 366 te366 te367 tv366 ts367
end EHP.TrigTable
end
section
open Inclusion
namespace EHP.TrigTable
def te368 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP (-1130768441178752030) 60) (dP (-1130768441178729279) 60)), (.Icc (dP (-224923827593080353) 60) (dP (-224923827593057596) 60)))
def ts368 := ckd1 te367 te368
theorem tv368 : TrigWitnessValid 368 te368 :=
  trigWitness_step 367 te367 te368 tv367 ts368
def te369 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP (-1133443457756457030) 60) (dP (-1133443457756433999) 60)), (.Icc (dP (-211030623024321409) 60) (dP (-211030623024298372) 60)))
def ts369 := ckd1 te368 te369
theorem tv369 : TrigWitnessValid 369 te369 :=
  trigWitness_step 368 te368 te369 tv368 ts369
def te370 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP (-1135947781918556607) 60) (dP (-1135947781918533292) 60)), (.Icc (dP (-197105638019966642) 60) (dP (-197105638019943321) 60)))
def ts370 := ckd1 te369 te370
theorem tv370 : TrigWitnessValid 370 te370 :=
  trigWitness_step 369 te369 te370 tv369 ts370
def te371 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP (-1138281036523043576) 60) (dP (-1138281036523019974) 60)), (.Icc (dP (-183150969631537588) 60) (dP (-183150969631513980) 60)))
def ts371 := ckd1 te370 te371
theorem tv371 : TrigWitnessValid 371 te371 :=
  trigWitness_step 370 te370 te371 tv370 ts371
def te372 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP (-1140442870190356888) 60) (dP (-1140442870190332995) 60)), (.Icc (dP (-169168719380764240) 60) (dP (-169168719380740341) 60)))
def ts372 := ckd1 te371 te372
theorem tv372 : TrigWitnessValid 372 te372 :=
  trigWitness_step 371 te371 te372 tv371 ts372
def te373 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP (-1142432957356298093) 60) (dP (-1142432957356273906) 60)), (.Icc (dP (-155160992943103606) 60) (dP (-155160992943079412) 60)))
def ts373 := ckd1 te372 te373
theorem tv373 : TrigWitnessValid 373 te373 :=
  trigWitness_step 372 te372 te373 tv372 ts373
def te374 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP (-1144250998321060117) 60) (dP (-1144250998321035632) 60)), (.Icc (dP (-141129899830632730) 60) (dP (-141129899830608239) 60)))
def ts374 := ckd1 te373 te374
theorem tv374 : TrigWitnessValid 374 te374 :=
  trigWitness_step 373 te373 te374 tv373 ts374
def te375 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP (-1145896719294360947) 60) (dP (-1145896719294336161) 60)), (.Icc (dP (-127077553074363935) 60) (dP (-127077553074339141) 60)))
def ts375 := ckd1 te374 te375
theorem tv375 : TrigWitnessValid 375 te375 :=
  trigWitness_step 374 te374 te375 tv374 ts375
def te376 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP (-1147369872436675441) 60) (dP (-1147369872436650350) 60)), (.Icc (dP (-113006068906030120) 60) (dP (-113006068906005021) 60)))
def ts376 := ckd1 te375 te376
theorem tv376 : TrigWitnessValid 376 te376 :=
  trigWitness_step 375 te375 te376 tv375 ts376
def te377 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP (-1148670235896559050) 60) (dP (-1148670235896533650) 60)), (.Icc (dP (-98917566439388050) 60) (dP (-98917566439362642) 60)))
def ts377 := ckd1 te376 te377
theorem tv377 : TrigWitnessValid 377 te377 :=
  trigWitness_step 376 te376 te377 tv376 ts377
def te378 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP (-1149797613844057829) 60) (dP (-1149797613844032116) 60)), (.Icc (dP (-84814167351087617) 60) (dP (-84814167351061896) 60)))
def ts378 := ckd1 te377 te378
theorem tv378 : TrigWitnessValid 378 te378 :=
  trigWitness_step 377 te377 te378 tv377 ts378
def te379 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP (-1150751836500199706) 60) (dP (-1150751836500173676) 60)), (.Icc (dP (-70697995561155139) 60) (dP (-70697995561129101) 60)))
def ts379 := ckd1 te378 te379
theorem tv379 : TrigWitnessValid 379 te379 :=
  trigWitness_step 378 te378 te379 tv378 ts379
def te380 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP (-1151532760162562573) 60) (dP (-1151532760162536223) 60)), (.Icc (dP (-56571176913138820) 60) (dP (-56571176913112462) 60)))
def ts380 := ckd1 te379 te380
theorem tv380 : TrigWitnessValid 380 te380 :=
  trigWitness_step 379 te379 te380 tv379 ts380
def te381 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP (-1152140267226915341) 60) (dP (-1152140267226888666) 60)), (.Icc (dP (-42435838853964529) 60) (dP (-42435838853937846) 60)))
def ts381 := ckd1 te380 te381
theorem tv381 : TrigWitnessValid 381 te381 :=
  trigWitness_step 380 te380 te381 tv380 ts381
def te382 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP (-1152574266204928705) 60) (dP (-1152574266204901702) 60)), (.Icc (dP (-28294110113550117) 60) (dP (-28294110113523106) 60)))
def ts382 := ckd1 te381 te382
theorem tv382 : TrigWitnessValid 382 te382 :=
  trigWitness_step 381 te381 te382 tv381 ts382
def te383 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP (-1152834691737952950) 60) (dP (-1152834691737925615) 60)), (.Icc (dP (-14148120384226525) 60) (dP (-14148120384199182) 60)))
def ts383 := ckd1 te382 te383
theorem tv383 : TrigWitnessValid 383 te383 :=
  trigWitness_step 382 te382 te383 tv382 ts383
end EHP.TrigTable
end
section
open Inclusion
namespace EHP.TrigTable
def te384 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP (-1152921504606860724) 60) (dP (-1152921504606833052) 60)), (.Icc (dP (-13950) 60) (dP 13729 60)))
def ts384 := ckd1 te383 te384
theorem tv384 : TrigWitnessValid 384 te384 :=
  trigWitness_step 383 te383 te384 tv383 ts384
def te385 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP (-1152834691737953291) 60) (dP (-1152834691737925279) 60)), (.Icc (dP 14148120384198624 60) (dP 14148120384226642 60)))
def ts385 := ckd1 te384 te385
theorem tv385 : TrigWitnessValid 385 te385 :=
  trigWitness_step 384 te384 te385 tv384 ts385
def te386 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP (-1152574266204929387) 60) (dP (-1152574266204901030) 60)), (.Icc (dP 28294110113522210 60) (dP 28294110113550572 60)))
def ts386 := ckd1 te385 te386
theorem tv386 : TrigWitnessValid 386 te386 :=
  trigWitness_step 385 te385 te386 tv385 ts386
def te387 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP (-1152140267226916363) 60) (dP (-1152140267226887657) 60)), (.Icc (dP 42435838853936611 60) (dP 42435838853965322 60)))
def ts387 := ckd1 te386 te387
theorem tv387 : TrigWitnessValid 387 te387 :=
  trigWitness_step 386 te386 te387 tv386 ts387
def te388 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP (-1151532760162563936) 60) (dP (-1151532760162534877) 60)), (.Icc (dP 56571176913110887 60) (dP 56571176913139951 60)))
def ts388 := ckd1 te387 te388
theorem tv388 : TrigWitnessValid 388 te388 :=
  trigWitness_step 387 te387 te388 tv387 ts388
def te389 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP (-1150751836500201410) 60) (dP (-1150751836500171993) 60)), (.Icc (dP 70697995561127187 60) (dP 70697995561156608 60)))
def ts389 := ckd1 te388 te389
theorem tv389 : TrigWitnessValid 389 te389 :=
  trigWitness_step 388 te388 te389 tv388 ts389
def te390 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP (-1149797613844059875) 60) (dP (-1149797613844030096) 60)), (.Icc (dP 84814167351059642 60) (dP 84814167351089425 60)))
def ts390 := ckd1 te389 te390
theorem tv390 : TrigWitnessValid 390 te390 :=
  trigWitness_step 389 te389 te390 tv389 ts390
def te391 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP (-1148670235896561438) 60) (dP (-1148670235896531293) 60)), (.Icc (dP 98917566439360049 60) (dP 98917566439390198 60)))
def ts391 := ckd1 te390 te391
theorem tv391 : TrigWitnessValid 391 te391 :=
  trigWitness_step 390 te390 te391 tv390 ts391
def te392 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP (-1147369872436678170) 60) (dP (-1147369872436647655) 60)), (.Icc (dP 113006068906002088 60) (dP 113006068906032608 60)))
def ts392 := ckd1 te391 te392
theorem tv392 : TrigWitnessValid 392 te392 :=
  trigWitness_step 391 te391 te392 tv391 ts392
def te393 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP (-1145896719294364018) 60) (dP (-1145896719294333128) 60)), (.Icc (dP 127077553074335868 60) (dP 127077553074366764 60)))
def ts393 := ckd1 te392 te393
theorem tv393 : TrigWitnessValid 393 te393 :=
  trigWitness_step 392 te392 te393 tv392 ts393
def te394 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP (-1144250998321063531) 60) (dP (-1144250998321032261) 60)), (.Icc (dP 141129899830604625 60) (dP 141129899830635901 60)))
def ts394 := ckd1 te393 te394
theorem tv394 : TrigWitnessValid 394 te394 :=
  trigWitness_step 393 te393 te394 tv393 ts394
def te395 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP (-1142432957356301851) 60) (dP (-1142432957356270196) 60)), (.Icc (dP 155160992943075458 60) (dP 155160992943107118 60)))
def ts395 := ckd1 te394 te395
theorem tv395 : TrigWitnessValid 395 te395 :=
  trigWitness_step 394 te394 te395 tv394 ts395
def te396 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP (-1140442870190360990) 60) (dP (-1140442870190328946) 60)), (.Icc (dP 169168719380736045 60) (dP 169168719380768095 60)))
def ts396 := ckd1 te395 te396
theorem tv396 : TrigWitnessValid 396 te396 :=
  trigWitness_step 395 te395 te396 tv395 ts396
def te397 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP (-1138281036523048024) 60) (dP (-1138281036523015585) 60)), (.Icc (dP 183150969631509342 60) (dP 183150969631541785 60)))
def ts397 := ckd1 te396 te397
theorem tv397 : TrigWitnessValid 397 te397 :=
  trigWitness_step 396 te396 te397 tv396 ts397
def te398 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP (-1135947781918561400) 60) (dP (-1135947781918528562) 60)), (.Icc (dP 197105638019938341 60) (dP 197105638019971182 60)))
def ts398 := ckd1 te397 te398
theorem tv398 : TrigWitnessValid 398 te398 :=
  trigWitness_step 397 te397 te398 tv397 ts398
def te399 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP (-1133443457756462169) 60) (dP (-1133443457756428927) 60)), (.Icc (dP 211030623024293048 60) (dP 211030623024326293 60)))
def ts399 := ckd1 te398 te399
theorem tv399 : TrigWitnessValid 399 te399 :=
  trigWitness_step 398 te398 te399 tv398 ts399
end EHP.TrigTable
end
section
open Inclusion
namespace EHP.TrigTable
def te400 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP (-1130768441178757516) 60) (dP (-1130768441178723864) 60)), (.Icc (dP 224923827593051928 60) (dP 224923827593085582 60)))
def ts400 := ckd1 te399 te400
theorem tv400 : TrigWitnessValid 400 te400 :=
  trigWitness_step 399 te399 te400 tv399 ts400
def te401 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP (-1127923135033104558) 60) (dP (-1127923135033070493) 60)), (.Icc (dP 238783159460710149 60) (dP 238783159460744217 60)))
def ts401 := ckd1 te400 te401
theorem tv401 : TrigWitnessValid 401 te401 :=
  trigWitness_step 400 te400 te401 tv400 ts401
def te402 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP (-1124907967812142972) 60) (dP (-1124907967812108489) 60)), (.Icc (dP 252606531462867070 60) (dP 252606531462901557 60)))
def ts402 := ckd1 te401 te402
theorem tv402 : TrigWitnessValid 402 te402 :=
  trigWitness_step 401 te401 te402 tv401 ts402
def te403 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP (-1121723393588965578) 60) (dP (-1121723393588930672) 60)), (.Icc (dP 266391861850545525 60) (dP 266391861850580435 60)))
def ts403 := ckd1 te402 te403
theorem tv403 : TrigWitnessValid 403 te403 :=
  trigWitness_step 402 te402 te403 tv402 ts403
def te404 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP (-1118369891948736603) 60) (dP (-1118369891948701268) 60)), (.Icc (dP 280137074603695560 60) (dP 280137074603730898 60)))
def ts404 := ckd1 te403 te404
theorem tv404 : TrigWitnessValid 404 te404 :=
  trigWitness_step 403 te403 te404 tv403 ts404
def te405 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP (-1114847967916467916) 60) (dP (-1114847967916432148) 60)), (.Icc (dP 293840099743835416 60) (dP 293840099743871188 60)))
def ts405 := ckd1 te404 te405
theorem tv405 : TrigWitnessValid 405 te405 :=
  trigWitness_step 404 te404 te405 tv404 ts405
def te406 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP (-1111158151880964124) 60) (dP (-1111158151880927916) 60)), (.Icc (dP 307498873645782676 60) (dP 307498873645818887 60)))
def ts406 := ckd1 te405 te406
theorem tv406 : TrigWitnessValid 406 te406 :=
  trigWitness_step 405 te405 te406 tv405 ts406
def te407 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP (-1107300999514947962) 60) (dP (-1107300999514911309) 60)), (.Icc (dP 321111339348428625 60) (dP 321111339348465280 60)))
def ts407 := ckd1 te406 te407
theorem tv407 : TrigWitnessValid 407 te407 :=
  trigWitness_step 406 te406 te407 tv406 ts407
def te408 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP (-1103277091691378031) 60) (dP (-1103277091691340927) 60)), (.Icc (dP 334675446864509028 60) (dP 334675446864546134 60)))
def ts408 := ckd1 te407 te408
theorem tv408 : TrigWitnessValid 408 te408 :=
  trigWitness_step 407 te407 te408 tv407 ts408
def te409 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP (-1099087034395971464) 60) (dP (-1099087034395933905) 60)), (.Icc (dP 348189153489324673 60) (dP 348189153489362235 60)))
def ts409 := ckd1 te408 te409
theorem tv409 : TrigWitnessValid 409 te409 :=
  trigWitness_step 408 te408 te409 tv408 ts409
def te410 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP (-1094731458635944708) 60) (dP (-1094731458635906688) 60)), (.Icc (dP 361650424108365182 60) (dP 361650424108403205 60)))
def ts410 := ckd1 te409 te410
theorem tv410 : TrigWitnessValid 410 te410 :=
  trigWitness_step 409 te409 te410 tv409 ts410
def te411 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP (-1090211020344986157) 60) (dP (-1090211020344947670) 60)), (.Icc (dP 375057231503789772 60) (dP 375057231503828262 60)))
def ts411 := ckd1 te410 te411
theorem tv411 : TrigWitnessValid 411 te411 :=
  trigWitness_step 410 te410 te411 tv410 ts411
def te412 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP (-1085526400284474950) 60) (dP (-1085526400284435990) 60)), (.Icc (dP 388407556659718805 60) (dP 388407556659757768 60)))
def ts412 := ckd1 te411 te412
theorem tv412 : TrigWitnessValid 412 te412 :=
  trigWitness_step 411 te411 te412 tv411 ts412
def te413 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP (-1080678303940960813) 60) (dP (-1080678303940921375) 60)), (.Icc (dP 401699389066290154 60) (dP 401699389066329595 60)))
def ts413 := ckd1 te412 te413
theorem tv413 : TrigWitnessValid 413 te413 :=
  trigWitness_step 412 te412 te413 tv412 ts413
def te414 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP (-1075667461419920380) 60) (dP (-1075667461419880458) 60)), (.Icc (dP 414930727022434590 60) (dP 414930727022474515 60)))
def ts414 := ckd1 te413 te414
theorem tv414 : TrigWitnessValid 414 te414 :=
  trigWitness_step 413 te413 te414 tv413 ts414
def te415 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP (-1070494627335805991) 60) (dP (-1070494627335765579) 60)), (.Icc (dP 428099577937324604 60) (dP 428099577937365020 60)))
def ts415 := ckd1 te414 te415
theorem tv415 : TrigWitnessValid 415 te415 :=
  trigWitness_step 414 te414 te415 tv414 ts415
end EHP.TrigTable
end
section
open Inclusion
namespace EHP.TrigTable
def te416 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP (-1065160580698403537) 60) (dP (-1065160580698362628) 60)), (.Icc (dP 441203958630451255 60) (dP 441203958630492167 60)))
def ts416 := ckd1 te415 te416
theorem tv416 : TrigWitnessValid 416 te416 :=
  trigWitness_step 415 te415 te416 tv415 ts416
def te417 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP (-1059666124795516443) 60) (dP (-1059666124795475031) 60)), (.Icc (dP 454241895630283858 60) (dP 454241895630325272 60)))
def ts417 := ckd1 te416 te417
theorem tv417 : TrigWitnessValid 417 te417 :=
  trigWitness_step 416 te416 te417 tv416 ts417
def te418 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP (-1054012087071993488) 60) (dP (-1054012087071951567) 60)), (.Icc (dP 467211425471467539 60) (dP 467211425471509462 60)))
def ts418 := ckd1 te417 te418
theorem tv418 : TrigWitnessValid 418 te418 :=
  trigWitness_step 417 te417 te418 tv417 ts418
def te419 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP (-1048199319005118649) 60) (dP (-1048199319005076213) 60)), (.Icc (dP 480110594990513896 60) (dP 480110594990556334 60)))
def ts419 := ckd1 te418 te419
theorem tv419 : TrigWitnessValid 419 te419 :=
  trigWitness_step 418 te418 te419 tv418 ts419
def te420 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP (-1042228695976381756) 60) (dP (-1042228695976338799) 60)), (.Icc (dP 492937461619940235 60) (dP 492937461619983194 60)))
def ts420 := ckd1 te419 te420
theorem tv420 : TrigWitnessValid 420 te420 :=
  trigWitness_step 419 te419 te420 tv419 ts420
def te421 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP (-1036101117139649260) 60) (dP (-1036101117139605775) 60)), (.Icc (dP 505690093680813087 60) (dP 505690093680856573 60)))
def ts421 := ckd1 te420 te421
theorem tv421 : TrigWitnessValid 421 te421 :=
  trigWitness_step 420 te420 te421 tv420 ts421
def te422 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP (-1029817505285754966) 60) (dP (-1029817505285710947) 60)), (.Icc (dP 518366570673651953 60) (dP 518366570673695972 60)))
def ts422 := ckd1 te421 te422
theorem tv422 : TrigWitnessValid 422 te422 :=
  trigWitness_step 421 te421 te422 tv421 ts422
def te423 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP (-1023378806703531129) 60) (dP (-1023378806703486570) 60)), (.Icc (dP 530964983567649458 60) (dP 530964983567694017 60)))
def ts423 := ckd1 te422 te423
theorem tv423 : TrigWitnessValid 423 te423 :=
  trigWitness_step 422 te422 te423 tv422 ts423
def te424 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP (-1016785991037300838) 60) (dP (-1016785991037255733) 60)), (.Icc (dP 543483435088164370 60) (dP 543483435088209476 60)))
def ts424 := ckd1 te423 te424
theorem tv424 : TrigWitnessValid 424 te424 :=
  trigWitness_step 423 te423 te424 tv423 ts424
def te425 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP (-1010040051140853147) 60) (dP (-1010040051140807488) 60)), (.Icc (dP 555920040002444183 60) (dP 555920040002489843 60)))
def ts425 := ckd1 te424 te425
theorem tv425 : TrigWitnessValid 425 te425 :=
  trigWitness_step 424 te424 te425 tv424 ts425
def te426 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP (-1003142002927922942) 60) (dP (-1003142002927876722) 60)), (.Icc (dP 568272925403534235 60) (dP 568272925403580455 60)))
def ts426 := ckd1 te425 te426
theorem tv426 : TrigWitnessValid 426 te426 :=
  trigWitness_step 425 te425 te426 tv425 ts426
def te427 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP (-996092885219198076) 60) (dP (-996092885219151288) 60)), (.Icc (dP 580540230992330605 60) (dP 580540230992377392 60)))
def ts427 := ckd1 te426 te427
theorem tv427 : TrigWitnessValid 427 te427 :=
  trigWitness_step 426 te426 te427 tv426 ts427
def te428 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP (-988893759585876789) 60) (dP (-988893759585829428) 60)), (.Icc (dP 592720109357734316 60) (dP 592720109357781677 60)))
def ts428 := ckd1 te427 te428
theorem tv428 : TrigWitnessValid 428 te428 :=
  trigWitness_step 427 te427 te428 tv427 ts428
def te429 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP (-981545710189798996) 60) (dP (-981545710189751053) 60)), (.Icc (dP 604810726254864652 60) (dP 604810726254912594 60)))
def ts429 := ckd1 te428 te429
theorem tv429 : TrigWitnessValid 429 te429 :=
  trigWitness_step 428 te428 te429 tv428 ts429
def te430 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP (-974049843620175495) 60) (dP (-974049843620126964) 60)), (.Icc (dP 616810260881289689 60) (dP 616810260881338219 60)))
def ts430 := ckd1 te429 te430
theorem tv430 : TrigWitnessValid 430 te430 :=
  trigWitness_step 429 te429 te430 tv429 ts430
def te431 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP (-966407288726939708) 60) (dP (-966407288726890582) 60)), (.Icc (dP 628716906151232445 60) (dP 628716906151281570 60)))
def ts431 := ckd1 te430 te431
theorem tv431 : TrigWitnessValid 431 te431 :=
  trigWitness_step 430 te430 te431 tv430 ts431
end EHP.TrigTable
end
section
open Inclusion
namespace EHP.TrigTable
def te432 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP (-958619196450747030) 60) (dP (-958619196450697301) 60)), (.Icc (dP 640528868967711349 60) (dP 640528868967761077 60)))
def ts432 := ckd1 te431 te432
theorem tv432 : TrigWitnessValid 432 te432 :=
  trigWitness_step 431 te431 te432 tv431 ts432
def te433 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP (-950686739649647400) 60) (dP (-950686739649597061) 60)), (.Icc (dP 652244370492574054 60) (dP 652244370492624392 60)))
def ts433 := ckd1 te432 te433
theorem tv433 : TrigWitnessValid 433 te433 :=
  trigWitness_step 432 te432 te433 tv432 ts433
def te434 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP (-942611112922457196) 60) (dP (-942611112922406240) 60)), (.Icc (dP 663861646414383917 60) (dP 663861646414434871 60)))
def ts434 := ckd1 te433 te434
theorem tv434 : TrigWitnessValid 434 te434 :=
  trigWitness_step 433 te433 te434 tv433 ts434
def te435 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP (-934393532428857042) 60) (dP (-934393532428805462) 60)), (.Icc (dP 675378947214118812 60) (dP 675378947214170391 60)))
def ts435 := ckd1 te434 te435
theorem tv435 : TrigWitnessValid 435 te435 :=
  trigWitness_step 434 te434 te435 tv434 ts435
def te436 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP (-926035235706242639) 60) (dP (-926035235706190426) 60)), (.Icc (dP 686794538428642260 60) (dP 686794538428694471 60)))
def ts436 := ckd1 te435 te436
theorem tv436 : TrigWitnessValid 436 te436 :=
  trigWitness_step 435 te435 te436 tv435 ts436
def te437 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP (-917537481483356180) 60) (dP (-917537481483303327) 60)), (.Icc (dP 698106700911907199 60) (dP 698106700911960050 60)))
def ts437 := ckd1 te436 te437
theorem tv437 : TrigWitnessValid 437 te437 :=
  trigWitness_step 436 te436 te437 tv436 ts437
def te438 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP (-908901549490726436) 60) (dP (-908901549490672935) 60)), (.Icc (dP 709313731093853052 60) (dP 709313731093906552 60)))
def ts438 := ckd1 te437 te438
theorem tv438 : TrigWitnessValid 438 te438 :=
  trigWitness_step 437 te437 te438 tv437 ts438
def te439 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP (-900128740267946043) 60) (dP (-900128740267891886) 60)), (.Icc (dP 720413941236957116 60) (dP 720413941237011272 60)))
def ts439 := ckd1 te438 te439
theorem tv439 : TrigWitnessValid 439 te439 :=
  trigWitness_step 438 te438 te439 tv438 ts439
def te440 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP (-891220374967815023) 60) (dP (-891220374967760202) 60)), (.Icc (dP 731405659690401620 60) (dP 731405659690456441 60)))
def ts440 := ckd1 te439 te440
theorem tv440 : TrigWitnessValid 440 te440 :=
  trigWitness_step 439 te439 te440 tv439 ts440
def te441 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP (-882177795157380033) 60) (dP (-882177795157324540) 60)), (.Icc (dP 742287231141818195 60) (dP 742287231141873688 60)))
def ts441 := ckd1 te440 te441
theorem tv441 : TrigWitnessValid 441 te441 :=
  trigWitness_step 440 te440 te441 tv440 ts441
def te442 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP (-873002362615899302) 60) (dP (-873002362615843128) 60)), (.Icc (dP 753057016866571821 60) (dP 753057016866627995 60)))
def ts442 := ckd1 te441 te442
theorem tv442 : TrigWitnessValid 442 te442 :=
  trigWitness_step 441 te441 te442 tv441 ts442
def te443 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP (-863695459129763684) 60) (dP (-863695459129706821) 60)), (.Icc (dP 763713394974546737 60) (dP 763713394974603599 60)))
def ts443 := ckd1 te442 te443
theorem tv443 : TrigWitnessValid 443 te443 :=
  trigWitness_step 442 te442 te443 tv442 ts443
def te444 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP (-854258486284404709) 60) (dP (-854258486284347150) 60)), (.Icc (dP 774254760654397120 60) (dP 774254760654454678 60)))
def ts444 := ckd1 te443 te444
theorem tv444 : TrigWitnessValid 444 te444 :=
  trigWitness_step 443 te443 te444 tv443 ts444
def te445 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP (-844692865253220975) 60) (dP (-844692865253162710) 60)), (.Icc (dP 784679526415225774 60) (dP 784679526415284038 60)))
def ts445 := ckd1 te444 te445
theorem tv445 : TrigWitnessValid 445 te445 :=
  trigWitness_step 444 te444 te445 tv444 ts445
def te446 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP (-835000036583554658) 60) (dP (-835000036583495679) 60)), (.Icc (dP 794986122325654422 60) (dP 794986122325713399 60)))
def ts446 := ckd1 te445 te446
theorem tv446 : TrigWitnessValid 446 te446 :=
  trigWitness_step 445 te445 te446 tv445 ts446
def te447 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP (-825181459979750384) 60) (dP (-825181459979690683) 60)), (.Icc (dP 805172996250249591 60) (dP 805172996250309291 60)))
def ts447 := ckd1 te446 te447
theorem tv447 : TrigWitnessValid 447 te447 :=
  trigWitness_step 446 te446 te447 tv446 ts447
end EHP.TrigTable
end
section
open Polynomial MeasureTheory Filter
open scoped Topology ENNReal NNReal
namespace EHP
def affineLineDeficit (p : ℂ[X]) (w₀ u : ℂ) : ℝ :=
  limUnder atTop (fun R : ℝ => 2 * p.natDegree * R -
    (μH[1] (affineLineTruncation p w₀ u R)).toReal)
end EHP
end
section
namespace EHP
def quarticR (t : ℝ) : ℝ := Real.sqrt (1 + (1 - t ^ 2) + (1 - t ^ 2) ^ 2)
def quarticU (t : ℝ) : ℝ := Real.sqrt (2 * quarticR t + 3 - t ^ 2)
def quarticV (t : ℝ) : ℝ := Real.sqrt 3 * (1 - t ^ 2) / quarticU t
end EHP
end
section
open Polynomial
namespace EHP
def quarticG (ζ : ℂ) : ℂ[X] :=
  X ^ 4 - C ((4 / 3 : ℂ) * ζ) * X ^ 3 - C 2 * X ^ 2 + C (4 * ζ) * X
end EHP
end
section
open Inclusion
namespace EHP
def quarticRInterval (T : DInterval Dyadic) (prec : ℕ) : DInterval Dyadic :=
  let S := (DInterval.singleton 1).sub (T.pow 2)
  sqrtDyadicInterval (((DInterval.singleton 1).add S).add (S.pow 2)) prec
def quarticUInterval (T : DInterval Dyadic) (prec : ℕ) : DInterval Dyadic :=
  sqrtDyadicInterval
    ((((DInterval.singleton 2).mul (quarticRInterval T prec)).add (DInterval.singleton 3)).sub (T.pow 2)) prec
def quarticVInterval (T : DInterval Dyadic) (prec : ℕ) : DInterval Dyadic :=
  ((sqrtDyadicInterval (DInterval.singleton 3) prec).mul
    ((DInterval.singleton 1).sub (T.pow 2))).mul
      (positiveInverseInterval (quarticUInterval T prec) prec)
theorem quarticRInterval_correct (T : DInterval Dyadic) (prec : ℕ) (t : ℝ) (ht : t ∈ T) :
    quarticR t ∈ quarticRInterval T prec := by
  have h1 : (1 : ℝ) ∈ DInterval.singleton (1 : Dyadic) := by
    change (1 : ℝ) ∈ (DInterval.singleton (1 : Dyadic)).map Dyadic.toReal
    convert DInterval.mem_map_singleton (1 : Dyadic) Dyadic.toReal using 1
    change (1 : ℝ) = ((1 : ℚ) : ℝ)
    norm_num
  have hS := IntervalDyadicReal.sub_mem h1 (IntervalDyadicReal.pow_mem 2 ht)
  exact sqrtDyadicInterval_correct _ prec _
    (IntervalDyadicReal.add_mem (IntervalDyadicReal.add_mem h1 hS) (IntervalDyadicReal.pow_mem 2 hS))
theorem quarticUInterval_correct (T : DInterval Dyadic) (prec : ℕ) (t : ℝ) (ht : t ∈ T) :
    quarticU t ∈ quarticUInterval T prec := by
  have h2 : (2 : ℝ) ∈ DInterval.singleton (2 : Dyadic) := IntervalDyadicReal.natCast_mem 2
  have h3 : (3 : ℝ) ∈ DInterval.singleton (3 : Dyadic) := IntervalDyadicReal.natCast_mem 3
  exact sqrtDyadicInterval_correct _ prec _
    (IntervalDyadicReal.sub_mem
      (IntervalDyadicReal.add_mem
        (IntervalDyadicReal.mul_mem h2 (quarticRInterval_correct T prec t ht)) h3)
      (IntervalDyadicReal.pow_mem 2 ht))
theorem quarticVInterval_correct (T : DInterval Dyadic) (prec : ℕ) (t : ℝ) (ht : t ∈ T) :
    quarticV t ∈ quarticVInterval T prec := by
  have h1 : (1 : ℝ) ∈ DInterval.singleton (1 : Dyadic) := by
    change (1 : ℝ) ∈ (DInterval.singleton (1 : Dyadic)).map Dyadic.toReal
    convert DInterval.mem_map_singleton (1 : Dyadic) Dyadic.toReal using 1
    change (1 : ℝ) = ((1 : ℚ) : ℝ)
    norm_num
  have h3 : (3 : ℝ) ∈ DInterval.singleton (3 : Dyadic) := IntervalDyadicReal.natCast_mem 3
  have H := IntervalDyadicReal.mul_mem
    (IntervalDyadicReal.mul_mem (sqrtDyadicInterval_correct _ prec _ h3)
      (IntervalDyadicReal.sub_mem h1 (IntervalDyadicReal.pow_mem 2 ht)))
    (positiveInverseInterval_correct _ prec _ (quarticUInterval_correct T prec t ht))
  simpa only [quarticV, div_eq_mul_inv, quarticVInterval] using H
noncomputable def quarticChartValue (sheet : Fin 4) (t : ℝ) : ℂ :=
  match sheet.val with
  | 0 => (t : ℂ) + quarticU t
  | 1 => (t : ℂ) - quarticU t
  | 2 => -(t : ℂ) + Complex.I * (quarticV t : ℂ)
  | _ => -(t : ℂ) - Complex.I * (quarticV t : ℂ)
def quarticChartBox (sheet : Fin 4) (T : DInterval Dyadic) (prec : ℕ) : ComplexDyadicInterval :=
  match sheet.val with
  | 0 => ComplexDyadicInterval.real (T.add (quarticUInterval T prec))
  | 1 => ComplexDyadicInterval.real (T.sub (quarticUInterval T prec))
  | 2 => ⟨T.neg, quarticVInterval T prec⟩
  | _ => ⟨T.neg, (quarticVInterval T prec).neg⟩
theorem quarticChartBox_correct (sheet : Fin 4) (T : DInterval Dyadic) (prec : ℕ)
    (t : ℝ) (ht : t ∈ T) : (quarticChartBox sheet T prec).Contains (quarticChartValue sheet t) := by
  have hu := quarticUInterval_correct T prec t ht
  have hv := quarticVInterval_correct T prec t ht
  fin_cases sheet
  · simpa only [quarticChartBox, quarticChartValue, Complex.ofReal_add] using
      ComplexDyadicInterval.real_correct _ _ (IntervalDyadicReal.add_mem ht hu)
  · simpa only [quarticChartBox, quarticChartValue, Complex.ofReal_sub] using
      ComplexDyadicInterval.real_correct _ _ (IntervalDyadicReal.sub_mem ht hu)
  · simpa only [quarticChartBox, quarticChartValue, ofReal_neg] using
      ComplexDyadicInterval.parts_correct _ _ (-t) (quarticV t) (IntervalDyadicReal.neg_mem ht) hv
  · simpa only [quarticChartBox, quarticChartValue, ofReal_neg, mul_neg, sub_eq_add_neg] using
      ComplexDyadicInterval.parts_correct _ _ (-t) (-quarticV t)
        (IntervalDyadicReal.neg_mem ht) (IntervalDyadicReal.neg_mem hv)
def quarticParameterCell (j : ℕ) : DInterval Dyadic :=
  .Icc (IntervalDyadicReal.rat ((j : ℚ) / 128) 60).lb
    (IntervalDyadicReal.rat (((j : ℚ) + 1) / 128) 60).ub
theorem quarticParameterCell_correct (j : ℕ) (t : ℝ)
    (ht : t ∈ Set.Icc ((j : ℝ) / 128) (((j : ℝ) + 1) / 128)) : t ∈ quarticParameterCell j := by
  have hl := IntervalDyadicReal.ratCast_mem ((j : ℚ) / 128) 60
  have hu := IntervalDyadicReal.ratCast_mem (((j : ℚ) + 1) / 128) 60
  norm_num only [Rat.cast_div, cast_natCast, Rat.cast_add, Rat.cast_one, Rat.cast_ofNat] at hl hu
  exact DInterval.mem_Icc_of_le hl ht.1 ht.2 hu
end EHP
end
section
open Polynomial
namespace EHP
def quarticCentered (ζ : ℂ) : ℂ[X] :=
  (quarticG ζ).comp (X + C (ζ / 3)) - C ((quarticG ζ).eval (-1))
theorem quarticCentered_expansion (ζ : ℂ) :
    quarticCentered ζ = X ^ 4 + C (-2 - 2 / 3 * ζ ^ 2) * X ^ 2 +
      C (8 / 3 * ζ - 8 / 27 * ζ ^ 3) * X +
        C (1 + 8 / 3 * ζ + 10 / 9 * ζ ^ 2 - ζ ^ 4 / 27) := by
  apply Polynomial.funext
  intro z
  simp only [quarticCentered, quarticG, eval_comp, eval_sub, eval_add, eval_mul,
    eval_pow, eval_C, eval_X]
  ring
theorem quarticCentered_normalization (ζ : ℂ) :
    (quarticCentered ζ).Monic ∧ (quarticCentered ζ).natDegree = 4 ∧
      IsCentered (quarticCentered ζ) := by
  have hlow : (C (-2 - 2 / 3 * ζ ^ 2) * X ^ 2 +
      C (8 / 3 * ζ - 8 / 27 * ζ ^ 3) * X +
        C (1 + 8 / 3 * ζ + 10 / 9 * ζ ^ 2 - ζ ^ 4 / 27) : ℂ[X]).degree < 4 := by
    apply (degree_add_le _ _).trans_lt
    apply max_lt_iff.2
    constructor
    · apply (degree_add_le _ _).trans_lt
      apply max_lt_iff.2
      constructor
      · exact (degree_C_mul_X_pow_le _ _).trans_lt (by norm_num)
      · exact (degree_C_mul_X_le _).trans_lt (by norm_num)
    · exact degree_C_le.trans_lt (by norm_num)
  have he : quarticCentered ζ = X ^ 4 +
      (C (-2 - 2 / 3 * ζ ^ 2) * X ^ 2 + C (8 / 3 * ζ - 8 / 27 * ζ ^ 3) * X +
        C (1 + 8 / 3 * ζ + 10 / 9 * ζ ^ 2 - ζ ^ 4 / 27)) := by
    rw [quarticCentered_expansion]
    ring
  have hm : (quarticCentered ζ).Monic := by
    rw [he]
    exact (monic_X_pow 4).add_of_left (by simpa using hlow)
  have hd : (quarticCentered ζ).natDegree = 4 := by
    rw [he, natDegree_add_eq_left_of_degree_lt (by simpa using hlow), natDegree_X_pow]
  refine ⟨hm, hd, ?_⟩
  unfold IsCentered
  rw [hd, quarticCentered_expansion]
  simp only [coeff_add, coeff_C_mul_X_pow, coeff_C_mul_X, coeff_X_pow, coeff_C]
  norm_num
theorem quarticCentered_coefficients (ζ : ℂ) :
    3 * (quarticCentered ζ).coeff 2 / (Nat.choose 4 2 : ℂ) = -1 - ζ ^ 2 / 3 ∧
      (quarticCentered ζ).coeff 1 / (Nat.choose 4 3 : ℂ) = 2 * ζ / 3 - 2 * ζ ^ 3 / 27 := by
  rw [quarticCentered_expansion]
  simp only [coeff_add, coeff_C_mul_X_pow, coeff_C_mul_X, coeff_X_pow, coeff_C]
  norm_num [Nat.choose]
  constructor <;> ring
end EHP
end
section
open Inclusion
namespace EHP
def quarticABox (Z : ComplexDyadicInterval) (prec : ℕ) : ComplexDyadicInterval :=
  ((ComplexDyadicInterval.real (IntervalDyadicReal.rat 1 prec)).add
    ((Z.mul Z).scale (IntervalDyadicReal.rat (1 / 3) prec))).neg
def quarticBBox (Z : ComplexDyadicInterval) (prec : ℕ) : ComplexDyadicInterval :=
  (Z.scale (IntervalDyadicReal.rat (2 / 3) prec)).sub
    (((Z.mul Z).mul Z).scale (IntervalDyadicReal.rat (2 / 27) prec))
def quarticUnitBox (Z : ComplexDyadicInterval) (prec : ℕ) : ComplexDyadicInterval :=
  Z.conjugate.scale (positiveInverseInterval (Z.norm prec) prec)
theorem quarticABox_correct (Z : ComplexDyadicInterval) (prec : ℕ) (ζ : ℂ)
    (hζ : Z.Contains ζ) : (quarticABox Z prec).Contains (-1 - ζ ^ 2 / 3) := by
  have H := ComplexDyadicInterval.neg_correct _ _
    (ComplexDyadicInterval.add_correct _ _ _ _
      (ComplexDyadicInterval.real_correct _ _ (IntervalDyadicReal.ratCast_mem 1 prec))
      (ComplexDyadicInterval.scale_correct _ _ _ _
        (ComplexDyadicInterval.mul_correct Z Z ζ ζ hζ hζ)
        (IntervalDyadicReal.ratCast_mem (1 / 3) prec)))
  convert H using 1 <;> first | rfl | (norm_num; ring)
theorem quarticBBox_correct (Z : ComplexDyadicInterval) (prec : ℕ) (ζ : ℂ)
    (hζ : Z.Contains ζ) : (quarticBBox Z prec).Contains (2 * ζ / 3 - 2 * ζ ^ 3 / 27) := by
  have H := ComplexDyadicInterval.sub_correct _ _ _ _
    (ComplexDyadicInterval.scale_correct _ _ _ _ hζ
      (IntervalDyadicReal.ratCast_mem (2 / 3) prec))
    (ComplexDyadicInterval.scale_correct _ _ _ _
      (ComplexDyadicInterval.mul_correct _ _ _ _
        (ComplexDyadicInterval.mul_correct Z Z ζ ζ hζ hζ) hζ)
      (IntervalDyadicReal.ratCast_mem (2 / 27) prec))
  convert H using 1 <;> first | rfl | (norm_num; ring)
theorem quarticUnitBox_correct (Z : ComplexDyadicInterval) (prec : ℕ) (ζ : ℂ)
    (hζ : Z.Contains ζ) : (quarticUnitBox Z prec).Contains ((‖ζ‖⁻¹ : ℝ) * star ζ) := by
  exact ComplexDyadicInterval.scale_correct _ _ _ _
    (ComplexDyadicInterval.conjugate_correct Z ζ hζ)
    (positiveInverseInterval_correct _ prec _ (ComplexDyadicInterval.norm_correct Z ζ hζ prec))
theorem quartic_unit_inverse (ζ : ℂ) (hζ : ζ ≠ 0) :
    ‖ζ / (‖ζ‖ : ℂ)‖ = 1 ∧
      (ζ / (‖ζ‖ : ℂ))⁻¹ = (‖ζ‖⁻¹ : ℝ) * star ζ := by
  have hn : ‖ζ‖ ≠ 0 := norm_ne_zero_iff.2 hζ
  constructor
  · simp [norm_div, Complex.norm_real, abs_of_nonneg (norm_nonneg ζ), hn]
  · have H : ζ / (‖ζ‖ : ℂ) * ((‖ζ‖⁻¹ : ℝ) * star ζ) = 1 := by
      rw [Complex.ofReal_inv, div_eq_mul_inv]
      calc
        ζ * (‖ζ‖ : ℂ)⁻¹ * ((‖ζ‖ : ℂ)⁻¹ * star ζ) =
            (ζ * star ζ) / (‖ζ‖ : ℂ) ^ 2 := by ring
        _ = 1 := by
          rw [star_def, mul_conj']
          exact div_self (pow_ne_zero 2 (Complex.ofReal_ne_zero.2 hn))
    exact inv_eq_of_mul_eq_one_right H
theorem quartic_coefficient_boxes_correct (Z : ComplexDyadicInterval) (prec : ℕ)
    (ζ : ℂ) (hζ : Z.Contains ζ) (hζ0 : ζ ≠ 0) :
    let A := -1 - ζ ^ 2 / 3
    let B := 2 * ζ / 3 - 2 * ζ ^ 3 / 27
    let u := ζ / (‖ζ‖ : ℂ)
    (quarticUnitBox Z prec).Contains u⁻¹ ∧
    ((quarticUnitBox Z prec).mul (quarticABox Z prec)).Contains (u⁻¹ * A) ∧
    ((quarticUnitBox Z prec).mul (quarticBBox Z prec)).Contains (u⁻¹ * B) ∧
    (quarticABox Z prec).conjugate.Contains (star A) := by
  dsimp only
  have hA := quarticABox_correct Z prec ζ hζ
  have hB := quarticBBox_correct Z prec ζ hζ
  have hE := quarticUnitBox_correct Z prec ζ hζ
  rw [← (quartic_unit_inverse ζ hζ0).2] at hE
  exact ⟨hE, ComplexDyadicInterval.mul_correct _ _ _ _ hE hA,
    ComplexDyadicInterval.mul_correct _ _ _ _ hE hB,
    ComplexDyadicInterval.conjugate_correct _ _ hA⟩
end EHP
end
section
open Inclusion
namespace EHP
def scaledCubicInterval (er ei ji zr zi c h : DInterval Dyadic) : DInterval Dyadic :=
  let nat (k : ℕ) := DInterval.singleton (k : Dyadic)
  ((nat 27).mul (((h.mul zi).add (ei.mul c)).pow 2)).add
    (((nat 4).mul ei).mul (ji.pow 3)) |>.add
      ((h.pow 2).mul
        (((((nat 108).mul h).mul er).mul c).sub ((nat 36).mul (ji.pow 2)) |>.add
          (((nat 108).mul (h.pow 2)).mul (zr.sub (h.pow 2)))))
theorem scaledCubicInterval_correct (E J : ℂ) (c h : ℝ)
    (er ei ji zr zi ci hi : DInterval Dyadic)
    (her : E.re ∈ er) (hei : E.im ∈ ei) (hji : J.im ∈ ji)
    (hzr : (E * star J).re ∈ zr) (hzi : (E * star J).im ∈ zi)
    (hc : c ∈ ci) (hh : h ∈ hi) :
    27 * cubicSliceTest E J c h ∈ scaledCubicInterval er ei ji zr zi ci hi := by
  have hnat (k : ℕ) := IntervalDyadicReal.natCast_mem k
  have hmain := IntervalDyadicReal.add_mem
    (IntervalDyadicReal.add_mem
      (IntervalDyadicReal.mul_mem (hnat 27)
        (IntervalDyadicReal.pow_mem 2 (IntervalDyadicReal.add_mem
          (IntervalDyadicReal.mul_mem hh hzi) (IntervalDyadicReal.mul_mem hei hc))))
      (IntervalDyadicReal.mul_mem (IntervalDyadicReal.mul_mem (hnat 4) hei)
        (IntervalDyadicReal.pow_mem 3 hji)))
    (IntervalDyadicReal.mul_mem (IntervalDyadicReal.pow_mem 2 hh)
      (IntervalDyadicReal.add_mem
        (IntervalDyadicReal.sub_mem
          (IntervalDyadicReal.mul_mem
            (IntervalDyadicReal.mul_mem (IntervalDyadicReal.mul_mem (hnat 108) hh) her) hc)
          (IntervalDyadicReal.mul_mem (hnat 36) (IntervalDyadicReal.pow_mem 2 hji)))
        (IntervalDyadicReal.mul_mem
          (IntervalDyadicReal.mul_mem (hnat 108) (IntervalDyadicReal.pow_mem 2 hh))
          (IntervalDyadicReal.sub_mem hzr (IntervalDyadicReal.pow_mem 2 hh)))))
  convert hmain using 1 <;> first | rfl | (norm_num [cubicSliceTest]; ring)
def cubicVertexCheck (er ei ji zr zi c h bound : DInterval Dyadic) : Bool :=
  (bound.lt (scaledCubicInterval er ei ji zr zi c h)).isTrue
theorem cubicVertexCheck_sound (E J : ℂ) (c h m : ℝ)
    (er ei ji zr zi ci hi bound : DInterval Dyadic)
    (her : E.re ∈ er) (hei : E.im ∈ ei) (hji : J.im ∈ ji)
    (hzr : (E * star J).re ∈ zr) (hzi : (E * star J).im ∈ zi)
    (hc : c ∈ ci) (hh : h ∈ hi) (hm : 27 * m ∈ bound)
    (hcheck : cubicVertexCheck er ei ji zr zi ci hi bound = true) :
    m < cubicSliceTest E J c h := by
  have hD := scaledCubicInterval_correct E J c h er ei ji zr zi ci hi her hei hji hzr hzi hc hh
  have hlt : 27 * m < 27 * cubicSliceTest E J c h :=
    true_of_mem_intervalBool_eq_true (IntervalDyadicReal.lt_mem hm hD)
      (IntervalBool.eq_true_of_isTrue_eq_true hcheck)
  linarith
end EHP
end
section
open Polynomial MeasureTheory
open scoped Topology ENNReal NNReal
namespace EHP
def cubicLineTest (p : ℂ[X]) (u : ℂ) (θ h : ℝ) : ℝ :=
  let v := Complex.exp ((θ : ℂ) * Complex.I)
  let A := 3 * p.coeff (p.natDegree - 2) / (p.natDegree.choose 2 : ℂ)
  let B := p.coeff (p.natDegree - 3) / (p.natDegree.choose 3 : ℂ)
  cubicSliceTest (u⁻¹ * v ^ p.natDegree) (u⁻¹ * A * v ^ (p.natDegree - 2))
    (u⁻¹ * B * v ^ (p.natDegree - 3)).im h
end EHP
end
section
open MeasureTheory Polynomial
open scoped ENNReal NNReal
namespace EHP
def sliceRectangleIndicator (a b c d θ h : ℝ) : ℝ≥0∞ := by
  classical
  exact if θ ∈ Set.Ioo a b then if h ∈ Set.Ioo c d then 1 else 0 else 0
theorem sliceRectangleIndicator_measurable (a b c d θ : ℝ) :
    Measurable (sliceRectangleIndicator a b c d θ) := by
  classical
  by_cases ht : θ ∈ Set.Ioo a b
  · have heq : sliceRectangleIndicator a b c d θ = (Set.Ioo c d).indicator (fun _ => 1) := by
      funext h
      simp [sliceRectangleIndicator, ht, Set.indicator]
    rw [heq]
    exact measurable_const.indicator measurableSet_Ioo
  · have heq : sliceRectangleIndicator a b c d θ = fun _ => 0 := by
      funext h
      simp [sliceRectangleIndicator, ht]
    rw [heq]
    exact measurable_const
theorem lintegral_sliceRectangleIndicator_inner (a b c d θ : ℝ) :
    (∫⁻ h : ℝ, sliceRectangleIndicator a b c d θ h) =
      (Set.Ioo a b).indicator (fun _ => ENNReal.ofReal (d - c)) θ := by
  classical
  by_cases ht : θ ∈ Set.Ioo a b
  · have heq : sliceRectangleIndicator a b c d θ = (Set.Ioo c d).indicator (fun _ => 1) := by
      funext h
      simp [sliceRectangleIndicator, ht, Set.indicator]
    rw [heq, lintegral_indicator_const measurableSet_Ioo]
    simp [ht, Real.volume_Ioo]
  · simp [sliceRectangleIndicator, ht]
theorem lintegral_sliceRectangleIndicator (a b c d : ℝ) (ha : 0 ≤ a) (hb : b ≤ Real.pi) :
    (∫⁻ θ in Set.Icc (0 : ℝ) Real.pi, ∫⁻ h : ℝ, sliceRectangleIndicator a b c d θ h) =
      ENNReal.ofReal (b - a) * ENNReal.ofReal (d - c) := by
  simp_rw [lintegral_sliceRectangleIndicator_inner]
  rw [lintegral_indicator_const measurableSet_Ioo, Measure.restrict_apply measurableSet_Ioo]
  have hs : Set.Ioo a b ⊆ Set.Icc (0 : ℝ) Real.pi :=
    fun _ hx => ⟨ha.trans hx.1.le, hx.2.le.trans hb⟩
  rw [Set.inter_eq_left.mpr hs, Real.volume_Ioo, mul_comm]
theorem rectangle_area_le_region {ι : Type*} (I : Finset ι) (a b c d : ι → ℝ)
    (F : ℝ → ℝ → Prop) [∀ θ h, Decidable (F θ h)]
    (hangle : ∀ i ∈ I, 0 ≤ a i ∧ b i ≤ Real.pi)
    (hdis : ∀ i ∈ I, ∀ j ∈ I, i ≠ j →
      Disjoint ((Set.Ioo (a i) (b i)) ×ˢ (Set.Ioo (c i) (d i)))
        ((Set.Ioo (a j) (b j)) ×ˢ (Set.Ioo (c j) (d j))))
    (hF : ∀ i ∈ I, ∀ θ ∈ Set.Ioo (a i) (b i), ∀ h ∈ Set.Ioo (c i) (d i), F θ h) :
    (∑ i ∈ I, ENNReal.ofReal (b i - a i) * ENNReal.ofReal (d i - c i)) ≤
      ∫⁻ θ in Set.Icc (0 : ℝ) Real.pi, ∫⁻ h : ℝ, if F θ h then (1 : ℝ≥0∞) else 0 := by
  classical
  have hsum (θ h : ℝ) : (∑ i ∈ I, sliceRectangleIndicator (a i) (b i) (c i) (d i) θ h) ≤
      if F θ h then (1 : ℝ≥0∞) else 0 := by
    by_cases hex : ∃ i ∈ I, θ ∈ Set.Ioo (a i) (b i) ∧ h ∈ Set.Ioo (c i) (d i)
    · obtain ⟨i, hi, hθ, hh⟩ := hex
      rw [Finset.sum_eq_single i]
      · simp [sliceRectangleIndicator, hθ, hh, hF i hi θ hθ h hh]
      · intro j hj hji
        have hnot : ¬ (θ ∈ Set.Ioo (a j) (b j) ∧ h ∈ Set.Ioo (c j) (d j)) := by
          intro hm
          have hmj : (θ, h) ∈ (Set.Ioo (a j) (b j)) ×ˢ (Set.Ioo (c j) (d j)) := hm
          have hmi : (θ, h) ∈ (Set.Ioo (a i) (b i)) ×ˢ (Set.Ioo (c i) (d i)) := ⟨hθ, hh⟩
          exact Set.disjoint_left.1 (hdis j hj i hi hji) hmj hmi
        by_cases htj : θ ∈ Set.Ioo (a j) (b j)
        · have hhj : h ∉ Set.Ioo (c j) (d j) := fun hhj => hnot ⟨htj, hhj⟩
          simp only [sliceRectangleIndicator, if_pos htj, if_neg hhj]
        · simp [sliceRectangleIndicator, htj]
      · exact fun hni => (hni hi).elim
    · have hz (i : ι) (hi : i ∈ I) : sliceRectangleIndicator (a i) (b i) (c i) (d i) θ h = 0 := by
        by_cases hθ : θ ∈ Set.Ioo (a i) (b i)
        · have hh : h ∉ Set.Ioo (c i) (d i) := fun hh => hex ⟨i, hi, hθ, hh⟩
          simp [sliceRectangleIndicator, hθ, hh]
        · simp [sliceRectangleIndicator, hθ]
      rw [Finset.sum_eq_zero hz]
      exact zero_le
  have hi (θ : ℝ) :
      (∫⁻ h : ℝ, ∑ i ∈ I, sliceRectangleIndicator (a i) (b i) (c i) (d i) θ h) =
      ∑ i ∈ I, ∫⁻ h : ℝ, sliceRectangleIndicator (a i) (b i) (c i) (d i) θ h :=
    lintegral_finsetSum I (fun i _ => sliceRectangleIndicator_measurable _ _ _ _ θ)
  have ho (i : ι) : Measurable (fun θ : ℝ => ∫⁻ h : ℝ,
      sliceRectangleIndicator (a i) (b i) (c i) (d i) θ h) := by
    simp_rw [lintegral_sliceRectangleIndicator_inner]
    exact measurable_const.indicator measurableSet_Ioo
  calc
    _ = ∫⁻ θ in Set.Icc (0 : ℝ) Real.pi, ∫⁻ h : ℝ,
        ∑ i ∈ I, sliceRectangleIndicator (a i) (b i) (c i) (d i) θ h := by
      simp_rw [hi]
      rw [lintegral_finsetSum I (fun i _ => ho i)]
      apply sum_congr rfl
      intro i hii
      exact (lintegral_sliceRectangleIndicator _ _ _ _ (hangle i hii).1 (hangle i hii).2).symm
    _ ≤ _ := lintegral_mono (fun θ => lintegral_mono (hsum θ))
end EHP
end
section
open Polynomial MeasureTheory
open scoped ENNReal
namespace EHP
def cubicCoordinateTest (n : ℕ) (A B u : ℂ) (θ h : ℝ) : ℝ :=
  let v := Complex.exp ((θ : ℂ) * Complex.I)
  cubicSliceTest (u⁻¹ * v ^ n) (u⁻¹ * A * v ^ (n - 2))
    (u⁻¹ * B * v ^ (n - 3)).im h
theorem polar_rotated_coefficient (k : ℕ) (z u : ℂ) (hu : ‖u‖ = 1) (θ a : ℝ) :
    u⁻¹ * z * Complex.exp ((((θ + a : ℝ) : ℂ)) * Complex.I) ^ k =
      (‖z‖ : ℂ) * Complex.exp
        ((((k : ℝ) * θ + (k : ℝ) * a + z.arg - u.arg : ℝ) : ℂ) * Complex.I) := by
  have hu' : u = Complex.exp ((u.arg : ℂ) * Complex.I) := by
    simpa only [hu, Complex.ofReal_one, one_mul] using (Complex.norm_mul_exp_arg_mul_I u).symm
  conv_lhs => rw [hu', ← Complex.norm_mul_exp_arg_mul_I z]
  rw [← Complex.exp_nat_mul, ← Complex.exp_neg]
  rw [show Complex.exp (-((u.arg : ℂ) * Complex.I)) *
      ((‖z‖ : ℂ) * Complex.exp ((z.arg : ℂ) * Complex.I)) =
      (‖z‖ : ℂ) * (Complex.exp (-((u.arg : ℂ) * Complex.I)) *
        Complex.exp ((z.arg : ℂ) * Complex.I)) from by ring]
  rw [mul_assoc, ← Complex.exp_add, ← Complex.exp_add]
  congr 2
  push_cast
  ring
theorem cubicCoordinate_phase (n : ℕ) (hn : 3 ≤ n) (A B u : ℂ)
    (hu : ‖u‖ = 1) (θ h : ℝ) :
    cubicCoordinateTest n A B u (θ + A.arg / 2) h =
      cubicPhaseTest n ((n : ℝ) * (A.arg / 2) - u.arg)
        (B.arg - 3 * (A.arg / 2)) ‖A‖ ‖B‖ θ h := by
  let a := A.arg / 2
  let α := (n : ℝ) * a - u.arg
  let β := B.arg - 3 * a
  have hnat₂ : ((n - 2 : ℕ) : ℝ) = (n : ℝ) - 2 := by
    rw [cast_sub (by omega)]; norm_num
  have hnat₃ : ((n - 3 : ℕ) : ℝ) = (n : ℝ) - 3 := by
    rw [cast_sub hn]; norm_num
  have hE := polar_rotated_coefficient n 1 u hu θ a
  have hJ := polar_rotated_coefficient (n - 2) A u hu θ a
  have hB := polar_rotated_coefficient (n - 3) B u hu θ a
  simp only [mul_one, norm_one, Complex.ofReal_one, one_mul, Complex.arg_one, add_zero] at hE
  rw [hnat₂] at hJ
  rw [hnat₃] at hB
  have he : (n : ℝ) * θ + n * a - u.arg = n * θ + α := by dsimp [α]; ring
  have hj : ((n : ℝ) - 2) * θ + (n - 2) * a + A.arg - u.arg = (n - 2) * θ + α := by
    dsimp [a, α]; ring
  have hb : ((n : ℝ) - 3) * θ + (n - 3) * a + B.arg - u.arg = (n - 3) * θ + α + β := by
    dsimp [α, β]; ring
  rw [he] at hE
  rw [hj] at hJ
  rw [hb] at hB
  change cubicSliceTest _ _ _ h = cubicPhaseTest n α β ‖A‖ ‖B‖ θ h
  rw [hE, hJ, hB]
  simp only [mul_im, ofReal_re, ofReal_im, zero_mul, add_zero,
    exp_ofReal_mul_I_im]
  exact cubicSliceTest_phase_expansion n α β ‖A‖ ‖B‖ θ h
end EHP
end
section
namespace EHP
theorem cubicCoordinate_product (n : ℕ) (hn : 2 ≤ n) (A u v : ℂ)
    (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) :
    (u⁻¹ * v ^ n) * star (u⁻¹ * A * v ^ (n - 2)) = star A * v ^ 2 := by
  have hu' : u⁻¹ * star (u⁻¹) = 1 := by
    rw [star_def, mul_conj', norm_inv, hu]
    norm_num
  have hv' : v ^ (n - 2) * star (v ^ (n - 2)) = 1 := by
    rw [star_def, mul_conj', norm_pow, hv]
    norm_num
  have hp : v ^ n = v ^ (n - 2) * v ^ 2 := by
    rw [← pow_add, Nat.sub_add_cancel hn]
  calc
    _ = (u⁻¹ * star (u⁻¹)) * (v ^ (n - 2) * star (v ^ (n - 2))) *
        star A * v ^ 2 := by simp only [hp, star_mul]; ring
    _ = _ := by rw [hu', hv', one_mul, one_mul]
end EHP
end
section
open MeasureTheory
open scoped ENNReal
namespace EHP
def gridAngle (k : ℕ) : ℝ := (k : ℝ) * Real.pi / 256
def gridHeight (j : ℕ) : ℝ := -3 + 3 * (j : ℝ) / 128
end EHP
end
section
namespace EHP
def HasSecondBounds (f : ℝ → ℝ) (A B C : ℝ) : Prop :=
  ∃ f₁ f₂ : ℝ → ℝ,
    (∀ x, HasDerivAt f (f₁ x) x) ∧ (∀ x, HasDerivAt f₁ (f₂ x) x) ∧
    ∀ x, |f x| ≤ A ∧ |f₁ x| ≤ B ∧ |f₂ x| ≤ C
theorem HasSecondBounds.nonneg {f : ℝ → ℝ} {A B C : ℝ}
    (hf : HasSecondBounds f A B C) : 0 ≤ A ∧ 0 ≤ B ∧ 0 ≤ C := by
  obtain ⟨f₁, f₂, _, _, hb⟩ := hf
  exact ⟨(abs_nonneg _).trans (hb 0).1,
    (abs_nonneg _).trans (hb 0).2.1, (abs_nonneg _).trans (hb 0).2.2⟩
theorem HasSecondBounds.mono {f : ℝ → ℝ} {A B C A' B' C' : ℝ}
    (hf : HasSecondBounds f A B C) (hA : A ≤ A') (hB : B ≤ B') (hC : C ≤ C') :
    HasSecondBounds f A' B' C' := by
  obtain ⟨f₁, f₂, h₁, h₂, hb⟩ := hf
  exact ⟨f₁, f₂, h₁, h₂, fun x => ⟨(hb x).1.trans hA, (hb x).2.1.trans hB,
    (hb x).2.2.trans hC⟩⟩
theorem HasSecondBounds.add {f g : ℝ → ℝ} {A B C D E F : ℝ}
    (hf : HasSecondBounds f A B C) (hg : HasSecondBounds g D E F) :
    HasSecondBounds (fun x => f x + g x) (A + D) (B + E) (C + F) := by
  obtain ⟨f₁, f₂, hf₁, hf₂, hfb⟩ := hf
  obtain ⟨g₁, g₂, hg₁, hg₂, hgb⟩ := hg
  refine ⟨fun x => f₁ x + g₁ x, fun x => f₂ x + g₂ x,
    fun x => (hf₁ x).fun_add (hg₁ x), fun x => (hf₂ x).fun_add (hg₂ x), ?_⟩
  intro x
  exact ⟨(abs_add_le _ _).trans (add_le_add (hfb x).1 (hgb x).1),
    (abs_add_le _ _).trans (add_le_add (hfb x).2.1 (hgb x).2.1),
    (abs_add_le _ _).trans (add_le_add (hfb x).2.2 (hgb x).2.2)⟩
theorem HasSecondBounds.const_mul {f : ℝ → ℝ} {A B C : ℝ}
    (hf : HasSecondBounds f A B C) (c : ℝ) :
    HasSecondBounds (fun x => c * f x) (|c| * A) (|c| * B) (|c| * C) := by
  obtain ⟨f₁, f₂, h₁, h₂, hb⟩ := hf
  refine ⟨fun x => c * f₁ x, fun x => c * f₂ x,
    fun x => (h₁ x).const_mul c, fun x => (h₂ x).const_mul c, ?_⟩
  intro x
  simp only [abs_mul]
  exact ⟨mul_le_mul_of_nonneg_left (hb x).1 (abs_nonneg _),
    mul_le_mul_of_nonneg_left (hb x).2.1 (abs_nonneg _),
    mul_le_mul_of_nonneg_left (hb x).2.2 (abs_nonneg _)⟩
theorem HasSecondBounds.mul {f g : ℝ → ℝ} {A B C D E F : ℝ}
    (hf : HasSecondBounds f A B C) (hg : HasSecondBounds g D E F) :
    HasSecondBounds (fun x => f x * g x) (A * D) (B * D + A * E)
      (C * D + 2 * B * E + A * F) := by
  obtain ⟨f₁, f₂, hf₁, hf₂, hfb⟩ := hf
  obtain ⟨g₁, g₂, hg₁, hg₂, hgb⟩ := hg
  refine ⟨fun x => f₁ x * g x + f x * g₁ x,
    fun x => (f₂ x * g x + f₁ x * g₁ x) + (f₁ x * g₁ x + f x * g₂ x),
    fun x => (hf₁ x).fun_mul (hg₁ x),
    fun x => ((hf₂ x).fun_mul (hg₁ x)).fun_add ((hf₁ x).fun_mul (hg₂ x)), ?_⟩
  intro x
  have hm {a b A B : ℝ} (ha : |a| ≤ A) (hb : |b| ≤ B) : |a * b| ≤ A * B := by
    rw [abs_mul]
    exact mul_le_mul ha hb (abs_nonneg _) ((abs_nonneg _).trans ha)
  refine ⟨hm (hfb x).1 (hgb x).1, ?_, ?_⟩
  · exact (abs_add_le _ _).trans
      (add_le_add (hm (hfb x).2.1 (hgb x).1) (hm (hfb x).1 (hgb x).2.1))
  · calc
      _ ≤ (|f₂ x * g x| + |f₁ x * g₁ x|) + (|f₁ x * g₁ x| + |f x * g₂ x|) :=
        (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) (abs_add_le _ _))
      _ ≤ (C * D + B * E) + (B * E + A * F) :=
        add_le_add (add_le_add (hm (hfb x).2.2 (hgb x).1) (hm (hfb x).2.1 (hgb x).2.1))
          (add_le_add (hm (hfb x).2.1 (hgb x).2.1) (hm (hfb x).1 (hgb x).2.2))
      _ = _ := by ring
theorem hasSecondBounds_const (c : ℝ) : HasSecondBounds (fun _ : ℝ => c) |c| 0 0 := by
  exact ⟨fun _ => 0, fun _ => 0, fun _ => hasDerivAt_const _ _,
    fun _ => hasDerivAt_const _ _, fun _ => by simp⟩
theorem hasSecondBounds_sin_affine (k b : ℝ) :
    HasSecondBounds (fun x : ℝ => sin (k * x + b)) 1 |k| (k ^ 2) := by
  have ha (x : ℝ) : HasDerivAt (fun t : ℝ => k * t + b) k x := by
    simpa using ((hasDerivAt_id x).const_mul k).add_const b
  refine ⟨fun x => k * cos (k * x + b), fun x => -k ^ 2 * sin (k * x + b), ?_, ?_, ?_⟩
  · intro x
    refine ((hasDerivAt_sin (k * x + b)).comp x (ha x)).congr_deriv ?_
    first | (simp only [comp_apply, comp_def]; ring) | ring
  · intro x
    refine (((Real.hasDerivAt_cos (k * x + b)).comp x (ha x)).const_mul k).congr_deriv ?_
    first | (simp only [comp_apply, comp_def, neg_mul]; ring) | ring
  · intro x
    refine ⟨abs_sin_le_one _, ?_, ?_⟩
    · rw [abs_mul]
      simpa using mul_le_mul_of_nonneg_left (abs_cos_le_one (k * x + b)) (abs_nonneg k)
    · rw [abs_mul, abs_neg, abs_of_nonneg (sq_nonneg k)]
      simpa using mul_le_mul_of_nonneg_left (abs_sin_le_one (k * x + b)) (sq_nonneg k)
theorem hasSecondBounds_cos_affine (k b : ℝ) :
    HasSecondBounds (fun x : ℝ => cos (k * x + b)) 1 |k| (k ^ 2) := by
  have ha (x : ℝ) : HasDerivAt (fun t : ℝ => k * t + b) k x := by
    simpa using ((hasDerivAt_id x).const_mul k).add_const b
  refine ⟨fun x => -k * sin (k * x + b), fun x => -k ^ 2 * cos (k * x + b), ?_, ?_, ?_⟩
  · intro x
    refine ((Real.hasDerivAt_cos (k * x + b)).comp x (ha x)).congr_deriv ?_
    first | (simp only [comp_apply, comp_def, neg_mul]; ring) | ring
  · intro x
    refine (((hasDerivAt_sin (k * x + b)).comp x (ha x)).const_mul (-k)).congr_deriv ?_
    first | (simp only [comp_apply, comp_def, neg_mul]; ring) | ring
  · intro x
    refine ⟨abs_cos_le_one _, ?_, ?_⟩
    · rw [abs_mul, abs_neg]
      simpa using mul_le_mul_of_nonneg_left (abs_sin_le_one (k * x + b)) (abs_nonneg k)
    · rw [abs_mul, abs_neg, abs_of_nonneg (sq_nonneg k)]
      simpa using mul_le_mul_of_nonneg_left (abs_cos_le_one (k * x + b)) (sq_nonneg k)
theorem HasSecondBounds.mul_frequency {f g : ℝ → ℝ} {k l : ℝ}
    (hf : HasSecondBounds f 1 k (k ^ 2)) (hg : HasSecondBounds g 1 l (l ^ 2)) :
    HasSecondBounds (fun x => f x * g x) 1 (k + l) ((k + l) ^ 2) := by
  convert hf.mul hg using 1 <;> ring
theorem hasSecondBounds_sin_sq_affine (k b : ℝ) :
    HasSecondBounds (fun x : ℝ => sin (k * x + b) ^ 2) 1 |k| (2 * k ^ 2) := by
  have ha (x : ℝ) : HasDerivAt (fun t : ℝ => k * t + b) k x := by
    simpa using ((hasDerivAt_id x).const_mul k).add_const b
  refine ⟨fun x => k * sin (2 * (k * x + b)),
    fun x => 2 * k ^ 2 * cos (2 * (k * x + b)), ?_, ?_, ?_⟩
  · intro x
    refine (((hasDerivAt_sin (k * x + b)).comp x (ha x)).fun_pow 2).congr_deriv ?_
    first | (simp only [comp_apply, comp_def, Real.sin_two_mul]; ring) | ring
  · intro x
    refine (((hasDerivAt_sin (2 * (k * x + b))).comp x ((ha x).const_mul 2)).const_mul k).congr_deriv ?_
    first | (simp only [comp_apply, comp_def]; ring) | ring
  · intro x
    refine ⟨?_, ?_, ?_⟩
    · rw [abs_of_nonneg (sq_nonneg _)]
      nlinarith [Real.sin_sq_add_cos_sq (k * x + b), sq_nonneg (cos (k * x + b))]
    · rw [abs_mul]
      simpa using mul_le_mul_of_nonneg_left (abs_sin_le_one (2 * (k * x + b))) (abs_nonneg k)
    · rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ 2 * k ^ 2)]
      simpa using mul_le_mul_of_nonneg_left (abs_cos_le_one (2 * (k * x + b)))
        (show 0 ≤ 2 * k ^ 2 by positivity)
theorem HasSecondBounds.interpolation {f : ℝ → ℝ} {A B C : ℝ}
    (hf : HasSecondBounds f A B C) (a b t : ℝ) (hab : a ≤ b) (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    (1 - t) * f a + t * f b - C * (b - a) ^ 2 / 8 ≤ f ((1 - t) * a + t * b) := by
  have hC := hf.nonneg.2.2
  obtain ⟨f₁, f₂, h₁, h₂, hb⟩ := hf
  exact interpolation_lower_bound f f₁ f₂ a b C t hab hC ht
    (continuous_iff_continuousAt.2 (fun x => (h₁ x).continuousAt)).continuousOn
    (fun x _ => h₁ x) (fun x _ => h₂ x)
    (fun x _ => (le_abs_self _).trans (hb x).2.2)
end EHP
end
section
namespace EHP
def cubicAngularError (n f g r : ℝ) : ℝ :=
  (4 * n - 6) ^ 2 * (g ^ 2 + 4 * f ^ 3 / 27) +
  2 * (2 * n - 1) ^ 2 * f * g * r +
  (8 + 8 / 3 * (n - 2) ^ 2) * f ^ 2 * r ^ 2 +
  (4 * n - 6) ^ 2 * g * r ^ 3 + 16 * f * r ^ 4
theorem cubicAngularError_nonneg (n f g r : ℝ) (hf : 0 ≤ f) (hg : 0 ≤ g) (hr : 0 ≤ r) :
    0 ≤ cubicAngularError n f g r := by unfold cubicAngularError; positivity
theorem cubicAngularError_mono (n f g r F G R : ℝ)
    (hf : 0 ≤ f) (hg : 0 ≤ g) (hr : 0 ≤ r) (hF : f ≤ F) (hG : g ≤ G) (hR : r ≤ R) :
    cubicAngularError n f g r ≤ cubicAngularError n F G R := by
  have hF0 : 0 ≤ F := hf.trans hF
  have hG0 : 0 ≤ G := hg.trans hG
  have hR0 : 0 ≤ R := hr.trans hR
  unfold cubicAngularError
  gcongr
theorem cubicPhase_angular_bounds (n α β f g h : ℝ) (hn : 4 ≤ n) (hf : 0 ≤ f) (hg : 0 ≤ g) :
    ∃ A B : ℝ, HasSecondBounds (fun θ : ℝ => cubicPhaseTest n α β f g θ h)
      A B (cubicAngularError n f g |h|) := by
  have s₀ : HasSecondBounds (fun θ : ℝ => sin (n * θ + α)) 1 n (n ^ 2) := by
    simpa only [abs_of_nonneg (show 0 ≤ n by linarith)] using hasSecondBounds_sin_affine n α
  have s₁ : HasSecondBounds (fun θ : ℝ => sin ((n - 2) * θ + α)) 1 (n - 2) ((n - 2) ^ 2) := by
    simpa only [abs_of_nonneg (show 0 ≤ n - 2 by linarith)] using hasSecondBounds_sin_affine (n - 2) α
  have s₂ : HasSecondBounds (fun θ : ℝ => sin ((n - 3) * θ + (α + β))) 1 (n - 3) ((n - 3) ^ 2) := by
    simpa only [abs_of_nonneg (show 0 ≤ n - 3 by linarith)] using hasSecondBounds_sin_affine (n - 3) (α + β)
  have s : HasSecondBounds (fun θ : ℝ => sin (2 * θ)) 1 2 (2 ^ 2) := by
    simpa using hasSecondBounds_sin_affine 2 0
  have c₀ : HasSecondBounds (fun θ : ℝ => cos (n * θ + α)) 1 n (n ^ 2) := by
    simpa only [abs_of_nonneg (show 0 ≤ n by linarith)] using hasSecondBounds_cos_affine n α
  have c : HasSecondBounds (fun θ : ℝ => cos (2 * θ)) 1 2 (2 ^ 2) := by
    simpa using hasSecondBounds_cos_affine 2 0
  have sqs : HasSecondBounds (fun θ : ℝ => sin (2 * θ) ^ 2) 1 2 (2 * 2 ^ 2) := by
    simpa using hasSecondBounds_sin_sq_affine 2 0
  have sqs₁ : HasSecondBounds (fun θ : ℝ => sin ((n - 2) * θ + α) ^ 2)
      1 (n - 2) (2 * (n - 2) ^ 2) := by
    simpa only [abs_of_nonneg (show 0 ≤ n - 2 by linarith)] using
      hasSecondBounds_sin_sq_affine (n - 2) α
  have t₀ := ((s₀.mul_frequency s₀).mul_frequency (s₂.mul_frequency s₂)).const_mul (g ^ 2)
  have t₁ := (s₀.mul_frequency (s₁.mul_frequency (s₁.mul_frequency s₁))).const_mul (4 / 27 * f ^ 3)
  have t₂ := ((s.mul_frequency s₀).mul_frequency s₂).const_mul (2 * h * f * g)
  have t₃ := sqs.const_mul (h ^ 2 * f ^ 2)
  have t₄ := sqs₁.const_mul (-4 / 3 * h ^ 2 * f ^ 2)
  have t₅ := (c₀.mul_frequency s₂).const_mul (4 * h ^ 3 * g)
  have t₆ := c.const_mul (4 * h ^ 4 * f)
  have t₇ := hasSecondBounds_const (-4 * h ^ 6)
  have H := ((((((t₀.add t₁).add t₂).add t₃).add t₄).add t₅).add t₆).add t₇
  have HC : (|g ^ 2| * (n + n + (n - 3 + (n - 3))) ^ 2 +
      |4 / 27 * f ^ 3| * (n + (n - 2 + (n - 2 + (n - 2)))) ^ 2 +
      |2 * h * f * g| * (2 + n + (n - 3)) ^ 2 + |h ^ 2 * f ^ 2| * (2 * 2 ^ 2) +
      |-4 / 3 * h ^ 2 * f ^ 2| * (2 * (n - 2) ^ 2) +
      |4 * h ^ 3 * g| * (n + (n - 3)) ^ 2 + |4 * h ^ 4 * f| * 2 ^ 2 + 0) =
      cubicAngularError n f g |h| := by
    simp only [cubicAngularError, abs_mul, abs_div, abs_pow, abs_of_nonneg hf,
      abs_of_nonneg hg, abs_neg]
    norm_num
    ring
  rw [HC] at H
  have HF : (fun x : ℝ =>
      g ^ 2 * (sin (n * x + α) * sin (n * x + α) *
        (sin ((n - 3) * x + (α + β)) * sin ((n - 3) * x + (α + β)))) +
      4 / 27 * f ^ 3 * (sin (n * x + α) * (sin ((n - 2) * x + α) *
        (sin ((n - 2) * x + α) * sin ((n - 2) * x + α)))) +
      2 * h * f * g * (sin (2 * x) * sin (n * x + α) * sin ((n - 3) * x + (α + β))) +
      h ^ 2 * f ^ 2 * sin (2 * x) ^ 2 + -4 / 3 * h ^ 2 * f ^ 2 * sin ((n - 2) * x + α) ^ 2 +
      4 * h ^ 3 * g * (cos (n * x + α) * sin ((n - 3) * x + (α + β))) +
      4 * h ^ 4 * f * cos (2 * x) + -4 * h ^ 6) =
      (fun θ : ℝ => cubicPhaseTest n α β f g θ h) := by
    funext θ
    dsimp [cubicPhaseTest]
    simp only [add_assoc]
    ring
  rw [HF] at H
  exact ⟨_, _, H⟩
theorem cubicPhase_angular_interpolation (n α β f g F G h r a b t : ℝ)
    (hn : 4 ≤ n) (hf : 0 ≤ f) (hg : 0 ≤ g) (hF : f ≤ F) (hG : g ≤ G)
    (hr : |h| ≤ r) (hab : a ≤ b) (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    (1 - t) * cubicPhaseTest n α β f g a h + t * cubicPhaseTest n α β f g b h -
      cubicAngularError n F G r * (b - a) ^ 2 / 8 ≤
    cubicPhaseTest n α β f g ((1 - t) * a + t * b) h := by
  obtain ⟨A, B, H⟩ := cubicPhase_angular_bounds n α β f g h hn hf hg
  exact (H.mono le_rfl le_rfl
    (cubicAngularError_mono n f g |h| F G r hf hg (abs_nonneg h) hF hG hr)).interpolation a b t hab ht
end EHP
end
section
namespace EHP
theorem sexticDeficit_interpolation (a₀ a₁ a₂ a₃ a₄ f g r v a b t : ℝ)
    (hf : 0 ≤ f) (hg : 0 ≤ g) (hv : 0 ≤ v)
    (h₂ : a₂ ≤ f ^ 2) (h₃ : |a₃| ≤ 4 * g) (h₄ : a₄ ≤ 4 * f)
    (hab : a ≤ b) (ht : t ∈ Set.Icc (0 : ℝ) 1)
    (hcell : ∀ h ∈ Set.Icc a b, v ≤ |h| ∧ |h| ≤ r) :
    (1 - t) * sexticDeficit a₀ a₁ a₂ a₃ a₄ a + t * sexticDeficit a₀ a₁ a₂ a₃ a₄ b -
      max 0 (48 * f * r ^ 2 + 24 * g * r + 2 * f ^ 2 - 120 * v ^ 4) * (b - a) ^ 2 / 8 ≤
    sexticDeficit a₀ a₁ a₂ a₃ a₄ ((1 - t) * a + t * b) := by
  apply interpolation_lower_bound _ (sexticDeficitFirst a₁ a₂ a₃ a₄)
    (sexticDeficitSecond a₂ a₃ a₄) a b _ t hab (le_max_left _ _) ht
  · exact (show Continuous (sexticDeficit a₀ a₁ a₂ a₃ a₄) from
      continuous_iff_continuousAt.2 (fun h => (sexticDeficit_hasDerivAt a₀ a₁ a₂ a₃ a₄ h).continuousAt)).continuousOn
  · exact fun h _ => sexticDeficit_hasDerivAt a₀ a₁ a₂ a₃ a₄ h
  · exact fun h _ => sexticDeficitFirst_hasDerivAt a₁ a₂ a₃ a₄ h
  · intro h hh
    exact sexticDeficitSecond_upper_bound a₂ a₃ a₄ f g r v h hf hg hv h₂ h₃ h₄
      (hcell h ⟨hh.1.le, hh.2.le⟩).1 (hcell h ⟨hh.1.le, hh.2.le⟩).2
theorem cubicPhase_height_interpolation (n α β f g F G θ r v a b t : ℝ)
    (hf : 0 ≤ f) (hg : 0 ≤ g) (hF : f ≤ F) (hG : g ≤ G) (hv : 0 ≤ v)
    (hab : a ≤ b) (ht : t ∈ Set.Icc (0 : ℝ) 1)
    (hcell : ∀ h ∈ Set.Icc a b, v ≤ |h| ∧ |h| ≤ r) :
    (1 - t) * cubicPhaseTest n α β f g θ a + t * cubicPhaseTest n α β f g θ b -
      max 0 (48 * F * r ^ 2 + 24 * G * r + 2 * F ^ 2 - 120 * v ^ 4) * (b - a) ^ 2 / 8 ≤
    cubicPhaseTest n α β f g θ ((1 - t) * a + t * b) := by
  have hc := cubicPhase_height_coeff_bounds n α β f g θ hf hg
  rw [cubicPhaseTest_as_sextic]
  apply sexticDeficit_interpolation _ _ _ _ _ F G r v a b t (hf.trans hF) (hg.trans hG) hv
  exacts [hc.1.trans (by nlinarith), hc.2.1.trans (by linarith), hc.2.2.trans (by linarith), hab, ht, hcell]
end EHP
end
section
namespace EHP
theorem interval_lower_bound_from_interpolation (f : ℝ → ℝ) (a b E m : ℝ)
    (hab : a ≤ b) (hE : 0 ≤ E)
    (hinterp : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      (1 - t) * f a + t * f b - E ≤ f ((1 - t) * a + t * b))
    (ha : m ≤ f a) (hb : m ≤ f b) :
    ∀ x ∈ Set.Icc a b, m - E ≤ f x := by
  intro x hx
  rcases hab.eq_or_lt with heq | hlt
  · have hxa : x = a := by linarith [hx.1, hx.2]
    rw [hxa]
    linarith
  · let t := (x - a) / (b - a)
    have hw : 0 < b - a := sub_pos.2 hlt
    have ht : t ∈ Set.Icc (0 : ℝ) 1 :=
      ⟨div_nonneg (sub_nonneg.2 hx.1) hw.le,
        (div_le_one hw).2 (by linarith [hx.2])⟩
    have heq : (1 - t) * a + t * b = x := by
      dsimp [t]
      field_simp
      ring
    have hh := hinterp t ht
    rw [heq] at hh
    nlinarith [mul_nonneg (sub_nonneg.2 ht.2) (sub_nonneg.2 ha),
      mul_nonneg ht.1 (sub_nonneg.2 hb)]
end EHP
end
section
namespace EHP
theorem rectangle_lower_bound (F : ℝ → ℝ → ℝ) (a b c d Eθ Eh m : ℝ)
    (hab : a ≤ b) (hcd : c ≤ d) (hEθ : 0 ≤ Eθ) (hEh : 0 ≤ Eh)
    (hθ : ∀ h ∈ Set.Icc c d, ∀ t ∈ Set.Icc (0 : ℝ) 1,
      (1 - t) * F a h + t * F b h - Eθ ≤ F ((1 - t) * a + t * b) h)
    (hh : ∀ θ ∈ Set.Icc a b, ∀ t ∈ Set.Icc (0 : ℝ) 1,
      (1 - t) * F θ c + t * F θ d - Eh ≤ F θ ((1 - t) * c + t * d))
    (hac : m ≤ F a c) (had : m ≤ F a d) (hbc : m ≤ F b c) (hbd : m ≤ F b d) :
    ∀ θ ∈ Set.Icc a b, ∀ h ∈ Set.Icc c d, m - Eh - Eθ ≤ F θ h := by
  intro θ hθmem h hhmem
  have hleft : m - Eh ≤ F a h := interval_lower_bound_from_interpolation
    (F a) c d Eh m hcd hEh (hh a ⟨le_rfl, hab⟩) hac had h hhmem
  have hright : m - Eh ≤ F b h := interval_lower_bound_from_interpolation
    (F b) c d Eh m hcd hEh (hh b ⟨hab, le_rfl⟩) hbc hbd h hhmem
  exact interval_lower_bound_from_interpolation (fun θ => F θ h) a b Eθ (m - Eh)
    hab hEθ (hθ h hhmem) hleft hright θ hθmem
theorem cubicPhase_positive_on_rectangle
    (n α β f g F G r v a b c d m : ℝ)
    (hn : 4 ≤ n) (hf : 0 ≤ f) (hg : 0 ≤ g) (hF : f ≤ F) (hG : g ≤ G) (hv : 0 ≤ v)
    (hab : a ≤ b) (hcd : c ≤ d)
    (hcell : ∀ h ∈ Set.Icc c d, v ≤ |h| ∧ |h| ≤ r)
    (hac : m ≤ cubicPhaseTest n α β f g a c) (had : m ≤ cubicPhaseTest n α β f g a d)
    (hbc : m ≤ cubicPhaseTest n α β f g b c) (hbd : m ≤ cubicPhaseTest n α β f g b d)
    (hm : (cubicAngularError n F G r * (b - a) ^ 2 +
      max 0 (48 * F * r ^ 2 + 24 * G * r + 2 * F ^ 2 - 120 * v ^ 4) * (d - c) ^ 2) / 8 < m) :
    ∀ θ ∈ Set.Icc a b, ∀ h ∈ Set.Icc c d, 0 < cubicPhaseTest n α β f g θ h := by
  have hr : 0 ≤ r := (abs_nonneg c).trans (hcell c ⟨le_rfl, hcd⟩).2
  have haerr := cubicAngularError_nonneg n F G r (hf.trans hF) (hg.trans hG) hr
  have H := rectangle_lower_bound (cubicPhaseTest n α β f g) a b c d
    (cubicAngularError n F G r * (b - a) ^ 2 / 8)
    (max 0 (48 * F * r ^ 2 + 24 * G * r + 2 * F ^ 2 - 120 * v ^ 4) * (d - c) ^ 2 / 8) m
    hab hcd (by positivity) (by positivity)
    (fun h hh t ht => cubicPhase_angular_interpolation n α β f g F G h r a b t
      hn hf hg hF hG (hcell h hh).2 hab ht)
    (fun θ _ t ht => cubicPhase_height_interpolation n α β f g F G θ r v c d t
      hf hg hF hG hv hcd ht hcell) hac had hbc hbd
  intro θ hθ h hh
  have H' := H θ hθ h hh
  linarith
end EHP
end
section
namespace EHP
theorem cubicCoordinate_positive_on_rectangle
    (n : ℕ) (A B u : ℂ) (F G r v a b c d m : ℝ)
    (hn : 4 ≤ n) (hu : ‖u‖ = 1) (hF : ‖A‖ ≤ F) (hG : ‖B‖ ≤ G) (hv : 0 ≤ v)
    (hab : a ≤ b) (hcd : c ≤ d)
    (hcell : ∀ h ∈ Set.Icc c d, v ≤ |h| ∧ |h| ≤ r)
    (hac : m ≤ cubicCoordinateTest n A B u a c)
    (had : m ≤ cubicCoordinateTest n A B u a d)
    (hbc : m ≤ cubicCoordinateTest n A B u b c)
    (hbd : m ≤ cubicCoordinateTest n A B u b d)
    (hm : (cubicAngularError n F G r * (b - a) ^ 2 +
      max 0 (48 * F * r ^ 2 + 24 * G * r + 2 * F ^ 2 - 120 * v ^ 4) * (d - c) ^ 2) / 8 < m) :
    ∀ θ ∈ Set.Icc a b, ∀ h ∈ Set.Icc c d, 0 < cubicCoordinateTest n A B u θ h := by
  let s := A.arg / 2
  let α := (n : ℝ) * s - u.arg
  let β := B.arg - 3 * s
  have he (x h : ℝ) : cubicCoordinateTest n A B u x h =
      cubicPhaseTest n α β ‖A‖ ‖B‖ (x - s) h := by
    simpa only [s, α, β, sub_add_cancel] using cubicCoordinate_phase n (by omega) A B u hu (x - s) h
  rw [he] at hac had hbc hbd
  have herror : (cubicAngularError n F G r * ((b - s) - (a - s)) ^ 2 +
      max 0 (48 * F * r ^ 2 + 24 * G * r + 2 * F ^ 2 - 120 * v ^ 4) * (d - c) ^ 2) / 8 < m := by
    simpa only [sub_sub_sub_cancel_right] using hm
  have H := cubicPhase_positive_on_rectangle n α β ‖A‖ ‖B‖ F G r v
    (a - s) (b - s) c d m (by exact_mod_cast hn) (norm_nonneg _) (norm_nonneg _)
    hF hG hv (sub_le_sub_right hab s) hcd hcell hac had hbc hbd herror
  intro θ hθ h hh
  rw [he]
  exact H (θ - s) ⟨sub_le_sub_right hθ.1 s, sub_le_sub_right hθ.2 s⟩ h hh
theorem cubicCoordinate_positive_of_strict_vertices
    (n : ℕ) (A B u : ℂ) (F G r v a b c d e : ℝ)
    (hn : 4 ≤ n) (hu : ‖u‖ = 1) (hF : ‖A‖ ≤ F) (hG : ‖B‖ ≤ G) (hv : 0 ≤ v)
    (hab : a ≤ b) (hcd : c ≤ d)
    (hcell : ∀ h ∈ Set.Icc c d, v ≤ |h| ∧ |h| ≤ r)
    (he : (cubicAngularError n F G r * (b - a) ^ 2 +
      max 0 (48 * F * r ^ 2 + 24 * G * r + 2 * F ^ 2 - 120 * v ^ 4) * (d - c) ^ 2) / 8 ≤ e)
    (hac : e < cubicCoordinateTest n A B u a c)
    (had : e < cubicCoordinateTest n A B u a d)
    (hbc : e < cubicCoordinateTest n A B u b c)
    (hbd : e < cubicCoordinateTest n A B u b d) :
    ∀ θ ∈ Set.Icc a b, ∀ h ∈ Set.Icc c d, 0 < cubicCoordinateTest n A B u θ h := by
  let m := min (min (cubicCoordinateTest n A B u a c) (cubicCoordinateTest n A B u a d))
    (min (cubicCoordinateTest n A B u b c) (cubicCoordinateTest n A B u b d))
  have hm : e < m := lt_min (lt_min hac had) (lt_min hbc hbd)
  exact cubicCoordinate_positive_on_rectangle n A B u F G r v a b c d m
    hn hu hF hG hv hab hcd hcell
    ((min_le_left _ _).trans (min_le_left _ _))
    ((min_le_left _ _).trans (min_le_right _ _))
    ((min_le_right _ _).trans (min_le_left _ _))
    ((min_le_right _ _).trans (min_le_right _ _)) (he.trans_lt hm)
end EHP
end
section
open Inclusion
namespace EHP
def rationalGridHeight (j : ℕ) : ℚ := -3 + 3 * (j : ℚ) / 128
def rationalAngularError (n : ℕ) (F G r : ℚ) : ℚ :=
  (4 * (n : ℚ) - 6) ^ 2 * (G ^ 2 + 4 * F ^ 3 / 27) +
  2 * (2 * (n : ℚ) - 1) ^ 2 * F * G * r +
  (8 + 8 / 3 * ((n : ℚ) - 2) ^ 2) * F ^ 2 * r ^ 2 +
  (4 * (n : ℚ) - 6) ^ 2 * G * r ^ 3 + 16 * F * r ^ 4
theorem rationalGridHeight_cast (j : ℕ) : (rationalGridHeight j : ℝ) = gridHeight j := by
  norm_num [rationalGridHeight, gridHeight]
theorem rationalAngularError_cast (n : ℕ) (F G r : ℚ) :
    (rationalAngularError n F G r : ℝ) = cubicAngularError n F G r := by
  norm_num [rationalAngularError, cubicAngularError]
def gridHeightEnclosure (j : ℕ) : DInterval Dyadic :=
  IntervalDyadicReal.rat (rationalGridHeight j) 60
theorem gridHeightEnclosure_correct (j : ℕ) : gridHeight j ∈ gridHeightEnclosure j := by
  rw [← rationalGridHeight_cast]
  exact IntervalDyadicReal.ratCast_mem _ _
end EHP
end
section
open Inclusion
open scoped ENNReal
namespace EHP
def quarticGammaBox (Z : ComplexDyadicInterval) (prec : ℕ) : DInterval Dyadic :=
  sqrtDyadicInterval (sqrtDyadicInterval
    ((IntervalDyadicReal.rat (3 / 8) prec).mul
      (positiveInverseInterval (Z.norm prec) prec)) prec) prec
theorem quarticGammaBox_correct (Z : ComplexDyadicInterval) (prec : ℕ) (ζ : ℂ)
    (hζ : Z.Contains ζ) :
    Real.sqrt (Real.sqrt (3 / (8 * ‖ζ‖))) ∈ quarticGammaBox Z prec := by
  have H := sqrtDyadicInterval_correct _ prec _ (sqrtDyadicInterval_correct _ prec _
    (IntervalDyadicReal.mul_mem (IntervalDyadicReal.ratCast_mem (3 / 8) prec)
      (positiveInverseInterval_correct _ prec _ (ComplexDyadicInterval.norm_correct Z ζ hζ prec))))
  have he : (3 : ℝ) / (8 * ‖ζ‖) = (3 / 8 : ℝ) * ‖ζ‖⁻¹ := by
    simp only [div_eq_mul_inv, mul_inv_rev]
    ring
  norm_num only [Rat.cast_div, Rat.cast_ofNat] at H
  simpa only [he, quarticGammaBox] using H
end EHP
end
section
open Inclusion
namespace EHP
def complexBoxEnclosureCheck (I J : ComplexDyadicInterval) : Bool :=
  intervalEnclosureCheck I.re J.re && intervalEnclosureCheck I.im J.im
theorem complexBoxEnclosureCheck_sound (I J : ComplexDyadicInterval)
    (hcheck : complexBoxEnclosureCheck I J = true) (z : ℂ) (hz : I.Contains z) : J.Contains z := by
  simp only [complexBoxEnclosureCheck, and_eq_true] at hcheck
  exact ⟨intervalEnclosureCheck_sound I.re J.re hcheck.1 z.re hz.1,
    intervalEnclosureCheck_sound I.im J.im hcheck.2 z.im hz.2⟩
structure QuarticInput where
  E : ComplexDyadicInterval
  J : ComplexDyadicInterval
  C : ComplexDyadicInterval
  Z : ComplexDyadicInterval
  F : ℚ
  G : ℚ
  gamma : ℚ
def intervalLeCheck (I J : DInterval Dyadic) : Bool := (I.le J).isTrue
theorem intervalLeCheck_sound (I J : DInterval Dyadic) (x y : ℝ)
    (hx : x ∈ I) (hy : y ∈ J) (hc : intervalLeCheck I J = true) : x ≤ y :=
  true_of_mem_intervalBool_eq_true (IntervalDyadicReal.le_mem hx hy)
    (IntervalBool.eq_true_of_isTrue_eq_true hc)
def quarticInputCheck (Z : ComplexDyadicInterval) (prec : ℕ) (a : QuarticInput) : Bool :=
  complexBoxEnclosureCheck (quarticUnitBox Z prec) a.E &&
  complexBoxEnclosureCheck ((quarticUnitBox Z prec).mul (quarticABox Z prec)) a.J &&
  complexBoxEnclosureCheck ((quarticUnitBox Z prec).mul (quarticBBox Z prec)) a.C &&
  complexBoxEnclosureCheck (quarticABox Z prec).conjugate a.Z &&
  intervalLeCheck ((quarticABox Z prec).norm prec) (IntervalDyadicReal.rat a.F prec) &&
  intervalLeCheck ((quarticBBox Z prec).norm prec) (IntervalDyadicReal.rat a.G prec) &&
  intervalLeCheck (IntervalDyadicReal.rat a.gamma prec) (quarticGammaBox Z prec) &&
  decide (0 ≤ a.gamma)
theorem quarticInputCheck_sound (Z : ComplexDyadicInterval) (prec : ℕ) (a : QuarticInput)
    (hcheck : quarticInputCheck Z prec a = true) (ζ : ℂ) (hζ : Z.Contains ζ) (hζ0 : ζ ≠ 0) :
    let A := -1 - ζ ^ 2 / 3
    let B := 2 * ζ / 3 - 2 * ζ ^ 3 / 27
    let u := ζ / (‖ζ‖ : ℂ)
    a.E.Contains u⁻¹ ∧ a.J.Contains (u⁻¹ * A) ∧ a.C.Contains (u⁻¹ * B) ∧
      a.Z.Contains (star A) ∧ ‖A‖ ≤ (a.F : ℝ) ∧ ‖B‖ ≤ (a.G : ℝ) ∧
      (a.gamma : ℝ) ≤ Real.sqrt (Real.sqrt (3 / (8 * ‖ζ‖))) ∧ 0 ≤ (a.gamma : ℝ) := by
  dsimp only
  simp only [quarticInputCheck, and_eq_true, decide_eq_true_eq] at hcheck
  rcases hcheck with ⟨⟨⟨⟨⟨⟨⟨hE, hJ⟩, hC⟩, hZ⟩, hF⟩, hG⟩, hgamma⟩, hpos⟩
  obtain ⟨hE', hJ', hC', hZ'⟩ := quartic_coefficient_boxes_correct Z prec ζ hζ hζ0
  exact ⟨complexBoxEnclosureCheck_sound _ _ hE _ hE',
    complexBoxEnclosureCheck_sound _ _ hJ _ hJ',
    complexBoxEnclosureCheck_sound _ _ hC _ hC',
    complexBoxEnclosureCheck_sound _ _ hZ _ hZ',
    intervalLeCheck_sound _ _ _ _
      (ComplexDyadicInterval.norm_correct _ _ (quarticABox_correct Z prec ζ hζ) prec)
      (IntervalDyadicReal.ratCast_mem a.F prec) hF,
    intervalLeCheck_sound _ _ _ _
      (ComplexDyadicInterval.norm_correct _ _ (quarticBBox_correct Z prec ζ hζ) prec)
      (IntervalDyadicReal.ratCast_mem a.G prec) hG,
    intervalLeCheck_sound _ _ _ _ (IntervalDyadicReal.ratCast_mem a.gamma prec)
      (quarticGammaBox_correct Z prec ζ hζ) hgamma,
    Rat.cast_nonneg.2 hpos⟩
end EHP
end
section
open Inclusion
namespace EHP
def gridRectangleRadius (j₀ j₁ : ℕ) : ℚ :=
  max |rationalGridHeight j₀| |rationalGridHeight j₁|
def gridRectangleDistance (j₀ j₁ : ℕ) : ℚ :=
  max 0 (max (rationalGridHeight j₀) (-rationalGridHeight j₁))
def gridRectangleError (n k₀ k₁ j₀ j₁ : ℕ) (F G : ℚ) : ℚ :=
  let r := gridRectangleRadius j₀ j₁
  let v := gridRectangleDistance j₀ j₁
  (10 * rationalAngularError n F G r * (((k₁ : ℚ) - k₀) / 256) ^ 2 +
    max 0 (48 * F * r ^ 2 + 24 * G * r + 2 * F ^ 2 - 120 * v ^ 4) *
      (rationalGridHeight j₁ - rationalGridHeight j₀) ^ 2) / 8
theorem gridRectangle_height_bounds (j₀ j₁ : ℕ) (h : ℝ)
    (hh : h ∈ Set.Icc (gridHeight j₀) (gridHeight j₁)) :
    (gridRectangleDistance j₀ j₁ : ℝ) ≤ |h| ∧ |h| ≤ (gridRectangleRadius j₀ j₁ : ℝ) := by
  simp only [gridRectangleDistance, gridRectangleRadius, Rat.cast_max, Rat.cast_zero,
    Rat.cast_abs, Rat.cast_neg, rationalGridHeight_cast]
  constructor
  · exact max_le (abs_nonneg _) (max_le (hh.1.trans (le_abs_self _))
      ((neg_le_neg hh.2).trans (neg_le_abs _)))
  · apply abs_le.2
    exact ⟨(neg_le_neg (le_max_left _ _)).trans ((neg_abs_le _).trans hh.1),
      hh.2.trans ((le_abs_self _).trans (le_max_right _ _))⟩
theorem gridRectangleError_bounds (n k₀ k₁ j₀ j₁ : ℕ) (F G : ℚ)
    (hF : 0 ≤ F) (hG : 0 ≤ G) :
    let r : ℝ := gridRectangleRadius j₀ j₁
    let v : ℝ := gridRectangleDistance j₀ j₁
    (cubicAngularError n F G r * (gridAngle k₁ - gridAngle k₀) ^ 2 +
      max 0 (48 * F * r ^ 2 + 24 * G * r + 2 * F ^ 2 - 120 * v ^ 4) *
        (gridHeight j₁ - gridHeight j₀) ^ 2) / 8 ≤
      (gridRectangleError n k₀ k₁ j₀ j₁ F G : ℝ) := by
  dsimp only
  have hr : (0 : ℝ) ≤ gridRectangleRadius j₀ j₁ := by
    simp only [gridRectangleRadius, Rat.cast_max, Rat.cast_abs]
    exact (abs_nonneg _).trans (le_max_left _ _)
  have hA := cubicAngularError_nonneg n F G (gridRectangleRadius j₀ j₁)
    (Rat.cast_nonneg.2 hF) (Rat.cast_nonneg.2 hG) hr
  have hp : Real.pi ^ 2 ≤ 10 := by nlinarith [Real.pi_lt_d2, Real.pi_pos]
  have H := mul_le_mul_of_nonneg_left hp
    (mul_nonneg hA (sq_nonneg (((k₁ : ℝ) - k₀) / 256)))
  have hw : gridAngle k₁ - gridAngle k₀ = (((k₁ : ℝ) - k₀) / 256) * Real.pi := by
    unfold gridAngle
    ring
  rw [hw]
  simp only [gridRectangleError, Rat.cast_div, Rat.cast_add, Rat.cast_mul,
    Rat.cast_pow, Rat.cast_sub, Rat.cast_max, cast_natCast, Rat.cast_ofNat,
    Rat.cast_zero, rationalAngularError_cast, rationalGridHeight_cast]
  nlinarith
end EHP
end
section
open Inclusion
namespace EHP
def witnessExpGrid (T : ℕ → DInterval Dyadic × DInterval Dyadic) (k : ℕ) : ComplexDyadicInterval :=
  ⟨(T (k % 512)).2, (T (k % 512)).1⟩
theorem witnessExpGrid_correct (T : ℕ → DInterval Dyadic × DInterval Dyadic)
    (hT : ∀ k < 512, TrigWitnessValid k (T k)) (k : ℕ) :
    (witnessExpGrid T k).Contains
      (Complex.exp ((((k : ℝ) * Real.pi / 256 : ℝ) : ℂ) * Complex.I)) :=
  complex_exp_from_trigWitness k (T (k % 512)) (hT _ (Nat.mod_lt _ (by norm_num)))
theorem witnessExpGrid_pow_correct (T : ℕ → DInterval Dyadic × DInterval Dyadic)
    (hT : ∀ k < 512, TrigWitnessValid k (T k)) (j k : ℕ) :
    (witnessExpGrid T (j * k)).Contains
      (Complex.exp ((((k : ℝ) * Real.pi / 256 : ℝ) : ℂ) * Complex.I) ^ j) := by
  rw [← Complex.exp_nat_mul]
  have he : (j : ℂ) * ((((k : ℝ) * Real.pi / 256 : ℝ) : ℂ) * Complex.I) =
      ((((j * k : ℕ) : ℝ) * Real.pi / 256 : ℝ) : ℂ) * Complex.I := by push_cast; ring
  rw [he]
  exact witnessExpGrid_correct T hT (j * k)
def witnessGridVertexCheck (T : ℕ → DInterval Dyadic × DInterval Dyadic)
    (n k : ℕ) (E₀ J₀ C₀ Z₀ : ComplexDyadicInterval) (height bound : DInterval Dyadic) : Bool :=
  let E := E₀.mul (witnessExpGrid T (n * k))
  let J := J₀.mul (witnessExpGrid T ((n - 2) * k))
  let C := C₀.mul (witnessExpGrid T ((n - 3) * k))
  let Z := Z₀.mul (witnessExpGrid T (2 * k))
  cubicVertexCheck E.re E.im J.im Z.re Z.im C.im height bound
theorem witnessGridVertexCheck_sound (T : ℕ → DInterval Dyadic × DInterval Dyadic)
    (hT : ∀ k < 512, TrigWitnessValid k (T k)) (n k : ℕ) (hn : 3 ≤ n)
    (A B u : ℂ) (hu : ‖u‖ = 1) (h m : ℝ) (E₀ J₀ C₀ Z₀ : ComplexDyadicInterval)
    (height bound : DInterval Dyadic) (hE₀ : E₀.Contains u⁻¹) (hJ₀ : J₀.Contains (u⁻¹ * A))
    (hC₀ : C₀.Contains (u⁻¹ * B)) (hZ₀ : Z₀.Contains (star A))
    (hh : h ∈ height) (hm : 27 * m ∈ bound)
    (hcheck : witnessGridVertexCheck T n k E₀ J₀ C₀ Z₀ height bound = true) :
    m < cubicCoordinateTest n A B u (gridAngle k) h := by
  let θ := gridAngle k
  let v := Complex.exp ((θ : ℂ) * Complex.I)
  have hpow (j : ℕ) : (witnessExpGrid T (j * k)).Contains (v ^ j) :=
    witnessExpGrid_pow_correct T hT j k
  have hE := E₀.mul_correct _ u⁻¹ (v ^ n) hE₀ (hpow n)
  have hJ := J₀.mul_correct _ (u⁻¹ * A) (v ^ (n - 2)) hJ₀ (hpow (n - 2))
  have hC := C₀.mul_correct _ (u⁻¹ * B) (v ^ (n - 3)) hC₀ (hpow (n - 3))
  have hZ := Z₀.mul_correct _ (star A) (v ^ 2) hZ₀ (hpow 2)
  have heq : (u⁻¹ * v ^ n) * star (u⁻¹ * A * v ^ (n - 2)) = star A * v ^ 2 :=
    cubicCoordinate_product n (by omega) A u v hu (Complex.norm_exp_ofReal_mul_I θ)
  rw [← heq] at hZ
  exact cubicVertexCheck_sound _ _ _ _ m _ _ _ _ _ _ _ _
    hE.1 hE.2 hJ.2 hZ.1 hZ.2 hC.2 hh hm hcheck
def witnessRectangleCheck (T : ℕ → DInterval Dyadic × DInterval Dyadic)
    (n k₀ k₁ j₀ j₁ : ℕ) (F G : ℚ) (E₀ J₀ C₀ Z₀ : ComplexDyadicInterval) : Bool :=
  let bound := IntervalDyadicReal.rat (27 * gridRectangleError n k₀ k₁ j₀ j₁ F G) 60
  witnessGridVertexCheck T n k₀ E₀ J₀ C₀ Z₀ (gridHeightEnclosure j₀) bound &&
  witnessGridVertexCheck T n k₀ E₀ J₀ C₀ Z₀ (gridHeightEnclosure j₁) bound &&
  witnessGridVertexCheck T n k₁ E₀ J₀ C₀ Z₀ (gridHeightEnclosure j₀) bound &&
  witnessGridVertexCheck T n k₁ E₀ J₀ C₀ Z₀ (gridHeightEnclosure j₁) bound
theorem witnessRectangleCheck_sound (T : ℕ → DInterval Dyadic × DInterval Dyadic)
    (hT : ∀ k < 512, TrigWitnessValid k (T k)) (n k₀ k₁ j₀ j₁ : ℕ) (hn : 4 ≤ n)
    (hk : k₀ ≤ k₁) (hj : j₀ ≤ j₁) (A B u : ℂ) (hu : ‖u‖ = 1)
    (F G : ℚ) (E₀ J₀ C₀ Z₀ : ComplexDyadicInterval)
    (hF : ‖A‖ ≤ (F : ℝ)) (hG : ‖B‖ ≤ (G : ℝ))
    (hE : E₀.Contains u⁻¹) (hJ : J₀.Contains (u⁻¹ * A))
    (hC : C₀.Contains (u⁻¹ * B)) (hZ : Z₀.Contains (star A))
    (hcheck : witnessRectangleCheck T n k₀ k₁ j₀ j₁ F G E₀ J₀ C₀ Z₀ = true) :
    ∀ θ ∈ Set.Icc (gridAngle k₀) (gridAngle k₁),
      ∀ h ∈ Set.Icc (gridHeight j₀) (gridHeight j₁), 0 < cubicCoordinateTest n A B u θ h := by
  let e : ℝ := gridRectangleError n k₀ k₁ j₀ j₁ F G
  have hm : 27 * e ∈ IntervalDyadicReal.rat (27 * gridRectangleError n k₀ k₁ j₀ j₁ F G) 60 := by
    simpa only [e, Rat.cast_mul, Rat.cast_ofNat] using
      IntervalDyadicReal.ratCast_mem (27 * gridRectangleError n k₀ k₁ j₀ j₁ F G) 60
  have H (k j : ℕ) (ht : witnessGridVertexCheck T n k E₀ J₀ C₀ Z₀ (gridHeightEnclosure j)
      (IntervalDyadicReal.rat (27 * gridRectangleError n k₀ k₁ j₀ j₁ F G) 60) = true) :
      e < cubicCoordinateTest n A B u (gridAngle k) (gridHeight j) :=
    witnessGridVertexCheck_sound T hT n k (by omega) A B u hu _ e _ _ _ _ _ _
      hE hJ hC hZ (gridHeightEnclosure_correct j) hm ht
  simp only [witnessRectangleCheck, and_eq_true] at hcheck
  rcases hcheck with ⟨⟨⟨h₀₀, h₀₁⟩, h₁₀⟩, h₁₁⟩
  have hθ : gridAngle k₀ ≤ gridAngle k₁ := by
    unfold gridAngle
    exact div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right (by exact_mod_cast hk) Real.pi_pos.le) (by norm_num)
  have hh : gridHeight j₀ ≤ gridHeight j₁ := by
    unfold gridHeight
    have H : (j₀ : ℝ) ≤ j₁ := by exact_mod_cast hj
    linarith
  have hv : (0 : ℝ) ≤ gridRectangleDistance j₀ j₁ := by
    simp only [gridRectangleDistance, Rat.cast_max, Rat.cast_zero]
    exact le_max_left _ _
  exact cubicCoordinate_positive_of_strict_vertices n A B u F G
    (gridRectangleRadius j₀ j₁) (gridRectangleDistance j₀ j₁)
    (gridAngle k₀) (gridAngle k₁) (gridHeight j₀) (gridHeight j₁) e
    hn hu hF hG hv hθ hh (gridRectangle_height_bounds j₀ j₁)
    (gridRectangleError_bounds n k₀ k₁ j₀ j₁ F G
      (Rat.cast_nonneg.1 ((norm_nonneg _).trans hF))
      (Rat.cast_nonneg.1 ((norm_nonneg _).trans hG)))
    (H _ _ h₀₀) (H _ _ h₀₁) (H _ _ h₁₀) (H _ _ h₁₁)
end EHP
end
section
open Inclusion MeasureTheory
open scoped ENNReal
namespace EHP
structure GridRectangle where
  k₀ : ℕ
  k₁ : ℕ
  j₀ : ℕ
  j₁ : ℕ
  deriving DecidableEq, Repr
def GridRectangle.valid (r : GridRectangle) : Prop :=
  r.k₀ < r.k₁ ∧ r.k₁ ≤ 256 ∧ r.j₀ < r.j₁ ∧ r.j₁ ≤ 256
instance (r : GridRectangle) : Decidable r.valid := inferInstanceAs (Decidable
  (r.k₀ < r.k₁ ∧ r.k₁ ≤ 256 ∧ r.j₀ < r.j₁ ∧ r.j₁ ≤ 256))
def GridRectangle.separated (r s : GridRectangle) : Prop :=
  r.k₁ ≤ s.k₀ ∨ s.k₁ ≤ r.k₀ ∨ r.j₁ ≤ s.j₀ ∨ s.j₁ ≤ r.j₀
instance (r s : GridRectangle) : Decidable (r.separated s) := inferInstanceAs (Decidable
  (r.k₁ ≤ s.k₀ ∨ s.k₁ ≤ r.k₀ ∨ r.j₁ ≤ s.j₀ ∨ s.j₁ ≤ r.j₀))
def GridRectangle.areaUnits (r : GridRectangle) : ℕ := (r.k₁ - r.k₀) * (r.j₁ - r.j₀)
theorem gridAngle_mono : Monotone gridAngle := by
  intro i j hij
  unfold gridAngle
  exact div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_right (by exact_mod_cast hij) Real.pi_pos.le) (by norm_num)
theorem gridHeight_mono : Monotone gridHeight := by
  intro i j hij
  unfold gridHeight
  have H : (i : ℝ) ≤ j := by exact_mod_cast hij
  linarith
theorem gridRectangle_disjoint (r s : GridRectangle) (h : r.separated s) :
    Disjoint ((Set.Ioo (gridAngle r.k₀) (gridAngle r.k₁)) ×ˢ
      (Set.Ioo (gridHeight r.j₀) (gridHeight r.j₁)))
      ((Set.Ioo (gridAngle s.k₀) (gridAngle s.k₁)) ×ˢ
        (Set.Ioo (gridHeight s.j₀) (gridHeight s.j₁))) := by
  apply Set.disjoint_left.2
  rintro ⟨θ, h'⟩ hr hs
  rcases h with h | h | h | h
  exacts [(not_lt_of_ge (gridAngle_mono h)) (hs.1.1.trans hr.1.2), (not_lt_of_ge (gridAngle_mono h)) (hr.1.1.trans hs.1.2), (not_lt_of_ge (gridHeight_mono h)) (hs.2.1.trans hr.2.2), (not_lt_of_ge (gridHeight_mono h)) (hr.2.1.trans hs.2.2)]
theorem gridRectangle_area (r : GridRectangle) (hr : r.valid) :
    ENNReal.ofReal (gridAngle r.k₁ - gridAngle r.k₀) *
      ENNReal.ofReal (gridHeight r.j₁ - gridHeight r.j₀) =
        (r.areaUnits : ℝ≥0∞) * ENNReal.ofReal (3 * Real.pi / 32768) := by
  have hθ : 0 ≤ gridAngle r.k₁ - gridAngle r.k₀ := sub_nonneg.2 (gridAngle_mono hr.1.le)
  rw [← ENNReal.ofReal_mul hθ, ← ENNReal.ofReal_natCast,
    ← ENNReal.ofReal_mul (by positivity : (0 : ℝ) ≤ r.areaUnits)]
  congr 1
  simp only [gridAngle, gridHeight, GridRectangle.areaUnits, Nat.cast_mul,
    cast_sub hr.1.le, cast_sub hr.2.2.1.le]
  ring
theorem gridRectangles_area_le_region (I : Finset GridRectangle)
    (F : ℝ → ℝ → Prop) [∀ θ h, Decidable (F θ h)]
    (hvalid : ∀ r ∈ I, r.valid)
    (hsep : ∀ r ∈ I, ∀ s ∈ I, r ≠ s → r.separated s)
    (hF : ∀ r ∈ I, ∀ θ ∈ Set.Icc (gridAngle r.k₀) (gridAngle r.k₁),
      ∀ h ∈ Set.Icc (gridHeight r.j₀) (gridHeight r.j₁), F θ h) :
    ((∑ r ∈ I, r.areaUnits : ℕ) : ℝ≥0∞) * ENNReal.ofReal (3 * Real.pi / 32768) ≤
      ∫⁻ θ in Set.Icc (0 : ℝ) Real.pi, ∫⁻ h : ℝ, if F θ h then (1 : ℝ≥0∞) else 0 := by
  have H := rectangle_area_le_region I (fun r => gridAngle r.k₀) (fun r => gridAngle r.k₁)
    (fun r => gridHeight r.j₀) (fun r => gridHeight r.j₁) F
    (fun r hr => ⟨by unfold gridAngle; positivity,
      by simpa only [gridAngle, cast_ofNat, mul_div_cancel_left₀ _ (by norm_num : (256 : ℝ) ≠ 0)]
        using gridAngle_mono (hvalid r hr).2.1⟩)
    (fun r hr s hs hne => gridRectangle_disjoint r s (hsep r hr s hs hne))
    (fun r hr θ hθ h hh => hF r hr θ ⟨hθ.1.le, hθ.2.le⟩ h ⟨hh.1.le, hh.2.le⟩)
  have he : (∑ r ∈ I, ENNReal.ofReal (gridAngle r.k₁ - gridAngle r.k₀) *
      ENNReal.ofReal (gridHeight r.j₁ - gridHeight r.j₀)) =
      ((∑ r ∈ I, r.areaUnits : ℕ) : ℝ≥0∞) * ENNReal.ofReal (3 * Real.pi / 32768) := by
    calc
      _ = ∑ r ∈ I, (r.areaUnits : ℝ≥0∞) * ENNReal.ofReal (3 * Real.pi / 32768) :=
        sum_congr rfl (fun r hr => gridRectangle_area r (hvalid r hr))
      _ = _ := by rw [← Finset.sum_mul, Nat.cast_sum]
  rwa [he] at H
end EHP
end
section
open Inclusion MeasureTheory Polynomial
open scoped ENNReal
namespace EHP
def quarticRectangleCheck (T : ℕ → DInterval Dyadic × DInterval Dyadic)
    (a : QuarticInput) (r : GridRectangle) : Bool :=
  witnessRectangleCheck T 4 r.k₀ r.k₁ r.j₀ r.j₁ a.F a.G a.E a.J a.C a.Z
def HA (Δ : ℂ → ℂ → ℝ) : Prop := ∀ ζ w₀ : ℂ, ζ ≠ 0 →
    (∫⁻ θ in Set.Icc (0 : ℝ) Real.pi, ∫⁻ h : ℝ,
      if 0 < cubicCoordinateTest 4 (-1 - ζ ^ 2 / 3) (2 * ζ / 3 - 2 * ζ ^ 3 / 27)
        (ζ / (‖ζ‖ : ℂ)) θ h then (1 : ℝ≥0∞) else 0) ≤ ENNReal.ofReal (Δ ζ w₀)
def HB (Δ : ℂ → ℂ → ℝ) : Prop := ∀ ζ w₀ : ℂ, ζ ≠ 0 → 0 ≤ Δ ζ w₀
theorem quarticAdaptive_area_bound (Δ : ℂ → ℂ → ℝ) (hA0 : HA Δ) (T : ℕ → DInterval Dyadic × DInterval Dyadic)
    (hT : ∀ k < 512, TrigWitnessValid k (T k))
    (Z : ComplexDyadicInterval) (prec : ℕ) (a : QuarticInput)
    (ha : quarticInputCheck Z prec a = true) (I : Finset GridRectangle)
    (hvalid : ∀ r ∈ I, r.valid)
    (hsep : ∀ r ∈ I, ∀ s ∈ I, r ≠ s → r.separated s)
    (hcheck : ∀ r ∈ I, quarticRectangleCheck T a r = true)
    (ζ w₀ : ℂ) (hζ : Z.Contains ζ) (hζ0 : ζ ≠ 0) :
    ((∑ r ∈ I, r.areaUnits : ℕ) : ℝ≥0∞) * ENNReal.ofReal (3 * Real.pi / 32768) ≤
      ENNReal.ofReal (Δ ζ w₀) := by
  obtain ⟨hE, hJ, hC, hZ, hF, hG, _, _⟩ := quarticInputCheck_sound Z prec a ha ζ hζ hζ0
  have hu := (quartic_unit_inverse ζ hζ0).1
  have H := gridRectangles_area_le_region I
    (fun θ h => 0 < cubicCoordinateTest 4 (-1 - ζ ^ 2 / 3)
      (2 * ζ / 3 - 2 * ζ ^ 3 / 27) (ζ / (‖ζ‖ : ℂ)) θ h) hvalid hsep
    (fun r hr => witnessRectangleCheck_sound T hT 4 r.k₀ r.k₁ r.j₀ r.j₁ (by norm_num)
      (hvalid r hr).1.le (hvalid r hr).2.2.1.le _ _ _ hu a.F a.G a.E a.J a.C a.Z
      hF hG hE hJ hC hZ (hcheck r hr))
  have H' := hA0 ζ w₀ hζ0
  exact H.trans H'
theorem quarticAdaptive_sound (Δ : ℂ → ℂ → ℝ) (hA0 : HA Δ) (hB0 : HB Δ) (T : ℕ → DInterval Dyadic × DInterval Dyadic)
    (hT : ∀ k < 512, TrigWitnessValid k (T k))
    (Z : ComplexDyadicInterval) (prec : ℕ) (a : QuarticInput)
    (ha : quarticInputCheck Z prec a = true) (I : Finset GridRectangle)
    (hvalid : ∀ r ∈ I, r.valid)
    (hsep : ∀ r ∈ I, ∀ s ∈ I, r ≠ s → r.separated s)
    (hcheck : ∀ r ∈ I, quarticRectangleCheck T a r = true)
    (harea : (29 / 20 : ℚ) < a.gamma * (3 * (333 / 106) / 32768) * ∑ r ∈ I, r.areaUnits)
    (ζ w₀ : ℂ) (hζ : Z.Contains ζ) (hζ0 : ζ ≠ 0) :
    (29 / 20 : ℝ) < Real.sqrt (Real.sqrt (3 / (8 * ‖ζ‖))) *
      Δ ζ w₀ := by
  obtain ⟨_, _, _, _, _, _, hgamma, hg0⟩ := quarticInputCheck_sound Z prec a ha ζ hζ hζ0
  have hδ := hB0 ζ w₀ hζ0
  have H := quarticAdaptive_area_bound Δ hA0 T hT Z prec a ha I hvalid hsep hcheck ζ w₀ hζ hζ0
  have hreal := ENNReal.toReal_mono (by simp) H
  simp only [ENNReal.toReal_mul, ENNReal.toReal_natCast, ENNReal.toReal_ofReal hδ,
    ENNReal.toReal_ofReal (by positivity : 0 ≤ 3 * Real.pi / 32768)] at hreal
  have hq : (29 / 20 : ℝ) < (a.gamma : ℝ) * (3 * (333 / 106) / 32768) *
      (∑ r ∈ I, r.areaUnits : ℕ) := by
    have H' : (((29 / 20 : ℚ) : ℝ)) <
        ((a.gamma * (3 * (333 / 106) / 32768) * ∑ r ∈ I, r.areaUnits : ℚ) : ℝ) :=
      Rat.cast_lt.2 harea
    simpa only [Rat.cast_div, Rat.cast_mul, cast_natCast, Rat.cast_ofNat] using H'
  have hpi : (333 / 106 : ℝ) < Real.pi := by linarith [Real.pi_gt_d6]
  have hsmall : (3 * (333 / 106) / 32768 : ℝ) * (∑ r ∈ I, r.areaUnits : ℕ) ≤
      Δ ζ w₀ := by
    calc
      _ ≤ (3 * Real.pi / 32768) * (∑ r ∈ I, r.areaUnits : ℕ) :=
        mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      _ ≤ _ := by simpa only [mul_comm] using hreal
  calc
    (29 / 20 : ℝ) < (a.gamma : ℝ) *
        ((3 * (333 / 106) / 32768) * (∑ r ∈ I, r.areaUnits : ℕ)) := by
          simpa only [mul_assoc] using hq
    _ ≤ (a.gamma : ℝ) * Δ ζ w₀ :=
      mul_le_mul_of_nonneg_left hsmall hg0
    _ ≤ _ := mul_le_mul_of_nonneg_right hgamma hδ
end EHP
end
section
open Inclusion
namespace EHP
def quarticParameterRange (lo hi : ℕ) : DInterval Dyadic :=
  .Icc (IntervalDyadicReal.rat ((lo : ℚ) / 128) 60).lb
    (IntervalDyadicReal.rat ((hi : ℚ) / 128) 60).ub
theorem quarticParameterRange_correct (lo hi : ℕ) (t : ℝ)
    (ht : t ∈ Set.Icc ((lo : ℝ) / 128) ((hi : ℝ) / 128)) :
    t ∈ quarticParameterRange lo hi := by
  have hl := IntervalDyadicReal.ratCast_mem ((lo : ℚ) / 128) 60
  have hu := IntervalDyadicReal.ratCast_mem ((hi : ℚ) / 128) 60
  norm_num only [Rat.cast_div, cast_natCast, Rat.cast_ofNat] at hl hu
  exact DInterval.mem_Icc_of_le hl ht.1 ht.2 hu
end EHP
end
section
open Inclusion
namespace EHP.TrigTable
def te448 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP (-815238614083329124) 60) (dP (-815238614083268691) 60)), (.Icc (dP 815238614083268505 60) (dP 815238614083328936 60)))
def ts448 := ckd1 te447 te448
theorem tv448 : TrigWitnessValid 448 te448 :=
  trigWitness_step 447 te447 te448 tv447 ts448
def te449 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP (-805172996250310217) 60) (dP (-805172996250249043) 60)), (.Icc (dP 825181459979689763 60) (dP 825181459979750935 60)))
def ts449 := ckd1 te448 te449
theorem tv449 : TrigWitnessValid 449 te449 :=
  trigWitness_step 448 te448 te449 tv448 ts449
def te450 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP (-794986122325715063) 60) (dP (-794986122325653140) 60)), (.Icc (dP 835000036583494026 60) (dP 835000036583555947 60)))
def ts450 := ckd1 te449 te450
theorem tv450 : TrigWitnessValid 450 te450 :=
  trigWitness_step 449 te449 te450 tv449 ts450
def te451 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP (-784679526415286439) 60) (dP (-784679526415223758) 60)), (.Icc (dP 844692865253160323 60) (dP 844692865253223003 60)))
def ts451 := ckd1 te450 te451
theorem tv451 : TrigWitnessValid 451 te451 :=
  trigWitness_step 450 te450 te451 tv450 ts451
def te452 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP (-774254760654457818) 60) (dP (-774254760654394369) 60)), (.Icc (dP 854258486284344028 60) (dP 854258486284407476 60)))
def ts452 := ckd1 te451 te452
theorem tv452 : TrigWitnessValid 452 te452 :=
  trigWitness_step 451 te451 te452 tv451 ts452
def te453 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP (-763713394974607477) 60) (dP (-763713394974543251) 60)), (.Icc (dP 863695459129702964 60) (dP 863695459129767190 60)))
def ts453 := ckd1 te452 te453
theorem tv453 : TrigWitnessValid 453 te453 :=
  trigWitness_step 452 te452 te453 tv452 ts453
def te454 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP (-753057016866632613) 60) (dP (-753057016866567600) 60)), (.Icc (dP 873002362615838535 60) (dP 873002362615903548 60)))
def ts454 := ckd1 te453 te454
theorem tv454 : TrigWitnessValid 454 te454 :=
  trigWitness_step 453 te453 te454 tv453 ts454
def te455 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP (-742287231141879047) 60) (dP (-742287231141813237) 60)), (.Icc (dP 882177795157319210 60) (dP 882177795157385020 60)))
def ts455 := ckd1 te454 te455
theorem tv455 : TrigWitnessValid 455 te455 :=
  trigWitness_step 454 te454 te455 tv454 ts455
def te456 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP (-731405659690462541) 60) (dP (-731405659690395925) 60)), (.Icc (dP 891220374967754135 60) (dP 891220374967820752 60)))
def ts456 := ckd1 te455 te456
theorem tv456 : TrigWitnessValid 456 te456 :=
  trigWitness_step 455 te455 te456 tv455 ts456
def te457 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP (-720413941237018114) 60) (dP (-720413941236950682) 60)), (.Icc (dP 900128740267885081 60) (dP 900128740267952514 60)))
def ts457 := ckd1 te456 te457
theorem tv457 : TrigWitnessValid 457 te457 :=
  trigWitness_step 456 te456 te457 tv456 ts457
def te458 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP (-709313731093914136) 60) (dP (-709313731093845879) 60)), (.Icc (dP 908901549490665391 60) (dP 908901549490733650 60)))
def ts458 := ckd1 te457 te458
theorem tv458 : TrigWitnessValid 458 te458 :=
  trigWitness_step 457 te457 te458 tv457 ts458
def te459 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP (-698106700911968378) 60) (dP (-698106700911899285) 60)), (.Icc (dP 917537481483295043 60) (dP 917537481483364137 60)))
def ts459 := ckd1 te458 te459
theorem tv459 : TrigWitnessValid 459 te459 :=
  trigWitness_step 458 te458 te459 tv458 ts459
def te460 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP (-686794538428703543) 60) (dP (-686794538428633605) 60)), (.Icc (dP 926035235706181401 60) (dP 926035235706251341 60)))
def ts460 := ckd1 te459 te460
theorem tv460 : TrigWitnessValid 460 te460 :=
  trigWitness_step 459 te459 te460 tv459 ts460
def te461 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP (-675378947214180208) 60) (dP (-675378947214109414) 60)), (.Icc (dP 934393532428795694 60) (dP 934393532428866490 60)))
def ts461 := ckd1 te460 te461
theorem tv461 : TrigWitnessValid 461 te461 :=
  trigWitness_step 460 te460 te461 tv460 ts461
def te462 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP (-663861646414445436) 60) (dP (-663861646414373775) 60)), (.Icc (dP 942611112922395729 60) (dP 942611112922467391 60)))
def ts462 := ckd1 te461 te462
theorem tv462 : TrigWitnessValid 462 te462 :=
  trigWitness_step 461 te461 te462 tv461 ts462
def te463 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP (-652244370492635705) 60) (dP (-652244370492563167) 60)), (.Icc (dP 950686739649585805 60) (dP 950686739649658344 60)))
def ts463 := ckd1 te462 te463
theorem tv463 : TrigWitnessValid 463 te463 :=
  trigWitness_step 462 te462 te463 tv462 ts463
end EHP.TrigTable
end
section
open Inclusion
namespace EHP.TrigTable
def te464 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP (-640528868967773141) 60) (dP (-640528868967699714) 60)), (.Icc (dP 958619196450685297 60) (dP 958619196450758725 60)))
def ts464 := ckd1 te463 te464
theorem tv464 : TrigWitnessValid 464 te464 :=
  trigWitness_step 463 te463 te464 tv463 ts464
def te465 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP (-628716906151294386) 60) (dP (-628716906151220061) 60)), (.Icc (dP 966407288726877829 60) (dP 966407288726952157 60)))
def ts465 := ckd1 te464 te465
theorem tv465 : TrigWitnessValid 465 te465 :=
  trigWitness_step 464 te464 te465 tv464 ts465
def te466 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP (-616810260881351789) 60) (dP (-616810260881276554) 60)), (.Icc (dP 974049843620113461 60) (dP 974049843620188699 60)))
def ts466 := ckd1 te465 te466
theorem tv466 : TrigWitnessValid 466 te466 :=
  trigWitness_step 465 te465 te466 tv465 ts466
def te467 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP (-604810726254926920) 60) (dP (-604810726254850764) 60)), (.Icc (dP 981545710189736798 60) (dP 981545710189812957 60)))
def ts467 := ckd1 te466 te467
theorem tv467 : TrigWitnessValid 467 te467 :=
  trigWitness_step 466 te466 te467 tv466 ts467
def te468 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP (-592720109357796761) 60) (dP (-592720109357719673) 60)), (.Icc (dP 988893759585814418 60) (dP 988893759585891509 60)))
def ts468 := ckd1 te467 te468
theorem tv468 : TrigWitnessValid 468 te468 :=
  trigWitness_step 467 te467 te468 tv467 ts468
def te469 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP (-580540230992393236) 60) (dP (-580540230992315205) 60)), (.Icc (dP 996092885219135522 60) (dP 996092885219213557 60)))
def ts469 := ckd1 te468 te469
theorem tv469 : TrigWitnessValid 469 te469 :=
  trigWitness_step 468 te468 te469 tv468 ts469
def te470 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP (-568272925403597062) 60) (dP (-568272925403518075) 60)), (.Icc (dP 1003142002927860197 60) (dP 1003142002927939187 60)))
def ts470 := ckd1 te469 te470
theorem tv470 : TrigWitnessValid 470 te470 :=
  trigWitness_step 469 te469 te470 tv469 ts470
def te471 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP (-555920040002507215) 60) (dP (-555920040002427261) 60)), (.Icc (dP 1010040051140790201 60) (dP 1010040051140870158 60)))
def ts471 := ckd1 te470 te471
theorem tv471 : TrigWitnessValid 471 te471 :=
  trigWitness_step 470 te470 te471 tv470 ts471
def te472 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP (-543483435088227616) 60) (dP (-543483435088146683) 60)), (.Icc (dP 1016785991037237683 60) (dP 1016785991037318618 60)))
def ts472 := ckd1 te471 te472
theorem tv472 : TrigWitnessValid 472 te472 :=
  trigWitness_step 471 te471 te472 tv471 ts472
def te473 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP (-530964983567712927) 60) (dP (-530964983567631003) 60)), (.Icc (dP 1023378806703467754 60) (dP 1023378806703549679 60)))
def ts473 := ckd1 te472 te473
theorem tv473 : TrigWitnessValid 473 te473 :=
  trigWitness_step 472 te472 te473 tv472 ts473
def te474 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP (-518366570673715655) 60) (dP (-518366570673632728) 60)), (.Icc (dP 1029817505285691361 60) (dP 1029817505285774289 60)))
def ts474 := ckd1 te473 te474
theorem tv474 : TrigWitnessValid 474 te474 :=
  trigWitness_step 473 te473 te474 tv473 ts474
def te475 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP (-505690093680877030) 60) (dP (-505690093680793089) 60)), (.Icc (dP 1036101117139585417 60) (dP 1036101117139669360 60)))
def ts475 := ckd1 te474 te475
theorem tv475 : TrigWitnessValid 475 te475 :=
  trigWitness_step 474 te474 te475 tv474 ts475
def te476 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP (-492937461620004429) 60) (dP (-492937461619919461) 60)), (.Icc (dP 1042228695976317666 60) (dP 1042228695976402636 60)))
def ts476 := ckd1 te475 te476
theorem tv476 : TrigWitnessValid 476 te476 :=
  trigWitness_step 475 te475 te476 tv475 ts476
def te477 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP (-480110594990578351) 60) (dP (-480110594990492343) 60)), (.Icc (dP 1048199319005054302 60) (dP 1048199319005140312 60)))
def ts477 := ckd1 te476 te477
theorem tv477 : TrigWitnessValid 477 te477 :=
  trigWitness_step 476 te476 te477 tv476 ts477
def te478 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP (-467211425471532264) 60) (dP (-467211425471445204) 60)), (.Icc (dP 1054012087071928875 60) (dP 1054012087072015937 60)))
def ts478 := ckd1 te477 te478
theorem tv478 : TrigWitnessValid 478 te478 :=
  trigWitness_step 477 te477 te478 tv477 ts478
def te479 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP (-454241895630348863) 60) (dP (-454241895630260737) 60)), (.Icc (dP 1059666124795451555 60) (dP 1059666124795539682 60)))
def ts479 := ckd1 te478 te479
theorem tv479 : TrigWitnessValid 479 te479 :=
  trigWitness_step 478 te478 te479 tv478 ts479
end EHP.TrigTable
end
section
open Inclusion
namespace EHP.TrigTable
def te480 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP (-441203958630516549) 60) (dP (-441203958630427345) 60)), (.Icc (dP 1065160580698338364 60) (dP 1065160580698427568 60)))
def ts480 := ckd1 te479 te480
theorem tv480 : TrigWitnessValid 480 te480 :=
  trigWitness_step 479 te479 te480 tv479 ts480
def te481 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP (-428099577937390197) 60) (dP (-428099577937299901) 60)), (.Icc (dP 1070494627335740524 60) (dP 1070494627335830819 60)))
def ts481 := ckd1 te480 te481
theorem tv481 : TrigWitnessValid 481 te481 :=
  trigWitness_step 480 te480 te481 tv480 ts481
def te482 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP (-414930727022500491) 60) (dP (-414930727022409090) 60)), (.Icc (dP 1075667461419854608 60) (dP 1075667461419946008 60)))
def ts482 := ckd1 te481 te482
theorem tv482 : TrigWitnessValid 482 te482 :=
  trigWitness_step 481 te481 te482 tv481 ts482
def te483 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP (-401699389066356373) 60) (dP (-401699389066263853) 60)), (.Icc (dP 1080678303940894727 60) (dP 1080678303940987245 60)))
def ts483 := ckd1 te482 te483
theorem tv483 : TrigWitnessValid 483 te483 :=
  trigWitness_step 482 te482 te483 tv482 ts483
def te484 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP (-388407556659785352) 60) (dP (-388407556659691700) 60)), (.Icc (dP 1085526400284408540 60) (dP 1085526400284502190 60)))
def ts484 := ckd1 te483 te484
theorem tv484 : TrigWitnessValid 484 te484 :=
  trigWitness_step 483 te483 te484 tv483 ts484
def te485 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP (-375057231503856656) 60) (dP (-375057231503761859) 60)), (.Icc (dP 1090211020344919413 60) (dP 1090211020345014209 60)))
def ts485 := ckd1 te484 te485
theorem tv485 : TrigWitnessValid 485 te485 :=
  trigWitness_step 484 te484 te485 tv484 ts485
def te486 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP (-361650424108432413) 60) (dP (-361650424108336457) 60)), (.Icc (dP 1094731458635877620 60) (dP 1094731458635973576 60)))
def ts486 := ckd1 te485 te486
theorem tv486 : TrigWitnessValid 486 te486 :=
  trigWitness_step 485 te485 te486 tv485 ts486
def te487 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP (-348189153489392261) 60) (dP (-348189153489295132) 60)), (.Icc (dP 1099087034395904022 60) (dP 1099087034396001151 60)))
def ts487 := ckd1 te486 te487
theorem tv487 : TrigWitnessValid 487 te487 :=
  trigWitness_step 486 te486 te487 tv486 ts487
def te488 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP (-334675446864576983) 60) (dP (-334675446864478666) 60)), (.Icc (dP 1103277091691310225 60) (dP 1103277091691408541 60)))
def ts488 := ckd1 te487 te488
theorem tv488 : TrigWitnessValid 488 te488 :=
  trigWitness_step 487 te487 te488 tv487 ts488
def te489 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP (-321111339348496956) 60) (dP (-321111339348397437) 60)), (.Icc (dP 1107300999514879782 60) (dP 1107300999514979301 60)))
def ts489 := ckd1 te488 te489
theorem tv489 : TrigWitnessValid 489 te489 :=
  trigWitness_step 488 te488 te489 tv488 ts489
def te490 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP (-307498873645851395) 60) (dP (-307498873645750659) 60)), (.Icc (dP 1111158151880895561 60) (dP 1111158151880996296 60)))
def ts490 := ckd1 te489 te490
theorem tv490 : TrigWitnessValid 490 te490 :=
  trigWitness_step 489 te489 te490 tv489 ts490
def te491 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP (-293840099743904533) 60) (dP (-293840099743802565) 60)), (.Icc (dP 1114847967916398959 60) (dP 1114847967916500927 60)))
def ts491 := ckd1 te490 te491
theorem tv491 : TrigWitnessValid 491 te491 :=
  trigWitness_step 490 te490 te491 tv490 ts491
def te492 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP (-280137074603765085) 60) (dP (-280137074603661869) 60)), (.Icc (dP 1118369891948667241 60) (dP 1118369891948770456 60)))
def ts492 := ckd1 te491 te492
theorem tv492 : TrigWitnessValid 492 te492 :=
  trigWitness_step 491 te491 te492 tv491 ts492
def te493 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP (-266391861850615468) 60) (dP (-266391861850510990) 60)), (.Icc (dP 1121723393588895802 60) (dP 1121723393589000279 60)))
def ts493 := ckd1 te492 te493
theorem tv493 : TrigWitnessValid 493 te493 :=
  trigWitness_step 492 te492 te493 tv492 ts493
def te494 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP (-252606531462937441) 60) (dP (-252606531462831685) 60)), (.Icc (dP 1124907967812072771 60) (dP 1124907967812178526 60)))
def ts494 := ckd1 te493 te494
theorem tv494 : TrigWitnessValid 494 te494 :=
  trigWitness_step 493 te493 te494 tv493 ts494
def te495 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP (-238783159460780958) 60) (dP (-238783159460673908) 60)), (.Icc (dP 1127923135033033922 60) (dP 1127923135033140970 60)))
def ts495 := ckd1 te494 te495
theorem tv495 : TrigWitnessValid 495 te495 :=
  trigWitness_step 494 te494 te495 tv494 ts495
end EHP.TrigTable
end
section
open Inclusion
namespace EHP.TrigTable
def te496 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP (-224923827593123185) 60) (dP (-224923827593014827) 60)), (.Icc (dP 1130768441178686435 60) (dP 1130768441178794792 60)))
def ts496 := ckd1 te495 te496
theorem tv496 : TrigWitnessValid 496 te496 :=
  trigWitness_step 495 te495 te496 tv495 ts496
def te497 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP (-211030623024364763) 60) (dP (-211030623024255081) 60)), (.Icc (dP 1133443457756390633 60) (dP 1133443457756500315 60)))
def ts497 := ckd1 te496 te497
theorem tv497 : TrigWitnessValid 497 te497 :=
  trigWitness_step 496 te496 te497 tv496 ts497
def te498 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP (-197105638020010525) 60) (dP (-197105638019899502) 60)), (.Icc (dP 1135947781918489398 60) (dP 1135947781918600421 60)))
def ts498 := ckd1 te497 te498
theorem tv498 : TrigWitnessValid 498 te498 :=
  trigWitness_step 497 te497 te498 tv497 ts498
def te499 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP (-183150969631582006) 60) (dP (-183150969631469626) 60)), (.Icc (dP 1138281036522975545 60) (dP 1138281036523087926 60)))
def ts499 := ckd1 te498 te499
theorem tv499 : TrigWitnessValid 499 te499 :=
  trigWitness_step 498 te498 te499 tv498 ts499
def te500 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP (-169168719380809199) 60) (dP (-169168719380695446) 60)), (.Icc (dP 1140442870190288024 60) (dP 1140442870190401780 60)))
def ts500 := ckd1 te499 te500
theorem tv500 : TrigWitnessValid 500 te500 :=
  trigWitness_step 499 te499 te500 tv499 ts500
def te501 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP (-155160992943149113) 60) (dP (-155160992943033970) 60)), (.Icc (dP 1142432957356228387 60) (dP 1142432957356343533 60)))
def ts501 := ckd1 te500 te501
theorem tv501 : TrigWitnessValid 501 te501 :=
  trigWitness_step 500 te500 te501 tv500 ts501
def te502 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP (-141129899830678793) 60) (dP (-141129899830562242) 60)), (.Icc (dP 1144250998320989559 60) (dP 1144250998321106112 60)))
def ts502 := ckd1 te501 te502
theorem tv502 : TrigWitnessValid 502 te502 :=
  trigWitness_step 501 te501 te502 tv501 ts502
def te503 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP (-127077553074410559) 60) (dP (-127077553074292584) 60)), (.Icc (dP 1145896719294289526 60) (dP 1145896719294407503 60)))
def ts503 := ckd1 te502 te503
theorem tv503 : TrigWitnessValid 503 te503 :=
  trigWitness_step 502 te502 te503 tv502 ts503
def te504 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP (-113006068906077312) 60) (dP (-113006068905957896) 60)), (.Icc (dP 1147369872436603148 60) (dP 1147369872436722567 60)))
def ts504 := ckd1 te503 te504
theorem tv504 : TrigWitnessValid 504 te504 :=
  trigWitness_step 503 te503 te504 tv503 ts504
def te505 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP (-98917566439435818) 60) (dP (-98917566439314943) 60)), (.Icc (dP 1148670235896485874 60) (dP 1148670235896606752 60)))
def ts505 := ckd1 te504 te505
theorem tv505 : TrigWitnessValid 505 te505 :=
  trigWitness_step 504 te504 te505 tv504 ts505
def te506 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP (-84814167351135967) 60) (dP (-84814167351013615) 60)), (.Icc (dP 1149797613843983758 60) (dP 1149797613844106114 60)))
def ts506 := ckd1 te505 te506
theorem tv506 : TrigWitnessValid 506 te506 :=
  trigWitness_step 505 te505 te506 tv505 ts506
def te507 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP (-70697995561204079) 60) (dP (-70697995561080232) 60)), (.Icc (dP 1150751836500124729 60) (dP 1150751836500248581 60)))
def ts507 := ckd1 te506 te507
theorem tv507 : TrigWitnessValid 507 te507 :=
  trigWitness_step 506 te506 te507 tv506 ts507
def te508 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP (-56571176913188357) 60) (dP (-56571176913062997) 60)), (.Icc (dP 1151532760162486679 60) (dP 1151532760162612045 60)))
def ts508 := ckd1 te507 te508
theorem tv508 : TrigWitnessValid 508 te508 :=
  trigWitness_step 507 te507 te508 tv507 ts508
def te509 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP (-42435838854014671) 60) (dP (-42435838853887778) 60)), (.Icc (dP 1152140267226838519 60) (dP 1152140267226965418 60)))
def ts509 := ckd1 te508 te509
theorem tv509 : TrigWitnessValid 509 te509 :=
  trigWitness_step 508 te508 te509 tv508 ts509
def te510 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP (-28294110113600872) 60) (dP (-28294110113472428) 60)), (.Icc (dP 1152574266204850945 60) (dP 1152574266204979394 60)))
def ts510 := ckd1 te509 te510
theorem tv510 : TrigWitnessValid 510 te510 :=
  trigWitness_step 509 te509 te510 tv509 ts510
def te511 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP (-14148120384277900) 60) (dP (-14148120384147886) 60)), (.Icc (dP 1152834691737874240 60) (dP 1152834691738004259 60)))
def ts511 := ckd1 te510 te511
theorem tv511 : TrigWitnessValid 511 te511 :=
  trigWitness_step 510 te510 te511 tv510 ts511
end EHP.TrigTable
end
section
open Inclusion
namespace EHP.TrigTable
set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
def entry : ℕ → DInterval Dyadic × DInterval Dyadic
  | 0 => te000
  | 1 => te001
  | 2 => te002
  | 3 => te003
  | 4 => te004
  | 5 => te005
  | 6 => te006
  | 7 => te007
  | 8 => te008
  | 9 => te009
  | 10 => te010
  | 11 => te011
  | 12 => te012
  | 13 => te013
  | 14 => te014
  | 15 => te015
  | 16 => te016
  | 17 => te017
  | 18 => te018
  | 19 => te019
  | 20 => te020
  | 21 => te021
  | 22 => te022
  | 23 => te023
  | 24 => te024
  | 25 => te025
  | 26 => te026
  | 27 => te027
  | 28 => te028
  | 29 => te029
  | 30 => te030
  | 31 => te031
  | 32 => te032
  | 33 => te033
  | 34 => te034
  | 35 => te035
  | 36 => te036
  | 37 => te037
  | 38 => te038
  | 39 => te039
  | 40 => te040
  | 41 => te041
  | 42 => te042
  | 43 => te043
  | 44 => te044
  | 45 => te045
  | 46 => te046
  | 47 => te047
  | 48 => te048
  | 49 => te049
  | 50 => te050
  | 51 => te051
  | 52 => te052
  | 53 => te053
  | 54 => te054
  | 55 => te055
  | 56 => te056
  | 57 => te057
  | 58 => te058
  | 59 => te059
  | 60 => te060
  | 61 => te061
  | 62 => te062
  | 63 => te063
  | 64 => te064
  | 65 => te065
  | 66 => te066
  | 67 => te067
  | 68 => te068
  | 69 => te069
  | 70 => te070
  | 71 => te071
  | 72 => te072
  | 73 => te073
  | 74 => te074
  | 75 => te075
  | 76 => te076
  | 77 => te077
  | 78 => te078
  | 79 => te079
  | 80 => te080
  | 81 => te081
  | 82 => te082
  | 83 => te083
  | 84 => te084
  | 85 => te085
  | 86 => te086
  | 87 => te087
  | 88 => te088
  | 89 => te089
  | 90 => te090
  | 91 => te091
  | 92 => te092
  | 93 => te093
  | 94 => te094
  | 95 => te095
  | 96 => te096
  | 97 => te097
  | 98 => te098
  | 99 => te099
  | 100 => te100
  | 101 => te101
  | 102 => te102
  | 103 => te103
  | 104 => te104
  | 105 => te105
  | 106 => te106
  | 107 => te107
  | 108 => te108
  | 109 => te109
  | 110 => te110
  | 111 => te111
  | 112 => te112
  | 113 => te113
  | 114 => te114
  | 115 => te115
  | 116 => te116
  | 117 => te117
  | 118 => te118
  | 119 => te119
  | 120 => te120
  | 121 => te121
  | 122 => te122
  | 123 => te123
  | 124 => te124
  | 125 => te125
  | 126 => te126
  | 127 => te127
  | 128 => te128
  | 129 => te129
  | 130 => te130
  | 131 => te131
  | 132 => te132
  | 133 => te133
  | 134 => te134
  | 135 => te135
  | 136 => te136
  | 137 => te137
  | 138 => te138
  | 139 => te139
  | 140 => te140
  | 141 => te141
  | 142 => te142
  | 143 => te143
  | 144 => te144
  | 145 => te145
  | 146 => te146
  | 147 => te147
  | 148 => te148
  | 149 => te149
  | 150 => te150
  | 151 => te151
  | 152 => te152
  | 153 => te153
  | 154 => te154
  | 155 => te155
  | 156 => te156
  | 157 => te157
  | 158 => te158
  | 159 => te159
  | 160 => te160
  | 161 => te161
  | 162 => te162
  | 163 => te163
  | 164 => te164
  | 165 => te165
  | 166 => te166
  | 167 => te167
  | 168 => te168
  | 169 => te169
  | 170 => te170
  | 171 => te171
  | 172 => te172
  | 173 => te173
  | 174 => te174
  | 175 => te175
  | 176 => te176
  | 177 => te177
  | 178 => te178
  | 179 => te179
  | 180 => te180
  | 181 => te181
  | 182 => te182
  | 183 => te183
  | 184 => te184
  | 185 => te185
  | 186 => te186
  | 187 => te187
  | 188 => te188
  | 189 => te189
  | 190 => te190
  | 191 => te191
  | 192 => te192
  | 193 => te193
  | 194 => te194
  | 195 => te195
  | 196 => te196
  | 197 => te197
  | 198 => te198
  | 199 => te199
  | 200 => te200
  | 201 => te201
  | 202 => te202
  | 203 => te203
  | 204 => te204
  | 205 => te205
  | 206 => te206
  | 207 => te207
  | 208 => te208
  | 209 => te209
  | 210 => te210
  | 211 => te211
  | 212 => te212
  | 213 => te213
  | 214 => te214
  | 215 => te215
  | 216 => te216
  | 217 => te217
  | 218 => te218
  | 219 => te219
  | 220 => te220
  | 221 => te221
  | 222 => te222
  | 223 => te223
  | 224 => te224
  | 225 => te225
  | 226 => te226
  | 227 => te227
  | 228 => te228
  | 229 => te229
  | 230 => te230
  | 231 => te231
  | 232 => te232
  | 233 => te233
  | 234 => te234
  | 235 => te235
  | 236 => te236
  | 237 => te237
  | 238 => te238
  | 239 => te239
  | 240 => te240
  | 241 => te241
  | 242 => te242
  | 243 => te243
  | 244 => te244
  | 245 => te245
  | 246 => te246
  | 247 => te247
  | 248 => te248
  | 249 => te249
  | 250 => te250
  | 251 => te251
  | 252 => te252
  | 253 => te253
  | 254 => te254
  | 255 => te255
  | 256 => te256
  | 257 => te257
  | 258 => te258
  | 259 => te259
  | 260 => te260
  | 261 => te261
  | 262 => te262
  | 263 => te263
  | 264 => te264
  | 265 => te265
  | 266 => te266
  | 267 => te267
  | 268 => te268
  | 269 => te269
  | 270 => te270
  | 271 => te271
  | 272 => te272
  | 273 => te273
  | 274 => te274
  | 275 => te275
  | 276 => te276
  | 277 => te277
  | 278 => te278
  | 279 => te279
  | 280 => te280
  | 281 => te281
  | 282 => te282
  | 283 => te283
  | 284 => te284
  | 285 => te285
  | 286 => te286
  | 287 => te287
  | 288 => te288
  | 289 => te289
  | 290 => te290
  | 291 => te291
  | 292 => te292
  | 293 => te293
  | 294 => te294
  | 295 => te295
  | 296 => te296
  | 297 => te297
  | 298 => te298
  | 299 => te299
  | 300 => te300
  | 301 => te301
  | 302 => te302
  | 303 => te303
  | 304 => te304
  | 305 => te305
  | 306 => te306
  | 307 => te307
  | 308 => te308
  | 309 => te309
  | 310 => te310
  | 311 => te311
  | 312 => te312
  | 313 => te313
  | 314 => te314
  | 315 => te315
  | 316 => te316
  | 317 => te317
  | 318 => te318
  | 319 => te319
  | 320 => te320
  | 321 => te321
  | 322 => te322
  | 323 => te323
  | 324 => te324
  | 325 => te325
  | 326 => te326
  | 327 => te327
  | 328 => te328
  | 329 => te329
  | 330 => te330
  | 331 => te331
  | 332 => te332
  | 333 => te333
  | 334 => te334
  | 335 => te335
  | 336 => te336
  | 337 => te337
  | 338 => te338
  | 339 => te339
  | 340 => te340
  | 341 => te341
  | 342 => te342
  | 343 => te343
  | 344 => te344
  | 345 => te345
  | 346 => te346
  | 347 => te347
  | 348 => te348
  | 349 => te349
  | 350 => te350
  | 351 => te351
  | 352 => te352
  | 353 => te353
  | 354 => te354
  | 355 => te355
  | 356 => te356
  | 357 => te357
  | 358 => te358
  | 359 => te359
  | 360 => te360
  | 361 => te361
  | 362 => te362
  | 363 => te363
  | 364 => te364
  | 365 => te365
  | 366 => te366
  | 367 => te367
  | 368 => te368
  | 369 => te369
  | 370 => te370
  | 371 => te371
  | 372 => te372
  | 373 => te373
  | 374 => te374
  | 375 => te375
  | 376 => te376
  | 377 => te377
  | 378 => te378
  | 379 => te379
  | 380 => te380
  | 381 => te381
  | 382 => te382
  | 383 => te383
  | 384 => te384
  | 385 => te385
  | 386 => te386
  | 387 => te387
  | 388 => te388
  | 389 => te389
  | 390 => te390
  | 391 => te391
  | 392 => te392
  | 393 => te393
  | 394 => te394
  | 395 => te395
  | 396 => te396
  | 397 => te397
  | 398 => te398
  | 399 => te399
  | 400 => te400
  | 401 => te401
  | 402 => te402
  | 403 => te403
  | 404 => te404
  | 405 => te405
  | 406 => te406
  | 407 => te407
  | 408 => te408
  | 409 => te409
  | 410 => te410
  | 411 => te411
  | 412 => te412
  | 413 => te413
  | 414 => te414
  | 415 => te415
  | 416 => te416
  | 417 => te417
  | 418 => te418
  | 419 => te419
  | 420 => te420
  | 421 => te421
  | 422 => te422
  | 423 => te423
  | 424 => te424
  | 425 => te425
  | 426 => te426
  | 427 => te427
  | 428 => te428
  | 429 => te429
  | 430 => te430
  | 431 => te431
  | 432 => te432
  | 433 => te433
  | 434 => te434
  | 435 => te435
  | 436 => te436
  | 437 => te437
  | 438 => te438
  | 439 => te439
  | 440 => te440
  | 441 => te441
  | 442 => te442
  | 443 => te443
  | 444 => te444
  | 445 => te445
  | 446 => te446
  | 447 => te447
  | 448 => te448
  | 449 => te449
  | 450 => te450
  | 451 => te451
  | 452 => te452
  | 453 => te453
  | 454 => te454
  | 455 => te455
  | 456 => te456
  | 457 => te457
  | 458 => te458
  | 459 => te459
  | 460 => te460
  | 461 => te461
  | 462 => te462
  | 463 => te463
  | 464 => te464
  | 465 => te465
  | 466 => te466
  | 467 => te467
  | 468 => te468
  | 469 => te469
  | 470 => te470
  | 471 => te471
  | 472 => te472
  | 473 => te473
  | 474 => te474
  | 475 => te475
  | 476 => te476
  | 477 => te477
  | 478 => te478
  | 479 => te479
  | 480 => te480
  | 481 => te481
  | 482 => te482
  | 483 => te483
  | 484 => te484
  | 485 => te485
  | 486 => te486
  | 487 => te487
  | 488 => te488
  | 489 => te489
  | 490 => te490
  | 491 => te491
  | 492 => te492
  | 493 => te493
  | 494 => te494
  | 495 => te495
  | 496 => te496
  | 497 => te497
  | 498 => te498
  | 499 => te499
  | 500 => te500
  | 501 => te501
  | 502 => te502
  | 503 => te503
  | 504 => te504
  | 505 => te505
  | 506 => te506
  | 507 => te507
  | 508 => te508
  | 509 => te509
  | 510 => te510
  | 511 => te511
  | _ => te000
set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
theorem valid (k : ℕ) (hk : k < 512) : TrigWitnessValid k (entry k) := by
  interval_cases k
  exacts [tv000, tv001, tv002, tv003, tv004, tv005, tv006, tv007, tv008, tv009, tv010, tv011, tv012, tv013, tv014, tv015, tv016, tv017, tv018, tv019, tv020, tv021, tv022, tv023, tv024, tv025, tv026, tv027, tv028, tv029, tv030, tv031, tv032, tv033, tv034, tv035, tv036, tv037, tv038, tv039, tv040, tv041, tv042, tv043, tv044, tv045, tv046, tv047, tv048, tv049, tv050, tv051, tv052, tv053, tv054, tv055, tv056, tv057, tv058, tv059, tv060, tv061, tv062, tv063, tv064, tv065, tv066, tv067, tv068, tv069, tv070, tv071, tv072, tv073, tv074, tv075, tv076, tv077, tv078, tv079, tv080, tv081, tv082, tv083, tv084, tv085, tv086, tv087, tv088, tv089, tv090, tv091, tv092, tv093, tv094, tv095, tv096, tv097, tv098, tv099, tv100, tv101, tv102, tv103, tv104, tv105, tv106, tv107, tv108, tv109, tv110, tv111, tv112, tv113, tv114, tv115, tv116, tv117, tv118, tv119, tv120, tv121, tv122, tv123, tv124, tv125, tv126, tv127, tv128, tv129, tv130, tv131, tv132, tv133, tv134, tv135, tv136, tv137, tv138, tv139, tv140, tv141, tv142, tv143, tv144, tv145, tv146, tv147, tv148, tv149, tv150, tv151, tv152, tv153, tv154, tv155, tv156, tv157, tv158, tv159, tv160, tv161, tv162, tv163, tv164, tv165, tv166, tv167, tv168, tv169, tv170, tv171, tv172, tv173, tv174, tv175, tv176, tv177, tv178, tv179, tv180, tv181, tv182, tv183, tv184, tv185, tv186, tv187, tv188, tv189, tv190, tv191, tv192, tv193, tv194, tv195, tv196, tv197, tv198, tv199, tv200, tv201, tv202, tv203, tv204, tv205, tv206, tv207, tv208, tv209, tv210, tv211, tv212, tv213, tv214, tv215, tv216, tv217, tv218, tv219, tv220, tv221, tv222, tv223, tv224, tv225, tv226, tv227, tv228, tv229, tv230, tv231, tv232, tv233, tv234, tv235, tv236, tv237, tv238, tv239, tv240, tv241, tv242, tv243, tv244, tv245, tv246, tv247, tv248, tv249, tv250, tv251, tv252, tv253, tv254, tv255, tv256, tv257, tv258, tv259, tv260, tv261, tv262, tv263, tv264, tv265, tv266, tv267, tv268, tv269, tv270, tv271, tv272, tv273, tv274, tv275, tv276, tv277, tv278, tv279, tv280, tv281, tv282, tv283, tv284, tv285, tv286, tv287, tv288, tv289, tv290, tv291, tv292, tv293, tv294, tv295, tv296, tv297, tv298, tv299, tv300, tv301, tv302, tv303, tv304, tv305, tv306, tv307, tv308, tv309, tv310, tv311, tv312, tv313, tv314, tv315, tv316, tv317, tv318, tv319, tv320, tv321, tv322, tv323, tv324, tv325, tv326, tv327, tv328, tv329, tv330, tv331, tv332, tv333, tv334, tv335, tv336, tv337, tv338, tv339, tv340, tv341, tv342, tv343, tv344, tv345, tv346, tv347, tv348, tv349, tv350, tv351, tv352, tv353, tv354, tv355, tv356, tv357, tv358, tv359, tv360, tv361, tv362, tv363, tv364, tv365, tv366, tv367, tv368, tv369, tv370, tv371, tv372, tv373, tv374, tv375, tv376, tv377, tv378, tv379, tv380, tv381, tv382, tv383, tv384, tv385, tv386, tv387, tv388, tv389, tv390, tv391, tv392, tv393, tv394, tv395, tv396, tv397, tv398, tv399, tv400, tv401, tv402, tv403, tv404, tv405, tv406, tv407, tv408, tv409, tv410, tv411, tv412, tv413, tv414, tv415, tv416, tv417, tv418, tv419, tv420, tv421, tv422, tv423, tv424, tv425, tv426, tv427, tv428, tv429, tv430, tv431, tv432, tv433, tv434, tv435, tv436, tv437, tv438, tv439, tv440, tv441, tv442, tv443, tv444, tv445, tv446, tv447, tv448, tv449, tv450, tv451, tv452, tv453, tv454, tv455, tv456, tv457, tv458, tv459, tv460, tv461, tv462, tv463, tv464, tv465, tv466, tv467, tv468, tv469, tv470, tv471, tv472, tv473, tv474, tv475, tv476, tv477, tv478, tv479, tv480, tv481, tv482, tv483, tv484, tv485, tv486, tv487, tv488, tv489, tv490, tv491, tv492, tv493, tv494, tv495, tv496, tv497, tv498, tv499, tv500, tv501, tv502, tv503, tv504, tv505, tv506, tv507, tv508, tv509, tv510, tv511]
end EHP.TrigTable
end
section
namespace EHP
instance : Std.Symm GridRectangle.separated where
  symm r s h := by
    rcases h with h | h | h | h
    exacts [Or.inr (Or.inl h), Or.inl h, Or.inr (Or.inr (Or.inr h)), Or.inr (Or.inr (Or.inl h))]
theorem rectangleList_valid (rs : List GridRectangle) (hv : ∀ r ∈ rs, r.valid) :
    ∀ r ∈ rs.toFinset, r.valid := by
  intro r hr
  exact hv r (mem_toFinset.1 hr)
theorem rectangleList_separated (rs : List GridRectangle) (hp : rs.Pairwise GridRectangle.separated) :
    ∀ r ∈ rs.toFinset, ∀ s ∈ rs.toFinset, r ≠ s → r.separated s := by
  intro r hr s hs hne
  exact hp.forall (mem_toFinset.1 hr) (mem_toFinset.1 hs) hne
theorem rectangleList_checked (T : ℕ → Inclusion.DInterval Dyadic × Inclusion.DInterval Dyadic)
    (a : QuarticInput) (rs : List GridRectangle)
    (hc : ∀ r ∈ rs, quarticRectangleCheck T a r = true) :
    ∀ r ∈ rs.toFinset, quarticRectangleCheck T a r = true := by
  intro r hr
  exact hc r (mem_toFinset.1 hr)
theorem rectangleList_sum (rs : List GridRectangle) (hn : rs.Nodup) :
    ∑ r ∈ rs.toFinset, r.areaUnits = (rs.map GridRectangle.areaUnits).sum :=
  List.sum_toFinset _ hn
end EHP
end
section
open Inclusion
namespace EHP.QuarticCertificates.S2P109To110
set_option maxRecDepth 20000 in
section
set_option maxHeartbeats 4000000 in
section
def parameterBox : ComplexDyadicInterval := quarticChartBox 2 (quarticParameterRange 109 110) 60
def input : QuarticInput where
  E := ⟨(.Icc (dP (-16433336) 24) (dP (-16092958) 24)), (.Icc (dP (-4259216) 24) (dP (-3990982) 24))⟩
  J := ⟨(.Icc (dP (20195296) 24) (dP (20778023) 24)), (.Icc (dP (2792656) 24) (dP (3315014) 24))⟩
  C := ⟨(.Icc (dP (8934704) 24) (dP (9309265) 24)), (.Icc (dP (218194) 24) (dP (596294) 24))⟩
  Z := ⟨(.Icc (dP (-20657937) 24) (dP (-20555155) 24)), (.Icc (dP (-2140908) 24) (dP (-2011433) 24))⟩
  F := (20768578 / 16777216)
  G := (9208232 / 16777216)
  gamma := (13525476 / 16777216)
theorem input_checked : quarticInputCheck parameterBox 60 input = true := by decide +kernel
end
end
end EHP.QuarticCertificates.S2P109To110
end
section
open Inclusion
namespace EHP.QuarticCertificates.S2P109To110
def rc000 : GridRectangle := ⟨110, 122, 79, 95⟩
private def ckp1 (ν0 : _) (h : quarticRectangleCheck TrigTable.entry input ν0 = true := by decide +kernel) :
    PLift (quarticRectangleCheck TrigTable.entry input ν0 = true) := ⟨h⟩

def ck000 := ckp1 rc000
def rc001 : GridRectangle := ⟨122, 134, 79, 95⟩
def ck001 := ckp1 rc001
def rc002 : GridRectangle := ⟨134, 146, 84, 98⟩
def ck002 := ckp1 rc002
def rc003 : GridRectangle := ⟨95, 107, 87, 100⟩
def ck003 := ckp1 rc003
def rc004 : GridRectangle := ⟨82, 93, 110, 122⟩
def ck004 := ckp1 rc004
def rc005 : GridRectangle := ⟨146, 157, 92, 104⟩
def ck005 := ckp1 rc005
def rc006 : GridRectangle := ⟨151, 162, 112, 124⟩
def ck006 := ckp1 rc006
def rc007 : GridRectangle := ⟨84, 95, 97, 108⟩
def ck007 := ckp1 rc007
def rc008 : GridRectangle := ⟨80, 90, 122, 133⟩
def ck008 := ckp1 rc008
def rc009 : GridRectangle := ⟨107, 118, 95, 105⟩
def ck009 := ckp1 rc009
def rc010 : GridRectangle := ⟨118, 129, 95, 105⟩
def ck010 := ckp1 rc010
def rc011 : GridRectangle := ⟨162, 171, 113, 125⟩
def ck011 := ckp1 rc011
def rc012 : GridRectangle := ⟨95, 107, 100, 109⟩
def ck012 := ckp1 rc012
def rc013 : GridRectangle := ⟨90, 100, 122, 132⟩
def ck013 := ckp1 rc013
def rc014 : GridRectangle := ⟨136, 146, 98, 108⟩
def ck014 := ckp1 rc014
def rc015 : GridRectangle := ⟨148, 158, 124, 134⟩
def ck015 := ckp1 rc015
def rc016 : GridRectangle := ⟨157, 167, 102, 112⟩
def ck016 := ckp1 rc016
def rc017 : GridRectangle := ⟨72, 81, 111, 121⟩
def ck017 := ckp1 rc017
def rc018 : GridRectangle := ⟨93, 102, 109, 119⟩
def ck018 := ckp1 rc018
def rc019 : GridRectangle := ⟨142, 151, 113, 123⟩
def ck019 := ckp1 rc019
def rc020 : GridRectangle := ⟨146, 157, 104, 112⟩
def ck020 := ckp1 rc020
def rc021 : GridRectangle := ⟨71, 80, 121, 130⟩
def ck021 := ckp1 rc021
def rc022 : GridRectangle := ⟨158, 167, 125, 134⟩
def ck022 := ckp1 rc022
def rc023 : GridRectangle := ⟨140, 148, 123, 132⟩
def ck023 := ckp1 rc023
def rc024 : GridRectangle := ⟨100, 107, 119, 129⟩
def ck024 := ckp1 rc024
def rc025 : GridRectangle := ⟨129, 136, 98, 108⟩
def ck025 := ckp1 rc025
def rc026 : GridRectangle := ⟨171, 177, 114, 125⟩
def ck026 := ckp1 rc026
def rc027 : GridRectangle := ⟨76, 84, 102, 110⟩
def ck027 := ckp1 rc027
def rc028 : GridRectangle := ⟨102, 110, 79, 87⟩
def ck028 := ckp1 rc028
def rc029 : GridRectangle := ⟨167, 175, 125, 133⟩
def ck029 := ckp1 rc029
def rc030 : GridRectangle := ⟨102, 109, 109, 118⟩
def ck030 := ckp1 rc030
def rc031 : GridRectangle := ⟨87, 94, 89, 97⟩
def ck031 := ckp1 rc031
def rc032 : GridRectangle := ⟨135, 142, 108, 116⟩
def ck032 := ckp1 rc032
def rc033 : GridRectangle := ⟨109, 117, 105, 112⟩
def ck033 := ckp1 rc033
def rc034 : GridRectangle := ⟨146, 154, 85, 92⟩
def ck034 := ckp1 rc034
def rc035 : GridRectangle := ⟨117, 128, 105, 110⟩
def ck035 := ckp1 rc035
def rc036 : GridRectangle := ⟨157, 164, 94, 101⟩
def ck036 := ckp1 rc036
def rc037 : GridRectangle := ⟨65, 71, 118, 126⟩
def ck037 := ckp1 rc037
def rc038 : GridRectangle := ⟨167, 173, 105, 113⟩
def ck038 := ckp1 rc038
def rc039 : GridRectangle := ⟨135, 140, 117, 126⟩
def ck039 := ckp1 rc039
def rc040 : GridRectangle := ⟨134, 143, 79, 84⟩
def ck040 := ckp1 rc040
def rc041 : GridRectangle := ⟨117, 128, 75, 79⟩
def ck041 := ckp1 rc041
def rc042 : GridRectangle := ⟨90, 97, 132, 138⟩
def ck042 := ckp1 rc042
def rc043 : GridRectangle := ⟨107, 112, 118, 126⟩
def ck043 := ckp1 rc043
def rc044 : GridRectangle := ⟨175, 180, 125, 133⟩
def ck044 := ckp1 rc044
def rc045 : GridRectangle := ⟨72, 78, 130, 136⟩
def ck045 := ckp1 rc045
def rc046 : GridRectangle := ⟨83, 89, 133, 139⟩
def ck046 := ckp1 rc046
def rc047 : GridRectangle := ⟨100, 106, 129, 135⟩
def ck047 := ckp1 rc047
def rc048 : GridRectangle := ⟨128, 134, 108, 114⟩
def ck048 := ckp1 rc048
def rc049 : GridRectangle := ⟨134, 140, 126, 132⟩
def ck049 := ckp1 rc049
def rc050 : GridRectangle := ⟨152, 158, 134, 140⟩
def ck050 := ckp1 rc050
def rc051 : GridRectangle := ⟨66, 71, 126, 133⟩
def ck051 := ckp1 rc051
def rc052 : GridRectangle := ⟨107, 111, 126, 134⟩
def ck052 := ckp1 rc052
def rc053 : GridRectangle := ⟨177, 181, 116, 124⟩
def ck053 := ckp1 rc053
def rc054 : GridRectangle := ⟨119, 127, 110, 114⟩
def ck054 := ckp1 rc054
def rc055 : GridRectangle := ⟨67, 72, 112, 118⟩
def ck055 := ckp1 rc055
def rc056 : GridRectangle := ⟨79, 84, 96, 102⟩
def ck056 := ckp1 rc056
def rc057 : GridRectangle := ⟨97, 102, 81, 87⟩
def ck057 := ckp1 rc057
def rc058 : GridRectangle := ⟨109, 114, 112, 118⟩
def ck058 := ckp1 rc058
def rc059 : GridRectangle := ⟨141, 146, 132, 138⟩
def ck059 := ckp1 rc059
def rc060 : GridRectangle := ⟨147, 152, 134, 140⟩
def ck060 := ckp1 rc060
def rc061 : GridRectangle := ⟨158, 163, 134, 140⟩
def ck061 := ckp1 rc061
def rc062 : GridRectangle := ⟨71, 76, 105, 110⟩
def ck062 := ckp1 rc062
def rc063 : GridRectangle := ⟨78, 83, 133, 138⟩
def ck063 := ckp1 rc063
def rc064 : GridRectangle := ⟨114, 119, 112, 117⟩
def ck064 := ckp1 rc064
def rc065 : GridRectangle := ⟨130, 135, 114, 119⟩
def ck065 := ckp1 rc065
def rc066 : GridRectangle := ⟨163, 168, 134, 139⟩
def ck066 := ckp1 rc066
def rc067 : GridRectangle := ⟨168, 173, 133, 138⟩
def ck067 := ckp1 rc067
def rc068 : GridRectangle := ⟨107, 110, 87, 95⟩
def ck068 := ckp1 rc068
def rc069 : GridRectangle := ⟨131, 135, 119, 125⟩
def ck069 := ckp1 rc069
def rc070 : GridRectangle := ⟨128, 136, 76, 79⟩
def ck070 := ckp1 rc070
def rc071 : GridRectangle := ⟨62, 65, 121, 128⟩
def ck071 := ckp1 rc071
def rc072 : GridRectangle := ⟨97, 100, 132, 139⟩
def ck072 := ckp1 rc072
def rc073 : GridRectangle := ⟨111, 114, 126, 133⟩
def ck073 := ckp1 rc073
def rc074 : GridRectangle := ⟨112, 115, 118, 125⟩
def ck074 := ckp1 rc074
def rc075 : GridRectangle := ⟨131, 134, 125, 132⟩
def ck075 := ckp1 rc075
def rc076 : GridRectangle := ⟨173, 176, 107, 114⟩
def ck076 := ckp1 rc076
def rc077 : GridRectangle := ⟨180, 183, 124, 131⟩
def ck077 := ckp1 rc077
def rc078 : GridRectangle := ⟨93, 100, 119, 122⟩
def ck078 := ckp1 rc078
def rc079 : GridRectangle := ⟨109, 116, 76, 79⟩
def ck079 := ckp1 rc079
def rc080 : GridRectangle := ⟨136, 140, 132, 137⟩
def ck080 := ckp1 rc080
def rc081 : GridRectangle := ⟨142, 146, 108, 113⟩
def ck081 := ckp1 rc081
def rc082 : GridRectangle := ⟨154, 158, 87, 92⟩
def ck082 := ckp1 rc082
def rc083 : GridRectangle := ⟨164, 168, 97, 102⟩
def ck083 := ckp1 rc083
def rc084 : GridRectangle := ⟨84, 87, 91, 97⟩
def ck084 := ckp1 rc084
def rc085 : GridRectangle := ⟨84, 93, 108, 110⟩
def ck085 := ckp1 rc085
def rc086 : GridRectangle := ⟨68, 72, 133, 137⟩
def ck086 := ckp1 rc086
def rc087 : GridRectangle := ⟨91, 95, 85, 89⟩
def ck087 := ckp1 rc087
def rc088 : GridRectangle := ⟨100, 104, 135, 139⟩
def ck088 := ckp1 rc088
def rc089 : GridRectangle := ⟨119, 123, 114, 118⟩
def ck089 := ckp1 rc089
def rc090 : GridRectangle := ⟨123, 127, 114, 118⟩
def ck090 := ckp1 rc090
def rc091 : GridRectangle := ⟨143, 147, 80, 84⟩
def ck091 := ckp1 rc091
def rc092 : GridRectangle := ⟨168, 172, 101, 105⟩
def ck092 := ckp1 rc092
def rc093 : GridRectangle := ⟨173, 177, 133, 137⟩
def ck093 := ckp1 rc093
def rc094 : GridRectangle := ⟨63, 66, 128, 133⟩
def ck094 := ckp1 rc094
def rc095 : GridRectangle := ⟨114, 117, 125, 130⟩
def ck095 := ckp1 rc095
def rc096 : GridRectangle := ⟨127, 130, 114, 119⟩
def ck096 := ckp1 rc096
def rc097 : GridRectangle := ⟨89, 94, 138, 141⟩
def ck097 := ckp1 rc097
def rc098 : GridRectangle := ⟨129, 134, 95, 98⟩
def ck098 := ckp1 rc098
def rc099 : GridRectangle := ⟨140, 142, 116, 123⟩
def ck099 := ckp1 rc099
def rc100 : GridRectangle := ⟨81, 82, 110, 122⟩
def ck100 := ckp1 rc100
def rc101 : GridRectangle := ⟨115, 117, 117, 123⟩
def ck101 := ckp1 rc101
def rc102 : GridRectangle := ⟨129, 131, 119, 125⟩
def ck102 := ckp1 rc102
def rc103 : GridRectangle := ⟨129, 131, 125, 131⟩
def ck103 := ckp1 rc103
def rc104 : GridRectangle := ⟨181, 183, 118, 124⟩
def ck104 := ckp1 rc104
def rc105 : GridRectangle := ⟨183, 185, 123, 129⟩
def ck105 := ckp1 rc105
def rc106 : GridRectangle := ⟨68, 71, 108, 112⟩
def ck106 := ckp1 rc106
def rc107 : GridRectangle := ⟨73, 76, 136, 140⟩
def ck107 := ckp1 rc107
def rc108 : GridRectangle := ⟨76, 79, 98, 102⟩
def ck108 := ckp1 rc108
def rc109 : GridRectangle := ⟨94, 97, 138, 142⟩
def ck109 := ckp1 rc109
def rc110 : GridRectangle := ⟨104, 107, 135, 139⟩
def ck110 := ckp1 rc110
def rc111 : GridRectangle := ⟨107, 110, 134, 138⟩
def ck111 := ckp1 rc111
def rc112 : GridRectangle := ⟨133, 136, 132, 136⟩
def ck112 := ckp1 rc112
def rc113 : GridRectangle := ⟨144, 147, 138, 142⟩
def ck113 := ckp1 rc113
def rc114 : GridRectangle := ⟨158, 161, 90, 94⟩
def ck114 := ckp1 rc114
def rc115 : GridRectangle := ⟨176, 179, 110, 114⟩
def ck115 := ckp1 rc115
def rc116 : GridRectangle := ⟨78, 82, 138, 141⟩
def ck116 := ckp1 rc116
def rc117 : GridRectangle := ⟨85, 89, 139, 142⟩
def ck117 := ckp1 rc117
def rc118 : GridRectangle := ⟨147, 151, 82, 85⟩
def ck118 := ckp1 rc118
def rc119 : GridRectangle := ⟨152, 156, 140, 143⟩
def ck119 := ckp1 rc119
def rc120 : GridRectangle := ⟨65, 67, 113, 118⟩
def ck120 := ckp1 rc120
def rc121 : GridRectangle := ⟨95, 97, 82, 87⟩
def ck121 := ckp1 rc121
def rc122 : GridRectangle := ⟨156, 161, 140, 142⟩
def ck122 := ckp1 rc122
def rc123 : GridRectangle := ⟨71, 81, 110, 111⟩
def ck123 := ckp1 rc123
def rc124 : GridRectangle := ⟨65, 68, 133, 136⟩
def ck124 := ckp1 rc124
def rc125 : GridRectangle := ⟨73, 76, 101, 104⟩
def ck125 := ckp1 rc125
def rc126 : GridRectangle := ⟨81, 84, 93, 96⟩
def ck126 := ckp1 rc126
def rc127 : GridRectangle := ⟨82, 85, 139, 142⟩
def ck127 := ckp1 rc127
def rc128 : GridRectangle := ⟨97, 100, 139, 142⟩
def ck128 := ckp1 rc128
def rc129 : GridRectangle := ⟨117, 120, 118, 121⟩
def ck129 := ckp1 rc129
def rc130 : GridRectangle := ⟨138, 141, 137, 140⟩
def ck130 := ckp1 rc130
def rc131 : GridRectangle := ⟨141, 144, 138, 141⟩
def ck131 := ckp1 rc131
def rc132 : GridRectangle := ⟨147, 150, 140, 143⟩
def ck132 := ckp1 rc132
def rc133 : GridRectangle := ⟨161, 164, 140, 143⟩
def ck133 := ckp1 rc133
def rc134 : GridRectangle := ⟨164, 167, 139, 142⟩
def ck134 := ckp1 rc134
def rc135 : GridRectangle := ⟨168, 171, 138, 141⟩
def ck135 := ckp1 rc135
def rc136 : GridRectangle := ⟨177, 180, 133, 136⟩
def ck136 := ckp1 rc136
def rc137 : GridRectangle := ⟨180, 183, 131, 134⟩
def ck137 := ckp1 rc137
def rc138 : GridRectangle := ⟨94, 95, 89, 97⟩
def ck138 := ckp1 rc138
def rc139 : GridRectangle := ⟨60, 62, 125, 129⟩
def ck139 := ckp1 rc139
def rc140 : GridRectangle := ⟨63, 65, 116, 120⟩
def ck140 := ckp1 rc140
def rc141 : GridRectangle := ⟨76, 78, 136, 140⟩
def ck141 := ckp1 rc141
def rc142 : GridRectangle := ⟨107, 109, 105, 109⟩
def ck142 := ckp1 rc142
def rc143 : GridRectangle := ⟨111, 113, 133, 137⟩
def ck143 := ckp1 rc143
def rc144 : GridRectangle := ⟨114, 116, 130, 134⟩
def ck144 := ckp1 rc144
def rc145 : GridRectangle := ⟨127, 129, 119, 123⟩
def ck145 := ckp1 rc145
def rc146 : GridRectangle := ⟨127, 129, 124, 128⟩
def ck146 := ckp1 rc146
def rc147 : GridRectangle := ⟨131, 133, 132, 136⟩
def ck147 := ckp1 rc147
def rc148 : GridRectangle := ⟨136, 140, 77, 79⟩
def ck148 := ckp1 rc148
def rc149 : GridRectangle := ⟨177, 181, 114, 116⟩
def ck149 := ckp1 rc149
def rc150 : GridRectangle := ⟨120, 127, 74, 75⟩
def ck150 := ckp1 rc150
def rc151 : GridRectangle := ⟨157, 164, 101, 102⟩
def ck151 := ckp1 rc151
def rc152 : GridRectangle := ⟨106, 107, 129, 135⟩
def ck152 := ckp1 rc152
def rc153 : GridRectangle := ⟨134, 135, 108, 114⟩
def ck153 := ckp1 rc153
def rc154 : GridRectangle := ⟨146, 147, 132, 138⟩
def ck154 := ckp1 rc154
def rc155 : GridRectangle := ⟨61, 63, 129, 132⟩
def ck155 := ckp1 rc155
def rc156 : GridRectangle := ⟨71, 73, 137, 140⟩
def ck156 := ckp1 rc156
def rc157 : GridRectangle := ⟨78, 80, 130, 133⟩
def ck157 := ckp1 rc157
def rc158 : GridRectangle := ⟨89, 91, 86, 89⟩
def ck158 := ckp1 rc158
def rc159 : GridRectangle := ⟨100, 102, 139, 142⟩
def ck159 := ckp1 rc159
def rc160 : GridRectangle := ⟨102, 104, 139, 142⟩
def ck160 := ckp1 rc160
def rc161 : GridRectangle := ⟨117, 119, 121, 124⟩
def ck161 := ckp1 rc161
def rc162 : GridRectangle := ⟨117, 119, 124, 127⟩
def ck162 := ckp1 rc162
def rc163 : GridRectangle := ⟨117, 119, 127, 130⟩
def ck163 := ckp1 rc163
def rc164 : GridRectangle := ⟨120, 122, 118, 121⟩
def ck164 := ckp1 rc164
def rc165 : GridRectangle := ⟨122, 124, 118, 121⟩
def ck165 := ckp1 rc165
def rc166 : GridRectangle := ⟨124, 126, 118, 121⟩
def ck166 := ckp1 rc166
def rc167 : GridRectangle := ⟨127, 129, 128, 131⟩
def ck167 := ckp1 rc167
def rc168 : GridRectangle := ⟨129, 131, 131, 134⟩
def ck168 := ckp1 rc168
def rc169 : GridRectangle := ⟨134, 136, 136, 139⟩
def ck169 := ckp1 rc169
def rc170 : GridRectangle := ⟨136, 138, 137, 140⟩
def ck170 := ckp1 rc170
def rc171 : GridRectangle := ⟨150, 152, 140, 143⟩
def ck171 := ckp1 rc171
def rc172 : GridRectangle := ⟨161, 163, 91, 94⟩
def ck172 := ckp1 rc172
def rc173 : GridRectangle := ⟨164, 166, 94, 97⟩
def ck173 := ckp1 rc173
def rc174 : GridRectangle := ⟨168, 170, 98, 101⟩
def ck174 := ckp1 rc174
def rc175 : GridRectangle := ⟨171, 173, 138, 141⟩
def ck175 := ckp1 rc175
def rc176 : GridRectangle := ⟨173, 175, 104, 107⟩
def ck176 := ckp1 rc176
def rc177 : GridRectangle := ⟨173, 175, 137, 140⟩
def ck177 := ckp1 rc177
def rc178 : GridRectangle := ⟨183, 185, 129, 132⟩
def ck178 := ckp1 rc178
def rc179 : GridRectangle := ⟨89, 92, 141, 143⟩
def ck179 := ckp1 rc179
def rc180 : GridRectangle := ⟨105, 108, 77, 79⟩
def ck180 := ckp1 rc180
def rc181 : GridRectangle := ⟨156, 159, 142, 144⟩
def ck181 := ckp1 rc181
def rc182 : GridRectangle := ⟨89, 90, 133, 138⟩
def ck182 := ckp1 rc182
def rc183 : GridRectangle := ⟨116, 117, 74, 79⟩
def ck183 := ckp1 rc183
def rc184 : GridRectangle := ⟨140, 141, 132, 137⟩
def ck184 := ckp1 rc184
def rc185 : GridRectangle := ⟨71, 76, 104, 105⟩
def ck185 := ckp1 rc185
def rc186 : GridRectangle := ⟨102, 107, 118, 119⟩
def ck186 := ckp1 rc186
def rc187 : GridRectangle := ⟨128, 133, 75, 76⟩
def ck187 := ckp1 rc187
def rc188 : GridRectangle := ⟨135, 140, 116, 117⟩
def ck188 := ckp1 rc188
def rc189 : GridRectangle := ⟨146, 151, 112, 113⟩
def ck189 := ckp1 rc189
def rc190 : GridRectangle := ⟨162, 167, 112, 113⟩
def ck190 := ckp1 rc190
def rc191 : GridRectangle := ⟨61, 62, 120, 124⟩
def ck191 := ckp1 rc191
def rc192 : GridRectangle := ⟨110, 111, 134, 138⟩
def ck192 := ckp1 rc192
def rc193 : GridRectangle := ⟨116, 117, 130, 134⟩
def ck193 := ckp1 rc193
def rc194 : GridRectangle := ⟨126, 127, 118, 122⟩
def ck194 := ckp1 rc194
def rc195 : GridRectangle := ⟨127, 128, 110, 114⟩
def ck195 := ckp1 rc195
def rc196 : GridRectangle := ⟨181, 182, 114, 118⟩
def ck196 := ckp1 rc196
def rc197 : GridRectangle := ⟨183, 184, 118, 122⟩
def ck197 := ckp1 rc197
def rc198 : GridRectangle := ⟨185, 186, 125, 129⟩
def ck198 := ckp1 rc198
def rc199 : GridRectangle := ⟨63, 65, 133, 135⟩
def ck199 := ckp1 rc199
def rc200 : GridRectangle := ⟨66, 68, 110, 112⟩
def ck200 := ckp1 rc200
def rc201 : GridRectangle := ⟨66, 68, 136, 138⟩
def ck201 := ckp1 rc201
def rc202 : GridRectangle := ⟨68, 70, 137, 139⟩
def ck202 := ckp1 rc202
def rc203 : GridRectangle := ⟨69, 71, 106, 108⟩
def ck203 := ckp1 rc203
def rc204 : GridRectangle := ⟨75, 77, 140, 142⟩
def ck204 := ckp1 rc204
def rc205 : GridRectangle := ⟨79, 81, 141, 143⟩
def ck205 := ckp1 rc205
def rc206 : GridRectangle := ⟨85, 87, 89, 91⟩
def ck206 := ckp1 rc206
def rc207 : GridRectangle := ⟨86, 88, 142, 144⟩
def ck207 := ckp1 rc207
def rc208 : GridRectangle := ⟨92, 94, 141, 143⟩
def ck208 := ckp1 rc208
def rc209 : GridRectangle := ⟨93, 95, 83, 85⟩
def ck209 := ckp1 rc209
def rc210 : GridRectangle := ⟨94, 96, 142, 144⟩
def ck210 := ckp1 rc210
def rc211 : GridRectangle := ⟨104, 106, 139, 141⟩
def ck211 := ckp1 rc211
def rc212 : GridRectangle := ⟨106, 108, 139, 141⟩
def ck212 := ckp1 rc212
def rc213 : GridRectangle := ⟨108, 110, 138, 140⟩
def ck213 := ckp1 rc213
def rc214 : GridRectangle := ⟨113, 115, 134, 136⟩
def ck214 := ckp1 rc214
def rc215 : GridRectangle := ⟨115, 117, 123, 125⟩
def ck215 := ckp1 rc215
def rc216 : GridRectangle := ⟨117, 119, 110, 112⟩
def ck216 := ckp1 rc216
def rc217 : GridRectangle := ⟨132, 134, 136, 138⟩
def ck217 := ckp1 rc217
def rc218 : GridRectangle := ⟨139, 141, 140, 142⟩
def ck218 := ckp1 rc218
def rc219 : GridRectangle := ⟨142, 144, 141, 143⟩
def ck219 := ckp1 rc219
def rc220 : GridRectangle := ⟨145, 147, 142, 144⟩
def ck220 := ckp1 rc220
def rc221 : GridRectangle := ⟨153, 155, 143, 145⟩
def ck221 := ckp1 rc221
def rc222 : GridRectangle := ⟨159, 161, 142, 144⟩
def ck222 := ckp1 rc222
def rc223 : GridRectangle := ⟨175, 177, 137, 139⟩
def ck223 := ckp1 rc223
def rc224 : GridRectangle := ⟨176, 178, 108, 110⟩
def ck224 := ckp1 rc224
def rc225 : GridRectangle := ⟨177, 179, 136, 138⟩
def ck225 := ckp1 rc225
def rc226 : GridRectangle := ⟨179, 181, 112, 114⟩
def ck226 := ckp1 rc226
def rc227 : GridRectangle := ⟨180, 182, 134, 136⟩
def ck227 := ckp1 rc227
def rc228 : GridRectangle := ⟨112, 116, 75, 76⟩
def ck228 := ckp1 rc228
def rc229 : GridRectangle := ⟨158, 162, 124, 125⟩
def ck229 := ckp1 rc229
def rc230 : GridRectangle := ⟨62, 63, 117, 120⟩
def ck230 := ckp1 rc230
def rc231 : GridRectangle := ⟨62, 63, 132, 135⟩
def ck231 := ckp1 rc231
def rc232 : GridRectangle := ⟨70, 71, 137, 140⟩
def ck232 := ckp1 rc232
def rc233 : GridRectangle := ⟨71, 72, 118, 121⟩
def ck233 := ckp1 rc233
def rc234 : GridRectangle := ⟨71, 72, 130, 133⟩
def ck234 := ckp1 rc234
def rc235 : GridRectangle := ⟨108, 109, 76, 79⟩
def ck235 := ckp1 rc235
def rc236 : GridRectangle := ⟨117, 118, 130, 133⟩
def ck236 := ckp1 rc236
def rc237 : GridRectangle := ⟨119, 120, 121, 124⟩
def ck237 := ckp1 rc237
def rc238 : GridRectangle := ⟨119, 120, 124, 127⟩
def ck238 := ckp1 rc238
def rc239 : GridRectangle := ⟨119, 120, 127, 130⟩
def ck239 := ckp1 rc239
def rc240 : GridRectangle := ⟨126, 127, 122, 125⟩
def ck240 := ckp1 rc240
def rc241 : GridRectangle := ⟨126, 127, 125, 128⟩
def ck241 := ckp1 rc241
def rc242 : GridRectangle := ⟨126, 127, 128, 131⟩
def ck242 := ckp1 rc242
def rc243 : GridRectangle := ⟨128, 129, 105, 108⟩
def ck243 := ckp1 rc243
def rc244 : GridRectangle := ⟨128, 129, 131, 134⟩
def ck244 := ckp1 rc244
def rc245 : GridRectangle := ⟨167, 168, 102, 105⟩
def ck245 := ckp1 rc245
def rc246 : GridRectangle := ⟨167, 168, 139, 142⟩
def ck246 := ckp1 rc246
def rc247 : GridRectangle := ⟨172, 173, 101, 104⟩
def ck247 := ckp1 rc247
def rc248 : GridRectangle := ⟨184, 185, 120, 123⟩
def ck248 := ckp1 rc248
def rc249 : GridRectangle := ⟨62, 65, 120, 121⟩
def ck249 := ckp1 rc249
def rc250 : GridRectangle := ⟨82, 85, 142, 143⟩
def ck250 := ckp1 rc250
def rc251 : GridRectangle := ⟨96, 99, 142, 143⟩
def ck251 := ckp1 rc251
def rc252 : GridRectangle := ⟨99, 102, 80, 81⟩
def ck252 := ckp1 rc252
def rc253 : GridRectangle := ⟨117, 120, 74, 75⟩
def ck253 := ckp1 rc253
def rc254 : GridRectangle := ⟨127, 130, 74, 75⟩
def ck254 := ckp1 rc254
def rc255 : GridRectangle := ⟨140, 143, 78, 79⟩
def ck255 := ckp1 rc255
def rc256 : GridRectangle := ⟨148, 151, 123, 124⟩
def ck256 := ckp1 rc256
def rc257 : GridRectangle := ⟨148, 151, 143, 144⟩
def ck257 := ckp1 rc257
def rc258 : GridRectangle := ⟨151, 154, 84, 85⟩
def ck258 := ckp1 rc258
def rc259 : GridRectangle := ⟨154, 157, 86, 87⟩
def ck259 := ckp1 rc259
def rc260 : GridRectangle := ⟨164, 167, 142, 143⟩
def ck260 := ckp1 rc260
def rc261 : GridRectangle := ⟨177, 180, 124, 125⟩
def ck261 := ckp1 rc261
def rc262 : GridRectangle := ⟨60, 61, 123, 125⟩
def ck262 := ckp1 rc262
def rc263 : GridRectangle := ⟨60, 61, 129, 131⟩
def ck263 := ckp1 rc263
def rc264 : GridRectangle := ⟨61, 62, 132, 134⟩
def ck264 := ckp1 rc264
def rc265 : GridRectangle := ⟨64, 65, 113, 115⟩
def ck265 := ckp1 rc265
def rc266 : GridRectangle := ⟨64, 65, 135, 137⟩
def ck266 := ckp1 rc266
def rc267 : GridRectangle := ⟨65, 66, 126, 128⟩
def ck267 := ckp1 rc267
def rc268 : GridRectangle := ⟨65, 66, 136, 138⟩
def ck268 := ckp1 rc268
def rc269 : GridRectangle := ⟨72, 73, 102, 104⟩
def ck269 := ckp1 rc269
def rc270 : GridRectangle := ⟨74, 75, 140, 142⟩
def ck270 := ckp1 rc270
def rc271 : GridRectangle := ⟨75, 76, 99, 101⟩
def ck271 := ckp1 rc271
def rc272 : GridRectangle := ⟨77, 78, 140, 142⟩
def ck272 := ckp1 rc272
def rc273 : GridRectangle := ⟨78, 79, 96, 98⟩
def ck273 := ckp1 rc273
def rc274 : GridRectangle := ⟨78, 79, 141, 143⟩
def ck274 := ckp1 rc274
def rc275 : GridRectangle := ⟨80, 81, 94, 96⟩
def ck275 := ckp1 rc275
def rc276 : GridRectangle := ⟨81, 82, 141, 143⟩
def ck276 := ckp1 rc276
def rc277 : GridRectangle := ⟨83, 84, 91, 93⟩
def ck277 := ckp1 rc277
def rc278 : GridRectangle := ⟨85, 86, 142, 144⟩
def ck278 := ckp1 rc278
def rc279 : GridRectangle := ⟨88, 89, 87, 89⟩
def ck279 := ckp1 rc279
def rc280 : GridRectangle := ⟨88, 89, 142, 144⟩
def ck280 := ckp1 rc280
def rc281 : GridRectangle := ⟨99, 100, 142, 144⟩
def ck281 := ckp1 rc281
def rc282 : GridRectangle := ⟨110, 111, 138, 140⟩
def ck282 := ckp1 rc282
def rc283 : GridRectangle := ⟨111, 112, 137, 139⟩
def ck283 := ckp1 rc283
def rc284 : GridRectangle := ⟨113, 114, 136, 138⟩
def ck284 := ckp1 rc284
def rc285 : GridRectangle := ⟨115, 116, 134, 136⟩
def ck285 := ckp1 rc285
def rc286 : GridRectangle := ⟨118, 119, 130, 132⟩
def ck286 := ckp1 rc286
def rc287 : GridRectangle := ⟨120, 121, 121, 123⟩
def ck287 := ckp1 rc287
def rc288 : GridRectangle := ⟨120, 121, 123, 125⟩
def ck288 := ckp1 rc288
def rc289 : GridRectangle := ⟨121, 122, 121, 123⟩
def ck289 := ckp1 rc289
set_option maxRecDepth 20000 in
section
set_option maxHeartbeats 4000000 in
section
def rectangleList : List GridRectangle :=
  [rc000, rc001, rc002, rc003, rc004, rc005, rc006, rc007, rc008, rc009, rc010, rc011, rc012, rc013, rc014, rc015, rc016, rc017, rc018, rc019, rc020, rc021, rc022, rc023, rc024, rc025, rc026, rc027, rc028, rc029, rc030, rc031, rc032, rc033, rc034, rc035, rc036, rc037, rc038, rc039, rc040, rc041, rc042, rc043, rc044, rc045, rc046, rc047, rc048, rc049, rc050, rc051, rc052, rc053, rc054, rc055, rc056, rc057, rc058, rc059, rc060, rc061, rc062, rc063, rc064, rc065, rc066, rc067, rc068, rc069, rc070, rc071, rc072, rc073, rc074, rc075, rc076, rc077, rc078, rc079, rc080, rc081, rc082, rc083, rc084, rc085, rc086, rc087, rc088, rc089, rc090, rc091, rc092, rc093, rc094, rc095, rc096, rc097, rc098, rc099, rc100, rc101, rc102, rc103, rc104, rc105, rc106, rc107, rc108, rc109, rc110, rc111, rc112, rc113, rc114, rc115, rc116, rc117, rc118, rc119, rc120, rc121, rc122, rc123, rc124, rc125, rc126, rc127, rc128, rc129, rc130, rc131, rc132, rc133, rc134, rc135, rc136, rc137, rc138, rc139, rc140, rc141, rc142, rc143, rc144, rc145, rc146, rc147, rc148, rc149, rc150, rc151, rc152, rc153, rc154, rc155, rc156, rc157, rc158, rc159, rc160, rc161, rc162, rc163, rc164, rc165, rc166, rc167, rc168, rc169, rc170, rc171, rc172, rc173, rc174, rc175, rc176, rc177, rc178, rc179, rc180, rc181, rc182, rc183, rc184, rc185, rc186, rc187, rc188, rc189, rc190, rc191, rc192, rc193, rc194, rc195, rc196, rc197, rc198, rc199, rc200, rc201, rc202, rc203, rc204, rc205, rc206, rc207, rc208, rc209, rc210, rc211, rc212, rc213, rc214, rc215, rc216, rc217, rc218, rc219, rc220, rc221, rc222, rc223, rc224, rc225, rc226, rc227, rc228, rc229, rc230, rc231, rc232, rc233, rc234, rc235, rc236, rc237, rc238, rc239, rc240, rc241, rc242, rc243, rc244, rc245, rc246, rc247, rc248, rc249, rc250, rc251, rc252, rc253, rc254, rc255, rc256, rc257, rc258, rc259, rc260, rc261, rc262, rc263, rc264, rc265, rc266, rc267, rc268, rc269, rc270, rc271, rc272, rc273, rc274, rc275, rc276, rc277, rc278, rc279, rc280, rc281, rc282, rc283, rc284, rc285, rc286, rc287, rc288, rc289]
def rectangles : Finset GridRectangle := rectangleList.toFinset
theorem list_valid : ∀ r ∈ rectangleList, r.valid := by decide +kernel
theorem list_separated : rectangleList.Pairwise GridRectangle.separated := by decide +kernel
theorem list_nodup : rectangleList.Nodup := by decide +kernel
theorem rectangles_valid : ∀ r ∈ rectangles, r.valid := rectangleList_valid rectangleList list_valid
theorem rectangles_separated : ∀ r ∈ rectangles, ∀ s ∈ rectangles, r ≠ s → r.separated s :=
  rectangleList_separated rectangleList list_separated
theorem list_checked : ∀ r ∈ rectangleList, quarticRectangleCheck TrigTable.entry input r = true := by
  unfold rectangleList
  exact List.forall_mem_cons.2 ⟨ck000.down, List.forall_mem_cons.2 ⟨ck001.down, List.forall_mem_cons.2 ⟨ck002.down, List.forall_mem_cons.2 ⟨ck003.down, List.forall_mem_cons.2 ⟨ck004.down, List.forall_mem_cons.2 ⟨ck005.down, List.forall_mem_cons.2 ⟨ck006.down, List.forall_mem_cons.2 ⟨ck007.down, List.forall_mem_cons.2 ⟨ck008.down, List.forall_mem_cons.2 ⟨ck009.down, List.forall_mem_cons.2 ⟨ck010.down, List.forall_mem_cons.2 ⟨ck011.down, List.forall_mem_cons.2 ⟨ck012.down, List.forall_mem_cons.2 ⟨ck013.down, List.forall_mem_cons.2 ⟨ck014.down, List.forall_mem_cons.2 ⟨ck015.down, List.forall_mem_cons.2 ⟨ck016.down, List.forall_mem_cons.2 ⟨ck017.down, List.forall_mem_cons.2 ⟨ck018.down, List.forall_mem_cons.2 ⟨ck019.down, List.forall_mem_cons.2 ⟨ck020.down, List.forall_mem_cons.2 ⟨ck021.down, List.forall_mem_cons.2 ⟨ck022.down, List.forall_mem_cons.2 ⟨ck023.down, List.forall_mem_cons.2 ⟨ck024.down, List.forall_mem_cons.2 ⟨ck025.down, List.forall_mem_cons.2 ⟨ck026.down, List.forall_mem_cons.2 ⟨ck027.down, List.forall_mem_cons.2 ⟨ck028.down, List.forall_mem_cons.2 ⟨ck029.down, List.forall_mem_cons.2 ⟨ck030.down, List.forall_mem_cons.2 ⟨ck031.down, List.forall_mem_cons.2 ⟨ck032.down, List.forall_mem_cons.2 ⟨ck033.down, List.forall_mem_cons.2 ⟨ck034.down, List.forall_mem_cons.2 ⟨ck035.down, List.forall_mem_cons.2 ⟨ck036.down, List.forall_mem_cons.2 ⟨ck037.down, List.forall_mem_cons.2 ⟨ck038.down, List.forall_mem_cons.2 ⟨ck039.down, List.forall_mem_cons.2 ⟨ck040.down, List.forall_mem_cons.2 ⟨ck041.down, List.forall_mem_cons.2 ⟨ck042.down, List.forall_mem_cons.2 ⟨ck043.down, List.forall_mem_cons.2 ⟨ck044.down, List.forall_mem_cons.2 ⟨ck045.down, List.forall_mem_cons.2 ⟨ck046.down, List.forall_mem_cons.2 ⟨ck047.down, List.forall_mem_cons.2 ⟨ck048.down, List.forall_mem_cons.2 ⟨ck049.down, List.forall_mem_cons.2 ⟨ck050.down, List.forall_mem_cons.2 ⟨ck051.down, List.forall_mem_cons.2 ⟨ck052.down, List.forall_mem_cons.2 ⟨ck053.down, List.forall_mem_cons.2 ⟨ck054.down, List.forall_mem_cons.2 ⟨ck055.down, List.forall_mem_cons.2 ⟨ck056.down, List.forall_mem_cons.2 ⟨ck057.down, List.forall_mem_cons.2 ⟨ck058.down, List.forall_mem_cons.2 ⟨ck059.down, List.forall_mem_cons.2 ⟨ck060.down, List.forall_mem_cons.2 ⟨ck061.down, List.forall_mem_cons.2 ⟨ck062.down, List.forall_mem_cons.2 ⟨ck063.down, List.forall_mem_cons.2 ⟨ck064.down, List.forall_mem_cons.2 ⟨ck065.down, List.forall_mem_cons.2 ⟨ck066.down, List.forall_mem_cons.2 ⟨ck067.down, List.forall_mem_cons.2 ⟨ck068.down, List.forall_mem_cons.2 ⟨ck069.down, List.forall_mem_cons.2 ⟨ck070.down, List.forall_mem_cons.2 ⟨ck071.down, List.forall_mem_cons.2 ⟨ck072.down, List.forall_mem_cons.2 ⟨ck073.down, List.forall_mem_cons.2 ⟨ck074.down, List.forall_mem_cons.2 ⟨ck075.down, List.forall_mem_cons.2 ⟨ck076.down, List.forall_mem_cons.2 ⟨ck077.down, List.forall_mem_cons.2 ⟨ck078.down, List.forall_mem_cons.2 ⟨ck079.down, List.forall_mem_cons.2 ⟨ck080.down, List.forall_mem_cons.2 ⟨ck081.down, List.forall_mem_cons.2 ⟨ck082.down, List.forall_mem_cons.2 ⟨ck083.down, List.forall_mem_cons.2 ⟨ck084.down, List.forall_mem_cons.2 ⟨ck085.down, List.forall_mem_cons.2 ⟨ck086.down, List.forall_mem_cons.2 ⟨ck087.down, List.forall_mem_cons.2 ⟨ck088.down, List.forall_mem_cons.2 ⟨ck089.down, List.forall_mem_cons.2 ⟨ck090.down, List.forall_mem_cons.2 ⟨ck091.down, List.forall_mem_cons.2 ⟨ck092.down, List.forall_mem_cons.2 ⟨ck093.down, List.forall_mem_cons.2 ⟨ck094.down, List.forall_mem_cons.2 ⟨ck095.down, List.forall_mem_cons.2 ⟨ck096.down, List.forall_mem_cons.2 ⟨ck097.down, List.forall_mem_cons.2 ⟨ck098.down, List.forall_mem_cons.2 ⟨ck099.down, List.forall_mem_cons.2 ⟨ck100.down, List.forall_mem_cons.2 ⟨ck101.down, List.forall_mem_cons.2 ⟨ck102.down, List.forall_mem_cons.2 ⟨ck103.down, List.forall_mem_cons.2 ⟨ck104.down, List.forall_mem_cons.2 ⟨ck105.down, List.forall_mem_cons.2 ⟨ck106.down, List.forall_mem_cons.2 ⟨ck107.down, List.forall_mem_cons.2 ⟨ck108.down, List.forall_mem_cons.2 ⟨ck109.down, List.forall_mem_cons.2 ⟨ck110.down, List.forall_mem_cons.2 ⟨ck111.down, List.forall_mem_cons.2 ⟨ck112.down, List.forall_mem_cons.2 ⟨ck113.down, List.forall_mem_cons.2 ⟨ck114.down, List.forall_mem_cons.2 ⟨ck115.down, List.forall_mem_cons.2 ⟨ck116.down, List.forall_mem_cons.2 ⟨ck117.down, List.forall_mem_cons.2 ⟨ck118.down, List.forall_mem_cons.2 ⟨ck119.down, List.forall_mem_cons.2 ⟨ck120.down, List.forall_mem_cons.2 ⟨ck121.down, List.forall_mem_cons.2 ⟨ck122.down, List.forall_mem_cons.2 ⟨ck123.down, List.forall_mem_cons.2 ⟨ck124.down, List.forall_mem_cons.2 ⟨ck125.down, List.forall_mem_cons.2 ⟨ck126.down, List.forall_mem_cons.2 ⟨ck127.down, List.forall_mem_cons.2 ⟨ck128.down, List.forall_mem_cons.2 ⟨ck129.down, List.forall_mem_cons.2 ⟨ck130.down, List.forall_mem_cons.2 ⟨ck131.down, List.forall_mem_cons.2 ⟨ck132.down, List.forall_mem_cons.2 ⟨ck133.down, List.forall_mem_cons.2 ⟨ck134.down, List.forall_mem_cons.2 ⟨ck135.down, List.forall_mem_cons.2 ⟨ck136.down, List.forall_mem_cons.2 ⟨ck137.down, List.forall_mem_cons.2 ⟨ck138.down, List.forall_mem_cons.2 ⟨ck139.down, List.forall_mem_cons.2 ⟨ck140.down, List.forall_mem_cons.2 ⟨ck141.down, List.forall_mem_cons.2 ⟨ck142.down, List.forall_mem_cons.2 ⟨ck143.down, List.forall_mem_cons.2 ⟨ck144.down, List.forall_mem_cons.2 ⟨ck145.down, List.forall_mem_cons.2 ⟨ck146.down, List.forall_mem_cons.2 ⟨ck147.down, List.forall_mem_cons.2 ⟨ck148.down, List.forall_mem_cons.2 ⟨ck149.down, List.forall_mem_cons.2 ⟨ck150.down, List.forall_mem_cons.2 ⟨ck151.down, List.forall_mem_cons.2 ⟨ck152.down, List.forall_mem_cons.2 ⟨ck153.down, List.forall_mem_cons.2 ⟨ck154.down, List.forall_mem_cons.2 ⟨ck155.down, List.forall_mem_cons.2 ⟨ck156.down, List.forall_mem_cons.2 ⟨ck157.down, List.forall_mem_cons.2 ⟨ck158.down, List.forall_mem_cons.2 ⟨ck159.down, List.forall_mem_cons.2 ⟨ck160.down, List.forall_mem_cons.2 ⟨ck161.down, List.forall_mem_cons.2 ⟨ck162.down, List.forall_mem_cons.2 ⟨ck163.down, List.forall_mem_cons.2 ⟨ck164.down, List.forall_mem_cons.2 ⟨ck165.down, List.forall_mem_cons.2 ⟨ck166.down, List.forall_mem_cons.2 ⟨ck167.down, List.forall_mem_cons.2 ⟨ck168.down, List.forall_mem_cons.2 ⟨ck169.down, List.forall_mem_cons.2 ⟨ck170.down, List.forall_mem_cons.2 ⟨ck171.down, List.forall_mem_cons.2 ⟨ck172.down, List.forall_mem_cons.2 ⟨ck173.down, List.forall_mem_cons.2 ⟨ck174.down, List.forall_mem_cons.2 ⟨ck175.down, List.forall_mem_cons.2 ⟨ck176.down, List.forall_mem_cons.2 ⟨ck177.down, List.forall_mem_cons.2 ⟨ck178.down, List.forall_mem_cons.2 ⟨ck179.down, List.forall_mem_cons.2 ⟨ck180.down, List.forall_mem_cons.2 ⟨ck181.down, List.forall_mem_cons.2 ⟨ck182.down, List.forall_mem_cons.2 ⟨ck183.down, List.forall_mem_cons.2 ⟨ck184.down, List.forall_mem_cons.2 ⟨ck185.down, List.forall_mem_cons.2 ⟨ck186.down, List.forall_mem_cons.2 ⟨ck187.down, List.forall_mem_cons.2 ⟨ck188.down, List.forall_mem_cons.2 ⟨ck189.down, List.forall_mem_cons.2 ⟨ck190.down, List.forall_mem_cons.2 ⟨ck191.down, List.forall_mem_cons.2 ⟨ck192.down, List.forall_mem_cons.2 ⟨ck193.down, List.forall_mem_cons.2 ⟨ck194.down, List.forall_mem_cons.2 ⟨ck195.down, List.forall_mem_cons.2 ⟨ck196.down, List.forall_mem_cons.2 ⟨ck197.down, List.forall_mem_cons.2 ⟨ck198.down, List.forall_mem_cons.2 ⟨ck199.down, List.forall_mem_cons.2 ⟨ck200.down, List.forall_mem_cons.2 ⟨ck201.down, List.forall_mem_cons.2 ⟨ck202.down, List.forall_mem_cons.2 ⟨ck203.down, List.forall_mem_cons.2 ⟨ck204.down, List.forall_mem_cons.2 ⟨ck205.down, List.forall_mem_cons.2 ⟨ck206.down, List.forall_mem_cons.2 ⟨ck207.down, List.forall_mem_cons.2 ⟨ck208.down, List.forall_mem_cons.2 ⟨ck209.down, List.forall_mem_cons.2 ⟨ck210.down, List.forall_mem_cons.2 ⟨ck211.down, List.forall_mem_cons.2 ⟨ck212.down, List.forall_mem_cons.2 ⟨ck213.down, List.forall_mem_cons.2 ⟨ck214.down, List.forall_mem_cons.2 ⟨ck215.down, List.forall_mem_cons.2 ⟨ck216.down, List.forall_mem_cons.2 ⟨ck217.down, List.forall_mem_cons.2 ⟨ck218.down, List.forall_mem_cons.2 ⟨ck219.down, List.forall_mem_cons.2 ⟨ck220.down, List.forall_mem_cons.2 ⟨ck221.down, List.forall_mem_cons.2 ⟨ck222.down, List.forall_mem_cons.2 ⟨ck223.down, List.forall_mem_cons.2 ⟨ck224.down, List.forall_mem_cons.2 ⟨ck225.down, List.forall_mem_cons.2 ⟨ck226.down, List.forall_mem_cons.2 ⟨ck227.down, List.forall_mem_cons.2 ⟨ck228.down, List.forall_mem_cons.2 ⟨ck229.down, List.forall_mem_cons.2 ⟨ck230.down, List.forall_mem_cons.2 ⟨ck231.down, List.forall_mem_cons.2 ⟨ck232.down, List.forall_mem_cons.2 ⟨ck233.down, List.forall_mem_cons.2 ⟨ck234.down, List.forall_mem_cons.2 ⟨ck235.down, List.forall_mem_cons.2 ⟨ck236.down, List.forall_mem_cons.2 ⟨ck237.down, List.forall_mem_cons.2 ⟨ck238.down, List.forall_mem_cons.2 ⟨ck239.down, List.forall_mem_cons.2 ⟨ck240.down, List.forall_mem_cons.2 ⟨ck241.down, List.forall_mem_cons.2 ⟨ck242.down, List.forall_mem_cons.2 ⟨ck243.down, List.forall_mem_cons.2 ⟨ck244.down, List.forall_mem_cons.2 ⟨ck245.down, List.forall_mem_cons.2 ⟨ck246.down, List.forall_mem_cons.2 ⟨ck247.down, List.forall_mem_cons.2 ⟨ck248.down, List.forall_mem_cons.2 ⟨ck249.down, List.forall_mem_cons.2 ⟨ck250.down, List.forall_mem_cons.2 ⟨ck251.down, List.forall_mem_cons.2 ⟨ck252.down, List.forall_mem_cons.2 ⟨ck253.down, List.forall_mem_cons.2 ⟨ck254.down, List.forall_mem_cons.2 ⟨ck255.down, List.forall_mem_cons.2 ⟨ck256.down, List.forall_mem_cons.2 ⟨ck257.down, List.forall_mem_cons.2 ⟨ck258.down, List.forall_mem_cons.2 ⟨ck259.down, List.forall_mem_cons.2 ⟨ck260.down, List.forall_mem_cons.2 ⟨ck261.down, List.forall_mem_cons.2 ⟨ck262.down, List.forall_mem_cons.2 ⟨ck263.down, List.forall_mem_cons.2 ⟨ck264.down, List.forall_mem_cons.2 ⟨ck265.down, List.forall_mem_cons.2 ⟨ck266.down, List.forall_mem_cons.2 ⟨ck267.down, List.forall_mem_cons.2 ⟨ck268.down, List.forall_mem_cons.2 ⟨ck269.down, List.forall_mem_cons.2 ⟨ck270.down, List.forall_mem_cons.2 ⟨ck271.down, List.forall_mem_cons.2 ⟨ck272.down, List.forall_mem_cons.2 ⟨ck273.down, List.forall_mem_cons.2 ⟨ck274.down, List.forall_mem_cons.2 ⟨ck275.down, List.forall_mem_cons.2 ⟨ck276.down, List.forall_mem_cons.2 ⟨ck277.down, List.forall_mem_cons.2 ⟨ck278.down, List.forall_mem_cons.2 ⟨ck279.down, List.forall_mem_cons.2 ⟨ck280.down, List.forall_mem_cons.2 ⟨ck281.down, List.forall_mem_cons.2 ⟨ck282.down, List.forall_mem_cons.2 ⟨ck283.down, List.forall_mem_cons.2 ⟨ck284.down, List.forall_mem_cons.2 ⟨ck285.down, List.forall_mem_cons.2 ⟨ck286.down, List.forall_mem_cons.2 ⟨ck287.down, List.forall_mem_cons.2 ⟨ck288.down, List.forall_mem_cons.2 ⟨ck289.down, (by simp)⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
theorem rectangles_checked : ∀ r ∈ rectangles, quarticRectangleCheck TrigTable.entry input r = true :=
  rectangleList_checked TrigTable.entry input rectangleList list_checked
theorem total_area : (29 / 20 : ℚ) < input.gamma * (3 * (333 / 106) / 32768) *
    ∑ r ∈ rectangles, r.areaUnits := by
  rw [rectangles, rectangleList_sum rectangleList list_nodup]
  decide +kernel
theorem deficit_bound (Δ : ℂ → ℂ → ℝ) (hA0 : HA Δ) (hB0 : HB Δ) (ζ w₀ : ℂ) (hζ : parameterBox.Contains ζ) (hζ0 : ζ ≠ 0) :
    (29 / 20 : ℝ) < Real.sqrt (Real.sqrt (3 / (8 * ‖ζ‖))) *
      Δ ζ w₀ :=
  quarticAdaptive_sound Δ hA0 hB0 TrigTable.entry TrigTable.valid parameterBox 60 input input_checked
    rectangles rectangles_valid rectangles_separated rectangles_checked total_area ζ w₀ hζ hζ0
theorem closed_parameter_bound (Δ : ℂ → ℂ → ℝ) (hA0 : HA Δ) (hB0 : HB Δ) (t : ℝ)
    (ht : t ∈ Set.Icc ((109 : ℝ) / 128) ((110 : ℝ) / 128)) (w₀ : ℂ)
    (hζ0 : quarticChartValue 2 t ≠ 0) :
    (29 / 20 : ℝ) < Real.sqrt (Real.sqrt (3 / (8 * ‖quarticChartValue 2 t‖))) *
      Δ (quarticChartValue 2 t) w₀ :=
  deficit_bound Δ hA0 hB0 _ w₀ (quarticChartBox_correct 2 (quarticParameterRange 109 110) 60 t
    (quarticParameterRange_correct 109 110 t (by norm_num at ht ⊢; exact ht))) hζ0
end
end
end EHP.QuarticCertificates.S2P109To110
end

section
open Inclusion
namespace EHP.QuarticCertificates.S2P110To111
set_option maxRecDepth 20000 in
section
set_option maxHeartbeats 4000000 in
section
def parameterBox : ComplexDyadicInterval := quarticChartBox 2 (quarticParameterRange 110 111) 60
def input : QuarticInput where
  E := ⟨(.Icc (dP (-16484966) 24) (dP (-16147751) 24)), (.Icc (dP (-4042017) 24) (dP (-3776251) 24))⟩
  J := ⟨(.Icc (dP (20314367) 24) (dP (20892208) 24)), (.Icc (dP (2622524) 24) (dP (3141579) 24))⟩
  C := ⟨(.Icc (dP (8970364) 24) (dP (9340937) 24)), (.Icc (dP (206105) 24) (dP (581911) 24))⟩
  Z := ⟨(.Icc (dP (-20756913) 24) (dP (-20654509) 24)), (.Icc (dP (-2062362) 24) (dP (-1931714) 24))⟩
  F := (20859117 / 16777216)
  G := (9240586 / 16777216)
  gamma := (13506103 / 16777216)
theorem input_checked : quarticInputCheck parameterBox 60 input = true := by decide +kernel
end
end
end EHP.QuarticCertificates.S2P110To111
end
section
open Inclusion
namespace EHP.QuarticCertificates.S2P110To111
def rc000 : GridRectangle := ⟨110, 122, 79, 95⟩
private def ckp2 (ν0 : _) (h : quarticRectangleCheck TrigTable.entry input ν0 = true := by decide +kernel) :
    PLift (quarticRectangleCheck TrigTable.entry input ν0 = true) := ⟨h⟩

def ck000 := ckp2 rc000
def rc001 : GridRectangle := ⟨122, 134, 79, 95⟩
def ck001 := ckp2 rc001
def rc002 : GridRectangle := ⟨134, 146, 84, 98⟩
def ck002 := ckp2 rc002
def rc003 : GridRectangle := ⟨95, 107, 87, 100⟩
def ck003 := ckp2 rc003
def rc004 : GridRectangle := ⟨82, 93, 110, 122⟩
def ck004 := ckp2 rc004
def rc005 : GridRectangle := ⟨146, 157, 92, 104⟩
def ck005 := ckp2 rc005
def rc006 : GridRectangle := ⟨151, 162, 113, 125⟩
def ck006 := ckp2 rc006
def rc007 : GridRectangle := ⟨84, 95, 97, 108⟩
def ck007 := ckp2 rc007
def rc008 : GridRectangle := ⟨80, 90, 122, 133⟩
def ck008 := ckp2 rc008
def rc009 : GridRectangle := ⟨107, 118, 95, 105⟩
def ck009 := ckp2 rc009
def rc010 : GridRectangle := ⟨118, 129, 95, 105⟩
def ck010 := ckp2 rc010
def rc011 : GridRectangle := ⟨162, 171, 112, 124⟩
def ck011 := ckp2 rc011
def rc012 : GridRectangle := ⟨95, 107, 100, 109⟩
def ck012 := ckp2 rc012
def rc013 : GridRectangle := ⟨145, 157, 104, 113⟩
def ck013 := ckp2 rc013
def rc014 : GridRectangle := ⟨90, 100, 122, 132⟩
def ck014 := ckp2 rc014
def rc015 : GridRectangle := ⟨157, 167, 102, 112⟩
def ck015 := ckp2 rc015
def rc016 : GridRectangle := ⟨132, 143, 98, 107⟩
def ck016 := ckp2 rc016
def rc017 : GridRectangle := ⟨151, 162, 125, 134⟩
def ck017 := ckp2 rc017
def rc018 : GridRectangle := ⟨93, 101, 110, 122⟩
def ck018 := ckp2 rc018
def rc019 : GridRectangle := ⟨72, 81, 112, 122⟩
def ck019 := ckp2 rc019
def rc020 : GridRectangle := ⟨142, 151, 115, 125⟩
def ck020 := ckp2 rc020
def rc021 : GridRectangle := ⟨162, 171, 124, 133⟩
def ck021 := ckp2 rc021
def rc022 : GridRectangle := ⟨72, 80, 122, 132⟩
def ck022 := ckp2 rc022
def rc023 : GridRectangle := ⟨142, 150, 125, 134⟩
def ck023 := ckp2 rc023
def rc024 : GridRectangle := ⟨171, 178, 116, 126⟩
def ck024 := ckp2 rc024
def rc025 : GridRectangle := ⟨100, 106, 122, 133⟩
def ck025 := ckp2 rc025
def rc026 : GridRectangle := ⟨101, 109, 109, 117⟩
def ck026 := ckp2 rc026
def rc027 : GridRectangle := ⟨102, 110, 79, 87⟩
def ck027 := ckp2 rc027
def rc028 : GridRectangle := ⟨136, 144, 107, 115⟩
def ck028 := ckp2 rc028
def rc029 : GridRectangle := ⟨77, 84, 101, 110⟩
def ck029 := ckp2 rc029
def rc030 : GridRectangle := ⟨87, 94, 89, 97⟩
def ck030 := ckp2 rc030
def rc031 : GridRectangle := ⟨146, 153, 84, 92⟩
def ck031 := ckp2 rc031
def rc032 : GridRectangle := ⟨157, 164, 94, 102⟩
def ck032 := ckp2 rc032
def rc033 : GridRectangle := ⟨109, 117, 105, 112⟩
def ck033 := ckp2 rc033
def rc034 : GridRectangle := ⟨117, 128, 105, 110⟩
def ck034 := ckp2 rc034
def rc035 : GridRectangle := ⟨136, 142, 121, 130⟩
def ck035 := ckp2 rc035
def rc036 : GridRectangle := ⟨67, 72, 115, 125⟩
def ck036 := ckp2 rc036
def rc037 : GridRectangle := ⟨171, 178, 126, 133⟩
def ck037 := ckp2 rc037
def rc038 : GridRectangle := ⟨134, 142, 78, 84⟩
def ck038 := ckp2 rc038
def rc039 : GridRectangle := ⟨106, 111, 117, 126⟩
def ck039 := ckp2 rc039
def rc040 : GridRectangle := ⟨117, 128, 75, 79⟩
def ck040 := ckp2 rc040
def rc041 : GridRectangle := ⟨66, 72, 125, 132⟩
def ck041 := ckp2 rc041
def rc042 : GridRectangle := ⟨129, 135, 107, 114⟩
def ck042 := ckp2 rc042
def rc043 : GridRectangle := ⟨167, 173, 104, 111⟩
def ck043 := ckp2 rc043
def rc044 : GridRectangle := ⟨90, 97, 132, 138⟩
def ck044 := ckp2 rc044
def rc045 : GridRectangle := ⟨135, 142, 115, 121⟩
def ck045 := ckp2 rc045
def rc046 : GridRectangle := ⟨129, 132, 95, 107⟩
def ck046 := ckp2 rc046
def rc047 : GridRectangle := ⟨178, 182, 119, 128⟩
def ck047 := ckp2 rc047
def rc048 : GridRectangle := ⟨83, 89, 133, 139⟩
def ck048 := ckp2 rc048
def rc049 : GridRectangle := ⟨152, 158, 134, 140⟩
def ck049 := ckp2 rc049
def rc050 : GridRectangle := ⟨72, 77, 105, 112⟩
def ck050 := ckp2 rc050
def rc051 : GridRectangle := ⟨106, 111, 126, 133⟩
def ck051 := ckp2 rc051
def rc052 : GridRectangle := ⟨171, 178, 111, 116⟩
def ck052 := ckp2 rc052
def rc053 : GridRectangle := ⟨75, 80, 132, 138⟩
def ck053 := ckp2 rc053
def rc054 : GridRectangle := ⟨97, 102, 81, 87⟩
def ck054 := ckp2 rc054
def rc055 : GridRectangle := ⟨111, 116, 112, 118⟩
def ck055 := ckp2 rc055
def rc056 : GridRectangle := ⟨137, 142, 130, 136⟩
def ck056 := ckp2 rc056
def rc057 : GridRectangle := ⟨147, 152, 134, 140⟩
def ck057 := ckp2 rc057
def rc058 : GridRectangle := ⟨158, 163, 134, 140⟩
def ck058 := ckp2 rc058
def rc059 : GridRectangle := ⟨163, 168, 133, 139⟩
def ck059 := ckp2 rc059
def rc060 : GridRectangle := ⟨117, 123, 110, 115⟩
def ck060 := ckp2 rc060
def rc061 : GridRectangle := ⟨123, 129, 110, 115⟩
def ck061 := ckp2 rc061
def rc062 : GridRectangle := ⟨132, 136, 121, 128⟩
def ck062 := ckp2 rc062
def rc063 : GridRectangle := ⟨79, 84, 96, 101⟩
def ck063 := ckp2 rc063
def rc064 : GridRectangle := ⟨97, 102, 133, 138⟩
def ck064 := ckp2 rc064
def rc065 : GridRectangle := ⟨101, 106, 117, 122⟩
def ck065 := ckp2 rc065
def rc066 : GridRectangle := ⟨130, 135, 114, 119⟩
def ck066 := ckp2 rc066
def rc067 : GridRectangle := ⟨142, 147, 134, 139⟩
def ck067 := ckp2 rc067
def rc068 : GridRectangle := ⟨153, 158, 87, 92⟩
def ck068 := ckp2 rc068
def rc069 : GridRectangle := ⟨168, 173, 133, 138⟩
def ck069 := ckp2 rc069
def rc070 : GridRectangle := ⟨63, 66, 120, 128⟩
def ck070 := ckp2 rc070
def rc071 : GridRectangle := ⟨107, 110, 87, 95⟩
def ck071 := ckp2 rc071
def rc072 : GridRectangle := ⟨111, 114, 118, 126⟩
def ck072 := ckp2 rc072
def rc073 : GridRectangle := ⟨128, 134, 75, 79⟩
def ck073 := ckp2 rc073
def rc074 : GridRectangle := ⟨84, 95, 108, 110⟩
def ck074 := ckp2 rc074
def rc075 : GridRectangle := ⟨80, 83, 133, 140⟩
def ck075 := ckp2 rc075
def rc076 : GridRectangle := ⟨111, 114, 126, 133⟩
def ck076 := ckp2 rc076
def rc077 : GridRectangle := ⟨109, 116, 76, 79⟩
def ck077 := ckp2 rc077
def rc078 : GridRectangle := ⟨68, 72, 109, 114⟩
def ck078 := ckp2 rc078
def rc079 : GridRectangle := ⟨69, 73, 132, 137⟩
def ck079 := ckp2 rc079
def rc080 : GridRectangle := ⟨102, 106, 133, 138⟩
def ck080 := ckp2 rc080
def rc081 : GridRectangle := ⟨132, 136, 128, 133⟩
def ck081 := ckp2 rc081
def rc082 : GridRectangle := ⟨164, 168, 96, 101⟩
def ck082 := ckp2 rc082
def rc083 : GridRectangle := ⟨178, 182, 128, 133⟩
def ck083 := ckp2 rc083
def rc084 : GridRectangle := ⟨142, 147, 80, 84⟩
def ck084 := ckp2 rc084
def rc085 : GridRectangle := ⟨143, 145, 98, 107⟩
def ck085 := ckp2 rc085
def rc086 : GridRectangle := ⟨84, 87, 91, 97⟩
def ck086 := ckp2 rc086
def rc087 : GridRectangle := ⟨182, 185, 123, 129⟩
def ck087 := ckp2 rc087
def rc088 : GridRectangle := ⟨89, 93, 138, 142⟩
def ck088 := ckp2 rc088
def rc089 : GridRectangle := ⟨91, 95, 85, 89⟩
def ck089 := ckp2 rc089
def rc090 : GridRectangle := ⟨106, 110, 133, 137⟩
def ck090 := ckp2 rc090
def rc091 : GridRectangle := ⟨158, 162, 90, 94⟩
def ck091 := ckp2 rc091
def rc092 : GridRectangle := ⟨173, 177, 107, 111⟩
def ck092 := ckp2 rc092
def rc093 : GridRectangle := ⟨173, 177, 133, 137⟩
def ck093 := ckp2 rc093
def rc094 : GridRectangle := ⟨178, 182, 115, 119⟩
def ck094 := ckp2 rc094
def rc095 : GridRectangle := ⟨63, 66, 128, 133⟩
def ck095 := ckp2 rc095
def rc096 : GridRectangle := ⟨114, 117, 118, 123⟩
def ck096 := ckp2 rc096
def rc097 : GridRectangle := ⟨114, 117, 123, 128⟩
def ck097 := ckp2 rc097
def rc098 : GridRectangle := ⟨129, 132, 122, 127⟩
def ck098 := ckp2 rc098
def rc099 : GridRectangle := ⟨93, 98, 138, 141⟩
def ck099 := ckp2 rc099
def rc100 : GridRectangle := ⟨167, 172, 101, 104⟩
def ck100 := ckp2 rc100
def rc101 : GridRectangle := ⟨144, 151, 113, 115⟩
def ck101 := ckp2 rc101
def rc102 : GridRectangle := ⟨81, 82, 110, 122⟩
def ck102 := ckp2 rc102
def rc103 : GridRectangle := ⟨61, 63, 123, 129⟩
def ck103 := ckp2 rc103
def rc104 : GridRectangle := ⟨65, 67, 114, 120⟩
def ck104 := ckp2 rc104
def rc105 : GridRectangle := ⟨73, 75, 132, 138⟩
def ck105 := ckp2 rc105
def rc106 : GridRectangle := ⟨130, 132, 127, 133⟩
def ck106 := ckp2 rc106
def rc107 : GridRectangle := ⟨66, 69, 132, 136⟩
def ck107 := ckp2 rc107
def rc108 : GridRectangle := ⟨74, 77, 101, 105⟩
def ck108 := ckp2 rc108
def rc109 : GridRectangle := ⟨117, 120, 115, 119⟩
def ck109 := ckp2 rc109
def rc110 : GridRectangle := ⟨120, 123, 115, 119⟩
def ck110 := ckp2 rc110
def rc111 : GridRectangle := ⟨123, 126, 115, 119⟩
def ck111 := ckp2 rc111
def rc112 : GridRectangle := ⟨126, 129, 115, 119⟩
def ck112 := ckp2 rc112
def rc113 : GridRectangle := ⟨134, 137, 133, 137⟩
def ck113 := ckp2 rc113
def rc114 : GridRectangle := ⟨139, 142, 136, 140⟩
def ck114 := ckp2 rc114
def rc115 : GridRectangle := ⟨84, 88, 139, 142⟩
def ck115 := ckp2 rc115
def rc116 : GridRectangle := ⟨98, 102, 138, 141⟩
def ck116 := ckp2 rc116
def rc117 : GridRectangle := ⟨152, 156, 140, 143⟩
def ck117 := ckp2 rc117
def rc118 : GridRectangle := ⟨95, 97, 82, 87⟩
def ck118 := ckp2 rc118
def rc119 : GridRectangle := ⟨109, 111, 112, 117⟩
def ck119 := ckp2 rc119
def rc120 : GridRectangle := ⟨114, 116, 128, 133⟩
def ck120 := ckp2 rc120
def rc121 : GridRectangle := ⟨129, 134, 119, 121⟩
def ck121 := ckp2 rc121
def rc122 : GridRectangle := ⟨156, 161, 140, 142⟩
def ck122 := ckp2 rc122
def rc123 : GridRectangle := ⟨150, 151, 125, 134⟩
def ck123 := ckp2 rc123
def rc124 : GridRectangle := ⟨75, 78, 138, 141⟩
def ck124 := ckp2 rc124
def rc125 : GridRectangle := ⟨76, 79, 98, 101⟩
def ck125 := ckp2 rc125
def rc126 : GridRectangle := ⟨81, 84, 93, 96⟩
def ck126 := ckp2 rc126
def rc127 : GridRectangle := ⟨102, 105, 138, 141⟩
def ck127 := ckp2 rc127
def rc128 : GridRectangle := ⟨110, 113, 133, 136⟩
def ck128 := ckp2 rc128
def rc129 : GridRectangle := ⟨143, 146, 139, 142⟩
def ck129 := ckp2 rc129
def rc130 : GridRectangle := ⟨146, 149, 140, 143⟩
def ck130 := ckp2 rc130
def rc131 : GridRectangle := ⟨149, 152, 140, 143⟩
def ck131 := ckp2 rc131
def rc132 : GridRectangle := ⟨161, 164, 140, 143⟩
def ck132 := ckp2 rc132
def rc133 : GridRectangle := ⟨164, 167, 139, 142⟩
def ck133 := ckp2 rc133
def rc134 : GridRectangle := ⟨168, 171, 138, 141⟩
def ck134 := ckp2 rc134
def rc135 : GridRectangle := ⟨177, 180, 133, 136⟩
def ck135 := ckp2 rc135
def rc136 : GridRectangle := ⟨178, 181, 112, 115⟩
def ck136 := ckp2 rc136
def rc137 : GridRectangle := ⟨94, 95, 89, 97⟩
def ck137 := ckp2 rc137
def rc138 : GridRectangle := ⟨135, 136, 107, 115⟩
def ck138 := ckp2 rc138
def rc139 : GridRectangle := ⟨78, 80, 138, 142⟩
def ck139 := ckp2 rc139
def rc140 : GridRectangle := ⟨107, 109, 105, 109⟩
def ck140 := ckp2 rc140
def rc141 : GridRectangle := ⟨116, 118, 128, 132⟩
def ck141 := ckp2 rc141
def rc142 : GridRectangle := ⟨117, 119, 119, 123⟩
def ck142 := ckp2 rc142
def rc143 : GridRectangle := ⟨117, 119, 123, 127⟩
def ck143 := ckp2 rc143
def rc144 : GridRectangle := ⟨128, 130, 127, 131⟩
def ck144 := ckp2 rc144
def rc145 : GridRectangle := ⟨137, 139, 136, 140⟩
def ck145 := ckp2 rc145
def rc146 : GridRectangle := ⟨182, 184, 118, 122⟩
def ck146 := ckp2 rc146
def rc147 : GridRectangle := ⟨182, 184, 129, 133⟩
def ck147 := ckp2 rc147
def rc148 : GridRectangle := ⟨77, 81, 110, 112⟩
def ck148 := ckp2 rc148
def rc149 : GridRectangle := ⟨134, 138, 76, 78⟩
def ck149 := ckp2 rc149
def rc150 : GridRectangle := ⟨147, 151, 82, 84⟩
def ck150 := ckp2 rc150
def rc151 : GridRectangle := ⟨119, 126, 74, 75⟩
def ck151 := ckp2 rc151
def rc152 : GridRectangle := ⟨116, 117, 112, 118⟩
def ck152 := ckp2 rc152
def rc153 : GridRectangle := ⟨144, 145, 107, 113⟩
def ck153 := ckp2 rc153
def rc154 : GridRectangle := ⟨145, 146, 98, 104⟩
def ck154 := ckp2 rc154
def rc155 : GridRectangle := ⟨61, 63, 129, 132⟩
def ck155 := ckp2 rc155
def rc156 : GridRectangle := ⟨63, 65, 116, 119⟩
def ck156 := ckp2 rc156
def rc157 : GridRectangle := ⟨64, 66, 133, 136⟩
def ck157 := ckp2 rc157
def rc158 : GridRectangle := ⟨66, 68, 111, 114⟩
def ck158 := ckp2 rc158
def rc159 : GridRectangle := ⟨70, 72, 105, 108⟩
def ck159 := ckp2 rc159
def rc160 : GridRectangle := ⟨71, 73, 137, 140⟩
def ck160 := ckp2 rc160
def rc161 : GridRectangle := ⟨81, 83, 140, 143⟩
def ck161 := ckp2 rc161
def rc162 : GridRectangle := ⟨89, 91, 86, 89⟩
def ck162 := ckp2 rc162
def rc163 : GridRectangle := ⟨105, 107, 138, 141⟩
def ck163 := ckp2 rc163
def rc164 : GridRectangle := ⟨107, 109, 137, 140⟩
def ck164 := ckp2 rc164
def rc165 : GridRectangle := ⟨113, 115, 133, 136⟩
def ck165 := ckp2 rc165
def rc166 : GridRectangle := ⟨119, 121, 119, 122⟩
def ck166 := ckp2 rc166
def rc167 : GridRectangle := ⟨126, 128, 119, 122⟩
def ck167 := ckp2 rc167
def rc168 : GridRectangle := ⟨127, 129, 122, 125⟩
def ck168 := ckp2 rc168
def rc169 : GridRectangle := ⟨131, 133, 133, 136⟩
def ck169 := ckp2 rc169
def rc170 : GridRectangle := ⟨132, 134, 95, 98⟩
def ck170 := ckp2 rc170
def rc171 : GridRectangle := ⟨168, 170, 98, 101⟩
def ck171 := ckp2 rc171
def rc172 : GridRectangle := ⟨171, 173, 138, 141⟩
def ck172 := ckp2 rc172
def rc173 : GridRectangle := ⟨173, 175, 104, 107⟩
def ck173 := ckp2 rc173
def rc174 : GridRectangle := ⟨173, 175, 137, 140⟩
def ck174 := ckp2 rc174
def rc175 : GridRectangle := ⟨180, 182, 133, 136⟩
def ck175 := ckp2 rc175
def rc176 : GridRectangle := ⟨93, 96, 141, 143⟩
def ck176 := ckp2 rc176
def rc177 : GridRectangle := ⟨96, 99, 141, 143⟩
def ck177 := ckp2 rc177
def rc178 : GridRectangle := ⟨105, 108, 77, 79⟩
def ck178 := ckp2 rc178
def rc179 : GridRectangle := ⟨153, 156, 85, 87⟩
def ck179 := ckp2 rc179
def rc180 : GridRectangle := ⟨156, 159, 142, 144⟩
def ck180 := ckp2 rc180
def rc181 : GridRectangle := ⟨95, 101, 109, 110⟩
def ck181 := ckp2 rc181
def rc182 : GridRectangle := ⟨66, 67, 120, 125⟩
def ck182 := ckp2 rc182
def rc183 : GridRectangle := ⟨89, 90, 133, 138⟩
def ck183 := ckp2 rc183
def rc184 : GridRectangle := ⟨116, 117, 74, 79⟩
def ck184 := ckp2 rc184
def rc185 : GridRectangle := ⟨128, 129, 105, 110⟩
def ck185 := ckp2 rc185
def rc186 : GridRectangle := ⟨129, 130, 114, 119⟩
def ck186 := ckp2 rc186
def rc187 : GridRectangle := ⟨185, 186, 124, 129⟩
def ck187 := ckp2 rc187
def rc188 : GridRectangle := ⟨67, 72, 114, 115⟩
def ck188 := ckp2 rc188
def rc189 : GridRectangle := ⟨157, 162, 112, 113⟩
def ck189 := ckp2 rc189
def rc190 : GridRectangle := ⟨60, 61, 125, 129⟩
def ck190 := ckp2 rc190
def rc191 : GridRectangle := ⟨62, 63, 118, 122⟩
def ck191 := ckp2 rc191
def rc192 : GridRectangle := ⟨83, 84, 139, 143⟩
def ck192 := ckp2 rc192
def rc193 : GridRectangle := ⟨88, 89, 139, 143⟩
def ck193 := ckp2 rc193
def rc194 : GridRectangle := ⟨118, 119, 127, 131⟩
def ck194 := ckp2 rc194
def rc195 : GridRectangle := ⟨127, 128, 125, 129⟩
def ck195 := ckp2 rc195
def rc196 : GridRectangle := ⟨133, 134, 133, 137⟩
def ck196 := ckp2 rc196
def rc197 : GridRectangle := ⟨184, 185, 129, 133⟩
def ck197 := ckp2 rc197
def rc198 : GridRectangle := ⟨66, 68, 136, 138⟩
def ck198 := ckp2 rc198
def rc199 : GridRectangle := ⟨68, 70, 137, 139⟩
def ck199 := ckp2 rc199
def rc200 : GridRectangle := ⟨72, 74, 103, 105⟩
def ck200 := ckp2 rc200
def rc201 : GridRectangle := ⟨73, 75, 138, 140⟩
def ck201 := ckp2 rc201
def rc202 : GridRectangle := ⟨85, 87, 89, 91⟩
def ck202 := ckp2 rc202
def rc203 : GridRectangle := ⟨86, 88, 142, 144⟩
def ck203 := ckp2 rc203
def rc204 : GridRectangle := ⟨89, 91, 142, 144⟩
def ck204 := ckp2 rc204
def rc205 : GridRectangle := ⟨91, 93, 142, 144⟩
def ck205 := ckp2 rc205
def rc206 : GridRectangle := ⟨93, 95, 83, 85⟩
def ck206 := ckp2 rc206
def rc207 : GridRectangle := ⟨99, 101, 141, 143⟩
def ck207 := ckp2 rc207
def rc208 : GridRectangle := ⟨109, 111, 137, 139⟩
def ck208 := ckp2 rc208
def rc209 : GridRectangle := ⟨111, 113, 136, 138⟩
def ck209 := ckp2 rc209
def rc210 : GridRectangle := ⟨121, 123, 119, 121⟩
def ck210 := ckp2 rc210
def rc211 : GridRectangle := ⟨123, 125, 119, 121⟩
def ck211 := ckp2 rc211
def rc212 : GridRectangle := ⟨128, 130, 131, 133⟩
def ck212 := ckp2 rc212
def rc213 : GridRectangle := ⟨134, 136, 137, 139⟩
def ck213 := ckp2 rc213
def rc214 : GridRectangle := ⟨139, 141, 140, 142⟩
def ck214 := ckp2 rc214
def rc215 : GridRectangle := ⟨141, 143, 140, 142⟩
def ck215 := ckp2 rc215
def rc216 : GridRectangle := ⟨142, 144, 78, 80⟩
def ck216 := ckp2 rc216
def rc217 : GridRectangle := ⟨154, 156, 143, 145⟩
def ck217 := ckp2 rc217
def rc218 : GridRectangle := ⟨158, 160, 88, 90⟩
def ck218 := ckp2 rc218
def rc219 : GridRectangle := ⟨159, 161, 142, 144⟩
def ck219 := ckp2 rc219
def rc220 : GridRectangle := ⟨162, 164, 92, 94⟩
def ck220 := ckp2 rc220
def rc221 : GridRectangle := ⟨164, 166, 94, 96⟩
def ck221 := ckp2 rc221
def rc222 : GridRectangle := ⟨172, 174, 102, 104⟩
def ck222 := ckp2 rc222
def rc223 : GridRectangle := ⟨175, 177, 137, 139⟩
def ck223 := ckp2 rc223
def rc224 : GridRectangle := ⟨177, 179, 109, 111⟩
def ck224 := ckp2 rc224
def rc225 : GridRectangle := ⟨177, 179, 136, 138⟩
def ck225 := ckp2 rc225
def rc226 : GridRectangle := ⟨68, 72, 108, 109⟩
def ck226 := ckp2 rc226
def rc227 : GridRectangle := ⟨112, 116, 75, 76⟩
def ck227 := ckp2 rc227
def rc228 : GridRectangle := ⟨126, 130, 74, 75⟩
def ck228 := ckp2 rc228
def rc229 : GridRectangle := ⟨128, 132, 121, 122⟩
def ck229 := ckp2 rc229
def rc230 : GridRectangle := ⟨167, 171, 111, 112⟩
def ck230 := ckp2 rc230
def rc231 : GridRectangle := ⟨63, 64, 133, 136⟩
def ck231 := ckp2 rc231
def rc232 : GridRectangle := ⟨70, 71, 137, 140⟩
def ck232 := ckp2 rc232
def rc233 : GridRectangle := ⟨80, 81, 140, 143⟩
def ck233 := ckp2 rc233
def rc234 : GridRectangle := ⟨108, 109, 76, 79⟩
def ck234 := ckp2 rc234
def rc235 : GridRectangle := ⟨115, 116, 133, 136⟩
def ck235 := ckp2 rc235
def rc236 : GridRectangle := ⟨116, 117, 132, 135⟩
def ck236 := ckp2 rc236
def rc237 : GridRectangle := ⟨119, 120, 122, 125⟩
def ck237 := ckp2 rc237
def rc238 : GridRectangle := ⟨119, 120, 125, 128⟩
def ck238 := ckp2 rc238
def rc239 : GridRectangle := ⟨119, 120, 128, 131⟩
def ck239 := ckp2 rc239
def rc240 : GridRectangle := ⟨125, 126, 119, 122⟩
def ck240 := ckp2 rc240
def rc241 : GridRectangle := ⟨126, 127, 122, 125⟩
def ck241 := ckp2 rc241
def rc242 : GridRectangle := ⟨126, 127, 125, 128⟩
def ck242 := ckp2 rc242
def rc243 : GridRectangle := ⟨127, 128, 129, 132⟩
def ck243 := ckp2 rc243
def rc244 : GridRectangle := ⟨130, 131, 133, 136⟩
def ck244 := ckp2 rc244
def rc245 : GridRectangle := ⟨136, 137, 130, 133⟩
def ck245 := ckp2 rc245
def rc246 : GridRectangle := ⟨136, 137, 137, 140⟩
def ck246 := ckp2 rc246
def rc247 : GridRectangle := ⟨167, 168, 139, 142⟩
def ck247 := ckp2 rc247
def rc248 : GridRectangle := ⟨182, 183, 115, 118⟩
def ck248 := ckp2 rc248
def rc249 : GridRectangle := ⟨182, 183, 133, 136⟩
def ck249 := ckp2 rc249
def rc250 : GridRectangle := ⟨184, 185, 120, 123⟩
def ck250 := ckp2 rc250
def rc251 : GridRectangle := ⟨97, 100, 132, 133⟩
def ck251 := ckp2 rc251
def rc252 : GridRectangle := ⟨99, 102, 80, 81⟩
def ck252 := ckp2 rc252
def rc253 : GridRectangle := ⟨101, 104, 141, 142⟩
def ck253 := ckp2 rc253
def rc254 : GridRectangle := ⟨138, 141, 77, 78⟩
def ck254 := ckp2 rc254
def rc255 : GridRectangle := ⟨148, 151, 143, 144⟩
def ck255 := ckp2 rc255
def rc256 : GridRectangle := ⟨151, 154, 143, 144⟩
def ck256 := ckp2 rc256
def rc257 : GridRectangle := ⟨164, 167, 101, 102⟩
def ck257 := ckp2 rc257
def rc258 : GridRectangle := ⟨164, 167, 142, 143⟩
def ck258 := ckp2 rc258
def rc259 : GridRectangle := ⟨60, 61, 129, 131⟩
def ck259 := ckp2 rc259
def rc260 : GridRectangle := ⟨61, 62, 120, 122⟩
def ck260 := ckp2 rc260
def rc261 : GridRectangle := ⟨62, 63, 132, 134⟩
def ck261 := ckp2 rc261
def rc262 : GridRectangle := ⟨64, 65, 114, 116⟩
def ck262 := ckp2 rc262
def rc263 : GridRectangle := ⟨65, 66, 112, 114⟩
def ck263 := ckp2 rc263
def rc264 : GridRectangle := ⟨65, 66, 136, 138⟩
def ck264 := ckp2 rc264
def rc265 : GridRectangle := ⟨67, 68, 109, 111⟩
def ck265 := ckp2 rc265
def rc266 : GridRectangle := ⟨69, 70, 106, 108⟩
def ck266 := ckp2 rc266
def rc267 : GridRectangle := ⟨73, 74, 101, 103⟩
def ck267 := ckp2 rc267
def rc268 : GridRectangle := ⟨74, 75, 140, 142⟩
def ck268 := ckp2 rc268
def rc269 : GridRectangle := ⟨75, 76, 99, 101⟩
def ck269 := ckp2 rc269
def rc270 : GridRectangle := ⟨78, 79, 96, 98⟩
def ck270 := ckp2 rc270
def rc271 : GridRectangle := ⟨80, 81, 94, 96⟩
def ck271 := ckp2 rc271
def rc272 : GridRectangle := ⟨83, 84, 91, 93⟩
def ck272 := ckp2 rc272
def rc273 : GridRectangle := ⟨84, 85, 142, 144⟩
def ck273 := ckp2 rc273
def rc274 : GridRectangle := ⟨85, 86, 142, 144⟩
def ck274 := ckp2 rc274
def rc275 : GridRectangle := ⟨88, 89, 87, 89⟩
def ck275 := ckp2 rc275
def rc276 : GridRectangle := ⟨113, 114, 136, 138⟩
def ck276 := ckp2 rc276
def rc277 : GridRectangle := ⟨117, 118, 132, 134⟩
def ck277 := ckp2 rc277
def rc278 : GridRectangle := ⟨118, 119, 131, 133⟩
def ck278 := ckp2 rc278
set_option maxRecDepth 20000 in
section
set_option maxHeartbeats 4000000 in
section
def rectangleList : List GridRectangle :=
  [rc000, rc001, rc002, rc003, rc004, rc005, rc006, rc007, rc008, rc009, rc010, rc011, rc012, rc013, rc014, rc015, rc016, rc017, rc018, rc019, rc020, rc021, rc022, rc023, rc024, rc025, rc026, rc027, rc028, rc029, rc030, rc031, rc032, rc033, rc034, rc035, rc036, rc037, rc038, rc039, rc040, rc041, rc042, rc043, rc044, rc045, rc046, rc047, rc048, rc049, rc050, rc051, rc052, rc053, rc054, rc055, rc056, rc057, rc058, rc059, rc060, rc061, rc062, rc063, rc064, rc065, rc066, rc067, rc068, rc069, rc070, rc071, rc072, rc073, rc074, rc075, rc076, rc077, rc078, rc079, rc080, rc081, rc082, rc083, rc084, rc085, rc086, rc087, rc088, rc089, rc090, rc091, rc092, rc093, rc094, rc095, rc096, rc097, rc098, rc099, rc100, rc101, rc102, rc103, rc104, rc105, rc106, rc107, rc108, rc109, rc110, rc111, rc112, rc113, rc114, rc115, rc116, rc117, rc118, rc119, rc120, rc121, rc122, rc123, rc124, rc125, rc126, rc127, rc128, rc129, rc130, rc131, rc132, rc133, rc134, rc135, rc136, rc137, rc138, rc139, rc140, rc141, rc142, rc143, rc144, rc145, rc146, rc147, rc148, rc149, rc150, rc151, rc152, rc153, rc154, rc155, rc156, rc157, rc158, rc159, rc160, rc161, rc162, rc163, rc164, rc165, rc166, rc167, rc168, rc169, rc170, rc171, rc172, rc173, rc174, rc175, rc176, rc177, rc178, rc179, rc180, rc181, rc182, rc183, rc184, rc185, rc186, rc187, rc188, rc189, rc190, rc191, rc192, rc193, rc194, rc195, rc196, rc197, rc198, rc199, rc200, rc201, rc202, rc203, rc204, rc205, rc206, rc207, rc208, rc209, rc210, rc211, rc212, rc213, rc214, rc215, rc216, rc217, rc218, rc219, rc220, rc221, rc222, rc223, rc224, rc225, rc226, rc227, rc228, rc229, rc230, rc231, rc232, rc233, rc234, rc235, rc236, rc237, rc238, rc239, rc240, rc241, rc242, rc243, rc244, rc245, rc246, rc247, rc248, rc249, rc250, rc251, rc252, rc253, rc254, rc255, rc256, rc257, rc258, rc259, rc260, rc261, rc262, rc263, rc264, rc265, rc266, rc267, rc268, rc269, rc270, rc271, rc272, rc273, rc274, rc275, rc276, rc277, rc278]
def rectangles : Finset GridRectangle := rectangleList.toFinset
theorem list_valid : ∀ r ∈ rectangleList, r.valid := by decide +kernel
theorem list_separated : rectangleList.Pairwise GridRectangle.separated := by decide +kernel
theorem list_nodup : rectangleList.Nodup := by decide +kernel
theorem rectangles_valid : ∀ r ∈ rectangles, r.valid := rectangleList_valid rectangleList list_valid
theorem rectangles_separated : ∀ r ∈ rectangles, ∀ s ∈ rectangles, r ≠ s → r.separated s :=
  rectangleList_separated rectangleList list_separated
theorem list_checked : ∀ r ∈ rectangleList, quarticRectangleCheck TrigTable.entry input r = true := by
  unfold rectangleList
  exact List.forall_mem_cons.2 ⟨ck000.down, List.forall_mem_cons.2 ⟨ck001.down, List.forall_mem_cons.2 ⟨ck002.down, List.forall_mem_cons.2 ⟨ck003.down, List.forall_mem_cons.2 ⟨ck004.down, List.forall_mem_cons.2 ⟨ck005.down, List.forall_mem_cons.2 ⟨ck006.down, List.forall_mem_cons.2 ⟨ck007.down, List.forall_mem_cons.2 ⟨ck008.down, List.forall_mem_cons.2 ⟨ck009.down, List.forall_mem_cons.2 ⟨ck010.down, List.forall_mem_cons.2 ⟨ck011.down, List.forall_mem_cons.2 ⟨ck012.down, List.forall_mem_cons.2 ⟨ck013.down, List.forall_mem_cons.2 ⟨ck014.down, List.forall_mem_cons.2 ⟨ck015.down, List.forall_mem_cons.2 ⟨ck016.down, List.forall_mem_cons.2 ⟨ck017.down, List.forall_mem_cons.2 ⟨ck018.down, List.forall_mem_cons.2 ⟨ck019.down, List.forall_mem_cons.2 ⟨ck020.down, List.forall_mem_cons.2 ⟨ck021.down, List.forall_mem_cons.2 ⟨ck022.down, List.forall_mem_cons.2 ⟨ck023.down, List.forall_mem_cons.2 ⟨ck024.down, List.forall_mem_cons.2 ⟨ck025.down, List.forall_mem_cons.2 ⟨ck026.down, List.forall_mem_cons.2 ⟨ck027.down, List.forall_mem_cons.2 ⟨ck028.down, List.forall_mem_cons.2 ⟨ck029.down, List.forall_mem_cons.2 ⟨ck030.down, List.forall_mem_cons.2 ⟨ck031.down, List.forall_mem_cons.2 ⟨ck032.down, List.forall_mem_cons.2 ⟨ck033.down, List.forall_mem_cons.2 ⟨ck034.down, List.forall_mem_cons.2 ⟨ck035.down, List.forall_mem_cons.2 ⟨ck036.down, List.forall_mem_cons.2 ⟨ck037.down, List.forall_mem_cons.2 ⟨ck038.down, List.forall_mem_cons.2 ⟨ck039.down, List.forall_mem_cons.2 ⟨ck040.down, List.forall_mem_cons.2 ⟨ck041.down, List.forall_mem_cons.2 ⟨ck042.down, List.forall_mem_cons.2 ⟨ck043.down, List.forall_mem_cons.2 ⟨ck044.down, List.forall_mem_cons.2 ⟨ck045.down, List.forall_mem_cons.2 ⟨ck046.down, List.forall_mem_cons.2 ⟨ck047.down, List.forall_mem_cons.2 ⟨ck048.down, List.forall_mem_cons.2 ⟨ck049.down, List.forall_mem_cons.2 ⟨ck050.down, List.forall_mem_cons.2 ⟨ck051.down, List.forall_mem_cons.2 ⟨ck052.down, List.forall_mem_cons.2 ⟨ck053.down, List.forall_mem_cons.2 ⟨ck054.down, List.forall_mem_cons.2 ⟨ck055.down, List.forall_mem_cons.2 ⟨ck056.down, List.forall_mem_cons.2 ⟨ck057.down, List.forall_mem_cons.2 ⟨ck058.down, List.forall_mem_cons.2 ⟨ck059.down, List.forall_mem_cons.2 ⟨ck060.down, List.forall_mem_cons.2 ⟨ck061.down, List.forall_mem_cons.2 ⟨ck062.down, List.forall_mem_cons.2 ⟨ck063.down, List.forall_mem_cons.2 ⟨ck064.down, List.forall_mem_cons.2 ⟨ck065.down, List.forall_mem_cons.2 ⟨ck066.down, List.forall_mem_cons.2 ⟨ck067.down, List.forall_mem_cons.2 ⟨ck068.down, List.forall_mem_cons.2 ⟨ck069.down, List.forall_mem_cons.2 ⟨ck070.down, List.forall_mem_cons.2 ⟨ck071.down, List.forall_mem_cons.2 ⟨ck072.down, List.forall_mem_cons.2 ⟨ck073.down, List.forall_mem_cons.2 ⟨ck074.down, List.forall_mem_cons.2 ⟨ck075.down, List.forall_mem_cons.2 ⟨ck076.down, List.forall_mem_cons.2 ⟨ck077.down, List.forall_mem_cons.2 ⟨ck078.down, List.forall_mem_cons.2 ⟨ck079.down, List.forall_mem_cons.2 ⟨ck080.down, List.forall_mem_cons.2 ⟨ck081.down, List.forall_mem_cons.2 ⟨ck082.down, List.forall_mem_cons.2 ⟨ck083.down, List.forall_mem_cons.2 ⟨ck084.down, List.forall_mem_cons.2 ⟨ck085.down, List.forall_mem_cons.2 ⟨ck086.down, List.forall_mem_cons.2 ⟨ck087.down, List.forall_mem_cons.2 ⟨ck088.down, List.forall_mem_cons.2 ⟨ck089.down, List.forall_mem_cons.2 ⟨ck090.down, List.forall_mem_cons.2 ⟨ck091.down, List.forall_mem_cons.2 ⟨ck092.down, List.forall_mem_cons.2 ⟨ck093.down, List.forall_mem_cons.2 ⟨ck094.down, List.forall_mem_cons.2 ⟨ck095.down, List.forall_mem_cons.2 ⟨ck096.down, List.forall_mem_cons.2 ⟨ck097.down, List.forall_mem_cons.2 ⟨ck098.down, List.forall_mem_cons.2 ⟨ck099.down, List.forall_mem_cons.2 ⟨ck100.down, List.forall_mem_cons.2 ⟨ck101.down, List.forall_mem_cons.2 ⟨ck102.down, List.forall_mem_cons.2 ⟨ck103.down, List.forall_mem_cons.2 ⟨ck104.down, List.forall_mem_cons.2 ⟨ck105.down, List.forall_mem_cons.2 ⟨ck106.down, List.forall_mem_cons.2 ⟨ck107.down, List.forall_mem_cons.2 ⟨ck108.down, List.forall_mem_cons.2 ⟨ck109.down, List.forall_mem_cons.2 ⟨ck110.down, List.forall_mem_cons.2 ⟨ck111.down, List.forall_mem_cons.2 ⟨ck112.down, List.forall_mem_cons.2 ⟨ck113.down, List.forall_mem_cons.2 ⟨ck114.down, List.forall_mem_cons.2 ⟨ck115.down, List.forall_mem_cons.2 ⟨ck116.down, List.forall_mem_cons.2 ⟨ck117.down, List.forall_mem_cons.2 ⟨ck118.down, List.forall_mem_cons.2 ⟨ck119.down, List.forall_mem_cons.2 ⟨ck120.down, List.forall_mem_cons.2 ⟨ck121.down, List.forall_mem_cons.2 ⟨ck122.down, List.forall_mem_cons.2 ⟨ck123.down, List.forall_mem_cons.2 ⟨ck124.down, List.forall_mem_cons.2 ⟨ck125.down, List.forall_mem_cons.2 ⟨ck126.down, List.forall_mem_cons.2 ⟨ck127.down, List.forall_mem_cons.2 ⟨ck128.down, List.forall_mem_cons.2 ⟨ck129.down, List.forall_mem_cons.2 ⟨ck130.down, List.forall_mem_cons.2 ⟨ck131.down, List.forall_mem_cons.2 ⟨ck132.down, List.forall_mem_cons.2 ⟨ck133.down, List.forall_mem_cons.2 ⟨ck134.down, List.forall_mem_cons.2 ⟨ck135.down, List.forall_mem_cons.2 ⟨ck136.down, List.forall_mem_cons.2 ⟨ck137.down, List.forall_mem_cons.2 ⟨ck138.down, List.forall_mem_cons.2 ⟨ck139.down, List.forall_mem_cons.2 ⟨ck140.down, List.forall_mem_cons.2 ⟨ck141.down, List.forall_mem_cons.2 ⟨ck142.down, List.forall_mem_cons.2 ⟨ck143.down, List.forall_mem_cons.2 ⟨ck144.down, List.forall_mem_cons.2 ⟨ck145.down, List.forall_mem_cons.2 ⟨ck146.down, List.forall_mem_cons.2 ⟨ck147.down, List.forall_mem_cons.2 ⟨ck148.down, List.forall_mem_cons.2 ⟨ck149.down, List.forall_mem_cons.2 ⟨ck150.down, List.forall_mem_cons.2 ⟨ck151.down, List.forall_mem_cons.2 ⟨ck152.down, List.forall_mem_cons.2 ⟨ck153.down, List.forall_mem_cons.2 ⟨ck154.down, List.forall_mem_cons.2 ⟨ck155.down, List.forall_mem_cons.2 ⟨ck156.down, List.forall_mem_cons.2 ⟨ck157.down, List.forall_mem_cons.2 ⟨ck158.down, List.forall_mem_cons.2 ⟨ck159.down, List.forall_mem_cons.2 ⟨ck160.down, List.forall_mem_cons.2 ⟨ck161.down, List.forall_mem_cons.2 ⟨ck162.down, List.forall_mem_cons.2 ⟨ck163.down, List.forall_mem_cons.2 ⟨ck164.down, List.forall_mem_cons.2 ⟨ck165.down, List.forall_mem_cons.2 ⟨ck166.down, List.forall_mem_cons.2 ⟨ck167.down, List.forall_mem_cons.2 ⟨ck168.down, List.forall_mem_cons.2 ⟨ck169.down, List.forall_mem_cons.2 ⟨ck170.down, List.forall_mem_cons.2 ⟨ck171.down, List.forall_mem_cons.2 ⟨ck172.down, List.forall_mem_cons.2 ⟨ck173.down, List.forall_mem_cons.2 ⟨ck174.down, List.forall_mem_cons.2 ⟨ck175.down, List.forall_mem_cons.2 ⟨ck176.down, List.forall_mem_cons.2 ⟨ck177.down, List.forall_mem_cons.2 ⟨ck178.down, List.forall_mem_cons.2 ⟨ck179.down, List.forall_mem_cons.2 ⟨ck180.down, List.forall_mem_cons.2 ⟨ck181.down, List.forall_mem_cons.2 ⟨ck182.down, List.forall_mem_cons.2 ⟨ck183.down, List.forall_mem_cons.2 ⟨ck184.down, List.forall_mem_cons.2 ⟨ck185.down, List.forall_mem_cons.2 ⟨ck186.down, List.forall_mem_cons.2 ⟨ck187.down, List.forall_mem_cons.2 ⟨ck188.down, List.forall_mem_cons.2 ⟨ck189.down, List.forall_mem_cons.2 ⟨ck190.down, List.forall_mem_cons.2 ⟨ck191.down, List.forall_mem_cons.2 ⟨ck192.down, List.forall_mem_cons.2 ⟨ck193.down, List.forall_mem_cons.2 ⟨ck194.down, List.forall_mem_cons.2 ⟨ck195.down, List.forall_mem_cons.2 ⟨ck196.down, List.forall_mem_cons.2 ⟨ck197.down, List.forall_mem_cons.2 ⟨ck198.down, List.forall_mem_cons.2 ⟨ck199.down, List.forall_mem_cons.2 ⟨ck200.down, List.forall_mem_cons.2 ⟨ck201.down, List.forall_mem_cons.2 ⟨ck202.down, List.forall_mem_cons.2 ⟨ck203.down, List.forall_mem_cons.2 ⟨ck204.down, List.forall_mem_cons.2 ⟨ck205.down, List.forall_mem_cons.2 ⟨ck206.down, List.forall_mem_cons.2 ⟨ck207.down, List.forall_mem_cons.2 ⟨ck208.down, List.forall_mem_cons.2 ⟨ck209.down, List.forall_mem_cons.2 ⟨ck210.down, List.forall_mem_cons.2 ⟨ck211.down, List.forall_mem_cons.2 ⟨ck212.down, List.forall_mem_cons.2 ⟨ck213.down, List.forall_mem_cons.2 ⟨ck214.down, List.forall_mem_cons.2 ⟨ck215.down, List.forall_mem_cons.2 ⟨ck216.down, List.forall_mem_cons.2 ⟨ck217.down, List.forall_mem_cons.2 ⟨ck218.down, List.forall_mem_cons.2 ⟨ck219.down, List.forall_mem_cons.2 ⟨ck220.down, List.forall_mem_cons.2 ⟨ck221.down, List.forall_mem_cons.2 ⟨ck222.down, List.forall_mem_cons.2 ⟨ck223.down, List.forall_mem_cons.2 ⟨ck224.down, List.forall_mem_cons.2 ⟨ck225.down, List.forall_mem_cons.2 ⟨ck226.down, List.forall_mem_cons.2 ⟨ck227.down, List.forall_mem_cons.2 ⟨ck228.down, List.forall_mem_cons.2 ⟨ck229.down, List.forall_mem_cons.2 ⟨ck230.down, List.forall_mem_cons.2 ⟨ck231.down, List.forall_mem_cons.2 ⟨ck232.down, List.forall_mem_cons.2 ⟨ck233.down, List.forall_mem_cons.2 ⟨ck234.down, List.forall_mem_cons.2 ⟨ck235.down, List.forall_mem_cons.2 ⟨ck236.down, List.forall_mem_cons.2 ⟨ck237.down, List.forall_mem_cons.2 ⟨ck238.down, List.forall_mem_cons.2 ⟨ck239.down, List.forall_mem_cons.2 ⟨ck240.down, List.forall_mem_cons.2 ⟨ck241.down, List.forall_mem_cons.2 ⟨ck242.down, List.forall_mem_cons.2 ⟨ck243.down, List.forall_mem_cons.2 ⟨ck244.down, List.forall_mem_cons.2 ⟨ck245.down, List.forall_mem_cons.2 ⟨ck246.down, List.forall_mem_cons.2 ⟨ck247.down, List.forall_mem_cons.2 ⟨ck248.down, List.forall_mem_cons.2 ⟨ck249.down, List.forall_mem_cons.2 ⟨ck250.down, List.forall_mem_cons.2 ⟨ck251.down, List.forall_mem_cons.2 ⟨ck252.down, List.forall_mem_cons.2 ⟨ck253.down, List.forall_mem_cons.2 ⟨ck254.down, List.forall_mem_cons.2 ⟨ck255.down, List.forall_mem_cons.2 ⟨ck256.down, List.forall_mem_cons.2 ⟨ck257.down, List.forall_mem_cons.2 ⟨ck258.down, List.forall_mem_cons.2 ⟨ck259.down, List.forall_mem_cons.2 ⟨ck260.down, List.forall_mem_cons.2 ⟨ck261.down, List.forall_mem_cons.2 ⟨ck262.down, List.forall_mem_cons.2 ⟨ck263.down, List.forall_mem_cons.2 ⟨ck264.down, List.forall_mem_cons.2 ⟨ck265.down, List.forall_mem_cons.2 ⟨ck266.down, List.forall_mem_cons.2 ⟨ck267.down, List.forall_mem_cons.2 ⟨ck268.down, List.forall_mem_cons.2 ⟨ck269.down, List.forall_mem_cons.2 ⟨ck270.down, List.forall_mem_cons.2 ⟨ck271.down, List.forall_mem_cons.2 ⟨ck272.down, List.forall_mem_cons.2 ⟨ck273.down, List.forall_mem_cons.2 ⟨ck274.down, List.forall_mem_cons.2 ⟨ck275.down, List.forall_mem_cons.2 ⟨ck276.down, List.forall_mem_cons.2 ⟨ck277.down, List.forall_mem_cons.2 ⟨ck278.down, (by simp)⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
theorem rectangles_checked : ∀ r ∈ rectangles, quarticRectangleCheck TrigTable.entry input r = true :=
  rectangleList_checked TrigTable.entry input rectangleList list_checked
theorem total_area : (29 / 20 : ℚ) < input.gamma * (3 * (333 / 106) / 32768) *
    ∑ r ∈ rectangles, r.areaUnits := by
  rw [rectangles, rectangleList_sum rectangleList list_nodup]
  decide +kernel
theorem deficit_bound (Δ : ℂ → ℂ → ℝ) (hA0 : HA Δ) (hB0 : HB Δ) (ζ w₀ : ℂ) (hζ : parameterBox.Contains ζ) (hζ0 : ζ ≠ 0) :
    (29 / 20 : ℝ) < Real.sqrt (Real.sqrt (3 / (8 * ‖ζ‖))) *
      Δ ζ w₀ :=
  quarticAdaptive_sound Δ hA0 hB0 TrigTable.entry TrigTable.valid parameterBox 60 input input_checked
    rectangles rectangles_valid rectangles_separated rectangles_checked total_area ζ w₀ hζ hζ0
theorem closed_parameter_bound (Δ : ℂ → ℂ → ℝ) (hA0 : HA Δ) (hB0 : HB Δ) (t : ℝ)
    (ht : t ∈ Set.Icc ((110 : ℝ) / 128) ((111 : ℝ) / 128)) (w₀ : ℂ)
    (hζ0 : quarticChartValue 2 t ≠ 0) :
    (29 / 20 : ℝ) < Real.sqrt (Real.sqrt (3 / (8 * ‖quarticChartValue 2 t‖))) *
      Δ (quarticChartValue 2 t) w₀ :=
  deficit_bound Δ hA0 hB0 _ w₀ (quarticChartBox_correct 2 (quarticParameterRange 110 111) 60 t
    (quarticParameterRange_correct 110 111 t (by norm_num at ht ⊢; exact ht))) hζ0
end
end
end EHP.QuarticCertificates.S2P110To111
end

end

theorem OMA.solution : OMA.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1.H1 := by
  unfold OMA.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1.H1
  intro Δ hA hB t ht w₀ h0
  rcases ht with ⟨hl, hh⟩
  rcases le_total t ((110 : ℝ) / 128) with hu0 | hl0
  · exact EHP.QuarticCertificates.S2P109To110.closed_parameter_bound Δ hA hB t ⟨hl, hu0⟩ w₀ h0
  exact EHP.QuarticCertificates.S2P110To111.closed_parameter_bound Δ hA hB t ⟨hl0, hh⟩ w₀ h0
