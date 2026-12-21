import OMAReductions.R_oeis_a320574_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1
import Mathlib.Algebra.BigOperators.Group.Finset.Indicator
import Mathlib.Algebra.BigOperators.Group.Finset.Lemmas
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Nat.Prime.Defs
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
set_option maxHeartbeats 0 in
section
set_option maxRecDepth 15000 in
section

noncomputable section
namespace OMAHalfTurnPrice

open Finset OMA.S_oeis_a320574

abbrev Edge (n : ℕ) := Fin n × Fin n

def edges (n : ℕ) : Finset (Edge n) := univ.filter fun e => e.1 < e.2

def gap {n : ℕ} (i j : Fin n) : ℕ := (i.val-j.val) + (j.val-i.val)

def label {n : ℕ} (p : Equiv.Perm (Fin n)) (e : Edge n) : ℤ :=
  ((e.1 : ℤ) - e.2)^2 + ((p e.1 : ℤ) - p e.2)^2

def colors {n : ℕ} (p : Equiv.Perm (Fin n)) := (edges n).image (label p)

/-- The extra copy of an antipodal edge pays for its singleton half-turn orbit. -/
def rowFee {n : ℕ} (w : ℕ → ℕ) (e : Edge n) : ℕ :=
  if e.1.val + e.2.val + 1 = n then 2 * w (gap e.1 e.2) else w (gap e.1 e.2)

private def cost {n : ℕ} (p : Equiv.Perm (Fin n)) (w : ℕ → ℕ) (e : Edge n) :=
  rowFee w e + rowFee w (p e.1, p e.2)

private theorem commutes {n : ℕ} {p : Equiv.Perm (Fin n)}
    (h : Fin.revPerm * p * Fin.revPerm = p) (i : Fin n) : p i.rev = (p i).rev := by
  have a := DFunLike.congr_fun h i.rev
  change (p i.rev.rev).rev = p i.rev at a
  simpa only [Fin.rev_rev] using a.symm

theorem label_eq {n : ℕ} (p : Equiv.Perm (Fin n)) (i j : Fin n) :
    label p (i,j) = ((gap i j ^ 2 + gap (p i) (p j) ^ 2 : ℕ) : ℤ) := by
  have sq (a b : Fin n) : ((a : ℤ) - b)^2 = (gap a b : ℤ)^2 := by
    by_cases ab : a.val ≤ b.val
    · have e : (gap a b : ℤ) = (b : ℤ) - a := by unfold gap; omega
      rw [e]; ring
    · have e : (gap a b : ℤ) = (a : ℤ) - b := by unfold gap; omega
      rw [e]
  simp only [label, Nat.cast_add, Nat.cast_pow, sq]

end OMAHalfTurnPrice
end

noncomputable section
namespace H1Exceptional

def gap {n : Nat} (u v : Fin n) : Nat :=
  (u.val - v.val) + (v.val - u.val)

end H1Exceptional
end

noncomputable section
namespace H1LongRows
open H1Exceptional Finset

def colLeg {n : ℕ} (p : Fin n → Fin n) (g : ℕ) (i : Fin (n-g)) : ℕ :=
  gap (p ⟨i.val, by have := i.isLt; omega⟩)
      (p ⟨i.val+g, by have := i.isLt; omega⟩)

theorem in_row_image {n g : ℕ} (p : Fin n → Fin n) (r s : Fin n)
    (hg : gap r s = g) :
    gap (p r) (p s) ∈ (univ : Finset (Fin (n-g))).image (colLeg p g) := by
  have sorted (u v : Fin n) (hu : u.val ≤ v.val) (h : gap u v = g) :
      gap (p u) (p v) ∈ (univ : Finset (Fin (n-g))).image (colLeg p g) := by
    have eq : u.val + g = v.val := by unfold gap at h; omega
    let i : Fin (n-g) := ⟨u.val, by have := v.isLt; omega⟩
    refine mem_image.mpr ⟨i, mem_univ _, ?_⟩
    unfold colLeg
    congr 2
    exact Fin.ext eq
  by_cases order : r.val ≤ s.val
  · exact sorted r s order hg
  · simpa only [gap, Nat.add_comm] using
      sorted s r (by omega) (by simpa only [gap, Nat.add_comm] using hg)

/-- A half-turn identifies the row pair starting at i with the one
starting at n-g-1-i. This also applies to columns of the inverse board. -/
theorem halfturn_row_capacity {n g : ℕ} (p : Fin n → Fin n)
    (turn : ∀ u v : Fin n, u.val + v.val + 1 = n →
      (p u).val + (p v).val + 1 = n) :
    ((univ : Finset (Fin (n-g))).image (colLeg p g)).card ≤ (n-g+1)/2 := by
  classical
  let m := (n-g+1)/2
  let first (i : Fin m) : Fin (n-g) := ⟨i.val, by have := i.isLt; dsimp [m] at *; omega⟩
  have sub : (univ : Finset (Fin (n-g))).image (colLeg p g) ⊆
      (univ : Finset (Fin m)).image (fun i => colLeg p g (first i)) := by
    intro b hb
    obtain ⟨i, _, rfl⟩ := mem_image.mp hb
    by_cases h : i.val < m
    · exact mem_image.mpr ⟨⟨i.val,h⟩,mem_univ _,rfl⟩
    · have hi := i.isLt
      let j : Fin m := ⟨n-g-1-i.val, by dsimp [m] at *; omega⟩
      refine mem_image.mpr ⟨j,mem_univ _,?_⟩
      have hj : (first j).val + i.val + g + 1 = n := by dsimp [first,j]; omega
      let u : Fin n := ⟨i.val, by omega⟩
      let v : Fin n := ⟨i.val+g, by omega⟩
      let x : Fin n := ⟨(first j).val, by omega⟩
      let y : Fin n := ⟨(first j).val+g, by omega⟩
      have ux := turn u y (by dsimp [u,y]; omega)
      have vx := turn v x (by dsimp [v,x]; omega)
      change gap (p x) (p y) = gap (p u) (p v)
      unfold gap
      omega
  simpa [m] using (card_le_card sub).trans card_image_le

end H1LongRows
end

noncomputable section
namespace H2LongRows

open Finset OMAHalfTurnPrice

private theorem commutes {n : ℕ} {p : Equiv.Perm (Fin n)}
    (h : Fin.revPerm * p * Fin.revPerm = p) (i : Fin n) : p i.rev = (p i).rev := by
  have eq := DFunLike.congr_fun h i.rev
  change (p i.rev.rev).rev = p i.rev at eq
  simpa only [Fin.rev_rev] using eq.symm

private theorem turns {n : ℕ} (p : Fin n → Fin n) (h : ∀ i, p i.rev = (p i).rev)
    (i j : Fin n) (eq : i.val + j.val + 1 = n) : (p i).val + (p j).val + 1 = n := by
  have hi := i.isLt
  have same : j = i.rev := by apply Fin.ext; rw [Fin.val_rev]; omega
  rw [same,h,Fin.val_rev]
  have := (p i).isLt
  omega

/-- Each orientation uses at most ceil((n-g)/2) old protected lengths. -/
theorem old_lengths {n g : ℕ} (p : Equiv.Perm (Fin n))
    (turn : Fin.revPerm * p * Fin.revPerm = p) (B : Finset ℕ)
    (unique : ∀ b ∈ B, ∀ i j : Fin n, i < j →
      gap i j ^ 2 + gap (p i) (p j) ^ 2 = g^2+b^2 →
      (gap i j = g ∧ gap (p i) (p j) = b) ∨
      (gap i j = b ∧ gap (p i) (p j) = g)) :
    (B.filter (fun b => ((g^2+b^2 : ℕ) : ℤ) ∈ colors p)).card ≤ 2*((n-g+1)/2) := by
  let rows (f : Fin n → Fin n) := (univ : Finset (Fin (n-g))).image (H1LongRows.colLeg f g)
  have reverse (i : Fin n) : p.symm i.rev = (p.symm i).rev := by
    apply p.injective
    rw [p.apply_symm_apply, commutes turn, p.apply_symm_apply]
  have rowbound := H1LongRows.halfturn_row_capacity (g := g) p (turns p (commutes turn))
  have colbound := H1LongRows.halfturn_row_capacity (g := g) p.symm (turns p.symm reverse)
  have sub : B.filter (fun b => ((g^2+b^2 : ℕ) : ℤ) ∈ colors p) ⊆ rows p ∪ rows p.symm := by
    intro b hb
    obtain ⟨inB,old⟩ := mem_filter.mp hb
    obtain ⟨⟨i,j⟩,he,eq⟩ := mem_image.mp old
    rw [label_eq] at eq
    have e : gap i j ^ 2 + gap (p i) (p j) ^ 2 = g^2+b^2 := by exact_mod_cast eq
    rcases unique b inB i j (mem_filter.mp he).2 e with ⟨x,y⟩ | ⟨x,y⟩
    · apply mem_union_left
      rw [← y]
      exact H1LongRows.in_row_image p i j x
    · apply mem_union_right
      rw [← x]
      have found := H1LongRows.in_row_image p.symm (p i) (p j) y
      change H1Exceptional.gap i j ∈ (univ : Finset (Fin (n-g))).image
        (H1LongRows.colLeg p.symm g)
      simpa only [Equiv.symm_apply_apply] using found
  have le := (card_le_card sub).trans (card_union_le _ _)
  change (rows p).card ≤ _ at rowbound
  change (rows p.symm).card ≤ _ at colbound
  omega

/-- Distinct large legs in one trial give distinct certified fresh colors.
The bound across anchors therefore sums into the exact OMA sum over swaps. -/
theorem sum_gains {G J C : Type*} [DecidableEq G] [DecidableEq J] [DecidableEq C]
    (gaps : Finset G) (trials : Finset J) (good : G → Finset J)
    (fresh : J → Finset C) (color : J → G → C)
    (allowed : ∀ g ∈ gaps, good g ⊆ trials)
    (seen : ∀ g ∈ gaps, ∀ j ∈ good g, color j g ∈ fresh j)
    (distinct : ∀ j ∈ trials, ∀ g ∈ gaps, ∀ k ∈ gaps,
      j ∈ good g → j ∈ good k → color j g = color j k → g = k) :
    (∑ g ∈ gaps, (good g).card) ≤ ∑ j ∈ trials, (fresh j).card := by
  classical
  have each (g : G) (hg : g ∈ gaps) :
      (good g).card = ∑ j ∈ trials, (if j ∈ good g then 1 else 0 : ℕ) := by
    rw [← Finset.sum_filter]
    have eq : trials.filter (fun j => j ∈ good g) = good g := by
      ext j
      simp only [mem_filter, and_iff_right_iff_imp]
      exact fun hj => allowed g hg hj
    simp [eq]
  calc
    _ = ∑ g ∈ gaps, ∑ j ∈ trials, (if j ∈ good g then 1 else 0 : ℕ) := sum_congr rfl each
    _ = ∑ j ∈ trials, ∑ g ∈ gaps, (if j ∈ good g then 1 else 0 : ℕ) := sum_comm
    _ ≤ _ := by
      apply sum_le_sum
      intro j hj
      rw [← sum_filter]
      simp only [sum_const, smul_eq_mul, mul_one]
      apply card_le_card_of_injOn (color j)
      · intro g hg
        exact seen g (mem_filter.mp hg).1 j (mem_filter.mp hg).2
      · intro g hg k hk eq
        exact distinct j hj g (mem_filter.mp hg).1 k (mem_filter.mp hk).1
          (mem_filter.mp hg).2 (mem_filter.mp hk).2 eq

def legal {n : ℕ} (x y : Fin n) : Prop :=
  x ≠ y ∧ ∀ i : Fin n, (i = x ∨ i = y) → ¬ (i.rev = x ∨ i.rev = y)

theorem legal_of_exclusions {n : ℕ} {x y : Fin n}
    (hx : x.rev ≠ x) (hy : y.rev ≠ y) (xy : x ≠ y) (apart : y ≠ x.rev) :
    legal x y := by
  refine ⟨xy,?_⟩
  rintro i (rfl | rfl)
  · exact fun h => h.elim hx (Ne.symm apart)
  · rintro (eq | eq)
    · apply apart
      simpa only [Fin.rev_rev] using congrArg Fin.rev eq
    · exact hy eq

def view {n : ℕ} (p : Equiv.Perm (Fin n)) (x y i : Fin n) : ℤ :=
  ((x : ℤ)-i)^2 + ((p y : ℤ)-p i)^2

/-- The visible value from the rook moved into row x to an unchanged anchor i
really belongs to the OMA color set of the exchanged board. -/
theorem visible {n : ℕ} (p : Equiv.Perm (Fin n)) (x y i : Fin n)
    (ix : i ≠ x) (iy : i ≠ y) : view p x y i ∈ colors (p * Equiv.swap x y) := by
  let q := p * Equiv.swap x y
  have hit : label q (x,i) = view p x y i := by
    simp [label,view,q,Equiv.Perm.mul_apply,Equiv.swap_apply_left,
      Equiv.swap_apply_of_ne_of_ne ix iy]
  rcases lt_or_gt_of_ne ix with lt | gt
  · refine mem_image.mpr ⟨(i,x), mem_filter.mpr ⟨mem_univ _,lt⟩, ?_⟩
    have swap : label q (i,x) = label q (x,i) := by simp only [label]; ring
    exact swap.trans hit
  · exact mem_image.mpr ⟨(x,i), mem_filter.mpr ⟨mem_univ _,gt⟩, hit⟩

/-- Interface for long-row interval certificates. Each incidence consists of
one surviving anchor and an absent squared length. Distinctness is needed
only among the anchors counted for the same trial. The conclusion is the
average-gain hypothesis in the submitted second half-turn reduction. -/
theorem interval_trials {n : ℕ} (p : Equiv.Perm (Fin n)) (x : Fin n)
    (anchors trials : Finset (Fin n)) (good : Fin n → Finset (Fin n))
    (allowed : ∀ i ∈ anchors, good i ⊆ trials)
    (ok : ∀ y ∈ trials, legal x y)
    (survive : ∀ i ∈ anchors, ∀ y ∈ good i, i ≠ x ∧ i ≠ y ∧ view p x y i ∉ colors p)
    (separate : ∀ y ∈ trials, ∀ i ∈ anchors, ∀ j ∈ anchors,
      y ∈ good i → y ∈ good j → view p x y i = view p x y j → i = j)
    (surplus : 3*trials.card < ∑ i ∈ anchors, (good i).card) :
    ∃ z : Fin n, ∃ s : Finset (Fin n), (∀ y ∈ s, legal z y) ∧
      3*s.card < ∑ y ∈ s, (colors (p * Equiv.swap z y) \ colors p).card := by
  refine ⟨x,trials,ok,surplus.trans_le ?_⟩
  apply sum_gains anchors trials good _ (fun y i => view p x y i) allowed _ separate
  intro i hi y hy
  obtain ⟨ix,iy,absent⟩ := survive i hi y hy
  exact mem_sdiff.mpr ⟨visible p x y i ix iy, absent⟩

end H2LongRows
end

noncomputable section
end

noncomputable section
namespace H2IntervalCertificate

open Finset OMAHalfTurnPrice H2LongRows

def cols {n : ℕ} (c : Fin n) (B : Finset ℕ) :=
  univ.filter (fun j : Fin n => gap j c ∈ B)

private theorem view_zero {n : ℕ} [NeZero n] (p : Equiv.Perm (Fin n)) (y g : Fin n) :
    view p 0 y g = ((g.val^2 + gap (p y) (p g)^2 : ℕ) : ℤ) := by
  have sq (a b : Fin n) : ((a : ℤ)-b)^2 = (gap a b : ℤ)^2 := by
    by_cases ab : a.val ≤ b.val
    · have e : (gap a b : ℤ) = (b : ℤ)-a := by unfold gap; omega
      rw [e]; ring
    · have e : (gap a b : ℤ) = (a : ℤ)-b := by unfold gap; omega
      rw [e]
  simp only [view,Fin.val_zero,Nat.cast_zero,zero_sub,even_two.neg_pow,sq,
    Nat.cast_add,Nat.cast_pow]

abbrev Protected {n : ℕ} (g : Fin n) (B : Finset ℕ) :=
  ∀ b ∈ B, ∀ a c : ℕ, 0 < a → a < n → 0 < c → c < n →
    a^2+c^2 = g.val^2+b^2 → (a=g.val ∧ c=b) ∨ (a=b ∧ c=g.val)

end H2IntervalCertificate
end

noncomputable section
namespace H2MidRow
open Finset OMAHalfTurnPrice H2LongRows H2IntervalCertificate

def allowed {n : ℕ} (a : Fin n) : Finset (Fin n) :=
  univ.filter (fun j => j ≠ a ∧ j ≠ a.rev ∧ j ≠ j.rev)

def side {n : ℕ} (left : Bool) (a c : Fin n) (B : Finset ℕ) :=
  (allowed a).filter (fun j => (if left then j< c else c< j) ∧ gap j c∈B)

def floor {n : ℕ} (a c : Fin n) (g : ℕ) (B : Finset ℕ) : ℕ :=
  let C:=2*((n-g+1)/2)
  ((side true a c B).card-C)+((side false a c B).card-C)

private theorem side_old {n : ℕ} (l : Bool) (a c : Fin n) (O : Finset ℕ) :
    (side l a c O).card ≤ O.card := by
  apply card_le_card_of_injOn (fun j => gap j c)
  · exact fun j hj => (mem_filter.mp hj).2.2
  · intro i hi j hj eq
    have h := (mem_filter.mp hi).2.1
    have h' := (mem_filter.mp hj).2.1
    apply Fin.ext
    change gap i c=gap j c at eq
    unfold gap at eq
    cases l <;> simp only [Bool.false_eq_true,if_false,if_true] at h h' <;>
      change _ < _ at h h' <;> omega

private theorem subtract_old {n : ℕ} (l : Bool) (a c : Fin n) (B O : Finset ℕ) :
    (side l a c B).card-O.card ≤ (side l a c (B\O)).card := by
  have sub : side l a c B ⊆ side l a c (B\O) ∪ side l a c O := by
    intro j hj
    obtain ⟨ok,dir,b⟩ := mem_filter.mp hj
    by_cases old : gap j c∈O
    · exact mem_union_right _ (mem_filter.mpr ⟨ok,dir,old⟩)
    · exact mem_union_left _ (mem_filter.mpr ⟨ok,dir,mem_sdiff.mpr ⟨b,old⟩⟩)
  have h:=(card_le_card sub).trans (card_union_le _ _)
  have k:=side_old l a c O
  omega

private theorem view_zero {n : ℕ} [NeZero n] (p : Equiv.Perm (Fin n)) (y g : Fin n) :
    view p 0 y g = ((g.val^2 + gap (p y) (p g)^2 : ℕ) : ℤ) := by
  have sq (a b : Fin n) : ((a : ℤ)-b)^2 = (gap a b : ℤ)^2 := by
    by_cases ab : a.val ≤ b.val
    · have e : (gap a b : ℤ) = (b : ℤ)-a := by unfold gap; omega
      rw [e]; ring
    · have e : (gap a b : ℤ) = (a : ℤ)-b := by unfold gap; omega
      rw [e]
  simp only [view,Fin.val_zero,Nat.cast_zero,zero_sub,even_two.neg_pow,sq,
    Nat.cast_add,Nat.cast_pow]

theorem trials {n : ℕ} [NeZero n] (hn : 3< n) (p : Equiv.Perm (Fin n))
    (turn : Fin.revPerm*p*Fin.revPerm=p) (B : Fin n → Finset ℕ)
    (legs : ∀ g, ∀ b∈B g, 0< b ∧ b≤ g.val) (uniq : ∀ g, Protected g (B g))
    (enough : 3*(allowed (p 0)).card < ∑ g, floor (p 0) (p g) g.val (B g)) :
    ∃ x : Fin n, ∃ s : Finset (Fin n), (∀ y ∈ s, legal x y) ∧
      3*s.card < ∑ y ∈ s, (colors (p * Equiv.swap x y) \ colors p).card := by
  classical
  let a:=p 0
  let O (g : Fin n):=(B g).filter (fun b => ((g.val^2+b^2:ℕ):ℤ)∈colors p)
  let F (g : Fin n):=B g \ O g
  let J (g : Fin n):=side true a (p g) (F g) ∪ side false a (p g) (F g)
  let G (g : Fin n):=(J g).image p.symm
  let T:=(allowed a).image p.symm
  have gap_bounds (u v : Fin n) (ne : u≠v) : 0< gap u v ∧ gap u v< n := by
    have hv:=v.isLt
    have hu:=u.isLt
    have neq : u.val≠v.val := fun e => ne (Fin.ext e)
    unfold gap; omega
  have cap (g : Fin n) : (O g).card ≤ 2*((n-g.val+1)/2) := by
    apply old_lengths p turn
    intro b hb i j ij e
    have u := gap_bounds i j ij.ne
    have v := gap_bounds (p i) (p j) (p.injective.ne ij.ne)
    exact uniq g b hb _ _ u.1 u.2 v.1 v.2 e
  have reverse (i : Fin n) : p i.rev=(p i).rev := by
    have h:=DFunLike.congr_fun turn i.rev
    change (p i.rev.rev).rev = p i.rev at h
    simpa only [Fin.rev_rev] using h.symm
  have member (g : Fin n) {j : Fin n} (hj : j∈J g) :
      j∈allowed a ∧ gap j (p g)∈F g := by
    rcases mem_union.mp hj with h|h <;>
      exact ⟨(mem_filter.mp h).1,(mem_filter.mp h).2.2⟩
  have facts (g y : Fin n) (hy : y∈G g) : gap (p y) (p g)∈F g := by
    obtain ⟨j,hj,rfl⟩:=mem_image.mp hy
    simpa only [Equiv.apply_symm_apply] using (member g hj).2
  have count (g : Fin n) : floor a (p g) g.val (B g) ≤ (G g).card := by
    have l:=subtract_old true a (p g) (B g) (O g)
    have r:=subtract_old false a (p g) (B g) (O g)
    have dis : Disjoint (side true a (p g) (F g)) (side false a (p g) (F g)) := by
      apply disjoint_left.mpr
      intro j x y
      exact (show j< p g from (mem_filter.mp x).2.1).not_gt
        (show p g< j from (mem_filter.mp y).2.1)
    have eq : (G g).card=(side true a (p g) (F g)).card+(side false a (p g) (F g)).card := by
      unfold G J
      rw [card_image_of_injective _ p.symm.injective,card_union_of_disjoint dis]
    rw [eq]; dsimp [F,floor]
    have h:=cap g
    omega
  apply interval_trials p 0 univ T G
  · intro g _ y hy
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hy
    exact mem_image.mpr ⟨j,(member g hj).1,rfl⟩
  · intro y hy
    obtain ⟨j,hj,eq⟩ := mem_image.mp hy
    have py : p y=j := by rw [←eq,Equiv.apply_symm_apply]
    obtain ⟨diff,opp,mid⟩ := (mem_filter.mp hj).2
    apply legal_of_exclusions
    · intro z
      have v:=congrArg Fin.val z
      simp only [Fin.val_rev,Fin.val_zero] at v; omega
    · intro z
      apply mid
      rw [←py,←reverse,z]
    · intro z
      exact diff (by rw [←py,←z])
    · intro z
      apply opp
      rw [←py,z,reverse]
  · intro g _ y hy
    obtain ⟨inB,absent⟩:=mem_sdiff.mp (facts g y hy)
    have b:=legs g _ inB
    refine ⟨?_,?_,?_⟩
    · intro eq; subst g; simp at b; omega
    · intro eq; subst y; simp [gap] at b
    · rw [view_zero]
      exact fun old => absent (mem_filter.mpr ⟨inB,old⟩)
  · intro y _ g _ k _ gy ky eq
    have bg:=(mem_sdiff.mp (facts g y gy)).1
    have bk:=(mem_sdiff.mp (facts k y ky)).1
    have gs:=legs g _ bg
    have ks:=legs k _ bk
    rw [view_zero,view_zero] at eq
    have e : k.val^2+gap (p y) (p k)^2=g.val^2+gap (p y) (p g)^2 := by exact_mod_cast eq.symm
    rcases uniq g _ bg k.val _ (by omega) k.isLt ks.1 (by have := k.isLt; omega) e with h|h
    · exact Fin.ext h.1.symm
    · apply Fin.ext; omega
  · have sz : T.card=(allowed a).card := card_image_of_injective _ p.symm.injective
    rw [sz]
    exact enough.trans_le (sum_le_sum (fun g _ => count g))

theorem dual {n : ℕ} [NeZero n] (p : Equiv.Perm (Fin n))
    (turn : Fin.revPerm*p*Fin.revPerm=p) (F : Fin n → Fin n → ℕ)
    (U V : Fin n → ℤ) (budget : ℕ)
    (bound : ∀ g, U g+V (p g) ≤ (F g (p g):ℤ)+F g.rev (p g).rev)
    (reserve : 2*(budget:ℤ) < (∑ g,U g)+(∑ c,V c)) :
    budget < ∑ g,F g (p g) := by
  have rev (i : Fin n) : p i.rev=(p i).rev := by
    have h:=DFunLike.congr_fun turn i.rev
    change (p i.rev.rev).rev = p i.rev at h
    simpa only [Fin.rev_rev] using h.symm
  have perm : (∑ g,V (p g))=∑ c,V c := Equiv.sum_comp p V
  have reverse : (∑ g,(F g.rev (p g).rev:ℤ))=∑ g,(F g (p g):ℤ) := by
    simp_rw [←rev]
    exact Equiv.sum_comp Fin.revPerm (fun g => (F g (p g):ℤ))
  have h:=sum_le_sum (s:=univ) (fun g _ => bound g)
  rw [sum_add_distrib,sum_add_distrib,perm,reverse] at h
  have result : (budget:ℤ)<∑ g,(F g (p g):ℤ) := by omega
  have cast (s : Finset (Fin n)) : ((∑ g∈s,F g (p g):ℕ):ℤ)=∑ g∈s,(F g (p g):ℤ) := by
    induction s using Finset.induction_on with
    | empty => simp
    | @insert i s hi ih => simp [sum_insert,hi,ih]
  exact Int.ofNat_lt.mp (by rw [cast univ]; exact result)

end H2MidRow
end

noncomputable section
/-! Replay an interval table using upper-triangular rows of squared norms.
A bit in the collision mask marks equal norms arising from different
larger legs. Numerical witnesses are independent of the permutation. -/
namespace H2IntervalReplay
open Finset OMAHalfTurnPrice H2LongRows

structure State where
  squares : ℕ
  reached : ℕ
  collisions : ℕ
deriving DecidableEq

def step (s : State) (a : ℕ) : State :=
  let sq := s.squares ||| (1 <<< (a*a))
  let row := sq <<< (a*a)
  ⟨sq,s.reached ||| row,s.collisions ||| (s.reached &&& row)⟩

def bit (m k : ℕ) : Bool := decide ((m >>> k)%2=1)

def prefixCount (m : ℕ) : ℕ → ℕ
  | 0 => 0
  | k+1 => prefixCount m k + (bit m k).toNat

def lengths (X m : ℕ) := (range X).filter (fun b => bit m b)

private theorem prefix_card (m k : ℕ) : (lengths k m).card = prefixCount m k := by
  induction k with
  | zero => simp [lengths,prefixCount]
  | succ k ih =>
    rw [lengths,range_add_one,filter_insert]
    by_cases h : bit m k = true
    · rw [if_pos h,card_insert_of_notMem (fun e => Nat.lt_irrefl k
        (mem_range.mp (mem_filter.mp e).1))]
      simp [prefixCount,h,← ih,lengths]
    · simp [h,prefixCount,← ih,lengths]

private theorem cut_prefix {X k : ℕ} (m : ℕ) (hk : k< X) :
    ((lengths X m).filter (fun b => b≤ k)).card = prefixCount m (k+1) := by
  rw [← prefix_card]
  congr 1
  ext b
  simp only [lengths,mem_filter,mem_range]
  constructor
  · rintro ⟨⟨_,bit⟩,le⟩; exact ⟨by omega,bit⟩
  · rintro ⟨lt,bit⟩; exact ⟨⟨by omega,bit⟩,by omega⟩

theorem lengths_le_card {X k : ℕ} (m : ℕ) (hk : k< X) :
    ((lengths X m).filter (fun b => b≤ k)).card = prefixCount m (k+1) := cut_prefix m hk

end H2IntervalReplay
end

noncomputable section
namespace H2MidRaw
open Finset OMAHalfTurnPrice H2LongRows H2IntervalCertificate
def raw (n g l r : ℕ) : ℕ := ((l-2*((n-g+1)/2))+(r-2*((n-g+1)/2)))-(1+n%2)
private theorem view_zero {n : ℕ} [NeZero n] (p : Equiv.Perm (Fin n)) (y g : Fin n) :
    view p 0 y g = ((g.val^2 + gap (p y) (p g)^2 : ℕ) : ℤ) := by
  have sq (a b : Fin n) : ((a : ℤ)-b)^2 = (gap a b : ℤ)^2 := by
    by_cases ab : a.val ≤ b.val
    · have e : (gap a b : ℤ) = (b : ℤ)-a := by unfold gap; omega
      rw [e]; ring
    · have e : (gap a b : ℤ) = (a : ℤ)-b := by unfold gap; omega
      rw [e]
  simp only [view,Fin.val_zero,Nat.cast_zero,zero_sub,even_two.neg_pow,sq,
    Nat.cast_add,Nat.cast_pow]

end H2MidRaw
end

noncomputable section
namespace H2MidPinned
open Finset OMAHalfTurnPrice H2LongRows H2IntervalCertificate

theorem comm {n : ℕ} {p : Equiv.Perm (Fin n)} (turn : Fin.revPerm*p*Fin.revPerm=p) (i : Fin n) :
    p i.rev=(p i).rev := by
  have h:=DFunLike.congr_fun turn i.rev
  change (p i.rev.rev).rev=p i.rev at h
  simpa only [Fin.rev_rev] using h.symm

private theorem turns {n : ℕ} (p : Fin n → Fin n) (h : ∀ i, p i.rev = (p i).rev)
    (i j : Fin n) (eq : i.val + j.val + 1 = n) : (p i).val + (p j).val + 1 = n := by
  have same : j = i.rev := by apply Fin.ext; rw [Fin.val_rev]; omega
  rw [same,h,Fin.val_rev]
  have := (p i).isLt
  omega

end H2MidPinned
end

noncomputable section
namespace H2MidUnion
open Finset OMAHalfTurnPrice H2LongRows H2IntervalCertificate H2MidRow

def entries {n : ℕ} (l : Bool) (a c : Fin n) (B : Finset ℕ) :=
  (side l a c B).image (fun j => gap j c)

def price {n : ℕ} (a c : Fin n) (g : ℕ) (B : Finset ℕ) : ℕ :=
  let l:=entries true a c B
  let r:=entries false a c B
  let cap:=2*((n-g+1)/2)-1
  ((l∪r).card-cap)+((l∩r).card-cap)

private theorem sz_entries {n : ℕ} (l : Bool) (a c : Fin n) (B : Finset ℕ) :
    (entries l a c B).card=(side l a c B).card := by
  apply Finset.card_image_of_injOn
  intro i hi j hj eq
  have h:=(mem_filter.mp hi).2.1; have k:=(mem_filter.mp hj).2.1
  apply Fin.ext
  change gap i c=gap j c at eq; unfold gap at eq
  cases l <;> simp only [Bool.false_eq_true,if_false,if_true] at h k <;>
    change _ < _ at h k <;> omega

private theorem entry_diff {n : ℕ} (l : Bool) (a c : Fin n) (B O : Finset ℕ) :
    entries l a c (B\O)=entries l a c B \ O := by
  ext b; constructor
  · intro hit; obtain ⟨j,hj,rfl⟩:=mem_image.mp hit
    obtain ⟨ok,dir,mem⟩:=mem_filter.mp hj
    obtain ⟨inB,out⟩:=mem_sdiff.mp mem
    exact mem_sdiff.mpr ⟨mem_image.mpr ⟨j,mem_filter.mpr ⟨ok,dir,inB⟩,rfl⟩,out⟩
  · intro h; obtain ⟨inside,out⟩:=mem_sdiff.mp h
    obtain ⟨j,hj,rfl⟩:=mem_image.mp inside
    obtain ⟨ok,dir,mem⟩:=mem_filter.mp hj
    exact mem_image.mpr ⟨j,mem_filter.mpr ⟨ok,dir,mem_sdiff.mpr ⟨mem,out⟩⟩,rfl⟩

private theorem union_bound (L R O : Finset ℕ) (q : ℕ) (cap : O.card≤ q) :
    ((L∪R).card-q)+((L∩R).card-q) ≤ (L\O).card+(R\O).card := by
  have unionEq : (L\O)∪(R\O)=(L∪R)\O := by ext b; simp; tauto
  have interEq : (L\O)∩(R\O)=(L∩R)\O := by ext b; simp; tauto
  have total:=card_union_add_card_inter (L\O) (R\O)
  rw [unionEq,interEq] at total
  have sub (X : Finset ℕ) : X.card-q≤(X\O).card := by
    have h:=card_sdiff_add_card_inter X O
    have k : (X∩O).card≤ O.card := card_le_card inter_subset_right
    omega
  exact (Nat.add_le_add (sub _) (sub _)).trans_eq total

private theorem view_zero {n : ℕ} [NeZero n] (p : Equiv.Perm (Fin n)) (y g : Fin n) :
    view p 0 y g = ((g.val^2 + gap (p y) (p g)^2 : ℕ) : ℤ) := by
  have sq (a b : Fin n) : ((a : ℤ)-b)^2 = (gap a b : ℤ)^2 := by
    by_cases ab : a.val ≤ b.val
    · have e : (gap a b : ℤ) = (b : ℤ)-a := by unfold gap; omega
      rw [e]; ring
    · have e : (gap a b : ℤ) = (a : ℤ)-b := by unfold gap; omega
      rw [e]
  simp only [view,Fin.val_zero,Nat.cast_zero,zero_sub,even_two.neg_pow,sq,
    Nat.cast_add,Nat.cast_pow]

theorem trials {n : ℕ} [NeZero n] (hn : 3< n) (p : Equiv.Perm (Fin n))
    (turn : Fin.revPerm*p*Fin.revPerm=p) (B : Fin n → Finset ℕ)
    (legs : ∀ g, ∀ b∈B g, 0< b ∧ b≤ g.val) (uniq : ∀ g, Protected g (B g))
    (cap : ∀ g, ((B g).filter (fun b=> ((g.val^2+b^2:ℕ):ℤ)∈colors p)).card ≤ 2*((n-g.val+1)/2)-1)
    (enough : 3*(allowed (p 0)).card < ∑ g, price (p 0) (p g) g.val (B g)) :
    ∃ x : Fin n, ∃ s : Finset (Fin n), (∀ y ∈ s, legal x y) ∧
      3*s.card < ∑ y ∈ s, (colors (p * Equiv.swap x y) \ colors p).card := by
  classical
  let a:=p 0
  let O (g : Fin n):=(B g).filter (fun b => ((g.val^2+b^2:ℕ):ℤ)∈colors p)
  let F (g : Fin n):=B g \ O g
  let J (g : Fin n):=side true a (p g) (F g) ∪ side false a (p g) (F g)
  let G (g : Fin n):=(J g).image p.symm
  let T:=(allowed a).image p.symm
  have gap_bounds (u v : Fin n) (ne : u≠v) : 0< gap u v ∧ gap u v< n := by
    have hv:=v.isLt
    have hu:=u.isLt
    have neq : u.val≠v.val := fun e => ne (Fin.ext e)
    unfold gap; omega
  have reverse (i : Fin n) : p i.rev=(p i).rev := by
    have h:=DFunLike.congr_fun turn i.rev
    change (p i.rev.rev).rev = p i.rev at h
    simpa only [Fin.rev_rev] using h.symm
  have member (g : Fin n) {j : Fin n} (hj : j∈J g) :
      j∈allowed a ∧ gap j (p g)∈F g := by
    rcases mem_union.mp hj with h|h <;>
      exact ⟨(mem_filter.mp h).1,(mem_filter.mp h).2.2⟩
  have facts (g y : Fin n) (hy : y∈G g) : gap (p y) (p g)∈F g := by
    obtain ⟨j,hj,rfl⟩:=mem_image.mp hy
    simpa only [Equiv.apply_symm_apply] using (member g hj).2
  have count (g : Fin n) : price a (p g) g.val (B g) ≤ (G g).card := by
    have dis : Disjoint (side true a (p g) (F g)) (side false a (p g) (F g)) := by
      apply disjoint_left.mpr
      intro j x y
      exact (show j< p g from (mem_filter.mp x).2.1).not_gt
        (show p g< j from (mem_filter.mp y).2.1)
    have eq : (G g).card=(side true a (p g) (F g)).card+(side false a (p g) (F g)).card := by
      unfold G J
      rw [card_image_of_injective _ p.symm.injective,card_union_of_disjoint dis]
    rw [eq,←sz_entries,←sz_entries]
    dsimp [F]; rw [entry_diff,entry_diff]
    exact union_bound _ _ (O g) _ (cap g)
  apply interval_trials p 0 univ T G
  · intro g _ y hy
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hy
    exact mem_image.mpr ⟨j,(member g hj).1,rfl⟩
  · intro y hy
    obtain ⟨j,hj,eq⟩ := mem_image.mp hy
    have py : p y=j := by rw [←eq,Equiv.apply_symm_apply]
    obtain ⟨diff,opp,mid⟩ := (mem_filter.mp hj).2
    apply legal_of_exclusions
    · intro z
      have v:=congrArg Fin.val z
      simp only [Fin.val_rev,Fin.val_zero] at v; omega
    · intro z
      apply mid
      rw [←py,←reverse,z]
    · intro z
      exact diff (by rw [←py,←z])
    · intro z
      apply opp
      rw [←py,z,reverse]
  · intro g _ y hy
    obtain ⟨inB,absent⟩:=mem_sdiff.mp (facts g y hy)
    have b:=legs g _ inB
    refine ⟨?_,?_,?_⟩
    · intro eq; subst g; simp at b; omega
    · intro eq; subst y; simp [gap] at b
    · rw [view_zero]
      exact fun old => absent (mem_filter.mpr ⟨inB,old⟩)
  · intro y _ g _ k _ gy ky eq
    have bg:=(mem_sdiff.mp (facts g y gy)).1
    have bk:=(mem_sdiff.mp (facts k y ky)).1
    have gs:=legs g _ bg
    have ks:=legs k _ bk
    rw [view_zero,view_zero] at eq
    have e : k.val^2+gap (p y) (p k)^2=g.val^2+gap (p y) (p g)^2 := by exact_mod_cast eq.symm
    rcases uniq g _ bg k.val _ (by omega) k.isLt ks.1 (by have := k.isLt; omega) e with h|h
    · exact Fin.ext h.1.symm
    · apply Fin.ext; omega
  · have sz : T.card=(allowed a).card := card_image_of_injective _ p.symm.injective
    rw [sz]
    exact enough.trans_le (sum_le_sum (fun g _ => count g))

end H2MidUnion
end

noncomputable section
namespace H2MidPackReplay
open Finset OMAHalfTurnPrice H2LongRows H2IntervalCertificate H2IntervalReplay

def bits (a : Array Nat) (g : ℕ) := ((a.getD 0 0) >>> (128*g)) % (1 <<< 128)
def pref (n : ℕ) (a : Array Nat) (g k : ℕ) := ((a.getD 0 0) >>> (7*(g*n+k))) % 128
def val (a : Array Int) (k : ℕ) := a.getD k 0
end H2MidPackReplay
end

noncomputable section
namespace H2MidPackFast
open Finset OMAHalfTurnPrice H2LongRows H2IntervalReplay H2MidPackReplay

def every (n : ℕ) (f : ℕ → Bool) : Bool := (List.range n).all f
def total (n : ℕ) (u : Array ℤ) := ((List.range n).map (val u)).sum

private theorem at_index {n : ℕ} {f : ℕ → Bool} (h : every n f=true) (i : Fin n) :
    f i.val=true := List.all_eq_true.mp h i.val (List.mem_range.mpr i.isLt)

end H2MidPackFast
end

noncomputable section
namespace H2MidPop
open Finset H2IntervalReplay

theorem bit_compat (m k : ℕ) : bit m k=m.testBit k := by
  rw [bit,←Nat.testBit_zero,Nat.testBit_shiftRight,Nat.add_zero]

def coef (m k : ℕ) := ((m >>> (4*k)) %16)
def pop (table : ℕ) : ℕ → ℕ → ℕ
  | 0,_ => 0
  | k+1,m => coef table (m%256)+pop table k (m>>>8)

private theorem add_prefix (m a k : ℕ) : prefixCount m (a+k)=prefixCount m a+prefixCount (m>>> a) k := by
  induction k with
  | zero=> simp [prefixCount]
  | succ k h=>
    change prefixCount m (a+k)+(bit m (a+k)).toNat=prefixCount m a+(prefixCount (m>>> a) k+(bit (m>>> a) k).toNat)
    rw [h,bit_compat,bit_compat,Nat.testBit_shiftRight,Nat.add_assoc]

private theorem mod_prefix (m : ℕ) (k : ℕ) (h : k≤8) : prefixCount (m%256) k=prefixCount m k := by
  induction k with
  | zero=> rfl
  | succ k ih=>
    have e : (m%256).testBit k=m.testBit k := by
      change (m%2^8).testBit k=_; rw [Nat.testBit_mod_two_pow]; simp [show k<8 by omega]
    simp only [prefixCount,bit_compat,ih (by omega),e]

theorem prefix_pop (table : ℕ) (look : ∀ i : Fin 256,coef table i.val=prefixCount i.val 8)
    (m k : ℕ) : prefixCount m (8*k)=pop table k m := by
  induction k generalizing m with
  | zero=> rfl
  | succ k ih=>
    rw [show 8*(k+1)=8+8*k by omega,add_prefix,ih,pop,look ⟨m%256,Nat.mod_lt _ (by decide)⟩,mod_prefix _ _ (by decide)]

theorem card_pop (table m : ℕ) (look : ∀ i : Fin 256,coef table i.val=prefixCount i.val 8) :
    (lengths 64 m).card=pop table 8 m := by
  have h:=lengths_le_card m (show 63<64 by decide)
  have eq : (lengths 64 m).filter (fun z=> z≤63)=lengths 64 m := by
    ext z; simp only [mem_filter,and_iff_left_iff_imp]
    exact fun hz=> by have := mem_range.mp (mem_filter.mp hz).1; omega
  rw [eq] at h; exact h.trans (prefix_pop table look m 8)

def masked (m k : ℕ) := m ^^^ (m &&& (1 <<< k))
theorem bit_masked (m b k : ℕ) : (masked m k).testBit b=true ↔ m.testBit b=true ∧ b≠k := by
  simp only [masked,Nat.testBit_xor,Nat.testBit_and,Nat.one_shiftLeft,Nat.testBit_two_pow]
  by_cases e : b=k
  · subst b; cases H : m.testBit k <;> simp [H]
  · have d : k≠b := Ne.symm e
    cases H : m.testBit b <;> simp [H,d,e]

def columns (n a : ℕ) :=
  let base:=masked (masked ((1<<<n)-1) a) (n-1-a)
  if n%2=0 then base else masked base ((n-1)/2)

theorem bit_columns {n : ℕ} (hn : 0< n) (a j : ℕ) : (columns n a).testBit j=true ↔
    j< n ∧ j≠a ∧ j≠n-1-a ∧ 2*j≠n-1 := by
  unfold columns
  by_cases e : n%2=0
  · rw [if_pos e,bit_masked,bit_masked,Nat.one_shiftLeft,Nat.testBit_two_pow_sub_one,decide_eq_true_eq]; omega
  · rw [if_neg e,bit_masked,bit_masked,bit_masked,Nat.one_shiftLeft,Nat.testBit_two_pow_sub_one,decide_eq_true_eq]; omega

end H2MidPop
end

noncomputable section
namespace H2MidCond
open Finset OMAHalfTurnPrice H2LongRows H2IntervalCertificate
def raw (n g l r z m : ℕ) : ℕ := ((l-(2*((n-g+1)/2)-1))+(r-(2*((n-g+1)/2)-1)))-(z+m)

def hit (B : Finset ℕ) (b : ℕ) : ℕ := if b∈B then 1 else 0

private theorem view_zero {n : ℕ} [NeZero n] (p : Equiv.Perm (Fin n)) (y g : Fin n) :
    view p 0 y g = ((g.val^2 + gap (p y) (p g)^2 : ℕ) : ℤ) := by
  have sq (a b : Fin n) : ((a : ℤ)-b)^2 = (gap a b : ℤ)^2 := by
    by_cases ab : a.val ≤ b.val
    · have e : (gap a b : ℤ) = (b : ℤ)-a := by unfold gap; omega
      rw [e]; ring
    · have e : (gap a b : ℤ) = (a : ℤ)-b := by unfold gap; omega
      rw [e]
  simp only [view,Fin.val_zero,Nat.cast_zero,zero_sub,even_two.neg_pow,sq,
    Nat.cast_add,Nat.cast_pow]

end H2MidCond
end

noncomputable section
namespace H2MidCondReplay
open Finset OMAHalfTurnPrice H2LongRows H2IntervalCertificate H2IntervalReplay
open H2MidPackReplay H2MidPackFast

def diff (x y : ℕ) := x-y+(y-x)

def bHit (m : Array ℕ) (g k : ℕ) := (bit (bits m g) k).toNat

def eHit (m : Array ℕ) (g k pin : ℕ) := if k=pin then 0 else bHit m g k

def count (n : ℕ) (m pre : Array ℕ) (g k pin : ℕ) :=
  pref n pre g k - (if pin≤ k then bHit m g pin else 0)

def cost (n a : ℕ) (m pre : Array ℕ) (g c : ℕ) :=
  let pin:=diff a c
  H2MidCond.raw n g (count n m pre g c pin) (count n m pre g (n-1-c) pin)
    (eHit m g (diff (n-1-a) c) pin) ((n%2)*eHit m g (diff ((n-1)/2) c) pin)

def compat (n a g c : ℕ) := ((g==0)==(c==a)) &&
  ((g==n-1)==(c==n-1-a)) && ((2*g==n-1)==(2*c==n-1))

end H2MidCondReplay
end

noncomputable section
namespace H2MidUnionMasks
open Finset OMAHalfTurnPrice H2LongRows H2MidRow H2MidUnion H2MidPop H2MidPackReplay H2MidCondReplay H2IntervalReplay

private theorem allowed_nat {n : ℕ} (a j : Fin n) : j∈allowed a ↔
    j.val≠a.val ∧ j.val≠n-1-a.val ∧ 2*j.val≠n-1 := by
  simp only [allowed,mem_filter,mem_univ,true_and,ne_eq,Fin.ext_iff,Fin.val_rev]
  have :=a.isLt;have :=j.isLt;omega

private theorem allowed_rev {n : ℕ} (a j : Fin n) : j.rev∈allowed a ↔j∈allowed a := by
  rw [allowed_nat,allowed_nat,Fin.val_rev]; have :=j.isLt;have :=a.isLt;omega

private theorem natural_entry {n : ℕ} (a j : Fin n) : (columns n a.val).testBit j.val=true ↔ j∈allowed a := by
  rw [bit_columns (by have :=a.isLt;omega),allowed_nat]; simp [j.isLt]

theorem left {n : ℕ} (a c : Fin n) (A : Finset ℕ) (pos : ∀ b∈A,0< b) (b : ℕ) :
    b∈entries true a c A ↔ b∈A ∧ (columns n a.val).testBit (n-1-c.val+b)=true := by
  constructor
  · intro h; obtain ⟨j,hj,rfl⟩:=mem_image.mp h
    obtain ⟨ok,less,leg⟩:=mem_filter.mp hj;change j< c at less
    have ar : j.rev.val=n-1-c.val+gap j c := by rw [Fin.val_rev];unfold gap; have :=j.isLt;have :=c.isLt;change _< _ at less;omega
    exact ⟨leg,ar ▸ (natural_entry a j.rev).mpr ((allowed_rev a j).mpr ok)⟩
  · rintro ⟨hb,on⟩;have bp:=pos b hb
    have f:=c.isLt
    have lim:=(bit_columns (by omega) a.val _).mp on
    let j:Fin n:=⟨c.val-b,by omega⟩
    have less : j< c := by change c.val-b< c.val;omega
    have ar : j.rev.val=n-1-c.val+b := by simp only [j,Fin.val_rev];omega
    have leg : gap j c=b := by simp only [gap,j];omega
    have ok : j∈allowed a := (allowed_rev a j).mp ((natural_entry a j.rev).mp (ar.symm ▸ on))
    exact mem_image.mpr ⟨j,mem_filter.mpr ⟨ok,less,leg ▸ hb⟩,leg⟩

theorem right {n : ℕ} (a c : Fin n) (A : Finset ℕ) (pos : ∀ b∈A,0< b) (b : ℕ) :
    b∈entries false a c A ↔ b∈A ∧ (columns n a.val).testBit (c.val+b)=true := by
  constructor
  · intro h; obtain ⟨j,hj,rfl⟩:=mem_image.mp h
    obtain ⟨ok,less,leg⟩:=mem_filter.mp hj;change c< j at less
    have ar : j.val=c.val+gap j c := by unfold gap;change _< _ at less;omega
    exact ⟨leg,ar ▸ (natural_entry a j).mpr ok⟩
  · rintro ⟨hb,on⟩;have bp:=pos b hb
    have lim:=(bit_columns (by have :=c.isLt;omega) a.val _).mp on
    let j:Fin n:=⟨c.val+b,lim.1⟩
    have less : c< j := by change c.val< c.val+b;omega
    have leg : gap j c=b := by simp only [gap,j];omega
    have ok : j∈allowed a := (natural_entry a j).mp on
    exact mem_image.mpr ⟨j,mem_filter.mpr ⟨ok,less,leg ▸ hb⟩,leg⟩

def costs (table n a base g c : ℕ) : ℕ :=
  let keep:=masked base (diff a c)
  let legal:=columns n a
  let l:=legal >>> (n-1-c)
  let r:=legal >>> c
  let cap:=2*((n-g+1)/2)-1
  (pop table 8 (keep &&& (l|||r))-cap)+(pop table 8 (keep &&& (l&&&r))-cap)

end H2MidUnionMasks
end

noncomputable section
end

noncomputable section
namespace H2MidCondFast
open Finset OMAHalfTurnPrice H2LongRows H2IntervalReplay H2MidPackReplay H2MidPackFast H2MidCondReplay

def coeff (n m a i : ℕ) : ℤ := ((m >>> (8*(a*n+i))) % 256 : ℕ)-(128:ℤ)

def rowBound (n a : ℕ) (m pre : Array ℕ) (u v : ℕ) : Bool :=
  every n fun g=> every n fun c=> !compat n a g c ||
    decide (coeff n u a g+coeff n v a c ≤ (cost n a m pre g c:ℤ)+cost n a m pre (n-1-g) (n-1-c))

def rowTotal (n a u : ℕ) : ℤ := ((List.range n).map (coeff n u a)).sum

def surplus (n a u v : ℕ) : Bool := decide (2*((3*(n-2-n%2):ℕ):ℤ)< rowTotal n a u+rowTotal n a v)

private theorem at_index {n : ℕ} {f : ℕ→Bool} (h : every n f=true) (i : Fin n) : f i.val=true :=
  List.all_eq_true.mp h i.val (List.mem_range.mpr i.isLt)

theorem at_allowed {n : ℕ} {f : ℕ→Bool} (h : every n (fun a => (2*a==n-1) || f a)=true)
    (a : Fin n) (ok : 2*a.val≠n-1) : f a.val=true := by
  have v:=at_index h a
  simpa [ok] using v

end H2MidCondFast
end

noncomputable section
namespace H2MidUnionFast
open Finset OMAHalfTurnPrice H2LongRows H2MidRow H2MidUnion H2MidPop H2MidPackReplay H2MidCondReplay H2MidCondFast H2IntervalReplay H2MidPackFast

def bound (n a table : ℕ) (m : Array ℕ) (u v : ℕ) := every n fun g=> every n fun c=>
  !compat n a g c || decide (coeff n u a g+coeff n v a c≤
    (H2MidUnionMasks.costs table n a (bits m g) g c:ℤ)+H2MidUnionMasks.costs table n a (bits m (n-1-g)) (n-1-g) (n-1-c))

private theorem at_index {n : ℕ} {f : ℕ→Bool} (h : every n f=true) (i : Fin n) : f i.val=true :=
  List.all_eq_true.mp h i.val (List.mem_range.mpr i.isLt)

private theorem total_coeff (n a u : ℕ) : rowTotal n a u=∑ k : Fin n,coeff n u a k.val := by
  have h (j : ℕ) : ((List.range j).map (coeff n u a)).sum=∑ k∈range j,coeff n u a k := by
    induction j with
    | zero=> simp
    | succ j ih=> simp [List.range_succ,sum_range_succ,ih]
  unfold rowTotal;rw [h];symm;apply sum_bij (fun i _=> i.val)
  · intro i _;exact mem_range.mpr i.isLt
  · intro i hi j hj eq;exact Fin.ext eq
  · intro k hk;exact ⟨⟨k,mem_range.mp hk⟩,mem_univ _,rfl⟩
  · intro i _;rfl

end H2MidUnionFast
end

noncomputable section
namespace H2MidPool
open Finset OMAHalfTurnPrice H2LongRows H2IntervalCertificate H2MidRow

def gross {n : ℕ} (a c : Fin n) (B : Finset ℕ) : ℕ :=
  (side true a c B).card+(side false a c B).card

def oldLegs {n : ℕ} (p : Equiv.Perm (Fin n)) (B : Fin n → Finset ℕ) (g : Fin n) :=
  (B g).filter (fun b => ((g.val^2+b^2:ℕ):ℤ)∈colors p)

def spectrum {n : ℕ} (p : Equiv.Perm (Fin n)) (B : Fin n → Finset ℕ) : Finset ℕ :=
  univ.biUnion (fun g => (oldLegs p B g).image (fun b=> g.val^2+b^2))

def loss {n : ℕ} [NeZero n] (p : Equiv.Perm (Fin n)) (B : Fin n → Finset ℕ) : ℕ :=
  ∑ g,gross (p 0) (p g) (oldLegs p B g)

def Separated {n : ℕ} (B : Fin n → Finset ℕ) : Prop :=
  ∀ (g k : Fin n) (b c : ℕ), b∈B g → c∈B k → g.val^2+b^2=k.val^2+c^2 → g=k

theorem spectrum_mem {n : ℕ} {p : Equiv.Perm (Fin n)} {B : Fin n → Finset ℕ} {d : ℕ}
    (hd : d∈spectrum p B) : ∃ g, ∃ b∈B g, ((d:ℕ):ℤ)∈colors p ∧ g.val^2+b^2=d := by
  obtain ⟨g,_,hb⟩:=mem_biUnion.mp hd
  obtain ⟨b,old,rfl⟩:=mem_image.mp hb
  exact ⟨g,b,(mem_filter.mp old).1,(mem_filter.mp old).2,rfl⟩

theorem spectrum_card {n : ℕ} (p : Equiv.Perm (Fin n)) (B : Fin n → Finset ℕ) (sep : Separated B) :
    (spectrum p B).card=∑ g,(oldLegs p B g).card := by
  classical
  have dis : (↑(univ : Finset (Fin n)):Set (Fin n)).PairwiseDisjoint
      (fun g=>(oldLegs p B g).image (fun b=> g.val^2+b^2)) := by
    intro g hg k hk ne;apply disjoint_left.mpr
    intro x ix jx;obtain ⟨b,hb,rfl⟩:=mem_image.mp ix;obtain ⟨c,hc,eq⟩:=mem_image.mp jx
    exact ne (sep g k b c (mem_filter.mp hb).1 (mem_filter.mp hc).1 eq.symm)
  rw [spectrum,card_biUnion dis];apply sum_congr rfl
  intro g _;apply card_image_of_injective;intro b c eq
  have sq:b^2=c^2:=Nat.add_left_cancel eq;nlinarith only [sq,Nat.zero_le b,Nat.zero_le c]

private theorem side_old {n : ℕ} (l : Bool) (a c : Fin n) (O : Finset ℕ) :
    (side l a c O).card ≤ O.card := by
  apply card_le_card_of_injOn (fun j => gap j c)
  · exact fun j hj => (mem_filter.mp hj).2.2
  · intro i hi j hj eq
    have h := (mem_filter.mp hi).2.1
    have h' := (mem_filter.mp hj).2.1
    apply Fin.ext
    change gap i c=gap j c at eq
    unfold gap at eq
    cases l <;> simp only [Bool.false_eq_true,if_false,if_true] at h h' <;>
      change _ < _ at h h' <;> omega

private theorem split_side {n : ℕ} (l : Bool) (a c : Fin n) (B O : Finset ℕ) :
    (side l a c B).card ≤ (side l a c (B\O)).card + (side l a c O).card := by
  have sub : side l a c B ⊆ side l a c (B\O) ∪ side l a c O := by
    intro j hj;obtain ⟨ok,dir,b⟩:=mem_filter.mp hj
    by_cases present : gap j c∈O
    · exact mem_union_right _ (mem_filter.mpr ⟨ok,dir,present⟩)
    · exact mem_union_left _ (mem_filter.mpr ⟨ok,dir,mem_sdiff.mpr ⟨b,present⟩⟩)
  exact (card_le_card sub).trans (card_union_le _ _)

theorem loss_le {n : ℕ} [NeZero n] (p : Equiv.Perm (Fin n)) (B : Fin n → Finset ℕ) (sep : Separated B) :
    loss p B≤2*(spectrum p B).card := by
  rw [spectrum_card p B sep,two_mul,←sum_add_distrib]
  apply sum_le_sum;intro g _
  exact Nat.add_le_add (side_old true _ _ _) (side_old false _ _ _)

private theorem view_zero {n : ℕ} [NeZero n] (p : Equiv.Perm (Fin n)) (y g : Fin n) :
    view p 0 y g = ((g.val^2 + gap (p y) (p g)^2 : ℕ) : ℤ) := by
  have sq (a b : Fin n) : ((a : ℤ)-b)^2 = (gap a b : ℤ)^2 := by
    by_cases ab : a.val ≤ b.val
    · have e : (gap a b : ℤ) = (b : ℤ)-a := by unfold gap; omega
      rw [e]; ring
    · have e : (gap a b : ℤ) = (a : ℤ)-b := by unfold gap; omega
      rw [e]
  simp only [view,Fin.val_zero,Nat.cast_zero,zero_sub,even_two.neg_pow,sq,
    Nat.cast_add,Nat.cast_pow]

theorem trials_of_loss {n : ℕ} [NeZero n] (hn : 3< n) (p : Equiv.Perm (Fin n))
    (turn : Fin.revPerm*p*Fin.revPerm=p) (B : Fin n → Finset ℕ)
    (legs : ∀ g, ∀ b∈B g, 0< b ∧ b≤ g.val) (sep : Separated B)
    (enough : 3*(allowed (p 0)).card+loss p B < ∑ g, gross (p 0) (p g) (B g)) :
    ∃ x : Fin n, ∃ s : Finset (Fin n), (∀ y ∈ s, legal x y) ∧
      3*s.card < ∑ y ∈ s, (colors (p * Equiv.swap x y) \ colors p).card := by
  classical
  let a:=p 0
  let O (g : Fin n):=oldLegs p B g
  let F (g : Fin n):=B g \ O g
  let J (g : Fin n):=side true a (p g) (F g) ∪ side false a (p g) (F g)
  let G (g : Fin n):=(J g).image p.symm
  let T:=(allowed a).image p.symm
  have reverse (i : Fin n) : p i.rev=(p i).rev := by
    have h:=DFunLike.congr_fun turn i.rev
    change (p i.rev.rev).rev = p i.rev at h
    simpa only [Fin.rev_rev] using h.symm
  have member (g : Fin n) {j : Fin n} (hj : j∈J g) :
      j∈allowed a ∧ gap j (p g)∈F g := by
    rcases mem_union.mp hj with h|h <;>
      exact ⟨(mem_filter.mp h).1,(mem_filter.mp h).2.2⟩
  have facts (g y : Fin n) (hy : y∈G g) : gap (p y) (p g)∈F g := by
    obtain ⟨j,hj,rfl⟩:=mem_image.mp hy
    simpa only [Equiv.apply_symm_apply] using (member g hj).2
  have count (g : Fin n) : gross a (p g) (B g)≤(G g).card+gross a (p g) (O g) := by
    have l:=split_side true a (p g) (B g) (O g)
    have r:=split_side false a (p g) (B g) (O g)
    have dis : Disjoint (side true a (p g) (F g)) (side false a (p g) (F g)) := by
      apply disjoint_left.mpr
      intro j x y
      exact (show j< p g from (mem_filter.mp x).2.1).not_gt
        (show p g< j from (mem_filter.mp y).2.1)
    have eq : (G g).card=(side true a (p g) (F g)).card+(side false a (p g) (F g)).card := by
      unfold G J
      rw [card_image_of_injective _ p.symm.injective,card_union_of_disjoint dis]
    rw [eq];dsimp [F,gross];omega
  apply interval_trials p 0 univ T G
  · intro g _ y hy
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hy
    exact mem_image.mpr ⟨j,(member g hj).1,rfl⟩
  · intro y hy
    obtain ⟨j,hj,eq⟩ := mem_image.mp hy
    have py : p y=j := by rw [←eq,Equiv.apply_symm_apply]
    obtain ⟨diff,opp,mid⟩ := (mem_filter.mp hj).2
    apply legal_of_exclusions
    · intro z
      have v:=congrArg Fin.val z
      simp only [Fin.val_rev,Fin.val_zero] at v; omega
    · intro z
      apply mid
      rw [←py,←reverse,z]
    · intro z
      exact diff (by rw [←py,←z])
    · intro z
      apply opp
      rw [←py,z,reverse]
  · intro g _ y hy
    obtain ⟨inB,absent⟩:=mem_sdiff.mp (facts g y hy)
    have b:=legs g _ inB
    refine ⟨?_,?_,?_⟩
    · intro eq; subst g; simp at b; omega
    · intro eq; subst y; simp [gap] at b
    · rw [view_zero]
      exact fun old => absent (mem_filter.mpr ⟨inB,old⟩)
  · intro y _ g _ k _ gy ky eq
    have bg:=(mem_sdiff.mp (facts g y gy)).1
    have bk:=(mem_sdiff.mp (facts k y ky)).1
    have gs:=legs g _ bg
    have ks:=legs k _ bk
    rw [view_zero,view_zero] at eq
    have e : k.val^2+gap (p y) (p k)^2=g.val^2+gap (p y) (p g)^2 := by exact_mod_cast eq.symm
    exact sep g k _ _ bg bk e.symm
  · have sz : T.card=(allowed a).card := card_image_of_injective _ p.symm.injective
    rw [sz]
    have h:=sum_le_sum (s:=univ) (fun g _ => count g)
    rw [sum_add_distrib] at h
    change (∑ g,gross a (p g) (B g)) ≤ (∑ g,(G g).card)+loss p B at h
    change 3*(allowed a).card+loss p B < ∑ g,gross a (p g) (B g) at enough
    omega

end H2MidPool
end

noncomputable section
namespace H2MidPoolCorner
open Finset OMAHalfTurnPrice H2LongRows H2MidRow H2MidPool

private theorem side_bound {n : ℕ} (l : Bool) (a c : Fin n) (B : Finset ℕ) : (side l a c B).card≤ B.card := by
  apply card_le_card_of_injOn (fun j=> gap j c)
  · intro j hj;exact (mem_filter.mp hj).2.2
  · intro i hi j hj eq
    have h:=(mem_filter.mp hi).2.1;have k:=(mem_filter.mp hj).2.1
    apply Fin.ext;change gap i c=gap j c at eq;unfold gap at eq
    cases l <;> simp only [Bool.false_eq_true,if_false,if_true] at h k <;> change _ < _ at h k <;> omega

private theorem gross_bound {n : ℕ} (a c : Fin n) (B : Finset ℕ) : gross a c B≤2*B.card := by
  rw [two_mul];exact Nat.add_le_add (side_bound true _ _ _) (side_bound false _ _ _)

private theorem singleton_bound {n : ℕ} (a c : Fin n) : gross a c {gap a c}≤1 := by
  have excluded (j : Fin n) {l : Bool} (h : j∈side l a c {gap a c}) : j≠a :=
    (mem_filter.mp (mem_filter.mp h).1).2.1
  have same (j : Fin n) {l : Bool} (h : j∈side l a c {gap a c}) : gap j c=gap a c :=
    mem_singleton.mp (mem_filter.mp h).2.2
  by_cases lower : a.val≤ c.val
  · have none : side true a c {gap a c}=∅ := by
      apply eq_empty_iff_forall_notMem.mpr;intro j h
      have dir : j< c := (mem_filter.mp h).2.1
      have eq:=same j h;apply excluded j h;apply Fin.ext
      unfold gap at eq;change _ < _ at dir;omega
    unfold gross;rw [none,card_empty,Nat.zero_add]
    simpa only [card_singleton] using side_bound false a c {gap a c}
  · have none : side false a c {gap a c}=∅ := by
      apply eq_empty_iff_forall_notMem.mpr;intro j h
      have dir : c< j := (mem_filter.mp h).2.1
      have eq:=same j h;apply excluded j h;apply Fin.ext
      unfold gap at eq;change _ < _ at dir;omega
    unfold gross;rw [none,card_empty,Nat.add_zero]
    simpa only [card_singleton] using side_bound true a c {gap a c}

private theorem pin_bound {n : ℕ} (a c : Fin n) (O : Finset ℕ) (pin : gap a c∈O) : gross a c O+1≤2*O.card := by
  let b:=gap a c
  have split (l:Bool) : (side l a c O).card ≤ (side l a c (O.erase b)).card+(side l a c {b}).card := by
    have sub : side l a c O⊆side l a c (O.erase b)∪side l a c {b} := by
      intro j hj;obtain ⟨ok,dir,z⟩:=mem_filter.mp hj
      by_cases e : gap j c=b
      · exact mem_union_right _ (mem_filter.mpr ⟨ok,dir,mem_singleton.mpr e⟩)
      · exact mem_union_left _ (mem_filter.mpr ⟨ok,dir,mem_erase.mpr ⟨e,z⟩⟩)
    exact (card_le_card sub).trans (card_union_le _ _)
  have u:=split true;have v:=split false;have first:=gross_bound a c (O.erase b);have second:=singleton_bound a c
  change gross a c {b}≤1 at second
  have sz:=card_erase_of_mem pin;change (O.erase b).card=O.card-1 at sz
  have pos:=card_pos.mpr (show O.Nonempty from ⟨_,pin⟩)
  dsimp [gross] at first second ⊢;omega

def corner {n : ℕ} [NeZero n] (p : Equiv.Perm (Fin n)) : ℕ :=
  (0:Fin n).rev.val^2+gap (p 0) (p (0:Fin n).rev)^2

theorem loss_plus_one {n : ℕ} [NeZero n] (p : Equiv.Perm (Fin n)) (B : Fin n→Finset ℕ)
    (sep : Separated B) (K : ℕ)
    (canonical : ∀ (g : Fin n) (b : ℕ), b∈B g → g.val^2+b^2=corner p → g=(0:Fin n).rev)
    (cap : (insert (corner p) (spectrum p B)).card≤ K) : loss p B+1≤2*K := by
  classical
  by_cases h : corner p∈spectrum p B
  · rw [insert_eq_of_mem h] at cap
    let k:Fin n:=(0:Fin n).rev
    let b0:=gap (p 0) (p k)
    obtain ⟨g,b,hb,used,eq⟩:=spectrum_mem h
    have eg : g=k:=canonical _ _ hb eq;subst g
    change k.val^2+b^2=k.val^2+b0^2 at eq
    have sq : b^2=b0^2:=Nat.add_left_cancel eq
    have eb : b=b0:=by nlinarith only [sq,Nat.zero_le b,Nat.zero_le b0]
    subst b
    have pinned : b0∈oldLegs p B k := mem_filter.mpr ⟨hb,used⟩
    have cut:=pin_bound (p 0) (p k) (oldLegs p B k) pinned
    let f(g:Fin n):=gross (p 0) (p g) (oldLegs p B g)
    let t(g:Fin n):=(oldLegs p B g).card
    have rest:=sum_le_sum (s:=(univ:Finset (Fin n)).erase k) (fun g _=> gross_bound (p 0) (p g) (oldLegs p B g))
    change (∑ g∈univ.erase k,f g)≤∑ g∈univ.erase k,2*t g at rest
    simp only [two_mul,sum_add_distrib] at rest
    have cf:=sum_erase_add univ f (mem_univ k)
    have ct:=sum_erase_add univ t (mem_univ k)
    rw [spectrum_card p B sep] at cap
    change (∑ g,t g)≤ K at cap;change f k+1≤2*t k at cut
    change (∑ g,f g)+1≤2*K;omega
  · rw [card_insert_of_notMem h] at cap
    have u:=loss_le p B sep;omega

end H2MidPoolCorner
end

noncomputable section
namespace H2PoolOld
open Finset OMAHalfTurnPrice

def dist {n : ℕ} (p : Equiv.Perm (Fin n)) (i j : Fin n) : ℕ :=
  gap i j ^ 2 + gap (p i) (p j) ^ 2

def rowColors {n : ℕ} (p : Equiv.Perm (Fin n)) (g : ℕ) : Finset ℕ :=
  ((edges n).filter fun e => gap e.1 e.2 = g).image fun e => dist p e.1 e.2

/-- The labels on actual edges with at least one long leg. Column gaps are
    row gaps of the transposed permutation. -/
def pool {n : ℕ} (p : Equiv.Perm (Fin n)) (T : ℕ) : Finset ℕ :=
  ((range n).filter fun g => T ≤ g).biUnion fun g =>
    rowColors p g ∪ rowColors p.symm g

def capacity (n T : ℕ) : ℕ :=
  ∑ g ∈ (range n).filter (fun g => T ≤ g), 2 * ((n-g+1)/2)

private theorem gap_swap {n : ℕ} (i j : Fin n) : gap j i = gap i j := by
  unfold gap
  omega

private theorem gap_mirror {n : ℕ} (i j : Fin n) : gap j.rev i.rev = gap i j := by
  have hi := i.isLt
  have hj := j.isLt
  unfold gap
  rw [Fin.val_rev, Fin.val_rev]
  omega

private theorem gap_range {n : ℕ} (i j : Fin n) (ne : i ≠ j) :
    0 < gap i j ∧ gap i j < n := by
  have hi := i.isLt
  have hj := j.isLt
  have h : i.val ≠ j.val := fun eq => ne (Fin.ext eq)
  unfold gap
  omega

private theorem commutes {n : ℕ} {p : Equiv.Perm (Fin n)}
    (turn : Fin.revPerm*p*Fin.revPerm=p) (i : Fin n) : p i.rev=(p i).rev := by
  have h := DFunLike.congr_fun turn i.rev
  change (p i.rev.rev).rev = p i.rev at h
  simpa only [Fin.rev_rev] using h.symm

private theorem row_cap {n : ℕ} (p : Equiv.Perm (Fin n))
    (mirror : ∀ i, p i.rev=(p i).rev) (g : ℕ) :
    (rowColors p g).card ≤ (n-g+1)/2 := by
  let reps := ((edges n).filter fun e => gap e.1 e.2=g ∧ e.1.val<(n-g+1)/2)
  have cover : rowColors p g ⊆ reps.image (fun e => dist p e.1 e.2) := by
    intro q hq
    obtain ⟨⟨i,j⟩,h,rfl⟩ := mem_image.mp hq
    obtain ⟨he,hh⟩ := mem_filter.mp h
    have ij : i< j := (mem_filter.mp he).2
    change gap i j = g at hh
    by_cases early : i.val < (n-g+1)/2
    · exact mem_image.mpr ⟨(i,j),mem_filter.mpr ⟨he,hh,early⟩,rfl⟩
    · have late : j.rev.val < (n-g+1)/2 := by
        have hi := i.isLt
        have hj := j.isLt
        change i.val< j.val at ij
        unfold gap at hh
        rw [Fin.val_rev]
        omega
      refine mem_image.mpr ⟨(j.rev,i.rev),mem_filter.mpr ⟨?_,(gap_mirror i j).trans hh,late⟩,?_⟩
      · exact mem_filter.mpr ⟨mem_univ _,Fin.rev_lt_rev.mpr ij⟩
      · simp only [dist,mirror,gap_mirror]
  have count : reps.card ≤ (range ((n-g+1)/2)).card := by
    apply card_le_card_of_injOn (fun e : Edge n => e.1.val)
    · intro e he
      exact mem_range.mpr (mem_filter.mp he).2.2
    · rintro ⟨i,j⟩ hi ⟨k,l⟩ hk h
      have ij : i< j := (mem_filter.mp (mem_filter.mp hi).1).2
      have kl : k< l := (mem_filter.mp (mem_filter.mp hk).1).2
      have g1 : gap i j=g := (mem_filter.mp hi).2.1
      have g2 : gap k l=g := (mem_filter.mp hk).2.1
      change i.val=k.val at h
      change i.val< j.val at ij
      change k.val< l.val at kl
      unfold gap at g1 g2
      have second : j.val = l.val := by omega
      exact Prod.ext (Fin.ext h) (Fin.ext second)
  exact (card_le_card cover).trans (card_image_le.trans (count.trans_eq (card_range _)))

/-- At row gap g, at most one representative of each half-turn pair is needed. -/
theorem row_bound {n : ℕ} (p : Equiv.Perm (Fin n)) (turn : Fin.revPerm*p*Fin.revPerm=p) (g : ℕ) :
    (rowColors p g).card ≤ (n-g+1)/2 :=
  row_cap p (commutes turn) g

theorem col_bound {n : ℕ} (p : Equiv.Perm (Fin n)) (turn : Fin.revPerm*p*Fin.revPerm=p) (g : ℕ) :
    (rowColors p.symm g).card ≤ (n-g+1)/2 := by
  apply row_cap
  intro i
  apply p.injective
  rw [p.apply_symm_apply, commutes turn, p.apply_symm_apply]

theorem pool_card {n : ℕ} (p : Equiv.Perm (Fin n)) (turn : Fin.revPerm*p*Fin.revPerm=p) (T : ℕ) :
    (pool p T).card ≤ capacity n T := by
  apply card_biUnion_le.trans
  apply sum_le_sum
  intro g _
  exact (card_union_le _ _).trans (by
    have h := row_bound p turn g
    have h' := col_bound p turn g
    omega)

private theorem row_mem {n : ℕ} (p : Equiv.Perm (Fin n)) (i j : Fin n) (ne : i ≠ j) :
    dist p i j ∈ rowColors p (gap i j) := by
  rcases lt_or_gt_of_ne ne with h | h
  · exact mem_image.mpr ⟨(i,j),mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,h⟩,rfl⟩,rfl⟩
  · refine mem_image.mpr ⟨(j,i),mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,h⟩,gap_swap i j⟩,?_⟩
    simp only [dist,gap_swap i j,gap_swap (p i) (p j)]

/-- One actual long representation suffices, including when the same color
    has another representation with two short legs. -/
theorem edge_mem {n T : ℕ} (p : Equiv.Perm (Fin n)) (i j : Fin n) (ij : i ≠ j)
    (wide : T ≤ gap i j ∨ T ≤ gap (p i) (p j)) : dist p i j ∈ pool p T := by
  rcases wide with r | c
  · exact mem_biUnion.mpr ⟨gap i j,mem_filter.mpr ⟨mem_range.mpr (gap_range i j ij).2,r⟩,
      mem_union_left _ (row_mem p i j ij)⟩
  · have ne := p.injective.ne ij
    refine mem_biUnion.mpr ⟨gap (p i) (p j),mem_filter.mpr ⟨mem_range.mpr (gap_range _ _ ne).2,c⟩,
      mem_union_right _ ?_⟩
    have e : dist p.symm (p i) (p j)=dist p i j := by simp [dist, Nat.add_comm]
    exact e ▸ row_mem p.symm (p i) (p j) ne

theorem selected_subset_pool {n T : ℕ} (p : Equiv.Perm (Fin n)) (D : Finset ℕ)
    (old : ∀ d ∈ D, (d : ℤ) ∈ OMAHalfTurnPrice.colors p)
    (wide : ∀ d ∈ D, ∀ r s : ℕ, 0 < r → r < n → 0 < s → s < n →
      r ^ 2 + s ^ 2 = d → T ≤ r ∨ T ≤ s) :
    D ⊆ pool p T := by
  intro d hd
  obtain ⟨⟨i,j⟩,he,eq⟩ := mem_image.mp (old d hd)
  have ij : i< j := (mem_filter.mp he).2
  have hr := gap_range i j ij.ne
  have hc := gap_range (p i) (p j) (p.injective.ne ij.ne)
  rw [label_eq] at eq
  have same : dist p i j=d := by exact_mod_cast eq
  exact same ▸ edge_mem p i j ij.ne (wide d hd _ _ hr.1 hr.2 hc.1 hc.2 same)

theorem bound {n T : ℕ} (p : Equiv.Perm (Fin n)) (turn : Fin.revPerm*p*Fin.revPerm=p)
    (D : Finset ℕ) (old : ∀ d ∈ D, (d : ℤ) ∈ OMAHalfTurnPrice.colors p)
    (wide : ∀ d ∈ D, ∀ r s : ℕ, 0 < r → r < n → 0 < s → s < n →
      r ^ 2 + s ^ 2 = d → T ≤ r ∨ T ≤ s) :
    D.card ≤ capacity n T :=
  (card_le_card (selected_subset_pool p D old wide)).trans (pool_card p turn T)

end H2PoolOld
end

noncomputable section
namespace H2MidPool
open Finset OMAHalfTurnPrice H2LongRows H2MidRow H2MidPoolCorner

def Wide {n : ℕ} (T : ℕ) (B : Fin n → Finset ℕ) : Prop :=
  ∀ (g : Fin n) (b : ℕ), b ∈ B g → ∀ (r s : ℕ), 0 < r → r < n → 0 < s → s < n →
    r^2+s^2=g.val^2+b^2 → T ≤ r ∨ T ≤ s

theorem in_pool {n : ℕ} (p : Equiv.Perm (Fin n)) (T : ℕ) (B : Fin n→Finset ℕ) (large : Wide T B) :
    spectrum p B⊆H2PoolOld.pool p T := by
  apply H2PoolOld.selected_subset_pool p (spectrum p B)
  · intro d hd;obtain ⟨g,b,hb,old,eq⟩:=spectrum_mem hd;exact old
  · intro d hd r s rp rn sp sn eq
    obtain ⟨g,b,hb,old,e⟩:=spectrum_mem hd
    exact large g b hb r s rp rn sp sn (eq.trans e.symm)

theorem corner_pool {n : ℕ} [NeZero n] (hn : 3< n) (p : Equiv.Perm (Fin n)) (T : ℕ) (inside : T≤ n-1) :
    corner p∈H2PoolOld.pool p T := by
  let k:Fin n:=(0:Fin n).rev
  have kval : k.val=n-1 := by simp [k,Fin.val_rev]
  have length : gap (0:Fin n) k=k.val := by simp [gap]
  have ne : (0:Fin n)≠k := by intro h;have v:=congrArg Fin.val h;change 0=k.val at v;omega
  have long : T≤ gap (0:Fin n) k ∨ T≤ gap (p 0) (p k) := Or.inl (by rw [length,kval];exact inside)
  have h:=H2PoolOld.edge_mem p (0:Fin n) k ne long
  change gap (0:Fin n) k^2+gap (p 0) (p k)^2∈H2PoolOld.pool p T at h
  rw [length] at h;exact h

theorem trials {n : ℕ} [NeZero n] (hn : 3< n) (p : Equiv.Perm (Fin n))
    (turn : Fin.revPerm*p*Fin.revPerm=p) (T : ℕ) (B : Fin n → Finset ℕ)
    (legs : ∀ g, ∀ b∈B g, 0< b ∧ b≤ g.val) (sep : Separated B) (large : Wide T B)
    (enough : 3*(allowed (p 0)).card+2*H2PoolOld.capacity n T < ∑ g,gross (p 0) (p g) (B g)) :
    ∃ x : Fin n, ∃ s : Finset (Fin n), (∀ y∈s, legal x y) ∧
      3*s.card < ∑ y∈s,(colors (p*Equiv.swap x y) \ colors p).card := by
  have subset:=in_pool p T B large
  have cap:=(card_le_card subset).trans (H2PoolOld.pool_card p turn T)
  have bound:=loss_le p B sep
  exact trials_of_loss hn p turn B legs sep (by omega)

theorem trials_corner {n : ℕ} [NeZero n] (hn : 3< n) (p : Equiv.Perm (Fin n))
    (turn : Fin.revPerm*p*Fin.revPerm=p) (T : ℕ) (inside : T≤ n-1) (B : Fin n → Finset ℕ)
    (legs : ∀ g, ∀ b∈B g, 0< b ∧ b≤ g.val) (sep : Separated B) (large : Wide T B)
    (canonical : ∀ (g : Fin n) (b : ℕ), b∈B g → g.val^2+b^2=corner p → g=(0:Fin n).rev)
    (enough : 3*(allowed (p 0)).card+2*H2PoolOld.capacity n T ≤ ∑ g,gross (p 0) (p g) (B g)) :
    ∃ x : Fin n, ∃ s : Finset (Fin n), (∀ y∈s, legal x y) ∧
      3*s.card < ∑ y∈s,(colors (p*Equiv.swap x y) \ colors p).card := by
  have subset:=insert_subset (corner_pool hn p T inside) (in_pool p T B large)
  have cap:=(card_le_card subset).trans (H2PoolOld.pool_card p turn T)
  have bound:=loss_plus_one p B sep _ canonical cap
  exact trials_of_loss hn p turn B legs sep (by omega)

end H2MidPool
end

noncomputable section
namespace H2PoolOwner
open Finset H2IntervalReplay H2MidPackReplay H2MidPackFast

def owner (table d : ℕ) : ℕ := (table >>> (6*d)) % 64

def legsOK (n table : ℕ) (m : Array ℕ) : Bool :=
  every n fun g => every 64 fun b => !(bits m g).testBit b ||
    decide (0< b ∧ b≤ g ∧ owner table (g^2+b^2)=g+1)

def shortOK (T table : ℕ) : Bool :=
  every T fun r => every T fun s => r==0 || s==0 || owner table (r^2+s^2)==0

def edgeOK (n table : ℕ) : Bool :=
  every n fun i => i==0 || owner table ((n-1)^2+i^2)==0 || owner table ((n-1)^2+i^2)==n

private theorem within {n : ℕ} {f : ℕ→Bool} (h : every n f=true) (i : Fin n) : f i.val=true :=
  List.all_eq_true.mp h i.val (List.mem_range.mpr i.isLt)

theorem label {n table : ℕ} {m : Array ℕ} (ok : legsOK n table m=true)
    (g : Fin n) (b : ℕ) (inB : b∈lengths 64 (bits m g.val)) :
    0< b ∧ b≤ g.val ∧ owner table (g.val^2+b^2)=g.val+1 := by
  obtain ⟨inside,on⟩ := mem_filter.mp inB
  rw [H2MidPop.bit_compat] at on
  have h := within (within ok g) (⟨b,mem_range.mp inside⟩ : Fin 64)
  simpa only [on,Bool.not_true,Bool.false_or,decide_eq_true_eq] using h

theorem wide {T n table : ℕ} {m : Array ℕ} (ok : legsOK n table m=true)
    (safe : shortOK T table=true) (g : Fin n) (b : ℕ) (inB : b∈lengths 64 (bits m g.val))
    (r s : ℕ) (rp : 0 < r) (sp : 0 < s) (eq : r ^ 2 + s ^ 2 = g.val ^ 2 + b ^ 2) :
    T ≤ r ∨ T ≤ s := by
  by_contra contrary
  have hr : r < T := by omega
  have hs : s < T := by omega
  have check := within (within safe (⟨r,hr⟩:Fin T)) (⟨s,hs⟩:Fin T)
  have no : owner table (r^2+s^2)=0 := by
    simpa [Nat.ne_of_gt rp,Nat.ne_of_gt sp] using check
  rw [eq,(label ok g b inB).2.2] at no
  omega

theorem edge {n table : ℕ} {m : Array ℕ} (ok : legsOK n table m=true)
    (chk : edgeOK n table=true) (g : Fin n) (b : ℕ) (inB : b∈lengths 64 (bits m g.val))
    (i : ℕ) (pos : 0 < i) (hi : i < n) (eq : g.val ^ 2 + b ^ 2 = (n-1)^2 + i^2) :
    g.val = n-1 := by
  have h := within chk (⟨i,hi⟩:Fin n)
  have e : owner table ((n-1)^2+i^2)=0 ∨ owner table ((n-1)^2+i^2)=n := by
    simpa [Nat.ne_of_gt pos] using h
  rw [←eq,(label ok g b inB).2.2] at e
  omega

end H2PoolOwner
end

noncomputable section
namespace H2PoolWeights
open Finset OMAHalfTurnPrice H2LongRows H2MidRow H2MidPool H2IntervalReplay H2MidPackReplay

def Rep {n : ℕ} (B : Fin n→Finset ℕ) (d : ℕ) (q : Fin n × ℕ) : Prop :=
  q.2∈B q.1 ∧ q.1.val^2+q.2^2=d

noncomputable def weight {n : ℕ} [NeZero n] (p : Equiv.Perm (Fin n)) (B : Fin n→Finset ℕ) (d : ℕ) : ℕ := by
  classical
  exact if h : ∃ q,Rep B d q then gross (p 0) (p h.choose.1) {h.choose.2} else 0

theorem selected {n : ℕ} [NeZero n] (p : Equiv.Perm (Fin n)) (B : Fin n→Finset ℕ) (sep : Separated B)
    (g:Fin n) (b:ℕ) (hb:b∈B g) : weight p B (g.val^2+b^2)=gross (p 0) (p g) {b} := by
  classical
  have h : ∃ q, Rep B (g.val^2+b^2) q := ⟨(g,b),hb,rfl⟩
  have mem:=h.choose_spec.1;have eq:=h.choose_spec.2
  have fst:h.choose.1=g:=sep _ _ _ _ mem hb eq
  rw [fst] at eq
  have sq:h.choose.2^2=b^2:=Nat.add_left_cancel eq
  have snd:h.choose.2=b:=by nlinarith only [sq,Nat.zero_le h.choose.2,Nat.zero_le b]
  simp only [weight,dif_pos h,fst,snd]

private theorem same_side {n : ℕ} (l:Bool) (a c:Fin n) (B:Finset ℕ) {i j : Fin n}
    (hi:i∈side l a c B) (hj:j∈side l a c B) (eq:gap i c=gap j c) : i=j := by
  have v:=(mem_filter.mp hi).2.1;have w:=(mem_filter.mp hj).2.1
  apply Fin.ext;unfold gap at eq
  cases l <;> simp only [Bool.false_eq_true,if_false,if_true] at v w <;> change _< _ at v w <;> omega

private theorem one_side {n : ℕ} (l:Bool) (a c:Fin n) (b:ℕ) : (side l a c {b}).card≤1 := by
  apply Finset.card_le_one.mpr;intro i hi j hj
  exact same_side l a c _ hi hj ((mem_singleton.mp (mem_filter.mp hi).2.2).trans (mem_singleton.mp (mem_filter.mp hj).2.2).symm)

theorem cost_le {n : ℕ} [NeZero n] (p : Equiv.Perm (Fin n)) (B : Fin n→Finset ℕ) (d : ℕ) : weight p B d≤2 := by
  classical
  unfold weight;split
  · rename_i h
    exact Nat.add_le_add (one_side true _ _ _) (one_side false _ _ _)
  · decide

theorem pinned_gross {n : ℕ} (a c:Fin n) : gross a c {gap a c}≤1 := by
  by_cases less:a.val≤ c.val
  · have empty : side true a c {gap a c}=∅ := by
      apply eq_empty_iff_forall_notMem.mpr;intro j hit
      have dir:j< c:=(mem_filter.mp hit).2.1
      have eq:=mem_singleton.mp (mem_filter.mp hit).2.2
      apply (mem_filter.mp (mem_filter.mp hit).1).2.1;apply Fin.ext
      unfold gap at eq;change _< _ at dir;omega
    unfold gross;rw [empty,card_empty,Nat.zero_add];exact one_side false _ _ _
  · have empty : side false a c {gap a c}=∅ := by
      apply eq_empty_iff_forall_notMem.mpr;intro j hit
      have dir:c< j:=(mem_filter.mp hit).2.1
      have eq:=mem_singleton.mp (mem_filter.mp hit).2.2
      apply (mem_filter.mp (mem_filter.mp hit).1).2.1;apply Fin.ext
      unfold gap at eq;change _< _ at dir;omega
    unfold gross;rw [empty,card_empty,Nat.add_zero];exact one_side true _ _ _

private theorem side_sum {n : ℕ} (l:Bool) (a c:Fin n) (O:Finset ℕ) :
    (side l a c O).card=∑ b∈O,(side l a c {b}).card := by
  classical
  induction O using Finset.induction_on with
  | empty=> simp [side]
  | @insert b S h ih=>
    have eq : side l a c (insert b S)=side l a c {b}∪side l a c S := by
      ext j;simp only [side,mem_filter,mem_insert,mem_singleton,mem_union];tauto
    have dis : Disjoint (side l a c {b}) (side l a c S) := by
      apply disjoint_left.mpr;intro j hj hjs
      have eq:=mem_singleton.mp (mem_filter.mp hj).2.2
      exact h (eq ▸ (mem_filter.mp hjs).2.2)
    rw [eq,card_union_of_disjoint dis,ih,sum_insert h]

theorem loss_sum {n : ℕ} [NeZero n] (p : Equiv.Perm (Fin n)) (B : Fin n→Finset ℕ) (sep:Separated B) :
    loss p B=∑ d∈spectrum p B,weight p B d := by
  classical
  let F (g:Fin n):=(oldLegs p B g).image (fun b=> g.val^2+b^2)
  have dis : (↑(univ:Finset (Fin n)):Set (Fin n)).PairwiseDisjoint F := by
    intro g _ k _ ne;apply disjoint_left.mpr;intro d l r
    obtain ⟨b,hb,rfl⟩:=mem_image.mp l;obtain ⟨c,hc,eq⟩:=mem_image.mp r
    exact ne (sep _ _ _ _ (mem_filter.mp hb).1 (mem_filter.mp hc).1 eq.symm)
  change (∑ g,gross (p 0) (p g) (oldLegs p B g))=∑ d∈univ.biUnion F,weight p B d
  rw [sum_biUnion dis];apply sum_congr rfl;intro g _
  have inj (x y:ℕ) (e:g.val^2+x^2=g.val^2+y^2) : x=y := by
    have sq:x^2=y^2:=Nat.add_left_cancel e;nlinarith only [sq,Nat.zero_le x,Nat.zero_le y]
  unfold F;rw [sum_image (fun i hi j hj e=> inj i j e)]
  unfold gross;rw [side_sum,side_sum,←sum_add_distrib]
  apply sum_congr rfl;intro b hb;exact (selected p B sep g b (mem_filter.mp hb).1).symm

def savings (table T a g c : ℕ) : ℕ :=
  let b:=H2MidCondReplay.diff a c
  let owner:=H2PoolOwner.owner table (g^2+b^2)
  if T≤ g then (if owner=0 then 2 else if owner=g+1 then 1 else 0) else 0

theorem saving_correct {n : ℕ} [NeZero n] (p:Equiv.Perm (Fin n)) (m:Array ℕ) (table T : ℕ)
    (labels : H2PoolOwner.legsOK n table m=true) (g:Fin n) :
    let B : Fin n→Finset ℕ:=fun g=> lengths 64 (bits m g.val)
    savings table T (p 0).val g.val (p g).val + weight p B (H2PoolOld.dist p 0 g)≤2 := by
  classical
  let B : Fin n→Finset ℕ:=fun g=> lengths 64 (bits m g.val)
  let b:=gap (p 0) (p g)
  let d:=g.val^2+b^2
  have dz:H2PoolOld.dist p 0 g=d := by dsimp [d,b,H2PoolOld.dist];simp [gap]
  change savings table T (p 0).val g.val (p g).val+weight p B (H2PoolOld.dist p 0 g)≤2
  rw [dz];change (if T≤ g.val then (if H2PoolOwner.owner table d=0 then 2 else if H2PoolOwner.owner table d=g.val+1 then 1 else 0) else 0)+weight p B d≤2
  by_cases large:T≤ g.val
  · rw [if_pos large]
    by_cases owns:∃ q,Rep B d q
    · let q:=owns.choose;have qr : Rep B d q:=owns.choose_spec
      have e : H2PoolOwner.owner table d=q.1.val+1 := by rw [←qr.2];exact (H2PoolOwner.label labels q.1 q.2 qr.1).2.2
      rw [e,if_neg (by omega)]
      by_cases eq:q.1.val+1=g.val+1
      · rw [if_pos eq];have same:q.1=g:=Fin.ext (by omega)
        have dEq:=qr.2;rw [same] at dEq;change g.val^2+q.2^2=g.val^2+b^2 at dEq
        have sq:q.2^2=b^2:=Nat.add_left_cancel dEq
        have k:q.2=b:=by nlinarith only [sq,Nat.zero_le q.2,Nat.zero_le b]
        have w:weight p B d=gross (p 0) (p g) {b} := by
          simp only [weight,dif_pos owns];change gross (p 0) (p q.1) {q.2}=_;rw [same,k]
        rw [w];have h:=pinned_gross (p 0) (p g);change gross (p 0) (p g) {b}≤1 at h;omega
      · rw [if_neg eq,Nat.zero_add];exact cost_le p B d
    · have z:weight p B d=0 := by simp [weight,owns]
      rw [z,Nat.add_zero];split <;> try decide
      split <;> decide
  · rw [if_neg large,Nat.zero_add];exact cost_le p B d

end H2PoolWeights
end

noncomputable section
namespace H2PoolWeighted
open Finset OMAHalfTurnPrice H2PoolOld

def gaps (n T : ℕ) := (range n).filter fun g => T ≤ g

def boundary {n : ℕ} (p : Equiv.Perm (Fin n)) (g : ℕ) : ℕ :=
  if h : g < n then dist p ⟨0,by omega⟩ ⟨g,h⟩ else 0

theorem boundary_mem {n g : ℕ} (p : Equiv.Perm (Fin n)) (pos : 0 < g) (lt : g < n) :
    boundary p g ∈ rowColors p g := by
  let i : Fin n := ⟨0,by omega⟩
  let j : Fin n := ⟨g,lt⟩
  have diff : gap i j=g := by simp [gap,i,j]
  refine mem_image.mpr ⟨(i,j),mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,pos⟩,diff⟩,?_⟩
  simp only [boundary,dif_pos lt]
  rfl

private theorem weight_union (w : ℕ → ℕ) (s t : Finset ℕ) :
    (∑ d ∈ s ∪ t, w d) ≤ (∑ d ∈ s, w d) + ∑ d ∈ t, w d := by
  have h := sum_union_inter (s₁:=s) (s₂:=t) (f:=w)
  omega

private theorem weight_biUnion (w : ℕ → ℕ) (S : ℕ → Finset ℕ) (I : Finset ℕ) :
    (∑ d ∈ I.biUnion S, w d) ≤ ∑ g ∈ I, ∑ d ∈ S g, w d := by
  induction I using Finset.induction_on with
  | empty => simp
  | @insert g I hg ih =>
    rw [biUnion_insert,sum_insert hg]
    exact (weight_union w _ _).trans (Nat.add_le_add_left ih _)

private theorem marked_set (M : ℕ) (w : ℕ → ℕ) (cap : ∀ d, w d ≤ M)
    (S A : Finset ℕ) (sub : A ⊆ S) :
    (∑ d ∈ S, w d) + (∑ d ∈ A, (M - w d)) ≤ M * S.card := by
  calc
    _ ≤ (∑ d ∈ S, w d) + ∑ d ∈ S, (M - w d) :=
      Nat.add_le_add_left (sum_le_sum_of_subset sub) _
    _ = ∑ d ∈ S, (w d + (M - w d)) := sum_add_distrib.symm
    _ = ∑ _d ∈ S, M := sum_congr rfl (by intro d _; have := cap d; omega)
    _ = M * S.card := by simp [Nat.mul_comm]

private theorem distribute (M : ℕ) (f : ℕ → ℕ) (I : Finset ℕ) :
    (∑ g ∈ I, M * f g) = M * (∑ g ∈ I, f g) := by
  induction I using Finset.induction_on with
  | empty => simp
  | @insert g I hg ih => rw [sum_insert hg,sum_insert hg,ih,Nat.mul_add]

/-- Charge any number of specified distinct labels in each gap and orientation
    at their full slot price. Coincidences between different sets are allowed. -/
theorem marked {n : ℕ} (p : Equiv.Perm (Fin n)) (turn : Fin.revPerm * p * Fin.revPerm = p)
    (T M : ℕ) (w : ℕ → ℕ) (cap : ∀ d, w d ≤ M)
    (rows cols : ℕ → Finset ℕ)
    (row_sub : ∀ g ∈ gaps n T, rows g ⊆ rowColors p g)
    (col_sub : ∀ g ∈ gaps n T, cols g ⊆ rowColors p.symm g) :
    (∑ d ∈ pool p T, w d) + (∑ g ∈ gaps n T,
      ((∑ d ∈ rows g, (M - w d)) + ∑ d ∈ cols g, (M - w d))) ≤ M * capacity n T := by
  let I := gaps n T
  let R g := ∑ d ∈ rowColors p g, w d
  let C g := ∑ d ∈ rowColors p.symm g, w d
  let dr g := ∑ d ∈ rows g, (M - w d)
  let dc g := ∑ d ∈ cols g, (M - w d)
  have all : (∑ d ∈ pool p T, w d) ≤ ∑ g ∈ I, (R g + C g) := by
    exact (weight_biUnion w (fun g => rowColors p g ∪ rowColors p.symm g) I).trans
      (sum_le_sum fun g _ => weight_union w _ _)
  have local_bound (g : ℕ) (hg : g ∈ I) :
      (R g + C g) + (dr g + dc g) ≤ M * (2 * ((n-g+1)/2)) := by
    have r := (marked_set M w cap _ _ (row_sub g hg)).trans (Nat.mul_le_mul_left M (row_bound p turn g))
    have c := (marked_set M w cap _ _ (col_sub g hg)).trans (Nat.mul_le_mul_left M (col_bound p turn g))
    change R g + dr g ≤ M * ((n-g+1)/2) at r
    change C g + dc g ≤ M * ((n-g+1)/2) at c
    calc
      _ ≤ M * ((n-g+1)/2) + M * ((n-g+1)/2) := by omega
      _ = _ := by ring
  calc
    _ ≤ (∑ g ∈ I, (R g + C g)) + ∑ g ∈ I, (dr g + dc g) := Nat.add_le_add_right all _
    _ = ∑ g ∈ I, ((R g + C g) + (dr g + dc g)) := sum_add_distrib.symm
    _ ≤ ∑ g ∈ I, M * (2 * ((n-g+1)/2)) := sum_le_sum local_bound
    _ = M * capacity n T := distribute M _ I

/-- Reserve the slot of the edge from zero in each orientation and each
    positive long gap. The inverse permutation indexes the column slots. -/
theorem boundary_both {n : ℕ} (p : Equiv.Perm (Fin n)) (turn : Fin.revPerm * p * Fin.revPerm = p)
    (T : ℕ) (pos : 0 < T) (w : ℕ → ℕ) (cap : ∀ d, w d ≤ 2) :
    (∑ d ∈ pool p T, w d) + (∑ g ∈ gaps n T, (2 - w (boundary p g))) +
      (∑ g ∈ gaps n T, (2 - w (boundary p.symm g))) ≤ 2 * capacity n T := by
  have present (q : Equiv.Perm (Fin n)) (g : ℕ) (hg : g ∈ gaps n T) :
      {boundary q g} ⊆ rowColors q g := by
    obtain ⟨inside,big⟩ := mem_filter.mp hg
    exact singleton_subset_iff.mpr (boundary_mem q (pos.trans_le big) (mem_range.mp inside))
  have h := marked p turn T 2 w cap (fun g => {boundary p g}) (fun g => {boundary p.symm g})
    (present p) (present p.symm)
  simpa only [sum_singleton,sum_add_distrib,Nat.add_assoc] using h

theorem boundary_rows {n : ℕ} (p : Equiv.Perm (Fin n)) (turn : Fin.revPerm * p * Fin.revPerm = p)
    (T : ℕ) (pos : 0 < T) (w : ℕ → ℕ) (cap : ∀ d, w d ≤ 2) :
    (∑ d ∈ pool p T, w d) + (∑ g ∈ gaps n T, (2 - w (boundary p g))) ≤ 2 * capacity n T := by
  have h := boundary_both p turn T pos w cap
  omega

end H2PoolWeighted
end

noncomputable section
namespace H2PoolDual
open Finset OMAHalfTurnPrice H2LongRows H2MidRow H2MidUnion H2MidPop H2MidPackReplay H2MidCondReplay H2MidCondFast H2IntervalReplay H2MidPackFast H2MidPool

def rowGross (n a table base c : ℕ) : ℕ :=
  let legal:=columns n a
  pop table 8 (base &&& (legal >>> (n-1-c))) + pop table 8 (base &&& (legal >>> c))

def rowBound (n a table : ℕ) (m : Array ℕ) (u v : ℕ) := every n fun g=> every n fun c=>
  !compat n a g c || decide (coeff n u a g+coeff n v a c≤
    (rowGross n a table (bits m g) c:ℤ)+rowGross n a table (bits m (n-1-g)) (n-1-c))

def surplus (n a K u v : ℕ) : Bool := decide (2*(K:ℤ)< rowTotal n a u+rowTotal n a v)

private theorem at_index {n : ℕ} {f : ℕ→Bool} (h : every n f=true) (i : Fin n) : f i.val=true :=
  List.all_eq_true.mp h i.val (List.mem_range.mpr i.isLt)

private theorem entries_card {n : ℕ} (l : Bool) (a c:Fin n) (B:Finset ℕ) :
    (entries l a c B).card=(side l a c B).card := by
  apply card_image_of_injOn;intro i hi j hj eq
  have h:=(mem_filter.mp hi).2.1;have k:=(mem_filter.mp hj).2.1
  apply Fin.ext;change gap i c=gap j c at eq;unfold gap at eq
  cases l <;> simp only [Bool.false_eq_true,if_false,if_true] at h k <;> change _ < _ at h k <;> omega

theorem gross_eq {n : ℕ} (a c:Fin n) (base table:ℕ)
    (look : ∀ i:Fin 256,H2MidPop.coef table i.val=prefixCount i.val 8)
    (pos : ∀ b∈lengths 64 base,0< b) :
    gross a c (lengths 64 base)=rowGross n a.val table base c.val := by
  let B:=lengths 64 base
  have L : entries true a c B=lengths 64 (base &&& (columns n a.val >>> (n-1-c.val))) := by
    ext b;rw [H2MidUnionMasks.left a c B pos];simp only [B,lengths,mem_filter,mem_range,bit_compat,
      Nat.testBit_and,Nat.testBit_shiftRight,Bool.and_eq_true];tauto
  have R : entries false a c B=lengths 64 (base &&& (columns n a.val >>> c.val)) := by
    ext b;rw [H2MidUnionMasks.right a c B pos];simp only [B,lengths,mem_filter,mem_range,bit_compat,
      Nat.testBit_and,Nat.testBit_shiftRight,Bool.and_eq_true];tauto
  change (side true a c B).card+(side false a c B).card=_
  rw [←entries_card,←entries_card,L,R,card_pop _ _ look,card_pop _ _ look];rfl

private theorem total_coeff (n a u : ℕ) : rowTotal n a u=∑ k : Fin n,coeff n u a k.val := by
  have h (j : ℕ) : ((List.range j).map (coeff n u a)).sum=∑ k∈range j,coeff n u a k := by
    induction j with
    | zero=> simp
    | succ j ih=> simp [List.range_succ,sum_range_succ,ih]
  unfold rowTotal;rw [h];symm;apply sum_bij (fun i _=> i.val)
  · intro i _;exact mem_range.mpr i.isLt
  · intro i hi j hj eq;exact Fin.ext eq
  · intro k hk;exact ⟨⟨k,mem_range.mp hk⟩,mem_univ _,rfl⟩
  · intro i _;rfl

theorem first_off_center {n : ℕ} [NeZero n] (hn:3< n) (p:Equiv.Perm (Fin n))
    (turn:Fin.revPerm*p*Fin.revPerm=p) : 2*(p 0).val≠n-1 := by
  intro bad
  have fixed : p 0=(p 0).rev := by apply Fin.ext;rw [Fin.val_rev];have :=(p 0).isLt;omega
  rw [←H2MidPinned.comm turn] at fixed
  have fail:=congrArg Fin.val (p.injective fixed);simp [Fin.val_rev] at fail;omega

theorem allowed_card_le {n : ℕ} (hn : 3< n) (a : Fin n) (ac : 2*a.val≠n-1) : (allowed a).card≤ n-2-n%2 := by
  let m:Fin n:=⟨(n-1)/2,by omega⟩
  let base:Finset (Fin n):={a,a.rev}
  let bad:=if n%2=0 then base else insert m base
  have ar : a≠a.rev := by intro eq;have e:=congrArg Fin.val eq;rw [Fin.val_rev] at e;have :=a.isLt;omega
  have bs : base.card=2 := by simp [base,ar,Finset.card_insert_of_notMem]
  have bc : bad.card=2+n%2 := by
    by_cases even:n%2=0
    · simp [bad,even,bs]
    · have par:n%2=1 := by omega
      have ma:m≠a := by intro eq;have v:=congrArg Fin.val eq;change (n-1)/2=a.val at v;omega
      have mr:m≠a.rev := by intro eq;have v:=congrArg Fin.val eq;change (n-1)/2=a.rev.val at v;rw [Fin.val_rev] at v;have :=a.isLt;omega
      have notin:m∉base := by simp [base,ma,mr]
      simp [bad,par,notin,bs,Finset.card_insert_of_notMem]
  have sub : allowed a⊆univ\bad := by
    intro j hj;obtain ⟨d,o,k⟩:=(mem_filter.mp hj).2
    apply mem_sdiff.mpr ⟨mem_univ _,?_⟩
    by_cases even:n%2=0
    · simpa [bad,even,base] using And.intro d o
    · have jm:j≠m := by
        intro eq;subst j;apply k;apply Fin.ext;rw [Fin.val_rev];change (n-1)/2=n-((n-1)/2+1);omega
      simp [bad,even,base,jm,d,o]
  have h:=card_sdiff_add_card_inter (univ:Finset (Fin n)) bad
  rw [univ_inter,card_univ,Fintype.card_fin,bc] at h
  exact (card_le_card sub).trans (by omega)

theorem gross_bound {n : ℕ} [NeZero n] (hn:3< n) (m:Array ℕ) (table u v K :ℕ)
    (pos:∀ (g:Fin n) (b:ℕ),b∈lengths 64 (bits m g.val) → 0< b)
    (look:every 256 (fun z=> H2MidPop.coef table z==prefixCount z 8)=true)
    (db:∀ a:Fin n,2*a.val≠n-1 → rowBound n a.val table m u v=true)
    (sr:∀ a:Fin n,2*a.val≠n-1 → surplus n a.val K u v=true)
    (p:Equiv.Perm (Fin n)) (turn:Fin.revPerm*p*Fin.revPerm=p) :
    K<∑ g,gross (p 0) (p g) (lengths 64 (bits m g.val)) := by
  let a:=p 0
  have comm:=H2MidPinned.comm turn
  have center:=first_off_center hn p turn
  have lp (k:Fin 256) := beq_iff_eq.mp (at_index look k)
  have row (g:Fin n) : gross a (p g) (lengths 64 (bits m g.val))=rowGross n a.val table (bits m g.val) (p g).val := gross_eq a (p g) (bits m g.val) table lp (pos g)
  change K<∑ g,gross a (p g) (lengths 64 (bits m g.val));simp_rw [row]
  apply H2MidRow.dual p turn (fun g c=> rowGross n a.val table (bits m g.val) c.val)
    (fun g=> coeff n u a.val g.val) (fun c=> coeff n v a.val c.val)
  · intro g
    have equ (r:Fin n) : g=r ↔ p g=p r := p.apply_eq_iff_eq.symm
    have e0:=equ 0;have eN:=equ (0:Fin n).rev;have eM:=equ g.rev
    rw [comm] at eN eM
    simp only [Fin.ext_iff,Fin.val_rev,Fin.val_zero,Nat.zero_add] at e0 eN eM
    have a0:g.val=0 ↔(p g).val=a.val:=e0
    have aN:g.val=n-1 ↔(p g).val=n-1-a.val:=by dsimp [a];omega
    have aM:2*g.val=n-1 ↔2*(p g).val=n-1:=by have :=g.isLt;have :=(p g).isLt;omega
    have bool (i j k l:ℕ) (eq:i=j ↔ k=l) : (i==j)=(k==l) := by
      by_cases h:i=j
      · simp [h,eq.mp h]
      · have z:k≠l:=fun x=> h (eq.mpr x);simp [h,z]
    have same : compat n a.val g.val (p g).val=true := by
      simp only [compat,Bool.and_eq_true,beq_iff_eq];exact ⟨⟨bool _ _ _ _ a0,bool _ _ _ _ aN⟩,bool _ _ _ _ aM⟩
    have k:=at_index (at_index (db a center) g) (p g)
    simp only [same,Bool.not_true,Bool.false_or,decide_eq_true_eq] at k
    simpa only [Fin.val_rev,show n-(g.val+1)=n-1-g.val by omega,show n-((p g).val+1)=n-1-(p g).val by omega] using k
  · have k:=sr a center;simpa only [surplus,decide_eq_true_eq,total_coeff] using k

end H2PoolDual
end

noncomputable section
namespace H2PoolSavings
open Finset OMAHalfTurnPrice H2LongRows H2MidRow H2MidPool H2IntervalReplay H2MidPackReplay H2MidPackFast H2MidCondReplay H2MidCondFast H2PoolWeights

def rowPrice (n a T owners table base g c : ℕ) := H2PoolDual.rowGross n a table base c+savings owners T a g c

def rowBoundSavings (n a T owners table : ℕ) (m:Array ℕ) (u v:ℕ) := every n fun g=> every n fun c=>
  !compat n a g c || decide (coeff n u a g+coeff n v a c ≤
    (rowPrice n a T owners table (bits m g) g c : ℤ)+rowPrice n a T owners table (bits m (n-1-g)) (n-1-g) (n-1-c))

private theorem at_index {n:ℕ} {f:ℕ→Bool} (h:every n f=true) (i:Fin n) : f i.val=true :=
  List.all_eq_true.mp h i.val (List.mem_range.mpr i.isLt)

private theorem total_eq (n a u:ℕ) : rowTotal n a u= ∑ k:Fin n,coeff n u a k.val := by
  have h (j:ℕ) : ((List.range j).map (coeff n u a)).sum= ∑ k∈range j,coeff n u a k := by
    induction j with
    | zero=> simp
    | succ j ih=> simp [List.range_succ,sum_range_succ,ih]
  unfold rowTotal;rw [h];symm;apply sum_bij (fun i _=> i.val)
  · intro i _;exact mem_range.mpr i.isLt
  · intro i hi j hj eq;exact Fin.ext eq
  · intro k hk;exact ⟨⟨k,mem_range.mp hk⟩,mem_univ _,rfl⟩
  · intro i _;rfl

theorem saved_gross {n:ℕ} [NeZero n] (hn:3< n) (T owners table u v K:ℕ) (m:Array ℕ)
    (labels:H2PoolOwner.legsOK n owners m=true)
    (look:every 256 (fun z=> H2MidPop.coef table z==prefixCount z 8)=true)
    (db:∀ a:Fin n,2*a.val≠n-1 → rowBoundSavings n a.val T owners table m u v=true)
    (sr:∀ a:Fin n,2*a.val≠n-1 → H2PoolDual.surplus n a.val K u v=true)
    (p:Equiv.Perm (Fin n)) (turn:Fin.revPerm*p*Fin.revPerm=p) :
    K < ∑ g:Fin n,(gross (p 0) (p g) (lengths 64 (bits m g.val))+savings owners T (p 0).val g.val (p g).val) := by
  let a:=p 0
  have center:=H2PoolDual.first_off_center hn p turn
  have lp (k:Fin 256):=beq_iff_eq.mp (at_index look k)
  have row(g:Fin n) : gross a (p g) (lengths 64 (bits m g.val))+savings owners T a.val g.val (p g).val=
      rowPrice n a.val T owners table (bits m g.val) g.val (p g).val := by
    rw [H2PoolDual.gross_eq a (p g) (bits m g.val) table lp (fun b hb=>(H2PoolOwner.label labels g b hb).1)];rfl
  change K<∑ g:Fin n,(gross a (p g) (lengths 64 (bits m g.val))+savings owners T a.val g.val (p g).val);simp_rw [row]
  apply H2MidRow.dual p turn (fun g c=> rowPrice n a.val T owners table (bits m g.val) g.val c.val)
    (fun g=> coeff n u a.val g.val) (fun c=> coeff n v a.val c.val)
  · intro g;have comm:=H2MidPinned.comm turn
    have equ (r:Fin n) : g=r ↔ p g=p r := p.apply_eq_iff_eq.symm
    have e0:=equ 0;have eN:=equ (0:Fin n).rev;have eM:=equ g.rev
    rw [comm] at eN eM
    simp only [Fin.ext_iff,Fin.val_rev,Fin.val_zero,Nat.zero_add] at e0 eN eM
    have a0:g.val=0 ↔(p g).val=a.val:=e0
    have aN:g.val=n-1 ↔(p g).val=n-1-a.val:=by dsimp [a];omega
    have aM:2*g.val=n-1 ↔2*(p g).val=n-1:=by have :=g.isLt;have :=(p g).isLt;omega
    have eqB (i j k l:ℕ) (eq:i=j ↔ k=l) : (i==j)=(k==l) := by
      by_cases h:i=j
      · simp [h,eq.mp h]
      · have z:k≠l:=fun x=> h (eq.mpr x);simp [h,z]
    have same : compat n a.val g.val (p g).val=true := by
      simp only [compat,Bool.and_eq_true,beq_iff_eq];exact ⟨⟨eqB _ _ _ _ a0,eqB _ _ _ _ aN⟩,eqB _ _ _ _ aM⟩
    have k:=at_index (at_index (db a center) g) (p g)
    simp only [same,Bool.not_true,Bool.false_or,decide_eq_true_eq] at k
    simpa only [Fin.val_rev,show n-(g.val+1)=n-1-g.val by omega,show n-((p g).val+1)=n-1-(p g).val by omega] using k
  · have k:=sr a center;simpa only [H2PoolDual.surplus,decide_eq_true_eq,total_eq] using k

theorem charged_loss {n:ℕ} [NeZero n] (p:Equiv.Perm (Fin n)) (turn:Fin.revPerm*p*Fin.revPerm=p)
    (T owners:ℕ) (hT:0< T) (m:Array ℕ)
    (labels:H2PoolOwner.legsOK n owners m=true) (safe:H2PoolOwner.shortOK T owners=true) :
    let B:Fin n→Finset ℕ:=fun g=> lengths 64 (bits m g.val)
    loss p B+(∑ g:Fin n,savings owners T (p 0).val g.val (p g).val)≤2*H2PoolOld.capacity n T := by
  classical
  let B:Fin n→Finset ℕ:=fun g=> lengths 64 (bits m g.val)
  let w:=weight p B
  let disc (g:Fin n):=savings owners T (p 0).val g.val (p g).val
  let H:Finset (Fin n):=univ.filter (fun g=> T≤ g.val)
  let cred (k:ℕ):=2-w (H2PoolWeighted.boundary p k)
  have sep:Separated B := by
    intro g k b c hb hc eq;have h:=(H2PoolOwner.label labels g b hb).2.2
    rw [eq,(H2PoolOwner.label labels k c hc).2.2] at h;exact Fin.ext (by omega)
  have wide:Wide T B := fun g b hb r s rp rn sp sn eq=> H2PoolOwner.wide labels safe g b hb r s rp sp eq
  have sub:=in_pool p T B wide
  have wor : loss p B≤∑ d∈H2PoolOld.pool p T,w d := by
    rw [loss_sum p B sep];exact sum_le_sum_of_subset_of_nonneg sub (fun _ _ _ => Nat.zero_le _)
  have strip : (∑ g∈H,disc g)= ∑ g:Fin n,disc g := by
    change (∑ g∈univ.filter (fun g:Fin n=> T≤ g.val),disc g)=_
    rw [sum_filter];apply sum_congr rfl;intro g _
    by_cases yes:T≤ g.val
    · simp [yes]
    · simp [yes,disc,savings]
  have sr : (∑ g∈H,cred g.val)=∑ k∈H2PoolWeighted.gaps n T,cred k := by
    apply sum_bij (fun g _=> g.val)
    · intro g hg;exact mem_filter.mpr ⟨mem_range.mpr g.isLt,(mem_filter.mp hg).2⟩
    · intro i hi j hj eq;exact Fin.ext eq
    · intro k hk;obtain ⟨kn,kt⟩:=mem_filter.mp hk
      exact ⟨⟨k,mem_range.mp kn⟩,mem_filter.mpr ⟨mem_univ _,kt⟩,rfl⟩
    · intro g _;rfl
  have sumC : (∑ g:Fin n,disc g)≤∑ k∈H2PoolWeighted.gaps n T,cred k := by
    rw [←strip,←sr];apply sum_le_sum;intro g hg
    have v:=saving_correct p m owners T labels g
    have eq : H2PoolWeighted.boundary p g.val=H2PoolOld.dist p 0 g := by simp [H2PoolWeighted.boundary,g.isLt]
    change disc g + w (H2PoolOld.dist p 0 g)≤2 at v
    dsimp [cred];rw [eq];omega
  have total:=H2PoolWeighted.boundary_rows p turn T hT w (cost_le p B)
  change (∑ d∈H2PoolOld.pool p T,w d)+(∑ k∈H2PoolWeighted.gaps n T,cred k)≤ _ at total
  change loss p B+(∑g:Fin n,disc g)≤ _;omega

theorem trials {n:ℕ} [NeZero n] (hn:3< n) (T:ℕ) (hT:0< T) (K:ℕ) (m:Array ℕ) (owners table u v:ℕ)
    (budget:3*(n-2-n%2)+2*H2PoolOld.capacity n T≤ K)
    (labels:H2PoolOwner.legsOK n owners m=true) (safe:H2PoolOwner.shortOK T owners=true)
    (look:every 256 (fun z=> H2MidPop.coef table z==prefixCount z 8)=true)
    (db:∀ a:Fin n,2*a.val≠n-1 → rowBoundSavings n a.val T owners table m u v=true)
    (sr:∀ a:Fin n,2*a.val≠n-1 → H2PoolDual.surplus n a.val K u v=true)
    (p:Equiv.Perm (Fin n)) (turn:Fin.revPerm*p*Fin.revPerm=p) :
    ∃ x:Fin n,∃s:Finset (Fin n),(∀y∈s,legal x y) ∧
      3*s.card<∑y∈s,(colors (p*Equiv.swap x y) \ colors p).card := by
  let B:Fin n→Finset ℕ:=fun g=> lengths 64 (bits m g.val)
  have sep:Separated B := by
    intro g k b c hb hc eq;have h:=(H2PoolOwner.label labels g b hb).2.2
    rw [eq,(H2PoolOwner.label labels k c hc).2.2] at h;exact Fin.ext (by omega)
  have votes:=saved_gross hn T owners table u v K m labels look db sr p turn
  rw [sum_add_distrib] at votes
  have cap:=charged_loss p turn T owners hT m labels safe
  have small:=H2PoolDual.allowed_card_le hn (p 0) (H2PoolDual.first_off_center hn p turn)
  change K<(∑ g,gross (p 0) (p g) (B g))+(∑ g:Fin n,savings owners T (p 0).val g.val (p g).val) at votes
  change loss p B+(∑ g:Fin n,savings owners T (p 0).val g.val (p g).val)≤ _ at cap
  apply trials_of_loss hn p turn B (fun g b hb=>⟨(H2PoolOwner.label labels g b hb).1,(H2PoolOwner.label labels g b hb).2.1⟩) sep
  omega

end H2PoolSavings
end

noncomputable section
namespace H2Saved34
open H2MidPackFast H2MidCondFast H2PoolSavings
def m : Array Nat := #[0x3fffffffe000000000000000000000001fffffdfe000000000000000000000000fffbeef60000000000000000000000007ffd7fde0000000000000000000000003ffdd77a0000000000000000000000001f74f3ec0000000000000000000000000f56b69c00000000000000000000000007f14e7200000000000000000000000001c37ada000000000000000000000000013dd772000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000]
def owners : Nat := 0x2200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000088000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002202100000000000000000000000000000000000000000000000000000000000000000000000000000000000000088000084000000000000000000000000000000000000000000000000000000000000000000000000000000002200000002102000000000000000000000000000000000000000000000000000000000000000000000000088000000000084000080000000000000000000000000000000000000000000000000000000000000002200000000000002100000002001f0000000000000000000000000000000000000000000000000008800000000000000008400000000008000007c000000000000000000000000000000000000002200000000000000000002100000000000002000000001f01e0000000000000000000000008800000000000000000000008400000000000000008000000000007c000078000000002200000000000000000000000002100000000000000000002000000000000001f00088001e01d0000000000000000000008400000000000000000000008000000000220000007c000000000078000074000002100000000000000000000000002088000000000000000001f00000000000001e84000001d01c0000000000220000008000000000000000000000007c000002100000000078000088000074000070002000000000000000000000000085f00000002200000000001e00000000000081d00000001c01b0000210008800007c00000000000000000000007800200000000000228400000000007000006df00000000000000000000088001e02100000000000000001d0000000007c002200000001b02084000000000078000000000088000000000075f0000210008000007000220000006c001e68000000000084000088002001d00000000000000000002202100078000001b00081f01a8990000000008400000000220000000000207000008a10000000006c002200000069d00088000000002279f00088002202100000002000000001b0008400007c001e00000082100000000070000084000001f0200210007800008400000210008400007c001c64000000002074000000000001f0008000000000000000207800007dd00081900000000000000081f02000000000001c7400007c000000000078000065f00001b00001d00000001e00000001f01a0000007c000079f0007d901c00000000000000000000000068000078000071b00000001e74000000000078000000001e01d00000001e00000000000075900070000000000069d00000000000001c7400000000006400006c001a74000001d00000000000001c01b0000190006800000000000000006c000000000000001a70000000001c00000070000000000000000001900000000001b00000001a0000006c000000000001b0000000000000000000006d901a00000000000000000068000064000000000000000000000069900000001a00000000001a000000000000000000019000000000000000640000000000019000000000000000000000640000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
def table : Nat := 0x8776766576656554766565546554544376656554655454436554544354434332766565546554544365545443544343326554544354434332544343324332322176656554655454436554544354434332655454435443433254434332433232216554544354434332544343324332322154434332433232214332322132212110
def u : Nat := 0xa19e999b97959290909180808080808080808080808080809190909295979b999ea1a19e999b979592908f908080808080808080808080808080908f909295979b999ea1a19e999b97959290909080808080808080808080808080809090909295979b999ea1a19e999b97959290909180808080808080808080808080809190909295979b999ea1a19e999b979491908f908080808080808080808080808080908f909194979b999ea1a19e999b97959190909180808080808080808080808080809190909195979b999ea1a19e999b97949290909180808080808080808080808080809190909294979b999ea1a19e999b97949290909080808080808080808080808080809090909294979b999ea1a19e999b979491908f908080808080808080808080808080908f909194979b999ea1a19e999b979391908f908080808080808080808080808080908f909193979b999ea1a19e999b97949190909080808080808080808080808080809090909194979b999ea1a19e999b97959191909080808080808080808080808080809090919195979b999ea1a19e999b97959291909180808080808080808080808080809190919295979b999ea1a19e999c98959291909180808080808080808080808080809190919295989c999ea1a19e999b97959290909180808080808080808080808080809190909295979b999ea1a19e999b989491918f908080808080808080808080808080908f919194989b999ea1a19e999b97959291909080808080808080808080808080809090919295979b999ea1a19e999b97959291909080808080808080808080808080809090919295979b999ea1a19e999b989491918f908080808080808080808080808080908f919194989b999ea1a19e999b97959290909180808080808080808080808080809190909295979b999ea1a19e999c98959291909180808080808080808080808080809190919295989c999ea1a19e999b97959291909180808080808080808080808080809190919295979b999ea1a19e999b97959191909080808080808080808080808080809090919195979b999ea1a19e999b97949190909080808080808080808080808080809090909194979b999ea1a19e999b979391908f908080808080808080808080808080908f909193979b999ea1a19e999b979491908f908080808080808080808080808080908f909194979b999ea1a19e999b97949290909080808080808080808080808080809090909294979b999ea1a19e999b97949290909180808080808080808080808080809190909294979b999ea1a19e999b97959190909180808080808080808080808080809190909195979b999ea1a19e999b979491908f908080808080808080808080808080908f909194979b999ea1a19e999b97959290909180808080808080808080808080809190909295979b999ea1a19e999b97959290909080808080808080808080808080809090909295979b999ea1a19e999b979592908f908080808080808080808080808080908f909295979b999ea1a19e999b97959290909180808080808080808080808080809190909295979b999ea1
def v : Nat := 0x807f7f808080808080808080808080808080808080808080808080808080807f7f807f80808080808080808080808080808080808080808080808080808080808080807f7e7f8080808080808080808080808080808080808080808080808080808080807f7e7e7e7f808080808080808080808080808080808080808080808080808080807f7e7e7f7f8080808080808080808080808080808080808080808080808080808080807f7f7e7f7f808080808080808080808080808080808080808080808080808080807f7f7e7e7f7f808080808080808080808080808080808080808080808080808080807f7f7e7e7f8080808080808080808080808080808080808080808080808080808080807f7e7f7f8080808080808080808080808080808080808080808080808080808080807f7f7f80808080808080808080808080808080808080808080808080808080808080807f7f7f8080808080808080808080808080808080808080808080808080808080807f7f7e7f7f808080808080808080808080808080808080808080808080808080807f7f7e7e7e7f7f80808080808080808080808080808080808080808080808080807f7f7e7e7e7e7f7f808080808080808080807f807f7f807f808080808080808080807f7f7e7e7e7e7f808080808080808080808080808080808080808080808080808080807f7e7e7f7f8080808080808080808080807f808080807f8080808080808080808080807f7f7e7e7f808080808080808080808080808080808080808080808080808080807f7e7e7e7e7f808080808080808080808080808080808080808080808080808080807f7e7e7f7f8080808080808080808080807f808080807f8080808080808080808080807f7f7e7e7f808080808080808080808080808080808080808080808080808080807f7e7e7e7e7f7f808080808080808080807f807f7f807f808080808080808080807f7f7e7e7e7e7f7f80808080808080808080808080808080808080808080808080807f7f7e7e7e7f7f808080808080808080808080808080808080808080808080808080807f7f7e7f7f8080808080808080808080808080808080808080808080808080808080807f7f7f80808080808080808080808080808080808080808080808080808080808080807f7f7f8080808080808080808080808080808080808080808080808080808080807f7f7e7f8080808080808080808080808080808080808080808080808080808080807f7e7e7f7f808080808080808080808080808080808080808080808080808080807f7f7e7e7f7f808080808080808080808080808080808080808080808080808080807f7f7e7f7f8080808080808080808080808080808080808080808080808080808080807f7f7e7e7f808080808080808080808080808080808080808080808080808080807f7e7e7e7f8080808080808080808080808080808080808080808080808080808080807f7e7f80808080808080808080808080808080808080808080808080808080808080807f807f7f808080808080808080808080808080808080808080808080808080807f7f80
def good (a : Nat) := (2*a==34-1) || H2PoolSavings.rowBoundSavings 34 a 24 owners table m u v
theorem checked0 : every 4 (fun k=> good (0+k))=true := by decide +kernel
theorem checked4 : every 4 (fun k=> good (4+k))=true := by decide +kernel
theorem checked8 : every 4 (fun k=> good (8+k))=true := by decide +kernel
theorem checked12 : every 4 (fun k=> good (12+k))=true := by decide +kernel
theorem checked16 : every 4 (fun k=> good (16+k))=true := by decide +kernel
theorem checked20 : every 4 (fun k=> good (20+k))=true := by decide +kernel
theorem checked24 : every 4 (fun k=> good (24+k))=true := by decide +kernel
theorem checked28 : every 4 (fun k=> good (28+k))=true := by decide +kernel
theorem checked32 : every 2 (fun k=> good (32+k))=true := by decide +kernel
theorem all_rows (a:Fin 34) : good a.val=true := by
  by_cases h0:a.val<4
  · have step:=List.all_eq_true.mp checked0 (a.val-0) (List.mem_range.mpr (by omega))
    simpa only [show 0+(a.val-0)=a.val by omega] using step
  by_cases h4:a.val<8
  · have step:=List.all_eq_true.mp checked4 (a.val-4) (List.mem_range.mpr (by omega))
    simpa only [show 4+(a.val-4)=a.val by omega] using step
  by_cases h8:a.val<12
  · have step:=List.all_eq_true.mp checked8 (a.val-8) (List.mem_range.mpr (by omega))
    simpa only [show 8+(a.val-8)=a.val by omega] using step
  by_cases h12:a.val<16
  · have step:=List.all_eq_true.mp checked12 (a.val-12) (List.mem_range.mpr (by omega))
    simpa only [show 12+(a.val-12)=a.val by omega] using step
  by_cases h16:a.val<20
  · have step:=List.all_eq_true.mp checked16 (a.val-16) (List.mem_range.mpr (by omega))
    simpa only [show 16+(a.val-16)=a.val by omega] using step
  by_cases h20:a.val<24
  · have step:=List.all_eq_true.mp checked20 (a.val-20) (List.mem_range.mpr (by omega))
    simpa only [show 20+(a.val-20)=a.val by omega] using step
  by_cases h24:a.val<28
  · have step:=List.all_eq_true.mp checked24 (a.val-24) (List.mem_range.mpr (by omega))
    simpa only [show 24+(a.val-24)=a.val by omega] using step
  by_cases h28:a.val<32
  · have step:=List.all_eq_true.mp checked28 (a.val-28) (List.mem_range.mpr (by omega))
    simpa only [show 28+(a.val-28)=a.val by omega] using step
  by_cases h32:a.val<34
  · have step:=List.all_eq_true.mp checked32 (a.val-32) (List.mem_range.mpr (by omega))
    simpa only [show 32+(a.val-32)=a.val by omega] using step
  exact False.elim (by have := a.isLt; omega)
theorem trials (p:Equiv.Perm (Fin 34)) (turn:Fin.revPerm*p*Fin.revPerm=p) :
    ∃ x : Fin 34, ∃ s : Finset (Fin 34), (∀ y∈s,H2LongRows.legal x y) ∧
      3*s.card < ∑ y∈s,(OMAHalfTurnPrice.colors (p*Equiv.swap x y) \ OMAHalfTurnPrice.colors p).card := by
  exact H2PoolSavings.trials (n:=34) (by decide) 24 (by decide) 216 m owners table u v
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (fun a ha=> by have check:=all_rows a;simpa [good,ha] using check)
    (at_allowed (n:=34) (f:=fun a=> H2PoolDual.surplus 34 a 216 u v) (by decide +kernel)) p turn
end H2Saved34
end

noncomputable section
namespace H2PoolReplay
open Finset OMAHalfTurnPrice H2LongRows H2MidRow H2MidPool H2MidPoolCorner
open H2IntervalReplay H2MidPackReplay H2MidPackFast

theorem trials {n : ℕ} [NeZero n] (hn : 3 < n) (T : ℕ) (inside : T ≤ n-1)
    (K : ℕ) (m : Array ℕ) (owners table u v : ℕ)
    (budget : 3*(n-2-n%2)+2*H2PoolOld.capacity n T ≤ K+1)
    (valid : H2PoolOwner.legsOK n owners m=true) (safe : H2PoolOwner.shortOK T owners=true)
    (edge : H2PoolOwner.edgeOK n owners=true)
    (look : every 256 (fun z => H2MidPop.coef table z == prefixCount z 8)=true)
    (db : ∀ a : Fin n, 2*a.val ≠ n-1 → H2PoolDual.rowBound n a.val table m u v=true)
    (sr : ∀ a : Fin n, 2*a.val ≠ n-1 → H2PoolDual.surplus n a.val K u v=true)
    (p : Equiv.Perm (Fin n)) (turn : Fin.revPerm*p*Fin.revPerm=p) :
    ∃ x : Fin n, ∃ s : Finset (Fin n), (∀ y∈s, legal x y) ∧
      3*s.card < ∑ y∈s,(colors (p*Equiv.swap x y) \ colors p).card := by
  let B (g : Fin n) := lengths 64 (bits m g.val)
  have checked := H2PoolOwner.label valid
  apply H2MidPool.trials_corner hn p turn T inside B
  · exact fun g b hb => ⟨(checked g b hb).1,(checked g b hb).2.1⟩
  · intro g k b c hb hc eq
    have eg := (checked g b hb).2.2
    rw [eq,(checked k c hc).2.2] at eg
    apply Fin.ext; omega
  · intro g b hb r s rp _ sp _ eq
    exact H2PoolOwner.wide valid safe g b hb r s rp sp eq
  · intro g b hb eq
    let z := p (0 : Fin n)
    let w := p (0 : Fin n).rev
    have different : z ≠ w := by
      intro matchAt
      have same := congrArg Fin.val (p.injective matchAt)
      simp [Fin.val_rev] at same
      omega
    have dv : z.val ≠ w.val := fun h => different (Fin.ext h)
    have zl := z.isLt
    have wl := w.isLt
    have pos : 0 < gap z w := by unfold gap; omega
    have hi : gap z w < n := by unfold gap; omega
    apply Fin.ext
    simpa only [Fin.val_rev,Fin.val_zero,Nat.zero_add] using
      H2PoolOwner.edge valid edge g b hb (gap z w) pos hi
        (by simpa only [corner,Fin.val_rev,Fin.val_zero,Nat.zero_add,z,w] using eq)
  · have bound := H2PoolDual.gross_bound hn m table u v K
      (fun g b hb => (checked g b hb).1) look db sr p turn
    have cnt := H2PoolDual.allowed_card_le hn (p 0) (H2PoolDual.first_off_center hn p turn)
    change 3*(allowed (p 0)).card + 2*H2PoolOld.capacity n T ≤
      ∑ g,gross (p 0) (p g) (lengths 64 (bits m g.val))
    omega

end H2PoolReplay
end

noncomputable section
namespace H2Pooled36
open H2MidPackFast H2MidCondFast H2PoolDual
def m : Array Nat := #[0xffffffffe000000000000000000000007ffffdffe000000000000000000000003fff7ffee000000000000000000000001ffffbdbe000000000000000000000000fdb9aef60000000000000000000000007fe57fde0000000000000000000000002ba9d77a0000000000000000000000001f74f1ec0000000000000000000000000f56b68c00000000000000000000000003314e7200000000000000000000000001c37ada00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000]
def owners : Nat := 0x240000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000009000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000240230000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000009000008c00000000000000000000000000000000000000000000000000000000000000000000000000000000000000240000000230220000000000000000000000000000000000000000000000000000000000000000000000000000009000000000008c00008800000000000000000000000000000000000000000000000000000000000000000000240000000000000230000000220210000000000000000000000000000000000000000000000000000000009000000000000000008c00000000008800008400000000000000000000000000000000000000000000240000000000000000000230000000000000220000000210200000000000000000000000000000009000000000000000000000008c000000000000000088000000000084000080000000000000002400000000000000000000000002300000000000000000002200000000000002100000002091f0000000000000000000000000008c00000000000000000000008800000000000000248400000000008000007c00000000000230000000000000000000000000220000009000000000000210000000000000200000008df01e0000000000000000000000248800000000000000000000008400000000000230008000000000007c00009000000000220000000000000000000000000210008c000000000000002400000000000001f00088001e01d0000000000000000230008400009000000000000000008000000000220000007c00000000008c002474000002100000000000000000000000002088000000000092300001f00000000000001e84000001d01c0000000000240000008c00000000000000000000007c00000210009000007800008a300074000070002000000000002400000000000085f0008c002200000000001e90000000000081d00000001c0230000210248800007c00000000000000000000009000200000000000228400000000247000006e300000000000000090000088001e0210008c002400000001d00000000090002202300001b0248400000000009000008c002488000090002475f0000230008000007000220000008c001e68000000000086300088002001d0008c00000000000230220210008c00000230008df01a8800000000008400000000220000000000207000008a10000000006c002200000069d00000000000002279f00088002202100000002000000001b0008400007c001e00000080000000000070000084000001f0200210007800008400000210008400007c001c00000000002074000000000001f0008000000000000000207800007dd00080000000000000000081f02000000000001c7400007c000000000078000001f00001b00001d00000001e00000001f01a0000007c000079f0007c001c00000000000000000000000068000078000071b00000001e00000000000078000000001e01d00000001e00000000000074000070000000000069d00000000000001c7400000000000000006c001a74000001d00000000000001c01b0000000006800000000000000006c000000000000001a00000000001c00000070000000000000000000000000000001b00000001a0000006c000000000001b0000000000000000000006c001a00000000000000000068000000000000000000000000000068000000001a00000000001a000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
def table : Nat := 0x8776766576656554766565546554544376656554655454436554544354434332766565546554544365545443544343326554544354434332544343324332322176656554655454436554544354434332655454435443433254434332433232216554544354434332544343324332322154434332433232214332322132212110
def u : Nat := 0xa29f9e9b979b9594918e918080808080808080808080808080918e9194959b979b9e9fa2a29f9e9b979b9593908e918080808080808080808080808080918e9093959b979b9e9fa2a29f9e9b969a9594908e918080808080808080808080808080918e9094959a969b9e9fa2a29f9e9b979a9493908e908080808080808080808080808080908e9093949a979b9e9fa2a29f9e9b97999393908d908080808080808080808080808080908d90939399979b9e9fa2a29f9e9b979a9493908e908080808080808080808080808080908e9093949a979b9e9fa2a29f9e9b97999392908e908080808080808080808080808080908e90929399979b9e9fa2a29f9e9b96999392908c908080808080808080808080808080908c90929399969b9e9fa2a29f9e9b96999393908c908080808080808080808080808080908c90939399969b9e9fa2a29f9e9b97999493908e8f80808080808080808080808080808f8e90939499979b9e9fa2a29f9e9b979992938f8d8f80808080808080808080808080808f8d8f939299979b9e9fa2a29f9e9b96999393908d8f80808080808080808080808080808f8d90939399969b9e9fa2a29f9e9b979a9394908c908080808080808080808080808080908c9094939a979b9e9fa2a29f9e9b969a9393908d908080808080808080808080808080908d9093939a969b9e9fa2a29f9e9b97999393908d908080808080808080808080808080908d90939399979b9e9fa2a29f9e9b979a9393908d8f80808080808080808080808080808f8d9093939a979b9e9fa2a29f9e9b969a9393908d8e80808080808080808080808080808e8d9093939a969b9e9fa2a29f9e9b979a9293908d8f80808080808080808080808080808f8d9093929a979b9e9fa2a29f9e9b979a9293908d8f80808080808080808080808080808f8d9093929a979b9e9fa2a29f9e9b969a9393908d8e80808080808080808080808080808e8d9093939a969b9e9fa2a29f9e9b979a9393908d8f80808080808080808080808080808f8d9093939a979b9e9fa2a29f9e9b97999393908d908080808080808080808080808080908d90939399979b9e9fa2a29f9e9b969a9393908d908080808080808080808080808080908d9093939a969b9e9fa2a29f9e9b979a9394908c908080808080808080808080808080908c9094939a979b9e9fa2a29f9e9b96999393908d8f80808080808080808080808080808f8d90939399969b9e9fa2a29f9e9b979992938f8d8f80808080808080808080808080808f8d8f939299979b9e9fa2a29f9e9b97999493908e8f80808080808080808080808080808f8e90939499979b9e9fa2a29f9e9b96999393908c908080808080808080808080808080908c90939399969b9e9fa2a29f9e9b96999392908c908080808080808080808080808080908c90929399969b9e9fa2a29f9e9b97999392908e908080808080808080808080808080908e90929399979b9e9fa2a29f9e9b979a9493908e908080808080808080808080808080908e9093949a979b9e9fa2a29f9e9b97999393908d908080808080808080808080808080908d90939399979b9e9fa2a29f9e9b979a9493908e908080808080808080808080808080908e9093949a979b9e9fa2a29f9e9b969a9594908e918080808080808080808080808080918e9094959a969b9e9fa2a29f9e9b979b9593908e918080808080808080808080808080918e9093959b979b9e9fa2a29f9e9b979b9594918e918080808080808080808080808080918e9194959b979b9e9fa2
def v : Nat := 0x807e7f7f808080808080808080808080808080808080808080808080808080807f7f7e807d807e8080808080808080808080808080808080808080808080808080808080807e807d7e7e807f808080808080808080808080808080808080808080808080808080807f807e7e7e7f7f8080808080808080808080808080808080808080808080808080808080807f7f7e7e7f80808080808080808080808080808080808080808080808080808080808080807f7e7e7e7f8080808080808080808080808080808080808080808080808080808080807f7e7e7e7f7f8080808080808080808080808080808080808080808080808080808080807f7f7e7e7f80808080808080808080808080808080808080808080808080808080808080807f7e7e7e7f8080808080808080808080808080808080808080808080808080808080807f7e7e7e7e7f7f808080808080808080808080808080808080808080808080808080807f7f7e7e7e7f80808080808080808080808080808080808080808080808080808080808080807f7e7e7f7f8080808080808080808080808080808080808080808080808080808080807f7f7e7d7e7f80808080808080808080808080807f7f80808080808080808080808080807f7e7d7d7e7f8080808080808080808080808080808080808080808080808080808080807f7e7d7e7e7f8080808080808080808080808080808080808080808080808080808080807f7e7e7e7f7f8080808080808080808080808080808080808080808080808080808080807f7f7e7e7e80808080808080808080808080808080808080808080808080808080808080807e7e7e7f80808080808080808080808080808080808080808080808080808080808080807f7e7e7f80808080808080808080808080808080808080808080808080808080808080807f7e7e7e80808080808080808080808080808080808080808080808080808080808080807e7e7e7f7f8080808080808080808080808080808080808080808080808080808080807f7f7e7e7e7f8080808080808080808080808080808080808080808080808080808080807f7e7e7d7e7f8080808080808080808080808080808080808080808080808080808080807f7e7d7d7e7f80808080808080808080808080807f7f80808080808080808080808080807f7e7d7e7f7f8080808080808080808080808080808080808080808080808080808080807f7f7e7e7f80808080808080808080808080808080808080808080808080808080808080807f7e7e7e7f7f808080808080808080808080808080808080808080808080808080807f7f7e7e7e7e7f8080808080808080808080808080808080808080808080808080808080807f7e7e7e7f80808080808080808080808080808080808080808080808080808080808080807f7e7e7f7f8080808080808080808080808080808080808080808080808080808080807f7f7e7e7e7f8080808080808080808080808080808080808080808080808080808080807f7e7e7e7f80808080808080808080808080808080808080808080808080808080808080807f7e7e7f7f8080808080808080808080808080808080808080808080808080808080807f7f7e7e7e807f808080808080808080808080808080808080808080808080808080807f807e7e7d807e8080808080808080808080808080808080808080808080808080808080807e807d807e7f7f808080808080808080808080808080808080808080808080808080807f7f7e80
def good (a : Nat) := (2*a==36-1) || H2PoolDual.rowBound 36 a table m u v
theorem checked0 : every 4 (fun k => good (0+k))=true := by decide +kernel
theorem checked4 : every 4 (fun k => good (4+k))=true := by decide +kernel
theorem checked8 : every 4 (fun k => good (8+k))=true := by decide +kernel
theorem checked12 : every 4 (fun k => good (12+k))=true := by decide +kernel
theorem checked16 : every 4 (fun k => good (16+k))=true := by decide +kernel
theorem checked20 : every 4 (fun k => good (20+k))=true := by decide +kernel
theorem checked24 : every 4 (fun k => good (24+k))=true := by decide +kernel
theorem checked28 : every 4 (fun k => good (28+k))=true := by decide +kernel
theorem checked32 : every 4 (fun k => good (32+k))=true := by decide +kernel
theorem all_rows (a : Fin 36) : good a.val=true := by
  by_cases h0 : a.val < 4
  · have step := List.all_eq_true.mp checked0 (a.val-0) (List.mem_range.mpr (by omega))
    simpa only [show 0+(a.val-0)=a.val by omega] using step
  by_cases h4 : a.val < 8
  · have step := List.all_eq_true.mp checked4 (a.val-4) (List.mem_range.mpr (by omega))
    simpa only [show 4+(a.val-4)=a.val by omega] using step
  by_cases h8 : a.val < 12
  · have step := List.all_eq_true.mp checked8 (a.val-8) (List.mem_range.mpr (by omega))
    simpa only [show 8+(a.val-8)=a.val by omega] using step
  by_cases h12 : a.val < 16
  · have step := List.all_eq_true.mp checked12 (a.val-12) (List.mem_range.mpr (by omega))
    simpa only [show 12+(a.val-12)=a.val by omega] using step
  by_cases h16 : a.val < 20
  · have step := List.all_eq_true.mp checked16 (a.val-16) (List.mem_range.mpr (by omega))
    simpa only [show 16+(a.val-16)=a.val by omega] using step
  by_cases h20 : a.val < 24
  · have step := List.all_eq_true.mp checked20 (a.val-20) (List.mem_range.mpr (by omega))
    simpa only [show 20+(a.val-20)=a.val by omega] using step
  by_cases h24 : a.val < 28
  · have step := List.all_eq_true.mp checked24 (a.val-24) (List.mem_range.mpr (by omega))
    simpa only [show 24+(a.val-24)=a.val by omega] using step
  by_cases h28 : a.val < 32
  · have step := List.all_eq_true.mp checked28 (a.val-28) (List.mem_range.mpr (by omega))
    simpa only [show 28+(a.val-28)=a.val by omega] using step
  by_cases h32 : a.val < 36
  · have step := List.all_eq_true.mp checked32 (a.val-32) (List.mem_range.mpr (by omega))
    simpa only [show 32+(a.val-32)=a.val by omega] using step
  exact False.elim (by have := a.isLt; omega)
theorem trials (p : Equiv.Perm (Fin 36)) (turn : Fin.revPerm*p*Fin.revPerm=p) :
    ∃ x : Fin 36, ∃ s : Finset (Fin 36), (∀ y∈s, H2LongRows.legal x y) ∧
      3*s.card < ∑ y∈s,(OMAHalfTurnPrice.colors (p*Equiv.swap x y) \ OMAHalfTurnPrice.colors p).card := by
  exact H2PoolReplay.trials (n:=36) (by decide) 25 (by decide) 245 m owners table u v
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (fun a ha => by have step := all_rows a; simpa [good,ha] using step)
    (at_allowed (n:=36) (f:=fun a => H2PoolDual.surplus 36 a 245 u v) (by decide +kernel)) p turn
end H2Pooled36
end

noncomputable section
namespace H2Pooled38
open H2MidPackFast H2MidCondFast H2PoolDual
def m : Array Nat := #[0x3ffffffffe00000000000000000000001ffffffffe00000000000000000000000fffef5fde000000000000000000000007ffff8f7a000000000000000000000003fff4ffee000000000000000000000001ffd7bdbc000000000000000000000000fd39aed20000000000000000000000007fe57b5c0000000000000000000000002a2917720000000000000000000000001674f1ac0000000000000000000000000a56b68c000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000]
def owners : Nat := 0x260000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000009800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000260250000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000009800009400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000260000000250240000000000000000000000000000000000000000000000000000000000000000000000000000000000009800000000009400009000000000000000000000000000000000000000000000000000000000000000000000000000260000000000000250000000240230000000000000000000000000000000000000000000000000000000000000009800000000000000009400000000009000008c00000000000000000000000000000000000000000000000000260000000000000000000250000000000000240000000230220000000000000000000000000000000000009800000000000000000000009400000000000000009000000000008c00008800000000000000000000260000000000000000000000000250000000000000000000240000000000000230000000220210009800000000000000000000000000009400000000000000000000009000000000000000008c00260000008800008400000000000000000250000000000000000000000000240000000000009800000230000000000000220000000210209400000000000000000000000000009000260000000000000000008c00000000000000008a500000000084000080000000000098002400000000000000000000000002300000000094000000002200000000002602100000002091f0000000000000000000000000008e50000000000000009800008800000000000000248400000000008000007c00009400000230260000000000000000000000220000009000000000000210000250009800200000008df01e0000000000000000000000248800000000269400000000008400000000000230008000000000007c00009800000250220000000000000000000000000210008c002600000000002494000000000001f00088001e01d0009800000000000230008650009000000000000000268000000000220000007c00009400008c002498000002100000000000000000000002502688000000000092300001f00000000098001e94000001d01c0000000000260000008c00000250000000009800007c00000210009000269400008a300074000098002000000002502600000000000099f0008c002694000098002690000000000082500000001c0000000210249400007c000000000002500000000090002094000000002286500000002494000002500094000000000090000088001e0210008c002400000001d0000000009000220230000000008400000000009000008c002488000090002475f00002300080000070002200000000001e00000000000086300088002001d0008c00000000000230220210008c00000000008df0008800000000008400000000220000000000207000008a100000000000002200000001d00000000000002279f0008800220210000000200000000000008400007c000000000080000000000070000084000001f0200210000000008400000210000000007c001c0000000000207400000000000000008000000000000000007800007dd00080000000000000000001f02000000000001c74000000000000000078000001f00000000001d00000001e00000001f0000000007c000079f00000001c00000000000000000000000000000078000070000000001e00000000000078000000000001d00000001e00000000000074000070000000000000000000000000001c74000000000000000000000074000001d00000000000001c00000000000000000000000000000000000000000000000000000000001c000000700000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
def table : Nat := 0x8776766576656554766565546554544376656554655454436554544354434332766565546554544365545443544343326554544354434332544343324332322176656554655454436554544354434332655454435443433254434332433232216554544354434332544343324332322154434332433232214332322132212110
def u : Nat := 0xa4a39d999d9994978f918f808080808080808080808080808080808f918f9794999d999da3a4a4a39c999d9993968e918f808080808080808080808080808080808f918e9693999d999ca3a4a4a39c999d9994978e918f808080808080808080808080808080808f918e9794999d999ca3a4a4a39c9a9e9a94978f918f808080808080808080808080808080808f918f97949a9e9a9ca3a4a4a39c999c9993958e908e808080808080808080808080808080808e908e9593999c999ca3a4a4a39c999c9993968e908f808080808080808080808080808080808f908e9693999c999ca3a4a4a39c999c9993958d908e808080808080808080808080808080808e908d9593999c999ca3a4a4a39c999c9993948d8f8e808080808080808080808080808080808e8f8d9493999c999ca3a4a4a39c9a9d9994968e908f808080808080808080808080808080808f908e9694999d9a9ca3a4a4a39d9a9d9a94968d908e808080808080808080808080808080808e908d96949a9d9a9da3a4a4a39c999c9993968f918f808080808080808080808080808080808f918f9693999c999ca3a4a4a39c999c9993958e908d808080808080808080808080808080808d908e9593999c999ca3a4a4a39c999c9993958e908e808080808080808080808080808080808e908e9593999c999ca3a4a4a39c999c9993958d908e808080808080808080808080808080808e908d9593999c999ca3a4a4a39c999c9993958e908e808080808080808080808080808080808e908e9593999c999ca3a4a4a39c999c9a94968d908e808080808080808080808080808080808e908d96949a9c999ca3a4a4a39c999c9993968e908e808080808080808080808080808080808e908e9693999c999ca3a4a4a39c999c9994978f908d808080808080808080808080808080808d908f9794999c999ca3a4a4a39c999c9993968e908d808080808080808080808080808080808d908e9693999c999ca3a4a4a39c999c9993968e908d808080808080808080808080808080808d908e9693999c999ca3a4a4a39c999c9994978f908d808080808080808080808080808080808d908f9794999c999ca3a4a4a39c999c9993968e908e808080808080808080808080808080808e908e9693999c999ca3a4a4a39c999c9a94968d908e808080808080808080808080808080808e908d96949a9c999ca3a4a4a39c999c9993958e908e808080808080808080808080808080808e908e9593999c999ca3a4a4a39c999c9993958d908e808080808080808080808080808080808e908d9593999c999ca3a4a4a39c999c9993958e908e808080808080808080808080808080808e908e9593999c999ca3a4a4a39c999c9993958e908d808080808080808080808080808080808d908e9593999c999ca3a4a4a39c999c9993968f918f808080808080808080808080808080808f918f9693999c999ca3a4a4a39d9a9d9a94968d908e808080808080808080808080808080808e908d96949a9d9a9da3a4a4a39c9a9d9994968e908f808080808080808080808080808080808f908e9694999d9a9ca3a4a4a39c999c9993948d8f8e808080808080808080808080808080808e8f8d9493999c999ca3a4a4a39c999c9993958d908e808080808080808080808080808080808e908d9593999c999ca3a4a4a39c999c9993968e908f808080808080808080808080808080808f908e9693999c999ca3a4a4a39c999c9993958e908e808080808080808080808080808080808e908e9593999c999ca3a4a4a39c9a9e9a94978f918f808080808080808080808080808080808f918f97949a9e9a9ca3a4a4a39c999d9994978e918f808080808080808080808080808080808f918e9794999d999ca3a4a4a39c999d9993968e918f808080808080808080808080808080808f918e9693999d999ca3a4a4a39d999d9994978f918f808080808080808080808080808080808f918f9794999d999da3a4
def v : Nat := 0x807f7f808080808080808080808080807f808080807f808080808080808080808080807f7f807f8080808080808080808080808080808080808080808080808080808080808080808080807f7e7f8080808080808080808080808080807f80807f8080808080808080808080808080807f7e7e7e7f80808080808080808080807f807f7f7f7f7f7f807f80808080808080808080807f7e7e7f7f808080808080808080808080808080808080808080808080808080808080808080807f7f7f7f7f80808080808080808080808080808080808080808080808080808080808080807f7f7f7f7f808080808080808080808080808080808080808080808080808080808080808080807f7f7f8080808080808080808080808080808080808080808080808080808080808080808080807f7e7e7f80808080808080808080807f80807f7f7f7f80807f80808080808080808080807f7e7e7e7e7f808080808080808080808080807f7f7f7f7f7f808080808080808080808080807f7e7e7d7e7e80808080808080808080808080808080808080808080808080808080808080807e7e7d7f7f808080808080808080808080808080808080808080808080808080808080808080807f7f7e7f808080808080808080808080808080808080808080808080808080808080808080807f7e7f7f808080808080808080808080808080808080808080808080808080808080808080807f7f7f7e7f80808080808080808080808080808080808080808080808080808080808080807f7e7f7e7e7f80808080808080808080808080808080808080808080808080808080808080807f7e7e7e7e808080808080808080808080808080808080808080808080808080808080808080807e7e7f7e7f80808080808080808080808080808080808080808080808080808080808080807f7e7f7f7f808080808080808080808080808080808080808080808080808080808080808080807f7f7f7f808080808080808080808080808080808080808080808080808080808080808080807f7f7f7e7f80808080808080808080808080808080808080808080808080808080808080807f7e7f7e7e808080808080808080808080808080808080808080808080808080808080808080807e7e7e7e7f80808080808080808080808080808080808080808080808080808080808080807f7e7e7f7e7f80808080808080808080808080808080808080808080808080808080808080807f7e7f7f7f808080808080808080808080808080808080808080808080808080808080808080807f7f7e7f808080808080808080808080808080808080808080808080808080808080808080807f7e7f7f808080808080808080808080808080808080808080808080808080808080808080807f7f7d7e7e80808080808080808080808080808080808080808080808080808080808080807e7e7d7e7e7f808080808080808080808080807f7f7f7f7f7f808080808080808080808080807f7e7e7e7e7f80808080808080808080807f80807f7f7f7f80807f80808080808080808080807f7e7e7f8080808080808080808080808080808080808080808080808080808080808080808080807f7f7f808080808080808080808080808080808080808080808080808080808080808080807f7f7f7f7f80808080808080808080808080808080808080808080808080808080808080807f7f7f7f7f808080808080808080808080808080808080808080808080808080808080808080807f7f7e7e7f80808080808080808080807f807f7f7f7f7f7f807f80808080808080808080807f7e7e7e7f8080808080808080808080808080807f80807f8080808080808080808080808080807f7e7f8080808080808080808080808080808080808080808080808080808080808080808080807f807f7f808080808080808080808080807f808080807f808080808080808080808080807f7f80
def good (a : Nat) := (2*a==38-1) || H2PoolDual.rowBound 38 a table m u v
theorem checked0 : every 4 (fun k => good (0+k))=true := by decide +kernel
theorem checked4 : every 4 (fun k => good (4+k))=true := by decide +kernel
theorem checked8 : every 4 (fun k => good (8+k))=true := by decide +kernel
theorem checked12 : every 4 (fun k => good (12+k))=true := by decide +kernel
theorem checked16 : every 4 (fun k => good (16+k))=true := by decide +kernel
theorem checked20 : every 4 (fun k => good (20+k))=true := by decide +kernel
theorem checked24 : every 4 (fun k => good (24+k))=true := by decide +kernel
theorem checked28 : every 4 (fun k => good (28+k))=true := by decide +kernel
theorem checked32 : every 4 (fun k => good (32+k))=true := by decide +kernel
theorem checked36 : every 2 (fun k => good (36+k))=true := by decide +kernel
theorem all_rows (a : Fin 38) : good a.val=true := by
  by_cases h0 : a.val < 4
  · have step := List.all_eq_true.mp checked0 (a.val-0) (List.mem_range.mpr (by omega))
    simpa only [show 0+(a.val-0)=a.val by omega] using step
  by_cases h4 : a.val < 8
  · have step := List.all_eq_true.mp checked4 (a.val-4) (List.mem_range.mpr (by omega))
    simpa only [show 4+(a.val-4)=a.val by omega] using step
  by_cases h8 : a.val < 12
  · have step := List.all_eq_true.mp checked8 (a.val-8) (List.mem_range.mpr (by omega))
    simpa only [show 8+(a.val-8)=a.val by omega] using step
  by_cases h12 : a.val < 16
  · have step := List.all_eq_true.mp checked12 (a.val-12) (List.mem_range.mpr (by omega))
    simpa only [show 12+(a.val-12)=a.val by omega] using step
  by_cases h16 : a.val < 20
  · have step := List.all_eq_true.mp checked16 (a.val-16) (List.mem_range.mpr (by omega))
    simpa only [show 16+(a.val-16)=a.val by omega] using step
  by_cases h20 : a.val < 24
  · have step := List.all_eq_true.mp checked20 (a.val-20) (List.mem_range.mpr (by omega))
    simpa only [show 20+(a.val-20)=a.val by omega] using step
  by_cases h24 : a.val < 28
  · have step := List.all_eq_true.mp checked24 (a.val-24) (List.mem_range.mpr (by omega))
    simpa only [show 24+(a.val-24)=a.val by omega] using step
  by_cases h28 : a.val < 32
  · have step := List.all_eq_true.mp checked28 (a.val-28) (List.mem_range.mpr (by omega))
    simpa only [show 28+(a.val-28)=a.val by omega] using step
  by_cases h32 : a.val < 36
  · have step := List.all_eq_true.mp checked32 (a.val-32) (List.mem_range.mpr (by omega))
    simpa only [show 32+(a.val-32)=a.val by omega] using step
  by_cases h36 : a.val < 38
  · have step := List.all_eq_true.mp checked36 (a.val-36) (List.mem_range.mpr (by omega))
    simpa only [show 36+(a.val-36)=a.val by omega] using step
  exact False.elim (by have := a.isLt; omega)
theorem trials (p : Equiv.Perm (Fin 38)) (turn : Fin.revPerm*p*Fin.revPerm=p) :
    ∃ x : Fin 38, ∃ s : Finset (Fin 38), (∀ y∈s, H2LongRows.legal x y) ∧
      3*s.card < ∑ y∈s,(OMAHalfTurnPrice.colors (p*Equiv.swap x y) \ OMAHalfTurnPrice.colors p).card := by
  exact H2PoolReplay.trials (n:=38) (by decide) 27 (by decide) 251 m owners table u v
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (fun a ha => by have step := all_rows a; simpa [good,ha] using step)
    (at_allowed (n:=38) (f:=fun a => H2PoolDual.surplus 38 a 251 u v) (by decide +kernel)) p turn
end H2Pooled38
end

noncomputable section
namespace H2Pooled40
open H2MidPackFast H2MidCondFast H2PoolDual
def m : Array Nat := #[0xfffffffffe00000000000000000000007ffffffdfe00000000000000000000003fffdfbbbe00000000000000000000001ffdfdfff600000000000000000000000fffef5fde000000000000000000000007f7b98f7a0000000000000000000000037ed4ddec000000000000000000000001fb97bdbc000000000000000000000000f439aed20000000000000000000000007de57b5c000000000000000000000000222907720000000000000000000000001274f1a400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000]
def owners : Nat := 0x28000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000a00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000028027000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000a000009c0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000028000000027026000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000a000000000009c0000980000000000000000000000000000000000000000000000000000000000000000000000000000000028000000000000027000000026025000000000000000000000000000000000000000000000000000000000000000000000a000000000000000009c0000000000980000940000000000000000000000000000000000000000000000000000000028000000000000000000027000000000000026000000025024000000000000000000000000000000000000000000a000000000000000000000009c0000000000000000980000000000940000900000000000000000000000000028000000000000000000000000027000000000000000000026000000000000025000000024023000000000a000000000000000000000000000009c00000000000000000000009800000000000000009400000000289000008c0000000000000000000000027000000000000000000000000026000000000000000000a250000000000000240000000230220000009c00000000000000000000000000009800000000280000000000009400000000000000009000000270008c0000880000000000000000000026a000000000000000000000000250000000000000009c0024000000000000023000000028021000980000000000000000000000000000940000027000000000000000900000a000000000008c00260000008800008400000000000000009e5000000000000028000000000024000000000000980000023000000000000022027000021020a000000000000000000000000000009000260000000000000000009c00280000000000008a5000000000840000800000000000980024000000a270000000000000000230000000009400000000220000000000280210009c002091f0000000000000000000000000008e5000a000000000009a70008800000000000000248400000000288000007c00009400009e3026000000000000000000a000220000009000000000000270000250009800280000008df01e0000000000000000009c0024a000000000269400000000008400000000280270008000000000007c0000980000a250220000009c00000000000000280210008c0026000000027024a0000000000001f00088002801d0009c0000000000a23000865000900028027000000026a00000000028000000a000289400008c00249800000270000000000000000000009e502688000000000092700001f0000000009c001e9400000270000000009c00260270009c00000250000000009800007c00000210009000269400008a300074000000002000000002502600000000000099f0008c00269400009800269000000000008250000000000000000210249400007c000000000002500000000090002094000000002286500000002400000002500094000000000090000088001e0210008c002400000001d0000000009000000230000000008400000000009000008c002488000090002475f00002300080000000002200000000001e00000000000086300088002001d0008c00000000000230000210008c00000000008df0008800000000008400000000220000000000200000008a100000000000002200000001d00000000000002279f0008800000210000000200000000000008400007c000000000080000000000000000084000001f0200210000000008400000210000000007c00000000000000207400000000000000008000000000000000000000007dd00080000000000000000001f02000000000000074000000000000000078000001f00000000001d00000001e00000001f0000000007c000079f00000000000000000000000000000000000000078000000000000001e00000000000078000000000001d00000001e00000000000074000000000000000000000000000000000074000000000000000000000000000001d000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
def table : Nat := 0x8776766576656554766565546554544376656554655454436554544354434332766565546554544365545443544343326554544354434332544343324332322176656554655454436554544354434332655454435443433254434332433232216554544354434332544343324332322154434332433232214332322132212110
def u : Nat := 0xa6a39ea19e97989993968d8f808080808080808080808080808080808f8d96939998979ea19ea3a6a6a39ea19e97989a93978d8f808080808080808080808080808080808f8d97939a98979ea19ea3a6a6a39ea19e97979993968d8e808080808080808080808080808080808e8d96939997979ea19ea3a6a6a39ea19e98979993968d8f808080808080808080808080808080808f8d96939997989ea19ea3a6a6a39ea19e97979992968c8f808080808080808080808080808080808f8c96929997979ea19ea3a6a6a39ea19e98979892958d8e808080808080808080808080808080808e8d95929897989ea19ea3a6a6a39ea19e97979892958d8e808080808080808080808080808080808e8d95929897979ea19ea3a6a6a39ea19e97979893968d8e808080808080808080808080808080808e8d96939897979ea19ea3a6a6a39ea19e98979893968d8e808080808080808080808080808080808e8d96939897989ea19ea3a6a6a39ea19e98989993968d8f808080808080808080808080808080808f8d96939998989ea19ea3a6a6a39ea19e97979891948c8e808080808080808080808080808080808e8c94919897979ea19ea3a6a6a39ea19e97979892958c8e808080808080808080808080808080808e8c95929897979ea19ea3a6a6a39ea19e97979892958c8e808080808080808080808080808080808e8c95929897979ea19ea3a6a6a39ea19e97979892958c8e808080808080808080808080808080808e8c95929897979ea19ea3a6a6a39ea19e97979892958c8e808080808080808080808080808080808e8c95929897979ea19ea3a6a6a39ea19e97979892958d8e808080808080808080808080808080808e8d95929897979ea19ea3a6a6a39ea19e97979892958d8e808080808080808080808080808080808e8d95929897979ea19ea3a6a6a39ea19e97979892948c8d808080808080808080808080808080808d8c94929897979ea19ea3a6a6a39ea19e97989892958c8e808080808080808080808080808080808e8c95929898979ea19ea3a6a6a39ea19e98979792958c8e808080808080808080808080808080808e8c95929797989ea19ea3a6a6a39ea19e98979792958c8e808080808080808080808080808080808e8c95929797989ea19ea3a6a6a39ea19e97989892958c8e808080808080808080808080808080808e8c95929898979ea19ea3a6a6a39ea19e97979892948c8d808080808080808080808080808080808d8c94929897979ea19ea3a6a6a39ea19e97979892958d8e808080808080808080808080808080808e8d95929897979ea19ea3a6a6a39ea19e97979892958d8e808080808080808080808080808080808e8d95929897979ea19ea3a6a6a39ea19e97979892958c8e808080808080808080808080808080808e8c95929897979ea19ea3a6a6a39ea19e97979892958c8e808080808080808080808080808080808e8c95929897979ea19ea3a6a6a39ea19e97979892958c8e808080808080808080808080808080808e8c95929897979ea19ea3a6a6a39ea19e97979892958c8e808080808080808080808080808080808e8c95929897979ea19ea3a6a6a39ea19e97979891948c8e808080808080808080808080808080808e8c94919897979ea19ea3a6a6a39ea19e98989993968d8f808080808080808080808080808080808f8d96939998989ea19ea3a6a6a39ea19e98979893968d8e808080808080808080808080808080808e8d96939897989ea19ea3a6a6a39ea19e97979893968d8e808080808080808080808080808080808e8d96939897979ea19ea3a6a6a39ea19e97979892958d8e808080808080808080808080808080808e8d95929897979ea19ea3a6a6a39ea19e98979892958d8e808080808080808080808080808080808e8d95929897989ea19ea3a6a6a39ea19e97979992968c8f808080808080808080808080808080808f8c96929997979ea19ea3a6a6a39ea19e98979993968d8f808080808080808080808080808080808f8d96939997989ea19ea3a6a6a39ea19e97979993968d8e808080808080808080808080808080808e8d96939997979ea19ea3a6a6a39ea19e97989a93978d8f808080808080808080808080808080808f8d97939a98979ea19ea3a6a6a39ea19e97989993968d8f808080808080808080808080808080808f8d96939998979ea19ea3a6
def v : Nat := 0x807f7f808080808080808080808080808080808080808080808080808080808080808080807f7f807e807f7f80808080808080808080808080808080808080808080808080808080808080807f7f807e7e7f807f80808080808080808080808080808080808080808080808080808080808080807f807f7e7e7e7f808080808080808080808080808080808080808080808080808080808080808080807f7e7e7e7e7f808080808080808080808080808080808080808080808080808080808080808080807f7e7e7e7f7f808080808080808080808080808080808080808080808080808080808080808080807f7f7e7e7e7f808080808080808080808080808080808080808080808080808080808080808080807f7e7e7e7e7f7e80808080808080808080808080808080808080808080808080808080808080807e7f7e7e7e7e7e7f80808080808080808080808080808080808080808080808080808080808080807f7e7e7e7d7d7e7f7f80808080808080808080808080807f7f80808080808080808080808080807f7f7e7d7d7e7f7f808080808080808080808080808080808080808080808080808080808080808080807f7f7e7e7e7f7f80808080808080808080808080808080808080808080808080808080808080807f7f7e7e7e7e7f808080808080808080808080808080808080808080808080808080808080808080807f7e7e7e7e7f808080808080808080808080808080808080808080808080808080808080808080807f7e7e7e7e7f808080808080808080808080808080808080808080808080808080808080808080807f7e7e7e7e7f7f80808080808080808080808080808080808080808080808080808080808080807f7f7e7e7e7e7f7f80808080808080808080808080808080808080808080808080808080808080807f7f7e7e7f7f7f808080808080808080808080808080808080808080808080808080808080808080807f7f7f7e7e7f7f80808080808080808080808080808080808080808080808080808080808080807f7f7e7e7e7f8080808080808080808080808080808080808080808080808080808080808080808080807f7e7e7f8080808080808080808080808080808080808080808080808080808080808080808080807f7e7e7e7f7f80808080808080808080808080808080808080808080808080808080808080807f7f7e7e7f7f7f808080808080808080808080808080808080808080808080808080808080808080807f7f7f7e7e7f7f80808080808080808080808080808080808080808080808080808080808080807f7f7e7e7e7e7f7f80808080808080808080808080808080808080808080808080808080808080807f7f7e7e7e7e7f808080808080808080808080808080808080808080808080808080808080808080807f7e7e7e7e7f808080808080808080808080808080808080808080808080808080808080808080807f7e7e7e7e7f808080808080808080808080808080808080808080808080808080808080808080807f7e7e7e7e7f7f80808080808080808080808080808080808080808080808080808080808080807f7f7e7e7e7f7f808080808080808080808080808080808080808080808080808080808080808080807f7f7e7d7d7e7f7f80808080808080808080808080807f7f80808080808080808080808080807f7f7e7d7d7e7e7e7f80808080808080808080808080808080808080808080808080808080808080807f7e7e7e7e7e7f7e80808080808080808080808080808080808080808080808080808080808080807e7f7e7e7e7e7f808080808080808080808080808080808080808080808080808080808080808080807f7e7e7e7f7f808080808080808080808080808080808080808080808080808080808080808080807f7f7e7e7e7f808080808080808080808080808080808080808080808080808080808080808080807f7e7e7e7e7f808080808080808080808080808080808080808080808080808080808080808080807f7e7e7e7f807f80808080808080808080808080808080808080808080808080808080808080807f807f7e7e807f7f80808080808080808080808080808080808080808080808080808080808080807f7f807e807f7f808080808080808080808080808080808080808080808080808080808080808080807f7f80
def good (a : Nat) := (2*a==40-1) || H2PoolDual.rowBound 40 a table m u v
theorem checked0 : every 4 (fun k => good (0+k))=true := by decide +kernel
theorem checked4 : every 4 (fun k => good (4+k))=true := by decide +kernel
theorem checked8 : every 4 (fun k => good (8+k))=true := by decide +kernel
theorem checked12 : every 4 (fun k => good (12+k))=true := by decide +kernel
theorem checked16 : every 4 (fun k => good (16+k))=true := by decide +kernel
theorem checked20 : every 4 (fun k => good (20+k))=true := by decide +kernel
theorem checked24 : every 4 (fun k => good (24+k))=true := by decide +kernel
theorem checked28 : every 4 (fun k => good (28+k))=true := by decide +kernel
theorem checked32 : every 4 (fun k => good (32+k))=true := by decide +kernel
theorem checked36 : every 4 (fun k => good (36+k))=true := by decide +kernel
theorem all_rows (a : Fin 40) : good a.val=true := by
  by_cases h0 : a.val < 4
  · have step := List.all_eq_true.mp checked0 (a.val-0) (List.mem_range.mpr (by omega))
    simpa only [show 0+(a.val-0)=a.val by omega] using step
  by_cases h4 : a.val < 8
  · have step := List.all_eq_true.mp checked4 (a.val-4) (List.mem_range.mpr (by omega))
    simpa only [show 4+(a.val-4)=a.val by omega] using step
  by_cases h8 : a.val < 12
  · have step := List.all_eq_true.mp checked8 (a.val-8) (List.mem_range.mpr (by omega))
    simpa only [show 8+(a.val-8)=a.val by omega] using step
  by_cases h12 : a.val < 16
  · have step := List.all_eq_true.mp checked12 (a.val-12) (List.mem_range.mpr (by omega))
    simpa only [show 12+(a.val-12)=a.val by omega] using step
  by_cases h16 : a.val < 20
  · have step := List.all_eq_true.mp checked16 (a.val-16) (List.mem_range.mpr (by omega))
    simpa only [show 16+(a.val-16)=a.val by omega] using step
  by_cases h20 : a.val < 24
  · have step := List.all_eq_true.mp checked20 (a.val-20) (List.mem_range.mpr (by omega))
    simpa only [show 20+(a.val-20)=a.val by omega] using step
  by_cases h24 : a.val < 28
  · have step := List.all_eq_true.mp checked24 (a.val-24) (List.mem_range.mpr (by omega))
    simpa only [show 24+(a.val-24)=a.val by omega] using step
  by_cases h28 : a.val < 32
  · have step := List.all_eq_true.mp checked28 (a.val-28) (List.mem_range.mpr (by omega))
    simpa only [show 28+(a.val-28)=a.val by omega] using step
  by_cases h32 : a.val < 36
  · have step := List.all_eq_true.mp checked32 (a.val-32) (List.mem_range.mpr (by omega))
    simpa only [show 32+(a.val-32)=a.val by omega] using step
  by_cases h36 : a.val < 40
  · have step := List.all_eq_true.mp checked36 (a.val-36) (List.mem_range.mpr (by omega))
    simpa only [show 36+(a.val-36)=a.val by omega] using step
  exact False.elim (by have := a.isLt; omega)
theorem trials (p : Equiv.Perm (Fin 40)) (turn : Fin.revPerm*p*Fin.revPerm=p) :
    ∃ x : Fin 40, ∃ s : Finset (Fin 40), (∀ y∈s, H2LongRows.legal x y) ∧
      3*s.card < ∑ y∈s,(OMAHalfTurnPrice.colors (p*Equiv.swap x y) \ OMAHalfTurnPrice.colors p).card := by
  exact H2PoolReplay.trials (n:=40) (by decide) 28 (by decide) 281 m owners table u v
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (fun a ha => by have step := all_rows a; simpa [good,ha] using step)
    (at_allowed (n:=40) (f:=fun a => H2PoolDual.surplus 40 a 281 u v) (by decide +kernel)) p turn
end H2Pooled40
end

noncomputable section
namespace H2Pooled42
open H2MidPackFast H2MidCondFast H2PoolDual
def m : Array Nat := #[0x3fffffffffe0000000000000000000001ffffff7ffe0000000000000000000000ffffbf9ffe00000000000000000000007ffffefdee00000000000000000000003fdfc6abbe00000000000000000000001f7d7dfef600000000000000000000000ffdef5fde000000000000000000000007f5398f7a0000000000000000000000037ed4ddec000000000000000000000001b995b52c000000000000000000000000c439aed20000000000000000000000007de57b5c000000000000000000000000022906720000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000]
def owners : Nat := 0x2a000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000a8000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002a029000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000a80000a4000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002a000000029028000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000a80000000000a40000a0000000000000000000000000000000000000000000000000000000000000000000000000000000000000002a000000000000029000000028027000000000000000000000000000000000000000000000000000000000000000000000000000a80000000000000000a40000000000a000009c000000000000000000000000000000000000000000000000000000000000002a000000000000000000029000000000000028000000027026000000000000000000000000000000000000000000000000a80000000000000000000000a40000000000000000a000000000009c000098000000000000000000000000000000002a000000000000000000000000029000000000000000000028000000000000027000000026025000000000000000a80000000000000000000000000000a40000000000000000000000a000000000000000009c000000000098002a940000000000000000000000000000029000000000000000000000000028000000000000000000027000a80000000026000000025024000000000000a40000000000000000000000000000a0000000000000002a0000009c0000000000000000980000000000969000900000000000000000000000000028000000a80000000000000000027000000000000000000026a4000000000002500000002402300000002aa000000000000000000000000000009c0000000000029000000000980000000000000000a800000000289000008c0000000000000000000000027000a4000000000000000000002a000000000000000000a250000000000000240000000230220290009c0000000000a80000000000000000980000000028000000000000940000000000a4000090002a0270008c0000880000000000000000000026a00000000000000000029000aa50000000000000009c002400000000000002300000002802100098002aa40000000000000000000000940000027000000000000000900000a800000290008c00260000008800008400000000000000009e502a000000000028a40000000024000000000000980000023000a80000000022027000029020a0000000000000000000002a000000900026000000000000a400009c0028000000a800008a500000000084000080000002900098002a000000a27000000000000000023000000000a800000000220000000000280210009c002a91f000029000000000000000000000aa5000a00000000000a6700088002a000000000024840000000028aa90007c00009400009e302a000000000000a40000a8002200000090002a000000029000aa500098002a000000a9f02aa400000000000000009c0024a29000000026940000000000a400000000280270008290000000007c0000a40000a250220290009c0000a40000029028a610008c0026000000027024a0000000000001f0008800280000009c0000000000a23000865000900028027000000026a00000000028000000a000289400008c00240000000270000000000000000000009e502688000000000092700001f0000000009c001e9400000000000000009c00260270009c00000250000000009800007c00000210009000269400008a300000000000002000000002502600000000000099f0008c00269400009800269000000000008000000000000000000210249400007c000000000002500000000090002094000000002202500000002400000002500094000000000090000088001e0210008c00240000000000000000009000000230000000008400000000009000008c002488000090002401f00002300080000000002200000000001e0000000000008630008800200000008c00000000000230000210008c00000000008df0008800000000000000000000220000000000200000008a100000000000002200000000000000000000002279f0008800000210000000200000000000000000007c000000000080000000000000000084000001f0200000000000008400000210000000007c00000000000000200000000000000000008000000000000000000000007c000080000000000000000001f02000000000000000000000000000000078000001f00000000000000000001e00000001f0000000007c000001f00000000000000000000000000000000000000078000000000000001e00000000000078000000000000000000001e000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
def table : Nat := 0x8776766576656554766565546554544376656554655454436554544354434332766565546554544365545443544343326554544354434332544343324332322176656554655454436554544354434332655454435443433254434332433232216554544354434332544343324332322154434332433232214332322132212110
def u : Nat := 0xa8a5a2a19a9fa098999492978c808080808080808080808080808080808c9792949998a09f9aa1a2a5a8a8a5a2a19a9f9f98989391968b808080808080808080808080808080808b96919398989f9f9aa1a2a5a8a8a5a2a1999f9f97989391968b808080808080808080808080808080808b96919398979f9f99a1a2a5a8a8a5a2a1989f9f97989391968b808080808080808080808080808080808b96919398979f9f98a1a2a5a8a8a5a2a1999f9f98989391968b808080808080808080808080808080808b96919398989f9f99a1a2a5a8a8a5a2a1999e9f97979391968b808080808080808080808080808080808b96919397979f9e99a1a2a5a8a8a5a2a1999f9f97989290978c808080808080808080808080808080808c97909298979f9f99a1a2a5a8a8a5a2a1999f9f97979391968c808080808080808080808080808080808c96919397979f9f99a1a2a5a8a8a5a2a1999f9e97979390968b808080808080808080808080808080808b96909397979e9f99a1a2a5a8a8a5a2a1999f9f98979290968b808080808080808080808080808080808b96909297989f9f99a1a2a5a8a8a5a2a1999f9f98989391958c808080808080808080808080808080808c95919398989f9f99a1a2a5a8a8a5a2a1999f9f97979290958b808080808080808080808080808080808b95909297979f9f99a1a2a5a8a8a5a2a1989f9f97989391968c808080808080808080808080808080808c96919398979f9f98a1a2a5a8a8a5a2a2999fa098989391968a808080808080808080808080808080808a9691939898a09f99a2a2a5a8a8a5a2a1999f9f97989391958c808080808080808080808080808080808c95919398979f9f99a1a2a5a8a8a5a2a1999f9f97979391968c808080808080808080808080808080808c96919397979f9f99a1a2a5a8a8a5a2a1989f9f98989290968a808080808080808080808080808080808a96909298989f9f98a1a2a5a8a8a5a2a1989f9e97979391968b808080808080808080808080808080808b96919397979e9f98a1a2a5a8a8a5a2a1989f9f97989390968b808080808080808080808080808080808b96909398979f9f98a1a2a5a8a8a5a2a1989f9f97989391958b808080808080808080808080808080808b95919398979f9f98a1a2a5a8a8a5a2a1999fa098999491978c808080808080808080808080808080808c9791949998a09f99a1a2a5a8a8a5a2a1999fa098999491978c808080808080808080808080808080808c9791949998a09f99a1a2a5a8a8a5a2a1989f9f97989391958b808080808080808080808080808080808b95919398979f9f98a1a2a5a8a8a5a2a1989f9f97989390968b808080808080808080808080808080808b96909398979f9f98a1a2a5a8a8a5a2a1989f9e97979391968b808080808080808080808080808080808b96919397979e9f98a1a2a5a8a8a5a2a1989f9f98989290968a808080808080808080808080808080808a96909298989f9f98a1a2a5a8a8a5a2a1999f9f97979391968c808080808080808080808080808080808c96919397979f9f99a1a2a5a8a8a5a2a1999f9f97989391958c808080808080808080808080808080808c95919398979f9f99a1a2a5a8a8a5a2a2999fa098989391968a808080808080808080808080808080808a9691939898a09f99a2a2a5a8a8a5a2a1989f9f97989391968c808080808080808080808080808080808c96919398979f9f98a1a2a5a8a8a5a2a1999f9f97979290958b808080808080808080808080808080808b95909297979f9f99a1a2a5a8a8a5a2a1999f9f98989391958c808080808080808080808080808080808c95919398989f9f99a1a2a5a8a8a5a2a1999f9f98979290968b808080808080808080808080808080808b96909297989f9f99a1a2a5a8a8a5a2a1999f9e97979390968b808080808080808080808080808080808b96909397979e9f99a1a2a5a8a8a5a2a1999f9f97979391968c808080808080808080808080808080808c96919397979f9f99a1a2a5a8a8a5a2a1999f9f97989290978c808080808080808080808080808080808c97909298979f9f99a1a2a5a8a8a5a2a1999e9f97979391968b808080808080808080808080808080808b96919397979f9e99a1a2a5a8a8a5a2a1999f9f98989391968b808080808080808080808080808080808b96919398989f9f99a1a2a5a8a8a5a2a1989f9f97989391968b808080808080808080808080808080808b96919398979f9f98a1a2a5a8a8a5a2a1999f9f97989391968b808080808080808080808080808080808b96919398979f9f99a1a2a5a8a8a5a2a19a9f9f98989391968b808080808080808080808080808080808b96919398989f9f9aa1a2a5a8a8a5a2a19a9fa098999492978c808080808080808080808080808080808c9792949998a09f9aa1a2a5a8
def v : Nat := 0x807e7e7f7f80808080808080808080808080808080808080808080808080808080808080807f7f7e7e807e807f8080808080808080808080808080808080808080808080808080808080808080808080807f807e7e7f807f808080808080808080808080808080808080808080808080808080808080808080807f807f7e7e7e7f8080808080808080808080808080808080808080808080808080808080808080808080807f7e7e7e7e7f7f808080808080808080808080808080808080808080808080808080808080808080807f7f7e7e7e7e7f8080808080808080808080808080808080808080808080808080808080808080808080807f7e7e7d7e7e7f808080808080808080808080808080808080808080808080808080808080808080807f7e7e7d7d7e7e7e808080808080808080808080808080808080808080808080808080808080808080807e7e7e7d7e7e7f7f808080808080808080808080808080808080808080808080808080808080808080807f7f7e7e7d7e7f7f808080808080808080808080808080808080808080808080808080808080808080807f7f7e7d7d7e7e7f7f80808080808080808080808080808080808080808080808080808080808080807f7f7e7e7d7d7e7f8080808080808080808080808080808080808080808080808080808080808080808080807f7e7d7d7d7e7e7f80808080808080808080808080808080808080808080808080808080808080807f7e7e7d7d7d7d7e7f8080808080808080808080807f807f807f7f807f807f8080808080808080808080807f7e7d7d7d7e7e7f7f80808080808080808080808080808080808080808080808080808080808080807f7f7e7e7d7d7e7e7f807f8080808080808080808080808080808080808080808080808080808080807f807f7e7e7d7e7e7e7f808080808080808080808080808080808080808080808080808080808080808080807f7e7e7e7e7d7f7f7f80808080808080808080808080808080808080808080808080808080808080807f7f7f7d7e7d7e7e7f808080808080808080808080808080808080808080808080808080808080808080807f7e7e7d7d7e7f7e7f80808080808080808080808080808080808080808080808080808080808080807f7e7f7e7d7d7d7e7f7f7f8080808080808080808080808080808080808080808080808080808080807f7f7f7e7d7d7d7d7e7f7f7f8080808080808080808080808080808080808080808080808080808080807f7f7f7e7d7d7d7e7f7e7f80808080808080808080808080808080808080808080808080808080808080807f7e7f7e7d7d7e7e7f808080808080808080808080808080808080808080808080808080808080808080807f7e7e7d7e7d7f7f7f80808080808080808080808080808080808080808080808080808080808080807f7f7f7d7e7e7e7e7f808080808080808080808080808080808080808080808080808080808080808080807f7e7e7e7d7e7e7f807f8080808080808080808080808080808080808080808080808080808080807f807f7e7e7d7d7e7e7f7f80808080808080808080808080808080808080808080808080808080808080807f7f7e7e7d7d7d7e7f8080808080808080808080807f807f807f7f807f807f8080808080808080808080807f7e7d7d7d7d7e7e7f80808080808080808080808080808080808080808080808080808080808080807f7e7e7d7d7d7e7f8080808080808080808080808080808080808080808080808080808080808080808080807f7e7d7d7e7e7f7f80808080808080808080808080808080808080808080808080808080808080807f7f7e7e7d7d7e7f7f808080808080808080808080808080808080808080808080808080808080808080807f7f7e7d7e7e7f7f808080808080808080808080808080808080808080808080808080808080808080807f7f7e7e7d7e7e7e808080808080808080808080808080808080808080808080808080808080808080807e7e7e7d7d7e7e7f808080808080808080808080808080808080808080808080808080808080808080807f7e7e7d7e7e7f8080808080808080808080808080808080808080808080808080808080808080808080807f7e7e7e7e7f7f808080808080808080808080808080808080808080808080808080808080808080807f7f7e7e7e7e7f8080808080808080808080808080808080808080808080808080808080808080808080807f7e7e7e7f807f808080808080808080808080808080808080808080808080808080808080808080807f807f7e7e807f8080808080808080808080808080808080808080808080808080808080808080808080807f807e807e7e7f7f80808080808080808080808080808080808080808080808080808080808080807f7f7e7e80
def good (a : Nat) := (2*a==42-1) || H2PoolDual.rowBound 42 a table m u v
theorem checked0 : every 4 (fun k => good (0+k))=true := by decide +kernel
theorem checked4 : every 4 (fun k => good (4+k))=true := by decide +kernel
theorem checked8 : every 4 (fun k => good (8+k))=true := by decide +kernel
theorem checked12 : every 4 (fun k => good (12+k))=true := by decide +kernel
theorem checked16 : every 4 (fun k => good (16+k))=true := by decide +kernel
theorem checked20 : every 4 (fun k => good (20+k))=true := by decide +kernel
theorem checked24 : every 4 (fun k => good (24+k))=true := by decide +kernel
theorem checked28 : every 4 (fun k => good (28+k))=true := by decide +kernel
theorem checked32 : every 4 (fun k => good (32+k))=true := by decide +kernel
theorem checked36 : every 4 (fun k => good (36+k))=true := by decide +kernel
theorem checked40 : every 2 (fun k => good (40+k))=true := by decide +kernel
theorem all_rows (a : Fin 42) : good a.val=true := by
  by_cases h0 : a.val < 4
  · have step := List.all_eq_true.mp checked0 (a.val-0) (List.mem_range.mpr (by omega))
    simpa only [show 0+(a.val-0)=a.val by omega] using step
  by_cases h4 : a.val < 8
  · have step := List.all_eq_true.mp checked4 (a.val-4) (List.mem_range.mpr (by omega))
    simpa only [show 4+(a.val-4)=a.val by omega] using step
  by_cases h8 : a.val < 12
  · have step := List.all_eq_true.mp checked8 (a.val-8) (List.mem_range.mpr (by omega))
    simpa only [show 8+(a.val-8)=a.val by omega] using step
  by_cases h12 : a.val < 16
  · have step := List.all_eq_true.mp checked12 (a.val-12) (List.mem_range.mpr (by omega))
    simpa only [show 12+(a.val-12)=a.val by omega] using step
  by_cases h16 : a.val < 20
  · have step := List.all_eq_true.mp checked16 (a.val-16) (List.mem_range.mpr (by omega))
    simpa only [show 16+(a.val-16)=a.val by omega] using step
  by_cases h20 : a.val < 24
  · have step := List.all_eq_true.mp checked20 (a.val-20) (List.mem_range.mpr (by omega))
    simpa only [show 20+(a.val-20)=a.val by omega] using step
  by_cases h24 : a.val < 28
  · have step := List.all_eq_true.mp checked24 (a.val-24) (List.mem_range.mpr (by omega))
    simpa only [show 24+(a.val-24)=a.val by omega] using step
  by_cases h28 : a.val < 32
  · have step := List.all_eq_true.mp checked28 (a.val-28) (List.mem_range.mpr (by omega))
    simpa only [show 28+(a.val-28)=a.val by omega] using step
  by_cases h32 : a.val < 36
  · have step := List.all_eq_true.mp checked32 (a.val-32) (List.mem_range.mpr (by omega))
    simpa only [show 32+(a.val-32)=a.val by omega] using step
  by_cases h36 : a.val < 40
  · have step := List.all_eq_true.mp checked36 (a.val-36) (List.mem_range.mpr (by omega))
    simpa only [show 36+(a.val-36)=a.val by omega] using step
  by_cases h40 : a.val < 42
  · have step := List.all_eq_true.mp checked40 (a.val-40) (List.mem_range.mpr (by omega))
    simpa only [show 40+(a.val-40)=a.val by omega] using step
  exact False.elim (by have := a.isLt; omega)
theorem trials (p : Equiv.Perm (Fin 42)) (turn : Fin.revPerm*p*Fin.revPerm=p) :
    ∃ x : Fin 42, ∃ s : Finset (Fin 42), (∀ y∈s, H2LongRows.legal x y) ∧
      3*s.card < ∑ y∈s,(OMAHalfTurnPrice.colors (p*Equiv.swap x y) \ OMAHalfTurnPrice.colors p).card := by
  exact H2PoolReplay.trials (n:=42) (by decide) 29 (by decide) 315 m owners table u v
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (fun a ha => by have step := all_rows a; simpa [good,ha] using step)
    (at_allowed (n:=42) (f:=fun a => H2PoolDual.surplus 42 a 315 u v) (by decide +kernel)) p turn
end H2Pooled42
end

noncomputable section
namespace H2Pooled44
open H2MidPackFast H2MidCondFast H2PoolDual
def m : Array Nat := #[0xffffffffffe0000000000000000000007fffffff7be0000000000000000000003ffff7dd6f40000000000000000000001ffffff7fde0000000000000000000000ffffbb9f6a00000000000000000000007ff6dafdec00000000000000000000003bdb06a3bc00000000000000000000001f7d3df6f200000000000000000000000ebde75b8e000000000000000000000007f5318f700000000000000000000000031ad499ac0000000000000000000000019995b52c0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000]
def owners : Nat := 0x2c000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000b0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002c02b000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000b00000ac000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002c00000002b02a000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000b00000000000ac0000a8000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002c00000000000002b00000002a029000000000000000000000000000000000000000000000000000000000000000000000000000000000b00000000000000000ac0000000000a80000a4000000000000000000000000000000000000000000000000000000000000000000002c00000000000000000002b00000000000002a000000029028000000000000000000000000000000000000000000000000000000b00000000000000000000000ac0000000000000000a80000000000a40000a0000000000000000000000000000000000000002c00000000000000000000000002b00000000000000000002a000000000000029000000028027000000000000000000000b00000000000000000000000000000ac0000000000000000000000a80000000000000000a40000000000a000009c002c00000000000000000000000000000002b00000000000000000000000002a000000000000000000029000000000b00028000000027026000000000000000000ac0000000000000000000000000000a8000000000000000000002ca40000000000000000a000000000009c00009ab00000000000000000000000000000002a000000000000b00000000000029000000000000000000028000000ac0000027000000026025000000000000000a8002c000000000000000000000000a4000000000000000002b000a000000000000000009c0000000000b0002a940000000000000000000000000000029000000000ac000000000000002800000000002c000000027000a80000000026000000025024000000000000a6b000000000000000000000b00000a0000000000000002a0000009c0000000000000000980000ac000096900090002c000000000000000000000028000000a8000000000000000002700002b000000000b00026a4000000000002500000002402300000002aa00000000000000000ac002c0000009c0000000000029000000000980000000000000000a80000000028b2b0008c0000000000000000000000027000a4000000000000000000002c000000ac0000000000a25000000000000024000000023022029000b00000000000aab00000000000000098000000002800000000002c940000000000a40000ac002a0270008c0000880000000000b00000000026a0000000000002b000029000aa500000002c0000009c0024000000000000023000ac0028021000b0002aa4000000000000000000000094000002b02c000000000000900000a800000290008c0026b00000ac00008400000000000000009e502c000000000028a6b000000024000000b00000980000023000a80000ac002c027000029000a00000000000b0000002b02a00000090002c000000000000a40000b00028000000a8002c8a5000000000b2b00000002c029000b0002c000000ae700000000000000002300002b000a80000000022000000ac00280210009c0000900000029000000000ac0000000000aab000a00000ac0000a6b000ac002a0000000000248400000000280290000000009400009e302a000000000000a40000a8002200000090002a000000029000aa5000980000000000a80000a400000000000000009c0024a29000000026940000000000a40000000028027000029000000000000000000000a250220290009c0000a40000029028a610008c0026000000027000a000000000000000008800000000009c0000000000a230008650009000280270000000260000000000280000000000289400000000240000000270000000000000000000009e50008800000000009270000000000000009c00009400000000000000009c00260270000000000250000000009800000000000210009000260000008a30000000000000000000000250260000000000009800008c00269400009800009000000000000000000000000000000210249400000000000000000250000000000000009400000000220250000000240000000000009400000000009000000000000210008c00240000000000000000000000000230000000008400000000000000008c00248800009000240000000230000000000000220000000000000000000000008630000000000000008c0000000000023000021000000000000000000000880000000000000000000022000000000000000000021000000000000022000000000000000000000022000000880000021000000000000000000000000000000000000000000000000000000000840000000000000000000000840000021000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
def table : Nat := 0x8776766576656554766565546554544376656554655454436554544354434332766565546554544365545443544343326554544354434332544343324332322176656554655454436554544354434332655454435443433254434332433232216554544354434332544343324332322154434332433232214332322132212110
def u : Nat := 0xaaa59ca59c9e969c999492928080808080808080808080808080808080808080929294999c969e9ca59ca5aaaaa59ca59c9d959b989492928080808080808080808080808080808080808080929294989b959d9ca59ca5aaaaa59ca59c9d959b999492928080808080808080808080808080808080808080929294999b959d9ca59ca5aaaaa59da59c9e959b999492928080808080808080808080808080808080808080929294999b959e9ca59da5aaaaa59ca59c9d949a999391918080808080808080808080808080808080808080919193999a949d9ca59ca5aaaaa59ca59c9d949b999391918080808080808080808080808080808080808080919193999b949d9ca59ca5aaaaa59ca59c9d959a999391918080808080808080808080808080808080808080919193999a959d9ca59ca5aaaaa59ca59c9d959b999392928080808080808080808080808080808080808080929293999b959d9ca59ca5aaaaa59ca59c9d959b989391928080808080808080808080808080808080808080929193989b959d9ca59ca5aaaaa59ca59c9d959b989291928080808080808080808080808080808080808080929192989b959d9ca59ca5aaaaa59ca59c9d959a989391918080808080808080808080808080808080808080919193989a959d9ca59ca5aaaaa59ca59c9d959a999291908080808080808080808080808080808080808080909192999a959d9ca59ca5aaaaa59ca59c9d959a989291918080808080808080808080808080808080808080919192989a959d9ca59ca5aaaaa59ca59c9d949a989391918080808080808080808080808080808080808080919193989a949d9ca59ca5aaaaa59ca59c9d949c999392918080808080808080808080808080808080808080919293999c949d9ca59ca5aaaaa59ca59c9d949a989391918080808080808080808080808080808080808080919193989a949d9ca59ca5aaaaa59ca59c9d949a989391918080808080808080808080808080808080808080919193989a949d9ca59ca5aaaaa59da59c9e949b989492928080808080808080808080808080808080808080929294989b949e9ca59da5aaaaa59ca59c9e949b989390908080808080808080808080808080808080808080909093989b949e9ca59ca5aaaaa59ca59c9d949a989291918080808080808080808080808080808080808080919192989a949d9ca59ca5aaaaa59da59d9e959b999392928080808080808080808080808080808080808080929293999b959e9da59da5aaaaa59ca59d9d959a989492928080808080808080808080808080808080808080929294989a959d9da59ca5aaaaa59ca59d9d959a989492928080808080808080808080808080808080808080929294989a959d9da59ca5aaaaa59da59d9e959b999392928080808080808080808080808080808080808080929293999b959e9da59da5aaaaa59ca59c9d949a989291918080808080808080808080808080808080808080919192989a949d9ca59ca5aaaaa59ca59c9e949b989390908080808080808080808080808080808080808080909093989b949e9ca59ca5aaaaa59da59c9e949b989492928080808080808080808080808080808080808080929294989b949e9ca59da5aaaaa59ca59c9d949a989391918080808080808080808080808080808080808080919193989a949d9ca59ca5aaaaa59ca59c9d949a989391918080808080808080808080808080808080808080919193989a949d9ca59ca5aaaaa59ca59c9d949c999392918080808080808080808080808080808080808080919293999c949d9ca59ca5aaaaa59ca59c9d949a989391918080808080808080808080808080808080808080919193989a949d9ca59ca5aaaaa59ca59c9d959a989291918080808080808080808080808080808080808080919192989a959d9ca59ca5aaaaa59ca59c9d959a999291908080808080808080808080808080808080808080909192999a959d9ca59ca5aaaaa59ca59c9d959a989391918080808080808080808080808080808080808080919193989a959d9ca59ca5aaaaa59ca59c9d959b989291928080808080808080808080808080808080808080929192989b959d9ca59ca5aaaaa59ca59c9d959b989391928080808080808080808080808080808080808080929193989b959d9ca59ca5aaaaa59ca59c9d959b999392928080808080808080808080808080808080808080929293999b959d9ca59ca5aaaaa59ca59c9d959a999391918080808080808080808080808080808080808080919193999a959d9ca59ca5aaaaa59ca59c9d949b999391918080808080808080808080808080808080808080919193999b949d9ca59ca5aaaaa59ca59c9d949a999391918080808080808080808080808080808080808080919193999a949d9ca59ca5aaaaa59da59c9e959b999492928080808080808080808080808080808080808080929294999b959e9ca59da5aaaaa59ca59c9d959b999492928080808080808080808080808080808080808080929294999b959d9ca59ca5aaaaa59ca59c9d959b989492928080808080808080808080808080808080808080929294989b959d9ca59ca5aaaaa59ca59c9e969c999492928080808080808080808080808080808080808080929294999c969e9ca59ca5aa
def v : Nat := 0x807f7f80808080808080808080808080808080808080808080808080808080808080808080808080807f7f807f8080808080808080808080808080808080808080808080808080808080808080808080808080808080807f7e7f808080808080808080808080808080808080808080808080808080808080808080808080808080807f7e7e7e808080808080808080808080808080807f7f808080807f7f808080808080808080808080808080807e7e7f7f808080808080808080808080808080808080808080808080808080808080808080808080808080807f7f7f8080808080808080808080808080808080808080808080808080808080808080808080808080808080807f7f7f808080808080808080808080808080808080808080808080808080808080808080808080808080807f7f7e7f7f7f7f808080808080808080808080808080808080808080808080808080808080808080807f7f7f7f7e7e7f7f7f8080808080808080808080808080808080808080808080808080808080808080808080807f7f7f7e7e7e7f80808080808080808080808080808080808080808080808080808080808080808080808080807f7e7e7f7f7f80808080808080808080808080808080808080808080808080808080808080808080808080807f7f7f7e7f808080808080808080808080808080808080808080808080808080808080808080808080808080807f7e7e7f808080808080808080808080808080808080808080808080808080808080808080808080808080807f7e7f7f7f80808080808080808080808080808080808080808080808080808080808080808080808080807f7f7f7d7e7e7f8080808080808080808080808080808080808080808080808080808080808080808080807f7e7e7d7e7f808080808080808080808080808080808080808080808080808080808080808080808080808080807f7e7e7f808080808080808080808080808080808080808080808080808080808080808080808080808080807f7e7e7e7e808080808080808080808080808080807f808080807f808080808080808080808080808080807e7e7e7f7f808080808080808080808080808080808080808080808080808080808080808080808080808080807f7f7f7e808080808080808080808080808080808080808080808080808080808080808080808080808080807e7f7d7e7f8080808080808080808080808080807f8080808080807f8080808080808080808080808080807f7e7d7e7e7f80808080808080808080808080808080808080808080808080808080808080808080808080807f7e7e7e7e7f80808080808080808080808080808080808080808080808080808080808080808080808080807f7e7e7d7e7f8080808080808080808080808080807f8080808080807f8080808080808080808080808080807f7e7d7f7e808080808080808080808080808080808080808080808080808080808080808080808080808080807e7f7f7f808080808080808080808080808080808080808080808080808080808080808080808080808080807f7f7e7e7e808080808080808080808080808080807f808080807f808080808080808080808080808080807e7e7e7e7f808080808080808080808080808080808080808080808080808080808080808080808080808080807f7e7e7f808080808080808080808080808080808080808080808080808080808080808080808080808080807f7e7d7e7e7f8080808080808080808080808080808080808080808080808080808080808080808080807f7e7e7d7f7f7f80808080808080808080808080808080808080808080808080808080808080808080808080807f7f7f7e7f808080808080808080808080808080808080808080808080808080808080808080808080808080807f7e7e7f808080808080808080808080808080808080808080808080808080808080808080808080808080807f7e7f7f7f80808080808080808080808080808080808080808080808080808080808080808080808080807f7f7f7e7e7f80808080808080808080808080808080808080808080808080808080808080808080808080807f7e7e7e7f7f7f8080808080808080808080808080808080808080808080808080808080808080808080807f7f7f7e7e7f7f7f7f808080808080808080808080808080808080808080808080808080808080808080807f7f7f7f7e7f7f808080808080808080808080808080808080808080808080808080808080808080808080808080807f7f7f8080808080808080808080808080808080808080808080808080808080808080808080808080808080807f7f7f808080808080808080808080808080808080808080808080808080808080808080808080808080807f7f7e7e808080808080808080808080808080807f7f808080807f7f808080808080808080808080808080807e7e7e7f808080808080808080808080808080808080808080808080808080808080808080808080808080807f7e7f8080808080808080808080808080808080808080808080808080808080808080808080808080808080807f807f7f80808080808080808080808080808080808080808080808080808080808080808080808080807f7f80
def good (a : Nat) := (2*a==44-1) || H2PoolDual.rowBound 44 a table m u v
theorem checked0 : every 4 (fun k => good (0+k))=true := by decide +kernel
theorem checked4 : every 4 (fun k => good (4+k))=true := by decide +kernel
theorem checked8 : every 4 (fun k => good (8+k))=true := by decide +kernel
theorem checked12 : every 4 (fun k => good (12+k))=true := by decide +kernel
theorem checked16 : every 4 (fun k => good (16+k))=true := by decide +kernel
theorem checked20 : every 4 (fun k => good (20+k))=true := by decide +kernel
theorem checked24 : every 4 (fun k => good (24+k))=true := by decide +kernel
theorem checked28 : every 4 (fun k => good (28+k))=true := by decide +kernel
theorem checked32 : every 4 (fun k => good (32+k))=true := by decide +kernel
theorem checked36 : every 4 (fun k => good (36+k))=true := by decide +kernel
theorem checked40 : every 4 (fun k => good (40+k))=true := by decide +kernel
theorem all_rows (a : Fin 44) : good a.val=true := by
  by_cases h0 : a.val < 4
  · have step := List.all_eq_true.mp checked0 (a.val-0) (List.mem_range.mpr (by omega))
    simpa only [show 0+(a.val-0)=a.val by omega] using step
  by_cases h4 : a.val < 8
  · have step := List.all_eq_true.mp checked4 (a.val-4) (List.mem_range.mpr (by omega))
    simpa only [show 4+(a.val-4)=a.val by omega] using step
  by_cases h8 : a.val < 12
  · have step := List.all_eq_true.mp checked8 (a.val-8) (List.mem_range.mpr (by omega))
    simpa only [show 8+(a.val-8)=a.val by omega] using step
  by_cases h12 : a.val < 16
  · have step := List.all_eq_true.mp checked12 (a.val-12) (List.mem_range.mpr (by omega))
    simpa only [show 12+(a.val-12)=a.val by omega] using step
  by_cases h16 : a.val < 20
  · have step := List.all_eq_true.mp checked16 (a.val-16) (List.mem_range.mpr (by omega))
    simpa only [show 16+(a.val-16)=a.val by omega] using step
  by_cases h20 : a.val < 24
  · have step := List.all_eq_true.mp checked20 (a.val-20) (List.mem_range.mpr (by omega))
    simpa only [show 20+(a.val-20)=a.val by omega] using step
  by_cases h24 : a.val < 28
  · have step := List.all_eq_true.mp checked24 (a.val-24) (List.mem_range.mpr (by omega))
    simpa only [show 24+(a.val-24)=a.val by omega] using step
  by_cases h28 : a.val < 32
  · have step := List.all_eq_true.mp checked28 (a.val-28) (List.mem_range.mpr (by omega))
    simpa only [show 28+(a.val-28)=a.val by omega] using step
  by_cases h32 : a.val < 36
  · have step := List.all_eq_true.mp checked32 (a.val-32) (List.mem_range.mpr (by omega))
    simpa only [show 32+(a.val-32)=a.val by omega] using step
  by_cases h36 : a.val < 40
  · have step := List.all_eq_true.mp checked36 (a.val-36) (List.mem_range.mpr (by omega))
    simpa only [show 36+(a.val-36)=a.val by omega] using step
  by_cases h40 : a.val < 44
  · have step := List.all_eq_true.mp checked40 (a.val-40) (List.mem_range.mpr (by omega))
    simpa only [show 40+(a.val-40)=a.val by omega] using step
  exact False.elim (by have := a.isLt; omega)
theorem trials (p : Equiv.Perm (Fin 44)) (turn : Fin.revPerm*p*Fin.revPerm=p) :
    ∃ x : Fin 44, ∃ s : Finset (Fin 44), (∀ y∈s, H2LongRows.legal x y) ∧
      3*s.card < ∑ y∈s,(OMAHalfTurnPrice.colors (p*Equiv.swap x y) \ OMAHalfTurnPrice.colors p).card := by
  exact H2PoolReplay.trials (n:=44) (by decide) 32 (by decide) 293 m owners table u v
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (fun a ha => by have step := all_rows a; simpa [good,ha] using step)
    (at_allowed (n:=44) (f:=fun a => H2PoolDual.surplus 44 a 293 u v) (by decide +kernel)) p turn
end H2Pooled44
end

noncomputable section
namespace H2Pooled46
open H2MidPackFast H2MidCondFast H2PoolDual
def m : Array Nat := #[0x3ffffffffffe000000000000000000001ffffffffffe000000000000000000000ffffefe7ffe0000000000000000000007fffff7f7be0000000000000000000003ffef7cd6f40000000000000000000001ff7dc77fde0000000000000000000000fff53b9f6a00000000000000000000007ff6dafdec00000000000000000000002bda06a3bc00000000000000000000001f693df6f200000000000000000000000cbde75b8e000000000000000000000007e5318f700000000000000000000000031ad499ac0000000000000000000000011995b52c0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000]
def owners : Nat := 0x2e000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000b8000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002e02d000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000b80000b4000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002e00000002d02c000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000b80000000000b40000b0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002e00000000000002d00000002c02b000000000000000000000000000000000000000000000000000000000000000000000000000000000000000b80000000000000000b40000000000b00000ac000000000000000000000000000000000000000000000000000000000000000000000000002e00000000000000000002d00000000000002c00000002b02a000000000000000000000000000000000000000000000000000000000000b80000000000000000000000b40000000000000000b00000000000ac0000a8000000000000000000000000000000000000000000002e00000000000000000000000002d00000000000000000002c00000000000002b00000002a029000000000000000000000000000b80000000000000000000000000000b40000000000000000000000b00000000000000000ac0000000000a80000a4000000002e00000000000000000000000000000002d00000000000000000000000002c00000000000000000002b00000000000002ab80000029028000000000000000000000000b40000000000000000000000000000b00000000000000000000000ac002e000000000000a80000000000a40000a0000002d00000000000000000000000000000002c000000000000000000b8000002b00000000000000000002a000000000000b69000000028027000000000000000000000b0000000002e000000000000000000ac0000000000000000000000aad000000000000000a40000000000a000009c002cb8000000000000000000000000000002b000000000000000b4000000002a00000000000000000002902e000000b00028000000027026000000000000000000ac000002d000000000000000000000a80000b8000000000000002ca40000000000000000a000000000009c0000b6b00000000000000000002e00000000002a000000000000b0000000000002900000000000000002d028000000ac0000ba7000000026025000000000000000a8002c000000000000000000000000b4000000002e00000002b000a000000000000000009c0000000000b0002a94000000000002d000b80000000000029000000000ac000000000000002800000000002c00000002702eb40000000026000000025024000000000000a6b000000000000000000000b80000a2d00000000000002a0000009c0000000000000000980000ac002e96900090002cb40000000000000000000028000000a80000000000b8000002700002b00002d000b00026a4000000000002500000002e02300000002aa00000000000b40000ac002c0000009c0000b8000002900000000098000000000002d000a8000000002eb2b0008c0000000000000000000000027000b40000b8000000000000002c000000ac0000000000a2502e02d000000024000000023022029000b00000b80000aab000b4000000000098000000002e00000000002c94000002d000a40000b8002a0270008c000088000000002eb40000000026a00000000000bab000029000aad00000002e0000009c0024000000b80000b63000ac002e021000b0002ab8000002d02e000000b8002e94000002b02cb40000000000900000a8000002d0008c0026b00000ac0000b400000000000000009ed02c000000000028b6b00000002402d000b00000b4000002d000b40000ac002c027000029000a00000000000b0000002b02a00000090002c000000000000a40000b00028000000a8002c8a5000000000b2b00000002c029000b0002c000000ae700000000000000002300002b000a80000000022000000ac00280210009c0000900000029000000000ac0000000000aab000a00000ac0000a6b000ac002a0000000000248400000000280290000000009400009e302a000000000000a40000a8002200000090002a000000029000aa5000980000000000a80000a400000000000000009c0024a29000000026940000000000a40000000028027000029000000000000000000000a250220290009c0000a40000029028a610008c0026000000027000a000000000000000008800000000009c0000000000a230008650009000280270000000260000000000280000000000289400000000240000000270000000000000000000009e50008800000000009270000000000000009c00009400000000000000009c00260270000000000250000000009800000000000210009000260000008a30000000000000000000000250260000000000009800008c00269400009800009000000000000000000000000000000210249400000000000000000250000000000000009400000000220250000000240000000000009400000000009000000000000210008c00240000000000000000000000000230000000008400000000000000008c00248800009000240000000230000000000000220000000000000000000000008630000000000000008c0000000000023000021000000000000000000000880000000000000000000022000000000000000000021000000000000022000000000000000000000022000000880000021000000000000000000000000000000000000000000000000000000000840000000000000000000000840000021000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
def table : Nat := 0x8776766576656554766565546554544376656554655454436554544354434332766565546554544365545443544343326554544354434332544343324332322176656554655454436554544354434332655454435443433254434332433232216554544354434332544343324332322154434332433232214332322132212110
def u : Nat := 0xacaba6a59ca19c9f969b99949392808080808080808080808080808080808080929394999b969f9ca19ca5a6abacacaba6a59ca29b9e959a98949392808080808080808080808080808080808080929394989a959e9ba29ca5a6abacacaba6a59ba19c9e969a99949392808080808080808080808080808080808080929394999a969e9ca19ba5a6abacacaba6a59ba19b9f959a99949392808080808080808080808080808080808080929394999a959f9ba19ba5a6abacacaba6a59ca29c9e959a98949291808080808080808080808080808080808080919294989a959e9ca29ca5a6abacacaba6a59ca19c9e9499989392918080808080808080808080808080808080809192939899949e9ca19ca5a6abacacaba6a59ca19b9f949a98939392808080808080808080808080808080808080929393989a949f9ba19ca5a6abacacaba6a59ba19b9e9599989392918080808080808080808080808080808080809192939899959e9ba19ba5a6abacacaba6a59ba19b9e9499989292918080808080808080808080808080808080809192929899949e9ba19ba5a6abacacaba6a59ca19c9e959a99939392808080808080808080808080808080808080929393999a959e9ca19ca5a6abacacaba6a59ba19b9e9599989292918080808080808080808080808080808080809192929899959e9ba19ba5a6abacacaba6a59ca19c9e9499979192918080808080808080808080808080808080809192919799949e9ca19ca5a6abacacaba6a59ca19b9e9599989291918080808080808080808080808080808080809191929899959e9ba19ca5a6abacacaba6a59ba19c9e9599989292918080808080808080808080808080808080809192929899959e9ca19ba5a6abacacaba6a59ca19c9e9499979392908080808080808080808080808080808080809092939799949e9ca19ca5a6abacacaba6a59ca19b9e9499989292908080808080808080808080808080808080809092929899949e9ba19ca5a6abacacaba7a69da29d9f9599989392918080808080808080808080808080808080809192939899959f9da29da6a7abacacaba6a59ca19b9e9499979292908080808080808080808080808080808080809092929799949e9ba19ca5a6abacacaba6a59ca19c9e949a98939291808080808080808080808080808080808080919293989a949e9ca19ca5a6abacacaba6a59ba19b9e949a98939191808080808080808080808080808080808080919193989a949e9ba19ba5a6abacacaba6a69ca29c9e9599989291908080808080808080808080808080808080809091929899959e9ca29ca6a6abacacaba6a59ba19b9e9599979392918080808080808080808080808080808080809192939799959e9ba19ba5a6abacacaba6a59ba19c9f9599989292918080808080808080808080808080808080809192929899959f9ca19ba5a6abacacaba6a59ba19c9f9599989292918080808080808080808080808080808080809192929899959f9ca19ba5a6abacacaba6a59ba19b9e9599979392918080808080808080808080808080808080809192939799959e9ba19ba5a6abacacaba6a69ca29c9e9599989291908080808080808080808080808080808080809091929899959e9ca29ca6a6abacacaba6a59ba19b9e949a98939191808080808080808080808080808080808080919193989a949e9ba19ba5a6abacacaba6a59ca19c9e949a98939291808080808080808080808080808080808080919293989a949e9ca19ca5a6abacacaba6a59ca19b9e9499979292908080808080808080808080808080808080809092929799949e9ba19ca5a6abacacaba7a69da29d9f9599989392918080808080808080808080808080808080809192939899959f9da29da6a7abacacaba6a59ca19b9e9499989292908080808080808080808080808080808080809092929899949e9ba19ca5a6abacacaba6a59ca19c9e9499979392908080808080808080808080808080808080809092939799949e9ca19ca5a6abacacaba6a59ba19c9e9599989292918080808080808080808080808080808080809192929899959e9ca19ba5a6abacacaba6a59ca19b9e9599989291918080808080808080808080808080808080809191929899959e9ba19ca5a6abacacaba6a59ca19c9e9499979192918080808080808080808080808080808080809192919799949e9ca19ca5a6abacacaba6a59ba19b9e9599989292918080808080808080808080808080808080809192929899959e9ba19ba5a6abacacaba6a59ca19c9e959a99939392808080808080808080808080808080808080929393999a959e9ca19ca5a6abacacaba6a59ba19b9e9499989292918080808080808080808080808080808080809192929899949e9ba19ba5a6abacacaba6a59ba19b9e9599989392918080808080808080808080808080808080809192939899959e9ba19ba5a6abacacaba6a59ca19b9f949a98939392808080808080808080808080808080808080929393989a949f9ba19ca5a6abacacaba6a59ca19c9e9499989392918080808080808080808080808080808080809192939899949e9ca19ca5a6abacacaba6a59ca29c9e959a98949291808080808080808080808080808080808080919294989a959e9ca29ca5a6abacacaba6a59ba19b9f959a99949392808080808080808080808080808080808080929394999a959f9ba19ba5a6abacacaba6a59ba19c9e969a99949392808080808080808080808080808080808080929394999a969e9ca19ba5a6abacacaba6a59ca29b9e959a98949392808080808080808080808080808080808080929394989a959e9ba29ca5a6abacacaba6a59ca19c9f969b99949392808080808080808080808080808080808080929394999b969f9ca19ca5a6abac
def v : Nat := 0x807e7e7f7f8080808080808080808080808080808080808080808080808080808080808080808080807f7f7e7e807e807f7f7f8080808080808080808080808080808080808080808080808080808080808080808080807f7f7f807e7d7e807f7f8080808080808080808080808080808080808080808080808080808080808080808080807f7f807e7d7d7d7f808080808080808080808080808080808080808080808080808080808080808080808080808080807f7d7d7e7e7f7f80808080808080808080808080808080808080808080808080808080808080808080808080807f7f7e7e7e7f7f808080808080808080808080808080808080808080808080808080808080808080808080808080807f7f7e7e7d7f7f7f8080808080808080808080808080808080808080808080808080808080808080808080807f7f7f7d7e7e7e7f7f80808080808080808080808080808080808080808080808080808080808080808080808080807f7f7e7e7e7e7f7f80808080808080808080808080808080808080808080808080808080808080808080808080807f7f7e7e7d7d7e7e7e8080808080808080808080808080808080808080808080808080808080808080808080807e7e7e7d7d7e7e7e7f80808080808080808080808080808080808080808080808080808080808080808080808080807f7e7e7e7e7e7f808080808080808080808080808080808080808080808080808080808080808080808080808080807f7e7e7e7e7f7f80808080808080808080808080808080808080808080808080808080808080808080808080807f7f7e7e7d7e7f7f80808080808080808080808080808080808080808080808080808080808080808080808080807f7f7e7d7e7e7f7f80808080808080808080808080808080808080808080808080808080808080808080808080807f7f7e7e7e7e7f7f80808080808080808080808080808080808080808080808080808080808080808080808080807f7f7e7e7d7d7f7f7f8080808080808080808080807f7f7f7f7f7f7f7f7f7f7f7f8080808080808080808080807f7f7f7d7d7e7e7f808080808080808080808080808080808080808080808080808080808080808080808080808080807f7e7e7d7e7f7e80808080808080808080808080808080808080808080808080808080808080808080808080807e7f7e7d7e7e7f7f80808080808080808080808080808080808080808080808080808080808080808080808080807f7f7e7e7e7f7f8080808080808080808080808080808080807f7f7f7f8080808080808080808080808080808080807f7f7e7e7d7f7f80808080808080808080808080808080808080808080808080808080808080808080808080807f7f7d7e7d7e7f7f80808080808080808080808080808080808080808080808080808080808080808080808080807f7f7e7d7d7e7f7f80808080808080808080808080808080808080808080808080808080808080808080808080807f7f7e7d7e7d7f7f80808080808080808080808080808080808080808080808080808080808080808080808080807f7f7d7e7e7f7f8080808080808080808080808080808080807f7f7f7f8080808080808080808080808080808080807f7f7e7e7e7f7f80808080808080808080808080808080808080808080808080808080808080808080808080807f7f7e7e7d7e7f7e80808080808080808080808080808080808080808080808080808080808080808080808080807e7f7e7d7e7e7f808080808080808080808080808080808080808080808080808080808080808080808080808080807f7e7e7d7d7f7f7f8080808080808080808080807f7f7f7f7f7f7f7f7f7f7f7f8080808080808080808080807f7f7f7d7d7e7e7f7f80808080808080808080808080808080808080808080808080808080808080808080808080807f7f7e7e7e7e7f7f80808080808080808080808080808080808080808080808080808080808080808080808080807f7f7e7e7d7e7f7f80808080808080808080808080808080808080808080808080808080808080808080808080807f7f7e7d7e7e7f7f80808080808080808080808080808080808080808080808080808080808080808080808080807f7f7e7e7e7e7f808080808080808080808080808080808080808080808080808080808080808080808080808080807f7e7e7e7e7e7f80808080808080808080808080808080808080808080808080808080808080808080808080807f7e7e7e7d7d7e7e7e8080808080808080808080808080808080808080808080808080808080808080808080807e7e7e7d7d7e7e7f7f80808080808080808080808080808080808080808080808080808080808080808080808080807f7f7e7e7e7e7f7f80808080808080808080808080808080808080808080808080808080808080808080808080807f7f7e7e7e7d7f7f7f8080808080808080808080808080808080808080808080808080808080808080808080807f7f7f7d7e7e7f7f808080808080808080808080808080808080808080808080808080808080808080808080808080807f7f7e7e7e7f7f80808080808080808080808080808080808080808080808080808080808080808080808080807f7f7e7e7d7d7f808080808080808080808080808080808080808080808080808080808080808080808080808080807f7d7d7d7e807f7f8080808080808080808080808080808080808080808080808080808080808080808080807f7f807e7d7e807f7f7f8080808080808080808080808080808080808080808080808080808080808080808080807f7f7f807e807e7e7f7f8080808080808080808080808080808080808080808080808080808080808080808080807f7f7e7e80
def good (a : Nat) := (2*a==46-1) || H2PoolDual.rowBound 46 a table m u v
theorem checked0 : every 4 (fun k => good (0+k))=true := by decide +kernel
theorem checked4 : every 4 (fun k => good (4+k))=true := by decide +kernel
theorem checked8 : every 4 (fun k => good (8+k))=true := by decide +kernel
theorem checked12 : every 4 (fun k => good (12+k))=true := by decide +kernel
theorem checked16 : every 4 (fun k => good (16+k))=true := by decide +kernel
theorem checked20 : every 4 (fun k => good (20+k))=true := by decide +kernel
theorem checked24 : every 4 (fun k => good (24+k))=true := by decide +kernel
theorem checked28 : every 4 (fun k => good (28+k))=true := by decide +kernel
theorem checked32 : every 4 (fun k => good (32+k))=true := by decide +kernel
theorem checked36 : every 4 (fun k => good (36+k))=true := by decide +kernel
theorem checked40 : every 4 (fun k => good (40+k))=true := by decide +kernel
theorem checked44 : every 2 (fun k => good (44+k))=true := by decide +kernel
theorem all_rows (a : Fin 46) : good a.val=true := by
  by_cases h0 : a.val < 4
  · have step := List.all_eq_true.mp checked0 (a.val-0) (List.mem_range.mpr (by omega))
    simpa only [show 0+(a.val-0)=a.val by omega] using step
  by_cases h4 : a.val < 8
  · have step := List.all_eq_true.mp checked4 (a.val-4) (List.mem_range.mpr (by omega))
    simpa only [show 4+(a.val-4)=a.val by omega] using step
  by_cases h8 : a.val < 12
  · have step := List.all_eq_true.mp checked8 (a.val-8) (List.mem_range.mpr (by omega))
    simpa only [show 8+(a.val-8)=a.val by omega] using step
  by_cases h12 : a.val < 16
  · have step := List.all_eq_true.mp checked12 (a.val-12) (List.mem_range.mpr (by omega))
    simpa only [show 12+(a.val-12)=a.val by omega] using step
  by_cases h16 : a.val < 20
  · have step := List.all_eq_true.mp checked16 (a.val-16) (List.mem_range.mpr (by omega))
    simpa only [show 16+(a.val-16)=a.val by omega] using step
  by_cases h20 : a.val < 24
  · have step := List.all_eq_true.mp checked20 (a.val-20) (List.mem_range.mpr (by omega))
    simpa only [show 20+(a.val-20)=a.val by omega] using step
  by_cases h24 : a.val < 28
  · have step := List.all_eq_true.mp checked24 (a.val-24) (List.mem_range.mpr (by omega))
    simpa only [show 24+(a.val-24)=a.val by omega] using step
  by_cases h28 : a.val < 32
  · have step := List.all_eq_true.mp checked28 (a.val-28) (List.mem_range.mpr (by omega))
    simpa only [show 28+(a.val-28)=a.val by omega] using step
  by_cases h32 : a.val < 36
  · have step := List.all_eq_true.mp checked32 (a.val-32) (List.mem_range.mpr (by omega))
    simpa only [show 32+(a.val-32)=a.val by omega] using step
  by_cases h36 : a.val < 40
  · have step := List.all_eq_true.mp checked36 (a.val-36) (List.mem_range.mpr (by omega))
    simpa only [show 36+(a.val-36)=a.val by omega] using step
  by_cases h40 : a.val < 44
  · have step := List.all_eq_true.mp checked40 (a.val-40) (List.mem_range.mpr (by omega))
    simpa only [show 40+(a.val-40)=a.val by omega] using step
  by_cases h44 : a.val < 46
  · have step := List.all_eq_true.mp checked44 (a.val-44) (List.mem_range.mpr (by omega))
    simpa only [show 44+(a.val-44)=a.val by omega] using step
  exact False.elim (by have := a.isLt; omega)
theorem trials (p : Equiv.Perm (Fin 46)) (turn : Fin.revPerm*p*Fin.revPerm=p) :
    ∃ x : Fin 46, ∃ s : Finset (Fin 46), (∀ y∈s, H2LongRows.legal x y) ∧
      3*s.card < ∑ y∈s,(OMAHalfTurnPrice.colors (p*Equiv.swap x y) \ OMAHalfTurnPrice.colors p).card := by
  exact H2PoolReplay.trials (n:=46) (by decide) 32 (by decide) 355 m owners table u v
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (fun a ha => by have step := all_rows a; simpa [good,ha] using step)
    (at_allowed (n:=46) (f:=fun a => H2PoolDual.surplus 46 a 355 u v) (by decide +kernel)) p turn
end H2Pooled46
end

noncomputable section
/- Finite incidence argument for the half-turn problem.
   Geometry is an explicit input: this file does not assert the four-gain conjecture. -/
namespace H2Counting

open Finset

variable {X A C : Type*} [LinearOrder A] [DecidableEq C]

end H2Counting
end

noncomputable section
namespace H2Bridge

open Finset H2Counting

def colors {n : ℕ} (σ : Equiv.Perm (Fin n)) : Finset ℤ :=
  (univ.filter (fun p : Fin n × Fin n => p.1 < p.2)).image
    (fun p => ((p.1 : ℤ) - p.2)^2 + ((σ p.1 : ℤ) - σ p.2)^2)

def view {n : ℕ} (σ : Equiv.Perm (Fin n)) (p : Fin n × Fin n) (i : Fin n) : ℤ :=
  ((p.1 : ℤ) - i)^2 + ((σ p.2 : ℤ) - σ i)^2

theorem visible {n : ℕ} (σ : Equiv.Perm (Fin n)) (x y i : Fin n)
    (hx : i ≠ x) (hy : i ≠ y) :
    view σ (x,y) i ∈ colors (σ * Equiv.swap x y) := by
  have e : (σ * Equiv.swap x y) i = σ i := by
    rw [Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne hx hy]
  have ex : (σ * Equiv.swap x y) x = σ y := by
    rw [Equiv.Perm.mul_apply, Equiv.swap_apply_left]
  apply mem_image.mpr
  rcases lt_or_gt_of_ne hx with h | h
  · refine ⟨(i,x), by simp [h], ?_⟩
    dsimp only [view]
    rw [e, ex]
    ring
  · refine ⟨(x,i), by simp [h], ?_⟩
    dsimp only [view]
    rw [ex, e]

end H2Bridge
end

namespace H2SwapTailCore
open Finset

/-- The strong row-exchange property on a specified board. -/
abbrev Swap {n : ℕ} (σ : Equiv.Perm (Fin n)) : Prop :=
  ∃ x y : Fin n, x ≠ y ∧
    (∀ i : Fin n, (i = x ∨ i = y) → ¬ (i.rev = x ∨ i.rev = y)) ∧
    4 ≤ (H2Bridge.colors (σ * Equiv.swap x y) \ H2Bridge.colors σ).card

/-- A surplus over the row-exchange trials gives four new colors on this board. -/
theorem of_average {n : ℕ} (σ : Equiv.Perm (Fin n))
    (trials : ∃ x : Fin n, ∃ s : Finset (Fin n),
      (∀ y ∈ s, H2LongRows.legal x y) ∧
      3 * s.card < ∑ y ∈ s, (H2Bridge.colors (σ * Equiv.swap x y) \ H2Bridge.colors σ).card) :
    Swap σ := by
  classical
  obtain ⟨x, s, legal, more⟩ := trials
  have hit : ∃ y ∈ s, 4 ≤ (H2Bridge.colors (σ * Equiv.swap x y) \ H2Bridge.colors σ).card := by
    by_contra! fail
    have bounded := sum_le_sum (s := s) (g := fun _ => 3)
      (fun y hy => Nat.le_of_lt_succ (fail y hy))
    simp only [sum_const, smul_eq_mul] at bounded
    omega
  obtain ⟨y, hy, gain⟩ := hit
  exact ⟨x, y, (legal y hy).1, (legal y hy).2, gain⟩

end H2SwapTailCore

theorem OMA.solution : OMA.R_oeis_a320574_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.H3 := by
  intro n par lo hi σ turn
  obtain ⟨t, ht⟩ := par
  interval_cases n
  · exact H2SwapTailCore.of_average σ (H2Saved34.trials σ turn)
  · omega
  · exact H2SwapTailCore.of_average σ (H2Pooled36.trials σ turn)
  · omega
  · exact H2SwapTailCore.of_average σ (H2Pooled38.trials σ turn)
  · omega
  · exact H2SwapTailCore.of_average σ (H2Pooled40.trials σ turn)
  · omega
  · exact H2SwapTailCore.of_average σ (H2Pooled42.trials σ turn)
  · omega
  · exact H2SwapTailCore.of_average σ (H2Pooled44.trials σ turn)
  · omega
  · exact H2SwapTailCore.of_average σ (H2Pooled46.trials σ turn)
  · omega
