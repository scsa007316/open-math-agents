import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1
import Mathlib.Algebra.Field.GeomSum
import Mathlib.Algebra.Order.Ring.Pow
import Mathlib.Data.Finset.Sort
import Mathlib.Data.List.Forall2
import Mathlib.Data.Nat.Factorization.Induction
import Mathlib.Data.Nat.GCD.BigOperators
import Mathlib.Data.Nat.ModEq
import Mathlib.NumberTheory.ArithmeticFunction.Misc
import Mathlib.NumberTheory.FactorisationProperties
import Mathlib.Tactic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
set_option maxHeartbeats 0 in
section
set_option maxRecDepth 8192 in
section

section
namespace OddWeirdSubproblems

open Finset

/-- A fresh divisor extends a covered interval whenever its two translates touch. -/
theorem subsetSumIntervalInsert {D : Finset ℕ} {v a b : ℕ} (hv : v ∉ D)
    (hcover : ∀ x, a ≤ x → x ≤ b → ∃ t ⊆ D, ∑ d ∈ t, d = x)
    (htouch : a + v ≤ b + 1) :
    ∀ x, a ≤ x → x ≤ b + v → ∃ t ⊆ insert v D, ∑ d ∈ t, d = x := by
  intro x ha hb
  by_cases hx : x ≤ b
  · obtain ⟨t, ht, hs⟩ := hcover x ha hx
    exact ⟨t, ht.trans (Finset.subset_insert v D), hs⟩
  · obtain ⟨t, ht, hs⟩ := hcover (x - v) (by omega) (by omega)
    refine ⟨insert v t, Finset.insert_subset_insert _ ht, ?_⟩
    rw [Finset.sum_insert (fun h => hv (ht h)), hs]
    omega

/-- Complementing within the divisor set reflects an interval of covered sums. -/
theorem subsetSumIntervalReflect {D : Finset ℕ} {a b : ℕ}
    (hcover : ∀ x, a ≤ x → x ≤ b → ∃ t ⊆ D, ∑ d ∈ t, d = x)
    (hab : a ≤ b) (hb : b ≤ ∑ d ∈ D, d) :
    ∀ x, (∑ d ∈ D, d) - b ≤ x → x ≤ (∑ d ∈ D, d) - a →
      ∃ t ⊆ D, ∑ d ∈ t, d = x := by
  intro x hlow hhigh
  obtain ⟨t, ht, hs⟩ := hcover ((∑ d ∈ D, d) - x) (by omega) (by omega)
  refine ⟨D \ t, Finset.sdiff_subset, ?_⟩
  have htotal := Finset.sum_sdiff (f := fun d : ℕ => d) ht
  omega

end OddWeirdSubproblems
end

section
namespace OddWeirdSubproblems

open Finset

abbrev Coordinates := List (ℕ × ℕ)

def powerSum (p : ℕ) : ℕ → ℕ
  | 0 => 1
  | e + 1 => powerSum p e + p ^ (e + 1)

theorem powerSum_eq_sum (p e : ℕ) : powerSum p e = ∑ i ∈ range (e + 1), p ^ i := by
  induction e with
  | zero => simp [powerSum]
  | succ e ih => rw [powerSum, sum_range_succ, ih]

def number (fs : Coordinates) : ℕ := (fs.map fun (p, e) => p ^ e).prod

def divisorSum (fs : Coordinates) : ℕ := (fs.map fun (p, e) => powerSum p e).prod

def index (p e : ℕ) : ℚ := (powerSum p e : ℚ) / (p : ℚ) ^ e

def limitingIndex (p : ℕ) : ℚ := (p : ℚ) / ((p : ℚ) - 1)

structure Slot where
  prime : ℕ
  exponent : ℕ
  fixed : Bool

def Slot.Fits (s : Slot) (x : ℕ × ℕ) : Prop :=
  x.1.Prime ∧ s.prime = x.1 ∧ s.exponent ≤ x.2 ∧ (s.fixed = true → s.exponent = x.2)

def Slot.upper (s : Slot) : ℚ :=
  if s.fixed then index s.prime s.exponent else limitingIndex s.prime

def Slot.minimum (s : Slot) : ℕ × ℕ := (s.prime, s.exponent)

def TailFits : ℕ → Coordinates → Prop
  | _, [] => True
  | p, (q, e) :: qs => p ≤ q ∧ 2 < q ∧ q.Prime ∧ Odd q ∧ 0 < e ∧ TailFits (q + 2) qs

def tailUpper : ℕ → ℕ → ℚ
  | _, 0 => 1
  | p, r + 1 => limitingIndex p * tailUpper (p + 2) r

theorem index_le_limitingIndex {p e : ℕ} (hp : 1 < p) :
    index p e ≤ limitingIndex p := by
  have hpq : (1 : ℚ) < p := by exact_mod_cast hp
  have hpow : (0 : ℚ) < (p : ℚ) ^ e := pow_pos (by linarith) _
  unfold index limitingIndex
  rw [powerSum_eq_sum]
  push_cast
  rw [div_le_div_iff₀ hpow (sub_pos.mpr hpq), geom_sum_mul, pow_succ]
  linarith

theorem limitingIndex_antitone {p q : ℕ} (hp : 1 < p) (hpq : p ≤ q) :
    limitingIndex q ≤ limitingIndex p := by
  have hp' : (1 : ℚ) < p := by exact_mod_cast hp
  have hpq' : (p : ℚ) ≤ q := by exact_mod_cast hpq
  unfold limitingIndex
  rw [div_le_div_iff₀ (sub_pos.mpr (hp'.trans_le hpq')) (sub_pos.mpr hp')]
  nlinarith

theorem slot_index_le {s : Slot} {x : ℕ × ℕ} (h : s.Fits x) :
    index x.1 x.2 ≤ s.upper := by
  obtain ⟨hp, hs, _, he⟩ := h
  cases hf : s.fixed
  · simpa [Slot.upper, hf, hs] using (index_le_limitingIndex (e := x.2) hp.one_lt)
  · simp [Slot.upper, hf, hs, he hf]

theorem index_nonneg (p e : ℕ) : 0 ≤ index p e := by unfold index; positivity

theorem limitingIndex_nonneg {p : ℕ} (hp : 1 < p) : 0 ≤ limitingIndex p := by
  have hp' : (1 : ℚ) < p := by exact_mod_cast hp
  exact div_nonneg (by positivity) (sub_nonneg.mpr hp'.le)

theorem coordinate_index_eq (xs : Coordinates) :
    (xs.map fun x => index x.1 x.2).prod = (divisorSum xs : ℚ) / (number xs : ℚ) := by
  induction xs with
  | nil => simp [divisorSum, number]
  | cons x xs ih =>
    rcases x with ⟨p, e⟩
    simp only [List.map_cons, List.prod_cons, ih]
    simp only [index, divisorSum, number, List.map_cons, List.prod_cons, Nat.cast_mul,
      Nat.cast_pow, div_mul_div_comm]

theorem coordinate_prod_nonneg (xs : Coordinates) :
    0 ≤ (xs.map fun x => index x.1 x.2).prod := by
  induction xs with
  | nil => norm_num
  | cons x xs ih => exact mul_nonneg (index_nonneg _ _) ih

theorem slot_prod_upper {ss : List Slot} {xs : Coordinates}
    (h : List.Forall₂ Slot.Fits ss xs) :
    (xs.map fun x => index x.1 x.2).prod ≤ (ss.map Slot.upper).prod := by
  induction h with
  | nil => simp
  | cons h₁ _ ih =>
    simp only [List.map_cons, List.prod_cons]
    refine mul_le_mul (slot_index_le h₁) ih ?_ ((index_nonneg _ _).trans (slot_index_le h₁))
    exact coordinate_prod_nonneg _

def PrimeCoordinates (xs : Coordinates) : Prop :=
  (∀ x ∈ xs, x.1.Prime) ∧ xs.Pairwise (fun x y => x.1 < y.1)

theorem number_cons (x : ℕ × ℕ) (xs : Coordinates) :
    number (x :: xs) = x.1 ^ x.2 * number xs := rfl

theorem number_append (xs ys : Coordinates) : number (xs ++ ys) = number xs * number ys := by
  simp [number, List.prod_append]

theorem divisorSum_append (xs ys : Coordinates) :
    divisorSum (xs ++ ys) = divisorSum xs * divisorSum ys := by
  simp [divisorSum, List.prod_append]

theorem number_pos {xs : Coordinates} (h : ∀ x ∈ xs, Nat.Prime x.1) : 0 < number xs := by
  induction xs with
  | nil => decide
  | cons x xs ih =>
    rw [number_cons]
    exact Nat.mul_pos (pow_pos (h x (by simp)).pos _)
      (ih (fun y hy => h y (List.mem_cons_of_mem _ hy)))

theorem divisorSum_eq {xs : Coordinates} (hs : PrimeCoordinates xs) :
    divisorSum xs = ∑ d ∈ (number xs).divisors, d := by
  induction xs with
  | nil => decide
  | cons x xs ih =>
    obtain ⟨hp, hlt⟩ := hs
    obtain ⟨horder, htail⟩ := List.pairwise_cons.mp hlt
    have hp' : ∀ y ∈ xs, Nat.Prime y.1 := fun y hy => hp y (List.mem_cons_of_mem _ hy)
    have hcop : (x.1 ^ x.2).Coprime (number xs) := by
      apply Nat.coprime_list_prod_right_iff.mpr
      intro m hm
      obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hm
      exact Nat.coprime_pow_primes _ _ (hp x (by simp)) (hp' y hy) (horder y hy).ne
    rw [number_cons, hcop.sum_divisors_mul, ← ih ⟨hp', htail⟩,
      ← ArithmeticFunction.sigma_one_apply, ArithmeticFunction.sigma_one_apply_prime_pow (hp x (by simp))]
    change powerSum x.1 x.2 * divisorSum xs = _
    rw [powerSum_eq_sum]

theorem deficient_iff_divisorSum_lt {xs : Coordinates} (hs : PrimeCoordinates xs) :
    (number xs).Deficient ↔ divisorSum xs < 2 * number xs := by
  rw [divisorSum_eq hs, Nat.sum_divisors_eq_sum_properDivisors_add_self]
  unfold Nat.Deficient
  omega

theorem slot_fits_split {s : Slot} {x : ℕ × ℕ} (h : s.Fits x) (hf : s.fixed = false) :
    ({s with fixed := true} : Slot).Fits x ∨ ({s with exponent := s.exponent + 1} : Slot).Fits x := by
  obtain ⟨hp, hq, he, _⟩ := h
  by_cases eq : s.exponent = x.2
  · exact Or.inl ⟨hp, hq, he, fun _ => eq⟩
  · exact Or.inr ⟨hp, hq, by dsimp; omega, by simp [hf]⟩

theorem minimum_dvd {ss : List Slot} {xs : Coordinates} (h : List.Forall₂ Slot.Fits ss xs) :
    number (ss.map Slot.minimum) ∣ number xs := by
  induction h with
  | nil => exact dvd_rfl
  | @cons s x ss xs hfit _ ih =>
    simp only [List.map_cons, number_cons, Slot.minimum, hfit.2.1]
    exact Nat.mul_dvd_mul (pow_dvd_pow _ hfit.2.2.1) ih

theorem exists_fit_of_mem {s : Slot} {ss : List Slot} {xs : Coordinates}
    (h : List.Forall₂ Slot.Fits ss xs) (hm : s ∈ ss) : ∃ x ∈ xs, s.Fits x := by
  induction h with
  | nil => simp at hm
  | @cons t x ts xs hfit ht ih =>
    rcases List.mem_cons.mp hm with rfl | hm
    · exact ⟨x, by simp, hfit⟩
    · obtain ⟨y, hy, hsy⟩ := ih hm
      exact ⟨y, List.mem_cons_of_mem _ hy, hsy⟩

theorem minimum_valid {ss : List Slot} {xs : Coordinates}
    (h : List.Forall₂ Slot.Fits ss xs) (hxs : PrimeCoordinates xs) :
    PrimeCoordinates (ss.map Slot.minimum) := by
  induction h with
  | nil => simp [PrimeCoordinates]
  | @cons s x ss xs hfit ht ih =>
    obtain ⟨hp, hpw⟩ := hxs
    obtain ⟨horder, htail⟩ := List.pairwise_cons.mp hpw
    obtain ⟨htp, htw⟩ := ih ⟨fun y hy => hp y (List.mem_cons_of_mem _ hy), htail⟩
    constructor
    · simp only [List.map_cons, List.mem_cons, forall_eq_or_imp]
      exact ⟨by simpa only [Slot.minimum, hfit.2.1] using hfit.1, htp⟩
    · simp only [List.map_cons, List.pairwise_cons]
      refine ⟨?_, htw⟩
      intro y hy
      obtain ⟨t, htmem, rfl⟩ := List.mem_map.mp hy
      obtain ⟨z, hzmem, hzfit⟩ := exists_fit_of_mem ht htmem
      simpa only [Slot.minimum, hfit.2.1, hzfit.2.1] using horder z hzmem

end OddWeirdSubproblems
end

section
namespace OddWeirdSubproblems

open Finset

structure Box where
  slots : List Slot
  next : ℕ
  remaining : ℕ

def Box.Matches (b : Box) (xs ys : Coordinates) : Prop :=
  List.Forall₂ Slot.Fits b.slots xs ∧ TailFits b.next ys ∧ ys.length = b.remaining

def Box.Closed (b : Box) : Prop :=
  ∀ xs ys, b.Matches xs ys → PrimeCoordinates (xs ++ ys) →
    (number (xs ++ ys)).Weird →
    (∀ d ∈ (number (xs ++ ys)).properDivisors, d.Deficient) → False

def Box.minimum (b : Box) : Coordinates := b.slots.map Slot.minimum

def Box.upper (b : Box) : ℚ := (b.slots.map Slot.upper).prod * tailUpper b.next b.remaining

def Slot.upperNum (s : Slot) : ℕ :=
  if s.fixed then powerSum s.prime s.exponent else s.prime

def Slot.upperDen (s : Slot) : ℕ :=
  if s.fixed then s.prime ^ s.exponent else s.prime - 1

def tailNum : ℕ → ℕ → ℕ
  | _, 0 => 1
  | p, r + 1 => p * tailNum (p + 2) r

def tailDen : ℕ → ℕ → ℕ
  | _, 0 => 1
  | p, r + 1 => (p - 1) * tailDen (p + 2) r

def Box.upperNum (b : Box) : ℕ := (b.slots.map Slot.upperNum).prod * tailNum b.next b.remaining

def Box.upperDen (b : Box) : ℕ := (b.slots.map Slot.upperDen).prod * tailDen b.next b.remaining

theorem Slot.upper_eq (s : Slot) (hp : 1 < s.prime) :
    s.upper = (s.upperNum : ℚ) / (s.upperDen : ℚ) := by
  cases hs : s.fixed
  · have h : 1 ≤ s.prime := by omega
    simp [Slot.upper, Slot.upperNum, Slot.upperDen, hs, limitingIndex, Nat.cast_sub h]
  · simp [Slot.upper, Slot.upperNum, Slot.upperDen, hs, index]

theorem slot_upper_eq {ss : List Slot} (h : ∀ s ∈ ss, 1 < s.prime) :
    (ss.map Slot.upper).prod = ((ss.map Slot.upperNum).prod : ℚ) /
      ((ss.map Slot.upperDen).prod : ℚ) := by
  induction ss with
  | nil => simp
  | cons s ss ih =>
    simp only [List.map_cons, List.prod_cons, Nat.cast_mul]
    rw [s.upper_eq (h s (by simp)), ih (fun t ht => h t (by simp [ht])), div_mul_div_comm]

theorem Slot.upperDen_pos (s : Slot) (hp : 1 < s.prime) : 0 < s.upperDen := by
  unfold Slot.upperDen
  split
  · exact pow_pos (by omega) _
  · omega

theorem slot_den_pos {ss : List Slot} (h : ∀ s ∈ ss, 1 < s.prime) :
    0 < (ss.map Slot.upperDen).prod := by
  induction ss with
  | nil => decide
  | cons s ss ih =>
    exact Nat.mul_pos (s.upperDen_pos (h s (by simp))) (ih (fun t ht => h t (by simp [ht])))

theorem primeCoordinates_left {xs ys : Coordinates} (h : PrimeCoordinates (xs ++ ys)) :
    PrimeCoordinates xs :=
  ⟨fun x hx => h.1 x (List.mem_append_left _ hx), (List.pairwise_append.mp h.2).1⟩

def tightlySorted : List ℕ → Bool
  | [] => true
  | [_] => true
  | a :: b :: as => decide (a < b) && tightlySorted (b :: as)

theorem tightlySorted_pairwise {ds : List ℕ} (h : tightlySorted ds = true) :
    ds.Pairwise (· < ·) := by
  induction ds with
  | nil => exact .nil
  | cons a ds ih =>
    cases ds with
    | nil => exact .cons (by simp) .nil
    | cons b ds =>
      simp only [tightlySorted, Bool.and_eq_true, decide_eq_true_eq] at h
      have hpw := ih h.2
      refine .cons ?_ hpw
      intro c hc
      rcases List.mem_cons.mp hc with rfl | hc
      · exact h.1
      · exact h.1.trans ((List.pairwise_cons.mp hpw).1 c hc)

theorem tightlySorted_nodup {ds : List ℕ} (h : tightlySorted ds = true) : ds.Nodup :=
  (tightlySorted_pairwise h).imp Nat.ne_of_lt

theorem forall₂_slot_split {ss : List Slot} {xs : Coordinates} {i : ℕ} {s : Slot}
    (h : List.Forall₂ Slot.Fits ss xs) (hi : ss[i]? = some s) (hf : s.fixed = false) :
    List.Forall₂ Slot.Fits (ss.set i {s with fixed := true}) xs ∨
    List.Forall₂ Slot.Fits (ss.set i {s with exponent := s.exponent + 1}) xs := by
  induction h generalizing i with
  | nil => simp at hi
  | @cons t x ss xs hfit _ ih =>
    cases i with
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at hi
      subst t
      rcases slot_fits_split hfit hf with h | h
      · exact Or.inl (.cons h (by assumption))
      · exact Or.inr (.cons h (by assumption))
    | succ i =>
      simp only [List.getElem?_cons_succ] at hi
      rcases ih hi with h | h
      · exact Or.inl (.cons hfit h)
      · exact Or.inr (.cons hfit h)

theorem number_gt_one_of_tail {p : ℕ} {ys : Coordinates} (h : TailFits p ys)
    (hne : ys ≠ []) : 1 < number ys := by
  induction ys generalizing p with
  | nil => contradiction
  | cons y ys ih =>
    obtain ⟨q, e⟩ := y
    obtain ⟨_, hq, hprime, _, he, ht⟩ := h
    have hpow : 1 < q ^ e := one_lt_pow₀ (by omega) he.ne'
    rw [number_cons]
    change 1 < q ^ e * number ys
    by_cases hnil : ys = []
    · simpa [hnil, number] using hpow
    · exact hpow.trans_le (Nat.le_mul_of_pos_right _ (ih ht hnil).pos)

theorem close_minimum_with_tail {b : Box} (hr : 0 < b.remaining)
    (hnondef : 2 * number b.minimum ≤ divisorSum b.minimum) : b.Closed := by
  intro xs ys ⟨hfit, htail, hylen⟩ hvalid hw hprimitive
  have hne : ys ≠ [] := by
    rintro rfl
    simp at hylen
    omega
  have hlarge := number_gt_one_of_tail htail hne
  have hxs : 0 < number xs := number_pos (primeCoordinates_left hvalid).1
  have hdvd := minimum_dvd hfit
  have hlt : number b.minimum < number (xs ++ ys) := by
    rw [number_append]
    exact (Nat.le_of_dvd hxs hdvd).trans_lt (by
      simpa using (Nat.mul_lt_mul_of_pos_left hlarge hxs))
  have hmem : number b.minimum ∈ (number (xs ++ ys)).properDivisors :=
    Nat.mem_properDivisors.mpr ⟨by
      rw [number_append]
      exact dvd_mul_of_dvd_left hdvd _, hlt⟩
  have hv : PrimeCoordinates b.minimum := minimum_valid hfit (primeCoordinates_left hvalid)
  exact (deficient_iff_divisorSum_lt hv).mp (hprimitive _ hmem) |>.not_ge hnondef

end OddWeirdSubproblems
end

section
namespace OddWeirdSubproblems

open Finset

def Covered (D : Finset ℕ) (a b : ℕ) : Prop :=
  ∀ x, a ≤ x → x ≤ b → ∃ t ⊆ D, ∑ d ∈ t, d = x

def bitsStep (bits value : ℕ) : ℕ := bits ||| (bits <<< value)

def subsetBits : List ℕ → ℕ
  | [] => 1
  | w :: ws => bitsStep (subsetBits ws) w

theorem testBit_subsetBits {ds : List ℕ} (hnodup : ds.Nodup) {x : ℕ}
    (h : (subsetBits ds).testBit x = true) :
    ∃ t ⊆ ds.toFinset, ∑ d ∈ t, d = x := by
  induction ds generalizing x with
  | nil =>
    have hx : x = 0 := by
      cases x with
      | zero => rfl
      | succ x =>
        change (1 : ℕ).testBit (x + 1) = true at h
        simp [Nat.testBit_succ] at h
    exact ⟨∅, by simp, by simp [hx]⟩
  | cons w ws ih =>
    obtain ⟨hnmem, hnd⟩ := List.nodup_cons.mp hnodup
    simp only [subsetBits, bitsStep, Nat.testBit_or, Nat.testBit_shiftLeft,
      Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
    rcases h with hl | ⟨hlo, hr⟩
    · obtain ⟨t, ht, hs⟩ := ih hnd hl
      exact ⟨t, ht.trans (by simp), hs⟩
    · obtain ⟨t, ht, hs⟩ := ih hnd hr
      have hnot : w ∉ t := fun hmem => hnmem (List.mem_toFinset.mp (ht hmem))
      refine ⟨insert w t, by simpa using Finset.insert_subset_insert w ht, ?_⟩
      rw [sum_insert hnot, hs]
      omega

def bitIntervalOk (ds : List ℕ) (a b : ℕ) : Bool :=
  let mask := 2 ^ (b + 1 - a) - 1
  decide (((subsetBits ds >>> a) &&& mask) = mask)

theorem cover_of_bitIntervalOk {ds : List ℕ} {a b : ℕ}
    (hnodup : ds.Nodup) (h : bitIntervalOk ds a b = true) :
    Covered ds.toFinset a b := by
  intro x hlo hhi
  simp only [bitIntervalOk, decide_eq_true_eq] at h
  have hb := congrArg (fun k : ℕ => k.testBit (x - a)) h
  have hj : x - a < b + 1 - a := by omega
  simp only [Nat.testBit_and, Nat.testBit_shiftRight, Nat.testBit_two_pow_sub_one,
    decide_eq_true hj, Bool.and_true] at hb
  rw [show a + (x - a) = x by omega] at hb
  exact testBit_subsetBits hnodup hb

/-- Verify that each next divisor touches the current interval, then extend. -/
def growIntervalOk (a : ℕ) : ℕ → List ℕ → Bool
  | _, [] => true
  | b, w :: ws => decide (a + w ≤ b + 1) && growIntervalOk a (b + w) ws

theorem cover_of_growIntervalOk {ds ws : List ℕ} {a b : ℕ}
    (hnodup : (ds ++ ws).Nodup) (hcover : Covered ds.toFinset a b)
    (h : growIntervalOk a b ws = true) :
    Covered (ds ++ ws).toFinset a (b + ws.sum) := by
  induction ws generalizing ds b with
  | nil => simpa using hcover
  | cons w ws ih =>
    simp only [growIntervalOk, Bool.and_eq_true, decide_eq_true_eq] at h
    have heq : ds ++ w :: ws = (ds ++ [w]) ++ ws := by simp [List.append_assoc]
    rw [heq] at hnodup ⊢
    rw [List.sum_cons, ← Nat.add_assoc]
    apply ih hnodup _ h.2
    have hnot : w ∉ ds.toFinset := by
      intro hw
      have hnd : (ds ++ [w]).Nodup := (List.nodup_append.mp hnodup).1
      exact (List.nodup_append.mp hnd).2.2 _ (List.mem_toFinset.mp hw) _ (by simp) rfl
    have heq' : (ds ++ [w]).toFinset = insert w ds.toFinset := by
      ext d
      simp
    rw [heq']
    exact subsetSumIntervalInsert hnot hcover h.1

theorem cover_mono {D E : Finset ℕ} {a b : ℕ} (hDE : D ⊆ E)
    (h : Covered D a b) : Covered E a b := by
  intro x hx hy
  obtain ⟨t, ht, hs⟩ := h x hx hy
  exact ⟨t, ht.trans hDE, hs⟩

def divisorListOk (n : ℕ) (ds : List ℕ) : Bool :=
  tightlySorted ds && ds.all (fun d => decide (d ∣ n ∧ d < n))

theorem divisorListOk_sound {n : ℕ} {ds : List ℕ} (h : divisorListOk n ds = true) :
    ds.Nodup ∧ ds.toFinset ⊆ n.properDivisors := by
  simp only [divisorListOk, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
  exact ⟨tightlySorted_nodup h.1, fun d hd => Nat.mem_properDivisors.mpr (h.2 d (List.mem_toFinset.mp hd))⟩

theorem cover_of_validated_growth {n a b : ℕ} {ds ws : List ℕ}
    (hd : divisorListOk n (ds ++ ws) = true)
    (hb : bitIntervalOk ds a b = true) (hg : growIntervalOk a b ws = true) :
    Covered n.properDivisors a (b + ws.sum) := by
  obtain ⟨hnodup, hsub⟩ := divisorListOk_sound hd
  exact cover_mono hsub (cover_of_growIntervalOk hnodup
    (cover_of_bitIntervalOk (List.nodup_append.mp hnodup).1 hb) hg)

theorem sum_toFinset_of_nodup {ds : List ℕ} (h : ds.Nodup) :
    ∑ d ∈ ds.toFinset, d = ds.sum := by
  simpa using List.sum_toFinset (fun x : ℕ => x) h

end OddWeirdSubproblems
end

section
namespace OddWeirdSubproblems

open Finset

/-- Each weight is at most `G` plus the sum of the preceding weights. -/
def PrefixGapBound : ℕ → List ℕ → Prop
  | _, [] => True
  | G, d :: ds => d ≤ G ∧ PrefixGapBound (G + d) ds

theorem PrefixGapBound.scale {G : ℕ} {ds : List ℕ} (h : PrefixGapBound G ds) (v : ℕ) :
    PrefixGapBound (v * G) (ds.map (v * ·)) := by
  induction ds generalizing G with
  | nil => trivial
  | cons d ds ih =>
    obtain ⟨hd, hs⟩ := h
    exact ⟨Nat.mul_le_mul_left v hd, by simpa only [Nat.mul_add] using ih hs⟩

private theorem growIntervalOk_of_prefixGapBound {C T G : ℕ} {ws : List ℕ}
    (hgap : PrefixGapBound G ws) (hwidth : G + 2 * C ≤ T + 1) :
    growIntervalOk C (T - C) ws = true := by
  induction ws generalizing T G with
  | nil => rfl
  | cons w ws ih =>
    obtain ⟨hw, htail⟩ := hgap
    simp only [growIntervalOk, Bool.and_eq_true, decide_eq_true_eq]
    refine ⟨by omega, ?_⟩
    rw [show T - C + w = T + w - C by omega]
    exact ih htail (by omega)

/-- Append fresh weights in order to a covered central interval. The budget
allows each weight to exceed its preceding weights' sum by at most `G`. -/
theorem cover_of_fresh_prefixGapBound {D : Finset ℕ} {ws : List ℕ} {C T G : ℕ}
    (hcover : Covered D C (T - C)) (hnd : ws.Nodup) (hfresh : Disjoint D ws.toFinset)
    (hgap : PrefixGapBound G ws) (hwidth : G + 2 * C ≤ T + 1) :
    Covered (D ∪ ws.toFinset) C (T + ws.sum - C) := by
  have hnodup : (D.toList ++ ws).Nodup := by
    apply List.nodup_append.mpr
    refine ⟨Finset.nodup_toList _, hnd, ?_⟩
    intro d hd d' hd' h
    subst d'
    exact (Finset.disjoint_left.mp hfresh) (Finset.mem_toList.mp hd) (List.mem_toFinset.mpr hd')
  have hg := cover_of_growIntervalOk hnodup (by simpa using hcover)
    (growIntervalOk_of_prefixGapBound hgap hwidth)
  simpa only [List.toFinset_append, Finset.toList_toFinset, show T - C + ws.sum = T + ws.sum - C by omega]
    using hg

private theorem sumDivisors_coprime_prime_power {u p : ℕ} (hp : p.Prime) (hpu : ¬ p ∣ u)
    (b : ℕ) : (∑ d ∈ (u * p ^ b).divisors, d) =
      (∑ d ∈ u.divisors, d) * ∑ j ∈ range (b + 1), p ^ j := by
  rw [((hp.coprime_iff_not_dvd.mpr hpu).symm.pow_right b).sum_divisors_mul,
    Nat.sum_divisors_prime_pow hp]

private theorem sumProperDivisors_raise_coprime_prime_power {u p a : ℕ}
    (hp : p.Prime) (hpu : ¬ p ∣ u) :
    (∑ d ∈ (u * p ^ (a + 1)).properDivisors, d) =
      (∑ d ∈ (u * p ^ a).properDivisors, d) + p ^ (a + 1) * (∑ d ∈ u.properDivisors, d) + u * p ^ a := by
  let hsum := sumDivisors_coprime_prime_power hp hpu
  have h : (∑ d ∈ (u * p ^ (a + 1)).divisors, d) =
      (∑ d ∈ (u * p ^ a).divisors, d) + (∑ d ∈ u.divisors, d) * p ^ (a + 1) := by
    rw [hsum, hsum, sum_range_succ, Nat.mul_add]
  rw [Nat.sum_divisors_eq_sum_properDivisors_add_self (n := u),
    Nat.sum_divisors_eq_sum_properDivisors_add_self (n := u * p ^ a),
    Nat.sum_divisors_eq_sum_properDivisors_add_self (n := u * p ^ (a + 1)), Nat.add_mul,
    mul_comm (∑ d ∈ u.properDivisors, d)] at h
  omega

/-- Raise the exponent of `p` by appending the scaled proper divisors of `u`,
then the old full number `m`. The two budget tests express the first interval
lift with additive inequalities over naturals. -/
theorem cover_raise_coprime_prime_power {u p a C G : ℕ} {ds : List ℕ}
    (hu : 0 < u) (hp : p.Prime) (hpu : ¬ p ∣ u) (hnd : ds.Nodup)
    (hds : ds.toFinset = u.properDivisors) (hgap : PrefixGapBound G ds) :
    let m := u * p ^ a
    let n := u * p ^ (a + 1)
    let v := p ^ (a + 1)
    let T := ∑ d ∈ m.properDivisors, d
    let U := ∑ d ∈ u.properDivisors, d
    Covered m.properDivisors C (T - C) →
    v * G + 2 * C ≤ T + 1 →
    m + 2 * C ≤ T + v * U + 1 →
    Covered n.properDivisors C ((∑ d ∈ n.properDivisors, d) - C) := by
  intro m n v T U hcover hscaled hlast
  let ws := ds.map (v * ·)
  have hv : 0 < v := pow_pos hp.pos _
  have hm : 0 < m := Nat.mul_pos hu (pow_pos hp.pos _)
  have hn : n = m * p := by simp only [n, m, pow_succ, mul_assoc]
  have hvnot : ¬ v ∣ m := by
    intro hvm
    apply hpu
    apply (Nat.mul_dvd_mul_iff_left (pow_pos hp.pos a)).mp
    simpa only [v, m, pow_succ, mul_comm p, mul_comm u] using hvm
  have hval {d : ℕ} (hd : d ∈ ws.toFinset) : ∃ e ∈ u.properDivisors, d = v * e := by
    obtain ⟨e, he, heq⟩ := List.mem_map.mp (List.mem_toFinset.mp hd)
    exact ⟨e, hds ▸ List.mem_toFinset.mpr he, heq.symm⟩
  have hfresh : Disjoint m.properDivisors ws.toFinset := by
    apply Finset.disjoint_left.mpr
    intro d hd hd'
    obtain ⟨e, _, rfl⟩ := hval hd'
    exact hvnot ((dvd_mul_right v e).trans (Nat.mem_properDivisors.mp hd).1)
  have hws : ws.Nodup := hnd.map (mul_right_injective₀ hv.ne')
  have hsum : ws.sum = v * U := by
    unfold U
    rw [← hds, sum_toFinset_of_nodup hnd]
    simpa only [List.map_id, ws, id_eq] using List.sum_map_mul_left ds id v
  have hc := cover_of_fresh_prefixGapBound hcover hws hfresh (hgap.scale v) hscaled
  rw [hsum] at hc
  have hnot : m ∉ m.properDivisors ∪ ws.toFinset := by
    intro h
    rcases Finset.mem_union.mp h with h | h
    · exact Nat.self_notMem_properDivisors h
    · obtain ⟨e, _, he⟩ := hval h
      exact hvnot ⟨e, he⟩
  have hmore := subsetSumIntervalInsert hnot hc (by omega : C + m ≤ T + v * U - C + 1)
  have hsub : insert m (m.properDivisors ∪ ws.toFinset) ⊆ n.properDivisors := by
    have hmlt : m < n := by
      rw [hn]
      simpa only [mul_one] using Nat.mul_lt_mul_of_pos_left hp.one_lt hm
    have hmdvd : m ∣ n := hn ▸ dvd_mul_right m p
    intro d hd
    rcases Finset.mem_insert.mp hd with rfl | hd
    · exact Nat.mem_properDivisors.mpr ⟨hmdvd, hmlt⟩
    rcases Finset.mem_union.mp hd with hd | hd
    · exact Nat.mem_properDivisors.mpr
        ⟨(Nat.mem_properDivisors.mp hd).1.trans hmdvd, (Nat.mem_properDivisors.mp hd).2.trans hmlt⟩
    · obtain ⟨e, he, rfl⟩ := hval hd
      obtain ⟨hdvd, hlt⟩ := Nat.mem_properDivisors.mp he
      change v * e ∈ (u * v).properDivisors
      rw [mul_comm u v]
      exact Nat.mem_properDivisors.mpr ⟨mul_dvd_mul_left v hdvd, Nat.mul_lt_mul_of_pos_left hlt hv⟩
  have htotal : (∑ d ∈ n.properDivisors, d) = T + v * U + m :=
    sumProperDivisors_raise_coprime_prime_power (a := a) hp hpu
  rw [htotal, show T + v * U + m - C = T + v * U - C + m by omega]
  exact cover_mono hsub hmore

private theorem mul_sumProperDivisors_le_raise_coprime_prime_power {u p a : ℕ}
    (hp : p.Prime) (hpu : ¬ p ∣ u) :
    p * (∑ d ∈ (u * p ^ a).properDivisors, d) ≤ (∑ d ∈ (u * p ^ (a + 1)).properDivisors, d) := by
  have h : (∑ d ∈ (u * p ^ (a + 1)).divisors, d) =
      p * (∑ d ∈ (u * p ^ a).divisors, d) + ∑ d ∈ u.divisors, d := by
    rw [sumDivisors_coprime_prime_power hp hpu (a + 1), sumDivisors_coprime_prime_power hp hpu a,
      geom_sum_succ, Nat.mul_add, Nat.mul_one, mul_left_comm]
  have hm : u * p ^ (a + 1) = p * (u * p ^ a) := by
    rw [pow_succ]
    ac_rfl
  rw [Nat.sum_divisors_eq_sum_properDivisors_add_self (n := u * p ^ (a + 1)),
    Nat.sum_divisors_eq_sum_properDivisors_add_self (n := u * p ^ a), Nat.mul_add] at h
  conv at h =>
    lhs
    arg 2
    rw [hm]
  omega

/-- If the first interval lift succeeds with a positive lower endpoint, the
same ordered cofactor divisors and budget tests certify all higher exponents. -/
theorem cover_raise_coprime_prime_power_add {u p a C G : ℕ} {ds : List ℕ}
    (hu : 0 < u) (hp : p.Prime) (hpu : ¬ p ∣ u) (hC : 0 < C) (hnd : ds.Nodup)
    (hds : ds.toFinset = u.properDivisors) (hgap : PrefixGapBound G ds) :
    let m := u * p ^ a
    let v := p ^ (a + 1)
    let T := ∑ d ∈ m.properDivisors, d
    let U := ∑ d ∈ u.properDivisors, d
    Covered m.properDivisors C (T - C) →
    v * G + 2 * C ≤ T + 1 →
    m + 2 * C ≤ T + v * U + 1 →
    ∀ j : ℕ, let n := u * p ^ (a + j)
      Covered n.properDivisors C ((∑ d ∈ n.properDivisors, d) - C) := by
  intro m v T U hcover hscaled hlast j
  let M (b : ℕ) := u * p ^ b
  let V (b : ℕ) := p ^ (b + 1)
  let S (b : ℕ) := ∑ d ∈ (M b).properDivisors, d
  have hpush {x y : ℕ} (h : x + 2 * C ≤ y + 1) :
      p * x + 2 * C ≤ p * y + 1 := by
    have hm := Nat.mul_le_mul_left p (show x + (2 * C - 1) ≤ y by omega)
    rw [Nat.mul_add] at hm
    have hl := Nat.le_mul_of_pos_left (2 * C - 1) hp.pos
    omega
  have hstep (b : ℕ) (hc : Covered (M b).properDivisors C (S b - C))
      (hs : V b * G + 2 * C ≤ S b + 1) (hl : M b + 2 * C ≤ S b + V b * U + 1) :
      Covered (M (b + 1)).properDivisors C (S (b + 1) - C) ∧
      V (b + 1) * G + 2 * C ≤ S (b + 1) + 1 ∧
      M (b + 1) + 2 * C ≤ S (b + 1) + V (b + 1) * U + 1 := by
    have hM : M (b + 1) = p * M b := by
      unfold M
      rw [pow_succ]
      ac_rfl
    have hV : V (b + 1) = p * V b := by simp only [V, pow_succ']
    have hS : p * S b ≤ S (b + 1) := mul_sumProperDivisors_le_raise_coprime_prime_power hp hpu
    refine ⟨cover_raise_coprime_prime_power (a := b) hu hp hpu hnd hds hgap hc hs hl, ?_, ?_⟩
    · rw [hV, mul_assoc]
      exact (hpush hs).trans (Nat.add_le_add_right hS 1)
    · rw [hM, hV, mul_assoc p (V b) U]
      have hh := hpush hl
      rw [Nat.mul_add] at hh
      exact hh.trans (Nat.add_le_add_right (Nat.add_le_add_right hS _) 1)
  have hall (i : ℕ) : Covered (M (a + i)).properDivisors C (S (a + i) - C) ∧
      V (a + i) * G + 2 * C ≤ S (a + i) + 1 ∧
      M (a + i) + 2 * C ≤ S (a + i) + V (a + i) * U + 1 := by
    induction i with
    | zero => exact ⟨hcover, hscaled, hlast⟩
    | succ i ih => exact hstep (a + i) ih.1 ih.2.1 ih.2.2
  exact (hall j).1

end OddWeirdSubproblems
end

section
namespace OddWeirdSubproblems

open Finset

/-- Each proper divisor is at most `g` plus the sum of the smaller proper divisors. -/
def GapUpTo (n g : ℕ) : Prop :=
  ∀ d ∈ n.properDivisors, d ≤ g + ∑ x ∈ n.properDivisors.filter (· < d), x

instance (n g : ℕ) : Decidable (GapUpTo n g) := by
  unfold GapUpTo
  infer_instance

private theorem sum_filtered_toFinset_eq_listSum {ds : List ℕ} (hnd : ds.Nodup) (d : ℕ) :
    (∑ x ∈ ds.toFinset.filter (· < d), x) = (ds.filter (fun x => decide (x < d))).sum := by
  rw [← sum_toFinset_of_nodup (hnd.filter (fun x => decide (x < d))), List.toFinset_filter]
  simp

private theorem prefixGapBound_of_sortedLT {ds : List ℕ} {g : ℕ} (hs : ds.SortedLT)
    (hg : ∀ d ∈ ds, d ≤ g + (ds.filter (fun x => decide (x < d))).sum) :
    PrefixGapBound g ds := by
  induction ds generalizing g with
  | nil => trivial
  | cons w ds ih =>
    obtain ⟨hsmall, htail⟩ := List.pairwise_cons.mp hs.pairwise
    refine ⟨?_, ih htail.sortedLT ?_⟩
    · have hnil : ds.filter (fun d => decide (d < w)) = [] := by
        apply List.filter_eq_nil_iff.mpr
        intro d hd
        simpa only [decide_eq_true_eq] using not_lt_of_gt (hsmall d hd)
      have hw := hg w List.mem_cons_self
      simpa [List.filter_cons, hnil] using hw
    · intro d hd
      have hh := hg d (List.mem_cons_of_mem _ hd)
      simpa [List.filter_cons, hsmall d hd, Nat.add_assoc] using hh

/-- Sorting the proper divisors gives a duplicate-free increasing list
whose prefix gap is bounded by `g`. -/
theorem GapUpTo.prefixGapBound_sort {n g : ℕ} (hg : GapUpTo n g) :
    PrefixGapBound g n.properDivisors.sort := by
  let ds := n.properDivisors.sort
  have hd : ds.toFinset = n.properDivisors := Finset.sort_toFinset _ _
  apply prefixGapBound_of_sortedLT (Finset.sortedLT_sort n.properDivisors)
  intro d hmem
  rw [← sum_filtered_toFinset_eq_listSum (Finset.sort_nodup _ _) d, hd]
  exact hg d (hd ▸ List.mem_toFinset.mpr hmem)

end OddWeirdSubproblems
end

section
namespace OddWeirdSubproblems

open Finset

def HasSubsetSum (D : Finset ℕ) (x : ℕ) : Prop := ∃ t ⊆ D, ∑ d ∈ t, d = x

def DenseLowSums (D : Finset ℕ) (C G : ℕ) : Prop :=
  ∀ j, j + G ≤ C → ∃ x, j ≤ x ∧ x < j + G ∧ HasSubsetSum D x

theorem DenseLowSums.mono {D E : Finset ℕ} {C G : ℕ} (h : DenseLowSums D C G)
    (hsub : D ⊆ E) : DenseLowSums E C G := by
  intro j hj
  obtain ⟨x, hx, hy, t, ht, hs⟩ := h j hj
  exact ⟨x, hx, hy, t, ht.trans hsub, hs⟩

theorem gapUpTo_of_central_and_low {n C G : ℕ}
    (hG : 0 < G) (hC : 2 * C ≤ ∑ d ∈ n.properDivisors, d)
    (hcovered : Covered n.properDivisors C ((∑ d ∈ n.properDivisors, d) - C))
    (hlow : DenseLowSums n.properDivisors C G) : GapUpTo n G := by
  intro d hd
  let D := n.properDivisors
  let T := ∑ v ∈ D, v
  let S := ∑ v ∈ D.filter (· < d), v
  change d ≤ G + S
  by_contra! hgap
  have hdT : d ≤ T := single_le_sum (f := fun x : ℕ => x) (fun _ _ => Nat.zero_le _) hd
  have hC' : 2 * C ≤ T := hC
  have hgap' : S + G < d := by omega
  obtain ⟨x, hx, hx', t, hsub, hsum⟩ : ∃ x, S < x ∧ x ≤ S + G ∧ HasSubsetSum D x := by
    by_cases hS : S < C
    · by_cases hspace : S + 1 + G ≤ C
      · obtain ⟨x, hx, hx', hp⟩ := hlow (S + 1) hspace
        exact ⟨x, by omega, by omega, hp⟩
      · have hc := hcovered C le_rfl (by omega : C ≤ T - C)
        exact ⟨C, hS, by omega, hc⟩
    · by_cases hS' : S < T - C
      · have hc := hcovered (S + 1) (by omega) (by omega : S + 1 ≤ T - C)
        exact ⟨S + 1, by omega, by omega, hc⟩
      · let j := T - (S + G)
        have hj : j + G ≤ C := by dsimp [j]; omega
        obtain ⟨z, hz, hz', t, ht, hs⟩ := hlow j hj
        have ht' := sum_sdiff (f := fun v : ℕ => v) ht
        change (∑ v ∈ D \ t, v) + (∑ v ∈ t, v) = T at ht'
        refine ⟨T - z, ?_, ?_, D \ t, sdiff_subset, ?_⟩
        · dsimp [j] at hz'
          omega
        · dsimp [j] at hz
          omega
        · omega
  have hsmall : t ⊆ D.filter (· < d) := by
    intro v hv
    refine Finset.mem_filter.mpr ⟨hsub hv, ?_⟩
    have hle : v ≤ ∑ k ∈ t, k := single_le_sum (f := fun k : ℕ => k) (fun _ _ => Nat.zero_le _) hv
    omega
  have hle : (∑ v ∈ t, v) ≤ S := sum_le_sum_of_subset hsmall
  omega

def lowDensityOk (ds : List ℕ) (C G : ℕ) : Bool :=
  let bits := subsetBits ds
  (List.range (C + 1 - G)).all (fun j =>
    (List.range G).any (fun i => bits.testBit (j + i)))

theorem lowDensityOk_sound {ds : List ℕ} {C G : ℕ} (hn : ds.Nodup)
    (h : lowDensityOk ds C G = true) : DenseLowSums ds.toFinset C G := by
  intro j hj
  simp only [lowDensityOk, List.all_eq_true, List.any_eq_true, List.mem_range] at h
  obtain ⟨i, hi, hbit⟩ := h j (by omega)
  exact ⟨j + i, by omega, by omega, testBit_subsetBits hn hbit⟩

end OddWeirdSubproblems
end

section
namespace OddWeirdSubproblems

open Finset

/-- Append fresh weights in increasing order. The sum of the fresh weights
smaller than `d` is the extra budget available when inserting `d`. -/
theorem cover_of_fresh_finset_steps {D E : Finset ℕ} {C T : ℕ}
    (hcover : Covered D C (T - C)) (hdis : Disjoint D E)
    (hstep : ∀ d ∈ E, d + 2 * C ≤ T + (∑ x ∈ E.filter (· < d), x) + 1) :
    Covered (D ∪ E) C (T + (∑ x ∈ E, x) - C) := by
  induction E using Finset.induction_on_max with
  | empty => simpa using hcover
  | insert d E hlt ih =>
    have hnd : d ∉ E := fun hd => (lt_irrefl d) (hlt d hd)
    have hfilter (x : ℕ) (hx : x ≤ d) : (insert d E).filter (· < x) = E.filter (· < x) := by
      rw [Finset.filter_insert, if_neg (not_lt_of_ge hx)]
    have hc := ih (hdis.mono_right (Finset.subset_insert _ _)) (fun x hx => by
      have h := hstep x (Finset.mem_insert_of_mem hx)
      rwa [hfilter x (hlt x hx).le] at h)
    have hb := hstep d (Finset.mem_insert_self _ _)
    rw [hfilter d le_rfl, Finset.filter_true_of_mem hlt] at hb
    have hnot : d ∉ D ∪ E := by
      have hdD : d ∉ D := fun hd =>
        (Finset.disjoint_left.mp hdis) hd (Finset.mem_insert_self _ _)
      simp [hdD, hnd]
    have hc' := subsetSumIntervalInsert hnot hc (by omega : C + d ≤ T + (∑ x ∈ E, x) - C + 1)
    rw [Finset.sum_insert hnd, Finset.union_insert]
    rw [show T + (d + ∑ x ∈ E, x) - C = T + (∑ x ∈ E, x) - C + d by omega]
    exact hc'

/-- A gap bound for the old proper divisors gives a central interval lift
for a prime already present. The divisors of the prime-free cofactor supply
a disjoint budget for the new weights. -/
theorem cover_raise_existing_prime {u q a C G : ℕ}
    (hu : 0 < u) (hq : q.Prime) (hqu : ¬ q ∣ u) (ha : 0 < a) :
    let n := u * q ^ a
    let T := ∑ d ∈ n.properDivisors, d
    GapUpTo n G → Covered n.properDivisors C (T - C) →
    q * G + 2 * C ≤ (∑ d ∈ u.divisors, d) + 1 →
    Covered (n * q).properDivisors C ((∑ d ∈ (n * q).properDivisors, d) - C) := by
  intro n T hgap hcover hbound
  let D := n.properDivisors
  let E := (n * q).properDivisors \ D
  have hn : 0 < n := Nat.mul_pos hu (pow_pos hq.pos a)
  have hnlt : n < n * q := by
    simpa only [mul_one] using Nat.mul_lt_mul_of_pos_left hq.one_lt hn
  have hDn : D ⊆ (n * q).properDivisors := by
    intro d hd
    obtain ⟨hdiv, hlt⟩ := Nat.mem_properDivisors.mp hd
    exact Nat.mem_properDivisors.mpr ⟨hdiv.trans (dvd_mul_right n q), hlt.trans hnlt⟩
  have hDis : Disjoint D E := Finset.sdiff_disjoint.symm
  have hUnion : D ∪ E = (n * q).properDivisors := by
    exact (Finset.union_comm D E).trans (Finset.sdiff_union_of_subset hDn)
  have hqn : q ∣ n := by
    have hqa : q ∣ q ^ a := by
      simpa only [pow_one] using pow_dvd_pow q ha
    exact dvd_mul_of_dvd_right hqa u
  have hU : u.divisors ⊆ D := by
    have hpow : 1 < q ^ a := by
      simpa only [pow_zero] using pow_lt_pow_right₀ hq.one_lt ha
    have hult : u < n := by
      simpa only [mul_one] using Nat.mul_lt_mul_of_pos_left hpow hu
    intro d hd
    have hdu := Nat.dvd_of_mem_divisors hd
    exact Nat.mem_properDivisors.mpr
      ⟨hdu.trans (dvd_mul_right u (q ^ a)), (Nat.le_of_dvd hu hdu).trans_lt hult⟩
  have hstep (d : ℕ) (hd : d ∈ E) :
      d + 2 * C ≤ T + (∑ x ∈ E.filter (· < d), x) + 1 := by
    obtain ⟨hdnq, hdn⟩ := Finset.mem_sdiff.mp hd
    obtain ⟨hdiv, hlt⟩ := Nat.mem_properDivisors.mp hdnq
    have hqd : q ∣ d := by
      by_contra hnot
      have hcop := (hq.coprime_iff_not_dvd.mpr hnot).symm
      have hdiv' := hcop.dvd_of_dvd_mul_right hdiv
      have hdlt : d < n := lt_of_le_of_ne (Nat.le_of_dvd hn hdiv')
        (fun heq => hnot (heq.symm ▸ hqn))
      exact hdn (Nat.mem_properDivisors.mpr ⟨hdiv', hdlt⟩)
    obtain ⟨w, rfl⟩ := hqd
    have hw : w ∈ D := Nat.mem_properDivisors.mpr
      ⟨(Nat.mul_dvd_mul_iff_left hq.pos).mp (by simpa only [mul_comm n q] using hdiv),
        (Nat.mul_lt_mul_left hq.pos).mp (by simpa only [mul_comm n q] using hlt)⟩
    let I := (D.filter (· < w)).image (q * ·)
    have hscale : I ⊆ D ∪ E.filter (· < q * w) := by
      intro x hx
      obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hx
      obtain ⟨hyD, hyw⟩ := Finset.mem_filter.mp hy
      obtain ⟨hyd, hyn⟩ := Nat.mem_properDivisors.mp hyD
      by_cases hmem : q * y ∈ D
      · exact Finset.mem_union_left _ hmem
      · have hnew : q * y ∈ (n * q).properDivisors := by
          rw [mul_comm n q]
          exact Nat.mem_properDivisors.mpr ⟨mul_dvd_mul_left q hyd, Nat.mul_lt_mul_of_pos_left hyn hq.pos⟩
        exact Finset.mem_union_right _ (Finset.mem_filter.mpr
          ⟨Finset.mem_sdiff.mpr ⟨hnew, hmem⟩, Nat.mul_lt_mul_of_pos_left hyw hq.pos⟩)
    have hIU : Disjoint u.divisors I := by
      apply Finset.disjoint_left.mpr
      intro x hx hxI
      obtain ⟨y, _, rfl⟩ := Finset.mem_image.mp hxI
      exact hqu ((dvd_mul_right q y).trans (Nat.dvd_of_mem_divisors hx))
    have htot := Finset.sum_le_sum_of_subset (f := fun x : ℕ => x)
      (Finset.union_subset (hU.trans Finset.subset_union_left) hscale)
    rw [Finset.sum_union hIU, Finset.sum_union (hDis.mono_right (Finset.filter_subset _ _))] at htot
    have hgw := Nat.mul_le_mul_left q (hgap w hw)
    rw [Nat.mul_add] at hgw
    have hIsum : (∑ x ∈ I, x) = q * (∑ x ∈ D.filter (· < w), x) := by
      unfold I
      rw [Finset.sum_image (fun _ _ _ _ h => mul_left_cancel₀ hq.ne_zero h), ← Finset.mul_sum]
    change _ ≤ q * G + q * (∑ x ∈ D.filter (· < w), x) at hgw
    rw [← hIsum] at hgw
    change _ ≤ T + (∑ x ∈ E.filter (· < q * w), x) at htot
    omega
  have hf := cover_of_fresh_finset_steps hcover hDis hstep
  change Covered (D ∪ E) C (((∑ x ∈ D, x) + ∑ x ∈ E, x) - C) at hf
  rw [← Finset.sum_union hDis, hUnion] at hf
  exact hf

end OddWeirdSubproblems
end

section
namespace OddWeirdSubproblems

open Finset

private theorem properDivisorSubsetOfDvd {n m : ℕ} (hm : 0 < m) (h : n ∣ m) :
    n.properDivisors ⊆ m.properDivisors := by
  intro d hd
  obtain ⟨hdvd, hdlt⟩ := Nat.mem_properDivisors.mp hd
  exact Nat.mem_properDivisors.mpr ⟨hdvd.trans h, hdlt.trans_le (Nat.le_of_dvd hm h)⟩

/-- Increasing the exponents of primes already present preserves the
central interval if each prime passes the lift budget at the original core. -/
theorem cover_mul_existing_prime_factors {u k C G : ℕ} (hu : 0 < u) (hk : 0 < k)
    (hG : 0 < G) (hC : 2 * C ≤ ∑ d ∈ u.properDivisors, d)
    (hcovered : Covered u.properDivisors C ((∑ d ∈ u.properDivisors, d) - C))
    (hlow : DenseLowSums u.properDivisors C G)
    (hprimes : ∀ q : ℕ, q.Prime → q ∣ k →
      q ∣ u ∧ q * G + 2 * C ≤ (∑ d ∈ (ordCompl[q] u).divisors, d) + 1) :
    Covered (u * k).properDivisors C ((∑ d ∈ (u * k).properDivisors, d) - C) := by
  revert hk hprimes
  induction k using induction_on_primes with
  | zero => omega
  | one =>
    intro _ _
    simpa using hcovered
  | prime_mul q k hq ih =>
    intro hkq hprimes
    have hk : 0 < k := Nat.pos_of_mul_pos_left hkq
    have hcov := ih hk (fun p hp hpk => hprimes p hp (dvd_mul_of_dvd_right hpk q))
    let n := u * k
    have hn : 0 < n := Nat.mul_pos hu hk
    have hun : u ∣ n := dvd_mul_right u k
    have hsub := properDivisorSubsetOfDvd hn hun
    have hgap : GapUpTo n G :=
      gapUpTo_of_central_and_low hG (hC.trans (Finset.sum_le_sum_of_subset hsub))
        hcov (hlow.mono hsub)
    obtain ⟨hqu, hbound⟩ := hprimes q hq (dvd_mul_right q k)
    let v := ordCompl[q] n
    have hv : 0 < v := Nat.ordCompl_pos q hn.ne'
    have hqv : ¬ q ∣ v := hq.coprime_iff_not_dvd.mp (Nat.coprime_ordCompl hq hn.ne')
    have hqn : q ∣ n := dvd_mul_of_dvd_left hqu k
    have ha : 0 < n.factorization q := hq.factorization_pos_of_dvd hn.ne' hqn
    have hvn : v * q ^ n.factorization q = n :=
      (mul_comm _ _).trans (Nat.ordProj_mul_ordCompl_eq_self n q)
    have hsubv : (ordCompl[q] u).divisors ⊆ v.divisors :=
      Nat.divisors_subset_of_dvd hv.ne' (Nat.ordCompl_dvd_ordCompl_of_dvd hun q)
    have hbudget : q * G + 2 * C ≤ (∑ d ∈ v.divisors, d) + 1 :=
      hbound.trans (Nat.add_le_add_right (Finset.sum_le_sum_of_subset hsubv) 1)
    have hlift := cover_raise_existing_prime (C := C) (G := G) hv hq hqv ha
      (by simpa only [hvn] using hgap) (by simpa only [hvn] using hcov) hbudget
    simpa only [hvn, n, Nat.mul_assoc, mul_comm k q] using hlift

end OddWeirdSubproblems
end

section
namespace OddWeirdSubproblems

end OddWeirdSubproblems
end

section
namespace OddWeirdSubproblems

open Finset

end OddWeirdSubproblems
end

section
namespace OddWeirdSubproblems

def slotEqual (a b : Slot) : Bool :=
  decide ((a.prime, a.exponent, a.fixed) = (b.prime, b.exponent, b.fixed))

theorem slotEqual_iff_eq (a b : Slot) : slotEqual a b = true ↔ a = b := by
  cases a; cases b; simp [slotEqual, Slot.mk.injEq]

def slotsEqual : List Slot → List Slot → Bool
  | [], [] => true
  | a :: as, b :: bs => slotEqual a b && slotsEqual as bs
  | _, _ => false

theorem slotsEqual_iff_eq (as bs : List Slot) : slotsEqual as bs = true ↔ as = bs := by
  induction as generalizing bs <;> cases bs <;>
    simp [slotsEqual, slotEqual_iff_eq, *]

def boxEqual (a b : Box) : Bool :=
  slotsEqual a.slots b.slots && decide (a.next = b.next) && decide (a.remaining = b.remaining)

theorem boxEqual_iff_eq (a b : Box) : boxEqual a b = true ↔ a = b := by
  cases a; cases b; simp [boxEqual, slotsEqual_iff_eq, Box.mk.injEq, and_assoc]

end OddWeirdSubproblems
end

section
namespace OddWeirdSubproblems

def divisorsFromCoordinates : Coordinates → List ℕ
  | [] => [1]
  | (p, e) :: fs =>
    let ds := divisorsFromCoordinates fs
    (List.range (e + 1)).flatMap (fun i => ds.map (fun d => d * p ^ i))

def mergeDivisors : ℕ → List ℕ → List ℕ → List ℕ
  | 0, xs, ys => xs ++ ys
  | _ + 1, [], ys => ys
  | _ + 1, xs, [] => xs
  | fuel + 1, x :: xs, y :: ys =>
    if x ≤ y then x :: mergeDivisors fuel xs (y :: ys)
    else y :: mergeDivisors fuel (x :: xs) ys

def sortDivisors : ℕ → List ℕ → List ℕ
  | 0, ds => ds
  | fuel + 1, ds =>
    if ds.length < 2 then ds
    else
      let mid := ds.length / 2
      mergeDivisors ds.length (sortDivisors fuel (ds.take mid)) (sortDivisors fuel (ds.drop mid))

def sortedDivisors (fs : Coordinates) : List ℕ :=
  sortDivisors 30 (divisorsFromCoordinates fs)

def smallPrefix : ℕ → List ℕ → List ℕ
  | _, [] => []
  | room, d :: ds => if d ≤ room then d :: smallPrefix (room - d) ds else []

def highestPresent : ℕ → ℕ → ℕ → ℕ
  | 0, _, lo => lo
  | fuel + 1, bits, lo =>
    let mid := lo + 2 ^ fuel
    if bits >>> mid = 0 then highestPresent fuel bits lo
    else highestPresent fuel bits mid

def effectiveLow (bits total : ℕ) : ℕ :=
  let mask := 2 ^ (total / 2 + 1) - 1
  let missing := mask ^^^ (mask &&& bits)
  if missing = 0 then 0 else highestPresent 10 missing 0 + 1

end OddWeirdSubproblems
end

section
namespace OddWeirdSubproblems

end OddWeirdSubproblems
end

section
namespace OddWeirdSubproblems

end OddWeirdSubproblems
end

section
namespace OddWeirdSubproblems

open Finset

theorem coprime_coordinateProduct {p : ℕ} {xs : Coordinates} (hp : p.Prime)
    (hv : ∀ x ∈ xs, x.1.Prime) (hf : ∀ x ∈ xs, p ≠ x.1) : p.Coprime (number xs) := by
  apply Nat.coprime_list_prod_right_iff.mpr
  intro w hw
  obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hw
  rw [← pow_one p]
  exact Nat.coprime_pow_primes _ _ hp (hv x hx) (hf x hx)

theorem erase_coordinate {fs : Coordinates} {p e : ℕ}
    (hv : PrimeCoordinates fs) (hm : (p, e) ∈ fs) :
    let rest := fs.erase (p, e)
    PrimeCoordinates rest ∧ p.Prime ∧ ¬p ∣ number rest ∧ number fs = number rest * p ^ e := by
  intro rest
  have hrest : PrimeCoordinates rest :=
    ⟨fun x hx => hv.1 x (List.erase_subset hx), hv.2.erase (p, e)⟩
  have hp := hv.1 (p, e) hm
  have hpw : (fs.map Prod.fst).Pairwise (· ≠ ·) :=
    List.pairwise_map.mpr (hv.2.imp fun h => Nat.ne_of_lt h)
  have hperm := List.perm_cons_erase hm
  have hn : p ∉ rest.map Prod.fst := by
    have hd := (hperm.map Prod.fst).nodup_iff.mp hpw
    exact (List.nodup_cons.mp hd).1
  have hfresh (x : ℕ × ℕ) (hx : x ∈ rest) : p ≠ x.1 := by
    intro he
    apply hn
    rw [he]
    exact List.mem_map_of_mem hx
  refine ⟨hrest, hp, hp.coprime_iff_not_dvd.mp (coprime_coordinateProduct hp hrest.1 hfresh), ?_⟩
  have hnum := (hperm.map (fun x => x.1 ^ x.2)).prod_nat
  simpa [number, Nat.mul_comm] using hnum

/-- A covered interval reaching the midpoint of the full divisor total
extends to its reflection by taking complements. -/
theorem cover_proper_central {n lo hi : ℕ}
    (h : Covered n.properDivisors lo hi) (hlo : lo ≤ hi)
    (hhi : hi ≤ ∑ d ∈ n.properDivisors, d)
    (hmid : (∑ d ∈ n.properDivisors, d) / 2 ≤ hi) :
    Covered n.properDivisors lo ((∑ d ∈ n.properDivisors, d) - lo) := by
  intro x hx hy
  by_cases hx' : x ≤ hi
  · exact h x hx hx'
  · exact subsetSumIntervalReflect h hlo hhi x (by omega) hy

structure CentralCoverData where
  seed : List ℕ
  growth : List ℕ
  low : ℕ
  seedHigh : ℕ

def CentralCoverData.ok (data : CentralCoverData) (n total : ℕ) : Bool :=
  let high := data.seedHigh + data.growth.sum
  divisorListOk n (data.seed ++ data.growth) &&
    bitIntervalOk data.seed data.low data.seedHigh &&
    growIntervalOk data.low data.seedHigh data.growth &&
    decide (data.low ≤ high ∧ high ≤ total ∧ total / 2 ≤ high)

theorem CentralCoverData.sound {data : CentralCoverData} {n total : ℕ}
    (hsum : ∑ d ∈ n.properDivisors, d = total) (h : data.ok n total = true) :
    Covered n.properDivisors data.low (total - data.low) := by
  simp only [CentralCoverData.ok, Bool.and_eq_true, decide_eq_true_eq] at h
  rw [← hsum]
  exact cover_proper_central (cover_of_validated_growth h.1.1.1 h.1.1.2 h.1.2)
    h.2.1 (hsum.symm ▸ h.2.2.1) (hsum.symm ▸ h.2.2.2)

end OddWeirdSubproblems
end

section
namespace OddWeirdSubproblems

open Finset

/-- The two initial rational budget tests, cleared of denominators. -/
def FreshIntervalBudget (base P r C G M : ℕ) : Prop :=
  let R := base * (P - 2 * r)
  let Z := base * P
  let K := (2 * C - 1) * P
  2 * r * G * Z + M * K ≤ M * R ∧ Z + K ≤ (P + 1) * R

instance (base P r C G M : ℕ) : Decidable (FreshIntervalBudget base P r C G M) := by
  unfold FreshIntervalBudget
  infer_instance

theorem properDivisors_subset_of_dvd {u v : ℕ} (hv : 0 < v) (huv : u ∣ v) :
    u.properDivisors ⊆ v.properDivisors := by
  intro d h
  obtain ⟨hd, hlt⟩ := Nat.mem_properDivisors.mp h
  exact Nat.mem_properDivisors.mpr ⟨hd.trans huv, hlt.trans_le (Nat.le_of_dvd hv huv)⟩

end OddWeirdSubproblems
end

section
namespace OddWeirdSubproblems

open Finset

end OddWeirdSubproblems
end

section
/-! Integer budgets for switching between two orders of adjacent divisor layers. -/

namespace OddWeirdSubproblems

/-- Sufficient conditions at the box minimum for either of the two central
interval lifts to apply at every later deficient prefix. -/
def FreshTwoCaseBudget (base P r C G M : ℕ) : Prop :=
  let R := base * (P - 2 * r)
  let Z := base * P
  let K := (2 * C - 1) * P
  2 * r * Z + M * K ≤ M * R ∧
    Z + K ≤ (P + 1) * R ∧
    2 * r * G * Z + M * K ≤ M * (R + Z) ∧
    2 * r * G * base + (G + 1) * K ≤ R

instance (base P r C G M : ℕ) : Decidable (FreshTwoCaseBudget base P r C G M) := by
  unfold FreshTwoCaseBudget
  infer_instance

open Finset

end OddWeirdSubproblems
end

section
namespace OddWeirdSubproblems

def HeadRangeClosed (ss : List Slot) (r lo hi : ℕ) : Prop :=
  ∀ q, lo ≤ q → q < hi → q.Prime → Odd q →
    (⟨ss ++ [⟨q, 1, false⟩], q + 2, r⟩ : Box).Closed

end OddWeirdSubproblems
end

section
namespace OddWeirdSubproblems

open Finset

structure IntervalSource where
  kind : ℕ
  low : ℕ
  high : ℕ

structure CoreCoverage where
  proper : List ℕ
  small : List ℕ
  growing : List ℕ
  seedLo : ℕ
  seedHi : ℕ
  central : List IntervalSource

def IntervalSource.ok (n : ℕ) (c : CoreCoverage) (t : IntervalSource) : Bool :=
  if t.kind = 0 then
    divisorListOk n (c.small ++ c.growing) &&
      bitIntervalOk c.small c.seedLo c.seedHi &&
      growIntervalOk c.seedLo c.seedHi c.growing &&
      decide (c.seedLo ≤ t.low ∧ t.high ≤ c.seedHi + c.growing.sum)
  else if t.kind = 1 then
    divisorListOk n c.small && bitIntervalOk c.small t.low t.high
  else if t.kind = 2 then
    divisorListOk n c.proper && tightlySorted c.small &&
      decide (c.small = c.proper.take c.small.length) &&
      bitIntervalOk c.small t.low t.high &&
      decide (t.low ≤ t.high ∧ t.high ≤ c.proper.sum)
  else false

structure SweepInterval where
  source : IntervalSource
  multiple : ℕ
  shift : ℕ
  remainUntil : ℕ

end OddWeirdSubproblems
end

section
namespace OddWeirdSubproblems

end OddWeirdSubproblems
end

section
namespace OddWeirdSubproblems

end OddWeirdSubproblems
end

section
namespace OddWeirdSubproblems

/-- A structurally recursive composite test for certificate replay. Finding
any proper factor is sufficient to omit a prime branch. -/
def hasOddFactor (n : ℕ) : ℕ → ℕ → Bool
  | 0, _ => false
  | fuel + 1, d =>
    if n < d * d then false
    else if n % d = 0 then true
    else hasOddFactor n fuel (d + 2)

theorem hasOddFactor_false_of_prime {n : ℕ} (hp : n.Prime) (fuel d : ℕ)
    (hd : 2 ≤ d) : hasOddFactor n fuel d = false := by
  induction fuel generalizing d with
  | zero => rfl
  | succ fuel ih =>
    rw [hasOddFactor]
    split
    · rfl
    · next h =>
      have hlt : d < n := by
        have h₂ := Nat.mul_le_mul_right d hd
        omega
      have hmod : n % d ≠ 0 := by
        intro hmod
        rcases (Nat.dvd_prime hp).mp (Nat.dvd_of_mod_eq_zero hmod) with h₁ | hn <;> omega
      exact (if_neg hmod).trans (ih (d + 2) (by omega))

def mayBeOddPrime (n : ℕ) : Bool := !hasOddFactor n n 3

theorem mayBeOddPrime_of_prime {n : ℕ} (hp : n.Prime) : mayBeOddPrime n = true := by
  simp [mayBeOddPrime, hasOddFactor_false_of_prime hp]

end OddWeirdSubproblems
end

section
namespace OddWeirdSubproblems

/-- A supplied seed and its adjoining weights certify an interval without
recomputing or sorting every proper divisor of the core. -/
structure LiteralInterval where
  seed : List ℕ
  growth : List ℕ
  low : ℕ
  seedHigh : ℕ
  multiple : ℕ
  shift : ℕ

inductive SweepAction where
  | nonprimitive (i stop : ℕ)
  | interval (stop : ℕ) (cert : LiteralInterval)
  | composite (stop : ℕ)
  | point (witness : List ℕ)

def SweepAction.stop (first : ℕ) : SweepAction → ℕ
  | .nonprimitive _ stop | .interval stop _ | .composite stop => stop
  | .point _ => first + 1

structure LiteralInputs where
  point : Box → List ℕ
  sweep : Box → List SweepAction

end OddWeirdSubproblems
end

section
namespace OddWeirdSubproblems

end OddWeirdSubproblems
end

section
namespace OddWeirdSubproblems

end OddWeirdSubproblems
end

section
namespace OddWeirdSubproblems

structure PointReplay where
  verify : Box → List ℕ → Option (List ℕ)
  sound : ∀ {b data tail}, verify b data = some tail → b.Closed

structure SweepVerifier where
  run : Box → ℕ → ℕ → List ℕ → Option (ℕ × List ℕ)
  sound : ∀ {b first top data stop tail}, run b first top data = some (stop, tail) →
    HeadRangeClosed b.slots 0 first stop

structure BranchPruning where
  verify : Box → List ℕ → Option (Bool × List ℕ)
  sound : ∀ {b data tail}, verify b data = some (true, tail) → b.Closed

def BranchPruning.none : BranchPruning where
  verify _ data := some (false, data)
  sound := by
    intro _ _ _ h
    simp at h

inductive ClosedCuts : List Box → Prop
  | nil : ClosedCuts []
  | cons {b : Box} {bs : List Box} : b.Closed → ClosedCuts bs → ClosedCuts (b :: bs)

end OddWeirdSubproblems
end

section
namespace OddWeirdSubproblems

def CentralCoverData.growUntil (low target : ℕ) : ℕ → List ℕ → List ℕ
  | _, [] => []
  | high, d :: ds =>
    if high < target && low + d ≤ high + 1 then
      d :: CentralCoverData.growUntil low target (high + d) ds
    else []

def buildCentralCover (fs : Coordinates) : CentralCoverData :=
  let n := number fs
  let total := divisorSum fs - n
  let ds := (sortedDivisors fs).takeWhile (· < n)
  let seed := smallPrefix 1024 ds
  let low := effectiveLow (subsetBits seed) seed.sum
  let high := seed.sum - low
  let growth := CentralCoverData.growUntil low (total / 2) high (ds.drop seed.length)
  ⟨seed, growth, low, high⟩

end OddWeirdSubproblems
end

section
namespace OddWeirdSubproblems

theorem fixedPowerSum_prod_dvd {ss : List Slot} {xs : Coordinates}
    (hfit : List.Forall₂ Slot.Fits ss xs) :
    ((ss.filter Slot.fixed).map fun s => powerSum s.prime s.exponent).prod ∣ divisorSum xs := by
  induction hfit with
  | nil => simp [divisorSum]
  | @cons s x ss xs hs _ ih =>
    cases hf : s.fixed
    · simpa [List.filter_cons, hf, divisorSum] using
        dvd_mul_of_dvd_right ih (powerSum x.1 x.2)
    · have hsum : powerSum s.prime s.exponent = powerSum x.1 x.2 := by
        rw [hs.2.1, hs.2.2.2 hf]
      simpa [List.filter_cons, hf, hsum, divisorSum] using
        Nat.mul_dvd_mul (dvd_rfl : powerSum x.1 x.2 ∣ powerSum x.1 x.2) ih

end OddWeirdSubproblems
end

section
namespace OddWeirdSubproblems

open Finset

private theorem number_of_fits_mul {ss : List Slot} {xs : Coordinates}
    (h : List.Forall₂ Slot.Fits ss xs) :
    ∃ k : ℕ, 0 < k ∧ number xs = number (ss.map Slot.minimum) * k ∧
      ∀ q, q.Prime → q ∣ k → ∃ s ∈ ss, s.fixed = false ∧ s.prime = q := by
  induction h with
  | nil =>
    refine ⟨1, Nat.one_pos, by simp [number], ?_⟩
    exact fun q hq hd => (hq.ne_one (Nat.dvd_one.mp hd)).elim
  | @cons s x ss xs hx htail ih =>
    obtain ⟨hq, he, hle, hfix⟩ := hx
    obtain ⟨k, hk, hnumber, hprimes⟩ := ih
    let extra := x.2 - s.exponent
    refine ⟨s.prime ^ extra * k, Nat.mul_pos (pow_pos (he ▸ hq.pos) _) hk, ?_, ?_⟩
    · simp only [number_cons, List.map_cons, Slot.minimum, hnumber]
      rw [← he, ← Nat.add_sub_of_le hle, pow_add]
      dsimp [extra]
      ac_rfl
    · intro p hp hd
      rcases hp.dvd_mul.mp hd with h | h
      · have hf : s.fixed = false := by
          cases hf : s.fixed
          · rfl
          · have hzero : extra = 0 := by dsimp [extra]; rw [hfix hf]; simp
            rw [hzero, pow_zero] at h
            exact (hp.ne_one (Nat.dvd_one.mp h)).elim
        have hs : s.prime.Prime := he ▸ hq
        rcases (Nat.dvd_prime hs).mp (hp.dvd_of_dvd_pow h) with h | hp'
        · exact (hp.ne_one h).elim
        · exact ⟨s, by simp, hf, hp'.symm⟩
      · obtain ⟨t, ht, hfix', heq⟩ := hprimes p hp h
        exact ⟨t, List.mem_cons_of_mem _ ht, hfix', heq⟩

theorem properSum_of_validCoordinates {fs : Coordinates} (hv : PrimeCoordinates fs) :
    ∑ d ∈ (number fs).properDivisors, d = divisorSum fs - number fs := by
  have hs := Nat.sum_divisors_eq_sum_properDivisors_add_self (n := number fs)
  rw [← divisorSum_eq hv] at hs
  omega

theorem CentralCoverData.seed_sound {data : CentralCoverData} {n T : ℕ}
    (hok : data.ok n T = true) : data.seed.Nodup ∧ data.seed.toFinset ⊆ n.properDivisors := by
  simp only [CentralCoverData.ok, Bool.and_eq_true, decide_eq_true_eq] at hok
  obtain ⟨hnodup, hseed⟩ := divisorListOk_sound hok.1.1.1
  refine ⟨(List.nodup_append.mp hnodup).1, ?_⟩
  intro x hx
  exact hseed (List.mem_toFinset.mpr (List.mem_append_left _ (List.mem_toFinset.mp hx)))

end OddWeirdSubproblems
end

section
/-! Build a central interval from a short prefix of a box's known factors. -/

namespace OddWeirdSubproblems

open Finset

/-- At each known prime, check the two inequalities for lifting the cover
to all powers of that prime. -/
def knownTailLiftOk (C G : ℕ) (pre : Coordinates) : Coordinates → Bool
  | [] => true
  | (p, e) :: ys =>
    let m := number pre
    let T := divisorSum pre - m
    decide (p * G + 2 * C ≤ T + 1 ∧ m + 2 * C ≤ (p + 1) * T + 1) &&
      knownTailLiftOk C G (pre ++ [(p, e)]) ys

theorem knownTailLiftOk_sound {pre ys : Coordinates} {C G : ℕ}
    (hv : PrimeCoordinates (pre ++ ys)) (hC : 0 < C) (hG : 0 < G)
    (hCT : 2 * C ≤ ∑ d ∈ (number pre).properDivisors, d)
    (hlow : DenseLowSums (number pre).properDivisors C G)
    (hcovered : Covered (number pre).properDivisors C
      ((∑ d ∈ (number pre).properDivisors, d) - C))
    (hok : knownTailLiftOk C G pre ys = true) :
    Covered (number (pre ++ ys)).properDivisors C
      ((∑ d ∈ (number (pre ++ ys)).properDivisors, d) - C) := by
  induction ys generalizing pre with
  | nil => simpa only [List.append_nil] using hcovered
  | cons y ys ih =>
    obtain ⟨p, e⟩ := y
    let m := number pre
    let T := ∑ d ∈ m.properDivisors, d
    let new := pre ++ [(p, e)]
    have hpre := primeCoordinates_left hv
    have hm : 0 < m := number_pos hpre.1
    have hp : p.Prime := hv.1 (p, e) (List.mem_append_right _ (by simp))
    have hnot : ¬ p ∣ m := by
      apply hp.coprime_iff_not_dvd.mp
      exact coprime_coordinateProduct hp hpre.1 fun x hx =>
        ((List.pairwise_append.mp hv.2).2.2 x hx (p, e) (by simp)).ne.symm
    have hT : T = divisorSum pre - m := properSum_of_validCoordinates hpre
    simp only [knownTailLiftOk, Bool.and_eq_true, decide_eq_true_eq] at hok
    have hlift := cover_raise_coprime_prime_power_add (a := 0) hm hp hnot hC
      (Finset.sort_nodup _ _) (Finset.sort_toFinset _ _)
      (gapUpTo_of_central_and_low hG hCT hcovered hlow).prefixGapBound_sort
    simp only [pow_zero, mul_one, zero_add, pow_one] at hlift
    have hs : p * G + 2 * C ≤ T + 1 := by rw [hT]; exact hok.1.1
    have hl : m + 2 * C ≤ T + p * T + 1 := by
      rw [hT]
      simpa only [Nat.add_mul, Nat.one_mul, Nat.add_comm (p * _)] using hok.1.2
    have heq : number new = m * p ^ e := by
      rw [number_append, number_cons, show number [] = 1 from rfl, Nat.mul_one]
    have hv' : PrimeCoordinates (new ++ ys) := by
      simpa only [new, List.append_assoc, List.singleton_append] using hv
    have hm' : 0 < number new := number_pos (primeCoordinates_left hv').1
    have hsub := properDivisors_subset_of_dvd hm' (heq.symm ▸ dvd_mul_right m (p ^ e))
    have hnew := ih hv' (hCT.trans (sum_le_sum_of_subset hsub)) (hlow.mono hsub)
      (heq.symm ▸ hlift hcovered hs hl e) hok.2
    simpa only [new, List.append_assoc, List.singleton_append] using hnew

theorem prefixCoverFromData {b : Box} {G k : ℕ}
    (hv : PrimeCoordinates b.minimum) :
    let pre := b.minimum.take k
    let data := buildCentralCover pre
    data.ok (number pre) (divisorSum pre - number pre) = true →
    2 * data.low ≤ divisorSum pre - number pre →
    0 < data.low → 0 < G → lowDensityOk data.seed data.low G = true →
    knownTailLiftOk data.low G pre (b.minimum.drop k) = true →
    Covered (number b.minimum).properDivisors data.low
      (divisorSum b.minimum - number b.minimum - data.low) ∧
    data.seed.Nodup ∧ data.seed.toFinset ⊆ (number b.minimum).properDivisors := by
  intro pre data hdata hCT hC hG hlow htail
  let ys := b.minimum.drop k
  have heq : pre ++ ys = b.minimum := List.take_append_drop k _
  have hv' : PrimeCoordinates (pre ++ ys) := heq.symm ▸ hv
  have hpre := primeCoordinates_left hv'
  have hsum := properSum_of_validCoordinates hpre
  have hcovered := CentralCoverData.sound hsum hdata
  have ⟨hnd, hsub⟩ := CentralCoverData.seed_sound hdata
  have hdense := (lowDensityOk_sound hnd hlow).mono hsub
  have hc := knownTailLiftOk_sound hv' hC hG
    (hsum.symm ▸ hCT) hdense (hsum.symm ▸ hcovered) htail
  have hdvd : number pre ∣ number b.minimum := by
    rw [← heq, number_append]
    exact dvd_mul_right _ _
  rw [heq, properSum_of_validCoordinates hv] at hc
  exact ⟨hc, hnd, hsub.trans (properDivisors_subset_of_dvd (number_pos hv.1) hdvd)⟩

end OddWeirdSubproblems
end

section
namespace OddWeirdSubproblems

open scoped BigOperators

end OddWeirdSubproblems
end

section
namespace OddWeirdSubproblems

def Box.ClosedBelow (b : Box) (B : ℕ) : Prop :=
  ∀ xs ys, b.Matches xs ys → PrimeCoordinates (xs ++ ys) →
    number (xs ++ ys) < B → (number (xs ++ ys)).Weird →
    (∀ d ∈ (number (xs ++ ys)).properDivisors, d.Deficient) → False

theorem closedBelow_of_closed {b : Box} (h : b.Closed) (B : ℕ) : b.ClosedBelow B :=
  fun xs ys hm hv _ hw hp => h xs ys hm hv hw hp

theorem closeBelow_split_slot {b : Box} {B i : ℕ} {s : Slot}
    (hi : b.slots[i]? = some s) (hf : s.fixed = false)
    (h₁ : ({b with slots := b.slots.set i {s with fixed := true}} : Box).ClosedBelow B)
    (h₂ : ({b with slots := b.slots.set i {s with exponent := s.exponent + 1}} : Box).ClosedBelow B) :
    b.ClosedBelow B := by
  intro xs ys ⟨hf₂, ht, hr⟩ hp hlt hw hprim
  rcases forall₂_slot_split hf₂ hi hf with h | h
  · exact h₁ xs ys ⟨h, ht, hr⟩ hp hlt hw hprim
  · exact h₂ xs ys ⟨h, ht, hr⟩ hp hlt hw hprim

theorem closeBelow_split_next {ss : List Slot} {B p r : ℕ} (hodd : Odd p)
    (hskip : (⟨ss, p + 2, r + 1⟩ : Box).ClosedBelow B)
    (htake : p.Prime → (⟨ss ++ [⟨p, 1, false⟩], p + 2, r⟩ : Box).ClosedBelow B) :
    (⟨ss, p, r + 1⟩ : Box).ClosedBelow B := by
  intro xs ys ⟨hx, hy, hlen⟩ hcoord hlt hw hprim
  cases ys with
  | nil => simp at hlen
  | cons y ys =>
    obtain ⟨q, e⟩ := y
    obtain ⟨hpq, hqlo, hq, hqodd, he, ht⟩ := hy
    change p ≤ q at hpq
    by_cases heq : q = p
    · subst q
      have hfit : Slot.Fits ⟨p, 1, false⟩ (p, e) := ⟨hq, rfl, he, by simp⟩
      have eq : xs ++ (p, e) :: ys = (xs ++ [(p, e)]) ++ ys := by simp [List.append_assoc]
      rw [eq] at hcoord hlt hw hprim
      exact htake hq (xs ++ [(p, e)]) ys
        ⟨List.rel_append hx (.cons hfit .nil), ht, by simpa using hlen⟩ hcoord hlt hw hprim
    · have hqmin : p + 2 ≤ q := by
        obtain ⟨a, ha⟩ := hodd
        obtain ⟨b, hb⟩ := hqodd
        omega
      exact hskip xs ((q, e) :: ys) ⟨hx, ⟨hqmin, hqlo, hq, hqodd, he, ht⟩, hlen⟩
        hcoord hlt hw hprim

end OddWeirdSubproblems
end

section
namespace OddWeirdSubproblems

/-- A rank list specifies a lower bound for each initial prime coordinate.
When fewer coordinates occur, the unused lower bounds have no effect. -/
def RankFloor : List ℕ → Coordinates → Prop
  | [], _ => True
  | _ :: _, [] => True
  | p :: ps, x :: xs => p ≤ x.1 ∧ RankFloor ps xs

theorem tailFits_weaken {p q : ℕ} {xs : Coordinates} (h : TailFits q xs) (hp : p ≤ q := by omega) :
    TailFits p xs := by
  cases xs with
  | nil => trivial
  | cons x xs =>
    obtain ⟨r, e⟩ := x
    obtain ⟨hlo, hpos, hprime, hodd, he, ht⟩ := h
    exact ⟨hp.trans hlo, hpos, hprime, hodd, he, ht⟩

theorem number_ge_floor_product {ps : List ℕ} {xs : Coordinates}
    (hr : RankFloor ps xs) (hlen : ps.length ≤ xs.length)
    (hp : ∀ x ∈ xs, x.1.Prime ∧ 0 < x.2) : ps.prod ≤ number xs := by
  induction ps generalizing xs with
  | nil => exact number_pos (fun x hx => (hp x hx).1)
  | cons p ps ih =>
    cases xs with
    | nil => simp at hlen
    | cons x xs =>
      obtain ⟨q, e⟩ := x
      obtain ⟨hle, ht⟩ := hr
      obtain ⟨hq, he⟩ := hp (q, e) (by simp)
      have hpq : p ≤ q ^ e := hle.trans (by
        simpa using Nat.pow_le_pow_right hq.pos (show 1 ≤ e by omega))
      exact Nat.mul_le_mul hpq
        (ih ht (by simpa using hlen) (fun y hy => hp y (List.mem_cons_of_mem _ hy)))

theorem one_le_limitingIndex {p : ℕ} (hp : 1 < p) : 1 ≤ limitingIndex p := by
  have hp' : (1 : ℚ) < p := by exact_mod_cast hp
  unfold limitingIndex
  rw [le_div_iff₀ (sub_pos.mpr hp')]
  linarith

theorem floorIndex_ge_one {ps : List ℕ} (hp : ∀ p ∈ ps, 1 < p) :
    1 ≤ (ps.map limitingIndex).prod := by
  induction ps with
  | nil => simp
  | cons p ps ih =>
    simp only [List.map_cons, List.prod_cons]
    exact one_le_mul_of_one_le_of_one_le (one_le_limitingIndex (hp p (by simp)))
      (ih (fun q hq => hp q (by simp [hq])))

theorem floorIndex_upper {ps : List ℕ} {xs : Coordinates}
    (hr : RankFloor ps xs) (hlen : xs.length ≤ ps.length)
    (hp : ∀ p ∈ ps, 1 < p) :
    (xs.map fun x => index x.1 x.2).prod ≤ (ps.map limitingIndex).prod := by
  induction ps generalizing xs with
  | nil =>
    have hn : xs = [] := by simpa using hlen
    simp [hn]
  | cons p ps ih =>
    cases xs with
    | nil => exact floorIndex_ge_one hp
    | cons x xs =>
      obtain ⟨q, e⟩ := x
      obtain ⟨hpq, ht⟩ := hr
      have hp' := hp p (by simp)
      have hq : 1 < q := hp'.trans_le hpq
      exact mul_le_mul ((index_le_limitingIndex hq).trans (limitingIndex_antitone hp' hpq))
        (ih ht (by simpa using hlen) (fun r hr => hp r (by simp [hr])))
        (coordinate_prod_nonneg _) (limitingIndex_nonneg hp')

end OddWeirdSubproblems
end

section
/-! Certified dynamic lower bounds for the distinct primes in a tail. -/

namespace OddWeirdSubproblems

/-- Advance past at most `fuel` odd composite numbers. A stopped scan is
still a lower bound, whether or not its returned endpoint is prime. -/
def firstAllowedOdd (p : ℕ) : ℕ → ℕ
  | 0 => p
  | fuel + 1 => if mayBeOddPrime p then p else firstAllowedOdd (p + 2) fuel

theorem firstAllowedOdd_ge (p fuel : ℕ) : p ≤ firstAllowedOdd p fuel := by
  induction fuel generalizing p with
  | zero => rfl
  | succ fuel ih =>
    rw [firstAllowedOdd]
    split
    · rfl
    · exact (Nat.le_add_right _ _).trans (ih _)

theorem firstAllowedOdd_odd {p : ℕ} (hp : Odd p) (fuel : ℕ) : Odd (firstAllowedOdd p fuel) := by
  induction fuel generalizing p with
  | zero => exact hp
  | succ fuel ih =>
    rw [firstAllowedOdd]
    split
    · exact hp
    · exact ih (by obtain ⟨k, hk⟩ := hp; exact ⟨k + 1, by omega⟩)

theorem firstAllowedOdd_le_prime {p q : ℕ} (hp : Odd p) (hq : Odd q)
    (hprime : q.Prime) (hle : p ≤ q) (fuel : ℕ) : firstAllowedOdd p fuel ≤ q := by
  induction fuel generalizing p with
  | zero => exact hle
  | succ fuel ih =>
    rw [firstAllowedOdd]
    split
    · exact hle
    · next h =>
      have hneq : p ≠ q := by
        intro he
        subst q
        exact h (mayBeOddPrime_of_prime hprime)
      obtain ⟨a, ha⟩ := hp
      obtain ⟨b, hb⟩ := hq
      exact ih ⟨a + 1, by omega⟩ (by omega)

def tailPrimeFloor (p : ℕ) : ℕ → List ℕ
  | 0 => []
  | r + 1 =>
    let q := firstAllowedOdd p 32
    q :: tailPrimeFloor (q + 2) r

theorem tailPrimeFloor_length (p r : ℕ) : (tailPrimeFloor p r).length = r := by
  induction r generalizing p with
  | zero => rfl
  | succ r ih => simp only [tailPrimeFloor, List.length_cons, ih]

theorem tailPrimeFloor_gt_one {p : ℕ} (hp : 1 < p) (r : ℕ) :
    ∀ q ∈ tailPrimeFloor p r, 1 < q := by
  induction r generalizing p with
  | zero => simp [tailPrimeFloor]
  | succ r ih =>
    intro q hq
    rcases List.mem_cons.mp hq with rfl | hq
    · exact hp.trans_le (firstAllowedOdd_ge _ _)
    · apply ih (hp.trans_le ((firstAllowedOdd_ge _ _).trans (Nat.le_add_right _ _))) _ hq

theorem tailPrimeFloor_correct {p : ℕ} (hp : Odd p) {xs : Coordinates} (ht : TailFits p xs)
    (r : ℕ) : RankFloor (tailPrimeFloor p r) xs := by
  induction r generalizing p xs with
  | zero => trivial
  | succ r ih =>
    cases xs with
    | nil => trivial
    | cons x xs =>
      obtain ⟨q, e⟩ := x
      obtain ⟨hlo, _, hprime, hodd, _, ht'⟩ := ht
      have hfirst := firstAllowedOdd_le_prime hp hodd hprime hlo 32
      have hodd' : Odd (firstAllowedOdd p 32 + 2) := by
        obtain ⟨k, hk⟩ := firstAllowedOdd_odd hp 32
        exact ⟨k + 1, by omega⟩
      exact ⟨hfirst, ih hodd' (tailFits_weaken ht')⟩

private theorem tailFits_prime_pos {p : ℕ} {xs : Coordinates} (ht : TailFits p xs) :
    ∀ x ∈ xs, x.1.Prime ∧ 0 < x.2 := by
  induction xs generalizing p with
  | nil => simp
  | cons x xs ih =>
    obtain ⟨q, e⟩ := x
    obtain ⟨_, _, hq, _, he, htail⟩ := ht
    intro y hy
    rcases List.mem_cons.mp hy with rfl | hy
    · exact ⟨hq, he⟩
    · exact ih htail y hy

theorem tailPrimeFloor_product_le {p : ℕ} (hp : Odd p) {xs : Coordinates} (ht : TailFits p xs)
    {r : ℕ} (hr : r ≤ xs.length) : (tailPrimeFloor p r).prod ≤ number xs := by
  exact number_ge_floor_product (tailPrimeFloor_correct hp ht _)
    (by simpa only [tailPrimeFloor_length] using hr) (tailFits_prime_pos ht)

theorem closeBelow_of_ranked_minimum_ge {b : Box} {B : ℕ} (hodd : Odd b.next)
    (hB : B ≤ number b.minimum * (tailPrimeFloor b.next b.remaining).prod) : b.ClosedBelow B := by
  intro xs ys ⟨hf, ht, hy⟩ hcoord hlt _ _
  have hx := Nat.le_of_dvd (number_pos (primeCoordinates_left hcoord).1) (minimum_dvd hf)
  have hy' := tailPrimeFloor_product_le hodd ht hy.ge
  rw [number_append] at hlt
  exact hlt.not_ge (hB.trans (Nat.mul_le_mul hx hy'))

def rankedUpperNum (b : Box) : ℕ :=
  (b.slots.map Slot.upperNum).prod * (tailPrimeFloor b.next b.remaining).prod

def rankedUpperDen (b : Box) : ℕ :=
  (b.slots.map Slot.upperDen).prod * ((tailPrimeFloor b.next b.remaining).map (· - 1)).prod

private theorem ranked_indices_eq {ps : List ℕ} (h : ∀ p ∈ ps, 1 < p) :
    (ps.map limitingIndex).prod = (ps.prod : ℚ) / (((ps.map (· - 1)).prod : ℕ) : ℚ) := by
  induction ps with
  | nil => simp
  | cons p ps ih =>
    have hp : 1 ≤ p := (h p (by simp)).le.trans (by omega)
    simp only [List.map_cons, List.prod_cons, Nat.cast_mul]
    rw [ih (fun q hq => h q (by simp [hq])), ← div_mul_div_comm, limitingIndex, Nat.cast_sub hp]
    simp

private theorem ranked_floor_den_pos {ps : List ℕ} (h : ∀ p ∈ ps, 1 < p) :
    0 < (ps.map (· - 1)).prod := by
  induction ps with
  | nil => decide
  | cons p ps ih =>
    have hp := h p (by simp)
    exact Nat.mul_pos (by omega : 0 < p - 1) (ih (fun q hq => h q (by simp [hq])))

theorem close_of_ranked_upper {b : Box} (hnext : 1 < b.next) (hodd : Odd b.next)
    (hbound : rankedUpperNum b ≤ 2 * rankedUpperDen b) : b.Closed := by
  intro xs ys ⟨hslots, htail, hlen⟩ hvalid hw _
  let ps := tailPrimeFloor b.next b.remaining
  have hp : ∀ q ∈ ps, 1 < q := tailPrimeFloor_gt_one hnext _
  have hslot (s : Slot) (hs : s ∈ b.slots) : 1 < s.prime := by
    obtain ⟨x, _, hx⟩ := exists_fit_of_mem hslots hs
    rw [hx.2.1]
    exact hx.1.one_lt
  have hden : 0 < rankedUpperDen b := Nat.mul_pos (slot_den_pos hslot) (ranked_floor_den_pos hp)
  have hupper : (b.slots.map Slot.upper).prod * (ps.map limitingIndex).prod ≤ 2 := by
    rw [slot_upper_eq hslot, ranked_indices_eq hp, div_mul_div_comm, ← Nat.cast_mul, ← Nat.cast_mul]
    change (rankedUpperNum b : ℚ) / (rankedUpperDen b : ℚ) ≤ 2
    rw [div_le_iff₀ (by exact_mod_cast hden)]
    exact_mod_cast hbound
  have hrat := floorIndex_upper (tailPrimeFloor_correct hodd htail b.remaining)
    (by simpa only [tailPrimeFloor_length] using hlen.le) hp
  have hle : ((xs ++ ys).map (fun x => index x.1 x.2)).prod ≤ 2 := by
    rw [List.map_append, List.prod_append]
    exact (mul_le_mul (slot_prod_upper hslots) hrat (coordinate_prod_nonneg _)
      ((coordinate_prod_nonneg _).trans (slot_prod_upper hslots))).trans hupper
  rw [coordinate_index_eq, divisorSum_eq hvalid, ← Nat.abundancyIndex] at hle
  exact (Nat.abundant_iff_two_lt_abundancyIndex.mp hw.1).not_ge hle

end OddWeirdSubproblems
end

section
/-! Propagate a divisor interval using the size bound on each fresh prime. -/

namespace OddWeirdSubproblems

open Finset

/-- The next prime is at most the supplied ceiling, since its suffix
contains as many prime factors at least that large as there are floors. -/
def freshSizeLiftOk (B C G : ℕ) : ℕ → ℕ → List ℕ → List ℕ → Bool
  | _, _, [], [] => true
  | base, total, lo :: floors, hi :: ceilings =>
    decide (B ≤ base * (hi + 1) ^ (floors.length + 1) ∧ hi * G + 2 * C ≤ total + 1) &&
      freshSizeLiftOk B C G (base * lo) (total * lo) floors ceilings
  | _, _, _, _ => false

private theorem suffixPower_le_number {ys : Coordinates} {p : ℕ}
    (ht : TailFits p ys) : p ^ ys.length ≤ number ys := by
  induction ys generalizing p with
  | nil => simp [number]
  | cons y ys ih =>
    obtain ⟨q, e⟩ := y
    obtain ⟨hpq, _, hq, _, he, ht⟩ := ht
    rw [List.length_cons, pow_succ', number_cons]
    exact Nat.mul_le_mul
      (hpq.trans (by simpa using Nat.pow_le_pow_right hq.pos he))
      (ih (tailFits_weaken ht))

/-- A checked table of suffix ceilings verifies the existing interval-lift
inequalities even when the new prime exponents are larger than one. -/
theorem freshSizeLiftOk_sound {B C G base total P : ℕ}
    {pre ys : Coordinates} {floors ceilings : List ℕ}
    (hP : 2 ≤ P) (ht : TailFits P ys) (hf : RankFloor floors ys)
    (hlen : floors.length = ys.length) (hB : number (pre ++ ys) < B)
    (hb : base ≤ number pre) (hs : total ≤ divisorSum pre - number pre)
    (hCT : 2 * C ≤ divisorSum pre - number pre)
    (hratio : number pre ≤ 2 * (divisorSum pre - number pre))
    (hok : freshSizeLiftOk B C G base total floors ceilings = true) :
    knownTailLiftOk C G pre ys = true := by
  induction ys generalizing pre floors ceilings P base total with
  | nil => rfl
  | cons y ys ih =>
    obtain ⟨p, a⟩ := y
    cases floors with
    | nil => simp at hlen
    | cons lo floors =>
      cases ceilings with
      | nil => simp [freshSizeLiftOk] at hok
      | cons hi ceilings =>
        obtain ⟨hPp, hp3, hp, hpodd, ha, ht'⟩ := ht
        obtain ⟨hlo, hf'⟩ := hf
        simp only [List.length_cons, Nat.succ.injEq] at hlen
        simp only [freshSizeLiftOk, Bool.and_eq_true, decide_eq_true_eq] at hok
        obtain ⟨⟨hBhi, hGhi⟩, hok'⟩ := hok
        have hhi : p ≤ hi := by
          by_contra! h
          have hpow := Nat.pow_le_pow_left (show hi + 1 ≤ p by omega) (ys.length + 1)
          have hh := Nat.mul_le_mul hb (hpow.trans
            (suffixPower_le_number (p := p) (ys := (p, a) :: ys)
              ⟨le_rfl, hp3, hp, hpodd, ha, ht'⟩))
          rw [number_append] at hB
          exact hB.not_ge (hBhi.trans (by simpa only [hlen] using hh))
        let T := divisorSum pre - number pre
        let q := p ^ a
        let next := pre ++ [(p, a)]
        have hq : p ≤ q := by simpa [q] using Nat.pow_le_pow_right hp.pos ha
        have hq1 : 1 ≤ q := hp.one_lt.le.trans hq
        have hn : number next = number pre * q := by simp [next, q, number]
        have htNext : T * q ≤ divisorSum next - number next := by
          have hsum : divisorSum next = divisorSum pre * powerSum p a := by
            simp [next, divisorSum]
          rw [hn, hsum, show T = divisorSum pre - number pre from rfl, Nat.sub_mul]
          have hpower : q ≤ powerSum p a := by
            cases a <;> simp [q, powerSum]
          exact Nat.sub_le_sub_right (Nat.mul_le_mul_left _ hpower) _
        have hb' : base * lo ≤ number next := by
          rw [hn]
          exact Nat.mul_le_mul hb (hlo.trans hq)
        have hs' : total * lo ≤ divisorSum next - number next :=
          (Nat.mul_le_mul hs (hlo.trans hq)).trans htNext
        have htMono : T ≤ divisorSum next - number next := by
          simpa using (Nat.mul_le_mul_left T hq1).trans htNext
        have hratio' : number next ≤ 2 * (divisorSum next - number next) := by
          calc
            number next = number pre * q := hn
            _ ≤ 2 * T * q := Nat.mul_le_mul_right q hratio
            _ ≤ _ := by simpa only [Nat.mul_assoc] using Nat.mul_le_mul_left 2 htNext
        have hstep₁ : p * G + 2 * C ≤ T + 1 :=
          (Nat.add_le_add_right (Nat.mul_le_mul_right G hhi) _).trans
            (hGhi.trans (Nat.add_le_add_right hs 1))
        have hstep₂ : number pre + 2 * C ≤ (p + 1) * T + 1 := by
          have hs₄ : 4 * T ≤ (p + 1) * T := Nat.mul_le_mul_right T (by omega)
          change 2 * C ≤ T at hCT
          change number pre ≤ 2 * T at hratio
          omega
        simp only [knownTailLiftOk, Bool.and_eq_true, decide_eq_true_eq]
        refine ⟨⟨hstep₁, hstep₂⟩, ?_⟩
        apply ih (P := p + 2) (by omega) ht' hf' hlen
          (by simpa only [next, List.append_assoc, List.singleton_append] using hB)
          hb' hs' (hCT.trans htMono) hratio' hok'

end OddWeirdSubproblems
end

section
/-! Exclude a small abundance excess by restricting the cofactor to one residue class. -/

namespace OddWeirdSubproblems

/-- If a fixed divisor-sum factor divides both values of the abundance
equation, the two cofactors agree modulo that factor divided by its gcd
with the coefficient. The first member of this class at or above the
cofactor floor gives a lower bound. -/
theorem cofactor_ge_of_excess_residue {A S E L r t : ℕ}
    (hS : 0 < S) (hL : L ≤ t)
    (hr : S ∣ A * r + E) (ht : S ∣ A * t + E) :
    let M := S / Nat.gcd S A
    L + ((r % M + M - L % M) % M) ≤ t := by
  let M := S / Nat.gcd S A
  change L + ((r % M + M - L % M) % M) ≤ t
  have h0 : 0 < M := Nat.div_pos (Nat.le_of_dvd hS (Nat.gcd_dvd_left _ _))
    (Nat.gcd_pos_of_pos_left _ hS)
  have he : A * t ≡ A * r [MOD S] :=
    Nat.ModEq.add_right_cancel' E
      ((Nat.modEq_zero_iff_dvd.mpr ht).trans (Nat.modEq_zero_iff_dvd.mpr hr).symm)
  have hmod : t ≡ r [MOD M] := he.cancel_left_div_gcd hS
  have hLmod : L % M < M := Nat.mod_lt _ h0
  have hsum : L % M ≤ r % M + M := by omega
  have hLadd : t ≡ r % M + M [MOD M] := by
    calc
      t ≡ r [MOD M] := hmod
      _ ≡ r % M + 0 [MOD M] := by simpa using (Nat.mod_modEq r M).symm
      _ ≡ r % M + M [MOD M] := Nat.ModEq.rfl.add (Nat.modulus_modEq_zero.symm)
  have hsub : t - L ≡ r % M + M - L % M [MOD M] :=
    hLadd.sub hL hsum (Nat.mod_modEq L M).symm
  have hle := (show (r % M + M - L % M) % M = (t - L) % M from hsub.symm).trans_le
    (Nat.mod_le _ _)
  omega

/-- The bound rejects a hole when its first available residue exceeds
the cofactor ceiling. -/
theorem cofactor_residue_excludes {A S E L H r t : ℕ} (hS : 0 < S)
    (hL : L ≤ t) (hH : t ≤ H) (hr : S ∣ A * r + E)
    (hcut : let M := S / Nat.gcd S A
      H < L + ((r % M + M - L % M) % M)) :
    ¬ S ∣ A * t + E := by
  intro ht
  exact hcut.not_ge ((cofactor_ge_of_excess_residue hS hL hr ht).trans hH)

end OddWeirdSubproblems
end

section
/-! Bounded divisor palettes with certified exclusion of missing low excesses. -/

namespace OddWeirdSubproblems

open Finset

private theorem properSum_ratio_of_dvd {m u T : ℕ}
    (hm : 0 < m) (hu : 0 < u) (hdiv : m ∣ u)
    (hT : T = ∑ d ∈ m.properDivisors, d) (hratio : m ≤ 2 * T) :
    u ≤ 2 * ∑ d ∈ u.properDivisors, d := by
  have h := Nat.abundancyIndex_le_of_dvd hu.ne' hdiv
  rw [Nat.abundancyIndex, Nat.abundancyIndex, Nat.sum_divisors_eq_sum_properDivisors_add_self,
    Nat.sum_divisors_eq_sum_properDivisors_add_self, ← hT, Nat.cast_add, Nat.cast_add,
    div_le_div_iff₀ (by exact_mod_cast hm) (by exact_mod_cast hu)] at h
  have hr : (m : ℚ) ≤ 2 * T := by exact_mod_cast hratio
  have hs : (0 : ℚ) < m := by exact_mod_cast hm
  have hineq : (u : ℚ) ≤ 2 * ((∑ d ∈ u.properDivisors, d : ℕ) : ℚ) := by
    by_contra! hh
    nlinarith [mul_nonneg (sub_nonneg.mpr hr) (show (0 : ℚ) ≤ u by positivity),
      mul_pos (sub_pos.mpr hh) hs]
  exact_mod_cast hineq

private theorem odd_number_of_factors {xs : Coordinates}
    (h : ∀ x ∈ xs, Odd x.1) : Odd (number xs) := by
  induction xs with
  | nil => simp [number]
  | cons x xs ih =>
    rw [number_cons]
    exact (h x (by simp)).pow.mul (ih fun y hy => h y (List.mem_cons_of_mem _ hy))

private theorem odd_of_fits {ss : List Slot} {xs : Coordinates}
    (hfit : List.Forall₂ Slot.Fits ss xs) (h : ∀ s ∈ ss, Odd s.prime) :
    ∀ x ∈ xs, Odd x.1 := by
  induction hfit with
  | nil => simp
  | @cons s x ss xs hx _ ih =>
    intro y hy
    rcases List.mem_cons.mp hy with rfl | hy
    · exact hx.2.1 ▸ h s (by simp)
    · exact ih (fun t ht => h t (List.mem_cons_of_mem _ ht)) y hy

private theorem odd_of_residue_tail {p : ℕ} {ys : Coordinates} (ht : TailFits p ys) :
    ∀ y ∈ ys, Odd y.1 := by
  induction ys generalizing p with
  | nil => simp
  | cons y ys ih =>
    obtain ⟨q, e⟩ := y
    obtain ⟨_, _, _, ho, _, ht⟩ := ht
    intro y hy
    rcases List.mem_cons.mp hy with rfl | hy
    · exact ho
    · exact ih ht y hy

private def cofactorHoles (S M C bits : ℕ) : List ℕ :=
  ((List.range (C / M + 1)).map (M * ·)).filter fun e =>
    decide (0 < e ∧ e < C ∧ (¬ 4 ∣ S ∨ e % 4 = 2)) && !bits.testBit e

private theorem mem_cofactorHoles {S M C bits e : ℕ} (he : 0 < e) (hC : e < C)
    (hM : M ∣ e) (h4 : ¬ 4 ∣ S ∨ e % 4 = 2) (hb : bits.testBit e = false) :
    e ∈ cofactorHoles S M C bits := by
  simp only [cofactorHoles, List.mem_filter, Bool.and_eq_true, decide_eq_true_eq,
    Bool.not_eq_true', he, hC, h4, hb, and_true]
  refine List.mem_map.mpr ⟨e / M, List.mem_range.mpr (Nat.lt_succ_of_le
    (Nat.div_le_div_right hC.le)), ?_⟩
  exact Nat.mul_div_cancel' hM

private def cofactorResiduesOk (A S L H : ℕ) : List ℕ → List ℕ → Bool
  | [], [] => true
  | e :: holes, r :: residues =>
    let M := S / Nat.gcd S A
    decide (S ∣ A * r + e ∧ H < L + ((r % M + M - L % M) % M)) &&
      cofactorResiduesOk A S L H holes residues
  | _, _ => false

private theorem cofactorResiduesOk_excludes {A S L H t : ℕ} {holes residues : List ℕ}
    (hS : 0 < S) (hL : L ≤ t) (hH : t ≤ H)
    (hok : cofactorResiduesOk A S L H holes residues = true) :
    ∀ e ∈ holes, ¬ S ∣ A * t + e := by
  induction holes generalizing residues with
  | nil => simp
  | cons head holes ih =>
    cases residues with
    | nil => simp [cofactorResiduesOk] at hok
    | cons r residues =>
      simp only [cofactorResiduesOk, Bool.and_eq_true, decide_eq_true_eq] at hok
      intro e he
      rcases List.mem_cons.mp he with rfl | he
      · exact cofactor_residue_excludes hS hL hH hok.1.1 hok.1.2
      · exact ih hok.2 e he

private def cofactorFixedSigma (b : Box) : ℕ :=
  ((b.slots.filter Slot.fixed).map fun s => powerSum s.prime s.exponent).prod

/-- The interval hypotheses for the core and every tail position, together
with one certified cofactor residue for each missing low excess. -/
def cofactorPaletteOk (B : ℕ) (b : Box) (G k : ℕ) (ceilings residues : List ℕ) : Bool :=
  let pre := b.minimum.take k
  let data := buildCentralCover pre
  let m := number b.minimum
  let T := divisorSum b.minimum - m
  let S := cofactorFixedSigma b
  let floors := tailPrimeFloor b.next b.remaining
  data.ok (number pre) (divisorSum pre - number pre) &&
    lowDensityOk data.seed data.low G &&
    decide (2 ≤ b.next ∧ Odd b.next ∧ 0 < G ∧ 0 < data.low ∧ data.low ≤ m ∧ 0 < S ∧
      2 * data.low ≤ divisorSum pre - number pre ∧ 2 * data.low ≤ T ∧ m ≤ 2 * T) &&
    b.slots.all (fun s => decide (Odd s.prime) && (s.fixed || decide (0 < s.exponent ∧
      s.prime * G + 2 * data.low ≤ divisorSum (b.minimum.erase s.minimum) + 1))) &&
    knownTailLiftOk data.low G pre (b.minimum.drop k) &&
    freshSizeLiftOk B data.low G m T floors ceilings &&
    cofactorResiduesOk (2 * m) S floors.prod ((B - 1) / m)
      (cofactorHoles S (Nat.gcd S (2 * m)) data.low (subsetBits data.seed)) residues

private theorem odd_excess_mod_four {n E S : ℕ} (hn : Odd n)
    (hS : S ∣ 2 * n + E) : ¬ 4 ∣ S ∨ E % 4 = 2 := by
  by_cases hs : 4 ∣ S
  · right
    obtain ⟨u, hu⟩ := hn
    obtain ⟨v, hv⟩ := hs.trans hS
    omega
  · exact Or.inl hs

theorem cofactorPaletteOk_closes {B : ℕ} {b : Box} {G k : ℕ}
    {ceilings residues : List ℕ}
    (hok : cofactorPaletteOk B b G k ceilings residues = true) : b.ClosedBelow B := by
  intro xs ys hmatch hv hsize hw _
  let m := number b.minimum
  let u := number xs
  let n := number (xs ++ ys)
  let pre := b.minimum.take k
  let data := buildCentralCover pre
  let C := data.low
  let T := divisorSum b.minimum - m
  let S := cofactorFixedSigma b
  let floors := tailPrimeFloor b.next b.remaining
  simp only [cofactorPaletteOk, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq,
    Bool.or_eq_true] at hok
  obtain ⟨⟨⟨⟨⟨⟨hdata, hlow⟩, hP, hodd, hG, hC, hCm, hS, hpreT, hCT, hratio⟩, hslots⟩,
    hknown⟩, hfresh⟩, hresidue⟩ := hok
  have hxs := primeCoordinates_left hv
  have hvmin := minimum_valid hmatch.1 hxs
  have hm : 0 < m := number_pos hvmin.1
  have hu : 0 < u := number_pos hxs.1
  have hn : 0 < n := hw.1.pos
  have hnodd : Odd n :=
    odd_number_of_factors fun x hx => (List.mem_append.mp hx).elim
      (odd_of_fits hmatch.1 (fun s hs => (hslots s hs).1) x)
      (odd_of_residue_tail hmatch.2.1 x)
  obtain ⟨hcover, hnd, hseed⟩ := prefixCoverFromData hvmin hdata hpreT hC hG hlow hknown
  have hTm : (∑ d ∈ m.properDivisors, d) = T := properSum_of_validCoordinates hvmin
  have hdense : DenseLowSums m.properDivisors C G := (lowDensityOk_sound hnd hlow).mono hseed
  obtain ⟨extra, hExtra, hEq, hprimes⟩ := number_of_fits_mul hmatch.1
  change u = m * extra at hEq
  have hmu : m ∣ u := ⟨extra, hEq⟩
  have hsub := properDivisors_subset_of_dvd hu hmu
  have hTu := properSum_of_validCoordinates hxs
  have hleT : T ≤ divisorSum xs - u := hTm ▸ hTu ▸ Finset.sum_le_sum_of_subset hsub
  have hratio' : u ≤ 2 * (divisorSum xs - u) :=
    hTu ▸ properSum_ratio_of_dvd hm hu hmu hTm.symm hratio
  have hcofactor (q : ℕ) (hp : q.Prime) (hd : q ∣ extra) :
      q ∣ m ∧ q * G + 2 * C ≤ (∑ d ∈ (ordCompl[q] m).divisors, d) + 1 := by
    obtain ⟨s, hs, hfix, hp'⟩ := hprimes q hp hd
    obtain ⟨he, hbudget⟩ := (hslots s hs).2.resolve_left (by simp [hfix])
    have hsm : (q, s.exponent) ∈ b.minimum := by
      exact List.mem_map.mpr ⟨s, hs, by simp [Slot.minimum, hp']⟩
    let rest := b.minimum.erase (q, s.exponent)
    obtain ⟨hrest, hq, hnot, hnumber⟩ := erase_coordinate hvmin hsm
    have hrest' : PrimeCoordinates rest := hrest
    have hnot' : ¬ q ∣ number rest := hnot
    change m = number rest * q ^ s.exponent at hnumber
    have hc : ordCompl[q] m = number rest := by
      rw [hnumber, Nat.mul_comm, Nat.ordCompl_pow_mul_of_not_dvd _ hq hnot']
    constructor
    · rw [hnumber]
      exact dvd_mul_of_dvd_right (dvd_pow_self q he.ne') _
    · rw [hc, ← divisorSum_eq hrest']
      simpa only [Slot.minimum, hp'] using hbudget
  have hcoverU : Covered u.properDivisors C ((∑ d ∈ u.properDivisors, d) - C) := by
    rw [hEq]
    exact cover_mul_existing_prime_factors hm hExtra hG (hTm.symm ▸ hCT)
      (hTm.symm ▸ hcover) hdense hcofactor
  have htail : knownTailLiftOk C G xs ys = true :=
    freshSizeLiftOk_sound hP hmatch.2.1 (tailPrimeFloor_correct hodd hmatch.2.1 _)
      (by rw [tailPrimeFloor_length, hmatch.2.2]) hsize (Nat.le_of_dvd hu hmu) hleT
      (hCT.trans hleT) hratio' hfresh
  have hfull := knownTailLiftOk_sound hv hC hG (hTu.symm ▸ hCT.trans hleT)
    (hdense.mono hsub) hcoverU htail
  have heqN : n = m * (extra * number ys) := by
    change number (xs ++ ys) = _
    rw [number_append]
    change u * number ys = _
    rw [hEq, Nat.mul_assoc]
  have hdivN : m ∣ n := ⟨_, heqN⟩
  have hCN : C ≤ n := hCm.trans (Nat.le_of_dvd hn hdivN)
  have hsubN := properDivisors_subset_of_dvd hn hdivN
  let total := ∑ d ∈ n.properDivisors, d
  let E := total - n
  have ha : n < total := hw.1
  have hE : 0 < E := Nat.sub_pos_of_lt ha
  have hσ : divisorSum (xs ++ ys) = 2 * n + E := by
    rw [divisorSum_eq hv, Nat.sum_divisors_eq_sum_properDivisors_add_self]
    change total + n = _
    dsimp only [E]
    omega
  have hfixed : S ∣ 2 * n + E := by
    rw [← hσ, divisorSum_append]
    exact dvd_mul_of_dvd_left (fixedPowerSum_prod_dvd hmatch.1) _
  have hM : Nat.gcd S (2 * m) ∣ E := by
    have h1 := (Nat.gcd_dvd_left S (2 * m)).trans hfixed
    have h2 : Nat.gcd S (2 * m) ∣ 2 * n := by
      rw [heqN, ← Nat.mul_assoc]
      exact dvd_mul_of_dvd_left (Nat.gcd_dvd_right _ _) _
    simpa using Nat.dvd_sub h1 h2
  have hAttained : HasSubsetSum n.properDivisors E := by
    by_cases hEC : E < C
    · by_cases hb : (subsetBits data.seed).testBit E = true
      · obtain ⟨ds, hds, hs⟩ := testBit_subsetBits hnd hb
        exact ⟨ds, hds.trans (hseed.trans hsubN), hs⟩
      · have hhole := mem_cofactorHoles hE hEC hM (odd_excess_mod_four hnodd hfixed)
          (Bool.eq_false_of_not_eq_true hb)
        let t := extra * number ys
        have hL : floors.prod ≤ t :=
          (tailPrimeFloor_product_le hodd hmatch.2.1 hmatch.2.2.ge).trans
            (Nat.le_mul_of_pos_left _ hExtra)
        have hH : t ≤ (B - 1) / m := by
          apply (Nat.le_div_iff_mul_le hm).mpr
          change n < B at hsize
          have hle : n ≤ B - 1 := by omega
          rwa [heqN, Nat.mul_comm] at hle
        have hselected : S ∣ 2 * m * t + E := by
          rw [Nat.mul_assoc, ← heqN]
          exact hfixed
        exact (cofactorResiduesOk_excludes hS hL hH hresidue E hhole hselected).elim
    · change Covered n.properDivisors C (total - C) at hfull
      exact hfull E (by omega) (by dsimp only [E]; omega)
  obtain ⟨ds, hds, hs⟩ := hAttained
  apply hw.2
  refine ⟨hn, n.properDivisors \ ds, Finset.sdiff_subset, ?_⟩
  have hsum := Finset.sum_sdiff (f := fun d : ℕ => d) hds
  change _ + _ = total at hsum
  dsimp only [E] at hs
  omega

end OddWeirdSubproblems
end

section
namespace Rank12ParentReplay
open OddWeirdSubproblems

inductive Tree where
  | size | ratio | primitive
  | palette (k gap : Nat) (ceilings residues : List Nat)
  | exponent (index : Nat) (fixed raised : Tree)
  | prime (taken skipped : Tree)
  | composite (skipped : Tree)
  | cut (index : Nat)

def check (cuts : List Box) : Tree → Box → Bool
  | .size, b => decide (10^21 ≤ number b.minimum * (tailPrimeFloor b.next b.remaining).prod)
  | .ratio, b => decide (rankedUpperNum b ≤ 2 * rankedUpperDen b)
  | .primitive, b => decide (0 < b.remaining ∧ 2 * number b.minimum ≤ divisorSum b.minimum)
  | .palette k g cs rs, b => cofactorPaletteOk (10^21) b g k cs rs
  | .exponent i fixed raised, b =>
    match b.slots[i]? with
    | none => false
    | some s => !s.fixed &&
      check cuts fixed {b with slots := b.slots.set i {s with fixed := true}} &&
      check cuts raised {b with slots := b.slots.set i {s with exponent := s.exponent + 1}}
  | .prime taken skipped, ⟨ss,p,r+1⟩ =>
    check cuts taken ⟨ss ++ [⟨p,1,false⟩],p+2,r⟩ && check cuts skipped ⟨ss,p+2,r+1⟩
  | .composite skipped, ⟨ss,p,r+1⟩ =>
    decide (¬ Nat.Prime p) && check cuts skipped ⟨ss,p+2,r+1⟩
  | .prime .., ⟨_,_,0⟩ | .composite .., ⟨_,_,0⟩ => false
  | .cut i, b =>
    match cuts[i]? with
    | some c => boxEqual b c
    | none => false

theorem sound {cuts : List Box} (closed : ∀ c ∈ cuts, c.ClosedBelow (10^21))
    (t : Tree) (b : Box) (hp : 1 < b.next) (ho : Odd b.next)
    (ok : check cuts t b = true) : b.ClosedBelow (10^21) := by
  induction t generalizing b with
  | size => exact closeBelow_of_ranked_minimum_ge ho (of_decide_eq_true ok)
  | ratio => exact closedBelow_of_closed (close_of_ranked_upper hp ho (of_decide_eq_true ok)) _
  | primitive =>
    obtain ⟨hr,h⟩ := of_decide_eq_true ok
    exact closedBelow_of_closed (close_minimum_with_tail hr h) _
  | palette k g cs rs => exact cofactorPaletteOk_closes ok
  | exponent i fixed raised ihf ihr =>
    simp only [check] at ok
    split at ok
    next => contradiction
    next s hs =>
      simp only [Bool.and_eq_true] at ok
      obtain ⟨⟨hf,h₁⟩,h₂⟩ := ok
      apply closeBelow_split_slot hs (by simpa using hf)
      · exact ihf _ hp ho h₁
      · exact ihr _ hp ho h₂
  | prime taken skipped iht ihs =>
    obtain ⟨ss,p,_|r⟩ := b
    · contradiction
    · have hp' : 1 < p+2 := by omega
      have ho' : Odd (p+2) := by rcases ho with ⟨j,hj⟩; exact ⟨j+1,by dsimp at hj; omega⟩
      obtain ⟨h₁,h₂⟩ := Bool.and_eq_true_iff.mp ok
      exact closeBelow_split_next ho (ihs _ hp' ho' h₂) (fun _ => iht _ hp' ho' h₁)
  | composite skipped ih =>
    obtain ⟨ss,p,_|r⟩ := b
    · contradiction
    · have hp' : 1 < p+2 := by omega
      have ho' : Odd (p+2) := by rcases ho with ⟨j,hj⟩; exact ⟨j+1,by dsimp at hj; omega⟩
      obtain ⟨hn,h⟩ := Bool.and_eq_true_iff.mp ok
      exact closeBelow_split_next ho (ih _ hp' ho' h) (fun hprime => (of_decide_eq_true hn hprime).elim)
  | cut i =>
    simp only [check] at ok
    split at ok
    next c h =>
      have heq := (boxEqual_iff_eq b c).mp ok
      subst c
      exact closed b (List.mem_of_getElem? h)
    next => contradiction

end Rank12ParentReplay
end

namespace RankTwelveExport
open OddWeirdSubproblems
abbrev RawBox := List (ℕ × ℕ × Bool) × ℕ × ℕ
def decode (b : RawBox) : Box :=
  ⟨b.1.map (fun s => ⟨s.1, s.2.1, s.2.2⟩), b.2.1, b.2.2⟩
def fitsBox := fun (b : List (ℕ × ℕ × Bool) × ℕ × ℕ) (xs ys : List (ℕ × ℕ)) => List.Forall₂ (fun (s : ℕ × ℕ × Bool) (x : ℕ × ℕ) => x.1.Prime ∧ s.1 = x.1 ∧ s.2.1 ≤ x.2 ∧ (s.2.2 = true → s.2.1 = x.2)) b.1 xs ∧ (ys.foldr (fun (x : ℕ × ℕ) (rest : ℕ → Prop) p => p ≤ x.1 ∧ 2 < x.1 ∧ x.1.Prime ∧ Odd x.1 ∧ 0 < x.2 ∧ rest (x.1 + 2)) (fun _ => True)) b.2.1 ∧ ys.length = b.2.2
def closed := fun (b : List (ℕ × ℕ × Bool) × ℕ × ℕ) => ∀ (xs ys : List (ℕ × ℕ)), fitsBox b xs ys → ((∀ x ∈ xs ++ ys, Nat.Prime x.1) ∧ (xs ++ ys).Pairwise (fun x y => x.1 < y.1)) → let n := ((xs ++ ys).map fun (x : ℕ × ℕ) => x.1 ^ x.2).prod; n < 10^21 → n.Weird → (∀ d ∈ n.properDivisors, d.Deficient) → False
theorem tail_iff (ys : Coordinates) (p : ℕ) :
    (ys.foldr (fun (x : ℕ × ℕ) (rest : ℕ → Prop) p => p ≤ x.1 ∧ 2 < x.1 ∧ x.1.Prime ∧ Odd x.1 ∧ 0 < x.2 ∧ rest (x.1 + 2)) (fun _ => True)) p ↔ TailFits p ys := by
  induction ys generalizing p with
  | nil => rfl
  | cons x xs ih =>
    rcases x with ⟨q,e⟩
    simp only [List.foldr_cons, TailFits, ih]
theorem fitsBox_iff (b : RawBox) (xs ys : Coordinates) :
    fitsBox b xs ys ↔ (decode b).Matches xs ys := by
  simp only [fitsBox, decode, Box.Matches, List.forall₂_map_left_iff, Slot.Fits, tail_iff]
theorem closed_iff (b : RawBox) :
    closed b ↔ (decode b).ClosedBelow (10^21) := by
  unfold closed Box.ClosedBelow
  simp only [fitsBox_iff, PrimeCoordinates, number]
end RankTwelveExport

open OddWeirdSubproblems Rank12ParentReplay RankTwelveExport

namespace RankTwelveCertificate

theorem node4175 : (⟨[⟨3,2,true⟩,⟨7,3,true⟩,⟨19,1,true⟩,⟨23,1,true⟩,⟨31,1,false⟩],33,7⟩ : Box).ClosedBelow (10^21) :=
  sound (cuts := []) (by simp) (.exponent 4 (.composite (.composite (.prime (.exponent 5 (.palette 3 3 [92, 109, 138, 198, 383, 2494] []) (.exponent 5 (.palette 3 3 [50, 53, 56, 59, 63, 67] []) .size)) (.composite (.prime (.exponent 5 (.palette 3 3 [91, 106, 130, 175, 303, 1512] []) .size) (.prime (.exponent 5 (.composite (.prime (.exponent 6 (.composite (.composite (.prime .primitive (.composite (.composite (.prime .primitive (.prime .primitive (.composite (.composite (.prime .primitive (.composite (.prime .primitive (.prime .primitive (.composite (.composite (.prime .primitive (.palette 4 3 [103, 109, 117, 128, 163] [6001067439]))))))))))))))))) .size) (.composite (.composite (.prime (.exponent 6 (.composite (.composite (.prime .primitive (.prime .primitive (.composite (.composite (.prime .primitive (.composite (.prime .primitive (.palette 4 3 [100, 109, 122, 148, 246] [3155612861])))))))))) .size) (.composite (.composite (.prime (.exponent 6 (.prime .primitive (.composite (.composite (.prime .primitive (.composite (.prime .primitive (.prime .primitive (.palette 3 3 [98, 104, 112, 127, 166] [5018773587, 3341760761])))))))) .size) (.prime (.exponent 6 (.palette 3 3 [98, 108, 124, 162, 332] []) .size) (.composite (.composite (.prime (.exponent 6 (.palette 3 3 [96, 103, 116, 142, 244] [29867867033, 9944593099, 9927549231, 29833779297]) .size) (.composite (.prime (.exponent 6 (.palette 3 3 [95, 101, 110, 127, 183] [9978312023, 1819992069]) .size) (.prime (.exponent 6 (.palette 3 3 [94, 99, 105, 114, 134] [28680713907, 42698269721, 27389509349, 41407065163]) .size) .size))))))))))))))) .size) (.composite (.prime (.exponent 5 (.composite (.composite (.prime (.exponent 6 (.composite (.composite (.prime .primitive (.prime .primitive (.composite (.composite (.prime .primitive (.composite (.prime .primitive (.palette 3 3 [99, 107, 118, 141, 225] [3743549809, 11230649427])))))))))) .size) (.composite (.composite (.prime (.exponent 6 (.palette 4 3 [97, 109, 128, 172, 407] [1283470303]) .size) (.prime (.exponent 6 (.palette 3 3 [96, 105, 120, 154, 304] []) .size) (.composite (.composite (.prime (.exponent 6 (.palette 4 3 [94, 101, 113, 136, 223] [1702437431]) .size) (.composite (.prime (.exponent 6 (.palette 3 3 [93, 99, 107, 122, 168] [10570188787, 1039718361]) .size) (.prime (.exponent 6 (.palette 3 3 [93, 96, 102, 109, 123] [3517369149, 10552107447]) .size) .size))))))))))))) .size) (.composite (.composite (.prime (.exponent 5 (.composite (.composite (.prime (.exponent 6 (.palette 3 3 [94, 105, 123, 162, 360] [9366494797, 13722524391]) .size) (.prime (.exponent 6 (.palette 3 3 [94, 102, 115, 145, 269] []) .size) (.composite (.composite (.prime (.exponent 6 (.palette 3 3 [92, 98, 109, 128, 198] [279981269, 839943807]) .size) (.composite (.prime (.exponent 6 (.palette 3 3 [91, 96, 103, 115, 149] [12845735113, 4032501339]) .size) (.prime (.exponent 6 (.palette 3 3 [90, 94, 98, 102, 109] [8955358151, 9134490453]) .size) .size)))))))))) .size) (.composite (.composite (.prime (.exponent 5 (.prime (.exponent 6 (.palette 3 3 [92, 99, 111, 138, 242] []) .size) (.composite (.composite (.prime (.exponent 6 (.palette 3 3 [90, 96, 105, 121, 177] [8720648123, 8057624369]) .size) (.composite (.prime (.exponent 6 (.palette 3 3 [89, 94, 99, 109, 133] [12189195271, 17398305813]) .size) .size)))))) .size) (.prime (.exponent 5 (.palette 3 3 [85, 89, 95, 104, 119, 172] []) .size) (.composite (.composite (.prime (.exponent 5 (.composite (.prime (.exponent 6 (.palette 3 3 [87, 91, 95, 102, 117] [20404241567, 17762356701]) .size) .size)) .size) .size)))))))))))))))))) (.exponent 4 (.composite (.composite (.prime (.exponent 5 (.palette 3 3 [52, 55, 58, 63, 68, 80] []) .size) .size))) .size)) _ (by decide) (by decide) (by decide)

theorem node4176 : (⟨[⟨3,2,true⟩,⟨7,3,true⟩,⟨19,1,true⟩,⟨23,1,true⟩,⟨29,1,false⟩],31,7⟩ : Box).ClosedBelow (10^21) :=
  sound (cuts := []) (by simp) (.exponent 4 (.prime (.exponent 5 (.composite (.composite (.prime .primitive (.composite (.prime .primitive (.prime .primitive (.composite (.prime .primitive (.composite (.composite (.prime .primitive (.composite (.composite (.prime .primitive (.prime .primitive (.composite (.composite (.prime .primitive (.composite (.prime .primitive (.prime .primitive (.composite (.composite (.prime .primitive (.composite (.prime (.exponent 6 (.palette 3 3 [99, 102, 104, 106, 110] []) .size) .size)))))))))))))))))))))))))) (.exponent 5 (.composite (.composite (.prime .primitive (.composite (.prime .primitive (.palette 3 3 [54, 57, 60, 62, 64, 68] [3903662681, 3449228043])))))) .size)) (.composite (.composite (.prime (.exponent 5 (.palette 3 3 [94, 110, 140, 202, 396, 2666] []) (.exponent 5 (.palette 3 3 [51, 53, 57, 60, 65, 72] []) .size)) (.composite (.prime (.exponent 5 (.palette 3 3 [92, 107, 132, 179, 314, 1617] []) .size) (.prime (.exponent 5 (.composite (.prime .primitive (.composite (.composite (.prime (.exponent 6 (.composite (.composite (.prime .primitive (.prime .primitive (.composite (.composite (.prime .primitive (.composite (.prime .primitive (.prime .primitive (.composite (.composite (.prime .primitive (.composite (.prime .primitive (.palette 3 3 [102, 105, 109, 113, 124] [7804071679, 3643895037])))))))))))))))) .size) (.composite (.composite (.prime (.exponent 6 (.prime .primitive (.composite (.composite (.prime .primitive (.composite (.prime .primitive (.palette 3 3 [100, 108, 120, 145, 236] [3976316593, 946549779]))))))) .size) (.prime (.exponent 6 (.palette 4 3 [99, 109, 127, 167, 355] [1079340967]) .size) (.composite (.composite (.prime (.exponent 6 (.composite (.prime .primitive (.prime .primitive (.composite (.composite (.prime .primitive (.composite (.prime .primitive .size)))))))) .size) (.composite (.prime (.exponent 6 (.prime .primitive (.composite (.composite (.prime .primitive (.palette 3 3 [96, 100, 104, 108, 115] [6243215197, 5550765591]))))) .size) (.prime (.exponent 6 (.palette 4 3 [95, 100, 107, 118, 143] [11733871219]) .size) (.composite (.composite (.prime (.palette 3 3 [94, 97, 100, 102, 103] [96621253, 106823759]) .size)))))))))))))))))) .size) (.composite (.prime (.exponent 5 (.composite (.composite (.prime (.exponent 6 (.composite (.composite (.prime .primitive (.prime .primitive (.composite (.composite (.prime .primitive (.composite (.prime .primitive (.palette 3 3 [100, 108, 121, 146, 240] [3679483451, 255730353])))))))))) .size) (.composite (.composite (.prime (.exponent 6 (.palette 4 3 [98, 110, 131, 178, 435] [1619864117]) .size) (.prime (.exponent 6 (.palette 3 3 [97, 107, 123, 160, 324] [11282331523, 9086674569]) .size) (.composite (.composite (.prime (.exponent 6 (.palette 4 3 [95, 103, 116, 140, 238] [1819846909]) .size) (.composite (.prime (.exponent 6 (.palette 4 3 [94, 101, 109, 126, 179] [1582325393]) .size) (.prime (.exponent 6 (.palette 3 3 [94, 98, 104, 112, 131] [11233027711, 4146443133]) .size) .size))))))))))))) .size) (.composite (.composite (.prime (.exponent 5 (.composite (.composite (.prime (.exponent 6 (.prime .primitive (.composite (.composite (.prime .primitive (.composite (.prime .primitive (.palette 3 3 [96, 102, 112, 130, 191] [3753524783, 11260574349]))))))) .size) (.prime (.exponent 6 (.palette 3 3 [95, 104, 118, 150, 288] [9596307577, 933562731]) .size) (.composite (.composite (.prime (.exponent 6 (.palette 3 3 [93, 100, 111, 132, 211] [2862768391, 8588305173]) .size) (.composite (.prime (.exponent 6 (.palette 3 3 [92, 98, 105, 119, 159] [14661192707, 11635418121]) .size) (.prime (.exponent 6 (.palette 3 3 [92, 95, 100, 106, 116] [12400850989, 3955832967]) .size) .size)))))))))) .size) (.composite (.composite (.prime (.exponent 5 (.prime (.exponent 6 (.composite (.composite (.prime .primitive (.composite (.prime .primitive (.prime .primitive (.palette 3 3 [93, 97, 102, 110, 125] [4161455959, 12484367877]))))))) .size) (.composite (.composite (.prime (.exponent 6 (.composite (.prime .primitive (.palette 3 3 [91, 97, 103, 116, 151] [3118221097, 9354663291]))) .size) (.composite (.prime (.exponent 6 (.palette 3 3 [90, 95, 101, 112, 143] [3940946669, 11822840007]) .size) (.prime (.exponent 6 (.palette 3 3 [90, 93, 96, 100, 104] [16962619363, 13947058089]) .size) .size))))))) .size) (.prime (.exponent 5 (.composite (.composite (.prime (.exponent 6 (.palette 3 3 [91, 96, 106, 123, 184] [307756143, 923268429]) .size) (.composite (.prime (.exponent 6 (.palette 3 3 [89, 94, 100, 111, 138] [14879244811, 7497254433]) .size) (.prime (.palette 3 3 [89, 92, 95, 99, 101] [176466597, 13559791]) .size)))))) .size) (.composite (.composite (.prime (.exponent 5 (.composite (.prime (.exponent 6 (.palette 3 3 [88, 92, 97, 105, 126] [19563997813, 17957273439]) .size) .size)) .size) .size))))))))))))))))))) (.exponent 4 (.prime (.exponent 5 (.composite (.composite (.prime .primitive (.composite (.prime .primitive (.palette 4 3 [55, 58, 61, 64, 67, 73] [9511777553, 5345828659])))))) .size) (.composite (.composite (.prime (.exponent 5 (.palette 3 3 [53, 56, 60, 66, 73, 91] []) .size) .size)))) .size)) _ (by decide) (by decide) (by decide)

theorem node4177 : (⟨[⟨3,2,true⟩,⟨7,3,true⟩,⟨19,1,true⟩,⟨29,1,false⟩],31,8⟩ : Box).ClosedBelow (10^21) :=
  sound (cuts := []) (by simp) (.exponent 3 (.prime (.exponent 4 (.composite (.composite (.prime (.exponent 5 (.palette 3 3 [89, 104, 130, 183, 341, 1978] []) .size) (.composite (.prime (.exponent 5 (.palette 3 3 [87, 101, 122, 162, 270, 1199] []) .size) (.prime (.exponent 5 (.composite (.prime (.exponent 6 (.palette 4 3 [98, 115, 144, 221, 734] [9930031693]) .size) (.composite (.composite (.prime (.exponent 6 (.composite (.composite (.prime .primitive (.prime .primitive (.composite (.composite (.prime .primitive (.composite (.prime .primitive (.prime .primitive (.palette 3 3 [96, 101, 108, 119, 147] [5683836407, 3872629221]))))))))))) .size) (.composite (.composite (.prime (.exponent 6 (.prime .primitive (.composite (.composite (.prime (.palette 3 3 [102, 116, 146, 272] [11650372307, 5664716921]) (.composite (.prime (.palette 3 3 [101, 112, 135, 219] [13056435839, 9882907517]) (.prime (.palette 3 3 [100, 109, 124, 175] [13902275953, 12420427859]) (.palette 3 3 [94, 98, 104, 113, 132] [4485344569, 13456033707])))))))) .size) (.prime (.exponent 6 (.palette 3 3 [93, 101, 114, 144, 263] []) .size) (.composite (.composite (.prime (.exponent 6 (.palette 3 3 [91, 98, 108, 126, 193] [31928895371, 45999806113, 24354747597, 38425658339]) .size) (.composite (.prime (.exponent 6 (.palette 3 3 [90, 96, 102, 113, 145] [8883314501, 9078103503]) .size) (.prime (.palette 4 3 [90, 93, 97, 101, 106] [559800409, 215081227]) .size))))))))))))))) .size) (.composite (.prime (.exponent 5 (.composite (.composite (.prime (.exponent 6 (.palette 3 3 [94, 106, 128, 177, 444] [13280772883, 11088398649]) .size) (.composite (.composite (.prime (.exponent 6 (.palette 3 3 [92, 102, 118, 153, 322] [9060208861, 11206226583]) .size) (.prime (.exponent 6 (.palette 3 3 [92, 99, 111, 138, 241] []) .size) (.composite (.composite (.prime (.exponent 6 (.palette 4 3 [90, 95, 105, 121, 177] [1350208997]) .size) (.composite (.prime (.exponent 6 (.palette 3 3 [89, 93, 99, 108, 133] [12613714969, 18671864907]) .size) .size)))))))))))) .size) (.composite (.composite (.prime (.exponent 5 (.composite (.composite (.prime (.exponent 6 (.palette 3 3 [90, 99, 114, 144, 286] [10031324839, 12122774517]) .size) (.prime (.exponent 6 (.palette 3 3 [89, 96, 107, 129, 213] []) .size) (.composite (.composite (.prime (.exponent 6 (.palette 3 3 [88, 93, 101, 114, 157] [20027555903, 19347947709]) .size) (.composite (.prime (.exponent 6 (.palette 3 3 [87, 91, 95, 102, 118] [2008002331, 6024006993]) .size) .size))))))))) .size) (.composite (.composite (.prime (.exponent 5 (.prime (.exponent 6 (.palette 3 3 [87, 94, 103, 123, 192] []) .size) (.composite (.composite (.prime (.exponent 6 (.palette 3 3 [86, 90, 97, 108, 141] [1766009201, 5298027603]) .size) (.composite (.prime (.exponent 6 (.palette 3 3 [85, 88, 92, 97, 106] [12972341077, 14955423231]) .size) .size)))))) .size) (.prime (.exponent 5 (.palette 3 3 [82, 85, 89, 96, 106, 136] []) .size) .size))))))))))))))) (.exponent 4 (.composite (.composite (.prime (.exponent 5 (.palette 3 3 [50, 52, 55, 58, 61, 63] []) .size) .size))) .size)) (.composite (.composite (.prime (.exponent 4 (.palette 3 3 [76, 85, 97, 117, 153, 247, 1005] []) .size) (.composite (.prime (.exponent 4 (.palette 3 3 [75, 83, 93, 107, 131, 192, 555] []) .size) (.prime (.exponent 4 (.composite (.prime (.exponent 5 (.composite (.composite (.prime (.exponent 6 (.composite (.composite (.prime (.palette 3 3 [98, 115, 150, 320] [7738943429, 3448510287]) (.prime (.palette 3 3 [97, 110, 137, 259] [15262907251, 6252081753]) (.palette 3 3 [88, 95, 104, 125, 200] [1926302311, 5778906933]))))) .size) (.composite (.composite (.prime (.exponent 6 (.palette 3 3 [86, 94, 106, 130, 232] [14797601737, 463205211]) .size) (.prime (.exponent 6 (.palette 3 3 [86, 91, 100, 117, 173] [13808324303, 18728012909]) .size) (.composite (.composite (.prime (.exponent 6 (.palette 3 3 [84, 88, 94, 102, 127] [5446857649, 16340572947]) .size) .size)))))))))) .size) (.composite (.composite (.prime (.exponent 5 (.composite (.composite (.prime (.exponent 6 (.palette 4 3 [84, 92, 102, 122, 206] [17784741163]) .size) (.prime (.exponent 6 (.palette 3 3 [84, 89, 96, 110, 154] [10639200797, 6383522391]) .size) (.composite (.composite (.prime (.exponent 6 (.palette 3 3 [82, 85, 90, 96, 113] [16865975651, 22592806953]) .size) .size))))))) .size) (.composite (.composite (.prime (.exponent 5 (.prime (.exponent 6 (.palette 3 3 [82, 86, 92, 104, 138] [14462099699, 15015099097]) .size) (.composite (.composite (.prime (.exponent 6 (.palette 3 3 [80, 83, 87, 91, 101] [4233541517, 12700624551]) .size) .size)))) .size) (.prime (.exponent 5 (.composite (.composite (.prime (.palette 4 3 [80, 82, 86, 90, 98] [45874041, 137622123]) .size))) .size) .size))))))))) .size) (.composite (.prime (.exponent 4 (.composite (.composite (.prime (.exponent 5 (.composite (.composite (.prime (.exponent 6 (.palette 3 3 [83, 89, 99, 117, 188] [9292967447, 922102341]) .size) (.prime (.exponent 6 (.palette 3 3 [82, 87, 93, 105, 141] [18327411793, 27126875379]) .size) (.composite (.composite (.prime (.exponent 6 (.palette 3 3 [81, 83, 87, 92, 103] [12126294319, 5827842957]) .size) .size))))))) .size) (.composite (.composite (.prime (.exponent 5 (.prime (.exponent 6 (.palette 3 3 [80, 84, 90, 100, 126] [27060184831, 19279754493]) .size) (.composite (.composite (.prime (.exponent 6 (.palette 3 3 [79, 81, 84, 87, 93] [9109529473, 27328588419]) .size) .size)))) .size) (.prime (.exponent 5 (.composite (.composite (.prime (.exponent 6 (.palette 3 3 [78, 81, 83, 86, 90] [6121177687, 18363533061]) .size) .size))) .size) .size))))))) .size) (.composite (.composite (.prime (.exponent 4 (.composite (.composite (.prime (.exponent 5 (.prime (.exponent 6 (.palette 3 3 [79, 82, 86, 94, 112] [199997869, 599993607]) .size) .size) .size) .size))) .size) .size)))))))))))) (.exponent 3 (.prime (.exponent 4 (.composite (.composite (.prime (.exponent 5 (.palette 3 3 [51, 53, 56, 59, 63, 68] []) .size) .size))) .size) .size) .size)) _ (by decide) (by decide) (by decide)

theorem node4178 : (⟨[⟨3,2,true⟩,⟨7,3,true⟩,⟨19,1,true⟩,⟨23,1,false⟩],25,8⟩ : Box).ClosedBelow (10^21) :=
  sound (cuts := [(⟨[⟨3,2,true⟩,⟨7,3,true⟩,⟨19,1,true⟩,⟨23,1,true⟩,⟨29,1,false⟩],31,7⟩ : Box),(⟨[⟨3,2,true⟩,⟨7,3,true⟩,⟨19,1,true⟩,⟨23,1,true⟩,⟨31,1,false⟩],33,7⟩ : Box)]) (List.forall_mem_cons.mpr ⟨node4176,(List.forall_mem_cons.mpr ⟨node4175,(by simp)⟩)⟩) (.exponent 3 (.composite (.composite (.prime (.cut 0) (.prime (.cut 1) (.composite (.composite (.prime (.exponent 4 (.palette 3 3 [79, 88, 102, 124, 165, 278, 1267] []) .size) (.composite (.prime (.exponent 4 (.palette 3 3 [78, 86, 97, 113, 141, 216, 700] []) .size) (.prime (.exponent 4 (.composite (.prime (.exponent 5 (.composite (.composite (.prime (.exponent 6 (.palette 3 3 [92, 104, 124, 169, 404] [9820448653, 13646689959]) .size) (.composite (.composite (.prime (.exponent 6 (.prime (.palette 3 3 [100, 115, 146, 293] [8741100991, 8651462973]) (.composite (.composite (.prime (.palette 3 3 [98, 109, 133, 226] [6909250753, 3155912259]) (.composite (.prime (.palette 3 3 [96, 106, 123, 182] [6025015781, 503207343]) (.prime (.palette 3 3 [96, 102, 113, 145] [14525511787, 8432855361]) (.composite (.composite (.prime (.palette 3 3 [94, 98, 103, 109] [13867165069, 6457815207]) .size)))))))))) .size) (.prime (.exponent 6 (.composite (.composite (.prime (.palette 3 3 [97, 108, 131, 219] [6298634007, 738334021]) (.composite (.prime (.palette 3 3 [95, 105, 121, 176] [17196358739, 15273940217]) (.prime (.palette 3 3 [95, 101, 112, 141] [5532204253, 16596612759]) (.palette 3 3 [90, 93, 97, 101, 106] [4384414469, 13153243407]))))))) .size) (.composite (.composite (.prime (.exponent 6 (.palette 3 3 [88, 93, 101, 115, 161] [2322018427, 6966055281]) .size) (.composite (.prime (.exponent 6 (.palette 3 3 [87, 91, 96, 103, 121] [18096603079, 12117393237]) .size) .size)))))))))))) .size) (.composite (.composite (.prime (.exponent 5 (.composite (.composite (.prime (.exponent 6 (.palette 3 3 [88, 97, 110, 137, 260] [19416016249, 18711408747]) .size) (.prime (.exponent 6 (.palette 3 3 [88, 94, 103, 123, 194] [20075708831, 19372598493]) .size) (.composite (.composite (.prime (.exponent 6 (.palette 3 3 [86, 90, 97, 108, 142] [20048181473, 15336352419]) .size) (.composite (.prime (.exponent 6 (.palette 3 3 [85, 89, 92, 97, 107] [12069401221, 12486219663]) .size) .size))))))))) .size) (.composite (.composite (.prime (.exponent 5 (.prime (.exponent 6 (.palette 3 3 [86, 91, 100, 117, 174] [10340226577, 8323719731]) .size) (.composite (.composite (.prime (.exponent 6 (.palette 3 3 [84, 88, 94, 103, 128] [24549185391, 23860676173]) .size) .size)))) .size) (.prime (.exponent 5 (.composite (.composite (.prime (.exponent 6 (.palette 3 3 [84, 87, 93, 101, 124] [57824071443, 19132886329, 18920180101, 57398658987]) .size) .size))) .size) .size))))))))) .size) (.composite (.prime (.exponent 4 (.composite (.composite (.prime (.exponent 5 (.composite (.composite (.prime (.exponent 6 (.palette 3 3 [87, 95, 107, 131, 238] [17342986781, 8898080343]) .size) (.prime (.exponent 6 (.palette 3 3 [86, 92, 100, 118, 177] [11966331739, 13614707217]) .size) (.composite (.composite (.prime (.exponent 6 (.palette 3 3 [85, 88, 94, 104, 130] [18211948837, 5754182511]) .size) (.composite (.prime (.palette 3 3 [84, 87, 89, 93, 98] [343618649, 312007947]) .size))))))))) .size) (.composite (.composite (.prime (.exponent 5 (.prime (.exponent 6 (.palette 3 3 [84, 89, 97, 112, 159] [24430542613, 23770987839]) .size) (.composite (.composite (.prime (.exponent 6 (.palette 3 3 [83, 86, 91, 98, 117] [27130422379, 27078307137]) .size) .size)))) .size) (.prime (.exponent 5 (.composite (.composite (.prime (.exponent 6 (.palette 3 3 [82, 85, 90, 97, 113] [11683246301, 6988042903]) .size) .size))) .size) .size))))))) .size) (.composite (.composite (.prime (.exponent 4 (.composite (.composite (.prime (.exponent 5 (.prime (.exponent 6 (.palette 3 3 [82, 87, 93, 105, 141] [22657569487, 12261988461]) .size) (.composite (.composite (.prime (.exponent 6 (.palette 3 3 [81, 84, 88, 92, 104] [17718271921, 22603775763]) .size) .size)))) .size) (.prime (.exponent 5 (.composite (.composite (.prime (.exponent 6 (.palette 3 3 [80, 83, 87, 91, 100] [6786719399, 20360158197]) .size) .size))) .size) .size)))) .size) (.composite (.composite (.prime (.exponent 4 (.prime (.exponent 5 (.composite (.composite (.prime (.palette 3 3 [78, 81, 84, 86, 90] [299901833, 383865499]) .size))) .size) .size) .size) .size)))))))))))))))))) (.exponent 3 (.composite (.composite (.prime (.exponent 4 (.palette 4 3 [52, 57, 62, 69, 81, 108, 220] []) .size) (.prime (.exponent 4 (.composite (.composite (.prime (.exponent 5 (.palette 3 3 [55, 58, 63, 69, 79, 108] []) .size) .size))) .size) .size)))) .size)) _ (by decide) (by decide) (by decide)

theorem node4179 : (⟨[⟨3,2,true⟩,⟨7,3,true⟩,⟨23,1,true⟩,⟨29,1,true⟩,⟨31,1,false⟩],33,7⟩ : Box).ClosedBelow (10^21) :=
  sound (cuts := []) (by simp) (.exponent 4 (.composite (.composite (.prime (.exponent 5 (.composite (.prime (.exponent 6 (.palette 3 3 [100, 124, 172, 310, 1634] []) .size) (.prime (.exponent 6 (.composite (.prime .primitive (.composite (.composite (.prime .primitive (.composite (.composite (.prime .primitive (.prime .primitive (.composite (.composite (.prime .primitive (.composite (.prime .primitive (.palette 3 3 [99, 107, 119, 143, 231] [3250281699]))))))))))))))) .size) (.composite (.prime (.exponent 6 (.composite (.composite (.prime .primitive (.composite (.composite (.prime .primitive (.prime .primitive (.composite (.composite (.prime (.palette 3 3 [107, 123, 161, 328] [9148505893]) (.composite (.prime (.palette 3 3 [106, 120, 148, 265] [5213225561]) (.prime (.palette 3 3 [105, 116, 137, 211] [1910529847]) (.composite (.composite (.prime (.palette 3 3 [103, 111, 124, 159] [8527248289]) (.palette 3 3 [97, 102, 106, 112, 124] [5922694831]))))))))))))))))) .size) (.composite (.composite (.prime (.exponent 6 (.composite (.composite (.prime (.palette 3 3 [107, 130, 182, 466] [8656703591]) (.prime (.palette 3 3 [106, 125, 165, 377] [312352129]) (.composite (.composite (.prime (.palette 3 3 [104, 118, 151, 291] [12923230207]) (.composite (.prime (.palette 3 3 [102, 115, 139, 235] [4308082139]) (.prime (.palette 3 3 [102, 111, 129, 187] [11486852053]) (.palette 3 3 [95, 100, 106, 117, 141] [5395367869]))))))))))) .size) (.composite (.composite (.prime (.exponent 6 (.palette 3 3 [93, 104, 120, 157, 338] [12640298323]) .size) (.prime (.exponent 6 (.palette 3 3 [92, 100, 113, 141, 253] []) .size) (.composite (.composite (.prime (.exponent 6 (.palette 3 3 [91, 97, 106, 124, 185] [8095872971]) .size) (.composite (.prime (.exponent 6 (.palette 3 3 [90, 95, 101, 111, 139] [14351265367]) .size) (.prime (.palette 3 3 [89, 92, 95, 99, 102] [5462809]) .size)))))))))))))))))) .size) (.composite (.prime (.exponent 5 (.palette 3 3 [85, 97, 117, 152, 245, 991] []) .size) (.prime (.exponent 5 (.composite (.prime (.exponent 6 (.composite (.composite (.prime (.palette 3 3 [109, 135, 201, 606] [9372663293]) (.composite (.composite (.prime (.palette 3 3 [107, 129, 179, 452] [8657773331]) (.prime (.palette 3 3 [106, 123, 163, 365] [7913011189]) (.composite (.composite (.prime (.palette 3 3 [103, 117, 149, 282] [5316066187]) (.composite (.prime (.palette 3 3 [102, 114, 137, 228] [13134264599]) (.prime (.palette 3 3 [101, 110, 127, 181] [3531152473]) (.palette 3 3 [95, 99, 105, 115, 136] [4739634529])))))))))))))) .size) (.composite (.composite (.prime (.exponent 6 (.palette 3 3 [92, 103, 124, 168, 401] [13519462771]) .size) (.composite (.composite (.prime (.exponent 6 (.palette 3 3 [90, 100, 114, 145, 291] [16820498557]) .size) (.prime (.exponent 6 (.palette 3 3 [90, 97, 107, 131, 217] []) .size) (.composite (.composite (.prime (.exponent 6 (.palette 3 3 [88, 93, 101, 115, 160] [334982789]) .size) (.composite (.prime (.exponent 6 (.palette 3 3 [87, 91, 96, 103, 120] [12839140153]) .size) .size)))))))))))))) .size) (.composite (.prime (.exponent 5 (.composite (.composite (.prime (.exponent 6 (.composite (.composite (.prime (.palette 3 3 [101, 120, 161, 367] [9170226061]) (.prime (.palette 3 3 [100, 115, 147, 296] [3213054059]) (.composite (.composite (.prime (.palette 3 3 [98, 109, 134, 229] [10907749397]) (.composite (.prime (.palette 3 3 [97, 106, 123, 185] [15153045769]) (.prime (.palette 3 3 [96, 102, 114, 147] [14028893063]) (.composite (.composite (.prime (.palette 3 3 [94, 98, 103, 111] [10124412881]) .size))))))))))))) .size) (.composite (.composite (.prime (.exponent 6 (.palette 3 3 [89, 98, 111, 139, 266] [6789981233]) .size) (.prime (.exponent 6 (.palette 3 3 [88, 95, 104, 125, 199] []) .size) (.composite (.composite (.prime (.exponent 6 (.palette 3 3 [86, 91, 98, 110, 146] [1115390041]) .size) (.composite (.prime (.exponent 6 (.palette 3 3 [85, 89, 93, 99, 110] [3752449757]) .size) .size)))))))))))) .size) (.composite (.composite (.prime (.exponent 5 (.composite (.composite (.prime (.exponent 6 (.palette 3 3 [87, 95, 107, 131, 236] [21257264867]) .size) (.prime (.exponent 6 (.palette 3 3 [86, 92, 100, 118, 176] []) .size) (.composite (.composite (.prime (.exponent 6 (.palette 3 3 [84, 88, 94, 103, 129] [20972189659]) .size) (.composite (.prime (.palette 3 3 [83, 86, 89, 93, 97] [174207143]) .size))))))))) .size) (.composite (.composite (.prime (.exponent 5 (.prime (.exponent 6 (.palette 3 3 [84, 89, 97, 111, 158] []) .size) (.composite (.composite (.prime (.exponent 6 (.palette 3 3 [83, 86, 91, 98, 116] [19759983253]) .size) .size)))) .size) (.prime (.exponent 5 (.palette 3 3 [79, 82, 85, 90, 96, 112] []) .size) .size))))))))))))))) .size) _ (by decide) (by decide) (by decide)

theorem node4180 : (⟨[⟨3,2,true⟩,⟨7,3,true⟩,⟨23,1,true⟩],31,9⟩ : Box).ClosedBelow (10^21) :=
  sound (cuts := []) (by simp) (.prime (.exponent 3 (.composite (.composite (.prime (.exponent 4 (.composite (.prime (.exponent 5 (.palette 3 3 [81, 93, 110, 140, 217, 776] []) .size) (.prime (.exponent 5 (.composite (.prime (.exponent 6 (.composite (.composite (.prime (.palette 3 3 [103, 124, 178, 475] [5142537781]) (.composite (.composite (.prime (.palette 3 3 [100, 119, 158, 354] [16993320027]) (.prime (.palette 3 3 [99, 114, 144, 286] [15852354413]) (.composite (.composite (.prime (.palette 3 3 [97, 108, 132, 221] [7788661779]) (.composite (.prime (.palette 3 3 [96, 105, 121, 178] [16879905983]) (.prime (.palette 3 3 [95, 101, 112, 142] [9099854641]) (.palette 3 3 [90, 93, 97, 102, 107] [5462534393])))))))))))))) .size) (.composite (.composite (.prime (.exponent 6 (.palette 3 3 [88, 97, 114, 149, 314] [14671102907]) .size) (.composite (.composite (.prime (.exponent 6 (.palette 3 3 [86, 94, 105, 129, 228] [6313202869]) .size) (.prime (.exponent 6 (.palette 3 3 [85, 91, 99, 116, 170] []) .size) (.composite (.composite (.prime (.exponent 6 (.palette 3 3 [84, 88, 93, 102, 125] [32991711871, 23299078013]) .size) .size)))))))))))) .size) (.composite (.prime (.exponent 5 (.composite (.composite (.prime (.exponent 6 (.palette 3 3 [86, 95, 111, 142, 287] [7455550183]) .size) (.composite (.composite (.prime (.exponent 6 (.palette 3 3 [84, 92, 102, 123, 209] [13611295561]) .size) (.prime (.exponent 6 (.palette 3 3 [84, 89, 96, 111, 156] []) .size) (.composite (.composite (.prime (.exponent 6 (.palette 3 3 [82, 86, 90, 97, 114] [20877051697]) .size) .size)))))))))) .size) (.composite (.composite (.prime (.exponent 5 (.composite (.composite (.prime (.exponent 6 (.palette 3 3 [82, 89, 98, 116, 185] [5198388139]) .size) (.prime (.exponent 6 (.palette 3 3 [82, 86, 92, 104, 138] []) .size) (.composite (.composite (.prime (.exponent 6 (.palette 3 3 [80, 83, 87, 91, 101] [28768172003]) .size) .size))))))) .size) (.composite (.composite (.prime (.exponent 5 (.prime (.exponent 6 (.palette 3 3 [80, 84, 89, 99, 124] []) .size) (.composite (.composite (.prime (.palette 3 3 [79, 81, 84, 87, 91] [412613901]) .size)))) .size) .size))))))))))) .size) (.composite (.prime (.exponent 4 (.palette 3 3 [73, 79, 88, 100, 120, 169, 429] []) .size) (.prime (.exponent 4 (.composite (.prime (.exponent 5 (.composite (.composite (.prime (.exponent 6 (.palette 3 3 [84, 92, 105, 132, 247] [18772739497]) .size) (.composite (.composite (.prime (.exponent 6 (.palette 3 3 [82, 88, 97, 114, 179] [12098402599]) .size) (.prime (.exponent 6 (.palette 3 3 [81, 86, 91, 103, 134] []) .size) (.composite (.composite (.prime (.exponent 6 (.palette 3 3 [80, 82, 86, 90, 98] [30460165823]) .size) .size)))))))))) .size) (.composite (.composite (.prime (.exponent 5 (.composite (.composite (.prime (.exponent 6 (.palette 3 3 [80, 86, 93, 107, 159] [22995905701]) .size) (.prime (.exponent 6 (.palette 3 3 [79, 83, 88, 97, 119] []) .size) .size)))) .size) (.composite (.composite (.prime (.exponent 5 (.prime (.exponent 6 (.palette 3 3 [78, 81, 85, 91, 107] []) .size) .size) .size) .size)))))))) .size) (.composite (.prime (.exponent 4 (.composite (.composite (.prime (.exponent 5 (.composite (.composite (.prime (.exponent 6 (.palette 3 3 [79, 84, 91, 103, 145] [24403627769]) .size) (.prime (.exponent 6 (.palette 3 3 [78, 81, 85, 92, 108] []) .size) .size)))) .size) (.composite (.composite (.prime (.exponent 5 (.prime (.exponent 6 (.palette 3 3 [76, 79, 82, 87, 97] []) .size) .size) .size) .size)))))) .size) (.composite (.composite (.prime (.exponent 4 (.composite (.composite (.prime (.exponent 5 (.prime (.palette 3 3 [75, 77, 79, 82, 86] [478063363]) .size) .size) .size))) .size) .size))))))))))) .size) (.composite (.composite (.prime (.exponent 3 (.composite (.prime (.exponent 4 (.palette 3 3 [71, 77, 85, 96, 113, 155, 359] []) .size) (.prime (.exponent 4 (.composite (.prime (.exponent 5 (.composite (.composite (.prime (.exponent 6 (.palette 3 3 [81, 88, 99, 121, 207] [15856738411]) .size) (.composite (.composite (.prime (.exponent 6 (.palette 3 3 [79, 85, 92, 104, 150] [8189349637]) .size) (.prime (.exponent 6 (.palette 3 3 [79, 82, 86, 94, 112] [15108977203]) .size) .size))))))) .size) (.composite (.composite (.prime (.exponent 5 (.composite (.composite (.prime (.exponent 6 (.palette 3 3 [77, 82, 88, 98, 133] [9703247263]) .size) (.prime (.exponent 6 (.palette 3 3 [77, 79, 83, 88, 99] [5505980297]) .size) .size)))) .size) (.composite (.composite (.prime (.exponent 5 (.prime (.palette 3 3 [75, 77, 80, 84, 89] [426140999]) .size) .size) .size)))))))) .size) (.composite (.prime (.exponent 4 (.composite (.composite (.prime (.exponent 5 (.composite (.composite (.prime (.exponent 6 (.palette 3 3 [76, 80, 85, 94, 122] [4009920347]) .size) (.prime (.palette 3 3 [75, 78, 80, 84, 91] [60893293]) .size)))) .size) .size))) .size) .size))))) .size) (.composite (.prime (.exponent 3 (.palette 3 3 [65, 69, 74, 79, 85, 96, 115, 187] []) .size) (.prime (.exponent 3 (.composite (.prime (.exponent 4 (.composite (.composite (.prime (.exponent 5 (.composite (.composite (.prime (.exponent 6 (.palette 3 3 [74, 77, 81, 87, 105] [28626793973]) .size) .size))) .size) .size))) .size) .size)) .size) .size))))))) _ (by decide) (by decide) (by decide)

theorem node4181 : (⟨[⟨3,2,true⟩,⟨7,3,true⟩],25,10⟩ : Box).ClosedBelow (10^21) :=
  sound (cuts := []) (by simp) (.composite (.composite (.prime (.exponent 2 (.prime (.exponent 3 (.composite (.composite (.prime (.exponent 4 (.composite (.prime (.exponent 5 (.palette 3 3 [78, 88, 104, 130, 193, 616] []) .size) (.prime (.exponent 5 (.composite (.prime (.exponent 6 (.palette 3 3 [86, 97, 115, 158, 377] [20296472491]) .size) (.composite (.composite (.prime (.exponent 6 (.palette 3 3 [84, 92, 105, 133, 249] [14744100209]) .size) (.composite (.composite (.prime (.exponent 6 (.palette 3 3 [82, 89, 97, 115, 181] [18054619103]) .size) (.prime (.exponent 6 (.palette 3 3 [82, 86, 92, 103, 135] []) .size) (.composite (.composite (.prime (.palette 3 3 [80, 83, 86, 90, 99] [953279677, 77631031]) .size)))))))))))) .size) (.composite (.prime (.exponent 5 (.composite (.composite (.prime (.exponent 6 (.composite (.composite (.prime (.palette 3 3 [90, 102, 127, 228] [22253343119]) (.prime (.palette 3 3 [89, 98, 116, 184] [21075918361]) (.palette 3 3 [82, 87, 93, 106, 142] [1768492021]))))) .size) (.composite (.composite (.prime (.exponent 6 (.palette 3 3 [81, 87, 95, 110, 165] [13934961307]) .size) (.prime (.exponent 6 (.palette 3 3 [80, 84, 89, 98, 123] []) .size) (.composite (.composite (.prime (.palette 3 3 [79, 81, 84, 86, 91] [485395539]) .size)))))))))) .size) (.composite (.composite (.prime (.exponent 5 (.composite (.composite (.prime (.exponent 6 (.palette 3 3 [79, 84, 91, 103, 147] [14719670593]) .size) (.prime (.exponent 6 (.palette 3 3 [78, 81, 85, 93, 109] []) .size) .size)))) .size) (.composite (.composite (.prime (.exponent 5 (.prime (.exponent 6 (.palette 3 3 [76, 79, 82, 88, 98] []) .size) .size) .size) .size))))))))))) .size) (.composite (.prime (.exponent 4 (.palette 3 3 [70, 76, 84, 95, 111, 150, 340] []) .size) (.prime (.exponent 4 (.composite (.prime (.exponent 5 (.composite (.composite (.prime (.exponent 6 (.palette 3 3 [80, 86, 97, 118, 196] [25795383739]) .size) (.composite (.composite (.prime (.exponent 6 (.palette 3 3 [78, 83, 90, 102, 142] [9352914613]) .size) (.prime (.exponent 6 (.palette 3 3 [78, 81, 85, 91, 106] []) .size) .size))))))) .size) (.composite (.composite (.prime (.exponent 5 (.composite (.composite (.prime (.exponent 6 (.palette 3 3 [76, 81, 86, 96, 126] [20146797487]) .size) (.prime (.exponent 6 (.palette 3 3 [76, 78, 81, 86, 94] []) .size) .size)))) .size) (.composite (.composite (.prime (.exponent 5 (.prime (.palette 3 3 [74, 76, 78, 81, 84] [148801751]) .size) .size) .size)))))))) .size) (.composite (.prime (.exponent 4 (.composite (.composite (.prime (.exponent 5 (.composite (.composite (.prime (.exponent 6 (.palette 3 3 [75, 79, 84, 91, 115] [38391679403]) .size) (.prime (.palette 3 3 [74, 77, 79, 82, 86] [577747357]) .size)))) .size) .size))) .size) .size)))))))) .size) (.composite (.composite (.prime (.exponent 3 (.composite (.prime (.exponent 4 (.palette 3 3 [68, 74, 81, 91, 105, 138, 285] []) .size) (.prime (.exponent 4 (.composite (.prime (.exponent 5 (.composite (.composite (.prime (.exponent 6 (.palette 3 3 [77, 83, 92, 108, 164] [401475457]) .size) (.composite (.composite (.prime (.exponent 6 (.palette 3 3 [75, 80, 85, 93, 119] [24339507919]) .size) (.prime (.palette 3 3 [75, 77, 80, 83, 89] [177785561]) .size))))))) .size) (.composite (.composite (.prime (.exponent 5 (.composite (.composite (.prime (.exponent 6 (.palette 3 3 [74, 77, 81, 87, 105] [4457764381]) .size) .size))) .size) .size))))) .size) (.composite (.prime (.exponent 4 (.composite (.composite (.prime (.exponent 5 (.composite (.composite (.prime (.exponent 6 (.palette 3 3 [72, 76, 79, 84, 96] [3533508689]) .size) .size))) .size) .size))) .size) .size))))) .size) (.composite (.prime (.exponent 3 (.palette 3 3 [63, 67, 71, 76, 81, 89, 102, 148] []) .size) (.prime (.exponent 3 (.composite (.prime (.exponent 4 (.composite (.composite (.prime (.exponent 5 (.composite (.composite (.prime (.exponent 6 (.palette 3 3 [70, 73, 75, 78, 83] [28430005151]) .size) .size))) .size) .size))) .size) .size)) .size) .size))))))) .size) (.prime (.exponent 2 (.composite (.composite (.prime (.exponent 3 (.composite (.prime (.exponent 4 (.palette 3 3 [68, 73, 80, 89, 102, 133, 266] []) .size) (.prime (.exponent 4 (.composite (.prime (.exponent 5 (.composite (.composite (.prime (.exponent 6 (.palette 3 3 [76, 81, 90, 104, 154] [11441581763, 34324745289]) .size) (.composite (.composite (.prime (.palette 4 3 [74, 78, 83, 90, 111] [1187669007, 1337240621]) (.prime (.palette 3 3 [74, 76, 78, 81, 83] [601409433, 1804228299, 961152097, 477818559]) .size))))))) .size) (.composite (.composite (.prime (.exponent 5 (.composite (.composite (.prime (.exponent 6 (.palette 3 3 [73, 76, 80, 85, 99] [47989942679, 43810340037]) .size) .size))) .size) .size))))) .size) (.composite (.prime (.exponent 4 (.composite (.composite (.prime (.exponent 5 (.composite (.composite (.prime (.palette 3 3 [71, 74, 77, 81, 90] [684064051, 231110553]) .size))) .size) .size))) .size) .size))))) .size) (.composite (.prime (.exponent 3 (.palette 3 3 [63, 66, 70, 75, 79, 87, 99, 138] []) .size) .size))))) .size) (.composite (.composite (.prime (.exponent 2 (.composite (.prime (.exponent 3 (.palette 4 3 [61, 65, 68, 72, 76, 82, 90, 116] []) .size) .size)) .size) .size))))))) _ (by decide) (by decide) (by decide)

theorem node4182 : (⟨[⟨3,2,true⟩,⟨7,3,true⟩],21,10⟩ : Box).ClosedBelow (10^21) :=
  sound (cuts := [(⟨[⟨3,2,true⟩,⟨7,3,true⟩,⟨23,1,true⟩,⟨29,1,true⟩,⟨31,1,false⟩],33,7⟩ : Box),(⟨[⟨3,2,true⟩,⟨7,3,true⟩,⟨23,1,true⟩],31,9⟩ : Box),(⟨[⟨3,2,true⟩,⟨7,3,true⟩],25,10⟩ : Box)]) (List.forall_mem_cons.mpr ⟨node4179,(List.forall_mem_cons.mpr ⟨node4180,(List.forall_mem_cons.mpr ⟨node4181,(by simp)⟩)⟩)⟩) (.composite (.prime (.exponent 2 (.composite (.composite (.prime (.exponent 3 (.prime (.cut 0) (.composite (.composite (.prime (.exponent 4 (.composite (.prime (.exponent 5 (.palette 3 3 [82, 94, 112, 144, 225, 830] []) .size) (.prime (.exponent 5 (.composite (.prime (.exponent 6 (.palette 3 3 [91, 105, 127, 184, 508] [10904798227]) .size) (.composite (.composite (.prime (.exponent 6 (.palette 3 3 [89, 99, 116, 154, 336] [17150757673]) .size) (.composite (.composite (.prime (.exponent 6 (.palette 3 3 [87, 95, 108, 133, 244] [9818618791]) .size) (.prime (.exponent 6 (.palette 3 3 [87, 92, 101, 120, 182] [14969892929]) .size) (.composite (.composite (.prime (.exponent 6 (.palette 3 3 [85, 89, 95, 105, 134] [22785676607]) .size) (.composite (.prime (.palette 3 3 [84, 87, 90, 94, 100] [179878939]) .size)))))))))))))) .size) (.composite (.prime (.exponent 5 (.composite (.composite (.prime (.exponent 6 (.palette 3 3 [87, 97, 113, 147, 307] [16635562637]) .size) (.composite (.composite (.prime (.exponent 6 (.palette 3 3 [86, 93, 105, 127, 223] [5915566979]) .size) (.prime (.exponent 6 (.palette 3 3 [85, 90, 98, 114, 166] [15697757701]) .size) (.composite (.composite (.prime (.exponent 6 (.palette 3 3 [83, 87, 92, 100, 122] [5888738683]) .size) .size)))))))))) .size) (.composite (.composite (.prime (.exponent 5 (.composite (.composite (.prime (.exponent 6 (.palette 3 3 [84, 91, 100, 120, 198] [10560947321]) .size) (.prime (.exponent 6 (.palette 3 3 [83, 88, 94, 108, 147] [10536547999]) .size) (.composite (.composite (.prime (.exponent 6 (.palette 3 3 [81, 84, 89, 95, 108] [13071208417]) .size) .size))))))) .size) (.composite (.composite (.prime (.exponent 5 (.prime (.exponent 6 (.palette 3 3 [81, 85, 91, 102, 132] [15395446033]) .size) (.composite (.composite (.prime (.palette 3 3 [80, 82, 86, 90, 97] [157616239]) .size)))) .size) (.prime (.exponent 5 (.composite (.composite (.prime (.exponent 6 (.palette 3 3 [79, 82, 85, 88, 94] [11392195641]) .size) .size))) .size) .size)))))))))))) .size) (.composite (.prime (.exponent 4 (.palette 3 3 [73, 80, 89, 102, 123, 175, 458] []) .size) (.prime (.exponent 4 (.composite (.prime (.exponent 5 (.composite (.composite (.prime (.exponent 6 (.palette 3 3 [85, 93, 108, 137, 264] [5888754083]) .size) (.composite (.composite (.prime (.exponent 6 (.prime (.palette 3 3 [90, 99, 118, 192] [22086917201]) (.composite (.composite (.prime (.palette 3 3 [88, 94, 108, 148] [2406011183]) (.composite (.prime (.palette 3 3 [87, 92, 99, 119] [13036306891]) .size)))))) .size) (.prime (.exponent 6 (.palette 3 3 [83, 87, 93, 106, 143] [1933362859]) .size) (.composite (.composite (.prime (.exponent 6 (.palette 3 3 [81, 84, 88, 93, 105] [22466147797]) .size) .size)))))))))) .size) (.composite (.composite (.prime (.exponent 5 (.composite (.composite (.prime (.exponent 6 (.palette 3 3 [81, 87, 95, 111, 170] [23286664439]) .size) (.prime (.exponent 6 (.palette 3 3 [81, 84, 90, 100, 127] [24775459441]) .size) (.composite (.composite (.prime (.palette 3 3 [79, 81, 84, 88, 93] [302649103]) .size))))))) .size) (.composite (.composite (.prime (.exponent 5 (.prime (.exponent 6 (.palette 3 3 [79, 82, 87, 95, 114] [13427188447]) .size) .size) .size) .size)))))))) .size) (.composite (.prime (.exponent 4 (.composite (.composite (.prime (.exponent 5 (.composite (.composite (.prime (.exponent 6 (.palette 3 3 [80, 85, 93, 106, 156] [14709007891]) .size) (.prime (.exponent 6 (.palette 3 3 [79, 83, 87, 95, 116] [26282179829]) .size) .size)))) .size) (.composite (.composite (.prime (.exponent 5 (.prime (.exponent 6 (.palette 3 3 [77, 80, 84, 90, 104] [16433119643]) .size) .size) .size) .size)))))) .size) (.composite (.composite (.prime (.exponent 4 (.composite (.composite (.prime (.exponent 5 (.prime (.exponent 6 (.palette 3 3 [76, 78, 81, 85, 92] [3798523457]) .size) .size) .size) .size))) .size) .size)))))))))))) .size) (.cut 1)))) (.exponent 2 (.composite (.composite (.prime (.exponent 3 (.palette 3 3 [46, 49, 51, 53, 56, 60, 64, 71] []) .size) .size))) .size)) (.cut 2))) _ (by decide) (by decide) (by decide)

theorem node4183 : (⟨[⟨3,2,true⟩,⟨7,3,true⟩],19,10⟩ : Box).ClosedBelow (10^21) :=
  sound (cuts := [(⟨[⟨3,2,true⟩,⟨7,3,true⟩,⟨19,1,true⟩,⟨23,1,false⟩],25,8⟩ : Box),(⟨[⟨3,2,true⟩,⟨7,3,true⟩,⟨19,1,true⟩,⟨29,1,false⟩],31,8⟩ : Box),(⟨[⟨3,2,true⟩,⟨7,3,true⟩],21,10⟩ : Box)]) (List.forall_mem_cons.mpr ⟨node4178,(List.forall_mem_cons.mpr ⟨node4177,(List.forall_mem_cons.mpr ⟨node4182,(by simp)⟩)⟩)⟩) (.prime (.exponent 2 (.composite (.prime (.cut 0) (.composite (.composite (.prime (.cut 1) (.prime (.exponent 3 (.composite (.composite (.prime (.exponent 4 (.palette 3 3 [76, 84, 96, 115, 150, 239, 940] []) .size) (.composite (.prime (.exponent 4 (.palette 4 3 [75, 82, 92, 105, 128, 186, 519] []) .size) (.prime (.exponent 4 (.composite (.prime (.exponent 5 (.composite (.composite (.prime (.exponent 6 (.palette 3 3 [87, 96, 112, 145, 299] [10517090549, 10465063647]) .size) (.composite (.composite (.prime (.exponent 6 (.palette 3 3 [85, 93, 104, 126, 217] [12425833883, 13848381649]) .size) (.prime (.exponent 6 (.palette 3 3 [85, 90, 97, 113, 162] []) .size) (.composite (.composite (.prime (.exponent 6 (.palette 3 3 [83, 86, 92, 99, 119] [6141827697, 18425483091, 42992793879, 55276449273]) .size) .size)))))))))) .size) (.composite (.composite (.prime (.exponent 5 (.composite (.composite (.prime (.exponent 6 (.palette 3 3 [83, 90, 100, 118, 193] [23120497217, 16645971651]) .size) (.prime (.exponent 6 (.palette 3 3 [83, 87, 94, 106, 144] []) .size) (.composite (.composite (.prime (.exponent 6 (.palette 3 3 [81, 84, 88, 93, 105] [18969829609, 27037360827]) .size) .size))))))) .size) (.composite (.composite (.prime (.exponent 5 (.prime (.exponent 6 (.palette 3 3 [81, 85, 90, 101, 129] []) .size) (.composite (.composite (.prime (.palette 4 3 [79, 82, 85, 88, 95] [355732301, 1067196903]) .size)))) .size) (.prime (.exponent 5 (.palette 3 3 [77, 79, 81, 84, 87, 92] []) .size) .size))))))))) .size) (.composite (.prime (.exponent 4 (.composite (.composite (.prime (.exponent 5 (.composite (.composite (.prime (.exponent 6 (.palette 3 3 [82, 88, 97, 113, 176] [17736992773, 24457058319]) .size) (.prime (.exponent 6 (.palette 3 3 [81, 85, 91, 102, 131] []) .size) (.composite (.composite (.prime (.exponent 6 (.palette 3 3 [80, 82, 85, 89, 96] [27177932621, 16358245863]) .size) .size))))))) .size) (.composite (.composite (.prime (.exponent 5 (.prime (.exponent 6 (.palette 3 3 [79, 83, 88, 96, 118] []) .size) .size) .size) .size)))))) .size) (.composite (.composite (.prime (.exponent 4 (.composite (.composite (.prime (.exponent 5 (.prime (.exponent 6 (.palette 3 3 [77, 80, 84, 91, 105] []) .size) .size) .size) .size))) .size) .size))))))))))) .size) (.composite (.composite (.prime (.exponent 3 (.palette 3 3 [68, 73, 79, 88, 101, 121, 170, 435] []) .size) (.composite (.prime (.exponent 3 (.palette 4 3 [67, 71, 76, 82, 90, 102, 126, 226] []) .size) (.prime (.exponent 3 (.composite (.prime (.exponent 4 (.composite (.composite (.prime (.exponent 5 (.composite (.composite (.prime (.exponent 6 (.palette 3 3 [76, 81, 87, 96, 127] [26746159441, 1165198323]) .size) (.prime (.exponent 6 (.palette 3 3 [76, 78, 81, 86, 95] [1131830279, 3395490837]) .size) .size)))) .size) (.composite (.composite (.prime (.exponent 5 (.prime (.palette 3 3 [74, 76, 78, 82, 85] [433482793, 568288379]) .size) .size) .size)))))) .size) .size)) .size) .size)))))))))))) (.exponent 2 (.composite (.prime (.exponent 3 (.composite (.composite (.prime (.exponent 4 (.prime (.exponent 5 (.composite (.composite (.prime .primitive (.composite (.prime .primitive (.prime .primitive (.palette 3 3 [59, 62, 64, 66, 69, 72] [1798038269, 322242807]))))))) .size) (.composite (.composite (.prime (.exponent 5 (.palette 3 3 [57, 61, 67, 75, 90, 140] []) .size) (.composite (.prime (.exponent 5 (.palette 3 3 [56, 59, 63, 67, 72, 85] []) .size) .size)))))) .size) (.prime (.exponent 4 (.composite (.composite (.prime (.exponent 5 (.palette 3 3 [56, 60, 66, 74, 88, 131] []) .size) (.composite (.prime (.exponent 5 (.palette 3 3 [55, 58, 62, 65, 69, 79] []) .size) .size))))) .size) .size)))) .size) (.composite (.composite (.prime (.exponent 3 (.prime (.exponent 4 (.composite (.composite (.prime (.exponent 5 (.palette 3 3 [54, 58, 62, 68, 78, 104] []) .size) .size))) .size) .size) .size) .size))))) .size)) (.cut 2)) _ (by decide) (by decide) (by decide)

theorem node4184 : (⟨[⟨3,2,true⟩,⟨7,3,true⟩,⟨11,1,false⟩],13,9⟩ : Box).ClosedBelow (10^21) :=
  sound (cuts := []) (by simp) (.exponent 2 (.prime (.palette 3 3 [83, 104, 138, 198, 320, 697, 3027, 223589] []) (.composite (.prime (.exponent 3 (.palette 3 3 [80, 98, 125, 168, 257, 492, 1704, 67596] []) (.exponent 3 (.prime .primitive (.composite (.prime .primitive (.composite (.composite (.prime .primitive (.prime .primitive (.composite (.composite (.prime .primitive (.composite (.prime (.exponent 4 (.palette 3 3 [58, 62, 65, 69, 73, 80, 96] []) .size) .size)))))))))))) (.exponent 3 (.palette 3 3 [39, 43, 48, 54, 62, 74, 100, 233] []) .size))) (.prime (.exponent 3 (.composite (.prime .primitive (.composite (.composite (.prime .primitive (.prime (.exponent 4 (.composite (.composite (.prime .primitive (.composite (.prime .primitive (.prime .primitive (.composite (.prime .primitive (.composite (.composite (.prime .primitive (.composite (.composite (.prime .primitive (.prime .primitive (.composite (.composite (.prime .primitive (.composite (.prime .primitive (.prime .primitive .size))))))))))))))))))))) (.exponent 4 (.palette 3 3 [55, 59, 63, 70, 80, 99, 168] []) .size)) (.composite (.composite (.prime (.exponent 4 (.palette 3 3 [88, 100, 118, 149, 212, 402, 2650] []) (.exponent 4 (.palette 3 3 [52, 54, 57, 60, 63, 66, 71] []) .size)) (.composite (.prime (.exponent 4 (.palette 3 3 [87, 97, 113, 137, 181, 313, 1463] []) .size) (.prime (.exponent 4 (.palette 3 3 [86, 95, 107, 125, 159, 244, 845] []) .size) (.composite (.prime (.exponent 4 (.palette 3 3 [85, 92, 101, 114, 137, 190, 497] []) .size) (.composite (.composite (.prime (.exponent 4 (.palette 3 3 [83, 88, 95, 104, 119, 152, 296] []) .size) (.composite (.composite (.prime (.exponent 4 (.palette 3 3 [82, 86, 91, 97, 107, 125, 189] []) .size) (.prime (.exponent 4 (.composite (.composite (.prime (.exponent 5 (.composite (.prime .primitive .size)) .size) .size))) .size) .size))))))))))))))))))))) (.exponent 3 (.palette 3 3 [54, 62, 70, 83, 101, 137, 245, 1286] []) (.exponent 3 (.composite (.prime .primitive .size)) .size))) (.composite (.prime (.exponent 3 (.palette 3 3 [77, 88, 106, 130, 175, 279, 681, 8765] []) (.exponent 3 (.palette 3 3 [52, 56, 62, 69, 79, 98, 142, 381] []) .size)) (.composite (.composite (.prime (.exponent 3 (.palette 3 3 [75, 85, 97, 116, 149, 220, 448, 3416] []) (.exponent 3 (.prime (.exponent 4 (.composite (.composite (.prime .primitive (.composite (.prime .primitive .size))))) .size) .size) .size)) (.prime (.exponent 3 (.composite (.composite (.prime (.exponent 4 (.composite (.prime (.exponent 5 (.palette 3 3 [92, 107, 132, 180, 314, 1624] []) .size) (.prime (.exponent 5 (.palette 3 3 [91, 104, 124, 159, 258, 994] []) .size) (.composite (.prime (.exponent 5 (.palette 3 3 [90, 100, 114, 142, 206, 602] []) .size) (.composite (.composite (.prime (.exponent 5 (.palette 3 3 [88, 96, 107, 126, 168, 387] []) .size) (.composite (.composite (.prime (.exponent 5 (.palette 3 3 [87, 93, 101, 114, 143, 260] []) .size) (.prime (.exponent 5 (.palette 3 3 [86, 91, 96, 106, 123, 184] []) .size) (.composite (.composite (.prime (.exponent 5 (.composite (.prime .primitive .size)) .size) .size))))))))))))))) .size) (.composite (.prime (.exponent 4 (.palette 3 3 [81, 90, 102, 121, 154, 245, 897] []) .size) (.prime (.exponent 4 (.palette 3 3 [80, 88, 97, 110, 135, 191, 518] []) .size) (.composite (.prime (.exponent 4 (.palette 3 3 [79, 85, 91, 101, 116, 149, 305] []) .size) (.composite (.composite (.prime (.exponent 4 (.palette 3 3 [78, 81, 86, 92, 101, 119, 181] []) .size) (.composite (.composite (.prime (.exponent 4 (.palette 3 3 [77, 80, 83, 86, 91, 98, 115] []) .size) .size)))))))))))))) .size) (.composite (.composite (.prime (.exponent 3 (.composite (.prime (.exponent 4 (.palette 3 3 [79, 87, 99, 116, 145, 224, 751] []) .size) (.prime (.exponent 4 (.palette 3 3 [78, 85, 94, 105, 127, 175, 434] []) .size) (.composite (.prime (.exponent 4 (.palette 3 3 [77, 82, 88, 97, 109, 136, 255] []) .size) (.composite (.composite (.prime (.exponent 4 (.palette 3 3 [76, 79, 83, 88, 95, 109, 152] []) .size) (.composite (.composite (.prime (.exponent 4 (.palette 3 3 [75, 77, 80, 82, 86, 89, 97] []) .size) .size))))))))))) .size) (.composite (.prime (.exponent 3 (.palette 3 3 [71, 77, 84, 92, 103, 123, 166, 391] []) .size) (.prime (.exponent 3 (.palette 3 3 [71, 75, 80, 85, 93, 104, 126, 219] []) .size) (.composite (.prime (.exponent 3 (.palette 3 3 [70, 73, 76, 80, 83, 88, 97, 119] []) .size) .size)))))))))))))))))) (.exponent 2 (.palette 3 3 [51, 61, 73, 92, 122, 175, 313, 912, 20326] []) (.exponent 2 (.prime (.palette 3 3 [45, 52, 62, 75, 96, 140, 275, 1847] []) (.composite (.prime (.exponent 3 (.palette 3 3 [44, 49, 56, 64, 77, 99, 154, 558] []) .size) (.prime (.exponent 3 (.composite (.prime .primitive (.composite (.composite (.prime .primitive .size))))) .size) (.composite (.prime (.exponent 3 (.palette 3 3 [42, 44, 47, 50, 52, 56, 61, 72] []) .size) .size)))))) (.exponent 2 (.prime (.palette 4 3 [33, 37, 41, 46, 53, 63, 82, 167] []) (.composite (.prime (.exponent 3 (.palette 3 3 [32, 35, 37, 40, 42, 44, 46, 50] []) .size) .size))) .size)))) _ (by decide) (by decide) (by decide)

theorem node4185 : (⟨[⟨3,2,true⟩,⟨7,4,true⟩],13,10⟩ : Box).ClosedBelow (10^21) :=
  sound (cuts := []) (by simp) (.prime (.palette 3 3 [53, 61, 72, 88, 110, 151, 243, 592, 8171] []) (.composite (.prime (.exponent 2 (.palette 3 3 [51, 58, 67, 77, 92, 116, 165, 325, 2260] []) (.exponent 2 (.prime (.exponent 3 (.composite (.prime (.exponent 4 (.composite (.composite (.prime .primitive (.prime .primitive .size)))) .size) .size)) .size) .size) .size)) (.prime (.exponent 2 (.composite (.prime (.exponent 3 (.composite (.composite (.prime (.exponent 4 (.prime (.exponent 5 (.composite (.composite (.prime .primitive (.composite (.prime .primitive (.prime .primitive (.composite (.prime .primitive (.composite (.composite (.prime .primitive (.composite (.composite (.prime .primitive .size)))))))))))))) .size) (.composite (.composite (.prime (.exponent 5 (.palette 3 3 [67, 75, 86, 106, 149, 380] []) .size) (.composite (.prime (.exponent 5 (.palette 3 3 [66, 72, 81, 94, 118, 231] []) .size) (.prime (.exponent 5 (.composite (.prime .primitive (.composite (.composite (.prime (.palette 3 3 [69, 72, 76, 81, 93] [344465097, 1033395291]) .size))))) .size) (.composite (.prime (.exponent 5 (.composite (.composite (.prime (.palette 3 3 [68, 70, 74, 77, 85] [1076258093, 432255879]) .size))) .size) .size))))))))) .size) (.prime (.exponent 4 (.composite (.composite (.prime (.exponent 5 (.palette 3 3 [67, 74, 85, 103, 144, 356] []) .size) (.composite (.prime (.exponent 5 (.palette 3 3 [66, 72, 80, 91, 114, 216] []) .size) (.prime (.exponent 5 (.composite (.prime (.exponent 6 (.palette 3 3 [70, 75, 81, 94, 132] [37420110617, 46635366731]) .size) (.composite (.composite (.prime (.palette 3 3 [68, 70, 74, 78, 87] [1207227401, 3621682203, 247471167, 2661925969]) .size))))) .size) (.composite (.prime (.exponent 5 (.composite (.composite (.prime (.palette 3 3 [67, 69, 72, 75, 80] [727170247, 690034261]) .size))) .size) .size)))))))) .size) (.composite (.composite (.prime (.exponent 4 (.palette 3 3 [60, 64, 69, 76, 86, 105, 181] []) .size) (.composite (.prime (.exponent 4 (.palette 3 3 [59, 62, 66, 70, 74, 81, 100] []) .size) .size))))))))) .size) (.composite (.composite (.prime (.exponent 3 (.prime (.exponent 4 (.composite (.composite (.prime (.exponent 5 (.palette 3 3 [64, 70, 80, 95, 129, 282] []) .size) (.composite (.prime (.exponent 5 (.palette 3 3 [63, 68, 75, 85, 102, 171] []) .size) (.prime (.exponent 5 (.composite (.prime (.palette 3 3 [66, 70, 75, 83, 104] [2597081433, 2664293899, 2798718831, 2865931297]) .size)) .size) .size)))))) .size) (.composite (.composite (.prime (.exponent 4 (.palette 3 3 [58, 61, 66, 72, 80, 93, 143] []) .size) (.composite (.prime (.exponent 4 (.palette 3 3 [57, 60, 63, 66, 68, 72, 79] []) .size) .size)))))) .size) (.prime (.exponent 3 (.composite (.composite (.prime (.exponent 4 (.palette 3 3 [57, 61, 65, 71, 78, 90, 134] []) .size) (.composite (.prime (.exponent 4 (.palette 4 3 [56, 59, 62, 65, 67, 70, 74] []) .size) .size))))) .size) .size)))))) .size) (.composite (.prime (.exponent 2 (.composite (.composite (.prime (.exponent 3 (.prime (.exponent 4 (.composite (.composite (.prime (.exponent 5 (.composite (.prime (.palette 3 3 [68, 76, 90, 117, 233] [131026111]) (.prime (.palette 3 3 [67, 73, 82, 97, 156] [1525358917]) (.composite (.prime (.exponent 6 (.palette 3 3 [66, 70, 74, 82, 100] [13680388633]) .size) .size))))) .size) (.composite (.prime (.exponent 5 (.palette 3 3 [61, 66, 72, 79, 92, 141] []) .size) (.prime (.exponent 5 (.composite (.prime (.palette 3 3 [64, 67, 70, 76, 86] [685144407]) .size)) .size) .size)))))) .size) (.composite (.composite (.prime (.exponent 4 (.composite (.prime (.exponent 5 (.palette 3 3 [59, 63, 68, 75, 85, 118] []) .size) (.prime (.exponent 5 (.palette 3 3 [59, 62, 64, 66, 69, 72] [572616987]) .size) .size))) .size) .size)))) .size) (.prime (.exponent 3 (.composite (.composite (.prime (.exponent 4 (.composite (.prime (.exponent 5 (.palette 3 3 [59, 63, 67, 73, 82, 110] []) .size) .size)) .size) .size))) .size) .size)))) .size) (.composite (.composite (.prime (.exponent 2 (.prime (.exponent 3 (.composite (.composite (.prime (.exponent 4 (.composite (.prime (.exponent 5 (.palette 3 3 [56, 60, 64, 68, 73, 88] []) .size) .size)) .size) .size))) .size) .size) .size) .size))))))))) _ (by decide) (by decide) (by decide)

theorem node4187 (cut4186 : (⟨[⟨3,2,true⟩,⟨7,2,true⟩],9,10⟩ : Box).ClosedBelow (10^21)) : (⟨[⟨3,2,true⟩,⟨7,2,false⟩],9,10⟩ : Box).ClosedBelow (10^21) :=
  sound (cuts := [(⟨[⟨3,2,true⟩,⟨7,2,true⟩],9,10⟩ : Box),(⟨[⟨3,2,true⟩,⟨7,3,true⟩,⟨11,1,false⟩],13,9⟩ : Box),(⟨[⟨3,2,true⟩,⟨7,3,true⟩],19,10⟩ : Box),(⟨[⟨3,2,true⟩,⟨7,4,true⟩],13,10⟩ : Box)]) (List.forall_mem_cons.mpr ⟨cut4186,(List.forall_mem_cons.mpr ⟨node4184,(List.forall_mem_cons.mpr ⟨node4183,(List.forall_mem_cons.mpr ⟨node4185,(by simp)⟩)⟩)⟩)⟩) (.exponent 1 (.cut 0) (.exponent 1 (.composite (.prime (.cut 1) (.prime (.palette 3 3 [66, 78, 96, 122, 163, 247, 465, 1568, 57197] []) (.composite (.prime (.exponent 2 (.palette 3 3 [64, 75, 88, 107, 137, 190, 317, 862, 15820] []) (.exponent 2 (.prime (.exponent 3 (.composite (.prime (.exponent 4 (.composite (.composite (.prime .primitive (.prime .primitive (.composite (.composite (.prime .primitive (.composite (.prime .primitive (.prime .primitive .size)))))))))) .size) (.composite (.composite (.prime (.exponent 4 (.prime .primitive (.composite (.composite (.prime .primitive (.composite (.prime (.exponent 5 (.palette 3 3 [60, 64, 70, 77, 88, 128] []) .size) (.prime (.exponent 5 (.composite (.prime .primitive .size)) .size) .size))))))) .size) (.prime (.exponent 4 (.composite (.composite (.prime (.exponent 5 (.palette 3 3 [60, 66, 73, 85, 108, 198] []) .size) (.composite (.prime (.exponent 5 (.palette 3 3 [59, 64, 69, 75, 85, 120] []) .size) (.prime (.exponent 5 (.palette 3 3 [59, 62, 64, 67, 70, 73] [1512144159, 4536432477, 10585009113]) .size) .size)))))) .size) (.composite (.composite (.prime (.exponent 4 (.palette 3 3 [55, 58, 61, 66, 71, 78, 100] []) .size) .size))))))))) .size) (.composite (.prime (.exponent 3 (.composite (.composite (.prime (.exponent 4 (.palette 3 3 [55, 61, 68, 77, 94, 132, 333] []) .size) (.prime (.exponent 4 (.composite (.composite (.prime (.exponent 5 (.composite (.prime .primitive (.prime .primitive .size))) .size) (.composite (.prime (.exponent 5 (.palette 3 3 [58, 61, 65, 71, 77, 99] []) .size) .size))))) .size) (.composite (.composite (.prime (.exponent 4 (.composite (.prime (.exponent 5 (.palette 3 3 [56, 59, 63, 66, 71, 83] []) .size) .size)) .size) .size))))))) .size) (.composite (.composite (.prime (.exponent 3 (.prime (.exponent 4 (.composite (.composite (.prime (.exponent 5 (.composite (.prime .primitive (.prime .primitive .size))) .size) (.composite (.prime (.exponent 5 (.palette 3 3 [55, 58, 62, 65, 69, 78] []) .size) .size))))) .size) .size) .size) .size)))))) (.exponent 2 (.palette 3 3 [34, 36, 39, 41, 44, 46, 48, 50, 54] []) .size))) (.cut 2)))))) (.exponent 1 (.composite (.prime (.exponent 2 (.prime (.palette 3 3 [65, 78, 100, 134, 196, 364, 1144, 31941] []) (.composite (.prime (.exponent 3 (.palette 3 3 [62, 74, 90, 114, 158, 257, 644, 9656] []) (.exponent 3 (.prime .primitive (.composite (.prime .primitive (.composite (.composite (.prime .primitive .size)))))) .size)) (.prime (.exponent 3 (.composite (.prime .primitive (.composite (.composite (.prime .primitive (.prime (.exponent 4 (.composite (.composite (.prime .primitive (.composite (.prime .primitive (.prime .primitive (.composite (.prime .primitive (.composite (.composite (.prime .primitive .size))))))))))) .size) (.composite (.composite (.prime (.exponent 4 (.palette 3 3 [66, 72, 80, 92, 110, 151, 378] []) .size) (.composite (.prime (.exponent 4 (.palette 3 3 [65, 70, 76, 84, 94, 118, 209] []) .size) (.prime (.exponent 4 (.palette 3 3 [65, 69, 72, 76, 83, 92, 120] []) .size) .size)))))))))))) (.exponent 3 (.palette 3 3 [42, 47, 50, 56, 62, 71, 92, 183] []) .size)) (.composite (.prime (.exponent 3 (.palette 3 3 [60, 67, 76, 88, 107, 146, 257, 1252] []) .size) (.composite (.composite (.prime (.exponent 3 (.palette 3 3 [58, 64, 70, 79, 92, 115, 169, 488] []) .size) (.prime (.exponent 3 (.composite (.composite (.prime (.exponent 4 (.composite (.prime (.exponent 5 (.palette 3 3 [66, 73, 81, 94, 118, 232] []) .size) (.prime (.exponent 5 (.palette 3 3 [66, 71, 76, 83, 97, 142] []) .size) (.composite (.prime (.exponent 5 (.palette 3 3 [65, 68, 70, 74, 78, 86] []) .size) .size))))) .size) (.composite (.prime (.exponent 4 (.palette 3 3 [61, 65, 69, 74, 80, 92, 128] []) .size) (.prime (.exponent 4 (.palette 3 3 [61, 63, 66, 68, 70, 72, 74] []) .size) .size)))))) .size) (.composite (.composite (.prime (.exponent 3 (.composite (.prime (.exponent 4 (.palette 3 3 [59, 63, 67, 71, 75, 84, 107] []) .size) .size)) .size) .size))))))))))))) (.exponent 2 (.palette 3 3 [41, 48, 56, 67, 83, 108, 163, 345, 2903] []) (.exponent 2 (.prime (.palette 3 3 [35, 39, 44, 51, 59, 73, 104, 263] []) (.composite (.prime (.exponent 3 (.palette 3 3 [34, 37, 40, 43, 47, 52, 58, 79] []) .size) .size))) .size))) (.cut 3))) (.exponent 1 (.composite (.prime (.exponent 2 (.palette 3 3 [43, 51, 59, 72, 90, 121, 190, 432, 4563] []) (.exponent 2 (.palette 3 3 [33, 37, 42, 48, 56, 66, 85, 130, 414] []) .size)) (.prime (.palette 3 3 [43, 48, 55, 63, 74, 93, 127, 224, 1167] []) (.composite (.prime (.exponent 2 (.palette 3 3 [41, 46, 50, 55, 62, 71, 86, 123, 322] []) .size) (.prime (.palette 3 3 [41, 44, 47, 50, 53, 57, 63, 74, 103] []) .size)))))) (.exponent 1 (.composite (.prime (.exponent 2 (.prime (.palette 3 3 [40, 45, 52, 61, 74, 99, 163, 651] []) (.composite (.prime (.exponent 3 (.palette 3 3 [38, 42, 47, 52, 59, 70, 92, 197] []) .size) (.prime (.exponent 3 (.composite (.prime .primitive .size)) .size) .size)))) (.exponent 2 (.palette 3 3 [27, 29, 32, 35, 38, 40, 44, 49, 59] []) .size)) (.prime (.palette 3 3 [34, 37, 41, 46, 50, 57, 66, 84, 166] []) .size))) (.exponent 1 (.composite (.prime (.exponent 2 (.prime (.palette 3 3 [31, 34, 37, 41, 45, 52, 61, 93] []) .size) .size) .size)) .size)))))) _ (by decide) (by decide) (by decide)
end RankTwelveCertificate

theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1.H1 := by
  intro cut4186
  apply (RankTwelveExport.closed_iff ([(3,2,true),(7,2,false)],9,10)).mpr
  exact RankTwelveCertificate.node4187 ((RankTwelveExport.closed_iff ([(3,2,true),(7,2,true)],9,10)).mp cut4186)
