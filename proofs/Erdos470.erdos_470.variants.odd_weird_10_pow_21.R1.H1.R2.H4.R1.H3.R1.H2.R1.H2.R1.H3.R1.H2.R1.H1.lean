import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H4_R1_H3_R1_H2_R1_H2_R1_H3_R1_H2_R1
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

theorem node4209 : (⟨[⟨3,3,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨31,1,true⟩],39,8⟩ : Box).ClosedBelow (10^21) :=
  sound (cuts := []) (by simp) (.composite (.prime (.exponent 4 (.palette 3 3 [120, 143, 179, 243, 391, 990, 14652] []) (.exponent 4 (.prime (.exponent 5 (.palette 3 3 [77, 85, 96, 113, 154, 357] []) .size) (.composite (.prime (.exponent 5 (.palette 3 3 [76, 81, 89, 100, 123, 216] []) .size) (.composite (.composite (.prime (.exponent 5 (.palette 3 3 [74, 78, 83, 89, 100, 139] []) .size) (.composite (.composite (.prime (.exponent 5 (.palette 3 3 [73, 76, 78, 81, 85, 93] []) .size) .size))))))))) .size)) (.prime (.exponent 4 (.palette 3 3 [120, 140, 170, 222, 342, 775, 8461] []) (.exponent 4 (.palette 3 3 [70, 75, 80, 86, 97, 118, 196] []) .size)) (.composite (.prime (.exponent 4 (.palette 3 3 [118, 135, 160, 203, 295, 603, 4983] []) (.exponent 4 (.composite (.composite (.prime (.exponent 5 (.palette 3 3 [71, 74, 77, 81, 87, 106] []) .size) .size))) .size)) (.composite (.composite (.prime (.exponent 4 (.palette 3 3 [116, 130, 152, 186, 257, 483, 2965] []) .size) (.composite (.composite (.prime (.exponent 4 (.palette 3 3 [114, 127, 145, 173, 231, 396, 1893] []) .size) (.prime (.exponent 4 (.palette 3 3 [114, 124, 139, 164, 210, 334, 1255] []) .size) (.composite (.composite (.prime (.exponent 4 (.composite (.prime (.exponent 5 (.palette 3 3 [121, 134, 154, 189, 276, 789] []) .size) (.prime (.exponent 5 (.composite (.composite (.prime (.exponent 6 (.composite (.prime .primitive (.composite (.composite (.prime .primitive (.composite (.composite (.composite (.prime .primitive (.composite (.prime .primitive (.prime .primitive (.composite (.prime .primitive (.prime .primitive (.composite (.prime .primitive .size))))))))))))))))) .size) (.composite (.prime (.exponent 6 (.palette 3 3 [130, 143, 164, 209, 425] []) .size) (.composite (.composite (.prime (.exponent 6 (.palette 3 3 [128, 138, 153, 187, 330] []) .size) (.composite (.composite (.composite (.prime (.exponent 6 (.palette 3 3 [126, 134, 146, 171, 269] []) .size) (.composite (.prime (.exponent 6 (.palette 3 3 [125, 132, 141, 161, 231] []) .size) (.prime (.exponent 6 (.composite (.prime (.palette 3 3 [130, 138, 152, 184] [3155916003]) (.palette 3 3 [125, 129, 135, 140, 150] [5432531681]))) .size) (.composite (.prime (.exponent 6 (.palette 3 3 [124, 128, 134, 137, 144] []) .size) .size))))))))))))))))) .size) (.composite (.composite (.prime (.exponent 5 (.composite (.prime (.exponent 6 (.palette 3 3 [128, 141, 159, 201, 393] []) .size) (.composite (.composite (.prime (.exponent 6 (.palette 3 3 [126, 135, 149, 180, 305] []) .size) (.composite (.composite (.composite (.prime (.exponent 6 (.palette 3 3 [124, 131, 142, 164, 249] []) .size) (.composite (.prime (.exponent 6 (.palette 3 3 [123, 129, 138, 155, 213] []) .size) (.prime (.exponent 6 (.palette 3 3 [123, 127, 134, 146, 170] [6035609607]) .size) .size)))))))))))) .size) (.composite (.prime (.exponent 5 (.palette 3 3 [118, 125, 134, 147, 176, 290] []) .size) (.composite (.composite (.prime (.exponent 5 (.palette 3 3 [117, 121, 127, 137, 155, 221] []) .size) (.composite (.composite (.composite (.prime (.exponent 5 (.palette 3 3 [115, 118, 123, 128, 140, 174] []) .size) (.composite (.prime (.exponent 5 (.palette 3 3 [114, 117, 120, 124, 129, 133] []) .size) .size))))))))))))))))) .size) (.composite (.prime (.exponent 4 (.palette 3 3 [111, 120, 130, 146, 172, 229, 523] []) .size) (.prime (.exponent 4 (.composite (.composite (.prime (.exponent 5 (.composite (.prime (.exponent 6 (.palette 3 3 [126, 138, 155, 192, 360] []) .size) (.composite (.composite (.prime (.exponent 6 (.palette 3 3 [124, 132, 145, 173, 279] []) .size) (.composite (.composite (.composite (.prime (.exponent 6 (.palette 3 3 [122, 128, 138, 157, 228] []) .size) (.composite (.prime (.exponent 6 (.palette 3 3 [121, 126, 134, 148, 196] []) .size) (.prime (.exponent 6 (.palette 3 3 [121, 124, 130, 140, 156] [8461899053]) .size) .size)))))))))))) .size) (.composite (.prime (.exponent 5 (.palette 3 3 [116, 123, 131, 143, 168, 266] []) .size) (.composite (.composite (.prime (.exponent 5 (.palette 3 3 [115, 119, 124, 133, 148, 202] []) .size) (.composite (.composite (.composite (.prime (.exponent 5 (.palette 3 3 [113, 116, 120, 125, 134, 159] []) .size) .size)))))))))))) .size) (.composite (.composite (.prime (.exponent 4 (.composite (.prime (.exponent 5 (.palette 3 3 [115, 121, 128, 139, 162, 246] []) .size) (.composite (.composite (.prime (.exponent 5 (.palette 3 3 [114, 117, 122, 129, 142, 187] []) .size) (.composite (.composite (.composite (.prime (.exponent 5 (.palette 3 3 [112, 114, 118, 122, 129, 147] []) .size) .size))))))))) .size) (.composite (.prime (.exponent 4 (.palette 3 3 [109, 113, 116, 121, 127, 139, 178] []) .size) (.composite (.composite (.prime (.exponent 4 (.palette 3 3 [108, 110, 112, 114, 117, 121, 131] []) .size) .size)))))))))))))))))))))))))) _ (by decide) (by decide) (by decide)

theorem node4210 : (⟨[⟨3,3,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨37,1,false⟩],39,8⟩ : Box).ClosedBelow (10^21) :=
  sound (cuts := []) (by simp) (.exponent 3 (.composite (.prime (.exponent 4 (.palette 3 3 [117, 139, 173, 233, 368, 906, 12276] []) (.exponent 4 (.prime (.exponent 5 (.palette 3 3 [75, 82, 92, 106, 141, 299] []) .size) (.composite (.prime (.exponent 5 (.palette 3 3 [74, 79, 85, 95, 113, 181] []) .size) (.composite (.composite (.prime (.exponent 5 (.palette 3 3 [72, 75, 79, 84, 92, 116] []) .size) .size)))))) .size)) (.prime (.exponent 4 (.palette 3 3 [117, 136, 164, 212, 323, 709, 7089] []) (.exponent 4 (.palette 3 3 [68, 72, 77, 83, 92, 108, 164] []) .size)) (.composite (.prime (.exponent 4 (.palette 3 3 [115, 131, 154, 195, 278, 552, 4175] []) (.exponent 4 (.palette 3 3 [66, 69, 71, 74, 77, 80, 88] []) .size)) (.composite (.composite (.prime (.exponent 4 (.palette 3 3 [113, 126, 146, 178, 242, 443, 2484] []) .size) (.composite (.composite (.prime (.exponent 4 (.palette 3 3 [111, 123, 140, 165, 218, 362, 1586] []) .size) (.prime (.exponent 4 (.composite (.composite (.prime (.exponent 5 (.composite (.prime (.exponent 6 (.palette 3 3 [134, 157, 198, 305, 1051] []) .size) (.prime (.exponent 6 (.palette 3 3 [134, 153, 188, 273, 769] []) .size) (.composite (.composite (.prime (.exponent 6 (.composite (.prime .primitive (.composite (.composite (.prime .primitive (.composite (.composite (.composite (.prime .primitive (.composite (.prime .primitive (.prime .primitive (.composite (.prime .primitive (.prime (.palette 3 3 [138, 148, 160, 196] [18880827]) (.palette 3 3 [132, 137, 141, 146, 156] [2058010143])))))))))))))))) .size) (.composite (.prime (.exponent 6 (.palette 3 3 [130, 144, 164, 209, 426] []) .size) (.composite (.composite (.prime (.exponent 6 (.palette 3 3 [129, 138, 153, 188, 331] []) .size) (.composite (.composite (.composite (.prime (.exponent 6 (.palette 3 3 [126, 134, 146, 171, 270] []) .size) (.composite (.prime (.exponent 6 (.palette 3 3 [125, 132, 141, 161, 232] []) .size) (.prime (.exponent 6 (.composite (.prime (.palette 3 3 [130, 138, 153, 184] [1440633237]) (.palette 3 3 [125, 129, 135, 140, 150] [4859533639]))) .size) (.composite (.prime (.exponent 6 (.palette 3 3 [124, 128, 134, 137, 145] []) .size) .size)))))))))))))))))))) .size) (.composite (.prime (.exponent 5 (.palette 3 3 [120, 132, 151, 184, 265, 726] []) .size) (.prime (.exponent 5 (.palette 3 3 [119, 129, 145, 171, 227, 510] []) .size) (.composite (.composite (.prime (.exponent 5 (.composite (.prime (.exponent 6 (.palette 3 3 [126, 138, 155, 193, 361] []) .size) (.composite (.composite (.prime (.exponent 6 (.palette 3 3 [124, 132, 145, 173, 280] []) .size) (.composite (.composite (.composite (.prime (.exponent 6 (.palette 3 3 [122, 128, 138, 158, 229] []) .size) (.composite (.prime (.exponent 6 (.palette 3 3 [121, 126, 134, 149, 196] []) .size) (.prime (.exponent 6 (.palette 3 3 [121, 125, 130, 140, 156] [6646302427]) .size) .size)))))))))))) .size) (.composite (.prime (.exponent 5 (.palette 3 3 [117, 123, 131, 143, 169, 267] []) .size) (.composite (.composite (.prime (.exponent 5 (.palette 3 3 [115, 119, 125, 133, 148, 203] []) .size) (.composite (.composite (.composite (.prime (.exponent 5 (.palette 3 3 [114, 116, 120, 125, 134, 160] []) .size) .size)))))))))))))))))) .size) (.composite (.composite (.prime (.exponent 4 (.composite (.prime (.exponent 5 (.palette 3 3 [118, 130, 147, 178, 253, 661] []) .size) (.prime (.exponent 5 (.palette 3 3 [117, 127, 141, 165, 216, 464] []) .size) (.composite (.composite (.prime (.exponent 5 (.composite (.prime (.exponent 6 (.palette 3 3 [124, 135, 150, 184, 329] []) .size) (.composite (.composite (.prime (.exponent 6 (.palette 3 3 [122, 129, 141, 165, 255] []) .size) (.composite (.composite (.composite (.prime (.exponent 6 (.palette 3 3 [120, 125, 134, 150, 208] []) .size) (.composite (.prime (.exponent 6 (.palette 3 3 [119, 123, 130, 142, 179] []) .size) (.prime (.exponent 6 (.composite (.prime (.palette 3 3 [122, 126, 134, 142] [3045654063]) .size)) .size) .size)))))))))))) .size) (.composite (.prime (.exponent 5 (.palette 3 3 [115, 121, 128, 138, 161, 243] []) .size) (.composite (.composite (.prime (.exponent 5 (.palette 3 3 [113, 117, 122, 129, 142, 185] []) .size) (.composite (.composite (.composite (.prime (.exponent 5 (.palette 3 3 [112, 114, 117, 121, 128, 145] []) .size) .size))))))))))))))) .size) (.composite (.prime (.exponent 4 (.palette 3 3 [109, 116, 125, 139, 162, 210, 438] []) .size) (.prime (.exponent 4 (.palette 3 3 [108, 114, 122, 132, 146, 176, 302] []) .size) (.composite (.composite (.prime (.exponent 4 (.composite (.prime (.exponent 5 (.palette 3 3 [112, 117, 123, 131, 148, 206] []) .size) (.composite (.composite (.prime (.exponent 5 (.palette 3 3 [110, 113, 117, 122, 130, 157] []) .size) .size))))) .size) (.composite (.prime (.exponent 4 (.palette 3 3 [106, 109, 112, 115, 120, 127, 149] []) .size) .size))))))))))))))))))))))) (.exponent 3 (.palette 3 3 [65, 70, 76, 84, 94, 110, 149, 331] []) .size)) _ (by decide) (by decide) (by decide)

theorem node4211 : (⟨[⟨3,3,true⟩,⟨7,1,true⟩,⟨11,1,true⟩],33,9⟩ : Box).ClosedBelow (10^21) :=
  sound (cuts := [(⟨[⟨3,3,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨37,1,false⟩],39,8⟩ : Box)]) (List.forall_mem_cons.mpr ⟨node4210,(by simp)⟩) (.composite (.composite (.prime (.cut 0) (.composite (.prime (.exponent 3 (.palette 3 3 [102, 115, 134, 161, 207, 312, 673, 6397] []) (.exponent 3 (.prime (.exponent 4 (.palette 3 3 [67, 72, 76, 82, 90, 105, 156] []) .size) (.composite (.prime (.exponent 4 (.palette 3 3 [67, 69, 72, 75, 78, 81, 91] []) .size) .size))) .size)) (.prime (.exponent 3 (.palette 3 3 [101, 113, 128, 150, 187, 265, 512, 3593] []) (.exponent 3 (.palette 3 3 [63, 66, 68, 70, 73, 75, 78, 83] []) .size)) (.composite (.prime (.exponent 3 (.palette 3 3 [100, 109, 121, 139, 168, 224, 393, 1955] []) .size) (.composite (.composite (.prime (.exponent 3 (.palette 3 3 [98, 106, 116, 130, 151, 193, 303, 1107] []) .size) (.composite (.composite (.prime (.exponent 3 (.palette 3 3 [97, 104, 112, 122, 140, 169, 242, 659] []) .size) (.prime (.exponent 3 (.composite (.composite (.prime (.exponent 4 (.composite (.prime (.exponent 5 (.palette 3 3 [108, 117, 130, 151, 197, 401] []) .size) (.prime (.exponent 5 (.composite (.composite (.prime (.exponent 6 (.composite (.prime (.palette 3 3 [125, 140, 168, 281] [5597403249]) (.composite (.composite (.prime (.palette 3 3 [123, 133, 152, 227] [13117101403]) (.composite (.composite (.composite (.prime (.palette 3 3 [120, 127, 142, 189] [8412404611]) (.composite (.prime (.palette 3 3 [119, 125, 135, 168] [12665713767]) (.prime (.palette 3 3 [118, 122, 130, 150] [7302028389]) .size)))))))))))) .size) (.composite (.prime (.exponent 6 (.palette 3 3 [114, 121, 131, 149, 216] []) .size) (.composite (.composite (.prime (.exponent 6 (.palette 3 3 [112, 116, 122, 133, 167] []) .size) (.composite (.composite (.composite (.prime (.exponent 6 (.palette 3 3 [110, 113, 116, 122, 136] []) .size) .size)))))))))))) .size) (.composite (.composite (.prime (.exponent 5 (.composite (.prime (.exponent 6 (.palette 3 3 [112, 119, 127, 143, 199] []) .size) (.composite (.composite (.prime (.exponent 6 (.palette 3 3 [110, 114, 119, 128, 155] []) .size) (.composite (.composite (.composite (.prime (.exponent 6 (.palette 3 3 [108, 111, 113, 117, 126] []) .size) .size))))))))) .size) (.composite (.prime (.exponent 5 (.palette 3 3 [105, 109, 113, 117, 125, 147] []) .size) .size)))))))) .size) (.composite (.prime (.exponent 4 (.palette 3 3 [101, 107, 114, 123, 137, 163, 266] []) .size) (.prime (.exponent 4 (.composite (.composite (.prime (.exponent 5 (.composite (.prime (.exponent 6 (.palette 3 3 [110, 116, 124, 137, 183] []) .size) (.composite (.composite (.prime (.exponent 6 (.palette 3 3 [108, 112, 116, 123, 142] []) .size) (.composite (.composite (.composite (.prime (.exponent 6 (.palette 3 3 [107, 108, 110, 112, 116] []) .size) .size))))))))) .size) (.composite (.prime (.exponent 5 (.palette 3 3 [104, 107, 110, 114, 120, 135] []) .size) .size))))) .size) (.composite (.composite (.prime (.exponent 4 (.composite (.prime (.exponent 5 (.palette 3 3 [103, 106, 108, 111, 115, 125] []) .size) .size)) .size) .size))))))))) .size) (.composite (.composite (.prime (.exponent 3 (.composite (.prime (.exponent 4 (.palette 3 3 [100, 105, 111, 120, 133, 156, 242] []) .size) (.prime (.exponent 4 (.composite (.composite (.prime (.exponent 5 (.composite (.prime (.exponent 6 (.palette 3 3 [108, 113, 120, 131, 167] []) .size) (.composite (.composite (.prime (.exponent 6 (.palette 3 3 [106, 109, 112, 117, 129] []) .size) .size))))) .size) (.composite (.prime (.exponent 5 (.palette 3 3 [102, 105, 108, 110, 114, 123] []) .size) .size))))) .size) (.composite (.composite (.prime (.exponent 4 (.composite (.prime (.exponent 5 (.palette 3 3 [101, 104, 106, 107, 110, 113] []) .size) .size)) .size) .size)))))) .size) (.composite (.prime (.exponent 3 (.palette 3 3 [95, 98, 102, 107, 112, 117, 127, 157] []) .size) .size)))))))))))))))))))) _ (by decide) (by decide) (by decide)

theorem node4212 : (⟨[⟨3,3,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨19,1,false⟩],21,8⟩ : Box).ClosedBelow (10^21) :=
  sound (cuts := []) (by simp) (.exponent 3 (.composite (.prime .primitive (.composite (.composite (.prime .primitive (.prime .primitive (.composite (.composite (.prime (.exponent 4 (.palette 3 3 [131, 159, 207, 301, 538, 1625, 43289] []) (.exponent 4 (.palette 3 3 [78, 87, 100, 122, 161, 267, 1169] []) .size)) (.composite (.prime (.exponent 4 (.palette 3 3 [129, 155, 198, 275, 460, 1265, 23906] []) (.exponent 4 (.prime .primitive (.composite (.prime .primitive (.composite (.composite (.prime .primitive (.composite (.composite (.prime .primitive (.prime .primitive .size)))))))))) .size)) (.prime (.exponent 4 (.palette 3 3 [128, 152, 188, 251, 403, 990, 13804] []) (.exponent 4 (.palette 3 3 [75, 81, 88, 98, 115, 150, 321] []) .size)) (.composite (.prime (.exponent 4 (.palette 3 3 [127, 147, 176, 230, 348, 770, 8131] []) (.exponent 4 (.composite (.composite (.prime .primitive (.composite (.composite (.prime .primitive .size)))))) .size)) (.composite (.composite (.prime (.exponent 4 (.palette 3 3 [125, 141, 167, 210, 303, 618, 4837] []) (.exponent 4 (.palette 3 3 [70, 73, 75, 78, 80, 84, 91] []) .size)) (.composite (.composite (.prime (.exponent 4 (.palette 3 3 [123, 138, 160, 196, 272, 506, 3089] []) .size) (.prime (.exponent 4 (.composite (.composite (.prime .primitive (.composite (.prime .primitive (.prime .primitive (.composite (.composite (.prime .primitive (.composite (.prime (.exponent 5 (.palette 3 3 [130, 141, 155, 178, 235, 520] []) .size) (.composite (.composite (.prime (.exponent 5 (.palette 3 3 [129, 136, 147, 166, 207, 396] []) .size) (.composite (.composite (.composite (.prime (.exponent 5 (.palette 3 3 [127, 133, 142, 156, 187, 312] []) .size) (.composite (.prime (.exponent 5 (.palette 3 3 [126, 131, 138, 150, 173, 238] []) .size) (.prime (.exponent 5 (.composite (.prime .primitive (.prime .primitive .size))) .size) .size))))))))))))))))))))) .size) (.composite (.composite (.prime (.exponent 4 (.composite (.prime .primitive (.prime .primitive (.composite (.composite (.prime (.exponent 5 (.composite (.prime .primitive (.composite (.composite (.prime .primitive (.composite (.composite (.composite (.prime .primitive (.composite (.prime .primitive (.prime .primitive (.composite (.prime .primitive (.prime .primitive .size))))))))))))))) .size) (.composite (.prime (.exponent 5 (.palette 3 3 [128, 138, 151, 173, 225, 473] []) .size) (.composite (.composite (.prime (.exponent 5 (.palette 3 3 [127, 134, 144, 161, 198, 360] []) .size) (.composite (.composite (.composite (.prime (.exponent 5 (.palette 3 3 [125, 130, 139, 151, 179, 284] []) .size) (.composite (.prime (.exponent 5 (.palette 3 3 [124, 129, 135, 146, 166, 217] []) .size) (.prime (.exponent 5 (.composite (.prime .primitive .size)) .size) .size)))))))))))))))))) .size) (.composite (.prime (.exponent 4 (.palette 3 3 [119, 130, 143, 165, 203, 293, 854] []) .size) (.prime (.exponent 4 (.composite (.composite (.prime (.exponent 5 (.composite (.prime .primitive (.composite (.composite (.prime .primitive (.composite (.composite (.composite (.prime .primitive (.composite (.prime .primitive (.prime .primitive (.composite (.prime .primitive (.prime .primitive .size))))))))))))))) .size) (.composite (.prime (.exponent 5 (.palette 3 3 [126, 136, 148, 168, 215, 434] []) .size) (.composite (.composite (.prime (.exponent 5 (.palette 3 3 [125, 132, 141, 156, 189, 331] []) .size) (.composite (.composite (.composite (.prime (.exponent 5 (.palette 3 3 [123, 128, 136, 147, 171, 260] []) .size) (.composite (.prime (.exponent 5 (.palette 3 3 [122, 127, 132, 141, 159, 199] []) .size) (.prime (.exponent 5 (.composite (.prime .primitive .size)) .size) .size))))))))))))))) .size) (.composite (.composite (.prime (.exponent 4 (.composite (.prime (.exponent 5 (.palette 3 3 [125, 134, 145, 164, 207, 401] []) .size) (.composite (.composite (.prime (.exponent 5 (.palette 3 3 [123, 129, 138, 152, 182, 305] []) .size) (.composite (.composite (.composite (.prime (.exponent 5 (.palette 3 3 [122, 126, 133, 143, 165, 240] []) .size) (.composite (.prime (.exponent 5 (.palette 3 3 [121, 125, 130, 138, 152, 184] []) .size) (.prime (.exponent 5 (.composite (.prime .primitive .size)) .size) .size)))))))))))) .size) (.composite (.prime (.exponent 4 (.palette 3 3 [117, 122, 128, 136, 150, 178, 291] []) .size) (.composite (.composite (.prime (.exponent 4 (.palette 3 3 [116, 119, 123, 129, 138, 155, 213] []) .size) (.composite (.composite (.composite (.prime (.exponent 4 (.palette 3 3 [114, 117, 120, 123, 129, 137, 149] []) .size) .size))))))))))))))))))))))))))))))))))))))) (.exponent 3 (.palette 3 3 [77, 92, 112, 145, 204, 348, 993, 21018] []) (.exponent 3 (.composite (.prime .primitive (.composite (.composite (.prime .primitive (.prime .primitive (.composite (.composite (.prime .primitive .size))))))))) (.exponent 3 (.composite (.prime .primitive .size)) .size)))) _ (by decide) (by decide) (by decide)

theorem node4213 : (⟨[⟨3,3,true⟩,⟨7,1,true⟩,⟨11,1,true⟩],13,9⟩ : Box).ClosedBelow (10^21) :=
  sound (cuts := [(⟨[⟨3,3,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨19,1,false⟩],21,8⟩ : Box),(⟨[⟨3,3,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨31,1,true⟩],39,8⟩ : Box),(⟨[⟨3,3,true⟩,⟨7,1,true⟩,⟨11,1,true⟩],33,9⟩ : Box)]) (List.forall_mem_cons.mpr ⟨node4212,(List.forall_mem_cons.mpr ⟨node4209,(List.forall_mem_cons.mpr ⟨node4211,(by simp)⟩)⟩)⟩) (.prime (.exponent 3 (.palette 3 3 [117, 155, 220, 346, 643, 1769, 12236, 3651964] []) .primitive) (.composite (.prime (.exponent 3 (.palette 3 3 [113, 147, 200, 294, 518, 1248, 6890, 1104082] []) (.exponent 3 (.prime .primitive (.composite (.prime .primitive (.composite (.composite (.prime .primitive (.prime .primitive (.composite (.composite (.prime .primitive (.composite (.prime .primitive (.prime .primitive (.composite (.prime .primitive (.composite (.composite (.prime (.exponent 4 (.palette 3 3 [84, 90, 97, 106, 122, 158, 318] []) .size) (.composite (.composite (.prime (.exponent 4 (.palette 3 3 [83, 87, 92, 99, 110, 129, 203] []) .size) (.prime (.exponent 4 (.composite (.composite (.prime .primitive .size))) .size) .size)))))))))))))))))))))) (.exponent 3 (.palette 3 3 [56, 65, 77, 94, 125, 188, 405, 3820] []) (.exponent 3 (.prime .primitive (.composite (.prime .primitive .size))) .size)))) (.prime (.cut 0) (.composite (.prime (.exponent 3 (.palette 3 3 [109, 132, 168, 228, 351, 709, 2754, 143162] []) (.exponent 3 (.palette 3 3 [74, 84, 100, 122, 160, 249, 574, 6224] []) (.exponent 3 (.palette 3 3 [50, 54, 59, 65, 73, 87, 119, 270] []) .size))) (.composite (.composite (.prime (.exponent 3 (.palette 3 3 [106, 127, 156, 203, 300, 558, 1814, 55809] []) (.exponent 3 (.prime (.exponent 4 (.composite (.composite (.prime .primitive (.composite (.prime .primitive (.prime .primitive (.composite (.prime .primitive (.composite (.composite (.prime .primitive (.composite (.composite (.prime .primitive (.prime .primitive .size))))))))))))))) (.exponent 4 (.palette 3 3 [48, 50, 52, 54, 57, 60, 62] []) .size)) (.composite (.composite (.prime (.exponent 4 (.composite (.prime .primitive (.prime .primitive (.composite (.prime .primitive (.composite (.composite (.prime .primitive (.composite (.composite (.prime (.exponent 5 (.palette 3 3 [79, 84, 89, 96, 111, 156] []) .size) (.prime (.exponent 5 (.composite (.composite (.prime .primitive .size))) .size) .size)))))))))))) .size) (.composite (.prime (.exponent 4 (.palette 3 3 [75, 82, 92, 106, 130, 190, 540] []) .size) (.prime (.exponent 4 (.palette 3 3 [74, 81, 88, 97, 114, 148, 311] []) .size) (.composite (.prime (.exponent 4 (.palette 3 3 [74, 78, 82, 89, 98, 115, 183] []) .size) (.composite (.composite (.prime (.exponent 4 (.palette 3 3 [72, 75, 78, 81, 85, 92, 109] []) .size) .size)))))))))))) (.exponent 3 (.palette 3 3 [45, 48, 50, 53, 55, 59, 62, 66] []) .size))) (.prime (.exponent 3 (.composite (.composite (.prime (.exponent 4 (.composite (.prime .primitive (.prime .primitive (.composite (.prime (.exponent 5 (.palette 3 3 [144, 175, 231, 360, 835, 9833] []) .primitive) (.composite (.composite (.prime (.exponent 5 (.palette 3 3 [141, 168, 216, 320, 679, 6330] []) (.exponent 5 (.palette 3 3 [72, 75, 80, 85, 93, 119] []) .size)) (.composite (.composite (.prime (.exponent 5 (.palette 3 3 [138, 163, 204, 290, 579, 4247] []) .size) (.prime (.exponent 5 (.palette 3 3 [137, 159, 194, 270, 500, 3019] []) .size) (.composite (.composite (.prime (.exponent 5 (.composite (.prime .primitive (.prime .primitive (.composite (.composite (.prime .primitive (.composite (.prime .primitive (.composite (.composite (.prime .primitive (.composite (.composite (.composite (.prime .primitive (.composite (.prime .primitive (.prime .primitive (.composite (.prime .primitive (.prime .primitive (.composite (.prime .primitive .size))))))))))))))))))))))) .size) (.composite (.prime (.exponent 5 (.palette 3 3 [134, 151, 178, 231, 372, 1429] []) .size) (.prime (.exponent 5 (.palette 3 3 [133, 148, 172, 214, 318, 1004] []) .size) (.composite (.composite (.prime (.exponent 5 (.composite (.prime .primitive (.composite (.composite (.prime .primitive (.composite (.composite (.composite (.prime .primitive (.composite (.prime .primitive (.prime .primitive (.composite (.prime .primitive (.prime .primitive .size))))))))))))))) .size) (.composite (.prime (.exponent 5 (.palette 3 3 [130, 141, 155, 179, 237, 525] []) .size) (.composite (.composite (.prime (.exponent 5 (.palette 3 3 [129, 137, 148, 167, 208, 400] []) .size) (.composite (.composite (.composite (.prime (.exponent 5 (.palette 3 3 [127, 133, 142, 157, 188, 315] []) .size) (.composite (.prime (.exponent 5 (.palette 3 3 [126, 132, 139, 151, 174, 240] []) .size) (.prime (.exponent 5 (.composite (.prime (.exponent 6 (.palette 3 3 [130, 136, 145, 155, 185] []) .size) (.prime (.exponent 6 (.palette 3 3 [130, 134, 137, 140, 145] []) .size) .size))) .size) (.composite (.prime (.exponent 5 (.palette 3 3 [125, 129, 133, 135, 138, 139] []) .size) .size))))))))))))))))))))))))))))))))))) (.exponent 4 (.palette 3 3 [73, 80, 91, 108, 137, 209, 717] []) .size)) (.cut 1)))) (.exponent 3 (.palette 3 3 [68, 75, 83, 94, 113, 145, 228, 855] []) .size)) (.cut 2))))))))))) _ (by decide) (by decide) (by decide)

theorem node4214 : (⟨[⟨3,3,true⟩,⟨7,1,true⟩,⟨13,2,true⟩],31,9⟩ : Box).ClosedBelow (10^21) :=
  sound (cuts := []) (by simp) (.prime (.exponent 3 (.composite (.composite (.prime (.exponent 4 (.composite (.prime (.exponent 5 (.palette 3 3 [93, 109, 134, 183, 324, 1726] []) .size) (.prime (.exponent 5 (.composite (.prime .primitive (.composite (.composite (.prime .primitive (.composite (.composite (.prime .primitive (.prime .primitive (.composite (.composite (.prime .primitive (.composite (.prime .primitive (.prime .primitive (.composite (.composite (.prime .primitive .size)))))))))))))))))) .size) (.composite (.prime (.exponent 5 (.composite (.composite (.prime .primitive (.composite (.composite (.prime .primitive (.prime .primitive (.composite (.composite (.prime .primitive (.composite (.prime .primitive (.prime .primitive .size))))))))))))) .size) (.composite (.composite (.prime (.exponent 5 (.palette 3 3 [89, 97, 109, 128, 173, 412] []) .size) (.composite (.composite (.prime (.exponent 5 (.prime .primitive (.composite (.composite (.prime .primitive (.composite (.prime .primitive (.prime .primitive .size))))))) .size) (.prime (.palette 3 3 [87, 92, 98, 108, 127, 196] []) (.composite (.composite (.prime (.exponent 5 (.composite (.prime .primitive .size)) .size) .size))))))))))))))) .size) (.composite (.prime (.exponent 4 (.palette 3 3 [81, 91, 104, 123, 157, 252, 953] []) .size) (.prime (.exponent 4 (.composite (.prime (.exponent 5 (.composite (.composite (.prime .primitive (.composite (.composite (.prime .primitive (.prime .primitive (.composite (.composite (.prime .primitive (.composite (.prime .primitive (.prime .primitive .size))))))))))))) .size) (.composite (.composite (.prime (.exponent 5 (.palette 3 3 [87, 94, 105, 122, 160, 354] []) .size) (.composite (.composite (.prime (.exponent 5 (.prime .primitive (.composite (.composite (.prime (.exponent 6 (.palette 3 3 [90, 95, 104, 120, 174] [14397860399]) .size) (.composite (.prime (.exponent 6 (.palette 3 3 [89, 93, 99, 108, 131] []) .size) .size)))))) .size) (.prime (.palette 3 3 [85, 89, 94, 103, 118, 169] []) (.composite (.composite (.prime (.exponent 5 (.composite (.prime (.exponent 6 (.palette 3 3 [86, 90, 94, 101, 115] []) .size) .size)) .size) .size)))))))))))) .size) (.composite (.prime (.exponent 4 (.composite (.composite (.prime (.exponent 5 (.palette 3 3 [86, 92, 103, 118, 153, 324] []) .size) (.composite (.composite (.prime (.exponent 5 (.palette 3 3 [84, 90, 97, 107, 131, 217] []) .size) (.prime (.palette 3 3 [84, 87, 92, 100, 113, 154] []) (.composite (.composite (.prime (.exponent 5 (.composite (.prime (.exponent 6 (.palette 3 3 [85, 88, 92, 97, 106] []) .size) .size)) .size) .size)))))))))) .size) (.composite (.composite (.prime (.exponent 4 (.palette 3 3 [78, 82, 88, 94, 103, 123, 192] []) .size) (.composite (.composite (.prime (.exponent 4 (.prime (.palette 3 3 [80, 84, 87, 93, 101, 123] []) .size) .size) .size)))))))))))))) .size) (.composite (.composite (.prime (.exponent 3 (.composite (.prime (.exponent 4 (.palette 3 3 [79, 88, 100, 117, 148, 231, 799] []) .size) (.prime (.exponent 4 (.composite (.prime (.exponent 5 (.composite (.composite (.prime .primitive (.composite (.composite (.prime .primitive (.prime (.palette 3 3 [92, 100, 112, 140, 250] []) (.composite (.composite (.prime (.exponent 6 (.palette 3 3 [91, 96, 106, 123, 183] [9790943489]) .size) (.composite (.prime (.exponent 6 (.palette 3 3 [89, 94, 100, 110, 138] []) .size) (.prime (.palette 3 3 [89, 92, 95, 99, 101] [148168491]) .size))))))))))))) .size) (.composite (.composite (.prime (.exponent 5 (.palette 3 3 [84, 91, 100, 115, 147, 297] []) .size) (.composite (.composite (.prime (.exponent 5 (.prime (.palette 3 3 [88, 95, 104, 125, 199] []) (.composite (.composite (.prime (.exponent 6 (.palette 3 3 [86, 91, 98, 110, 146] [16451252637]) .size) (.composite (.prime (.exponent 6 (.palette 3 3 [85, 89, 93, 99, 110] []) .size) .size)))))) .size) (.prime (.palette 3 3 [82, 86, 90, 97, 108, 141] []) (.composite (.composite (.prime (.exponent 5 (.composite (.prime (.palette 3 3 [83, 86, 89, 92, 97] [180744691, 542234073]) .size)) .size) .size)))))))))))) .size) (.composite (.prime (.exponent 4 (.composite (.composite (.prime (.exponent 5 (.palette 3 3 [83, 89, 98, 112, 140, 271] []) .size) (.composite (.composite (.prime (.exponent 5 (.palette 3 3 [82, 87, 92, 101, 120, 182] []) .size) (.prime (.palette 3 3 [81, 84, 88, 94, 103, 129] []) .size))))))) .size) (.composite (.composite (.prime (.exponent 4 (.palette 3 3 [76, 80, 84, 90, 97, 113, 161] []) .size) (.composite (.composite (.prime (.exponent 4 (.prime (.palette 3 3 [78, 81, 83, 87, 92, 103] []) .size) .size) .size))))))))))) .size) (.composite (.prime (.exponent 3 (.palette 3 3 [72, 78, 85, 93, 104, 125, 171, 416] []) .size) (.prime (.exponent 3 (.composite (.prime (.exponent 4 (.composite (.composite (.prime (.exponent 5 (.palette 3 3 [81, 86, 94, 106, 130, 233] []) .size) (.composite (.composite (.prime (.exponent 5 (.palette 3 3 [80, 84, 89, 96, 111, 156] []) .size) (.prime (.palette 3 3 [79, 82, 85, 90, 96, 111] []) .size))))))) .size) (.composite (.composite (.prime (.exponent 4 (.palette 3 3 [75, 78, 82, 86, 92, 104, 139] []) .size) .size))))) .size) (.composite (.prime (.exponent 3 (.composite (.composite (.prime (.exponent 4 (.palette 3 3 [74, 77, 81, 84, 90, 100, 127] []) .size) .size))) .size) .size))))))))) _ (by decide) (by decide) (by decide)

theorem node4215 : (⟨[⟨3,3,true⟩,⟨7,1,true⟩,⟨13,2,true⟩],21,9⟩ : Box).ClosedBelow (10^21) :=
  sound (cuts := [(⟨[⟨3,3,true⟩,⟨7,1,true⟩,⟨13,2,true⟩],31,9⟩ : Box)]) (List.forall_mem_cons.mpr ⟨node4214,(by simp)⟩) (.composite (.prime (.exponent 3 (.composite (.composite (.prime (.exponent 4 (.palette 3 3 [89, 107, 132, 177, 285, 702, 9318] []) (.exponent 4 (.palette 3 3 [55, 61, 67, 76, 92, 130, 321] []) .size)) (.prime (.exponent 4 (.composite (.composite (.prime .primitive (.composite (.prime .primitive (.prime .primitive (.composite (.prime .primitive (.composite (.composite (.prime .primitive (.composite (.composite (.prime .primitive (.prime .primitive (.composite (.composite (.prime .primitive (.composite (.prime .primitive (.prime .primitive .size))))))))))))))))))))) (.exponent 4 (.palette 3 3 [54, 58, 62, 68, 77, 93, 147] []) .size)) (.composite (.composite (.prime (.exponent 4 (.composite (.prime .primitive (.prime .primitive (.composite (.prime .primitive (.composite (.composite (.prime .primitive (.composite (.composite (.prime (.exponent 5 (.palette 3 3 [92, 100, 111, 129, 171, 372] []) .size) (.prime (.palette 3 3 [91, 97, 106, 120, 148, 264] []) (.composite (.composite (.prime (.exponent 5 (.composite (.prime .primitive (.prime .primitive .size))) .size) (.composite (.prime (.exponent 5 (.palette 3 3 [89, 93, 97, 102, 110, 125] []) .size) .size))))))))))))))))) .size) (.composite (.prime (.exponent 4 (.palette 3 3 [85, 95, 110, 132, 173, 293, 1285] []) .size) (.prime (.exponent 4 (.composite (.prime (.exponent 5 (.palette 3 3 [93, 104, 121, 152, 229, 742] []) .size) (.composite (.composite (.prime (.exponent 5 (.palette 3 3 [91, 100, 113, 135, 186, 477] []) .size) (.composite (.composite (.prime (.exponent 5 (.palette 3 3 [90, 97, 107, 122, 159, 320] []) .size) (.prime (.palette 3 3 [89, 95, 102, 114, 137, 227] []) (.composite (.composite (.prime (.exponent 5 (.composite (.prime .primitive (.prime .primitive .size))) .size) (.composite (.prime (.exponent 5 (.palette 3 3 [87, 90, 93, 97, 102, 107] []) .size) .size)))))))))))))) .size) (.composite (.prime (.exponent 4 (.palette 3 3 [83, 90, 98, 111, 131, 178, 437] []) .size) (.composite (.composite (.prime (.exponent 4 (.palette 3 3 [82, 87, 93, 101, 114, 143, 260] []) .size) (.composite (.composite (.prime (.exponent 4 (.palette 3 3 [81, 85, 89, 94, 102, 117, 166] []) .size) (.prime (.palette 3 3 [80, 83, 85, 89, 93, 98, 110] []) .size))))))))))))))))))) (.exponent 3 (.palette 3 3 [52, 57, 63, 70, 81, 100, 146, 405] []) .size)) (.composite (.composite (.prime (.exponent 3 (.prime (.exponent 4 (.composite (.composite (.prime .primitive (.composite (.prime .primitive (.prime .primitive (.composite (.prime (.exponent 5 (.palette 3 3 [95, 106, 124, 157, 240, 816] []) .size) (.composite (.composite (.prime (.exponent 5 (.palette 3 3 [93, 102, 116, 139, 195, 525] []) .size) (.composite (.composite (.prime (.exponent 5 (.palette 3 3 [91, 99, 109, 126, 166, 352] []) .size) (.prime (.palette 3 3 [91, 96, 104, 118, 144, 250] []) (.composite (.composite (.prime (.exponent 5 (.composite (.prime .primitive (.prime .primitive .size))) .size) (.composite (.prime (.exponent 5 (.palette 3 3 [88, 92, 96, 100, 107, 118] []) .size) .size)))))))))))))))))))) (.exponent 4 (.palette 3 3 [52, 55, 59, 64, 71, 83, 117] []) .size)) (.composite (.composite (.prime (.exponent 4 (.composite (.prime (.exponent 5 (.palette 3 3 [94, 110, 136, 187, 335, 1846] []) .size) (.prime (.exponent 5 (.composite (.prime .primitive (.composite (.composite (.prime .primitive (.composite (.composite (.prime .primitive (.prime .primitive (.composite (.composite (.prime .primitive (.composite (.prime .primitive (.prime .primitive (.composite (.composite (.prime .primitive .size)))))))))))))))))) .size) (.composite (.prime (.exponent 5 (.palette 3 3 [92, 103, 118, 148, 220, 684] []) .size) (.composite (.composite (.prime (.exponent 5 (.palette 3 3 [90, 98, 111, 131, 179, 440] []) .size) (.composite (.composite (.prime (.exponent 5 (.palette 3 3 [88, 95, 104, 119, 152, 295] []) .size) (.prime (.palette 3 3 [88, 93, 100, 111, 132, 210] []) (.composite (.composite (.prime (.exponent 5 (.composite (.prime .primitive (.prime .primitive .size))) .size) .size))))))))))))))) .size) (.composite (.prime (.exponent 4 (.palette 3 3 [82, 92, 105, 125, 160, 261, 1019] []) .size) (.prime (.exponent 4 (.composite (.prime (.exponent 5 (.palette 3 3 [90, 100, 114, 140, 204, 588] []) .size) (.composite (.composite (.prime (.exponent 5 (.palette 3 3 [88, 95, 107, 125, 166, 379] []) .size) (.composite (.composite (.prime (.exponent 5 (.palette 3 3 [86, 93, 101, 113, 141, 254] []) .size) (.prime (.palette 3 3 [86, 90, 96, 105, 122, 180] []) (.composite (.composite (.prime (.exponent 5 (.composite (.prime (.exponent 6 (.palette 3 3 [88, 92, 97, 105, 123] []) .size) .size)) .size) .size)))))))))))) .size) (.composite (.prime (.exponent 4 (.palette 3 3 [81, 86, 94, 104, 121, 159, 346] []) .size) (.composite (.composite (.prime (.exponent 4 (.palette 3 3 [79, 83, 89, 95, 105, 127, 206] []) .size) (.composite (.composite (.prime (.exponent 4 (.palette 3 3 [78, 81, 85, 89, 95, 104, 131] []) .size) .size))))))))))))))) (.exponent 3 (.palette 3 3 [49, 53, 56, 60, 65, 73, 85, 125] []) .size)) (.cut 0)))))) _ (by decide) (by decide) (by decide)

theorem node4216 : (⟨[⟨3,3,true⟩,⟨7,1,true⟩,⟨17,2,true⟩,⟨19,1,true⟩],21,8⟩ : Box).ClosedBelow (10^21) :=
  sound (cuts := []) (by simp) (.composite (.prime (.exponent 4 (.composite (.composite (.prime .primitive (.prime .primitive (.composite (.composite (.prime .primitive (.composite (.prime .primitive (.prime .primitive (.composite (.prime .primitive (.composite (.composite (.prime .primitive (.composite (.composite (.prime .primitive (.prime .primitive (.composite (.composite (.prime .primitive (.composite (.prime .primitive .size)))))))))))))))))))))))) (.exponent 4 (.composite (.composite (.prime .primitive (.prime .primitive (.composite (.composite (.prime .primitive (.composite (.prime .primitive .size))))))))) .size)) (.composite (.composite (.prime (.exponent 4 (.prime .primitive (.composite (.composite (.prime .primitive (.composite (.prime .primitive (.prime .primitive (.composite (.prime .primitive (.composite (.composite (.prime (.exponent 5 (.palette 3 3 [92, 101, 114, 137, 191, 501] []) .size) (.composite (.composite (.prime (.exponent 5 (.palette 3 3 [90, 98, 108, 124, 163, 336] []) .size) (.prime (.exponent 5 (.composite (.composite (.prime .primitive (.composite (.prime .primitive (.prime .primitive .size)))))) .size) (.composite (.composite (.prime (.exponent 5 (.palette 3 3 [88, 93, 98, 106, 120, 163] []) .size) (.composite (.prime (.exponent 5 (.palette 3 3 [88, 91, 94, 99, 104, 113] []) .size) .size))))))))))))))))))))) (.exponent 4 (.prime .primitive (.composite (.composite (.prime .primitive (.composite (.prime .primitive .size)))))) .size)) (.prime (.exponent 4 (.composite (.composite (.prime .primitive (.composite (.prime .primitive (.prime (.exponent 5 (.composite (.prime .primitive (.composite (.composite (.prime .primitive (.composite (.composite (.prime .primitive (.prime .primitive (.composite (.composite (.prime .primitive (.composite (.prime .primitive (.prime .primitive (.composite (.composite (.prime .primitive .size)))))))))))))))))) .size) (.composite (.prime (.exponent 5 (.composite (.composite (.prime .primitive (.composite (.composite (.prime .primitive (.prime .primitive (.composite (.composite (.prime .primitive (.composite (.prime .primitive (.prime .primitive (.composite (.composite (.prime .primitive .size)))))))))))))))) .size) (.composite (.composite (.prime (.exponent 5 (.palette 3 3 [91, 99, 112, 134, 185, 469] []) .size) (.composite (.composite (.prime (.exponent 5 (.prime .primitive (.composite (.composite (.prime .primitive (.composite (.prime .primitive (.prime .primitive .size))))))) .size) (.prime (.exponent 5 (.palette 3 3 [89, 94, 101, 113, 136, 223] []) .size) (.composite (.composite (.prime (.exponent 5 (.palette 3 3 [87, 91, 97, 104, 116, 153] []) .size) (.composite (.prime (.exponent 5 (.palette 3 3 [87, 90, 93, 97, 101, 105] []) .size) .size)))))))))))))))))))) (.exponent 4 (.composite (.composite (.prime .primitive .size))) .size)) (.composite (.composite (.prime (.exponent 4 (.palette 3 3 [82, 92, 108, 133, 181, 317, 1647] []) .size) (.composite (.prime (.exponent 4 (.palette 3 3 [81, 90, 103, 121, 154, 246, 909] []) .size) (.prime (.exponent 4 (.composite (.prime (.exponent 5 (.composite (.composite (.prime .primitive (.composite (.composite (.prime .primitive (.prime .primitive (.composite (.composite (.prime .primitive (.composite (.prime .primitive (.prime .primitive .size))))))))))))) .size) (.composite (.composite (.prime (.exponent 5 (.palette 3 3 [86, 93, 104, 120, 157, 338] []) .size) (.composite (.composite (.prime (.exponent 5 (.prime .primitive (.composite (.composite (.prime (.exponent 6 (.palette 3 3 [89, 94, 103, 117, 166] []) .size) (.composite (.prime (.exponent 6 (.palette 3 3 [88, 92, 97, 105, 125] []) .size) .size)))))) .size) (.prime (.exponent 5 (.composite (.composite (.prime (.exponent 6 (.palette 3 3 [88, 93, 101, 115, 161] []) .size) (.composite (.prime (.exponent 6 (.palette 3 3 [87, 91, 96, 103, 121] []) .size) .size))))) .size) (.composite (.composite (.prime (.exponent 5 (.palette 3 3 [83, 86, 89, 93, 99, 110] []) .size) .size)))))))))))) .size) (.composite (.prime (.exponent 4 (.composite (.composite (.prime (.exponent 5 (.palette 3 3 [85, 91, 101, 117, 150, 309] []) .size) (.composite (.composite (.prime (.exponent 5 (.palette 3 3 [83, 89, 96, 106, 128, 207] []) .size) (.prime (.exponent 5 (.composite (.composite (.prime (.exponent 6 (.palette 3 3 [87, 91, 98, 110, 147] []) .size) (.composite (.prime (.exponent 6 (.palette 3 3 [86, 89, 93, 99, 111] []) .size) .size))))) .size) (.composite (.composite (.prime (.exponent 5 (.palette 3 3 [82, 84, 87, 90, 94, 101] []) .size) .size)))))))))) .size) (.composite (.composite (.prime (.exponent 4 (.palette 3 3 [78, 82, 87, 93, 102, 120, 184] []) .size) (.composite (.composite (.prime (.exponent 4 (.prime (.exponent 5 (.composite (.composite (.prime (.exponent 6 (.palette 3 3 [83, 86, 91, 98, 117] []) .size) .size))) .size) .size) .size) .size)))))))))))))))))))) _ (by decide) (by decide) (by decide)

theorem node4217 : (⟨[⟨3,3,true⟩,⟨7,1,true⟩,⟨17,2,true⟩],31,9⟩ : Box).ClosedBelow (10^21) :=
  sound (cuts := []) (by simp) (.prime (.exponent 3 (.composite (.composite (.prime (.exponent 4 (.composite (.prime (.exponent 5 (.palette 3 3 [85, 98, 117, 153, 248, 1009] []) .size) (.prime (.exponent 5 (.composite (.prime (.exponent 6 (.palette 3 3 [95, 110, 136, 203, 617] [38155195031]) .size) (.composite (.composite (.prime (.exponent 6 (.palette 3 3 [93, 104, 124, 170, 409] []) .size) (.composite (.composite (.prime (.exponent 6 (.palette 3 3 [91, 100, 115, 147, 297] [52310635163]) .size) (.prime (.exponent 6 (.palette 3 3 [90, 97, 108, 132, 221] []) .size) (.composite (.composite (.prime (.exponent 6 (.palette 3 3 [88, 93, 102, 116, 163] []) .size) (.composite (.prime (.exponent 6 (.palette 3 3 [87, 91, 96, 104, 122] []) .size) .size)))))))))))))) .size) (.composite (.prime (.exponent 5 (.composite (.composite (.prime (.exponent 6 (.palette 3 3 [91, 102, 121, 163, 374] []) .size) (.composite (.composite (.prime (.exponent 6 (.palette 3 3 [89, 98, 112, 140, 271] []) .size) (.prime (.exponent 6 (.palette 3 3 [88, 95, 105, 126, 202] []) .size) (.composite (.composite (.prime (.exponent 6 (.palette 3 3 [87, 91, 99, 111, 149] []) .size) (.composite (.prime (.exponent 6 (.palette 3 3 [86, 89, 93, 99, 112] []) .size) .size)))))))))))) .size) (.composite (.composite (.prime (.exponent 5 (.palette 3 3 [81, 87, 95, 107, 132, 240] []) .size) (.composite (.composite (.prime (.exponent 5 (.prime (.exponent 6 (.palette 3 3 [84, 90, 97, 113, 161] []) .size) (.composite (.composite (.prime (.exponent 6 (.palette 3 3 [83, 86, 92, 99, 118] []) .size) .size)))) .size) (.prime (.exponent 5 (.palette 3 3 [79, 82, 86, 90, 97, 114] []) .size) .size)))))))))))) .size) (.composite (.prime (.exponent 4 (.palette 3 3 [75, 83, 93, 107, 131, 193, 557] []) .size) (.prime (.exponent 4 (.composite (.prime (.exponent 5 (.composite (.composite (.prime (.exponent 6 (.palette 3 3 [88, 98, 115, 151, 322] []) .size) (.composite (.composite (.prime (.exponent 6 (.palette 3 3 [86, 94, 106, 130, 233] []) .size) (.prime (.exponent 6 (.palette 3 3 [86, 91, 100, 117, 174] []) .size) (.composite (.composite (.prime (.exponent 6 (.palette 3 3 [84, 88, 94, 103, 128] []) .size) .size)))))))))) .size) (.composite (.composite (.prime (.exponent 5 (.palette 3 3 [79, 84, 92, 102, 123, 207] []) .size) (.composite (.composite (.prime (.exponent 5 (.prime (.exponent 6 (.palette 3 3 [82, 86, 92, 104, 139] []) .size) (.composite (.composite (.prime (.palette 3 3 [80, 83, 87, 92, 102] [232615693]) .size)))) .size) (.prime (.exponent 5 (.palette 3 3 [77, 80, 82, 86, 90, 98] []) .size) .size))))))))) .size) (.composite (.prime (.exponent 4 (.composite (.composite (.prime (.exponent 5 (.palette 3 3 [78, 83, 90, 99, 117, 189] []) .size) (.composite (.composite (.prime (.exponent 5 (.palette 3 3 [77, 81, 84, 90, 100, 127] []) .size) (.prime (.exponent 5 (.palette 3 3 [76, 78, 81, 84, 86, 90] []) .size) .size))))))) .size) (.composite (.composite (.prime (.exponent 4 (.palette 3 3 [73, 75, 79, 82, 86, 94, 112] []) .size) .size))))))))))) .size) (.composite (.composite (.prime (.exponent 3 (.composite (.prime (.exponent 4 (.palette 3 3 [73, 80, 90, 103, 124, 176, 467] []) .size) (.prime (.exponent 4 (.composite (.prime (.exponent 5 (.composite (.composite (.prime (.exponent 6 (.palette 3 3 [85, 94, 108, 138, 269] []) .size) (.composite (.composite (.prime (.exponent 6 (.palette 3 3 [83, 90, 100, 119, 195] []) .size) (.prime (.exponent 6 (.palette 3 3 [83, 87, 94, 107, 146] [65576260861]) .size) (.composite (.composite (.prime (.exponent 6 (.palette 3 3 [81, 84, 89, 94, 107] []) .size) .size)))))))))) .size) (.composite (.composite (.prime (.exponent 5 (.palette 3 3 [77, 81, 88, 96, 112, 173] []) .size) (.composite (.composite (.prime (.exponent 5 (.prime (.palette 3 3 [79, 83, 87, 95, 116] [60581673]) .size) .size) .size)))))))) .size) (.composite (.prime (.exponent 4 (.composite (.composite (.prime (.exponent 5 (.palette 3 3 [76, 80, 86, 93, 107, 158] []) .size) (.composite (.composite (.prime (.exponent 5 (.palette 3 3 [75, 78, 81, 85, 91, 106] []) .size) .size)))))) .size) (.composite (.composite (.prime (.exponent 4 (.palette 3 3 [71, 73, 76, 78, 81, 86, 94] []) .size) .size)))))))) .size) (.composite (.prime (.exponent 3 (.palette 3 3 [67, 72, 77, 83, 91, 105, 131, 243] []) .size) (.prime (.exponent 3 (.composite (.prime (.exponent 4 (.composite (.composite (.prime (.exponent 5 (.palette 3 3 [74, 78, 83, 89, 99, 136] []) .size) (.composite (.composite (.prime (.exponent 5 (.palette 3 3 [73, 75, 78, 80, 85, 91] []) .size) .size)))))) .size) .size)) .size) .size))))))) _ (by decide) (by decide) (by decide)

theorem node4218 : (⟨[⟨3,3,true⟩,⟨7,1,true⟩,⟨17,2,true⟩,⟨23,1,false⟩],25,8⟩ : Box).ClosedBelow (10^21) :=
  sound (cuts := []) (by simp) (.exponent 3 (.composite (.composite (.prime (.exponent 4 (.palette 3 3 [83, 97, 119, 155, 238, 537, 5449] []) (.exponent 4 (.prime .primitive (.composite (.composite (.prime (.exponent 5 (.composite (.prime .primitive .size)) .size) .size)))) .size)) (.prime (.exponent 4 (.composite (.composite (.prime (.exponent 5 (.composite (.prime .primitive (.prime .primitive (.composite (.prime .primitive (.composite (.composite (.prime .primitive (.composite (.composite (.prime .primitive (.prime .primitive (.composite (.composite (.prime .primitive (.composite (.prime .primitive (.prime .primitive (.composite (.composite (.prime .primitive .size))))))))))))))))))))) (.exponent 5 (.palette 3 3 [51, 53, 57, 60, 65, 72] []) .size)) (.composite (.prime (.exponent 5 (.palette 3 3 [92, 107, 132, 180, 314, 1624] []) .size) (.prime (.exponent 5 (.composite (.prime .primitive (.composite (.composite (.prime .primitive (.composite (.composite (.prime .primitive (.prime .primitive (.composite (.composite (.prime .primitive (.composite (.prime .primitive (.prime .primitive (.composite (.composite (.prime .primitive .size)))))))))))))))))) .size) (.composite (.prime (.exponent 5 (.palette 3 3 [90, 100, 114, 142, 206, 602] []) .size) (.composite (.composite (.prime (.exponent 5 (.palette 3 3 [88, 96, 107, 126, 168, 387] []) .size) (.composite (.composite (.prime (.exponent 5 (.palette 3 3 [87, 93, 101, 114, 143, 260] []) .size) (.prime (.exponent 5 (.palette 3 3 [86, 91, 96, 106, 123, 184] []) .size) (.composite (.composite (.prime (.exponent 5 (.palette 3 3 [85, 88, 92, 97, 106, 126] []) .size) .size)))))))))))))))))) (.exponent 4 (.palette 3 3 [50, 53, 55, 59, 64, 71, 86] []) .size)) (.composite (.composite (.prime (.exponent 4 (.composite (.prime (.exponent 5 (.palette 3 3 [89, 104, 126, 169, 288, 1361] []) .size) (.prime (.exponent 5 (.composite (.prime .primitive (.composite (.composite (.prime .primitive (.composite (.composite (.prime .primitive (.prime .primitive (.composite (.composite (.prime .primitive (.composite (.prime .primitive (.prime (.exponent 6 (.palette 3 3 [92, 96, 101, 108, 121] []) .size) .size))))))))))))))) .size) (.composite (.prime (.exponent 5 (.palette 3 3 [87, 97, 109, 133, 189, 504] []) .size) (.composite (.composite (.prime (.exponent 5 (.palette 3 3 [86, 92, 103, 118, 153, 324] []) .size) (.composite (.composite (.prime (.exponent 5 (.palette 3 3 [84, 90, 97, 107, 131, 217] []) .size) (.prime (.exponent 5 (.composite (.composite (.prime (.exponent 6 (.palette 3 3 [87, 92, 100, 113, 154] []) .size) (.composite (.prime (.exponent 6 (.palette 3 3 [86, 90, 95, 101, 116] []) .size) .size))))) .size) (.composite (.composite (.prime (.exponent 5 (.palette 3 3 [82, 85, 88, 92, 97, 106] []) .size) .size))))))))))))))) .size) (.composite (.prime (.exponent 4 (.palette 3 3 [79, 87, 99, 116, 145, 224, 751] []) .size) (.prime (.exponent 4 (.composite (.prime (.exponent 5 (.palette 3 3 [85, 94, 105, 127, 175, 434] []) .size) (.composite (.composite (.prime (.exponent 5 (.palette 3 3 [83, 90, 99, 113, 142, 279] []) .size) (.composite (.composite (.prime (.exponent 5 (.palette 3 3 [82, 87, 93, 102, 121, 187] []) .size) (.prime (.exponent 5 (.composite (.composite (.prime (.exponent 6 (.palette 3 3 [85, 89, 95, 105, 133] []) .size) (.composite (.prime (.palette 3 3 [84, 87, 90, 94, 100] [3555583]) .size))))) .size) .size))))))))) .size) (.composite (.prime (.exponent 4 (.palette 3 3 [77, 82, 88, 97, 109, 136, 255] []) .size) (.composite (.composite (.prime (.exponent 4 (.palette 3 3 [76, 79, 83, 88, 95, 109, 152] []) .size) (.composite (.composite (.prime (.exponent 4 (.palette 3 3 [75, 77, 80, 82, 86, 89, 97] []) .size) .size)))))))))))))))))) (.exponent 3 (.composite (.composite (.prime (.exponent 4 (.palette 3 3 [53, 58, 63, 70, 83, 112, 236] []) .size) (.prime (.exponent 4 (.composite (.composite (.prime (.exponent 5 (.composite (.prime .primitive (.prime .primitive .size))) .size) (.composite (.prime (.exponent 5 (.palette 3 3 [54, 57, 60, 63, 65, 70] []) .size) .size))))) .size) .size)))) .size)) _ (by decide) (by decide) (by decide)

theorem node4280 : (⟨[⟨3,3,true⟩,⟨7,1,true⟩,⟨29,1,true⟩,⟨31,1,true⟩,⟨37,1,true⟩,⟨43,1,false⟩],45,6⟩ : Box).ClosedBelow (10^21) :=
  sound (cuts := []) (by simp) (.exponent 5 (.composite (.prime (.exponent 6 (.composite (.composite (.prime (.exponent 7 (.palette 3 3 [196, 293, 642, 6158] []) (.palette 3 3 [72, 78, 88, 116] [50888817])) (.composite (.composite (.prime (.exponent 7 (.palette 3 3 [191, 279, 571, 4597] []) (.palette 3 3 [68, 71, 74, 77] [856354513])) (.prime (.exponent 7 (.palette 3 3 [189, 268, 520, 3715] []) .size) (.composite (.composite (.prime (.exponent 7 (.composite (.prime (.palette 3 3 [254, 476, 2868] [53787053829]) (.prime (.palette 3 3 [252, 451, 2454] [53589323083]) (.composite (.composite (.prime (.palette 3 3 [245, 423, 2012] [68382997421]) (.composite (.prime (.palette 3 3 [241, 398, 1639] [33666788273]) (.composite (.composite (.prime (.palette 3 3 [236, 368, 1347] [65932085531]) (.composite (.composite (.composite (.prime (.palette 3 3 [229, 346, 1164] [36489294147]) (.composite (.prime (.palette 3 3 [226, 336, 1055] [49798987559]) (.prime (.palette 3 3 [225, 326, 977] [43406399653]) (.palette 3 3 [185, 222, 317, 891] [150530659]))))))))))))))))))) .size) (.composite (.prime (.exponent 7 (.palette 3 3 [182, 247, 438, 2315] []) .size) (.prime (.exponent 7 (.palette 3 3 [181, 238, 405, 1847] []) .size) (.composite (.composite (.prime (.palette 3 3 [177, 228, 367, 1390] [6299207]) (.composite (.prime (.palette 3 3 [175, 220, 331, 1087] [1144663891]) (.composite (.composite (.prime (.exponent 7 (.palette 3 3 [172, 208, 300, 876] []) .size) (.composite (.composite (.composite (.prime (.palette 3 3 [168, 200, 279, 728] [1233626249]) (.composite (.prime (.palette 3 3 [167, 196, 265, 648] [1306822453]) (.prime (.exponent 7 (.palette 3 3 [166, 192, 255, 579] [108557071151]) .size) (.composite (.prime (.palette 3 3 [164, 188, 244, 470] [849513979]) (.prime (.exponent 7 (.palette 3 3 [163, 185, 224, 384] [64908353517]) .size) (.composite (.prime (.palette 3 3 [162, 176, 204, 305] [731679481]) (.composite (.composite (.composite (.composite (.composite (.composite (.prime (.palette 3 3 [157, 167, 185, 248] [1157919639]) (.composite (.prime (.palette 3 3 [156, 163, 177, 211] [76988963]) (.composite (.composite (.prime (.palette 3 3 [154, 160, 166, 183] [933430369]) .size))))))))))))))))))))))))))))))))))))))))))))) (.exponent 6 (.palette 3 3 [69, 74, 81, 93, 131] []) .size)) (.composite (.composite (.prime (.exponent 6 (.palette 3 3 [147, 185, 268, 538, 4076] []) (.exponent 6 (.palette 3 3 [66, 68, 71, 73, 76] []) .size)) (.composite (.composite (.prime (.exponent 6 (.prime (.palette 3 3 [179, 248, 464, 2959] [1419396809]) (.composite (.composite (.prime (.palette 3 3 [174, 236, 424, 2285] [1292286647]) (.composite (.prime (.palette 3 3 [172, 229, 391, 1844] [930108019]) (.prime (.palette 3 3 [171, 221, 361, 1471] [1490970813]) (.composite (.composite (.prime (.palette 3 3 [167, 212, 327, 1107] [34037131]) (.composite (.prime (.exponent 7 (.palette 3 3 [165, 203, 295, 866] []) .size) (.composite (.composite (.prime (.palette 3 3 [162, 193, 268, 698] [10975341]) (.composite (.composite (.composite (.prime (.palette 3 3 [159, 185, 249, 580] [1545690117]) (.composite (.prime (.exponent 7 (.palette 3 3 [157, 181, 237, 516] []) .size) (.prime (.palette 3 3 [157, 178, 228, 461] [1173065683]) (.composite (.prime (.palette 3 3 [155, 175, 218, 374] [73133807]) (.prime (.palette 3 3 [154, 172, 200, 305] [1532598361]) (.composite (.prime (.palette 3 3 [153, 163, 182, 243] [205614773]) (.composite (.composite (.composite (.composite (.composite (.composite (.prime (.palette 3 3 [149, 155, 165, 197] [1369304987]) (.composite (.prime (.palette 3 3 [147, 151, 158, 168] [229641079]) .size)))))))))))))))))))))))))))))))))))) .size) (.prime (.exponent 6 (.palette 3 3 [143, 173, 233, 417, 2210] []) .size) (.composite (.composite (.prime (.exponent 6 (.composite (.prime (.palette 3 3 [166, 220, 367, 1624] [4405974521, 1575453163]) (.prime (.palette 3 3 [165, 212, 339, 1296] [3248604567, 3924578501]) (.composite (.composite (.prime (.exponent 7 (.palette 3 3 [162, 203, 307, 975] [295168932929, 419807982787]) .size) (.composite (.prime (.palette 3 3 [160, 195, 277, 762] [1594769877, 4784309631]) (.composite (.composite (.prime (.palette 3 3 [157, 185, 251, 614] [636964519, 1910893557]) (.composite (.composite (.composite (.prime (.palette 3 3 [154, 177, 233, 511] [1184558703, 3553676109]) (.composite (.prime (.exponent 7 (.palette 3 3 [152, 174, 222, 455] [81913157673]) .size) (.prime (.palette 3 3 [152, 171, 214, 406] [889487897, 2668463691]) (.composite (.prime (.palette 3 3 [150, 167, 204, 329] [856236013, 2568708039]) (.prime (.palette 3 3 [150, 164, 187, 269] [3243787499, 3910127297]) (.composite (.prime (.palette 3 3 [148, 156, 171, 214] [3077447807, 3411108221]) (.composite (.composite (.composite (.composite (.composite (.composite (.prime (.palette 3 3 [144, 149, 155, 174] [3884114033, 9871699]) .size)))))))))))))))))))))))))))))) .size) (.composite (.prime (.exponent 6 (.palette 3 3 [139, 163, 208, 329, 1223] []) .size) (.prime (.exponent 6 (.palette 3 3 [138, 159, 197, 294, 895] []) .size) (.composite (.composite (.prime (.exponent 6 (.composite (.prime (.exponent 7 (.palette 3 3 [154, 185, 255, 647] []) .size) (.composite (.composite (.prime (.palette 3 3 [151, 175, 231, 521] [1129702587, 3389107761]) (.composite (.composite (.composite (.prime (.palette 3 3 [148, 168, 215, 433] [2660405219, 1132703657]) (.composite (.prime (.palette 3 3 [146, 165, 205, 385] [1605743943, 4817231829]) (.prime (.palette 3 3 [146, 161, 197, 344] [2704901381, 1266192143]) (.composite (.prime (.palette 3 3 [144, 158, 188, 279] [4843951049, 834829147]) (.prime (.palette 3 3 [143, 156, 173, 228] [2556007727, 819511181]) (.composite (.prime (.palette 3 3 [142, 148, 157, 181] [4768569011, 608683033]) .size))))))))))))))))) .size) (.composite (.prime (.exponent 6 (.palette 3 3 [134, 149, 172, 226, 496] []) .size) (.composite (.composite (.prime (.exponent 6 (.palette 3 3 [132, 143, 161, 202, 384] []) .size) (.composite (.composite (.composite (.prime (.exponent 6 (.palette 3 3 [130, 139, 154, 185, 314] []) .size) (.composite (.prime (.exponent 6 (.prime (.exponent 7 (.palette 3 3 [137, 149, 174, 269] [99174995597]) .size) (.composite (.prime (.palette 3 3 [136, 146, 166, 218] [1185270513]) .ratio))) .size) (.prime (.exponent 6 (.composite (.prime (.palette 3 3 [135, 145, 165, 214] [556969057, 1670907171]) .ratio)) .size) .ratio)))))))))))))))))))))))))))))) (.exponent 5 (.composite (.prime (.exponent 6 (.palette 3 3 [71, 76, 83, 97, 143] []) .size) (.composite (.composite (.prime (.palette 3 3 [69, 72, 76, 82, 94] [543556129]) .size))))) .size)) _ (by decide) (by decide) (by decide)

theorem node4281 : (⟨[⟨3,3,true⟩,⟨7,1,true⟩,⟨29,1,true⟩,⟨31,1,true⟩,⟨43,1,false⟩],45,7⟩ : Box).ClosedBelow (10^21) :=
  sound (cuts := []) (by simp) (.exponent 4 (.composite (.prime (.exponent 5 (.composite (.composite (.prime (.exponent 6 (.palette 3 3 [140, 174, 248, 477, 3209] []) .size) (.composite (.composite (.prime (.exponent 6 (.palette 3 3 [137, 168, 229, 412, 2330] []) .size) (.prime (.exponent 6 (.palette 3 3 [136, 163, 215, 370, 1740] []) .size) (.composite (.composite (.prime (.exponent 6 (.composite (.prime (.palette 3 3 [157, 203, 325, 1278] [2322361273]) (.prime (.palette 3 3 [156, 196, 301, 1020] [2359462871]) (.composite (.composite (.prime (.palette 3 3 [153, 187, 272, 767] [691019777]) (.composite (.prime (.palette 3 3 [151, 180, 246, 600] [539594901]) (.composite (.composite (.prime (.palette 3 3 [148, 171, 223, 483] [695996647]) (.composite (.composite (.composite (.prime (.palette 3 3 [145, 164, 207, 402] [2028363439]) (.composite (.prime (.palette 3 3 [144, 161, 197, 358] [1826693283]) (.prime (.palette 3 3 [143, 157, 190, 320] [601395161]) (.composite (.prime (.palette 3 3 [141, 155, 181, 259] [418564269]) .ratio)))))))))))))))))))) .size) (.composite (.prime (.exponent 6 (.palette 3 3 [132, 153, 192, 292, 962] []) .size) (.prime (.exponent 6 (.composite (.composite (.prime (.palette 3 3 [149, 182, 261, 704] [2627056683]) (.composite (.prime (.palette 3 3 [148, 175, 235, 551] [572271879]) (.composite (.composite (.prime (.palette 3 3 [145, 166, 213, 444] [54174413]) (.composite (.composite (.composite (.prime (.palette 3 3 [142, 159, 198, 369] [792154981]) (.composite (.prime (.palette 3 3 [140, 156, 189, 328] [1341781857]) (.prime (.palette 3 3 [140, 153, 182, 293] [2196200819]) .ratio))))))))))))))) .size) (.composite (.composite (.prime (.exponent 6 (.composite (.prime (.palette 3 3 [145, 170, 226, 509] [1527112273]) (.composite (.composite (.prime (.palette 3 3 [142, 162, 205, 410] [2460955131]) (.composite (.composite (.composite (.prime (.palette 3 3 [139, 155, 191, 341] [1574253347]) (.composite (.prime (.palette 3 3 [138, 152, 181, 303] [2197114759]) (.prime (.palette 3 3 [137, 149, 175, 271] [2070464453]) .ratio)))))))))))) .size) (.composite (.prime (.exponent 6 (.palette 3 3 [128, 140, 159, 200, 390] []) .size) (.composite (.composite (.prime (.exponent 6 (.palette 3 3 [126, 135, 149, 180, 303] []) .size) (.composite (.composite (.composite (.prime (.exponent 6 (.palette 3 3 [124, 131, 142, 164, 247] []) .size) .ratio))))))))))))))))))))))))) .size) (.composite (.composite (.prime (.exponent 5 (.palette 3 3 [117, 134, 163, 220, 388, 2066] []) .size) (.composite (.composite (.prime (.exponent 5 (.prime (.exponent 6 (.palette 3 3 [130, 154, 199, 330, 1386] []) .size) (.composite (.composite (.prime (.exponent 6 (.composite (.prime (.palette 3 3 [148, 188, 290, 1018] [2358920309]) (.prime (.exponent 7 (.palette 3 3 [147, 181, 268, 812] [147384487643]) .size) (.composite (.composite (.prime (.palette 3 3 [144, 174, 243, 611] [2430301341]) (.composite (.prime (.palette 3 3 [142, 167, 219, 478] [2423918433]) (.composite (.composite (.prime (.palette 3 3 [140, 158, 199, 385] [917940651]) (.composite (.composite (.composite (.prime (.palette 3 3 [137, 152, 185, 320] [1979317587]) (.composite (.prime (.palette 3 3 [136, 149, 176, 285] [1870594039]) .ratio))))))))))))))))) .size) (.composite (.prime (.exponent 6 (.palette 3 3 [126, 145, 178, 261, 766] []) .size) (.prime (.exponent 6 (.composite (.composite (.prime (.palette 3 3 [141, 169, 233, 561] [2646547039]) (.composite (.prime (.palette 3 3 [139, 162, 210, 439] [2117298507]) (.composite (.composite (.prime (.palette 3 3 [137, 154, 190, 353] [1749785529]) (.composite (.composite (.composite (.prime (.palette 3 3 [134, 148, 177, 294] [2258553073]) .ratio)))))))))))) .size) (.composite (.composite (.prime (.exponent 6 (.composite (.prime (.palette 3 3 [137, 158, 202, 405] [1864097709]) (.composite (.composite (.prime (.palette 3 3 [134, 150, 183, 326] [1373930223]) (.composite (.composite (.composite (.prime (.palette 3 3 [131, 144, 170, 271] [777541751]) .ratio))))))))) .size) (.composite (.prime (.exponent 6 (.palette 3 3 [122, 133, 147, 179, 311] []) .size) .ratio)))))))))))) .size) (.prime (.exponent 5 (.palette 3 3 [114, 127, 147, 186, 285, 985] []) .size) (.composite (.composite (.prime (.exponent 5 (.composite (.prime (.exponent 6 (.palette 3 3 [123, 140, 170, 245, 675] []) .size) (.prime (.exponent 6 (.composite (.composite (.prime (.palette 3 3 [137, 162, 218, 494] [4356490301, 1733381303]) (.composite (.prime (.palette 3 3 [135, 155, 197, 386] [1278371713, 3835115139]) (.composite (.composite (.prime (.exponent 7 (.palette 3 3 [133, 147, 179, 311] []) .size) .ratio)))))))) .size) (.composite (.composite (.prime (.exponent 6 (.composite (.prime (.palette 3 3 [132, 151, 189, 357] [3861142631, 11583427893]) (.composite (.composite (.prime (.palette 3 3 [130, 144, 172, 287] [2361547757, 7084643271]) .ratio))))) .size) .ratio)))))) .size) (.composite (.prime (.exponent 5 (.palette 3 3 [111, 121, 135, 159, 212, 466] []) .size) (.prime (.exponent 5 (.composite (.composite (.prime (.exponent 6 (.composite (.prime (.palette 3 3 [130, 147, 181, 327] [5380591949, 2805199847]) .ratio)) .size) .ratio))) .size) .ratio))))))))))))))) (.exponent 4 (.composite (.prime (.exponent 5 (.palette 3 3 [63, 66, 68, 70, 72, 74] []) .size) .size)) .size)) _ (by decide) (by decide) (by decide)

theorem node4282 : (⟨[⟨3,3,true⟩,⟨7,1,true⟩,⟨29,1,true⟩,⟨31,1,true⟩,⟨37,1,false⟩],39,7⟩ : Box).ClosedBelow (10^21) :=
  sound (cuts := [(⟨[⟨3,3,true⟩,⟨7,1,true⟩,⟨29,1,true⟩,⟨31,1,true⟩,⟨37,1,true⟩,⟨43,1,false⟩],45,6⟩ : Box)]) (List.forall_mem_cons.mpr ⟨node4280,(by simp)⟩) (.exponent 4 (.composite (.prime (.exponent 5 (.palette 3 3 [125, 155, 209, 330, 783, 10063] []) (.exponent 5 (.prime (.palette 3 3 [73, 82, 95, 122, 245] [3188532637, 2861060311]) (.composite (.prime (.exponent 6 (.composite (.composite (.prime (.palette 3 3 [78, 86, 102, 157] [14194589703]) (.composite (.composite (.prime (.palette 3 3 [76, 82, 91, 117] [51841935401]) (.palette 3 3 [72, 75, 78, 83, 95] [1405043059]))))))) .size) (.composite (.composite (.prime (.palette 3 3 [70, 74, 79, 86, 104] [1132164547, 44224841]) .size)))))) .size)) (.prime (.cut 0) (.composite (.prime (.exponent 5 (.composite (.composite (.prime (.exponent 6 (.palette 3 3 [144, 181, 260, 514, 3729] []) .size) (.composite (.composite (.prime (.exponent 6 (.palette 3 3 [141, 175, 241, 444, 2707] []) .size) (.prime (.exponent 6 (.palette 3 3 [140, 169, 226, 399, 2022] []) .size) (.composite (.composite (.prime (.exponent 6 (.composite (.prime (.palette 3 3 [163, 213, 351, 1486] [1283737047]) (.prime (.palette 3 3 [162, 206, 324, 1185] [1248566169]) (.composite (.composite (.prime (.exponent 7 (.palette 3 3 [159, 197, 294, 892] [103939737103]) .size) (.composite (.prime (.palette 3 3 [157, 189, 265, 697] [1888753339]) (.composite (.composite (.prime (.palette 3 3 [154, 180, 240, 562] [667338633]) (.composite (.composite (.composite (.prime (.exponent 7 (.palette 3 3 [151, 172, 223, 467] []) .size) (.composite (.prime (.palette 3 3 [149, 169, 213, 416] [1258724237]) (.prime (.palette 3 3 [148, 166, 205, 372] [1563108279]) (.composite (.prime (.palette 3 3 [147, 163, 195, 301] [1742073891]) (.prime (.palette 3 3 [146, 160, 179, 246] [875036293]) (.composite (.prime (.palette 3 3 [145, 152, 163, 196] [1668307249]) .ratio))))))))))))))))))))))) .size) (.composite (.prime (.exponent 6 (.palette 3 3 [136, 159, 202, 315, 1118] []) .size) (.prime (.exponent 6 (.palette 3 3 [135, 155, 191, 281, 819] []) .size) (.composite (.composite (.prime (.exponent 6 (.composite (.prime (.palette 3 3 [150, 179, 244, 591] [2051066047]) (.composite (.composite (.prime (.palette 3 3 [148, 170, 221, 477] [2080681909]) (.composite (.composite (.composite (.prime (.palette 3 3 [144, 163, 206, 396] [1446949133]) (.composite (.prime (.palette 3 3 [143, 160, 196, 353] [1069101801]) (.prime (.palette 3 3 [142, 157, 188, 315] [2112189067]) (.composite (.prime (.palette 3 3 [141, 154, 180, 255] [101447943]) (.prime (.palette 3 3 [140, 151, 165, 209] [1835989889]) .ratio))))))))))))))) .size) (.composite (.prime (.exponent 6 (.palette 3 3 [132, 146, 167, 216, 454] []) .size) (.composite (.composite (.prime (.exponent 6 (.palette 3 3 [130, 140, 157, 194, 352] []) .size) (.composite (.composite (.composite (.prime (.exponent 6 (.palette 3 3 [128, 136, 149, 177, 287] []) .size) (.composite (.prime (.exponent 6 (.palette 3 3 [127, 134, 144, 167, 246] []) .size) .ratio))))))))))))))))))))))))))) (.exponent 5 (.palette 3 3 [64, 67, 69, 72, 75, 79] []) .size)) (.composite (.composite (.prime (.exponent 5 (.palette 3 3 [120, 138, 169, 231, 418, 2401] []) .size) (.composite (.composite (.prime (.exponent 5 (.prime (.exponent 6 (.palette 3 3 [134, 160, 210, 356, 1611] []) .size) (.composite (.composite (.prime (.exponent 6 (.composite (.prime (.palette 3 3 [154, 198, 313, 1184] [780460251]) (.prime (.exponent 7 (.palette 3 3 [153, 191, 289, 944] []) .size) (.composite (.composite (.prime (.palette 3 3 [150, 183, 262, 710] [2342626099]) (.composite (.prime (.palette 3 3 [148, 175, 236, 556] [1145818287]) (.composite (.composite (.prime (.exponent 7 (.palette 3 3 [145, 167, 214, 448] []) .size) (.composite (.composite (.composite (.prime (.palette 3 3 [142, 160, 199, 372] [1935190493]) (.composite (.prime (.palette 3 3 [141, 156, 190, 331] [1334585721]) (.prime (.palette 3 3 [140, 153, 183, 296] [2079355707]) (.composite (.prime (.palette 3 3 [139, 151, 174, 240] [1333936503]) .ratio)))))))))))))))))))) .size) (.composite (.prime (.exponent 6 (.palette 3 3 [130, 151, 187, 281, 891] []) .size) (.prime (.exponent 6 (.palette 3 3 [129, 147, 177, 251, 652] []) .size) (.composite (.composite (.prime (.exponent 6 (.composite (.prime (.palette 3 3 [142, 166, 218, 471] [979650851]) (.composite (.composite (.prime (.palette 3 3 [139, 158, 197, 379] [1857988097]) (.composite (.composite (.composite (.prime (.palette 3 3 [136, 151, 183, 316] [677796089]) (.composite (.prime (.palette 3 3 [135, 148, 175, 281] [1421487333]) (.prime (.palette 3 3 [134, 145, 168, 251] [1091656511]) .ratio)))))))))))) .size) (.composite (.prime (.exponent 6 (.palette 3 3 [126, 138, 155, 193, 361] []) .size) (.composite (.composite (.prime (.exponent 6 (.palette 3 3 [124, 132, 145, 173, 280] []) .size) (.composite (.composite (.composite (.prime (.exponent 6 (.palette 3 3 [122, 128, 138, 158, 229] []) .size) .ratio))))))))))))))))))) .size) (.prime (.exponent 5 (.palette 3 3 [117, 131, 153, 195, 308, 1145] []) .size) (.composite (.composite (.prime (.exponent 5 (.composite (.prime (.exponent 6 (.palette 3 3 [127, 146, 179, 264, 784] []) .size) (.prime (.exponent 6 (.palette 3 3 [126, 142, 170, 236, 574] []) .size) (.composite (.composite (.prime (.exponent 6 (.composite (.prime (.exponent 7 (.palette 3 3 [137, 159, 204, 415] []) .size) (.composite (.composite (.prime (.palette 3 3 [135, 151, 185, 334] [8465617123, 4228723369]) (.composite (.composite (.composite (.prime (.palette 3 3 [132, 145, 172, 278] [2748175051, 8244525153]) (.composite (.prime (.palette 3 3 [131, 142, 164, 247] [5992703247, 7394045741]) .ratio))))))))))) .size) (.composite (.prime (.exponent 6 (.palette 3 3 [123, 133, 149, 181, 318] []) .size) (.composite (.composite (.prime (.exponent 6 (.palette 3 3 [121, 128, 139, 162, 247] []) .size) .ratio))))))))))) .size) (.composite (.prime (.exponent 5 (.palette 3 3 [114, 125, 140, 167, 229, 542] []) .size) (.prime (.exponent 5 (.palette 3 3 [113, 122, 135, 155, 196, 381] []) .size) (.composite (.composite (.prime (.exponent 5 (.composite (.prime (.exponent 6 (.palette 3 3 [119, 128, 141, 166, 270] []) .size) .ratio)) .size) .ratio))))))))))))))))))))) (.exponent 4 (.palette 3 3 [63, 68, 75, 84, 99, 128, 271] []) .size)) _ (by decide) (by decide) (by decide)

theorem node4283 : (⟨[⟨3,3,true⟩,⟨7,1,true⟩,⟨29,1,true⟩,⟨37,1,false⟩],39,8⟩ : Box).ClosedBelow (10^21) :=
  sound (cuts := []) (by simp) (.exponent 3 (.composite (.prime (.exponent 4 (.palette 3 3 [102, 118, 142, 183, 266, 558, 4656] []) (.exponent 4 (.prime (.exponent 5 (.composite (.prime (.exponent 6 (.palette 3 3 [67, 72, 77, 87, 113] [47321023303]) .size) (.composite (.composite (.prime (.palette 3 3 [66, 68, 70, 73, 75] [4363379799, 3871400197]) .size))))) .size) .size) .size)) (.prime (.exponent 4 (.composite (.prime (.exponent 5 (.composite (.composite (.prime (.exponent 6 (.palette 3 3 [135, 167, 233, 436, 2688] []) .size) (.composite (.composite (.prime (.exponent 6 (.palette 3 3 [132, 161, 216, 377, 1952] []) .size) (.prime (.exponent 6 (.composite (.composite (.prime (.palette 3 3 [156, 203, 339, 1458] [2396292289]) (.composite (.prime (.palette 3 3 [154, 197, 312, 1176] [2037025253]) (.prime (.palette 3 3 [152, 190, 289, 938] [1835802731]) (.composite (.composite (.prime (.palette 3 3 [150, 182, 261, 706] [1427635597]) (.composite (.prime (.palette 3 3 [148, 175, 236, 552] [879231761]) (.composite (.composite (.prime (.palette 3 3 [145, 166, 214, 445] [998865467]) (.composite (.composite (.composite (.prime (.palette 3 3 [142, 159, 199, 370] [13646179]) (.composite (.prime (.palette 3 3 [141, 156, 189, 329] [118206663]) .ratio)))))))))))))))))))) .size) (.composite (.composite (.prime (.exponent 6 (.composite (.prime (.palette 3 3 [150, 191, 298, 1071] [2525401499]) (.prime (.palette 3 3 [149, 184, 275, 854] [2216983573]) (.composite (.composite (.prime (.palette 3 3 [146, 177, 249, 643] [943307251]) (.composite (.prime (.palette 3 3 [144, 170, 225, 503] [1669335663]) (.composite (.composite (.prime (.palette 3 3 [142, 161, 204, 405] [641096261]) (.composite (.composite (.composite (.prime (.palette 3 3 [139, 154, 189, 337] [1848489757]) (.composite (.prime (.palette 3 3 [137, 151, 180, 300] [1141286329]) .ratio))))))))))))))))) .size) (.composite (.prime (.exponent 6 (.palette 3 3 [128, 147, 181, 267, 806] []) .size) (.prime (.exponent 6 (.palette 3 3 [127, 143, 172, 239, 590] []) .size) (.composite (.composite (.prime (.exponent 6 (.composite (.prime (.palette 3 3 [138, 161, 207, 426] [2477718499]) (.composite (.composite (.prime (.palette 3 3 [136, 152, 188, 343] [1579660353]) .ratio))))) .size) (.composite (.prime (.exponent 6 (.palette 3 3 [124, 134, 150, 183, 327] []) .size) .ratio)))))))))))))))))) .size) (.composite (.composite (.prime (.exponent 5 (.palette 3 3 [113, 129, 156, 207, 355, 1731] []) .size) (.composite (.composite (.prime (.exponent 5 (.prime (.exponent 6 (.composite (.composite (.prime (.palette 3 3 [147, 188, 302, 1161] [3010911837]) (.composite (.prime (.exponent 7 (.palette 3 3 [145, 183, 278, 937] []) .size) (.prime (.palette 3 3 [144, 176, 258, 747] [1990929823]) (.composite (.composite (.prime (.palette 3 3 [141, 169, 233, 562] [1755739001]) (.composite (.prime (.palette 3 3 [139, 162, 210, 440] [1431324013]) (.composite (.composite (.prime (.palette 3 3 [137, 154, 191, 354] [1223012911]) .ratio)))))))))))))) .size) (.composite (.composite (.prime (.exponent 6 (.composite (.prime (.palette 3 3 [142, 177, 266, 853] [1308772367]) (.prime (.palette 3 3 [141, 171, 246, 680] [2469059809]) (.composite (.composite (.prime (.palette 3 3 [138, 164, 222, 512] [2465752583]) (.composite (.prime (.palette 3 3 [136, 157, 201, 400] [3179778579]) .ratio)))))))) .size) (.composite (.prime (.exponent 6 (.palette 3 3 [122, 139, 168, 239, 642] []) .size) (.prime (.exponent 6 (.palette 3 3 [121, 135, 159, 213, 470] []) .size) (.composite (.composite (.prime (.exponent 6 .ratio .size) .ratio)))))))))) .size) (.prime (.exponent 5 (.composite (.composite (.prime (.exponent 6 (.composite (.prime (.palette 3 3 [140, 175, 261, 825] [5608976691, 5548286873]) (.prime (.palette 3 3 [140, 169, 242, 658] [3601282557, 10803847671]) (.composite (.composite (.prime (.palette 3 3 [137, 162, 219, 495] [1043485259, 3130455777]) (.composite (.prime (.palette 3 3 [135, 156, 197, 387] [4526265767, 2300154101]) .ratio)))))))) .size) (.composite (.prime (.exponent 6 (.palette 3 3 [121, 138, 166, 235, 621] []) .size) (.prime (.exponent 6 (.palette 3 3 [120, 134, 157, 210, 454] []) .size) .ratio)))))) .size) (.composite (.composite (.prime (.exponent 5 (.composite (.prime (.exponent 6 (.palette 3 3 [119, 134, 161, 224, 565] []) .size) (.prime (.exponent 6 (.palette 3 3 [118, 131, 152, 200, 414] []) .size) .ratio))) .size) (.composite (.prime (.exponent 5 (.palette 3 3 [108, 117, 129, 149, 194, 390] []) .size) .ratio)))))))))))))) .size) (.composite (.prime (.exponent 4 (.composite (.composite (.prime (.exponent 5 (.palette 3 3 [112, 127, 153, 201, 340, 1583] []) .size) (.composite (.composite (.prime (.exponent 5 (.palette 3 3 [110, 123, 144, 182, 289, 1062] []) .size) (.prime (.exponent 5 (.composite (.composite (.prime (.exponent 6 (.composite (.prime (.palette 3 3 [137, 170, 250, 755] [363931837]) (.prime (.palette 3 3 [136, 164, 231, 602] [2488897299]) (.composite (.composite (.prime (.palette 3 3 [134, 157, 209, 453] [2144120613]) .ratio)))))) .size) (.composite (.prime (.exponent 6 (.palette 3 3 [119, 134, 161, 224, 568] []) .size) (.prime (.exponent 6 (.palette 3 3 [118, 131, 153, 200, 416] []) .size) .ratio)))))) .size) (.composite (.composite (.prime (.exponent 5 (.composite (.prime (.exponent 6 (.palette 3 3 [117, 131, 156, 214, 517] []) .size) (.prime (.exponent 6 .ratio .size) .ratio))) .size) .ratio)))))))))) .size) (.composite (.composite (.prime (.exponent 4 (.palette 3 3 [98, 107, 120, 140, 175, 272, 942] []) .size) (.composite (.composite (.prime (.exponent 4 (.prime (.exponent 5 (.composite (.composite (.prime (.exponent 6 (.composite (.prime (.palette 3 3 [130, 158, 223, 601] [4669292521]) (.prime (.palette 3 3 [129, 152, 206, 480] [2434521767]) .ratio))) .size) (.composite (.prime (.exponent 6 (.palette 3 3 [114, 127, 149, 200, 452] []) .size) .ratio))))) .size) (.composite (.composite (.prime (.exponent 5 (.composite (.prime (.exponent 6 .ratio .size) .ratio)) .size) .ratio)))) .size) (.prime (.exponent 4 .ratio .size) .ratio)))))))))))) (.exponent 3 (.palette 3 3 [58, 61, 65, 69, 74, 80, 91, 125] []) .size)) _ (by decide) (by decide) (by decide)

theorem node4284 : (⟨[⟨3,3,true⟩,⟨7,1,true⟩,⟨29,1,true⟩],31,9⟩ : Box).ClosedBelow (10^21) :=
  sound (cuts := [(⟨[⟨3,3,true⟩,⟨7,1,true⟩,⟨29,1,true⟩,⟨31,1,true⟩,⟨37,1,false⟩],39,7⟩ : Box),(⟨[⟨3,3,true⟩,⟨7,1,true⟩,⟨29,1,true⟩,⟨31,1,true⟩,⟨43,1,false⟩],45,7⟩ : Box),(⟨[⟨3,3,true⟩,⟨7,1,true⟩,⟨29,1,true⟩,⟨37,1,false⟩],39,8⟩ : Box)]) (List.forall_mem_cons.mpr ⟨node4282,(List.forall_mem_cons.mpr ⟨node4281,(List.forall_mem_cons.mpr ⟨node4283,(by simp)⟩)⟩)⟩) (.prime (.exponent 3 (.composite (.composite (.prime (.cut 0) (.composite (.prime (.exponent 4 (.palette 3 3 [105, 122, 148, 191, 283, 610, 5557] []) (.exponent 4 (.prime (.exponent 5 (.composite (.prime (.exponent 6 (.palette 3 3 [70, 75, 82, 95, 135] [49593266781]) .size) (.composite (.composite (.prime (.palette 3 3 [68, 71, 75, 79, 89] [3674056973, 3259022119]) .size))))) .size) (.composite (.prime (.exponent 5 (.composite (.composite (.prime (.palette 3 3 [67, 69, 73, 76, 82] [128663811]) .size))) .size) .size))) .size)) (.prime (.cut 1) (.composite (.prime (.exponent 4 (.composite (.composite (.prime (.exponent 5 (.palette 3 3 [115, 131, 160, 213, 371, 1890] []) .size) (.composite (.composite (.prime (.exponent 5 (.palette 3 3 [113, 128, 150, 194, 316, 1268] []) .size) (.prime (.exponent 5 (.palette 3 3 [112, 125, 144, 180, 273, 901] []) .size) (.composite (.composite (.prime (.exponent 5 (.composite (.prime (.exponent 6 (.palette 3 3 [121, 137, 165, 234, 617] []) .size) (.prime (.exponent 6 (.composite (.composite (.prime (.palette 3 3 [134, 157, 209, 452] [3712746707]) (.composite (.prime (.palette 3 3 [132, 151, 189, 353] [3881475791]) .ratio))))) .size) (.composite (.composite (.prime (.exponent 6 (.composite (.prime (.palette 3 3 [129, 147, 181, 326] [4078863817]) .ratio)) .size) .ratio)))))) .size) (.composite (.prime (.exponent 5 (.palette 3 3 [109, 119, 132, 154, 203, 426] []) .size) (.prime (.exponent 5 .ratio .size) .ratio))))))))))))) .size) (.composite (.composite (.prime (.exponent 4 (.palette 3 3 [101, 111, 125, 146, 186, 298, 1124] []) .size) (.composite (.composite (.prime (.exponent 4 (.prime (.exponent 5 (.palette 3 3 [108, 119, 136, 167, 244, 718] []) .size) (.composite (.composite (.prime (.exponent 5 (.composite (.prime (.exponent 6 (.palette 3 3 [115, 130, 153, 209, 492] []) .size) (.prime (.exponent 6 (.composite (.composite (.prime (.palette 3 3 [126, 145, 186, 360] [4756713831]) .ratio))) .size) .ratio))) .size) (.composite (.prime (.exponent 5 (.palette 3 3 [105, 113, 124, 143, 181, 339] []) .size) .ratio)))))) .size) (.prime (.exponent 4 (.palette 3 3 [99, 106, 115, 129, 152, 205, 476] []) .size) .ratio))))))))))))))) (.exponent 3 (.composite (.composite (.prime (.exponent 4 (.composite (.prime (.exponent 5 (.palette 3 3 [70, 78, 88, 105, 140, 324] []) .size) (.prime (.exponent 5 (.composite (.prime (.exponent 6 (.palette 3 3 [76, 83, 93, 115, 198] []) .size) (.composite (.composite (.prime (.exponent 6 (.palette 3 3 [74, 78, 85, 96, 131] []) .size) (.composite (.composite (.prime (.exponent 6 (.palette 3 3 [72, 75, 79, 83, 95] []) .size) .size)))))))) .size) (.composite (.prime (.exponent 5 (.palette 3 3 [69, 72, 76, 83, 92, 120] []) .size) .size))))) .size) (.composite (.prime (.exponent 4 (.palette 3 3 [64, 68, 74, 81, 90, 109, 179] []) .size) (.prime (.exponent 4 (.composite (.prime (.exponent 5 (.palette 3 3 [67, 70, 74, 78, 85, 103] []) .size) .size)) .size) .size)))))) .size)) (.composite (.composite (.prime (.cut 2) (.composite (.prime (.exponent 3 (.palette 3 3 [90, 100, 114, 132, 162, 226, 415, 2426] []) .size) (.prime (.exponent 3 (.composite (.prime (.exponent 4 (.composite (.composite (.prime (.exponent 5 (.palette 3 3 [109, 123, 147, 191, 315, 1362] []) .size) (.composite (.composite (.prime (.exponent 5 (.palette 3 3 [107, 120, 139, 174, 268, 914] []) .size) (.prime (.exponent 5 (.composite (.composite (.prime (.exponent 6 (.composite (.prime (.palette 3 3 [132, 162, 232, 649] [3812077683]) (.prime (.palette 3 3 [131, 156, 214, 518] [3642583741]) .ratio))) .size) (.composite (.prime (.exponent 6 (.palette 3 3 [115, 129, 153, 208, 489] []) .size) .ratio))))) .size) (.composite (.composite (.prime (.exponent 5 (.composite (.prime (.exponent 6 (.palette 3 3 [113, 126, 148, 199, 445] []) .size) .ratio)) .size) .ratio)))))))))) .size) (.composite (.composite (.prime (.exponent 4 (.palette 3 3 [96, 105, 117, 134, 167, 253, 810] []) .size) (.composite (.composite (.prime (.exponent 4 (.prime (.exponent 5 (.composite (.composite (.prime (.exponent 6 (.composite (.prime (.palette 3 3 [125, 150, 207, 517] [4042863239]) .ratio)) .size) .ratio))) .size) .ratio) .size) .ratio)))))))) .size) (.composite (.prime (.exponent 3 (.composite (.composite (.prime (.exponent 4 (.palette 3 3 [95, 103, 115, 132, 162, 242, 741] []) .size) (.composite (.composite (.prime (.exponent 4 (.palette 3 3 [94, 101, 109, 122, 145, 198, 473] []) .size) .ratio)))))) .size) .ratio))))))))) _ (by decide) (by decide) (by decide)

theorem node4285 : (⟨[⟨3,3,true⟩,⟨7,1,true⟩,⟨31,1,false⟩],33,9⟩ : Box).ClosedBelow (10^21) :=
  sound (cuts := []) (by simp) (.exponent 2 (.composite (.composite (.prime (.exponent 3 (.composite (.prime (.exponent 4 (.palette 4 3 [101, 117, 140, 180, 261, 540, 4356] []) (.exponent 4 (.prime (.exponent 5 (.composite (.prime (.palette 4 3 [67, 71, 75, 84, 106] [6927630893, 6032909959, 4243468091, 3348747157, 1559305289]) .size)) .size) .size) .size)) (.prime (.exponent 4 (.composite (.prime (.exponent 5 (.composite (.composite (.prime (.exponent 6 (.palette 4 3 [133, 164, 228, 422, 2515] []) .size) (.composite (.composite (.prime (.exponent 6 (.prime (.palette 4 3 [158, 211, 365, 1826] [1094367563]) (.composite (.composite (.prime (.palette 4 3 [155, 201, 333, 1410] [1977643829]) (.composite (.prime (.palette 4 3 [152, 195, 307, 1138] [2599307433]) (.prime (.palette 4 3 [151, 188, 284, 908] [1102101991]) (.composite (.composite (.prime (.palette 4 3 [148, 180, 257, 683] [2301410417]) (.composite (.prime (.palette 4 3 [146, 173, 232, 534] [1398382021]) (.composite (.composite (.prime (.palette 4 3 [144, 164, 210, 430] [473053687]) (.composite (.composite (.composite (.prime (.palette 4 3 [141, 158, 195, 358] [2184998719]) .ratio))))))))))))))))))) .size) (.prime (.exponent 6 (.palette 4 3 [130, 153, 198, 328, 1363] []) .size) (.composite (.composite (.prime (.exponent 6 (.composite (.prime (.palette 4 3 [148, 187, 288, 1002] [7672822747, 4390515601]) (.prime (.palette 4 3 [146, 180, 266, 799] [8866084309, 7970300287]) (.composite (.composite (.prime (.palette 4 3 [144, 173, 241, 601] [5952640563, 8543945369]) (.composite (.prime (.palette 4 3 [142, 166, 218, 470] [5665766319, 7683322637]) (.composite (.composite (.prime (.palette 4 3 [139, 158, 197, 379] [888444933, 2665334799]) .ratio))))))))))) .size) (.composite (.prime (.exponent 6 (.palette 4 3 [126, 144, 177, 259, 754] []) .size) (.prime (.exponent 6 (.palette 4 3 [125, 141, 168, 231, 552] []) .size) (.composite (.composite (.prime (.exponent 6 (.composite (.prime (.palette 4 3 [136, 157, 200, 399] [10831834147, 10580264041]) .ratio)) .size) .ratio)))))))))))))))) .size) (.composite (.composite (.prime (.exponent 5 (.palette 4 3 [112, 127, 153, 203, 343, 1619] []) .size) (.composite (.composite (.prime (.exponent 5 (.prime (.exponent 6 (.palette 4 3 [124, 145, 184, 292, 1086] []) .size) (.composite (.composite (.prime (.exponent 6 (.composite (.prime (.palette 4 3 [139, 173, 257, 798] [9664188751, 5707625453]) (.prime (.palette 4 3 [138, 167, 238, 637] [8601986977, 2521020131]) (.composite (.composite (.prime (.palette 4 3 [136, 160, 215, 479] [10306640199, 7634979797]) .ratio)))))) .size) (.composite (.prime (.exponent 6 (.palette 4 3 [120, 136, 164, 231, 601] []) .size) (.prime (.exponent 6 (.palette 4 3 [120, 133, 156, 206, 440] []) .size) .ratio))))))) .size) (.prime (.exponent 5 (.palette 4 3 [109, 121, 138, 171, 253, 772] []) .size) (.composite (.composite (.prime (.exponent 5 (.composite (.prime (.exponent 6 (.prime (.palette 4 3 [132, 157, 217, 529] [4357834919]) (.composite (.composite (.prime (.palette 4 3 [129, 150, 196, 398] [2376282033]) .ratio)))) .size) .ratio)) .size) .ratio)))))))))))) .size) (.composite (.prime (.exponent 4 (.composite (.composite (.prime (.exponent 5 (.palette 4 3 [110, 125, 150, 197, 328, 1481] []) .size) (.composite (.composite (.prime (.exponent 5 (.prime (.exponent 6 (.palette 4 3 [122, 142, 178, 280, 994] []) .size) (.composite (.composite (.prime (.exponent 6 (.composite (.prime (.palette 4 3 [136, 168, 246, 730] [1348553057]) (.prime (.palette 4 3 [135, 162, 227, 582] [1833560239]) (.composite (.composite (.prime (.palette 4 3 [133, 155, 206, 438] [3945090793]) .ratio)))))) .size) (.composite (.prime (.exponent 6 (.palette 4 3 [118, 133, 159, 221, 549] []) .size) .ratio)))))) .size) (.prime (.exponent 5 (.palette 4 3 [108, 119, 135, 166, 242, 706] []) .size) (.composite (.composite (.prime (.exponent 5 (.composite (.prime (.exponent 6 (.palette 4 3 [115, 129, 152, 207, 484] []) .size) .ratio)) .size) .ratio)))))))))) .size) (.composite (.composite (.prime (.exponent 4 (.palette 4 3 [98, 106, 119, 137, 171, 263, 881] []) .size) (.composite (.composite (.prime (.exponent 4 (.prime (.exponent 5 (.palette 4 3 [104, 113, 128, 154, 216, 562] []) .size) .ratio) .size) .ratio))))))))))) (.exponent 3 (.palette 4 3 [57, 60, 64, 68, 72, 78, 88, 117] []) .size)) (.composite (.prime (.exponent 3 (.palette 4 3 [89, 99, 112, 131, 160, 221, 401, 2270] []) .size) (.prime (.exponent 3 (.composite (.prime (.exponent 4 (.composite (.composite (.prime (.exponent 5 (.palette 4 3 [108, 121, 145, 187, 305, 1274] []) .size) (.composite (.composite (.prime (.exponent 5 (.prime (.exponent 6 (.palette 4 3 [118, 136, 170, 259, 855] []) .size) (.composite (.composite (.prime (.exponent 6 (.composite (.prime (.exponent 7 (.palette 4 3 [131, 160, 228, 628] []) .size) (.prime (.palette 4 3 [130, 154, 211, 501] [328872801]) .ratio))) .size) (.composite (.prime (.exponent 6 (.palette 4 3 [115, 128, 151, 205, 473] []) .size) .ratio)))))) .size) (.prime (.exponent 5 (.palette 4 3 [105, 115, 130, 158, 224, 608] []) .size) .ratio))))))) .size) (.composite (.composite (.prime (.exponent 4 (.palette 4 3 [95, 104, 115, 132, 163, 244, 758] []) .size) (.composite (.composite (.prime (.exponent 4 (.prime (.exponent 5 (.palette 4 3 [101, 110, 123, 146, 200, 484] []) .size) .ratio) .size) .ratio)))))))) .size) (.composite (.prime (.exponent 3 (.composite (.composite (.prime (.exponent 4 (.palette 4 3 [94, 102, 113, 129, 158, 234, 693] []) .size) .ratio))) .size) .ratio)))))))) (.exponent 2 (.composite (.composite (.prime (.exponent 3 (.composite (.prime (.exponent 4 (.palette 4 3 [62, 66, 70, 76, 83, 97, 140] []) .size) (.prime (.exponent 4 (.composite (.prime (.exponent 5 (.composite (.composite (.prime (.palette 4 3 [67, 69, 72, 75, 81] [279660399]) .size))) .size) .size)) .size) .size))) .size) (.composite (.prime (.exponent 3 (.palette 4 3 [58, 60, 63, 66, 67, 70, 72, 73] []) .size) .size))))) .size)) _ (by decide) (by decide) (by decide)

theorem node4288 : (⟨[⟨3,3,true⟩,⟨7,1,true⟩,⟨17,1,false⟩],19,9⟩ : Box).ClosedBelow (10^21) :=
  sound (cuts := [(⟨[⟨3,3,true⟩,⟨7,1,true⟩,⟨17,2,true⟩,⟨19,1,true⟩],21,8⟩ : Box),(⟨[⟨3,3,true⟩,⟨7,1,true⟩,⟨17,2,true⟩,⟨23,1,false⟩],25,8⟩ : Box),(⟨[⟨3,3,true⟩,⟨7,1,true⟩,⟨17,2,true⟩],31,9⟩ : Box)]) (List.forall_mem_cons.mpr ⟨node4216,(List.forall_mem_cons.mpr ⟨node4218,(List.forall_mem_cons.mpr ⟨node4217,(by simp)⟩)⟩)⟩) (.exponent 2 (.palette 3 3 [87, 106, 132, 170, 239, 382, 805, 3484, 258402] []) (.exponent 2 (.prime (.exponent 3 (.cut 0) (.exponent 3 (.composite (.prime (.exponent 4 (.palette 3 3 [57, 65, 75, 90, 117, 193, 800] []) .size) (.composite (.composite (.prime (.exponent 4 (.palette 3 3 [56, 61, 68, 78, 95, 135, 347] []) .size) (.prime (.exponent 4 (.composite (.composite (.prime .primitive (.composite (.prime .primitive .size))))) .size) (.composite (.composite (.prime (.exponent 4 (.palette 3 3 [54, 56, 59, 63, 67, 72, 86] []) .size) .size))))))))) .size)) (.composite (.prime (.cut 1) (.composite (.composite (.prime (.exponent 3 (.prime (.exponent 4 (.composite (.composite (.prime (.exponent 5 (.composite (.prime .primitive (.prime .primitive (.composite (.prime .primitive (.composite (.composite (.prime .primitive (.composite (.composite (.prime .primitive (.prime .primitive (.composite (.composite (.prime .primitive (.composite (.prime .primitive (.prime (.exponent 6 (.palette 3 3 [94, 98, 104, 113, 133] []) .size) .size)))))))))))))))))) .size) (.composite (.prime (.exponent 5 (.palette 3 3 [88, 102, 125, 166, 280, 1288] []) .size) (.prime (.exponent 5 (.composite (.prime .primitive (.composite (.composite (.prime .primitive (.composite (.composite (.prime (.exponent 6 (.palette 3 3 [95, 107, 125, 166, 378] []) .size) (.prime (.exponent 6 (.palette 3 3 [95, 103, 117, 149, 283] []) .size) (.composite (.composite (.prime (.exponent 6 (.palette 3 3 [93, 99, 110, 131, 207] []) .size) (.composite (.prime (.exponent 6 (.palette 3 3 [92, 97, 104, 118, 156] []) .size) (.prime (.exponent 6 (.palette 3 3 [91, 95, 99, 105, 114] [11664762137]) .size) .size))))))))))))))) .size) (.composite (.prime (.exponent 5 (.palette 3 3 [86, 96, 108, 131, 184, 477] []) .size) (.composite (.composite (.prime (.exponent 5 (.palette 3 3 [85, 91, 101, 116, 149, 307] []) .size) (.composite (.composite (.prime (.exponent 5 (.palette 3 3 [83, 89, 95, 105, 127, 206] []) .size) (.prime (.exponent 5 (.palette 3 3 [83, 86, 91, 98, 110, 146] []) .size) (.composite (.composite (.prime (.exponent 5 (.palette 3 3 [81, 84, 87, 90, 94, 100] []) .size) .size)))))))))))))))))) (.exponent 4 (.palette 3 3 [48, 51, 53, 56, 59, 63, 68] []) .size)) (.composite (.composite (.prime (.exponent 4 (.composite (.prime (.exponent 5 (.palette 3 3 [86, 99, 119, 157, 256, 1079] []) .size) (.prime (.exponent 5 (.composite (.prime (.exponent 6 (.palette 3 3 [96, 112, 139, 210, 660] []) .size) (.composite (.composite (.prime (.exponent 6 (.palette 3 3 [94, 106, 127, 176, 437] []) .size) (.composite (.composite (.prime (.exponent 6 (.palette 3 3 [92, 102, 118, 152, 317] []) .size) (.prime (.exponent 6 (.composite (.composite (.prime .primitive (.palette 3 3 [91, 97, 107, 126, 191] [2332229583])))) .size) (.composite (.composite (.prime (.exponent 6 (.palette 3 3 [90, 95, 104, 120, 174] []) .size) (.composite (.prime (.exponent 6 (.palette 3 3 [89, 93, 98, 108, 131] []) .size) .size)))))))))))))) .size) (.composite (.prime (.exponent 5 (.palette 3 3 [84, 92, 103, 123, 168, 400] []) .size) (.composite (.composite (.prime (.exponent 5 (.palette 3 3 [82, 88, 97, 110, 137, 257] []) .size) (.composite (.composite (.prime (.exponent 5 (.palette 3 3 [81, 86, 91, 99, 116, 172] []) .size) (.prime (.exponent 5 (.composite (.composite (.prime (.exponent 6 (.palette 3 3 [83, 87, 93, 100, 122] []) .size) .size))) .size) .size)))))))))))) .size) (.composite (.prime (.exponent 4 (.palette 3 3 [76, 84, 94, 109, 134, 199, 596] []) .size) (.prime (.exponent 4 (.composite (.prime (.exponent 5 (.palette 3 3 [82, 89, 99, 117, 156, 344] []) .size) (.composite (.composite (.prime (.exponent 5 (.palette 3 3 [80, 85, 93, 104, 127, 221] []) .size) (.composite (.composite (.prime (.exponent 5 (.palette 3 3 [79, 83, 88, 95, 108, 148] []) .size) (.prime (.exponent 5 (.composite (.composite (.prime (.palette 3 3 [81, 84, 88, 93, 105] [987949113]) .size))) .size) .size))))))))) .size) (.composite (.prime (.exponent 4 (.palette 3 3 [75, 79, 84, 91, 101, 121, 202] []) .size) (.composite (.composite (.prime (.exponent 4 (.palette 3 3 [73, 76, 80, 83, 88, 97, 120] []) .size) .size)))))))))))) (.exponent 3 (.prime (.exponent 4 (.composite (.composite (.prime (.exponent 5 (.palette 3 3 [51, 54, 57, 61, 65, 73] [49272695337, 43768565371, 32760305439]) .size) .size))) .size) .size) .size)) (.cut 2))))))) (.exponent 2 (.palette 3 3 [46, 52, 58, 66, 77, 92, 121, 204, 894] []) .size))) _ (by decide) (by decide) (by decide)

theorem node4289 : (⟨[⟨3,3,true⟩,⟨7,1,true⟩,⟨13,1,false⟩],15,9⟩ : Box).ClosedBelow (10^21) :=
  sound (cuts := [(⟨[⟨3,3,true⟩,⟨7,1,true⟩,⟨13,2,true⟩],21,9⟩ : Box)]) (List.forall_mem_cons.mpr ⟨node4215,(by simp)⟩) (.exponent 2 (.palette 3 3 [90, 111, 143, 194, 285, 496, 1180, 6338, 934223] []) (.exponent 2 (.composite (.prime (.exponent 3 (.palette 3 3 [80, 99, 127, 170, 261, 502, 1757, 71863] []) (.exponent 3 (.prime .primitive (.composite (.prime .primitive (.composite (.composite (.prime .primitive (.prime .primitive (.composite (.composite (.prime .primitive (.composite (.prime (.exponent 4 (.palette 3 3 [59, 62, 66, 70, 74, 82, 102] []) .size) .size)))))))))))) (.exponent 3 (.palette 3 3 [39, 44, 49, 54, 63, 75, 103, 248] []) .size))) (.prime (.exponent 3 (.composite (.prime .primitive (.composite (.composite (.prime (.exponent 4 (.prime .primitive (.composite (.composite (.prime .primitive (.composite (.prime .primitive (.prime .primitive (.composite (.prime .primitive (.composite (.composite (.prime .primitive (.composite (.composite (.prime .primitive (.prime .primitive (.composite (.composite (.prime .primitive (.composite (.prime .primitive (.prime .primitive .size)))))))))))))))))))))) (.exponent 4 (.palette 3 3 [57, 63, 70, 80, 98, 143, 388] []) .size)) (.prime (.exponent 4 (.composite (.composite (.prime .primitive (.composite (.prime .primitive (.prime .primitive (.composite (.prime .primitive (.composite (.composite (.prime .primitive (.composite (.composite (.prime .primitive (.prime .primitive (.composite (.composite (.prime .primitive (.composite (.prime .primitive (.prime .primitive .size))))))))))))))))))))) (.exponent 4 (.composite (.composite (.prime .primitive (.composite (.prime .primitive .size))))) .size)) (.composite (.composite (.prime (.exponent 4 (.palette 3 3 [89, 101, 120, 152, 216, 414, 2817] []) (.exponent 4 (.palette 3 3 [53, 55, 58, 61, 64, 68, 76] []) .size)) (.composite (.prime (.exponent 4 (.palette 3 3 [87, 98, 114, 139, 185, 322, 1556] []) .size) (.prime (.exponent 4 (.composite (.prime .primitive (.composite (.composite (.prime .primitive (.composite (.composite (.prime .primitive (.prime .primitive (.composite (.composite (.prime .primitive (.composite (.prime .primitive .size)))))))))))))) .size) (.composite (.prime (.exponent 4 (.composite (.composite (.prime .primitive (.composite (.composite (.prime .primitive (.prime .primitive (.composite (.composite (.prime .primitive (.composite (.prime (.exponent 5 (.palette 3 3 [88, 92, 96, 101, 107, 119] []) .size) .size)))))))))))) .size) (.composite (.composite (.prime (.exponent 4 (.palette 3 3 [84, 89, 97, 106, 122, 157, 314] []) .size) (.composite (.composite (.prime (.exponent 4 (.prime (.palette 3 3 [87, 92, 99, 109, 129, 201] []) (.composite (.composite (.prime (.exponent 5 (.composite (.prime .primitive .size)) .size) .size)))) .size) (.prime (.palette 3 3 [82, 85, 89, 93, 99, 108, 133] []) .size))))))))))))))))))))) (.exponent 3 (.composite (.prime .primitive (.composite (.composite (.prime .primitive (.prime (.exponent 4 (.composite (.composite (.prime .primitive (.composite (.prime .primitive (.prime .primitive .size)))))) .size) (.composite (.composite (.prime (.exponent 4 (.palette 3 3 [58, 62, 66, 72, 81, 95, 148] []) .size) (.composite (.prime (.exponent 4 (.palette 3 3 [57, 60, 63, 66, 69, 74, 81] []) .size) .size))))))))))) (.exponent 3 (.composite (.prime .primitive .size)) .size))) (.cut 0)))) (.exponent 2 (.palette 3 3 [51, 58, 69, 82, 102, 137, 213, 487, 5527] []) (.exponent 2 (.composite (.prime (.exponent 3 (.palette 4 3 [42, 47, 54, 61, 72, 90, 135, 425] []) .size) (.prime (.exponent 3 (.composite (.prime .primitive (.composite (.composite (.prime (.exponent 4 (.prime .primitive .size) .size) .size))))) .size) .size))) .size)))) _ (by decide) (by decide) (by decide)

theorem node4290 : (⟨[⟨3,3,true⟩,⟨7,2,true⟩,⟨29,1,false⟩],31,9⟩ : Box).ClosedBelow (10^21) :=
  sound (cuts := []) (by simp) (.exponent 2 (.prime (.exponent 3 (.composite (.composite (.prime (.exponent 4 (.composite (.prime (.exponent 5 (.palette 3 3 [90, 105, 128, 172, 296, 1437] []) .size) (.prime (.exponent 5 (.composite (.prime (.exponent 6 (.palette 3 3 [102, 120, 153, 242, 879] []) .size) (.composite (.composite (.prime (.exponent 6 (.palette 3 3 [99, 114, 140, 203, 582] []) .size) (.composite (.composite (.prime (.exponent 6 (.palette 3 3 [97, 110, 129, 175, 422] []) .size) (.prime (.exponent 6 (.palette 2 3 [97, 106, 122, 157, 315] []) .size) (.composite (.composite (.prime (.exponent 6 (.composite (.prime (.palette 2 3 [102, 115, 138, 232] [848768509, 2546305527, 5941379563, 7638916581, 3998705089]) (.prime (.palette 2 3 [101, 111, 128, 185] [9916210643, 2097764729, 286306501, 6293294187, 858919503]) (.palette 3 3 [95, 99, 106, 116, 139] [4960829739])))) .size) (.composite (.prime (.exponent 6 (.palette 3 3 [94, 100, 108, 124, 174] []) .size) (.prime (.exponent 6 (.palette 2 3 [93, 97, 103, 111, 127] []) .size) .size))))))))))))))) .size) (.composite (.prime (.exponent 5 (.palette 3 3 [88, 98, 111, 136, 194, 532] []) .size) (.composite (.composite (.prime (.exponent 5 (.palette 3 3 [86, 93, 104, 121, 158, 343] []) .size) (.composite (.composite (.prime (.exponent 5 (.palette 3 3 [85, 91, 98, 109, 134, 230] []) .size) (.prime (.exponent 5 (.palette 2 3 [84, 88, 94, 102, 116, 163] []) .size) (.composite (.composite (.prime (.exponent 5 (.composite (.prime (.exponent 6 (.palette 3 3 [86, 89, 93, 99, 112] []) .size) .size)) .size) .size))))))))))))))) .size) (.composite (.prime (.exponent 4 (.palette 3 3 [79, 88, 100, 117, 148, 230, 793] []) .size) (.prime (.exponent 4 (.composite (.prime (.exponent 5 (.palette 3 3 [86, 95, 107, 129, 180, 458] []) .size) (.composite (.composite (.prime (.exponent 5 (.palette 3 3 [84, 91, 100, 115, 146, 295] []) .size) (.composite (.composite (.prime (.exponent 5 (.palette 3 3 [83, 88, 94, 104, 125, 198] []) .size) (.prime (.exponent 5 (.palette 2 3 [82, 86, 90, 97, 108, 140] []) .size) .size))))))))) .size) (.composite (.prime (.exponent 4 (.palette 3 3 [78, 83, 89, 98, 111, 140, 270] []) .size) (.composite (.composite (.prime (.exponent 4 (.palette 3 3 [76, 80, 84, 90, 97, 112, 160] []) .size) (.composite (.composite (.prime (.exponent 4 (.palette 3 3 [75, 78, 80, 83, 87, 92, 102] []) .size) .size)))))))))))))) .size) (.composite (.composite (.prime (.exponent 3 (.composite (.prime (.exponent 4 (.palette 3 3 [77, 85, 96, 112, 139, 211, 665] []) .size) (.prime (.exponent 4 (.composite (.prime (.exponent 5 (.palette 3 3 [83, 91, 102, 122, 165, 384] []) .size) (.composite (.composite (.prime (.exponent 5 (.palette 3 3 [82, 87, 96, 108, 134, 247] []) .size) (.composite (.composite (.prime (.exponent 5 (.palette 3 3 [80, 85, 90, 98, 114, 165] []) .size) (.prime (.exponent 5 (.composite (.composite (.prime (.exponent 6 (.palette 2 3 [83, 86, 91, 98, 117] [7535630169, 22606890507, 25962633583, 14247116321, 24314345549]) .size) .size))) .size) .size))))))))) .size) (.composite (.prime (.exponent 4 (.palette 3 3 [76, 81, 86, 94, 105, 128, 226] []) .size) (.composite (.composite (.prime (.exponent 4 (.palette 3 3 [74, 78, 81, 86, 91, 103, 134] []) .size) .size)))))))) .size) (.composite (.prime (.exponent 3 (.palette 3 3 [70, 76, 82, 90, 100, 118, 156, 346] []) .size) (.prime (.exponent 3 (.composite (.prime (.exponent 4 (.palette 3 3 [74, 79, 83, 90, 100, 119, 194] []) .size) (.composite (.composite (.prime (.exponent 4 (.palette 3 3 [73, 76, 79, 82, 87, 95, 115] []) .size) .size))))) .size) (.composite (.prime (.exponent 3 (.palette 3 3 [69, 72, 74, 78, 81, 84, 91, 105] []) .size) .size))))))))) .size) _ (by decide) (by decide) (by decide)

theorem node4291 : (⟨[⟨3,3,true⟩,⟨7,2,true⟩,⟨23,1,false⟩],25,9⟩ : Box).ClosedBelow (10^21) :=
  sound (cuts := []) (by simp) (.exponent 2 (.composite (.composite (.prime (.exponent 3 (.palette 3 3 [76, 86, 99, 119, 153, 228, 474, 3813] []) (.exponent 3 (.prime (.exponent 4 (.composite (.composite (.prime (.exponent 5 (.composite (.prime .primitive (.prime .primitive .size))) .size) (.composite (.prime (.exponent 5 (.palette 3 3 [55, 59, 62, 65, 69, 79] []) .size) .size))))) .size) .size) .size)) (.prime (.exponent 3 (.composite (.composite (.prime (.exponent 4 (.composite (.prime (.exponent 5 (.palette 3 3 [94, 110, 136, 186, 332, 1812] []) .size) (.prime (.exponent 5 (.composite (.prime (.exponent 6 (.palette 3 3 [107, 127, 165, 272, 1109] []) .size) (.composite (.composite (.prime (.exponent 6 (.palette 3 3 [104, 120, 151, 228, 734] []) .size) (.composite (.composite (.prime (.exponent 6 (.palette 3 3 [102, 116, 140, 197, 533] []) .size) (.prime (.exponent 6 (.palette 2 3 [101, 112, 131, 177, 398] []) .size) (.composite (.composite (.prime (.exponent 6 (.palette 3 3 [99, 108, 124, 155, 292] [2167439737]) .size) (.composite (.prime (.exponent 6 (.palette 3 3 [98, 106, 117, 140, 220] []) .size) (.prime (.exponent 6 (.palette 2 3 [98, 103, 111, 125, 161] []) .size) (.composite (.composite (.prime (.exponent 6 (.palette 2 3 [96, 100, 104, 108, 116] [627582181, 1882746543, 4393075267, 5648239629, 167053001]) .size) .size)))))))))))))))))) .size) (.composite (.prime (.exponent 5 (.palette 3 3 [92, 102, 118, 147, 218, 671] []) .size) (.composite (.composite (.prime (.exponent 5 (.palette 3 3 [90, 98, 110, 130, 177, 432] []) .size) (.composite (.composite (.prime (.exponent 5 (.palette 3 3 [88, 95, 104, 118, 151, 290] []) .size) (.prime (.exponent 5 (.palette 2 3 [88, 93, 99, 110, 130, 206] []) .size) (.composite (.composite (.prime (.exponent 5 (.composite (.prime (.exponent 6 (.palette 3 3 [90, 95, 101, 112, 141] []) .size) (.prime (.exponent 6 (.palette 2 3 [89, 92, 96, 100, 103] []) .size) .size))) .size) .size))))))))))))))) .size) (.composite (.prime (.exponent 4 (.palette 3 3 [82, 91, 105, 124, 159, 258, 1001] []) .size) (.prime (.exponent 4 (.composite (.prime (.exponent 5 (.palette 3 3 [89, 99, 113, 140, 202, 578] []) .size) (.composite (.composite (.prime (.exponent 5 (.palette 3 3 [88, 95, 106, 124, 164, 372] []) .size) (.composite (.composite (.prime (.exponent 5 (.palette 3 3 [86, 92, 100, 112, 140, 249] []) .size) (.prime (.exponent 5 (.palette 2 3 [85, 90, 96, 105, 121, 177] []) .size) (.composite (.composite (.prime (.exponent 5 (.composite (.prime (.exponent 6 (.palette 2 3 [87, 91, 96, 104, 121] [100764497, 302293491, 705351479]) .size) .size)) .size) .size)))))))))))) .size) (.composite (.prime (.exponent 4 (.palette 3 3 [80, 86, 93, 104, 120, 157, 340] []) .size) (.composite (.composite (.prime (.exponent 4 (.palette 3 3 [79, 83, 88, 95, 105, 126, 202] []) .size) (.composite (.composite (.prime (.exponent 4 (.palette 3 3 [78, 81, 84, 88, 94, 103, 129] []) .size) .size)))))))))))))) .size) (.composite (.composite (.prime (.exponent 3 (.composite (.prime (.exponent 4 (.palette 3 3 [80, 89, 101, 119, 150, 237, 838] []) .size) (.prime (.exponent 4 (.composite (.prime (.exponent 5 (.palette 3 3 [87, 96, 108, 132, 185, 484] []) .size) (.composite (.composite (.prime (.exponent 5 (.palette 3 3 [85, 92, 102, 117, 150, 311] []) .size) (.composite (.composite (.prime (.exponent 5 (.palette 3 3 [83, 89, 96, 106, 128, 209] []) .size) (.prime (.exponent 5 (.composite (.composite (.prime (.exponent 6 (.palette 3 3 [87, 91, 99, 111, 148] [12762445747]) .size) (.composite (.prime (.exponent 6 (.palette 3 3 [86, 89, 93, 99, 111] []) .size) .size))))) .size) (.composite (.composite (.prime (.exponent 5 (.composite (.prime (.palette 3 3 [84, 87, 90, 95, 101] [250207137]) .size)) .size) .size)))))))))))) .size) (.composite (.prime (.exponent 4 (.palette 3 3 [78, 84, 90, 99, 113, 144, 285] []) .size) (.composite (.composite (.prime (.exponent 4 (.palette 3 3 [77, 81, 85, 91, 99, 115, 169] []) .size) (.composite (.composite (.prime (.exponent 4 (.palette 3 3 [76, 79, 81, 84, 89, 94, 108] []) .size) .size))))))))))) .size) (.composite (.prime (.exponent 3 (.palette 3 3 [72, 78, 85, 94, 106, 127, 176, 437] []) .size) (.prime (.exponent 3 (.composite (.prime (.exponent 4 (.palette 3 3 [77, 82, 87, 96, 108, 133, 245] []) .size) (.composite (.composite (.prime (.exponent 4 (.palette 3 3 [75, 79, 83, 87, 94, 107, 146] []) .size) (.composite (.composite (.prime (.exponent 4 (.palette 3 3 [74, 77, 79, 81, 84, 87, 93] []) .size) .size)))))))) .size) (.composite (.prime (.exponent 3 (.palette 3 3 [71, 74, 77, 81, 86, 91, 102, 133] []) .size) .size)))))))))))) (.exponent 2 (.palette 3 3 [48, 51, 55, 59, 63, 70, 80, 98, 165] []) .size)) _ (by decide) (by decide) (by decide)

theorem node4292 : (⟨[⟨3,3,true⟩,⟨7,3,true⟩],21,10⟩ : Box).ClosedBelow (10^21) :=
  sound (cuts := []) (by simp) (.composite (.prime (.exponent 2 (.composite (.composite (.prime (.exponent 3 (.prime (.exponent 4 (.composite (.composite (.prime (.exponent 5 (.composite (.prime .primitive (.prime .primitive (.composite (.prime .primitive (.composite (.composite (.prime .primitive (.composite (.composite (.prime .primitive (.prime .primitive .size)))))))))))) .size) (.composite (.prime (.exponent 5 (.palette 3 3 [70, 78, 89, 105, 141, 330] []) .size) (.prime (.exponent 5 (.composite (.prime .primitive (.composite (.composite (.prime .primitive (.composite (.composite (.prime .primitive .size)))))))) .size) (.composite (.prime (.exponent 5 (.palette 3 3 [69, 73, 77, 83, 93, 122] []) .size) .size)))))))) .size) (.composite (.composite (.prime (.exponent 4 (.composite (.prime (.exponent 5 (.palette 3 3 [68, 75, 85, 99, 129, 276] []) .size) (.prime (.exponent 5 (.composite (.prime .primitive (.composite (.composite (.prime (.palette 3 3 [71, 75, 81, 89, 112] [116833891]) (.composite (.composite (.prime (.palette 3 3 [70, 72, 75, 77, 81] [776019597]) .size)))))))) .size) (.composite (.prime (.exponent 5 (.palette 3 3 [67, 70, 73, 78, 85, 102] []) .size) .size))))) .size) (.composite (.prime (.exponent 4 (.palette 3 3 [63, 67, 72, 77, 85, 101, 152] []) .size) (.prime (.exponent 4 (.composite (.prime (.exponent 5 (.palette 3 3 [65, 68, 71, 74, 79, 88] []) .size) .size)) .size) .size))))))) .size) (.prime (.exponent 3 (.composite (.composite (.prime (.exponent 4 (.composite (.prime (.exponent 5 (.palette 3 3 [68, 74, 83, 97, 125, 258] []) .size) (.prime (.exponent 5 (.composite (.prime (.palette 3 3 [72, 78, 86, 103, 158] [2281028977, 3418830931]) (.composite (.composite (.prime (.exponent 6 (.palette 3 3 [70, 74, 79, 86, 104] []) .size) .size))))) .size) (.composite (.prime (.exponent 5 (.composite (.composite (.prime (.palette 3 3 [69, 72, 77, 82, 95] [700419661]) .size))) .size) .size))))) .size) (.composite (.prime (.exponent 4 (.palette 3 3 [62, 66, 71, 76, 83, 97, 143] []) .size) (.prime (.exponent 4 (.composite (.prime (.exponent 5 (.composite (.composite (.prime (.palette 3 3 [67, 69, 73, 76, 82] [9814499]) .size))) .size) .size)) .size) .size)))))) .size) (.composite (.composite (.prime (.exponent 3 (.composite (.prime (.exponent 4 (.palette 3 3 [60, 64, 68, 73, 78, 89, 119] []) .size) .size)) .size) .size))))))) .size) (.composite (.composite (.prime (.exponent 2 (.prime (.exponent 3 (.composite (.composite (.prime (.exponent 4 (.composite (.prime (.exponent 5 (.palette 3 3 [65, 71, 79, 90, 111, 205] []) .size) (.prime (.exponent 5 (.composite (.prime (.exponent 6 (.palette 3 3 [69, 74, 80, 91, 125] [52422237497]) .size) (.composite (.composite (.prime (.palette 3 3 [67, 70, 73, 76, 83] [3112565801, 777057403]) .size))))) .size) (.composite (.prime (.exponent 5 (.composite (.composite (.prime (.palette 3 3 [66, 68, 71, 73, 76] [330084007]) .size))) .size) .size))))) .size) (.composite (.prime (.exponent 4 (.palette 3 3 [60, 63, 67, 72, 77, 87, 113] []) .size) .size))))) .size) (.composite (.composite (.prime (.exponent 3 (.composite (.prime (.exponent 4 (.palette 3 3 [58, 62, 65, 69, 72, 79, 95] []) .size) .size)) .size) .size)))) .size) (.prime (.exponent 2 (.composite (.composite (.prime (.exponent 3 (.composite (.prime (.exponent 4 (.palette 3 3 [58, 61, 64, 68, 71, 77, 88] []) .size) .size)) .size) .size))) .size) .size)))))) _ (by decide) (by decide) (by decide)

theorem node4293 : (⟨[⟨3,3,true⟩,⟨7,3,true⟩],13,10⟩ : Box).ClosedBelow (10^21) :=
  sound (cuts := [(⟨[⟨3,3,true⟩,⟨7,3,true⟩],21,10⟩ : Box)]) (List.forall_mem_cons.mpr ⟨node4292,(by simp)⟩) (.prime (.exponent 2 (.palette 3 3 [58, 68, 82, 101, 130, 187, 322, 905, 19065] []) (.exponent 2 (.composite (.prime (.exponent 3 (.palette 3 3 [49, 57, 66, 78, 98, 137, 251, 1466] []) (.exponent 3 (.prime .primitive .size) .size)) (.prime (.exponent 3 (.composite (.prime .primitive (.composite (.composite (.prime .primitive (.prime .primitive .size)))))) .size) (.composite (.prime (.exponent 3 (.composite (.composite (.prime .primitive (.prime .primitive .size)))) .size) (.composite (.composite (.prime (.exponent 3 (.prime (.exponent 4 (.composite (.composite (.prime .primitive .size))) .size) .size) .size) .size)))))))) (.exponent 2 (.palette 3 3 [33, 36, 39, 43, 46, 52, 58, 69, 112] []) .size))) (.composite (.prime (.exponent 2 (.palette 3 3 [57, 65, 75, 89, 110, 144, 220, 497, 5273] []) (.exponent 2 (.prime (.exponent 3 (.composite (.prime .primitive (.composite (.composite (.prime (.exponent 4 (.prime .primitive (.composite (.composite (.prime .primitive .size)))) .size) (.prime (.exponent 4 (.composite (.composite (.prime .primitive .size))) .size) .size)))))) .size) (.composite (.prime (.exponent 3 (.composite (.composite (.prime (.exponent 4 (.palette 3 3 [47, 51, 54, 58, 65, 76, 111] []) .size) .size))) .size) .size))) .size)) (.prime (.exponent 2 (.composite (.prime (.exponent 3 (.composite (.composite (.prime (.exponent 4 (.prime .primitive (.composite (.composite (.prime .primitive (.composite (.prime .primitive (.prime .primitive (.composite (.prime .primitive (.composite (.composite (.prime .primitive (.composite (.composite (.prime (.exponent 5 (.palette 3 3 [72, 74, 77, 79, 82, 86] []) .size) .size))))))))))))))) .size) (.prime (.exponent 4 (.composite (.composite (.prime .primitive (.composite (.prime .primitive (.prime .primitive (.composite (.prime .primitive (.composite (.composite (.prime (.exponent 5 (.palette 3 3 [72, 76, 80, 85, 93, 120] []) .size) .size))))))))))) .size) (.composite (.composite (.prime (.exponent 4 (.palette 3 3 [67, 73, 82, 94, 114, 160, 422] []) .size) (.composite (.prime (.exponent 4 (.palette 3 3 [66, 72, 78, 86, 98, 125, 233] []) .size) (.prime (.exponent 4 (.composite (.prime (.exponent 5 (.composite (.composite (.prime .primitive (.composite (.composite (.prime .primitive .size)))))) .size) (.composite (.composite (.prime (.exponent 5 (.palette 3 3 [69, 71, 74, 76, 79, 86] []) .size) .size))))) .size) (.composite (.prime (.exponent 4 (.composite (.composite (.prime (.exponent 5 (.palette 3 3 [68, 70, 72, 74, 76, 79] []) .size) .size))) .size) .size)))))))))))) (.exponent 3 (.composite (.composite (.prime (.exponent 4 (.palette 4 3 [44, 47, 50, 52, 56, 62, 73] []) .size) .size))) .size)) (.composite (.composite (.prime (.exponent 3 (.prime (.exponent 4 (.composite (.composite (.prime (.exponent 5 (.palette 3 3 [74, 83, 99, 127, 197, 659] []) .size) (.composite (.prime (.exponent 5 (.palette 3 3 [73, 81, 93, 112, 156, 399] []) .size) (.prime (.exponent 5 (.composite (.prime .primitive (.composite (.composite (.prime .primitive (.composite (.composite (.prime .primitive (.prime .primitive .size))))))))) .size) (.composite (.prime (.exponent 5 (.composite (.composite (.prime .primitive (.composite (.composite (.prime .primitive .size)))))) .size) (.composite (.composite (.prime (.exponent 5 (.palette 3 3 [70, 72, 75, 79, 83, 95] []) .size) .size))))))))))) .size) (.composite (.composite (.prime (.exponent 4 (.palette 3 3 [65, 71, 78, 89, 106, 142, 335] []) .size) (.composite (.prime (.exponent 4 (.palette 3 3 [64, 69, 74, 81, 91, 111, 185] []) .size) (.prime (.exponent 4 (.composite (.prime (.exponent 5 (.composite (.composite (.prime .primitive .size))) .size) .size)) .size) .size))))))) .size) (.prime (.exponent 3 (.composite (.composite (.prime (.exponent 4 (.palette 3 3 [65, 70, 77, 87, 104, 138, 313] []) .size) (.composite (.prime (.exponent 4 (.palette 4 3 [64, 68, 73, 80, 89, 107, 173] []) .size) (.prime (.exponent 4 (.composite (.prime (.exponent 5 (.composite (.composite (.prime (.exponent 6 (.palette 3 3 [70, 73, 78, 84, 99] []) .size) .size))) .size) .size)) .size) .size)))))) .size) (.composite (.composite (.prime (.exponent 3 (.palette 3 3 [59, 62, 66, 71, 76, 84, 98, 145] []) .size) (.composite (.prime (.exponent 3 (.palette 4 3 [58, 61, 63, 66, 68, 71, 73, 75] []) .size) .size))))))))))) (.exponent 2 (.composite (.prime (.exponent 3 (.composite (.composite (.prime (.exponent 4 (.palette 3 3 [46, 49, 52, 55, 60, 68, 89] []) .size) .size))) .size) .size)) .size)) (.cut 0))))) _ (by decide) (by decide) (by decide)

theorem node4294 : (⟨[⟨3,3,true⟩,⟨7,2,true⟩],9,10⟩ : Box).ClosedBelow (10^21) :=
  sound (cuts := [(⟨[⟨3,3,true⟩,⟨7,2,true⟩,⟨23,1,false⟩],25,9⟩ : Box),(⟨[⟨3,3,true⟩,⟨7,2,true⟩,⟨29,1,false⟩],31,9⟩ : Box)]) (List.forall_mem_cons.mpr ⟨node4291,(List.forall_mem_cons.mpr ⟨node4290,(by simp)⟩)⟩) (.composite (.prime (.exponent 2 (.palette 3 3 [74, 92, 117, 159, 234, 395, 924, 4624, 521709] []) (.exponent 2 (.palette 3 3 [56, 68, 83, 106, 145, 217, 415, 1394, 47428] []) (.exponent 2 (.palette 3 3 [43, 50, 59, 71, 89, 119, 187, 420, 4311] []) (.exponent 2 (.prime .primitive (.composite (.prime .primitive .size))) .size)))) (.prime (.exponent 2 (.palette 3 3 [72, 87, 108, 140, 193, 305, 617, 2395, 133460] []) (.exponent 2 (.composite (.prime (.palette 4 3 [63, 75, 91, 115, 160, 262, 664, 10266] []) (.prime (.palette 2 3 [62, 72, 84, 102, 132, 195, 417, 3713] []) (.composite (.prime (.exponent 3 (.palette 3 3 [61, 67, 77, 89, 109, 149, 265, 1331] []) .size) (.composite (.composite (.prime (.exponent 3 (.palette 3 3 [59, 65, 71, 80, 93, 117, 174, 518] []) .size) (.prime (.exponent 3 (.composite (.composite (.prime (.exponent 4 (.composite (.prime .primitive (.prime .primitive (.composite (.prime .primitive .size))))) .size) (.composite (.prime (.exponent 4 (.palette 3 3 [61, 65, 70, 75, 82, 95, 136] []) .size) (.prime (.exponent 4 (.composite (.prime .primitive .size)) .size) .size)))))) .size) (.composite (.composite (.prime (.exponent 3 (.composite (.prime (.exponent 4 (.palette 3 3 [60, 63, 68, 72, 77, 87, 114] []) .size) .size)) .size) .size)))))))))))) (.exponent 2 (.palette 3 3 [41, 46, 52, 59, 69, 84, 111, 184, 789] []) (.exponent 2 (.composite (.prime (.exponent 3 (.palette 3 3 [33, 36, 39, 41, 44, 47, 51, 60] []) .size) .size)) .size)))) (.composite (.prime (.exponent 2 (.palette 3 3 [70, 83, 100, 123, 162, 235, 420, 1317, 36914] []) (.exponent 2 (.prime (.palette 2 3 [58, 66, 76, 92, 115, 163, 319, 2171] []) (.composite (.prime (.exponent 3 (.palette 3 3 [57, 62, 70, 80, 95, 124, 203, 778] []) .size) (.composite (.composite (.prime (.exponent 3 (.palette 3 3 [55, 60, 65, 71, 81, 98, 133, 303] []) .size) (.prime (.exponent 3 (.composite (.composite (.prime (.exponent 4 (.composite (.prime (.exponent 5 (.palette 3 3 [61, 66, 72, 80, 93, 144] []) .size) (.prime (.exponent 5 (.composite (.prime .primitive .size)) .size) .size))) .size) (.composite (.prime (.exponent 4 (.palette 3 3 [57, 60, 63, 66, 68, 73, 79] []) .size) .size))))) .size) .size))))))) (.exponent 2 (.palette 3 3 [37, 41, 44, 47, 52, 57, 63, 77, 127] []) .size))) (.prime (.palette 2 3 [69, 80, 92, 111, 139, 188, 308, 792, 11840] []) (.composite (.prime (.cut 0) (.composite (.composite (.prime (.cut 1) (.prime (.exponent 2 (.composite (.composite (.prime (.exponent 3 (.composite (.prime (.exponent 4 (.palette 3 3 [77, 84, 95, 110, 136, 204, 622] []) .size) (.prime (.exponent 4 (.composite (.prime (.exponent 5 (.composite (.composite (.prime (.exponent 6 (.palette 3 3 [90, 101, 119, 159, 359] [579848021]) .size) (.composite (.composite (.prime (.exponent 6 (.palette 4 3 [88, 97, 110, 138, 260] []) .size) (.prime (.exponent 6 (.palette 2 3 [88, 94, 103, 124, 194] []) .size) (.composite (.composite (.prime (.exponent 6 (.palette 3 3 [86, 90, 97, 109, 143] [6943825233, 20831475699]) .size) (.composite (.prime (.exponent 6 (.palette 3 3 [85, 89, 92, 97, 107] [5106230303]) .size) .size)))))))))))) .size) (.composite (.composite (.prime (.exponent 5 (.palette 4 3 [81, 86, 94, 106, 129, 231] []) .size) (.composite (.composite (.prime (.exponent 5 (.prime (.exponent 6 (.palette 2 3 [84, 89, 96, 110, 155] []) .size) (.composite (.composite (.prime (.exponent 6 (.palette 2 3 [82, 85, 90, 97, 114] [95080109, 285240327, 665560763, 855720981, 1996682289]) .size) .size)))) .size) (.prime (.exponent 5 (.palette 2 3 [79, 82, 85, 89, 95, 110] []) .size) .size))))))))) .size) (.composite (.prime (.exponent 4 (.composite (.composite (.prime (.exponent 5 (.palette 4 3 [80, 85, 92, 103, 124, 211] []) .size) (.composite (.composite (.prime (.exponent 5 (.palette 4 3 [78, 82, 87, 93, 105, 142] []) .size) (.prime (.exponent 5 (.palette 2 3 [78, 80, 83, 87, 91, 100] []) .size) .size))))))) .size) (.composite (.composite (.prime (.exponent 4 (.palette 4 3 [74, 77, 80, 84, 89, 99, 125] []) .size) .size)))))))) .size) (.composite (.prime (.exponent 3 (.palette 3 3 [70, 75, 81, 88, 98, 115, 151, 324] []) .size) (.prime (.exponent 3 (.composite (.prime (.exponent 4 (.composite (.composite (.prime (.exponent 5 (.palette 4 3 [78, 82, 89, 98, 115, 182] []) .size) (.composite (.composite (.prime (.exponent 5 (.palette 4 3 [76, 80, 84, 88, 98, 122] []) .size) .size)))))) .size) (.composite (.composite (.prime (.exponent 4 (.palette 4 3 [72, 75, 78, 81, 85, 92, 108] []) .size) .size))))) .size) (.composite (.prime (.exponent 3 (.composite (.composite (.prime (.exponent 4 (.palette 4 3 [71, 74, 77, 79, 82, 88, 99] []) .size) .size))) .size) .size)))))))) .size) (.composite (.composite (.prime (.exponent 2 (.composite (.prime (.exponent 3 (.palette 3 3 [68, 73, 79, 85, 94, 108, 138, 271] []) .size) (.prime (.exponent 3 (.composite (.prime (.exponent 4 (.composite (.composite (.prime (.exponent 5 (.palette 3 3 [75, 79, 85, 92, 105, 152] []) .size) (.composite (.composite (.prime (.exponent 5 (.palette 3 3 [74, 77, 80, 83, 89, 102] []) .size) .size)))))) .size) (.composite (.composite (.prime (.exponent 4 (.palette 3 3 [70, 73, 75, 78, 80, 84, 90] []) .size) .size))))) .size) (.composite (.prime (.exponent 3 (.composite (.composite (.prime (.exponent 4 (.palette 3 3 [69, 71, 74, 76, 78, 81, 83] []) .size) .size))) .size) .size))))) .size) (.composite (.prime (.exponent 2 (.palette 3 3 [64, 67, 71, 74, 78, 83, 89, 100, 137] []) .size) .size))))))))))))))))) _ (by decide) (by decide) (by decide)

theorem node4295 : (⟨[⟨3,3,true⟩,⟨7,2,false⟩],9,10⟩ : Box).ClosedBelow (10^21) :=
  sound (cuts := [(⟨[⟨3,3,true⟩,⟨7,2,true⟩],9,10⟩ : Box),(⟨[⟨3,3,true⟩,⟨7,3,true⟩],13,10⟩ : Box)]) (List.forall_mem_cons.mpr ⟨node4294,(List.forall_mem_cons.mpr ⟨node4293,(by simp)⟩)⟩) (.exponent 1 (.cut 0) (.exponent 1 (.composite (.prime (.exponent 2 (.prime .primitive (.composite (.prime (.exponent 3 (.palette 3 3 [70, 84, 104, 135, 195, 341, 984, 22532] []) .primitive) (.prime (.exponent 3 (.composite (.prime .primitive (.composite (.composite (.prime .primitive (.prime .primitive (.composite (.composite (.prime .primitive (.composite (.prime .primitive (.prime .primitive (.composite (.prime .primitive (.composite (.composite (.prime .primitive .size))))))))))))))))) (.exponent 3 (.palette 3 3 [47, 53, 58, 66, 77, 95, 141, 428] []) .size)) (.composite (.prime (.exponent 3 (.palette 3 3 [67, 76, 88, 105, 133, 193, 393, 2921] []) (.exponent 3 (.palette 3 3 [45, 48, 52, 56, 60, 68, 82, 127] []) .size)) (.composite (.composite (.prime (.exponent 3 (.palette 3 3 [65, 72, 81, 93, 113, 152, 259, 1138] []) .size) (.prime (.exponent 3 (.composite (.composite (.prime (.exponent 4 (.composite (.prime .primitive (.prime .primitive (.composite (.prime .primitive (.composite (.composite (.prime .primitive (.composite (.composite (.prime .primitive .size))))))))))) .size) (.composite (.prime (.exponent 4 (.palette 3 3 [69, 75, 82, 92, 106, 141, 299] []) .size) (.prime (.exponent 4 (.palette 3 3 [68, 73, 78, 84, 93, 110, 172] []) .size) (.composite (.prime (.exponent 4 (.palette 3 3 [68, 70, 73, 77, 80, 86, 101] []) .size) .size)))))))) .size) (.composite (.composite (.prime (.exponent 3 (.composite (.prime (.exponent 4 (.palette 3 3 [67, 72, 79, 88, 100, 129, 250] []) .size) (.prime (.exponent 4 (.palette 3 3 [67, 71, 75, 80, 88, 101, 144] []) .size) (.composite (.prime (.exponent 4 (.palette 3 3 [66, 68, 71, 73, 76, 78, 85] []) .size) .size))))) .size) (.composite (.prime (.exponent 3 (.palette 3 3 [62, 66, 70, 74, 78, 85, 96, 130] []) .size) .size))))))))))))))) (.exponent 2 (.palette 3 3 [45, 53, 63, 77, 98, 133, 217, 527, 6775] []) (.exponent 2 (.prime .primitive (.composite (.prime .primitive (.prime .primitive .size)))) (.exponent 2 (.prime .primitive .size) .size)))) (.cut 1))) (.exponent 1 (.composite (.prime (.exponent 2 (.prime .primitive (.composite (.prime (.exponent 3 (.palette 3 3 [54, 63, 75, 91, 120, 178, 372, 3218] []) .primitive) (.prime (.exponent 3 (.composite (.prime .primitive (.composite (.composite (.prime .primitive (.prime .primitive (.composite (.composite (.prime .primitive .size))))))))) (.exponent 3 (.palette 3 3 [37, 40, 42, 45, 47, 49, 53, 61] []) .size)) (.composite (.prime (.exponent 3 (.palette 3 3 [52, 57, 63, 71, 81, 101, 148, 417] []) .size) (.composite (.composite (.prime (.exponent 3 (.palette 3 3 [51, 55, 58, 63, 69, 79, 97, 162] []) .size) (.prime (.exponent 3 (.composite (.composite (.prime (.exponent 4 (.composite (.prime .primitive .size)) .size) .size))) .size) .size)))))))))) (.exponent 2 (.palette 3 3 [36, 42, 47, 55, 66, 82, 113, 199, 967] []) (.exponent 2 (.prime .primitive .size) .size))) (.prime (.exponent 2 (.palette 3 3 [47, 53, 62, 73, 88, 115, 168, 342, 2723] []) (.exponent 2 (.composite (.prime (.exponent 3 (.palette 3 3 [39, 43, 48, 53, 60, 71, 94, 209] []) .size) (.prime (.exponent 3 (.composite (.prime .primitive .size)) .size) .size))) .size)) (.composite (.prime (.exponent 2 (.palette 3 3 [45, 51, 57, 64, 74, 88, 115, 188, 753] []) .size) (.prime (.exponent 2 (.composite (.prime (.exponent 3 (.composite (.composite (.prime (.exponent 4 (.prime .primitive (.composite (.composite (.prime .primitive (.composite (.prime .primitive .size)))))) .size) (.prime (.exponent 4 (.composite (.composite (.prime .primitive (.composite (.prime .primitive .size))))) .size) .size)))) .size) (.composite (.composite (.prime (.exponent 3 (.prime (.exponent 4 (.composite (.composite (.prime (.exponent 5 (.palette 3 3 [53, 56, 60, 66, 74, 94] []) .size) .size))) .size) .size) .size) .size))))) .size) (.composite (.prime (.exponent 2 (.composite (.composite (.prime (.exponent 3 (.prime (.exponent 4 (.composite (.composite (.prime (.exponent 5 (.composite (.prime .primitive .size)) .size) .size))) .size) .size) .size) .size))) .size) .size)))))))) (.exponent 1 (.composite (.prime (.exponent 2 (.palette 3 3 [38, 44, 51, 60, 73, 91, 132, 249, 1521] []) (.exponent 2 (.palette 3 3 [29, 32, 36, 40, 45, 50, 59, 75, 138] []) .size)) (.prime (.exponent 2 (.palette 3 3 [38, 42, 47, 53, 60, 70, 88, 129, 389] []) .size) (.composite (.prime (.exponent 2 (.palette 3 3 [36, 40, 43, 46, 50, 54, 60, 71, 107] []) .size) .size))))) (.exponent 1 (.composite (.prime (.exponent 2 (.prime .primitive (.composite (.prime (.exponent 3 (.palette 3 3 [33, 36, 39, 42, 45, 48, 53, 65] []) .size) .size))) .size) (.prime (.exponent 2 (.palette 3 3 [30, 33, 35, 38, 40, 43, 46, 48, 55] []) .size) .size))) .size))))) _ (by decide) (by decide) (by decide)

theorem node4364 (cut4286 : (⟨[⟨3,3,true⟩,⟨7,1,true⟩,⟨23,1,false⟩],25,9⟩ : Box).ClosedBelow (10^21)) (cut4287 : (⟨[⟨3,3,true⟩,⟨7,1,true⟩,⟨19,1,false⟩],21,9⟩ : Box).ClosedBelow (10^21)) : (⟨[⟨3,3,true⟩,⟨7,1,false⟩],9,10⟩ : Box).ClosedBelow (10^21) :=
  sound (cuts := [(⟨[⟨3,3,true⟩,⟨7,1,true⟩,⟨11,1,true⟩],13,9⟩ : Box),(⟨[⟨3,3,true⟩,⟨7,1,true⟩,⟨13,1,false⟩],15,9⟩ : Box),(⟨[⟨3,3,true⟩,⟨7,1,true⟩,⟨17,1,false⟩],19,9⟩ : Box),(⟨[⟨3,3,true⟩,⟨7,1,true⟩,⟨19,1,false⟩],21,9⟩ : Box),(⟨[⟨3,3,true⟩,⟨7,1,true⟩,⟨23,1,false⟩],25,9⟩ : Box),(⟨[⟨3,3,true⟩,⟨7,1,true⟩,⟨29,1,true⟩],31,9⟩ : Box),(⟨[⟨3,3,true⟩,⟨7,1,true⟩,⟨31,1,false⟩],33,9⟩ : Box),(⟨[⟨3,3,true⟩,⟨7,2,false⟩],9,10⟩ : Box)]) (List.forall_mem_cons.mpr ⟨node4213,(List.forall_mem_cons.mpr ⟨node4289,(List.forall_mem_cons.mpr ⟨node4288,(List.forall_mem_cons.mpr ⟨cut4287,(List.forall_mem_cons.mpr ⟨cut4286,(List.forall_mem_cons.mpr ⟨node4284,(List.forall_mem_cons.mpr ⟨node4285,(List.forall_mem_cons.mpr ⟨node4295,(by simp)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩) (.exponent 1 (.composite (.prime (.exponent 2 (.cut 0) (.exponent 2 (.palette 3 3 [70, 87, 110, 147, 214, 353, 795, 3689, 331996] []) (.exponent 2 (.prime .primitive (.composite (.prime (.exponent 3 (.palette 3 3 [62, 74, 90, 113, 156, 252, 626, 9124] []) (.exponent 3 (.prime .primitive (.composite (.prime .primitive (.composite (.composite (.prime .primitive .size)))))) .size)) (.prime (.exponent 3 (.composite (.prime .primitive (.composite (.composite (.prime .primitive (.prime .primitive (.composite (.composite (.prime .primitive (.composite (.prime .primitive (.prime .primitive .size)))))))))))) (.exponent 3 (.palette 3 3 [42, 46, 50, 55, 61, 70, 90, 173] []) .size)) (.composite (.prime (.exponent 3 (.palette 3 3 [60, 66, 75, 87, 106, 143, 250, 1183] []) .size) (.composite (.composite (.prime (.exponent 3 (.palette 3 3 [58, 64, 70, 78, 90, 112, 164, 461] []) .size) (.prime (.exponent 3 (.composite (.composite (.prime (.exponent 4 (.composite (.prime .primitive (.prime .primitive (.composite (.prime .primitive .size))))) .size) (.composite (.prime (.exponent 4 (.palette 3 3 [60, 64, 68, 73, 79, 90, 121] []) .size) .size))))) .size) (.composite (.composite (.prime (.exponent 3 (.composite (.prime (.exponent 4 (.palette 3 3 [59, 62, 66, 70, 74, 82, 101] []) .size) .size)) .size) .size))))))))))))) (.exponent 2 (.prime .primitive (.composite (.prime (.exponent 3 (.palette 3 3 [46, 52, 60, 69, 85, 113, 188, 829] []) (.exponent 3 (.prime .primitive .size) .size)) (.prime (.exponent 3 (.composite (.prime .primitive (.composite (.composite (.prime .primitive (.prime .primitive .size)))))) .size) (.composite (.prime (.exponent 3 (.composite (.composite (.prime .primitive .size))) .size) .size)))))) (.exponent 2 (.palette 3 3 [31, 35, 39, 44, 50, 58, 72, 101, 249] []) .size))))) (.prime (.cut 1) (.composite (.prime (.cut 2) (.prime (.cut 3) (.composite (.prime (.cut 4) (.composite (.composite (.prime (.exponent 2 (.cut 5) (.exponent 2 (.prime (.exponent 3 (.composite (.composite (.prime (.exponent 4 (.composite (.prime (.exponent 5 (.palette 3 3 [71, 79, 90, 107, 145, 347] []) .size) (.prime (.exponent 5 (.composite (.prime (.palette 3 3 [77, 84, 95, 119, 212] [3925008533, 4318708159, 5106107411, 5499807037, 6287206289]) (.composite (.composite (.prime (.palette 3 3 [75, 79, 87, 99, 140] [7138484047, 6502817261, 5231483689, 4595816903, 3324483331]) (.composite (.composite (.prime (.exponent 6 (.palette 3 3 [73, 77, 80, 86, 102] [130829614627, 94236146281]) .size) .size)))))))) .size) (.composite (.prime (.exponent 5 (.composite (.composite (.prime (.exponent 6 (.palette 3 3 [73, 78, 84, 95, 128] []) .size) (.composite (.composite (.prime (.palette 3 3 [72, 75, 78, 82, 93] [2182462703, 1124611789]) .size)))))) .size) (.composite (.composite (.prime (.exponent 5 (.palette 3 3 [68, 70, 73, 75, 77, 82] []) .size) .size)))))))) .size) (.composite (.prime (.exponent 4 (.palette 3 3 [65, 69, 75, 82, 92, 113, 191] []) .size) (.prime (.exponent 4 (.composite (.prime (.exponent 5 (.composite (.composite (.prime (.exponent 6 (.palette 3 3 [71, 75, 80, 88, 110] []) .size) (.composite (.composite (.prime (.palette 3 3 [70, 72, 74, 76, 80] [792714017, 2378142051]) .size)))))) .size) .size)) .size) .size)))))) .size) (.composite (.composite (.prime (.exponent 3 (.composite (.prime (.exponent 4 (.palette 3 3 [63, 67, 72, 78, 86, 103, 160] []) .size) (.prime (.exponent 4 (.composite (.prime (.exponent 5 (.composite (.composite (.prime (.palette 3 3 [69, 72, 76, 81, 92] [2385351613, 3427896119]) .size))) .size) .size)) .size) .size))) .size) (.composite (.prime (.exponent 3 (.palette 3 3 [59, 62, 65, 67, 70, 73, 77, 83] []) .size) .size)))))) .size)) (.prime (.cut 6) (.composite (.composite (.prime (.exponent 2 (.composite (.prime (.exponent 3 (.palette 4 3 [87, 97, 109, 126, 153, 208, 367, 1901] []) .size) (.prime (.exponent 3 (.composite (.prime (.exponent 4 (.composite (.composite (.prime (.exponent 5 (.palette 4 3 [104, 117, 138, 176, 279, 1068] []) .size) (.composite (.composite (.prime (.exponent 5 (.prime (.exponent 6 (.composite (.composite (.prime (.palette 4 3 [130, 160, 237, 716] [1942492359]) (.composite (.prime (.palette 4 3 [128, 155, 219, 578] [4374722243]) .ratio))))) .size) (.composite (.composite (.prime (.exponent 6 .ratio .size) .ratio)))) .size) .ratio)))))) .size) (.composite (.composite (.prime (.exponent 4 (.palette 4 3 [93, 101, 111, 127, 154, 224, 635] []) .size) .ratio))))) .size) (.composite (.prime (.exponent 3 (.composite (.composite (.prime (.exponent 4 (.palette 4 3 [92, 99, 109, 124, 149, 214, 581] []) .size) .ratio))) .size) .ratio))))) .size) (.composite (.prime (.exponent 2 (.prime (.palette 4 3 [86, 93, 103, 115, 135, 170, 265, 963] []) .ratio) .size) .ratio))))))))))))))))) (.cut 7)) _ (by decide) (by decide) (by decide)
end RankTwelveCertificate

theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H4_R1_H3_R1_H2_R1_H2_R1_H3_R1_H2_R1.H1 := by
  intro cut4287 cut4286
  apply (RankTwelveExport.closed_iff ([(3,3,true),(7,1,false)],9,10)).mpr
  exact RankTwelveCertificate.node4364 ((RankTwelveExport.closed_iff ([(3,3,true),(7,1,true),(23,1,false)],25,9)).mp cut4286) ((RankTwelveExport.closed_iff ([(3,3,true),(7,1,true),(19,1,false)],21,9)).mp cut4287)
