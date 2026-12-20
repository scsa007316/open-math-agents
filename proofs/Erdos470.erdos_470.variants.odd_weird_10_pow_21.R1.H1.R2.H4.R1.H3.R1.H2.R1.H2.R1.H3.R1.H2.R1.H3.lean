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

theorem node4263 : (⟨[⟨3,3,true⟩,⟨7,1,true⟩,⟨23,1,true⟩,⟨29,1,true⟩,⟨31,1,true⟩],45,7⟩ : Box).ClosedBelow (10^21) :=
  sound (cuts := []) (by simp) (.composite (.prime (.exponent 5 (.palette 3 3 [132, 159, 204, 305, 652, 6000] []) (.exponent 5 (.composite (.composite (.prime (.exponent 6 (.palette 3 3 [73, 78, 84, 95, 127] []) .size) (.composite (.composite (.prime (.palette 3 3 [72, 75, 78, 82, 92] [588627237]) .size)))))) .size)) (.composite (.composite (.prime (.exponent 5 (.palette 3 3 [130, 152, 191, 271, 531, 3863] []) .size) (.composite (.composite (.prime (.exponent 5 (.palette 3 3 [127, 148, 180, 246, 452, 2591] []) .size) (.prime (.exponent 5 (.palette 3 3 [126, 144, 172, 229, 391, 1842] []) .size) (.composite (.composite (.prime (.exponent 5 (.composite (.prime (.exponent 6 (.palette 3 3 [140, 164, 210, 335, 1262] []) .size) (.prime (.exponent 6 (.composite (.composite (.prime (.palette 3 3 [160, 199, 299, 924] [1941275723]) (.composite (.prime (.palette 3 3 [158, 192, 270, 722] [1748389799]) (.composite (.composite (.prime (.palette 3 3 [155, 182, 244, 582] [1422094253]) (.composite (.composite (.composite (.prime (.palette 3 3 [152, 174, 227, 484] [794843461]) (.composite (.prime (.palette 3 3 [150, 171, 216, 431] [1844935617]) (.prime (.palette 3 3 [150, 168, 208, 385] [1208789139]) (.composite (.prime (.palette 3 3 [148, 164, 199, 312] [1683693231]) (.prime (.exponent 7 (.palette 3 3 [148, 161, 182, 255] [12771433113]) .size) (.composite (.prime (.palette 3 3 [146, 153, 166, 203] [1156536309]) (.composite (.composite (.composite (.composite (.composite (.composite (.prime (.palette 3 3 [142, 146, 151, 165] [250042971]) .size))))))))))))))))))))))))))) .size) (.composite (.composite (.prime (.exponent 6 (.composite (.prime (.palette 3 3 [155, 187, 259, 668] [1069121713]) (.composite (.composite (.prime (.palette 3 3 [152, 177, 235, 538] [1522806811]) (.composite (.composite (.composite (.prime (.palette 3 3 [149, 170, 218, 447] [1879613507]) (.composite (.prime (.palette 3 3 [147, 166, 208, 398] [1165386279]) (.prime (.palette 3 3 [147, 163, 200, 356] [774992293]) (.composite (.prime (.palette 3 3 [145, 160, 191, 288] [1974667497]) (.prime (.palette 3 3 [145, 157, 175, 235] [977641231]) (.composite (.prime (.palette 3 3 [143, 149, 160, 187] [824721683]) (.palette 3 3 [137, 139, 142, 145, 152] [1836366179])))))))))))))))))) .size) (.composite (.prime (.exponent 6 (.palette 3 3 [135, 150, 174, 229, 512] []) .size) (.composite (.composite (.prime (.exponent 6 (.palette 3 3 [133, 145, 163, 206, 397] []) .size) (.composite (.composite (.composite (.prime (.exponent 6 (.palette 3 3 [131, 140, 155, 188, 324] []) .size) (.composite (.prime (.exponent 6 (.palette 3 3 [130, 138, 150, 177, 278] []) .size) (.prime (.exponent 6 (.composite (.prime (.palette 3 3 [136, 147, 167, 221] [1819579521]) (.prime (.palette 3 3 [135, 144, 153, 180] [5657783]) (.palette 3 3 [129, 134, 137, 140, 143] [616698347])))) .size) (.composite (.prime (.exponent 6 (.palette 3 3 [128, 134, 142, 151, 174] []) .size) .size)))))))))))))))))))) .size) (.composite (.prime (.exponent 5 (.palette 3 3 [123, 137, 158, 195, 290, 872] []) .size) (.prime (.exponent 5 (.composite (.composite (.prime (.exponent 6 (.composite (.prime (.palette 3 3 [152, 181, 248, 613] [1290973627]) (.composite (.composite (.prime (.exponent 7 (.palette 3 3 [149, 172, 225, 494] []) .size) (.composite (.composite (.composite (.prime (.palette 3 3 [146, 165, 209, 410] [1404626753]) (.composite (.prime (.exponent 7 (.palette 3 3 [144, 162, 199, 365] []) .size) (.prime (.exponent 7 (.palette 3 3 [144, 159, 192, 326] [29455563447]) .size) (.composite (.prime (.palette 3 3 [142, 156, 183, 265] [1590620963]) (.prime (.palette 3 3 [142, 153, 168, 216] [226665349]) (.composite (.prime (.palette 3 3 [140, 145, 153, 172] [1849502257]) .size))))))))))))))))) .size) (.composite (.prime (.exponent 6 (.palette 3 3 [133, 147, 169, 220, 470] []) .size) (.composite (.composite (.prime (.exponent 6 (.palette 3 3 [131, 141, 159, 197, 364] []) .size) (.composite (.composite (.composite (.prime (.exponent 6 (.palette 3 3 [129, 137, 151, 180, 297] []) .size) (.composite (.prime (.exponent 6 (.palette 3 3 [128, 135, 146, 169, 255] []) .size) (.prime (.exponent 6 (.composite (.prime (.palette 3 3 [133, 142, 160, 203] [1714374059]) (.prime (.palette 3 3 [132, 140, 147, 166] [1885357757]) .size))) .size) (.composite (.prime (.exponent 6 (.palette 3 3 [126, 131, 138, 144, 159] []) .size) .size))))))))))))))))) .size) (.composite (.composite (.prime (.exponent 5 (.composite (.prime (.exponent 6 (.palette 3 3 [131, 144, 165, 211, 434] []) .size) (.composite (.composite (.prime (.exponent 6 (.palette 3 3 [129, 139, 154, 189, 337] []) .size) (.composite (.composite (.composite (.prime (.exponent 6 (.palette 3 3 [127, 134, 147, 173, 275] []) .size) (.composite (.prime (.exponent 6 (.palette 3 3 [126, 132, 142, 163, 236] []) .size) (.prime (.exponent 6 (.composite (.prime (.palette 3 3 [130, 139, 154, 187] [1368480333]) (.prime (.palette 3 3 [130, 136, 141, 153] [2062462859]) .size))) .size) (.composite (.prime (.exponent 6 (.palette 3 3 [124, 129, 134, 139, 147] []) .size) .size)))))))))))))) .size) (.composite (.prime (.exponent 5 (.palette 3 3 [120, 128, 137, 152, 185, 320] []) .size) (.composite (.composite (.prime (.exponent 5 (.palette 3 3 [119, 124, 130, 141, 163, 244] []) .size) (.composite (.composite (.composite (.prime (.exponent 5 (.palette 3 3 [117, 121, 126, 133, 147, 192] []) .size) (.composite (.prime (.exponent 5 (.palette 3 3 [116, 119, 123, 128, 136, 146] []) .size) .size))))))))))))))))))))))))))))) _ (by decide) (by decide) (by decide)

theorem node4264 : (⟨[⟨3,3,true⟩,⟨7,1,true⟩,⟨23,1,true⟩,⟨29,1,true⟩,⟨31,1,true⟩,⟨37,1,false⟩],39,6⟩ : Box).ClosedBelow (10^21) :=
  sound (cuts := []) (by simp) (.exponent 5 (.composite (.prime (.exponent 6 (.palette 3 3 [175, 250, 437, 1254, 26691] []) (.exponent 6 (.palette 3 3 [83, 98, 126, 195, 651] [23859292651]) .size)) (.prime (.exponent 6 (.composite (.prime .primitive (.composite (.composite (.prime .primitive (.composite (.composite (.prime .primitive (.prime .primitive (.composite (.composite (.prime .primitive (.composite (.prime .primitive (.prime .primitive (.composite (.composite (.prime .primitive (.composite (.prime .primitive (.composite (.composite (.prime .primitive (.composite (.composite (.composite (.prime .primitive (.composite (.prime .primitive (.prime .primitive (.composite (.prime .primitive (.prime .primitive (.composite (.prime .primitive (.composite (.composite (.composite (.composite (.composite (.composite (.prime (.exponent 7 (.palette 3 3 [188, 213, 265, 507] [61918461871]) .size) (.composite (.prime (.exponent 7 (.palette 3 3 [187, 207, 253, 432] []) .size) (.composite (.composite (.prime (.exponent 7 (.palette 3 3 [185, 203, 238, 375] []) .size) (.prime (.exponent 7 (.palette 3 3 [184, 198, 226, 327] []) .size) (.composite (.composite (.composite (.composite (.prime (.exponent 7 (.palette 3 3 [181, 192, 213, 279] []) .size) (.prime (.exponent 7 (.palette 3 3 [180, 189, 204, 249] [19349393367]) .size) (.composite (.composite (.prime (.palette 3 3 [178, 184, 193, 217] [153840581]) (.composite (.composite (.prime (.palette 3 3 [177, 180, 184, 190] [610347259]) .size)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (.exponent 6 (.palette 3 3 [82, 94, 114, 159, 417] []) .size)) (.composite (.prime (.exponent 6 (.palette 3 3 [171, 229, 361, 878, 11513] []) (.exponent 6 (.palette 3 3 [79, 87, 100, 128, 244] []) .size)) (.composite (.composite (.prime (.exponent 6 (.palette 3 3 [167, 216, 330, 735, 7621] []) (.exponent 6 (.palette 3 3 [75, 80, 88, 101, 143] []) .size)) (.composite (.composite (.prime (.exponent 6 (.palette 3 3 [163, 209, 306, 635, 5533] []) (.exponent 6 (.palette 3 3 [72, 75, 78, 82, 93] [40369488851]) .size)) (.prime (.exponent 6 (.palette 3 3 [162, 202, 287, 571, 4132] []) .size) (.composite (.composite (.prime (.exponent 6 (.composite (.prime (.exponent 7 (.palette 3 3 [195, 271, 502, 3037] []) .size) (.prime (.exponent 7 (.palette 3 3 [193, 261, 464, 2423] []) .size) (.composite (.composite (.prime (.exponent 7 (.palette 3 3 [190, 250, 420, 1823] [68823464167]) .size) (.composite (.prime (.exponent 7 (.palette 3 3 [187, 240, 379, 1426] []) .size) (.composite (.composite (.prime (.exponent 7 (.palette 3 3 [184, 228, 344, 1149] []) .size) (.composite (.composite (.composite (.prime (.palette 3 3 [180, 219, 319, 956] [109320169]) (.composite (.prime (.exponent 7 (.palette 3 3 [178, 214, 304, 850] []) .size) (.prime (.exponent 7 (.palette 3 3 [177, 210, 293, 760] [64213607631]) .size) (.composite (.prime (.palette 3 3 [176, 206, 279, 616] [1028918299]) (.prime (.palette 3 3 [175, 203, 256, 503] [223516877]) (.composite (.prime (.exponent 7 (.palette 3 3 [173, 193, 234, 400] []) .size) (.composite (.composite (.composite (.composite (.composite (.composite (.prime (.palette 3 3 [168, 183, 212, 325] [133499959]) (.composite (.prime (.palette 3 3 [167, 179, 203, 277] [929288003]) (.composite (.composite (.prime (.palette 3 3 [165, 175, 190, 240] [54225089]) (.prime (.palette 3 3 [165, 170, 181, 210] [784430587]) (.composite (.composite (.composite (.composite (.prime (.palette 3 3 [162, 166, 170, 179] [106685157]) .size))))))))))))))))))))))))))))))))))))))))) .size) (.composite (.prime (.exponent 6 (.palette 3 3 [157, 191, 256, 451, 2286] []) .size) (.prime (.exponent 6 (.palette 3 3 [156, 186, 243, 402, 1673] []) .size) (.composite (.composite (.prime (.exponent 6 (.composite (.prime (.exponent 7 (.palette 3 3 [180, 227, 349, 1209] []) .size) (.composite (.composite (.prime (.palette 3 3 [177, 216, 316, 974] [1220075901]) (.composite (.composite (.composite (.prime (.exponent 7 (.palette 3 3 [173, 207, 294, 810] []) .size) (.composite (.prime (.palette 3 3 [171, 203, 280, 721] [939502289]) (.prime (.palette 3 3 [170, 199, 269, 644] [147552963]) (.composite (.prime (.palette 3 3 [169, 195, 257, 523] [1235936927]) (.prime (.palette 3 3 [168, 192, 236, 427] [1099022121]) (.composite (.prime (.palette 3 3 [166, 182, 215, 339] [244688453]) (.composite (.composite (.composite (.composite (.composite (.composite (.prime (.palette 3 3 [162, 173, 195, 276] [315760907]) (.composite (.prime (.palette 3 3 [160, 169, 187, 235] [1180599719]) (.composite (.composite (.prime (.palette 3 3 [158, 166, 175, 204] [274534797]) (.prime (.palette 3 3 [158, 161, 167, 178] [1023069951]) .size)))))))))))))))))))))))))))))) .size) (.composite (.prime (.exponent 6 (.palette 3 3 [152, 174, 212, 309, 927] []) .size) (.composite (.composite (.prime (.exponent 6 (.palette 3 3 [150, 168, 199, 277, 719] []) .size) (.composite (.composite (.composite (.prime (.exponent 6 (.palette 3 3 [148, 163, 189, 253, 587] []) .size) (.composite (.prime (.exponent 6 (.palette 3 3 [146, 160, 183, 238, 504] []) .size) (.prime (.exponent 6 (.composite (.prime (.palette 3 3 [158, 179, 225, 401] [1540320711]) (.prime (.exponent 7 (.palette 3 3 [157, 175, 207, 327] [138139586753]) .size) (.composite (.prime (.palette 3 3 [156, 167, 188, 260] [1100405629]) (.composite (.composite (.composite (.composite (.composite (.composite (.prime (.palette 3 3 [151, 159, 171, 211] [1106560851]) (.composite (.prime (.palette 3 3 [150, 155, 164, 180] [1443476367]) .size)))))))))))))) .size) (.composite (.prime (.exponent 6 (.palette 3 3 [145, 156, 173, 203, 315] []) .size) (.prime (.exponent 6 (.composite (.prime (.palette 3 3 [153, 164, 183, 246] [1308289943]) (.composite (.composite (.composite (.composite (.composite (.composite (.prime (.exponent 7 (.palette 3 3 [149, 156, 166, 200] [130584768217]) .size) (.composite (.prime (.palette 3 3 [148, 152, 159, 170] [1206942989]) .size))))))))))) .size) (.composite (.prime (.exponent 6 (.palette 3 3 [143, 148, 154, 163, 193] []) .size) .size)))))))))))))))))))))))))))))))))))))) (.exponent 5 (.palette 3 3 [75, 85, 101, 131, 206, 721] []) .size)) _ (by decide) (by decide) (by decide)

theorem node4265 : (⟨[⟨3,3,true⟩,⟨7,1,true⟩,⟨23,1,true⟩,⟨29,1,true⟩,⟨37,1,true⟩],45,7⟩ : Box).ClosedBelow (10^21) :=
  sound (cuts := []) (by simp) (.composite (.prime (.exponent 5 (.palette 3 3 [128, 153, 195, 288, 597, 5027] []) (.exponent 5 (.palette 3 3 [67, 71, 74, 79, 87, 106] []) .size)) (.composite (.composite (.prime (.exponent 5 (.palette 3 3 [126, 146, 183, 255, 486, 3236] []) .size) (.composite (.composite (.prime (.exponent 5 (.palette 3 3 [123, 142, 172, 232, 414, 2171] []) .size) (.prime (.exponent 5 (.composite (.composite (.prime (.exponent 6 (.composite (.prime (.exponent 7 (.palette 3 3 [164, 216, 357, 1543] []) .size) (.prime (.exponent 7 (.palette 3 3 [163, 208, 331, 1231] []) .size) (.composite (.composite (.prime (.palette 3 3 [160, 200, 299, 926] [12661357]) (.composite (.prime (.exponent 7 (.palette 3 3 [158, 192, 270, 724] []) .size) (.composite (.composite (.prime (.palette 3 3 [155, 182, 245, 584] [1831489627]) (.composite (.composite (.composite (.prime (.palette 3 3 [152, 174, 228, 485] [1151917699]) (.composite (.prime (.palette 3 3 [150, 171, 217, 432] [923564903]) (.prime (.palette 3 3 [150, 168, 208, 386] [1861280101]) (.composite (.prime (.palette 3 3 [148, 165, 199, 313] [1734204329]) (.prime (.palette 3 3 [148, 162, 183, 255] [1589503567]) (.composite (.prime (.palette 3 3 [146, 154, 167, 203] [1261026131]) (.composite (.composite (.composite (.composite (.composite (.composite (.prime (.palette 3 3 [142, 146, 151, 165] [1428807389]) .size)))))))))))))))))))))))))))))) .size) (.composite (.prime (.exponent 6 (.palette 3 3 [137, 161, 204, 321, 1161] []) .size) (.prime (.exponent 6 (.palette 3 3 [136, 157, 194, 287, 850] []) .size) (.composite (.composite (.prime (.exponent 6 (.composite (.prime (.palette 3 3 [152, 181, 249, 614] [1098772093]) (.composite (.composite (.prime (.exponent 7 (.palette 3 3 [149, 172, 225, 495] []) .size) (.composite (.composite (.composite (.prime (.exponent 7 (.palette 3 3 [146, 165, 209, 412] []) .size) (.composite (.prime (.exponent 7 (.palette 3 3 [144, 162, 199, 366] []) .size) (.prime (.palette 3 3 [144, 159, 192, 327] [674613473]) (.composite (.prime (.palette 3 3 [142, 156, 183, 265] [559205717]) (.prime (.palette 3 3 [142, 153, 168, 217] [1279348291]) (.composite (.prime (.palette 3 3 [140, 145, 153, 172] [977862263]) .size))))))))))))))))) .size) (.composite (.prime (.exponent 6 (.palette 3 3 [133, 147, 169, 220, 471] []) .size) (.composite (.composite (.prime (.exponent 6 (.palette 3 3 [131, 142, 159, 197, 365] []) .size) (.composite (.composite (.composite (.prime (.exponent 6 (.palette 3 3 [129, 137, 151, 180, 298] []) .size) (.composite (.prime (.exponent 6 (.palette 3 3 [128, 135, 146, 170, 256] []) .size) (.prime (.exponent 6 (.composite (.prime (.palette 3 3 [133, 143, 160, 203] [1073031181]) (.prime (.palette 3 3 [133, 140, 147, 166] [2492015563]) .size))) .size) (.composite (.prime (.exponent 6 (.palette 3 3 [126, 131, 138, 144, 160] []) .size) .size))))))))))))))))))))))) .size) (.composite (.composite (.prime (.exponent 5 (.composite (.prime (.exponent 6 (.palette 3 3 [135, 157, 198, 306, 1057] []) .size) (.prime (.exponent 6 (.palette 3 3 [134, 153, 188, 274, 774] []) .size) (.composite (.composite (.prime (.exponent 6 (.composite (.prime (.palette 3 3 [148, 176, 237, 559] [2337321219]) (.composite (.composite (.prime (.palette 3 3 [146, 167, 215, 451] [752684193]) (.composite (.composite (.composite (.prime (.palette 3 3 [142, 160, 200, 375] [1563519641]) (.composite (.prime (.palette 3 3 [141, 157, 190, 333] [532265477]) (.prime (.palette 3 3 [140, 154, 183, 298] [2602777759]) (.composite (.prime (.palette 3 3 [139, 151, 175, 242] [1763604011]) (.prime (.palette 3 3 [138, 148, 160, 197] [1172910653]) (.composite (.prime (.palette 3 3 [137, 141, 146, 157] [1342136329]) .size))))))))))))))))) .size) (.composite (.prime (.exponent 6 (.palette 3 3 [130, 144, 164, 210, 429] []) .size) (.composite (.composite (.prime (.exponent 6 (.palette 3 3 [129, 138, 154, 188, 332] []) .size) (.composite (.composite (.composite (.prime (.exponent 6 (.palette 3 3 [126, 134, 146, 172, 271] []) .size) (.composite (.prime (.exponent 6 (.palette 3 3 [125, 132, 142, 162, 233] []) .size) (.prime (.exponent 6 (.composite (.prime (.palette 3 3 [130, 138, 153, 185] [697585523]) (.prime (.palette 3 3 [129, 136, 140, 151] [2862287029]) .size))) .size) (.composite (.prime (.exponent 6 (.palette 3 3 [124, 128, 134, 138, 145] []) .size) .size)))))))))))))))))))) .size) (.composite (.prime (.exponent 5 (.palette 3 3 [120, 132, 151, 184, 266, 730] []) .size) (.prime (.exponent 5 (.palette 3 3 [119, 130, 145, 171, 227, 513] []) .size) (.composite (.composite (.prime (.exponent 5 (.composite (.prime (.exponent 6 (.palette 3 3 [126, 138, 155, 193, 364] []) .size) (.composite (.composite (.prime (.exponent 6 (.palette 3 3 [124, 133, 146, 173, 282] []) .size) (.composite (.composite (.composite (.prime (.exponent 6 (.palette 3 3 [122, 129, 139, 158, 230] []) .size) (.composite (.prime (.exponent 6 (.palette 3 3 [121, 127, 134, 149, 197] []) .size) (.prime (.exponent 6 (.composite (.prime (.palette 3 3 [125, 131, 141, 157] [1526496279]) .size)) .size) .size)))))))))))) .size) (.composite (.prime (.exponent 5 (.palette 3 3 [117, 123, 131, 143, 169, 268] []) .size) (.composite (.composite (.prime (.exponent 5 (.palette 3 3 [115, 119, 125, 133, 149, 204] []) .size) (.composite (.composite (.composite (.prime (.exponent 5 (.palette 3 3 [114, 116, 120, 125, 134, 161] []) .size) .size))))))))))))))))))))))))))) _ (by decide) (by decide) (by decide)

theorem node4266 : (⟨[⟨3,3,true⟩,⟨7,1,true⟩,⟨23,1,true⟩,⟨29,1,true⟩,⟨43,1,false⟩],45,7⟩ : Box).ClosedBelow (10^21) :=
  sound (cuts := []) (by simp) (.exponent 4 (.composite (.prime (.exponent 5 (.palette 3 3 [125, 149, 188, 274, 554, 4325] []) (.exponent 5 (.composite (.composite (.prime (.exponent 6 (.palette 3 3 [69, 71, 75, 80, 92] []) .size) .size))) .size)) (.composite (.composite (.prime (.exponent 5 (.palette 3 3 [123, 142, 176, 243, 450, 2785] []) .size) (.composite (.composite (.prime (.exponent 5 (.palette 3 3 [120, 138, 166, 220, 384, 1868] []) .size) (.prime (.exponent 5 (.composite (.composite (.prime (.exponent 6 (.composite (.prime (.palette 3 3 [158, 205, 332, 1328] [2008625387]) (.prime (.palette 3 3 [157, 198, 307, 1059] [1042846149]) (.composite (.composite (.prime (.palette 3 3 [154, 190, 278, 797] [1654938563]) (.composite (.prime (.exponent 7 (.palette 3 3 [152, 182, 250, 623] []) .size) (.composite (.composite (.prime (.palette 3 3 [150, 173, 227, 502] [561896693]) (.composite (.composite (.composite (.prime (.palette 3 3 [146, 166, 211, 418] [466596941]) (.composite (.prime (.palette 3 3 [145, 163, 201, 372] [1929211177]) (.prime (.palette 3 3 [144, 159, 193, 332] [1315427659]) (.composite (.prime (.palette 3 3 [143, 157, 185, 269] [1821031111]) (.prime (.palette 3 3 [142, 154, 169, 220] [1264802753]) (.composite (.prime (.palette 3 3 [141, 146, 154, 175] [1346108029]) .size))))))))))))))))))))))) .size) (.composite (.prime (.exponent 6 (.palette 3 3 [133, 155, 194, 298, 999] []) .size) (.prime (.exponent 6 (.composite (.composite (.prime (.exponent 7 (.palette 3 3 [151, 184, 266, 731] [147806922177]) .size) (.composite (.prime (.palette 3 3 [149, 177, 240, 572] [2021468501]) (.composite (.composite (.prime (.exponent 7 (.palette 3 3 [146, 168, 217, 461] []) .size) (.composite (.composite (.composite (.prime (.palette 3 3 [143, 161, 202, 383] [78105839]) (.composite (.prime (.palette 3 3 [142, 158, 192, 341] [2019379683]) (.prime (.palette 3 3 [141, 155, 185, 305] [2557169561]) (.composite (.prime (.palette 3 3 [140, 152, 177, 247] [771132269]) (.prime (.palette 3 3 [139, 149, 162, 202] [1278516587]) (.composite (.prime (.palette 3 3 [138, 142, 148, 160] [455784191]) .size)))))))))))))))))))) .size) (.composite (.composite (.prime (.exponent 6 (.composite (.prime (.exponent 7 (.palette 3 3 [146, 173, 231, 528] []) .size) (.composite (.composite (.prime (.palette 3 3 [144, 164, 209, 426] [1680567089]) (.composite (.composite (.composite (.prime (.palette 3 3 [140, 157, 194, 354] [2607514793]) (.composite (.prime (.palette 3 3 [139, 154, 185, 315] [97988821]) (.prime (.palette 3 3 [138, 151, 178, 282] [1425019407]) (.composite (.prime (.palette 3 3 [137, 148, 170, 228] [1632819803]) (.prime (.palette 3 3 [136, 145, 156, 186] [885270669]) (.composite (.prime (.palette 3 3 [135, 138, 142, 148] [2633845017]) .size))))))))))))))))) .size) (.composite (.prime (.exponent 6 (.palette 3 3 [129, 142, 161, 204, 405] []) .size) (.composite (.composite (.prime (.exponent 6 (.palette 3 3 [127, 136, 151, 183, 314] []) .size) (.composite (.composite (.composite (.prime (.exponent 6 (.palette 3 3 [125, 132, 144, 167, 256] []) .size) (.composite (.prime (.exponent 6 (.palette 3 3 [124, 130, 139, 157, 220] []) .size) (.prime (.exponent 6 (.composite (.prime (.palette 3 3 [128, 136, 149, 175] [1203538979]) .ratio)) .size) .ratio))))))))))))))))))))) .size) (.composite (.composite (.prime (.exponent 5 (.composite (.prime (.exponent 6 (.palette 3 3 [131, 151, 188, 284, 910] []) .size) (.prime (.exponent 6 (.composite (.composite (.prime (.palette 3 3 [147, 179, 254, 666] [734457791]) (.composite (.prime (.palette 3 3 [146, 172, 229, 521] [733207083]) (.composite (.composite (.prime (.palette 3 3 [143, 163, 207, 419] [2403296601]) (.composite (.composite (.composite (.prime (.palette 3 3 [140, 156, 193, 349] [1825269137]) (.composite (.prime (.palette 3 3 [139, 153, 184, 310] [1893279389]) (.prime (.palette 3 3 [138, 150, 177, 277] [1884031463]) (.composite (.prime (.palette 3 3 [137, 147, 169, 225] [1681169427]) (.prime (.palette 3 3 [136, 145, 155, 184] [1364320021]) (.palette 3 3 [130, 135, 138, 141, 146] [1341717489]))))))))))))))))))) .size) (.composite (.composite (.prime (.exponent 6 (.composite (.prime (.palette 3 3 [143, 167, 220, 481] [693033421]) (.composite (.composite (.prime (.palette 3 3 [140, 159, 199, 388] [3021623887]) (.composite (.composite (.composite (.prime (.palette 3 3 [137, 152, 185, 322] [1193135319]) (.composite (.prime (.palette 3 3 [136, 149, 176, 287] [781865643]) (.prime (.palette 3 3 [135, 146, 170, 256] [409735281]) (.composite (.prime (.palette 3 3 [134, 144, 162, 208] [795290149]) (.prime (.palette 3 3 [133, 141, 149, 170] [555831027]) .size))))))))))))))) .size) (.composite (.prime (.exponent 6 (.palette 3 3 [127, 138, 156, 195, 369] []) .size) (.composite (.composite (.prime (.exponent 6 (.palette 3 3 [125, 133, 146, 175, 286] []) .size) (.composite (.composite (.composite (.prime (.exponent 6 (.palette 3 3 [123, 129, 139, 159, 233] []) .size) (.composite (.prime (.exponent 6 (.palette 3 3 [122, 127, 135, 150, 200] []) .size) (.prime (.exponent 6 (.composite (.prime (.palette 3 3 [125, 131, 142, 159] [2802238557]) .size)) .size) .size)))))))))))))))))) .size) (.composite (.prime (.exponent 5 (.palette 3 3 [117, 128, 145, 175, 246, 628] []) .size) (.prime (.exponent 5 (.composite (.composite (.prime (.exponent 6 (.composite (.prime (.palette 3 3 [140, 162, 211, 442] [1896405359]) (.composite (.composite (.prime (.palette 3 3 [137, 154, 191, 356] [2405416773]) (.composite (.composite (.composite (.prime (.palette 3 3 [134, 148, 178, 296] [385283101]) (.composite (.prime (.palette 3 3 [133, 145, 169, 263] [39911097]) (.prime (.palette 3 3 [132, 142, 163, 235] [1625282299]) (.composite (.prime (.palette 3 3 [131, 139, 155, 191] [2063087671]) (.prime (.palette 3 3 [130, 137, 143, 156] [1382874833]) .size))))))))))))))) .size) (.composite (.prime (.exponent 6 (.palette 3 3 [124, 135, 152, 186, 339] []) .size) (.composite (.composite (.prime (.exponent 6 (.palette 3 3 [123, 130, 142, 167, 262] []) .size) (.composite (.composite (.composite (.prime (.exponent 6 (.palette 3 3 [121, 126, 135, 152, 214] []) .size) (.composite (.prime (.exponent 6 (.palette 3 3 [120, 124, 131, 144, 184] []) .size) .ratio)))))))))))))) .size) (.composite (.composite (.prime (.exponent 5 (.composite (.prime (.exponent 6 (.palette 3 3 [122, 133, 148, 179, 313] []) .size) (.composite (.composite (.prime (.exponent 6 (.palette 3 3 [121, 128, 138, 161, 243] []) .size) (.composite (.composite (.composite (.prime (.exponent 6 (.palette 3 3 [119, 124, 132, 147, 198] []) .size) (.composite (.prime (.exponent 6 (.palette 3 3 [118, 122, 128, 138, 170] []) .size) .ratio))))))))))) .size) (.composite (.prime (.exponent 5 (.palette 3 3 [114, 120, 126, 136, 157, 231] []) .size) (.composite (.composite (.prime (.exponent 5 (.palette 3 3 [112, 116, 120, 127, 138, 176] []) .size) .ratio))))))))))))))))))))))) (.exponent 4 (.palette 3 3 [63, 67, 70, 73, 78, 84, 100] []) .size)) _ (by decide) (by decide) (by decide)

theorem node4267 : (⟨[⟨3,3,true⟩,⟨7,1,true⟩,⟨23,1,true⟩,⟨29,1,true⟩,⟨37,1,false⟩],39,7⟩ : Box).ClosedBelow (10^21) :=
  sound (cuts := [(⟨[⟨3,3,true⟩,⟨7,1,true⟩,⟨23,1,true⟩,⟨29,1,true⟩,⟨37,1,true⟩],45,7⟩ : Box)]) (List.forall_mem_cons.mpr ⟨node4265,(by simp)⟩) (.exponent 4 (.composite (.prime (.exponent 5 (.palette 3 3 [131, 164, 225, 365, 909, 13564] []) (.exponent 5 (.prime (.exponent 6 (.palette 3 3 [78, 89, 105, 142, 330] [29362604767]) .size) (.composite (.prime (.exponent 6 (.palette 3 3 [77, 84, 95, 119, 212] []) .size) (.composite (.composite (.prime (.exponent 6 (.palette 3 3 [75, 79, 87, 99, 140] []) .size) (.composite (.composite (.prime (.exponent 6 (.palette 3 3 [73, 77, 80, 86, 102] []) .size) .size))))))))) .size)) (.prime (.exponent 5 (.composite (.prime (.exponent 6 (.palette 3 3 [160, 211, 323, 745, 8300] []) (.exponent 6 (.palette 3 3 [74, 80, 89, 108, 176] []) .size)) (.composite (.composite (.prime (.exponent 6 (.palette 3 3 [156, 199, 296, 624, 5494] []) (.exponent 6 (.palette 3 3 [70, 74, 79, 85, 103] []) .size)) (.composite (.composite (.prime (.exponent 6 (.palette 3 3 [153, 192, 274, 539, 3989] []) .size) (.prime (.exponent 6 (.composite (.composite (.prime (.exponent 7 (.palette 3 3 [186, 258, 485, 2979] [7319804521]) .size) (.composite (.prime (.exponent 7 (.palette 3 3 [184, 250, 446, 2405] []) .size) (.prime (.exponent 7 (.palette 3 3 [182, 242, 413, 1918] []) .size) (.composite (.composite (.prime (.exponent 7 (.palette 3 3 [179, 231, 374, 1443] [12724858133]) .size) (.composite (.prime (.exponent 7 (.palette 3 3 [177, 222, 337, 1129] []) .size) (.composite (.composite (.prime (.palette 3 3 [174, 211, 306, 910] [1291173363]) (.composite (.composite (.composite (.prime (.palette 3 3 [170, 202, 284, 757] [1239402331]) (.composite (.prime (.palette 3 3 [168, 198, 270, 673] [126170207]) (.prime (.palette 3 3 [167, 195, 260, 602] [1270264269]) (.composite (.prime (.exponent 7 (.palette 3 3 [166, 191, 249, 488] []) .size) (.prime (.exponent 7 (.palette 3 3 [165, 187, 228, 398] [82749862023]) .size) (.composite (.prime (.palette 3 3 [163, 178, 208, 317] [1263533739]) (.composite (.composite (.composite (.composite (.composite (.composite (.prime (.exponent 7 (.palette 3 3 [159, 169, 189, 257] [40178964741]) .size) (.composite (.prime (.palette 3 3 [158, 165, 181, 219] [299856297]) (.composite (.composite (.prime (.palette 3 3 [156, 162, 169, 190] [935645411]) (.prime (.palette 3 3 [155, 158, 161, 166] [826722513]) .size))))))))))))))))))))))))))))))))))))))) .size) (.composite (.composite (.prime (.exponent 6 (.composite (.prime (.exponent 7 (.palette 3 3 [179, 243, 426, 2189] []) .size) (.prime (.exponent 7 (.palette 3 3 [178, 234, 394, 1746] []) .size) (.composite (.composite (.prime (.exponent 7 (.palette 3 3 [175, 224, 357, 1314] [44447954539]) .size) (.composite (.prime (.palette 3 3 [173, 215, 322, 1028] [943553607]) (.composite (.composite (.prime (.exponent 7 (.palette 3 3 [170, 205, 292, 828] []) .size) (.composite (.composite (.composite (.prime (.exponent 7 (.palette 3 3 [166, 196, 271, 689] []) .size) (.composite (.prime (.palette 3 3 [164, 192, 258, 613] [1193256481]) (.prime (.palette 3 3 [163, 189, 248, 548] [1382024627]) (.composite (.prime (.palette 3 3 [162, 185, 237, 444] [867925583]) (.prime (.exponent 7 (.palette 3 3 [161, 182, 218, 363] [83350652409]) .size) (.composite (.prime (.exponent 7 (.palette 3 3 [160, 173, 198, 288] []) .size) (.composite (.composite (.composite (.composite (.composite (.composite (.prime (.exponent 7 (.palette 3 3 [155, 164, 180, 234] [109604385403]) .size) (.composite (.prime (.palette 3 3 [154, 160, 172, 200] [642260951]) (.composite (.composite (.prime (.palette 3 3 [152, 157, 161, 173] [1039040413]) .size))))))))))))))))))))))))))))))))))) .size) (.composite (.prime (.exponent 6 (.palette 3 3 [147, 176, 230, 383, 1648] []) .size) (.prime (.exponent 6 (.palette 3 3 [146, 171, 218, 342, 1206] []) .size) (.composite (.composite (.prime (.exponent 6 (.composite (.prime (.palette 3 3 [166, 204, 296, 872] [894504411]) (.composite (.composite (.prime (.exponent 7 (.palette 3 3 [163, 194, 269, 702] []) .size) (.composite (.composite (.composite (.prime (.palette 3 3 [159, 186, 250, 584] [112320929]) (.composite (.prime (.palette 3 3 [158, 182, 238, 520] [90920813]) (.prime (.palette 3 3 [157, 178, 229, 464] [1036643671]) (.composite (.prime (.palette 3 3 [155, 175, 218, 377] [901883459]) (.prime (.palette 3 3 [155, 172, 200, 307] [806797157]) (.composite (.prime (.palette 3 3 [153, 163, 183, 245] [1490362001]) (.composite (.composite (.composite (.composite (.composite (.composite (.prime (.palette 3 3 [149, 155, 166, 199] [908149119]) (.composite (.prime (.palette 3 3 [148, 152, 159, 169] [279214123]) .size)))))))))))))))))))))))))) .size) (.composite (.prime (.exponent 6 (.palette 3 3 [143, 161, 190, 262, 668] []) .size) (.composite (.composite (.prime (.exponent 6 (.palette 3 3 [141, 155, 178, 235, 518] []) .size) (.composite (.composite (.composite (.prime (.exponent 6 (.palette 3 3 [138, 150, 170, 214, 423] []) .size) (.composite (.prime (.exponent 6 (.palette 3 3 [137, 147, 164, 202, 363] []) .size) (.prime (.exponent 6 (.composite (.prime (.palette 3 3 [145, 160, 191, 289] [606960587]) (.prime (.palette 3 3 [145, 157, 175, 236] [1085900701]) (.composite (.prime (.palette 3 3 [143, 149, 160, 187] [1894434793]) (.palette 3 3 [137, 139, 142, 145, 152] [397557209])))))) .size) (.composite (.prime (.exponent 6 (.palette 3 3 [136, 143, 155, 172, 227] []) .size) (.prime (.exponent 6 (.composite (.prime (.palette 3 3 [141, 147, 155, 177] [2336778331]) .size)) .size) .size))))))))))))))))))))))))))))))))) (.exponent 5 (.palette 3 3 [69, 75, 82, 92, 113, 193] []) .size)) (.cut 0)))) (.exponent 4 (.palette 3 3 [66, 72, 80, 91, 109, 149, 366] []) .size)) _ (by decide) (by decide) (by decide)

theorem node4268 : (⟨[⟨3,3,true⟩,⟨7,1,true⟩,⟨23,1,true⟩,⟨29,1,true⟩,⟨31,1,false⟩],33,7⟩ : Box).ClosedBelow (10^21) :=
  sound (cuts := [(⟨[⟨3,3,true⟩,⟨7,1,true⟩,⟨23,1,true⟩,⟨29,1,true⟩,⟨31,1,true⟩,⟨37,1,false⟩],39,6⟩ : Box),(⟨[⟨3,3,true⟩,⟨7,1,true⟩,⟨23,1,true⟩,⟨29,1,true⟩,⟨31,1,true⟩],45,7⟩ : Box)]) (List.forall_mem_cons.mpr ⟨node4264,(List.forall_mem_cons.mpr ⟨node4263,(by simp)⟩)⟩) (.exponent 4 (.composite (.composite (.prime (.cut 0) (.composite (.prime (.exponent 5 (.palette 3 3 [135, 170, 235, 387, 993, 16189] []) (.exponent 5 (.prime (.exponent 6 (.palette 3 3 [81, 93, 112, 155, 394] [29786782309]) .size) (.composite (.prime (.exponent 6 (.palette 3 3 [79, 88, 101, 130, 253] []) .size) (.composite (.composite (.prime (.exponent 6 (.palette 3 3 [77, 83, 92, 109, 167] []) .size) (.composite (.composite (.prime (.exponent 6 (.palette 3 3 [76, 80, 85, 94, 121] []) .size) (.prime (.palette 3 3 [75, 78, 80, 84, 90] [519187267]) .size)))))))))) .size)) (.prime (.exponent 5 (.composite (.prime (.exponent 6 (.palette 3 3 [166, 221, 343, 814, 9907] []) (.exponent 6 (.palette 3 3 [76, 84, 95, 118, 210] [9622338581]) .size)) (.composite (.composite (.prime (.exponent 6 (.palette 3 3 [162, 208, 314, 682, 6558] []) (.exponent 6 (.palette 3 3 [73, 77, 83, 93, 123] []) .size)) (.composite (.composite (.prime (.exponent 6 (.palette 3 3 [158, 201, 291, 589, 4761] []) (.exponent 6 (.palette 3 3 [70, 72, 74, 76, 80] [19423078909]) .size)) (.prime (.exponent 6 (.palette 3 3 [157, 195, 273, 530, 3556] []) .size) (.composite (.composite (.prime (.exponent 6 (.composite (.prime (.exponent 7 (.palette 3 3 [188, 257, 465, 2613] []) .size) (.prime (.palette 3 3 [186, 248, 430, 2084] [25985519]) (.composite (.composite (.prime (.exponent 7 (.palette 3 3 [183, 238, 390, 1569] [64713021353]) .size) (.composite (.prime (.exponent 7 (.palette 3 3 [180, 229, 352, 1227] []) .size) (.composite (.composite (.prime (.palette 3 3 [177, 217, 319, 988] [90163583]) (.composite (.composite (.composite (.prime (.palette 3 3 [173, 208, 296, 822] [95361671]) (.composite (.prime (.exponent 7 (.palette 3 3 [172, 204, 282, 732] []) .size) (.prime (.exponent 7 (.palette 3 3 [171, 200, 271, 654] [86376158529]) .size) (.composite (.prime (.palette 3 3 [169, 196, 259, 530] [109356341]) (.prime (.palette 3 3 [168, 193, 238, 433] [961843043]) (.composite (.prime (.exponent 7 (.palette 3 3 [167, 183, 217, 344] []) .size) (.composite (.composite (.composite (.composite (.composite (.composite (.prime (.palette 3 3 [162, 174, 197, 280] [82485081]) (.composite (.prime (.exponent 7 (.palette 3 3 [161, 170, 188, 238] []) .size) (.composite (.composite (.prime (.palette 3 3 [159, 167, 176, 207] [1114133551]) (.prime (.palette 3 3 [158, 162, 168, 180] [763067733]) .size)))))))))))))))))))))))))))))))))))) .size) (.composite (.prime (.exponent 6 (.palette 3 3 [152, 184, 244, 418, 1967] []) .size) (.prime (.exponent 6 (.composite (.composite (.prime (.exponent 7 (.palette 3 3 [179, 231, 373, 1440] [71007481187]) .size) (.composite (.prime (.palette 3 3 [177, 222, 337, 1126] [1111440031]) (.composite (.composite (.prime (.palette 3 3 [173, 211, 305, 907] [1096451157]) (.composite (.composite (.composite (.prime (.exponent 7 (.palette 3 3 [170, 202, 284, 754] []) .size) (.composite (.prime (.exponent 7 (.palette 3 3 [168, 198, 270, 671] []) .size) (.prime (.exponent 7 (.palette 3 3 [167, 194, 260, 600] [13649536491]) .size) (.composite (.prime (.palette 3 3 [166, 191, 248, 487] [51979239]) (.prime (.exponent 7 (.palette 3 3 [165, 187, 228, 397] [108603412897]) .size) (.composite (.prime (.exponent 7 (.palette 3 3 [163, 178, 208, 316] []) .size) (.composite (.composite (.composite (.composite (.composite (.composite (.prime (.palette 3 3 [159, 169, 189, 257] [1009907699]) (.composite (.prime (.palette 3 3 [157, 165, 180, 219] [765278383]) (.composite (.composite (.prime (.palette 3 3 [156, 162, 169, 190] [186617829]) (.prime (.palette 3 3 [155, 157, 161, 166] [692449607]) .size))))))))))))))))))))))))))))))))) .size) (.composite (.composite (.prime (.exponent 6 (.composite (.prime (.palette 3 3 [173, 216, 324, 1040] [1428082297]) (.composite (.composite (.prime (.exponent 7 (.palette 3 3 [170, 205, 293, 838] []) .size) (.composite (.composite (.composite (.prime (.exponent 7 (.palette 3 3 [166, 197, 273, 697] []) .size) (.composite (.prime (.palette 3 3 [165, 193, 260, 620] [916619551]) (.prime (.palette 3 3 [164, 189, 250, 554] [30946317]) (.composite (.prime (.exponent 7 (.palette 3 3 [162, 186, 239, 450] []) .size) (.prime (.exponent 7 (.palette 3 3 [162, 182, 219, 367] [134433357639]) .size) (.composite (.prime (.exponent 7 (.palette 3 3 [160, 173, 200, 292] []) .size) (.composite (.composite (.composite (.composite (.composite (.composite (.prime (.palette 3 3 [156, 165, 181, 237] [956019013]) (.composite (.prime (.palette 3 3 [154, 161, 173, 202] [1246002921]) (.composite (.composite (.prime (.exponent 7 (.palette 3 3 [153, 158, 162, 175] []) .size) .size))))))))))))))))))))))))))))) .size) (.composite (.prime (.exponent 6 (.palette 3 3 [148, 168, 202, 286, 798] []) .size) (.composite (.composite (.prime (.exponent 6 (.palette 3 3 [146, 162, 189, 257, 619] []) .size) (.composite (.composite (.composite (.prime (.exponent 6 (.palette 3 3 [143, 156, 180, 234, 505] []) .size) (.composite (.prime (.exponent 6 (.palette 3 3 [142, 154, 174, 221, 434] []) .size) (.prime (.exponent 6 (.composite (.prime (.palette 3 3 [152, 170, 209, 345] [834024649]) (.prime (.palette 3 3 [151, 167, 192, 281] [1609722927]) (.composite (.prime (.palette 3 3 [150, 159, 175, 224] [1784959411]) (.composite (.composite (.composite (.composite (.composite (.composite (.prime (.palette 3 3 [146, 151, 159, 182] [1160195709]) (.composite (.prime (.palette 3 3 [144, 147, 152, 155] [1525389953]) .size)))))))))))))) .size) (.composite (.prime (.exponent 6 (.palette 3 3 [140, 150, 165, 188, 271] []) .size) (.prime (.exponent 6 (.composite (.prime (.palette 3 3 [148, 156, 170, 211] [966470137]) (.composite (.composite (.composite (.composite (.composite (.composite (.prime (.palette 3 3 [143, 148, 154, 172] [469681303]) .size))))))))) .size) (.composite (.prime (.exponent 6 (.palette 3 3 [139, 142, 146, 152, 166] []) .size) .size))))))))))))))))))))))))))))))))))) (.exponent 5 (.palette 3 3 [71, 78, 86, 98, 124, 230] []) .size)) (.cut 1))))))) (.exponent 4 (.palette 3 3 [70, 77, 88, 106, 139, 225, 861] []) .size)) _ (by decide) (by decide) (by decide)

theorem node4269 : (⟨[⟨3,3,true⟩,⟨7,1,true⟩,⟨23,1,true⟩,⟨29,2,false⟩],31,8⟩ : Box).ClosedBelow (10^21) :=
  sound (cuts := []) (by simp) (.exponent 3 (.prime (.exponent 4 (.composite (.composite (.prime (.exponent 5 (.composite (.prime (.exponent 6 (.palette 3 3 [89, 107, 142, 233, 920] []) .size) (.prime (.exponent 6 (.palette 3 3 [88, 104, 130, 194, 618] [19199193111, 57597579333]) .size) (.composite (.prime (.exponent 6 (.composite (.composite (.prime .primitive (.composite (.composite (.prime .primitive (.palette 3 3 [87, 95, 107, 132, 239] [1352349977]))))))) .size) (.composite (.composite (.prime (.exponent 6 (.palette 3 3 [85, 93, 107, 136, 262] []) .size) (.composite (.composite (.prime (.exponent 6 (.palette 3 3 [83, 90, 99, 118, 190] [7603009621]) .size) (.prime (.exponent 6 (.palette 3 3 [82, 87, 93, 106, 142] []) .size) (.composite (.composite (.prime (.palette 3 3 [81, 84, 88, 93, 104] []) .size))))))))))))))) .size) (.composite (.prime (.exponent 5 (.palette 3 3 [77, 87, 101, 126, 184, 558] []) .size) (.prime (.exponent 5 (.composite (.prime (.exponent 6 (.composite (.composite (.prime .primitive (.composite (.composite (.prime .primitive (.palette 3 3 [84, 91, 102, 122, 206] [1322948183]))))))) .size) (.composite (.composite (.prime (.exponent 6 (.palette 3 3 [82, 90, 102, 126, 226] []) .size) (.composite (.composite (.prime (.exponent 6 (.palette 3 3 [80, 86, 94, 109, 164] [6907182939]) .size) (.prime (.exponent 6 (.palette 3 3 [80, 84, 89, 98, 122] []) .size) (.composite (.composite (.prime (.palette 3 3 [78, 81, 83, 86, 90] []) .size)))))))))))) .size) (.composite (.prime (.exponent 5 (.composite (.composite (.prime (.exponent 6 (.palette 3 3 [81, 88, 99, 121, 206] []) .size) (.composite (.composite (.prime (.exponent 6 (.palette 3 3 [79, 84, 91, 104, 150] []) .size) (.prime (.exponent 6 (.palette 3 3 [79, 82, 86, 94, 112] []) .size) .size))))))) .size) (.composite (.composite (.prime (.exponent 5 (.palette 3 3 [74, 77, 82, 88, 98, 133] []) .size) (.composite (.composite (.prime (.exponent 5 (.prime (.exponent 6 (.palette 3 3 [75, 77, 80, 84, 89] []) .size) .size) .size) .size)))))))))))))) .size) (.composite (.composite (.prime (.exponent 4 (.composite (.prime (.exponent 5 (.palette 3 3 [75, 84, 97, 118, 168, 467] []) .size) (.prime (.exponent 5 (.composite (.prime (.exponent 6 (.palette 3 3 [81, 91, 105, 138, 286] [27836609429]) .size) (.composite (.composite (.prime (.exponent 6 (.palette 3 3 [79, 86, 96, 115, 189] []) .size) (.composite (.composite (.prime (.exponent 6 (.palette 3 3 [78, 83, 89, 100, 137] [29757621857]) .size) (.prime (.exponent 6 (.palette 3 3 [77, 80, 83, 90, 102] [41599109501, 9224408183]) .size) .size))))))))) .size) (.composite (.prime (.exponent 5 (.composite (.composite (.prime (.exponent 6 (.palette 3 3 [78, 84, 93, 110, 173] []) .size) (.composite (.composite (.prime (.exponent 6 (.palette 3 3 [76, 81, 86, 95, 125] []) .size) (.prime (.exponent 6 (.palette 3 3 [76, 78, 81, 86, 93] [39735694227]) .size) .size))))))) .size) (.composite (.composite (.prime (.exponent 5 (.palette 3 3 [72, 74, 78, 83, 90, 111] []) .size) .size)))))))) .size) (.composite (.prime (.exponent 4 (.palette 3 3 [67, 73, 80, 88, 101, 131, 258] []) .size) (.prime (.exponent 4 (.composite (.prime (.exponent 5 (.composite (.composite (.prime (.exponent 6 (.palette 3 3 [76, 81, 89, 102, 149] []) .size) (.composite (.composite (.prime (.palette 3 3 [74, 78, 82, 88, 108] [748320267]) .size)))))) .size) (.composite (.composite (.prime (.exponent 5 (.palette 3 3 [70, 72, 75, 79, 83, 96] []) .size) .size))))) .size) (.composite (.prime (.exponent 4 (.composite (.composite (.prime (.exponent 5 (.palette 3 3 [69, 71, 74, 76, 80, 87] []) .size) .size))) .size) .size))))))))) .size) _ (by decide) (by decide) (by decide)

theorem node4270 : (⟨[⟨3,3,true⟩,⟨7,1,true⟩,⟨23,1,true⟩,⟨31,1,true⟩,⟨37,1,true⟩],49,7⟩ : Box).ClosedBelow (10^21) :=
  sound (cuts := []) (by simp) (.composite (.composite (.prime (.exponent 5 (.palette 3 3 [124, 145, 180, 250, 470, 3027] []) .size) (.composite (.composite (.prime (.exponent 5 (.prime (.exponent 6 (.palette 3 3 [140, 169, 227, 400, 2031] []) .size) (.composite (.composite (.prime (.exponent 6 (.composite (.prime (.palette 3 3 [163, 213, 352, 1492] [915032073]) (.prime (.palette 3 3 [162, 206, 325, 1190] [1353921671]) (.composite (.composite (.prime (.palette 3 3 [159, 197, 294, 896] [1251092177]) (.composite (.prime (.palette 3 3 [157, 190, 266, 701] [1904904101]) (.composite (.composite (.prime (.palette 3 3 [154, 180, 241, 564] [801322647]) (.composite (.composite (.composite (.prime (.palette 3 3 [151, 173, 224, 469] [1542678239]) (.composite (.prime (.palette 3 3 [149, 169, 213, 418] [601323283]) (.prime (.palette 3 3 [148, 166, 205, 373] [527992361]) (.composite (.prime (.palette 3 3 [147, 163, 196, 303] [1635902269]) (.prime (.palette 3 3 [146, 160, 180, 247] [1042696987]) (.composite (.prime (.palette 3 3 [145, 152, 164, 196] [1942430191]) (.composite (.composite (.composite (.composite (.composite (.composite (.prime (.palette 3 3 [141, 145, 149, 160] [478217729]) .size)))))))))))))))))))))))))))))) .size) (.composite (.prime (.exponent 6 (.palette 3 3 [136, 160, 202, 316, 1123] []) .size) (.prime (.exponent 6 (.palette 3 3 [136, 155, 192, 282, 822] []) .size) (.composite (.composite (.prime (.exponent 6 (.composite (.prime (.palette 3 3 [150, 179, 245, 594] [2372119073]) (.composite (.composite (.prime (.palette 3 3 [148, 170, 222, 479] [1232842731]) (.composite (.composite (.composite (.prime (.palette 3 3 [145, 163, 206, 398] [2235142547]) (.composite (.prime (.palette 3 3 [143, 160, 196, 354] [2171279159]) (.prime (.palette 3 3 [142, 157, 189, 316] [726775253]) (.composite (.prime (.palette 3 3 [141, 154, 180, 257] [164293337]) (.prime (.palette 3 3 [140, 151, 165, 209] [1532123551]) (.composite (.prime (.palette 3 3 [139, 144, 151, 167] [816729443]) .size))))))))))))))))) .size) (.composite (.prime (.exponent 6 (.palette 3 3 [132, 146, 168, 216, 456] []) .size) (.composite (.composite (.prime (.exponent 6 (.palette 3 3 [130, 140, 157, 194, 353] []) .size) (.composite (.composite (.composite (.prime (.exponent 6 (.palette 3 3 [128, 136, 149, 177, 288] []) .size) (.composite (.prime (.exponent 6 (.palette 3 3 [127, 134, 145, 167, 247] []) .size) (.prime (.exponent 6 (.composite (.prime (.palette 3 3 [132, 141, 158, 197] [2019174641]) (.prime (.palette 3 3 [131, 138, 145, 161] [21817543]) .size))) .size) (.composite (.prime (.exponent 6 (.palette 3 3 [126, 130, 137, 142, 155] []) .size) .size)))))))))))))))))))))))) .size) (.prime (.exponent 5 (.palette 3 3 [121, 137, 162, 211, 346, 1443] []) .size) (.composite (.composite (.prime (.exponent 5 (.composite (.prime (.exponent 6 (.palette 3 3 [133, 155, 194, 296, 989] []) .size) (.prime (.exponent 6 (.palette 3 3 [132, 150, 184, 265, 724] []) .size) (.composite (.composite (.prime (.exponent 6 (.composite (.prime (.palette 3 3 [146, 172, 229, 523] [7369488707, 5173963721]) (.composite (.composite (.prime (.palette 3 3 [143, 163, 208, 421] [7728908129, 6252221987]) (.composite (.composite (.composite (.prime (.palette 3 3 [140, 156, 193, 350] [4385443673, 4689079819]) (.composite (.prime (.palette 3 3 [139, 153, 184, 312] [2954250181, 395499343]) (.prime (.palette 3 3 [138, 150, 177, 279] [6678376927, 3100628381]) (.composite (.prime (.palette 3 3 [137, 148, 169, 226] [1443327083, 4329981249]) (.prime (.palette 3 3 [136, 145, 155, 184] [3358874109, 1609371127]) (.composite (.prime (.palette 3 3 [135, 138, 141, 147] [3314907337, 1477470811]) .size))))))))))))))))) .size) (.composite (.prime (.exponent 6 (.palette 3 3 [129, 141, 161, 203, 401] []) .size) (.composite (.composite (.prime (.exponent 6 (.palette 3 3 [127, 136, 150, 182, 311] []) .size) (.composite (.composite (.composite (.prime (.exponent 6 (.palette 3 3 [125, 132, 143, 166, 254] []) .size) (.composite (.prime (.exponent 6 (.prime (.palette 3 3 [130, 139, 157, 218] [893174519]) (.composite (.prime (.palette 3 3 [129, 136, 149, 177] [2104154211]) (.palette 3 3 [124, 128, 134, 137, 144] [2032431457])))) .size) (.prime (.exponent 6 (.composite (.prime (.palette 3 3 [128, 135, 148, 173] [5595483059, 5779022617]) .ratio)) .size) .size)))))))))))))))))) .size) (.composite (.prime (.exponent 5 (.palette 3 3 [118, 131, 148, 180, 257, 683] []) .size) (.prime (.exponent 5 (.palette 3 3 [118, 128, 143, 167, 220, 480] []) .size) (.composite (.composite (.prime (.exponent 5 (.composite (.prime (.exponent 6 (.palette 3 3 [125, 136, 152, 187, 340] []) .size) (.composite (.composite (.prime (.exponent 6 (.palette 3 3 [123, 130, 142, 168, 264] []) .size) (.composite (.composite (.composite (.prime (.exponent 6 (.palette 3 3 [121, 126, 136, 153, 215] []) .size) (.composite (.prime (.exponent 6 (.prime (.palette 3 3 [124, 131, 144, 185] [2517940427]) .ratio) .size) .ratio))))))))))) .size) (.composite (.prime (.exponent 5 (.palette 3 3 [115, 122, 129, 140, 164, 251] []) .size) (.composite (.composite (.prime (.exponent 5 (.palette 3 3 [114, 118, 123, 130, 144, 191] []) .size) .ratio))))))))))))))))))))) _ (by decide) (by decide) (by decide)

theorem node4271 : (⟨[⟨3,3,true⟩,⟨7,1,true⟩,⟨23,1,true⟩,⟨31,1,true⟩,⟨37,1,true⟩,⟨43,1,false⟩],45,6⟩ : Box).ClosedBelow (10^21) :=
  sound (cuts := []) (by simp) (.exponent 5 (.composite (.prime (.exponent 6 (.composite (.composite (.prime (.exponent 7 (.palette 3 3 [208, 316, 721, 7765] []) (.palette 3 3 [77, 84, 99, 146] [528671931])) (.composite (.composite (.prime (.exponent 7 (.palette 3 3 [202, 302, 641, 5796] []) (.palette 3 3 [73, 77, 83, 98] [924915419])) (.prime (.exponent 7 (.palette 3 3 [200, 289, 584, 4684] []) .size) (.composite (.composite (.prime (.exponent 7 (.palette 3 3 [196, 275, 534, 3617] [43115081697]) .size) (.composite (.prime (.exponent 7 (.palette 3 3 [193, 267, 492, 2920] []) .size) (.prime (.exponent 7 (.palette 3 3 [192, 258, 455, 2329] []) .size) (.composite (.composite (.prime (.exponent 7 (.palette 3 3 [188, 247, 412, 1753] [78676502061]) .size) (.composite (.prime (.exponent 7 (.palette 3 3 [185, 237, 372, 1371] []) .size) (.composite (.composite (.prime (.exponent 7 (.palette 3 3 [182, 225, 337, 1104] []) .size) (.composite (.composite (.composite (.prime (.exponent 7 (.palette 3 3 [178, 216, 313, 919] []) .size) (.composite (.prime (.palette 3 3 [177, 212, 298, 817] [111283879]) (.prime (.exponent 7 (.palette 3 3 [176, 208, 287, 731] [40258690853]) .size) (.composite (.prime (.exponent 7 (.palette 3 3 [174, 204, 274, 592] []) .size) (.prime (.exponent 7 (.palette 3 3 [173, 200, 251, 484] [46466914191]) .size) (.composite (.prime (.exponent 7 (.palette 3 3 [172, 190, 229, 385] []) .size) (.composite (.composite (.composite (.composite (.composite (.composite (.prime (.exponent 7 (.palette 3 3 [167, 181, 208, 313] [49768793757]) .size) (.composite (.prime (.exponent 7 (.palette 3 3 [165, 176, 199, 266] []) .size) (.composite (.composite (.prime (.palette 3 3 [164, 173, 187, 231] [1057829387]) (.prime (.palette 3 3 [163, 168, 178, 202] [1034725641]) (.composite (.composite (.composite (.composite (.prime (.palette 3 3 [160, 163, 167, 172] [303411351]) .size))))))))))))))))))))))))))))))))))))))))))))))))))) (.exponent 6 (.palette 3 3 [73, 79, 87, 105, 165] []) .size)) (.composite (.composite (.prime (.exponent 6 (.palette 3 3 [154, 196, 290, 604, 5140] []) (.exponent 6 (.palette 3 3 [69, 72, 77, 82, 96] []) .size)) (.composite (.composite (.prime (.exponent 6 (.prime (.exponent 7 (.palette 3 3 [189, 268, 521, 3731] []) .size) (.composite (.composite (.prime (.exponent 7 (.palette 3 3 [185, 255, 477, 2881] [76337737981]) .size) (.composite (.prime (.exponent 7 (.palette 3 3 [182, 247, 439, 2326] []) .size) (.prime (.exponent 7 (.palette 3 3 [181, 239, 406, 1855] []) .size) (.composite (.composite (.prime (.exponent 7 (.palette 3 3 [177, 229, 368, 1396] [76046511513]) .size) (.composite (.prime (.palette 3 3 [175, 220, 332, 1092] [1190099469]) (.composite (.composite (.prime (.exponent 7 (.palette 3 3 [172, 209, 301, 880] []) .size) (.composite (.composite (.composite (.prime (.palette 3 3 [168, 200, 279, 732] [58128791]) (.composite (.prime (.exponent 7 (.palette 3 3 [167, 196, 266, 651] []) .size) (.prime (.palette 3 3 [166, 192, 256, 582] [1091993009]) (.composite (.prime (.exponent 7 (.palette 3 3 [164, 189, 244, 472] []) .size) (.prime (.exponent 7 (.palette 3 3 [164, 185, 224, 385] [148356570803]) .size) (.composite (.prime (.palette 3 3 [162, 176, 205, 306] [958992679]) (.composite (.composite (.composite (.composite (.composite (.composite (.prime (.palette 3 3 [157, 168, 186, 249] [788566601]) (.composite (.prime (.palette 3 3 [156, 163, 178, 212] [304435517]) (.composite (.composite (.prime (.palette 3 3 [154, 160, 166, 184] [1190907071]) .size))))))))))))))))))))))))))))))))))))))) .size) (.prime (.exponent 6 (.palette 3 3 [150, 183, 252, 469, 2787] []) .size) (.composite (.composite (.prime (.exponent 6 (.composite (.prime (.exponent 7 (.palette 3 3 [176, 237, 412, 2048] []) .size) (.prime (.exponent 7 (.palette 3 3 [175, 229, 381, 1634] []) .size) (.composite (.composite (.prime (.palette 3 3 [172, 219, 345, 1229] [2242682027, 2071057921]) (.composite (.prime (.palette 3 3 [170, 211, 311, 961] [4491149191, 4159471253]) (.composite (.composite (.prime (.palette 3 3 [167, 200, 282, 775] [2827906637, 3826731751]) (.composite (.composite (.composite (.prime (.palette 3 3 [163, 192, 262, 644] [4227023589, 3367094447]) (.composite (.prime (.palette 3 3 [162, 188, 250, 573] [2030829793, 1435501219]) (.prime (.palette 3 3 [161, 184, 240, 512] [1222767091, 3668301273]) (.composite (.prime (.palette 3 3 [159, 181, 229, 415] [2395707279, 2530133677]) (.prime (.exponent 7 (.palette 3 3 [158, 178, 210, 339] [6367867577, 19103602731]) .size) (.composite (.prime (.palette 3 3 [157, 169, 192, 270] [2969110421, 4250343103]) (.composite (.composite (.composite (.composite (.composite (.composite (.prime (.palette 3 3 [153, 161, 174, 219] [3631875259, 1581649457]) (.composite (.prime (.palette 3 3 [151, 157, 167, 187] [4409716503, 3915173189]) (.palette 3 3 [147, 150, 154, 156, 162] [206330053, 618990159]))))))))))))))))))))))))))))))))) .size) (.composite (.prime (.exponent 6 (.palette 3 3 [145, 173, 225, 370, 1542] []) .size) (.prime (.exponent 6 (.palette 3 3 [144, 168, 213, 330, 1128] []) .size) (.composite (.composite (.prime (.exponent 6 (.composite (.prime (.palette 3 3 [163, 199, 287, 815] [1648633883, 4945901649]) (.composite (.composite (.prime (.palette 3 3 [160, 189, 260, 657] [1722169001, 5166507003]) (.composite (.composite (.composite (.prime (.palette 3 3 [157, 181, 241, 546] [1806064737, 5418194211]) (.composite (.prime (.palette 3 3 [155, 178, 230, 486] [595378989, 1786136967]) (.prime (.palette 3 3 [154, 174, 221, 434] [849779863, 2549339589]) (.composite (.prime (.exponent 7 (.palette 3 3 [153, 171, 211, 352] []) .size) (.prime (.palette 3 3 [152, 168, 194, 288] [2210403621, 1152401263]) (.composite (.prime (.palette 3 3 [151, 160, 177, 229] [1307913553, 3923740659]) (.composite (.composite (.composite (.composite (.composite (.composite (.prime (.palette 3 3 [146, 152, 160, 186] [1034313407, 3102940221]) (.palette 3 3 [142, 145, 148, 153, 158] [5345181889, 5077926467]))))))))))))))))))))))))) .size) (.composite (.prime (.exponent 6 (.palette 3 3 [141, 158, 186, 253, 625] []) .size) (.composite (.composite (.prime (.exponent 6 (.palette 3 3 [139, 152, 174, 227, 485] []) .size) (.composite (.composite (.composite (.prime (.exponent 6 (.palette 3 3 [136, 147, 166, 207, 396] []) .size) (.composite (.prime (.exponent 6 (.prime (.palette 3 3 [145, 161, 196, 340] [2041502831]) (.composite (.prime (.palette 3 3 [144, 158, 187, 275] [1747568699]) (.prime (.palette 3 3 [143, 155, 171, 225] [1053270957]) (.composite (.prime (.palette 3 3 [142, 147, 156, 179] [583258041]) .size)))))) .size) (.prime (.exponent 6 (.composite (.prime (.palette 3 3 [143, 157, 185, 270] [4186073611, 5435768353]) (.prime (.palette 3 3 [142, 154, 170, 220] [1626208093, 4878624279]) (.composite (.prime (.palette 3 3 [141, 146, 155, 175] [2955315369, 1743493627]) .size))))) .size) (.composite (.prime (.exponent 6 (.palette 3 3 [134, 141, 152, 166, 212] []) .size) (.prime (.exponent 6 (.composite (.prime (.palette 3 3 [139, 143, 150, 166] [3442303643, 2793547729]) .size)) .size) .size))))))))))))))))))))))))))))))))) (.exponent 5 (.composite (.prime (.exponent 6 (.palette 3 3 [74, 81, 90, 109, 180] []) .size) (.composite (.composite (.prime (.palette 3 3 [72, 76, 82, 92, 119] [140906827]) (.composite (.composite (.prime (.palette 3 3 [71, 74, 76, 79, 86] [26698789]) .size)))))))) .size)) _ (by decide) (by decide) (by decide)

theorem node4272 : (⟨[⟨3,3,true⟩,⟨7,1,true⟩,⟨23,1,true⟩,⟨31,1,true⟩,⟨43,1,true⟩],49,7⟩ : Box).ClosedBelow (10^21) :=
  sound (cuts := []) (by simp) (.composite (.composite (.prime (.exponent 5 (.palette 3 3 [121, 140, 173, 238, 436, 2605] []) .size) (.composite (.composite (.prime (.exponent 5 (.prime (.exponent 6 (.palette 3 3 [136, 163, 216, 371, 1747] []) .size) (.composite (.composite (.prime (.exponent 6 (.composite (.prime (.palette 3 3 [157, 203, 326, 1284] [1082722407]) (.prime (.palette 3 3 [156, 196, 302, 1024] [885178889]) (.composite (.composite (.prime (.palette 3 3 [153, 188, 273, 771] [1066157343]) (.composite (.prime (.palette 3 3 [151, 180, 246, 603] [1457736459]) (.composite (.composite (.prime (.palette 3 3 [148, 171, 223, 486] [65089273]) (.composite (.composite (.composite (.prime (.exponent 7 (.palette 3 3 [145, 164, 207, 404] []) .size) (.composite (.prime (.exponent 7 (.palette 3 3 [144, 161, 198, 359] []) .size) (.prime (.palette 3 3 [143, 158, 190, 321] [912918599]) (.composite (.prime (.palette 3 3 [142, 155, 182, 260] [718441971]) (.prime (.palette 3 3 [141, 152, 167, 213] [1469806133]) (.composite (.prime (.palette 3 3 [140, 144, 152, 169] [1352705569]) .size))))))))))))))))))))))) .size) (.composite (.prime (.exponent 6 (.palette 3 3 [132, 154, 192, 293, 967] []) .size) (.prime (.exponent 6 (.composite (.composite (.prime (.palette 3 3 [150, 182, 262, 707] [814598197]) (.composite (.prime (.palette 3 3 [148, 175, 236, 553] [2060793561]) (.composite (.composite (.prime (.palette 3 3 [145, 166, 214, 446] [2641139667]) (.composite (.composite (.composite (.prime (.palette 3 3 [142, 159, 199, 371] [2615800379]) (.composite (.prime (.palette 3 3 [141, 156, 189, 330] [2485795263]) (.prime (.palette 3 3 [140, 153, 182, 295] [831959021]) (.composite (.prime (.palette 3 3 [139, 150, 174, 239] [1698272209]) (.prime (.palette 3 3 [138, 148, 160, 195] [125452007]) (.composite (.prime (.palette 3 3 [137, 140, 145, 155] [687520651]) .size)))))))))))))))))))) .size) (.composite (.composite (.prime (.exponent 6 (.composite (.prime (.palette 3 3 [145, 171, 227, 511] [2632473807]) (.composite (.composite (.prime (.palette 3 3 [142, 162, 206, 412] [478614629]) (.composite (.composite (.composite (.prime (.palette 3 3 [139, 155, 191, 342] [2014707773]) (.composite (.prime (.palette 3 3 [138, 152, 182, 305] [621601881]) (.prime (.palette 3 3 [137, 149, 175, 272] [1701374427]) (.composite (.prime (.palette 3 3 [136, 146, 167, 221] [775391383]) (.prime (.palette 3 3 [135, 144, 153, 180] [1025713009]) .ratio))))))))))))))) .size) (.composite (.prime (.exponent 6 (.palette 3 3 [128, 141, 159, 201, 392] []) .size) (.composite (.composite (.prime (.exponent 6 (.palette 3 3 [126, 135, 149, 180, 304] []) .size) (.composite (.composite (.composite (.prime (.exponent 6 (.palette 3 3 [124, 131, 142, 164, 248] []) .size) (.composite (.prime (.exponent 6 (.palette 3 3 [123, 129, 137, 155, 213] []) .size) (.prime (.exponent 6 (.composite (.prime (.palette 3 3 [127, 134, 146, 169] [409944319]) .ratio)) .size) .size)))))))))))))))))))))) .size) (.prime (.exponent 5 (.palette 3 3 [118, 133, 156, 201, 321, 1242] []) .size) (.composite (.composite (.prime (.exponent 5 (.composite (.prime (.exponent 6 (.palette 3 3 [129, 149, 184, 275, 851] []) .size) (.prime (.exponent 6 (.composite (.composite (.prime (.palette 3 3 [145, 175, 245, 623] [5098667263, 6227130109]) (.composite (.prime (.palette 3 3 [143, 168, 221, 487] [9004961899, 8877142337]) (.composite (.composite (.prime (.palette 3 3 [141, 159, 201, 392] [6563731993, 1553452619]) (.composite (.composite (.composite (.prime (.exponent 7 (.palette 3 3 [138, 153, 186, 326] []) .size) (.composite (.prime (.palette 3 3 [136, 150, 178, 290] [6502209117, 1368883991]) (.prime (.palette 3 3 [136, 147, 171, 259] [2677966119, 8033898357]) (.composite (.prime (.palette 3 3 [134, 144, 163, 210] [7069913171, 3071996153]) (.prime (.palette 3 3 [134, 142, 150, 172] [8354601173, 6926060159]) .size)))))))))))))))))) .size) (.composite (.composite (.prime (.exponent 6 (.composite (.prime (.palette 3 3 [140, 164, 213, 450] [6040636813, 8317724839]) (.composite (.composite (.prime (.palette 3 3 [138, 155, 193, 363] [9158503311, 7867138733]) (.composite (.composite (.composite (.prime (.palette 3 3 [135, 149, 179, 301] [115088407, 345265221]) (.composite (.prime (.palette 3 3 [134, 146, 171, 268] [5837727979, 7708998337]) (.prime (.palette 3 3 [133, 143, 164, 240] [7342540593, 2419250579]) (.composite (.prime (.palette 3 3 [132, 140, 157, 194] [7159680997, 1870671791]) .ratio)))))))))))))) .size) (.composite (.prime (.exponent 6 (.palette 3 3 [125, 136, 153, 188, 345] []) .size) (.composite (.composite (.prime (.exponent 6 (.palette 3 3 [123, 131, 143, 169, 268] []) .size) (.composite (.composite (.composite (.prime (.exponent 6 (.palette 3 3 [121, 127, 136, 154, 218] []) .size) (.composite (.prime (.exponent 6 (.prime (.palette 3 3 [125, 132, 145, 187] [2076720281]) .ratio) .size) .ratio))))))))))))))))) .size) (.composite (.prime (.exponent 5 (.palette 3 3 [115, 127, 143, 171, 238, 588] []) .size) (.prime (.exponent 5 (.composite (.composite (.prime (.exponent 6 (.composite (.prime (.palette 3 3 [137, 159, 204, 413] [985713327, 2957139981]) (.composite (.composite (.prime (.exponent 7 (.palette 3 3 [135, 151, 185, 333] []) .size) (.composite (.composite (.composite (.prime (.palette 3 3 [132, 145, 172, 277] [2823308253, 8469924759]) (.composite (.prime (.palette 3 3 [131, 142, 163, 246] [6831307641, 9824662123]) (.prime (.palette 3 3 [130, 139, 157, 220] [6802245947, 9737477041]) .ratio)))))))))))) .size) (.composite (.prime (.exponent 6 (.palette 3 3 [123, 133, 148, 180, 317] []) .size) (.composite (.composite (.prime (.exponent 6 (.palette 3 3 [121, 128, 139, 162, 246] []) .size) (.composite (.composite (.composite (.prime (.exponent 6 (.palette 3 3 [119, 124, 132, 147, 200] []) .size) .ratio)))))))))))) .size) (.composite (.composite (.prime (.exponent 5 (.composite (.prime (.exponent 6 (.palette 3 3 [121, 131, 145, 173, 293] []) .size) (.composite (.composite (.prime (.exponent 6 (.palette 3 3 [119, 126, 135, 155, 227] []) .size) (.composite (.composite (.composite (.prime (.exponent 6 (.palette 3 3 [117, 122, 129, 142, 185] []) .size) .ratio))))))))) .size) (.composite (.prime (.exponent 5 (.palette 3 3 [112, 118, 124, 133, 152, 216] []) .size) .ratio)))))))))))))))))) _ (by decide) (by decide) (by decide)

theorem node4273 : (⟨[⟨3,3,true⟩,⟨7,1,true⟩,⟨23,1,true⟩,⟨31,1,true⟩],45,8⟩ : Box).ClosedBelow (10^21) :=
  sound (cuts := []) (by simp) (.composite (.prime (.exponent 4 (.composite (.composite (.prime (.exponent 5 (.palette 3 3 [119, 138, 169, 231, 417, 2383] []) .size) (.composite (.composite (.prime (.exponent 5 (.palette 3 3 [117, 134, 159, 209, 355, 1599] []) .size) (.prime (.exponent 5 (.palette 3 3 [117, 131, 152, 195, 307, 1136] []) .size) (.composite (.composite (.prime (.exponent 5 (.composite (.prime (.exponent 6 (.palette 3 3 [127, 146, 179, 263, 779] []) .size) (.prime (.exponent 6 (.composite (.composite (.prime (.palette 3 3 [142, 170, 235, 570] [1311827121]) (.composite (.prime (.palette 3 3 [140, 163, 212, 446] [771820293]) (.composite (.composite (.prime (.palette 3 3 [138, 155, 192, 359] [386304951]) (.composite (.composite (.composite (.prime (.palette 3 3 [135, 148, 178, 298] [490435327]) (.composite (.prime (.palette 3 3 [133, 145, 170, 266] [2462735539]) (.prime (.palette 3 3 [133, 143, 163, 237] [2350881033]) (.composite (.prime (.palette 3 3 [131, 140, 156, 192] [2108896157]) .ratio))))))))))))))))) .size) (.composite (.composite (.prime (.exponent 6 (.composite (.prime (.palette 3 3 [137, 159, 204, 412] [2546549891]) (.composite (.composite (.prime (.palette 3 3 [135, 151, 184, 332] [1774002977]) (.composite (.composite (.composite (.prime (.palette 3 3 [132, 144, 171, 276] [2326023449]) (.composite (.prime (.palette 3 3 [131, 142, 163, 245] [3222264453]) (.prime (.palette 3 3 [130, 139, 157, 219] [2744337951]) .ratio)))))))))))) .size) (.composite (.prime (.exponent 6 (.palette 3 3 [123, 133, 148, 180, 316] []) .size) (.composite (.composite (.prime (.exponent 6 (.palette 3 3 [121, 128, 139, 161, 245] []) .size) (.composite (.composite (.composite (.prime (.exponent 6 (.palette 3 3 [119, 124, 132, 147, 200] []) .size) .ratio))))))))))))))) .size) (.composite (.prime (.exponent 5 (.palette 3 3 [114, 124, 140, 166, 228, 538] []) .size) (.prime (.exponent 5 (.composite (.composite (.prime (.exponent 6 (.composite (.prime (.palette 3 3 [134, 154, 195, 378] [1673625089]) (.composite (.composite (.prime (.palette 3 3 [132, 146, 177, 304] [2301868683]) (.composite (.composite (.composite (.prime (.palette 3 3 [129, 140, 164, 253] [72165171]) (.composite (.prime (.palette 3 3 [128, 138, 156, 225] [568678487]) (.prime (.palette 3 3 [127, 135, 150, 201] [3646354229]) .ratio)))))))))))) .size) (.composite (.prime (.exponent 6 (.palette 3 3 [121, 130, 144, 172, 290] []) .size) (.composite (.composite (.prime (.exponent 6 (.palette 3 3 [119, 125, 135, 155, 225] []) .size) .ratio)))))))) .size) (.composite (.composite (.prime (.exponent 5 (.composite (.prime (.exponent 6 (.palette 3 3 [119, 128, 140, 166, 268] []) .size) (.composite (.composite (.prime (.exponent 6 (.palette 3 3 [117, 123, 131, 149, 207] []) .size) .ratio))))) .size) (.composite (.prime (.exponent 5 (.palette 3 3 [111, 116, 121, 129, 145, 197] []) .size) .ratio)))))))))))))))))) .size) (.composite (.composite (.prime (.exponent 4 (.palette 3 3 [104, 115, 131, 155, 201, 334, 1418] []) .size) (.composite (.composite (.prime (.exponent 4 (.prime (.exponent 5 (.palette 3 3 [112, 125, 144, 181, 274, 905] []) .size) (.composite (.composite (.prime (.exponent 5 (.composite (.prime (.exponent 6 (.palette 3 3 [121, 137, 166, 235, 620] []) .size) (.prime (.exponent 6 (.composite (.composite (.prime (.palette 3 3 [134, 157, 209, 454] [3085161613]) (.composite (.prime (.palette 3 3 [132, 151, 189, 355] [55895569]) (.composite (.composite (.prime (.palette 3 3 [130, 143, 171, 286] [978467643]) (.composite (.composite (.composite (.prime (.palette 3 3 [127, 137, 159, 238] [600289891]) (.composite (.prime (.palette 3 3 [126, 135, 151, 211] [3596752327]) .ratio)))))))))))))) .size) (.composite (.composite (.prime (.exponent 6 (.composite (.prime (.palette 3 3 [130, 147, 182, 328] [2753724503]) (.composite (.composite (.prime (.palette 3 3 [127, 140, 165, 264] [3769818941]) (.composite (.composite (.composite (.prime (.palette 3 3 [125, 134, 153, 220] [886111317]) .ratio))))))))) .size) (.composite (.prime (.exponent 6 (.palette 3 3 [117, 126, 137, 161, 251] []) .size) .ratio)))))))) .size) (.composite (.prime (.exponent 5 (.palette 3 3 [109, 119, 132, 154, 203, 428] []) .size) (.prime (.exponent 5 (.composite (.composite (.prime (.exponent 6 (.composite (.prime (.exponent 7 (.palette 3 3 [127, 143, 174, 301] []) .size) (.composite (.composite (.prime (.palette 3 3 [125, 136, 158, 242] [3494085439]) .ratio))))) .size) (.composite (.prime (.exponent 6 (.palette 3 3 [115, 123, 133, 154, 231] []) .size) .ratio))))) .size) (.composite (.composite (.prime (.exponent 5 (.composite (.prime (.exponent 6 .ratio .size) .ratio)) .size) .ratio)))))))))) .size) (.prime (.exponent 4 (.palette 3 3 [102, 110, 120, 136, 164, 231, 600] []) .size) (.composite (.composite (.prime (.exponent 4 (.composite (.prime (.exponent 5 (.palette 3 3 [107, 116, 128, 148, 191, 377] []) .size) (.prime (.exponent 5 (.composite (.composite (.prime (.exponent 6 (.composite (.prime (.palette 3 3 [123, 137, 163, 265] [8710569783, 9642851749]) .ratio)) .size) .ratio))) .size) .ratio))) .size) (.composite (.prime (.exponent 4 (.palette 3 3 [100, 106, 112, 121, 134, 159, 250] []) .size) .ratio)))))))))))))) _ (by decide) (by decide) (by decide)

theorem node4274 : (⟨[⟨3,3,true⟩,⟨7,1,true⟩,⟨23,1,true⟩,⟨31,1,true⟩],39,8⟩ : Box).ClosedBelow (10^21) :=
  sound (cuts := [(⟨[⟨3,3,true⟩,⟨7,1,true⟩,⟨23,1,true⟩,⟨31,1,true⟩,⟨43,1,true⟩],49,7⟩ : Box),(⟨[⟨3,3,true⟩,⟨7,1,true⟩,⟨23,1,true⟩,⟨31,1,true⟩],45,8⟩ : Box)]) (List.forall_mem_cons.mpr ⟨node4272,(List.forall_mem_cons.mpr ⟨node4273,(by simp)⟩)⟩) (.composite (.prime (.exponent 4 (.palette 3 3 [108, 127, 155, 202, 305, 685, 7007] []) (.exponent 4 (.prime (.exponent 5 (.composite (.prime (.exponent 6 (.palette 3 3 [73, 80, 88, 107, 170] [5825901663]) .size) (.composite (.composite (.prime (.palette 3 3 [72, 75, 81, 89, 113] [784685039, 2354055117]) (.composite (.composite (.prime (.palette 3 3 [70, 73, 75, 77, 82] [73308353, 219925059]) .size)))))))) .size) (.composite (.prime (.exponent 5 (.composite (.composite (.prime (.palette 3 3 [70, 74, 78, 85, 103] [39490753]) .size))) .size) .size))) .size)) (.prime (.exponent 4 (.composite (.prime (.exponent 5 (.composite (.composite (.prime (.exponent 6 (.palette 3 3 [147, 185, 268, 536, 4046] []) (.exponent 6 (.palette 3 3 [66, 68, 71, 73, 76] []) .size)) (.composite (.composite (.prime (.exponent 6 (.palette 3 3 [144, 178, 247, 463, 2937] []) .size) (.prime (.exponent 6 (.palette 3 3 [143, 173, 233, 416, 2194] []) .size) (.composite (.composite (.prime (.exponent 6 (.composite (.prime (.exponent 7 (.palette 3 3 [166, 219, 365, 1612] []) .size) (.prime (.palette 3 3 [165, 211, 338, 1286] [1653541213]) (.composite (.composite (.prime (.palette 3 3 [162, 202, 306, 968] [1254927851]) (.composite (.prime (.exponent 7 (.palette 3 3 [160, 195, 276, 757] []) .size) (.composite (.composite (.prime (.palette 3 3 [157, 185, 250, 610] [1708785421]) (.composite (.composite (.composite (.prime (.palette 3 3 [154, 177, 233, 507] [1790217637]) (.composite (.prime (.palette 3 3 [152, 174, 221, 451] [107936929]) (.prime (.exponent 7 (.palette 3 3 [151, 170, 213, 403] [155259457843]) .size) (.composite (.prime (.palette 3 3 [150, 167, 203, 327] [1934442447]) (.prime (.palette 3 3 [149, 164, 187, 267] [1125406841]) (.composite (.prime (.palette 3 3 [148, 156, 170, 212] [738518613]) (.composite (.composite (.composite (.composite (.composite (.composite (.prime (.palette 3 3 [144, 148, 155, 172] [1537167867]) .size)))))))))))))))))))))))))))))) .size) (.composite (.prime (.exponent 6 (.palette 3 3 [138, 163, 207, 328, 1213] []) .size) (.prime (.exponent 6 (.composite (.composite (.prime (.palette 3 3 [158, 197, 293, 888] [1317687929]) (.composite (.prime (.palette 3 3 [156, 189, 264, 695] [1974038637]) (.composite (.composite (.prime (.exponent 7 (.palette 3 3 [154, 179, 240, 560] []) .size) (.composite (.composite (.composite (.prime (.palette 3 3 [150, 172, 223, 465] [1161162423]) (.composite (.prime (.palette 3 3 [149, 169, 212, 414] [1622229771]) (.prime (.palette 3 3 [148, 165, 204, 370] [658464657]) (.composite (.prime (.palette 3 3 [147, 162, 195, 300] [1291953093]) (.prime (.palette 3 3 [146, 159, 179, 245] [191533139]) (.composite (.prime (.palette 3 3 [145, 151, 163, 195] [1714328647]) (.composite (.composite (.composite (.composite (.composite (.composite (.prime (.palette 3 3 [141, 144, 148, 158] [1088495913]) .size))))))))))))))))))))))))))) .size) (.composite (.composite (.prime (.exponent 6 (.composite (.prime (.palette 3 3 [153, 184, 254, 642] [997727579]) (.composite (.composite (.prime (.palette 3 3 [151, 175, 230, 517] [1422942313]) (.composite (.composite (.composite (.prime (.palette 3 3 [147, 168, 214, 430] [2185525281]) (.composite (.prime (.exponent 7 (.palette 3 3 [146, 164, 204, 383] []) .size) (.prime (.palette 3 3 [145, 161, 196, 342] [1632674519]) (.composite (.prime (.palette 3 3 [144, 158, 187, 277] [1550080451]) (.prime (.palette 3 3 [143, 155, 172, 226] [1373491173]) (.composite (.prime (.palette 3 3 [142, 147, 157, 180] [671599889]) .size))))))))))))))))) .size) (.composite (.prime (.exponent 6 (.palette 3 3 [134, 149, 172, 225, 492] []) .size) (.composite (.composite (.prime (.exponent 6 (.palette 3 3 [132, 143, 161, 202, 382] []) .size) (.composite (.composite (.composite (.prime (.exponent 6 (.palette 3 3 [130, 139, 153, 184, 311] []) .size) (.composite (.prime (.exponent 6 (.palette 3 3 [129, 137, 148, 173, 267] []) .size) (.prime (.exponent 6 (.composite (.prime (.palette 3 3 [135, 145, 164, 212] [131769163]) (.prime (.palette 3 3 [134, 142, 150, 173] [2412938269]) .size))) .size) (.composite (.prime (.exponent 6 (.palette 3 3 [127, 133, 140, 148, 167] []) .size) .size)))))))))))))))))))))))))))))) (.exponent 5 (.composite (.composite (.prime (.palette 3 3 [68, 70, 74, 78, 86] [2241089791, 2655613693]) .size))) .size)) (.cut 0))) (.exponent 4 (.composite (.prime (.exponent 5 (.palette 3 3 [66, 69, 72, 76, 81, 94] []) .size) .size)) .size)) (.cut 1)))) _ (by decide) (by decide) (by decide)

theorem node4275 : (⟨[⟨3,3,true⟩,⟨7,1,true⟩,⟨23,1,true⟩,⟨37,1,true⟩,⟨43,1,true⟩],49,7⟩ : Box).ClosedBelow (10^21) :=
  sound (cuts := []) (by simp) (.composite (.composite (.prime (.exponent 5 (.palette 3 3 [118, 135, 165, 224, 399, 2182] []) .size) (.composite (.composite (.prime (.exponent 5 (.prime (.exponent 6 (.composite (.composite (.prime (.palette 3 3 [156, 203, 340, 1464] [854112351]) (.composite (.prime (.exponent 7 (.palette 3 3 [154, 197, 313, 1182] []) .size) (.prime (.palette 3 3 [153, 190, 289, 943] [2019927029]) (.composite (.composite (.prime (.palette 3 3 [150, 182, 262, 709] [1261851923]) (.composite (.prime (.palette 3 3 [148, 175, 236, 555] [2064323599]) (.composite (.composite (.prime (.palette 3 3 [145, 166, 214, 447] [792073253]) (.composite (.composite (.composite (.prime (.palette 3 3 [142, 160, 199, 372] [2340913661]) (.composite (.prime (.palette 3 3 [141, 156, 189, 331] [1591323417]) (.prime (.palette 3 3 [140, 153, 182, 295] [1096653339]) (.composite (.prime (.palette 3 3 [139, 151, 174, 240] [634025431]) .ratio))))))))))))))))))))))) .size) (.composite (.composite (.prime (.exponent 6 (.composite (.prime (.palette 3 3 [150, 191, 298, 1076] [985811141]) (.prime (.exponent 7 (.palette 3 3 [149, 185, 276, 858] []) .size) (.composite (.composite (.prime (.palette 3 3 [146, 177, 250, 646] [2064966509]) (.composite (.prime (.palette 3 3 [144, 170, 225, 505] [2807074417]) (.composite (.composite (.prime (.palette 3 3 [142, 161, 204, 407] [66955099]) (.composite (.composite (.composite (.prime (.exponent 7 (.palette 3 3 [139, 155, 190, 338] []) .size) (.composite (.prime (.palette 3 3 [137, 152, 181, 301] [981175911]) (.prime (.palette 3 3 [137, 149, 174, 269] [2035944037]) (.composite (.prime (.palette 3 3 [135, 146, 166, 218] [1388591273]) .ratio)))))))))))))))))))) .size) (.composite (.prime (.exponent 6 (.palette 3 3 [128, 147, 181, 268, 810] []) .size) (.prime (.exponent 6 (.palette 3 3 [127, 143, 172, 239, 593] []) .size) (.composite (.composite (.prime (.exponent 6 (.composite (.prime (.palette 3 3 [139, 161, 208, 428] [2122780541]) (.composite (.composite (.prime (.palette 3 3 [136, 153, 188, 345] [2018146527]) (.composite (.composite (.composite (.prime (.palette 3 3 [133, 146, 175, 287] [3334368999]) (.composite (.prime (.exponent 7 (.palette 3 3 [132, 143, 166, 255] []) .size) (.prime (.palette 3 3 [131, 141, 160, 228] [480517601]) .ratio)))))))))))) .size) (.composite (.prime (.exponent 6 (.palette 3 3 [124, 134, 150, 184, 328] []) .size) (.composite (.composite (.prime (.exponent 6 (.palette 3 3 [122, 129, 141, 165, 255] []) .size) (.composite (.composite (.composite (.prime (.exponent 6 .ratio .size) .ratio))))))))))))))))))) .size) (.prime (.exponent 5 (.composite (.composite (.prime (.exponent 6 (.composite (.prime (.palette 3 3 [149, 189, 293, 1040] [7562563793, 4641862259]) (.prime (.palette 3 3 [148, 183, 271, 830] [7973378111, 5874305213]) (.composite (.composite (.prime (.palette 3 3 [145, 175, 246, 624] [629172697, 1887518091]) (.composite (.prime (.palette 3 3 [143, 168, 222, 488] [1685949261, 5057847783]) (.composite (.composite (.prime (.palette 3 3 [141, 160, 201, 393] [4309578447, 3905820781]) (.composite (.composite (.composite (.prime (.palette 3 3 [138, 153, 187, 327] [3861129559, 2560474117]) (.composite (.prime (.palette 3 3 [136, 150, 178, 291] [8175002923, 6479179649]) (.prime (.palette 3 3 [136, 147, 171, 260] [7578259441, 4688949203]) .ratio)))))))))))))))))) .size) (.composite (.prime (.exponent 6 (.palette 3 3 [127, 146, 179, 264, 783] []) .size) (.prime (.exponent 6 (.palette 3 3 [126, 142, 170, 235, 573] []) .size) (.composite (.composite (.prime (.exponent 6 (.composite (.prime (.palette 3 3 [137, 159, 204, 414] [1140961193, 3422883579]) (.composite (.composite (.prime (.palette 3 3 [135, 151, 185, 334] [7027634371, 10467709513]) (.composite (.composite (.composite (.prime (.palette 3 3 [132, 145, 172, 277] [9731085227, 7962868481]) (.composite (.prime (.palette 3 3 [131, 142, 164, 247] [8189585519, 3338369357]) .ratio))))))))))) .size) (.composite (.prime (.exponent 6 (.palette 3 3 [123, 133, 149, 180, 317] []) .size) (.composite (.composite (.prime (.exponent 6 (.palette 3 3 [121, 128, 139, 162, 246] []) .size) .ratio)))))))))))))) .size) (.composite (.composite (.prime (.exponent 5 (.composite (.prime (.exponent 6 (.palette 3 3 [124, 142, 174, 251, 713] []) .size) (.prime (.exponent 6 (.palette 3 3 [124, 139, 165, 225, 522] []) .size) (.composite (.composite (.prime (.exponent 6 (.composite (.prime (.palette 3 3 [134, 154, 195, 377] [1202332119, 3606996357]) (.composite (.composite (.prime (.palette 3 3 [132, 146, 177, 304] [9362575293, 4802785079]) (.composite (.composite (.composite (.prime (.palette 3 3 [129, 140, 164, 253] [3309283541, 9927850623]) (.composite (.prime (.palette 3 3 [128, 137, 156, 225] [10670901777, 8727764531]) .ratio))))))))))) .size) (.composite (.prime (.exponent 6 (.palette 3 3 [121, 130, 144, 172, 289] []) .size) (.composite (.composite (.prime (.exponent 6 (.palette 3 3 [119, 125, 135, 155, 224] []) .size) .ratio))))))))))) .size) (.composite (.prime (.exponent 5 (.palette 3 3 [112, 122, 137, 162, 218, 492] []) .size) (.prime (.exponent 5 (.palette 3 3 [112, 120, 131, 150, 187, 346] []) .size) (.composite (.composite (.prime (.exponent 5 (.composite (.prime (.exponent 6 (.palette 3 3 [117, 125, 136, 159, 245] []) .size) .ratio)) .size) .ratio)))))))))))))))) _ (by decide) (by decide) (by decide)

theorem node4276 : (⟨[⟨3,3,true⟩,⟨7,1,true⟩,⟨23,1,true⟩,⟨37,1,true⟩],45,8⟩ : Box).ClosedBelow (10^21) :=
  sound (cuts := []) (by simp) (.composite (.prime (.exponent 4 (.composite (.composite (.prime (.exponent 5 (.palette 3 3 [116, 133, 162, 217, 381, 1997] []) .size) (.composite (.composite (.prime (.exponent 5 (.palette 3 3 [114, 129, 153, 197, 325, 1339] []) .size) (.prime (.exponent 5 (.composite (.composite (.prime (.exponent 6 (.composite (.prime (.palette 3 3 [146, 184, 281, 952] [2135064191]) (.prime (.palette 3 3 [145, 177, 260, 759] [3245165937]) (.composite (.composite (.prime (.palette 3 3 [142, 170, 235, 571] [1918855159]) (.composite (.prime (.palette 3 3 [140, 163, 212, 447] [1154355907]) (.composite (.composite (.prime (.palette 3 3 [138, 155, 192, 360] [3067289569]) (.composite (.composite (.composite (.prime (.palette 3 3 [135, 148, 179, 299] [1190699993]) (.composite (.prime (.palette 3 3 [133, 145, 170, 266] [3222630981]) .ratio))))))))))))))))) .size) (.composite (.prime (.exponent 6 (.palette 3 3 [125, 143, 174, 252, 716] []) .size) (.prime (.exponent 6 (.palette 3 3 [124, 139, 165, 225, 524] []) .size) (.composite (.composite (.prime (.exponent 6 (.composite (.prime (.palette 3 3 [134, 154, 195, 379] [790893351]) (.composite (.composite (.prime (.palette 3 3 [132, 147, 177, 305] [2862781997]) (.composite (.composite (.composite (.prime (.palette 3 3 [129, 140, 164, 254] [3342977989]) .ratio))))))))) .size) (.composite (.prime (.exponent 6 (.palette 3 3 [121, 130, 144, 173, 290] []) .size) .ratio))))))))))) .size) (.composite (.composite (.prime (.exponent 5 (.composite (.prime (.exponent 6 (.palette 3 3 [122, 139, 168, 241, 652] []) .size) (.prime (.exponent 6 (.palette 3 3 [122, 136, 160, 215, 477] []) .size) (.composite (.composite (.prime (.exponent 6 (.composite (.prime (.palette 3 3 [131, 150, 186, 345] [4223308633]) (.composite (.composite (.prime (.palette 3 3 [129, 142, 169, 278] [4033728851]) .ratio))))) .size) (.composite (.prime (.exponent 6 (.palette 3 3 [118, 127, 140, 165, 264] []) .size) .ratio)))))))) .size) (.composite (.prime (.exponent 5 (.palette 3 3 [110, 120, 134, 157, 209, 450] []) .size) (.prime (.exponent 5 (.palette 3 3 [110, 118, 128, 145, 178, 316] []) .size) .ratio))))))))))))) .size) (.composite (.composite (.prime (.exponent 4 (.palette 3 3 [102, 112, 126, 148, 189, 306, 1188] []) .size) (.composite (.composite (.prime (.exponent 4 (.prime (.exponent 5 (.composite (.composite (.prime (.exponent 6 (.composite (.prime (.palette 3 3 [138, 170, 250, 758] [894451683]) (.prime (.palette 3 3 [137, 164, 232, 605] [1375588941]) (.composite (.composite (.prime (.palette 3 3 [134, 157, 210, 455] [388550267]) (.composite (.prime (.palette 3 3 [132, 151, 189, 356] [863960471]) (.composite (.composite (.prime (.palette 3 3 [130, 144, 171, 287] [483139837]) .ratio))))))))))) .size) (.composite (.prime (.exponent 6 (.palette 3 3 [119, 135, 161, 225, 571] []) .size) (.prime (.exponent 6 (.palette 3 3 [118, 131, 153, 201, 418] []) .size) (.composite (.composite (.prime (.exponent 6 (.composite (.prime (.palette 3 3 [127, 143, 174, 302] [1807682283]) .ratio)) .size) .ratio))))))))) .size) (.composite (.composite (.prime (.exponent 5 (.composite (.prime (.exponent 6 (.palette 3 3 [117, 131, 156, 215, 520] []) .size) (.prime (.exponent 6 (.palette 3 3 [116, 128, 148, 192, 380] []) .size) (.composite (.composite (.prime (.exponent 6 (.composite (.prime (.palette 3 3 [124, 139, 166, 275] [1283395989]) .ratio)) .size) .ratio)))))) .size) (.composite (.prime (.exponent 5 (.palette 3 3 [106, 115, 126, 145, 186, 359] []) .size) .ratio)))))) .size) (.prime (.exponent 4 (.composite (.composite (.prime (.exponent 5 (.composite (.prime (.exponent 6 (.palette 3 3 [116, 130, 154, 211, 502] []) .size) (.prime (.exponent 6 (.palette 3 3 [115, 127, 147, 188, 368] []) .size) .ratio))) .size) (.composite (.prime (.exponent 5 (.palette 3 3 [106, 114, 125, 144, 183, 347] []) .size) .ratio))))) .size) (.composite (.composite (.prime (.exponent 4 (.composite (.prime (.exponent 5 (.palette 3 3 [104, 112, 122, 139, 175, 316] []) .size) .ratio)) .size) .ratio)))))))))))) _ (by decide) (by decide) (by decide)

theorem node4277 : (⟨[⟨3,3,true⟩,⟨7,1,true⟩,⟨23,1,true⟩],39,9⟩ : Box).ClosedBelow (10^21) :=
  sound (cuts := []) (by simp) (.composite (.prime (.exponent 3 (.palette 3 3 [93, 103, 118, 139, 172, 244, 466, 3059] []) (.exponent 3 (.prime (.exponent 4 (.composite (.prime (.exponent 5 (.composite (.composite (.prime (.palette 3 3 [66, 68, 70, 72, 74] [858946461]) .size))) .size) .size)) .size) .size) .size)) (.prime (.exponent 3 (.composite (.prime (.exponent 4 (.composite (.composite (.prime (.exponent 5 (.palette 3 3 [113, 129, 156, 207, 354, 1718] []) .size) (.composite (.composite (.prime (.exponent 5 (.palette 3 3 [111, 125, 147, 188, 301, 1152] []) .size) (.prime (.exponent 5 (.composite (.composite (.prime (.exponent 6 (.composite (.prime (.palette 3 3 [140, 175, 260, 819] [511873169]) (.prime (.palette 3 3 [139, 169, 241, 653] [1330533503]) (.composite (.composite (.prime (.palette 3 3 [137, 161, 218, 492] [3153086361]) (.composite (.prime (.palette 3 3 [135, 155, 197, 384] [2314542093]) (.composite (.composite (.prime (.palette 3 3 [133, 147, 178, 310] [579095311]) .ratio))))))))))) .size) (.composite (.prime (.exponent 6 (.palette 3 3 [121, 137, 165, 234, 616] []) .size) (.prime (.exponent 6 (.composite (.composite (.prime (.palette 3 3 [134, 157, 209, 451] [3411294899]) (.composite (.prime (.palette 3 3 [132, 151, 188, 353] [1005386287]) (.composite (.composite (.prime (.palette 3 3 [130, 143, 171, 284] [4096427909]) .ratio)))))))) .size) (.composite (.composite (.prime (.exponent 6 (.composite (.prime (.palette 3 3 [129, 147, 181, 326] [2480642409]) .ratio)) .size) .ratio))))))))) .size) (.composite (.composite (.prime (.exponent 5 (.composite (.prime (.exponent 6 (.palette 3 3 [119, 134, 160, 223, 561] []) .size) (.prime (.exponent 6 (.composite (.composite (.prime (.palette 3 3 [131, 152, 199, 411] [1405889997]) (.composite (.prime (.palette 3 3 [129, 146, 180, 321] [3250247761]) .ratio))))) .size) (.composite (.composite (.prime (.exponent 6 (.composite (.prime (.palette 3 3 [126, 142, 173, 297] [3504461847]) .ratio)) .size) .ratio)))))) .size) (.composite (.prime (.exponent 5 (.palette 3 3 [108, 117, 129, 149, 193, 387] []) .size) (.prime (.exponent 5 .ratio .size) .ratio))))))))))))) .size) (.composite (.composite (.prime (.exponent 4 (.palette 3 3 [100, 109, 122, 143, 180, 284, 1022] []) .size) (.composite (.composite (.prime (.exponent 4 (.prime (.exponent 5 (.composite (.composite (.prime (.exponent 6 (.composite (.prime (.palette 3 3 [132, 162, 232, 652] [2516597997]) (.prime (.palette 3 3 [132, 156, 215, 520] [2122382819]) (.composite (.composite (.prime (.palette 3 3 [129, 150, 194, 391] [2141527253]) (.composite (.prime (.palette 3 3 [127, 144, 175, 306] [894007289]) .ratio)))))))) .size) (.composite (.prime (.exponent 6 (.palette 3 3 [115, 130, 153, 209, 491] []) .size) (.prime (.exponent 6 (.composite (.composite (.prime (.palette 3 3 [126, 145, 186, 359] [3278060487]) .ratio))) .size) .ratio)))))) .size) (.composite (.composite (.prime (.exponent 5 (.composite (.prime (.exponent 6 (.palette 3 3 [113, 127, 148, 199, 447] []) .size) (.prime (.exponent 6 (.composite (.composite (.prime (.palette 3 3 [123, 141, 178, 327] [3098958521]) .ratio))) .size) .ratio))) .size) (.composite (.prime (.exponent 5 (.palette 3 3 [104, 111, 121, 138, 173, 309] []) .size) .ratio)))))) .size) (.prime (.exponent 4 (.composite (.composite (.prime (.exponent 5 (.composite (.prime (.exponent 6 (.palette 3 3 [113, 126, 147, 196, 432] []) .size) (.prime (.exponent 6 (.composite (.composite (.prime (.palette 3 3 [122, 139, 175, 316] [2628293493, 7884880479]) .ratio))) .size) .ratio))) .size) .ratio))) .size) .ratio))))))))) .size) (.composite (.prime (.exponent 3 (.composite (.composite (.prime (.exponent 4 (.palette 3 3 [98, 107, 120, 139, 175, 271, 935] []) .size) (.composite (.composite (.prime (.exponent 4 (.palette 3 3 [97, 105, 115, 130, 157, 222, 597] []) .size) (.prime (.exponent 4 (.composite (.composite (.prime (.exponent 5 (.composite (.prime (.exponent 6 (.palette 3 3 [111, 123, 143, 187, 395] []) .size) .ratio)) .size) .ratio))) .size) .ratio))))))) .size) (.composite (.composite (.prime (.exponent 3 (.palette 3 3 [90, 95, 103, 112, 126, 151, 209, 529] []) .size) .ratio)))))))) _ (by decide) (by decide) (by decide)

theorem node4278 : (⟨[⟨3,3,true⟩,⟨7,1,true⟩,⟨23,1,true⟩,⟨31,1,false⟩],33,8⟩ : Box).ClosedBelow (10^21) :=
  sound (cuts := [(⟨[⟨3,3,true⟩,⟨7,1,true⟩,⟨23,1,true⟩,⟨31,1,true⟩,⟨37,1,true⟩,⟨43,1,false⟩],45,6⟩ : Box),(⟨[⟨3,3,true⟩,⟨7,1,true⟩,⟨23,1,true⟩,⟨31,1,true⟩,⟨37,1,true⟩],49,7⟩ : Box),(⟨[⟨3,3,true⟩,⟨7,1,true⟩,⟨23,1,true⟩,⟨31,1,true⟩],39,8⟩ : Box)]) (List.forall_mem_cons.mpr ⟨node4271,(List.forall_mem_cons.mpr ⟨node4270,(List.forall_mem_cons.mpr ⟨node4274,(by simp)⟩)⟩)⟩) (.exponent 3 (.composite (.composite (.prime (.exponent 4 (.composite (.prime (.exponent 5 (.palette 3 3 [130, 162, 221, 357, 879, 12689] []) (.exponent 5 (.prime (.exponent 6 (.palette 3 3 [77, 87, 103, 137, 309] [100828016671, 66484326493]) .size) (.composite (.prime (.exponent 6 (.palette 3 3 [76, 83, 93, 115, 198] [9700420497]) .size) (.composite (.composite (.prime (.exponent 6 (.palette 3 3 [74, 78, 85, 96, 131] []) .size) (.composite (.composite (.prime (.palette 3 3 [72, 75, 79, 83, 95] [1439455567, 1636551661]) .size))))))))) .size)) (.prime (.cut 0) (.composite (.prime (.exponent 5 (.composite (.composite (.prime (.exponent 6 (.palette 3 3 [151, 192, 281, 577, 4702] []) (.exponent 6 (.palette 3 3 [68, 71, 75, 79, 88] []) .size)) (.composite (.composite (.prime (.exponent 6 (.palette 3 3 [148, 185, 260, 499, 3414] []) .size) (.prime (.exponent 6 (.palette 3 3 [147, 179, 244, 448, 2549] []) .size) (.composite (.composite (.prime (.exponent 6 (.composite (.prime (.palette 3 3 [173, 230, 394, 1874] [1544996701]) (.prime (.exponent 7 (.palette 3 3 [171, 222, 364, 1495] []) .size) (.composite (.composite (.prime (.palette 3 3 [168, 213, 330, 1125] [1174180549]) (.composite (.prime (.exponent 7 (.palette 3 3 [166, 205, 298, 880] []) .size) (.composite (.composite (.prime (.exponent 7 (.palette 3 3 [163, 194, 270, 709] []) .size) (.composite (.composite (.composite (.prime (.palette 3 3 [160, 186, 251, 589] [1287998123]) (.composite (.prime (.palette 3 3 [158, 182, 239, 524] [1421423471]) (.prime (.palette 3 3 [157, 179, 230, 469] [1032115197]) (.composite (.prime (.palette 3 3 [156, 176, 219, 380] [1405024033]) (.prime (.palette 3 3 [155, 172, 201, 310] [182953239]) (.composite (.prime (.palette 3 3 [154, 164, 184, 247] [1330420987]) (.composite (.composite (.composite (.composite (.composite (.composite (.prime (.palette 3 3 [149, 156, 167, 201] [690393013]) (.composite (.prime (.palette 3 3 [148, 152, 159, 171] [798583321]) .size)))))))))))))))))))))))))))))))) .size) (.composite (.prime (.exponent 6 (.palette 3 3 [143, 169, 218, 354, 1410] []) .size) (.prime (.exponent 6 (.palette 3 3 [142, 164, 207, 316, 1032] []) .size) (.composite (.composite (.prime (.exponent 6 (.composite (.prime (.palette 3 3 [159, 194, 274, 746] [74103381]) (.composite (.composite (.prime (.palette 3 3 [156, 184, 248, 601] [1367456807]) (.composite (.composite (.composite (.prime (.palette 3 3 [153, 176, 231, 500] [1131442159]) (.composite (.prime (.palette 3 3 [152, 173, 220, 445] [849924323]) (.prime (.palette 3 3 [151, 169, 212, 397] [562623641]) (.composite (.prime (.palette 3 3 [149, 166, 202, 322] [820884589]) (.prime (.palette 3 3 [149, 163, 185, 263] [842378347]) (.composite (.prime (.exponent 7 (.palette 3 3 [147, 155, 169, 209] []) .size) (.composite (.composite (.composite (.composite (.composite (.composite (.prime (.palette 3 3 [143, 148, 153, 170] [1789726449]) .size)))))))))))))))))))))))) .size) (.composite (.prime (.exponent 6 (.palette 3 3 [138, 155, 181, 242, 572] []) .size) (.composite (.composite (.prime (.exponent 6 (.palette 3 3 [136, 149, 169, 217, 444] []) .size) (.composite (.composite (.composite (.prime (.exponent 6 (.palette 3 3 [134, 144, 161, 198, 362] []) .size) (.composite (.prime (.exponent 6 (.palette 3 3 [133, 142, 156, 187, 311] []) .size) (.prime (.exponent 6 (.composite (.prime (.palette 3 3 [140, 152, 177, 247] [178926437]) (.prime (.palette 3 3 [139, 149, 162, 202] [1363708851]) (.composite (.prime (.palette 3 3 [138, 142, 148, 160] [1567558183]) .size))))) .size) (.composite (.prime (.exponent 6 (.palette 3 3 [131, 138, 147, 159, 194] []) .size) (.prime (.exponent 6 (.composite (.prime (.palette 3 3 [136, 139, 144, 152] [1972946901]) .size)) .size) .size))))))))))))))))))))))))))))))) (.exponent 5 (.palette 3 3 [67, 70, 73, 78, 84, 100] []) .size)) (.cut 1)))))) (.exponent 4 (.palette 3 3 [65, 71, 78, 89, 107, 144, 342] []) .size)) (.cut 2)))) (.exponent 3 (.composite (.composite (.prime (.exponent 4 (.composite (.prime (.exponent 5 (.palette 3 3 [73, 81, 94, 113, 158, 409] []) .size) (.prime (.exponent 5 (.composite (.prime (.exponent 6 (.palette 3 3 [79, 88, 100, 129, 250] []) .size) (.composite (.composite (.prime (.exponent 6 (.palette 3 3 [77, 83, 92, 108, 165] []) .size) (.composite (.composite (.prime (.exponent 6 (.palette 3 3 [76, 80, 85, 93, 120] []) .size) (.prime (.palette 3 3 [75, 77, 80, 84, 89] [52208303]) .size))))))))) .size) (.composite (.prime (.exponent 5 (.palette 3 3 [71, 76, 81, 89, 103, 151] []) .size) (.composite (.composite (.prime (.exponent 5 (.palette 3 3 [70, 72, 76, 79, 84, 97] []) .size) .size)))))))) .size) (.composite (.prime (.exponent 4 (.palette 3 3 [66, 71, 78, 85, 97, 123, 226] []) .size) (.prime (.exponent 4 (.composite (.prime (.exponent 5 (.palette 3 3 [70, 74, 78, 85, 96, 130] []) .size) (.composite (.composite (.prime (.exponent 5 (.palette 3 3 [68, 70, 73, 75, 78, 84] []) .size) .size))))) .size) .size)))))) .size)) _ (by decide) (by decide) (by decide)

theorem node4279 : (⟨[⟨3,3,true⟩,⟨7,1,true⟩,⟨23,1,true⟩,⟨29,1,false⟩],31,8⟩ : Box).ClosedBelow (10^21) :=
  sound (cuts := [(⟨[⟨3,3,true⟩,⟨7,1,true⟩,⟨23,1,true⟩,⟨29,1,true⟩,⟨31,1,false⟩],33,7⟩ : Box),(⟨[⟨3,3,true⟩,⟨7,1,true⟩,⟨23,1,true⟩,⟨29,1,true⟩,⟨37,1,false⟩],39,7⟩ : Box),(⟨[⟨3,3,true⟩,⟨7,1,true⟩,⟨23,1,true⟩,⟨29,1,true⟩,⟨43,1,false⟩],45,7⟩ : Box),(⟨[⟨3,3,true⟩,⟨7,1,true⟩,⟨23,1,true⟩,⟨29,2,false⟩],31,8⟩ : Box)]) (List.forall_mem_cons.mpr ⟨node4268,(List.forall_mem_cons.mpr ⟨node4267,(List.forall_mem_cons.mpr ⟨node4266,(List.forall_mem_cons.mpr ⟨node4269,(by simp)⟩)⟩)⟩)⟩) (.exponent 3 (.prime (.cut 0) (.composite (.composite (.prime (.cut 1) (.composite (.prime (.exponent 4 (.palette 3 3 [109, 128, 157, 206, 312, 708, 7490] []) (.exponent 4 (.prime (.exponent 5 (.composite (.prime (.exponent 6 (.palette 3 3 [74, 81, 90, 110, 182] []) .size) (.composite (.composite (.prime (.exponent 6 (.palette 3 3 [72, 76, 83, 92, 120] []) .size) (.composite (.composite (.prime (.palette 3 3 [71, 74, 76, 80, 87] [107937281]) .size)))))))) .size) (.composite (.prime (.exponent 5 (.palette 3 3 [68, 71, 75, 80, 88, 110] []) .size) .size))) .size)) (.prime (.cut 2) (.composite (.prime (.exponent 4 (.palette 3 3 [107, 121, 140, 172, 236, 431, 2548] []) .size) (.composite (.composite (.prime (.exponent 4 (.palette 3 3 [105, 116, 132, 157, 206, 346, 1515] []) .size) (.composite (.composite (.prime (.exponent 4 (.palette 3 3 [104, 114, 126, 146, 185, 283, 967] []) .size) (.prime (.exponent 4 (.composite (.composite (.prime (.exponent 5 (.composite (.prime (.exponent 6 (.palette 3 3 [122, 139, 167, 238, 641] []) .size) (.prime (.exponent 6 (.composite (.composite (.prime (.palette 3 3 [135, 159, 213, 469] [2988527033]) (.composite (.prime (.palette 3 3 [133, 153, 192, 367] [2892614829]) (.composite (.composite (.prime (.palette 3 3 [131, 145, 174, 296] [1575866863]) (.composite (.composite (.composite (.prime (.palette 3 3 [128, 139, 162, 246] [663687031]) (.composite (.prime (.palette 3 3 [127, 136, 154, 219] [3326024907]) .ratio)))))))))))))) .size) (.composite (.composite (.prime (.exponent 6 (.composite (.prime (.palette 3 3 [131, 149, 185, 339] [2155133723]) (.composite (.composite (.prime (.palette 3 3 [128, 141, 167, 273] [4095674281]) (.composite (.composite (.composite (.prime (.palette 3 3 [126, 135, 156, 227] [464364897]) (.composite (.prime (.palette 3 3 [124, 133, 148, 202] [1514584109]) .ratio))))))))))) .size) (.composite (.prime (.exponent 6 (.palette 3 3 [118, 127, 139, 163, 260] []) .size) (.composite (.composite (.prime (.exponent 6 (.palette 3 3 [116, 122, 130, 147, 201] []) .size) .ratio))))))))))) .size) (.composite (.prime (.exponent 5 (.palette 3 3 [110, 120, 133, 156, 207, 443] []) .size) (.prime (.exponent 5 (.composite (.composite (.prime (.exponent 6 (.composite (.prime (.palette 3 3 [128, 145, 177, 311] [725633417]) (.composite (.composite (.prime (.palette 3 3 [126, 137, 160, 251] [3263315299]) (.composite (.composite (.composite (.prime (.palette 3 3 [123, 132, 149, 208] [1541151563]) .ratio))))))))) .size) (.composite (.prime (.exponent 6 (.palette 3 3 [116, 124, 135, 156, 238] []) .size) .ratio))))) .size) (.composite (.composite (.prime (.exponent 5 (.composite (.prime (.exponent 6 (.palette 3 3 [114, 122, 131, 150, 220] []) .size) .ratio)) .size) .ratio))))))))) .size) (.composite (.composite (.prime (.exponent 4 (.composite (.prime (.exponent 5 (.palette 3 3 [108, 117, 130, 151, 197, 403] []) .size) (.prime (.exponent 5 (.composite (.composite (.prime (.exponent 6 (.composite (.prime (.palette 3 3 [125, 140, 169, 283] [3555973111]) (.composite (.composite (.prime (.palette 3 3 [123, 133, 153, 228] [3258348317]) .ratio))))) .size) (.composite (.prime (.exponent 6 (.palette 3 3 [114, 121, 131, 149, 217] []) .size) .ratio))))) .size) (.composite (.composite (.prime (.exponent 5 (.composite (.prime (.exponent 6 (.palette 3 3 [112, 119, 127, 143, 201] []) .size) .ratio)) .size) .ratio)))))) .size) (.composite (.prime (.exponent 4 (.palette 3 3 [101, 107, 114, 123, 137, 164, 267] []) .size) .ratio))))))))))))))))))))) (.cut 3)) _ (by decide) (by decide) (by decide)

theorem node4286 : (⟨[⟨3,3,true⟩,⟨7,1,true⟩,⟨23,1,false⟩],25,9⟩ : Box).ClosedBelow (10^21) :=
  sound (cuts := [(⟨[⟨3,3,true⟩,⟨7,1,true⟩,⟨23,1,true⟩,⟨29,1,false⟩],31,8⟩ : Box),(⟨[⟨3,3,true⟩,⟨7,1,true⟩,⟨23,1,true⟩,⟨31,1,false⟩],33,8⟩ : Box),(⟨[⟨3,3,true⟩,⟨7,1,true⟩,⟨23,1,true⟩,⟨37,1,true⟩,⟨43,1,true⟩],49,7⟩ : Box),(⟨[⟨3,3,true⟩,⟨7,1,true⟩,⟨23,1,true⟩,⟨37,1,true⟩],45,8⟩ : Box),(⟨[⟨3,3,true⟩,⟨7,1,true⟩,⟨23,1,true⟩],39,9⟩ : Box)]) (List.forall_mem_cons.mpr ⟨node4279,(List.forall_mem_cons.mpr ⟨node4278,(List.forall_mem_cons.mpr ⟨node4275,(List.forall_mem_cons.mpr ⟨node4276,(List.forall_mem_cons.mpr ⟨node4277,(by simp)⟩)⟩)⟩)⟩)⟩) (.exponent 2 (.composite (.composite (.prime (.cut 0) (.prime (.cut 1) (.composite (.composite (.prime (.exponent 3 (.composite (.prime (.exponent 4 (.palette 3 3 [106, 123, 149, 193, 288, 627, 5871] []) (.exponent 4 (.prime (.exponent 5 (.composite (.prime (.palette 3 3 [71, 76, 83, 97, 143] [756322063, 2268966189]) (.composite (.composite (.prime (.exponent 6 (.palette 3 3 [69, 72, 76, 82, 94] []) .size) .size))))) .size) (.composite (.prime (.exponent 5 (.composite (.composite (.prime (.palette 3 3 [68, 70, 74, 78, 86] [1145105459]) .size))) .size) .size))) .size)) (.prime (.exponent 4 (.composite (.prime (.exponent 5 (.composite (.composite (.prime (.exponent 6 (.palette 3 3 [142, 177, 252, 490, 3390] []) .size) (.composite (.composite (.prime (.exponent 6 (.palette 3 3 [139, 170, 233, 423, 2461] []) .size) (.prime (.exponent 6 (.composite (.composite (.prime (.palette 3 3 [165, 219, 381, 1838] [1106061867]) (.composite (.prime (.palette 3 3 [163, 213, 350, 1483] [1253062199]) (.prime (.exponent 7 (.palette 3 3 [162, 206, 324, 1183] []) .size) (.composite (.composite (.prime (.palette 3 3 [158, 197, 293, 890] [669313391]) (.composite (.prime (.palette 3 3 [157, 189, 265, 696] [739372443]) (.composite (.composite (.prime (.exponent 7 (.palette 3 3 [154, 180, 240, 561] []) .size) (.composite (.composite (.composite (.prime (.palette 3 3 [151, 172, 223, 467] [917189857]) (.composite (.prime (.palette 3 3 [149, 169, 212, 415] [1049026989]) (.prime (.exponent 7 (.palette 3 3 [148, 166, 204, 371] [61792911383]) .size) (.composite (.prime (.palette 3 3 [147, 162, 195, 301] [1823545347]) (.prime (.palette 3 3 [146, 159, 179, 246] [1731653541]) (.composite (.prime (.palette 3 3 [145, 152, 163, 195] [881262033]) .ratio)))))))))))))))))))))))))) .size) (.composite (.composite (.prime (.exponent 6 (.composite (.prime (.palette 3 3 [159, 206, 334, 1351] [754468937]) (.prime (.palette 3 3 [158, 199, 309, 1077] [2137274439]) (.composite (.composite (.prime (.exponent 7 (.palette 3 3 [155, 191, 280, 811] [93316761873]) .size) (.composite (.prime (.palette 3 3 [153, 183, 253, 634] [1851717349]) (.composite (.composite (.prime (.palette 3 3 [150, 174, 229, 511] [2276302423]) (.composite (.composite (.composite (.prime (.palette 3 3 [147, 167, 213, 425] [1824510111]) (.composite (.prime (.palette 3 3 [146, 164, 203, 378] [1590871507]) (.prime (.palette 3 3 [145, 160, 195, 338] [1379126889]) (.composite (.prime (.palette 3 3 [143, 157, 186, 274] [2263320701]) (.prime (.exponent 7 (.palette 3 3 [143, 155, 171, 224] [72546585563]) .size) (.composite (.prime (.palette 3 3 [141, 147, 156, 178] [2307993519]) .size))))))))))))))))))))))) .size) (.composite (.prime (.exponent 6 (.palette 3 3 [134, 156, 195, 300, 1017] []) .size) (.prime (.exponent 6 (.palette 3 3 [133, 151, 185, 268, 744] []) .size) (.composite (.composite (.prime (.exponent 6 (.composite (.prime (.palette 3 3 [147, 174, 233, 538] [1397063777]) (.composite (.composite (.prime (.palette 3 3 [144, 165, 211, 433] [1425999019]) (.composite (.composite (.composite (.prime (.palette 3 3 [141, 158, 196, 360] [2466283603]) (.composite (.prime (.palette 3 3 [140, 155, 187, 320] [1527801591]) (.prime (.palette 3 3 [139, 152, 180, 286] [2322616597]) (.composite (.prime (.palette 3 3 [138, 149, 171, 232] [418053913]) (.prime (.palette 3 3 [137, 146, 157, 190] [410383199]) .ratio))))))))))))))) .size) (.composite (.prime (.exponent 6 (.palette 3 3 [129, 142, 162, 206, 412] []) .size) (.composite (.composite (.prime (.exponent 6 (.palette 3 3 [128, 137, 152, 185, 320] []) .size) (.composite (.composite (.composite (.prime (.exponent 6 (.palette 3 3 [125, 133, 145, 168, 261] []) .size) (.composite (.prime (.exponent 6 (.palette 3 3 [124, 131, 140, 159, 224] []) .size) .ratio))))))))))))))))))))))))))) .size) (.cut 2))) (.exponent 4 (.composite (.prime (.exponent 5 (.palette 3 3 [64, 66, 69, 72, 74, 78] []) .size) .size)) .size)) (.cut 3)))) (.exponent 3 (.palette 3 3 [60, 63, 67, 72, 78, 86, 103, 158] []) .size)) (.cut 4)))))))) (.exponent 2 (.composite (.composite (.prime (.exponent 3 (.palette 3 3 [65, 73, 81, 93, 114, 153, 261, 1160] []) .size) (.prime (.exponent 3 (.composite (.composite (.prime (.exponent 4 (.composite (.prime (.exponent 5 (.palette 3 3 [77, 86, 101, 125, 183, 551] []) .size) (.prime (.exponent 5 (.composite (.prime (.exponent 6 (.palette 3 3 [84, 94, 111, 150, 337] []) .size) (.composite (.composite (.prime (.exponent 6 (.palette 3 3 [82, 89, 102, 125, 223] []) .size) (.composite (.composite (.prime (.exponent 6 (.palette 3 3 [80, 86, 94, 108, 162] []) .size) (.prime (.exponent 6 (.palette 3 3 [80, 83, 88, 97, 121] []) .size) (.palette 3 3 [76, 78, 80, 83, 85, 89] [67854933])))))))))) .size) (.composite (.prime (.exponent 5 (.palette 3 3 [75, 81, 87, 99, 120, 204] []) .size) (.composite (.composite (.prime (.exponent 5 (.palette 3 3 [74, 77, 82, 88, 98, 131] []) .size) (.composite (.composite (.prime (.exponent 5 (.palette 3 3 [72, 75, 77, 79, 83, 88] []) .size) .size))))))))))) .size) (.composite (.prime (.exponent 4 (.palette 3 3 [69, 75, 82, 92, 107, 142, 304] []) .size) (.prime (.exponent 4 (.composite (.prime (.exponent 5 (.palette 3 3 [73, 78, 84, 94, 111, 175] []) .size) (.composite (.composite (.prime (.exponent 5 (.palette 3 3 [72, 75, 79, 83, 90, 113] []) .size) .size))))) .size) (.composite (.prime (.exponent 4 (.palette 3 3 [68, 71, 73, 77, 81, 86, 103] []) .size) .size)))))))) .size) (.composite (.composite (.prime (.exponent 3 (.composite (.prime (.exponent 4 (.palette 3 3 [67, 73, 79, 88, 101, 130, 255] []) .size) (.prime (.exponent 4 (.composite (.prime (.exponent 5 (.palette 3 3 [71, 75, 80, 88, 102, 147] []) .size) (.composite (.composite (.prime (.exponent 5 (.palette 3 3 [70, 72, 75, 78, 83, 94] []) .size) .size))))) .size) (.composite (.prime (.exponent 4 (.palette 3 3 [66, 69, 71, 74, 76, 79, 86] []) .size) .size))))) .size) (.composite (.prime (.exponent 3 (.palette 3 3 [62, 66, 70, 74, 78, 85, 97, 133] []) .size) .size))))))))) .size)) _ (by decide) (by decide) (by decide)
end RankTwelveCertificate

theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H4_R1_H3_R1_H2_R1_H2_R1_H3_R1_H2_R1.H3 := by
  apply (RankTwelveExport.closed_iff ([(3,3,true),(7,1,true),(23,1,false)],25,9)).mpr
  exact RankTwelveCertificate.node4286
