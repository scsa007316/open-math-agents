import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1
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

def fastTwoPow (n : ℕ) : ℕ := (2 ^ 16) ^ (n / 16) * 2 ^ (n % 16)

theorem fastTwoPow_eq (n : ℕ) : fastTwoPow n = 2 ^ n := by
  change (2 ^ 16) ^ (n / 16) * 2 ^ (n % 16) = 2 ^ n
  rw [← pow_mul, ← pow_add, Nat.div_add_mod]

def bitIntervalOk (ds : List ℕ) (a b : ℕ) : Bool :=
  let mask := fastTwoPow (b + 1 - a) - 1
  decide (((subsetBits ds >>> a) &&& mask) = mask)

theorem cover_of_bitIntervalOk {ds : List ℕ} {a b : ℕ}
    (hnodup : ds.Nodup) (h : bitIntervalOk ds a b = true) :
    Covered ds.toFinset a b := by
  intro x hlo hhi
  simp only [bitIntervalOk, fastTwoPow_eq, decide_eq_true_eq] at h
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
  let mask := fastTwoPow (total / 2 + 1) - 1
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

theorem node_1 : (⟨[⟨3,1,true⟩, ⟨5,1,true⟩, ⟨19,2,true⟩, ⟨23,1,true⟩, ⟨31,1,false⟩],33,7⟩ : Box).ClosedBelow (10^21) :=
  sound (cuts := []) (by simp) (.exponent 4 (.composite (.composite (.prime (.exponent 5 (.palette 5 6 [138, 176, 251, 438, 1262, 27016] []) (.exponent 5 (.composite (.prime (.exponent 6 (.palette 5 6 [85, 101, 131, 207, 730] [25872229295]) .size) (.prime (.exponent 6 (.palette 5 6 [84, 98, 120, 173, 490] [50175087253]) .size) (.composite (.prime (.exponent 6 (.palette 5 6 [83, 93, 108, 145, 314] [23200080041]) .size) (.composite (.composite (.prime (.exponent 6 (.palette 5 6 [81, 88, 99, 121, 208] [28030853579]) .size) (.composite (.composite (.prime (.exponent 6 (.palette 5 6 [79, 85, 92, 105, 151] [6758452133]) .size) (.prime (.exponent 6 (.palette 5 6 [79, 82, 86, 94, 113] []) .size) .size)))))))))))) .size)) (.composite (.prime (.exponent 5 (.prime (.exponent 6 (.composite (.prime (.exponent 7 (.palette 5 6 [236, 389, 999, 16387] [80280089611]) (.palette 5 6 [90, 107, 145, 348] [1708087013])) (.composite (.composite (.prime (.exponent 7 (.palette 5 6 [229, 360, 877, 11495] [49398952081]) (.palette 5 6 [85, 96, 120, 216] [891245165])) (.composite (.composite (.prime (.exponent 7 (.palette 5 6 [223, 344, 780, 8581] [22159181503]) (.palette 5 6 [80, 88, 101, 145] [1292087117])) (.prime (.exponent 7 (.palette 5 6 [221, 330, 711, 6935] []) (.palette 5 6 [79, 83, 91, 113] [1225606301])) (.composite (.composite (.prime (.exponent 7 (.palette 5 6 [216, 313, 650, 5355] [36042184727]) .size) (.composite (.prime (.exponent 7 (.palette 5 6 [213, 304, 598, 4322] [14392693075]) .size) (.prime (.exponent 7 (.palette 5 6 [211, 294, 554, 3448] [111598163933]) .size) (.composite (.composite (.prime (.palette 5 6 [207, 281, 501, 2595] [39592811]) (.composite (.prime (.exponent 7 (.palette 5 6 [205, 270, 452, 2030] [21067894087]) .size) (.composite (.composite (.prime (.exponent 7 (.palette 5 6 [201, 257, 410, 1635] [5794932109]) .size) (.composite (.composite (.composite (.prime (.exponent 7 (.palette 5 6 [197, 246, 381, 1360] [30826528805]) .size) .ratio))))))))))))))))))))))))))) (.exponent 6 (.palette 5 6 [80, 92, 111, 152, 381] [38687033999]) .size)) (.composite (.prime (.exponent 6 (.composite (.composite (.prime (.exponent 7 (.palette 5 6 [224, 350, 839, 10517] [102352110485]) (.palette 5 6 [83, 93, 115, 198] [1396924897])) (.composite (.composite (.prime (.exponent 7 (.palette 5 6 [218, 334, 746, 7850] [18516151547]) (.palette 5 6 [78, 85, 97, 133] [1353652801])) (.prime (.exponent 7 (.palette 5 6 [216, 320, 680, 6345] []) (.palette 5 6 [77, 81, 87, 104] [1238442193])) (.composite (.composite (.prime (.palette 5 6 [211, 304, 622, 4899] [2182940083]) (.composite (.prime (.exponent 7 (.palette 5 6 [208, 295, 572, 3954] [115885293791]) .size) (.prime (.exponent 7 (.palette 5 6 [207, 285, 529, 3155] [160613282065]) .size) (.composite (.composite (.prime (.palette 5 6 [203, 273, 479, 2374] [1881222487]) (.composite (.prime (.palette 5 6 [200, 263, 433, 1857] [1904276387]) (.composite (.composite (.prime (.palette 5 6 [197, 249, 392, 1496] [105625985]) .ratio))))))))))))))))))))) (.exponent 6 (.palette 5 6 [77, 85, 97, 122, 223] [30581839991]) .size)) (.composite (.composite (.prime (.exponent 6 (.composite (.composite (.prime (.exponent 7 (.palette 5 6 [212, 321, 703, 6962] [30243624545]) (.palette 5 6 [76, 82, 91, 118] [827549203])) (.prime (.palette 5 6 [210, 307, 640, 5626] [2053876855]) (.composite (.composite (.prime (.palette 5 6 [205, 292, 585, 4344] [2147287561]) (.composite (.prime (.exponent 7 (.palette 5 6 [202, 284, 539, 3507] [35451082061]) .size) (.prime (.palette 5 6 [201, 274, 499, 2797] [2007161731]) (.composite (.composite (.prime (.palette 5 6 [197, 262, 451, 2105] [2291542069]) (.composite (.prime (.palette 5 6 [194, 252, 407, 1646] [1989211865]) .ratio))))))))))))))) (.exponent 6 (.palette 5 6 [74, 78, 85, 96, 131] [520929359]) .size)) (.composite (.composite (.prime (.exponent 6 (.prime (.exponent 7 (.palette 5 6 [204, 297, 607, 5054] []) (.palette 5 6 [73, 75, 77, 82] [426652717])) (.composite (.composite (.prime (.exponent 7 (.palette 5 6 [199, 282, 555, 3902] [14256782023]) .size) (.composite (.prime (.exponent 7 (.prime (.palette 5 6 [274, 511, 3150] [33175774379]) (.composite (.composite (.prime (.palette 5 6 [267, 479, 2584] [37107635021]) (.composite (.prime (.palette 5 6 [262, 451, 2104] [7686515665]) (.composite (.composite (.prime (.palette 5 6 [256, 417, 1729] [18621618811]) .ratio))))))))) .size) (.prime (.exponent 7 (.palette 5 6 [195, 264, 472, 2513] [20664773485]) .size) (.composite (.composite (.prime (.exponent 7 (.palette 5 6 [191, 253, 428, 1891] [29653719643]) .size) .ratio)))))))))) (.exponent 6 (.palette 5 6 [71, 73, 76, 79, 85] [128264641007]) .size)) (.prime (.exponent 6 (.palette 5 6 [159, 198, 279, 546, 3774] []) .size) (.composite (.composite (.prime (.exponent 6 (.composite (.prime (.exponent 7 (.palette 5 6 [190, 263, 479, 2774] [144050743483]) .size) (.prime (.exponent 7 (.palette 5 6 [189, 253, 443, 2213] [3646527221]) .size) (.composite (.composite (.prime (.exponent 7 (.palette 5 6 [185, 243, 401, 1665] [24187738643]) .size) .ratio)))))) .size) (.composite (.prime (.exponent 6 (.prime (.exponent 7 (.palette 5 6 [186, 248, 431, 2088] [17786958697]) .size) .ratio) .size) .ratio))))))))))))))) (.exponent 5 (.prime (.exponent 6 (.palette 5 6 [81, 93, 112, 156, 399] [75649198717]) .size) (.composite (.prime (.exponent 6 (.palette 5 6 [80, 88, 101, 131, 256] [70584010289]) .size) (.composite (.composite (.prime (.exponent 6 (.palette 5 6 [78, 83, 93, 109, 169] [6888047843]) .size) (.composite (.composite (.prime (.exponent 6 (.prime (.palette 5 6 [80, 86, 94, 123] [7578577937]) (.composite (.composite (.prime (.palette 5 6 [79, 81, 86, 95] [11956584815]) .size)))) .size) (.prime (.palette 5 6 [75, 78, 80, 85, 92] [1455490027]) .size)))))))))) .size)) (.prime (.exponent 5 (.composite (.prime (.exponent 6 (.composite (.composite (.prime (.palette 5 6 [221, 344, 819, 10027] [2450124055]) (.composite (.composite (.prime (.palette 5 6 [215, 328, 729, 7485] [2368548889]) (.prime (.exponent 7 (.palette 5 6 [214, 315, 664, 6050] []) (.palette 5 6 [76, 80, 85, 99] [2199932651])) (.composite (.composite (.prime (.exponent 7 (.palette 5 6 [209, 299, 607, 4671] [74805410945]) .size) (.composite (.prime (.palette 5 6 [206, 291, 559, 3771] [2246760613]) (.prime (.exponent 7 (.palette 5 6 [204, 281, 517, 3008] [159137250731]) .size) (.composite (.composite (.prime (.palette 5 6 [200, 269, 468, 2264] [2394726989]) (.composite (.prime (.palette 5 6 [198, 258, 422, 1770] [75409105]) .ratio)))))))))))))))))) (.exponent 6 (.palette 5 6 [77, 84, 95, 119, 213] [79043893933]) .size)) (.composite (.composite (.prime (.exponent 6 (.composite (.composite (.prime (.exponent 7 (.palette 5 6 [209, 316, 686, 6638] [23298568987]) (.palette 5 6 [75, 81, 89, 112] [1903200929])) (.prime (.exponent 7 (.palette 5 6 [207, 302, 625, 5365] []) (.palette 5 6 [74, 76, 80, 87] [1601079089])) (.composite (.composite (.prime (.exponent 7 (.palette 5 6 [202, 288, 572, 4142] [59200860371]) .size) (.composite (.prime (.exponent 7 (.palette 5 6 [200, 279, 526, 3344] [83753401471]) .size) (.prime (.palette 5 6 [198, 270, 487, 2667] [2639908721]) (.composite (.composite (.prime (.exponent 7 (.palette 5 6 [194, 258, 441, 2007] [5994796535]) .size) (.composite (.prime (.palette 5 6 [192, 248, 398, 1570] [2690406595]) .ratio))))))))))))))) (.exponent 6 (.palette 5 6 [73, 77, 84, 94, 125] [123780371317]) .size)) (.composite (.composite (.prime (.exponent 6 (.prime (.exponent 7 (.palette 5 6 [202, 292, 593, 4819] []) (.palette 5 6 [72, 74, 75, 79] [537461279])) (.composite (.composite (.prime (.exponent 7 (.palette 5 6 [197, 277, 542, 3721] [28963680029]) .size) (.composite (.prime (.exponent 7 (.palette 5 6 [194, 270, 499, 3004] [19428639025]) .size) (.prime (.exponent 7 (.palette 5 6 [193, 260, 461, 2396] [39958736351]) .size) (.composite (.composite (.prime (.exponent 7 (.palette 5 6 [189, 249, 418, 1803] [34545814841]) .size) .ratio)))))))))) (.exponent 6 (.palette 5 6 [70, 72, 75, 77, 81] [146394772309]) .size)) (.prime (.exponent 6 (.palette 5 6 [158, 195, 274, 533, 3599] []) .size) (.composite (.composite (.prime (.exponent 6 (.composite (.prime (.exponent 7 (.palette 5 6 [188, 258, 468, 2645] [99236652377]) .size) (.prime (.palette 5 6 [187, 249, 433, 2110] [1677831223]) .ratio))) .size) (.composite (.prime (.exponent 6 (.prime (.palette 5 6 [184, 245, 420, 1991] [1226439155]) .ratio) .size) .ratio)))))))))))))) (.exponent 5 (.composite (.prime (.exponent 6 (.palette 5 6 [78, 86, 98, 124, 233] [45910645961]) .size) (.composite (.composite (.prime (.exponent 6 (.palette 5 6 [76, 81, 90, 104, 154] [39208259627]) .size) (.composite (.composite (.prime (.palette 5 6 [75, 78, 83, 90, 112] [1010184005]) (.prime (.palette 5 6 [74, 76, 78, 81, 83] [2175681523]) .size))))))))) .size)) (.composite (.prime (.exponent 5 (.composite (.composite (.prime (.exponent 6 (.composite (.composite (.prime (.palette 5 6 [204, 306, 656, 6073] [2532220871]) (.prime (.palette 5 6 [203, 294, 598, 4908] [2299995937]) (.composite (.composite (.prime (.palette 5 6 [198, 279, 547, 3790] [2954346079]) (.composite (.prime (.exponent 7 (.palette 5 6 [195, 271, 503, 3059] [100637338043]) .size) (.prime (.palette 5 6 [194, 262, 466, 2440] [2420614645]) (.composite (.composite (.prime (.palette 5 6 [190, 251, 422, 1836] [1353523987]) .ratio))))))))))))) (.exponent 6 (.palette 5 6 [72, 75, 81, 90, 114] [71038201097]) .size)) (.composite (.composite (.prime (.exponent 6 (.prime (.exponent 7 (.palette 5 6 [197, 283, 567, 4409] []) .size) (.composite (.composite (.prime (.exponent 7 (.palette 5 6 [193, 269, 518, 3404] [18776823121]) .size) (.composite (.prime (.exponent 7 (.palette 5 6 [190, 262, 477, 2748] [19238227637]) .size) (.prime (.exponent 7 (.palette 5 6 [189, 253, 441, 2192] [22405228699]) .size) .ratio))))))) .size) (.prime (.exponent 6 (.palette 5 6 [155, 191, 266, 510, 3293] []) .size) (.composite (.composite (.prime (.exponent 6 (.composite (.prime (.exponent 7 (.palette 5 6 [184, 251, 448, 2420] [95667945853]) .size) (.prime (.palette 5 6 [183, 242, 414, 1930] [51626579]) .ratio))) .size) (.composite (.prime (.exponent 6 (.prime (.palette 5 6 [180, 237, 402, 1821] [2305442815]) .ratio) .size) .ratio)))))))))))) (.exponent 5 (.composite (.composite (.prime (.palette 5 6 [73, 78, 85, 95, 129] [979204787]) (.composite (.composite (.prime (.palette 5 6 [72, 75, 78, 82, 93] [1058720573]) .size)))))) .size)) (.composite (.composite (.prime (.exponent 5 (.composite (.composite (.prime (.exponent 6 (.prime (.exponent 7 (.palette 5 6 [191, 272, 534, 3910] []) .size) (.composite (.composite (.prime (.exponent 7 (.palette 5 6 [187, 259, 488, 3019] [46060170307]) .size) (.composite (.prime (.exponent 7 (.palette 5 6 [184, 251, 449, 2437] [22784390063]) .size) (.prime (.exponent 7 (.palette 5 6 [183, 243, 415, 1944] [30928972609]) .size) .ratio))))))) .size) (.prime (.exponent 6 (.palette 5 6 [151, 185, 256, 480, 2920] []) .size) (.composite (.composite (.prime (.exponent 6 (.composite (.prime (.exponent 7 (.prime (.palette 5 6 [241, 422, 2146] [296733527119]) .ratio) .size) .ratio)) .size) .ratio))))))) .size) (.composite (.composite (.prime (.exponent 5 (.prime (.exponent 6 (.palette 5 6 [148, 181, 247, 455, 2623] []) .size) (.composite (.composite (.prime (.exponent 6 (.composite (.prime (.exponent 7 (.palette 5 6 [174, 232, 400, 1927] [12106886569]) .size) .ratio)) .size) .ratio)))) .size) (.prime (.exponent 5 (.palette 5 6 [127, 144, 172, 230, 393, 1864] []) .size) .ratio))))))))))))))) (.exponent 4 (.composite (.composite (.prime (.exponent 5 (.palette 5 6 [78, 88, 106, 139, 226, 871] []) .size) (.composite (.prime (.exponent 5 (.prime (.exponent 6 (.palette 5 6 [86, 100, 123, 179, 528] [13183307099]) .size) (.composite (.prime (.exponent 6 (.palette 5 6 [84, 95, 111, 150, 339] [57240272647]) .size) (.composite (.composite (.prime (.exponent 6 (.palette 5 6 [82, 89, 102, 126, 224] [36944948293]) .size) (.composite (.composite (.prime (.exponent 6 (.palette 5 6 [80, 86, 94, 109, 163] [920929099]) .size) (.prime (.palette 5 6 [80, 84, 88, 98, 121] [490619645]) (.palette 5 6 [76, 78, 80, 83, 86, 89] [944463881]))))))))))) .size) (.prime (.exponent 5 (.composite (.prime (.exponent 6 (.palette 5 6 [83, 93, 109, 147, 323] [14764492253]) .size) (.composite (.composite (.prime (.exponent 6 (.palette 5 6 [81, 88, 100, 123, 214] [70985698727]) .size) (.composite (.composite (.prime (.exponent 6 (.palette 5 6 [80, 85, 93, 106, 155] [3310688393]) .size) (.prime (.exponent 6 (.palette 5 6 [79, 83, 87, 95, 116] []) .size) .size))))))))) .size) (.composite (.prime (.exponent 5 (.composite (.composite (.prime (.exponent 6 (.palette 5 6 [80, 86, 97, 117, 195] [6189473155]) .size) (.composite (.composite (.prime (.exponent 6 (.palette 5 6 [78, 83, 90, 101, 142] [4141709677]) .size) (.prime (.exponent 6 (.palette 5 6 [78, 81, 84, 91, 106] []) .size) .size))))))) .size) (.composite (.composite (.prime (.exponent 5 (.composite (.composite (.prime (.palette 5 6 [76, 81, 86, 95, 126] [1440186775]) (.prime (.palette 5 6 [76, 78, 81, 86, 94] [942838097]) .size)))) .size) (.composite (.composite (.prime (.exponent 5 (.prime (.exponent 6 (.palette 5 6 [74, 76, 78, 81, 84] []) .size) .size) .size) .size)))))))))))))) .size)) _ (by decide) (by decide) (by decide)

theorem node_2 : (⟨[⟨3,1,true⟩, ⟨5,1,true⟩, ⟨19,2,true⟩, ⟨23,1,false⟩],25,8⟩ : Box).ClosedBelow (10^21) :=
  sound (cuts := [(⟨[⟨3,1,true⟩, ⟨5,1,true⟩, ⟨19,2,true⟩, ⟨23,1,true⟩, ⟨31,1,false⟩],33,7⟩ : Box)]) (List.forall_mem_cons.mpr ⟨node_1,(by simp)⟩) (.exponent 3 (.composite (.composite (.prime (.palette 5 6 [115, 144, 189, 277, 515, 1706, 54965] []) (.prime (.cut 0) (.composite (.composite (.prime (.exponent 4 (.palette 5 6 [111, 132, 165, 226, 366, 915, 13729] []) (.exponent 4 (.composite (.prime (.exponent 5 (.prime (.exponent 6 (.palette 5 6 [80, 91, 110, 150, 371] [83997392915, 56092732911]) .size) (.composite (.prime (.exponent 6 (.palette 5 6 [78, 87, 99, 126, 238] [92852400031, 21886751979]) .size) (.composite (.composite (.prime (.exponent 6 (.palette 5 6 [76, 82, 90, 105, 157] [88702729357, 89634835377]) .size) (.composite (.composite (.prime (.exponent 6 (.palette 5 6 [75, 79, 84, 91, 114] [6706639747]) .size) (.prime (.palette 5 6 [74, 76, 78, 82, 85] [1526108933, 1450142793]) .size)))))))))) .size) (.prime (.exponent 5 (.composite (.prime (.exponent 6 (.palette 5 6 [78, 86, 97, 123, 227] [60844501733, 44306909289]) .size) (.composite (.composite (.prime (.palette 5 6 [76, 81, 89, 103, 150] [552034367, 540792459]) (.composite (.composite (.prime (.exponent 6 (.palette 5 6 [74, 78, 82, 89, 109] [23599910513]) .size) .size)))))))) .size) (.composite (.prime (.exponent 5 (.composite (.composite (.prime (.palette 5 6 [74, 79, 86, 98, 137] [566369659, 525426039]) (.composite (.composite (.prime (.exponent 6 (.palette 5 6 [73, 76, 80, 85, 99] [21065833717]) .size) .size)))))) .size) (.composite (.composite (.prime (.exponent 5 (.composite (.composite (.prime (.palette 5 6 [71, 74, 77, 80, 88] [1115826223, 2564281467]) .size))) .size) .size)))))))) .size)) (.composite (.prime (.exponent 4 (.prime (.exponent 5 (.composite (.prime (.exponent 6 (.composite (.composite (.prime (.exponent 7 (.palette 5 6 [206, 314, 712, 7582] [86011960481, 14661828693]) (.palette 5 6 [76, 83, 97, 143] [1439219773, 643933089])) (.composite (.composite (.prime (.exponent 7 (.palette 5 6 [201, 299, 633, 5659] [18205220783]) (.palette 5 6 [72, 76, 82, 95] [1243400989, 2887009281])) (.prime (.exponent 7 (.palette 5 6 [199, 287, 577, 4574] [74944453369, 54437965965]) .size) (.composite (.composite (.prime (.exponent 7 (.palette 5 6 [195, 273, 528, 3532] [184935911047, 156387239667]) .size) (.composite (.prime (.exponent 7 (.palette 5 6 [192, 265, 486, 2851] [186763595651, 196014771999]) .size) (.prime (.palette 5 6 [190, 256, 449, 2274] [2091613357, 2467129041]) .ratio))))))))))))) (.exponent 6 (.palette 5 6 [72, 78, 87, 103, 161] [99454301627, 87484049847]) .size)) (.composite (.composite (.prime (.exponent 6 (.composite (.composite (.prime (.exponent 7 (.palette 5 6 [195, 287, 596, 5019] [3931699901]) (.palette 5 6 [70, 73, 77, 85] [2541209959, 2384182611])) (.prime (.exponent 7 (.palette 5 6 [193, 276, 544, 4056] [34199447995, 61559006391]) .size) (.composite (.composite (.prime (.palette 7 6 [189, 262, 497, 3132] [3407765701]) (.composite (.prime (.exponent 7 (.palette 5 6 [186, 254, 458, 2528] [171680911481, 256465753101]) .size) .ratio))))))))) (.exponent 6 (.palette 5 6 [69, 72, 76, 81, 94] [71563691315, 128814644367]) .size)) (.composite (.composite (.prime (.exponent 6 (.prime (.exponent 7 (.palette 5 6 [188, 266, 515, 3644] [17936254645]) .size) (.composite (.composite (.prime (.exponent 7 (.palette 5 6 [184, 253, 471, 2813] [22988383435]) .size) (.composite (.prime (.exponent 7 (.palette 5 6 [181, 246, 434, 2271] [43855970135]) .size) .ratio)))))) .size) (.prime (.exponent 6 (.composite (.composite (.prime (.palette 5 6 [182, 250, 463, 2721] [2096548733, 2097495009]) (.composite (.prime (.palette 5 6 [180, 243, 427, 2196] [1860384529, 2510545797]) .ratio))))) .size) .ratio))))))))) (.exponent 5 (.composite (.prime (.exponent 6 (.palette 5 6 [74, 80, 89, 108, 176] [106693810303, 80381218635]) .size) (.composite (.composite (.prime (.exponent 6 (.palette 5 6 [72, 76, 82, 91, 116] [27456661549, 80828514513]) .size) (.composite (.composite (.prime (.palette 5 6 [70, 73, 76, 78, 84] [1942538659, 6955839]) .size)))))))) .size)) (.composite (.prime (.exponent 5 (.composite (.composite (.prime (.exponent 6 (.composite (.composite (.prime (.exponent 7 (.palette 5 6 [191, 279, 570, 4591] [8426090353]) (.palette 5 6 [68, 71, 74, 77] [3652206659, 3388524255])) (.prime (.exponent 7 (.palette 5 6 [189, 267, 520, 3711] [55800989927, 51067342035]) .size) (.composite (.composite (.prime (.exponent 7 (.palette 5 6 [185, 254, 475, 2865] [148150218137, 50059946925]) .size) (.composite (.prime (.palette 5 6 [182, 247, 438, 2313] [2795825437, 3439761921]) .ratio))))))))) (.exponent 6 (.palette 5 6 [68, 70, 74, 78, 86] [37774380607, 25771955211]) .size)) (.composite (.composite (.prime (.exponent 6 (.prime (.exponent 7 (.palette 5 6 [184, 258, 493, 3333] [5029131593]) .size) (.composite (.composite (.prime (.exponent 7 (.palette 5 6 [180, 245, 450, 2574] [15804427319]) .size) .ratio)))) .size) (.prime (.exponent 6 (.composite (.composite (.prime (.palette 5 6 [178, 243, 443, 2489] [1699260721, 1229986341]) .ratio))) .size) .ratio))))))) (.exponent 5 (.composite (.composite (.prime (.palette 5 6 [69, 72, 77, 83, 97] [2121610789, 1045151145]) .size))) .size)) (.composite (.composite (.prime (.exponent 5 (.composite (.composite (.prime (.exponent 6 (.prime (.exponent 7 (.palette 5 6 [179, 248, 464, 2956] [43405567403]) .size) (.composite (.composite (.prime (.exponent 7 (.palette 5 6 [174, 236, 424, 2282] [11318969045]) .size) .ratio)))) .size) (.prime (.exponent 6 (.composite (.composite (.prime (.palette 5 6 [173, 233, 417, 2208] [1452979939, 1586729727]) .ratio))) .size) .ratio)))) .size) .ratio)))))) (.exponent 4 (.prime (.exponent 5 (.composite (.prime (.exponent 6 (.palette 5 6 [74, 81, 91, 111, 184] [43288518989, 51299496945]) .size) (.composite (.composite (.prime (.palette 5 6 [73, 77, 83, 93, 122] [352118903, 79234083]) (.composite (.composite (.prime (.palette 5 6 [71, 74, 77, 80, 88] [316310201, 2233098189]) .size)))))))) .size) (.composite (.prime (.exponent 5 (.composite (.composite (.prime (.exponent 6 (.palette 5 6 [71, 75, 81, 89, 111] [89113939987, 62395691247]) .size) (.composite (.composite (.prime (.palette 5 6 [70, 72, 74, 77, 81] [1453257181, 2010866625]) .size)))))) .size) .size))) .size)) (.prime (.exponent 4 (.composite (.prime (.exponent 5 (.composite (.composite (.prime (.exponent 6 (.composite (.composite (.prime (.palette 7 6 [188, 275, 557, 4378] [3562911179]) (.prime (.palette 5 6 [187, 263, 508, 3538] [3651246205, 2400823521]) (.composite (.composite (.prime (.palette 5 6 [182, 250, 464, 2732] [1830029059, 1625484447]) (.composite (.prime (.palette 5 6 [180, 243, 427, 2205] [2255700335, 4060260603]) .ratio))))))))) (.exponent 6 (.palette 5 6 [67, 69, 73, 76, 82] [174185542085, 92371485897]) .size)) (.composite (.composite (.prime (.exponent 6 (.prime (.exponent 7 (.palette 5 6 [182, 254, 481, 3178] [14576545939]) .size) (.composite (.composite (.prime (.exponent 7 (.palette 5 6 [178, 241, 440, 2454] [16868427757]) .size) .ratio)))) .size) (.prime (.exponent 6 (.composite (.composite (.prime (.palette 5 6 [176, 239, 433, 2374] [1255703819, 3218148423]) .ratio))) .size) .ratio))))))) (.exponent 5 (.composite (.composite (.prime (.palette 5 6 [69, 72, 76, 81, 93] [3194018183, 2843401203]) .size))) .size)) (.composite (.composite (.prime (.exponent 5 (.composite (.composite (.prime (.exponent 6 (.prime (.palette 5 6 [176, 244, 453, 2818] [9836713]) .ratio) .size) .ratio))) .size) .ratio))))) (.exponent 4 (.composite (.prime (.exponent 5 (.composite (.composite (.prime (.exponent 6 (.palette 5 6 [70, 73, 78, 85, 101] [67863412699, 86260972887]) .size) .size))) .size) .size)) .size)) (.composite (.prime (.exponent 4 (.composite (.composite (.prime (.exponent 5 (.composite (.composite (.prime (.exponent 6 (.prime (.palette 5 6 [172, 237, 433, 2579] [944946701]) .ratio) .size) .ratio))) .size) .ratio))) .size) .ratio)))))))))))) (.exponent 3 (.composite (.composite (.prime (.palette 5 6 [73, 85, 100, 126, 181, 355, 2389] []) (.prime (.exponent 4 (.composite (.composite (.prime (.exponent 5 (.palette 5 6 [82, 94, 114, 154, 263, 1174] []) .size) (.composite (.prime (.exponent 5 (.prime (.exponent 6 (.palette 5 6 [91, 107, 136, 208, 712] [11953895491]) .size) (.composite (.prime (.exponent 6 (.palette 5 6 [89, 102, 123, 175, 457] [33686652815]) .size) (.composite (.composite (.prime (.exponent 6 (.palette 5 6 [87, 96, 112, 146, 302] [44875810397]) .size) (.composite (.composite (.prime (.exponent 6 (.palette 5 6 [85, 93, 104, 126, 219] [11399889587]) .size) (.prime (.exponent 6 (.palette 5 6 [85, 90, 98, 113, 164] []) .size) (.composite (.composite (.prime (.exponent 6 (.palette 5 6 [83, 87, 92, 100, 120] [4561244203]) .size) .size))))))))))))) .size) (.prime (.exponent 5 (.composite (.prime (.exponent 6 (.palette 5 6 [88, 101, 121, 170, 435] [22546569013]) .size) (.composite (.composite (.prime (.exponent 6 (.palette 5 6 [86, 95, 111, 143, 288] [55861485871]) .size) (.composite (.composite (.prime (.exponent 6 (.prime (.palette 5 6 [92, 102, 123, 209] [9853365397]) (.composite (.composite (.prime (.palette 5 6 [90, 97, 113, 161] [2807619307]) (.palette 5 6 [85, 88, 94, 104, 130] [2997309313]))))) .size) (.prime (.exponent 6 (.palette 5 6 [84, 89, 96, 111, 156] []) .size) (.composite (.composite (.prime (.exponent 6 (.palette 5 6 [82, 86, 91, 97, 115] [18508290089]) .size) .size)))))))))))) .size) (.composite (.prime (.exponent 5 (.composite (.composite (.prime (.exponent 6 (.composite (.composite (.prime (.palette 5 6 [93, 107, 136, 264] [59301387217]) (.prime (.palette 5 6 [92, 103, 124, 213] [48189488519]) (.composite (.composite (.prime (.palette 5 6 [90, 98, 114, 164] [66827196665]) (.composite (.prime (.palette 5 6 [89, 95, 105, 133] [19742189053]) (.palette 5 6 [85, 88, 92, 97, 106] [3637807403])))))))))) .size) (.composite (.composite (.prime (.exponent 6 (.palette 5 6 [83, 90, 99, 118, 191] [5110874693]) .size) (.prime (.exponent 6 (.palette 5 6 [82, 87, 93, 106, 143] []) .size) (.composite (.composite (.prime (.palette 5 6 [81, 84, 88, 93, 105] [95464333]) .size)))))))))) .size) (.composite (.composite (.prime (.exponent 5 (.composite (.composite (.prime (.exponent 6 (.palette 5 6 [81, 87, 95, 111, 170] [8525688671]) .size) (.prime (.exponent 6 (.palette 5 6 [80, 84, 90, 100, 126] []) .size) (.composite (.composite (.prime (.palette 5 6 [79, 81, 84, 88, 93] [1073848759]) .size))))))) .size) (.composite (.composite (.prime (.exponent 5 (.prime (.exponent 6 (.palette 5 6 [79, 82, 86, 94, 114] []) .size) .size) .size) .size)))))))))))))) .size) (.composite (.composite (.prime (.exponent 4 (.palette 5 6 [71, 78, 88, 103, 129, 190, 596] []) .size) (.composite (.prime (.exponent 4 (.prime (.exponent 5 (.composite (.prime (.exponent 6 (.palette 5 6 [84, 94, 110, 148, 329] [10535450483, 33915260367]) .size) (.composite (.composite (.prime (.exponent 6 (.palette 5 6 [82, 89, 101, 124, 218] [63823865225, 30781053981]) .size) (.composite (.composite (.prime (.exponent 6 (.palette 5 6 [80, 86, 93, 107, 158] [790215047]) .size) (.prime (.exponent 6 (.palette 5 6 [79, 83, 88, 96, 118] [64185413857, 38284589205]) .size) .size))))))))) .size) (.composite (.prime (.exponent 5 (.composite (.composite (.prime (.exponent 6 (.palette 5 6 [80, 87, 98, 119, 199] [23742713389, 6037871697]) .size) (.composite (.composite (.prime (.exponent 6 (.palette 5 6 [78, 84, 90, 102, 144] [11134030051]) .size) (.prime (.exponent 6 (.palette 5 6 [78, 81, 85, 92, 108] [88979989925, 54824224041]) .size) .size))))))) .size) (.composite (.composite (.prime (.exponent 5 (.composite (.composite (.prime (.exponent 6 (.palette 5 6 [77, 81, 87, 96, 128] [18913686937]) .size) (.prime (.palette 6 6 [76, 79, 82, 87, 96] [1560922079]) .size)))) .size) (.composite (.composite (.prime (.exponent 5 (.prime (.palette 5 6 [74, 77, 79, 82, 86] [48720977]) .size) .size) .size))))))))) .size) (.prime (.exponent 4 (.composite (.prime (.exponent 5 (.composite (.composite (.prime (.exponent 6 (.palette 5 6 [79, 86, 96, 116, 190] [12986113823, 81044881515]) .size) (.composite (.composite (.prime (.exponent 6 (.palette 5 6 [78, 83, 89, 100, 138] [17276810897]) .size) (.prime (.exponent 6 (.palette 5 6 [77, 80, 84, 90, 103] [24880549063, 66856175667]) .size) .size))))))) .size) (.composite (.composite (.prime (.exponent 5 (.composite (.composite (.prime (.palette 6 6 [76, 80, 85, 94, 122] [875769827]) (.prime (.palette 6 6 [75, 78, 80, 85, 91] [650096101]) .size)))) .size) .size))))) .size) (.composite (.prime (.exponent 4 (.composite (.composite (.prime (.exponent 5 (.composite (.composite (.prime (.palette 5 6 [75, 78, 83, 90, 112] [1207918543, 863574363]) .ratio))) .size) .size))) .size) .size)))))))))))) (.exponent 3 (.composite (.composite (.prime (.palette 5 6 [47, 50, 53, 57, 63, 74, 103] []) .size))) .size))) _ (by decide) (by decide) (by decide)

theorem node_3 : (⟨[⟨3,1,true⟩, ⟨5,1,true⟩, ⟨19,2,false⟩],21,9⟩ : Box).ClosedBelow (10^21) :=
  sound (cuts := [(⟨[⟨3,1,true⟩, ⟨5,1,true⟩, ⟨19,2,true⟩, ⟨23,1,false⟩],25,8⟩ : Box)]) (List.forall_mem_cons.mpr ⟨node_2,(by simp)⟩) (.exponent 2 (.composite (.prime (.cut 0) (.composite (.composite (.prime (.exponent 3 (.prime (.palette 5 6 [110, 133, 168, 236, 406, 1124, 21427] []) (.composite (.composite (.prime (.palette 5 6 [108, 127, 157, 213, 339, 815, 10889] []) (.composite (.prime (.palette 5 6 [106, 123, 150, 195, 290, 634, 6013] []) (.prime (.palette 5 6 [105, 121, 142, 178, 254, 496, 3472] []) .ratio))))))) (.exponent 3 (.prime (.palette 5 6 [68, 75, 85, 102, 132, 208, 738] []) (.composite (.composite (.prime (.palette 5 6 [66, 72, 80, 91, 110, 151, 375] []) (.composite (.prime (.palette 5 6 [65, 70, 76, 84, 94, 117, 207] []) (.prime (.palette 5 6 [65, 69, 72, 76, 82, 92, 119] []) .size))))))) .size)) (.prime (.exponent 3 (.composite (.composite (.prime (.exponent 4 (.palette 4 6 [107, 125, 155, 209, 332, 788, 10186] []) (.exponent 4 (.composite (.prime (.exponent 5 (.prime (.exponent 6 (.palette 4 6 [75, 85, 99, 129, 275] [44936304811, 8005481985]) .size) (.composite (.prime (.palette 5 6 [74, 80, 89, 108, 176] [2420949143]) (.composite (.composite (.prime (.palette 4 6 [72, 76, 82, 91, 116] [2038128629, 350593503]) (.composite (.composite (.prime (.palette 4 6 [70, 73, 76, 78, 84] [2465855387, 1633773777]) .size))))))))) .size) (.prime (.exponent 5 (.composite (.prime (.palette 4 6 [73, 79, 88, 106, 168] [2777492749, 2294219559]) (.composite (.composite (.prime (.palette 4 6 [71, 75, 80, 88, 111] [2406094903, 1180026021]) (.composite (.composite (.prime (.palette 4 6 [70, 72, 74, 76, 80] [1342660345, 1008851691]) .size)))))))) .size) (.composite (.prime (.exponent 5 (.composite (.composite (.prime (.palette 4 6 [70, 73, 78, 85, 102] [1243608659, 437230329]) .size))) .size) .size))))) .size)) (.composite (.prime (.exponent 4 (.prime (.exponent 5 (.composite (.prime (.exponent 6 (.composite (.composite (.prime (.palette 4 6 [191, 284, 613, 5625] [3740902057, 2570872827]) (.composite (.composite (.prime (.exponent 7 (.palette 4 6 [186, 271, 546, 4199] [35694865447, 3262596213]) .size) (.prime (.exponent 7 (.palette 4 6 [185, 260, 497, 3393] []) .size) .ratio))))))) (.exponent 6 (.palette 4 6 [68, 73, 78, 89, 119] [34419345043, 103258035129]) .size)) (.composite (.composite (.prime (.exponent 6 (.composite (.composite (.prime (.palette 4 6 [181, 260, 514, 3723] [2760078757, 3413580015]) (.prime (.palette 4 6 [179, 249, 468, 3009] [3866303123, 1865596857]) .ratio)))) .size) .ratio))))) (.exponent 5 (.composite (.prime (.exponent 6 (.composite (.composite (.prime (.palette 4 6 [74, 81, 93, 130] [147506555515, 70294200177]) (.palette 4 6 [69, 72, 77, 83, 97] [1112648567, 3337945701])))) .size) (.composite (.composite (.prime (.palette 4 6 [68, 70, 74, 78, 86] [108798101, 326394303]) .size))))) .size)) (.composite (.prime (.exponent 5 (.composite (.composite (.prime (.exponent 6 (.composite (.composite (.prime (.palette 4 6 [177, 253, 491, 3406] [2826402809, 3170128875]) .ratio))) .size) .ratio))) .size) .ratio))) (.exponent 4 (.prime (.exponent 5 (.composite (.prime (.exponent 6 (.palette 4 6 [70, 75, 82, 95, 137] [93657772213, 103507735071]) .size) (.composite (.composite (.prime (.palette 4 6 [68, 71, 75, 80, 90] [112168879, 336506637]) .size))))) .size) (.composite (.prime (.exponent 5 (.composite (.composite (.prime (.palette 4 6 [67, 70, 73, 76, 83] [2169335723, 2474698497]) .size))) .size) .size))) .size)) (.prime (.exponent 4 (.composite (.prime (.exponent 5 (.composite (.composite (.prime (.exponent 6 (.composite (.composite (.prime (.palette 4 6 [175, 249, 480, 3248] [1342684963, 4028054889]) .ratio))) .size) .ratio))) .size) .ratio)) (.exponent 4 (.composite (.prime (.exponent 5 (.composite (.composite (.prime (.palette 4 6 [66, 68, 71, 73, 75] [3536203187, 1746098457]) .size))) .size) .size)) .size)) .ratio)))))) (.exponent 3 (.composite (.composite (.prime (.exponent 4 (.palette 4 6 [65, 70, 78, 88, 105, 141, 328] []) .size) (.composite (.prime (.exponent 4 (.prime (.exponent 5 (.composite (.prime (.exponent 6 (.palette 4 6 [74, 81, 90, 110, 181] [57861933923, 39347200041]) .size) (.composite (.composite (.prime (.palette 4 6 [72, 76, 82, 92, 120] [1077584153, 436114923]) .ratio))))) .size) (.composite (.prime (.exponent 5 (.composite (.composite (.prime (.exponent 6 (.palette 4 6 [71, 75, 80, 88, 109] [102205761853, 141869910711]) .size) .ratio))) .size) .size))) .size) (.prime (.exponent 4 (.composite (.prime (.exponent 5 (.composite (.composite (.prime (.palette 4 6 [70, 74, 79, 86, 104] [1824063695, 2276033901]) .size))) .size) .size)) .size) .size)))))) .size)) (.composite (.composite (.prime (.exponent 3 (.composite (.prime (.palette 5 6 [102, 118, 143, 183, 268, 561, 4713] []) .ratio)) (.exponent 3 (.composite (.prime (.exponent 4 (.prime (.exponent 5 (.composite (.prime (.palette 5 6 [69, 74, 80, 92, 127] [3839736731, 2156397399, 3593995665]) (.composite (.composite (.prime (.palette 5 6 [67, 70, 73, 77, 84] [489168737, 3258068085, 1467506211]) .size))))) .size) .ratio) .size) .ratio)) .size)) .ratio))))))))) (.exponent 2 (.composite (.prime (.exponent 3 (.composite (.composite (.prime (.palette 5 6 [75, 88, 104, 132, 193, 391, 2892] []) (.prime (.exponent 4 (.composite (.composite (.prime (.exponent 5 (.palette 5 6 [84, 97, 120, 164, 289, 1421] []) .size) (.composite (.prime (.exponent 5 (.prime (.exponent 6 (.composite (.prime (.palette 5 6 [113, 145, 229, 862] [642149161]) (.composite (.composite (.prime (.palette 5 6 [109, 135, 201, 605] [1655163211]) (.composite (.composite (.prime (.palette 5 6 [106, 129, 179, 451] [7477963813]) (.prime (.palette 5 6 [106, 123, 163, 365] [2516174867]) (.composite (.composite (.prime (.palette 5 6 [103, 117, 149, 281] [1063923821]) (.composite (.prime (.palette 5 6 [102, 114, 137, 227] [7603442113]) (.prime (.palette 5 6 [101, 110, 127, 181] [4016891471]) (.palette 5 6 [94, 99, 105, 115, 136] [5519879303])))))))))))))))) .size) (.composite (.prime (.exponent 6 (.composite (.composite (.prime (.palette 5 6 [107, 131, 192, 553] [7810757303]) (.composite (.composite (.prime (.palette 5 6 [104, 125, 171, 413] [7016443001]) (.palette 5 6 [93, 103, 120, 156, 333] [1456668643]))))))) .size) (.composite (.composite (.prime (.exponent 6 (.palette 5 6 [91, 101, 120, 161, 366] [9519189913]) .size) (.composite (.composite (.prime (.exponent 6 (.prime (.palette 5 6 [98, 111, 139, 266] [2429134723]) (.composite (.composite (.prime (.palette 5 6 [95, 105, 127, 205] [9907747069]) (.palette 5 6 [89, 94, 102, 117, 165] [2452351543]))))) .size) (.prime (.exponent 6 (.palette 5 6 [88, 94, 104, 125, 198] []) .size) (.composite (.composite (.prime (.exponent 6 (.palette 5 6 [86, 91, 98, 110, 146] [7636066895]) .size) (.composite (.prime (.exponent 6 (.palette 5 6 [85, 89, 93, 98, 109] [3364076395]) .size) .size))))))))))))))) .size) (.prime (.exponent 5 (.composite (.prime (.exponent 6 (.composite (.composite (.prime (.palette 5 6 [106, 129, 188, 527] [8539875181]) (.composite (.composite (.prime (.palette 5 6 [103, 123, 167, 393] [3849833635]) (.palette 5 6 [92, 102, 118, 152, 318] [1666984337]))))))) .size) (.composite (.composite (.prime (.exponent 6 (.palette 5 6 [90, 100, 118, 157, 349] [7970372867]) .size) (.composite (.composite (.prime (.exponent 6 (.palette 5 6 [88, 96, 109, 136, 253] [9488601581]) .size) (.prime (.exponent 6 (.palette 5 6 [87, 93, 102, 122, 189] []) .size) (.composite (.composite (.prime (.exponent 6 (.composite (.prime (.palette 5 6 [90, 97, 107, 139] [9987041891]) (.palette 5 6 [86, 89, 93, 99, 111] [3693330805]))) .size) (.composite (.prime (.exponent 6 (.palette 5 6 [85, 88, 91, 96, 104] [7587174377]) .size) .size)))))))))))))) .size) (.composite (.prime (.exponent 5 (.composite (.composite (.prime (.exponent 6 (.palette 5 6 [88, 98, 114, 150, 319] [6372106063]) .size) (.composite (.composite (.prime (.exponent 6 (.palette 5 6 [86, 94, 106, 130, 232] [708271969]) .size) (.prime (.exponent 6 (.palette 5 6 [86, 91, 99, 117, 173] []) .size) (.composite (.composite (.prime (.exponent 6 (.palette 5 6 [84, 88, 94, 102, 127] [11101934345]) .size) .size)))))))))) .size) (.composite (.composite (.prime (.exponent 5 (.composite (.composite (.prime (.exponent 6 (.palette 5 6 [84, 91, 102, 122, 205] [5613494131]) .size) (.prime (.exponent 6 (.palette 5 6 [84, 89, 96, 110, 153] []) .size) (.composite (.composite (.prime (.exponent 6 (.palette 5 6 [82, 85, 90, 96, 112] [9331463915]) .size) .size))))))) .size) (.composite (.composite (.prime (.exponent 5 (.prime (.exponent 6 (.palette 5 6 [82, 86, 92, 104, 138] []) .size) (.composite (.composite (.prime (.exponent 6 (.palette 5 6 [80, 83, 87, 91, 101] [2138054789]) .size) .size)))) .size) (.prime (.exponent 5 (.palette 5 6 [77, 80, 82, 86, 90, 98] []) .size) .size))))))))))))))) .size) (.composite (.composite (.prime (.exponent 4 (.palette 5 6 [73, 80, 91, 108, 137, 209, 722] []) .size) (.composite (.prime (.exponent 4 (.prime (.exponent 5 (.composite (.prime (.exponent 6 (.palette 5 6 [87, 99, 117, 163, 399] [11686246903]) .size) (.composite (.composite (.prime (.exponent 6 (.palette 5 6 [85, 93, 107, 136, 264] [8153079829]) .size) (.composite (.composite (.prime (.exponent 6 (.palette 5 6 [83, 90, 99, 118, 191] [8839149691]) .size) (.prime (.exponent 6 (.composite (.composite (.prime (.palette 5 6 [87, 93, 106, 143] [995498543]) (.palette 5 6 [82, 86, 91, 97, 115] [2990479949])))) .size) .ratio))))))))) .size) (.composite (.prime (.exponent 5 (.composite (.composite (.prime (.exponent 6 (.palette 5 6 [83, 91, 104, 130, 241] [1126966313]) .size) (.composite (.composite (.prime (.exponent 6 (.prime (.palette 5 6 [88, 96, 113, 175] [8876513459]) (.composite (.composite (.prime (.palette 5 6 [86, 92, 103, 135] [15359479757]) .ratio)))) .size) (.prime (.exponent 6 (.palette 5 6 [81, 85, 91, 101, 131] [10314379585]) .size) .ratio))))))) .size) (.composite (.composite (.prime (.exponent 5 (.composite (.composite (.prime (.exponent 6 (.palette 5 6 [80, 85, 93, 106, 155] [641261861]) .size) (.prime (.exponent 6 (.palette 5 6 [79, 83, 87, 95, 116] [951012115]) .size) .size)))) .size) .ratio)))))) .size) (.prime (.exponent 4 (.composite (.prime (.exponent 5 (.composite (.composite (.prime (.exponent 6 (.palette 5 6 [83, 90, 103, 127, 230] [11665950259]) .size) (.composite (.composite (.prime (.exponent 6 (.palette 5 6 [81, 87, 95, 110, 167] [16002959293]) .size) (.prime (.exponent 6 (.palette 5 6 [80, 84, 89, 99, 124] [4254665915]) .size) .ratio))))))) .size) (.composite (.composite (.prime (.exponent 5 (.composite (.composite (.prime (.exponent 6 (.palette 5 6 [79, 84, 91, 104, 148] [4926761287]) .size) .ratio))) .size) .ratio))))) .size) (.composite (.prime (.exponent 4 (.composite (.composite (.prime (.exponent 5 (.composite (.composite (.prime (.exponent 6 (.palette 5 6 [77, 82, 88, 99, 135] [12288597923]) .size) .ratio))) .size) .ratio))) .size) .size)))))))))))) (.exponent 3 (.composite (.composite (.prime (.palette 5 6 [48, 52, 56, 60, 67, 81, 125] []) (.prime (.exponent 4 (.composite (.composite (.prime (.exponent 5 (.palette 5 6 [50, 52, 54, 57, 60, 61] []) .size) .size))) .size) .size)))) .size)) (.composite (.composite (.prime (.exponent 3 (.prime (.palette 5 6 [72, 81, 93, 113, 152, 257, 1127] []) (.composite (.composite (.prime (.palette 5 6 [70, 77, 87, 102, 127, 186, 573] []) (.composite (.prime (.palette 5 6 [69, 75, 83, 93, 108, 145, 316] []) (.prime (.palette 5 6 [69, 74, 79, 85, 95, 113, 182] []) .ratio))))))) .size) (.prime (.exponent 3 (.composite (.composite (.prime (.exponent 4 (.palette 4 6 [70, 76, 86, 100, 124, 180, 536] []) .size) (.composite (.prime (.exponent 4 (.prime (.exponent 5 (.composite (.prime (.exponent 6 (.palette 5 6 [82, 91, 106, 140, 296] [6549053615]) .size) (.composite (.composite (.prime (.exponent 6 (.palette 5 6 [80, 86, 97, 117, 195] [7242339773]) .size) .ratio))))) .size) (.composite (.prime (.exponent 5 (.composite (.composite (.prime (.exponent 6 (.palette 4 6 [78, 84, 94, 112, 179] [7019499121, 881208147]) .size) .ratio))) .size) .ratio))) .size) (.prime (.exponent 4 (.composite (.prime (.exponent 5 (.composite (.composite (.prime (.exponent 6 (.palette 4 6 [78, 83, 93, 110, 170] [10871474891, 11476312161]) .size) .ratio))) .size) .ratio)) .size) .ratio)))))) .size) (.composite (.composite (.prime (.exponent 3 (.composite (.prime (.palette 5 6 [67, 72, 79, 87, 100, 128, 248] []) .ratio)) .size) .ratio))))))))) (.exponent 2 (.composite (.prime (.exponent 3 (.composite (.composite (.prime (.palette 5 6 [49, 53, 58, 63, 72, 89, 152] []) (.prime (.exponent 4 (.composite (.composite (.prime (.exponent 5 (.palette 5 6 [51, 54, 57, 61, 66, 74] []) .size) .size))) .size) .size)))) .size) .size)) .size))) _ (by decide) (by decide) (by decide)

theorem node_4 : (⟨[⟨3,1,true⟩, ⟨5,1,true⟩, ⟨23,1,true⟩],25,9⟩ : Box).ClosedBelow (10^21) :=
  sound (cuts := []) (by simp) (.composite (.composite (.prime (.exponent 3 (.prime (.palette 5 6 [164, 210, 292, 471, 1016, 4454, 336311] []) (.composite (.composite (.prime (.palette 5 6 [160, 200, 273, 424, 850, 3228, 170912] []) (.composite (.prime (.palette 5 6 [157, 195, 260, 388, 727, 2514, 94384] []) .ratio)))))) (.exponent 3 (.prime (.palette 5 6 [101, 120, 148, 203, 330, 827, 11596] []) (.composite (.composite (.prime (.exponent 4 (.composite (.prime (.exponent 5 (.prime (.exponent 6 (.composite (.prime (.palette 5 6 [183, 276, 599, 5893] [2614427397]) (.composite (.composite (.prime (.palette 5 6 [177, 256, 526, 4134] [5863722399]) (.composite (.composite (.prime (.palette 5 6 [172, 244, 468, 3086] [1087450641]) (.prime (.exponent 7 (.palette 5 6 [171, 234, 426, 2494] [82583877447]) .size) .ratio))))))))) (.exponent 6 (.palette 5 6 [65, 71, 79, 91, 137] [175329257409]) .size)) (.composite (.prime (.exponent 6 (.composite (.composite (.prime (.palette 5 6 [173, 249, 503, 3782] [4649156955]) (.composite (.composite (.prime (.palette 5 6 [169, 237, 447, 2823] [3959220501]) .ratio)))))) (.exponent 6 (.palette 5 6 [63, 66, 69, 73, 80] []) .size)) (.composite (.composite (.prime (.palette 7 6 [133, 164, 228, 421, 2503] []) .ratio)))))) (.exponent 5 (.prime (.palette 5 6 [66, 72, 80, 93, 143] [2548779507]) (.composite (.prime (.palette 5 6 [65, 68, 72, 78, 92] [1632967551]) .size))) .size)) (.prime (.exponent 5 (.composite (.prime (.exponent 6 (.composite (.composite (.prime (.palette 5 6 [171, 245, 491, 3606] [3241167417]) (.composite (.composite (.prime (.palette 5 6 [167, 233, 437, 2692] [2001633687]) .ratio)))))) (.exponent 6 (.palette 5 6 [62, 65, 67, 71, 76] []) .size)) .ratio)) (.exponent 5 (.composite (.prime (.palette 5 6 [63, 67, 69, 74, 83] [5135468967]) .size)) .size)) .ratio))) (.exponent 4 (.composite (.prime (.exponent 5 (.prime (.palette 5 6 [67, 74, 83, 98, 159] [1784443023]) (.composite (.prime (.palette 5 6 [66, 70, 74, 82, 102] [3314687499]) .size))) .size) (.prime (.exponent 5 (.composite (.prime (.palette 5 6 [65, 69, 73, 80, 97] [2903332617]) .size)) .size) .size))) .size)) (.composite (.prime (.exponent 4 (.prime (.exponent 5 (.composite (.prime (.exponent 6 (.composite (.composite (.prime (.palette 5 6 [167, 236, 466, 3254] [5819423733, 4640271119]) .ratio))) .size) .ratio)) (.exponent 5 (.composite (.prime (.palette 5 6 [62, 65, 67, 71, 75] [256513707, 1790844241]) .size)) .size)) .ratio) (.exponent 4 (.prime (.exponent 5 (.composite (.prime (.palette 5 6 [63, 66, 68, 72, 79] [4581360657, 5599440803]) .size)) .size) .size) .size)) .ratio)))))) (.exponent 3 (.prime (.palette 5 6 [62, 68, 75, 87, 107, 153, 399] []) (.composite (.composite (.prime (.palette 5 6 [61, 65, 71, 78, 90, 111, 203] []) (.composite (.prime (.palette 5 6 [60, 63, 67, 72, 77, 86, 112] []) .size)))))) .size))) (.prime (.exponent 3 (.composite (.composite (.prime (.exponent 4 (.composite (.prime (.exponent 5 (.prime (.exponent 6 (.composite (.prime (.exponent 7 (.composite (.composite (.prime (.palette 5 6 [831, 3122, 159885] [6733290827]) (.composite (.composite (.prime (.palette 5 6 [802, 2911, 126476] [7628118053]) (.prime (.palette 5 6 [793, 2731, 105100] [8226782227]) (.composite (.composite (.prime (.palette 5 6 [769, 2532, 87823] [1771650157]) .ratio)))))))))) (.exponent 7 (.palette 5 6 [159, 230, 455, 3401] []) (.palette 5 6 [60, 63, 66, 72] [186941479]))) (.composite (.composite (.prime (.exponent 7 (.composite (.composite (.prime (.palette 5 6 [771, 2741, 112158] [7228576511]) (.prime (.palette 5 6 [762, 2572, 93202] [5463794473]) .ratio)))) (.exponent 7 (.palette 5 6 [150, 205, 376, 2116] [609028837457]) .size)) (.composite (.composite (.prime (.exponent 7 (.prime (.palette 5 6 [735, 2438, 83724] [1463817127]) .ratio) (.exponent 7 (.palette 5 6 [142, 188, 317, 1419] [373468951217]) .size)) .ratio)))))))) (.exponent 6 (.composite (.prime (.palette 5 6 [163, 237, 476, 3718] [2527532821]) (.composite (.composite (.prime (.palette 5 6 [158, 220, 418, 2608] [8895851215]) (.composite (.composite (.prime (.palette 5 6 [154, 210, 371, 1947] [2642693089]) .ratio)))))))) (.exponent 6 (.palette 5 6 [59, 63, 67, 72, 86] []) .size))) (.composite (.prime (.exponent 6 (.composite (.composite (.prime (.exponent 7 (.composite (.composite (.prime (.palette 5 6 [748, 2622, 102613] [1588623931]) (.prime (.palette 5 6 [740, 2460, 85270] [6328210061]) .ratio)))) (.exponent 7 (.palette 5 6 [146, 199, 360, 1936] [383973585493]) .size)) .ratio))) (.exponent 6 (.palette 5 6 [122, 151, 207, 382, 2183] []) .size)) .ratio))) (.exponent 5 (.prime (.exponent 6 (.composite (.prime (.palette 5 6 [165, 241, 487, 3899] [4724941103]) (.composite (.composite (.prime (.palette 5 6 [160, 223, 428, 2735] [6694756157]) (.composite (.composite (.prime (.palette 5 6 [156, 213, 380, 2042] [2713937363]) .ratio)))))))) (.exponent 6 (.palette 5 6 [60, 64, 68, 74, 90] [299917772131]) .size)) (.composite (.prime (.exponent 6 (.composite (.composite (.prime (.palette 5 6 [156, 217, 409, 2502] [3985243633]) (.composite (.composite (.prime (.palette 5 6 [152, 207, 364, 1868] [4725417823]) .ratio)))))) .size) .ratio))) (.exponent 5 (.prime (.palette 5 6 [61, 65, 69, 76, 95] [5085104825]) .size) .size))) (.prime (.exponent 5 (.composite (.prime (.exponent 6 (.composite (.composite (.prime (.exponent 7 (.composite (.composite (.prime (.palette 5 6 [736, 2560, 97840] [2021379545]) (.prime (.palette 5 6 [728, 2402, 81304] [10467019327]) .ratio)))) (.exponent 7 (.palette 5 6 [145, 196, 351, 1846] [195244901207]) .size)) .ratio))) (.exponent 6 (.palette 5 6 [121, 149, 204, 373, 2081] []) .size)) .ratio)) (.exponent 5 (.composite (.prime (.exponent 6 (.composite (.composite (.prime (.palette 5 6 [153, 210, 390, 2275] [8634732169]) .ratio))) .size) .ratio)) .size)) .ratio))) (.exponent 4 (.composite (.prime (.exponent 5 (.prime (.exponent 6 (.composite (.prime (.palette 5 6 [169, 249, 513, 4321] [6348302395]) (.composite (.composite (.prime (.palette 5 6 [164, 231, 450, 3031] [1711172641]) (.composite (.composite (.prime (.palette 5 6 [160, 220, 400, 2262] [7764789295]) .ratio)))))))) (.exponent 6 (.palette 5 6 [61, 66, 71, 78, 100] [49464885503]) .size)) (.composite (.prime (.exponent 6 (.composite (.composite (.prime (.palette 5 6 [160, 224, 431, 2773] [2492537189]) (.composite (.composite (.prime (.palette 5 6 [156, 214, 383, 2070] [1943676971]) .ratio)))))) .size) .ratio))) (.exponent 5 (.prime (.palette 5 6 [62, 66, 72, 80, 105] [3463574221]) .size) .size)) (.prime (.exponent 5 (.composite (.prime (.exponent 6 (.composite (.composite (.prime (.palette 5 6 [158, 221, 420, 2644] [8484925447]) .ratio))) .size) .ratio)) .size) .ratio))) (.exponent 4 (.composite (.prime (.exponent 5 (.prime (.palette 5 6 [63, 68, 74, 84, 116] [287678705]) (.composite (.prime (.palette 5 6 [62, 65, 67, 70, 74] [1063517557]) .size))) .size) (.prime (.exponent 5 (.palette 5 6 [59, 61, 64, 66, 69, 71] [983672473]) .size) .size))) .size))) (.composite (.prime (.exponent 4 (.prime (.exponent 5 (.composite (.prime (.exponent 6 (.composite (.composite (.prime (.exponent 7 (.composite (.composite (.prime (.palette 5 6 [711, 2432, 88295] [11104318741, 885614587]) .ratio))) (.exponent 7 (.palette 5 6 [141, 189, 334, 1665] [405443339611, 267844352149]) .size)) .ratio))) (.exponent 6 (.composite (.composite (.prime (.palette 5 6 [145, 197, 354, 1878] [11772398809, 7960915831]) .ratio))) .size)) .ratio)) (.exponent 5 (.composite (.prime (.exponent 6 (.composite (.composite (.prime (.palette 5 6 [149, 203, 370, 2053] [2087088389, 6936321803]) .ratio))) .size) .ratio)) .size)) .ratio) (.exponent 4 (.prime (.exponent 5 (.composite (.prime (.exponent 6 (.composite (.composite (.prime (.palette 5 6 [150, 206, 379, 2153] [10909359103, 3878508337]) .ratio))) .size) .ratio)) .size) .ratio) .size)) .ratio))))) (.exponent 3 (.composite (.composite (.prime (.exponent 4 (.composite (.prime (.exponent 5 (.prime (.exponent 6 (.composite (.prime (.palette 5 6 [177, 264, 560, 5157] [4702618777]) (.composite (.composite (.prime (.palette 5 6 [171, 245, 492, 3618] [5938556059]) (.composite (.composite (.prime (.palette 5 6 [167, 234, 437, 2700] [3746153941]) .ratio)))))))) (.exponent 6 (.palette 5 6 [64, 69, 75, 85, 119] [245714308421]) .size)) (.composite (.prime (.exponent 6 (.composite (.composite (.prime (.palette 5 6 [168, 238, 470, 3310] [2908212551]) (.composite (.composite (.prime (.exponent 7 (.prime (.palette 5 6 [227, 418, 2470] [73274615837]) .ratio) .size) .ratio)))))) .size) .ratio))) (.exponent 5 (.prime (.palette 5 6 [64, 69, 76, 87, 125] [1335944383]) (.composite (.prime (.palette 5 6 [63, 66, 69, 73, 80] [1620640955]) .size))) .size)) (.prime (.exponent 5 (.composite (.prime (.exponent 6 (.composite (.composite (.prime (.palette 5 6 [166, 234, 459, 3156] [6218162845]) .ratio))) .size) .ratio)) (.exponent 5 (.palette 5 6 [59, 62, 64, 66, 70, 73] [877172173]) .size)) .ratio))) (.exponent 4 (.composite (.prime (.exponent 5 (.prime (.palette 5 6 [65, 71, 79, 92, 139] [488531915]) (.composite (.prime (.palette 5 6 [64, 68, 71, 77, 89] [3083824567]) .size))) .size) (.prime (.exponent 5 (.composite (.prime (.palette 5 6 [64, 67, 70, 75, 85] [625929005]) .size)) .size) .size))) .size)) (.composite (.prime (.exponent 4 (.prime (.exponent 5 (.composite (.prime (.exponent 6 (.composite (.composite (.prime (.palette 5 6 [161, 226, 436, 2848] [8115895625, 943020551]) .ratio))) .size) .ratio)) .size) .ratio) .size) .ratio))))) (.exponent 3 (.composite (.composite (.prime (.palette 5 6 [59, 63, 68, 75, 84, 100, 166] []) (.composite (.prime (.exponent 4 (.prime (.exponent 5 (.composite (.prime (.palette 5 6 [65, 68, 72, 78, 91] [3742476355, 2772120109]) .size)) .size) .size) .size) .size))))) .size))) .ratio)))) _ (by decide) (by decide) (by decide)

theorem node_5 (cut_2 : (⟨[⟨3,1,true⟩, ⟨5,1,true⟩, ⟨19,1,true⟩, ⟨23,1,false⟩],25,8⟩ : Box).ClosedBelow (10^21)) : (⟨[⟨3,1,true⟩, ⟨5,1,true⟩, ⟨19,1,false⟩],21,9⟩ : Box).ClosedBelow (10^21) :=
  sound (cuts := [(⟨[⟨3,1,true⟩, ⟨5,1,true⟩, ⟨19,1,true⟩, ⟨23,1,false⟩],25,8⟩ : Box), (⟨[⟨3,1,true⟩, ⟨5,1,true⟩, ⟨19,2,false⟩],21,9⟩ : Box)]) (List.forall_mem_cons.mpr ⟨cut_2,(List.forall_mem_cons.mpr ⟨node_3,(by simp)⟩)⟩) (.exponent 2 (.composite (.prime (.cut 0) (.composite (.composite (.prime (.exponent 3 (.prime (.palette 5 6 [168, 217, 303, 494, 1083, 4900, 407113] []) (.composite (.composite (.prime (.palette 5 6 [164, 207, 284, 445, 906, 3552, 206893] []) (.composite (.prime (.palette 5 6 [162, 202, 270, 407, 775, 2766, 114254] []) (.prime (.palette 5 6 [161, 197, 257, 371, 679, 2164, 65978] []) .ratio))))))) (.exponent 3 (.prime (.palette 5 6 [104, 124, 154, 213, 352, 910, 14038] []) (.composite (.composite (.prime (.palette 5 6 [101, 118, 144, 192, 295, 659, 7134] []) (.composite (.prime (.palette 5 6 [100, 115, 138, 175, 252, 513, 3939] []) (.prime (.palette 5 6 [99, 112, 131, 160, 221, 401, 2275] []) .ratio))))))) (.exponent 3 (.prime (.palette 5 6 [64, 70, 78, 91, 114, 168, 484] []) (.composite (.composite (.prime (.palette 5 6 [62, 67, 73, 82, 96, 122, 246] []) (.composite (.prime (.palette 5 6 [61, 65, 70, 75, 82, 95, 135] []) (.prime (.palette 5 6 [61, 64, 66, 69, 71, 74, 78] []) .size))))))) .size))) (.prime (.exponent 3 (.composite (.composite (.prime (.exponent 4 (.palette 5 6 [163, 205, 280, 438, 886, 3436, 193545] []) (.exponent 4 (.composite (.prime (.exponent 5 (.prime (.exponent 6 (.composite (.prime (.exponent 7 (.palette 5 6 [177, 266, 564, 5230] [16933607711]) (.palette 5 6 [67, 73, 82, 111] [728513041])) (.composite (.composite (.prime (.palette 5 6 [172, 246, 495, 3669] [950350349]) (.composite (.composite (.prime (.palette 5 6 [167, 235, 441, 2739] [921396227]) (.prime (.palette 5 6 [166, 225, 402, 2213] [782066053]) (.composite (.composite (.prime (.palette 5 6 [162, 214, 367, 1709] []) .ratio)))))))))))) (.exponent 6 (.palette 5 6 [64, 69, 75, 86, 121] [47820682387]) .size)) (.composite (.prime (.exponent 6 (.composite (.composite (.prime (.palette 5 6 [168, 239, 474, 3357] [1106368513]) (.composite (.composite (.prime (.palette 5 6 [164, 228, 421, 2506] [747704911]) (.prime (.exponent 7 (.palette 5 6 [162, 218, 384, 2025] []) .size) (.composite (.composite (.prime (.palette 5 6 [159, 208, 351, 1563] []) .ratio)))))))))) (.palette 5 6 [61, 64, 66, 69, 71] [10968283])) (.composite (.composite (.prime (.exponent 6 (.composite (.composite (.prime (.palette 5 6 [159, 219, 397, 2222] [1115188381]) (.prime (.exponent 7 (.palette 5 6 [158, 210, 362, 1796] []) .size) .ratio)))) .size) (.composite (.composite (.prime (.exponent 6 (.prime (.exponent 7 (.palette 5 6 [153, 202, 343, 1613] []) .size) .ratio) .size) .ratio))))))))) (.exponent 5 (.prime (.palette 5 6 [64, 70, 77, 88, 127] [11790665]) (.composite (.prime (.exponent 6 (.palette 5 6 [63, 66, 69, 74, 81] [29588834605]) .size) .size))) .size)) (.prime (.exponent 5 (.composite (.prime (.exponent 6 (.composite (.composite (.prime (.exponent 7 (.palette 5 6 [166, 235, 463, 3201] [54953839355]) .size) (.composite (.composite (.prime (.palette 5 6 [162, 224, 411, 2389] [807817589]) (.prime (.palette 5 6 [160, 215, 375, 1931] [706506307]) .ratio))))))) .size) (.composite (.composite (.prime (.exponent 6 (.composite (.composite (.prime (.palette 5 6 [157, 216, 387, 2118] [1624213487]) (.prime (.palette 5 6 [156, 207, 353, 1712] [1290365113]) .ratio)))) .size) .ratio))))) (.exponent 5 (.composite (.prime (.palette 5 6 [62, 65, 67, 70, 74] [863336293]) .size)) .size)) (.composite (.prime (.exponent 5 (.composite (.composite (.prime (.exponent 6 (.composite (.composite (.prime (.exponent 7 (.palette 5 6 [154, 209, 371, 1938] [101068556011]) .size) .ratio))) .size) .ratio))) .size) .ratio))))) (.exponent 4 (.palette 5 6 [58, 61, 66, 72, 79, 92, 141] []) .size))) (.composite (.prime (.exponent 4 (.prime (.exponent 5 (.composite (.prime (.exponent 6 (.composite (.composite (.prime (.exponent 7 (.composite (.composite (.prime (.palette 5 6 [758, 2676, 106883] [1050550769]) (.prime (.palette 5 6 [750, 2511, 88818] [1498563175]) (.composite (.composite (.prime (.exponent 8 (.palette 5 6 [727, 2327, 74218] [54074557465]) (.palette 5 6 [179, 284, 1107] [587457139])) .ratio))))))) (.exponent 7 (.palette 5 6 [148, 201, 367, 2016] [25439002559]) .size)) (.composite (.composite (.prime (.exponent 7 (.prime (.palette 5 6 [724, 2380, 79786] [662610889]) (.composite (.composite (.prime (.palette 5 6 [701, 2206, 66670] [2555502007]) .ratio)))) (.exponent 7 (.palette 5 6 [140, 185, 309, 1352] [90947568479]) .size)) (.prime (.exponent 7 (.palette 5 6 [386, 693, 2169, 64484] []) (.exponent 7 (.palette 5 6 [138, 176, 277, 1057] [87009568463]) .size)) .ratio))))))) (.exponent 6 (.composite (.composite (.prime (.palette 5 6 [153, 210, 390, 2274] [875704421]) (.composite (.composite (.prime (.palette 5 6 [148, 200, 347, 1697] [931430699]) (.prime (.palette 5 6 [147, 192, 316, 1372] []) .ratio))))))) .size)) (.composite (.composite (.prime (.exponent 6 (.composite (.composite (.prime (.exponent 7 (.prime (.palette 5 6 [695, 2241, 70753] [1121027371]) .ratio) (.exponent 7 (.palette 5 6 [136, 178, 291, 1199] [99236906189]) .size)) .ratio))) (.exponent 6 (.composite (.composite (.prime (.palette 5 6 [140, 185, 307, 1334] [843519011]) .ratio))) .size)) .ratio))))) (.exponent 5 (.composite (.prime (.exponent 6 (.composite (.composite (.prime (.palette 5 6 [156, 216, 408, 2485] [675374881]) (.composite (.composite (.prime (.palette 5 6 [152, 206, 362, 1855] [838516015]) (.prime (.palette 5 6 [151, 198, 330, 1499] [843055481]) .ratio))))))) .size) (.composite (.composite (.prime (.exponent 6 (.composite (.composite (.prime (.palette 5 6 [147, 198, 341, 1645] [1245899581]) .ratio))) .size) .ratio))))) .size)) (.composite (.prime (.exponent 5 (.composite (.composite (.prime (.exponent 6 (.composite (.composite (.prime (.exponent 7 (.prime (.palette 5 6 [675, 2143, 64732] [2407220759]) .ratio) (.exponent 7 (.palette 5 6 [133, 173, 279, 1097] [17652491713]) .size)) .ratio))) (.exponent 6 (.composite (.composite (.prime (.palette 5 6 [137, 179, 294, 1221] [1510521583]) .ratio))) .size)) .ratio))) (.exponent 5 (.composite (.composite (.prime (.exponent 6 (.composite (.composite (.prime (.palette 5 6 [141, 187, 312, 1377] [991951477]) .ratio))) .size) .ratio))) .size)) .ratio))) (.exponent 4 (.prime (.exponent 5 (.composite (.prime (.exponent 6 (.composite (.composite (.prime (.palette 5 6 [158, 220, 417, 2606] [1242645395]) (.composite (.composite (.prime (.palette 5 6 [154, 209, 371, 1946] [958380125]) (.prime (.exponent 7 (.palette 5 6 [152, 201, 338, 1572] []) .size) .ratio))))))) .size) (.composite (.composite (.prime (.exponent 6 (.composite (.composite (.prime (.palette 5 6 [149, 201, 350, 1725] [1139903783]) .ratio))) .size) .ratio))))) .size) (.composite (.prime (.exponent 5 (.composite (.composite (.prime (.exponent 6 (.composite (.composite (.prime (.palette 5 6 [146, 195, 334, 1578] [1472641795]) .ratio))) .size) .ratio))) .size) .ratio))) .size)) (.prime (.exponent 4 (.composite (.prime (.exponent 5 .ratio (.exponent 5 (.composite (.composite (.prime (.exponent 6 .ratio .size) .ratio))) .size)) .ratio)) (.exponent 4 (.composite (.prime (.exponent 5 (.composite (.composite (.prime (.exponent 6 .ratio .size) .ratio))) .size) .ratio)) .size)) .ratio)))))) (.exponent 3 (.composite (.composite (.prime (.exponent 4 (.palette 4 6 [99, 115, 141, 185, 282, 617, 6243] []) (.exponent 4 (.composite (.prime (.exponent 5 (.prime (.exponent 6 (.palette 4 6 [68, 75, 84, 101, 168] [38838609967, 33893908365]) .size) (.composite (.prime (.exponent 6 (.palette 4 6 [67, 71, 76, 85, 108] [28341733163, 39958696833]) .size) .size))) .size) (.prime (.exponent 5 (.composite (.prime (.exponent 6 (.palette 4 6 [66, 70, 75, 83, 103] [38651968297, 21530851707]) .size) .size)) .size) .size))) .size)) (.composite (.prime (.exponent 4 (.prime (.exponent 5 (.composite (.prime (.exponent 6 (.composite (.composite (.prime (.exponent 7 (.palette 4 6 [169, 241, 480, 3447] [6264094741, 18792284223]) .size) (.composite (.composite (.prime (.exponent 7 (.palette 4 6 [165, 230, 427, 2573] [54213093499, 78079531377]) .size) (.prime (.palette 4 6 [163, 220, 389, 2080] [1283897933, 1033035495]) .ratio))))))) (.exponent 6 (.palette 4 6 [62, 64, 66, 70, 73] [29504334583, 22245172581]) .size)) (.composite (.composite (.prime (.exponent 6 (.composite (.composite (.prime (.palette 5 6 [160, 221, 402, 2282] [690393313]) .ratio))) .size) .ratio))))) (.exponent 5 (.composite (.prime (.palette 4 6 [63, 66, 68, 73, 80] [825241355, 1212532737]) .size)) .size)) (.composite (.prime (.exponent 5 (.composite (.composite (.prime (.exponent 6 (.composite (.composite (.prime (.palette 5 6 [156, 214, 385, 2088] [754305317]) .ratio))) .size) .ratio))) .size) .ratio))) (.exponent 4 (.prime (.exponent 5 (.composite (.prime (.exponent 6 (.palette 4 6 [64, 67, 70, 75, 84] [21488570545, 6649660947]) .size) .size)) .size) .size) .size)) (.prime (.exponent 4 (.composite (.prime (.exponent 5 (.composite (.composite (.prime (.exponent 6 (.composite (.composite (.prime (.palette 4 6 [155, 211, 375, 1991] [1527531847, 958606293]) .ratio))) .size) .ratio))) .size) .ratio)) .size) .ratio)))))) (.exponent 3 (.composite (.composite (.prime (.palette 4 6 [61, 65, 71, 78, 89, 110, 201] []) (.composite (.prime (.exponent 4 (.prime (.exponent 5 (.composite (.prime (.exponent 6 (.palette 4 6 [67, 71, 76, 86, 111] [21201788039, 19914741141]) .size) (.palette 5 6 [63, 66, 67, 70, 72, 73] [701922505]))) .size) .size) .size) .size))))) .size))) (.composite (.composite (.prime (.exponent 3 (.composite (.prime (.palette 5 6 [156, 194, 258, 383, 715, 2449, 89551] []) .ratio)) (.exponent 3 (.composite (.prime (.exponent 4 (.prime (.exponent 5 (.composite (.prime (.exponent 6 (.composite (.composite (.prime (.exponent 7 (.palette 5 6 [155, 214, 402, 2420] [4479011293, 13437033879]) .size) (.composite (.composite (.prime (.palette 5 6 [151, 204, 358, 1806] [1315851571, 1950650265]) .ratio)))))) .size) .ratio)) .size) .ratio) .size) .ratio)) .size)) .ratio))))))))) (.cut 1)) _ (by decide) (by decide) (by decide)

theorem node_root (cut_0 : (⟨[⟨3,1,true⟩, ⟨5,1,true⟩, ⟨13,1,false⟩],15,9⟩ : Box).ClosedBelow (10^21)) (cut_1 : (⟨[⟨3,1,true⟩, ⟨5,1,true⟩, ⟨17,1,false⟩],19,9⟩ : Box).ClosedBelow (10^21)) (cut_2 : (⟨[⟨3,1,true⟩, ⟨5,1,true⟩, ⟨19,1,true⟩, ⟨23,1,false⟩],25,8⟩ : Box).ClosedBelow (10^21)) : (⟨[⟨3,1,true⟩, ⟨5,1,true⟩],13,10⟩ : Box).ClosedBelow (10^21) :=
  sound (cuts := [(⟨[⟨3,1,true⟩, ⟨5,1,true⟩, ⟨13,1,false⟩],15,9⟩ : Box), (⟨[⟨3,1,true⟩, ⟨5,1,true⟩, ⟨17,1,false⟩],19,9⟩ : Box), (⟨[⟨3,1,true⟩, ⟨5,1,true⟩, ⟨23,1,true⟩],25,9⟩ : Box), (⟨[⟨3,1,true⟩, ⟨5,1,true⟩, ⟨19,1,false⟩],21,9⟩ : Box)]) (List.forall_mem_cons.mpr ⟨cut_0,(List.forall_mem_cons.mpr ⟨cut_1,(List.forall_mem_cons.mpr ⟨node_4,(List.forall_mem_cons.mpr ⟨(node_5 cut_2),(by simp)⟩)⟩)⟩)⟩) (.prime (.cut 0) (.composite (.prime (.cut 1) (.prime (.cut 3) (.composite (.prime (.exponent 2 (.cut 2) (.exponent 2 (.composite (.composite (.prime (.exponent 3 (.prime (.palette 5 6 [104, 124, 156, 215, 357, 928, 14622] []) (.composite (.composite (.prime (.palette 5 6 [102, 119, 146, 194, 299, 673, 7430] []) (.composite (.prime (.palette 5 6 [100, 116, 139, 177, 255, 524, 4103] []) .ratio)))))) (.exponent 3 (.prime (.palette 5 6 [64, 71, 79, 92, 116, 172, 504] []) (.composite (.composite (.prime (.exponent 4 (.composite (.prime (.exponent 5 (.prime (.exponent 6 (.palette 5 6 [74, 83, 97, 125, 256] [17564908941]) .size) (.composite (.prime (.exponent 6 (.palette 5 6 [73, 79, 87, 104, 164] [96934313025]) .size) (.composite (.composite (.prime (.palette 5 6 [71, 74, 80, 87, 108] [1893011139]) .ratio)))))) .size) (.prime (.exponent 5 (.composite (.prime (.exponent 6 (.palette 5 6 [72, 78, 86, 102, 156] [72484623291]) .size) (.composite (.composite (.prime (.palette 5 6 [70, 74, 79, 85, 103] [398597761]) .size))))) .size) (.composite (.prime (.exponent 5 .ratio .size) .size))))) .size) (.composite (.prime (.exponent 4 (.prime (.exponent 5 (.composite (.prime (.palette 6 6 [71, 76, 83, 97, 141] [419180175]) .ratio)) .size) .ratio) .size) .ratio)))))) .size)) (.prime (.exponent 3 (.composite (.composite (.prime (.exponent 4 (.composite (.prime (.exponent 5 (.prime (.exponent 6 (.composite (.prime (.palette 5 6 [190, 292, 651, 6951] [3989240081]) (.composite (.composite (.prime (.palette 5 6 [185, 271, 571, 4876] [3256265603]) (.composite (.composite (.prime (.palette 5 6 [180, 258, 508, 3640] [1492874093]) .ratio)))))))) (.exponent 6 (.palette 5 6 [67, 74, 83, 99, 161] [158405845981]) .size)) (.composite (.prime (.exponent 6 (.composite (.composite (.prime (.palette 5 6 [181, 263, 546, 4461] [3219501007]) (.composite (.composite (.prime (.exponent 7 (.palette 5 6 [176, 251, 486, 3330] [33497732833]) .size) .ratio)))))) (.exponent 6 (.palette 5 6 [65, 69, 72, 79, 94] []) .size)) .ratio))) (.exponent 5 (.prime (.palette 5 6 [68, 75, 84, 101, 169] [320338951]) (.composite (.prime (.palette 5 6 [67, 71, 76, 85, 108] [2955455075]) .size))) .size)) (.prime (.exponent 5 (.composite (.prime (.exponent 6 (.composite (.composite (.prime (.palette 5 6 [178, 259, 533, 4253] [2523291125]) (.composite (.composite (.prime (.exponent 7 (.palette 5 6 [174, 247, 474, 3175] [40010576027]) .size) .ratio)))))) (.exponent 6 (.palette 5 6 [64, 68, 71, 77, 90] []) .size)) .ratio)) (.exponent 5 (.composite (.prime (.palette 5 6 [66, 69, 73, 81, 98] [1680885163]) .size)) .size)) .ratio))) (.exponent 4 (.composite (.prime (.exponent 5 (.prime (.palette 5 6 [70, 77, 87, 107, 187] [3597822451]) (.composite (.prime (.exponent 6 (.palette 5 6 [68, 73, 78, 89, 120] [17709313535]) .size) (.composite (.composite (.prime (.palette 5 6 [67, 69, 72, 75, 79] [3392524973]) .size)))))) .size) (.prime (.exponent 5 (.composite (.prime (.exponent 6 (.palette 5 6 [68, 72, 77, 87, 114] [193874122501]) .size) .ratio)) .size) .size))) .size)) (.composite (.prime (.exponent 4 (.prime (.exponent 5 (.composite (.prime (.exponent 6 (.composite (.composite (.prime (.palette 5 6 [174, 250, 507, 3838] [5697288769, 1232152207]) .ratio))) (.exponent 6 (.palette 5 6 [63, 66, 69, 73, 81] [42842337691, 153300249685]) .size)) .ratio)) (.exponent 5 (.composite (.prime (.palette 5 6 [64, 68, 71, 77, 89] [4124879327, 70330193]) .size)) .size)) .ratio) (.exponent 4 (.prime (.exponent 5 (.composite (.prime (.palette 6 6 [65, 68, 72, 79, 93] [1907735149]) .size)) .size) .size) .size)) .ratio))))) (.exponent 3 (.composite (.composite (.prime (.exponent 4 (.composite (.prime (.exponent 5 (.prime (.exponent 6 (.palette 5 6 [72, 80, 93, 116, 224] [145424222017]) .size) (.composite (.prime (.palette 5 6 [71, 76, 83, 98, 143] [2816913125]) (.composite (.composite (.prime (.palette 5 6 [69, 72, 76, 82, 95] [910557887]) .size)))))) .size) (.prime (.exponent 5 (.composite (.prime (.palette 5 6 [70, 75, 82, 95, 137] [2460725479]) .ratio)) .size) .ratio))) .size) (.composite (.prime (.exponent 4 (.prime (.exponent 5 (.composite (.prime (.palette 6 6 [69, 73, 79, 91, 123] [2380946795]) .ratio)) .size) .ratio) .size) .size))))) .size)) (.composite (.composite (.prime (.exponent 3 .ratio (.exponent 3 (.composite (.prime (.exponent 4 .ratio .size) .size)) .size)) .ratio))))))) (.exponent 2 (.composite (.composite (.prime (.exponent 3 (.prime (.palette 5 6 [67, 74, 83, 98, 125, 193, 635] []) (.composite (.composite (.prime (.palette 5 6 [65, 70, 78, 88, 105, 140, 323] []) (.composite (.prime (.palette 5 6 [64, 68, 74, 80, 90, 109, 178] []) .ratio)))))) .size) (.prime (.exponent 3 (.composite (.composite (.prime (.exponent 4 (.composite (.prime (.exponent 5 (.prime (.exponent 6 (.palette 5 6 [77, 87, 102, 135, 302] [14313464633]) .size) (.composite (.prime (.exponent 6 (.palette 5 6 [75, 82, 92, 114, 193] [5708799709]) .size) .ratio))) .size) (.prime (.exponent 5 (.composite (.prime (.exponent 6 (.composite (.composite (.prime (.palette 5 6 [81, 91, 111, 184] []) (.composite (.composite (.prime (.palette 5 6 [79, 86, 99, 138] [25279414813]) .ratio)))))) .size) .ratio)) .size) .ratio))) .size) (.composite (.prime (.exponent 4 (.prime (.exponent 5 (.composite (.prime (.exponent 6 (.palette 5 6 [73, 79, 88, 105, 166] [24148441171]) .size) .ratio)) .size) .ratio) .size) .ratio))))) .size) (.composite (.composite (.prime (.exponent 3 .ratio .size) .size))))))) .size))) (.composite (.composite (.prime (.exponent 2 (.prime (.exponent 3 (.composite (.composite (.prime (.palette 5 6 [153, 191, 257, 394, 769, 2781, 126805] []) .ratio))) (.exponent 3 (.composite (.composite (.prime (.palette 5 6 [93, 107, 129, 167, 245, 499, 4090] []) .ratio))) (.exponent 3 (.composite (.composite (.prime (.palette 5 6 [57, 60, 65, 70, 78, 89, 131] []) .ratio))) .size))) .ratio) (.exponent 2 (.prime (.exponent 3 (.composite (.composite (.prime (.palette 5 6 [94, 109, 131, 169, 250, 516, 4372] []) .ratio))) (.exponent 3 (.composite (.composite (.prime (.palette 5 6 [58, 61, 66, 72, 79, 92, 141] []) .ratio))) .size)) .ratio) (.exponent 2 (.prime (.exponent 3 (.composite (.composite (.prime (.palette 5 6 [58, 62, 67, 73, 81, 95, 150] []) .ratio))) .size) .size) .size))) .ratio))))))))) _ (by decide) (by decide) (by decide)
end RankTwelveCertificate

theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.H1 := by
  intro cut_0 cut_1 cut_2
  apply (RankTwelveExport.closed_iff ([(3,1,true), (5,1,true)],13,10)).mpr
  exact RankTwelveCertificate.node_root ((RankTwelveExport.closed_iff ([(3,1,true), (5,1,true), (13,1,false)],15,9)).mp cut_0) ((RankTwelveExport.closed_iff ([(3,1,true), (5,1,true), (17,1,false)],19,9)).mp cut_1) ((RankTwelveExport.closed_iff ([(3,1,true), (5,1,true), (19,1,true), (23,1,false)],25,8)).mp cut_2)
