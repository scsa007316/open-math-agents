import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1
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

theorem node_5_1 : (⟨[⟨3,2,true⟩, ⟨5,1,true⟩],7,10⟩ : Box).ClosedBelow (10^21) :=
  sound (cuts := []) (by simp) (.prime (.palette 3 2 [113, 152, 216, 330, 585, 1314, 4688, 57654, 89838322] []) (.composite (.prime (.palette 3 2 [108, 140, 190, 279, 461, 921, 2854, 25077, 15338250] []) (.prime (.exponent 2 (.palette 3 2 [106, 133, 176, 247, 380, 711, 1905, 12989, 3923738] []) (.exponent 2 (.palette 3 2 [79, 96, 122, 161, 227, 374, 810, 3602, 301826] []) (.exponent 2 (.palette 3 2 [60, 70, 84, 105, 136, 197, 344, 999, 23217] []) (.exponent 2 (.palette 3 2 [45, 51, 58, 68, 81, 103, 146, 277, 1785] []) (.exponent 2 (.palette 3 2 [33, 37, 40, 44, 48, 54, 62, 76, 137] []) .size))))) (.composite (.prime (.exponent 2 (.palette 3 2 [103, 127, 162, 216, 319, 547, 1299, 7142, 1085289] []) (.exponent 2 (.prime (.palette 4 2 [89, 108, 135, 181, 269, 505, 1732, 63840] []) (.composite (.prime (.palette 4 2 [87, 102, 124, 158, 222, 384, 1101, 22886] []) (.composite (.composite (.prime (.palette 4 2 [84, 97, 114, 141, 190, 303, 725, 8921] []) (.prime (.palette 4 2 [84, 94, 108, 130, 168, 248, 508, 4241] []) (.composite (.composite (.prime (.palette 4 2 [82, 90, 102, 120, 147, 200, 362, 1962] []) (.composite (.prime (.palette 4 2 [81, 88, 98, 111, 131, 169, 269, 1022] []) (.prime (.palette 4 2 [80, 87, 94, 104, 118, 143, 204, 574] []) (.composite (.prime (.palette 4 2 [79, 84, 89, 96, 106, 121, 157, 312] []) (.composite (.composite (.prime (.palette 4 2 [78, 81, 85, 90, 95, 105, 121, 177] []) (.composite (.composite (.prime (.palette 4 2 [77, 80, 82, 85, 88, 92, 96, 105] []) .size))))))))))))))))))))) (.exponent 2 (.prime (.palette 4 2 [62, 72, 84, 102, 132, 196, 420, 3755] []) (.composite (.prime (.palette 4 2 [61, 68, 77, 90, 109, 149, 267, 1346] []) (.composite (.composite (.prime (.palette 4 2 [59, 65, 71, 80, 93, 117, 175, 524] []) (.prime (.palette 4 2 [58, 63, 67, 74, 83, 96, 123, 249] []) (.composite (.composite (.prime (.palette 4 2 [57, 60, 64, 68, 72, 77, 87, 115] []) .size)))))))))) (.exponent 2 (.prime (.palette 4 2 [43, 48, 52, 58, 65, 76, 101, 220] []) (.composite (.prime (.palette 4 2 [42, 45, 48, 51, 53, 58, 64, 79] []) .size))) .size)))) (.prime (.exponent 2 (.palette 3 2 [101, 122, 150, 195, 273, 439, 953, 4295, 348111] []) (.exponent 2 (.palette 3 2 [73, 84, 98, 119, 151, 210, 357, 985, 18321] []) (.exponent 2 (.palette 3 2 [52, 58, 64, 73, 84, 100, 133, 226, 964] []) .size))) (.composite (.prime (.exponent 2 (.palette 3 2 [99, 116, 140, 175, 234, 358, 705, 2571, 112103] []) (.exponent 2 (.composite (.composite (.prime (.palette 4 2 [78, 89, 103, 125, 163, 247, 536, 4874] []) (.prime (.palette 4 2 [77, 86, 98, 115, 144, 202, 375, 2317] []) (.composite (.composite (.prime (.palette 4 2 [76, 83, 92, 106, 126, 163, 268, 1072] []) (.composite (.prime (.palette 4 2 [75, 81, 89, 99, 112, 138, 199, 558] []) (.prime (.palette 4 2 [74, 79, 85, 92, 102, 117, 151, 313] []) (.composite (.prime (.palette 4 2 [73, 77, 81, 85, 91, 99, 116, 170] []) (.composite (.composite (.prime (.palette 4 2 [72, 75, 77, 80, 82, 85, 89, 96] []) .size))))))))))))))) (.exponent 2 (.composite (.composite (.prime (.palette 4 2 [53, 57, 61, 66, 74, 87, 111, 211] []) (.prime (.palette 4 2 [52, 55, 58, 61, 66, 71, 78, 100] []) .size)))) .size))) (.composite (.composite (.prime (.exponent 2 (.prime (.palette 4 2 [111, 131, 159, 206, 299, 533, 1605, 42268] []) (.composite (.composite (.prime (.palette 4 2 [109, 126, 150, 190, 262, 430, 1144, 19557] []) (.composite (.prime (.palette 4 2 [108, 123, 144, 177, 233, 364, 850, 10191] []) (.prime (.palette 4 2 [107, 120, 138, 164, 211, 309, 646, 5724] []) (.composite (.prime (.palette 4 2 [106, 117, 131, 153, 188, 261, 496, 3115] []) (.composite (.composite (.prime (.palette 4 2 [104, 113, 126, 143, 170, 226, 382, 1764] []) (.composite (.composite (.prime (.palette 4 2 [103, 111, 121, 134, 157, 197, 305, 1050] []) (.prime (.palette 4 2 [102, 109, 117, 129, 146, 176, 248, 639] []) (.composite (.composite (.prime (.palette 4 2 [101, 107, 114, 122, 135, 155, 197, 385] []) .ratio))))))))))))))))))) (.exponent 2 (.prime (.palette 4 2 [73, 81, 90, 105, 129, 173, 298, 1457] []) (.composite (.composite (.prime (.exponent 3 (.palette 4 2 [71, 77, 86, 97, 112, 140, 212, 674] []) .size) (.composite (.prime (.exponent 3 (.palette 4 2 [70, 76, 82, 90, 100, 118, 157, 351] []) .size) (.prime (.exponent 3 (.palette 4 2 [70, 74, 79, 83, 90, 100, 120, 197] []) .size) (.composite (.prime (.exponent 3 (.palette 4 2 [69, 72, 75, 78, 81, 85, 92, 107] []) .size) .size))))))))) .size)) (.prime (.exponent 2 (.composite (.composite (.prime (.palette 4 2 [108, 124, 149, 187, 257, 421, 1107, 18295] []) (.composite (.prime (.palette 4 2 [107, 122, 143, 174, 229, 356, 822, 9534] []) (.prime (.exponent 3 (.composite (.prime (.exponent 4 (.palette 4 2 [119, 137, 162, 207, 302, 625, 5354] []) (.exponent 4 (.composite (.composite (.prime (.exponent 5 (.palette 4 2 [72, 75, 79, 83, 91, 113] []) .size) .size))) .size)) (.composite (.composite (.prime (.exponent 4 (.palette 4 2 [117, 132, 154, 190, 263, 501, 3185] []) .size) (.composite (.composite (.prime (.exponent 4 (.palette 4 2 [115, 129, 147, 176, 237, 410, 2034] []) .size) (.prime (.exponent 4 (.palette 4 2 [115, 126, 141, 167, 215, 346, 1348] []) .size) (.composite (.composite (.prime (.exponent 4 (.composite (.prime (.exponent 5 (.palette 4 2 [123, 136, 157, 194, 286, 848] []) .size) (.prime (.exponent 5 (.composite (.composite (.prime (.exponent 6 (.palette 4 2 [133, 150, 180, 245, 596] []) .size) (.composite (.prime (.exponent 6 (.palette 4 2 [132, 146, 168, 217, 457] []) .size) (.composite (.composite (.prime (.exponent 6 .ratio .size) .ratio)))))))) .size) (.composite (.composite (.prime (.exponent 5 (.palette 4 2 [121, 130, 143, 163, 208, 422] []) .size) .ratio)))))) .size) (.composite (.prime (.exponent 4 (.palette 4 2 [112, 121, 132, 148, 176, 238, 562] []) .size) (.prime (.exponent 4 (.composite (.composite (.prime (.exponent 5 (.palette 4 2 [119, 128, 140, 159, 199, 387] []) .size) .ratio))) .size) .ratio))))))))))))))) (.exponent 3 (.palette 4 2 [66, 70, 73, 76, 81, 86, 95, 124] []) .size)) (.composite (.prime (.exponent 3 (.palette 4 2 [105, 116, 130, 151, 185, 256, 479, 2914] []) .size) (.composite (.composite (.prime (.exponent 3 (.palette 4 2 [103, 112, 124, 141, 167, 221, 370, 1650] []) .size) (.composite (.composite (.prime (.exponent 3 (.palette 4 2 [102, 110, 119, 133, 154, 193, 295, 982] []) .size) (.prime (.exponent 3 (.palette 4 2 [102, 108, 116, 127, 143, 172, 240, 597] []) .size) .ratio))))))))))))))) (.exponent 2 (.composite (.composite (.prime (.palette 4 2 [70, 76, 84, 94, 109, 134, 198, 590] []) (.composite (.prime (.palette 4 2 [69, 74, 80, 87, 97, 113, 147, 307] []) (.prime (.palette 4 2 [69, 73, 77, 81, 88, 96, 112, 172] []) (.composite (.prime (.palette 4 2 [68, 71, 73, 76, 78, 81, 86, 94] []) .size)))))))) .size)) (.composite (.composite (.prime (.exponent 2 (.composite (.prime (.palette 4 4 [104, 119, 139, 168, 219, 336, 753, 7988] []) (.prime (.palette 4 4 [104, 116, 133, 156, 198, 285, 572, 4486] []) (.composite (.prime (.palette 4 4 [103, 113, 126, 146, 177, 241, 439, 2442] []) (.composite (.composite (.prime (.palette 4 4 [101, 109, 121, 136, 160, 208, 338, 1382] []) (.composite (.composite (.prime (.palette 4 4 [100, 107, 116, 128, 148, 182, 270, 823] []) .ratio))))))))))) (.exponent 2 (.composite (.prime (.exponent 3 (.palette 4 4 [66, 71, 76, 81, 88, 100, 123, 215] []) .size) (.prime (.exponent 3 (.palette 4 4 [66, 69, 73, 76, 80, 85, 94, 121] []) .size) .size))) .size)) (.composite (.prime (.exponent 2 (.prime (.palette 4 8 [102, 115, 131, 153, 193, 275, 543, 4048] []) (.composite (.prime (.palette 4 8 [101, 111, 124, 143, 173, 233, 417, 2203] []) (.composite (.composite (.prime (.palette 4 8 [100, 108, 119, 133, 156, 201, 321, 1247] []) (.composite (.composite (.prime (.palette 4 8 [98, 106, 114, 125, 144, 176, 257, 743] []) .ratio))))))))) (.exponent 2 (.prime (.exponent 3 (.palette 4 8 [64, 67, 70, 73, 76, 79, 84, 98] []) .size) .size) .size)) (.prime (.exponent 2 (.composite (.prime (.exponent 3 (.composite (.composite (.prime (.palette 5 10 [110, 123, 141, 171, 229, 407, 2101] []) (.composite (.composite (.prime (.palette 5 10 [109, 120, 135, 159, 206, 333, 1341] []) (.prime (.palette 5 10 [108, 117, 130, 150, 187, 281, 889] []) (.composite (.composite (.prime (.palette 5 10 [107, 114, 125, 141, 169, 232, 559] []) .ratio)))))))))) .size) (.composite (.composite (.prime (.exponent 3 (.composite (.composite (.prime (.exponent 4 (.prime (.palette 6 10 [118, 132, 154, 198, 314, 1189] []) (.composite (.composite (.prime (.palette 6 10 [116, 128, 147, 181, 269, 815] []) .ratio)))) .size) (.prime (.palette 5 10 [106, 115, 127, 146, 179, 264, 788] []) .ratio)))) .size) (.composite (.composite (.prime (.exponent 3 (.prime (.palette 5 10 [105, 113, 124, 142, 173, 251, 708] []) .ratio) .size) .ratio)))))))) .size) (.composite (.prime (.exponent 2 (.composite (.composite (.prime (.exponent 3 (.composite (.composite (.prime (.exponent 4 (.prime (.palette 6 12 [116, 129, 151, 192, 300, 1088] []) (.composite (.composite (.prime (.palette 6 12 [114, 126, 144, 176, 257, 746] []) .ratio)))) .size) (.prime (.palette 5 12 [105, 113, 125, 143, 174, 253, 721] []) .ratio)))) .size) (.composite (.composite (.prime (.exponent 3 (.prime (.palette 5 12 [103, 111, 122, 139, 168, 240, 648] []) .ratio) .size) .ratio)))))) .size) .ratio))))))))))))))))))))) _ (by decide) (by decide) (by decide)

theorem node_5_2 : (⟨[⟨3,2,true⟩, ⟨5,2,false⟩],7,10⟩ : Box).ClosedBelow (10^21) :=
  sound (cuts := []) (by simp) (.exponent 1 (.prime .primitive (.composite (.prime (.exponent 2 (.palette 2 2 [90, 115, 151, 214, 334, 616, 1669, 11214, 3067650] []) (.exponent 2 (.prime .primitive (.composite (.prime .primitive (.prime .primitive (.composite (.prime .primitive (.composite (.composite (.prime .primitive (.prime .primitive (.composite (.composite (.prime .primitive (.composite (.prime .primitive (.prime .primitive (.composite (.prime .primitive .size)))))))))))))))))) (.exponent 2 (.palette 2 2 [53, 63, 76, 96, 128, 185, 337, 1019, 25352] []) (.exponent 2 (.palette 2 2 [40, 46, 54, 64, 79, 102, 151, 307, 2304] []) (.exponent 2 (.palette 2 2 [31, 34, 38, 43, 49, 56, 68, 92, 209] []) .size))))) (.prime (.palette 2 2 [88, 109, 140, 189, 275, 475, 1114, 5808, 784747] []) (.composite (.prime (.exponent 2 (.palette 3 2 [86, 104, 129, 165, 231, 366, 759, 3194, 217057] []) (.exponent 2 (.prime .primitive (.composite (.prime (.exponent 3 (.palette 2 2 [71, 81, 95, 114, 148, 225, 492, 4577] []) (.exponent 3 (.composite (.composite (.prime .primitive (.prime .primitive .size)))) .size)) (.composite (.composite (.prime (.exponent 3 (.palette 2 2 [69, 77, 87, 102, 127, 177, 324, 1784] []) (.exponent 3 (.prime .primitive .size) .size)) (.prime (.palette 2 2 [68, 75, 83, 94, 112, 145, 227, 848] []) (.composite (.composite (.prime (.exponent 3 (.composite (.prime .primitive (.prime (.exponent 4 (.composite (.prime .primitive (.composite (.composite (.prime .primitive (.composite (.composite (.prime .primitive .size)))))))) .size) (.composite (.prime (.exponent 4 (.palette 2 2 [70, 74, 77, 82, 88, 98, 133] []) .size) .size))))) .size) (.composite (.prime (.exponent 3 (.palette 3 2 [66, 70, 75, 81, 87, 99, 120, 204] []) .size) (.prime (.exponent 3 (.composite (.prime (.exponent 4 (.palette 2 2 [69, 72, 75, 79, 84, 91, 114] []) .size) .size)) .size) .size))))))))))))) (.exponent 2 (.palette 2 2 [45, 51, 57, 64, 74, 88, 114, 187, 751] []) .size))) (.prime (.exponent 2 (.palette 2 2 [85, 100, 119, 149, 198, 293, 557, 1920, 69622] []) (.exponent 2 (.palette 3 2 [61, 69, 78, 91, 109, 140, 208, 440, 3664] []) (.exponent 2 (.palette 2 2 [44, 47, 51, 56, 61, 67, 78, 101, 192] []) .size))) (.composite (.prime (.exponent 2 (.palette 3 2 [83, 95, 111, 134, 169, 239, 412, 1150, 22420] []) (.exponent 2 (.composite (.composite (.prime (.exponent 3 (.palette 3 2 [64, 71, 79, 90, 109, 144, 239, 974] []) .size) (.prime (.palette 3 2 [63, 68, 75, 83, 96, 118, 168, 463] []) (.composite (.composite (.prime (.exponent 3 (.composite (.prime (.exponent 4 (.palette 3 2 [66, 71, 77, 84, 95, 119, 214] []) .size) (.prime (.exponent 4 (.composite (.prime .primitive (.composite (.composite (.prime .primitive .size))))) .size) .size))) .size) (.composite (.prime (.exponent 3 (.palette 3 2 [61, 64, 68, 71, 75, 81, 89, 111] []) .size) .size))))))))) .size)) (.composite (.composite (.prime (.exponent 2 (.palette 3 2 [81, 91, 104, 121, 149, 200, 312, 718, 8453] []) (.exponent 2 (.prime (.palette 3 2 [60, 64, 69, 76, 86, 101, 133, 291] []) (.composite (.composite (.prime (.exponent 3 (.composite (.prime (.exponent 4 (.palette 3 2 [61, 65, 70, 75, 81, 95, 134] []) .size) (.prime (.exponent 4 (.composite (.prime (.exponent 5 (.palette 3 2 [64, 66, 68, 71, 74, 77] []) .size) .size)) .size) .size))) .size) .size)))) .size)) (.prime (.palette 3 2 [80, 88, 99, 114, 136, 172, 246, 495, 3659] []) (.composite (.composite (.prime (.exponent 2 (.composite (.prime (.exponent 3 (.palette 3 2 [85, 94, 106, 122, 146, 196, 336, 1597] []) .size) (.prime (.exponent 3 (.composite (.prime (.exponent 4 (.palette 3 2 [92, 101, 113, 132, 166, 255, 897] []) .size) (.composite (.composite (.prime (.exponent 4 (.palette 3 2 [91, 98, 107, 121, 145, 205, 533] []) .size) (.composite (.composite (.prime (.exponent 4 (.palette 3 2 [89, 95, 102, 113, 130, 168, 340] []) .size) (.prime (.exponent 4 (.composite (.composite (.prime (.exponent 5 (.composite (.prime (.exponent 6 (.palette 3 2 [99, 107, 118, 141, 225] []) .size) (.prime (.exponent 6 (.palette 3 2 [98, 104, 112, 126, 165] []) .size) (.composite (.composite (.prime (.exponent 6 (.palette 3 2 [97, 101, 105, 109, 119] []) .size) .size)))))) .size) (.composite (.prime (.exponent 5 (.palette 3 2 [92, 97, 102, 110, 123, 156] []) .size) (.prime (.exponent 5 (.palette 3 2 [92, 95, 98, 102, 105, 109] []) .size) .size)))))) .size) (.composite (.composite (.prime (.exponent 4 (.composite (.prime (.exponent 5 (.palette 3 2 [91, 95, 100, 107, 117, 142] []) .size) .size)) .size) .size)))))))))))) .size) (.composite (.prime (.exponent 3 (.palette 3 2 [84, 90, 96, 106, 118, 141, 196, 488] []) .size) (.composite (.composite (.prime (.exponent 3 (.palette 3 2 [83, 87, 92, 98, 107, 121, 151, 276] []) .size) (.composite (.composite (.prime (.exponent 3 (.palette 3 2 [81, 85, 89, 93, 99, 106, 121, 164] []) .size) .size))))))))))) .size) (.composite (.prime (.exponent 2 (.prime (.exponent 3 (.palette 3 2 [84, 91, 100, 111, 129, 161, 243, 809] []) .size) (.composite (.prime (.exponent 3 (.palette 3 2 [83, 88, 95, 103, 115, 136, 186, 440] []) .size) (.composite (.composite (.prime (.exponent 3 (.palette 3 2 [82, 85, 91, 96, 104, 117, 143, 249] []) .size) (.composite (.composite (.prime (.exponent 3 (.palette 3 2 [80, 84, 87, 91, 96, 103, 115, 148] []) .size) .size))))))))) .size) (.prime (.exponent 2 (.composite (.prime (.exponent 3 (.palette 3 2 [82, 88, 94, 102, 114, 134, 182, 420] []) .size) (.composite (.composite (.prime (.exponent 3 (.palette 3 2 [81, 85, 90, 95, 103, 115, 140, 237] []) .size) (.composite (.composite (.prime (.exponent 3 (.palette 3 2 [80, 83, 86, 90, 95, 101, 112, 141] []) .size) .size)))))))) .size) (.composite (.prime (.exponent 2 (.palette 3 2 [76, 80, 84, 88, 94, 101, 112, 134, 217] []) .size) (.composite (.composite (.prime (.exponent 2 (.composite (.composite (.prime (.exponent 3 (.palette 3 2 [78, 81, 83, 86, 90, 94, 101, 114] []) .size) .size))) .size) .size)))))))))))))))))))))))) (.prime .primitive (.composite (.prime (.exponent 1 (.palette 2 2 [75, 94, 120, 163, 242, 412, 976, 5015, 613530] []) (.exponent 1 (.exponent 2 (.palette 3 2 [63, 77, 95, 125, 175, 275, 570, 2242, 122706] []) (.exponent 2 (.prime .primitive (.composite (.prime .primitive (.prime .primitive (.composite (.prime .primitive (.composite (.composite (.prime .primitive (.prime .primitive .size)))))))))) (.exponent 2 (.palette 3 2 [37, 42, 48, 56, 67, 83, 115, 203, 1014] []) (.exponent 2 (.palette 3 2 [28, 31, 34, 37, 41, 45, 51, 61, 92] []) .size)))) (.exponent 1 (.palette 3 2 [52, 63, 75, 95, 127, 184, 333, 1003, 24541] []) (.exponent 1 (.exponent 2 (.palette 3 2 [44, 51, 60, 73, 92, 123, 195, 448, 4908] []) (.exponent 2 (.prime .primitive (.composite (.prime .primitive .size))) .size)) (.exponent 1 (.palette 3 2 [36, 42, 47, 55, 66, 82, 114, 200, 981] []) (.exponent 1 (.exponent 2 (.palette 3 2 [30, 34, 38, 42, 48, 55, 66, 89, 196] []) .size) .size)))))) (.prime (.palette 3 2 [74, 89, 111, 144, 199, 318, 651, 2597, 156949] []) (.composite (.prime (.exponent 1 (.palette 2 2 [72, 85, 102, 126, 167, 244, 444, 1428, 43411] []) (.exponent 1 (.exponent 2 (.palette 3 2 [60, 69, 81, 96, 121, 163, 259, 638, 8682] []) (.exponent 2 (.prime .primitive (.composite (.prime .primitive (.composite (.composite (.prime (.exponent 3 (.palette 3 2 [46, 49, 51, 53, 56, 60, 64, 71] []) .size) .size)))))) .size)) (.exponent 1 (.palette 3 2 [50, 56, 64, 74, 88, 109, 151, 285, 1736] []) (.exponent 1 (.exponent 2 (.palette 3 2 [42, 46, 51, 56, 63, 73, 88, 127, 347] []) .size) (.exponent 1 (.palette 3 2 [35, 38, 40, 43, 46, 48, 51, 57, 69] []) .size))))) (.prime (.exponent 1 (.palette 2 2 [71, 81, 95, 114, 143, 196, 326, 859, 13924] []) (.exponent 1 (.exponent 2 (.palette 3 2 [59, 67, 75, 87, 104, 131, 190, 384, 2784] []) (.exponent 2 (.palette 3 2 [42, 46, 49, 53, 57, 62, 71, 88, 146] []) .size)) (.exponent 1 (.palette 3 2 [49, 54, 60, 67, 75, 87, 111, 171, 556] []) (.exponent 1 (.exponent 2 (.palette 3 2 [41, 44, 47, 51, 54, 58, 65, 76, 111] []) .size) .size)))) (.composite (.prime (.exponent 1 (.palette 2 2 [69, 77, 88, 102, 123, 160, 241, 514, 4484] []) (.exponent 1 (.exponent 2 (.palette 3 2 [58, 63, 70, 78, 89, 107, 141, 230, 896] []) .size) (.exponent 1 (.palette 3 2 [48, 51, 55, 59, 64, 71, 82, 102, 179] []) .size))) (.composite (.composite (.prime (.exponent 1 (.palette 2 2 [67, 74, 82, 93, 108, 134, 182, 321, 1690] []) (.exponent 1 (.exponent 2 (.palette 3 2 [56, 61, 65, 71, 78, 89, 106, 143, 338] []) .size) (.exponent 1 (.exponent 2 (.palette 3 2 [47, 50, 52, 54, 57, 59, 62, 64, 67] []) .size) .size))) (.prime (.exponent 1 (.palette 2 2 [67, 72, 78, 87, 98, 115, 144, 221, 731] []) (.exponent 1 (.exponent 2 (.composite (.composite (.prime (.exponent 3 (.composite (.prime (.exponent 4 (.palette 3 2 [62, 66, 71, 77, 84, 99, 146] []) .size) (.prime (.exponent 4 (.composite (.prime (.exponent 5 (.palette 3 2 [65, 67, 70, 73, 77, 84] []) .size) .size)) .size) .size))) .size) (.composite (.prime (.exponent 3 (.palette 3 2 [58, 61, 64, 66, 68, 71, 73, 76] []) .size) .size))))) .size) .size)) (.composite (.composite (.prime (.exponent 1 (.palette 2 2 [66, 70, 75, 81, 88, 98, 114, 150, 319] []) .size) (.composite (.prime (.exponent 1 (.palette 2 2 [65, 68, 72, 76, 80, 86, 94, 108, 161] []) .size) (.prime (.exponent 1 (.palette 2 2 [64, 67, 70, 72, 74, 76, 78, 81, 84] []) .size) .size)))))))))))))))))))) _ (by decide) (by decide) (by decide)

theorem node_11_2 : (⟨[⟨3,2,true⟩, ⟨11,2,false⟩],13,10⟩ : Box).ClosedBelow (10^21) :=
  sound (cuts := []) (by simp) (.exponent 1 (.prime (.exponent 2 (.composite (.prime (.palette 4 5 [89, 111, 145, 200, 320, 658, 2640, 162137] []) (.prime (.palette 3 5 [88, 107, 133, 178, 264, 491, 1660, 58645] []) (.composite (.prime (.palette 4 5 [86, 100, 122, 155, 217, 374, 1055, 21023] []) (.composite (.composite (.prime (.palette 4 5 [83, 96, 113, 138, 186, 294, 695, 8195] []) (.prime (.palette 4 5 [83, 93, 107, 128, 165, 241, 487, 3896] []) (.composite (.composite (.prime (.exponent 3 (.composite (.prime (.palette 5 5 [89, 101, 118, 144, 194, 347, 1802] []) (.prime (.exponent 4 (.palette 3 5 [89, 99, 112, 131, 170, 271, 1041] []) .size) .ratio))) .size) (.composite (.prime (.palette 4 5 [80, 87, 97, 109, 128, 164, 258, 939] []) .ratio)))))))))))))) (.exponent 2 (.composite (.prime (.palette 4 5 [65, 77, 94, 120, 168, 280, 732, 12472] []) (.prime (.palette 3 5 [64, 74, 86, 106, 139, 208, 460, 4511] []) (.composite (.prime (.palette 4 5 [62, 69, 80, 93, 114, 159, 292, 1617] []) (.composite (.composite (.prime (.palette 4 5 [60, 66, 73, 83, 98, 125, 192, 630] []) (.prime (.palette 4 5 [60, 64, 69, 76, 86, 102, 135, 299] []) (.composite (.composite (.prime (.exponent 3 (.composite (.prime (.palette 5 5 [62, 66, 70, 76, 82, 96, 138] []) (.prime (.exponent 4 (.palette 3 5 [61, 64, 67, 69, 72, 75, 80] []) .size) .size))) .size) .size)))))))))))) (.exponent 2 (.composite (.prime (.palette 3 5 [47, 53, 61, 72, 88, 119, 203, 959] []) (.prime (.palette 3 5 [46, 51, 56, 63, 73, 88, 127, 347] []) (.composite (.prime (.palette 4 5 [45, 48, 52, 55, 60, 67, 81, 124] []) .size))))) (.exponent 2 (.composite (.prime (.palette 4 5 [34, 37, 40, 43, 46, 50, 56, 73] []) .size)) .size)))) (.composite (.prime (.exponent 2 (.prime (.palette 3 5 [85, 103, 127, 168, 246, 449, 1451, 44846] []) (.composite (.prime (.palette 4 5 [83, 97, 117, 147, 203, 342, 923, 16077] []) (.composite (.composite (.prime (.palette 4 5 [81, 92, 108, 131, 174, 269, 608, 6267] []) (.prime (.palette 4 5 [80, 89, 102, 121, 154, 220, 426, 2979] []) (.composite (.composite (.prime (.palette 4 5 [78, 86, 96, 111, 135, 177, 303, 1378] []) .ratio)))))))))) (.exponent 2 (.prime (.palette 4 5 [59, 68, 79, 95, 121, 174, 352, 2638] []) (.composite (.prime (.exponent 3 (.composite (.composite (.prime (.exponent 4 (.palette 4 5 [64, 73, 83, 100, 133, 223, 945] []) .size) (.prime (.exponent 4 (.composite (.composite (.prime (.exponent 5 (.composite (.prime (.exponent 6 (.palette 3 5 [78, 90, 113, 165, 464] [31410709927]) .size) (.prime (.exponent 6 (.palette 3 5 [77, 87, 103, 138, 312] []) .size) (.composite (.prime (.exponent 6 (.palette 3 5 [76, 83, 93, 115, 200] [40145163633]) .size) (.composite (.composite (.prime (.exponent 6 (.palette 3 5 [74, 78, 85, 97, 132] [9684742819]) .size) (.composite (.composite (.prime (.exponent 6 (.palette 3 5 [72, 76, 79, 83, 96] [29879577165]) .size) .size))))))))))) .size) (.composite (.prime (.exponent 5 (.palette 4 5 [69, 75, 85, 100, 131, 281] []) .size) (.prime (.exponent 5 (.palette 3 5 [68, 73, 80, 89, 107, 172] []) .size) (.composite (.prime (.exponent 5 (.palette 4 5 [67, 70, 74, 79, 86, 104] []) .size) .size)))))))) .size) (.composite (.composite (.prime (.exponent 4 (.composite (.prime (.exponent 5 (.palette 4 5 [67, 73, 81, 94, 120, 236] []) .size) (.prime (.exponent 5 (.palette 3 5 [66, 71, 76, 83, 98, 144] []) .size) (.composite (.prime (.exponent 5 (.palette 4 5 [65, 68, 70, 74, 78, 87] []) .size) .size))))) .size) (.composite (.prime (.exponent 4 (.palette 4 5 [61, 65, 69, 74, 81, 93, 130] []) .size) (.prime (.exponent 4 (.palette 3 5 [61, 63, 66, 68, 71, 73, 75] []) .size) .size)))))))))) .size) (.composite (.composite (.prime (.exponent 3 (.prime (.exponent 4 (.composite (.composite (.prime (.exponent 5 (.composite (.prime (.exponent 6 (.palette 3 5 [74, 85, 104, 147, 368] [25535141685]) .size) (.prime (.exponent 6 (.palette 3 5 [74, 82, 96, 122, 247] []) .size) (.composite (.prime (.palette 4 5 [72, 78, 86, 103, 159] [2652337277]) (.composite (.composite (.prime (.palette 3 5 [70, 74, 79, 86, 105] [647093383, 24554025]) .size)))))))) .size) (.composite (.prime (.exponent 5 (.palette 4 5 [66, 72, 80, 93, 116, 223] []) .size) (.prime (.exponent 5 (.palette 3 5 [65, 70, 75, 82, 95, 136] []) .size) (.composite (.prime (.exponent 5 (.palette 4 5 [64, 67, 70, 73, 76, 82] []) .size) .size)))))))) .size) (.composite (.composite (.prime (.exponent 4 (.composite (.prime (.exponent 5 (.palette 4 5 [64, 69, 77, 87, 106, 187] []) .size) (.prime (.exponent 5 (.palette 3 5 [64, 68, 72, 77, 87, 114] []) .size) .size))) .size) (.composite (.prime (.exponent 4 (.palette 4 5 [59, 62, 66, 70, 75, 83, 103] []) .size) .size)))))) .size) (.prime (.exponent 3 (.composite (.composite (.prime (.exponent 4 (.composite (.prime (.exponent 5 (.prime (.palette 4 5 [69, 76, 85, 103, 175] [2514057613]) (.composite (.prime (.palette 3 5 [67, 72, 77, 86, 112] [3261413377, 3739249295]) (.composite (.composite (.prime (.palette 3 5 [66, 68, 70, 72, 74] [1528213331, 332224285]) .size)))))) .size) (.prime (.exponent 5 (.composite (.prime (.exponent 6 (.palette 3 5 [67, 71, 75, 84, 107] []) .size) .size)) .size) .size))) .size) (.composite (.prime (.exponent 4 (.prime (.exponent 5 (.palette 3 5 [62, 65, 69, 73, 80, 96] []) .size) .size) .size) .size))))) .size) (.composite (.composite (.prime (.exponent 3 (.composite (.prime (.exponent 4 (.prime (.exponent 5 (.palette 3 5 [60, 63, 66, 69, 73, 81] []) .size) .size) .size) .size)) .size) .size)))))))))) (.exponent 2 (.prime (.palette 3 5 [42, 45, 49, 54, 59, 67, 85, 155] []) .size) .size))) (.prime (.exponent 2 (.composite (.prime (.palette 4 5 [82, 95, 115, 144, 198, 329, 873, 14384] []) (.composite (.composite (.prime (.palette 4 5 [79, 91, 106, 128, 169, 259, 575, 5607] []) (.prime (.exponent 3 (.composite (.composite (.prime (.palette 5 5 [88, 100, 119, 150, 212, 403, 2665] []) (.composite (.prime (.exponent 4 (.palette 4 5 [87, 97, 113, 137, 181, 314, 1472] []) .size) .ratio))))) (.exponent 3 (.palette 4 5 [51, 54, 56, 59, 63, 67, 72, 85] []) .size)) .ratio)))))) (.exponent 2 (.palette 3 5 [51, 56, 62, 70, 80, 94, 123, 200, 757] []) .size)) (.composite (.prime (.exponent 2 (.composite (.composite (.prime (.exponent 3 (.prime (.exponent 4 (.composite (.composite (.prime (.exponent 5 (.composite (.prime (.exponent 6 (.prime (.palette 4 5 [161, 243, 522, 4632] [2792643397]) (.composite (.prime (.palette 4 5 [157, 227, 446, 3265] [1502844953]) (.composite (.composite (.prime (.palette 4 5 [153, 210, 391, 2290] [799558427]) (.composite (.composite (.prime (.palette 4 5 [149, 201, 348, 1709] [658380629]) (.prime (.palette 4 5 [148, 192, 317, 1382] [1273737571]) .ratio)))))))))) (.exponent 6 (.palette 4 5 [58, 63, 70, 81, 112] [25629327551]) .size)) (.prime (.exponent 6 (.palette 4 5 [122, 156, 223, 435, 3113] []) (.exponent 6 (.palette 4 5 [57, 60, 63, 66, 72] [19114778279]) .size)) (.composite (.prime (.exponent 6 (.composite (.composite (.prime (.palette 4 5 [148, 201, 365, 1998] [3123820061]) (.composite (.composite (.prime (.palette 4 5 [144, 192, 325, 1491] [3011400947]) .ratio)))))) .size) .ratio))))) (.exponent 5 (.composite (.prime (.exponent 6 (.palette 4 5 [60, 65, 73, 85, 125] [47347004683]) .size) (.prime (.palette 4 5 [59, 63, 67, 71, 84] [2999087561]) .size))) .size)) (.composite (.prime (.exponent 5 (.prime (.exponent 6 (.palette 4 5 [120, 152, 216, 414, 2809] []) .size) (.composite (.prime (.exponent 6 (.composite (.composite (.prime (.palette 4 5 [144, 194, 347, 1803] [1238565577]) .ratio))) .size) .ratio))) (.exponent 5 (.palette 4 5 [54, 57, 60, 62, 64, 68] [2610090907]) .size)) (.prime (.exponent 5 (.palette 4 5 [100, 117, 142, 191, 339, 1719] []) .size) .ratio)))))) (.exponent 4 (.composite (.composite (.prime (.exponent 5 (.composite (.prime (.palette 4 5 [62, 68, 77, 93, 149] [1834446121]) (.prime (.palette 4 5 [61, 66, 71, 78, 100] [596007107]) .size))) .size) (.composite (.prime (.exponent 5 (.prime (.palette 4 5 [60, 64, 68, 74, 90] [1415571319]) .size) .size) .size))))) .size)) (.composite (.composite (.prime (.exponent 4 (.composite (.prime (.exponent 5 (.prime (.exponent 6 (.palette 4 5 [116, 145, 203, 378, 2354] []) .size) .ratio) .size) .ratio)) .size) .ratio)))) (.exponent 3 (.prime (.exponent 4 (.composite (.composite (.prime (.exponent 5 (.composite (.prime (.palette 4 5 [63, 69, 79, 97, 159] [5855958721, 2917907011]) (.prime (.palette 4 5 [62, 67, 72, 80, 107] [6605679419, 5167069105]) .size))) .size) (.composite (.prime (.exponent 5 (.prime (.palette 4 5 [61, 65, 70, 76, 96] [27255693]) .size) .size) .size))))) .size) (.composite (.composite (.prime (.exponent 4 (.composite (.prime (.exponent 5 (.prime (.palette 4 5 [59, 62, 66, 70, 81] [3136345031]) .size) .size) .size)) .size) .size)))) .size)) (.prime (.exponent 3 (.composite (.composite (.prime (.exponent 4 (.composite (.prime (.exponent 5 (.prime (.exponent 6 (.palette 4 5 [114, 143, 199, 366, 2202] []) .size) .ratio) .size) .ratio)) .size) .ratio))) (.exponent 3 (.composite (.composite (.prime (.exponent 4 (.composite (.prime (.exponent 5 (.prime (.palette 4 5 [57, 60, 63, 65, 71] [3604106783]) .size) .size) .size)) .size) .size))) .size)) .ratio)))) (.exponent 2 (.composite (.composite (.prime (.exponent 3 (.prime (.exponent 4 (.composite (.composite (.prime (.exponent 5 (.composite (.prime (.palette 4 5 [66, 73, 85, 109, 201] [4400112299, 1573710977]) (.prime (.exponent 6 (.palette 4 5 [65, 71, 78, 90, 135] []) .size) (.composite (.prime (.palette 4 5 [64, 67, 70, 76, 86] [2848895757, 2733374311]) .size))))) .size) (.composite (.prime (.exponent 5 (.prime (.palette 4 5 [64, 69, 76, 86, 122] [1873550383]) (.composite (.prime (.palette 4 5 [63, 65, 68, 72, 78] [2078651947]) .size))) .size) (.prime (.exponent 5 (.palette 4 5 [59, 62, 65, 67, 70, 74] []) .size) .size)))))) .size) (.composite (.composite (.prime (.exponent 4 (.composite (.prime (.exponent 5 (.prime (.palette 4 5 [62, 66, 71, 79, 102] [2249880749]) .size) .size) .size)) .size) .size)))) .size) (.prime (.exponent 3 (.composite (.composite (.prime (.exponent 4 (.composite (.prime (.exponent 5 (.prime (.palette 4 5 [61, 65, 70, 76, 95] [6455505373, 3089239831, 7861612433]) .size) .size) .size)) .size) .size))) .size) .size)))) .size)) (.composite (.composite (.prime (.exponent 2 (.prime (.exponent 3 .ratio .size) .ratio) .size) .ratio))))))))) (.prime (.exponent 1 (.exponent 2 (.composite (.prime (.palette 4 5 [66, 79, 97, 124, 176, 296, 796, 14739] []) (.prime (.palette 4 5 [65, 76, 89, 110, 144, 220, 500, 5331] []) (.composite (.prime (.palette 4 5 [63, 71, 82, 96, 119, 168, 318, 1911] []) (.composite (.composite (.prime (.palette 4 5 [62, 68, 76, 86, 102, 132, 209, 745] []) (.prime (.palette 4 5 [61, 66, 71, 79, 90, 108, 146, 354] []) (.composite (.composite (.prime (.exponent 3 (.composite (.prime (.palette 5 5 [63, 67, 73, 79, 87, 104, 163] []) (.prime (.exponent 4 (.palette 3 5 [63, 66, 69, 72, 76, 81, 94] []) .size) .size))) .size) (.composite (.prime (.palette 4 5 [59, 62, 65, 68, 70, 74, 77, 85] []) .size)))))))))))))) (.exponent 2 (.palette 3 5 [42, 48, 55, 63, 74, 92, 125, 220, 1133] []) (.exponent 2 (.composite (.prime (.palette 3 5 [34, 38, 41, 44, 48, 53, 61, 87] []) .size)) .size))) (.exponent 1 (.exponent 2 (.composite (.prime (.palette 4 5 [49, 56, 65, 77, 96, 133, 240, 1339] []) (.prime (.palette 4 5 [48, 53, 59, 68, 79, 99, 150, 484] []) (.composite (.prime (.palette 4 5 [47, 50, 55, 59, 65, 75, 95, 173] []) (.composite (.composite (.prime (.palette 4 5 [46, 48, 50, 53, 56, 59, 63, 67] []) .size)))))))) (.exponent 2 (.composite (.prime (.palette 4 5 [35, 39, 42, 46, 50, 56, 66, 103] []) .size)) .size)) (.exponent 1 (.palette 3 5 [33, 36, 40, 43, 47, 53, 59, 72, 121] []) .size))) (.composite (.prime (.exponent 1 (.exponent 2 (.prime (.palette 4 5 [63, 73, 85, 104, 135, 201, 437, 4076] []) (.composite (.prime (.palette 4 5 [61, 68, 78, 91, 111, 153, 278, 1461] []) (.composite (.composite (.prime (.palette 4 5 [60, 66, 72, 81, 95, 121, 183, 569] []) (.prime (.palette 4 5 [59, 63, 68, 75, 84, 99, 128, 270] []) (.composite (.composite (.prime (.palette 4 5 [58, 61, 64, 69, 74, 80, 91, 125] []) .size)))))))))) (.exponent 2 (.prime (.exponent 3 (.composite (.prime (.exponent 4 (.palette 4 5 [48, 53, 59, 66, 78, 106, 239] []) .size) (.composite (.composite (.prime (.exponent 4 (.palette 4 5 [47, 50, 53, 57, 63, 74, 104] []) .size) .size))))) .size) (.composite (.prime (.exponent 3 (.palette 4 5 [43, 45, 49, 51, 55, 59, 67, 85] []) .size) .size))) .size)) (.exponent 1 (.exponent 2 (.prime (.palette 4 5 [46, 51, 57, 64, 74, 90, 131, 370] []) (.composite (.prime (.palette 4 5 [45, 48, 52, 56, 61, 69, 83, 132] []) .size))) .size) .size)) (.prime (.exponent 1 (.exponent 2 (.composite (.prime (.exponent 3 (.composite (.composite (.prime (.exponent 4 (.prime (.exponent 5 (.composite (.composite (.prime (.exponent 6 (.palette 3 5 [89, 108, 148, 263, 1307] []) .size) (.composite (.prime (.exponent 6 (.palette 3 5 [87, 104, 136, 219, 820] [12766763363, 7514517941]) .size) (.prime (.exponent 6 (.palette 3 5 [86, 101, 125, 183, 551] []) .size) (.composite (.prime (.exponent 6 (.palette 3 5 [85, 96, 113, 153, 353] [19844711189, 21980370323]) .size) (.composite (.composite (.prime (.exponent 6 (.palette 3 5 [83, 90, 103, 128, 234] [14674824911, 23794263977]) .size) (.composite (.composite (.prime (.exponent 6 (.palette 3 5 [81, 87, 95, 111, 170] [12538349537, 68990759]) .size) (.prime (.palette 3 5 [80, 84, 90, 100, 126] []) (.composite (.composite (.prime (.exponent 6 (.palette 3 5 [79, 81, 84, 88, 93] [11419373449, 13673802943]) .size) .size)))))))))))))))))) .size) (.composite (.composite (.prime (.exponent 5 (.palette 3 5 [75, 84, 100, 129, 201, 687] []) .size) (.composite (.prime (.exponent 5 (.prime (.exponent 6 (.palette 3 5 [82, 94, 114, 159, 416] []) .size) (.composite (.prime (.exponent 6 (.palette 3 5 [80, 89, 103, 133, 267] [7767550099, 23678041093]) .size) (.composite (.composite (.prime (.exponent 6 (.palette 3 5 [78, 84, 94, 112, 177] [31429573801, 12817051807]) .size) (.composite (.composite (.prime (.exponent 6 (.palette 3 5 [77, 81, 87, 96, 128] [9569340967, 28616874769]) .size) (.prime (.palette 3 5 [76, 79, 82, 87, 96] []) .size)))))))))) .size) (.prime (.exponent 5 (.palette 3 5 [73, 79, 88, 101, 130, 255] []) .size) (.composite (.prime (.exponent 5 (.composite (.composite (.prime (.exponent 6 (.palette 3 5 [76, 81, 90, 104, 154] [18915571903, 14014737721]) .size) (.composite (.composite (.prime (.exponent 6 (.palette 3 5 [75, 78, 83, 90, 112] [29106370801, 28345683607]) .size) (.prime (.palette 3 5 [74, 76, 78, 81, 83] []) .size))))))) .size) (.composite (.composite (.prime (.exponent 5 (.composite (.composite (.prime (.exponent 6 (.prime (.palette 3 5 [76, 80, 85, 99] []) .size) .size) .size))) .size) .size)))))))))))) .size) (.prime (.exponent 4 (.composite (.composite (.prime (.exponent 5 (.palette 3 5 [74, 83, 98, 126, 194, 642] []) .size) (.composite (.prime (.exponent 5 (.prime (.exponent 6 (.palette 3 5 [81, 92, 111, 154, 389] []) .size) (.composite (.prime (.exponent 6 (.composite (.composite (.prime (.palette 3 5 [88, 100, 129, 250] [21027507637, 16228032499]) (.composite (.composite (.prime (.palette 3 5 [85, 96, 115, 186] [18334182619, 30115887613]) (.palette 3 5 [79, 85, 92, 104, 150] [1259476601, 8816336207]))))))) .size) (.composite (.composite (.prime (.exponent 6 (.palette 3 5 [77, 83, 92, 108, 165] [18336875579, 17856814493]) .size) (.composite (.composite (.prime (.exponent 6 (.palette 3 5 [76, 80, 85, 93, 120] [10437196853, 32133965171]) .size) (.prime (.palette 3 5 [75, 77, 80, 84, 89] []) .size)))))))))) .size) (.prime (.exponent 5 (.palette 3 5 [72, 78, 87, 99, 126, 238] []) .size) (.composite (.prime (.exponent 5 (.composite (.composite (.prime (.exponent 6 (.palette 3 5 [75, 80, 88, 101, 144] [34244948477, 29235944939]) .size) (.composite (.composite (.prime (.exponent 6 (.palette 3 5 [74, 77, 81, 87, 104] [45428535059, 37361486213]) .size) .size)))))) .size) (.composite (.composite (.prime (.exponent 5 (.composite (.composite (.prime (.palette 4 5 [72, 75, 78, 82, 93] [776801321]) .size))) .size) .size))))))))))) .size) (.composite (.composite (.prime (.exponent 4 (.palette 3 5 [65, 70, 78, 88, 105, 141, 326] []) .size) (.composite (.prime (.exponent 4 (.prime (.exponent 5 (.palette 3 5 [69, 74, 81, 90, 109, 180] []) .size) (.composite (.prime (.exponent 5 (.composite (.composite (.prime (.palette 4 5 [71, 75, 80, 88, 109] [99612907]) .ratio))) .size) .size))) .size) (.prime (.exponent 4 (.palette 3 5 [64, 67, 70, 74, 79, 86, 104] []) .size) .size)))))))))) .size) (.composite (.composite (.prime (.exponent 3 (.prime (.exponent 4 (.composite (.composite (.prime (.exponent 5 (.palette 3 5 [71, 79, 93, 116, 173, 509] []) .size) (.composite (.prime (.exponent 5 (.prime (.exponent 6 (.palette 3 5 [77, 87, 103, 137, 309] []) .size) (.composite (.prime (.exponent 6 (.palette 4 5 [76, 83, 93, 115, 198] [152141867]) .size) (.composite (.composite (.prime (.exponent 6 (.palette 3 5 [74, 78, 85, 96, 131] [4381998833, 30673991831]) .size) (.composite (.composite (.prime (.exponent 6 .ratio .size) .size))))))))) .size) (.prime (.exponent 5 (.palette 3 5 [69, 75, 82, 91, 112, 189] []) .size) (.composite (.prime (.exponent 5 (.composite (.composite (.prime (.exponent 6 (.palette 3 5 [72, 75, 81, 90, 114] [14458486199, 48589729793]) .size) .ratio))) .size) .size)))))))) .size) (.composite (.composite (.prime (.exponent 4 (.palette 3 5 [63, 68, 74, 83, 97, 125, 259] []) .size) (.composite (.prime (.exponent 4 (.prime (.exponent 5 (.palette 3 5 [66, 71, 76, 83, 97, 143] []) .size) .ratio) .size) .ratio)))))) .size) (.prime (.exponent 3 (.composite (.composite (.prime (.exponent 4 (.palette 3 5 [62, 67, 73, 82, 95, 121, 242] []) .size) (.composite (.prime (.exponent 4 (.prime (.exponent 5 (.palette 3 5 [65, 70, 75, 81, 94, 133] []) .size) .ratio) .size) .ratio))))) .size) (.composite (.composite (.prime (.exponent 3 .ratio .size) .size))))))))) (.exponent 2 (.composite (.prime (.exponent 3 (.composite (.composite (.prime (.exponent 4 (.prime (.exponent 5 (.composite (.composite (.prime (.palette 3 5 [49, 52, 55, 60, 68] [6552118501, 8738726467]) .size))) .size) .size) .size) .size))) .size) .size)) .size)) (.exponent 1 (.exponent 2 (.composite (.prime (.exponent 3 (.composite (.composite (.prime (.exponent 4 (.prime (.exponent 5 (.composite (.composite (.prime (.palette 3 5 [55, 59, 66, 79, 118] [4229163869, 2805427083]) (.composite (.prime (.palette 3 5 [54, 57, 61, 66, 74] [4470189833, 4492608831]) .size))))) .size) (.composite (.composite (.prime (.exponent 5 (.palette 3 5 [50, 52, 55, 58, 60, 62] []) .size) .size)))) .size) .size))) .size) .size)) .size) .size)) (.composite (.prime (.exponent 1 (.exponent 2 (.composite (.composite (.prime (.exponent 3 (.prime (.exponent 4 (.composite (.composite (.prime (.exponent 5 (.composite (.prime (.exponent 6 (.palette 4 5 [76, 88, 109, 157, 421] [30945835301]) .size) (.prime (.exponent 6 (.palette 4 5 [76, 85, 100, 131, 283] []) .size) (.composite (.prime (.exponent 6 (.palette 4 5 [74, 81, 90, 110, 181] [26877126563]) .size) (.composite (.composite (.prime (.exponent 6 (.palette 4 5 [72, 76, 83, 92, 120] [22681653977]) .size) .ratio)))))))) .size) (.composite (.prime (.exponent 5 (.prime (.exponent 6 (.palette 4 5 [74, 83, 97, 124, 255] []) .size) (.composite (.prime (.exponent 6 (.palette 4 5 [73, 79, 87, 104, 163] [23969766391]) .size) .ratio))) .size) (.prime (.exponent 5 (.palette 4 5 [67, 72, 78, 86, 102, 156] []) .size) .ratio)))))) .size) (.composite (.composite (.prime (.exponent 4 (.composite (.prime (.exponent 5 (.prime (.exponent 6 (.palette 4 5 [71, 79, 91, 114, 214] []) .size) (.composite (.prime (.exponent 6 .ratio .size) .ratio))) .size) .ratio)) .size) .ratio)))) .size) (.prime (.exponent 3 (.composite (.composite (.prime (.exponent 4 (.composite (.prime (.exponent 5 (.prime (.exponent 6 (.palette 4 5 [70, 78, 89, 110, 200] []) .size) .ratio) .size) .ratio)) .size) .ratio))) .size) .ratio)))) .size) .size) (.composite (.composite (.prime (.exponent 1 (.exponent 2 (.prime (.exponent 3 (.composite (.composite (.prime (.exponent 4 .ratio .size) .ratio))) .size) .ratio) .size) .size) .size)))))))))) _ (by decide) (by decide) (by decide)

theorem node_11_1_13 : (⟨[⟨3,2,true⟩, ⟨11,1,true⟩, ⟨13,1,false⟩],15,9⟩ : Box).ClosedBelow (10^21) :=
  sound (cuts := []) (by simp) (.exponent 2 (.composite (.prime (.palette 4 5 [120, 157, 217, 324, 584, 1465, 8757, 1783517] []) (.prime (.palette 4 5 [119, 150, 198, 287, 480, 1092, 5506, 645102] []) (.composite (.prime (.palette 4 5 [116, 142, 183, 251, 396, 832, 3500, 231263] []) (.composite (.composite (.prime (.palette 4 5 [113, 136, 169, 224, 339, 655, 2306, 90153] []) (.prime (.palette 4 5 [112, 131, 159, 207, 300, 536, 1616, 42859] []) (.composite (.composite (.prime (.exponent 3 (.composite (.prime (.palette 5 5 [126, 151, 190, 262, 432, 1152, 19830] []) (.prime (.exponent 4 (.palette 4 5 [125, 147, 181, 240, 379, 901, 11451] []) (.exponent 4 (.palette 4 5 [73, 78, 85, 93, 108, 137, 266] []) .size)) .ratio))) (.exponent 3 (.palette 4 5 [69, 75, 82, 92, 106, 129, 189, 535] []) .size)) (.composite (.prime (.palette 4 5 [108, 123, 145, 177, 234, 366, 856, 10334] []) .ratio)))))))))))))) (.exponent 2 (.composite (.prime (.palette 4 5 [87, 109, 141, 194, 307, 623, 2428, 137193] []) (.prime (.palette 4 5 [86, 104, 129, 172, 253, 464, 1527, 49623] []) (.composite (.prime (.palette 4 5 [84, 98, 119, 150, 208, 353, 971, 17789] []) (.composite (.composite (.prime (.palette 4 5 [82, 94, 110, 134, 178, 278, 639, 6934] []) (.prime (.palette 4 5 [81, 91, 104, 124, 158, 228, 448, 3296] []) (.composite (.composite (.prime (.palette 4 5 [79, 87, 98, 114, 138, 184, 319, 1525] []) (.composite (.prime (.palette 4 5 [78, 85, 94, 106, 123, 155, 237, 794] []) .ratio)))))))))))))) (.exponent 2 (.composite (.prime (.palette 4 5 [63, 75, 92, 116, 161, 264, 673, 10553] []) (.prime (.palette 4 5 [62, 72, 84, 103, 133, 197, 423, 3817] []) (.composite (.prime (.palette 4 5 [61, 68, 77, 90, 110, 150, 269, 1368] []) (.composite (.composite (.prime (.palette 4 5 [59, 65, 71, 80, 94, 118, 177, 533] []) (.prime (.palette 4 5 [59, 63, 67, 74, 83, 97, 124, 253] []) (.composite (.composite (.prime (.exponent 3 (.composite (.prime (.palette 5 5 [60, 64, 68, 72, 78, 88, 117] []) .size)) .size) .size)))))))))))) (.exponent 2 (.composite (.prime (.palette 4 5 [46, 52, 60, 69, 85, 112, 186, 811] []) (.prime (.palette 4 5 [45, 50, 55, 61, 70, 84, 117, 293] []) (.composite (.prime (.palette 4 5 [44, 47, 50, 54, 57, 64, 74, 105] []) .size))))) (.exponent 2 (.composite (.prime (.palette 4 5 [33, 36, 39, 41, 44, 47, 51, 62] []) .size)) .size))))) _ (by decide) (by decide) (by decide)

theorem node_11_1_17 : (⟨[⟨3,2,true⟩, ⟨11,1,true⟩, ⟨17,1,false⟩],19,9⟩ : Box).ClosedBelow (10^21) :=
  sound (cuts := []) (by simp) (.exponent 2 (.prime (.palette 4 5 [115, 145, 189, 272, 449, 998, 4815, 493313] []) (.composite (.prime (.palette 4 5 [112, 136, 175, 238, 370, 760, 3061, 176848] []) (.composite (.composite (.prime (.palette 4 5 [109, 130, 161, 212, 317, 599, 2016, 68940] []) (.prime (.palette 4 5 [108, 126, 152, 196, 281, 490, 1413, 32775] []) .ratio))))))) (.exponent 2 (.prime (.exponent 3 (.composite (.prime (.exponent 4 (.palette 4 5 [96, 118, 154, 221, 388, 1167, 29018] []) (.exponent 4 (.composite (.composite (.prime (.exponent 5 (.palette 4 5 [70, 82, 101, 136, 243, 1261] []) .size) (.prime (.exponent 5 (.composite (.composite (.prime (.exponent 6 (.palette 4 5 [78, 92, 119, 191, 690] []) .size) (.composite (.prime (.palette 4 5 [77, 89, 110, 159, 432] [105907987]) (.prime (.exponent 6 (.palette 4 5 [76, 86, 101, 133, 290] []) .size) (.composite (.prime (.exponent 6 (.palette 4 5 [75, 81, 91, 111, 186] []) .size) (.composite (.composite (.prime (.exponent 6 (.palette 4 5 [73, 77, 83, 93, 123] []) .size) (.composite (.composite (.prime (.palette 4 5 [71, 74, 77, 80, 89] [743933553]) .size)))))))))))))) .size) (.composite (.composite (.prime (.exponent 5 (.palette 4 5 [67, 74, 85, 104, 146, 362] []) .size) (.composite (.prime (.exponent 5 (.palette 4 5 [66, 72, 80, 92, 115, 220] []) .size) (.prime (.exponent 5 (.palette 4 5 [65, 70, 75, 81, 94, 134] []) .size) (.composite (.prime (.exponent 5 (.palette 4 5 [64, 67, 69, 72, 76, 81] []) .size) .size)))))))))))) (.exponent 4 (.palette 4 5 [39, 41, 44, 46, 48, 50, 54] []) .size))) (.composite (.composite (.prime (.exponent 4 (.palette 4 5 [93, 112, 140, 191, 315, 816, 12592] []) (.exponent 4 (.prime (.exponent 5 (.composite (.composite (.prime (.exponent 6 (.palette 4 5 [71, 82, 102, 151, 434] []) .size) (.composite (.prime (.palette 4 5 [70, 79, 94, 126, 272] [7557163]) (.prime (.palette 4 5 [69, 76, 87, 105, 183] [3111498281]) (.composite (.prime (.palette 4 5 [68, 72, 78, 88, 117] [4172068749]) (.composite (.composite (.prime (.palette 4 5 [66, 68, 71, 74, 77] [2272565431]) .size))))))))))) .size) (.composite (.composite (.prime (.exponent 5 (.palette 4 5 [62, 67, 76, 89, 116, 228] []) .size) (.composite (.prime (.exponent 5 (.palette 4 5 [61, 65, 71, 79, 91, 138] []) .size) (.prime (.exponent 5 (.palette 4 5 [60, 64, 67, 70, 75, 84] []) .size) .size))))))) .size)) (.prime (.exponent 4 (.composite (.composite (.prime (.exponent 5 (.palette 4 5 [108, 131, 173, 268, 604, 6189] []) (.exponent 5 (.palette 4 5 [59, 63, 70, 80, 99, 167] []) .size)) (.composite (.prime (.exponent 5 (.palette 4 5 [106, 127, 163, 238, 478, 3754] []) (.exponent 5 (.prime (.palette 4 5 [60, 64, 69, 74, 91] [8273599521]) .size) .size)) (.prime (.exponent 5 (.palette 4 5 [105, 124, 153, 210, 392, 2297] []) .size) (.composite (.prime (.exponent 5 (.palette 4 5 [103, 118, 141, 187, 314, 1391] []) .size) (.composite (.composite (.prime (.exponent 5 (.palette 4 5 [101, 113, 132, 166, 255, 895] []) .size) (.composite (.composite (.prime (.exponent 5 (.palette 4 5 [100, 110, 125, 151, 217, 601] []) .size) (.prime (.exponent 5 (.palette 4 5 [99, 107, 119, 140, 188, 427] []) .size) .ratio))))))))))))))) (.exponent 4 (.palette 4 5 [56, 61, 66, 73, 85, 108, 199] []) .size)) (.composite (.composite (.prime (.exponent 4 (.palette 4 5 [90, 103, 123, 156, 224, 438, 3145] []) (.exponent 4 (.palette 4 5 [54, 56, 59, 63, 67, 72, 85] []) .size)) (.composite (.prime (.exponent 4 (.palette 4 5 [89, 100, 117, 143, 192, 341, 1737] []) .size) (.prime (.exponent 4 (.palette 4 5 [88, 98, 111, 130, 168, 266, 1003] []) .size) (.composite (.prime (.exponent 4 (.palette 4 5 [87, 95, 104, 119, 145, 207, 590] []) .size) .ratio)))))))))))))) (.exponent 3 (.palette 4 5 [56, 63, 72, 85, 106, 145, 267, 1527] []) (.exponent 3 (.composite (.prime (.exponent 4 (.palette 4 5 [41, 44, 47, 50, 54, 61, 80] []) .size) .size)) .size))) (.composite (.prime (.exponent 3 (.palette 4 5 [79, 91, 109, 135, 182, 295, 742, 10402] []) (.exponent 3 (.composite (.composite (.prime (.exponent 4 (.palette 4 5 [58, 64, 72, 83, 104, 154, 452] []) .size) (.prime (.exponent 4 (.composite (.composite (.prime (.exponent 5 (.composite (.prime (.palette 4 5 [67, 75, 88, 114, 222] [4452206581]) (.prime (.exponent 6 (.palette 4 5 [66, 73, 81, 95, 149] []) .size) (.composite (.prime (.palette 4 5 [65, 69, 73, 80, 95] [2627621075]) .size))))) .size) (.composite (.prime (.exponent 5 (.palette 4 5 [61, 65, 71, 78, 90, 134] []) .size) (.prime (.exponent 5 (.palette 4 5 [60, 63, 66, 69, 74, 82] []) .size) .size)))))) .size) (.composite (.composite (.prime (.exponent 4 (.composite (.prime (.exponent 5 (.palette 4 5 [59, 63, 68, 74, 83, 112] []) .size) .size)) .size) .size))))))) .size)) (.composite (.composite (.prime (.exponent 3 (.palette 4 5 [76, 87, 100, 120, 156, 233, 489, 4055] []) (.exponent 3 (.prime (.exponent 4 (.composite (.composite (.prime (.exponent 5 (.composite (.prime (.palette 4 5 [61, 67, 75, 90, 139] [1266572701]) (.prime (.palette 4 5 [60, 65, 69, 75, 93] [2583898735]) .size))) .size) (.composite (.prime (.exponent 5 (.palette 4 5 [56, 59, 63, 67, 71, 84] []) .size) .size))))) .size) (.composite (.composite (.prime (.exponent 4 (.composite (.prime (.exponent 5 (.palette 4 5 [54, 57, 60, 63, 65, 71] []) .size) .size)) .size) .size)))) .size)) (.prime (.exponent 3 (.composite (.composite (.prime (.exponent 4 (.composite (.prime (.exponent 5 (.palette 4 5 [95, 111, 138, 190, 342, 1927] []) .size) (.prime (.exponent 5 (.palette 4 5 [94, 108, 129, 168, 281, 1179] []) .size) .ratio))) .size) (.composite (.prime (.exponent 4 (.palette 4 5 [83, 92, 106, 126, 163, 267, 1064] []) .size) .ratio))))) .size) (.composite (.composite (.prime (.exponent 3 (.composite (.prime (.exponent 4 .ratio .size) .ratio)) .size) .ratio)))))))))) (.exponent 2 (.prime (.palette 4 5 [56, 64, 73, 87, 109, 151, 283, 1706] []) (.composite (.prime (.palette 4 5 [55, 60, 68, 76, 89, 115, 180, 611] []) (.composite (.composite (.prime (.palette 4 5 [53, 58, 62, 68, 76, 90, 118, 238] []) (.prime (.palette 4 5 [53, 56, 59, 63, 68, 74, 83, 113] []) .size))))))) (.exponent 2 (.prime (.exponent 3 (.composite (.prime (.exponent 4 (.palette 4 5 [43, 46, 49, 53, 58, 68, 100] []) .size) .size)) .size) .size) .size)))) _ (by decide) (by decide) (by decide)

theorem node_11_1_19_1 : (⟨[⟨3,2,true⟩, ⟨11,1,true⟩, ⟨19,1,true⟩],21,9⟩ : Box).ClosedBelow (10^21) :=
  sound (cuts := []) (by simp) (.composite (.prime (.exponent 3 (.composite (.composite (.prime (.exponent 4 (.prime (.exponent 5 (.composite (.composite (.prime (.exponent 6 (.palette 4 5 [233, 360, 733, 2895, 158232] []) (.exponent 6 (.composite (.prime (.palette 4 5 [146, 220, 476, 4276] [4987196867]) (.prime (.palette 4 5 [144, 210, 418, 2971] [4885908529]) (.composite (.prime (.palette 4 5 [141, 196, 357, 2094] [3633214901]) (.composite (.composite (.prime (.palette 4 5 [137, 181, 313, 1469] [3009869999]) (.composite (.composite (.prime (.palette 4 5 [133, 173, 279, 1096] [4227576833]) (.prime (.palette 4 5 [132, 166, 254, 886] [3075706327]) (.composite (.composite (.prime (.palette 4 5 [129, 158, 232, 684] []) (.composite (.prime (.palette 4 5 [127, 153, 214, 552] [4383605357]) (.prime (.palette 4 5 [126, 148, 198, 440] [4802314339]) (.composite (.composite (.prime (.palette 4 5 [124, 142, 179, 331] [1094635093]) (.composite (.prime (.exponent 7 (.palette 4 5 [122, 136, 161, 259] [67589740409]) .size) .ratio))))))))))))))))))))))) (.exponent 6 (.palette 4 5 [55, 59, 66, 78, 115] []) .size))) (.composite (.prime (.exponent 6 (.prime (.exponent 7 (.palette 4 5 [347, 677, 2419, 99230] []) (.exponent 7 (.palette 4 5 [135, 193, 368, 2307] [274761653027]) .size)) (.composite (.prime (.exponent 7 (.composite (.composite (.prime (.palette 4 5 [631, 2065, 69949] [450459953]) (.composite (.composite (.prime (.palette 4 5 [609, 1925, 55333] [4907806751]) (.prime (.palette 4 5 [602, 1806, 45981] [3031087369]) (.composite (.composite (.prime (.palette 4 5 [583, 1674, 38422] [6845278327]) (.composite (.prime (.palette 4 5 [572, 1604, 32586] [449654579]) (.prime (.palette 4 5 [567, 1521, 27874] [1209358333]) (.composite (.composite (.prime (.palette 4 5 [552, 1426, 22863] [7843741771]) (.composite (.prime (.palette 4 5 [543, 1343, 18620] [7853734823]) (.composite (.composite (.prime (.palette 4 5 [531, 1243, 15302] [3524875181]) (.composite (.composite (.composite (.prime (.palette 4 5 [516, 1167, 13222] [163126597]) (.composite (.prime (.palette 4 5 [509, 1132, 11986] [5816348609]) (.prime (.palette 4 5 [505, 1100, 11106] [1638778003]) (.composite (.prime (.palette 4 5 [499, 1069, 10124] [7296051887]) .ratio)))))))))))))))))))))))))))))) (.exponent 7 (.palette 4 5 [129, 174, 301, 1488] [146373440747]) .size)) (.composite (.composite (.prime (.exponent 7 (.composite (.composite (.prime (.palette 4 5 [585, 1813, 49069] [7352379149]) (.prime (.palette 4 5 [578, 1701, 40775] [2953783531]) (.composite (.composite (.prime (.palette 4 5 [561, 1577, 34072] [7285601173]) (.composite (.prime (.exponent 8 (.palette 4 5 [550, 1510, 28897] [317125891721]) (.palette 4 5 [132, 179, 407] [8931519151])) (.prime (.palette 4 5 [545, 1432, 24719] [6066408967]) (.composite (.composite (.prime (.palette 4 5 [531, 1343, 20275] [8930568529]) (.composite (.prime (.palette 4 5 [522, 1265, 16512] [3698621477]) (.composite (.composite (.prime (.palette 4 5 [510, 1170, 13570] [2024503319]) (.composite (.composite (.composite (.prime (.palette 4 5 [495, 1098, 11725] [6619716703]) (.composite (.prime (.palette 4 5 [489, 1066, 10629] [4474310291]) (.prime (.palette 4 5 [486, 1036, 9849] [4035683497]) .ratio))))))))))))))))))))))))) (.exponent 7 (.palette 4 5 [122, 155, 249, 925] [198486846947]) .size)) (.composite (.composite (.prime (.exponent 7 (.prime (.palette 4 5 [558, 1612, 36628] [3847417477]) (.composite (.composite (.prime (.palette 4 5 [541, 1494, 30607] [1700388091]) (.composite (.prime (.palette 4 5 [530, 1432, 25958] [2029825607]) (.prime (.palette 4 5 [526, 1357, 22205] [3214965289]) (.composite (.composite (.prime (.palette 4 5 [512, 1273, 18213] [4372089343]) (.composite (.prime (.palette 4 5 [504, 1199, 14833] [7313924459]) (.composite (.composite (.prime (.palette 4 5 [492, 1109, 12190] [6594696473]) (.composite (.composite (.composite (.prime (.palette 4 5 [478, 1041, 10533] [9682098001]) (.composite (.prime (.palette 4 5 [472, 1010, 9548] [5213314397]) .ratio))))))))))))))))))))) (.exponent 7 (.palette 4 5 [115, 143, 209, 620] [414373441283]) .size)) (.prime (.exponent 7 (.palette 4 5 [318, 535, 1470, 29604] []) (.exponent 7 (.palette 4 5 [113, 135, 188, 485] [472623466163]) .size)) (.composite (.composite (.prime (.exponent 7 (.composite (.prime (.palette 4 5 [508, 1343, 22858] [8727023839]) (.prime (.palette 4 5 [504, 1273, 19554] [2550702353]) (.composite (.composite (.prime (.palette 4 5 [491, 1194, 16038] [4811373911]) (.composite (.prime (.palette 4 5 [483, 1125, 13062] [9114305443]) (.composite (.composite (.prime (.palette 4 5 [472, 1041, 10734] [2092149121]) .ratio))))))))))) (.exponent 7 (.palette 4 5 [108, 125, 164, 341] []) .size)) (.composite (.prime (.exponent 7 (.palette 4 5 [306, 494, 1237, 18452] [9057118813]) (.palette 4 5 [105, 119, 146, 259] [33068603])) (.prime (.exponent 7 (.composite (.composite (.prime (.palette 4 5 [477, 1144, 14720] [9755744669]) (.composite (.prime (.palette 4 5 [469, 1078, 11988] [10033305697]) (.composite (.composite (.prime (.palette 4 5 [458, 997, 9852] [9635826859]) .ratio)))))))) (.palette 4 5 [104, 114, 133, 201] [29581787])) (.composite (.composite (.prime (.exponent 7 (.composite (.prime (.palette 4 5 [457, 1036, 11078] [5249980039]) .ratio)) (.palette 4 5 [100, 106, 116, 140] [65599403])) .ratio))))))))))))))))))) (.exponent 6 (.prime (.palette 4 5 [137, 196, 377, 2420] [4455907321]) (.composite (.prime (.palette 4 5 [134, 183, 322, 1706] [4808699549]) (.composite (.composite (.prime (.palette 4 5 [130, 169, 283, 1196] [6471422951]) (.composite (.composite (.prime (.palette 4 5 [126, 161, 251, 893] [3130899017]) (.prime (.palette 4 5 [125, 155, 229, 722] [3141049423]) (.composite (.composite (.prime (.palette 4 5 [122, 147, 209, 557] [2140853809]) (.composite (.prime (.palette 4 5 [121, 143, 193, 450] [4636950293]) (.prime (.palette 4 5 [120, 138, 178, 359] [1210814011]) (.composite (.composite (.prime (.palette 4 5 [117, 132, 161, 270] [4777092157]) .ratio))))))))))))))))))) .size)) (.prime (.exponent 6 (.palette 4 5 [226, 335, 621, 2017, 66695] []) (.exponent 6 (.composite (.prime (.palette 4 5 [131, 177, 307, 1551] [3559933781]) (.composite (.composite (.prime (.palette 4 5 [127, 164, 270, 1088] [5581791119]) (.composite (.composite (.prime (.palette 4 5 [123, 156, 240, 812] [6679888673]) (.prime (.palette 4 5 [122, 150, 218, 656] [3362562487]) (.composite (.composite (.prime (.palette 4 5 [120, 142, 200, 506] [5543787721]) (.composite (.prime (.palette 4 5 [118, 138, 184, 409] [7467483917]) (.prime (.palette 4 5 [117, 134, 170, 326] [6227294659]) (.composite (.composite (.prime (.palette 4 5 [115, 128, 154, 245] [1352377333]) .ratio)))))))))))))))))) .size)) (.composite (.prime (.exponent 6 (.composite (.composite (.prime (.exponent 7 (.composite (.composite (.prime (.palette 4 5 [559, 1693, 42804] [9221873147]) (.prime (.palette 4 5 [553, 1589, 35570] [2301401293]) (.composite (.composite (.prime (.palette 4 5 [536, 1473, 29723] [6575767219]) (.composite (.prime (.palette 4 5 [525, 1411, 25208] [9266986463]) (.prime (.palette 4 5 [520, 1337, 21563] [6035293201]) (.composite (.composite (.prime (.palette 4 5 [507, 1254, 17687] [4266611287]) (.composite (.prime (.palette 4 5 [499, 1182, 14404] [693664931]) (.composite (.composite (.prime (.palette 4 5 [487, 1093, 11837] [10300464257]) (.composite (.composite (.composite (.prime (.palette 4 5 [473, 1026, 10228] [6462905209]) .ratio)))))))))))))))))))))) (.exponent 7 (.palette 4 5 [118, 148, 232, 807] [546810389141]) .size)) (.composite (.composite (.prime (.exponent 7 (.prime (.palette 4 5 [533, 1506, 31952] [1092651331]) (.composite (.composite (.prime (.palette 4 5 [517, 1396, 26700] [6316422973]) (.composite (.prime (.palette 4 5 [507, 1337, 22644] [8714464721]) (.prime (.palette 4 5 [502, 1267, 19370] [9105935167]) (.composite (.composite (.prime (.palette 4 5 [489, 1189, 15888] [6230503129]) (.composite (.prime (.palette 4 5 [481, 1120, 12939] [6900249677]) (.composite (.composite (.prime (.palette 4 5 [470, 1036, 10633] [7985837519]) .ratio))))))))))))))) (.exponent 7 (.palette 4 5 [111, 137, 196, 541] [408411909749]) .size)) (.prime (.exponent 7 (.palette 4 5 [307, 511, 1373, 25824] []) (.exponent 7 (.palette 4 5 [110, 129, 175, 423] [140348357189]) .size)) (.composite (.composite (.prime (.exponent 7 (.composite (.prime (.palette 4 5 [486, 1255, 19940] [12743777017]) (.prime (.palette 4 5 [481, 1189, 17057] [1323716759]) (.composite (.composite (.prime (.palette 4 5 [469, 1115, 13991] [6173223233]) (.composite (.prime (.palette 4 5 [461, 1051, 11394] [12942947029]) .ratio)))))))) (.palette 4 5 [105, 119, 153, 297] [23159621])) (.composite (.prime (.exponent 7 (.prime (.palette 4 5 [472, 1155, 16096] [4553817043]) (.composite (.composite (.prime (.palette 4 5 [460, 1084, 13202] [5955031141]) .ratio)))) (.palette 4 5 [102, 114, 137, 226] [24768509])) (.prime (.exponent 7 (.composite (.composite (.prime (.palette 4 5 [456, 1069, 12841] [4888560107]) .ratio))) (.palette 4 5 [100, 109, 125, 175] [22746461])) .ratio))))))))))))) (.exponent 6 (.composite (.composite (.prime (.palette 4 5 [121, 154, 247, 910] [3368951159]) (.composite (.composite (.prime (.palette 4 5 [118, 147, 219, 679] [5776244153]) (.prime (.palette 4 5 [117, 141, 200, 549] []) (.composite (.composite (.prime (.palette 4 5 [114, 134, 183, 424] [6028258081]) (.composite (.prime (.palette 4 5 [113, 130, 168, 342] [3403511237]) (.prime (.palette 4 5 [112, 126, 155, 273] [470377099]) .ratio))))))))))))) .size)) (.composite (.composite (.prime (.exponent 6 (.composite (.composite (.prime (.exponent 7 (.palette 4 5 [301, 512, 1418, 28335] [11608031509]) (.exponent 7 (.palette 4 5 [108, 131, 184, 480] [98027085551]) .size)) (.prime (.exponent 7 (.palette 4 5 [298, 491, 1292, 22901] []) (.exponent 7 (.palette 4 5 [106, 124, 165, 375] [731621942111]) .size)) (.composite (.composite (.prime (.exponent 7 (.composite (.prime (.palette 4 5 [467, 1181, 17683] [295025083]) (.prime (.palette 4 5 [462, 1120, 15126] [11134653941]) (.composite (.composite (.prime (.palette 4 5 [450, 1050, 12407] [7318958867]) .ratio)))))) (.palette 4 5 [101, 115, 144, 263] [148483679])) (.composite (.prime (.exponent 7 (.prime (.palette 4 5 [454, 1088, 14274] [3484913257]) (.composite (.composite (.prime (.palette 4 5 [442, 1020, 11708] [4792602559]) .ratio)))) (.palette 4 5 [99, 109, 129, 201] [11113991])) (.prime (.exponent 7 .ratio (.palette 4 5 [97, 104, 117, 155] [207795239])) .ratio)))))))))) (.exponent 6 (.composite (.composite (.prime (.palette 4 5 [111, 136, 194, 534] [4603238753]) (.prime (.palette 4 5 [110, 130, 177, 432] [9138246007]) (.composite (.composite (.prime (.palette 4 5 [108, 124, 162, 333] [9173155081]) (.composite (.prime (.exponent 7 (.palette 4 5 [106, 120, 149, 269] [103024450637]) .size) (.prime (.palette 4 5 [105, 116, 138, 214] [4660180099]) .ratio)))))))))) .size)) (.composite (.composite (.prime (.exponent 6 (.prime (.exponent 7 (.palette 4 5 [290, 474, 1225, 20572] []) (.palette 4 5 [104, 120, 156, 337] [166240337])) (.composite (.composite (.prime (.exponent 7 (.palette 4 5 [283, 450, 1120, 15885] [11249607731]) (.palette 4 5 [99, 110, 136, 237] [167904593])) (.composite (.prime (.exponent 7 (.palette 4 5 [279, 438, 1031, 12822] [7024961887]) (.palette 4 5 [96, 105, 122, 180] [152941097])) .ratio)))))) (.exponent 6 (.prime (.palette 4 5 [104, 121, 159, 348] [3568601623]) (.composite (.composite (.prime (.palette 4 5 [102, 115, 145, 269] [10847356009]) (.composite (.prime (.palette 4 5 [100, 112, 134, 217] [1671765293]) .ratio)))))) .size)) (.prime (.exponent 6 (.palette 4 5 [211, 281, 445, 1101, 15364] []) (.exponent 6 (.palette 4 5 [92, 100, 113, 141, 251] [9376871083]) .size)) (.composite (.composite (.prime (.exponent 6 (.composite (.prime (.exponent 7 .ratio (.exponent 7 (.palette 4 5 [93, 101, 114, 159] [556220471569]) .size)) .ratio)) (.exponent 6 (.palette 4 5 [89, 94, 103, 118, 168] []) .size)) .ratio)))))))))))))))))) (.exponent 5 (.composite (.composite (.prime (.exponent 6 (.palette 4 5 [117, 152, 233, 520, 5104] []) (.exponent 6 (.palette 4 5 [57, 62, 70, 85, 137] [151160481637]) .size)) (.composite (.prime (.exponent 6 (.prime (.palette 4 5 [147, 215, 434, 3200] [1742956031]) (.composite (.prime (.palette 4 5 [144, 201, 371, 2256] [4584673339]) (.composite (.composite (.prime (.palette 4 5 [139, 186, 325, 1582] [2003331361]) (.composite (.composite (.prime (.palette 4 5 [136, 177, 289, 1181] [2593571887]) (.prime (.palette 4 5 [134, 170, 264, 954] [1825925753]) (.composite (.composite (.prime (.palette 4 5 [131, 162, 241, 737] [4070651399]) (.composite (.prime (.palette 4 5 [129, 157, 222, 595] [4427787523]) (.prime (.palette 4 5 [129, 151, 205, 474] [2381375021]) (.composite (.composite (.prime (.palette 4 5 [126, 145, 186, 357] [4440598427]) .ratio))))))))))))))))))) (.palette 4 5 [54, 58, 62, 67, 78] [8376013])) (.prime (.exponent 6 (.palette 4 5 [114, 142, 197, 362, 2151] []) .size) (.composite (.prime (.exponent 6 (.composite (.composite (.prime (.palette 4 5 [135, 178, 304, 1380] [3883339783]) (.composite (.composite (.prime (.palette 4 5 [131, 169, 270, 1030] [3085137961]) (.prime (.palette 4 5 [130, 162, 246, 833] [643605359]) (.composite (.composite (.prime (.palette 4 5 [127, 154, 225, 643] [3693377297]) (.composite (.prime (.palette 4 5 [125, 150, 207, 519] [4574455669]) (.prime (.palette 4 5 [124, 145, 192, 414] [2330495963]) .ratio))))))))))))) .size) (.composite (.composite (.prime (.exponent 6 (.composite (.composite (.prime (.palette 4 5 [127, 163, 254, 914] [6004728139]) (.prime (.palette 4 5 [126, 156, 232, 738] [4162271741]) (.composite (.composite (.prime (.palette 4 5 [123, 148, 212, 570] [6586198403]) (.composite (.prime (.palette 4 5 [121, 144, 195, 460] [2822005231]) (.prime (.palette 4 5 [121, 139, 180, 367] [3203047937]) .ratio)))))))))) .size) (.composite (.composite (.prime (.exponent 6 (.prime (.palette 4 5 [123, 150, 220, 663] [5326928147]) (.composite (.composite (.prime (.palette 4 5 [120, 143, 201, 512] [1631502701]) (.composite (.prime (.palette 4 5 [118, 139, 185, 413] [4576656577]) .ratio)))))) .size) (.prime (.exponent 6 (.palette 4 5 [106, 119, 141, 197, 495] []) .size) (.composite (.composite (.prime (.exponent 6 (.composite (.prime (.palette 4 5 [114, 133, 173, 364] [552852329]) .ratio)) .size) .ratio)))))))))))))))))) (.exponent 5 (.composite (.composite (.prime (.palette 4 5 [59, 64, 74, 93, 164] []) (.composite (.prime (.exponent 6 (.palette 4 5 [57, 62, 68, 78, 103] [104305391243]) .size) (.palette 4 5 [54, 57, 60, 62, 65, 69] [549559363])))))) .size))) (.composite (.composite (.prime (.exponent 5 (.palette 4 5 [166, 220, 332, 638, 2214, 83139] []) (.exponent 5 (.composite (.prime (.exponent 6 (.prime (.palette 4 5 [134, 191, 364, 2247] [3677092439]) (.composite (.prime (.palette 4 5 [131, 178, 310, 1583] [3834888691]) (.composite (.composite (.prime (.palette 4 5 [127, 165, 272, 1111] [6044593609]) (.composite (.composite (.prime (.palette 4 5 [124, 158, 242, 829] [4429898503]) (.prime (.palette 4 5 [123, 151, 221, 670] [2471148257]) (.composite (.composite (.prime (.palette 4 5 [120, 143, 202, 517] []) (.composite (.prime (.palette 4 5 [118, 139, 186, 417] [7108968187]) (.prime (.palette 4 5 [118, 135, 172, 333] [5095725749]) .ratio)))))))))))))))) .size) (.prime (.exponent 6 (.palette 4 5 [106, 130, 175, 303, 1510] []) .size) (.composite (.prime (.exponent 6 (.composite (.composite (.prime (.palette 4 5 [123, 158, 254, 969] [5093613727]) (.composite (.composite (.prime (.palette 4 5 [120, 150, 226, 723] [3147061009]) (.prime (.palette 4 5 [119, 144, 206, 584] [833126471]) (.composite (.composite (.prime (.palette 4 5 [116, 137, 188, 451] []) (.composite (.prime (.palette 4 5 [114, 133, 173, 364] [5820364861]) .ratio)))))))))))) .size) (.composite (.composite (.prime (.exponent 6 (.composite (.composite (.prime (.palette 4 5 [116, 145, 213, 641] [5414754691]) (.prime (.palette 4 5 [115, 139, 194, 518] [2905569029]) (.composite (.composite (.prime (.palette 4 5 [113, 132, 177, 400] []) .ratio))))))) .size) (.composite (.composite (.prime (.exponent 6 (.prime (.palette 4 5 [112, 134, 184, 465] [1699381643]) (.composite (.composite (.prime (.palette 4 5 [110, 127, 168, 359] []) .ratio)))) .size) (.prime (.exponent 6 (.palette 4 5 [99, 109, 126, 165, 347] [877539337]) .size) .ratio)))))))))))) .size)) (.composite (.prime (.exponent 5 (.prime (.exponent 6 (.palette 4 5 [214, 313, 566, 1753, 50428] []) (.exponent 6 (.composite (.prime (.palette 4 5 [122, 161, 267, 1172] [3890175571]) (.composite (.composite (.prime (.palette 4 5 [118, 149, 234, 822] [8691773929]) (.composite (.composite (.prime (.palette 4 5 [115, 142, 208, 614] [9153267943]) (.prime (.palette 4 5 [114, 137, 190, 496] [6575900417]) (.composite (.composite (.prime (.palette 4 5 [111, 130, 174, 383] [7764150911]) (.composite (.prime (.palette 4 5 [110, 126, 160, 309] [898169947]) .ratio)))))))))))))) .size)) (.composite (.prime (.exponent 6 (.composite (.composite (.prime (.exponent 7 (.palette 4 5 [297, 509, 1472, 32364] [10441903343]) (.exponent 7 (.palette 4 5 [110, 135, 202, 610] [452762694931]) .size)) (.composite (.composite (.prime (.exponent 7 (.palette 4 5 [289, 486, 1309, 24159] [8228639681]) (.palette 4 5 [104, 124, 170, 409] [122411059])) (.prime (.exponent 7 (.palette 4 5 [286, 466, 1193, 19526] [13955926039]) (.palette 4 5 [102, 118, 152, 320] [1936099])) (.composite (.composite (.prime (.exponent 7 (.palette 4 5 [280, 443, 1091, 15077] [7907026537]) (.palette 4 5 [97, 109, 133, 225] [166832611])) .ratio)))))))))) (.exponent 6 (.composite (.composite (.prime (.palette 4 5 [113, 141, 214, 688] [6820450369]) (.composite (.composite (.prime (.palette 4 5 [110, 134, 191, 514] [1715550223]) (.prime (.palette 4 5 [109, 129, 174, 415] []) (.composite (.composite (.prime (.palette 4 5 [107, 122, 159, 320] [7690711271]) .ratio)))))))))) .size)) (.composite (.composite (.prime (.exponent 6 (.composite (.composite (.prime (.exponent 7 (.prime (.palette 4 5 [467, 1233, 21424] [8172395279]) (.composite (.composite (.prime (.palette 4 5 [452, 1143, 17902] [5919692657]) (.composite (.prime (.palette 4 5 [444, 1095, 15183] [12283624789]) .ratio)))))) (.palette 4 5 [101, 119, 160, 363] [221890441])) (.prime (.exponent 7 (.palette 4 5 [278, 447, 1124, 17315] [8917740661]) (.exponent 7 (.palette 4 5 [99, 113, 143, 283] [688733122201]) .size)) (.composite (.composite (.prime (.exponent 7 .ratio (.palette 4 5 [95, 104, 125, 199] [274337689])) .ratio))))))) (.exponent 6 (.palette 4 5 [92, 104, 124, 169, 404] [344927357]) .size)) (.composite (.composite (.prime (.exponent 6 (.prime (.exponent 7 (.palette 4 5 [271, 431, 1065, 15554] [11712309787]) (.palette 4 5 [97, 109, 136, 254] [212627767])) .ratio) (.exponent 6 (.prime (.palette 4 5 [97, 110, 138, 263] [7634744993]) .ratio) .size)) .ratio))))))))) (.exponent 5 (.prime (.exponent 6 (.palette 4 5 [101, 123, 164, 273, 1229] []) .size) (.composite (.prime (.exponent 6 (.composite (.composite (.prime (.palette 4 5 [117, 147, 229, 789] [9758523223]) (.palette 4 5 [100, 114, 140, 204, 589] [1128770819])))) .size) (.composite (.composite (.prime (.exponent 6 (.palette 4 5 [97, 110, 135, 192, 522] [10957298681]) .size) (.composite (.composite (.prime (.exponent 6 (.prime (.palette 4 5 [107, 125, 166, 379] [2423033507]) .ratio) .size) .ratio))))))))) .size)) (.prime (.exponent 5 (.palette 4 5 [162, 208, 293, 501, 1437, 30859] []) (.exponent 5 (.composite (.prime (.exponent 6 (.palette 4 5 [98, 114, 143, 219, 717] [739617611]) .size) (.composite (.composite (.prime (.exponent 6 (.composite (.composite (.prime (.palette 4 5 [108, 131, 183, 475] [7241299171]) (.prime (.palette 4 5 [107, 125, 167, 383] [1984611749]) .ratio)))) .size) (.composite (.composite (.prime (.exponent 6 (.palette 4 5 [93, 104, 121, 158, 344] [12409515263]) .size) .ratio)))))))) .size)) (.composite (.prime (.exponent 5 (.composite (.composite (.prime (.exponent 6 (.composite (.composite (.prime (.exponent 7 (.prime (.palette 4 5 [446, 1151, 18689] [11516760137]) (.composite (.composite (.prime (.palette 4 5 [432, 1067, 15617] [18017218871]) .ratio)))) (.palette 4 5 [97, 114, 149, 316] [168614623])) (.prime (.exponent 7 (.composite (.composite (.prime (.palette 4 5 [427, 1050, 15105] [15008332849]) .ratio))) (.exponent 7 (.palette 4 5 [96, 108, 134, 247] [57290970703]) .size)) .ratio)))) (.exponent 6 (.palette 4 5 [90, 100, 118, 158, 352] [6413045771]) .size)) .ratio))) (.exponent 5 (.composite (.composite (.prime (.exponent 6 (.composite (.composite (.prime (.palette 4 5 [103, 123, 168, 397] [10096207531]) (.prime (.palette 4 5 [102, 118, 153, 321] []) .ratio)))) .size) (.composite (.composite (.prime (.exponent 6 .ratio .size) .ratio)))))) .size)) .ratio))))))))) (.exponent 4 (.prime (.exponent 5 (.composite (.composite (.prime (.exponent 6 (.palette 4 5 [119, 155, 238, 537, 5456] []) (.exponent 6 (.palette 4 5 [57, 63, 71, 88, 147] [35966084663]) .size)) (.composite (.prime (.exponent 6 (.prime (.palette 4 5 [149, 220, 449, 3421] [782558869]) (.composite (.prime (.palette 4 5 [146, 205, 383, 2412] [2062922921]) (.composite (.composite (.prime (.palette 4 5 [142, 190, 336, 1692] [2288799179]) (.composite (.composite (.prime (.palette 4 5 [138, 181, 299, 1263] [2138578853]) (.prime (.palette 4 5 [137, 174, 272, 1020] [2467625107]) (.composite (.composite (.prime (.palette 4 5 [134, 165, 249, 788] []) (.composite (.prime (.palette 4 5 [132, 160, 229, 636] [1434185537]) (.prime (.palette 4 5 [131, 155, 212, 507] [1928569039]) (.composite (.composite (.prime (.palette 4 5 [128, 148, 192, 382] [2151953353]) .ratio))))))))))))))))))) (.exponent 6 (.palette 4 5 [55, 59, 63, 70, 83] [159926181807]) .size)) (.prime (.exponent 6 (.palette 4 5 [115, 144, 202, 374, 2299] []) .size) (.composite (.prime (.exponent 6 (.composite (.composite (.prime (.palette 4 5 [137, 182, 314, 1476] [5297415917]) (.composite (.composite (.prime (.palette 4 5 [133, 173, 279, 1101] [2872091939]) (.prime (.palette 4 5 [132, 166, 254, 890] [5423809381]) (.composite (.composite (.prime (.palette 4 5 [129, 158, 233, 687] []) (.composite (.prime (.palette 4 5 [127, 153, 214, 555] [4581505511]) (.prime (.palette 4 5 [126, 148, 198, 442] [720251017]) .ratio))))))))))))) .size) (.composite (.composite (.prime (.exponent 6 (.composite (.composite (.prime (.palette 4 5 [129, 166, 263, 977] [6012248921]) (.prime (.palette 4 5 [128, 159, 240, 789] [2735863999]) (.composite (.composite (.prime (.palette 4 5 [125, 152, 219, 609] []) (.composite (.prime (.palette 4 5 [123, 147, 202, 492] [5966133989]) (.prime (.palette 4 5 [123, 142, 186, 392] [4773445483]) .ratio)))))))))) .size) (.composite (.composite (.prime (.exponent 6 (.prime (.palette 4 5 [125, 154, 227, 709] [6820411633]) (.composite (.composite (.prime (.palette 4 5 [122, 146, 208, 547] []) (.composite (.prime (.palette 4 5 [120, 142, 191, 442] [3508178603]) .ratio)))))) .size) (.prime (.exponent 6 (.palette 4 5 [107, 121, 145, 204, 529] []) .size) (.composite (.composite (.prime (.palette 4 5 [105, 116, 136, 179, 389] []) .ratio)))))))))))))))))) (.exponent 5 (.composite (.composite (.prime (.palette 4 5 [59, 65, 75, 96, 176] [1564854701]) (.composite (.prime (.palette 4 5 [58, 63, 70, 80, 110] [2816282137]) (.palette 4 5 [55, 58, 61, 64, 67, 74] [331680257])))))) .size)) (.composite (.composite (.prime (.exponent 5 (.palette 4 5 [95, 112, 143, 207, 411, 2866] []) (.exponent 5 (.composite (.prime (.palette 4 5 [54, 58, 62, 67, 77] [2449589953]) .size)) .size)) (.composite (.prime (.exponent 5 (.prime (.exponent 6 (.palette 4 5 [109, 134, 184, 325, 1738] []) .size) (.composite (.prime (.exponent 6 (.composite (.composite (.prime (.palette 4 5 [128, 165, 273, 1116] [6949299067]) (.composite (.composite (.prime (.palette 4 5 [124, 158, 243, 833] [7109249269]) (.prime (.palette 4 5 [123, 151, 221, 673] [6756410051]) (.composite (.composite (.prime (.palette 4 5 [120, 144, 202, 519] []) .ratio)))))))))) .size) (.composite (.composite (.prime (.exponent 6 (.composite (.composite (.prime (.palette 4 5 [121, 152, 229, 738] [2703765871]) (.prime (.palette 4 5 [119, 145, 208, 597] [1133222969]) (.composite (.composite (.prime (.palette 4 5 [117, 138, 190, 461] []) .ratio))))))) .size) (.composite (.composite (.prime (.exponent 6 (.prime (.palette 4 5 [116, 140, 197, 536] [2813201303]) .ratio) .size) .ratio))))))))) .size) (.prime (.exponent 5 (.palette 4 5 [92, 106, 126, 163, 267, 1064] []) .size) (.composite (.prime (.exponent 5 (.composite (.composite (.prime (.exponent 6 (.composite (.composite (.prime (.palette 4 5 [116, 145, 213, 644] [7429149673]) (.prime (.palette 4 5 [115, 139, 194, 520] [3336493487]) .ratio)))) .size) (.composite (.composite (.prime (.exponent 6 (.prime (.palette 4 5 [112, 134, 184, 467] [7754967809]) .ratio) .size) .ratio)))))) .size) .ratio))))))))) (.exponent 4 (.prime (.exponent 5 (.composite (.composite (.prime (.palette 4 5 [60, 67, 77, 99, 188] [2600044879]) (.composite (.prime (.exponent 6 (.prime (.palette 4 5 [64, 71, 83, 117] [42709948121]) (.palette 4 5 [59, 63, 66, 71, 83] [542054003])) .size) (.prime (.palette 4 5 [58, 62, 65, 69, 79] [2550048961]) .size)))))) .size) (.composite (.composite (.prime (.exponent 5 (.palette 4 5 [54, 57, 61, 67, 76, 98] []) .size) .size)))) .size))) (.prime (.exponent 4 (.composite (.composite (.prime (.exponent 5 (.palette 4 5 [164, 217, 326, 624, 2142, 77775] []) (.exponent 5 (.composite (.prime (.exponent 6 (.prime (.palette 4 5 [132, 187, 352, 2102] [3154379461]) (.composite (.prime (.palette 4 5 [129, 174, 300, 1481] [2049050009]) (.composite (.composite (.prime (.palette 4 5 [125, 161, 263, 1039] [5527739291]) (.composite (.composite (.prime (.palette 4 5 [122, 154, 234, 775] [1098965717]) (.prime (.palette 4 5 [121, 148, 213, 627] [805012963]) (.composite (.composite (.prime (.palette 4 5 [118, 140, 195, 484] []) (.composite (.prime (.palette 4 5 [116, 136, 180, 390] [3018369713]) .ratio))))))))))))))) .size) (.prime (.exponent 6 (.palette 4 5 [104, 128, 171, 293, 1412] []) .size) (.composite (.prime (.exponent 6 (.composite (.composite (.prime (.palette 4 5 [121, 154, 246, 906] [5635031453]) (.composite (.composite (.prime (.palette 4 5 [118, 147, 219, 676] [3995320691]) (.prime (.palette 4 5 [117, 141, 199, 547] [8138447509]) (.composite (.composite (.prime (.palette 4 5 [114, 134, 182, 422] []) .ratio)))))))))) .size) (.composite (.composite (.prime (.exponent 6 (.composite (.composite (.prime (.palette 4 5 [114, 141, 206, 600] [1231810889]) (.prime (.palette 4 5 [113, 135, 188, 485] [1025617231]) (.palette 4 5 [100, 111, 129, 172, 374] [1877502931]))))) .size) (.composite (.composite (.prime (.exponent 6 (.palette 4 5 [98, 110, 131, 178, 435] [10219824157]) .size) .ratio))))))))))) .size)) (.composite (.prime (.exponent 5 (.prime (.exponent 6 (.palette 4 5 [211, 307, 553, 1696, 47175] []) (.exponent 6 (.composite (.prime (.palette 4 5 [120, 158, 258, 1097] [2444246969]) (.composite (.composite (.prime (.palette 4 5 [116, 146, 227, 769] [8557782011]) (.composite (.composite (.prime (.palette 4 5 [113, 139, 201, 574] [2844047477]) (.prime (.palette 4 5 [112, 134, 184, 464] [9864527683]) (.composite (.composite (.prime (.palette 4 5 [110, 127, 168, 358] [3294298429]) .ratio)))))))))))) .size)) (.composite (.prime (.exponent 6 (.composite (.composite (.prime (.exponent 7 (.composite (.composite (.prime (.palette 4 5 [498, 1424, 30276] [9855437783]) (.prime (.palette 4 5 [492, 1336, 25159] [12383189137]) (.composite (.composite (.prime (.palette 4 5 [477, 1238, 21023] [13437228271]) (.composite (.prime (.palette 4 5 [468, 1186, 17830] [6352718987]) (.prime (.palette 4 5 [464, 1125, 15252] [8560914469]) .ratio)))))))))) (.exponent 7 (.palette 4 5 [108, 132, 195, 571] [694640987129]) .size)) (.composite (.composite (.prime (.exponent 7 (.prime (.palette 4 5 [475, 1266, 22600] [15135784639]) (.composite (.composite (.prime (.palette 4 5 [460, 1174, 18885] [12098022337]) (.composite (.prime (.palette 4 5 [452, 1124, 16016] [13457566949]) .ratio)))))) (.palette 4 5 [102, 122, 164, 383] [10628441])) (.prime (.exponent 7 (.palette 4 5 [282, 455, 1154, 18266] []) (.exponent 7 (.palette 4 5 [100, 115, 147, 299] [672335012201]) .size)) (.composite (.composite (.prime (.exponent 7 .ratio (.palette 4 5 [96, 106, 128, 210] [94928489])) .ratio)))))))))) (.exponent 6 (.composite (.composite (.prime (.palette 4 5 [111, 138, 207, 644] [8186766851]) (.composite (.composite (.prime (.palette 4 5 [108, 131, 184, 480] [1579428077]) (.prime (.palette 4 5 [107, 126, 168, 388] []) (.composite (.composite (.prime (.palette 4 5 [105, 120, 153, 300] [8924557429]) .ratio)))))))))) .size)) (.composite (.composite (.prime (.exponent 6 (.composite (.composite (.prime (.exponent 7 (.palette 4 5 [276, 456, 1192, 20042] [13954329721]) (.palette 4 5 [99, 117, 155, 339] [129052379])) (.prime (.exponent 7 (.palette 4 5 [273, 437, 1087, 16198] []) (.palette 4 5 [97, 111, 139, 265] [191643659])) .ratio)))) (.exponent 6 (.palette 4 5 [91, 102, 121, 163, 378] [9552601783]) .size)) (.composite (.composite (.prime (.exponent 6 (.prime (.exponent 7 (.palette 4 5 [266, 422, 1030, 14551] []) (.palette 4 5 [95, 107, 131, 238] [305770853])) .ratio) (.exponent 6 (.palette 4 5 [87, 96, 108, 134, 246] [19318977367]) .size)) .ratio))))))))) (.exponent 5 (.prime (.exponent 6 (.palette 4 5 [100, 121, 160, 264, 1150] []) .size) (.composite (.prime (.exponent 6 (.composite (.composite (.prime (.palette 4 5 [115, 144, 222, 738] [3202425797]) (.composite (.composite (.prime (.palette 4 5 [112, 137, 197, 551] [4742781899]) (.prime (.palette 4 5 [111, 132, 180, 445] [2962920061]) (.composite (.composite (.prime (.palette 4 5 [108, 125, 164, 344] [10749349123]) .ratio)))))))))) .size) (.composite (.composite (.prime (.exponent 6 (.composite (.composite (.prime (.palette 4 5 [109, 132, 186, 488] [11787916241]) (.prime (.exponent 7 (.palette 4 5 [108, 126, 169, 395] []) .size) .ratio)))) .size) (.composite (.composite (.prime (.exponent 6 (.palette 4 5 [94, 105, 122, 160, 354] [8224397893]) .size) .ratio))))))))) .size)) (.prime (.exponent 5 (.palette 4 5 [160, 205, 288, 490, 1390, 28868] []) (.exponent 5 (.composite (.prime (.exponent 6 (.composite (.composite (.prime (.palette 4 5 [112, 139, 212, 671] [5599455293]) (.composite (.composite (.prime (.palette 4 5 [109, 133, 188, 501] [3799936211]) (.prime (.palette 4 5 [108, 128, 171, 405] [10020694069]) .ratio))))))) .size) (.composite (.composite (.prime (.exponent 6 (.palette 4 5 [94, 106, 128, 177, 444] [9162269491]) .size) (.composite (.composite (.prime (.exponent 6 .ratio .size) .ratio)))))))) .size)) (.composite (.prime (.exponent 5 (.composite (.composite (.prime (.exponent 6 (.composite (.composite (.prime (.exponent 7 (.palette 4 5 [266, 436, 1114, 17483] [8649041263]) (.palette 4 5 [96, 112, 145, 296] [333738077])) .ratio))) (.exponent 6 (.palette 4 5 [89, 98, 116, 153, 329] [14998711009]) .size)) .ratio))) (.exponent 5 (.composite (.composite (.prime (.exponent 6 (.palette 4 5 [91, 101, 120, 162, 371] [14774875771]) .size) .ratio))) .size)) .ratio)))))))) (.exponent 4 (.composite (.composite (.prime (.exponent 5 (.palette 4 5 [93, 109, 138, 198, 384, 2508] []) (.exponent 5 (.palette 4 5 [50, 53, 56, 59, 63, 67] [1294254833]) .size)) (.composite (.prime (.exponent 5 (.prime (.exponent 6 (.palette 4 5 [106, 130, 176, 304, 1521] []) .size) (.composite (.prime (.exponent 6 (.composite (.composite (.prime (.palette 4 5 [123, 158, 255, 976] [6751086547]) (.composite (.composite (.prime (.palette 4 5 [120, 151, 227, 729] [1688883229]) (.prime (.palette 4 5 [119, 145, 207, 589] [4227431771]) (.composite (.composite (.prime (.palette 4 5 [116, 137, 189, 454] [6210486053]) .ratio)))))))))) .size) (.composite (.composite (.prime (.exponent 6 (.composite (.composite (.prime (.palette 4 5 [117, 145, 214, 646] [1831588711]) (.prime (.palette 4 5 [116, 139, 195, 522] [5457635969]) .ratio)))) .size) (.composite (.composite (.prime (.exponent 6 (.prime (.palette 4 5 [112, 134, 185, 469] [721051343]) .ratio) .size) .ratio))))))))) .size) (.prime (.exponent 5 (.palette 4 5 [90, 103, 122, 156, 249, 931] []) .size) (.composite (.prime (.exponent 5 (.composite (.composite (.prime (.exponent 6 (.composite (.composite (.prime (.palette 4 5 [113, 138, 200, 563] [5840797873]) (.prime (.palette 4 5 [112, 133, 182, 455] [7580110247]) .ratio)))) .size) .ratio))) .size) .ratio)))))))) (.exponent 4 (.composite (.composite (.prime (.palette 4 5 [52, 55, 58, 63, 69, 80] []) .size))) .size))) (.composite (.composite (.prime (.exponent 4 (.palette 4 5 [129, 157, 204, 294, 522, 1552, 39525] []) (.exponent 4 (.composite (.prime (.exponent 5 (.prime (.exponent 6 (.palette 4 5 [99, 119, 156, 255, 1068] []) .size) (.composite (.prime (.exponent 6 (.palette 4 5 [97, 113, 140, 214, 685] [587804039]) .size) (.composite (.composite (.prime (.exponent 6 (.palette 4 5 [95, 107, 129, 179, 453] [8619769541]) .size) .ratio)))))) .size) (.prime (.exponent 5 (.palette 4 5 [85, 96, 112, 138, 209, 653] []) .size) (.composite (.prime (.exponent 5 .ratio .size) .ratio))))) .size)) (.composite (.prime (.exponent 4 (.prime (.exponent 5 (.palette 4 5 [153, 194, 269, 446, 1209, 21827] []) (.exponent 5 (.composite (.prime (.exponent 6 (.composite (.composite (.prime (.palette 4 5 [105, 127, 184, 507] [7220810923]) (.composite (.composite (.prime (.palette 4 5 [102, 121, 164, 378] [5141087941]) .ratio)))))) .size) .ratio)) .size)) .ratio) (.exponent 4 (.prime (.exponent 5 (.palette 4 5 [82, 92, 106, 129, 188, 532] []) .size) .ratio) .size)) .ratio))))))))) (.exponent 3 (.composite (.composite (.prime (.exponent 4 (.prime (.exponent 5 (.composite (.composite (.prime (.exponent 6 (.palette 4 5 [124, 164, 257, 603, 6879] []) (.exponent 6 (.palette 4 5 [60, 66, 77, 99, 185] [44395755389]) .size)) (.composite (.prime (.exponent 6 (.prime (.exponent 7 (.palette 4 5 [158, 238, 504, 4314] []) (.palette 4 5 [61, 67, 76, 100] [3057012949])) (.composite (.prime (.palette 4 5 [155, 222, 430, 3041] [3662158883]) (.composite (.composite (.prime (.palette 4 5 [150, 205, 378, 2133] [695344217]) (.composite (.composite (.prime (.palette 4 5 [146, 196, 336, 1592] [690136439]) (.prime (.exponent 7 (.palette 4 5 [145, 188, 306, 1287] []) .size) (.composite (.composite (.prime (.palette 4 5 [142, 178, 280, 993] [3145813903]) (.composite (.prime (.palette 4 5 [139, 173, 258, 802] [29154731]) (.prime (.palette 4 5 [139, 167, 238, 640] [3363736837]) (.composite (.composite (.prime (.palette 4 5 [136, 160, 216, 481] []) (.composite (.prime (.palette 4 5 [134, 154, 195, 376] [537142847]) .ratio))))))))))))))))))))) (.exponent 6 (.palette 4 5 [58, 62, 69, 78, 105] [51673258661]) .size)) (.prime (.exponent 6 (.palette 4 5 [121, 153, 218, 420, 2899] []) (.palette 4 5 [57, 59, 62, 64, 67] [7380509])) (.composite (.prime (.exponent 6 (.composite (.composite (.prime (.palette 4 5 [145, 196, 353, 1861] [1041220751]) (.composite (.composite (.prime (.palette 4 5 [141, 187, 314, 1389] [860470817]) (.prime (.palette 4 5 [140, 179, 286, 1122] [2063204023]) (.composite (.composite (.prime (.exponent 7 (.palette 4 5 [137, 170, 261, 866] [216659492809]) .size) (.composite (.prime (.palette 4 5 [135, 166, 241, 699] [777249293]) (.prime (.palette 4 5 [134, 160, 222, 558] [4144278211]) (.composite (.composite (.prime (.palette 4 5 [131, 153, 201, 420] []) .ratio)))))))))))))))) .size) (.composite (.composite (.prime (.exponent 6 (.composite (.composite (.prime (.palette 4 5 [137, 180, 295, 1231] [679720883]) (.prime (.palette 4 5 [136, 172, 269, 995] [4486037077]) (.composite (.composite (.prime (.palette 4 5 [133, 164, 246, 768] [1933525291]) (.composite (.prime (.palette 4 5 [131, 159, 226, 620] [4554065207]) (.prime (.palette 4 5 [130, 154, 209, 495] [4633503289]) .ratio)))))))))) .size) (.composite (.composite (.prime (.exponent 6 (.prime (.palette 4 5 [132, 166, 255, 894] [1549990459]) (.composite (.composite (.prime (.palette 4 5 [129, 158, 233, 690] [1493590597]) (.composite (.prime (.palette 4 5 [127, 154, 215, 557] [1798258169]) (.prime (.palette 4 5 [126, 148, 198, 444] [3488531863]) .ratio))))))) .size) (.prime (.exponent 6 (.palette 4 5 [112, 128, 156, 229, 668] []) .size) (.composite (.composite (.prime (.exponent 6 (.composite (.prime (.palette 4 5 [123, 147, 201, 490] [4616054113]) .ratio)) .size) .ratio)))))))))))))))))) (.exponent 5 (.composite (.composite (.prime (.palette 4 5 [62, 69, 82, 108, 221] [1804564703]) (.composite (.prime (.exponent 6 (.palette 4 5 [61, 67, 75, 90, 139] [109091715571]) .size) (.prime (.palette 4 5 [60, 64, 69, 75, 93] [1552764977]) .size)))))) .size)) (.composite (.composite (.prime (.exponent 5 (.palette 4 5 [98, 117, 151, 224, 461, 3614] []) (.exponent 5 (.composite (.prime (.palette 4 5 [57, 61, 67, 75, 97] [2285272699]) .size)) .size)) (.composite (.prime (.exponent 5 (.prime (.exponent 6 (.palette 4 5 [114, 143, 199, 365, 2192] []) .size) (.composite (.prime (.exponent 6 (.composite (.composite (.prime (.palette 4 5 [135, 179, 307, 1407] [5022392041]) (.composite (.composite (.prime (.palette 4 5 [132, 170, 273, 1050] [5101187047]) (.prime (.palette 4 5 [131, 163, 248, 848] [2367956993]) (.composite (.composite (.prime (.palette 4 5 [127, 155, 227, 655] [4665141119]) (.composite (.prime (.palette 4 5 [126, 151, 209, 529] [2116092763]) .ratio)))))))))))) .size) (.composite (.composite (.prime (.exponent 6 (.composite (.composite (.prime (.palette 4 5 [128, 164, 257, 931] [5179982053]) (.prime (.palette 4 5 [127, 157, 234, 752] [2551084307]) (.composite (.composite (.prime (.palette 4 5 [124, 149, 214, 581] [5340206381]) .ratio))))))) .size) (.composite (.composite (.prime (.exponent 6 (.prime (.palette 4 5 [123, 151, 222, 676] [3360205469]) .ratio) .size) .ratio))))))))) .size) (.prime (.exponent 5 (.palette 4 5 [96, 111, 134, 176, 299, 1341] []) .size) (.composite (.prime (.exponent 5 (.composite (.composite (.prime (.exponent 6 (.composite (.composite (.prime (.palette 4 5 [123, 156, 240, 812] [2774258659]) (.prime (.palette 4 5 [122, 150, 218, 656] [7082118821]) .ratio)))) .size) (.composite (.composite (.prime (.exponent 6 (.prime (.palette 4 5 [119, 145, 207, 589] [1785897707]) .ratio) .size) .ratio)))))) .size) .ratio))))))))) (.exponent 4 (.prime (.exponent 5 (.composite (.composite (.prime (.exponent 6 (.palette 4 5 [63, 70, 83, 112, 237] []) .size) (.composite (.prime (.palette 4 5 [62, 68, 77, 93, 148] [2112417243, 6337251729]) (.prime (.exponent 6 (.palette 4 5 [61, 66, 71, 78, 99] []) .size) .size)))))) .size) (.composite (.composite (.prime (.exponent 5 (.palette 4 5 [56, 60, 65, 73, 85, 124] []) .size) (.composite (.prime (.exponent 5 (.prime (.palette 4 5 [58, 61, 64, 67, 75] [1469943053]) .size) .size) .size)))))) .size)) (.prime (.exponent 4 (.composite (.composite (.prime (.exponent 5 (.palette 4 5 [97, 116, 149, 219, 446, 3381] []) (.exponent 5 (.composite (.prime (.palette 4 5 [56, 60, 65, 73, 91] [876189441]) .size)) .size)) (.composite (.prime (.exponent 5 (.prime (.exponent 6 (.palette 4 5 [112, 140, 194, 353, 2051] []) .size) (.composite (.prime (.exponent 6 (.composite (.composite (.prime (.palette 4 5 [133, 175, 296, 1316] [4162280699]) (.composite (.composite (.prime (.palette 4 5 [129, 167, 264, 982] [1642831733]) (.prime (.palette 4 5 [128, 160, 240, 794] [3312291907]) (.composite (.composite (.prime (.palette 4 5 [125, 152, 220, 613] [1908142141]) .ratio)))))))))) .size) (.composite (.composite (.prime (.exponent 6 (.composite (.composite (.prime (.palette 4 5 [126, 160, 248, 871] [6080034287]) (.prime (.palette 4 5 [125, 153, 226, 704] [5766645433]) .ratio)))) .size) (.composite (.composite (.prime (.exponent 6 (.prime (.palette 4 5 [121, 148, 214, 632] [961672471]) .ratio) .size) .ratio))))))))) .size) (.prime (.exponent 5 (.palette 4 5 [95, 109, 131, 172, 289, 1255] []) .size) (.composite (.prime (.exponent 5 (.composite (.composite (.prime (.exponent 6 (.composite (.composite (.prime (.palette 4 5 [121, 153, 232, 760] [2787624041]) (.prime (.palette 4 5 [120, 147, 211, 614] [7779306799]) .ratio)))) .size) .ratio))) .size) .ratio)))))))) (.exponent 4 (.composite (.composite (.prime (.exponent 5 (.palette 4 5 [55, 58, 63, 69, 80, 109] []) .size) .size))) .size)) (.composite (.composite (.prime (.exponent 4 (.palette 4 5 [83, 93, 109, 134, 183, 323, 1718] []) .size) (.composite (.prime (.exponent 4 (.prime (.exponent 5 (.palette 4 5 [91, 103, 122, 157, 252, 949] []) .size) .ratio) .size) .ratio))))))))) (.exponent 3 (.composite (.composite (.prime (.exponent 4 (.prime (.exponent 5 (.composite (.composite (.prime (.palette 4 5 [66, 75, 90, 125, 299] [2088973591]) (.composite (.prime (.palette 4 5 [65, 72, 83, 105, 187] [129935387]) (.prime (.palette 4 5 [64, 70, 76, 87, 126] [1403701369]) (.composite (.prime (.palette 4 5 [63, 66, 69, 73, 80] [1419340061]) .size)))))))) .size) (.composite (.composite (.prime (.exponent 5 (.palette 4 5 [58, 63, 69, 78, 96, 157] []) .size) (.composite (.prime (.exponent 5 (.prime (.palette 4 5 [61, 65, 70, 76, 95] [1951859279]) .size) .size) .size)))))) .size) (.prime (.exponent 4 (.composite (.composite (.prime (.exponent 5 (.palette 4 5 [58, 62, 68, 77, 93, 147] []) .size) (.composite (.prime (.exponent 5 (.prime (.palette 4 5 [60, 64, 68, 73, 89] [1849830061]) .size) .size) .size))))) .size) (.composite (.composite (.prime (.exponent 4 (.palette 4 5 [53, 55, 58, 61, 64, 67, 74] []) .size) .size))))))) .size))) (.composite (.composite (.prime (.exponent 3 (.prime (.exponent 4 (.composite (.composite (.prime (.exponent 5 (.palette 4 5 [158, 208, 308, 577, 1907, 61683] []) (.exponent 5 (.composite (.prime (.exponent 6 (.prime (.palette 4 5 [125, 173, 313, 1667] [2569564687]) (.composite (.prime (.palette 4 5 [122, 161, 267, 1175] [7999761803]) (.composite (.composite (.prime (.exponent 7 (.palette 4 5 [118, 149, 235, 824] [137709262097]) .size) (.composite (.composite (.prime (.palette 4 5 [115, 143, 209, 615] [4872705599]) (.prime (.palette 4 5 [114, 137, 190, 497] [8098159081]) .ratio)))))))))) .size) (.prime (.exponent 6 (.palette 4 5 [100, 120, 159, 261, 1120] []) .size) (.composite (.prime (.exponent 6 (.composite (.composite (.prime (.palette 4 5 [114, 143, 219, 719] [516490391]) (.composite (.composite (.prime (.palette 4 5 [111, 136, 195, 536] [5416300697]) .ratio)))))) .size) (.composite (.composite (.prime (.exponent 6 (.composite (.composite (.prime (.palette 4 5 [108, 131, 183, 476] [8911362203]) .ratio))) .size) .ratio)))))))) .size)) (.composite (.prime (.exponent 5 (.prime (.exponent 6 (.palette 4 5 [201, 290, 512, 1510, 37414] []) (.exponent 6 (.palette 4 5 [95, 113, 146, 230, 870] [8904182821]) .size)) (.composite (.prime (.exponent 6 (.composite (.composite (.prime (.exponent 7 (.composite (.composite (.prime (.palette 4 5 [461, 1268, 24012] [7066796741]) (.prime (.palette 4 5 [456, 1190, 19954] [10695665779]) .ratio)))) (.palette 4 5 [102, 122, 174, 453] [11927723])) (.composite (.composite (.prime (.exponent 7 (.palette 4 5 [268, 440, 1128, 17924] [8215286473]) (.palette 4 5 [96, 113, 146, 303] [144927947])) .ratio)))))) (.exponent 6 (.palette 4 5 [91, 105, 127, 185, 510] [6786436381]) .size)) .ratio))) (.exponent 5 (.prime (.exponent 6 (.palette 4 5 [96, 114, 148, 235, 912] []) .size) (.composite (.prime (.exponent 6 (.palette 4 5 [94, 109, 133, 198, 585] [504524827]) .size) .ratio))) .size)) (.prime (.exponent 5 (.palette 4 5 [154, 196, 272, 453, 1238, 22895] []) (.exponent 5 (.composite (.prime (.exponent 6 (.composite (.composite (.prime (.palette 4 5 [106, 129, 188, 532] [6109335671]) .ratio))) .size) .ratio)) .size)) .ratio)))))) (.exponent 4 (.composite (.composite (.prime (.exponent 5 (.palette 4 5 [89, 104, 130, 183, 342, 1989] []) .size) (.composite (.prime (.exponent 5 (.prime (.exponent 6 (.palette 4 5 [101, 123, 163, 271, 1206] []) .size) (.composite (.prime (.exponent 6 (.composite (.composite (.prime (.palette 4 5 [116, 146, 227, 774] [7292689849]) (.composite (.composite (.prime (.palette 4 5 [113, 140, 202, 578] [9021186583]) .ratio)))))) .size) .ratio))) .size) (.prime (.exponent 5 (.palette 4 5 [87, 98, 115, 144, 222, 738] []) .size) .ratio)))))) (.exponent 4 (.composite (.composite (.prime (.palette 4 5 [50, 52, 55, 58, 61, 64] []) .size))) .size))) (.composite (.composite (.prime (.exponent 4 (.palette 4 5 [125, 151, 194, 278, 483, 1382, 31347] []) (.exponent 4 (.composite (.prime (.exponent 5 (.prime (.exponent 6 (.palette 4 5 [94, 112, 145, 227, 847] []) .size) (.composite (.prime (.exponent 6 (.palette 4 5 [92, 107, 130, 190, 543] [7078196693]) .size) .ratio))) .size) (.prime (.exponent 5 (.palette 4 5 [82, 92, 105, 128, 186, 518] []) .size) .ratio))) .size)) .ratio)))) (.exponent 3 (.prime (.exponent 4 (.composite (.composite (.prime (.exponent 5 (.palette 4 5 [90, 106, 132, 188, 354, 2127] []) .size) (.composite (.prime (.exponent 5 (.prime (.exponent 6 (.palette 4 5 [102, 125, 166, 280, 1290] []) .size) (.composite (.prime (.exponent 6 (.composite (.composite (.prime (.palette 4 5 [118, 150, 235, 828] [8062100051]) (.composite (.composite (.prime (.palette 4 5 [115, 143, 209, 618] [2289890717]) .ratio)))))) .size) .ratio))) .size) (.prime (.exponent 5 (.palette 4 5 [88, 100, 117, 147, 229, 789] []) .size) .ratio)))))) (.exponent 4 (.composite (.composite (.prime (.exponent 5 (.palette 4 5 [51, 53, 56, 59, 63, 68] []) .size) .size))) .size)) (.composite (.composite (.prime (.exponent 4 (.palette 4 5 [77, 86, 99, 119, 157, 256, 1080] []) .size) .ratio)))) (.exponent 3 (.prime (.exponent 4 (.composite (.composite (.prime (.exponent 5 (.palette 4 5 [51, 54, 57, 61, 65, 73] []) .size) .size))) .size) .size) .size))) (.prime (.exponent 3 (.composite (.composite (.prime (.exponent 4 (.palette 4 5 [124, 149, 192, 273, 472, 1337, 29325] []) (.exponent 4 (.composite (.prime (.exponent 5 (.prime (.exponent 6 (.palette 4 5 [93, 110, 141, 219, 792] []) .size) .ratio) .size) .ratio)) .size)) .ratio))) (.exponent 3 (.composite (.composite (.prime (.exponent 4 (.palette 4 5 [76, 84, 96, 115, 150, 240, 945] []) .size) .ratio))) .size)) .ratio)))))) _ (by decide) (by decide) (by decide)

theorem node_11_1_19_2 : (⟨[⟨3,2,true⟩, ⟨11,1,true⟩, ⟨19,2,false⟩],21,9⟩ : Box).ClosedBelow (10^21) :=
  sound (cuts := []) (by simp) (.exponent 2 (.composite (.prime (.exponent 3 (.composite (.composite (.prime (.exponent 4 (.prime (.exponent 5 (.composite (.composite (.prime (.exponent 6 (.palette 4 5 [129, 172, 274, 664, 8328] []) (.exponent 6 (.palette 4 5 [62, 70, 82, 109, 225] [74478294073]) .size)) (.composite (.prime (.exponent 6 (.prime (.exponent 7 (.palette 4 5 [166, 253, 555, 5222] []) (.palette 4 5 [64, 72, 84, 121] [2233535153])) (.composite (.prime (.exponent 7 (.palette 4 5 [162, 236, 473, 3681] [134777643751]) (.palette 4 5 [62, 65, 69, 78] [1847839433])) (.composite (.composite (.prime (.palette 4 5 [157, 219, 415, 2582] [1173884389]) (.composite (.composite (.prime (.palette 4 5 [153, 209, 369, 1927] [1704393643]) (.prime (.palette 4 5 [152, 200, 337, 1558] [2434236317]) (.composite (.composite (.prime (.palette 4 5 [148, 190, 308, 1203] [1548574691]) (.composite (.prime (.exponent 7 (.palette 4 5 [146, 185, 283, 971] [38454565327]) .size) (.prime (.palette 4 5 [145, 178, 262, 774] [1289981729]) (.composite (.composite (.prime (.palette 4 5 [142, 171, 237, 583] [706649543]) (.composite (.prime (.palette 4 5 [141, 164, 214, 456] [1943006419]) .ratio))))))))))))))))))))) (.exponent 6 (.palette 4 5 [60, 65, 73, 86, 127] [6100700737]) .size)) (.prime (.exponent 6 (.palette 4 5 [125, 160, 232, 462, 3510] []) (.exponent 6 (.palette 4 5 [59, 62, 66, 70, 81] [37255192153]) .size)) (.composite (.prime (.exponent 6 (.composite (.composite (.prime (.palette 4 5 [152, 209, 388, 2252] [3597732067]) (.composite (.composite (.prime (.palette 4 5 [148, 200, 345, 1681] [1127463949]) (.prime (.palette 4 5 [147, 191, 314, 1359] [491850731]) (.composite (.composite (.prime (.palette 4 5 [143, 182, 287, 1049] [3118485653]) (.composite (.prime (.palette 4 5 [141, 177, 265, 847] [679741321]) (.prime (.exponent 7 (.palette 4 5 [140, 170, 245, 675] [197455310087]) .size) (.composite (.composite (.prime (.palette 4 5 [138, 163, 222, 508] [3384386129]) .ratio)))))))))))))))) .size) (.composite (.composite (.prime (.exponent 6 (.composite (.composite (.prime (.palette 4 5 [144, 192, 325, 1491] [939538231]) (.prime (.palette 4 5 [143, 184, 296, 1205] [2727124529]) (.composite (.composite (.prime (.palette 4 5 [139, 175, 271, 930] [1869737807]) (.composite (.prime (.palette 4 5 [137, 170, 249, 751] [1532951659]) (.prime (.palette 4 5 [136, 164, 230, 599] [2729045573]) .ratio)))))))))) .size) (.composite (.composite (.prime (.exponent 6 (.prime (.palette 4 5 [139, 177, 281, 1082] [3981667103]) (.composite (.composite (.prime (.palette 4 5 [136, 168, 256, 836] [627396449]) (.composite (.prime (.palette 4 5 [134, 164, 236, 674] [2970829573]) (.prime (.palette 4 5 [133, 158, 218, 538] [3952445771]) .ratio))))))) .size) (.prime (.exponent 6 (.palette 4 5 [117, 134, 167, 252, 808] []) .size) (.composite (.composite (.prime (.exponent 6 (.composite (.prime (.palette 4 5 [129, 157, 222, 594] [2180074061]) .ratio)) .size) .ratio)))))))))))))))))) (.exponent 5 (.composite (.composite (.prime (.exponent 6 (.palette 4 5 [65, 73, 87, 119, 268] []) .size) (.composite (.prime (.palette 4 5 [63, 70, 80, 99, 168] [2015246327]) (.prime (.palette 4 5 [63, 68, 74, 83, 113] [164641069]) (.palette 4 5 [59, 62, 64, 66, 69, 72] [2357970127]))))))) .size)) (.composite (.composite (.prime (.exponent 5 (.palette 4 5 [102, 122, 159, 239, 508, 4375] []) (.exponent 5 (.composite (.prime (.palette 4 5 [59, 64, 71, 83, 118] [1078604783]) (.prime (.palette 4 5 [58, 62, 65, 69, 79] [2350901941]) .size))) .size)) (.composite (.prime (.exponent 5 (.prime (.exponent 6 (.palette 4 5 [118, 150, 212, 402, 2654] []) .size) (.composite (.prime (.exponent 6 (.composite (.composite (.prime (.palette 4 5 [142, 190, 337, 1703] [2235934517]) (.composite (.composite (.prime (.palette 4 5 [138, 182, 300, 1271] [546304859]) (.prime (.palette 4 5 [137, 174, 273, 1027] [449820781]) (.composite (.composite (.prime (.palette 4 5 [134, 166, 250, 793] [409538323]) (.composite (.prime (.palette 4 5 [132, 161, 230, 640] [1399054271]) .ratio)))))))))))) .size) (.composite (.composite (.prime (.exponent 6 (.composite (.composite (.prime (.palette 4 5 [134, 175, 282, 1127] [654019841]) (.prime (.palette 4 5 [133, 167, 257, 911] [3903154519]) (.composite (.composite (.prime (.palette 4 5 [130, 159, 235, 703] [3392662057]) .ratio))))))) .size) (.composite (.composite (.prime (.exponent 6 (.prime (.palette 4 5 [129, 161, 244, 818] [1069146073]) (.composite (.composite (.prime (.palette 4 5 [126, 153, 223, 632] [4997307559]) .ratio)))) .size) (.prime (.exponent 6 (.composite (.composite (.prime (.palette 4 5 [125, 152, 219, 611] [3910235201]) .ratio))) .size) .ratio)))))))))) .size) (.prime (.exponent 5 (.palette 4 5 [99, 115, 140, 187, 329, 1624] []) .size) (.composite (.prime (.exponent 5 (.composite (.composite (.prime (.exponent 6 (.composite (.composite (.prime (.palette 4 5 [129, 167, 264, 983] [1275261863]) (.prime (.palette 4 5 [128, 160, 240, 795] [1536515137]) .ratio)))) .size) (.composite (.composite (.prime (.exponent 6 (.prime (.palette 4 5 [125, 154, 228, 714] [4374383119]) .ratio) .size) .ratio)))))) .size) (.composite (.composite (.prime (.exponent 5 (.composite (.composite (.prime (.exponent 6 .ratio .size) .ratio))) .size) .ratio)))))))))))) (.exponent 4 (.prime (.exponent 5 (.composite (.composite (.prime (.palette 4 5 [66, 74, 89, 123, 287] [2084511905]) (.composite (.prime (.palette 4 5 [64, 71, 82, 103, 180] [1611779005]) (.prime (.exponent 6 (.palette 4 5 [64, 69, 75, 85, 121] []) .size) (.composite (.prime (.palette 4 5 [63, 65, 68, 72, 77] [2110956235]) .size)))))))) .size) (.composite (.composite (.prime (.exponent 5 (.palette 4 5 [58, 62, 68, 77, 94, 150] []) .size) (.composite (.prime (.exponent 5 (.prime (.palette 4 5 [60, 64, 69, 74, 91] [2654846665]) .size) .size) .size)))))) .size)) (.prime (.exponent 4 (.composite (.composite (.prime (.exponent 5 (.palette 4 5 [100, 120, 156, 233, 491, 4093] []) (.exponent 5 (.composite (.prime (.palette 4 5 [58, 63, 70, 80, 110] [2900953453]) (.prime (.palette 4 5 [58, 61, 64, 67, 74] [3263894495]) .size))) .size)) (.composite (.prime (.exponent 5 (.prime (.exponent 6 (.palette 4 5 [117, 147, 207, 389, 2482] []) .size) (.composite (.prime (.exponent 6 (.composite (.composite (.prime (.palette 4 5 [140, 186, 326, 1593] [1689693919]) (.composite (.composite (.prime (.palette 4 5 [136, 178, 290, 1189] [3077590225]) (.prime (.palette 4 5 [135, 170, 264, 961] [1719526535]) (.composite (.composite (.prime (.palette 4 5 [132, 162, 242, 742] [3702084089]) .ratio)))))))))) .size) (.composite (.composite (.prime (.exponent 6 (.composite (.composite (.prime (.palette 4 5 [132, 171, 273, 1054] [2548318915]) (.prime (.palette 4 5 [131, 164, 249, 852] [5576236229]) (.composite (.composite (.prime (.palette 4 5 [128, 156, 228, 658] [1643138747]) .ratio))))))) .size) (.composite (.composite (.prime (.exponent 6 (.prime (.palette 4 5 [127, 158, 236, 765] [3796038347]) .ratio) .size) .ratio))))))))) .size) (.prime (.exponent 5 (.palette 4 5 [98, 114, 138, 183, 319, 1519] []) .size) (.composite (.prime (.exponent 5 (.composite (.composite (.prime (.exponent 6 (.composite (.composite (.prime (.palette 4 5 [127, 163, 255, 920] [1471285429]) (.prime (.palette 4 5 [126, 156, 233, 743] [668751107]) .ratio)))) .size) (.composite (.composite (.prime (.exponent 6 .ratio .size) .ratio)))))) .size) .ratio)))))))) (.exponent 4 (.composite (.composite (.prime (.exponent 5 (.palette 4 5 [56, 60, 66, 74, 88, 132] []) .size) (.composite (.prime (.exponent 5 (.prime (.palette 4 5 [59, 62, 66, 69, 80] [1337158705]) .size) .size) .size))))) .size)) (.composite (.composite (.prime (.exponent 4 (.palette 4 5 [85, 96, 113, 141, 195, 356, 2080] []) .size) (.composite (.prime (.exponent 4 (.prime (.exponent 5 (.palette 4 5 [94, 107, 129, 167, 277, 1148] []) .size) .ratio) .size) .ratio))))))))) (.exponent 3 (.composite (.composite (.prime (.exponent 4 (.prime (.exponent 5 (.composite (.composite (.prime (.palette 4 5 [69, 78, 96, 138, 362] [28522187]) (.composite (.prime (.exponent 6 (.palette 4 5 [67, 76, 89, 115, 227] [10971086719]) .size) (.prime (.exponent 6 (.palette 4 5 [67, 73, 81, 96, 152] []) .size) (.composite (.prime (.palette 4 5 [65, 69, 73, 81, 97] [805693657]) .size)))))))) .size) (.composite (.composite (.prime (.exponent 5 (.palette 4 5 [60, 65, 72, 84, 105, 190] []) .size) (.composite (.prime (.exponent 5 (.prime (.palette 4 5 [63, 68, 74, 83, 115] [1542147643]) (.composite (.prime (.palette 4 5 [62, 65, 67, 70, 74] [333946007]) .size))) .size) .size)))))) .size) (.prime (.exponent 4 (.composite (.composite (.prime (.exponent 5 (.palette 4 5 [59, 64, 71, 82, 102, 177] []) .size) (.composite (.prime (.exponent 5 (.prime (.palette 4 5 [62, 67, 72, 81, 107] [1121041577]) .size) .size) .size))))) .size) (.composite (.composite (.prime (.exponent 4 (.palette 4 5 [54, 57, 60, 64, 68, 74, 90] []) .size) .size))))))) .size)) (.composite (.composite (.prime (.exponent 3 (.prime (.exponent 4 (.composite (.composite (.prime (.exponent 5 (.palette 4 5 [97, 115, 147, 216, 437, 3246] []) (.exponent 5 (.composite (.prime (.palette 4 5 [56, 59, 64, 71, 87] [116856199]) .size)) .size)) (.composite (.prime (.exponent 5 (.prime (.exponent 6 (.palette 4 5 [112, 139, 192, 346, 1969] []) .size) (.composite (.prime (.exponent 6 (.composite (.composite (.prime (.palette 4 5 [132, 172, 290, 1263] [370500061]) (.composite (.composite (.prime (.palette 4 5 [128, 164, 258, 943] [766080307]) .ratio)))))) .size) (.composite (.composite (.prime (.exponent 6 (.composite (.composite (.prime (.palette 4 5 [124, 158, 243, 836] [3558120073]) .ratio))) .size) .ratio)))))) .size) (.prime (.exponent 5 (.palette 4 5 [94, 109, 130, 170, 284, 1205] []) .size) .ratio)))))) (.exponent 4 (.composite (.composite (.prime (.exponent 5 (.palette 4 5 [54, 58, 62, 68, 78, 104] []) .size) .size))) .size)) (.composite (.composite (.prime (.exponent 4 (.palette 4 5 [82, 92, 108, 133, 181, 317, 1649] []) .size) (.composite (.prime (.exponent 4 (.prime (.exponent 5 .ratio .size) .ratio) .size) .ratio)))))) (.exponent 3 (.prime (.exponent 4 (.composite (.composite (.prime (.exponent 5 (.palette 4 5 [55, 58, 63, 70, 81, 111] []) .size) (.composite (.prime (.exponent 5 (.palette 4 5 [54, 57, 59, 62, 64, 67] [625712891]) .size) .size))))) .size) .size) .size)) (.prime (.exponent 3 (.composite (.composite (.prime (.exponent 4 (.palette 4 5 [81, 91, 106, 130, 177, 306, 1543] []) .size) .ratio))) .size) .ratio)))))) (.exponent 2 (.composite (.prime (.exponent 3 (.composite (.composite (.prime (.exponent 4 (.prime (.exponent 5 (.composite (.composite (.prime (.exponent 6 (.palette 4 5 [71, 82, 102, 152, 438] []) .size) (.composite (.prime (.exponent 6 (.palette 4 5 [70, 79, 95, 127, 274] [42600865043]) .size) (.prime (.exponent 6 (.palette 4 5 [69, 77, 87, 106, 184] []) .size) (.composite (.prime (.palette 4 5 [68, 73, 78, 89, 118] [97600229]) (.composite (.composite (.prime (.palette 4 5 [66, 69, 72, 74, 78] [168382271]) .size))))))))))) .size) (.composite (.composite (.prime (.exponent 5 (.palette 4 5 [62, 68, 76, 89, 116, 230] []) .size) (.composite (.prime (.exponent 5 (.prime (.exponent 6 (.palette 4 5 [66, 71, 79, 92, 139] []) .size) (.composite (.prime (.palette 4 5 [64, 68, 71, 77, 89] [1332156739]) .size))) .size) (.prime (.exponent 5 (.palette 4 5 [60, 64, 67, 70, 75, 85] []) .size) .size))))))) .size) (.prime (.exponent 4 (.composite (.composite (.prime (.exponent 5 (.palette 4 5 [61, 67, 75, 87, 112, 215] []) .size) (.composite (.prime (.exponent 5 (.prime (.palette 4 5 [65, 70, 77, 89, 130] [1713350389]) (.composite (.prime (.exponent 6 (.palette 4 5 [63, 67, 69, 74, 83] [61683347081]) .size) .size))) .size) (.prime (.exponent 5 (.palette 4 5 [60, 63, 66, 68, 73, 79] []) .size) .size)))))) .size) (.composite (.composite (.prime (.exponent 4 (.palette 4 5 [56, 59, 62, 67, 73, 81, 109] []) .size) .size))))))) .size) (.composite (.composite (.prime (.exponent 3 (.prime (.exponent 4 (.composite (.composite (.prime (.exponent 5 (.palette 4 5 [59, 64, 70, 81, 100, 170] []) .size) (.composite (.prime (.exponent 5 (.prime (.palette 4 5 [62, 66, 71, 79, 103] [1899749023]) .size) .size) .size))))) .size) (.composite (.composite (.prime (.exponent 4 (.palette 4 5 [54, 56, 60, 63, 67, 72, 86] []) .size) .size)))) .size) (.prime (.exponent 3 (.composite (.composite (.prime (.exponent 4 (.palette 4 5 [53, 56, 59, 62, 66, 70, 81] []) .size) .size))) .size) .size)))))) .size)) _ (by decide) (by decide) (by decide)

theorem node_11_1_19 : (⟨[⟨3,2,true⟩, ⟨11,1,true⟩, ⟨19,1,false⟩],21,9⟩ : Box).ClosedBelow (10^21) :=
  sound (cuts := [(⟨[⟨3,2,true⟩, ⟨11,1,true⟩, ⟨19,1,true⟩],21,9⟩ : Box), (⟨[⟨3,2,true⟩, ⟨11,1,true⟩, ⟨19,2,false⟩],21,9⟩ : Box)]) (List.forall_mem_cons.mpr ⟨node_11_1_19_1,(List.forall_mem_cons.mpr ⟨node_11_1_19_2,(by simp)⟩)⟩) (.exponent 2 (.cut 0) (.cut 1)) _ (by decide) (by decide) (by decide)

theorem node_11_1_21 : (⟨[⟨3,2,true⟩, ⟨11,1,true⟩],21,10⟩ : Box).ClosedBelow (10^21) :=
  sound (cuts := []) (by simp) (.composite (.prime (.exponent 2 (.composite (.composite (.prime (.exponent 3 (.prime (.exponent 4 (.composite (.composite (.prime (.exponent 5 (.composite (.prime (.exponent 6 (.prime (.exponent 7 (.palette 4 5 [294, 542, 1733, 50956] []) (.palette 4 5 [114, 154, 264, 1185] [178307429])) (.composite (.prime (.exponent 7 (.palette 4 5 [287, 505, 1480, 35919] [10954232083]) (.exponent 7 (.palette 4 5 [109, 140, 215, 764] []) .size)) (.composite (.composite (.prime (.exponent 7 (.palette 4 5 [279, 468, 1299, 25197] [12672528937]) (.palette 4 5 [103, 124, 178, 475] [227078309])) .ratio)))))) (.exponent 6 (.prime (.palette 4 5 [116, 157, 270, 1242] [11345016607]) (.composite (.prime (.palette 4 5 [113, 146, 231, 876] [12604819163]) (.composite (.composite (.prime (.palette 4 5 [110, 135, 202, 614] [570774017]) .ratio)))))) .size)) (.prime (.exponent 6 (.palette 4 5 [198, 284, 497, 1445, 34249] []) (.exponent 6 (.palette 4 5 [93, 111, 142, 220, 796] [13957552429]) .size)) .ratio))) (.exponent 5 (.composite (.prime (.exponent 6 (.prime (.palette 4 5 [119, 162, 285, 1377] [9390732011]) (.composite (.prime (.palette 4 5 [116, 151, 243, 970] [9344705239]) (.composite (.composite (.prime (.palette 4 5 [113, 140, 213, 681] [2943467701]) .ratio)))))) .size) (.prime (.exponent 6 (.palette 4 5 [96, 115, 149, 237, 925] []) .size) (.composite (.prime (.exponent 6 (.palette 4 5 [94, 109, 134, 199, 594] [10593533039]) .size) .ratio))))) .size)) (.composite (.prime (.exponent 5 (.prime (.exponent 6 (.palette 4 5 [194, 277, 480, 1373, 30907] []) (.exponent 6 (.palette 4 5 [91, 108, 137, 209, 718] [13222757273]) .size)) .ratio) (.exponent 5 (.prime (.exponent 6 (.palette 4 5 [92, 109, 139, 214, 753] []) .size) .ratio) .size)) .ratio))))) (.exponent 4 (.composite (.composite (.prime (.exponent 5 (.composite (.prime (.exponent 6 (.prime (.palette 4 5 [124, 172, 311, 1643] [4819814057]) (.composite (.prime (.palette 4 5 [121, 160, 265, 1158] [9880308493]) (.composite (.composite (.prime (.palette 4 5 [118, 149, 233, 812] [2604277687]) .ratio)))))) .size) (.prime (.exponent 6 (.palette 4 5 [99, 120, 158, 259, 1104] []) .size) (.composite (.prime (.exponent 6 (.palette 4 5 [98, 114, 142, 217, 709] [10932340373]) .size) .ratio))))) .size) (.composite (.prime (.exponent 5 (.prime (.exponent 6 (.palette 4 5 [97, 117, 153, 246, 997] []) .size) .ratio) .size) .ratio))))) .size)) (.composite (.composite (.prime (.exponent 4 (.composite (.prime (.exponent 5 (.prime (.exponent 6 (.palette 4 5 [187, 265, 453, 1256, 25895] []) (.exponent 6 (.composite (.prime (.palette 4 5 [103, 129, 191, 602] [18087953077]) .ratio)) .size)) .ratio) (.exponent 5 (.prime (.exponent 6 (.palette 4 5 [89, 104, 131, 196, 631] []) .size) .ratio) .size)) .ratio)) (.exponent 4 (.composite (.prime (.exponent 5 (.prime (.exponent 6 (.palette 4 5 [91, 107, 136, 206, 699] []) .size) .ratio) .size) .ratio)) .size)) .ratio)))) (.exponent 3 (.prime (.exponent 4 (.composite (.composite (.prime (.exponent 5 (.composite (.prime (.exponent 6 (.prime (.palette 4 5 [126, 176, 321, 1757] [5363781667]) (.composite (.prime (.palette 4 5 [123, 164, 274, 1238] [1954328303]) (.composite (.composite (.prime (.exponent 7 (.palette 4 5 [120, 152, 241, 868] [157456290941]) .size) .ratio)))))) .size) (.prime (.exponent 6 (.palette 4 5 [101, 122, 161, 268, 1181] []) .size) (.composite (.prime (.exponent 6 (.composite (.composite (.prime (.palette 4 5 [116, 145, 225, 757] [6300252683]) .ratio))) .size) .ratio))))) .size) (.composite (.prime (.exponent 5 (.prime (.exponent 6 (.palette 4 5 [99, 119, 156, 254, 1065] []) .size) .ratio) .size) .ratio))))) .size) (.composite (.composite (.prime (.exponent 4 (.composite (.prime (.exponent 5 (.prime (.exponent 6 (.palette 4 5 [95, 114, 147, 233, 892] []) .size) .ratio) .size) .ratio)) .size) .ratio)))) .size)) (.prime (.exponent 3 (.composite (.composite (.prime (.exponent 4 (.composite (.prime (.exponent 5 .ratio (.exponent 5 .ratio .size)) .ratio)) (.exponent 4 (.composite (.prime (.exponent 5 (.prime (.exponent 6 .ratio .size) .ratio) .size) .ratio)) .size)) .ratio))) (.exponent 3 (.composite (.composite (.prime (.exponent 4 (.composite (.prime (.exponent 5 (.prime (.exponent 6 .ratio .size) .ratio) .size) .ratio)) .size) .ratio))) .size)) .ratio)))) (.exponent 2 (.composite (.composite (.prime (.exponent 3 (.prime (.exponent 4 (.composite (.composite (.prime (.exponent 5 (.composite (.prime (.exponent 6 (.prime (.exponent 7 (.palette 4 5 [134, 190, 361, 2215] []) .size) (.composite (.prime (.palette 4 5 [131, 177, 308, 1561] [6695907941]) (.composite (.composite (.prime (.palette 4 5 [127, 164, 270, 1095] [3166887359]) .ratio)))))) .size) (.prime (.exponent 6 (.palette 4 5 [105, 129, 174, 301, 1489] []) .size) (.composite (.prime (.exponent 6 (.composite (.composite (.prime (.palette 4 5 [123, 157, 253, 955] [6980998937]) .ratio))) .size) .ratio))))) .size) (.composite (.prime (.exponent 5 (.prime (.exponent 6 (.palette 4 5 [103, 126, 169, 286, 1343] []) .size) .ratio) .size) .ratio))))) (.exponent 4 (.composite (.composite (.prime (.exponent 5 (.composite (.prime (.palette 4 5 [53, 56, 60, 64, 71] [2800268437]) .size)) .size) .size))) .size)) (.composite (.composite (.prime (.exponent 4 (.composite (.prime (.exponent 5 (.prime (.exponent 6 (.palette 4 5 [100, 121, 159, 262, 1125] []) .size) .ratio) .size) .ratio)) .size) .ratio)))) (.exponent 3 (.prime (.exponent 4 (.composite (.composite (.prime (.exponent 5 (.composite (.prime (.palette 4 5 [54, 57, 62, 67, 76] [2297816557, 6893449671]) .size)) .size) .size))) .size) .size) .size)) (.prime (.exponent 3 (.composite (.composite (.prime (.exponent 4 (.composite (.prime (.exponent 5 (.prime (.exponent 6 (.palette 4 5 [98, 119, 155, 253, 1053] []) .size) .ratio) .size) .ratio)) .size) .ratio))) .size) .ratio)))) (.exponent 2 (.composite (.composite (.prime (.exponent 3 (.prime (.exponent 4 (.composite (.composite (.prime (.exponent 5 (.composite (.prime (.palette 4 5 [57, 61, 67, 75, 96] [3167268269]) .size)) .size) .size))) .size) .size) .size) .size))) .size))) .ratio)) _ (by decide) (by decide) (by decide)

theorem node_11_1 : (⟨[⟨3,2,true⟩, ⟨11,1,true⟩],13,10⟩ : Box).ClosedBelow (10^21) :=
  sound (cuts := [(⟨[⟨3,2,true⟩, ⟨11,1,true⟩, ⟨13,1,false⟩],15,9⟩ : Box), (⟨[⟨3,2,true⟩, ⟨11,1,true⟩, ⟨17,1,false⟩],19,9⟩ : Box), (⟨[⟨3,2,true⟩, ⟨11,1,true⟩, ⟨19,1,false⟩],21,9⟩ : Box), (⟨[⟨3,2,true⟩, ⟨11,1,true⟩],21,10⟩ : Box)]) (List.forall_mem_cons.mpr ⟨node_11_1_13,(List.forall_mem_cons.mpr ⟨node_11_1_17,(List.forall_mem_cons.mpr ⟨node_11_1_19,(List.forall_mem_cons.mpr ⟨node_11_1_21,(by simp)⟩)⟩)⟩)⟩) (.prime (.cut 0) (.composite (.prime (.cut 1) (.prime (.cut 2) (.cut 3))))) _ (by decide) (by decide) (by decide)

theorem node_11_all : (⟨[⟨3,2,true⟩],11,11⟩ : Box).ClosedBelow (10^21) :=
  sound (cuts := [(⟨[⟨3,2,true⟩, ⟨11,1,true⟩],13,10⟩ : Box), (⟨[⟨3,2,true⟩, ⟨11,2,false⟩],13,10⟩ : Box)]) (List.forall_mem_cons.mpr ⟨node_11_1,(List.forall_mem_cons.mpr ⟨node_11_2,(by simp)⟩)⟩) (.prime (.exponent 1 (.cut 0) (.cut 1)) (.prime (.exponent 1 (.composite (.prime (.exponent 2 (.prime (.palette 4 5 [112, 141, 184, 263, 431, 944, 4429, 417418] []) (.composite (.prime (.palette 4 5 [110, 133, 170, 230, 355, 719, 2816, 149640] []) (.composite (.composite (.prime (.palette 4 5 [107, 127, 157, 205, 304, 567, 1855, 58334] []) (.prime (.palette 4 5 [106, 123, 148, 190, 269, 463, 1300, 27732] []) .ratio))))))) (.exponent 2 (.prime (.palette 4 5 [79, 94, 115, 149, 212, 367, 1074, 24554] []) (.composite (.prime (.palette 4 5 [77, 89, 106, 131, 175, 279, 683, 8802] []) (.composite (.composite (.prime (.palette 4 5 [75, 85, 98, 116, 149, 220, 449, 3431] []) (.prime (.palette 4 5 [74, 82, 92, 107, 132, 180, 315, 1631] []) .ratio))))))) (.exponent 2 (.prime (.palette 4 5 [55, 63, 71, 84, 104, 142, 260, 1444] []) (.composite (.prime (.palette 4 5 [54, 59, 66, 74, 86, 108, 165, 517] []) (.composite (.composite (.prime (.palette 4 5 [52, 56, 61, 66, 73, 85, 109, 201] []) (.prime (.palette 4 5 [52, 54, 57, 61, 65, 70, 76, 95] []) .size))))))) (.exponent 2 (.prime (.palette 4 5 [39, 42, 44, 48, 51, 55, 63, 84] []) .size) .size)))) (.prime (.exponent 2 (.composite (.prime (.palette 4 5 [108, 131, 167, 225, 346, 693, 2663, 133889] []) (.composite (.composite (.prime (.palette 4 5 [105, 125, 154, 201, 295, 546, 1754, 52194] []) .ratio))))) (.exponent 2 (.composite (.prime (.palette 4 5 [75, 86, 102, 125, 165, 259, 611, 7046] []) (.composite (.composite (.prime (.palette 4 5 [73, 82, 94, 111, 141, 204, 402, 2747] []) (.prime (.exponent 3 .ratio .size) .ratio)))))) (.exponent 2 (.composite (.prime (.palette 4 5 [52, 56, 62, 69, 79, 97, 140, 370] []) (.composite (.composite (.prime (.palette 4 5 [50, 54, 57, 61, 67, 76, 92, 144] []) (.prime (.exponent 3 .ratio .size) .size)))))) .size))) (.composite (.prime (.exponent 2 (.composite (.composite (.prime (.palette 4 5 [103, 122, 149, 193, 282, 512, 1594, 43116] []) .ratio))) (.exponent 2 (.composite (.composite (.prime (.palette 4 5 [69, 78, 88, 103, 128, 180, 332, 1874] []) .ratio))) (.exponent 2 (.composite (.composite (.prime (.palette 4 5 [47, 50, 52, 55, 58, 63, 69, 81] []) .size))) .size))) .ratio))))) (.exponent 1 (.composite (.prime (.exponent 2 (.prime (.palette 4 5 [81, 98, 120, 157, 227, 401, 1228, 32109] []) (.composite (.prime (.palette 4 5 [80, 92, 110, 138, 187, 306, 781, 11510] []) (.composite (.composite (.prime (.palette 4 5 [77, 88, 102, 123, 160, 241, 514, 4487] []) (.prime (.palette 4 5 [77, 85, 96, 113, 142, 197, 360, 2133] []) .ratio))))))) (.exponent 2 (.prime (.palette 4 5 [57, 65, 75, 89, 111, 156, 297, 1888] []) (.composite (.prime (.palette 4 5 [56, 61, 69, 78, 92, 119, 189, 677] []) (.composite (.composite (.prime (.palette 4 5 [54, 59, 63, 69, 78, 93, 124, 263] []) (.prime (.palette 4 5 [54, 57, 60, 64, 69, 76, 87, 125] []) .size))))))) (.exponent 2 (.prime (.palette 4 5 [40, 43, 46, 50, 55, 60, 72, 111] []) .size) .size))) (.prime (.exponent 2 (.composite (.prime (.palette 4 5 [78, 91, 108, 135, 182, 294, 738, 10299] []) (.composite (.composite (.prime (.palette 4 5 [76, 87, 100, 120, 155, 232, 486, 4014] []) (.prime (.exponent 3 (.composite (.composite (.prime (.palette 5 5 [84, 95, 111, 138, 190, 341, 1908] []) .ratio))) .size) .ratio)))))) (.exponent 2 (.composite (.prime (.palette 4 5 [54, 59, 66, 75, 87, 110, 169, 542] []) (.composite (.composite (.prime (.palette 4 5 [53, 57, 61, 66, 74, 87, 111, 211] []) (.prime (.palette 4 5 [52, 55, 58, 61, 66, 71, 78, 100] []) .size)))))) .size)) (.composite (.prime (.exponent 2 (.composite (.composite (.prime (.palette 4 5 [74, 84, 97, 115, 148, 218, 442, 3316] []) .ratio))) (.exponent 2 (.composite (.composite (.prime (.palette 4 5 [50, 54, 57, 61, 67, 76, 92, 144] []) .ratio))) .size)) .ratio))))) (.composite (.prime (.exponent 1 (.exponent 2 (.prime (.palette 4 5 [59, 68, 78, 94, 119, 170, 340, 2469] []) (.composite (.prime (.palette 4 5 [58, 64, 72, 82, 98, 130, 216, 885] []) (.composite (.composite (.prime (.palette 4 5 [56, 61, 66, 73, 84, 102, 142, 345] []) (.prime (.palette 4 5 [55, 59, 63, 68, 74, 83, 100, 164] []) .ratio))))))) (.exponent 2 (.prime (.palette 4 5 [41, 45, 48, 53, 58, 66, 82, 145] []) .size) .size)) (.exponent 1 (.exponent 2 (.prime (.palette 4 5 [43, 47, 51, 56, 62, 72, 94, 189] []) (.composite (.prime (.palette 4 5 [42, 44, 47, 49, 51, 55, 60, 68] []) .size))) .size) .size)) (.prime (.exponent 1 (.exponent 2 (.composite (.prime (.palette 4 5 [57, 63, 71, 80, 95, 125, 204, 792] []) (.composite (.composite (.prime (.palette 4 5 [55, 60, 65, 72, 82, 98, 134, 308] []) (.prime (.exponent 3 (.composite (.composite (.prime (.palette 5 5 [58, 61, 66, 72, 80, 94, 146] []) .ratio))) .size) .size)))))) .size) (.exponent 1 (.exponent 2 (.composite (.prime (.palette 4 5 [41, 43, 46, 48, 50, 53, 56, 60] []) .size)) .size) .size)) (.composite (.prime (.exponent 1 (.exponent 2 (.composite (.composite (.prime (.palette 4 5 [54, 58, 63, 69, 78, 92, 122, 255] []) .ratio))) .size) .size) .ratio))))))) (.composite (.prime (.exponent 1 (.prime (.exponent 2 (.composite (.prime (.palette 4 5 [105, 126, 159, 214, 323, 634, 2329, 102385] []) (.composite (.composite (.prime (.exponent 3 .ratio (.palette 4 5 [67, 74, 84, 97, 119, 162, 284, 1376] [])) .ratio))))) (.exponent 2 (.composite (.prime (.palette 4 5 [72, 83, 97, 118, 155, 237, 534, 5388] []) (.composite (.composite (.prime (.palette 4 5 [70, 79, 90, 105, 132, 187, 352, 2100] []) .ratio))))) (.exponent 2 (.composite (.prime (.palette 4 5 [50, 54, 59, 65, 74, 89, 122, 283] []) (.composite (.composite (.prime (.palette 4 5 [48, 52, 55, 58, 63, 70, 80, 110] []) .size))))) .size))) .ratio) (.exponent 1 (.prime (.exponent 2 (.composite (.prime (.exponent 3 (.composite (.composite (.prime (.exponent 4 (.palette 4 5 [84, 99, 121, 159, 246, 564, 6022] []) (.exponent 4 (.prime (.exponent 5 (.composite (.composite (.prime (.palette 4 5 [61, 68, 80, 104, 207] [7156645403]) (.composite (.prime (.palette 4 5 [60, 66, 74, 87, 130] [5807291791]) (.prime (.palette 4 5 [60, 63, 68, 73, 87] [5744138037]) .size)))))) .size) (.composite (.composite (.prime (.exponent 5 (.palette 4 5 [55, 58, 63, 69, 80, 109] []) .size) .size)))) .size)) (.prime (.exponent 4 (.composite (.composite (.prime (.exponent 5 (.palette 4 5 [95, 113, 144, 209, 417, 2960] []) (.exponent 5 (.palette 4 5 [52, 55, 58, 63, 68, 80] []) .size)) .ratio))) (.exponent 4 (.palette 4 5 [51, 53, 57, 61, 66, 75, 95] []) .size)) .ratio)))) (.exponent 3 (.composite (.composite (.prime (.exponent 4 (.prime (.exponent 5 (.composite (.composite (.prime (.palette 4 5 [64, 72, 86, 117, 261] [3658026569]) (.composite (.prime (.palette 4 5 [63, 70, 80, 98, 164] [5884977733]) (.prime (.palette 4 5 [62, 67, 73, 82, 110] [6596719271]) .size)))))) .size) (.composite (.composite (.prime (.exponent 5 (.palette 4 5 [57, 61, 67, 75, 90, 137] []) .size) (.composite (.prime (.exponent 5 (.palette 4 5 [56, 59, 63, 66, 71, 83] []) .size) .size)))))) .size) (.prime (.exponent 4 (.composite (.composite (.prime (.exponent 5 (.palette 6 5 [56, 60, 65, 73, 87, 128] []) .size) .ratio))) .size) .size)))) .size)) (.composite (.composite (.prime (.exponent 3 (.prime (.exponent 4 (.composite (.composite (.prime (.exponent 5 (.palette 4 5 [92, 108, 136, 194, 372, 2347] []) (.exponent 5 (.palette 4 5 [50, 52, 55, 58, 61, 63] []) .size)) .ratio))) (.exponent 4 (.palette 4 5 [49, 51, 54, 57, 61, 66, 75] []) .size)) .ratio) (.exponent 3 (.prime (.exponent 4 (.composite (.composite (.prime (.exponent 5 (.palette 4 5 [52, 55, 58, 63, 69, 80] []) .size) .size))) .size) .size) .size)) .ratio))))) (.exponent 2 (.composite (.prime (.exponent 3 (.palette 4 5 [51, 55, 60, 67, 76, 92, 129, 316] []) .size) (.composite (.composite (.prime (.exponent 3 (.palette 4 5 [49, 53, 56, 60, 65, 72, 85, 123] []) .size) .size))))) .size)) .ratio) (.prime (.exponent 1 (.exponent 2 (.composite (.prime (.palette 4 5 [51, 56, 62, 68, 78, 95, 137, 354] []) (.composite (.composite (.prime (.palette 4 5 [50, 53, 57, 61, 67, 75, 90, 138] []) .size))))) .size) .size) .ratio))) .ratio)))) _ (by decide) (by decide) (by decide)

theorem node_root (cut_7 : (⟨[⟨3,2,true⟩, ⟨7,1,false⟩],9,10⟩ : Box).ClosedBelow (10^21)) : (⟨[⟨3,2,true⟩],5,11⟩ : Box).ClosedBelow (10^21) :=
  sound (cuts := [(⟨[⟨3,2,true⟩, ⟨5,1,true⟩],7,10⟩ : Box), (⟨[⟨3,2,true⟩, ⟨5,2,false⟩],7,10⟩ : Box), (⟨[⟨3,2,true⟩, ⟨7,1,false⟩],9,10⟩ : Box), (⟨[⟨3,2,true⟩],11,11⟩ : Box)]) (List.forall_mem_cons.mpr ⟨node_5_1,(List.forall_mem_cons.mpr ⟨node_5_2,(List.forall_mem_cons.mpr ⟨cut_7,(List.forall_mem_cons.mpr ⟨node_11_all,(by simp)⟩)⟩)⟩)⟩) (.prime (.exponent 1 (.cut 0) (.cut 1)) (.prime (.cut 2) (.composite (.cut 3)))) _ (by decide) (by decide) (by decide)
end RankTwelveCertificate

theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro cut_7
  apply (RankTwelveExport.closed_iff ([(3,2,true)],5,11)).mpr
  exact RankTwelveCertificate.node_root ((RankTwelveExport.closed_iff ([(3,2,true),(7,1,false)],9,10)).mp cut_7)
