import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H3_R2_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1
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

theorem node_1 : (⟨[⟨3,3,true⟩, ⟨11,1,true⟩, ⟨13,2,false⟩, ⟨23,1,false⟩, ⟨37,1,false⟩],39,3⟩ : Box).ClosedBelow (10^21) :=
  sound (cuts := []) (by simp) (.exponent 2 (.exponent 3 (.exponent 4 (.composite (.prime (.palette 3 5 [755651, 13279293618] []) .ratio)) (.palette 3 5 [8585, 124228, 358899827] [])) (.exponent 3 (.exponent 4 (.composite (.prime (.exponent 5 (.palette 3 5 [157564, 577360592] []) (.exponent 5 (.palette 3 5 [24607, 14081965] [144835977339]) (.palette 3 5 [3843, 343462] [35937219]))) (.prime (.exponent 5 (.palette 3 5 [153856, 503654984] []) (.exponent 5 (.palette 3 5 [23462, 11712906] []) (.palette 3 5 [3578, 272393] [99905257]))) .ratio))) (.exponent 4 (.palette 3 5 [3018, 25903, 15604340] []) (.exponent 4 (.palette 3 5 [905, 4258, 421738] [6159176451]) (.exponent 4 (.palette 3 5 [271, 700, 11398] []) (.palette 3 5 [81, 115, 308] [73579]))))) (.exponent 3 (.palette 3 5 [3537, 32854, 25102634] []) (.exponent 3 (.exponent 4 (.palette 3 5 [1243, 6850, 1091418] [7934521691]) (.palette 3 5 [373, 1126, 29497] [1140520703])) (.exponent 3 (.palette 3 5 [437, 1428, 47452] []) (.exponent 3 (.palette 3 5 [153, 297, 2063] [182114829259]) (.exponent 3 (.palette 3 5 [54, 62, 89] []) .size))))))) (.exponent 2 (.exponent 3 (.exponent 4 (.composite (.prime (.exponent 5 (.palette 3 5 [209580, 1021484124] []) (.exponent 5 (.palette 3 5 [32730, 24914246] [42875149729]) (.exponent 5 (.palette 3 5 [5111, 607664] []) (.palette 3 5 [798, 14821] [23061009])))) (.prime (.exponent 5 .ratio (.exponent 5 (.palette 3 5 [31208, 20722834] []) (.exponent 5 (.palette 3 5 [4759, 481926] []) (.palette 3 5 [725, 11207] [48971649])))) .ratio))) (.exponent 4 (.palette 3 5 [3651, 34454, 27607679] []) (.exponent 4 (.palette 3 5 [1095, 5664, 746153] [65584672921]) (.exponent 4 (.palette 3 5 [328, 931, 20166] []) (.palette 3 5 [98, 153, 545] [1023809]))))) (.exponent 3 (.exponent 4 (.composite (.prime (.exponent 5 (.palette 3 5 [43700, 44412353] [34202470943]) (.palette 3 5 [6824, 1083228] [2359924141, 3078706823])) (.prime (.exponent 5 (.palette 3 5 [42672, 38742691] []) (.palette 3 5 [6507, 900992] [3943709029, 3828995887])) .ratio))) (.exponent 4 (.palette 3 5 [1283, 7184, 1200333] [10569854699]) (.exponent 4 (.palette 3 5 [385, 1181, 32441] [3640173264709, 5439059922127]) (.palette 3 5 [115, 194, 876] [58154657, 69172771])))) (.exponent 3 (.exponent 4 (.palette 3 5 [1504, 9112, 1930971] [23848642081]) (.exponent 4 (.palette 3 5 [451, 1498, 52188] []) (.palette 3 5 [135, 246, 1410] [613015049]))) (.exponent 3 (.palette 3 5 [528, 1900, 83955] [38001730349, 2597962247]) (.exponent 3 (.palette 3 5 [186, 396, 3650] []) (.exponent 3 (.palette 3 5 [65, 82, 158] [28198846567581, 25662106528343]) .size)))))) (.exponent 2 (.exponent 3 (.exponent 4 (.composite (.prime (.exponent 5 (.palette 3 5 [58127, 78575701] []) (.palette 3 5 [9077, 1916480] [104659173])) (.prime (.exponent 5 .ratio (.palette 3 5 [8655, 1594064] [401597277])) .ratio))) (.exponent 4 (.palette 3 5 [1552, 9556, 2123667] []) (.exponent 4 (.palette 3 5 [465, 1571, 57396] [621919773117]) (.palette 3 5 [139, 258, 1551] [15807801])))) (.exponent 3 (.exponent 4 (.palette 3 5 [1819, 12120, 3416334] [23598875537, 18781092691]) (.palette 3 5 [546, 1992, 92333] [1118747661, 618583303])) (.exponent 3 (.palette 3 5 [639, 2527, 148536] [7171796837]) (.exponent 3 (.palette 3 5 [224, 526, 6458] [329894784753, 265513962179]) (.palette 3 5 [79, 109, 280] [1479191, 1962293]))))) (.exponent 2 (.exponent 3 (.palette 3 5 [2200, 16121, 6044284] []) (.exponent 3 (.palette 3 5 [773, 3361, 262794] [1067917567]) (.exponent 3 (.palette 3 5 [272, 700, 11425] []) (.palette 3 5 [95, 146, 496] [8892463])))) (.exponent 2 (.exponent 3 (.exponent 4 (.palette 3 5 [935, 4471, 464944] [67206094637]) (.palette 3 5 [280, 735, 12566] [2811312361])) (.palette 3 5 [329, 932, 20214] [131291833, 393875499])) (.exponent 2 (.palette 3 5 [398, 1240, 35764] [2247857803, 1305368609]) (.exponent 2 (.palette 3 5 [169, 343, 2751] []) (.exponent 2 (.palette 3 5 [71, 95, 211] []) .size)))))))) _ (by decide) (by decide) (by decide)

theorem node_2 : (⟨[⟨3,3,true⟩, ⟨11,2,true⟩, ⟨13,1,true⟩, ⟨23,1,false⟩, ⟨37,1,false⟩],39,3⟩ : Box).ClosedBelow (10^21) :=
  sound (cuts := []) (by simp) (.exponent 3 (.exponent 4 (.composite (.prime (.exponent 5 (.prime (.exponent 6 (.composite (.prime (.palette 3 5 [] []) (.composite (.composite (.prime (.palette 3 5 [] []) (.composite (.composite (.prime (.palette 3 5 [] []) (.prime (.palette 3 5 [] []) .ratio))))))))) (.exponent 6 (.palette 3 5 [364970014] []) (.palette 3 5 [8487674] [19803233]))) (.composite (.prime (.exponent 6 (.composite (.composite (.prime (.palette 3 5 [] []) (.composite (.composite (.prime (.palette 3 5 [] []) .ratio)))))) (.exponent 6 (.palette 3 5 [305490972] []) (.palette 3 5 [6499807] [10373277]))) .ratio))) (.exponent 5 (.prime (.palette 3 5 [382773430] [18149833979, 15437473777]) (.composite (.prime (.palette 3 5 [350196968] [10794865191, 12878581493]) .ratio))) (.exponent 5 (.palette 3 5 [20036, 9335937] [74123463171]) (.exponent 5 (.palette 3 5 [3129, 227705] [3912060854937, 11736182564811]) (.palette 3 5 [488, 5553] [4172017, 1195091]))))) (.prime (.exponent 5 (.composite (.prime (.palette 3 5 [13690258217] []) .ratio)) (.exponent 5 (.composite (.prime (.palette 3 5 [318378098] [3079285357]) .ratio)) (.exponent 5 (.palette 3 5 [18654, 7404141] []) (.exponent 5 (.palette 3 5 [2844, 172189] [14624602679817, 4248172526491]) (.palette 3 5 [433, 4004] [9340699, 5380177]))))) .ratio))) (.exponent 4 (.composite (.prime (.exponent 5 (.palette 3 5 [135050, 424154341] []) (.exponent 5 (.palette 3 5 [21091, 10345227] [227373841183]) (.palette 3 5 [3293, 252322] [38514183]))) (.prime (.exponent 5 (.palette 3 5 [131872, 370006978] []) (.exponent 5 (.palette 3 5 [20110, 8604813] []) (.palette 3 5 [3066, 200111] [135008789]))) .ratio))) (.exponent 4 (.composite (.prime (.exponent 5 (.palette 3 5 [22202, 11463630] [139929694699]) (.palette 3 5 [3467, 279600] [2020306513, 6060919539])) (.prime (.palette 3 5 [21679, 10000188] [9005825571, 11507761513]) .ratio))) (.exponent 4 (.palette 3 5 [817, 3650, 309827] []) (.exponent 4 (.palette 3 5 [245, 600, 8373] [6474469564891]) (.exponent 4 (.palette 3 5 [73, 98, 226] [670328681203861, 439757997213503]) .size)))))) (.exponent 3 (.exponent 4 (.composite (.prime (.exponent 5 (.prime (.palette 3 5 [682335245] [2009079973, 6027239919]) (.composite (.prime (.palette 3 5 [624264160] [5101541817, 4348766411]) .ratio))) (.exponent 5 (.palette 3 5 [26751, 16642323] [486946544213, 112486409359, 337459228077]) (.palette 3 5 [4177, 405910] [233758893, 701276679, 538707317]))) (.prime (.exponent 5 (.palette 3 5 [167259, 595228618] []) (.exponent 5 (.palette 3 5 [25506, 13842526] [48323342951, 144970028853]) (.palette 3 5 [3889, 321919] [477727799, 650622037, 386743391]))) .ratio))) (.exponent 4 (.composite (.prime (.exponent 5 (.palette 3 5 [28159, 18441493] [68968350721]) (.palette 3 5 [4397, 449792] [7078212107, 1917726961])) (.prime (.palette 3 5 [27497, 16087259] [7170440369, 2194411747]) .ratio))) (.exponent 4 (.palette 3 5 [957, 4629, 498418] [776546321837, 185420839111, 556262517333]) (.exponent 4 (.palette 3 5 [287, 761, 13470] []) (.palette 3 5 [86, 125, 364] [14530213, 2403199, 7209597]))))) (.exponent 3 (.exponent 4 (.composite (.prime (.exponent 5 (.palette 3 5 [35716, 29666749] [79206014339]) (.palette 3 5 [5577, 723579] [5131837593, 3395295179])) (.prime (.exponent 5 (.palette 3 5 [34876, 25879505] []) (.palette 3 5 [5318, 601848] [145196017, 435588051])) .ratio))) (.exponent 4 (.palette 3 5 [1122, 5871, 801804] [3020490527]) (.palette 3 5 [336, 965, 21670] [75576657, 68832371]))) (.exponent 3 (.palette 3 5 [1315, 7447, 1289858] [3065483357, 9196450071, 5799406933]) (.exponent 3 (.palette 3 5 [462, 1552, 56080] []) (.exponent 3 (.palette 3 5 [162, 323, 2438] [1807492327373, 5422476982119, 4740549163717]) (.exponent 3 (.palette 3 5 [57, 67, 106] [25628289976713, 32698489750939]) .size))))))) _ (by decide) (by decide) (by decide)

theorem node_3 : (⟨[⟨3,3,true⟩, ⟨11,3,true⟩, ⟨13,1,false⟩, ⟨23,1,false⟩, ⟨37,1,false⟩],39,3⟩ : Box).ClosedBelow (10^21) :=
  sound (cuts := []) (by simp) (.exponent 2 (.exponent 3 (.exponent 4 (.composite (.prime (.exponent 5 (.palette 3 5 [247685, 1426700967] []) (.exponent 5 (.palette 3 5 [38681, 34797584] [67679576401]) (.exponent 5 (.palette 3 5 [6041, 848721] []) (.palette 3 5 [943, 20700] [21432001])))) (.prime (.exponent 5 (.palette 3 5 [241856, 1244568928] []) (.exponent 5 (.palette 3 5 [36882, 28943463] []) (.exponent 5 (.palette 3 5 [5624, 673103] []) (.palette 3 5 [857, 15653] [35076401])))) .ratio))) (.exponent 4 (.palette 3 5 [4081, 40719, 38559485] []) (.exponent 4 (.palette 3 5 [1224, 6694, 1042148] [8664800969]) (.exponent 4 (.palette 3 5 [367, 1100, 28166] []) (.exponent 4 (.palette 3 5 [110, 180, 761] []) .size))))) (.exponent 3 (.exponent 4 (.composite (.prime (.exponent 5 (.palette 3 5 [51646, 62030476] [18910592367]) (.palette 3 5 [8065, 1512938] [1904569629, 2842355927])) (.prime (.exponent 5 (.palette 3 5 [50430, 54111692] []) (.palette 3 5 [7690, 1258411] [757838421, 2273515263])) .ratio))) (.exponent 4 (.palette 3 5 [1435, 8490, 1676499] [22012847611]) (.exponent 4 (.palette 3 5 [430, 1395, 45310] [1646638091701, 1006160719903]) (.palette 3 5 [129, 229, 1224] [30436753, 15748339])))) (.exponent 3 (.exponent 4 (.palette 3 5 [1681, 10768, 2696977] [21464889809]) (.exponent 4 (.palette 3 5 [504, 1770, 72891] []) (.palette 3 5 [151, 291, 1970] [344501561]))) (.exponent 3 (.palette 3 5 [591, 2245, 117259] [6309591261, 18928773783]) (.exponent 3 (.palette 3 5 [207, 468, 5098] []) (.exponent 3 (.palette 3 5 [73, 97, 221] [3073303638029, 9219910914087]) .size)))))) (.exponent 2 (.exponent 3 (.palette 3 5 [5783, 68695, 109746228] []) (.exponent 3 (.exponent 4 (.palette 3 5 [2033, 14324, 4771575] [8966452259]) (.exponent 4 (.palette 3 5 [610, 2354, 128961] []) (.palette 3 5 [183, 387, 3485] [315101371]))) (.exponent 3 (.palette 3 5 [715, 2986, 207459] []) (.exponent 3 (.palette 3 5 [251, 622, 9019] [129289913331]) (.exponent 3 (.palette 3 5 [88, 129, 392] []) .size))))) (.exponent 2 (.exponent 3 (.exponent 4 (.composite (.prime (.palette 3 5 [19052, 8442017] [1898752209]) (.prime (.palette 3 5 [18604, 7364313] [989327083]) (.composite (.prime (.palette 3 5 [17795, 5974820] [4961767127]) .ratio))))) (.exponent 4 (.palette 3 5 [738, 3132, 228162] []) (.palette 3 5 [221, 514, 6166] [153920801]))) (.exponent 3 (.palette 3 5 [864, 3972, 367044] [4549947301, 804315503]) (.exponent 3 (.palette 3 5 [304, 828, 15958] [34984214761]) (.palette 3 5 [106, 172, 693] [12816469, 15220607])))) (.exponent 2 (.exponent 3 (.palette 3 5 [1046, 5284, 649385] [1487042333]) (.palette 3 5 [367, 1101, 28234] [148472217, 143432491])) (.exponent 2 (.palette 3 5 [444, 1465, 49952] [1041323601]) (.exponent 2 (.palette 3 5 [189, 406, 3842] [6624786439, 19874359317]) (.exponent 2 (.palette 3 5 [80, 112, 295] [101501771043, 304505313129]) .size))))))) _ (by decide) (by decide) (by decide)

theorem node_4 : (⟨[⟨3,3,true⟩, ⟨11,2,true⟩, ⟨13,1,false⟩, ⟨23,1,false⟩, ⟨37,1,false⟩],39,3⟩ : Box).ClosedBelow (10^21) :=
  sound (cuts := [(⟨[⟨3,3,true⟩, ⟨11,2,true⟩, ⟨13,1,true⟩, ⟨23,1,false⟩, ⟨37,1,false⟩],39,3⟩ : Box)]) (List.forall_mem_cons.mpr ⟨node_2,(by simp)⟩) (.exponent 2 (.cut 0) (.exponent 2 (.exponent 3 (.exponent 4 (.composite (.prime (.exponent 5 (.palette 3 5 [227837, 1207208510] []) (.exponent 5 (.palette 3 5 [35582, 29444110] [54170514407]) (.palette 3 5 [5557, 718149] [48353807]))) (.prime (.exponent 5 (.palette 3 5 [222475, 1053096785] []) (.exponent 5 (.palette 3 5 [33927, 24490622] []) (.exponent 5 (.palette 3 5 [5173, 569549] []) (.palette 3 5 [789, 13245] [47653447])))) (.composite (.prime (.exponent 5 (.palette 3 5 [212798, 854399279] []) (.exponent 5 (.palette 3 5 [31039, 18178708] []) (.exponent 5 (.palette 3 5 [4527, 386781] []) (.palette 3 5 [660, 8229] [24546327])))) .ratio))))) (.exponent 4 (.palette 3 5 [3860, 37456, 32627257] []) (.exponent 4 (.palette 3 5 [1158, 6157, 881817] [49739029743]) (.exponent 4 (.palette 3 5 [347, 1012, 23832] []) (.exponent 4 (.palette 3 5 [104, 166, 644] []) .size))))) (.exponent 3 (.exponent 4 (.composite (.prime (.exponent 5 (.palette 3 5 [47507, 52487326] [19093496729]) (.palette 3 5 [7419, 1280178] [1846236803, 2128978769])) (.prime (.exponent 5 (.palette 3 5 [46389, 45786816] []) (.palette 3 5 [7074, 1064809] [1648982347, 1537215401])) (.composite (.prime (.exponent 5 (.palette 3 5 [44371, 37147794] [14334509647]) (.palette 3 5 [6472, 790378] [585313067, 1755939201])) .ratio))))) (.exponent 4 (.palette 3 5 [1357, 7810, 1418576] [37878924297]) (.exponent 4 (.palette 3 5 [407, 1283, 38339] [485519872547, 1456559617641]) (.palette 3 5 [122, 211, 1036] [41011871, 33305833])))) (.exponent 3 (.exponent 4 (.palette 3 5 [1590, 9905, 2282057] [15304826023]) (.palette 3 5 [477, 1628, 61677] [543802779])) (.exponent 3 (.palette 3 5 [559, 2065, 99219] [31476734747, 46959256381]) (.exponent 3 (.palette 3 5 [196, 430, 4313] []) (.exponent 3 (.palette 3 5 [69, 89, 187] [5040533230123, 15121599690369]) .size)))))) (.exponent 2 (.exponent 3 (.exponent 4 (.composite (.prime (.exponent 5 (.palette 3 5 [63190, 92862193] [11567336699]) (.palette 3 5 [9868, 2264931] [1204970113, 1690347139])) (.prime (.exponent 5 (.palette 3 5 [61703, 81007445] []) (.palette 3 5 [9409, 1883894] [1823052697, 1620031691])) (.composite (.prime (.exponent 5 (.palette 3 5 [59019, 65723021] [20082004797]) (.palette 3 5 [8608, 1398362] [797596017, 468224851])) .ratio))))) (.exponent 4 (.palette 3 5 [1641, 10388, 2509789] [8007820407]) (.exponent 4 (.palette 3 5 [492, 1707, 67832] [653791234937, 1961373704811]) (.palette 3 5 [147, 280, 1833] [14972101, 44916303])))) (.exponent 3 (.exponent 4 (.palette 3 5 [1923, 13176, 4037486] [66714008637, 67106594711, 68284352933]) (.palette 3 5 [577, 2166, 109121] [289164601, 867493803, 2602481409])) (.exponent 3 (.palette 3 5 [676, 2747, 175542] [10948435457, 6002714371]) (.exponent 3 (.palette 3 5 [237, 572, 7632] [1314828473853, 240195063959, 720585191877]) (.palette 3 5 [83, 119, 331] [2634411, 1572433, 4717299]))))) (.exponent 2 (.exponent 3 (.exponent 4 (.composite (.prime (.palette 3 5 [17525, 7143245] [23935923981, 21767511463]) (.prime (.exponent 5 (.palette 3 5 [17113, 6231341] []) (.palette 3 5 [2609, 144914] [13385882429, 15137517047])) (.composite (.prime (.palette 3 5 [16369, 5055617] [6507007803, 19521023409]) .ratio))))) (.palette 3 5 [698, 2881, 193060] [400155313, 542041459])) (.exponent 3 (.palette 3 5 [818, 3654, 310575] [3276488429, 9829465287, 29488395861]) (.exponent 3 (.palette 3 5 [287, 761, 13503] [328032909189, 286168778767]) (.palette 3 5 [101, 158, 587] [69982501, 45341383, 53721089])))) (.exponent 2 (.exponent 3 (.exponent 4 (.palette 3 5 [989, 4860, 549480] [17160919291]) (.palette 3 5 [296, 799, 14850] [2545858783])) (.palette 3 5 [347, 1013, 23890] [228033759, 327453797])) (.exponent 2 (.palette 3 5 [420, 1348, 42267] [9510122063, 711857429, 2135572287]) (.exponent 2 (.palette 3 5 [178, 373, 3251] [62195486891, 5766151073, 17298453219]) (.exponent 2 (.palette 3 5 [76, 103, 250] [165482854343]) .size)))))))) _ (by decide) (by decide) (by decide)

theorem node_5 : (⟨[⟨3,3,true⟩, ⟨11,2,false⟩, ⟨13,1,false⟩, ⟨23,1,false⟩, ⟨37,1,false⟩],39,3⟩ : Box).ClosedBelow (10^21) :=
  sound (cuts := [(⟨[⟨3,3,true⟩, ⟨11,3,true⟩, ⟨13,1,false⟩, ⟨23,1,false⟩, ⟨37,1,false⟩],39,3⟩ : Box), (⟨[⟨3,3,true⟩, ⟨11,2,true⟩, ⟨13,1,false⟩, ⟨23,1,false⟩, ⟨37,1,false⟩],39,3⟩ : Box)]) (List.forall_mem_cons.mpr ⟨node_3,(List.forall_mem_cons.mpr ⟨node_4,(by simp)⟩)⟩) (.exponent 1 (.cut 1) (.exponent 1 (.cut 0) (.exponent 1 (.exponent 2 (.exponent 3 (.exponent 4 (.composite (.prime (.exponent 5 (.prime (.palette 3 5 [129700087] [13867526177]) (.composite (.prime (.palette 3 5 [118661782] [10237267813]) .ratio))) (.palette 3 5 [11663, 3163416] [1214667057, 902285971])) (.prime (.exponent 5 (.palette 3 5 [72922, 113142629] []) (.palette 3 5 [11120, 2631223] [1368242633, 1363012699])) .ratio))) (.exponent 4 (.palette 3 5 [1835, 12277, 3505407] [13325318023]) (.exponent 4 (.palette 3 5 [550, 2018, 94740] [675498817193, 148421539579]) (.exponent 4 (.palette 3 5 [165, 331, 2560] []) (.palette 3 5 [49, 54, 69] [6897297, 20691891]))))) (.exponent 3 (.exponent 4 (.palette 3 5 [2150, 15571, 5639134] [48821364093, 51703560679, 60350150437]) (.palette 3 5 [645, 2559, 152409] [712921089, 2138763267, 1428893401])) (.exponent 3 (.palette 3 5 [756, 3246, 245179] [12640775473, 18802470419]) (.exponent 3 (.palette 3 5 [265, 677, 10659] [695443798717, 767056822751, 981895894853]) (.exponent 3 (.palette 3 5 [93, 141, 463] []) .size))))) (.exponent 2 (.exponent 3 (.exponent 4 (.composite (.prime (.palette 3 5 [20712, 9976929] [1226251447]) (.prime (.palette 3 5 [20225, 8703279] [1585938989]) (.composite (.prime (.palette 3 5 [19345, 7061151] [1578051041]) .ratio))))) (.exponent 4 (.palette 3 5 [780, 3405, 269646] []) (.palette 3 5 [234, 559, 7287] [74958983]))) (.exponent 3 (.palette 3 5 [914, 4318, 433779] [6402386983, 8341761649]) (.exponent 3 (.palette 3 5 [321, 900, 18859] [3757535263]) (.palette 3 5 [113, 187, 819] [12028527, 16437481])))) (.exponent 2 (.exponent 3 (.palette 3 5 [1106, 5744, 767456] [5597413593, 4526672779]) (.palette 3 5 [388, 1197, 33367] [681068197, 510008591, 763427773])) (.exponent 2 (.palette 3 5 [470, 1593, 59035] [6053884987, 8195558861, 4654484383]) (.exponent 2 (.palette 3 5 [200, 441, 4541] [3968572897, 11905718691]) (.exponent 2 (.palette 3 5 [85, 122, 349] [160231650723, 480694952169, 1442084856507]) .size)))))) (.exponent 1 (.palette 3 5 [2749, 22516, 11790917] []) (.exponent 1 (.exponent 2 (.exponent 3 (.palette 3 5 [1236, 6789, 1071901] [3602083017, 2075996891]) (.exponent 3 (.palette 3 5 [434, 1415, 46604] [12080024333, 36240072999, 108720218997]) (.palette 3 5 [152, 295, 2026] [193089291, 33627113, 100881339]))) (.exponent 2 (.palette 3 5 [525, 1882, 82453] [1407339169, 1844582767]) (.exponent 2 (.palette 3 5 [223, 522, 6342] [61874372411, 105258833, 315776499]) (.palette 3 5 [95, 144, 487] [13691707, 2100781, 6302343])))) (.exponent 1 (.exponent 2 (.palette 3 5 [555, 2046, 97445] [208422587, 625267761]) (.palette 3 5 [236, 567, 7495] [60003559, 37104757])) (.exponent 1 (.palette 3 5 [249, 617, 8858] [327230259, 981690777, 2945072331]) (.exponent 1 (.palette 3 5 [112, 186, 805] [426268467, 1278805401]) (.exponent 1 (.palette 3 5 [50, 56, 73] [429609928999, 147583104557, 442749313671]) .size))))))))) _ (by decide) (by decide) (by decide)

theorem node_6 : (⟨[⟨3,6,true⟩, ⟨11,1,true⟩, ⟨13,1,true⟩, ⟨23,1,false⟩, ⟨37,1,false⟩],39,3⟩ : Box).ClosedBelow (10^21) :=
  sound (cuts := []) (by simp) (.exponent 3 (.exponent 4 (.composite (.prime (.exponent 5 (.palette 3 5 [524338, 6393733964] []) (.exponent 5 (.prime (.palette 3 5 [155944730] [12052061953]) (.composite (.prime (.palette 3 5 [142672838] [7615688517]) (.composite (.composite (.prime (.palette 3 5 [126521196] [14617372639]) (.composite (.composite (.prime (.palette 3 5 [113654634] [13674254417]) .ratio))))))))) (.exponent 5 (.palette 3 5 [12788, 3803530] []) (.palette 3 5 [1997, 92769] [6812667])))) (.prime (.exponent 5 (.palette 3 5 [511999, 5577512607] []) (.exponent 5 (.palette 3 5 [78079, 129709595] []) (.exponent 5 (.palette 3 5 [11906, 3016502] []) (.palette 3 5 [1815, 70151] [4803275])))) .ratio))) (.exponent 4 (.palette 3 5 [6728, 86200, 172803620] []) (.exponent 4 (.composite (.prime (.palette 3 5 [14171, 4670368] [1011023067]) (.prime (.palette 3 5 [13837, 4074150] [9856524729]) (.composite (.prime (.palette 3 5 [13235, 3305443] [11458386141]) .ratio))))) (.exponent 4 (.palette 3 5 [605, 2329, 126226] []) (.exponent 4 (.palette 3 5 [181, 383, 3411] []) (.palette 3 5 [54, 62, 92] [23823])))))) (.exponent 3 (.exponent 4 (.composite (.prime (.exponent 5 (.prime (.palette 3 5 [277988433] [2607478079]) (.composite (.prime (.palette 3 5 [254329843] [2385565051]) (.composite (.composite (.prime (.palette 3 5 [225537785] [1945622321]) (.composite (.composite (.prime (.palette 3 5 [202601739] [374335823]) .ratio))))))))) (.exponent 5 (.palette 3 5 [17074, 6780205] [579048741095, 629063461597]) (.palette 3 5 [2666, 165370] [53094343, 159283029]))) (.prime (.exponent 5 (.palette 3 5 [106759, 242500548] []) (.exponent 5 (.palette 3 5 [16280, 5639547] [234963874821]) (.palette 3 5 [2482, 131152] [101473469, 304420407]))) (.composite (.prime (.exponent 5 (.composite (.composite (.prime (.palette 3 5 [196745727] [4078129415]) .ratio))) (.exponent 5 (.palette 3 5 [14895, 4186079] []) (.palette 3 5 [2172, 89065] [529676001, 302803091]))) .ratio))))) (.exponent 4 (.composite (.prime (.palette 3 5 [17974, 7513200] [4064506717]) (.prime (.palette 3 5 [17551, 6554068] [7567255999]) (.composite (.prime (.palette 3 5 [16787, 5317452] [4052273623]) .ratio))))) (.exponent 4 (.palette 3 5 [710, 2954, 203059] [341762834663, 144224439269]) (.exponent 4 (.palette 3 5 [213, 485, 5488] []) (.palette 3 5 [63, 79, 148] [16836991, 16662949]))))) (.exponent 3 (.exponent 4 (.composite (.prime (.palette 3 5 [22797, 12086453] [970972147]) (.prime (.palette 3 5 [22260, 10543502] [4710002369]) (.composite (.prime (.palette 3 5 [21292, 8554162] [3155106821]) .ratio))))) (.exponent 4 (.palette 3 5 [831, 3747, 326660] []) (.palette 3 5 [249, 616, 8828] [49553123]))) (.exponent 3 (.palette 3 5 [974, 4753, 525497] [3516423867, 1595734757]) (.exponent 3 (.palette 3 5 [342, 991, 22847] []) (.exponent 3 (.palette 3 5 [120, 206, 993] [4196268446779, 3115961890393]) .size)))))) _ (by decide) (by decide) (by decide)

theorem node_7 : (⟨[⟨3,6,true⟩, ⟨11,2,true⟩, ⟨13,1,true⟩, ⟨23,1,false⟩, ⟨37,1,false⟩],39,3⟩ : Box).ClosedBelow (10^21) :=
  sound (cuts := []) (by simp) (.exponent 3 (.exponent 4 (.composite (.prime (.exponent 5 (.prime (.palette 3 5 [581248542] [2177972571]) (.composite (.prime (.palette 3 5 [531780581] [1900467815]) (.composite (.composite (.prime (.palette 3 5 [471579005] [2420745029]) (.composite (.composite (.prime (.palette 3 5 [423621818] [1880951755]) (.prime (.exponent 6 (.palette 3 5 [409732578] [233980342205]) (.palette 3 5 [6716927] [4261726913])) (.composite (.composite (.prime (.palette 3 5 [373040109] [1139246083]) (.composite (.prime (.exponent 6 (.palette 3 5 [352023765] []) (.palette 3 5 [4958081] [855362905])) (.prime (.palette 3 5 [342379278] [511671073]) .ratio)))))))))))))))) (.exponent 5 (.palette 3 5 [24690, 14176793] [186813699579, 27439264001]) (.palette 3 5 [3855, 345775] [270868483, 193914985]))) (.prime (.exponent 5 (.palette 3 5 [154373, 507046600] []) (.exponent 5 (.palette 3 5 [23541, 11791781] [85017164073]) (.palette 3 5 [3590, 274227] [61939545, 185818635]))) (.composite (.prime (.exponent 5 (.composite (.composite (.prime (.palette 3 5 [411377430] [2322331779]) (.composite (.composite (.prime (.exponent 6 (.palette 3 5 [369542437] []) (.palette 3 5 [6263431] [4283901303])) (.prime (.palette 3 5 [357426292] [1206366347]) (.composite (.composite (.prime (.palette 3 5 [325417967] [1467700981]) .ratio)))))))))) (.exponent 5 (.palette 3 5 [21538, 8752711] []) (.palette 3 5 [3141, 186227] [31456597, 94369791]))) (.composite (.composite (.prime (.exponent 5 (.palette 3 5 [139049, 327707444] []) (.exponent 5 (.palette 3 5 [19099, 6183159] [109902852435, 329708557305]) (.palette 3 5 [2623, 116663] [24956151, 74868453]))) .ratio)))))))) (.exponent 4 (.composite (.prime (.palette 3 5 [25990, 15709420] [1730291989]) (.prime (.palette 3 5 [25378, 13703962] [2715293687]) (.composite (.prime (.exponent 5 (.palette 3 5 [24274, 11118308] []) (.exponent 5 (.palette 3 5 [3540, 236559] []) (.palette 3 5 [516, 5033] [2924608875]))) (.composite (.composite (.prime (.palette 3 5 [22859, 8856957] [2419085713]) .ratio)))))))) (.exponent 4 (.palette 3 5 [907, 4272, 424578] [253278390259, 336032202937]) (.exponent 4 (.palette 3 5 [272, 702, 11475] []) (.palette 3 5 [81, 115, 310] [2603011, 7809033]))))) (.exponent 3 (.exponent 4 (.composite (.prime (.palette 3 5 [32964, 25271675] [2621768565, 7865305695, 2212427923]) (.prime (.palette 3 5 [32189, 22045504] [15926667873, 5013025295, 15039075885]) (.composite (.prime (.palette 3 5 [30788, 17885975] [17755981759, 10500966953, 10119411697]) (.composite (.composite (.prime (.palette 3 5 [28993, 14248149] [3238546767, 9715640301, 7763431741]) (.composite (.composite (.prime (.palette 3 5 [27480, 12379539] [15956755737, 5103288887, 15309866661]) .ratio))))))))))) (.exponent 4 (.palette 3 5 [1063, 5419, 683018] [184422188166, 25432016236]) (.palette 3 5 [319, 890, 18459] [368718211, 543431234, 349426046, 504846904, 272257386, 156504396]))) (.exponent 3 (.palette 3 5 [1246, 6873, 1098768] [2177600459, 2218249457]) (.exponent 3 (.palette 3 5 [438, 1433, 47772] [264235895197, 197297485465, 163828280599, 294187356332, 59902922270, 52867434808]) (.exponent 3 (.palette 3 5 [154, 298, 2077] []) (.exponent 3 (.palette 3 5 [54, 62, 90] [31739186465814, 95217559397442, 126956745863256, 128166655837007, 35368916387067, 134216205705762]) .size)))))) _ (by decide) (by decide) (by decide)

theorem node_8 : (⟨[⟨3,6,true⟩, ⟨11,2,false⟩, ⟨13,1,false⟩, ⟨23,1,false⟩, ⟨37,1,false⟩],39,3⟩ : Box).ClosedBelow (10^21) :=
  sound (cuts := [(⟨[⟨3,6,true⟩, ⟨11,2,true⟩, ⟨13,1,true⟩, ⟨23,1,false⟩, ⟨37,1,false⟩],39,3⟩ : Box)]) (List.forall_mem_cons.mpr ⟨node_7,(by simp)⟩) (.exponent 1 (.exponent 2 (.cut 0) (.exponent 2 (.exponent 3 (.exponent 4 (.composite (.prime (.exponent 5 (.palette 3 5 [43847, 44711426] []) (.palette 3 5 [6847, 1090522] [178154765])) (.prime (.exponent 5 (.palette 3 5 [42815, 39003584] []) (.palette 3 5 [6529, 907060] [578937189])) (.composite (.prime (.exponent 5 (.palette 3 5 [40953, 31644417] []) (.palette 3 5 [5973, 673285] [1213128717])) (.composite (.composite (.prime (.exponent 5 (.palette 3 5 [38565, 25208264] []) (.palette 3 5 [5297, 475627] [509196813])) (.composite (.composite (.prime (.exponent 5 (.palette 3 5 [36551, 21902263] []) (.palette 3 5 [4758, 371224] [93776325])) (.prime (.palette 3 5 [35947, 19287067] []) .ratio)))))))))))) (.exponent 4 (.palette 3 5 [1286, 7208, 1208416] []) (.exponent 4 (.palette 3 5 [386, 1185, 32659] [1441629974109]) (.palette 3 5 [115, 194, 882] [7286249])))) (.exponent 3 (.exponent 4 (.palette 3 5 [1507, 9142, 1943975] [26333356198, 79000068594]) (.exponent 4 (.palette 3 5 [452, 1503, 52539] [1353444767678]) (.palette 3 5 [135, 247, 1419] [839509199, 2518527597]))) (.exponent 3 (.palette 3 5 [530, 1906, 84520] [12331981469]) (.exponent 3 (.palette 3 5 [186, 397, 3674] [1794864360797, 196018481293]) (.palette 3 5 [65, 82, 159] [1188441, 3565323]))))) (.exponent 2 (.exponent 3 (.exponent 4 (.palette 3 5 [1823, 12161, 3439340] [16798945859, 50396837577]) (.palette 3 5 [547, 1999, 92955] [603637767, 427000421])) (.exponent 3 (.palette 3 5 [641, 2535, 149536] [87728317961, 71858998223, 24251039009]) (.palette 3 5 [225, 528, 6501] [158939587, 130840541, 46543403]))) (.exponent 2 (.exponent 3 (.palette 3 5 [775, 3372, 264564] [13894869055, 5701709333]) (.palette 3 5 [272, 703, 11502] [853239005, 4382028627, 2559717015, 737405403, 3412956020, 3181288816, 1358977204, 1127310000, 158237393, 3687027015, 2022952796])) (.exponent 2 (.palette 3 5 [329, 935, 20351] [7343051579, 2538369955]) (.exponent 2 (.palette 3 5 [140, 259, 1565] [113120218735, 662870922771, 339360656205, 15850389639, 452480874940, 257941216748, 694571702049, 500032043857, 289641996026, 79251948195, 45383677655]) (.exponent 2 (.palette 3 5 [59, 71, 120] [4643023297193, 4047239971939, 2259889996177]) .size))))))) (.exponent 1 (.exponent 2 (.exponent 3 (.exponent 4 (.composite (.prime (.exponent 5 (.palette 3 5 [47667, 52840776] []) (.palette 3 5 [7444, 1288799] [1055378307])) (.prime (.exponent 5 (.palette 3 5 [46545, 46095145] []) (.palette 3 5 [7098, 1071980] [626156619])) (.composite (.prime (.exponent 5 (.palette 3 5 [44520, 37397948] []) (.palette 3 5 [6494, 795701] [459883859])) (.composite (.composite (.prime (.exponent 5 (.palette 3 5 [41924, 29791585] []) (.palette 3 5 [5758, 562105] [1130604043])) .ratio)))))))) (.exponent 4 (.palette 3 5 [1360, 7836, 1428129] []) (.exponent 4 (.palette 3 5 [408, 1288, 38598] [767206582507]) (.palette 3 5 [122, 211, 1043] [18793807])))) (.exponent 3 (.exponent 4 (.palette 3 5 [1594, 9939, 2297425] [64555778759, 36747897013]) (.palette 3 5 [478, 1634, 62092] [1186715787, 1495417897])) (.exponent 3 (.palette 3 5 [560, 2072, 99888] [14124420227]) (.exponent 3 (.palette 3 5 [197, 432, 4342] [879917545751, 455089647317]) (.exponent 3 (.palette 3 5 [69, 90, 188] []) .size))))) (.exponent 2 (.exponent 3 (.palette 3 5 [1927, 13220, 4064675] []) (.exponent 3 (.palette 3 5 [677, 2756, 176725] [1272541877]) (.exponent 3 (.palette 3 5 [238, 574, 7683] []) (.palette 3 5 [83, 119, 334] [8679125])))) (.exponent 2 (.exponent 3 (.palette 3 5 [819, 3666, 312667] [2530728827]) (.palette 3 5 [288, 764, 13594] [377038063, 496387229])) (.exponent 2 (.palette 3 5 [348, 1016, 24051] [7744026769, 6728645963]) (.exponent 2 (.palette 3 5 [148, 282, 1850] [21187018227]) (.exponent 2 (.palette 3 5 [63, 78, 142] [102552557097, 307657671291]) .size)))))) (.exponent 1 (.exponent 2 (.exponent 3 (.exponent 4 (.palette 3 5 [2038, 14372, 4803706] [32655501331, 23049136153]) (.exponent 4 (.palette 3 5 [611, 2362, 129829] [405208706389]) (.palette 3 5 [183, 388, 3508] [489008859, 481271737]))) (.exponent 3 (.palette 3 5 [716, 2996, 208856] [55561248759, 30403139647, 17824085091, 23069115626, 3156037049, 49294268301]) (.palette 3 5 [252, 624, 9080] [58466633, 52180544, 110647177, 33322277, 72930643, 16355842]))) (.exponent 2 (.exponent 3 (.palette 3 5 [866, 3986, 369515] [3289556381]) (.palette 3 5 [304, 831, 16065] [109922189, 329766567])) (.exponent 2 (.palette 3 5 [368, 1105, 28424] [19052341753, 15262444559, 3892752977]) (.exponent 2 (.palette 3 5 [156, 306, 2186] [310686567211, 504392842095, 387412549768, 270432257441, 153451965114, 72943345574, 500610205112, 420101585572, 69160708591, 262866983475, 215047399739]) (.palette 3 5 [66, 85, 168] [7952427, 11079685, 6254516, 1429347, 14206943, 1160783, 13938379, 892219, 4019477, 7146735, 6341043]))))) (.exponent 1 (.palette 3 5 [916, 4333, 436700] []) (.exponent 1 (.palette 3 5 [412, 1306, 39700] [422449084, 1056122710, 1267347252, 1478571794, 1689796336, 1672094075, 1883318617, 1865616356, 369342301, 1003015927, 1583582770]) (.exponent 1 (.palette 3 5 [185, 393, 3609] [2943509769, 1020720779]) (.exponent 1 (.palette 3 5 [83, 118, 328] [11828057508, 29570143770, 35484172524, 41398201278, 47312230032, 106452517572, 112366546326, 171506833866, 189248920128, 206991006390, 144430272755]) .size))))))) _ (by decide) (by decide) (by decide)

theorem node_9 : (⟨[⟨3,7,true⟩, ⟨11,2,true⟩, ⟨13,1,false⟩, ⟨23,1,false⟩, ⟨37,1,false⟩],39,3⟩ : Box).ClosedBelow (10^21) :=
  sound (cuts := []) (by simp) (.exponent 2 (.exponent 3 (.exponent 4 (.composite (.prime (.palette 3 5 [91275, 193749514] []) (.prime (.exponent 5 (.palette 3 5 [89127, 169015533] []) (.palette 3 5 [13591, 3930593] [441188273, 395246099])) (.composite (.prime (.exponent 5 (.composite (.composite (.prime (.palette 3 5 [137125810] [8141791361]) (.composite (.composite (.prime (.palette 3 5 [123180812] [8069054927]) (.prime (.palette 3 5 [119142097] [3908600793]) (.composite (.composite (.prime (.palette 3 5 [108472655] [4223640999]) .ratio)))))))))) (.palette 3 5 [12435, 2917570] [762636233, 431271259])) (.composite (.composite (.prime (.exponent 5 (.palette 3 5 [80280, 109235814] []) (.palette 3 5 [11027, 2061053] [246454513, 739363539])) .ratio)))))))) (.exponent 4 (.composite (.prime (.palette 3 5 [15005, 5236473] []) (.prime (.palette 3 5 [14652, 4567987] [3219866781]) (.composite (.prime (.palette 3 5 [14015, 3706102] [4164708689]) (.composite (.composite (.prime (.palette 3 5 [13197, 2952319] [3909409731]) .ratio)))))))) (.exponent 4 (.palette 3 5 [629, 2466, 141526] [679740698513, 767425449139]) (.palette 3 5 [188, 405, 3825] [19578749, 9877367])))) (.exponent 3 (.exponent 4 (.palette 3 5 [2458, 19032, 8423891] [31663697813, 30821061919, 28293154237]) (.exponent 4 (.palette 3 5 [737, 3128, 227672] [576994081267, 146995676281]) (.palette 3 5 [221, 514, 6153] [847118557, 852670631, 869326853]))) (.exponent 3 (.palette 3 5 [864, 3968, 366256] [11026053593, 7182954379]) (.exponent 3 (.palette 3 5 [303, 827, 15924] [710363095237, 344313936751, 139554135773]) (.exponent 3 (.palette 3 5 [106, 172, 692] []) .size))))) (.exponent 2 (.exponent 3 (.exponent 4 (.composite (.prime (.palette 3 5 [25315, 14903808] []) (.prime (.palette 3 5 [24719, 13001194] [3026272309]) (.composite (.prime (.palette 3 5 [23644, 10548139] [2854777161]) (.composite (.composite (.prime (.palette 3 5 [22265, 8402754] [1234200619]) (.composite (.composite (.prime (.palette 3 5 [21103, 7300754] [2205588293]) (.prime (.palette 3 5 [20754, 6429022] []) .ratio)))))))))))) (.exponent 4 (.palette 3 5 [892, 4161, 402805] []) (.palette 3 5 [267, 684, 10886] [99253183]))) (.exponent 3 (.exponent 4 (.palette 3 5 [1045, 5278, 647991] [170200164123, 231002497889]) (.palette 3 5 [313, 867, 17513] [821653159, 2464959477])) (.exponent 3 (.palette 3 5 [367, 1100, 28173] [40533595383]) (.exponent 3 (.palette 3 5 [129, 229, 1224] [620441229267, 1861323687801]) (.palette 3 5 [45, 47, 53] [8135949, 11102527]))))) (.exponent 2 (.exponent 3 (.palette 3 5 [1264, 7021, 1146446] [3661579713, 2678729539]) (.palette 3 5 [444, 1464, 49845] [256202477, 249481831, 229319893])) (.exponent 2 (.palette 3 5 [537, 1947, 88188] [6653979887, 6464237821, 5895011623]) (.exponent 2 (.palette 3 5 [228, 540, 6783] [21754200777, 6772415611]) (.exponent 2 (.palette 3 5 [97, 149, 521] [1073018907263, 937939003469, 532699292087]) .size)))))) _ (by decide) (by decide) (by decide)

theorem node_10 : (⟨[⟨3,7,true⟩, ⟨11,1,true⟩, ⟨13,1,false⟩, ⟨23,1,false⟩, ⟨37,1,false⟩],39,3⟩ : Box).ClosedBelow (10^21) :=
  sound (cuts := []) (by simp) (.exponent 2 (.exponent 3 (.exponent 4 (.composite (.prime (.palette 3 5 [302726, 2131244654] []) (.prime (.exponent 5 (.palette 3 5 [295602, 1859170869] []) (.exponent 5 (.palette 3 5 [45079, 43236531] []) (.exponent 5 (.palette 3 5 [6874, 1005500] []) (.palette 3 5 [1048, 23383] [13827161])))) (.composite (.prime (.exponent 5 .ratio (.exponent 5 (.palette 3 5 [41242, 32093274] []) (.exponent 5 (.palette 3 5 [6015, 682835] []) (.palette 3 5 [877, 14528] [23200841])))) .ratio))))) (.exponent 4 (.palette 3 5 [4665, 49767, 57601206] []) (.exponent 4 (.palette 3 5 [1400, 8181, 1556789] [36347217329]) (.exponent 4 (.palette 3 5 [420, 1345, 42075] []) (.exponent 4 (.palette 3 5 [126, 221, 1137] []) .size))))) (.exponent 3 (.exponent 4 (.composite (.prime (.palette 3 5 [63122, 92662811] []) (.prime (.exponent 5 (.palette 3 5 [61637, 80833516] []) (.palette 3 5 [9399, 1879849] [1764927901, 1434932183])) (.composite (.prime (.exponent 5 (.palette 3 5 [58956, 65581909] [10584309201]) (.palette 3 5 [8599, 1395359] [1676493781, 1169629823])) .ratio))))) (.exponent 4 (.palette 3 5 [1640, 10377, 2504400] [21056198131]) (.exponent 4 (.palette 3 5 [492, 1706, 67686] [1158891407741, 832675932023]) (.palette 3 5 [147, 280, 1829] [25295993, 25100459])))) (.exponent 3 (.exponent 4 (.palette 3 5 [1922, 13162, 4028817] [10575166969]) (.exponent 4 (.palette 3 5 [576, 2163, 108886] []) (.palette 3 5 [173, 355, 2942] [327722401]))) (.exponent 3 (.palette 3 5 [675, 2744, 175165] [12386589541, 10290966383]) (.exponent 3 (.palette 3 5 [237, 572, 7615] []) (.exponent 3 (.palette 3 5 [83, 119, 331] [7706762758549, 8906689686527]) .size)))))) (.exponent 2 (.exponent 3 (.palette 3 5 [6611, 83961, 163941896] []) (.exponent 3 (.exponent 4 (.composite (.prime (.palette 3 5 [17507, 7127908] []) (.prime (.palette 3 5 [17095, 6217962] [1257602193]) (.composite (.prime (.palette 3 5 [16351, 5044762] [7770393557]) (.composite (.composite (.prime (.palette 3 5 [15398, 4018708] [4986810383]) .ratio)))))))) (.exponent 4 (.palette 3 5 [697, 2878, 192646] []) (.exponent 4 (.palette 3 5 [209, 473, 5206] [11395473242771]) (.palette 3 5 [62, 77, 140] [65833783])))) (.exponent 3 (.palette 3 5 [817, 3650, 309909] []) (.exponent 3 (.palette 3 5 [287, 761, 13474] [74902265131]) (.exponent 3 (.palette 3 5 [101, 158, 585] []) .size))))) (.exponent 2 (.exponent 3 (.exponent 4 (.composite (.prime (.palette 3 5 [23286, 12610915] []) (.prime (.exponent 5 (.palette 3 5 [22738, 11001011] []) (.palette 3 5 [3467, 255837] [2760006121])) (.composite (.prime (.palette 3 5 [21749, 8925348] [2242695407]) (.composite (.composite (.prime (.palette 3 5 [20481, 7110023] [4406727293]) .ratio)))))))) (.exponent 4 (.palette 3 5 [843, 3828, 340835] []) (.exponent 4 (.palette 3 5 [253, 629, 9211] [287652317641]) (.palette 3 5 [75, 103, 248] [91201493])))) (.exponent 3 (.palette 3 5 [988, 4855, 548300] [5039381741, 6484266823]) (.exponent 3 (.palette 3 5 [347, 1012, 23839] [2786082001]) (.palette 3 5 [122, 211, 1036] [15488029, 15238487])))) (.exponent 2 (.exponent 3 (.exponent 4 (.palette 3 5 [1195, 6458, 970070] [31100873253]) (.palette 3 5 [358, 1061, 26218] [1059994369])) (.exponent 3 (.palette 3 5 [420, 1346, 42176] [59877690017, 67389023171]) (.palette 3 5 [147, 280, 1833] [114752839, 141285557]))) (.exponent 2 (.palette 3 5 [508, 1791, 74620] [834118521]) (.exponent 2 (.palette 3 5 [216, 496, 5740] [9421153119, 28263459357]) (.exponent 2 (.palette 3 5 [91, 137, 441] [381642023963, 253060484689]) .size))))))) _ (by decide) (by decide) (by decide)

theorem node_11 : (⟨[⟨3,8,false⟩, ⟨11,1,false⟩, ⟨13,1,false⟩, ⟨23,1,false⟩, ⟨37,1,false⟩],39,3⟩ : Box).ClosedBelow (10^21) :=
  sound (cuts := []) (by simp) (.exponent 0 (.palette 3 5 [10779, 174779, 710414884] []) (.exponent 0 (.palette 3 5 [7473, 100908, 236804961] []) (.exponent 0 (.palette 3 5 [5182, 58259, 78934987] []) (.exponent 0 (.palette 3 5 [3593, 33636, 26311662] []) (.exponent 0 (.exponent 1 (.exponent 2 (.exponent 3 (.exponent 4 (.composite (.prime (.palette 3 5 [19419, 8770554] [1911773275]) (.prime (.palette 3 5 [18962, 7650908] [2927459193]) (.composite (.prime (.palette 3 5 [18138, 6207341] [5565732637]) .ratio))))) (.exponent 4 (.palette 3 5 [747, 3192, 237042] []) (.palette 3 5 [224, 524, 6406] [170602539]))) (.exponent 3 (.palette 3 5 [876, 4049, 381328] [11269815339, 9122964169]) (.exponent 3 (.palette 3 5 [308, 844, 16579] [51272852003]) (.palette 3 5 [108, 176, 720] [8772447, 3996833])))) (.exponent 2 (.exponent 3 (.palette 3 5 [1059, 5386, 674658] []) (.exponent 3 (.palette 3 5 [372, 1123, 29332] [50481650201]) (.palette 3 5 [131, 234, 1275] [63731071]))) (.exponent 2 (.palette 3 5 [450, 1493, 51896] [2472676001, 3623541643]) (.exponent 2 (.palette 3 5 [191, 414, 3992] [18528710691, 6256215071]) (.palette 3 5 [81, 114, 307] [942691, 1233751]))))) (.exponent 1 (.exponent 2 (.exponent 3 (.palette 3 5 [1120, 5855, 797323] [4431425715, 1419766889]) (.palette 4 5 [393, 1220, 34666] [96491252, 289473756, 385965008, 126264377])) (.exponent 2 (.palette 3 5 [476, 1623, 61332] [1042257941, 3126773823]) (.exponent 2 (.palette 3 5 [202, 450, 4717] [93011099287, 26699954921, 80099864763]) (.palette 3 5 [86, 124, 362] [10420423, 79062264, 31261269, 89482687, 41681692, 93783807, 45982812, 98084927, 60704355, 23323783, 36227143])))) (.exponent 1 (.exponent 2 (.palette 3 5 [503, 1765, 72483] [2407644329, 1776729035]) (.palette 3 5 [214, 489, 5575] [50544521, 151633563])) (.exponent 1 (.palette 3 5 [226, 532, 6589] [5035527708, 12588819270, 2268305219, 4786069073, 7303832927, 6804915657, 9322679511, 8823762241, 3538775898, 11092067460, 4310329307]) (.exponent 1 (.palette 3 5 [101, 160, 599] []) (.palette 3 5 [45, 48, 54] [12033, 428663, 36099, 440696, 48132, 108297, 512894, 573059, 192528, 609158, 409122])))))) (.exponent 0 (.exponent 1 (.exponent 2 (.exponent 3 (.exponent 4 (.palette 3 5 [1727, 11212, 2923518] [13231320625]) (.palette 3 5 [518, 1843, 79014] [531341341])) (.exponent 3 (.palette 3 5 [607, 2337, 127109] [7483774237, 22451322711]) (.palette 3 5 [213, 487, 5526] [16776075, 50328225]))) (.exponent 2 (.exponent 3 (.palette 3 5 [734, 3109, 224886] []) (.palette 3 5 [258, 648, 9777] [217446539])) (.exponent 2 (.palette 3 5 [312, 862, 17298] [2546334627, 7639003881]) (.exponent 2 (.palette 3 5 [132, 239, 1330] [28434882887, 85304648661]) (.palette 3 5 [56, 66, 102] [1114387, 3343161]))))) (.exponent 1 (.exponent 2 (.palette 3 5 [776, 3380, 265774] [968978155, 680462861, 2041388583]) (.palette 3 5 [330, 937, 20444] [123470223, 52343297, 157029891])) (.exponent 1 (.palette 3 5 [349, 1019, 24161] [445149923, 168405577]) (.exponent 1 (.palette 3 5 [157, 307, 2196] [93567871, 280703613, 842110839]) (.palette 3 5 [70, 92, 199] [788199, 1168855, 1115081]))))) (.exponent 0 (.palette 3 5 [1197, 6473, 974506] []) (.exponent 0 (.exponent 1 (.exponent 2 (.exponent 3 (.palette 3 5 [830, 3737, 324835] [2774950121]) (.palette 3 5 [292, 779, 14123] [520593109, 356471167])) (.exponent 2 (.palette 3 5 [353, 1036, 24987] [1534660877]) (.palette 3 5 [150, 287, 1922] [41557803, 38579969]))) (.exponent 1 (.palette 3 5 [373, 1126, 29530] [504370019, 81806617, 245419851]) (.exponent 1 (.palette 3 5 [167, 339, 2684] [1219593467, 3658780401]) (.palette 3 5 [75, 102, 244] [9237899, 6190337, 7809331])))) (.exponent 0 (.exponent 1 (.exponent 2 (.palette 3 5 [575, 2157, 108278] [851647177, 746979263]) (.palette 3 5 [244, 598, 8329] [125114473, 117063095])) (.exponent 1 (.palette 3 5 [258, 650, 9843] [1039362095, 6892315624, 3118086285, 7931677719, 4157448380, 766438082, 5580029516, 2189019218, 8041972747, 5307105503, 987028138]) (.palette 3 5 [116, 196, 894] [59267419, 51313426, 48662095, 46010764, 43359433, 16846123, 14194792, 52251563, 44297570, 36343577, 13419735]))) (.exponent 0 (.palette 3 5 [399, 1245, 36092] []) (.exponent 0 (.palette 3 5 [276, 719, 12030] [514533236, 124071624, 381338242, 57474127, 314740745, 562883993, 239019878, 487163126, 96701514, 287370635, 60208034]) (.exponent 0 (.palette 3 5 [191, 415, 4010] []) (.exponent 0 (.palette 3 5 [133, 239, 1336] []) (.exponent 0 (.palette 3 5 [92, 138, 445] []) (.exponent 0 (.palette 3 5 [63, 79, 148] [40747310392, 7725097154, 28098752350, 1400818133, 21774473329, 37224667637, 10526733420, 25976927728, 40026303903, 7004090665, 20332460351]) (.exponent 0 (.palette 3 5 [44, 46, 49] []) .size)))))))))))))))) _ (by decide) (by decide) (by decide)

theorem node_12 : (⟨[⟨3,6,true⟩, ⟨11,1,false⟩, ⟨13,1,false⟩, ⟨23,1,false⟩, ⟨37,1,false⟩],39,3⟩ : Box).ClosedBelow (10^21) :=
  sound (cuts := [(⟨[⟨3,6,true⟩, ⟨11,1,true⟩, ⟨13,1,true⟩, ⟨23,1,false⟩, ⟨37,1,false⟩],39,3⟩ : Box), (⟨[⟨3,6,true⟩, ⟨11,2,false⟩, ⟨13,1,false⟩, ⟨23,1,false⟩, ⟨37,1,false⟩],39,3⟩ : Box)]) (List.forall_mem_cons.mpr ⟨node_6,(List.forall_mem_cons.mpr ⟨node_8,(by simp)⟩)⟩) (.exponent 1 (.exponent 2 (.cut 0) (.exponent 2 (.exponent 3 (.palette 3 5 [9535, 145425, 491825689] []) (.exponent 3 (.exponent 4 (.composite (.prime (.palette 3 5 [30323, 21383725] [2349088361]) (.prime (.exponent 5 (.palette 3 5 [29609, 18653888] []) (.palette 3 5 [4515, 433811] [1123537341])) (.composite (.prime (.palette 3 5 [28321, 15134286] [1453006263]) (.composite (.composite (.prime (.palette 3 5 [26670, 12056126] [1447126281]) .ratio)))))))) (.exponent 4 (.palette 3 5 [1006, 4985, 577938] []) (.palette 3 5 [301, 819, 15619] [51176817]))) (.exponent 3 (.palette 3 5 [1179, 6322, 929727] []) (.exponent 3 (.palette 3 5 [414, 1318, 40422] [10552143393]) (.exponent 3 (.palette 3 5 [145, 274, 1757] []) (.palette 3 5 [51, 57, 76] [29633])))))) (.exponent 2 (.exponent 3 (.exponent 4 (.composite (.prime (.exponent 5 (.palette 3 5 [40333, 37832745] []) (.palette 3 5 [6299, 922749] [96445427])) (.prime (.exponent 5 (.palette 3 5 [39384, 33003033] []) (.palette 3 5 [6006, 767512] [1452883643])) (.composite (.prime (.exponent 5 (.palette 3 5 [37671, 26776045] []) (.palette 3 5 [5494, 569703] [308236483])) (.composite (.composite (.prime (.exponent 5 (.palette 3 5 [35474, 21330070] []) (.palette 3 5 [4872, 402454] [1293053563])) .ratio)))))))) (.exponent 4 (.palette 3 5 [1217, 6630, 1022506] []) (.exponent 4 (.palette 3 5 [365, 1090, 27635] [343556415323]) (.palette 3 5 [109, 179, 746] [20600959])))) (.exponent 3 (.exponent 4 (.palette 3 5 [1426, 8410, 1644901] [93475856263, 61769333749]) (.palette 3 5 [427, 1382, 44456] [1671025779, 2135995297])) (.exponent 3 (.palette 3 5 [501, 1753, 71517] [14937708403]) (.exponent 3 (.palette 3 5 [176, 365, 3109] [52417540607, 157252621821]) (.palette 3 5 [62, 76, 135] [1833089, 296587]))))) (.exponent 2 (.exponent 3 (.exponent 4 (.palette 3 5 [1724, 11186, 2910211] [16455076879]) (.palette 3 5 [517, 1839, 78654] [313113811])) (.exponent 3 (.palette 3 5 [606, 2332, 126530] [15373489251, 8717192375]) (.exponent 3 (.palette 3 5 [213, 486, 5501] [78464484511]) (.palette 3 5 [74, 101, 239] [4001195, 12003585])))) (.exponent 2 (.exponent 3 (.palette 3 5 [733, 3102, 223862] []) (.palette 3 5 [257, 646, 9733] [162685765])) (.exponent 2 (.palette 3 5 [311, 860, 17220] [6562930907, 8258104723]) (.exponent 2 (.palette 3 5 [132, 238, 1324] [88554789489, 117065422307]) (.exponent 2 (.palette 3 5 [56, 66, 101] []) .size)))))))) (.cut 1)) _ (by decide) (by decide) (by decide)

theorem node_13 : (⟨[⟨3,5,true⟩, ⟨11,1,false⟩, ⟨13,1,false⟩, ⟨23,1,false⟩, ⟨37,1,false⟩],39,3⟩ : Box).ClosedBelow (10^21) :=
  sound (cuts := []) (by simp) (.exponent 1 (.exponent 2 (.exponent 3 (.exponent 4 (.composite (.prime (.exponent 5 (.prime (.exponent 6 (.composite (.prime (.palette 3 5 [] []) (.composite (.composite (.prime (.palette 3 5 [] []) (.composite (.composite (.prime (.palette 3 5 [] []) (.prime (.palette 3 5 [] []) (.composite (.composite (.prime (.palette 3 5 [] []) (.composite (.prime (.palette 3 5 [] []) (.prime (.palette 3 5 [] []) (.composite (.composite (.prime (.palette 3 5 [] []) (.composite (.prime (.palette 3 5 [] []) .ratio)))))))))))))))))))) (.palette 3 5 [446074462] [])) (.composite (.prime (.exponent 6 (.composite (.composite (.prime (.palette 3 5 [] []) (.composite (.composite (.prime (.palette 3 5 [] []) (.prime (.palette 3 5 [] []) (.composite (.composite (.prime (.palette 3 5 [] []) (.composite (.prime (.palette 3 5 [] []) (.prime (.palette 3 5 [] []) .ratio))))))))))))) (.palette 3 5 [373377854] [])) (.composite (.composite (.prime (.exponent 6 (.composite (.composite (.prime (.palette 3 5 [] []) (.prime (.palette 3 5 [] []) .ratio)))) (.palette 3 5 [293624664] [])) .ratio)))))) (.palette 3 5 [141833, 467834192] [])) (.prime (.exponent 5 (.composite (.prime (.exponent 6 (.composite (.composite (.prime (.palette 3 5 [] []) (.composite (.composite (.prime (.palette 3 5 [] []) (.prime (.palette 3 5 [] []) (.composite (.composite (.prime (.palette 3 5 [] []) .ratio)))))))))) (.palette 3 5 [356011443] [])) (.composite (.composite (.prime (.exponent 6 (.composite (.composite (.prime (.palette 3 5 [] []) .ratio))) (.palette 3 5 [279967702] [])) .ratio))))) (.palette 3 5 [135237, 389128786] [])) .ratio))) (.palette 3 5 [9704, 149303, 518410861] [])) (.palette 3 5 [11371, 189368, 833965299] [])) (.palette 3 5 [13752, 251883, 1475477068] [])) (.palette 3 5 [14540, 273826, 1743745626] [])) _ (by decide) (by decide) (by decide)

theorem node_14 : (⟨[⟨3,4,false⟩, ⟨11,1,false⟩, ⟨13,1,false⟩, ⟨23,1,false⟩, ⟨37,1,false⟩],39,3⟩ : Box).ClosedBelow (10^21) :=
  sound (cuts := [(⟨[⟨3,7,true⟩, ⟨11,2,true⟩, ⟨13,1,false⟩, ⟨23,1,false⟩, ⟨37,1,false⟩],39,3⟩ : Box), (⟨[⟨3,7,true⟩, ⟨11,1,true⟩, ⟨13,1,false⟩, ⟨23,1,false⟩, ⟨37,1,false⟩],39,3⟩ : Box), (⟨[⟨3,8,false⟩, ⟨11,1,false⟩, ⟨13,1,false⟩, ⟨23,1,false⟩, ⟨37,1,false⟩],39,3⟩ : Box), (⟨[⟨3,6,true⟩, ⟨11,1,false⟩, ⟨13,1,false⟩, ⟨23,1,false⟩, ⟨37,1,false⟩],39,3⟩ : Box), (⟨[⟨3,5,true⟩, ⟨11,1,false⟩, ⟨13,1,false⟩, ⟨23,1,false⟩, ⟨37,1,false⟩],39,3⟩ : Box)]) (List.forall_mem_cons.mpr ⟨node_9,(List.forall_mem_cons.mpr ⟨node_10,(List.forall_mem_cons.mpr ⟨node_11,(List.forall_mem_cons.mpr ⟨node_12,(List.forall_mem_cons.mpr ⟨node_13,(by simp)⟩)⟩)⟩)⟩)⟩) (.exponent 0 (.exponent 1 (.exponent 2 (.exponent 3 (.exponent 4 (.composite (.prime (.exponent 5 (.prime (.exponent 6 (.composite (.prime (.palette 3 5 [] []) (.composite (.composite (.prime (.palette 3 5 [] []) (.composite (.composite (.prime (.palette 3 5 [] []) (.prime (.palette 3 5 [] []) (.composite (.composite (.prime (.palette 3 5 [] []) .ratio)))))))))))) (.palette 3 5 [1338223387] [])) (.composite (.prime (.exponent 6 (.composite (.composite (.prime (.palette 3 5 [] []) (.composite (.composite (.prime (.palette 3 5 [] []) (.prime (.palette 3 5 [] []) .ratio))))))) (.palette 3 5 [1120133564] [])) .ratio))) (.palette 3 5 [245663, 1403502577] [])) (.prime (.exponent 5 (.composite (.prime (.exponent 6 (.composite (.composite (.prime (.palette 3 5 [] []) .ratio))) (.palette 3 5 [1068034329] [])) .ratio)) (.palette 3 5 [234237, 1167386359] [])) .ratio))) (.palette 3 5 [13996, 258602, 1555232585] [])) (.palette 3 5 [16399, 327996, 2501895899] [])) (.palette 3 5 [19835, 436275, 4426431206] [])) (.palette 3 5 [20970, 474281, 5231236879] [])) (.exponent 0 (.cut 4) (.exponent 0 (.cut 3) (.exponent 0 (.exponent 1 (.cut 1) (.exponent 1 (.cut 0) (.exponent 1 (.exponent 2 (.exponent 3 (.exponent 4 (.composite (.prime (.palette 3 5 [27520, 17613592] []) (.prime (.palette 3 5 [26872, 15365048] [1583124787]) (.composite (.prime (.palette 3 5 [25704, 12465982] [1593333823]) (.composite (.composite (.prime (.palette 3 5 [24205, 9930528] [1284421997]) .ratio)))))))) (.exponent 4 (.palette 3 5 [943, 4524, 476043] []) (.palette 3 5 [283, 743, 12866] [80630009]))) (.exponent 3 (.exponent 4 (.palette 3 5 [1105, 5738, 765808] [171714280669, 44240956567]) (.palette 3 5 [331, 943, 20697] [4808388057, 2033009291])) (.exponent 3 (.palette 3 5 [388, 1196, 33296] [9033980289]) (.exponent 3 (.palette 3 5 [136, 249, 1447] [2912369652621, 2181121211303]) (.palette 3 5 [48, 52, 62] [7323387, 10765681]))))) (.exponent 2 (.exponent 3 (.palette 3 5 [1336, 7632, 1354891] []) (.exponent 3 (.palette 3 5 [470, 1591, 58908] [13003666099]) (.exponent 3 (.palette 3 5 [165, 331, 2561] []) (.palette 3 5 [58, 69, 111] [14983811])))) (.exponent 2 (.palette 3 5 [568, 2116, 104222] [770029283, 405326249]) (.exponent 2 (.palette 3 5 [241, 587, 8017] [24100230191, 22775288333]) (.exponent 2 (.palette 3 5 [102, 162, 616] [27541949441]) (.palette 3 5 [43, 45, 47] [465239, 595397])))))) (.exponent 1 (.exponent 2 (.exponent 3 (.exponent 4 (.composite (.prime (.palette 3 5 [8297, 1601235] []) (.prime (.palette 3 5 [8102, 1396822] [96754079699, 65441592697]) (.composite (.prime (.palette 3 5 [7750, 1133271] [28726964831, 86180894493]) (.composite (.composite (.prime (.palette 3 5 [7298, 902775] [76377643469, 4312284007]) .ratio)))))))) (.exponent 4 (.palette 3 5 [424, 1364, 43276] [1192241880983]) (.palette 3 5 [127, 224, 1169] [1200164953, 642328459]))) (.exponent 3 (.palette 3 5 [496, 1730, 69618] [173129704653, 110422609159, 126784575077]) (.palette 3 5 [174, 360, 3026] [228424411, 315502433, 206965699]))) (.exponent 2 (.exponent 3 (.palette 3 5 [601, 2301, 123171] [10234195167]) (.palette 3 5 [211, 479, 5355] [988918643, 1355611729])) (.exponent 2 (.palette 3 5 [255, 638, 9474] [45242852451, 10006485353, 30019456059]) (.palette 3 5 [108, 177, 728] [22252927, 13934381, 15390943])))) (.exponent 1 (.palette 3 5 [635, 2501, 145566] []) (.exponent 1 (.palette 3 5 [285, 754, 13233] [822217739, 2466653217, 1008167891]) (.exponent 1 (.palette 3 5 [128, 227, 1203] [1742143947, 5226431841]) (.exponent 1 (.palette 3 5 [57, 68, 109] [165933692139, 111097655257, 333292965771]) .size)))))))) (.cut 2))))) _ (by decide) (by decide) (by decide)

theorem box_0 : (⟨[⟨3,3,false⟩, ⟨11,1,false⟩, ⟨13,1,false⟩, ⟨23,1,false⟩, ⟨37,1,false⟩],39,3⟩ : Box).ClosedBelow (10^21) :=
  sound (cuts := [(⟨[⟨3,3,true⟩, ⟨11,1,true⟩, ⟨13,2,false⟩, ⟨23,1,false⟩, ⟨37,1,false⟩],39,3⟩ : Box), (⟨[⟨3,3,true⟩, ⟨11,2,false⟩, ⟨13,1,false⟩, ⟨23,1,false⟩, ⟨37,1,false⟩],39,3⟩ : Box), (⟨[⟨3,4,false⟩, ⟨11,1,false⟩, ⟨13,1,false⟩, ⟨23,1,false⟩, ⟨37,1,false⟩],39,3⟩ : Box)]) (List.forall_mem_cons.mpr ⟨node_1,(List.forall_mem_cons.mpr ⟨node_5,(List.forall_mem_cons.mpr ⟨node_14,(by simp)⟩)⟩)⟩) (.exponent 0 (.exponent 1 (.exponent 2 (.exponent 3 (.exponent 4 .ratio (.exponent 4 (.palette 3 5 [20186, 447911, 4665697757] []) (.exponent 4 (.composite (.prime (.exponent 5 (.palette 3 5 [73636, 126099939] []) (.palette 3 5 [11500, 3075608] [316521329])) .ratio)) (.exponent 4 (.palette 3 5 [1817, 12105, 3408106] []) (.exponent 4 (.palette 3 5 [545, 1990, 92110] []) (.exponent 4 (.palette 3 5 [163, 327, 2489] [11423255411573]) (.exponent 4 (.palette 3 5 [49, 53, 67] [472713648321809]) .size))))))) (.exponent 3 (.exponent 4 (.composite (.prime (.exponent 5 (.prime (.exponent 6 (.palette 3 5 [7505687697] []) (.exponent 6 (.palette 3 5 [174550876] []) (.palette 3 5 [4059322] [79650701]))) .ratio) (.exponent 5 (.palette 3 5 [88723, 183065553] [10653209589, 31959628767]) (.exponent 5 (.palette 3 5 [13856, 4465013] [983287687]) (.exponent 5 (.palette 3 5 [2163, 108902] [67151017844709, 65115331073327]) (.palette 3 5 [337, 2656] [16748829, 3175127]))))) .ratio)) (.exponent 4 (.composite (.prime (.exponent 5 (.palette 3 5 [93396, 202856424] []) (.palette 3 5 [14586, 4947717] [253068051])) .ratio)) (.exponent 4 (.composite (.prime (.palette 3 5 [15354, 5482606] [30086150981, 25770689743]) .ratio)) (.exponent 4 (.palette 3 5 [639, 2524, 148178] []) (.exponent 4 (.palette 3 5 [191, 414, 4004] [391771859967]) (.palette 3 5 [57, 68, 108] [329457, 369011])))))) (.exponent 3 (.exponent 4 (.composite (.prime (.exponent 5 (.palette 3 5 [118458, 326334247] []) (.exponent 5 (.palette 3 5 [18500, 7959371] [302074851769]) (.palette 3 5 [2889, 194131] [83483409]))) .ratio)) (.exponent 4 (.palette 3 5 [2495, 19474, 8819844] []) (.exponent 4 (.palette 3 5 [749, 3201, 238374] [196865975281]) (.exponent 4 (.palette 3 5 [224, 526, 6442] []) (.palette 3 5 [67, 86, 174] [3753049]))))) (.exponent 3 (.exponent 4 (.composite (.prime (.palette 3 5 [24700, 14188445] [10021693421, 5162287943]) .ratio)) (.exponent 4 (.palette 3 5 [877, 4060, 383471] [66551553939]) (.palette 3 5 [263, 667, 10364] [271895229, 160349047]))) (.exponent 3 (.palette 3 5 [1028, 5150, 616888] []) (.exponent 3 (.palette 3 5 [361, 1073, 26821] [62801498309, 15067926767]) (.exponent 3 (.palette 3 5 [127, 223, 1166] [876691068329]) (.exponent 3 (.palette 3 5 [44, 46, 50] [86314686896341, 75553971521983]) .size)))))))) (.cut 0)) (.cut 1)) (.cut 2)) _ (by decide) (by decide) (by decide)
end RankTwelveCertificate

theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H3_R2_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.H2 := by
  have hbox : RankTwelveExport.closed ([(3,3,false), (11,1,false), (13,1,false), (23,1,false), (37,1,false)],39,3) :=
    (RankTwelveExport.closed_iff ([(3,3,false), (11,1,false), (13,1,false), (23,1,false), (37,1,false)],39,3)).mpr RankTwelveCertificate.box_0
  exact hbox
