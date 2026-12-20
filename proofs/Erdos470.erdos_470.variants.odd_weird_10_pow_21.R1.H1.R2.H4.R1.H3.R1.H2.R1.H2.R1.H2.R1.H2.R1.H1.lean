import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1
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

theorem node3945 : (⟨[⟨3,2,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨19,1,true⟩,⟨31,1,true⟩],75,7⟩ : Box).ClosedBelow (10^21) :=
  sound (cuts := []) (by simp) (.composite (.composite (.prime (.exponent 5 (.composite (.prime .primitive (.composite (.composite (.prime .primitive (.composite (.composite (.composite (.prime .primitive (.composite (.prime .primitive (.prime .primitive (.composite (.prime .primitive (.prime (.exponent 6 (.palette 3 3 [195, 224, 270, 389, 1104] []) .size) (.composite (.prime (.exponent 6 (.palette 3 3 [193, 215, 254, 346, 866] []) .size) (.composite (.composite (.composite (.composite (.composite (.composite (.prime (.exponent 6 (.composite (.prime .primitive (.composite (.composite (.prime .primitive (.prime .primitive (.composite (.composite (.composite (.composite (.prime .primitive (.prime .primitive (.composite (.composite (.prime .primitive (.composite (.composite (.prime .primitive (.composite (.prime .primitive (.composite (.composite (.prime .primitive (.composite (.composite (.prime .primitive .size)))))))))))))))))))))))))) .size) (.composite (.prime (.exponent 6 (.palette 3 3 [188, 203, 231, 288, 552] []) .size) (.composite (.composite (.prime (.exponent 6 (.palette 3 3 [186, 200, 221, 269, 461] []) .size) (.prime (.exponent 6 (.palette 3 3 [186, 196, 214, 251, 387] []) .size) (.composite (.composite (.composite (.composite (.prime (.exponent 6 (.palette 3 3 [183, 192, 206, 232, 322] []) .size) (.prime (.exponent 6 (.palette 3 3 [183, 190, 200, 219, 277] []) .size) (.composite (.composite (.prime (.exponent 6 (.palette 3 3 [181, 186, 193, 204, 234] []) .size) (.composite (.composite (.prime (.exponent 6 (.composite (.prime .primitive .size)) .size) .size)))))))))))))))))))))))))))))))))))))))))) .size) (.composite (.prime (.exponent 5 (.palette 3 3 [175, 201, 241, 323, 573, 3071] []) .size) (.composite (.composite (.prime (.exponent 5 (.palette 3 3 [173, 195, 230, 301, 504, 2338] []) .size) (.composite (.composite (.composite (.prime (.exponent 5 (.palette 3 3 [171, 190, 221, 283, 456, 1842] []) .size) (.composite (.prime (.exponent 5 (.palette 3 3 [170, 188, 216, 272, 422, 1407] []) .size) (.prime (.exponent 5 (.composite (.prime (.exponent 6 (.palette 3 3 [185, 212, 262, 376, 1084] []) .size) (.prime (.exponent 6 (.palette 3 3 [185, 209, 247, 340, 847] []) .size) (.composite (.prime (.exponent 6 (.palette 3 3 [183, 201, 233, 303, 664] []) .size) (.composite (.composite (.composite (.composite (.composite (.composite (.prime (.exponent 6 (.composite (.prime .primitive (.composite (.composite (.prime .primitive (.prime .primitive (.composite (.composite (.composite (.composite (.prime .primitive (.prime .primitive (.composite (.composite (.prime .primitive (.composite (.composite (.prime .primitive (.composite (.prime .primitive .size)))))))))))))))))))) .size) (.composite (.prime (.exponent 6 (.palette 3 3 [178, 190, 212, 252, 423] []) .size) (.composite (.composite (.prime (.exponent 6 (.palette 3 3 [176, 187, 203, 235, 353] []) .size) (.prime (.exponent 6 (.palette 3 3 [176, 184, 196, 220, 297] []) .size) (.composite (.composite (.composite (.composite (.prime (.exponent 6 (.palette 3 3 [174, 180, 188, 203, 247] []) .size) (.prime (.exponent 6 (.palette 3 3 [173, 177, 183, 191, 213] []) .size) .size)))))))))))))))))))))))) .size) (.composite (.prime (.exponent 5 (.palette 3 3 [168, 183, 207, 244, 334, 815] []) .size) (.prime (.exponent 5 (.palette 3 3 [167, 181, 198, 228, 295, 627] []) .size) (.composite (.prime (.exponent 5 (.palette 3 3 [166, 176, 189, 211, 261, 459] []) .size) (.composite (.composite (.composite (.composite (.composite (.composite (.prime (.exponent 5 (.composite (.prime (.exponent 6 (.palette 3 3 [171, 181, 197, 227, 343] []) .size) (.composite (.composite (.prime (.exponent 6 (.palette 3 3 [169, 178, 189, 212, 286] []) .size) (.prime (.exponent 6 (.palette 3 3 [169, 174, 183, 198, 241] []) .size) (.composite (.composite (.composite (.composite (.prime (.exponent 6 (.palette 3 3 [166, 171, 176, 183, 200] []) .size) .size))))))))))) .size) (.composite (.prime (.exponent 5 (.palette 3 3 [162, 168, 177, 187, 208, 278] []) .size) (.composite (.composite (.prime (.exponent 5 (.palette 3 3 [161, 166, 171, 178, 190, 223] []) .size) (.prime (.exponent 5 (.palette 3 3 [161, 163, 167, 170, 174, 183] []) .size) .size))))))))))))))))))))))))))))))))) _ (by decide) (by decide) (by decide)

theorem node3946 : (⟨[⟨3,2,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨19,1,true⟩,⟨61,1,true⟩,⟨73,1,false⟩],75,6⟩ : Box).ClosedBelow (10^21) :=
  sound (cuts := []) (by simp) (.exponent 5 (.composite (.composite (.prime (.exponent 6 (.composite (.prime .primitive (.composite (.composite (.prime .primitive (.composite (.composite (.composite (.prime (.exponent 7 (.palette 3 3 [217, 280, 462, 1999] []) .size) (.composite (.prime (.exponent 7 (.palette 3 3 [215, 274, 440, 1779] []) .size) (.prime (.exponent 7 (.palette 3 3 [213, 269, 423, 1590] [58554233631]) .size) (.composite (.prime (.exponent 7 (.palette 3 3 [211, 264, 404, 1289] []) .size) (.prime (.exponent 7 (.palette 3 3 [210, 259, 371, 1053] []) .size) (.composite (.prime (.exponent 7 (.palette 3 3 [209, 246, 338, 838] []) .size) (.composite (.composite (.composite (.composite (.composite (.composite (.prime (.palette 3 3 [203, 234, 307, 681] [335729159]) (.composite (.prime (.exponent 7 (.palette 3 3 [201, 229, 294, 580] []) .size) (.composite (.composite (.prime (.exponent 7 (.palette 3 3 [199, 224, 275, 503] []) .size) (.prime (.palette 3 3 [198, 218, 262, 439] [229851787]) (.composite (.composite (.composite (.composite (.prime (.exponent 7 (.palette 3 3 [195, 212, 247, 374] []) .size) (.prime (.palette 3 3 [194, 208, 236, 334] [717176943]) (.composite (.composite (.prime (.palette 3 3 [192, 203, 224, 292] [1516427149]) (.composite (.composite (.prime (.palette 3 3 [190, 199, 214, 256] [439561011]) (.composite (.prime (.palette 3 3 [189, 195, 204, 230] [959328479]) (.composite (.composite (.prime (.palette 3 3 [187, 191, 196, 201] [87593341]) .size))))))))))))))))))))))))))))))))))))))))))))))) .size) (.composite (.prime (.exponent 6 (.palette 3 3 [183, 219, 287, 485, 2288] []) .size) (.composite (.composite (.prime (.exponent 6 (.palette 3 3 [180, 210, 269, 435, 1774] []) .size) (.composite (.composite (.composite (.prime (.exponent 6 (.palette 3 3 [177, 204, 256, 397, 1449] []) .size) (.composite (.prime (.exponent 6 (.palette 3 3 [175, 201, 248, 374, 1243] []) .size) (.prime (.exponent 6 (.composite (.prime (.exponent 7 (.palette 3 3 [198, 242, 354, 989] []) .size) (.prime (.exponent 7 (.palette 3 3 [197, 237, 325, 808] []) .size) (.composite (.prime (.exponent 7 (.palette 3 3 [195, 225, 296, 642] []) .size) (.composite (.composite (.composite (.composite (.composite (.composite (.prime (.exponent 7 (.palette 3 3 [190, 215, 269, 522] [4414189807]) .size) (.composite (.prime (.exponent 7 (.palette 3 3 [188, 209, 257, 445] []) .size) (.composite (.composite (.prime (.exponent 7 (.palette 3 3 [186, 205, 241, 386] []) .size) (.prime (.exponent 7 (.palette 3 3 [185, 199, 230, 337] []) .size) (.composite (.composite (.composite (.composite (.prime (.palette 3 3 [182, 194, 216, 287] [1364501261]) (.prime (.palette 3 3 [181, 191, 207, 256] [1267556119]) (.composite (.composite (.prime (.palette 3 3 [180, 186, 196, 223] [1750120837]) (.composite (.composite (.prime (.palette 3 3 [178, 182, 187, 196] [1929251643]) .size)))))))))))))))))))))))))))))) .size) (.composite (.prime (.exponent 6 (.palette 3 3 [173, 195, 234, 319, 777] []) .size) (.prime (.exponent 6 (.palette 3 3 [173, 192, 221, 288, 607] []) .size) (.composite (.prime (.exponent 6 (.palette 3 3 [172, 185, 208, 257, 476] []) .size) (.composite (.composite (.composite (.composite (.composite (.composite (.prime (.exponent 6 (.composite (.prime (.palette 3 3 [178, 195, 232, 361] [2072024291]) (.composite (.composite (.prime (.palette 3 3 [176, 191, 217, 313] [1642465953]) (.prime (.exponent 7 (.palette 3 3 [176, 186, 207, 273] []) .size) (.composite (.composite (.composite (.composite (.prime (.palette 3 3 [173, 181, 194, 233] [1313433669]) (.prime (.palette 3 3 [172, 178, 186, 208] [2396204351]) (.palette 3 3 [168, 171, 173, 177, 181] [260157481]))))))))))))) .size) (.composite (.prime (.exponent 6 (.palette 3 3 [167, 175, 189, 214, 303] []) .size) (.composite (.composite (.prime (.exponent 6 (.palette 3 3 [165, 172, 181, 199, 253] []) .size) (.prime (.exponent 6 (.palette 3 3 [165, 169, 176, 186, 213] []) .size) (.composite (.composite (.composite (.composite (.prime (.exponent 6 (.palette 3 3 [162, 165, 169, 172, 177] []) .size) .size)))))))))))))))))))))))))))))))))))))) .size) _ (by decide) (by decide) (by decide)

theorem node3947 : (⟨[⟨3,2,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨19,1,true⟩,⟨61,1,true⟩,⟨67,1,false⟩],69,6⟩ : Box).ClosedBelow (10^21) :=
  sound (cuts := []) (by simp) (.exponent 5 (.composite (.prime (.exponent 6 (.palette 3 3 [192, 244, 356, 739, 6143] []) .size) (.prime (.exponent 6 (.composite (.composite (.prime .primitive (.composite (.prime .primitive (.composite (.composite (.prime .primitive (.composite (.composite (.composite (.prime .primitive (.composite (.prime .primitive (.prime .primitive (.composite (.prime .primitive (.prime .primitive (.composite (.prime (.exponent 7 (.palette 3 3 [217, 260, 367, 988] []) .size) (.composite (.composite (.composite (.composite (.composite (.composite (.prime (.exponent 7 (.palette 3 3 [211, 248, 334, 803] [158326050083]) .size) (.composite (.prime (.exponent 7 (.palette 3 3 [209, 242, 319, 684] []) .size) (.composite (.composite (.prime (.exponent 7 (.palette 3 3 [207, 237, 299, 594] []) .size) (.prime (.exponent 7 (.palette 3 3 [206, 230, 285, 518] []) .size) (.composite (.composite (.composite (.composite (.prime (.palette 3 3 [203, 224, 268, 442] [529758889]) (.prime (.exponent 7 (.palette 3 3 [202, 220, 256, 394] []) .size) (.composite (.composite (.prime (.exponent 7 (.palette 3 3 [200, 215, 244, 344] [71363909313]) .size) (.composite (.composite (.prime (.palette 3 3 [198, 210, 232, 301] [571843327]) (.composite (.prime (.palette 3 3 [197, 206, 221, 271] [736892763]) (.composite (.composite (.prime (.exponent 7 (.palette 3 3 [195, 201, 213, 237] []) .size) (.composite (.composite (.prime (.palette 3 3 [194, 198, 202, 213] [796250799]) .size))))))))))))))))))))))))))))))))))))))))))))))))))))) .size) (.composite (.composite (.prime (.exponent 6 (.composite (.prime .primitive (.composite (.composite (.prime .primitive (.composite (.composite (.composite (.prime .primitive (.composite (.prime (.exponent 7 (.palette 3 3 [219, 282, 459, 1938] []) .size) (.prime (.exponent 7 (.palette 3 3 [218, 277, 442, 1732] [77121658589]) .size) (.composite (.prime (.exponent 7 (.palette 3 3 [216, 272, 422, 1405] []) .size) (.prime (.exponent 7 (.palette 3 3 [215, 267, 387, 1147] []) .size) (.composite (.prime (.exponent 7 (.palette 3 3 [213, 254, 353, 913] []) .size) (.composite (.composite (.composite (.composite (.composite (.composite (.prime (.exponent 7 (.palette 3 3 [207, 241, 321, 742] [63608086421]) .size) (.composite (.prime (.exponent 7 (.palette 3 3 [205, 235, 307, 632] []) .size) (.composite (.composite (.prime (.exponent 7 (.palette 3 3 [203, 231, 287, 549] []) .size) (.prime (.exponent 7 (.palette 3 3 [202, 224, 274, 479] []) .size) (.composite (.composite (.composite (.composite (.prime (.palette 3 3 [199, 218, 258, 408] [475315583]) (.prime (.palette 3 3 [198, 214, 246, 364] [487603917]) (.composite (.composite (.prime (.palette 3 3 [196, 209, 234, 318] [558337831]) (.composite (.composite (.prime (.palette 3 3 [194, 205, 223, 279] [735766809]) (.composite (.prime (.palette 3 3 [193, 201, 213, 251] [482895901]) (.composite (.composite (.prime (.palette 3 3 [192, 196, 204, 219] [133625079]) .size))))))))))))))))))))))))))))))))))))))))))))))) .size) (.composite (.prime (.exponent 6 (.palette 3 3 [186, 223, 295, 506, 2492] []) .size) (.composite (.composite (.prime (.exponent 6 (.palette 3 3 [183, 215, 277, 454, 1933] []) .size) (.composite (.composite (.composite (.prime (.exponent 6 (.palette 3 3 [180, 208, 264, 414, 1578] []) .size) (.composite (.prime (.exponent 6 (.palette 3 3 [179, 205, 255, 391, 1355] []) .size) (.prime (.exponent 6 (.composite (.prime (.exponent 7 (.palette 3 3 [202, 249, 369, 1077] []) .size) (.prime (.exponent 7 (.palette 3 3 [201, 244, 339, 880] []) .size) (.composite (.prime (.palette 3 3 [199, 232, 309, 700] [245813987]) (.composite (.composite (.composite (.composite (.composite (.composite (.prime (.exponent 7 (.palette 3 3 [194, 221, 281, 569] [23155286093]) .size) (.composite (.prime (.palette 3 3 [192, 215, 268, 485] [100648081]) (.composite (.composite (.prime (.palette 3 3 [190, 211, 252, 421] [362519003]) (.prime (.palette 3 3 [189, 205, 240, 367] [147344889]) (.composite (.composite (.composite (.composite (.prime (.palette 3 3 [186, 200, 225, 313] [394531239]) (.prime (.palette 3 3 [185, 196, 216, 279] [1597259461]) (.composite (.composite (.prime (.palette 3 3 [184, 191, 205, 244] [781054223]) (.composite (.composite (.prime (.palette 3 3 [182, 187, 195, 214] [908967217]) (.composite (.prime (.palette 3 3 [181, 184, 186, 192] [646906773]) .size)))))))))))))))))))))))))))))))) .size) (.composite (.prime (.exponent 6 (.palette 3 3 [176, 199, 241, 333, 847] []) .size) (.prime (.exponent 6 (.palette 3 3 [176, 197, 228, 301, 661] []) .size) (.composite (.prime (.exponent 6 (.palette 3 3 [175, 189, 214, 268, 519] []) .size) (.composite (.composite (.composite (.composite (.composite (.composite (.prime (.exponent 6 (.composite (.prime (.exponent 7 (.palette 3 3 [182, 201, 242, 393] []) .size) (.composite (.composite (.prime (.palette 3 3 [180, 197, 227, 341] [1923578467]) (.prime (.palette 3 3 [180, 191, 216, 298] [1976654161]) (.composite (.composite (.composite (.composite (.prime (.palette 3 3 [177, 186, 203, 254] [1738526031]) (.prime (.palette 3 3 [176, 183, 194, 226] [243653949]) (.composite (.composite (.prime (.palette 3 3 [174, 178, 185, 197] [420228727]) .size))))))))))))))) .size) (.composite (.prime (.exponent 6 (.palette 3 3 [169, 179, 195, 223, 331] []) .size) (.composite (.composite (.prime (.exponent 6 (.palette 3 3 [168, 176, 187, 208, 276] []) .size) (.prime (.exponent 6 (.palette 3 3 [167, 173, 181, 194, 232] []) .size) (.composite (.composite (.composite (.composite (.prime (.exponent 6 (.palette 3 3 [165, 169, 173, 179, 193] []) .size) .size))))))))))))))))))))))))))))))))))))))))) .size) _ (by decide) (by decide) (by decide)

theorem node3948 : (⟨[⟨3,2,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨19,1,true⟩,⟨67,1,true⟩],75,7⟩ : Box).ClosedBelow (10^21) :=
  sound (cuts := []) (by simp) (.composite (.composite (.prime (.exponent 5 (.composite (.prime (.exponent 6 (.palette 3 3 [176, 209, 271, 445, 1924] []) .size) (.composite (.composite (.prime (.exponent 6 (.palette 3 3 [174, 201, 254, 399, 1493] []) .size) (.composite (.composite (.composite (.prime (.exponent 6 (.palette 3 3 [171, 195, 242, 364, 1219] []) .size) (.composite (.prime (.exponent 6 (.palette 3 3 [170, 192, 234, 343, 1046] []) .size) (.prime (.exponent 6 (.composite (.prime (.palette 3 3 [189, 228, 325, 832] [1756415547]) (.prime (.palette 3 3 [189, 224, 298, 679] [1573041581]) (.composite (.prime (.exponent 7 (.palette 3 3 [187, 213, 272, 540] []) .size) (.composite (.composite (.composite (.composite (.composite (.composite (.prime (.exponent 7 (.palette 3 3 [181, 203, 247, 439] [266987507927]) .size) (.composite (.prime (.palette 3 3 [180, 197, 236, 374] [1308866659]) (.composite (.composite (.prime (.palette 3 3 [178, 194, 221, 325] [323862817]) (.prime (.palette 3 3 [177, 188, 211, 283] [1961616411]) (.composite (.composite (.composite (.composite (.prime (.palette 3 3 [174, 183, 198, 241] [313575621]) (.prime (.palette 3 3 [174, 180, 189, 215] [2133042879]) (.composite (.composite (.prime (.palette 3 3 [172, 175, 180, 188] [1376937597]) .size))))))))))))))))))))))))))) .size) (.composite (.prime (.exponent 6 (.palette 3 3 [168, 187, 221, 292, 654] []) .size) (.prime (.exponent 6 (.palette 3 3 [167, 184, 209, 264, 511] []) .size) (.composite (.prime (.exponent 6 (.palette 3 3 [166, 177, 196, 236, 400] []) .size) (.composite (.composite (.composite (.composite (.composite (.composite (.prime (.exponent 6 (.composite (.prime (.palette 3 3 [171, 184, 212, 303] [55092651]) (.composite (.composite (.prime (.exponent 7 (.palette 3 3 [169, 181, 199, 263] []) .size) (.prime (.palette 3 3 [168, 176, 190, 230] [1823279779]) (.composite (.composite (.composite (.composite (.prime (.palette 3 3 [165, 171, 178, 196] [2439665469]) (.palette 3 3 [162, 165, 168, 170, 175] [1423754881])))))))))))) .size) (.composite (.prime (.exponent 6 (.palette 3 3 [161, 168, 179, 196, 255] []) .size) (.composite (.composite (.prime (.exponent 6 (.palette 3 3 [159, 165, 171, 183, 213] []) .size) (.prime (.exponent 6 (.palette 3 3 [159, 162, 166, 170, 179] []) .size) .size)))))))))))))))))))))))))))))) .size) (.composite (.prime (.exponent 5 (.palette 3 3 [154, 172, 199, 250, 389, 1421] []) .size) (.composite (.composite (.prime (.exponent 5 (.palette 3 3 [152, 167, 189, 232, 343, 1082] []) .size) (.composite (.composite (.composite (.prime (.exponent 5 (.palette 3 3 [150, 163, 183, 218, 310, 852] []) .size) (.composite (.prime (.exponent 5 (.palette 3 3 [149, 161, 178, 210, 287, 651] []) .size) (.prime (.exponent 5 (.composite (.prime (.exponent 6 (.palette 3 3 [159, 175, 202, 256, 501] []) .size) (.prime (.exponent 6 (.palette 3 3 [158, 172, 191, 231, 392] []) .size) (.composite (.prime (.exponent 6 (.palette 3 3 [157, 166, 180, 206, 307] []) .size) (.composite (.composite (.composite (.composite (.composite (.composite (.prime (.exponent 6 (.composite (.prime (.palette 3 3 [160, 169, 186, 233] [3653276403]) (.composite (.composite (.prime (.palette 3 3 [158, 165, 174, 202] [2558725969]) (.prime (.palette 3 3 [158, 161, 166, 176] [490058027]) .size)))))) .size) (.composite (.prime (.exponent 6 (.palette 3 3 [153, 157, 164, 172, 196] []) .size) (.composite (.composite (.prime (.exponent 6 (.palette 3 3 [151, 155, 157, 160, 163] []) .size) .size))))))))))))))))) .size) (.composite (.prime (.exponent 5 (.palette 3 3 [148, 157, 171, 189, 227, 377] []) .size) (.prime (.exponent 5 (.palette 3 3 [147, 155, 164, 176, 200, 290] []) .size) (.composite (.prime (.exponent 5 (.palette 3 3 [146, 151, 156, 163, 177, 212] []) .size) (.composite (.composite (.composite (.composite (.composite (.composite (.prime (.exponent 5 (.composite (.prime (.exponent 6 (.palette 3 3 [146, 149, 152, 154, 159] []) .size) .size)) .size) .size))))))))))))))))))))))))))) _ (by decide) (by decide) (by decide)

theorem node3949 : (⟨[⟨3,2,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨19,1,true⟩],69,8⟩ : Box).ClosedBelow (10^21) :=
  sound (cuts := []) (by simp) (.composite (.prime (.exponent 4 (.palette 3 3 [140, 156, 179, 217, 292, 508, 2562] []) .size) (.prime (.exponent 4 (.composite (.composite (.prime (.exponent 5 (.composite (.prime (.exponent 6 (.palette 3 3 [173, 205, 263, 426, 1766] []) .size) (.composite (.composite (.prime (.exponent 6 (.palette 3 3 [171, 197, 247, 382, 1370] []) .size) (.composite (.composite (.composite (.prime (.exponent 6 (.palette 3 3 [168, 191, 235, 349, 1118] []) .size) (.composite (.prime (.exponent 6 (.palette 3 3 [167, 188, 227, 329, 960] []) .size) (.prime (.exponent 6 (.composite (.prime (.palette 3 3 [185, 222, 311, 763] [1952475113]) (.prime (.palette 3 3 [185, 218, 285, 623] [177833999]) (.composite (.prime (.palette 3 3 [183, 207, 260, 496] [126207507]) (.composite (.composite (.composite (.composite (.composite (.composite (.prime (.palette 3 3 [178, 197, 236, 403] [2552520733]) (.composite (.prime (.palette 3 3 [176, 192, 226, 343] [363033761]) (.composite (.composite (.prime (.palette 3 3 [174, 188, 212, 298] [2160559243]) (.prime (.palette 3 3 [174, 183, 202, 260] [1871506569]) (.composite (.composite (.composite (.composite (.prime (.palette 3 3 [171, 178, 190, 222] [577019159]) (.prime (.palette 3 3 [170, 175, 181, 198] [552414741]) .size)))))))))))))))))))))))) .size) (.composite (.prime (.exponent 6 (.palette 3 3 [165, 183, 215, 280, 600] []) .size) (.prime (.exponent 6 (.palette 3 3 [164, 180, 203, 253, 469] []) .size) (.composite (.prime (.exponent 6 (.palette 3 3 [163, 174, 191, 226, 367] []) .size) (.composite (.composite (.composite (.composite (.composite (.composite (.prime (.exponent 6 (.composite (.prime (.palette 3 3 [167, 179, 203, 278] [1411379129]) (.composite (.composite (.prime (.palette 3 3 [165, 175, 191, 242] [2914203027]) (.prime (.palette 3 3 [165, 171, 182, 211] [2282636641]) (.composite (.composite (.composite (.composite (.prime (.palette 3 3 [162, 166, 171, 180] [2129439551]) .size))))))))))) .size) (.composite (.prime (.exponent 6 (.palette 3 3 [158, 164, 174, 188, 234] []) .size) (.composite (.composite (.prime (.exponent 6 (.palette 3 3 [157, 162, 166, 175, 195] []) .size) .size))))))))))))))))))))))))))))) .size) (.composite (.prime (.exponent 5 (.palette 3 3 [152, 169, 195, 243, 373, 1304] []) .size) (.composite (.composite (.prime (.exponent 5 (.palette 3 3 [150, 164, 185, 226, 329, 993] []) .size) (.composite (.composite (.composite (.prime (.exponent 5 (.palette 3 3 [148, 160, 179, 212, 297, 782] []) .size) (.composite (.prime (.exponent 5 (.palette 3 3 [147, 158, 174, 204, 275, 597] []) .size) (.prime (.exponent 5 (.composite (.prime (.exponent 6 (.palette 3 3 [156, 171, 197, 245, 460] []) .size) (.prime (.exponent 6 (.palette 3 3 [156, 169, 186, 222, 359] []) .size) (.composite (.prime (.exponent 6 (.palette 3 3 [154, 162, 175, 198, 282] []) .size) (.composite (.composite (.composite (.composite (.composite (.composite (.prime (.exponent 6 (.composite (.prime (.palette 3 3 [156, 164, 178, 213] [2774952657]) (.composite (.composite (.prime (.palette 3 3 [155, 161, 167, 185] [1815881371]) .size))))) .size) (.composite (.prime (.exponent 6 (.palette 3 3 [150, 154, 159, 164, 179] []) .size) .size)))))))))))))) .size) (.composite (.prime (.exponent 5 (.palette 3 3 [146, 154, 167, 183, 217, 346] []) .size) (.prime (.exponent 5 (.palette 3 3 [145, 153, 160, 171, 192, 266] []) .size) (.composite (.prime (.exponent 5 (.palette 3 3 [144, 148, 153, 159, 170, 195] []) .size) .size)))))))))))))))))))) .size) (.composite (.composite (.prime (.exponent 4 (.composite (.prime (.exponent 5 (.palette 3 3 [150, 167, 191, 236, 359, 1205] []) .size) (.composite (.composite (.prime (.exponent 5 (.palette 3 3 [148, 161, 182, 220, 316, 917] []) .size) (.composite (.composite (.composite (.prime (.exponent 5 (.palette 3 3 [146, 157, 175, 207, 285, 722] []) .size) (.composite (.prime (.exponent 5 (.palette 3 3 [145, 156, 171, 199, 264, 552] []) .size) (.prime (.exponent 5 (.composite (.prime (.exponent 6 (.palette 3 3 [154, 168, 192, 236, 425] []) .size) (.prime (.exponent 6 (.palette 3 3 [153, 165, 181, 213, 332] []) .size) (.composite (.prime (.exponent 6 (.palette 3 3 [152, 159, 170, 190, 260] []) .size) (.composite (.composite (.composite (.composite (.composite (.composite (.prime (.exponent 6 (.composite (.prime (.palette 3 3 [153, 159, 171, 197] [3339487639]) (.composite (.composite (.prime (.palette 3 3 [152, 156, 160, 171] [1317659357]) .size))))) .size) (.composite (.prime (.exponent 6 (.palette 3 3 [148, 151, 155, 158, 166] []) .size) .size)))))))))))))) .size) (.composite (.prime (.exponent 5 (.palette 3 3 [144, 152, 164, 179, 209, 320] []) .size) (.prime (.exponent 5 (.palette 3 3 [143, 150, 157, 167, 185, 246] []) .size) (.composite (.prime (.exponent 5 (.palette 3 3 [142, 146, 150, 155, 163, 180] []) .size) .size))))))))))))))))) .size) (.composite (.prime (.exponent 4 (.palette 3 3 [137, 147, 160, 179, 216, 308, 873] []) .size) (.composite (.composite (.prime (.exponent 4 (.palette 3 3 [135, 143, 154, 170, 199, 269, 641] []) .size) (.composite (.composite (.composite (.prime (.exponent 4 (.palette 3 3 [134, 140, 149, 162, 186, 238, 449] []) .size) (.composite (.prime (.exponent 4 (.palette 3 3 [133, 139, 146, 158, 176, 208, 332] []) .size) (.prime (.exponent 4 (.composite (.prime (.exponent 5 (.palette 3 3 [137, 144, 153, 163, 183, 245] []) .size) (.prime (.exponent 5 (.palette 3 3 [137, 143, 147, 153, 162, 188] []) .size) .size))) .size) (.composite (.prime (.exponent 4 (.palette 3 3 [132, 136, 141, 145, 151, 159, 181] []) .size) .size)))))))))))))))))))) _ (by decide) (by decide) (by decide)

theorem node3950 : (⟨[⟨3,2,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨19,1,true⟩,⟨61,1,false⟩],63,7⟩ : Box).ClosedBelow (10^21) :=
  sound (cuts := [(⟨[⟨3,2,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨19,1,true⟩,⟨61,1,true⟩,⟨67,1,false⟩],69,6⟩ : Box),(⟨[⟨3,2,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨19,1,true⟩,⟨61,1,true⟩,⟨73,1,false⟩],75,6⟩ : Box)]) (List.forall_mem_cons.mpr ⟨node3947,(List.forall_mem_cons.mpr ⟨node3946,(by simp)⟩)⟩) (.exponent 4 (.composite (.composite (.prime (.cut 0) (.composite (.prime (.exponent 5 (.palette 3 3 [161, 188, 234, 332, 641, 4243] []) .size) (.prime (.cut 1) (.composite (.composite (.prime (.exponent 5 (.composite (.prime (.exponent 6 (.palette 3 3 [180, 214, 280, 466, 2114] []) .size) (.composite (.composite (.prime (.exponent 6 (.palette 3 3 [177, 206, 262, 418, 1640] []) .size) (.composite (.composite (.composite (.prime (.exponent 6 (.palette 3 3 [174, 200, 249, 382, 1339] []) .size) (.composite (.prime (.exponent 6 (.palette 3 3 [173, 197, 241, 360, 1149] []) .size) (.prime (.exponent 6 (.composite (.prime (.palette 3 3 [194, 235, 340, 914] [98755909]) (.prime (.exponent 7 (.palette 3 3 [193, 231, 312, 746] []) .size) (.composite (.prime (.exponent 7 (.palette 3 3 [191, 220, 285, 594] []) .size) (.composite (.composite (.composite (.composite (.composite (.composite (.prime (.exponent 7 (.palette 3 3 [186, 209, 259, 482] [224253132969]) .size) (.composite (.prime (.palette 3 3 [184, 204, 247, 411] [1276466973]) (.composite (.composite (.prime (.exponent 7 (.palette 3 3 [182, 200, 232, 357] []) .size) (.prime (.palette 3 3 [182, 194, 221, 311] [245839717]) (.composite (.composite (.composite (.composite (.prime (.palette 3 3 [179, 189, 208, 265] [2029587387]) (.prime (.palette 3 3 [178, 186, 198, 237] [311570113]) (.composite (.composite (.prime (.palette 3 3 [176, 181, 189, 206] [2035513859]) (.palette 3 3 [172, 175, 177, 180, 181] [1983304663])))))))))))))))))))))))))))) .size) (.composite (.prime (.exponent 6 (.palette 3 3 [171, 191, 228, 306, 718] []) .size) (.prime (.exponent 6 (.palette 3 3 [170, 189, 215, 277, 561] []) .size) (.composite (.prime (.exponent 6 (.palette 3 3 [169, 182, 203, 247, 440] []) .size) (.composite (.composite (.composite (.composite (.composite (.composite (.prime (.exponent 6 (.composite (.prime (.palette 3 3 [175, 190, 223, 333] [1464163797]) (.composite (.composite (.prime (.palette 3 3 [173, 186, 209, 289] [1342205511]) (.prime (.palette 3 3 [172, 181, 199, 252] [2538939613]) (.composite (.composite (.composite (.composite (.prime (.palette 3 3 [169, 176, 187, 215] [259205443]) (.prime (.palette 3 3 [169, 173, 179, 192] [203300057]) .size)))))))))))) .size) (.composite (.prime (.exponent 6 (.palette 3 3 [164, 172, 184, 205, 280] []) .size) (.composite (.composite (.prime (.exponent 6 (.palette 3 3 [162, 169, 177, 191, 234] []) .size) (.prime (.exponent 6 (.palette 3 3 [162, 166, 171, 179, 196] []) .size) .size)))))))))))))))))))))))))))))) .size) (.composite (.prime (.exponent 5 (.palette 3 3 [157, 175, 204, 258, 408, 1560] []) .size) (.composite (.composite (.prime (.exponent 5 (.palette 3 3 [155, 170, 194, 240, 359, 1188] []) .size) (.composite (.composite (.composite (.prime (.exponent 5 (.palette 3 3 [153, 166, 187, 225, 325, 936] []) .size) (.composite (.prime (.exponent 5 (.palette 3 3 [151, 164, 182, 217, 301, 715] []) .size) (.prime (.exponent 5 (.composite (.prime (.exponent 6 (.palette 3 3 [162, 179, 209, 268, 551] []) .size) (.prime (.exponent 6 (.palette 3 3 [161, 176, 197, 242, 430] []) .size) (.composite (.prime (.exponent 6 (.palette 3 3 [160, 170, 185, 216, 337] []) .size) (.composite (.composite (.composite (.composite (.composite (.composite (.prime (.exponent 6 (.composite (.prime (.palette 3 3 [164, 174, 195, 256] [2774328461]) (.composite (.composite (.prime (.palette 3 3 [162, 170, 183, 222] [2552578863]) (.prime (.palette 3 3 [161, 166, 174, 193] [342168149]) .size)))))) .size) (.composite (.prime (.exponent 6 (.palette 3 3 [155, 161, 169, 180, 215] []) .size) (.composite (.composite (.prime (.exponent 6 (.palette 3 3 [154, 158, 162, 167, 179] []) .size) .size))))))))))))))))) .size) (.composite (.prime (.exponent 5 (.palette 3 3 [150, 160, 175, 195, 238, 414] []) .size) (.prime (.exponent 5 (.palette 3 3 [150, 158, 167, 182, 210, 319] []) .size) (.composite (.prime (.exponent 5 (.palette 3 3 [149, 154, 160, 169, 186, 233] []) .size) (.composite (.composite (.composite (.composite (.composite (.composite (.prime (.exponent 5 (.composite (.prime (.exponent 6 (.palette 3 3 [149, 152, 157, 162, 174] []) .size) .size)) .size) .size))))))))))))))))))))))))))))))))) (.exponent 4 (.palette 3 3 [79, 82, 84, 87, 90, 94, 100] []) .size)) _ (by decide) (by decide) (by decide)

theorem node3951 : (⟨[⟨3,2,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨19,1,true⟩],43,8⟩ : Box).ClosedBelow (10^21) :=
  sound (cuts := [(⟨[⟨3,2,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨19,1,true⟩,⟨61,1,false⟩],63,7⟩ : Box),(⟨[⟨3,2,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨19,1,true⟩,⟨67,1,true⟩],75,7⟩ : Box),(⟨[⟨3,2,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨19,1,true⟩],69,8⟩ : Box)]) (List.forall_mem_cons.mpr ⟨node3950,(List.forall_mem_cons.mpr ⟨node3948,(List.forall_mem_cons.mpr ⟨node3949,(by simp)⟩)⟩)⟩) (.prime (.exponent 4 (.palette 3 3 [150, 183, 234, 331, 581, 1714, 41414] []) (.exponent 4 (.palette 3 3 [88, 97, 110, 129, 166, 261, 963] []) .size)) (.composite (.prime (.exponent 4 (.palette 3 3 [148, 176, 220, 303, 501, 1334, 24395] []) (.exponent 4 (.composite (.composite (.prime (.exponent 5 (.palette 3 3 [93, 101, 115, 139, 194, 519] []) .size) (.composite (.composite (.prime (.exponent 5 (.palette 3 3 [91, 99, 109, 126, 165, 348] []) .size) (.prime (.palette 3 3 [90, 96, 104, 117, 143, 247] []) (.composite (.composite (.prime (.exponent 5 (.composite (.prime (.exponent 6 (.palette 3 3 [93, 99, 107, 122, 169] []) .size) (.prime (.exponent 6 (.palette 3 3 [93, 97, 102, 109, 124] [12548872329]) .size) .size))) .size) (.composite (.prime (.exponent 5 (.palette 3 3 [88, 92, 95, 100, 106, 117] []) .size) .size)))))))))))) .size)) (.composite (.composite (.prime (.exponent 4 (.palette 3 3 [146, 170, 208, 277, 437, 1070, 14513] []) (.exponent 4 (.palette 3 3 [82, 87, 94, 102, 116, 147, 273] []) .size)) (.composite (.composite (.prime (.exponent 4 (.palette 3 3 [144, 166, 199, 258, 393, 877, 9267] []) (.exponent 4 (.prime (.exponent 5 (.composite (.composite (.prime (.exponent 6 (.palette 3 3 [88, 93, 100, 114, 157] [51009160653]) .size) (.composite (.prime (.exponent 6 (.palette 3 3 [87, 91, 95, 102, 118] []) .size) .size))))) .size) (.composite (.composite (.prime (.exponent 5 (.composite (.prime (.exponent 6 (.palette 3 3 [85, 89, 92, 97, 107] []) .size) .size)) .size) .size)))) .size)) (.prime (.cut 0) (.composite (.composite (.prime (.exponent 4 (.composite (.prime (.exponent 5 (.palette 3 3 [158, 185, 229, 321, 612, 3863] []) .size) (.prime (.exponent 5 (.composite (.composite (.prime (.exponent 6 (.composite (.prime (.exponent 7 (.palette 3 3 [220, 298, 523, 2715] []) .size) (.composite (.composite (.prime (.exponent 7 (.palette 3 3 [216, 283, 474, 2188] []) .size) (.composite (.composite (.composite (.prime (.exponent 7 (.palette 3 3 [212, 271, 441, 1820] []) .size) (.composite (.prime (.exponent 7 (.palette 3 3 [210, 266, 420, 1620] []) .size) (.prime (.exponent 7 (.palette 3 3 [209, 261, 404, 1447] [120284792673]) .size) (.composite (.prime (.palette 3 3 [207, 256, 386, 1174] [190389717]) (.prime (.exponent 7 (.palette 3 3 [206, 251, 354, 959] []) .size) (.composite (.prime (.exponent 7 (.palette 3 3 [204, 239, 323, 763] []) .size) (.composite (.composite (.composite (.composite (.composite (.composite (.prime (.exponent 7 (.palette 3 3 [198, 227, 293, 620] [101562418297]) .size) (.composite (.prime (.exponent 7 (.palette 3 3 [196, 222, 280, 528] []) .size) (.composite (.composite (.prime (.exponent 7 (.palette 3 3 [194, 217, 263, 458] []) .size) (.prime (.exponent 7 (.palette 3 3 [193, 211, 250, 400] []) .size) (.composite (.composite (.composite (.composite (.prime (.palette 3 3 [190, 205, 235, 341] [1642783531]) (.prime (.exponent 7 (.palette 3 3 [189, 202, 225, 304] []) .size) (.composite (.composite (.prime (.palette 3 3 [188, 197, 214, 265] [1292410867]) (.composite (.composite (.prime (.palette 3 3 [186, 193, 204, 233] [1224289613]) (.composite (.prime (.palette 3 3 [185, 189, 194, 209] [703601057]) .size)))))))))))))))))))))))))))))))))))))))))))) .size) (.composite (.prime (.exponent 6 (.palette 3 3 [179, 214, 278, 463, 2083] []) .size) (.composite (.composite (.prime (.exponent 6 (.palette 3 3 [177, 205, 261, 415, 1615] []) .size) (.composite (.composite (.composite (.prime (.exponent 6 (.palette 3 3 [174, 199, 248, 379, 1319] []) .size) (.composite (.prime (.exponent 6 (.palette 3 3 [172, 196, 240, 357, 1132] []) .size) (.prime (.exponent 6 (.composite (.prime (.palette 3 3 [193, 234, 338, 900] [58229901]) (.prime (.palette 3 3 [192, 230, 310, 735] [137053003]) (.composite (.prime (.palette 3 3 [191, 219, 283, 585] [1750535519]) (.composite (.composite (.composite (.composite (.composite (.composite (.prime (.exponent 7 (.palette 3 3 [185, 208, 257, 475] [120352194961]) .size) (.composite (.prime (.exponent 7 (.palette 3 3 [184, 203, 245, 405] []) .size) (.composite (.composite (.prime (.palette 3 3 [182, 199, 230, 351] [1920597431]) (.prime (.palette 3 3 [181, 193, 219, 307] [1501408173]) (.composite (.composite (.composite (.composite (.prime (.exponent 7 (.palette 3 3 [178, 188, 206, 261] []) .size) (.prime (.palette 3 3 [177, 185, 197, 233] [1612771177]) (.composite (.composite (.prime (.palette 3 3 [176, 180, 187, 203] [414081531]) .size))))))))))))))))))))))))))) .size) (.composite (.prime (.exponent 6 (.palette 3 3 [170, 191, 227, 304, 708] []) .size) (.prime (.exponent 6 (.palette 3 3 [170, 188, 214, 275, 553] []) .size) (.composite (.prime (.exponent 6 (.palette 3 3 [168, 181, 202, 245, 433] []) .size) (.composite (.composite (.composite (.composite (.composite (.composite (.prime (.exponent 6 (.composite (.prime (.palette 3 3 [174, 189, 221, 328] [172710813]) (.composite (.composite (.prime (.palette 3 3 [172, 185, 207, 285] [2375195359]) (.prime (.palette 3 3 [172, 180, 197, 249] [2437402597]) (.composite (.composite (.composite (.composite (.prime (.palette 3 3 [169, 175, 186, 212] [61932347]) (.prime (.palette 3 3 [168, 172, 177, 189] [433749313]) .size)))))))))))) .size) (.composite (.prime (.exponent 6 (.palette 3 3 [163, 171, 183, 204, 276] []) .size) (.composite (.composite (.prime (.exponent 6 (.palette 3 3 [162, 168, 176, 190, 230] []) .size) (.prime (.exponent 6 (.palette 3 3 [162, 165, 170, 177, 194] []) .size) .size))))))))))))))))))))))))))))))))) .size) (.cut 1)))) .size) (.cut 2)))))))))))))) _ (by decide) (by decide) (by decide)

theorem node3952 : (⟨[⟨3,2,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨19,1,true⟩,⟨31,1,false⟩],33,7⟩ : Box).ClosedBelow (10^21) :=
  sound (cuts := [(⟨[⟨3,2,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨19,1,true⟩,⟨31,1,true⟩],75,7⟩ : Box)]) (List.forall_mem_cons.mpr ⟨node3945,(by simp)⟩) (.exponent 4 (.composite (.composite (.prime .primitive (.composite (.prime .primitive (.prime .primitive (.composite (.prime (.exponent 5 (.palette 3 3 [193, 250, 359, 648, 2019, 57446] []) (.exponent 5 (.composite (.composite (.prime .primitive (.composite (.composite (.prime .primitive (.prime .primitive (.composite (.composite (.prime .primitive (.composite (.prime .primitive (.prime .primitive (.composite (.composite (.prime .primitive (.composite (.prime .primitive (.composite (.composite (.prime .primitive .size))))))))))))))))))))) .size)) (.composite (.composite (.prime (.exponent 5 (.palette 3 3 [189, 239, 336, 576, 1643, 36986] []) (.exponent 5 (.palette 3 3 [97, 108, 124, 153, 225, 697] []) .size)) (.composite (.composite (.prime (.exponent 5 (.palette 3 3 [186, 232, 317, 523, 1400, 24813] []) (.exponent 5 (.prime .primitive (.composite (.composite (.prime .primitive (.composite (.prime .primitive (.prime .primitive (.composite (.composite (.prime .primitive .size)))))))))) .size)) (.prime (.exponent 5 (.palette 3 3 [185, 226, 303, 487, 1209, 17638] []) (.exponent 5 (.palette 3 3 [93, 99, 108, 123, 154, 289] []) .size)) (.composite (.composite (.prime (.exponent 5 (.composite (.prime .primitive (.prime .primitive (.composite (.composite (.prime .primitive (.composite (.prime .primitive (.composite (.composite (.prime .primitive (.composite (.composite (.composite (.prime .primitive (.composite (.prime .primitive (.prime .primitive (.composite (.prime .primitive (.prime .primitive (.composite (.prime .primitive (.composite (.composite (.composite (.composite (.composite (.composite (.prime .primitive (.composite (.prime .primitive (.composite (.composite (.prime .primitive (.prime .primitive (.composite (.composite (.composite (.composite (.prime (.exponent 6 (.palette 3 3 [189, 200, 217, 252, 380] []) .size) (.prime (.exponent 6 (.palette 3 3 [189, 198, 211, 238, 327] []) .size) (.composite (.composite (.prime (.exponent 6 (.composite (.composite (.prime .primitive (.composite (.prime .primitive (.composite (.composite (.prime .primitive .size)))))))) .size) (.composite (.composite (.prime (.exponent 6 (.composite (.prime .primitive (.composite (.composite (.prime .primitive .size))))) .size) (.composite (.prime (.exponent 6 (.palette 3 3 [185, 188, 191, 197, 204] []) .size) .size)))))))))))))))))))))))))))))))))))))))))))))))))) (.exponent 5 (.palette 3 3 [90, 94, 101, 110, 126, 180] []) .size)) (.composite (.prime (.exponent 5 (.palette 3 3 [180, 216, 278, 416, 899, 8350] []) (.exponent 5 (.prime .primitive .size) .size)) (.prime (.exponent 5 (.composite (.composite (.prime .primitive (.composite (.prime .primitive (.composite (.composite (.prime .primitive (.composite (.composite (.composite (.prime .primitive (.composite (.prime .primitive (.prime .primitive (.composite (.prime .primitive (.prime .primitive (.composite (.prime .primitive (.composite (.composite (.composite (.composite (.composite (.composite (.prime (.exponent 6 (.composite (.prime .primitive (.composite (.composite (.prime .primitive (.prime .primitive (.composite (.composite (.composite (.composite (.prime .primitive (.prime .primitive (.composite (.composite (.prime .primitive (.composite (.composite (.prime .primitive (.composite (.prime .primitive (.composite (.composite (.prime .primitive (.composite (.composite (.prime .primitive (.prime .primitive .size))))))))))))))))))))))))))) .size) (.composite (.prime (.exponent 6 (.palette 3 3 [191, 207, 237, 300, 597] []) .size) (.composite (.composite (.prime (.exponent 6 (.palette 3 3 [189, 204, 227, 279, 498] []) .size) (.prime (.exponent 6 (.palette 3 3 [189, 200, 220, 261, 419] []) .size) (.composite (.composite (.composite (.composite (.prime (.exponent 6 (.palette 3 3 [186, 196, 211, 241, 349] []) .size) (.prime (.exponent 6 (.palette 3 3 [185, 193, 205, 228, 300] []) .size) (.composite (.composite (.prime (.exponent 6 (.composite (.composite (.prime .primitive (.composite (.prime .primitive (.composite (.composite (.prime .primitive .size)))))))) .size) (.composite (.composite (.prime (.exponent 6 (.composite (.prime .primitive .size)) .size) .size))))))))))))))))))))))))))))))))))))))))))))) .size) (.cut 0)))))))))))))))))))))) (.exponent 4 (.palette 3 3 [96, 113, 139, 186, 295, 697, 8243] []) (.exponent 4 (.composite (.composite (.prime .primitive (.composite (.prime .primitive (.prime .primitive .size)))))) .size))) _ (by decide) (by decide) (by decide)

theorem node3953 : (⟨[⟨3,2,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨31,1,true⟩,⟨37,1,true⟩,⟨67,1,false⟩],69,6⟩ : Box).ClosedBelow (10^21) :=
  sound (cuts := []) (by simp) (.exponent 5 (.composite (.prime (.exponent 6 (.palette 3 3 [192, 245, 357, 743, 6208] []) .size) (.prime (.exponent 6 (.palette 3 3 [191, 238, 339, 663, 4544] []) .size) (.composite (.composite (.prime (.exponent 6 (.composite (.prime (.exponent 7 (.palette 3 3 [231, 318, 575, 3284] []) .size) (.composite (.composite (.prime (.exponent 7 (.palette 3 3 [227, 301, 522, 2646] []) .size) (.composite (.composite (.composite (.prime (.exponent 7 (.palette 3 3 [222, 289, 485, 2201] []) .size) (.composite (.prime (.exponent 7 (.palette 3 3 [220, 283, 462, 1958] []) .size) (.prime (.exponent 7 (.palette 3 3 [219, 278, 444, 1750] [34732961073]) .size) (.composite (.prime (.exponent 7 (.palette 3 3 [217, 273, 424, 1420] []) .size) (.prime (.exponent 7 (.palette 3 3 [216, 268, 389, 1159] []) .size) (.composite (.prime (.exponent 7 (.palette 3 3 [214, 254, 355, 922] []) .size) (.composite (.composite (.composite (.composite (.composite (.composite (.prime (.exponent 7 (.palette 3 3 [207, 242, 322, 750] [20628731337]) .size) (.composite (.prime (.exponent 7 (.palette 3 3 [206, 236, 308, 639] []) .size) (.composite (.composite (.prime (.exponent 7 (.palette 3 3 [204, 231, 289, 554] []) .size) (.prime (.exponent 7 (.palette 3 3 [203, 225, 275, 484] []) .size) (.composite (.composite (.composite (.composite (.prime (.palette 3 3 [199, 219, 259, 412] [314516251]) (.prime (.palette 3 3 [199, 215, 248, 368] [328574689]) (.composite (.composite (.prime (.palette 3 3 [197, 210, 235, 321] [754211427]) (.composite (.composite (.prime (.palette 3 3 [195, 205, 224, 281] [684242653]) (.composite (.prime (.palette 3 3 [194, 201, 214, 253] [618419057]) (.composite (.composite (.prime (.palette 3 3 [192, 197, 205, 222] [612877683]) (.composite (.composite (.prime (.palette 3 3 [190, 194, 195, 199] [1261081581]) .size)))))))))))))))))))))))))))))))))))))))))))))))))) .size) (.composite (.prime (.exponent 6 (.palette 3 3 [186, 224, 297, 509, 2519] []) .size) (.composite (.composite (.prime (.exponent 6 (.palette 3 3 [184, 215, 278, 457, 1953] []) .size) (.composite (.composite (.composite (.prime (.exponent 6 (.palette 3 3 [180, 209, 264, 417, 1595] []) .size) (.composite (.prime (.exponent 6 (.palette 3 3 [179, 206, 256, 393, 1369] []) .size) (.prime (.exponent 6 (.composite (.prime (.palette 3 3 [203, 250, 371, 1089] [258589]) (.prime (.palette 3 3 [202, 245, 341, 889] [164355387]) (.composite (.prime (.exponent 7 (.palette 3 3 [200, 233, 311, 707] []) .size) (.composite (.composite (.composite (.composite (.composite (.composite (.prime (.exponent 7 (.palette 3 3 [194, 222, 282, 575] [140815105633]) .size) (.composite (.prime (.palette 3 3 [193, 216, 270, 490] [300604725]) (.composite (.composite (.prime (.exponent 7 (.palette 3 3 [190, 212, 253, 425] []) .size) (.prime (.palette 3 3 [190, 206, 241, 371] [1763169085]) (.composite (.composite (.composite (.composite (.prime (.palette 3 3 [187, 200, 227, 316] [1392735971]) (.prime (.palette 3 3 [186, 197, 217, 282] [1563820985]) (.composite (.composite (.prime (.palette 3 3 [184, 192, 206, 246] [558435051]) (.composite (.composite (.prime (.palette 3 3 [182, 188, 196, 216] [548852821]) (.composite (.prime (.palette 3 3 [181, 184, 187, 194] [1756740041]) .size)))))))))))))))))))))))))))))))) .size) (.composite (.prime (.exponent 6 (.palette 3 3 [177, 200, 242, 334, 856] []) .size) (.prime (.exponent 6 (.palette 3 3 [176, 197, 228, 302, 668] []) .size) (.composite (.prime (.exponent 6 (.palette 3 3 [175, 190, 215, 270, 524] []) .size) (.composite (.composite (.composite (.composite (.composite (.composite (.prime (.exponent 6 (.composite (.prime (.palette 3 3 [183, 201, 243, 397] [1483216429]) (.composite (.composite (.prime (.palette 3 3 [181, 198, 228, 345] [1225427215]) (.prime (.palette 3 3 [180, 192, 217, 301] [83295477]) (.composite (.composite (.composite (.composite (.prime (.palette 3 3 [177, 187, 204, 256] [1673412651]) (.prime (.palette 3 3 [176, 184, 195, 229] [455739665]) (.composite (.composite (.prime (.palette 3 3 [175, 179, 185, 199] [326145267]) .size))))))))))))))) .size) (.composite (.prime (.exponent 6 (.palette 3 3 [170, 179, 195, 224, 334] []) .size) (.composite (.composite (.prime (.exponent 6 (.palette 3 3 [168, 177, 187, 209, 279] []) .size) (.prime (.exponent 6 (.palette 3 3 [168, 173, 181, 195, 234] []) .size) (.composite (.composite (.composite (.composite (.prime (.exponent 6 (.palette 3 3 [165, 169, 174, 180, 195] []) .size) .size))))))))))))))))))))))))))))))))))))))))) .size) _ (by decide) (by decide) (by decide)

theorem node3954 : (⟨[⟨3,2,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨31,1,true⟩],51,8⟩ : Box).ClosedBelow (10^21) :=
  sound (cuts := []) (by simp) (.composite (.prime (.exponent 4 (.palette 3 3 [136, 156, 189, 245, 371, 838, 8895] []) (.exponent 4 (.palette 3 3 [77, 80, 85, 91, 98, 115, 167] []) .size)) (.composite (.composite (.prime (.exponent 4 (.palette 3 3 [134, 153, 180, 228, 333, 686, 5680] []) (.exponent 4 (.prime (.exponent 5 (.palette 3 3 [77, 79, 82, 85, 89, 96] []) .size) .size) .size)) (.prime (.exponent 4 (.palette 3 3 [133, 149, 174, 216, 302, 578, 3765] []) .size) (.composite (.composite (.prime (.exponent 4 (.composite (.prime (.exponent 5 (.palette 3 3 [146, 168, 202, 273, 479, 2368] []) .size) (.prime (.exponent 5 (.composite (.composite (.prime (.exponent 6 (.composite (.prime (.palette 3 3 [195, 253, 410, 1664] [1893421657]) (.composite (.composite (.prime (.palette 3 3 [191, 240, 371, 1341] [2548532819]) (.composite (.composite (.composite (.prime (.palette 3 3 [187, 230, 345, 1115] [1703013563]) (.composite (.prime (.palette 3 3 [185, 226, 328, 992] [1529451071]) (.prime (.palette 3 3 [184, 221, 316, 887] [1291641197]) (.composite (.prime (.palette 3 3 [183, 217, 302, 719] [1694102353]) (.prime (.palette 3 3 [182, 213, 277, 587] [1294287719]) (.composite (.prime (.palette 3 3 [180, 203, 253, 467] [2220658187]) (.composite (.composite (.composite (.composite (.composite (.composite (.prime (.palette 3 3 [175, 193, 229, 380] [2608799653]) (.composite (.prime (.palette 3 3 [174, 188, 219, 324] [1731445961]) (.composite (.composite (.prime (.palette 3 3 [172, 184, 206, 281] [2320586563]) (.prime (.palette 3 3 [171, 179, 196, 245] [1400475889]) .ratio)))))))))))))))))))))))))))))) .size) (.composite (.prime (.exponent 6 (.palette 3 3 [162, 189, 236, 362, 1276] []) .size) (.composite (.composite (.prime (.exponent 6 (.palette 3 3 [160, 182, 221, 325, 990] []) .size) (.composite (.composite (.composite (.prime (.exponent 6 (.palette 3 3 [157, 176, 211, 296, 808] []) .size) (.composite (.prime (.exponent 6 (.palette 3 3 [156, 173, 204, 280, 694] []) .size) (.prime (.exponent 6 (.composite (.prime (.exponent 7 (.palette 3 3 [171, 199, 264, 552] []) .size) (.prime (.palette 3 3 [170, 195, 243, 450] [1572817743]) (.composite (.prime (.palette 3 3 [169, 186, 221, 358] [2842635347]) (.composite (.composite (.composite (.composite (.composite (.composite (.prime (.palette 3 3 [164, 177, 201, 291] [1514462685]) (.composite (.prime (.palette 3 3 [162, 172, 192, 248] [1840477537]) .ratio)))))))))))))) .size) (.composite (.prime (.exponent 6 (.palette 3 3 [154, 169, 193, 238, 434] []) .size) (.prime (.exponent 6 (.palette 3 3 [154, 166, 182, 215, 339] []) .size) (.composite (.prime (.exponent 6 (.palette 3 3 [153, 160, 171, 192, 265] []) .size) .ratio)))))))))))))))))))) .size) (.composite (.composite (.prime (.exponent 5 (.composite (.prime (.exponent 6 (.palette 3 3 [160, 185, 230, 348, 1179] []) .size) (.composite (.composite (.prime (.exponent 6 (.palette 3 3 [158, 178, 216, 312, 915] []) .size) (.composite (.composite (.composite (.prime (.exponent 6 (.palette 3 3 [155, 173, 205, 285, 747] []) .size) (.composite (.prime (.exponent 6 (.palette 3 3 [154, 170, 199, 269, 641] []) .size) (.prime (.exponent 6 (.composite (.prime (.palette 3 3 [168, 194, 254, 510] [150272383]) (.prime (.palette 3 3 [167, 190, 233, 416] [873016649]) (.composite (.prime (.palette 3 3 [165, 181, 213, 331] [1242010597]) (.composite (.composite (.composite (.composite (.composite (.composite (.prime (.palette 3 3 [161, 172, 193, 269] [1105096043]) .ratio)))))))))))) .size) (.composite (.prime (.exponent 6 (.palette 3 3 [152, 165, 188, 229, 401] []) .size) (.prime (.exponent 6 (.palette 3 3 [151, 163, 177, 207, 313] []) .size) (.composite (.prime (.exponent 6 .ratio .size) .ratio))))))))))))))))) .size) (.composite (.prime (.exponent 5 (.palette 3 3 [142, 156, 176, 212, 305, 871] []) .size) (.composite (.composite (.prime (.exponent 5 (.palette 3 3 [140, 151, 168, 197, 268, 663] []) .size) (.composite (.composite (.composite (.prime (.exponent 5 (.palette 3 3 [138, 147, 161, 185, 242, 522] []) .size) (.composite (.prime (.exponent 5 (.palette 3 3 [137, 146, 158, 178, 225, 399] []) .size) (.prime (.exponent 5 (.composite (.prime (.exponent 6 (.palette 3 3 [144, 155, 172, 200, 307] []) .size) .ratio)) .size) .ratio)))))))))))))))))) .size) (.composite (.prime (.exponent 4 (.palette 3 3 [130, 144, 162, 192, 248, 398, 1570] []) .size) (.prime (.exponent 4 (.composite (.composite (.prime (.exponent 5 (.composite (.prime (.exponent 6 (.palette 3 3 [157, 181, 224, 333, 1082] []) .size) (.composite (.composite (.prime (.exponent 6 (.palette 3 3 [155, 174, 209, 299, 839] []) .size) (.composite (.composite (.composite (.prime (.exponent 6 (.palette 3 3 [152, 169, 199, 273, 685] []) .size) (.composite (.prime (.exponent 6 (.palette 3 3 [151, 166, 193, 257, 588] []) .size) (.prime (.exponent 6 (.composite (.prime (.palette 3 3 [164, 188, 243, 468] [4055340117]) (.prime (.exponent 7 (.palette 3 3 [163, 185, 223, 382] []) .size) (.composite (.prime (.palette 3 3 [162, 176, 204, 304] [1845427063]) .ratio))))) .size) (.composite (.prime (.exponent 6 (.palette 3 3 [149, 162, 182, 219, 368] []) .size) (.prime (.exponent 6 (.palette 3 3 [149, 159, 172, 198, 287] []) .size) .ratio))))))))))))))) .size) (.composite (.prime (.exponent 5 (.palette 3 3 [140, 153, 172, 206, 292, 799] []) .size) (.composite (.composite (.prime (.exponent 5 (.palette 3 3 [138, 149, 164, 192, 257, 608] []) .size) (.composite (.composite (.composite (.prime (.exponent 5 (.palette 3 3 [136, 145, 158, 180, 232, 479] []) .size) (.composite (.prime (.exponent 5 (.palette 3 3 [135, 143, 154, 173, 215, 366] []) .size) (.prime (.exponent 5 (.composite (.prime (.exponent 6 (.palette 3 3 [142, 151, 167, 192, 282] []) .size) .ratio)) .size) .ratio))))))))))))))) .size) (.composite (.composite (.prime (.exponent 4 (.composite (.prime (.exponent 5 (.palette 3 3 [138, 151, 169, 201, 281, 738] []) .size) (.composite (.composite (.prime (.exponent 5 (.palette 3 3 [137, 146, 161, 187, 247, 562] []) .size) (.composite (.composite (.composite (.prime (.exponent 5 (.palette 3 3 [135, 143, 155, 176, 223, 443] []) .size) (.composite (.prime (.exponent 5 (.palette 3 3 [134, 141, 151, 169, 207, 338] []) .size) .ratio))))))))))) .size) (.composite (.prime (.exponent 4 (.palette 3 3 [127, 135, 145, 159, 184, 241, 535] []) .size) (.composite (.composite (.prime (.exponent 4 (.palette 3 3 [126, 132, 139, 150, 169, 210, 393] []) .size) (.composite (.composite (.composite (.prime (.exponent 4 .ratio .size) .ratio)))))))))))))))))))))))) _ (by decide) (by decide) (by decide)

theorem node3955 : (⟨[⟨3,2,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨31,1,true⟩,⟨37,1,false⟩],39,7⟩ : Box).ClosedBelow (10^21) :=
  sound (cuts := [(⟨[⟨3,2,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨31,1,true⟩,⟨37,1,true⟩,⟨67,1,false⟩],69,6⟩ : Box)]) (List.forall_mem_cons.mpr ⟨node3953,(by simp)⟩) (.exponent 4 (.composite (.prime (.exponent 5 (.palette 3 3 [176, 234, 351, 659, 2203, 79596] []) (.exponent 5 (.prime .primitive (.composite (.prime (.exponent 6 (.palette 3 3 [109, 131, 172, 288, 1245] []) .size) (.composite (.composite (.prime (.exponent 6 (.palette 3 3 [107, 124, 157, 241, 824] []) .size) (.composite (.composite (.prime (.exponent 6 (.palette 3 3 [104, 120, 145, 209, 598] []) .size) (.prime (.exponent 6 (.palette 3 3 [104, 116, 137, 187, 447] []) .size) (.composite (.composite (.prime (.exponent 6 (.palette 3 3 [102, 111, 129, 165, 328] [14391544169]) .size) (.composite (.prime (.exponent 6 (.palette 3 3 [101, 109, 122, 148, 247] []) .size) (.prime (.exponent 6 (.palette 3 3 [100, 106, 116, 132, 181] []) .size) (.composite (.composite (.prime (.exponent 6 (.palette 3 3 [98, 103, 108, 114, 130] [19575386133]) .size) .size))))))))))))))))))) .size)) (.prime (.exponent 5 (.palette 3 3 [175, 228, 329, 583, 1806, 48708] []) (.exponent 5 (.palette 3 3 [93, 107, 128, 166, 275, 1132] []) .size)) (.composite (.prime (.exponent 5 (.palette 3 3 [172, 219, 304, 519, 1447, 29499] []) (.exponent 5 (.palette 3 3 [91, 101, 116, 143, 211, 627] []) .size)) (.composite (.composite (.prime (.exponent 5 (.palette 3 3 [169, 209, 284, 461, 1177, 18992] []) (.exponent 5 (.palette 3 3 [87, 94, 105, 122, 161, 358] []) .size)) (.composite (.composite (.prime (.exponent 5 (.palette 3 3 [166, 203, 268, 418, 1003, 12742] []) (.exponent 5 (.prime (.exponent 6 (.palette 3 3 [90, 96, 107, 130, 215] []) .size) (.composite (.composite (.prime (.exponent 6 (.palette 3 3 [88, 93, 101, 114, 158] [48868769761]) .size) (.composite (.prime (.exponent 6 (.palette 3 3 [87, 91, 95, 103, 119] []) .size) .size)))))) .size)) (.prime (.exponent 5 (.palette 3 3 [165, 198, 256, 390, 867, 9057] []) (.exponent 5 (.palette 3 3 [83, 87, 91, 99, 111, 148] []) .size)) (.composite (.composite (.prime (.cut 0) (.composite (.prime (.exponent 5 (.palette 3 3 [161, 189, 235, 333, 644, 4288] []) .size) (.prime (.exponent 5 (.palette 3 3 [160, 185, 226, 309, 551, 3014] []) .size) (.composite (.composite (.prime (.exponent 5 (.composite (.prime (.exponent 6 (.palette 3 3 [180, 215, 281, 469, 2136] []) .size) (.composite (.composite (.prime (.exponent 6 (.palette 3 3 [178, 207, 263, 421, 1657] []) .size) (.composite (.composite (.composite (.prime (.exponent 6 (.palette 3 3 [175, 200, 250, 384, 1353] []) .size) (.composite (.prime (.exponent 6 (.palette 3 3 [173, 197, 242, 362, 1161] []) .size) (.prime (.exponent 6 (.composite (.prime (.palette 3 3 [194, 236, 342, 923] [1649079353]) (.prime (.exponent 7 (.palette 3 3 [194, 232, 314, 754] []) .size) (.composite (.prime (.exponent 7 (.palette 3 3 [192, 220, 286, 600] []) .size) (.composite (.composite (.composite (.composite (.composite (.composite (.prime (.exponent 7 (.palette 3 3 [186, 210, 260, 488] [93683008173]) .size) (.composite (.prime (.palette 3 3 [185, 204, 248, 415] [318873201]) (.composite (.composite (.prime (.palette 3 3 [183, 200, 233, 360] [1933099643]) (.prime (.palette 3 3 [182, 195, 222, 314] [345938649]) (.composite (.composite (.composite (.composite (.prime (.palette 3 3 [179, 190, 209, 268] [1551442119]) (.prime (.palette 3 3 [178, 186, 200, 239] [1962914341]) (.composite (.composite (.prime (.palette 3 3 [177, 182, 190, 209] [440312623]) (.composite (.composite (.prime (.palette 3 3 [175, 178, 181, 183] [295002897]) .size)))))))))))))))))))))))))))))) .size) (.composite (.prime (.exponent 6 (.palette 3 3 [171, 192, 229, 308, 726] []) .size) (.prime (.exponent 6 (.palette 3 3 [170, 189, 216, 278, 567] []) .size) (.composite (.prime (.exponent 6 (.palette 3 3 [169, 182, 203, 248, 444] []) .size) (.composite (.composite (.composite (.composite (.composite (.composite (.prime (.exponent 6 (.composite (.prime (.palette 3 3 [175, 191, 224, 337] [2484061449]) (.composite (.composite (.prime (.palette 3 3 [173, 187, 210, 292] [68862467]) (.prime (.palette 3 3 [173, 182, 200, 255] [1931168561]) (.composite (.composite (.composite (.composite (.prime (.exponent 7 (.palette 3 3 [170, 177, 188, 217] []) .size) (.prime (.palette 3 3 [169, 174, 180, 194] [1863459229]) .size)))))))))))) .size) (.composite (.prime (.exponent 6 (.palette 3 3 [164, 172, 185, 206, 283] []) .size) (.composite (.composite (.prime (.exponent 6 (.palette 3 3 [163, 170, 177, 192, 236] []) .size) (.prime (.exponent 6 (.palette 3 3 [162, 166, 172, 180, 198] []) .size) .size)))))))))))))))))))))))))))))) .size) (.composite (.prime (.exponent 5 (.palette 3 3 [157, 176, 204, 259, 410, 1577] []) .size) (.composite (.composite (.prime (.exponent 5 (.palette 3 3 [155, 170, 194, 241, 361, 1201] []) .size) (.composite (.composite (.composite (.prime (.exponent 5 (.palette 3 3 [153, 166, 187, 226, 326, 945] []) .size) (.composite (.prime (.exponent 5 (.palette 3 3 [152, 164, 183, 218, 302, 722] []) .size) (.prime (.exponent 5 (.composite (.prime (.exponent 6 (.palette 3 3 [162, 179, 210, 270, 557] []) .size) (.prime (.exponent 6 (.palette 3 3 [162, 177, 198, 244, 435] []) .size) (.composite (.prime (.exponent 6 (.palette 3 3 [160, 170, 186, 217, 341] []) .size) (.composite (.composite (.composite (.composite (.composite (.composite (.prime (.exponent 6 (.composite (.prime (.palette 3 3 [164, 174, 196, 258] [311028641]) (.composite (.composite (.prime (.palette 3 3 [162, 171, 184, 224] [2607595915]) (.prime (.palette 3 3 [162, 166, 175, 195] [2836528009]) (.palette 3 3 [157, 159, 162, 165, 167] [341021539]))))))) .size) (.composite (.prime (.exponent 6 (.palette 3 3 [156, 161, 169, 181, 217] []) .size) (.composite (.composite (.prime (.exponent 6 (.palette 3 3 [154, 159, 162, 168, 181] []) .size) .size))))))))))))))))) .size) (.composite (.prime (.exponent 5 (.palette 3 3 [150, 160, 175, 195, 239, 418] []) .size) (.prime (.exponent 5 (.palette 3 3 [150, 159, 168, 183, 211, 322] []) .size) (.composite (.prime (.exponent 5 (.palette 3 3 [149, 154, 160, 169, 187, 235] []) .size) (.composite (.composite (.composite (.composite (.composite (.composite (.prime (.exponent 5 (.composite (.prime (.exponent 6 (.palette 3 3 [149, 153, 158, 163, 176] []) .size) .size)) .size) .size))))))))))))))))))))))))))))))))))))))))))))) (.exponent 4 (.palette 3 3 [85, 96, 114, 142, 197, 362, 2151] []) .size)) _ (by decide) (by decide) (by decide)

theorem node3956 : (⟨[⟨3,2,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨37,1,false⟩],39,8⟩ : Box).ClosedBelow (10^21) :=
  sound (cuts := []) (by simp) (.exponent 3 (.composite (.prime (.exponent 4 (.palette 3 3 [137, 167, 216, 306, 531, 1570, 36828] []) (.exponent 4 (.prime (.exponent 5 (.palette 3 3 [90, 102, 121, 154, 245, 898] []) .size) (.composite (.prime (.exponent 5 (.palette 3 3 [88, 98, 112, 137, 196, 544] []) .size) (.composite (.composite (.prime (.exponent 5 (.palette 3 3 [87, 94, 105, 121, 159, 350] []) .size) (.composite (.composite (.prime (.exponent 5 (.palette 3 3 [85, 91, 99, 110, 136, 234] []) .size) (.prime (.exponent 5 (.composite (.composite (.prime (.exponent 6 (.palette 3 3 [89, 94, 103, 117, 167] [28780208643]) .size) (.composite (.prime (.exponent 6 (.palette 3 3 [88, 92, 97, 105, 125] []) .size) .size))))) .size) (.composite (.composite (.prime (.exponent 5 (.composite (.prime (.exponent 6 (.palette 3 3 [86, 90, 94, 100, 114] []) .size) .size)) .size) .size))))))))))))) .size)) (.prime (.exponent 4 (.palette 3 3 [137, 163, 205, 280, 465, 1228, 21267] []) (.exponent 4 (.palette 3 3 [80, 87, 96, 109, 133, 187, 494] []) .size)) (.composite (.prime (.exponent 4 (.palette 3 3 [135, 158, 192, 256, 401, 956, 12527] []) (.exponent 4 (.palette 3 3 [78, 83, 89, 98, 111, 139, 266] []) .size)) (.composite (.composite (.prime (.exponent 4 (.palette 3 3 [132, 152, 182, 235, 350, 767, 7452] []) (.exponent 4 (.palette 3 3 [75, 78, 82, 87, 93, 105, 140] []) .size)) (.composite (.composite (.prime (.exponent 4 (.palette 3 3 [130, 148, 174, 218, 314, 628, 4759] []) .size) (.prime (.exponent 4 (.composite (.composite (.prime (.exponent 5 (.composite (.prime (.exponent 6 (.palette 3 3 [168, 207, 285, 529, 3154] []) .size) (.prime (.exponent 6 (.palette 3 3 [167, 201, 271, 473, 2309] []) .size) (.composite (.composite (.prime (.exponent 6 (.composite (.prime (.palette 3 3 [195, 253, 410, 1669] [2171991183]) (.composite (.composite (.prime (.palette 3 3 [191, 240, 372, 1344] [1815890341]) (.composite (.composite (.composite (.prime (.exponent 7 (.palette 3 3 [187, 231, 345, 1118] []) .size) (.composite (.prime (.palette 3 3 [185, 226, 329, 995] [1573746329]) (.prime (.palette 3 3 [185, 222, 317, 889] [1905538203]) (.composite (.prime (.palette 3 3 [183, 217, 302, 721] [2631570007]) (.prime (.palette 3 3 [182, 214, 277, 589] [1287039921]) (.composite (.prime (.palette 3 3 [180, 203, 253, 468] [1548172973]) (.composite (.composite (.composite (.composite (.composite (.composite (.prime (.palette 3 3 [175, 193, 230, 381] [957687587]) (.composite (.prime (.palette 3 3 [174, 188, 220, 324] [2515751839]) .ratio)))))))))))))))))))))))))) .size) (.composite (.prime (.exponent 6 (.palette 3 3 [162, 189, 237, 363, 1280] []) .size) (.composite (.composite (.prime (.exponent 6 (.palette 3 3 [160, 182, 222, 325, 993] []) .size) (.composite (.composite (.composite (.prime (.exponent 6 (.palette 3 3 [157, 176, 211, 297, 810] []) .size) (.composite (.prime (.exponent 6 (.palette 3 3 [156, 174, 204, 280, 696] []) .size) (.prime (.exponent 6 (.composite (.prime (.palette 3 3 [171, 199, 265, 553] [1922624703]) (.prime (.exponent 7 (.palette 3 3 [170, 195, 243, 452] []) .size) (.composite (.prime (.palette 3 3 [169, 186, 221, 359] [2556599205]) .ratio))))) .size) (.composite (.prime (.exponent 6 (.palette 3 3 [154, 169, 193, 238, 435] []) .size) (.prime (.exponent 6 (.palette 3 3 [154, 166, 182, 215, 339] []) .size) .ratio))))))))))))))))))))) .size) (.composite (.prime (.exponent 5 (.palette 3 3 [144, 165, 198, 265, 459, 2179] []) .size) (.prime (.exponent 5 (.palette 3 3 [143, 161, 191, 246, 393, 1531] []) .size) (.composite (.composite (.prime (.exponent 5 (.composite (.prime (.exponent 6 (.palette 3 3 [157, 181, 224, 334, 1085] []) .size) (.composite (.composite (.prime (.exponent 6 (.palette 3 3 [155, 174, 210, 300, 842] []) .size) (.composite (.composite (.composite (.prime (.exponent 6 (.palette 3 3 [152, 169, 200, 273, 687] []) .size) (.composite (.prime (.exponent 6 (.palette 3 3 [151, 167, 193, 258, 590] []) .size) (.prime (.exponent 6 (.composite (.prime (.palette 3 3 [164, 188, 244, 469] [2422795763]) (.prime (.palette 3 3 [163, 185, 224, 383] [1966880309]) .ratio))) .size) (.composite (.prime (.exponent 6 (.palette 3 3 [149, 162, 183, 219, 369] []) .size) .ratio)))))))))))))) .size) (.composite (.prime (.exponent 5 (.palette 3 3 [140, 153, 172, 206, 292, 801] []) .size) (.composite (.composite (.prime (.exponent 5 (.palette 3 3 [138, 149, 164, 192, 257, 610] []) .size) (.composite (.composite (.composite (.prime (.exponent 5 (.palette 3 3 [136, 145, 158, 180, 233, 480] []) .size) (.composite (.prime (.exponent 5 (.palette 3 3 [136, 143, 154, 174, 215, 367] []) .size) .ratio)))))))))))))))))))) .size) (.composite (.composite (.prime (.exponent 4 (.composite (.prime (.exponent 5 (.palette 3 3 [142, 162, 194, 257, 438, 1984] []) .size) (.prime (.exponent 5 (.palette 3 3 [141, 158, 186, 239, 375, 1394] []) .size) (.composite (.composite (.prime (.exponent 5 (.composite (.prime (.exponent 6 (.palette 3 3 [154, 177, 217, 319, 988] []) .size) (.composite (.composite (.prime (.exponent 6 (.palette 3 3 [152, 170, 203, 286, 766] []) .size) (.composite (.composite (.composite (.prime (.exponent 6 (.palette 3 3 [150, 165, 194, 261, 626] []) .size) (.composite (.prime (.exponent 6 (.palette 3 3 [148, 163, 187, 246, 537] []) .size) (.prime (.exponent 6 (.composite (.prime (.palette 3 3 [160, 183, 232, 427] [1913338509]) .ratio)) .size) .ratio)))))))))))) .size) (.composite (.prime (.exponent 5 (.palette 3 3 [138, 151, 168, 200, 279, 729] []) .size) (.composite (.composite (.prime (.exponent 5 (.palette 3 3 [136, 146, 160, 186, 246, 555] []) .size) (.composite (.composite (.composite (.prime (.exponent 5 (.palette 3 3 [134, 142, 154, 175, 222, 437] []) .size) .ratio))))))))))))))) .size) (.composite (.prime (.exponent 4 (.palette 3 3 [127, 139, 156, 184, 234, 364, 1316] []) .size) (.prime (.exponent 4 (.palette 3 3 [127, 137, 152, 173, 211, 305, 907] []) .size) (.composite (.composite (.prime (.exponent 4 (.composite (.prime (.exponent 5 (.palette 3 3 [134, 146, 162, 189, 257, 618] []) .size) (.composite (.composite (.prime (.exponent 5 (.palette 3 3 [133, 141, 154, 176, 226, 471] []) .size) .ratio))))) .size) (.composite (.prime (.exponent 4 (.palette 3 3 [124, 131, 140, 152, 173, 221, 448] []) .size) .ratio))))))))))))))))))))))) (.exponent 3 (.palette 3 3 [75, 82, 91, 104, 124, 159, 258, 995] []) .size)) _ (by decide) (by decide) (by decide)

theorem node3957 : (⟨[⟨3,2,true⟩,⟨7,1,true⟩,⟨11,1,true⟩],31,9⟩ : Box).ClosedBelow (10^21) :=
  sound (cuts := [(⟨[⟨3,2,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨31,1,true⟩,⟨37,1,false⟩],39,7⟩ : Box),(⟨[⟨3,2,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨31,1,true⟩],51,8⟩ : Box),(⟨[⟨3,2,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨37,1,false⟩],39,8⟩ : Box)]) (List.forall_mem_cons.mpr ⟨node3955,(List.forall_mem_cons.mpr ⟨node3954,(List.forall_mem_cons.mpr ⟨node3956,(by simp)⟩)⟩)⟩) (.prime (.exponent 3 (.composite (.composite (.prime (.cut 0) (.composite (.prime (.exponent 4 (.palette 3 3 [141, 172, 223, 320, 564, 1716, 43956] []) (.exponent 4 (.prime (.exponent 5 (.palette 3 3 [92, 106, 126, 163, 268, 1072] []) .size) (.composite (.prime (.exponent 5 (.palette 3 3 [91, 102, 117, 145, 214, 649] []) .size) (.composite (.composite (.prime (.exponent 5 (.palette 3 3 [89, 97, 109, 129, 174, 418] []) .size) (.composite (.composite (.prime (.exponent 5 (.palette 3 3 [88, 94, 103, 117, 148, 280] []) .size) (.prime (.exponent 5 (.palette 3 3 [87, 92, 98, 109, 128, 199] []) .size) (.composite (.composite (.prime (.exponent 5 (.composite (.prime (.exponent 6 (.palette 3 3 [89, 94, 100, 110, 136] []) .size) .size)) .size) .size))))))))))))) .size)) (.prime (.exponent 4 (.palette 3 3 [140, 168, 212, 292, 494, 1342, 25383] []) (.exponent 4 (.palette 3 3 [82, 90, 100, 114, 141, 204, 590] []) .size)) (.composite (.prime (.exponent 4 (.palette 3 3 [138, 162, 199, 268, 426, 1044, 14951] []) (.exponent 4 (.composite (.composite (.prime (.exponent 5 (.palette 3 3 [85, 92, 102, 118, 152, 318] []) .size) (.composite (.composite (.prime (.exponent 5 (.palette 3 3 [84, 89, 96, 107, 129, 213] []) .size) (.prime (.palette 3 3 [83, 87, 92, 99, 112, 151] []) (.composite (.composite (.prime (.exponent 5 (.composite (.prime (.palette 3 3 [84, 88, 91, 96, 103] [346627899]) .size)) .size) .size)))))))))) .size)) (.composite (.cut 1)))))))))) (.exponent 3 (.palette 3 3 [78, 87, 99, 118, 148, 209, 395, 2567] []) (.exponent 3 (.composite (.composite (.prime (.palette 3 3 [53, 56, 59, 63, 66, 71, 82] []) .size))) .size))) (.composite (.composite (.prime (.cut 2) (.composite (.prime (.exponent 3 (.palette 3 3 [117, 135, 160, 201, 273, 450, 1167, 19192] []) (.exponent 3 (.prime (.exponent 4 (.palette 3 3 [79, 86, 95, 107, 130, 182, 468] []) .size) (.composite (.prime (.exponent 4 (.palette 3 3 [78, 83, 89, 98, 112, 141, 275] []) .size) (.composite (.composite (.prime (.exponent 4 (.palette 3 3 [77, 80, 85, 90, 98, 113, 164] []) .size) (.composite (.composite (.prime (.exponent 4 (.palette 3 3 [75, 78, 81, 84, 88, 93, 104] []) .size) .size))))))))) .size)) (.prime (.exponent 3 (.palette 3 3 [116, 132, 154, 186, 247, 382, 887, 10779] []) (.exponent 3 (.palette 3 3 [72, 77, 82, 88, 96, 109, 135, 250] []) .size)) (.composite (.prime (.exponent 3 (.palette 3 3 [115, 128, 146, 174, 221, 323, 680, 5867] []) (.exponent 3 (.composite (.composite (.prime (.exponent 4 (.palette 3 3 [74, 77, 80, 84, 89, 99, 124] []) .size) .size))) .size)) (.composite (.composite (.prime (.exponent 3 (.palette 3 3 [113, 124, 140, 162, 199, 279, 525, 3322] []) .size) (.composite (.composite (.prime (.exponent 3 (.palette 3 3 [111, 121, 134, 153, 184, 244, 419, 1978] []) .size) (.prime (.exponent 3 (.composite (.composite (.prime (.exponent 4 (.composite (.prime (.exponent 5 (.palette 3 3 [130, 146, 171, 218, 341, 1203] []) .size) (.prime (.exponent 5 (.composite (.composite (.prime (.exponent 6 (.composite (.prime (.palette 3 3 [164, 202, 292, 845] [2815326547]) (.composite (.composite (.prime (.palette 3 3 [161, 192, 264, 681] [4608765969]) (.composite (.composite (.composite (.prime (.palette 3 3 [158, 184, 246, 567] [4870898313]) .ratio))))))))) .size) (.composite (.prime (.exponent 6 (.palette 3 3 [142, 159, 188, 258, 648] []) .size) .ratio))))) .size) (.composite (.composite (.prime (.exponent 5 (.composite (.prime (.exponent 6 (.palette 3 3 [140, 156, 184, 248, 599] []) .size) .ratio)) .size) .ratio)))))) .size) (.composite (.prime (.exponent 4 (.palette 3 3 [118, 128, 142, 162, 198, 283, 798] []) .size) (.prime (.exponent 4 (.composite (.composite (.prime (.exponent 5 (.composite (.prime (.exponent 6 (.palette 3 3 [137, 153, 178, 238, 550] []) .size) .ratio)) .size) .ratio))) .size) .ratio)))))) .size) (.composite (.composite (.prime (.exponent 3 (.composite (.prime (.exponent 4 (.palette 3 3 [117, 126, 139, 158, 192, 270, 726] []) .size) .ratio)) .size) .ratio))))))))))))))))))) _ (by decide) (by decide) (by decide)

theorem node3958 : (⟨[⟨3,2,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨19,1,false⟩],21,8⟩ : Box).ClosedBelow (10^21) :=
  sound (cuts := [(⟨[⟨3,2,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨19,1,true⟩,⟨31,1,false⟩],33,7⟩ : Box),(⟨[⟨3,2,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨19,1,true⟩],43,8⟩ : Box)]) (List.forall_mem_cons.mpr ⟨node3952,(List.forall_mem_cons.mpr ⟨node3951,(by simp)⟩)⟩) (.exponent 3 (.composite (.prime (.exponent 4 (.palette 3 3 [164, 220, 325, 561, 1342, 7503, 1198046] []) (.exponent 4 (.palette 3 3 [105, 130, 174, 256, 472, 1564, 52088] []) (.exponent 4 (.palette 3 3 [67, 77, 92, 117, 166, 326, 2264] []) (.exponent 4 (.composite (.composite (.prime .primitive .size))) .size)))) (.composite (.composite (.prime (.exponent 4 (.palette 3 3 [159, 209, 296, 485, 1090, 5249, 519907] []) (.exponent 4 (.prime .primitive (.composite (.composite (.prime .primitive (.composite (.prime .primitive (.prime .primitive (.composite (.prime .primitive (.composite (.composite (.prime .primitive (.composite (.composite (.prime (.exponent 5 (.palette 3 3 [107, 120, 139, 174, 268, 914] []) .size) (.prime (.exponent 5 (.composite (.composite (.prime .primitive (.composite (.prime .primitive (.prime .primitive (.composite (.composite (.prime .primitive (.composite (.prime .primitive (.composite (.composite (.prime .primitive (.composite (.composite (.composite (.prime .primitive .size)))))))))))))))))) .size) (.composite (.composite (.prime (.palette 3 3 [105, 113, 126, 148, 199, 445] []) (.composite (.prime (.exponent 5 (.palette 3 3 [104, 111, 121, 138, 172, 307] []) .size) (.prime (.exponent 5 (.composite (.composite (.prime .primitive (.composite (.prime .primitive (.composite (.composite (.prime .primitive .size)))))))) .size) (.composite (.composite (.prime (.exponent 5 (.composite (.prime .primitive (.composite (.composite (.prime .primitive .size))))) .size) (.composite (.prime (.exponent 5 (.palette 3 3 [101, 104, 105, 107, 110, 113] []) .size) .size))))))))))))))))))))))))))) (.exponent 4 (.palette 3 3 [60, 68, 77, 90, 115, 181, 618] []) .size))) (.prime (.cut 0) (.composite (.composite (.prime (.exponent 4 (.palette 3 3 [153, 191, 258, 396, 776, 2814, 129868] []) (.exponent 4 (.palette 3 3 [91, 105, 125, 160, 232, 462, 3509] []) (.exponent 4 (.palette 3 3 [54, 57, 61, 65, 69, 76, 94] []) .size))) (.composite (.prime (.exponent 4 (.palette 3 3 [151, 187, 246, 362, 664, 2192, 71718] []) (.exponent 4 (.prime (.exponent 5 (.palette 3 3 [100, 117, 143, 192, 342, 1749] []) .size) (.composite (.prime (.exponent 5 (.palette 3 3 [99, 112, 132, 171, 274, 1059] []) .size) (.composite (.composite (.prime (.exponent 5 (.palette 3 3 [97, 107, 124, 152, 223, 682] []) .size) (.composite (.composite (.prime (.exponent 5 (.palette 3 3 [95, 104, 116, 138, 190, 457] []) .size) (.prime (.exponent 5 (.composite (.composite (.prime .primitive (.composite (.prime .primitive (.prime .primitive (.composite (.composite (.prime (.exponent 6 (.composite (.prime .primitive .size)) .size) .size))))))))) .size) (.composite (.composite (.prime (.exponent 5 (.composite (.prime (.exponent 6 (.palette 3 3 [98, 106, 118, 140, 222] []) .size) (.prime (.exponent 6 (.palette 3 3 [98, 103, 112, 125, 163] [4315675161]) .size) (.composite (.composite (.prime (.exponent 6 (.palette 3 3 [96, 100, 104, 109, 117] [20103024527]) .size) .size)))))) .size) (.composite (.prime (.exponent 5 (.palette 3 3 [92, 97, 102, 109, 122, 153] []) .size) (.prime (.exponent 5 (.composite (.composite (.prime (.exponent 6 (.palette 3 3 [95, 98, 101, 104, 108] [28206620933]) .size) .size))) .size) .size)))))))))))))))) .size)) (.cut 1)))))))))))) (.exponent 3 (.palette 3 3 [89, 108, 134, 180, 268, 503, 1721, 63055] []) (.exponent 3 (.composite (.prime (.exponent 4 (.palette 3 3 [71, 82, 100, 128, 188, 394, 3318] []) (.exponent 4 (.palette 3 3 [45, 48, 53, 58, 66, 82, 144] []) .size)) (.composite (.composite (.prime (.exponent 4 (.palette 3 3 [68, 78, 91, 111, 153, 276, 1440] []) .size) (.prime (.exponent 4 (.composite (.composite (.prime .primitive (.composite (.prime .primitive (.prime .primitive (.composite (.prime .primitive (.composite (.composite (.prime (.exponent 5 (.palette 3 3 [70, 73, 77, 80, 86, 102] []) .size) .size))))))))))) .size) (.composite (.composite (.prime (.exponent 4 (.palette 3 3 [66, 71, 79, 91, 108, 148, 359] []) .size) (.composite (.prime (.exponent 4 (.palette 3 3 [65, 70, 76, 83, 93, 115, 198] []) .size) (.prime (.exponent 4 (.palette 3 3 [64, 68, 72, 75, 81, 90, 114] []) .size) .size)))))))))))) (.exponent 3 (.composite (.prime (.exponent 4 (.palette 3 3 [46, 50, 55, 61, 70, 90, 174] []) .size) (.composite (.composite (.prime (.exponent 4 (.palette 3 3 [45, 48, 50, 53, 57, 63, 75] []) .size) .size))))) .size)))) _ (by decide) (by decide) (by decide)

theorem node3959 : (⟨[⟨3,2,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨17,1,false⟩],19,8⟩ : Box).ClosedBelow (10^21) :=
  sound (cuts := []) (by simp) (.exponent 3 (.palette 3 3 [130, 172, 240, 367, 681, 1800, 11934, 3312246] []) (.exponent 3 (.prime .primitive (.composite (.prime (.exponent 4 (.palette 3 3 [111, 139, 189, 284, 541, 1924, 78764] []) (.exponent 4 (.palette 3 3 [71, 82, 100, 129, 190, 401, 3424] []) (.exponent 4 (.palette 3 3 [45, 49, 53, 59, 67, 83, 148] []) .size))) (.composite (.composite (.prime (.exponent 4 (.palette 3 3 [108, 133, 171, 245, 439, 1345, 34180] []) (.exponent 4 (.prime .primitive (.composite (.composite (.prime .primitive (.composite (.prime .primitive (.prime .primitive (.composite (.prime .primitive (.composite (.composite (.prime .primitive .size)))))))))))) .size)) (.prime (.exponent 4 (.composite (.composite (.prime .primitive (.composite (.prime .primitive (.prime .primitive (.composite (.prime .primitive (.composite (.composite (.prime .primitive (.composite (.composite (.prime .primitive (.prime .primitive (.composite (.composite (.prime .primitive (.composite (.prime .primitive (.prime .primitive (.composite (.composite (.prime (.exponent 5 (.composite (.prime .primitive (.composite (.composite (.prime .primitive (.composite (.composite (.composite (.prime .primitive (.composite (.prime .primitive .size))))))))))) .size) (.composite (.prime (.exponent 5 (.palette 3 3 [111, 116, 122, 130, 146, 201] []) .size) (.composite (.composite (.prime (.exponent 5 (.palette 3 3 [110, 113, 116, 121, 129, 153] []) .size) .size))))))))))))))))))))))))))))) (.exponent 4 (.palette 3 3 [65, 72, 80, 94, 119, 178, 541] []) .size)) (.composite (.composite (.prime (.exponent 4 (.composite (.prime .primitive (.prime .primitive (.composite (.prime .primitive (.composite (.composite (.prime .primitive (.composite (.composite (.prime (.exponent 5 (.palette 3 3 [114, 130, 153, 199, 328, 1366] []) .size) (.prime (.exponent 5 (.composite (.composite (.prime .primitive (.composite (.prime .primitive (.prime .primitive (.composite (.composite (.prime .primitive (.composite (.prime .primitive (.composite (.composite (.prime .primitive (.composite (.composite (.composite (.prime .primitive (.composite (.prime .primitive .size)))))))))))))))))))) .size) (.composite (.composite (.prime (.exponent 5 (.palette 3 3 [112, 123, 140, 170, 243, 665] []) .size) (.composite (.prime (.exponent 5 (.palette 3 3 [111, 121, 134, 158, 211, 459] []) .size) (.prime (.exponent 5 (.palette 3 3 [110, 118, 129, 146, 180, 323] []) .size) (.composite (.composite (.prime (.exponent 5 (.composite (.prime .primitive (.composite (.composite (.prime .primitive (.composite (.composite (.composite (.prime .primitive .size))))))))) .size) (.composite (.prime (.exponent 5 (.palette 3 3 [108, 112, 117, 123, 134, 169] []) .size) (.composite (.composite (.prime (.exponent 5 (.palette 3 3 [107, 109, 111, 114, 118, 128] []) .size) .size)))))))))))))))))))))))))) (.exponent 4 (.palette 3 3 [62, 66, 72, 81, 93, 118, 230] []) .size)) (.composite (.prime (.exponent 4 (.palette 3 3 [102, 118, 143, 183, 268, 562, 4715] []) (.exponent 4 (.prime .primitive .size) .size)) (.prime (.exponent 4 (.palette 3 3 [102, 116, 136, 167, 234, 439, 2722] []) .size) (.composite (.prime (.exponent 4 (.palette 3 3 [100, 112, 127, 153, 202, 342, 1603] []) .size) (.composite (.composite (.prime (.exponent 4 (.palette 3 3 [99, 108, 121, 140, 176, 274, 954] []) .size) (.composite (.composite (.prime (.exponent 4 (.palette 3 3 [97, 105, 115, 130, 158, 224, 609] []) .size) (.prime (.exponent 4 (.composite (.composite (.prime (.exponent 5 (.palette 3 3 [103, 111, 123, 143, 189, 403] []) .size) (.composite (.prime (.exponent 5 (.palette 3 3 [102, 109, 118, 134, 164, 278] []) .size) (.prime (.exponent 5 (.composite (.composite (.prime (.exponent 6 (.palette 3 3 [107, 114, 124, 140, 196] [6463993243]) .size) (.composite (.prime (.exponent 6 (.palette 3 3 [106, 110, 116, 124, 150] []) .size) (.composite (.composite (.prime (.exponent 6 (.palette 3 3 [104, 106, 108, 111, 116] []) .size) .size)))))))) .size) (.composite (.composite (.prime (.exponent 5 (.composite (.prime (.exponent 6 (.palette 3 3 [104, 108, 113, 119, 138] []) .size) .size)) .size) .size))))))))) .size) (.composite (.composite (.prime (.exponent 4 (.palette 3 3 [95, 100, 107, 116, 129, 156, 254] []) .size) (.composite (.prime (.exponent 4 (.palette 3 3 [95, 99, 104, 110, 118, 130, 168] []) .size) (.prime (.exponent 4 (.composite (.composite (.prime (.exponent 5 (.composite (.prime (.exponent 6 (.palette 3 3 [100, 104, 106, 109, 116] []) .size) .size)) .size) .size))) .size) .size)))))))))))))))))))))))))))) (.exponent 3 (.palette 3 3 [64, 76, 93, 118, 165, 272, 702, 11461] []) (.exponent 3 (.prime .primitive (.composite (.prime (.exponent 4 (.palette 3 3 [49, 54, 60, 68, 81, 113, 272] []) .size) (.composite (.composite (.prime (.exponent 4 (.palette 3 3 [48, 51, 55, 59, 66, 79, 118] []) .size) .size)))))) .size)))) _ (by decide) (by decide) (by decide)

theorem node3960 : (⟨[⟨3,2,true⟩,⟨7,1,true⟩,⟨11,2,false⟩],13,9⟩ : Box).ClosedBelow (10^21) :=
  sound (cuts := []) (by simp) (.exponent 2 (.palette 3 3 [79, 100, 128, 177, 267, 465, 1147, 6390, 995990] []) (.exponent 2 (.prime (.palette 3 3 [74, 91, 119, 165, 255, 515, 1926, 90544] []) (.composite (.prime (.exponent 3 (.palette 3 3 [71, 86, 108, 140, 205, 364, 1084, 27373] []) (.exponent 3 (.prime .primitive (.composite (.prime .primitive (.composite (.composite (.prime (.exponent 4 (.palette 3 3 [54, 59, 65, 74, 88, 122, 282] []) .size) (.prime (.exponent 4 (.composite (.composite (.prime .primitive (.composite (.prime .primitive .size))))) .size) (.composite (.composite (.prime (.exponent 4 (.composite (.prime .primitive .size)) .size) .size)))))))))) (.exponent 3 (.palette 3 3 [35, 38, 42, 45, 49, 55, 63, 94] []) .size))) (.prime (.exponent 3 (.composite (.prime (.exponent 4 (.palette 3 3 [83, 98, 124, 169, 271, 682, 9901] []) (.exponent 4 (.palette 3 3 [53, 58, 66, 77, 95, 142, 430] []) .size)) (.composite (.composite (.prime (.exponent 4 (.palette 3 3 [80, 94, 113, 146, 220, 477, 4296] []) (.exponent 4 (.prime .primitive (.composite (.composite (.prime .primitive .size)))) .size)) (.prime (.exponent 4 (.composite (.composite (.prime .primitive (.composite (.prime .primitive (.prime .primitive (.composite (.prime .primitive (.composite (.composite (.prime .primitive (.composite (.composite (.prime .primitive (.prime .primitive (.composite (.composite (.prime .primitive .size)))))))))))))))))) (.exponent 4 (.palette 3 3 [48, 51, 53, 56, 59, 63, 68] []) .size)) (.composite (.composite (.prime (.exponent 4 (.palette 3 3 [77, 86, 99, 119, 156, 255, 1073] []) .size) (.composite (.prime (.exponent 4 (.palette 3 3 [76, 84, 94, 109, 134, 199, 592] []) .size) (.prime (.exponent 4 (.palette 3 3 [75, 82, 89, 99, 117, 155, 342] []) .size) (.composite (.prime (.exponent 4 (.palette 3 3 [75, 79, 84, 91, 101, 121, 201] []) .size) (.composite (.composite (.prime (.exponent 4 (.palette 3 3 [73, 76, 80, 83, 88, 97, 119] []) .size) .size))))))))))))))))) (.exponent 3 (.palette 3 3 [48, 54, 60, 69, 81, 101, 156, 521] []) .size)) (.composite (.prime (.exponent 3 (.palette 3 3 [69, 78, 91, 109, 139, 206, 433, 3549] []) (.exponent 3 (.palette 3 3 [46, 49, 54, 58, 63, 72, 90, 154] []) .size)) (.composite (.composite (.prime (.exponent 3 (.palette 3 3 [67, 74, 84, 97, 119, 162, 285, 1383] []) .size) (.prime (.exponent 3 (.composite (.composite (.prime (.exponent 4 (.composite (.prime (.exponent 5 (.palette 3 3 [79, 89, 105, 133, 200, 657] []) .size) (.prime (.exponent 5 (.palette 3 3 [78, 87, 99, 118, 164, 402] []) .size) (.composite (.prime (.exponent 5 (.palette 3 3 [77, 83, 91, 105, 131, 243] []) .size) (.composite (.composite (.prime (.exponent 5 (.palette 3 3 [76, 80, 85, 93, 107, 156] []) .size) (.composite (.composite (.prime (.exponent 5 (.palette 3 3 [74, 78, 81, 84, 91, 105] []) .size) .size))))))))))) .size) (.composite (.prime (.exponent 4 (.palette 3 3 [71, 77, 85, 96, 114, 156, 363] []) .size) (.prime (.exponent 4 (.palette 3 3 [70, 75, 81, 88, 99, 122, 209] []) .size) (.composite (.prime (.exponent 4 (.palette 3 3 [69, 73, 76, 80, 86, 94, 123] []) .size) .size)))))))) .size) (.composite (.composite (.prime (.exponent 3 (.composite (.prime (.exponent 4 (.palette 3 3 [69, 75, 82, 92, 107, 142, 304] []) .size) (.prime (.exponent 4 (.palette 3 3 [69, 73, 78, 84, 94, 111, 175] []) .size) (.composite (.prime (.exponent 4 (.palette 3 3 [68, 71, 73, 77, 81, 86, 103] []) .size) .size))))) .size) (.composite (.prime (.exponent 3 (.palette 3 3 [64, 68, 72, 77, 82, 91, 106, 158] []) .size) (.prime (.exponent 3 (.palette 3 3 [63, 66, 69, 71, 74, 77, 80, 89] []) .size) .size)))))))))))))))) (.exponent 2 (.prime (.palette 4 3 [54, 65, 79, 102, 140, 231, 580, 8231] []) (.composite (.prime (.exponent 3 (.palette 3 3 [53, 61, 72, 87, 112, 163, 327, 2488] []) (.exponent 3 (.prime .primitive (.composite (.prime .primitive .size))) .size)) (.prime (.exponent 3 (.composite (.prime (.exponent 4 (.composite (.composite (.prime .primitive (.prime .primitive (.composite (.composite (.prime .primitive (.composite (.prime .primitive (.prime .primitive .size)))))))))) .size) (.composite (.composite (.prime (.exponent 4 (.prime .primitive (.composite (.composite (.prime .primitive (.composite (.prime .primitive (.prime .primitive .size))))))) .size) (.prime (.exponent 4 (.composite (.composite (.prime .primitive (.composite (.prime .primitive (.prime .primitive .size)))))) .size) (.composite (.composite (.prime (.exponent 4 (.palette 3 3 [55, 57, 61, 65, 70, 77, 97] []) .size) .size))))))))) .size) (.composite (.prime (.exponent 3 (.composite (.composite (.prime (.exponent 4 (.palette 3 3 [55, 61, 67, 76, 92, 130, 322] []) .size) (.prime (.exponent 4 (.composite (.composite (.prime .primitive (.composite (.prime .primitive .size))))) .size) (.composite (.composite (.prime (.exponent 4 (.composite (.prime (.exponent 5 (.palette 3 3 [56, 59, 62, 66, 70, 80] []) .size) .size)) .size) .size))))))) .size) (.composite (.composite (.prime (.exponent 3 (.prime (.exponent 4 (.composite (.composite (.prime (.exponent 5 (.composite (.prime .primitive (.palette 3 3 [56, 59, 63, 67, 71, 84] [3680247293]))) .size) (.composite (.prime (.exponent 5 (.palette 3 3 [55, 58, 61, 64, 68, 76] []) .size) .size))))) .size) .size) .size) .size))))))))) (.exponent 2 (.palette 3 3 [35, 40, 46, 53, 63, 77, 104, 175, 748] []) (.exponent 2 (.prime (.palette 4 3 [30, 32, 35, 39, 42, 46, 52, 68] []) .size) .size))))) _ (by decide) (by decide) (by decide)

theorem node4207 (cut4141 : (⟨[⟨3,2,true⟩,⟨7,1,true⟩],15,10⟩ : Box).ClosedBelow (10^21)) (cut4187 : (⟨[⟨3,2,true⟩,⟨7,2,false⟩],9,10⟩ : Box).ClosedBelow (10^21)) : (⟨[⟨3,2,true⟩,⟨7,1,false⟩],9,10⟩ : Box).ClosedBelow (10^21) :=
  sound (cuts := [(⟨[⟨3,2,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨17,1,false⟩],19,8⟩ : Box),(⟨[⟨3,2,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨19,1,false⟩],21,8⟩ : Box),(⟨[⟨3,2,true⟩,⟨7,1,true⟩,⟨11,1,true⟩],31,9⟩ : Box),(⟨[⟨3,2,true⟩,⟨7,1,true⟩,⟨11,2,false⟩],13,9⟩ : Box),(⟨[⟨3,2,true⟩,⟨7,1,true⟩],15,10⟩ : Box),(⟨[⟨3,2,true⟩,⟨7,2,false⟩],9,10⟩ : Box)]) (List.forall_mem_cons.mpr ⟨node3959,(List.forall_mem_cons.mpr ⟨node3958,(List.forall_mem_cons.mpr ⟨node3957,(List.forall_mem_cons.mpr ⟨node3960,(List.forall_mem_cons.mpr ⟨cut4141,(List.forall_mem_cons.mpr ⟨cut4187,(by simp)⟩)⟩)⟩)⟩)⟩)⟩) (.exponent 1 (.composite (.prime (.exponent 2 (.prime (.palette 3 3 [135, 181, 264, 431, 847, 2551, 21194, 10955893] []) (.composite (.prime (.cut 0) (.prime (.cut 1) (.composite (.prime (.exponent 3 (.palette 3 3 [125, 155, 202, 285, 463, 1022, 4771, 429488] []) (.exponent 3 (.palette 3 3 [85, 99, 120, 152, 211, 359, 994, 18673] []) (.exponent 3 (.palette 3 3 [57, 63, 71, 81, 96, 126, 207, 811] []) .size))) (.composite (.composite (.prime (.exponent 3 (.palette 3 3 [122, 148, 187, 254, 396, 805, 3142, 167427] []) (.exponent 3 (.prime (.exponent 4 (.composite (.composite (.prime (.exponent 5 (.composite (.prime .primitive (.prime .primitive (.composite (.prime .primitive (.composite (.composite (.prime .primitive (.composite (.composite (.prime .primitive (.prime .primitive (.composite (.composite (.prime .primitive (.composite (.prime .primitive (.prime .primitive (.composite (.composite (.prime .primitive (.composite (.prime .primitive (.composite (.composite (.prime (.exponent 6 (.palette 3 3 [110, 114, 119, 129, 155] []) .size) (.composite (.composite (.composite (.prime (.exponent 6 (.palette 3 3 [109, 111, 114, 117, 127] []) .size) .size)))))))))))))))))))))))))))))) (.exponent 5 (.palette 3 3 [58, 62, 69, 78, 95, 156] []) .size)) (.composite (.prime (.exponent 5 (.palette 3 3 [105, 125, 160, 232, 462, 3501] []) (.exponent 5 (.prime .primitive .size) .size)) (.prime (.exponent 5 (.palette 3 3 [104, 122, 150, 206, 378, 2142] []) .size) (.composite (.prime (.exponent 5 (.palette 3 3 [102, 117, 139, 183, 303, 1297] []) .size) (.composite (.composite (.prime (.exponent 5 (.palette 3 3 [100, 112, 130, 163, 246, 835] []) .size) (.composite (.composite (.prime (.exponent 5 (.palette 3 3 [98, 108, 123, 147, 210, 560] []) .size) (.prime (.exponent 5 (.palette 3 3 [98, 106, 117, 137, 181, 398] []) .size) (.composite (.composite (.prime (.palette 3 3 [96, 103, 112, 126, 155, 273] []) (.composite (.prime (.exponent 5 (.palette 3 3 [95, 101, 107, 117, 135, 188] []) .size) (.prime (.exponent 5 (.composite (.composite (.prime (.exponent 6 (.palette 3 3 [99, 103, 109, 115, 132] [3593577417]) .size) .size))) .size) .size))))))))))))))))))))) (.exponent 4 (.palette 3 3 [56, 60, 65, 72, 83, 104, 186] []) .size)) (.composite (.composite (.prime (.exponent 4 (.composite (.prime (.exponent 5 (.palette 3 3 [102, 121, 153, 219, 423, 2934] []) (.exponent 5 (.palette 3 3 [54, 57, 60, 63, 66, 71] [11608166461]) .size)) (.prime (.exponent 5 (.palette 3 3 [101, 118, 144, 194, 346, 1795] []) .size) (.composite (.prime (.exponent 5 (.palette 3 3 [99, 113, 133, 172, 277, 1087] []) .size) (.composite (.composite (.prime (.exponent 5 (.palette 3 3 [97, 108, 124, 153, 226, 700] []) .size) (.composite (.composite (.prime (.exponent 5 (.palette 3 3 [96, 105, 117, 139, 192, 469] []) .size) (.prime (.exponent 5 (.composite (.composite (.prime (.palette 3 3 [102, 112, 129, 166, 333] []) (.composite (.prime (.exponent 6 (.palette 3 3 [101, 110, 122, 149, 251] []) .size) (.prime (.exponent 6 (.palette 3 3 [100, 107, 116, 133, 183] []) .size) (.composite (.composite (.prime (.exponent 6 (.palette 3 3 [99, 103, 109, 115, 132] [13351558303]) .size) .size))))))))) .size) (.composite (.composite (.prime (.palette 3 3 [94, 99, 107, 119, 142, 228] []) (.composite (.prime (.exponent 5 (.palette 3 3 [93, 97, 103, 110, 123, 158] []) .size) (.prime (.exponent 5 (.palette 3 3 [92, 95, 99, 102, 105, 111] []) .size) .size)))))))))))))))))) (.exponent 4 (.palette 3 3 [53, 55, 58, 62, 65, 69, 79] []) .size)) (.composite (.prime (.exponent 4 (.palette 3 3 [88, 99, 115, 140, 187, 329, 1620] []) .size) (.prime (.exponent 4 (.palette 3 3 [87, 97, 109, 128, 164, 257, 935] []) .size) (.composite (.prime (.exponent 4 (.palette 3 3 [86, 93, 103, 117, 141, 200, 551] []) .size) (.composite (.composite (.prime (.exponent 4 (.palette 3 3 [85, 90, 97, 107, 123, 160, 327] []) .size) (.composite (.composite (.prime (.exponent 4 (.palette 3 3 [83, 88, 93, 100, 111, 131, 209] []) .size) (.prime (.exponent 4 (.composite (.composite (.prime (.palette 3 3 [86, 90, 94, 100, 111, 138] []) .size))) .size) .size)))))))))))))))) (.exponent 3 (.palette 3 3 [52, 56, 61, 66, 73, 85, 108, 199] []) .size))) (.cut 2)))))))))) (.cut 3)) (.prime (.exponent 2 (.palette 3 3 [102, 127, 168, 234, 355, 653, 1703, 10977, 2802670] []) (.exponent 2 (.composite (.prime (.palette 4 3 [92, 116, 152, 212, 344, 724, 3044, 215590] []) (.prime (.palette 4 3 [91, 111, 139, 188, 283, 540, 1914, 77979] []) (.composite (.prime (.palette 4 3 [89, 105, 128, 165, 233, 411, 1217, 27954] []) (.composite (.composite (.prime (.palette 4 3 [86, 100, 118, 147, 200, 324, 801, 10897] []) (.prime (.palette 4 3 [86, 97, 112, 135, 177, 265, 562, 5180] []) (.composite (.composite (.prime (.palette 4 3 [84, 93, 106, 125, 155, 213, 400, 2397] []) (.composite (.prime (.palette 4 3 [83, 91, 102, 116, 137, 181, 297, 1249] []) (.prime (.palette 4 3 [82, 89, 97, 108, 124, 153, 226, 701] []) (.composite (.prime (.palette 4 3 [81, 86, 92, 100, 111, 130, 173, 381] []) (.composite (.composite (.prime (.palette 4 3 [80, 84, 88, 94, 100, 112, 133, 216] []) (.composite (.composite (.prime (.palette 4 3 [79, 82, 85, 88, 93, 98, 107, 128] []) .size))))))))))))))))))))))) (.exponent 2 (.palette 3 3 [57, 67, 80, 99, 127, 181, 308, 844, 16583] []) (.exponent 2 (.composite (.prime (.palette 4 3 [48, 55, 64, 76, 95, 131, 234, 1275] []) (.prime (.palette 4 3 [48, 53, 59, 67, 78, 97, 147, 461] []) (.composite (.prime (.palette 4 3 [47, 50, 54, 59, 64, 74, 93, 165] []) (.composite (.composite (.prime (.palette 4 3 [45, 48, 50, 52, 55, 58, 61, 64] []) .size)))))))) (.exponent 2 (.palette 3 3 [32, 35, 38, 42, 45, 50, 55, 64, 98] []) .size))))) (.cut 4)))) (.cut 5)) _ (by decide) (by decide) (by decide)
end RankTwelveCertificate

theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro cut4141 cut4187
  apply (RankTwelveExport.closed_iff ([(3,2,true),(7,1,false)],9,10)).mpr
  exact RankTwelveCertificate.node4207 ((RankTwelveExport.closed_iff ([(3,2,true),(7,1,true)],15,10)).mp cut4141) ((RankTwelveExport.closed_iff ([(3,2,true),(7,2,false)],9,10)).mp cut4187)
