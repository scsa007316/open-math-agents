import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H4_R1_H3_R1_H2_R1_H2_R1_H3_R1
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

theorem node4337 : (⟨[⟨3,3,true⟩,⟨11,2,true⟩,⟨13,1,true⟩,⟨23,1,true⟩,⟨31,1,false⟩],33,7⟩ : Box).ClosedBelow (10^21) :=
  sound (cuts := []) (by simp) (.exponent 4 (.composite (.composite (.prime (.exponent 5 (.composite (.prime (.exponent 6 (.prime .primitive (.composite (.prime .primitive (.composite (.composite (.prime .primitive (.composite (.composite (.prime .primitive (.prime .primitive (.composite (.composite (.prime .primitive (.composite (.prime .primitive (.prime .primitive (.composite (.composite (.prime .primitive (.composite (.prime .primitive (.composite (.composite (.prime .primitive (.composite (.composite (.composite (.prime .primitive (.composite (.prime .primitive (.prime .primitive .size))))))))))))))))))))))))))))))) (.exponent 6 (.palette 3 5 [55, 59, 64, 70, 84] [417812762807, 5053387301]) .size)) (.prime (.exponent 6 (.palette 3 5 [115, 144, 202, 375, 2315] []) .size) (.composite (.prime (.exponent 6 (.composite (.composite (.prime .primitive (.composite (.composite (.prime .primitive (.prime .primitive (.composite (.composite (.prime .primitive (.composite (.prime .primitive (.prime .primitive (.composite (.composite (.prime .primitive (.composite (.prime .primitive (.composite (.composite (.prime .primitive (.composite (.composite (.composite (.prime .primitive (.composite (.prime .primitive (.palette 3 5 [113, 116, 119, 125, 139] [5554364443])))))))))))))))))))))))))))) .size) (.composite (.composite (.prime (.exponent 6 (.palette 3 5 [110, 129, 167, 264, 983] []) .size) (.composite (.composite (.prime (.exponent 6 (.prime .primitive (.composite (.composite (.prime .primitive (.composite (.prime .primitive (.prime (.palette 3 5 [119, 137, 177, 355] [929994263]) (.composite (.composite (.prime (.palette 3 5 [117, 132, 161, 267] [767647681]) (.composite (.prime (.palette 3 5 [116, 126, 145, 209] [2040064853]) (.composite (.composite (.prime (.palette 3 5 [114, 120, 131, 168] [1902532391]) (.palette 3 5 [108, 111, 115, 122, 140] [2680851599])))))))))))))))) .size) (.prime (.exponent 6 (.palette 3 5 [107, 121, 145, 205, 533] []) .size) (.composite (.composite (.prime (.exponent 6 (.palette 3 5 [105, 117, 136, 180, 391] [21362451661, 14818537063]) .size) (.composite (.prime (.exponent 6 (.palette 3 5 [104, 114, 129, 162, 295] []) .size) (.prime (.exponent 6 (.palette 3 5 [104, 111, 123, 144, 215] []) .size) (.composite (.composite (.prime (.exponent 6 (.palette 3 5 [102, 108, 115, 125, 156] [17512209193, 23554969979]) .size) (.composite (.prime (.exponent 6 (.palette 3 5 [101, 104, 107, 111, 119] [8784444567]) .size) .size))))))))))))))))))))))) (.exponent 5 (.composite (.prime (.palette 3 5 [56, 60, 66, 74, 93] [3765156393]) .size)) .size)) (.composite (.prime (.exponent 5 (.prime (.exponent 6 (.palette 3 5 [113, 141, 195, 357, 2089] []) .size) (.composite (.prime (.exponent 6 (.palette 3 5 [111, 134, 176, 299, 1340] []) .size) (.composite (.composite (.prime (.exponent 6 (.palette 3 5 [108, 126, 161, 251, 887] []) .size) (.composite (.composite (.prime (.exponent 6 (.palette 3 5 [106, 122, 149, 216, 644] []) .size) (.prime (.exponent 6 (.palette 3 5 [105, 118, 140, 194, 481] []) .size) (.composite (.composite (.prime (.exponent 6 (.composite (.prime (.palette 3 5 [114, 132, 171, 353] [6442600701]) (.palette 3 5 [103, 113, 127, 158, 282] [3632905771]))) .size) (.composite (.prime (.exponent 6 (.palette 3 5 [102, 111, 125, 153, 266] []) .size) (.prime (.exponent 6 (.composite (.composite (.prime (.palette 3 5 [108, 118, 137, 194] [2111877111]) (.composite (.prime (.palette 3 5 [107, 114, 124, 152] [1772108483]) (.palette 3 5 [101, 105, 108, 112, 122] [8811990329])))))) .size) (.composite (.composite (.prime (.exponent 6 (.composite (.prime (.palette 3 5 [105, 111, 119, 140] [5266500341]) (.composite (.composite (.prime (.palette 3 5 [103, 105, 108, 113] [8750539527]) .size))))) .size) (.composite (.prime (.exponent 6 (.palette 3 5 [99, 102, 103, 105, 108] []) .size) .size))))))))))))))))))))) .size) (.prime (.exponent 5 (.palette 3 5 [95, 110, 132, 173, 292, 1278] []) .size) (.composite (.prime (.exponent 5 (.composite (.composite (.prime (.exponent 6 (.palette 3 5 [105, 122, 154, 234, 774] []) .size) (.composite (.composite (.prime (.exponent 6 (.palette 3 5 [103, 118, 142, 202, 562] []) .size) (.prime (.exponent 6 (.palette 3 5 [102, 114, 134, 182, 419] []) .size) (.composite (.composite (.prime (.exponent 6 (.composite (.prime (.palette 3 5 [110, 126, 160, 308] [1509808523]) (.palette 3 5 [100, 109, 122, 148, 246] [3472577933]))) .size) (.composite (.prime (.exponent 6 (.palette 3 5 [99, 107, 119, 143, 232] []) .size) (.prime (.exponent 6 (.palette 3 5 [99, 105, 113, 128, 170] [362128047]) .size) (.composite (.composite (.prime (.exponent 6 (.palette 3 5 [97, 101, 106, 111, 122] [5918565609]) .size) .size)))))))))))))))) .size) (.composite (.composite (.prime (.exponent 5 (.palette 3 5 [92, 101, 114, 137, 190, 498] []) .size) (.composite (.composite (.prime (.exponent 5 (.prime (.exponent 6 (.palette 3 5 [98, 108, 124, 162, 334] []) .size) (.composite (.composite (.prime (.exponent 6 (.palette 3 5 [96, 104, 117, 142, 245] [8919399289]) .size) (.composite (.prime (.exponent 6 (.palette 3 5 [95, 101, 110, 128, 185] []) .size) (.prime (.exponent 6 (.palette 3 5 [94, 99, 105, 114, 135] [11910869331]) .size) .size))))))) .size) (.prime (.exponent 5 (.palette 3 5 [90, 95, 103, 115, 140, 237] []) .size) (.composite (.composite (.prime (.exponent 5 (.composite (.prime (.exponent 6 (.palette 3 5 [92, 98, 106, 120, 162] []) .size) (.prime (.exponent 6 (.palette 3 5 [92, 96, 100, 107, 119] [22070212249, 18238366667]) .size) .size))) .size) (.composite (.prime (.exponent 5 (.palette 3 5 [88, 91, 94, 99, 104, 112] []) .size) .size)))))))))))))))))))) (.exponent 4 (.composite (.composite (.prime (.exponent 5 (.composite (.prime (.exponent 6 (.palette 3 5 [58, 63, 70, 80, 111] []) .size) (.prime (.palette 3 5 [58, 61, 64, 67, 74] [2359697857]) .size))) .size) (.composite (.prime (.exponent 5 (.palette 3 5 [54, 57, 59, 62, 64, 67] []) .size) .size))))) .size)) _ (by decide) (by decide) (by decide)

theorem node4338 : (⟨[⟨3,3,true⟩,⟨11,2,true⟩,⟨13,1,true⟩,⟨23,1,true⟩],31,8⟩ : Box).ClosedBelow (10^21) :=
  sound (cuts := [(⟨[⟨3,3,true⟩,⟨11,2,true⟩,⟨13,1,true⟩,⟨23,1,true⟩,⟨31,1,false⟩],33,7⟩ : Box)]) (List.forall_mem_cons.mpr ⟨node4337,(by simp)⟩) (.prime (.cut 0) (.composite (.composite (.prime (.exponent 4 (.composite (.prime (.exponent 5 (.prime (.exponent 6 (.palette 3 5 [109, 135, 184, 326, 1750] []) .size) (.composite (.prime (.exponent 6 (.palette 3 5 [107, 128, 166, 274, 1123] []) .size) (.composite (.composite (.prime (.exponent 6 (.palette 3 5 [104, 121, 152, 229, 743] []) .size) (.composite (.composite (.prime (.exponent 6 (.palette 3 5 [102, 117, 140, 198, 539] []) .size) (.prime (.exponent 6 (.composite (.composite (.prime (.palette 3 5 [113, 132, 178, 403] [7548900133]) (.composite (.prime (.palette 3 5 [111, 128, 164, 325] [757084761]) (.prime (.palette 3 5 [110, 124, 152, 259] [1409397047]) (.palette 3 5 [102, 108, 119, 137, 195] [4620051631]))))))) .size) (.composite (.composite (.prime (.exponent 6 (.palette 3 5 [100, 109, 124, 156, 296] [10678525393]) .size) (.composite (.prime (.exponent 6 (.palette 3 5 [98, 106, 118, 140, 223] []) .size) (.prime (.exponent 6 (.palette 3 5 [98, 104, 112, 125, 163] []) .size) (.composite (.composite (.prime (.exponent 6 (.palette 3 5 [96, 100, 104, 109, 118] [2877232989]) .size) .size))))))))))))))))))) .size) (.prime (.exponent 5 (.palette 3 5 [92, 106, 126, 163, 267, 1071] []) .size) (.composite (.prime (.exponent 5 (.composite (.composite (.prime (.exponent 6 (.palette 3 5 [102, 117, 145, 214, 648] []) .size) (.composite (.composite (.prime (.exponent 6 (.palette 3 5 [99, 113, 134, 185, 471] []) .size) (.prime (.exponent 6 (.palette 3 5 [99, 109, 126, 166, 351] [10840176553]) .size) (.composite (.composite (.prime (.exponent 6 (.composite (.prime (.palette 3 5 [105, 119, 146, 258] [11742482929]) (.prime (.palette 3 5 [104, 115, 135, 206] [9733482783]) (.composite (.composite (.prime (.palette 3 5 [102, 110, 122, 155] [3849069561]) (.composite (.prime (.palette 3 5 [101, 105, 110, 121] [2179571693]) .size)))))))) .size) (.composite (.prime (.exponent 6 (.palette 3 5 [96, 103, 112, 131, 194] []) .size) (.prime (.exponent 6 (.palette 3 5 [95, 100, 107, 117, 142] []) .size) .size))))))))))))) .size) (.composite (.composite (.prime (.exponent 5 (.palette 3 5 [89, 97, 109, 129, 174, 417] []) .size) (.composite (.composite (.prime (.exponent 5 (.prime (.exponent 6 (.composite (.composite (.prime (.palette 3 5 [103, 117, 148, 280] [6602058487]) (.composite (.prime (.palette 3 5 [102, 114, 137, 226] [9591320499]) (.prime (.palette 3 5 [101, 110, 126, 180] [7213230973]) (.composite (.composite (.prime (.palette 3 5 [99, 105, 114, 135] [7553871051]) (.palette 3 5 [94, 98, 101, 103, 106] [7160216229])))))))))) .size) (.composite (.composite (.prime (.exponent 6 (.palette 3 5 [93, 99, 110, 130, 205] [12378866907]) .size) (.composite (.prime (.exponent 6 (.palette 3 5 [92, 97, 104, 117, 155] []) .size) (.prime (.exponent 6 (.palette 3 5 [91, 94, 99, 104, 113] []) .size) .size))))))) .size) (.prime (.exponent 5 (.composite (.composite (.prime (.exponent 6 (.composite (.prime (.palette 3 5 [98, 109, 128, 199] [31394196921, 46453423403]) (.prime (.palette 3 5 [98, 105, 118, 158] [14842300887, 44526902661]) (.palette 3 5 [92, 96, 101, 107, 119] [33446282831, 4880513773])))) .size) (.composite (.prime (.exponent 6 (.palette 3 5 [91, 96, 103, 115, 149] []) .size) (.prime (.exponent 6 (.palette 3 5 [90, 94, 98, 103, 109] []) .size) .size)))))) .size) (.composite (.composite (.prime (.exponent 5 (.composite (.prime (.exponent 6 (.palette 3 5 [89, 94, 100, 110, 136] []) .size) .size)) .size) .size))))))))))))))) .size) (.composite (.prime (.exponent 4 (.prime (.exponent 5 (.palette 3 5 [91, 104, 123, 158, 254, 966] []) .size) (.composite (.prime (.exponent 5 (.palette 3 5 [89, 100, 114, 140, 203, 585] []) .size) (.composite (.composite (.prime (.exponent 5 (.palette 3 5 [88, 95, 106, 125, 165, 376] []) .size) (.composite (.composite (.prime (.exponent 5 (.palette 3 5 [86, 92, 100, 113, 141, 252] []) .size) (.prime (.exponent 5 (.composite (.composite (.prime (.exponent 6 (.palette 3 5 [90, 96, 105, 122, 179] [544369241]) .size) (.composite (.prime (.exponent 6 (.palette 3 5 [89, 94, 99, 109, 135] []) .size) .size))))) .size) (.composite (.composite (.prime (.exponent 5 (.composite (.prime (.exponent 6 (.palette 3 5 [87, 92, 96, 104, 123] []) .size) .size)) .size) .size))))))))))))) .size) (.prime (.exponent 4 (.palette 3 5 [81, 89, 99, 112, 138, 199, 558] []) .size) (.composite (.prime (.exponent 4 (.composite (.composite (.prime (.exponent 5 (.palette 3 5 [86, 93, 103, 119, 154, 328] []) .size) (.composite (.composite (.prime (.exponent 5 (.palette 3 5 [84, 90, 97, 108, 132, 220] []) .size) (.prime (.exponent 5 (.composite (.composite (.prime (.exponent 6 (.palette 3 5 [88, 93, 100, 114, 156] [13943800463]) .size) (.composite (.prime (.exponent 6 (.palette 3 5 [87, 91, 95, 102, 118] []) .size) .size))))) .size) (.composite (.composite (.prime (.exponent 5 (.composite (.prime (.exponent 6 (.palette 3 5 [85, 88, 92, 97, 107] []) .size) .size)) .size) .size)))))))))) .size) (.composite (.composite (.prime (.exponent 4 (.palette 3 5 [79, 83, 88, 94, 104, 124, 195] []) .size) (.composite (.composite (.prime (.exponent 4 (.prime (.exponent 5 (.composite (.composite (.prime (.exponent 6 (.palette 3 5 [84, 87, 93, 101, 124] [4891485619]) .size) .size))) .size) .size) .size) .size))))))))))))))) _ (by decide) (by decide) (by decide)

theorem node4339 : (⟨[⟨3,3,true⟩,⟨11,2,true⟩,⟨13,1,true⟩,⟨23,1,true⟩],25,8⟩ : Box).ClosedBelow (10^21) :=
  sound (cuts := [(⟨[⟨3,3,true⟩,⟨11,2,true⟩,⟨13,1,true⟩,⟨23,1,true⟩],31,8⟩ : Box)]) (List.forall_mem_cons.mpr ⟨node4338,(by simp)⟩) (.composite (.composite (.prime (.exponent 4 (.prime (.exponent 5 (.composite (.composite (.prime .primitive (.composite (.prime .primitive (.prime (.exponent 6 (.palette 3 5 [121, 154, 219, 424, 2953] []) .primitive) (.composite (.prime (.exponent 6 (.palette 3 5 [119, 146, 197, 356, 1895] []) .size) (.composite (.composite (.prime (.exponent 6 (.palette 3 5 [116, 138, 181, 298, 1254] []) .size) (.composite (.composite (.prime (.exponent 6 (.palette 3 5 [114, 133, 167, 257, 911] []) .size) (.prime (.exponent 6 (.palette 3 5 [113, 129, 157, 231, 680] []) .size) (.composite (.composite (.prime (.exponent 6 (.composite (.prime .primitive (.prime .primitive (.composite (.composite (.prime .primitive (.composite (.prime .primitive (.composite (.composite (.prime .primitive (.composite (.composite (.composite (.prime .primitive (.palette 3 5 [111, 113, 117, 123, 140] [486488319])))))))))))))))) .size) (.composite (.prime (.exponent 6 (.palette 3 5 [109, 121, 140, 183, 376] []) .size) (.prime (.exponent 6 (.composite (.composite (.prime .primitive (.composite (.prime .primitive (.composite (.composite (.prime .primitive (.composite (.composite (.composite (.prime .primitive (.palette 3 5 [109, 111, 114, 118, 128] [5257625301]))))))))))))) .size) (.composite (.composite (.prime (.exponent 6 (.composite (.prime .primitive (.palette 3 5 [107, 112, 118, 128, 160] [282260787]))) .size) (.composite (.prime (.exponent 6 (.palette 3 5 [106, 111, 116, 125, 152] []) .size) (.composite (.composite (.prime (.exponent 6 (.palette 3 5 [105, 107, 109, 112, 118] []) .size) .size))))))))))))))))))))))))))))) (.exponent 5 (.palette 3 5 [57, 63, 70, 82, 109, 226] []) .size)) (.composite (.composite (.prime (.exponent 5 (.composite (.prime (.exponent 6 (.palette 3 5 [118, 152, 225, 466, 3682] []) (.exponent 6 (.palette 3 5 [56, 60, 65, 72, 89] [40378197879]) .size)) (.prime (.exponent 6 (.palette 3 5 [117, 147, 207, 388, 2474] []) .size) (.composite (.prime (.exponent 6 (.palette 3 5 [115, 139, 186, 326, 1588] []) .size) (.composite (.composite (.prime (.exponent 6 (.palette 3 5 [112, 132, 171, 273, 1051] []) .size) (.composite (.composite (.prime (.exponent 6 (.palette 3 5 [110, 127, 158, 236, 763] []) .size) (.prime (.exponent 6 (.composite (.composite (.prime .primitive (.composite (.prime .primitive (.prime .primitive (.composite (.composite (.prime .primitive (.composite (.prime (.palette 3 5 [117, 128, 147, 216] [1409010273]) (.composite (.composite (.prime (.palette 3 5 [115, 121, 133, 174] [1392885931]) (.palette 3 5 [109, 112, 116, 124, 144] [4643929459]))))))))))))))) .size) (.composite (.composite (.prime (.exponent 6 (.composite (.prime .primitive (.prime .primitive (.composite (.composite (.prime (.palette 3 5 [115, 129, 156, 251] [5335593443]) (.composite (.prime (.palette 3 5 [114, 124, 140, 196] [1090204959]) (.composite (.composite (.prime (.palette 3 5 [112, 118, 127, 158] [930210773]) (.composite (.composite (.composite (.prime (.palette 3 5 [110, 113, 118, 131] [2758214701]) (.palette 3 5 [107, 108, 111, 113, 117] [5806230797])))))))))))))))) .size) (.composite (.prime (.exponent 6 (.palette 3 5 [106, 116, 132, 167, 315] []) .size) (.prime (.exponent 6 (.palette 3 5 [105, 113, 125, 149, 230] []) .size) (.composite (.composite (.prime (.exponent 6 (.palette 3 5 [103, 109, 117, 129, 166] [3817970281]) .size) (.composite (.prime (.exponent 6 (.palette 3 5 [102, 106, 110, 114, 127] []) .size) .size))))))))))))))))))))))) (.exponent 5 (.palette 3 5 [54, 57, 61, 67, 76, 99] []) .size)) (.composite (.prime (.exponent 5 (.palette 3 5 [97, 114, 143, 200, 369, 2233] []) .size) (.prime (.exponent 5 (.palette 3 5 [96, 111, 134, 177, 302, 1366] []) .size) (.composite (.prime (.exponent 5 (.palette 3 5 [95, 107, 124, 157, 242, 827] []) .size) (.composite (.composite (.prime (.exponent 5 (.palette 3 5 [93, 102, 116, 140, 197, 532] []) .size) (.composite (.composite (.prime (.exponent 5 (.palette 3 5 [91, 99, 109, 127, 168, 357] []) .size) (.prime (.exponent 5 (.composite (.composite (.prime (.exponent 6 (.composite (.prime (.palette 3 5 [105, 118, 145, 254] [8247326819]) (.prime (.palette 3 5 [104, 114, 134, 202] [5096369613]) (.composite (.composite (.prime (.palette 3 5 [102, 109, 121, 152] [6617198331]) (.composite (.prime (.palette 3 5 [101, 105, 109, 119] [12351457303]) .size)))))))) .size) (.composite (.prime (.exponent 6 (.palette 3 5 [95, 102, 112, 130, 191] []) .size) (.prime (.exponent 6 (.composite (.composite (.prime (.palette 3 5 [100, 106, 116, 140] [4074398249]) (.composite (.prime (.palette 3 5 [98, 102, 105, 109] [5030812637]) .size))))) .size) .size)))))) .size) (.composite (.composite (.prime (.exponent 5 (.composite (.prime (.exponent 6 (.palette 3 5 [94, 100, 108, 124, 174] []) .size) (.prime (.exponent 6 (.palette 3 5 [93, 97, 103, 111, 127] [12672543193]) .size) .size))) .size) (.composite (.prime (.exponent 5 (.palette 3 5 [89, 92, 96, 101, 108, 120] []) .size) .size))))))))))))))))))))) (.exponent 4 (.palette 3 5 [53, 58, 63, 71, 84, 113, 241] []) .size)) (.cut 0)))) _ (by decide) (by decide) (by decide)

theorem node4340 : (⟨[⟨3,3,true⟩,⟨11,2,true⟩,⟨13,1,true⟩,⟨29,1,true⟩,⟨31,1,false⟩],33,7⟩ : Box).ClosedBelow (10^21) :=
  sound (cuts := []) (by simp) (.exponent 4 (.composite (.composite (.prime (.exponent 5 (.composite (.prime (.exponent 6 (.prime .primitive (.composite (.prime .primitive (.composite (.composite (.prime .primitive (.composite (.composite (.prime .primitive (.prime .primitive (.composite (.composite (.prime (.palette 3 5 [126, 153, 222, 629] [4871095661]) (.composite (.prime (.palette 3 5 [124, 149, 205, 508] [1382152897]) (.prime (.palette 3 5 [124, 144, 189, 405] [5252343119]) (.composite (.composite (.prime (.palette 3 5 [121, 138, 172, 304] [4050932553]) (.composite (.prime (.palette 3 5 [120, 132, 155, 238] [1869764989]) (.composite (.composite (.prime (.palette 3 5 [118, 125, 140, 192] [1387548383]) (.composite (.composite (.composite (.prime (.palette 3 5 [115, 120, 130, 159] [3168496871]) (.composite (.prime (.palette 3 5 [114, 118, 124, 142] [1411000187]) (.palette 3 5 [111, 113, 116, 119, 127] [3036791687]))))))))))))))))))))))))))))))) (.palette 3 5 [53, 55, 59, 62, 66] [337626469, 107202607])) (.prime (.exponent 6 (.palette 3 5 [110, 136, 187, 334, 1836] []) .size) (.composite (.prime (.exponent 6 (.composite (.composite (.prime .primitive (.composite (.composite (.prime (.palette 3 5 [126, 161, 249, 879] [5690601379]) (.prime (.palette 3 5 [125, 154, 227, 710] [1346819301]) (.composite (.composite (.prime (.exponent 7 (.palette 3 5 [122, 146, 208, 548] [72598947483]) .size) (.composite (.prime (.palette 3 5 [120, 142, 191, 443] [646885991]) (.prime (.palette 3 5 [119, 137, 177, 353] [4003739657]) (.composite (.composite (.prime (.palette 3 5 [117, 131, 160, 266] [5075369759]) (.composite (.prime (.palette 3 5 [116, 126, 144, 208] [6140185867]) (.composite (.composite (.prime (.palette 3 5 [114, 120, 131, 167] [5237785849]) (.palette 3 5 [108, 111, 115, 122, 139] [2456418961])))))))))))))))))))))) .size) (.composite (.composite (.prime (.exponent 6 (.palette 3 5 [105, 122, 154, 235, 780] []) .size) (.composite (.composite (.prime (.exponent 6 (.prime (.palette 3 5 [118, 143, 203, 566] [643077233]) (.composite (.composite (.prime (.palette 3 5 [115, 136, 185, 437] [4505581839]) (.palette 3 5 [103, 114, 132, 171, 353] [3000639213]))))) .size) (.prime (.exponent 6 (.palette 3 5 [103, 114, 134, 182, 422] []) .size) (.composite (.composite (.prime (.exponent 6 (.palette 3 5 [101, 110, 126, 160, 310] [28835107367, 24919299701]) .size) (.composite (.prime (.exponent 6 (.palette 3 5 [99, 108, 120, 144, 234] []) .size) (.prime (.exponent 6 (.palette 3 5 [99, 105, 113, 128, 171] []) .size) (.composite (.composite (.prime (.exponent 6 (.palette 3 5 [97, 101, 106, 111, 123] [4644844091, 13934532273]) .size) .size))))))))))))))))))))) (.exponent 5 (.composite (.prime (.palette 3 5 [54, 57, 61, 66, 73] [5337384251]) .size)) .size)) (.composite (.prime (.exponent 5 (.prime (.exponent 6 (.palette 3 5 [108, 133, 181, 317, 1657] []) .size) (.composite (.prime (.exponent 6 (.palette 3 5 [106, 126, 163, 266, 1063] []) .size) (.composite (.composite (.prime (.exponent 6 (.palette 3 5 [103, 119, 149, 223, 704] []) .size) (.composite (.composite (.prime (.exponent 6 (.palette 3 5 [101, 115, 138, 193, 511] []) .size) (.prime (.exponent 6 (.palette 3 5 [100, 111, 130, 173, 381] []) .size) (.composite (.composite (.prime (.exponent 6 (.palette 3 5 [99, 107, 122, 152, 280] [10392305857]) .size) (.composite (.prime (.exponent 6 (.palette 3 5 [97, 105, 115, 137, 211] []) .size) (.prime (.exponent 6 (.palette 3 5 [97, 102, 110, 122, 154] [2476215403]) .size) (.composite (.composite (.prime (.exponent 6 (.palette 3 5 [95, 99, 103, 106, 111] [5738891661]) .size) .size))))))))))))))))))) .size) (.prime (.exponent 5 (.palette 3 5 [92, 105, 125, 160, 260, 1014] []) .size) (.composite (.prime (.exponent 5 (.composite (.composite (.prime (.exponent 6 (.palette 3 5 [101, 115, 142, 208, 614] []) .size) (.composite (.composite (.prime (.exponent 6 (.palette 3 5 [98, 111, 132, 180, 445] []) .size) (.prime (.exponent 6 (.palette 3 5 [98, 108, 124, 162, 332] []) .size) (.composite (.composite (.prime (.exponent 6 (.palette 3 5 [96, 104, 117, 142, 244] [2307028071]) .size) (.composite (.prime (.exponent 6 (.palette 3 5 [95, 101, 110, 128, 184] []) .size) (.prime (.exponent 6 (.palette 3 5 [94, 99, 105, 114, 134] [4374092109]) .size) .size))))))))))))) .size) (.composite (.composite (.prime (.exponent 5 (.palette 3 5 [88, 96, 108, 127, 169, 395] []) .size) (.composite (.composite (.prime (.exponent 5 (.prime (.exponent 6 (.palette 3 5 [93, 102, 115, 144, 265] []) .size) (.composite (.composite (.prime (.exponent 6 (.composite (.prime (.palette 3 5 [98, 108, 127, 194] [3052916733]) (.prime (.palette 3 5 [97, 104, 117, 155] [7187495891]) (.composite (.composite (.prime (.palette 3 5 [95, 100, 106, 117] [13206409317]) .size)))))) .size) (.composite (.prime (.exponent 6 (.palette 3 5 [91, 96, 102, 114, 146] []) .size) (.prime (.exponent 6 (.palette 3 5 [90, 93, 97, 102, 107] [13946992697]) .size) .size))))))) .size) (.prime (.exponent 5 (.palette 3 5 [86, 91, 97, 107, 125, 188] []) .size) (.composite (.composite (.prime (.exponent 5 (.composite (.prime (.exponent 6 (.palette 3 5 [88, 93, 98, 107, 129] []) .size) .size)) .size) .size)))))))))))))))))) (.exponent 4 (.composite (.composite (.prime (.exponent 5 (.composite (.prime (.exponent 6 (.palette 3 5 [56, 59, 65, 72, 88] []) .size) .size)) .size) .size))) .size)) _ (by decide) (by decide) (by decide)

theorem node4341 : (⟨[⟨3,3,true⟩,⟨11,2,true⟩,⟨13,1,true⟩,⟨31,1,false⟩],33,8⟩ : Box).ClosedBelow (10^21) :=
  sound (cuts := []) (by simp) (.exponent 3 (.composite (.composite (.prime (.exponent 4 (.composite (.prime (.exponent 5 (.prime (.exponent 6 (.palette 3 5 [103, 125, 167, 281, 1298] []) .size) (.composite (.prime (.exponent 6 (.composite (.composite (.prime (.palette 3 5 [119, 150, 236, 833] [4768142513]) (.composite (.composite (.prime (.palette 3 5 [115, 143, 210, 622] [7205973151]) (.prime (.palette 3 5 [114, 137, 191, 502] [8798881929]) (.composite (.composite (.prime (.palette 3 5 [112, 130, 175, 388] [1198070007]) (.composite (.prime (.palette 3 5 [110, 127, 161, 313] [987705779]) (.prime (.palette 3 5 [109, 122, 149, 250] [5129239933]) (.composite (.composite (.prime (.palette 3 5 [107, 117, 135, 188] [4226078411]) (.composite (.prime (.palette 3 5 [106, 112, 121, 147] [6711071783]) (.palette 3 5 [101, 104, 107, 110, 118] [9265629349]))))))))))))))))))) .size) (.composite (.composite (.prime (.exponent 6 (.palette 3 5 [98, 112, 137, 197, 551] []) .size) (.composite (.composite (.prime (.exponent 6 (.palette 3 5 [96, 108, 127, 171, 400] [9014382897]) .size) (.prime (.exponent 6 (.palette 3 5 [96, 105, 119, 153, 299] []) .size) (.composite (.composite (.prime (.exponent 6 (.composite (.prime (.palette 3 5 [101, 112, 135, 219] [15193998453, 2471779679]) (.palette 3 5 [94, 100, 109, 124, 175] [1018498163, 3055494489]))) .size) (.composite (.prime (.exponent 6 (.palette 3 5 [93, 99, 106, 121, 165] []) .size) (.prime (.exponent 6 (.palette 3 5 [92, 96, 101, 108, 121] []) .size) .size)))))))))))))))) .size) (.prime (.exponent 5 (.palette 3 5 [88, 100, 117, 148, 230, 794] []) .size) (.composite (.prime (.exponent 5 (.composite (.composite (.prime (.exponent 6 (.palette 3 5 [96, 108, 131, 184, 481] []) .size) (.composite (.composite (.prime (.exponent 6 (.palette 3 5 [94, 104, 121, 159, 349] [12873737591]) .size) (.prime (.exponent 6 (.palette 3 5 [93, 101, 114, 143, 260] []) .size) (.composite (.composite (.prime (.exponent 6 (.palette 3 5 [91, 97, 107, 126, 191] [12026374789, 36079124367]) .size) (.composite (.prime (.exponent 6 (.palette 3 5 [90, 95, 102, 113, 144] []) .size) (.prime (.exponent 6 (.palette 3 5 [90, 93, 96, 101, 105] []) .size) .size))))))))))))) .size) (.composite (.composite (.prime (.exponent 5 (.palette 3 5 [85, 91, 101, 117, 150, 309] []) .size) (.composite (.composite (.prime (.exponent 5 (.prime (.exponent 6 (.palette 3 5 [89, 96, 106, 128, 207] []) .size) (.composite (.composite (.prime (.exponent 6 (.palette 3 5 [87, 92, 100, 112, 152] [30874482577, 31037425331]) .size) (.composite (.prime (.exponent 6 (.palette 3 5 [86, 90, 94, 101, 115] []) .size) .size)))))) .size) (.prime (.exponent 5 (.palette 3 5 [83, 87, 91, 98, 110, 147] []) .size) (.composite (.composite (.prime (.exponent 5 (.composite (.prime (.palette 3 5 [84, 87, 90, 94, 101] [1338137151, 935110333, 2805330999]) .size)) .size) .size))))))))))))))) .size) (.composite (.prime (.exponent 4 (.prime (.exponent 5 (.palette 3 5 [86, 98, 114, 143, 219, 717] []) .size) (.composite (.prime (.exponent 5 (.composite (.composite (.prime (.exponent 6 (.palette 3 5 [94, 105, 127, 175, 434] []) .size) (.composite (.composite (.prime (.exponent 6 (.palette 3 5 [92, 102, 117, 151, 315] []) .size) (.prime (.exponent 6 (.palette 3 5 [91, 99, 110, 136, 235] []) .size) (.composite (.composite (.prime (.exponent 6 (.composite (.prime (.palette 3 5 [95, 104, 119, 173] [8752745269]) (.prime (.palette 3 5 [94, 100, 110, 138] [5031801883]) (.palette 3 5 [89, 92, 96, 100, 103] [4288142259])))) .size) (.composite (.prime (.exponent 6 (.palette 3 5 [88, 93, 98, 107, 130] []) .size) .size)))))))))))) .size) (.composite (.composite (.prime (.exponent 5 (.palette 3 5 [83, 90, 99, 113, 142, 279] []) .size) (.composite (.composite (.prime (.exponent 5 (.prime (.exponent 6 (.palette 3 5 [87, 93, 102, 121, 187] []) .size) (.composite (.composite (.prime (.exponent 6 (.composite (.prime (.palette 3 5 [90, 96, 106, 137] [20817019777]) (.palette 3 5 [85, 89, 93, 98, 110] [3185236167]))) .size) (.composite (.prime (.exponent 6 (.palette 3 5 [84, 88, 91, 96, 103] []) .size) .size)))))) .size) (.prime (.exponent 5 (.palette 3 5 [81, 85, 89, 95, 105, 133] []) .size) .size)))))))))) .size) (.prime (.exponent 4 (.palette 3 5 [78, 84, 93, 104, 125, 171, 414] []) .size) (.composite (.prime (.exponent 4 (.composite (.composite (.prime (.exponent 5 (.palette 3 5 [82, 87, 95, 108, 133, 243] []) .size) (.composite (.composite (.prime (.exponent 5 (.prime (.exponent 6 (.palette 3 5 [85, 90, 98, 113, 163] []) .size) (.composite (.composite (.prime (.exponent 6 (.palette 3 5 [83, 87, 92, 99, 120] [19813042001]) .size) .size)))) .size) (.prime (.exponent 5 (.palette 3 5 [80, 83, 86, 91, 98, 116] []) .size) .size))))))) .size) (.composite (.composite (.prime (.exponent 4 (.palette 3 5 [75, 78, 83, 87, 94, 107, 145] []) .size) (.composite (.composite (.prime (.exponent 4 (.prime (.exponent 5 (.palette 3 5 [77, 79, 81, 84, 87, 92] []) .size) .size) .size) .size)))))))))))))) .size) _ (by decide) (by decide) (by decide)

theorem node4342 : (⟨[⟨3,3,true⟩,⟨11,2,true⟩,⟨13,1,true⟩,⟨29,1,false⟩],31,8⟩ : Box).ClosedBelow (10^21) :=
  sound (cuts := [(⟨[⟨3,3,true⟩,⟨11,2,true⟩,⟨13,1,true⟩,⟨29,1,true⟩,⟨31,1,false⟩],33,7⟩ : Box)]) (List.forall_mem_cons.mpr ⟨node4340,(by simp)⟩) (.exponent 3 (.prime (.cut 0) (.composite (.composite (.prime (.exponent 4 (.composite (.prime (.exponent 5 (.prime (.exponent 6 (.palette 3 5 [104, 127, 170, 291, 1388] []) .size) (.composite (.prime (.exponent 6 (.palette 3 5 [102, 121, 153, 244, 891] []) .size) (.composite (.composite (.prime (.exponent 6 (.palette 3 5 [100, 114, 141, 204, 589] []) .size) (.composite (.composite (.prime (.exponent 6 (.palette 3 5 [98, 110, 130, 176, 428] []) .size) (.prime (.exponent 6 (.composite (.composite (.prime (.palette 3 5 [106, 122, 158, 319] [650202031]) (.composite (.prime (.palette 3 5 [105, 119, 146, 258] [4073638987]) (.prime (.palette 3 5 [104, 115, 135, 205] [11029102949]) (.composite (.composite (.prime (.palette 3 5 [102, 110, 122, 154] [5371443363]) (.palette 3 5 [97, 101, 105, 110, 121] [6713811277])))))))))) .size) (.composite (.composite (.prime (.exponent 6 (.palette 3 5 [95, 102, 115, 139, 235] [13114672691]) .size) (.composite (.prime (.exponent 6 (.palette 3 5 [94, 100, 109, 125, 176] []) .size) (.prime (.exponent 6 (.palette 3 5 [93, 98, 103, 112, 129] []) .size) .size)))))))))))))))) .size) (.prime (.exponent 5 (.palette 3 5 [89, 101, 119, 151, 238, 849] []) .size) (.composite (.prime (.exponent 5 (.composite (.composite (.prime (.exponent 6 (.palette 3 5 [97, 110, 134, 191, 514] []) .size) (.composite (.composite (.prime (.exponent 6 (.palette 3 5 [95, 106, 124, 165, 373] []) .size) (.prime (.exponent 6 (.palette 3 5 [94, 103, 117, 148, 278] [8694195131]) .size) (.composite (.composite (.prime (.exponent 6 (.palette 3 5 [93, 99, 110, 130, 205] [2677554373]) .size) (.composite (.prime (.exponent 6 (.palette 3 5 [91, 97, 104, 117, 154] []) .size) (.prime (.exponent 6 (.palette 3 5 [91, 94, 99, 104, 112] []) .size) .size))))))))))))) .size) (.composite (.composite (.prime (.exponent 5 (.palette 3 5 [86, 93, 103, 119, 155, 331] []) .size) (.composite (.composite (.prime (.exponent 5 (.prime (.exponent 6 (.palette 3 5 [90, 97, 108, 132, 222] [12576770223]) .size) (.composite (.composite (.prime (.exponent 6 (.palette 3 5 [88, 94, 102, 116, 163] [10614093009]) .size) (.composite (.prime (.exponent 6 (.palette 3 5 [87, 92, 96, 104, 122] []) .size) .size)))))) .size) (.prime (.exponent 5 (.composite (.composite (.prime (.exponent 6 (.palette 3 5 [88, 93, 101, 114, 157] [43396154157, 10865544071]) .size) (.composite (.prime (.exponent 6 (.palette 3 5 [87, 91, 95, 102, 118] []) .size) .size))))) .size) (.composite (.composite (.prime (.exponent 5 (.composite (.prime (.exponent 6 (.palette 3 5 [85, 89, 92, 98, 108] []) .size) .size)) .size) .size))))))))))))))) .size) (.composite (.prime (.exponent 4 (.prime (.exponent 5 (.palette 3 5 [87, 99, 116, 146, 226, 766] []) .size) (.composite (.prime (.exponent 5 (.palette 3 5 [86, 95, 107, 130, 181, 464] []) .size) (.composite (.composite (.prime (.exponent 5 (.palette 3 5 [84, 91, 100, 115, 147, 298] []) .size) (.composite (.composite (.prime (.exponent 5 (.palette 3 5 [83, 88, 95, 104, 125, 200] []) .size) (.prime (.exponent 5 (.composite (.composite (.prime (.exponent 6 (.palette 3 5 [86, 90, 97, 108, 142] [19532070347]) .size) (.composite (.prime (.exponent 6 (.palette 3 5 [85, 88, 92, 97, 107] []) .size) .size))))) .size) (.composite (.composite (.prime (.exponent 5 (.composite (.prime (.palette 3 5 [83, 86, 89, 93, 97] [298167977]) .size)) .size) .size))))))))))))) .size) (.prime (.exponent 4 (.palette 3 5 [78, 85, 94, 106, 128, 177, 442] []) .size) (.composite (.prime (.exponent 4 (.composite (.composite (.prime (.exponent 5 (.palette 3 5 [82, 88, 97, 110, 137, 260] []) .size) (.composite (.composite (.prime (.exponent 5 (.palette 3 5 [81, 86, 92, 100, 117, 174] []) .size) (.prime (.exponent 5 (.composite (.composite (.prime (.exponent 6 (.palette 3 5 [84, 87, 93, 101, 124] [18508437741]) .size) .size))) .size) .size))))))) .size) (.composite (.composite (.prime (.exponent 4 (.palette 3 5 [76, 79, 84, 89, 96, 110, 155] []) .size) (.composite (.composite (.prime (.exponent 4 (.prime (.exponent 5 (.composite (.composite (.prime (.palette 3 5 [80, 82, 86, 90, 99] [156584153]) .size))) .size) .size) .size) .size))))))))))))))) (.exponent 3 (.palette 3 5 [47, 51, 53, 56, 60, 66, 74, 94] []) .size)) _ (by decide) (by decide) (by decide)

theorem node4343 : (⟨[⟨3,3,true⟩,⟨11,2,true⟩,⟨13,1,true⟩],19,9⟩ : Box).ClosedBelow (10^21) :=
  sound (cuts := [(⟨[⟨3,3,true⟩,⟨11,2,true⟩,⟨13,1,true⟩,⟨23,1,true⟩],25,8⟩ : Box),(⟨[⟨3,3,true⟩,⟨11,2,true⟩,⟨13,1,true⟩,⟨29,1,false⟩],31,8⟩ : Box),(⟨[⟨3,3,true⟩,⟨11,2,true⟩,⟨13,1,true⟩,⟨31,1,false⟩],33,8⟩ : Box)]) (List.forall_mem_cons.mpr ⟨node4339,(List.forall_mem_cons.mpr ⟨node4342,(List.forall_mem_cons.mpr ⟨node4341,(by simp)⟩)⟩)⟩) (.prime (.palette 3 5 [77, 91, 110, 143, 200, 340, 958, 19548] []) (.composite (.prime (.exponent 3 (.cut 0) (.exponent 3 (.composite (.composite (.prime (.exponent 4 (.prime (.exponent 5 (.composite (.composite (.prime .primitive (.composite (.prime .primitive (.prime .primitive (.composite (.prime (.palette 3 5 [63, 66, 69, 74, 82] [3025056311, 2485178533]) .size)))))))) .size) (.composite (.composite (.prime (.exponent 5 (.composite (.prime (.palette 3 5 [63, 69, 79, 97, 160] [3950436131, 4025694793]) (.prime (.palette 3 5 [62, 67, 72, 81, 107] [6132578097, 2746507091]) .size))) .size) (.composite (.prime (.exponent 5 (.prime (.palette 3 5 [61, 65, 70, 76, 97] [2659378087]) .size) .size) .size)))))) .size) (.prime (.exponent 4 (.composite (.composite (.prime (.exponent 5 (.composite (.prime (.palette 3 5 [62, 68, 77, 94, 149] [8788201603, 1322641289, 3967923867]) (.prime (.palette 3 5 [61, 66, 71, 78, 100] [23521100401, 20479374163, 11354195449]) .size))) .size) (.composite (.prime (.exponent 5 (.prime (.palette 3 5 [60, 64, 68, 74, 90] [2118922471, 6356767413]) .size) .size) .size))))) .size) (.composite (.composite (.prime (.exponent 4 (.composite (.prime (.exponent 5 (.prime (.palette 3 5 [58, 61, 64, 68, 76] [2009079973, 6027239919]) .size) .size) .size)) .size) .size))))))) .size)) (.composite (.composite (.prime (.cut 1) (.prime (.cut 2) (.composite (.composite (.prime (.exponent 3 (.composite (.prime (.exponent 4 (.prime (.exponent 5 (.palette 3 5 [84, 94, 109, 134, 200, 600] []) .size) (.composite (.prime (.exponent 5 (.composite (.composite (.prime (.exponent 6 (.palette 3 5 [90, 101, 120, 160, 363] []) .size) (.composite (.composite (.prime (.exponent 6 (.palette 3 5 [89, 97, 111, 138, 264] []) .size) (.prime (.exponent 6 (.palette 3 5 [88, 94, 104, 124, 197] [1424570519]) .size) (.composite (.composite (.prime (.exponent 6 (.palette 3 5 [86, 91, 98, 109, 145] [7977377257]) .size) (.composite (.prime (.exponent 6 (.palette 3 5 [85, 89, 93, 98, 109] []) .size) .size)))))))))))) .size) (.composite (.composite (.prime (.exponent 5 (.palette 3 5 [81, 86, 94, 106, 130, 234] []) .size) (.composite (.composite (.prime (.exponent 5 (.prime (.exponent 6 (.palette 3 5 [84, 89, 96, 111, 157] [8296581787]) .size) (.composite (.composite (.prime (.exponent 6 (.palette 3 5 [82, 86, 91, 97, 115] [25626587621]) .size) .size)))) .size) (.prime (.exponent 5 (.composite (.composite (.prime (.exponent 6 (.palette 3 5 [82, 85, 90, 96, 111] [46410542193, 55705583699]) .size) .size))) .size) .size)))))))))) .size) (.prime (.exponent 4 (.palette 3 5 [76, 82, 90, 100, 118, 156, 347] []) .size) (.composite (.prime (.exponent 4 (.composite (.composite (.prime (.exponent 5 (.palette 3 5 [79, 84, 91, 101, 122, 204] []) .size) (.composite (.composite (.prime (.exponent 5 (.prime (.exponent 6 (.composite (.composite (.prime (.palette 3 5 [86, 92, 104, 137] [12191213983]) (.palette 3 5 [82, 85, 89, 95, 110] [2607893661])))) .size) (.composite (.composite (.prime (.exponent 6 (.palette 3 5 [80, 83, 87, 91, 100] [26368027363]) .size) .size)))) .size) (.prime (.exponent 5 (.composite (.composite (.prime (.palette 3 5 [80, 82, 86, 89, 97] [178838839, 536516517]) .size))) .size) .size))))))) .size) (.composite (.composite (.prime (.exponent 4 (.palette 3 5 [73, 76, 80, 84, 88, 98, 121] []) .size) .size)))))))) .size) (.composite (.prime (.exponent 3 (.prime (.exponent 4 (.palette 3 5 [75, 81, 88, 97, 114, 149, 313] []) .size) (.composite (.prime (.exponent 4 (.composite (.composite (.prime (.exponent 5 (.palette 3 5 [78, 82, 89, 98, 116, 184] []) .size) (.composite (.composite (.prime (.exponent 5 (.palette 3 5 [76, 80, 84, 89, 98, 123] []) .size) .size)))))) .size) (.composite (.composite (.prime (.exponent 4 (.palette 3 5 [72, 75, 78, 81, 85, 93, 109] []) .size) .size)))))) .size) (.prime (.exponent 3 (.palette 3 5 [69, 73, 77, 82, 88, 96, 113, 175] []) .size) (.composite (.prime (.exponent 3 (.composite (.composite (.prime (.exponent 4 (.palette 3 5 [71, 73, 76, 79, 82, 86, 95] []) .size) .size))) .size) .size))))))))))))))) _ (by decide) (by decide) (by decide)

theorem node4344 : (⟨[⟨3,3,true⟩,⟨11,2,true⟩],21,10⟩ : Box).ClosedBelow (10^21) :=
  sound (cuts := []) (by simp) (.composite (.prime (.exponent 2 (.composite (.composite (.prime (.exponent 3 (.prime (.exponent 4 (.composite (.composite (.prime (.exponent 5 (.composite (.prime (.exponent 6 (.palette 3 5 [99, 122, 169, 301, 1544] []) .size) (.prime (.exponent 6 (.palette 3 5 [98, 118, 155, 251, 1037] []) .size) (.composite (.prime (.exponent 6 (.palette 3 5 [96, 112, 139, 211, 666] []) .size) (.composite (.composite (.prime (.exponent 6 (.palette 3 5 [94, 106, 128, 176, 440] []) .size) (.composite (.composite (.prime (.exponent 6 (.palette 3 5 [92, 102, 118, 152, 320] []) .size) (.prime (.exponent 6 (.palette 3 5 [91, 99, 111, 137, 239] []) .size) (.composite (.composite (.prime (.exponent 6 (.palette 3 5 [90, 95, 104, 120, 175] [696555831]) .size) (.composite (.prime (.exponent 6 (.palette 3 5 [89, 93, 99, 108, 132] []) .size) .size))))))))))))))))) .size) (.composite (.prime (.exponent 5 (.palette 3 5 [84, 96, 115, 149, 239, 936] []) .size) (.prime (.exponent 5 (.palette 3 5 [83, 93, 108, 132, 195, 573] []) .size) (.composite (.prime (.exponent 5 (.palette 3 5 [82, 90, 100, 118, 156, 347] []) .size) (.composite (.composite (.prime (.exponent 5 (.palette 3 5 [80, 86, 93, 105, 127, 223] []) .size) (.composite (.composite (.prime (.exponent 5 (.palette 3 5 [79, 83, 88, 95, 108, 149] []) .size) .ratio)))))))))))))) .size) (.composite (.composite (.prime (.exponent 4 (.composite (.prime (.exponent 5 (.palette 3 5 [81, 93, 110, 141, 218, 784] []) .size) (.prime (.exponent 5 (.palette 3 5 [81, 90, 103, 125, 179, 480] []) .size) (.composite (.prime (.exponent 5 (.palette 3 5 [80, 86, 95, 111, 143, 290] []) .size) (.composite (.composite (.prime (.exponent 5 (.palette 3 5 [78, 83, 89, 99, 116, 187] []) .size) .ratio)))))))) .size) (.composite (.prime (.exponent 4 (.palette 3 5 [73, 79, 88, 101, 120, 170, 433] []) .size) (.prime (.exponent 4 (.palette 3 5 [72, 78, 84, 92, 105, 133, 250] []) .size) (.composite (.prime (.exponent 4 (.palette 3 5 [71, 75, 79, 84, 91, 103, 147] []) .size) .ratio))))))))) .size) (.prime (.exponent 3 (.composite (.composite (.prime (.exponent 4 (.composite (.prime (.exponent 5 (.prime (.exponent 6 (.palette 3 5 [91, 108, 138, 211, 734] []) .size) (.composite (.prime (.exponent 6 (.palette 3 5 [90, 103, 124, 177, 471] []) .size) (.composite (.composite (.prime (.exponent 6 (.palette 3 5 [88, 97, 114, 148, 311] []) .size) (.composite (.composite (.prime (.exponent 6 (.palette 3 5 [86, 94, 105, 128, 226] []) .size) (.prime (.exponent 6 (.palette 3 5 [85, 91, 99, 115, 169] []) .size) .ratio)))))))))) .size) (.prime (.exponent 5 (.palette 3 5 [80, 89, 102, 122, 173, 449] []) .size) (.composite (.prime (.exponent 5 (.composite (.composite (.prime (.exponent 6 (.palette 3 5 [85, 94, 108, 138, 272] []) .size) (.composite (.composite (.prime (.exponent 6 (.palette 3 5 [84, 91, 100, 120, 197] []) .size) (.prime (.exponent 6 (.palette 3 5 [83, 88, 94, 107, 147] []) .size) .ratio))))))) .size) (.composite (.composite (.prime (.exponent 5 (.palette 3 5 [77, 82, 88, 96, 113, 175] []) .size) .ratio)))))))) .size) (.composite (.prime (.exponent 4 (.prime (.exponent 5 (.palette 3 5 [79, 87, 99, 118, 164, 405] []) .size) (.composite (.prime (.exponent 5 (.palette 3 5 [77, 84, 91, 105, 132, 245] []) .size) (.composite (.composite (.prime (.exponent 5 (.palette 3 5 [76, 80, 86, 93, 107, 158] []) .size) .ratio)))))) .size) (.prime (.exponent 4 (.palette 3 5 [71, 77, 83, 90, 103, 128, 234] []) .size) .ratio)))))) .size) (.composite (.composite (.prime (.exponent 3 (.composite (.prime (.exponent 4 (.prime (.exponent 5 (.palette 3 5 [76, 84, 95, 111, 150, 339] []) .size) (.composite (.prime (.exponent 5 (.palette 3 5 [75, 81, 87, 99, 120, 205] []) .size) .ratio))) .size) (.prime (.exponent 4 (.palette 3 5 [70, 74, 80, 86, 97, 118, 196] []) .size) .ratio))) .size) (.composite (.prime (.exponent 3 (.prime (.exponent 4 (.palette 3 5 [69, 73, 78, 84, 94, 112, 177] []) .size) .ratio) .size) .ratio))))))))) (.exponent 2 (.composite (.composite (.prime (.exponent 3 (.prime (.exponent 4 (.composite (.composite (.prime (.exponent 5 (.palette 3 5 [50, 53, 56, 59, 62, 67] [9752822433, 11371350499]) .size) .size))) .size) .size) .size) .size))) .size)) (.composite (.composite (.prime (.exponent 2 (.prime (.exponent 3 (.composite (.composite (.prime (.exponent 4 (.composite (.prime (.exponent 5 (.prime (.exponent 6 (.palette 3 5 [87, 102, 127, 188, 582] []) .size) (.composite (.prime (.exponent 6 (.palette 3 5 [86, 97, 115, 158, 373] []) .size) (.composite (.composite (.prime (.exponent 6 (.palette 3 5 [84, 92, 105, 132, 247] []) .size) (.composite (.composite (.prime (.exponent 6 .ratio .size) .ratio))))))))) .size) (.prime (.exponent 5 (.palette 3 5 [77, 85, 96, 113, 154, 356] []) .size) (.composite (.prime (.exponent 5 (.composite (.composite (.prime (.exponent 6 (.palette 3 5 [81, 88, 100, 123, 215] []) .size) .ratio))) .size) .ratio))))) .size) (.composite (.prime (.exponent 4 (.prime (.exponent 5 (.palette 3 5 [76, 83, 93, 109, 146, 321] []) .size) (.composite (.prime (.exponent 5 (.palette 3 5 [74, 80, 86, 97, 117, 194] []) .size) .ratio))) .size) (.prime (.exponent 4 (.palette 3 5 [69, 74, 79, 85, 95, 114, 185] []) .size) .ratio)))))) .size) (.composite (.composite (.prime (.exponent 3 (.composite (.prime (.exponent 4 (.prime (.exponent 5 (.palette 3 5 [73, 80, 89, 103, 134, 269] []) .size) .ratio) .size) .ratio)) .size) .ratio)))) .size) (.prime (.exponent 2 (.composite (.composite (.prime (.exponent 3 (.composite (.prime (.exponent 4 (.prime (.exponent 5 (.palette 6 5 [73, 79, 88, 100, 129, 252] []) .size) .ratio) .size) .ratio)) .size) .ratio))) .size) .ratio)))))) _ (by decide) (by decide) (by decide)

theorem node4345 : (⟨[⟨3,3,true⟩,⟨11,2,true⟩,⟨13,1,false⟩],15,9⟩ : Box).ClosedBelow (10^21) :=
  sound (cuts := [(⟨[⟨3,3,true⟩,⟨11,2,true⟩,⟨13,1,true⟩],19,9⟩ : Box)]) (List.forall_mem_cons.mpr ⟨node4343,(by simp)⟩) (.exponent 2 (.composite (.prime (.exponent 3 (.palette 4 5 [78, 95, 121, 161, 243, 456, 1524, 54045] []) (.exponent 3 (.prime (.palette 3 5 [63, 75, 91, 120, 177, 369, 3179] []) (.composite (.prime (.exponent 4 (.composite (.composite (.prime .primitive (.prime .primitive (.composite (.composite (.prime (.exponent 5 (.composite (.prime .primitive (.prime .primitive (.composite (.prime .primitive (.composite (.composite (.prime .primitive .size)))))))) .size) (.composite (.prime (.exponent 5 (.palette 4 5 [66, 72, 80, 93, 116, 224] []) .size) (.prime (.exponent 5 (.palette 3 5 [65, 70, 75, 82, 95, 137] []) .size) (.composite (.prime (.exponent 5 (.palette 4 5 [64, 67, 70, 73, 76, 83] []) .size) .size)))))))))))) (.exponent 4 (.composite (.composite (.prime .primitive .size))) .size)) (.composite (.composite (.prime (.exponent 4 (.prime (.exponent 5 (.composite (.composite (.prime .primitive (.composite (.prime .primitive (.prime .primitive (.composite (.prime .primitive (.composite (.composite (.prime .primitive .size))))))))))) .size) (.composite (.composite (.prime (.exponent 5 (.composite (.prime .primitive (.prime .primitive (.composite (.prime .primitive (.composite (.composite (.prime .primitive .size)))))))) .size) (.composite (.prime (.exponent 5 (.palette 4 5 [63, 69, 76, 86, 104, 177] []) .size) (.prime (.exponent 5 (.palette 3 5 [63, 67, 71, 76, 85, 108] []) .size) .size))))))) .size) (.prime (.exponent 4 (.composite (.composite (.prime (.exponent 5 (.composite (.prime .primitive (.prime .primitive (.composite (.prime .primitive (.palette 3 5 [64, 66, 69, 71, 74, 78] [6427691083, 5380934369, 2240664227])))))) .size) (.composite (.prime (.exponent 5 (.prime .primitive (.composite (.prime .primitive .size))) .size) (.prime (.exponent 5 (.palette 3 5 [62, 66, 70, 74, 82, 101] []) .size) .size)))))) .size) (.composite (.composite (.prime (.exponent 4 (.composite (.prime (.exponent 5 (.prime .primitive (.composite (.prime .primitive .size))) .size) (.prime (.exponent 5 (.palette 3 5 [60, 64, 67, 70, 75, 85] []) .size) .size))) .size) (.composite (.prime (.exponent 4 (.prime (.exponent 5 (.palette 3 5 [59, 62, 65, 68, 71, 76] []) .size) .size) .size) .size)))))))))))) (.exponent 3 (.palette 4 5 [38, 42, 47, 51, 59, 69, 89, 187] []) .size))) (.cut 0))) (.exponent 2 (.composite (.prime (.exponent 3 (.palette 3 5 [56, 66, 79, 96, 128, 194, 422, 4157] []) (.exponent 3 (.prime (.palette 3 5 [44, 49, 54, 63, 75, 102, 244] []) (.composite (.prime (.exponent 4 (.palette 4 5 [43, 45, 49, 53, 58, 68, 98] []) .size) .size))) .size)) (.prime (.palette 3 5 [55, 63, 72, 85, 105, 144, 265, 1503] []) (.composite (.prime (.exponent 3 (.composite (.composite (.prime (.exponent 4 (.palette 3 5 [59, 66, 74, 87, 110, 169, 539] []) .size) (.prime (.exponent 4 (.composite (.composite (.prime (.exponent 5 (.composite (.prime (.exponent 6 (.palette 3 5 [69, 78, 93, 125, 264] []) .size) (.prime (.exponent 6 (.palette 3 5 [69, 76, 86, 104, 178] []) .size) (.composite (.prime (.palette 3 5 [68, 72, 77, 87, 114] [572565191]) (.composite (.composite (.prime (.palette 3 5 [66, 68, 71, 73, 75] [656658309]) .size)))))))) .size) (.composite (.prime (.exponent 5 (.palette 3 5 [62, 67, 74, 83, 99, 160] []) .size) (.prime (.exponent 5 (.palette 3 5 [62, 66, 69, 73, 81, 98] []) .size) .size)))))) .size) (.composite (.composite (.prime (.exponent 4 (.composite (.prime (.exponent 5 (.palette 3 5 [61, 65, 71, 78, 90, 134] []) .size) (.prime (.exponent 5 (.palette 3 5 [60, 63, 66, 69, 74, 82] []) .size) .size))) .size) (.composite (.prime (.exponent 4 (.palette 3 5 [56, 59, 62, 65, 67, 70, 74] []) .size) .size))))))))) .size) (.composite (.composite (.prime (.exponent 3 (.prime (.exponent 4 (.composite (.composite (.prime (.exponent 5 (.composite (.prime (.exponent 6 (.palette 3 5 [66, 74, 86, 111, 210] []) .size) (.prime (.exponent 6 (.palette 3 5 [66, 72, 79, 92, 141] []) .size) (.composite (.prime (.palette 3 5 [64, 68, 71, 77, 90] [263598997]) .size))))) .size) (.composite (.prime (.exponent 5 (.palette 3 5 [60, 64, 70, 77, 88, 127] []) .size) (.prime (.exponent 5 (.palette 3 5 [60, 63, 65, 68, 72, 78] []) .size) .size)))))) .size) (.composite (.composite (.prime (.exponent 4 (.composite (.prime (.exponent 5 (.palette 3 5 [58, 62, 67, 72, 80, 106] []) .size) .size)) .size) .size)))) .size) (.prime (.exponent 3 (.composite (.composite (.prime (.exponent 4 (.composite (.prime (.exponent 5 (.prime (.exponent 6 (.palette 3 5 [61, 66, 71, 78, 99] []) .size) .size) .size) .size)) .size) .size))) .size) .size))))))))) (.exponent 2 (.composite (.prime (.palette 3 5 [41, 45, 51, 57, 67, 82, 117, 319] []) (.prime (.palette 3 5 [40, 43, 47, 51, 55, 61, 73, 115] []) .size))) .size))) _ (by decide) (by decide) (by decide)

theorem node4346 : (⟨[⟨3,3,true⟩,⟨11,3,true⟩,⟨13,1,false⟩],15,9⟩ : Box).ClosedBelow (10^21) :=
  sound (cuts := []) (by simp) (.exponent 2 (.composite (.prime (.exponent 3 (.palette 3 5 [57, 67, 81, 99, 133, 205, 459, 4913] []) (.exponent 3 (.prime (.exponent 4 (.composite (.prime .primitive (.composite (.composite (.prime .primitive (.prime .primitive .size)))))) .size) (.composite (.prime (.exponent 4 (.palette 4 5 [44, 47, 51, 55, 61, 74, 116] []) .size) .size))) .size)) (.prime (.exponent 3 (.composite (.prime (.exponent 4 (.composite (.composite (.prime (.exponent 5 (.palette 3 5 [74, 88, 110, 153, 289, 1777] []) (.exponent 5 (.palette 3 5 [42, 45, 47, 49, 53, 61] []) .size)) (.prime (.exponent 5 (.composite (.composite (.prime .primitive (.composite (.prime .primitive (.prime .primitive (.composite (.prime .primitive (.composite (.composite (.prime .primitive (.composite (.composite (.prime .primitive (.prime .primitive .size))))))))))))))) .size) (.composite (.composite (.prime (.exponent 5 (.palette 3 5 [71, 79, 93, 116, 173, 510] []) .size) (.composite (.prime (.exponent 5 (.palette 3 5 [70, 77, 87, 103, 137, 309] []) .size) (.prime (.exponent 5 (.palette 3 5 [69, 75, 82, 91, 112, 189] []) .size) (.composite (.prime (.exponent 5 (.palette 3 5 [68, 72, 75, 81, 90, 114] []) .size) .size)))))))))))) (.exponent 4 (.composite (.composite (.prime (.exponent 5 (.prime .primitive .size) .size) .size))) .size)) (.composite (.composite (.prime (.exponent 4 (.prime (.exponent 5 (.composite (.composite (.prime .primitive (.composite (.prime .primitive (.prime .primitive (.composite (.prime .primitive (.composite (.composite (.prime .primitive (.composite (.composite (.prime .primitive .size)))))))))))))) .size) (.composite (.composite (.prime (.exponent 5 (.palette 3 5 [68, 76, 87, 108, 154, 405] []) .size) (.composite (.prime (.exponent 5 (.palette 3 5 [67, 73, 82, 95, 122, 245] []) .size) (.prime (.exponent 5 (.palette 3 5 [66, 71, 77, 85, 100, 150] []) .size) (.composite (.prime (.exponent 5 (.palette 3 5 [66, 68, 71, 75, 80, 91] []) .size) .size))))))))) .size) (.prime (.exponent 4 (.composite (.composite (.prime (.exponent 5 (.palette 3 5 [67, 75, 86, 105, 149, 379] []) .size) (.composite (.prime (.exponent 5 (.prime (.exponent 6 (.palette 3 5 [72, 81, 93, 118, 229] []) .size) (.composite (.prime (.exponent 6 (.palette 3 5 [71, 77, 84, 99, 147] []) .size) (.composite (.composite (.prime (.palette 3 5 [69, 72, 77, 83, 97] [657344363]) .size)))))) .size) (.prime (.exponent 5 (.palette 3 5 [66, 70, 76, 83, 97, 140] []) .size) (.composite (.prime (.exponent 5 (.composite (.composite (.prime (.exponent 6 (.palette 3 5 [68, 70, 74, 77, 85] []) .size) .size))) .size) .size)))))))) .size) (.composite (.composite (.prime (.exponent 4 (.palette 3 5 [60, 64, 70, 77, 88, 108, 192] []) .size) (.composite (.prime (.exponent 4 (.prime (.exponent 5 (.palette 3 5 [63, 67, 71, 75, 84, 106] []) .size) .size) .size) .size))))))))))) (.exponent 3 (.composite (.prime (.exponent 4 (.palette 3 5 [42, 45, 49, 52, 57, 66, 93] []) .size) .size)) .size)) (.composite (.prime (.exponent 3 (.composite (.composite (.prime (.exponent 4 (.palette 3 5 [61, 68, 77, 90, 116, 183, 637] []) .size) (.prime (.exponent 4 (.composite (.composite (.prime (.exponent 5 (.composite (.prime (.exponent 6 (.palette 3 5 [72, 82, 99, 135, 313] []) .size) (.prime (.exponent 6 (.palette 3 5 [71, 79, 91, 113, 210] []) .size) (.composite (.prime (.exponent 6 (.palette 3 5 [70, 75, 82, 95, 135] []) .size) (.composite (.composite (.prime (.exponent 6 (.palette 3 5 [68, 71, 75, 79, 89] []) .size) .size)))))))) .size) (.composite (.prime (.exponent 5 (.palette 3 5 [64, 70, 77, 88, 107, 189] []) .size) (.prime (.exponent 5 (.palette 3 5 [64, 68, 72, 78, 88, 116] []) .size) .size)))))) .size) (.composite (.composite (.prime (.exponent 4 (.composite (.prime (.exponent 5 (.palette 3 5 [62, 67, 74, 83, 98, 159] []) .size) (.prime (.exponent 5 (.palette 3 5 [62, 65, 69, 73, 80, 97] []) .size) .size))) .size) (.composite (.prime (.exponent 4 (.palette 3 5 [58, 61, 64, 67, 71, 76, 87] []) .size) .size))))))))) .size) (.composite (.composite (.prime (.exponent 3 (.prime (.exponent 4 (.composite (.composite (.prime (.exponent 5 (.composite (.prime (.exponent 6 (.palette 3 5 [69, 77, 91, 121, 248] []) .size) (.prime (.palette 3 5 [68, 75, 84, 100, 166] [351482679]) (.composite (.prime (.palette 3 5 [67, 71, 75, 84, 107] [745792851]) .size))))) .size) (.composite (.prime (.exponent 5 (.palette 3 5 [62, 67, 73, 81, 95, 150] []) .size) (.prime (.exponent 5 (.palette 3 5 [61, 65, 68, 72, 78, 92] []) .size) .size)))))) .size) (.composite (.composite (.prime (.exponent 4 (.composite (.prime (.exponent 5 (.palette 3 5 [60, 64, 70, 76, 87, 126] []) .size) (.prime (.exponent 5 (.palette 3 5 [59, 62, 65, 68, 71, 77] []) .size) .size))) .size) .size)))) .size) (.prime (.exponent 3 (.composite (.composite (.prime (.exponent 4 (.composite (.prime (.exponent 5 (.prime (.palette 3 5 [63, 68, 75, 84, 118] [1164484291]) (.composite (.prime (.palette 3 5 [62, 65, 67, 71, 75] [1362335759]) .size))) .size) (.prime (.exponent 5 (.palette 3 5 [59, 62, 64, 66, 69, 72] []) .size) .size))) .size) .size))) .size) .size))))))))) (.exponent 2 (.composite (.prime (.palette 4 5 [42, 47, 52, 59, 70, 87, 127, 377] []) (.prime (.exponent 3 (.composite (.prime (.exponent 4 (.palette 3 5 [45, 48, 53, 58, 65, 80, 136] []) .size) (.composite (.composite (.prime (.exponent 4 (.palette 3 5 [43, 46, 48, 50, 52, 56, 59] []) .size) .size))))) .size) .size))) .size)) _ (by decide) (by decide) (by decide)

theorem node4348 : (⟨[⟨3,3,true⟩,⟨13,1,true⟩,⟨17,2,true⟩,⟨19,1,true⟩],31,8⟩ : Box).ClosedBelow (10^21) :=
  sound (cuts := []) (by simp) (.prime (.exponent 4 (.composite (.composite (.prime (.exponent 5 (.palette 6 5 [87, 101, 126, 176, 320, 1745] []) .size) (.composite (.prime (.exponent 5 (.prime (.exponent 6 (.composite (.prime (.palette 3 5 [119, 156, 254, 1058] [7408622187, 5208339953]) (.composite (.composite (.prime (.palette 3 5 [115, 144, 223, 742] [25752289713, 14849318947]) (.composite (.composite (.prime (.palette 3 5 [112, 138, 198, 554] [732295071, 13913606349]) (.prime (.palette 3 5 [111, 132, 180, 448] [1263840649, 24012972331]) (.composite (.composite (.prime (.palette 3 5 [109, 125, 165, 346] [30487294967, 3147807573]) (.composite (.prime (.palette 3 5 [107, 122, 152, 279] [2995067059, 23017403721]) (.prime (.palette 3 5 [106, 118, 140, 222] [25196103293, 4281776967]) (.composite (.composite (.prime (.palette 4 5 [104, 113, 127, 167] [14274041291]) (.composite (.prime (.palette 3 5 [103, 108, 115, 131] [10728038183, 499503077]) .size)))))))))))))))))))) .size) (.composite (.prime (.exponent 6 (.palette 3 5 [97, 113, 140, 213, 679] []) .size) (.composite (.composite (.prime (.exponent 6 (.palette 3 5 [94, 106, 128, 178, 449] []) .size) (.composite (.composite (.prime (.exponent 6 (.palette 3 5 [92, 103, 119, 154, 326] []) .size) (.prime (.exponent 6 (.palette 3 5 [92, 99, 112, 138, 243] []) .size) (.composite (.composite (.prime (.exponent 6 (.palette 3 5 [90, 96, 105, 121, 179] []) .size) (.composite (.prime (.exponent 6 (.palette 3 5 [89, 94, 99, 109, 134] []) .size) .size))))))))))))))) .size) (.prime (.exponent 5 (.composite (.prime (.exponent 6 (.composite (.composite (.prime (.palette 3 5 [111, 138, 208, 648] [34413422839, 34172832341]) (.composite (.composite (.prime (.palette 3 5 [108, 132, 185, 483] [4656032313, 11004338747]) (.prime (.palette 3 5 [107, 126, 168, 390] [8312897247, 3024497293]) (.composite (.composite (.prime (.palette 3 5 [105, 120, 154, 301] [3522026401, 28188364019]) (.composite (.prime (.palette 3 5 [103, 116, 142, 243] [16415479877, 2053016863]) (.palette 3 5 [96, 103, 112, 131, 194] [3594943267, 29573784473]))))))))))))) .size) (.composite (.composite (.prime (.exponent 6 (.palette 3 5 [94, 105, 126, 174, 428] []) .size) (.composite (.composite (.prime (.exponent 6 (.palette 4 5 [92, 101, 117, 150, 311] [15500296311]) .size) (.prime (.exponent 6 (.palette 3 5 [91, 98, 110, 135, 232] []) .size) (.composite (.composite (.prime (.exponent 6 (.palette 3 5 [89, 95, 103, 119, 170] []) .size) (.composite (.prime (.exponent 6 (.palette 3 5 [88, 93, 98, 107, 128] []) .size) .size)))))))))))))) .size) (.composite (.prime (.exponent 5 (.composite (.composite (.prime (.exponent 6 (.palette 3 5 [92, 103, 123, 166, 392] []) .size) (.composite (.composite (.prime (.exponent 6 (.palette 3 5 [90, 99, 113, 144, 284] []) .size) (.prime (.exponent 6 (.palette 3 5 [89, 96, 107, 129, 212] []) .size) (.composite (.composite (.prime (.exponent 6 (.palette 3 5 [88, 93, 100, 113, 156] []) .size) (.composite (.prime (.exponent 6 (.palette 3 5 [87, 91, 95, 102, 117] []) .size) .size)))))))))))) .size) (.composite (.composite (.prime (.exponent 5 (.palette 3 5 [82, 88, 96, 109, 135, 252] []) .size) (.composite (.composite (.prime (.exponent 5 (.prime (.exponent 6 (.palette 3 5 [85, 91, 99, 115, 169] []) .size) (.composite (.composite (.prime (.exponent 6 (.palette 3 5 [84, 87, 93, 101, 124] []) .size) .size)))) .size) (.prime (.exponent 5 (.palette 3 5 [80, 83, 87, 92, 100, 120] []) .size) .size))))))))))))))) .size) (.composite (.composite (.prime (.exponent 4 (.palette 5 5 [75, 83, 95, 114, 147, 232, 887] []) .size) (.composite (.prime (.exponent 4 (.prime (.exponent 5 (.composite (.prime (.exponent 6 (.palette 3 5 [91, 104, 126, 181, 489] []) .size) (.composite (.composite (.prime (.exponent 6 (.palette 3 5 [88, 98, 115, 151, 324] []) .size) (.composite (.composite (.prime (.exponent 6 (.palette 3 5 [87, 95, 106, 131, 235] []) .size) (.prime (.exponent 6 (.palette 3 5 [86, 92, 100, 117, 175] [28588788119, 17909483061]) .size) (.composite (.composite (.prime (.exponent 6 (.palette 3 5 [84, 88, 94, 103, 129] []) .size) (.composite (.prime (.palette 3 5 [83, 86, 89, 93, 97] [711712429, 814209751]) .size)))))))))))))) .size) (.composite (.prime (.exponent 5 (.palette 3 5 [80, 87, 96, 112, 145, 296] []) .size) (.composite (.composite (.prime (.exponent 5 (.palette 3 5 [78, 83, 90, 99, 118, 191] []) .size) (.composite (.composite (.prime (.exponent 5 (.palette 3 5 [77, 81, 85, 90, 100, 128] []) .size) (.prime (.exponent 5 (.composite (.composite (.prime (.palette 3 5 [79, 81, 84, 86, 91] [819475551, 647379469]) .size))) .size) .size)))))))))) .size) (.prime (.exponent 4 (.composite (.prime (.exponent 5 (.composite (.composite (.prime (.exponent 6 (.palette 3 5 [86, 95, 110, 141, 282] []) .size) (.composite (.composite (.prime (.exponent 6 (.palette 3 5 [84, 91, 102, 122, 205] []) .size) (.prime (.exponent 6 (.palette 3 5 [84, 89, 95, 110, 153] [8374553857, 9037240083]) .size) (.composite (.composite (.prime (.palette 4 5 [82, 85, 90, 96, 112] [254306431]) .size)))))))))) .size) (.composite (.composite (.prime (.exponent 5 (.palette 3 5 [78, 82, 89, 98, 115, 182] []) .size) (.composite (.composite (.prime (.exponent 5 (.prime (.palette 4 5 [80, 84, 88, 98, 122] [486330781]) (.composite (.composite (.prime (.palette 3 5 [78, 80, 83, 86, 89] [171812323, 238642137]) .size)))) .size) .size)))))))) .size) (.composite (.prime (.exponent 4 (.composite (.composite (.prime (.exponent 5 (.palette 3 5 [76, 81, 87, 95, 110, 166] []) .size) (.composite (.composite (.prime (.exponent 5 (.palette 3 5 [75, 78, 82, 86, 93, 111] []) .size) .size)))))) .size) (.composite (.composite (.prime (.exponent 4 (.palette 3 5 [71, 74, 77, 79, 83, 88, 99] []) .size) .size)))))))))))) _ (by decide) (by decide) (by decide)

theorem node4349 : (⟨[⟨3,3,true⟩,⟨13,1,true⟩,⟨17,2,true⟩,⟨19,1,true⟩,⟨23,1,false⟩],25,7⟩ : Box).ClosedBelow (10^21) :=
  sound (cuts := []) (by simp) (.exponent 4 (.composite (.composite (.prime (.exponent 5 (.palette 3 5 [95, 120, 161, 254, 620, 8184] []) (.exponent 5 (.palette 3 5 [54, 61, 69, 82, 115, 282] []) .size)) (.prime (.exponent 5 (.composite (.composite (.prime (.exponent 6 (.palette 4 5 [114, 147, 223, 487, 4478] []) (.exponent 6 (.palette 3 5 [55, 60, 67, 80, 121] []) .size)) (.composite (.prime (.exponent 6 (.palette 3 5 [112, 142, 206, 407, 2808] []) (.palette 4 5 [53, 56, 59, 63, 68] [368820089])) (.prime (.exponent 6 (.composite (.prime .primitive (.composite (.composite (.prime .primitive (.composite (.composite (.prime (.palette 3 5 [130, 167, 264, 988] [18776055457, 8173815283]) (.prime (.palette 3 5 [129, 160, 241, 798] [15303305783, 286777877]) (.composite (.composite (.prime (.palette 3 5 [126, 152, 220, 616] [13932860489, 12978454891]) (.composite (.prime (.palette 3 5 [124, 148, 203, 497] [6601971853, 9247052407]) (.palette 3 5 [111, 123, 143, 188, 397] [3978350363, 17493450497]))))))))))))))) .size) (.composite (.prime (.exponent 6 (.palette 3 5 [109, 130, 170, 284, 1211] []) .size) (.composite (.composite (.prime (.exponent 6 (.palette 3 5 [106, 123, 156, 238, 801] []) .size) (.composite (.composite (.prime (.exponent 6 (.palette 3 5 [104, 119, 144, 206, 582] []) .size) (.prime (.exponent 6 (.palette 3 5 [103, 115, 135, 185, 434] []) .size) (.composite (.composite (.prime (.exponent 6 (.palette 3 5 [101, 111, 127, 162, 319] []) .size) (.composite (.prime (.exponent 6 (.palette 3 5 [100, 108, 121, 146, 240] []) .size) (.prime (.exponent 6 (.palette 3 5 [99, 105, 114, 130, 176] [4550016833, 21313270227]) .size) (.composite (.composite (.prime (.exponent 6 (.palette 3 5 [98, 102, 107, 113, 127] [19547196071, 19304565349]) .size) .size)))))))))))))))))))))))) (.exponent 5 (.palette 3 5 [53, 57, 62, 71, 87, 144] []) .size)) (.composite (.composite (.prime (.exponent 5 (.palette 4 5 [92, 108, 136, 194, 372, 2353] []) (.exponent 5 (.palette 3 5 [50, 52, 55, 58, 61, 63] []) .size)) (.composite (.prime (.exponent 5 (.palette 3 5 [90, 105, 128, 172, 295, 1427] []) .size) (.prime (.exponent 5 (.composite (.prime (.exponent 6 (.palette 3 5 [102, 120, 152, 241, 873] []) .size) (.composite (.composite (.prime (.exponent 6 (.palette 3 5 [99, 113, 140, 202, 578] []) .size) (.composite (.composite (.prime (.exponent 6 (.palette 3 5 [97, 109, 129, 175, 419] []) .size) (.prime (.exponent 6 (.palette 3 5 [97, 106, 121, 157, 313] [35057480873, 28255182987]) .size) (.composite (.composite (.prime (.exponent 6 (.palette 3 5 [95, 102, 114, 138, 230] []) .size) (.composite (.prime (.exponent 6 (.palette 3 5 [94, 100, 108, 124, 173] []) .size) (.prime (.exponent 6 (.palette 3 5 [93, 97, 103, 110, 126] [19280479261, 8075333159]) .size) .size))))))))))))))) .size) (.composite (.prime (.exponent 5 (.palette 3 5 [88, 98, 111, 136, 193, 528] []) .size) (.composite (.composite (.prime (.exponent 5 (.palette 3 5 [86, 93, 104, 120, 157, 340] []) .size) (.composite (.composite (.prime (.exponent 5 (.palette 3 5 [85, 91, 98, 109, 134, 228] []) .size) (.prime (.exponent 5 (.composite (.composite (.prime (.exponent 6 (.palette 3 5 [88, 93, 102, 116, 162] []) .size) (.composite (.prime (.exponent 6 (.palette 3 5 [87, 91, 96, 104, 122] []) .size) .size))))) .size) (.composite (.composite (.prime (.exponent 5 (.palette 3 5 [83, 86, 89, 93, 99, 111] []) .size) .size)))))))))))))))))))))) (.exponent 4 (.composite (.composite (.prime (.exponent 5 (.prime (.palette 3 5 [64, 73, 89, 129, 355] [4563934827, 1150177713]) (.composite (.composite (.prime (.palette 3 5 [61, 68, 80, 105, 208] [5108590801, 1991465219]) (.composite (.prime (.palette 3 5 [60, 66, 74, 87, 130] [4378309357, 7130469783]) (.prime (.palette 3 5 [60, 63, 68, 73, 87] [5501249759, 9451985421]) .size))))))) .size) (.prime (.exponent 5 (.composite (.composite (.prime (.palette 3 5 [61, 67, 78, 101, 194] [9157851153, 27473553459, 21884355907, 28092797319, 4807141321, 11015582733]) (.composite (.prime (.palette 3 5 [59, 65, 72, 84, 122] [22362848621, 6242619463, 29395602199, 27578107083, 27340880197, 25523385081]) (.palette 3 5 [56, 59, 62, 66, 70, 82] [4187897461, 12563692383, 18724125359, 5052752003, 25749412877, 12078039521])))))) .size) (.composite (.composite (.prime (.exponent 5 (.palette 6 5 [54, 57, 62, 68, 77, 102] []) .size) .size))))))) .size)) _ (by decide) (by decide) (by decide)

theorem node4350 : (⟨[⟨3,3,true⟩,⟨13,1,true⟩,⟨17,2,true⟩],25,9⟩ : Box).ClosedBelow (10^21) :=
  sound (cuts := []) (by simp) (.composite (.composite (.prime (.exponent 3 (.prime (.exponent 4 (.composite (.composite (.prime (.exponent 5 (.composite (.prime (.exponent 6 (.palette 3 5 [93, 113, 152, 259, 1143] []) .size) (.prime (.exponent 6 (.composite (.prime (.palette 3 5 [110, 140, 216, 768] [45128500201, 29584812619]) (.composite (.composite (.prime (.palette 3 5 [106, 130, 190, 539] [4440866699, 38384428881]) (.composite (.composite (.prime (.palette 3 5 [103, 124, 169, 402] [10225461733, 10315619327]) (.prime (.palette 3 5 [103, 119, 154, 325] [37033043027, 13747241513]) (.composite (.composite (.prime (.palette 3 5 [100, 113, 140, 251] [6258717741, 26931560279]) (.composite (.prime (.palette 3 5 [99, 109, 129, 202] [9792765057, 2094382483]) (.prime (.palette 3 5 [98, 106, 119, 161] [31575447439, 2037002141]) (.palette 3 5 [92, 96, 101, 108, 121] [5405743047, 10725041093])))))))))))))))) .size) (.composite (.prime (.exponent 6 (.palette 3 5 [91, 104, 126, 181, 493] []) .size) (.composite (.composite (.prime (.exponent 6 (.palette 3 5 [89, 98, 115, 152, 326] []) .size) (.composite (.composite (.prime (.exponent 6 (.palette 3 5 [87, 95, 107, 131, 237] []) .size) (.prime (.exponent 6 (.palette 3 5 [86, 92, 100, 118, 177] []) .size) (.composite (.composite (.prime (.exponent 6 (.palette 3 5 [84, 88, 94, 103, 130] []) .size) (.composite (.prime (.palette 3 5 [83, 86, 89, 93, 97] [888910251, 164917169]) .size))))))))))))))))) .size) (.composite (.prime (.exponent 5 (.palette 3 5 [80, 90, 107, 135, 205, 693] []) .size) (.prime (.exponent 5 (.composite (.prime (.exponent 6 (.palette 3 5 [88, 100, 120, 168, 424] []) .size) (.composite (.composite (.prime (.exponent 6 (.palette 3 5 [86, 95, 110, 141, 281] []) .size) (.composite (.composite (.prime (.exponent 6 (.palette 3 5 [84, 91, 101, 122, 204] []) .size) (.prime (.exponent 6 (.palette 3 5 [83, 88, 95, 109, 152] []) .size) (.composite (.composite (.prime (.palette 3 5 [82, 85, 90, 96, 111] [402047617, 377003923]) .size)))))))))))) .size) (.composite (.prime (.exponent 5 (.palette 3 5 [78, 84, 92, 106, 135, 257] []) .size) (.composite (.composite (.prime (.exponent 5 (.palette 3 5 [76, 81, 87, 95, 109, 165] []) .size) (.composite (.composite (.prime (.exponent 5 (.palette 3 5 [75, 78, 82, 86, 93, 111] []) .size) .size)))))))))))))) .size) (.composite (.composite (.prime (.exponent 4 (.composite (.prime (.exponent 5 (.palette 3 5 [77, 87, 102, 127, 188, 581] []) .size) (.prime (.exponent 5 (.composite (.prime (.exponent 6 (.palette 3 5 [85, 96, 113, 154, 355] []) .size) (.composite (.composite (.prime (.exponent 6 (.palette 3 5 [83, 90, 103, 129, 235] []) .size) (.composite (.composite (.prime (.exponent 6 (.palette 3 5 [81, 87, 96, 111, 170] []) .size) (.prime (.exponent 6 (.palette 3 5 [81, 85, 90, 100, 127] [38466407437, 17985146103]) .size) .ratio))))))))) .size) (.composite (.prime (.exponent 5 (.palette 3 5 [76, 81, 88, 100, 123, 215] []) .size) (.composite (.composite (.prime (.exponent 5 (.palette 3 5 [74, 78, 83, 89, 100, 138] []) .size) .ratio)))))))) .size) (.composite (.prime (.exponent 4 (.palette 3 5 [70, 76, 83, 93, 109, 146, 321] []) .size) (.prime (.exponent 4 (.composite (.prime (.exponent 5 (.palette 3 5 [74, 79, 85, 95, 114, 185] []) .size) .ratio)) .size) .ratio))))))) .size) (.prime (.exponent 3 (.composite (.composite (.prime (.exponent 4 (.composite (.prime (.exponent 5 (.prime (.exponent 6 (.palette 3 5 [86, 100, 125, 182, 543] [30521391763, 406759657]) .size) (.composite (.prime (.exponent 6 (.palette 3 5 [85, 95, 112, 152, 348] []) .size) (.composite (.composite (.prime (.exponent 6 (.palette 3 5 [83, 90, 103, 128, 231] []) .size) (.composite (.composite (.prime (.exponent 6 (.palette 3 5 [81, 87, 95, 110, 167] []) .size) (.prime (.exponent 6 (.palette 3 5 [80, 84, 89, 99, 125] []) .size) .ratio)))))))))) .size) (.prime (.exponent 5 (.composite (.prime (.exponent 6 (.palette 3 5 [84, 94, 110, 149, 332] [57743061349, 66896505471]) .size) (.composite (.composite (.prime (.exponent 6 (.palette 3 5 [82, 89, 101, 125, 220] []) .size) (.composite (.composite (.prime (.exponent 6 (.palette 3 5 [80, 86, 93, 108, 159] [66578198257, 69192768483]) .size) (.prime (.exponent 6 .ratio .size) .size))))))))) .size) (.composite (.prime (.exponent 5 (.composite (.composite (.prime (.exponent 6 (.palette 3 5 [80, 87, 98, 119, 201] []) .size) (.composite (.composite (.prime (.exponent 6 (.palette 3 5 [79, 84, 91, 103, 146] []) .size) .ratio)))))) .size) (.composite (.composite (.prime (.exponent 5 (.palette 3 5 [73, 77, 81, 87, 97, 129] []) .size) .ratio)))))))) .size) (.composite (.prime (.exponent 4 (.prime (.exponent 5 (.composite (.prime (.exponent 6 (.palette 3 5 [82, 92, 107, 141, 300] []) .size) (.composite (.composite (.prime (.exponent 6 (.palette 3 5 [80, 87, 98, 118, 198] []) .size) (.composite (.composite (.prime (.exponent 6 (.palette 3 5 [78, 84, 90, 102, 144] []) .size) .ratio)))))))) .size) (.composite (.prime (.exponent 5 (.palette 3 5 [74, 79, 85, 95, 113, 181] []) .size) .ratio))) .size) (.prime (.exponent 4 (.composite (.prime (.exponent 5 (.composite (.composite (.prime (.exponent 6 (.palette 3 5 [78, 84, 93, 110, 173] []) .size) .ratio))) .size) .ratio)) .size) .ratio)))))) .size) (.composite (.composite (.prime (.exponent 3 (.composite (.prime (.exponent 4 (.prime (.exponent 5 (.composite (.prime (.exponent 6 (.palette 3 5 [79, 88, 100, 129, 251] []) .size) (.composite (.composite (.prime (.exponent 6 (.palette 3 5 [77, 83, 92, 108, 166] []) .size) .ratio))))) .size) (.composite (.prime (.exponent 5 (.palette 3 5 [71, 76, 81, 89, 104, 152] []) .size) .ratio))) .size) (.prime (.exponent 4 (.composite (.prime (.exponent 5 (.composite (.composite (.prime (.palette 3 5 [75, 80, 88, 101, 145] [885597103, 729131517]) .ratio))) .size) .ratio)) .size) .ratio))) .size) .ratio))))))) _ (by decide) (by decide) (by decide)

theorem node4351 : (⟨[⟨3,3,true⟩,⟨13,1,true⟩,⟨17,2,true⟩],21,9⟩ : Box).ClosedBelow (10^21) :=
  sound (cuts := [(⟨[⟨3,3,true⟩,⟨13,1,true⟩,⟨17,2,true⟩],25,9⟩ : Box)]) (List.forall_mem_cons.mpr ⟨node4350,(by simp)⟩) (.composite (.prime (.exponent 3 (.composite (.composite (.prime (.exponent 4 (.palette 3 5 [76, 88, 105, 133, 194, 394, 2934] []) (.exponent 4 (.palette 3 5 [47, 50, 53, 57, 63, 73, 101] []) .size)) (.prime (.exponent 4 (.composite (.composite (.prime (.exponent 5 (.composite (.prime (.exponent 6 (.palette 3 5 [98, 120, 165, 291, 1442] []) .size) (.prime (.exponent 6 (.palette 3 5 [97, 116, 151, 243, 969] [20413583021, 19921770199]) .size) (.composite (.prime (.exponent 6 (.palette 3 5 [95, 110, 136, 204, 622] []) .size) (.composite (.composite (.prime (.exponent 6 (.palette 3 5 [93, 104, 125, 170, 411] []) .size) (.composite (.composite (.prime (.exponent 6 (.palette 3 5 [91, 100, 115, 147, 298] []) .size) (.prime (.exponent 6 (.palette 3 5 [90, 97, 108, 132, 223] []) .size) (.composite (.composite (.prime (.exponent 6 (.palette 3 5 [88, 94, 102, 116, 164] []) .size) (.composite (.prime (.exponent 6 (.palette 3 5 [87, 92, 96, 104, 123] []) .size) .size))))))))))))))))) .size) (.composite (.prime (.exponent 5 (.palette 3 5 [83, 95, 113, 146, 231, 874] []) .size) (.prime (.exponent 5 (.composite (.prime (.exponent 6 (.palette 3 5 [92, 106, 129, 189, 535] []) .size) (.composite (.composite (.prime (.exponent 6 (.palette 3 5 [90, 100, 119, 158, 354] []) .size) (.composite (.composite (.prime (.exponent 6 (.palette 3 5 [88, 97, 110, 137, 257] []) .size) (.prime (.exponent 6 (.palette 3 5 [87, 94, 103, 123, 192] []) .size) (.composite (.composite (.prime (.exponent 6 (.palette 3 5 [86, 90, 97, 108, 141] []) .size) (.composite (.prime (.exponent 6 (.palette 3 5 [85, 88, 92, 97, 106] []) .size) .size)))))))))))))) .size) (.composite (.prime (.exponent 5 (.palette 3 5 [81, 88, 98, 115, 151, 324] []) .size) (.composite (.composite (.prime (.exponent 5 (.palette 3 5 [79, 84, 92, 102, 123, 208] []) .size) (.composite (.composite (.prime (.exponent 5 (.palette 3 5 [78, 82, 87, 93, 105, 140] []) .size) (.prime (.exponent 5 (.palette 3 5 [78, 80, 83, 86, 90, 99] []) .size) .size))))))))))))))) .size) (.composite (.composite (.prime (.exponent 4 (.composite (.prime (.exponent 5 (.palette 3 5 [81, 91, 108, 138, 211, 732] []) .size) (.prime (.exponent 5 (.composite (.prime (.exponent 6 (.palette 3 5 [89, 101, 122, 173, 448] []) .size) (.composite (.composite (.prime (.exponent 6 (.palette 3 5 [87, 96, 112, 145, 296] []) .size) (.composite (.composite (.prime (.exponent 6 (.palette 3 5 [85, 93, 103, 125, 215] []) .size) (.prime (.exponent 6 (.palette 3 5 [84, 90, 97, 112, 160] [459438831, 8729337789]) .size) (.composite (.composite (.prime (.exponent 6 (.palette 3 5 [83, 86, 91, 99, 118] []) .size) .size)))))))))))) .size) (.composite (.prime (.exponent 5 (.palette 3 5 [79, 85, 94, 108, 138, 271] []) .size) (.composite (.composite (.prime (.exponent 5 (.palette 3 5 [77, 81, 88, 96, 112, 174] []) .size) (.composite (.composite (.prime (.exponent 5 (.palette 3 5 [76, 79, 83, 87, 96, 117] []) .size) .size))))))))))) .size) (.composite (.prime (.exponent 4 (.palette 3 5 [72, 79, 87, 99, 118, 164, 404] []) .size) (.prime (.exponent 4 (.composite (.prime (.exponent 5 (.palette 3 5 [77, 83, 90, 103, 128, 233] []) .size) (.composite (.composite (.prime (.exponent 5 (.palette 3 5 [75, 79, 85, 92, 104, 150] []) .size) (.composite (.composite (.prime (.exponent 5 (.palette 3 5 [74, 77, 80, 83, 89, 100] []) .size) .size)))))))) .size) (.composite (.prime (.exponent 4 (.palette 3 5 [71, 74, 78, 83, 89, 100, 137] []) .size) .size)))))))))))) (.exponent 3 (.composite (.composite (.prime (.exponent 4 (.prime (.exponent 5 (.palette 4 5 [52, 56, 60, 68, 82, 127] [8755918513]) .size) (.composite (.composite (.prime (.exponent 5 (.palette 3 5 [50, 53, 56, 59, 62, 67] [90030019, 1710570361]) .size) .size)))) .size) (.prime (.exponent 4 (.composite (.composite (.prime (.palette 4 5 [50, 52, 55, 58, 60, 62] [588281667, 243696841, 529314553]) .size))) .size) .size)))) .size)) (.cut 0))) _ (by decide) (by decide) (by decide)

theorem node4352 : (⟨[⟨3,3,true⟩,⟨13,1,true⟩,⟨19,1,true⟩,⟨23,1,true⟩,⟨31,1,false⟩],33,7⟩ : Box).ClosedBelow (10^21) :=
  sound (cuts := []) (by simp) (.exponent 4 (.composite (.composite (.prime (.exponent 5 (.palette 4 5 [133, 169, 238, 409, 1137, 21936] []) (.exponent 5 (.composite (.prime (.exponent 6 (.palette 4 5 [82, 96, 122, 187, 592] []) .size) (.prime (.exponent 6 (.composite (.prime (.palette 4 5 [93, 112, 155, 398] [24601961847]) (.composite (.composite (.prime (.palette 4 5 [90, 104, 136, 279] [8978594453]) (.composite (.composite (.prime (.palette 4 5 [88, 99, 121, 208] [8065517051]) (.prime (.palette 4 5 [87, 95, 110, 168] [7801073869]) (.composite (.composite (.prime (.palette 4 5 [85, 90, 101, 130] []) (.palette 4 5 [81, 84, 88, 93, 105] [2525192409]))))))))))))) .size) (.composite (.prime (.exponent 6 (.palette 4 5 [79, 88, 101, 130, 255] []) .size) (.composite (.composite (.prime (.exponent 6 (.palette 4 5 [78, 83, 93, 109, 169] []) .size) (.composite (.composite (.prime (.exponent 6 (.palette 4 5 [76, 80, 86, 94, 122] []) .size) (.prime (.palette 4 5 [75, 78, 80, 85, 91] [611693167]) .size)))))))))))) .size)) (.composite (.prime (.exponent 5 (.prime (.exponent 6 (.composite (.prime (.exponent 7 (.palette 4 5 [224, 363, 900, 13305] []) (.palette 4 5 [85, 100, 131, 283] [545154409])) (.composite (.composite (.prime (.exponent 7 (.palette 4 5 [217, 336, 790, 9333] []) (.palette 4 5 [80, 89, 108, 176] [837720209])) (.composite (.composite (.prime (.exponent 7 (.palette 4 5 [212, 321, 703, 6967] []) (.palette 4 5 [76, 82, 91, 118] [428905201])) (.prime (.exponent 7 (.palette 4 5 [210, 307, 641, 5631] []) (.palette 4 5 [75, 78, 82, 92] [107666561])) (.composite (.composite (.prime (.exponent 7 (.palette 4 5 [205, 292, 586, 4348] [18105627843]) .size) (.composite (.prime (.exponent 7 (.palette 4 5 [202, 284, 539, 3510] []) .size) (.prime (.exponent 7 (.palette 4 5 [201, 274, 499, 2800] [33771362497]) .size) (.composite (.composite (.prime (.exponent 7 (.palette 4 5 [197, 263, 452, 2107] [46207929639]) .size) (.composite (.prime (.exponent 7 (.palette 4 5 [194, 252, 408, 1648] []) .size) .ratio)))))))))))))))))))) (.exponent 6 (.palette 4 5 [77, 87, 103, 137, 309] []) .size)) (.composite (.prime (.exponent 6 (.palette 4 5 [161, 213, 326, 756, 8539] []) (.exponent 6 (.palette 4 5 [74, 81, 90, 110, 181] [41806055587]) .size)) (.composite (.composite (.prime (.exponent 6 (.palette 4 5 [157, 201, 299, 633, 5652] []) (.exponent 6 (.palette 4 5 [71, 74, 79, 87, 106] [6598762587]) .size)) (.composite (.composite (.prime (.exponent 6 (.palette 4 5 [154, 194, 277, 547, 4104] []) .size) (.prime (.exponent 6 (.palette 4 5 [153, 188, 260, 492, 3065] []) .size) (.composite (.composite (.prime (.exponent 6 (.composite (.prime (.palette 4 5 [181, 245, 432, 2252] [1123534519]) .ratio)) .size) .ratio))))))))))))) (.exponent 5 (.prime (.exponent 6 (.palette 4 5 [78, 88, 105, 140, 324] [47154057547, 32778089441]) .size) (.composite (.prime (.exponent 6 (.palette 4 5 [76, 84, 94, 118, 208] [13591253029]) .size) (.composite (.composite (.prime (.palette 4 5 [74, 79, 86, 98, 137] [1205673557, 1146927871]) (.composite (.composite (.prime (.exponent 6 (.palette 4 5 [73, 76, 80, 85, 100] [35779054257]) .size) .size))))))))) .size)) (.prime (.exponent 5 (.composite (.prime (.exponent 6 (.composite (.composite (.prime (.exponent 7 (.palette 4 5 [210, 321, 738, 8142] []) (.palette 4 5 [78, 85, 101, 153] [116098327])) (.composite (.composite (.prime (.exponent 7 (.palette 4 5 [204, 306, 656, 6078] []) (.palette 4 5 [73, 78, 85, 103] [172837303])) (.prime (.exponent 7 (.palette 4 5 [203, 294, 598, 4912] []) (.palette 4 5 [72, 74, 76, 80] [201289383])) (.composite (.composite (.prime (.exponent 7 (.palette 4 5 [198, 279, 547, 3793] [7398133429]) .size) (.composite (.prime (.exponent 7 (.palette 4 5 [195, 271, 504, 3061] []) .size) (.prime (.exponent 7 (.palette 4 5 [194, 262, 466, 2442] [44754623591]) .size) (.composite (.composite (.prime (.exponent 7 .ratio .size) .ratio)))))))))))))))) (.exponent 6 (.palette 4 5 [73, 80, 89, 107, 173] [128014292123, 99306978769]) .size)) (.composite (.composite (.prime (.exponent 6 (.palette 4 5 [155, 198, 294, 618, 5390] []) (.exponent 6 (.palette 4 5 [70, 73, 78, 84, 101] [44859368723, 134578106169]) .size)) (.composite (.composite (.prime (.exponent 6 (.prime (.exponent 7 (.palette 4 5 [191, 272, 534, 3913] []) .size) (.composite (.composite (.prime (.exponent 7 (.palette 4 5 [187, 259, 488, 3021] [19851929857]) .size) (.composite (.prime (.exponent 7 (.palette 4 5 [184, 251, 449, 2439] []) .size) .ratio)))))) .size) (.prime (.exponent 6 (.palette 4 5 [151, 185, 256, 480, 2922] []) .size) (.composite (.composite (.prime (.exponent 6 (.composite (.prime (.palette 4 5 [179, 241, 422, 2147] [2699750351, 3809919853]) .ratio)) .size) .ratio)))))))))))) (.exponent 5 (.composite (.prime (.exponent 6 (.palette 4 5 [75, 82, 91, 112, 189] []) .size) (.composite (.composite (.prime (.exponent 6 (.palette 4 5 [73, 77, 84, 94, 125] []) .size) (.composite (.composite (.prime (.exponent 6 (.palette 4 5 [71, 74, 77, 81, 91] []) .size) .size)))))))) .size)) (.composite (.prime (.exponent 5 (.composite (.composite (.prime (.exponent 6 (.palette 4 5 [153, 194, 286, 591, 4931] []) (.exponent 6 (.palette 4 5 [69, 72, 76, 81, 93] [6804298461]) .size)) (.composite (.composite (.prime (.exponent 6 (.palette 4 5 [149, 187, 264, 511, 3580] []) .size) (.prime (.exponent 6 (.palette 4 5 [148, 181, 248, 459, 2673] []) .size) .ratio))))))) (.exponent 5 (.composite (.composite (.prime (.palette 4 5 [70, 74, 79, 86, 104] [3006513413, 2548269839]) .size))) .size)) (.composite (.composite (.prime (.exponent 5 (.palette 4 5 [125, 146, 182, 254, 481, 3174] []) .size) (.composite (.composite (.prime (.exponent 5 (.prime (.exponent 6 (.palette 4 5 [142, 171, 230, 410, 2130] []) .size) .ratio) .size) .ratio)))))))))))))) (.exponent 4 (.composite (.composite (.prime (.exponent 5 (.palette 4 5 [75, 85, 100, 130, 204, 707] []) .size) (.composite (.prime (.exponent 5 (.palette 4 5 [74, 82, 95, 115, 161, 429] []) .size) (.prime (.exponent 5 (.composite (.prime (.exponent 6 (.palette 4 5 [80, 89, 102, 132, 262] []) .size) (.composite (.composite (.prime (.exponent 6 (.palette 4 5 [78, 84, 93, 111, 173] []) .size) (.composite (.composite (.prime (.exponent 6 (.palette 4 5 [76, 81, 86, 95, 126] []) .size) (.prime (.palette 4 5 [76, 78, 81, 86, 94] [144859931]) .size))))))))) .size) (.composite (.prime (.exponent 5 (.palette 4 5 [72, 77, 82, 91, 106, 159] []) .size) (.composite (.composite (.prime (.exponent 5 (.palette 4 5 [70, 73, 77, 80, 86, 102] []) .size) .size))))))))))) .size)) _ (by decide) (by decide) (by decide)

theorem node4353 : (⟨[⟨3,3,true⟩,⟨13,1,true⟩,⟨19,1,true⟩,⟨23,1,true⟩,⟨29,1,false⟩],31,7⟩ : Box).ClosedBelow (10^21) :=
  sound (cuts := []) (by simp) (.exponent 4 (.prime (.exponent 5 (.composite (.composite (.prime (.exponent 6 (.palette 4 5 [181, 262, 480, 1537, 44629] []) (.exponent 6 (.palette 4 5 [88, 106, 144, 252, 1206] []) .size)) (.composite (.prime (.exponent 6 (.palette 4 5 [177, 253, 443, 1285, 27988] []) (.exponent 6 (.palette 4 5 [84, 100, 128, 200, 682] [6354890247]) .size)) (.prime (.exponent 6 (.composite (.prime (.exponent 7 (.palette 4 5 [244, 407, 1071, 18811] []) (.palette 4 5 [93, 112, 156, 400] [205205061])) (.composite (.composite (.prime (.exponent 7 (.palette 4 5 [237, 377, 940, 13196] []) (.palette 4 5 [88, 100, 129, 248] [453523661])) (.composite (.composite (.prime (.exponent 7 (.palette 4 5 [231, 360, 836, 9850] []) (.palette 4 5 [83, 92, 108, 166] [153958829])) (.prime (.exponent 7 (.palette 4 5 [229, 345, 762, 7961] []) (.palette 4 5 [82, 87, 97, 130] [130467069])) (.composite (.composite (.prime (.exponent 7 (.palette 4 5 [223, 328, 696, 6147] [35951169847]) (.palette 4 5 [78, 80, 85, 91] [244729341])) (.composite (.prime (.exponent 7 (.palette 4 5 [220, 319, 641, 4962] []) .size) (.prime (.exponent 7 (.palette 4 5 [219, 308, 593, 3958] [4930711613]) .size) (.composite (.composite (.prime (.exponent 7 (.palette 4 5 [214, 295, 537, 2979] [14169694731]) .size) (.composite (.prime (.exponent 7 (.palette 4 5 [212, 283, 485, 2330] []) .size) (.composite (.composite (.prime (.exponent 7 (.palette 4 5 [208, 269, 439, 1877] []) .size) (.composite (.composite (.composite (.prime (.exponent 7 (.palette 4 5 [204, 258, 408, 1561] [7352381317]) .size) (.composite (.prime (.exponent 7 (.palette 4 5 [202, 253, 389, 1389] []) .size) (.prime (.exponent 7 (.palette 4 5 [201, 248, 374, 1242] []) .size) .ratio)))))))))))))))))))))))))))))) (.exponent 6 (.palette 4 5 [82, 95, 116, 163, 437] []) .size)) (.composite (.prime (.exponent 6 (.palette 4 5 [172, 232, 366, 899, 12073] []) (.exponent 6 (.palette 4 5 [80, 88, 101, 131, 256] [28980233623]) .size)) (.composite (.composite (.prime (.exponent 6 (.palette 4 5 [168, 219, 336, 753, 7992] []) (.exponent 6 (.palette 4 5 [76, 81, 89, 103, 150] [19802573423]) .size)) (.composite (.composite (.prime (.exponent 6 (.palette 4 5 [165, 211, 310, 650, 5802] []) (.exponent 6 (.palette 4 5 [73, 76, 79, 84, 98] [46875717647]) .size)) (.prime (.exponent 6 (.palette 4 5 [164, 205, 292, 585, 4333] []) .size) (.composite (.composite (.prime (.exponent 6 (.composite (.prime (.exponent 7 (.palette 4 5 [197, 275, 514, 3184] []) .size) (.prime (.exponent 7 (.palette 4 5 [196, 265, 475, 2540] [63776238677]) .size) (.composite (.composite (.prime (.exponent 7 (.palette 4 5 [192, 254, 430, 1912] [45383320499]) .size) (.composite (.prime (.exponent 7 (.palette 4 5 [190, 244, 388, 1495] []) .size) .ratio)))))))) .size) (.composite (.prime (.exponent 6 (.palette 4 5 [159, 193, 260, 461, 2397] []) .size) (.prime (.exponent 6 (.composite (.composite (.prime (.exponent 7 (.palette 4 5 [188, 247, 412, 1754] [70686530321]) .size) (.composite (.prime (.exponent 7 (.palette 4 5 [185, 237, 372, 1372] []) .size) .ratio))))) .size) .ratio))))))))))))))))))))) (.exponent 5 (.palette 4 5 [78, 91, 111, 153, 276, 1439] []) .size)) (.composite (.composite (.prime (.exponent 5 (.palette 4 5 [135, 171, 242, 418, 1176, 23449] []) (.exponent 5 (.palette 4 5 [74, 83, 98, 125, 193, 633] []) .size)) (.composite (.prime (.exponent 5 (.palette 4 5 [132, 166, 228, 371, 931, 14223] []) (.exponent 5 (.prime (.exponent 6 (.composite (.prime (.palette 4 5 [90, 107, 145, 346] [21736761317]) (.composite (.composite (.prime (.palette 4 5 [87, 99, 127, 243] [24402603583]) (.composite (.composite (.prime (.palette 4 5 [85, 95, 113, 181] [24223611761]) (.prime (.palette 4 5 [84, 91, 103, 146] [13964080359]) (.composite (.composite (.prime (.palette 4 5 [82, 86, 94, 113] [22852006297]) (.palette 4 5 [79, 81, 84, 87, 91] [2714501899]))))))))))))) .size) (.composite (.prime (.exponent 6 (.palette 4 5 [77, 85, 96, 122, 222] []) .size) (.composite (.composite (.prime (.exponent 6 (.palette 4 5 [75, 80, 88, 102, 147] []) .size) (.composite (.composite (.prime (.exponent 6 (.palette 4 5 [74, 78, 82, 88, 107] []) .size) .size))))))))) .size)) (.prime (.exponent 5 (.composite (.prime (.exponent 6 (.palette 4 5 [161, 214, 328, 763, 8703] []) (.exponent 6 (.palette 4 5 [74, 81, 91, 111, 185] [4902668891]) .size)) (.composite (.composite (.prime (.exponent 6 (.palette 4 5 [158, 202, 301, 639, 5761] []) (.exponent 6 (.palette 4 5 [71, 74, 80, 87, 108] [36826593491]) .size)) (.composite (.composite (.prime (.exponent 6 (.palette 4 5 [154, 195, 278, 552, 4183] []) .size) (.prime (.exponent 6 (.composite (.composite (.prime (.exponent 7 (.palette 4 5 [189, 262, 496, 3124] [50703939037]) .size) (.composite (.prime (.exponent 7 (.palette 4 5 [186, 254, 457, 2521] []) .size) (.prime (.exponent 7 (.palette 4 5 [185, 245, 423, 2011] [2170990623]) .size) .ratio)))))) .size) (.composite (.composite (.prime (.exponent 6 (.composite (.prime (.exponent 7 (.palette 4 5 [182, 246, 436, 2296] []) .size) .ratio)) .size) .ratio)))))))))))) (.exponent 5 (.palette 4 5 [70, 76, 83, 93, 116, 202] []) .size)) (.composite (.prime (.exponent 5 (.palette 4 5 [129, 155, 197, 292, 611, 5271] []) (.exponent 5 (.composite (.composite (.prime (.exponent 6 (.palette 4 5 [71, 75, 81, 89, 112] []) .size) (.composite (.composite (.prime (.palette 4 5 [70, 72, 75, 77, 81] [111276107]) .size)))))) .size)) (.composite (.composite (.prime (.exponent 5 (.palette 4 5 [127, 148, 185, 260, 497, 3393] []) .size) (.composite (.composite (.prime (.exponent 5 (.palette 4 5 [124, 144, 174, 235, 424, 2276] []) .size) .ratio))))))))))))))) (.exponent 4 (.palette 4 5 [69, 79, 92, 113, 156, 285, 1538] []) .size)) _ (by decide) (by decide) (by decide)

theorem node4354 : (⟨[⟨3,3,true⟩,⟨13,1,true⟩,⟨19,1,true⟩,⟨23,2,true⟩],31,8⟩ : Box).ClosedBelow (10^21) :=
  sound (cuts := []) (by simp) (.prime (.exponent 4 (.composite (.composite (.prime (.exponent 5 (.palette 6 5 [79, 90, 108, 143, 237, 953] []) .size) (.composite (.prime (.exponent 5 (.prime (.exponent 6 (.palette 4 5 [87, 102, 127, 187, 578] [15363484149, 46090452447]) .size) (.composite (.prime (.exponent 6 (.palette 4 5 [86, 97, 114, 157, 371] [18316966043]) .size) (.composite (.composite (.prime (.exponent 6 (.palette 4 5 [84, 91, 105, 132, 245] []) .size) (.composite (.composite (.prime (.exponent 6 (.palette 4 5 [82, 88, 97, 114, 178] [20611240719]) .size) (.prime (.exponent 6 (.palette 4 5 [81, 85, 91, 102, 133] []) .size) (.composite (.composite (.prime (.exponent 6 (.palette 4 5 [80, 82, 86, 90, 97] [23692396621, 71077189863]) .size) .size))))))))))))) .size) (.prime (.exponent 5 (.composite (.prime (.exponent 6 (.palette 4 5 [85, 96, 113, 154, 354] [54593054547, 24249742841]) .size) (.composite (.composite (.prime (.exponent 6 (.palette 4 5 [83, 90, 103, 128, 234] []) .size) (.composite (.composite (.prime (.exponent 6 (.palette 4 5 [81, 87, 95, 111, 170] [82510322151, 73119190453]) .size) (.prime (.exponent 6 (.palette 4 5 [80, 84, 90, 100, 127] []) .size) (.composite (.composite (.prime (.palette 4 5 [79, 81, 84, 88, 93] [3394161109, 1461894527, 25389181, 1016911653, 3444939471]) .size)))))))))))) .size) (.composite (.prime (.exponent 5 (.composite (.composite (.prime (.exponent 6 (.palette 4 5 [81, 88, 100, 123, 214] []) .size) (.composite (.composite (.prime (.exponent 6 (.palette 4 5 [80, 85, 93, 106, 155] [28100624457]) .size) (.prime (.exponent 6 (.palette 4 5 [79, 83, 87, 95, 116] []) .size) .size))))))) .size) (.composite (.composite (.prime (.exponent 5 (.palette 4 5 [74, 78, 83, 89, 100, 138] []) .size) (.composite (.composite (.prime (.exponent 5 (.prime (.exponent 6 (.palette 4 5 [76, 78, 81, 85, 92] []) .size) .size) .size) .size)))))))))))))) .size) (.composite (.composite (.prime (.exponent 4 (.palette 5 5 [69, 75, 84, 98, 120, 171, 484] []) .size) (.composite (.prime (.exponent 4 (.prime (.exponent 5 (.composite (.prime (.exponent 6 (.palette 4 5 [80, 89, 103, 133, 267] [15463758031]) .size) (.composite (.composite (.prime (.exponent 6 (.palette 4 5 [78, 84, 94, 112, 177] []) .size) (.composite (.composite (.prime (.exponent 6 (.palette 4 5 [77, 81, 87, 96, 128] [16069179123]) .size) (.prime (.exponent 6 (.palette 4 5 [76, 79, 82, 87, 96] [72729596679, 99915804437]) .size) .size))))))))) .size) (.composite (.prime (.exponent 5 (.composite (.composite (.prime (.exponent 6 (.palette 4 5 [77, 82, 91, 107, 162] []) .size) (.composite (.composite (.prime (.exponent 6 (.palette 4 5 [75, 79, 84, 92, 117] []) .size) .ratio)))))) .size) (.composite (.composite (.prime (.exponent 5 (.palette 4 5 [71, 73, 77, 81, 87, 104] []) .size) .size)))))) .size) (.prime (.exponent 4 (.composite (.prime (.exponent 5 (.composite (.composite (.prime (.exponent 6 (.palette 4 5 [76, 81, 90, 104, 154] []) .size) (.composite (.composite (.prime (.exponent 6 (.palette 4 5 [75, 79, 83, 90, 112] [27817662469]) .size) .ratio)))))) .size) (.composite (.composite (.prime (.exponent 5 (.palette 4 5 [70, 73, 76, 80, 85, 99] []) .size) .size))))) .size) .ratio))))))) _ (by decide) (by decide) (by decide)

theorem node4355 : (⟨[⟨3,3,true⟩,⟨13,1,true⟩,⟨19,1,true⟩,⟨29,1,false⟩],31,8⟩ : Box).ClosedBelow (10^21) :=
  sound (cuts := []) (by simp) (.exponent 3 (.prime (.exponent 4 (.composite (.composite (.prime (.exponent 5 (.palette 4 5 [128, 161, 224, 378, 1013, 17398] []) (.exponent 5 (.composite (.prime (.exponent 6 (.palette 4 5 [78, 91, 113, 166, 470] []) .size) (.prime (.exponent 6 (.palette 4 5 [77, 88, 104, 138, 316] [25975793483]) .size) (.composite (.prime (.exponent 6 (.palette 4 5 [76, 83, 93, 116, 202] []) .size) (.composite (.composite (.prime (.exponent 6 (.palette 4 5 [74, 79, 86, 97, 134] []) .size) (.composite (.composite (.prime (.exponent 6 (.palette 4 5 [72, 76, 79, 84, 97] []) .size) .size))))))))))) .size)) (.composite (.prime (.exponent 5 (.prime (.exponent 6 (.composite (.prime (.exponent 7 (.palette 4 5 [211, 336, 802, 10552] []) (.palette 4 5 [80, 93, 117, 224] [242041083])) (.composite (.composite (.prime (.exponent 7 (.palette 4 5 [205, 311, 704, 7402] []) (.palette 4 5 [76, 82, 96, 139] [146720883])) (.composite (.composite (.prime (.exponent 7 (.palette 4 5 [200, 297, 626, 5526] []) (.palette 4 5 [72, 76, 81, 93] [1071005587])) (.prime (.exponent 7 (.palette 4 5 [198, 284, 570, 4466] []) .size) (.composite (.composite (.prime (.exponent 7 (.palette 4 5 [193, 270, 521, 3448] [9182856841]) .size) (.composite (.prime (.exponent 7 (.palette 4 5 [191, 263, 480, 2783] []) .size) .ratio)))))))))))))) (.exponent 6 (.palette 4 5 [73, 82, 95, 122, 245] []) .size)) (.composite (.prime (.exponent 6 (.palette 4 5 [153, 201, 302, 673, 6772] []) (.exponent 6 (.palette 4 5 [71, 76, 83, 98, 144] [7773526569]) .size)) (.composite (.composite (.prime (.exponent 6 (.palette 4 5 [150, 189, 277, 564, 4483] []) (.exponent 6 (.palette 4 5 [67, 70, 73, 77, 84] [65667205969]) .size)) (.composite (.composite (.prime (.exponent 6 (.palette 4 5 [147, 183, 256, 487, 3255] []) .size) .ratio))))))))) (.exponent 5 (.prime (.exponent 6 (.palette 4 5 [74, 83, 97, 125, 257] [36461113889, 109383341667]) .size) (.composite (.prime (.palette 4 5 [73, 79, 87, 105, 165] [51203941, 153611823]) (.composite (.composite (.prime (.palette 4 5 [71, 75, 80, 88, 109] [977517759, 2932553277]) (.palette 4 5 [68, 70, 72, 74, 76, 79] [2406585227, 1044523681]))))))) .size)) (.prime (.exponent 5 (.composite (.prime (.exponent 6 (.composite (.composite (.prime (.exponent 7 (.palette 4 5 [198, 297, 657, 6457] []) (.palette 4 5 [73, 79, 90, 121] [718511749])) (.composite (.composite (.prime (.exponent 7 (.palette 4 5 [193, 284, 585, 4820] []) (.palette 4 5 [69, 72, 76, 81] [894018661])) (.prime (.exponent 7 (.palette 4 5 [191, 272, 533, 3896] []) .size) (.composite (.composite (.prime (.exponent 7 (.palette 4 5 [187, 258, 487, 3008] [75088416223]) .size) .ratio)))))))))) (.exponent 6 (.palette 4 5 [70, 75, 82, 95, 137] [97846646801, 115580004403]) .size)) (.composite (.composite (.prime (.exponent 6 (.palette 4 5 [148, 187, 272, 550, 4274] []) (.exponent 6 (.palette 4 5 [67, 69, 72, 75, 80] [199046337401, 145655364203]) .size)) (.composite (.composite (.prime (.exponent 6 (.prime (.exponent 7 (.palette 4 5 [181, 252, 475, 3103] []) .size) .ratio) .size) .ratio)))))))) (.exponent 5 (.composite (.prime (.exponent 6 (.palette 4 5 [71, 77, 84, 100, 150] []) .size) (.composite (.composite (.prime (.exponent 6 (.palette 4 5 [70, 73, 77, 84, 99] []) .size) .size))))) .size)) (.composite (.prime (.exponent 5 (.composite (.composite (.prime (.exponent 6 (.palette 4 5 [146, 183, 264, 526, 3911] []) (.palette 4 5 [66, 68, 70, 72, 73] [16261207])) (.composite (.composite (.prime (.exponent 6 (.palette 4 5 [143, 177, 245, 455, 2839] []) .size) .ratio)))))) (.exponent 5 (.composite (.composite (.prime (.palette 4 5 [67, 70, 73, 76, 83] [2691303631, 4029366893]) .size))) .size)) .ratio)))))))) (.exponent 4 (.composite (.composite (.prime (.exponent 5 (.palette 4 5 [72, 81, 95, 120, 181, 561] []) .size) (.composite (.prime (.exponent 5 (.palette 4 5 [71, 78, 89, 107, 144, 340] []) .size) (.prime (.exponent 5 (.composite (.prime (.exponent 6 (.palette 4 5 [76, 84, 94, 118, 208] []) .size) (.composite (.composite (.prime (.exponent 6 (.palette 4 5 [74, 79, 86, 98, 137] []) .size) (.composite (.composite (.prime (.exponent 6 (.palette 4 5 [73, 76, 80, 85, 100] []) .size) .size)))))))) .size) (.composite (.prime (.exponent 5 (.palette 4 5 [69, 73, 77, 84, 94, 126] []) .size) (.composite (.composite (.prime (.exponent 5 (.palette 4 5 [68, 70, 72, 74, 77, 81] []) .size) .size))))))))))) .size)) (.composite (.composite (.prime (.exponent 4 (.palette 4 5 [104, 122, 151, 202, 316, 734, 8841] []) (.exponent 4 (.composite (.prime (.exponent 5 (.palette 4 5 [67, 73, 82, 95, 120, 238] []) .size) (.prime (.exponent 5 (.composite (.prime (.exponent 6 (.palette 4 5 [71, 77, 84, 98, 146] []) .size) (.composite (.composite (.prime (.exponent 6 (.palette 4 5 [69, 72, 77, 82, 96] []) .size) .size))))) .size) (.composite (.prime (.exponent 5 (.palette 4 5 [65, 68, 71, 74, 79, 88] []) .size) .size))))) .size)) (.composite (.prime (.exponent 4 (.prime (.exponent 5 (.composite (.prime (.exponent 6 (.palette 4 5 [144, 185, 271, 571, 4882] []) (.exponent 6 (.palette 4 5 [66, 70, 75, 83, 103] [61075561573]) .size)) (.composite (.composite (.prime (.exponent 6 (.palette 4 5 [140, 175, 248, 479, 3232] []) .size) .ratio))))) (.exponent 5 (.palette 4 5 [63, 67, 72, 77, 87, 113] []) .size)) (.composite (.prime (.exponent 5 (.palette 4 5 [117, 138, 171, 241, 458, 2957] []) .size) .ratio))) (.exponent 4 (.prime (.exponent 5 (.composite (.prime (.palette 4 5 [68, 73, 78, 89, 119] [3905410097, 3225286291]) (.composite (.composite (.prime (.palette 4 5 [66, 69, 72, 74, 78] [1701016803, 857578409]) .size))))) .size) .size) .size)) .ratio)))))) (.exponent 3 (.palette 4 5 [60, 66, 73, 82, 96, 123, 188, 599] []) .size)) _ (by decide) (by decide) (by decide)

theorem node4356 : (⟨[⟨3,3,true⟩,⟨13,1,true⟩,⟨19,1,true⟩,⟨23,1,false⟩],25,8⟩ : Box).ClosedBelow (10^21) :=
  sound (cuts := [(⟨[⟨3,3,true⟩,⟨13,1,true⟩,⟨19,1,true⟩,⟨23,1,true⟩,⟨29,1,false⟩],31,7⟩ : Box),(⟨[⟨3,3,true⟩,⟨13,1,true⟩,⟨19,1,true⟩,⟨23,1,true⟩,⟨31,1,false⟩],33,7⟩ : Box),(⟨[⟨3,3,true⟩,⟨13,1,true⟩,⟨19,1,true⟩,⟨23,2,true⟩],31,8⟩ : Box)]) (List.forall_mem_cons.mpr ⟨node4353,(List.forall_mem_cons.mpr ⟨node4352,(List.forall_mem_cons.mpr ⟨node4354,(by simp)⟩)⟩)⟩) (.exponent 3 (.composite (.composite (.prime (.cut 0) (.prime (.cut 1) (.composite (.composite (.prime (.exponent 4 (.palette 4 5 [108, 127, 158, 214, 342, 824, 11148] []) (.exponent 4 (.composite (.prime (.exponent 5 (.palette 4 5 [69, 76, 87, 102, 135, 301] []) .size) (.prime (.exponent 5 (.composite (.prime (.exponent 6 (.palette 4 5 [74, 81, 90, 111, 184] []) .size) (.composite (.composite (.prime (.exponent 6 (.palette 4 5 [73, 77, 83, 93, 122] []) .size) (.composite (.composite (.prime (.palette 4 5 [71, 74, 77, 80, 88] [417972581]) .size)))))))) .size) (.composite (.prime (.exponent 5 (.palette 4 5 [68, 71, 75, 80, 89, 111] []) .size) .size))))) .size)) (.composite (.prime (.exponent 4 (.prime (.exponent 5 (.composite (.prime (.exponent 6 (.palette 4 5 [151, 196, 293, 642, 6156] []) (.exponent 6 (.palette 4 5 [69, 74, 81, 93, 130] [43834263479]) .size)) (.composite (.composite (.prime (.exponent 6 (.palette 4 5 [147, 185, 268, 537, 4075] []) (.exponent 6 (.palette 4 5 [66, 68, 71, 73, 76] [13109217679]) .size)) (.composite (.composite (.prime (.exponent 6 (.palette 4 5 [144, 179, 248, 464, 2958] []) .size) .ratio)))))))) (.exponent 5 (.palette 4 5 [66, 71, 76, 83, 97, 143] []) .size)) (.composite (.prime (.exponent 5 (.palette 4 5 [122, 144, 181, 260, 514, 3728] []) (.exponent 5 (.composite (.composite (.prime (.palette 4 5 [67, 69, 72, 75, 79] [841619049]) .size))) .size)) (.composite (.composite (.prime (.exponent 5 (.palette 4 5 [120, 138, 169, 231, 418, 2400] []) .size) .ratio)))))) (.exponent 4 (.prime (.exponent 5 (.composite (.prime (.palette 4 5 [71, 77, 84, 100, 150] [678740731, 2036222193]) (.composite (.composite (.prime (.palette 4 5 [70, 73, 77, 84, 99] [409654369, 1228963107]) .size))))) .size) (.composite (.prime (.exponent 5 (.composite (.composite (.prime (.exponent 6 (.palette 4 5 [68, 71, 75, 80, 90] []) .size) .size))) .size) .size))) .size)) (.prime (.exponent 4 (.composite (.prime (.exponent 5 (.composite (.composite (.prime (.exponent 6 (.palette 4 5 [143, 179, 256, 502, 3555] []) .size) (.composite (.composite (.prime (.exponent 6 (.palette 4 5 [140, 173, 237, 434, 2581] []) .size) .ratio)))))) (.exponent 5 (.composite (.composite (.prime (.palette 4 5 [66, 68, 71, 73, 75] [1593725521, 332178163]) .size))) .size)) .ratio)) (.exponent 4 (.composite (.prime (.exponent 5 (.palette 4 5 [64, 67, 69, 73, 76, 82] []) .size) .size)) .size)) .ratio)))))))))) (.exponent 3 (.composite (.composite (.prime (.exponent 4 (.prime (.exponent 5 (.composite (.composite (.prime (.exponent 6 (.palette 4 5 [96, 120, 169, 320, 1940] []) .size) (.composite (.prime (.exponent 6 (.palette 4 5 [94, 115, 156, 267, 1216] [12272277049]) .size) (.prime (.exponent 6 (.composite (.prime (.palette 4 5 [111, 143, 223, 817] [23533636143, 26997964429]) (.composite (.composite (.prime (.palette 4 5 [108, 132, 196, 573] [6883600957, 20650802871]) (.composite (.composite (.prime (.palette 4 5 [105, 126, 174, 428] [25398430419, 32592347257]) (.prime (.palette 4 5 [104, 121, 158, 346] [8840043061, 26520129183]) (.composite (.composite (.prime (.palette 4 5 [102, 115, 145, 267] [33429215563, 13081758689]) (.composite (.prime (.palette 4 5 [100, 112, 133, 215] [16806856151, 6817624453]) (.prime (.palette 4 5 [100, 108, 123, 172] [24708602777, 30522864331]) (.palette 4 5 [93, 98, 103, 112, 129] [16007298721, 4418952163])))))))))))))))) .size) (.composite (.prime (.exponent 6 (.palette 4 5 [92, 106, 128, 187, 524] [7416406447]) .size) (.composite (.composite (.prime (.exponent 6 (.palette 4 5 [90, 100, 118, 157, 347] []) .size) (.composite (.composite (.prime (.exponent 6 (.palette 4 5 [88, 96, 109, 135, 252] [18068436051]) .size) (.prime (.exponent 6 (.palette 4 5 [87, 93, 102, 122, 188] []) .size) (.composite (.composite (.prime (.exponent 6 (.palette 4 5 [86, 90, 96, 107, 138] [22342541209, 67027623627]) .size) (.composite (.prime (.exponent 6 (.palette 4 5 [85, 88, 91, 96, 104] []) .size) .size)))))))))))))))))))) (.exponent 5 (.palette 4 5 [46, 48, 50, 53, 57, 62] [4006707839]) .size)) (.composite (.composite (.prime (.exponent 5 (.palette 4 5 [80, 91, 110, 147, 245, 1019] []) .size) (.composite (.prime (.exponent 5 (.prime (.exponent 6 (.palette 4 5 [88, 104, 130, 194, 618] [10984967733]) .size) (.composite (.prime (.exponent 6 (.palette 4 5 [87, 98, 117, 163, 396] []) .size) (.composite (.composite (.prime (.exponent 6 (.palette 4 5 [85, 93, 107, 136, 262] []) .size) (.composite (.composite (.prime (.exponent 6 (.palette 4 5 [83, 90, 99, 118, 190] []) .size) (.prime (.exponent 6 (.palette 4 5 [82, 87, 93, 106, 142] [15789089779]) .size) (.composite (.composite (.prime (.exponent 6 (.palette 4 5 [81, 84, 88, 93, 104] [19862486157]) .size) .size))))))))))))) .size) (.prime (.exponent 5 (.composite (.prime (.exponent 6 (.palette 4 5 [86, 97, 115, 159, 378] [8480961299]) .size) (.composite (.composite (.prime (.exponent 6 (.palette 4 5 [84, 92, 106, 133, 250] []) .size) (.composite (.composite (.prime (.exponent 6 (.palette 4 5 [82, 89, 98, 115, 181] [7495052967]) .size) (.prime (.exponent 6 (.palette 4 5 [82, 86, 92, 103, 135] [53301430891, 75423588673]) .size) (.composite (.composite (.prime (.palette 4 5 [80, 83, 86, 91, 99] [735762453, 844695359]) .size)))))))))))) .size) (.composite (.prime (.exponent 5 (.composite (.composite (.prime (.exponent 6 (.palette 4 5 [82, 90, 102, 127, 229] []) .size) (.composite (.composite (.prime (.exponent 6 (.palette 4 5 [81, 87, 95, 110, 166] []) .size) (.prime (.exponent 6 (.palette 4 5 [80, 84, 89, 99, 124] [17041573637]) .size) (.composite (.composite (.prime (.palette 4 5 [79, 81, 84, 87, 91] [258869371]) .size)))))))))) .size) (.composite (.composite (.prime (.exponent 5 (.palette 4 5 [75, 79, 84, 91, 103, 147] []) .size) (.composite (.composite (.prime (.exponent 5 (.prime (.palette 4 5 [77, 79, 82, 88, 98] [358978321]) .size) .size) .size))))))))))))))) (.exponent 4 (.palette 4 5 [44, 47, 49, 51, 55, 59, 66] []) .size)) (.cut 2)))) (.exponent 3 (.composite (.composite (.prime (.exponent 4 (.prime (.exponent 5 (.palette 4 5 [48, 51, 54, 59, 66, 84] [7304123783]) .size) .size) .size) .size))) .size))) _ (by decide) (by decide) (by decide)

theorem node4357 : (⟨[⟨3,3,true⟩,⟨13,1,true⟩,⟨19,2,false⟩],21,9⟩ : Box).ClosedBelow (10^21) :=
  sound (cuts := []) (by simp) (.exponent 2 (.composite (.prime (.exponent 3 (.composite (.composite (.prime (.exponent 4 (.palette 4 5 [73, 85, 100, 125, 180, 352, 2348] []) (.exponent 4 (.palette 3 5 [45, 48, 51, 54, 58, 65, 80] []) .size)) (.prime (.exponent 4 (.composite (.composite (.prime (.exponent 5 (.palette 3 5 [81, 93, 114, 153, 260, 1154] []) .size) (.composite (.prime (.exponent 5 (.palette 4 5 [80, 91, 107, 136, 206, 700] []) .size) (.prime (.exponent 5 (.composite (.prime (.exponent 6 (.palette 4 5 [88, 100, 120, 169, 428] []) .size) (.composite (.composite (.prime (.exponent 6 (.palette 3 5 [86, 95, 110, 141, 283] [5942504669]) .size) (.composite (.composite (.prime (.exponent 6 (.palette 3 5 [84, 91, 102, 122, 205] [5256714803]) .size) (.prime (.exponent 6 (.palette 3 5 [84, 89, 96, 110, 153] []) .size) (.composite (.composite (.prime (.exponent 6 (.palette 3 5 [82, 85, 90, 96, 113] [11211961657, 6398631851]) .size) .size)))))))))))) .size) (.composite (.prime (.exponent 5 (.palette 4 5 [78, 85, 93, 107, 135, 259] []) .size) (.composite (.composite (.prime (.exponent 5 (.palette 4 5 [77, 81, 87, 95, 110, 167] []) .size) (.composite (.composite (.prime (.exponent 5 (.palette 4 5 [75, 78, 82, 86, 94, 112] []) .size) .size)))))))))))))) .size) (.composite (.composite (.prime (.exponent 4 (.palette 3 5 [71, 78, 87, 102, 128, 189, 586] []) .size) (.composite (.prime (.exponent 4 (.palette 4 5 [70, 76, 83, 94, 109, 147, 324] []) .size) (.prime (.exponent 4 (.composite (.prime (.exponent 5 (.palette 4 5 [74, 79, 85, 96, 115, 187] []) .size) (.composite (.composite (.prime (.exponent 5 (.palette 4 5 [72, 76, 80, 85, 93, 120] []) .size) .size))))) .size) (.composite (.prime (.exponent 4 .ratio .size) .size)))))))))))) (.exponent 3 (.composite (.composite (.prime (.exponent 4 (.prime (.exponent 5 (.composite (.composite (.prime (.palette 3 5 [53, 57, 63, 73, 102] [2755625503, 1974178909]) (.palette 4 5 [50, 52, 55, 58, 61, 64] [1274982011])))) .size) .size) .size) .size))) .size)) (.composite (.composite (.prime (.exponent 3 (.prime (.exponent 4 (.composite (.composite (.prime (.exponent 5 (.palette 3 5 [78, 89, 107, 142, 232, 915] []) .size) (.composite (.prime (.exponent 5 (.palette 4 5 [77, 86, 101, 125, 184, 555] []) .size) (.prime (.exponent 5 (.composite (.prime (.exponent 6 (.palette 4 5 [84, 95, 111, 150, 339] []) .size) (.composite (.composite (.prime (.exponent 6 (.palette 3 5 [82, 89, 102, 126, 224] [610858583]) .size) (.composite (.composite (.prime (.exponent 6 (.palette 3 5 [80, 86, 94, 109, 163] [4859718361]) .size) (.prime (.exponent 6 (.palette 3 5 [80, 84, 88, 98, 121] []) .size) .ratio))))))))) .size) (.composite (.prime (.exponent 5 (.palette 4 5 [75, 81, 87, 99, 120, 205] []) .size) (.composite (.composite (.prime (.exponent 5 (.palette 4 5 [74, 77, 82, 88, 98, 132] []) .size) .ratio))))))))))) .size) (.composite (.composite (.prime (.exponent 4 (.palette 3 5 [68, 75, 83, 97, 118, 168, 465] []) .size) (.composite (.prime (.exponent 4 (.palette 4 5 [67, 73, 80, 88, 101, 131, 256] []) .size) (.prime (.exponent 4 (.composite (.prime (.exponent 5 (.palette 4 5 [71, 76, 81, 89, 102, 148] []) .size) .ratio)) .size) .ratio))))))) .size) (.prime (.exponent 3 (.composite (.composite (.prime (.exponent 4 (.palette 4 5 [68, 74, 82, 95, 116, 162, 435] []) .size) (.composite (.prime (.exponent 4 (.prime (.exponent 5 (.composite (.prime (.exponent 6 (.palette 3 5 [78, 87, 99, 126, 240] [7030895793]) .size) (.composite (.composite (.prime (.exponent 6 (.palette 3 5 [77, 82, 91, 106, 159] [12609701987]) .size) .ratio))))) .size) (.composite (.prime (.exponent 5 (.palette 4 5 [71, 75, 80, 88, 101, 145] []) .size) .ratio))) .size) (.prime (.exponent 4 .ratio .size) .ratio)))))) .size) (.composite (.composite (.prime (.exponent 3 (.palette 4 5 [61, 65, 70, 76, 83, 93, 116, 201] []) .size) .ratio))))))))) (.exponent 2 (.composite (.prime (.exponent 3 (.composite (.composite (.prime (.exponent 4 (.prime (.exponent 5 (.composite (.composite (.prime (.palette 3 5 [55, 60, 67, 80, 123] [2806240051, 3229088153]) (.palette 3 5 [52, 54, 58, 62, 67, 77] [38241887, 114725661])))) .size) (.composite (.composite (.prime (.exponent 5 (.palette 3 5 [50, 52, 55, 58, 61, 64] []) .size) .size)))) .size) .size))) .size) .size)) .size)) _ (by decide) (by decide) (by decide)

theorem node4358 : (⟨[⟨3,3,true⟩,⟨13,1,true⟩,⟨23,1,true⟩],25,9⟩ : Box).ClosedBelow (10^21) :=
  sound (cuts := []) (by simp) (.composite (.composite (.prime (.exponent 3 (.prime (.exponent 4 (.composite (.composite (.prime (.exponent 5 (.composite (.prime (.exponent 6 (.palette 4 5 [155, 214, 355, 920, 14372] []) (.exponent 6 (.palette 4 5 [73, 84, 103, 143, 350] [40181195489]) .size)) (.prime (.exponent 6 (.composite (.prime (.exponent 7 (.palette 4 5 [207, 326, 767, 9660] []) (.palette 4 5 [79, 90, 111, 205] [100261107])) (.composite (.composite (.prime (.exponent 7 (.palette 4 5 [201, 302, 673, 6776] []) (.palette 4 5 [74, 80, 92, 127] [1051204907])) (.composite (.composite (.prime (.exponent 7 (.palette 4 5 [195, 288, 599, 5058] []) (.palette 4 5 [70, 74, 78, 85] [566638923])) (.prime (.exponent 7 (.palette 4 5 [194, 276, 546, 4088] []) .size) .ratio))))))))) (.exponent 6 (.palette 4 5 [72, 80, 93, 117, 224] []) .size)) (.composite (.prime (.exponent 6 (.palette 4 5 [151, 196, 293, 644, 6199] []) (.exponent 6 (.palette 4 5 [70, 75, 81, 94, 131] []) .size)) (.composite (.composite (.prime (.exponent 6 (.palette 4 5 [147, 185, 269, 539, 4104] []) (.exponent 6 (.palette 4 5 [66, 68, 71, 74, 77] [68517881401]) .size)) .ratio)))))))) (.exponent 5 (.palette 4 5 [68, 75, 86, 106, 151, 388] []) .size)) (.composite (.prime (.exponent 5 (.palette 4 5 [122, 150, 201, 315, 729, 8717] []) (.exponent 5 (.prime (.exponent 6 (.palette 4 5 [71, 79, 91, 113, 212] [6484391951]) .size) (.composite (.prime (.exponent 6 (.palette 4 5 [70, 75, 82, 95, 136] []) .size) (.composite (.composite (.prime (.palette 4 5 [68, 71, 75, 80, 90] [623672081]) .size)))))) .size)) (.prime (.exponent 5 (.composite (.prime (.exponent 6 (.palette 4 5 [146, 189, 279, 597, 5334] []) (.exponent 6 (.palette 4 5 [67, 72, 77, 87, 113] [55244713759]) .size)) (.composite (.composite (.prime (.exponent 6 (.palette 4 5 [143, 178, 256, 500, 3531] []) .size) .ratio))))) (.exponent 5 (.palette 4 5 [64, 69, 73, 79, 91, 124] []) .size)) .ratio)))))) (.exponent 4 (.palette 4 5 [64, 70, 78, 90, 113, 165, 463] []) .size)) (.composite (.composite (.prime (.exponent 4 (.composite (.prime (.exponent 5 (.palette 4 5 [118, 145, 193, 297, 667, 7303] []) (.exponent 5 (.prime (.exponent 6 (.palette 4 5 [69, 76, 86, 104, 178] [3046225213]) .size) (.composite (.prime (.palette 4 5 [68, 72, 77, 87, 114] [789875697]) .ratio))) .size)) (.prime (.exponent 5 (.composite (.prime (.exponent 6 (.palette 4 5 [141, 181, 263, 547, 4469] []) (.exponent 6 (.palette 4 5 [65, 69, 72, 79, 95] []) .size)) .ratio)) (.exponent 5 (.palette 4 5 [62, 66, 70, 75, 83, 103] []) .size)) .ratio))) (.exponent 4 (.palette 4 5 [60, 65, 70, 78, 89, 109, 197] []) .size)) (.composite (.prime (.exponent 4 (.palette 4 5 [100, 115, 138, 176, 254, 519, 4033] []) (.exponent 4 (.prime (.exponent 5 (.composite (.prime (.palette 4 5 [66, 69, 73, 81, 98] [338586623]) .size)) .size) .size) .size)) .ratio)))))) (.exponent 3 (.palette 4 5 [59, 64, 71, 79, 92, 115, 170, 495] []) .size)) (.prime (.exponent 3 (.composite (.composite (.prime (.exponent 4 (.composite (.prime (.exponent 5 (.prime (.exponent 6 (.composite (.prime (.exponent 7 (.palette 4 5 [190, 290, 645, 6832] []) (.palette 4 5 [72, 80, 94, 145] [871858223])) (.composite (.composite (.prime (.exponent 7 (.palette 4 5 [184, 269, 566, 4793] []) (.palette 4 5 [68, 71, 77, 90] [1182006983])) .ratio))))) (.exponent 6 (.palette 4 5 [67, 74, 83, 98, 158] []) .size)) (.composite (.prime (.exponent 6 (.palette 4 5 [141, 180, 261, 542, 4385] []) (.exponent 6 (.palette 4 5 [65, 68, 72, 79, 93] []) .size)) .ratio))) (.exponent 5 (.prime (.exponent 6 (.palette 4 5 [68, 75, 84, 100, 166] [90599658749, 65299218167]) .size) (.composite (.prime (.palette 4 5 [67, 71, 75, 84, 106] [3804035761, 2025754643]) .size))) .size)) (.prime (.exponent 5 (.composite (.prime (.exponent 6 (.composite (.composite (.prime (.exponent 7 (.palette 4 5 [178, 257, 529, 4181] []) (.palette 4 5 [66, 68, 72, 78] [1780805969])) .ratio))) (.exponent 6 (.palette 4 5 [64, 68, 71, 77, 88] []) .size)) .ratio)) (.exponent 5 (.composite (.prime (.palette 4 5 [65, 69, 73, 80, 97] [577030107]) .size)) .size)) .ratio))) (.exponent 4 (.composite (.prime (.exponent 5 (.palette 4 5 [64, 69, 77, 87, 106, 184] []) .size) (.prime (.exponent 5 (.composite (.prime (.palette 4 5 [67, 72, 77, 87, 113] [13715413]) .ratio)) .size) .size))) .size)) .ratio))) (.exponent 3 (.composite (.composite (.prime (.exponent 4 (.composite (.prime (.exponent 5 (.palette 4 5 [66, 72, 80, 92, 115, 220] []) .size) (.prime (.exponent 5 (.composite (.prime (.exponent 6 (.palette 4 5 [70, 75, 81, 95, 134] []) .size) .ratio)) .size) .ratio))) .size) (.composite (.prime (.exponent 4 (.palette 4 5 [61, 64, 68, 73, 79, 90, 121] []) .size) .size))))) .size)) .ratio)))) _ (by decide) (by decide) (by decide)

theorem node4359 : (⟨[⟨3,3,true⟩,⟨13,1,true⟩],21,10⟩ : Box).ClosedBelow (10^21) :=
  sound (cuts := [(⟨[⟨3,3,true⟩,⟨13,1,true⟩,⟨23,1,true⟩],25,9⟩ : Box)]) (List.forall_mem_cons.mpr ⟨node4358,(by simp)⟩) (.composite (.prime (.exponent 2 (.cut 0) (.exponent 2 (.composite (.composite (.prime (.exponent 3 (.prime (.exponent 4 (.composite (.composite (.prime (.exponent 5 (.composite (.prime (.exponent 6 (.palette 4 5 [83, 97, 125, 192, 624] [23100362463]) .size) (.prime (.exponent 6 (.palette 4 5 [82, 94, 114, 160, 420] [14347945527, 43043836581]) .size) (.composite (.prime (.exponent 6 (.composite (.composite (.prime (.palette 4 5 [89, 103, 134, 269] [1196546613]) (.composite (.composite (.prime (.palette 4 5 [87, 98, 119, 201] [5159700571]) (.prime (.palette 4 5 [86, 94, 108, 162] [11904618349]) .ratio))))))) .size) (.composite (.composite (.prime (.exponent 6 (.palette 4 5 [78, 84, 94, 112, 178] []) .size) (.composite (.composite (.prime (.exponent 6 .ratio .size) .ratio))))))))))) .size) (.composite (.prime (.exponent 5 (.prime (.exponent 6 (.palette 4 5 [80, 92, 110, 152, 379] [27039738417]) .size) (.composite (.prime (.exponent 6 (.palette 4 5 [79, 87, 99, 127, 243] []) .size) (.composite (.composite (.prime (.exponent 6 (.palette 4 5 [77, 82, 91, 106, 161] []) .size) .ratio)))))) .size) (.prime (.exponent 5 (.composite (.prime (.exponent 6 (.palette 4 5 [78, 86, 98, 124, 231] [15887762551]) .size) (.composite (.composite (.prime (.exponent 6 (.palette 4 5 [76, 81, 90, 104, 153] []) .size) .ratio))))) .size) (.composite (.prime (.exponent 5 (.composite (.composite (.prime (.exponent 6 (.palette 4 5 [75, 79, 87, 99, 140] []) .size) .ratio))) .size) .ratio)))))))) .size) (.composite (.composite (.prime (.exponent 4 (.composite (.prime (.exponent 5 (.prime (.exponent 6 (.palette 4 5 [77, 88, 104, 139, 317] [28377802371]) .size) (.composite (.prime (.exponent 6 (.palette 4 5 [76, 83, 94, 116, 203] []) .size) .ratio))) .size) (.prime (.exponent 5 (.composite (.prime (.exponent 6 (.palette 4 5 [75, 82, 92, 114, 194] [26627943413]) .size) .ratio)) .size) .ratio))) .size) (.composite (.prime (.exponent 4 (.prime (.exponent 5 (.composite (.prime (.exponent 6 (.palette 4 5 [74, 80, 89, 108, 175] []) .size) .ratio)) .size) .ratio) .size) .ratio)))))) .size) (.prime (.exponent 3 (.composite (.composite (.prime (.exponent 4 (.composite (.prime (.exponent 5 (.prime (.exponent 6 (.palette 4 5 [76, 86, 102, 134, 297] [43690909123, 15088896329]) .size) (.composite (.prime (.exponent 6 (.palette 4 5 [75, 82, 92, 113, 190] [41622907181]) .size) .ratio))) .size) (.prime (.exponent 5 (.composite (.prime (.exponent 6 (.palette 4 5 [74, 81, 90, 110, 181] [109677837749, 63927613727]) .size) .ratio)) .size) .ratio))) .size) (.composite (.prime (.exponent 4 (.prime (.exponent 5 (.composite (.prime (.palette 4 5 [73, 79, 87, 104, 164] [41417473, 124252419]) .ratio)) .size) .ratio) .size) .ratio))))) .size) .ratio)))) .size)) (.composite (.composite (.prime (.exponent 2 (.prime (.exponent 3 (.composite (.composite (.prime (.exponent 4 (.composite (.prime (.exponent 5 (.prime (.exponent 6 (.composite (.prime (.palette 4 5 [179, 269, 574, 5419] [1342669987]) .ratio)) (.exponent 6 (.palette 4 5 [64, 70, 76, 87, 126] []) .size)) .ratio) (.exponent 5 (.prime (.palette 4 5 [65, 70, 78, 89, 132] [3844303543, 5666440229]) .ratio) .size)) .ratio)) (.exponent 4 (.composite (.prime (.exponent 5 (.palette 4 5 [61, 66, 72, 80, 94, 146] []) .size) .ratio)) .size)) .ratio))) (.exponent 3 (.composite (.composite (.prime (.exponent 4 (.composite (.prime (.exponent 5 (.palette 4 5 [63, 69, 75, 85, 103, 174] []) .size) .ratio)) .size) .ratio))) .size)) .ratio) (.exponent 2 (.prime (.palette 4 5 [56, 60, 64, 69, 77, 87, 106, 186] []) .ratio) .size)) .ratio))))) _ (by decide) (by decide) (by decide)

theorem node4360 : (⟨[⟨3,3,true⟩,⟨13,1,true⟩,⟨17,1,false⟩],19,9⟩ : Box).ClosedBelow (10^21) :=
  sound (cuts := [(⟨[⟨3,3,true⟩,⟨13,1,true⟩,⟨17,2,true⟩,⟨19,1,true⟩,⟨23,1,false⟩],25,7⟩ : Box),(⟨[⟨3,3,true⟩,⟨13,1,true⟩,⟨17,2,true⟩,⟨19,1,true⟩],31,8⟩ : Box),(⟨[⟨3,3,true⟩,⟨13,1,true⟩,⟨17,2,true⟩],21,9⟩ : Box)]) (List.forall_mem_cons.mpr ⟨node4349,(List.forall_mem_cons.mpr ⟨node4348,(List.forall_mem_cons.mpr ⟨node4351,(by simp)⟩)⟩)⟩) (.exponent 2 (.prime (.palette 4 5 [98, 121, 153, 211, 327, 655, 2557, 139139] []) (.composite (.prime (.palette 4 5 [96, 114, 141, 185, 270, 499, 1625, 49880] []) (.composite (.composite (.prime (.palette 4 5 [93, 109, 130, 165, 231, 393, 1071, 19444] []) (.prime (.palette 4 5 [92, 105, 123, 152, 204, 321, 750, 9244] []) (.composite (.composite (.prime (.palette 4 5 [90, 101, 117, 140, 179, 259, 535, 4277] []) .ratio)))))))))) (.exponent 2 (.prime (.exponent 3 (.composite (.prime (.cut 0) (.composite (.composite (.prime (.exponent 4 (.prime (.exponent 5 (.composite (.composite (.prime (.exponent 6 (.palette 4 5 [109, 139, 206, 433, 3551] []) (.exponent 6 (.palette 3 5 [53, 56, 62, 71, 95] []) .size)) (.composite (.prime (.exponent 6 (.palette 3 5 [107, 134, 190, 362, 2227] []) .size) (.prime (.exponent 6 (.composite (.prime (.palette 3 5 [129, 175, 302, 1497] [3796649023, 23723659437]) (.composite (.composite (.prime (.palette 3 5 [126, 162, 265, 1050] [13871476077, 21494685463]) (.composite (.composite (.prime (.palette 3 5 [122, 155, 235, 783] [2203895459, 17667677721]) (.prime (.palette 3 5 [121, 148, 215, 633] [13639566821, 17088409599]) (.composite (.composite (.prime (.palette 3 5 [118, 141, 196, 489] [16392287643, 20977433217]) (.composite (.prime (.palette 3 5 [117, 137, 181, 394] [13082238311, 6499167909]) (.prime (.palette 3 5 [116, 132, 167, 315] [8744697097, 20911228843]) (.composite (.composite (.prime (.palette 3 5 [114, 126, 151, 237] [5322859039, 4308977741]) (.composite (.prime (.palette 3 5 [112, 122, 136, 185] [4483050507, 12558951633]) (.palette 3 5 [106, 110, 115, 124, 149] [8998152081, 1520537539]))))))))))))))))))))) .size) (.composite (.prime (.exponent 6 (.palette 3 5 [104, 123, 157, 253, 960] []) .size) (.composite (.composite (.prime (.exponent 6 (.palette 3 5 [101, 116, 144, 212, 636] []) .size) (.composite (.composite (.prime (.exponent 6 (.palette 3 5 [99, 112, 133, 183, 461] []) .size) (.prime (.exponent 6 (.palette 3 5 [98, 109, 125, 165, 344] []) .size) (.composite (.composite (.prime (.exponent 6 (.palette 3 5 [97, 104, 118, 145, 253] []) .size) (.composite (.prime (.exponent 6 (.palette 3 5 [95, 102, 112, 130, 190] []) .size) (.prime (.exponent 6 (.palette 3 5 [95, 100, 106, 116, 139] [1924055171, 36557048249]) .size) .size))))))))))))))))))))) (.exponent 5 (.palette 3 5 [51, 54, 59, 65, 77, 114] []) .size)) (.composite (.composite (.prime (.exponent 5 (.palette 4 5 [88, 103, 128, 180, 331, 1866] []) .size) (.composite (.prime (.exponent 5 (.palette 3 5 [87, 100, 121, 159, 262, 1131] []) .size) (.prime (.exponent 5 (.composite (.prime (.exponent 6 (.palette 3 5 [97, 113, 141, 215, 692] []) .size) (.composite (.composite (.prime (.exponent 6 (.palette 3 5 [95, 107, 129, 180, 458] []) .size) (.composite (.composite (.prime (.exponent 6 (.palette 3 5 [93, 103, 119, 155, 332] []) .size) (.prime (.exponent 6 (.composite (.composite (.prime (.palette 3 5 [100, 112, 140, 248] [12001139753, 40422551307]) (.composite (.prime (.palette 3 5 [99, 109, 129, 200] [15948940781, 21631218839]) (.prime (.palette 3 5 [98, 105, 119, 160] [37355714787, 6261940953]) (.composite (.composite (.prime (.palette 3 5 [96, 101, 108, 120] [13146522069, 15285039311]) .size))))))))) .size) (.composite (.composite (.prime (.exponent 6 (.palette 3 5 [90, 96, 106, 123, 182] []) .size) (.composite (.prime (.exponent 6 (.palette 3 5 [89, 94, 100, 110, 137] []) .size) .size)))))))))))))) .size) (.composite (.prime (.exponent 5 (.palette 3 5 [85, 93, 105, 125, 172, 419] []) .size) (.composite (.composite (.prime (.exponent 5 (.palette 3 5 [83, 89, 98, 111, 140, 270] []) .size) (.composite (.composite (.prime (.exponent 5 (.palette 3 5 [81, 86, 92, 101, 119, 181] []) .size) (.prime (.exponent 5 (.composite (.composite (.prime (.exponent 6 (.palette 3 5 [84, 88, 94, 103, 128] []) .size) .size))) .size) .size)))))))))))))))) (.exponent 4 (.palette 3 5 [48, 52, 55, 60, 67, 80, 122] []) .size)) (.cut 1)))))) (.exponent 3 (.composite (.prime (.exponent 4 (.palette 3 5 [53, 58, 66, 77, 95, 142, 430] []) .size) (.composite (.composite (.prime (.exponent 4 (.palette 3 5 [51, 55, 60, 66, 77, 99, 186] []) .size) (.prime (.exponent 4 (.composite (.composite (.prime (.exponent 5 (.palette 4 5 [53, 56, 60, 65, 73, 91] []) .size) .size))) .size) .size)))))) .size)) (.cut 2)) (.exponent 2 (.palette 3 5 [43, 48, 53, 59, 68, 79, 99, 150, 481] []) .size))) _ (by decide) (by decide) (by decide)

theorem node4361 : (⟨[⟨3,3,true⟩,⟨13,2,true⟩],19,10⟩ : Box).ClosedBelow (10^21) :=
  sound (cuts := []) (by simp) (.prime (.exponent 2 (.composite (.prime (.exponent 3 (.composite (.composite (.prime (.exponent 4 (.palette 4 5 [77, 90, 108, 138, 204, 426, 3433] []) (.exponent 4 (.palette 3 5 [48, 51, 55, 59, 66, 79, 118] []) .size)) (.prime (.exponent 4 (.composite (.composite (.prime (.exponent 5 (.palette 3 5 [87, 101, 125, 174, 315, 1687] []) .size) (.composite (.prime (.exponent 5 (.palette 4 5 [85, 98, 118, 154, 249, 1023] []) .size) (.prime (.exponent 5 (.composite (.prime (.exponent 6 (.palette 4 5 [95, 110, 136, 204, 626] []) .size) (.composite (.composite (.prime (.exponent 6 (.palette 4 5 [93, 104, 125, 171, 414] []) .size) (.composite (.composite (.prime (.exponent 6 (.palette 4 5 [91, 101, 115, 148, 301] []) .size) (.prime (.palette 3 5 [90, 97, 109, 133, 224] []) (.composite (.composite (.prime (.exponent 6 (.palette 3 5 [89, 94, 102, 117, 165] [8175707751, 5837894453]) .size) (.composite (.prime (.exponent 6 (.palette 3 5 [88, 92, 97, 105, 124] [786368681]) .size) .size)))))))))))))) .size) (.composite (.prime (.exponent 5 (.palette 4 5 [83, 91, 102, 121, 164, 379] []) .size) (.composite (.composite (.prime (.exponent 5 (.palette 4 5 [82, 87, 95, 108, 133, 244] []) .size) (.composite (.composite (.prime (.exponent 5 (.palette 4 5 [80, 85, 90, 98, 113, 163] []) .size) (.prime (.palette 3 5 [80, 83, 86, 91, 98, 116] []) .size))))))))))))))) .size) (.composite (.composite (.prime (.exponent 4 (.palette 3 5 [75, 83, 94, 113, 145, 228, 857] []) .size) (.composite (.prime (.exponent 4 (.palette 4 5 [74, 81, 90, 103, 124, 178, 473] []) .size) (.prime (.exponent 4 (.composite (.prime (.exponent 5 (.palette 4 5 [79, 85, 94, 109, 139, 273] []) .size) (.composite (.composite (.prime (.exponent 5 (.palette 4 5 [77, 82, 88, 96, 113, 176] []) .size) .ratio))))) .size) (.composite (.prime (.exponent 4 (.palette 4 5 [72, 76, 80, 86, 94, 108, 161] []) .size) .ratio)))))))))))) (.exponent 3 (.composite (.composite (.prime (.exponent 4 (.prime (.exponent 5 (.composite (.composite (.prime (.palette 3 5 [57, 63, 71, 88, 149] [2283988289, 2534140867]) (.composite (.prime (.palette 3 5 [56, 60, 66, 74, 93] [4167415773, 3866599319]) .size))))) .size) (.composite (.composite (.prime (.exponent 5 (.palette 3 5 [52, 54, 58, 62, 68, 78] []) .size) .size)))) .size) (.prime (.exponent 4 (.composite (.composite (.prime (.exponent 5 (.palette 4 5 [51, 54, 57, 61, 65, 73] []) .size) .size))) .size) .size)))) .size)) (.composite (.composite (.prime (.exponent 3 (.prime (.exponent 4 (.composite (.composite (.prime (.exponent 5 (.palette 3 5 [83, 96, 118, 161, 280, 1338] []) .size) (.composite (.prime (.exponent 5 (.palette 4 5 [82, 93, 111, 142, 222, 811] []) .size) (.prime (.exponent 5 (.composite (.prime (.exponent 6 (.palette 4 5 [91, 104, 126, 182, 496] []) .size) (.composite (.composite (.prime (.exponent 6 (.palette 4 5 [89, 98, 116, 152, 328] []) .size) (.composite (.composite (.prime (.exponent 6 (.palette 4 5 [87, 95, 107, 132, 238] []) .size) (.prime (.palette 3 5 [86, 92, 100, 118, 178] []) .ratio))))))))) .size) (.composite (.prime (.exponent 5 (.palette 4 5 [80, 87, 96, 112, 146, 300] []) .size) (.composite (.composite (.prime (.exponent 5 (.palette 4 5 [78, 83, 90, 100, 118, 193] []) .size) .ratio))))))))))) .size) (.composite (.composite (.prime (.exponent 4 (.palette 3 5 [72, 80, 90, 106, 134, 203, 680] []) .size) (.composite (.prime (.exponent 4 (.palette 4 5 [71, 78, 86, 97, 115, 158, 375] []) .size) (.prime (.exponent 4 (.composite (.prime (.exponent 5 (.palette 4 5 [76, 82, 89, 101, 124, 216] []) .size) .ratio)) .size) .ratio))))))) .size) (.prime (.exponent 3 (.composite (.composite (.prime (.exponent 4 (.palette 4 5 [72, 79, 89, 104, 131, 197, 636] []) .size) (.composite (.prime (.exponent 4 (.prime (.exponent 5 (.composite (.prime (.exponent 6 (.palette 4 5 [85, 95, 112, 153, 351] []) .size) (.composite (.composite (.prime (.exponent 6 (.palette 3 5 [83, 90, 103, 128, 232] [6222802301]) .size) .ratio))))) .size) (.composite (.prime (.exponent 5 (.palette 4 5 [76, 81, 88, 100, 122, 212] []) .size) .ratio))) .size) (.prime (.exponent 4 (.composite (.prime (.exponent 5 (.composite (.composite (.prime (.exponent 6 (.palette 3 5 [80, 87, 98, 120, 202] [4928424203]) .size) .ratio))) .size) .ratio)) .size) .ratio)))))) .size) (.composite (.composite (.prime (.exponent 3 (.palette 4 5 [64, 69, 74, 82, 91, 106, 140, 294] []) .size) .ratio))))))))) (.exponent 2 (.composite (.prime (.exponent 3 (.palette 4 5 [47, 51, 55, 60, 66, 76, 97, 180] []) .size) (.composite (.composite (.prime (.exponent 3 (.palette 4 5 [46, 48, 51, 53, 56, 60, 64, 70] []) .size) .size))))) .size)) (.composite (.prime (.exponent 2 (.composite (.composite (.prime (.exponent 3 (.palette 3 5 [65, 72, 81, 93, 112, 151, 255, 1105] []) .size) (.prime (.exponent 3 (.composite (.composite (.prime (.exponent 4 (.composite (.prime (.exponent 5 (.palette 3 5 [76, 86, 100, 123, 179, 525] []) .size) (.prime (.exponent 5 (.composite (.prime (.exponent 6 (.palette 3 5 [83, 93, 109, 146, 321] []) .size) .ratio)) .size) .ratio))) .size) (.composite (.prime (.exponent 4 (.palette 3 5 [69, 74, 82, 91, 105, 139, 290] []) .size) .ratio))))) .size) (.composite (.composite (.prime (.exponent 3 (.composite (.prime (.exponent 4 .ratio .size) .ratio)) .size) .ratio))))))) .size) (.composite (.composite (.prime (.exponent 2 (.prime (.exponent 3 (.composite (.composite (.prime (.exponent 4 (.composite (.prime (.exponent 5 (.palette 4 5 [73, 82, 94, 114, 159, 416] []) .size) .ratio)) .size) .ratio))) .size) .ratio) .size) .ratio)))))) _ (by decide) (by decide) (by decide)

theorem node4362 : (⟨[⟨3,3,true⟩,⟨13,1,false⟩],15,10⟩ : Box).ClosedBelow (10^21) :=
  sound (cuts := [(⟨[⟨3,3,true⟩,⟨13,1,true⟩,⟨17,1,false⟩],19,9⟩ : Box),(⟨[⟨3,3,true⟩,⟨13,1,true⟩,⟨19,1,true⟩,⟨23,1,false⟩],25,8⟩ : Box),(⟨[⟨3,3,true⟩,⟨13,1,true⟩,⟨19,1,true⟩,⟨29,1,false⟩],31,8⟩ : Box),(⟨[⟨3,3,true⟩,⟨13,1,true⟩,⟨19,2,false⟩],21,9⟩ : Box),(⟨[⟨3,3,true⟩,⟨13,1,true⟩],21,10⟩ : Box),(⟨[⟨3,3,true⟩,⟨13,2,true⟩],19,10⟩ : Box)]) (List.forall_mem_cons.mpr ⟨node4360,(List.forall_mem_cons.mpr ⟨node4356,(List.forall_mem_cons.mpr ⟨node4355,(List.forall_mem_cons.mpr ⟨node4357,(List.forall_mem_cons.mpr ⟨node4359,(List.forall_mem_cons.mpr ⟨node4361,(by simp)⟩)⟩)⟩)⟩)⟩)⟩) (.exponent 1 (.composite (.prime (.cut 0) (.prime (.exponent 2 (.composite (.prime (.cut 1) (.composite (.composite (.prime (.cut 2) (.prime (.exponent 3 (.composite (.composite (.prime (.exponent 4 (.palette 5 5 [103, 121, 149, 199, 309, 710, 8271] []) (.exponent 4 (.composite (.prime (.exponent 5 (.prime (.exponent 6 (.palette 4 5 [72, 80, 93, 116, 223] [35510061927]) .size) (.composite (.prime (.exponent 6 (.palette 4 5 [71, 76, 83, 98, 143] []) .size) (.composite (.composite (.prime (.exponent 6 (.palette 4 5 [69, 72, 76, 82, 94] []) .size) .size)))))) .size) (.prime (.exponent 5 (.composite (.prime (.palette 4 5 [70, 75, 82, 95, 136] [18509627, 55528881]) (.composite (.composite (.prime (.palette 4 5 [68, 71, 75, 80, 90] [3505066273, 3119256419]) .size))))) .size) (.composite (.prime (.exponent 5 (.composite (.composite (.prime (.palette 4 5 [67, 70, 73, 76, 82] [1015531311]) .size))) .size) .size))))) .size)) (.composite (.prime (.exponent 4 (.prime (.exponent 5 (.composite (.prime (.exponent 6 (.composite (.composite (.prime (.exponent 7 (.palette 4 5 [182, 265, 553, 4567] []) (.palette 4 5 [67, 70, 75, 86] [1105152681])) (.composite (.composite (.prime (.exponent 7 (.palette 4 5 [177, 253, 492, 3409] []) .size) .ratio)))))) (.exponent 6 (.palette 4 5 [65, 69, 73, 80, 97] [80493868069, 241481604207]) .size)) .ratio)) (.exponent 5 (.composite (.prime (.palette 4 5 [67, 71, 75, 84, 106] [729706403]) .size)) .size)) .ratio) (.exponent 4 (.prime (.exponent 5 (.composite (.prime (.palette 4 5 [67, 71, 76, 86, 111] [2103430641, 6310291923, 5345365369, 12794161379]) (.palette 4 5 [63, 66, 68, 70, 72, 73] [3762667327, 11288001981, 6692985143, 3563127213]))) .size) .size) .size)) .ratio))))) (.exponent 3 (.composite (.composite (.prime (.exponent 4 (.palette 4 5 [63, 68, 75, 84, 98, 127, 266] []) .size) (.composite (.prime (.exponent 4 (.prime (.exponent 5 (.composite (.prime (.palette 4 5 [71, 77, 84, 99, 147] [770802559]) (.composite (.composite (.prime (.exponent 6 (.palette 4 5 [69, 72, 77, 83, 97] []) .size) .size))))) .size) .ratio) .size) .ratio))))) .size)) (.composite (.composite (.prime (.exponent 3 (.palette 4 5 [89, 99, 114, 137, 174, 250, 506, 3826] []) (.exponent 3 (.composite (.prime (.exponent 4 (.prime (.exponent 5 (.composite (.prime (.exponent 6 (.palette 4 5 [66, 70, 75, 83, 103] []) .size) .size)) .size) .size) .size) .size)) .size)) .ratio))))))))) (.cut 3)) (.cut 4)))) (.exponent 1 (.composite (.prime (.exponent 2 (.palette 3 5 [61, 71, 83, 100, 126, 172, 278, 709, 10703] []) (.exponent 2 (.prime (.exponent 3 (.composite (.prime (.exponent 4 (.palette 3 5 [56, 62, 71, 84, 108, 172, 629] []) .size) (.composite (.composite (.prime (.exponent 4 (.palette 3 5 [54, 59, 65, 73, 87, 120, 273] []) .size) (.prime (.exponent 4 (.composite (.composite (.prime (.exponent 5 (.palette 4 5 [57, 61, 66, 74, 89, 134] []) .size) (.composite (.prime (.exponent 5 (.palette 3 5 [56, 59, 62, 66, 70, 81] []) .size) .size))))) .size) (.composite (.composite (.prime (.exponent 4 (.palette 4 5 [52, 54, 57, 60, 62, 64, 68] []) .size) .size))))))))) .size) (.composite (.prime (.exponent 3 (.palette 3 5 [48, 52, 57, 62, 70, 82, 109, 225] []) .size) (.composite (.composite (.prime (.exponent 3 (.palette 3 5 [47, 50, 53, 56, 59, 65, 72, 87] []) .size) .size)))))) .size)) (.cut 5))) (.exponent 1 (.composite (.prime (.palette 3 5 [46, 51, 58, 65, 75, 90, 118, 196, 823] []) (.prime (.exponent 2 (.composite (.prime (.exponent 3 (.composite (.composite (.prime (.exponent 4 (.prime (.exponent 5 (.composite (.composite (.prime (.palette 3 5 [64, 72, 86, 118, 264] [2214440819, 1769082457]) (.composite (.prime (.exponent 6 (.palette 3 5 [63, 70, 80, 98, 165] [9026732949]) .size) (.prime (.palette 3 5 [63, 67, 73, 82, 111] [1565385821, 2259037463]) (.palette 3 5 [59, 61, 64, 66, 69, 71] [1509350303, 2090930909]))))))) .size) (.composite (.composite (.prime (.exponent 5 (.palette 3 5 [57, 61, 67, 75, 90, 138] []) .size) (.composite (.prime (.exponent 5 (.palette 4 5 [56, 59, 63, 67, 71, 84] []) .size) .size)))))) .size) (.prime (.exponent 4 (.composite (.composite (.prime (.exponent 5 (.palette 4 5 [56, 60, 66, 74, 87, 129] []) .size) (.composite (.prime (.exponent 5 (.prime (.palette 3 5 [58, 62, 65, 69, 78] [3140138849, 2596480547]) .size) .size) .size))))) .size) .size)))) .size) (.composite (.composite (.prime (.exponent 3 (.prime (.exponent 4 (.composite (.composite (.prime (.exponent 5 (.palette 4 5 [54, 57, 62, 68, 77, 102] []) .size) .size))) .size) .size) .size) .size))))) .size) (.composite (.prime (.exponent 2 (.composite (.composite (.prime (.exponent 3 (.prime (.exponent 4 (.composite (.composite (.prime (.exponent 5 (.composite (.prime (.palette 3 5 [55, 59, 64, 70, 85] [2928346721]) .size)) .size) .size))) .size) .size) .size) .size))) .size) .size))))) (.exponent 1 (.composite (.prime (.exponent 2 (.palette 3 5 [34, 37, 40, 42, 45, 47, 50, 54, 63] []) .size) .size)) .size)))) _ (by decide) (by decide) (by decide)

theorem node4363 : (⟨[⟨3,3,true⟩],13,11⟩ : Box).ClosedBelow (10^21) :=
  sound (cuts := [(⟨[⟨3,3,true⟩,⟨13,1,false⟩],15,10⟩ : Box)]) (List.forall_mem_cons.mpr ⟨node4362,(by simp)⟩) (.prime (.cut 0) (.composite (.prime (.exponent 1 (.prime (.exponent 2 (.composite (.prime (.palette 4 5 [91, 108, 133, 171, 245, 439, 1344, 34128] []) (.composite (.composite (.prime (.palette 4 5 [89, 103, 122, 153, 210, 346, 885, 13304] []) (.prime (.palette 4 5 [88, 99, 116, 141, 186, 283, 621, 6325] []) .ratio)))))) (.exponent 2 (.composite (.prime (.palette 4 5 [63, 70, 81, 95, 117, 164, 308, 1796] []) (.composite (.composite (.prime (.palette 4 5 [61, 67, 75, 84, 100, 129, 203, 700] []) (.prime (.palette 4 5 [61, 65, 71, 78, 89, 106, 142, 332] []) .ratio)))))) (.exponent 2 (.composite (.prime (.palette 4 5 [43, 46, 49, 52, 56, 61, 70, 94] []) .size)) .size))) (.composite (.prime (.exponent 2 (.composite (.composite (.prime (.palette 4 5 [86, 100, 119, 147, 200, 325, 805, 10990] []) .ratio))) (.exponent 2 (.composite (.composite (.prime (.palette 4 5 [58, 64, 70, 78, 91, 114, 167, 477] []) .ratio))) .size)) .ratio))) (.exponent 1 (.prime (.exponent 2 (.composite (.prime (.exponent 3 (.composite (.composite (.prime (.exponent 4 (.palette 4 5 [72, 82, 97, 121, 171, 326, 2007] []) (.exponent 4 (.prime (.exponent 5 (.palette 4 5 [47, 49, 52, 55, 60, 69] [22093449037]) .size) .size) .size)) (.prime (.exponent 4 (.composite (.composite (.prime (.exponent 5 (.palette 4 5 [79, 90, 109, 145, 241, 986] []) .size) (.composite (.prime (.exponent 5 (.palette 4 5 [78, 88, 103, 129, 191, 598] []) .size) (.prime (.exponent 5 (.composite (.prime (.exponent 6 (.palette 4 5 [85, 96, 114, 156, 366] []) .size) (.composite (.composite (.prime (.exponent 6 (.palette 4 5 [83, 91, 104, 131, 242] []) .size) .ratio))))) .size) (.composite (.prime (.exponent 5 (.palette 4 5 [76, 82, 89, 101, 125, 221] []) .size) .ratio)))))))) .size) (.composite (.composite (.prime (.exponent 4 (.palette 4 5 [69, 76, 85, 98, 121, 174, 501] []) .size) (.composite (.prime (.exponent 4 (.palette 4 5 [68, 74, 81, 90, 104, 136, 276] []) .size) .ratio))))))))) (.exponent 3 (.composite (.composite (.prime (.exponent 4 (.prime (.exponent 5 (.palette 4 5 [49, 52, 55, 60, 68, 87] [9078936751]) .size) .size) .size) .size))) .size)) (.composite (.composite (.prime (.exponent 3 (.prime (.exponent 4 (.composite (.composite (.prime (.exponent 5 (.palette 4 5 [76, 86, 103, 134, 214, 782] []) .size) (.composite (.prime (.exponent 5 (.palette 4 5 [75, 84, 97, 119, 170, 474] []) .size) (.prime (.exponent 5 (.composite (.prime (.exponent 6 (.palette 4 5 [82, 91, 105, 139, 290] []) .size) .ratio)) .size) .ratio)))))) .size) (.composite (.composite (.prime (.exponent 4 (.palette 4 5 [67, 73, 81, 93, 112, 155, 397] []) .size) .ratio)))) .size) (.prime (.exponent 3 (.composite (.composite (.prime (.exponent 4 (.palette 5 5 [66, 72, 80, 91, 110, 150, 372] []) .size) .ratio))) .size) .ratio)))))) (.exponent 2 (.composite (.prime (.exponent 3 (.palette 4 5 [44, 47, 50, 54, 58, 64, 74, 105] []) .size) .size)) .size)) (.composite (.prime (.exponent 2 (.composite (.composite (.prime (.exponent 3 (.palette 4 5 [61, 67, 74, 83, 98, 126, 195, 646] []) .size) (.prime (.exponent 3 .ratio .size) .ratio)))) .size) .ratio))) (.exponent 1 (.prime (.exponent 2 (.composite (.prime (.palette 4 5 [45, 48, 51, 55, 59, 66, 79, 118] []) .size)) .size) .size) .size))) (.prime (.exponent 1 (.composite (.prime (.exponent 2 (.composite (.composite (.prime (.exponent 3 (.prime (.exponent 4 (.composite (.composite (.prime (.exponent 5 (.palette 4 6 [116, 144, 194, 313, 761, 9833] []) (.exponent 5 (.palette 4 6 [64, 69, 79, 94, 125, 265] []) .size)) .ratio))) (.exponent 4 (.palette 4 6 [60, 65, 72, 82, 99, 136, 317] []) .size)) .ratio) (.exponent 3 (.prime (.exponent 4 (.composite (.composite (.prime (.exponent 5 (.palette 4 6 [66, 73, 84, 101, 141, 339] []) .size) .ratio))) .size) .ratio) .size)) .ratio))) (.exponent 2 (.composite (.composite (.prime (.exponent 3 (.prime (.exponent 4 (.composite (.composite (.prime (.exponent 5 (.palette 4 6 [69, 76, 89, 110, 158, 427] []) .size) .ratio))) .size) .ratio) .size) .ratio))) .size)) .ratio)) (.exponent 1 (.composite (.prime (.exponent 2 (.composite (.composite (.prime (.exponent 3 (.palette 4 6 [59, 65, 71, 79, 93, 117, 174, 517] []) .size) .ratio))) .size) .ratio)) .size)) .ratio)))) _ (by decide) (by decide) (by decide)

theorem node4432 (cut4347 : (⟨[⟨3,3,true⟩,⟨11,1,true⟩],13,10⟩ : Box).ClosedBelow (10^21)) (cut4364 : (⟨[⟨3,3,true⟩,⟨7,1,false⟩],9,10⟩ : Box).ClosedBelow (10^21)) : (⟨[⟨3,3,true⟩],5,11⟩ : Box).ClosedBelow (10^21) :=
  sound (cuts := [(⟨[⟨3,3,true⟩,⟨7,1,false⟩],9,10⟩ : Box),(⟨[⟨3,3,true⟩,⟨11,1,true⟩],13,10⟩ : Box),(⟨[⟨3,3,true⟩,⟨11,2,true⟩,⟨13,1,false⟩],15,9⟩ : Box),(⟨[⟨3,3,true⟩,⟨11,2,true⟩],21,10⟩ : Box),(⟨[⟨3,3,true⟩,⟨11,3,true⟩,⟨13,1,false⟩],15,9⟩ : Box),(⟨[⟨3,3,true⟩],13,11⟩ : Box)]) (List.forall_mem_cons.mpr ⟨cut4364,(List.forall_mem_cons.mpr ⟨cut4347,(List.forall_mem_cons.mpr ⟨node4345,(List.forall_mem_cons.mpr ⟨node4344,(List.forall_mem_cons.mpr ⟨node4346,(List.forall_mem_cons.mpr ⟨node4363,(by simp)⟩)⟩)⟩)⟩)⟩)⟩) (.prime (.exponent 1 (.prime .primitive (.composite (.prime (.palette 2 2 [95, 122, 162, 233, 370, 700, 1979, 14478, 5112750] []) (.prime (.palette 2 2 [93, 116, 150, 206, 305, 540, 1321, 7499, 1307912] []) (.composite (.prime (.palette 3 2 [91, 110, 138, 180, 256, 416, 900, 4123, 361763] []) (.prime (.palette 3 2 [90, 106, 128, 163, 219, 333, 661, 2479, 116037] []) (.composite (.prime (.palette 3 2 [88, 101, 119, 145, 188, 272, 488, 1484, 37367] []) (.composite (.composite (.prime (.palette 3 2 [85, 97, 112, 132, 166, 227, 370, 927, 14089] []) (.prime (.palette 3 2 [85, 94, 106, 124, 150, 195, 292, 639, 6098] []) (.composite (.composite (.prime (.exponent 2 (.palette 3 2 [83, 91, 101, 115, 135, 166, 233, 434, 2662] []) .size) (.composite (.prime (.exponent 2 (.prime (.palette 4 2 [89, 98, 109, 123, 147, 191, 313, 1349] []) (.composite (.prime (.palette 4 2 [88, 95, 103, 115, 131, 161, 240, 734] []) (.composite (.composite (.prime (.palette 4 2 [87, 92, 99, 107, 118, 139, 185, 415] []) (.composite (.composite (.prime (.palette 4 2 [86, 90, 95, 101, 109, 122, 148, 247] []) (.prime (.palette 4 2 [85, 88, 92, 96, 101, 109, 120, 150] []) .size)))))))))) .size) (.prime (.exponent 2 (.composite (.prime (.palette 4 2 [88, 94, 102, 113, 130, 159, 235, 700] []) (.composite (.composite (.prime (.palette 4 2 [86, 91, 98, 106, 117, 137, 181, 396] []) (.composite (.composite (.prime (.palette 4 2 [85, 90, 94, 100, 108, 120, 144, 236] []) (.prime (.palette 4 2 [85, 88, 91, 95, 100, 107, 118, 143] []) .size))))))))) .size) (.composite (.prime (.exponent 2 (.composite (.composite (.prime (.palette 4 2 [85, 90, 96, 104, 114, 133, 173, 362] []) (.composite (.composite (.prime (.palette 4 2 [84, 88, 93, 98, 105, 116, 138, 216] []) (.prime (.palette 4 2 [84, 87, 90, 94, 98, 104, 112, 131] []) .size))))))) .size) (.composite (.composite (.prime (.exponent 2 (.composite (.composite (.prime (.palette 4 2 [83, 87, 91, 96, 102, 112, 130, 191] []) (.prime (.palette 4 2 [83, 85, 88, 92, 95, 100, 106, 116] []) .size)))) .size) (.composite (.composite (.prime (.exponent 2 (.prime (.palette 4 2 [82, 84, 86, 90, 93, 96, 100, 104] []) .size) .size) .size))))))))))))))))))))))))))) (.exponent 1 (.palette 2 2 [65, 84, 108, 146, 210, 340, 668, 1900, 14886, 5989221] []) (.exponent 1 (.palette 2 2 [55, 70, 88, 116, 160, 246, 446, 1111, 6657, 1197844] []) (.exponent 1 (.palette 2 2 [47, 58, 72, 92, 123, 178, 298, 650, 2977, 239568] []) (.exponent 1 (.palette 2 2 [40, 49, 59, 73, 94, 129, 199, 380, 1331, 47913] []) (.exponent 1 (.palette 2 2 [34, 41, 48, 58, 71, 93, 133, 222, 595, 9582] []) (.exponent 1 (.palette 2 2 [29, 34, 39, 46, 55, 68, 89, 130, 266, 1916] []) (.exponent 1 (.palette 2 2 [24, 28, 32, 36, 42, 49, 59, 76, 119, 383] []) (.exponent 1 (.palette 2 2 [21, 24, 26, 29, 32, 35, 39, 44, 53, 76] []) .size))))))))) (.prime (.cut 0) (.composite (.prime (.exponent 1 (.cut 1) (.exponent 1 (.prime (.cut 2) (.composite (.prime (.exponent 2 (.palette 3 5 [63, 74, 88, 106, 135, 187, 311, 838, 14948] []) (.exponent 2 (.prime (.palette 3 5 [52, 58, 66, 76, 92, 121, 203, 879] []) (.composite (.prime (.exponent 3 (.composite (.composite (.prime (.exponent 4 (.palette 3 5 [55, 60, 67, 76, 92, 129, 315] []) .size) (.prime (.exponent 4 (.composite (.composite (.prime (.exponent 5 (.composite (.prime (.palette 3 5 [62, 69, 78, 95, 154] [5076086179]) (.prime (.palette 3 5 [62, 66, 72, 79, 104] [2068798673]) .size))) .size) (.composite (.prime (.exponent 5 (.palette 3 5 [57, 60, 65, 69, 75, 93] []) .size) .size))))) .size) (.composite (.composite (.prime (.exponent 4 (.composite (.prime (.exponent 5 (.palette 3 5 [55, 58, 62, 65, 69, 78] []) .size) .size)) .size) .size))))))) .size) (.composite (.composite (.prime (.exponent 3 (.prime (.exponent 4 (.composite (.composite (.prime (.exponent 5 (.composite (.prime (.palette 3 5 [59, 65, 72, 85, 122] [5532497193]) (.prime (.palette 3 5 [59, 63, 66, 70, 82] [887453491]) .size))) .size) (.composite (.prime (.exponent 5 (.palette 3 5 [55, 58, 61, 64, 67, 74] []) .size) .size))))) .size) .size) .size) .size)))))) .size)) (.prime (.palette 3 5 [63, 71, 81, 95, 116, 150, 228, 504, 4794] []) (.cut 3))))) (.exponent 1 (.prime (.cut 4) (.composite (.prime (.exponent 2 (.palette 3 5 [49, 55, 62, 71, 83, 103, 140, 252, 1358] []) (.exponent 2 (.prime (.exponent 3 (.composite (.prime (.exponent 4 (.palette 3 5 [41, 44, 47, 50, 54, 61, 79] []) .size) .size)) .size) .size) .size)) (.prime (.exponent 2 (.composite (.prime (.exponent 3 (.composite (.composite (.prime (.exponent 4 (.palette 3 5 [57, 64, 71, 82, 102, 151, 435] []) .size) (.prime (.exponent 4 (.composite (.composite (.prime (.exponent 5 (.palette 3 5 [61, 67, 74, 87, 112, 214] []) .size) (.composite (.prime (.exponent 5 (.palette 3 5 [60, 65, 70, 77, 89, 129] []) .size) (.prime (.exponent 5 (.palette 3 5 [60, 63, 66, 68, 72, 79] []) .size) .size)))))) .size) (.composite (.composite (.prime (.exponent 4 (.palette 3 5 [55, 58, 62, 67, 73, 81, 108] []) .size) .size))))))) .size) (.composite (.composite (.prime (.exponent 3 (.prime (.exponent 4 (.composite (.composite (.prime (.exponent 5 (.palette 3 5 [59, 64, 70, 80, 100, 169] []) .size) (.composite (.prime (.exponent 5 (.palette 3 5 [58, 62, 66, 71, 79, 103] []) .size) .size))))) .size) (.composite (.composite (.prime (.exponent 4 (.palette 3 5 [54, 56, 59, 63, 67, 72, 86] []) .size) .size)))) .size) (.prime (.exponent 3 (.composite (.composite (.prime (.exponent 4 (.palette 3 5 [53, 56, 59, 62, 66, 70, 80] []) .size) .size))) .size) .size)))))) .size) (.composite (.prime (.exponent 2 (.composite (.composite (.prime (.exponent 3 (.palette 3 5 [50, 54, 57, 61, 67, 75, 91, 140] []) .size) .size))) .size) .size)))))) (.exponent 1 (.prime (.exponent 2 (.composite (.prime (.exponent 3 (.palette 4 5 [42, 48, 54, 61, 73, 92, 138, 446] []) .size) (.prime (.exponent 3 (.composite (.prime (.exponent 4 (.composite (.composite (.prime (.exponent 5 (.prime .primitive (.palette 3 5 [49, 52, 56, 61, 70, 94] [1148967737])) .size) (.prime (.exponent 5 (.palette 3 5 [49, 52, 55, 60, 68, 88] [8706003961, 3029883883]) .size) .size)))) .size) (.composite (.composite (.prime (.exponent 4 (.prime (.exponent 5 (.palette 3 5 [47, 49, 52, 55, 60, 70] [13472936107, 11558648321]) .size) .size) .size) .size))))) .size) .size))) .size) (.composite (.prime (.exponent 2 (.palette 3 5 [37, 40, 44, 47, 51, 56, 62, 76, 123] []) .size) .size))) .size)))) (.cut 5))))) _ (by decide) (by decide) (by decide)
end RankTwelveCertificate

theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H4_R1_H3_R1_H2_R1_H2_R1_H3_R1.H1 := by
  intro cut4364 cut4347
  apply (RankTwelveExport.closed_iff ([(3,3,true)],5,11)).mpr
  exact RankTwelveCertificate.node4432 ((RankTwelveExport.closed_iff ([(3,3,true),(11,1,true)],13,10)).mp cut4347) ((RankTwelveExport.closed_iff ([(3,3,true),(7,1,false)],9,10)).mp cut4364)
