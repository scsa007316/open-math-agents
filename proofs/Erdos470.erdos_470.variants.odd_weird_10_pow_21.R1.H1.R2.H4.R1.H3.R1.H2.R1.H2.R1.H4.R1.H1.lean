import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H4_R1_H3_R1_H2_R1_H2_R1_H4_R1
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

theorem node4397 : (⟨[⟨3,4,true⟩,⟨13,1,true⟩,⟨17,2,true⟩,⟨19,1,false⟩],21,8⟩ : Box).ClosedBelow (10^21) :=
  sound (cuts := []) (by simp) (.exponent 3 (.composite (.prime (.exponent 4 (.composite (.composite (.prime (.exponent 5 (.palette 3 5 [79, 96, 122, 176, 358, 2728] []) (.exponent 5 (.palette 3 5 [45, 49, 52, 57, 66, 94] []) .size)) (.prime (.exponent 5 (.composite (.composite (.prime (.exponent 6 (.palette 3 5 [91, 112, 154, 281, 1492] []) .size) (.composite (.prime (.exponent 6 (.palette 3 5 [90, 108, 143, 235, 936] []) .size) (.prime (.exponent 6 (.composite (.prime .primitive (.composite (.composite (.prime .primitive (.composite (.composite (.prime .primitive (.prime .primitive (.composite (.composite (.prime .primitive (.composite (.prime .primitive (.palette 3 5 [89, 93, 99, 108, 132] [3423999241]))))))))))))))) .size) (.composite (.prime (.exponent 6 (.palette 3 5 [87, 99, 118, 164, 403] []) .size) (.composite (.composite (.prime (.exponent 6 (.palette 3 5 [85, 93, 108, 137, 267] []) .size) (.composite (.composite (.prime (.exponent 6 (.palette 3 5 [83, 90, 100, 119, 194] []) .size) (.prime (.exponent 6 (.palette 3 5 [83, 87, 94, 107, 144] []) .size) (.composite (.composite (.prime (.exponent 6 (.palette 3 5 [81, 84, 88, 94, 106] []) .size) .size)))))))))))))))))) .size) (.composite (.composite (.prime (.exponent 5 (.palette 3 5 [76, 86, 103, 134, 215, 784] []) .size) (.composite (.prime (.exponent 5 (.palette 3 5 [75, 84, 97, 119, 170, 475] []) .size) (.prime (.exponent 5 (.composite (.prime (.exponent 6 (.palette 3 5 [82, 91, 105, 139, 291] []) .size) (.composite (.composite (.prime (.exponent 6 (.palette 3 5 [80, 86, 97, 116, 192] []) .size) (.composite (.composite (.prime (.exponent 6 (.palette 3 5 [78, 83, 89, 101, 139] []) .size) (.prime (.palette 3 5 [77, 80, 84, 90, 104] [1620025571]) .size))))))))) .size) (.composite (.prime (.exponent 5 (.palette 3 5 [73, 78, 84, 94, 111, 176] []) .size) (.composite (.composite (.prime (.exponent 5 (.palette 3 5 [72, 75, 79, 83, 91, 113] []) .size) .size))))))))))))))) (.exponent 4 (.composite (.composite (.prime (.exponent 5 (.palette 3 5 [47, 51, 55, 62, 74, 118] [17213055479]) .size) (.prime (.exponent 5 (.palette 3 5 [46, 49, 51, 54, 58, 64] [58185497127, 82527027701, 1170881253, 49853942401]) .size) .size)))) .size)) (.composite (.composite (.prime (.exponent 4 (.prime (.exponent 5 (.composite (.composite (.prime (.exponent 6 (.palette 3 5 [87, 106, 143, 250, 1183] []) .size) (.composite (.prime (.exponent 6 (.palette 3 5 [85, 102, 132, 209, 742] []) .size) (.prime (.exponent 6 (.palette 3 5 [85, 98, 121, 174, 499] [62304907227]) .size) (.composite (.prime (.exponent 6 (.palette 3 5 [83, 93, 109, 146, 320] []) .size) (.composite (.composite (.prime (.exponent 6 (.palette 3 5 [81, 88, 100, 122, 212] []) .size) (.composite (.composite (.prime (.exponent 6 (.palette 3 5 [79, 85, 92, 106, 153] []) .size) (.prime (.palette 3 5 [79, 82, 87, 95, 114] [1496760701]) .size))))))))))))))) .size) (.composite (.composite (.prime (.exponent 5 (.palette 3 5 [73, 82, 97, 124, 191, 622] []) .size) (.composite (.prime (.exponent 5 (.palette 3 5 [72, 80, 92, 110, 151, 377] []) .size) (.prime (.exponent 5 (.composite (.prime (.exponent 6 (.palette 3 5 [78, 86, 98, 124, 230] []) .size) (.composite (.composite (.prime (.palette 3 5 [76, 81, 89, 104, 152] [521203729]) (.composite (.composite (.prime (.palette 3 5 [74, 78, 83, 90, 110] [1088743743]) .size)))))))) .size) (.composite (.prime (.exponent 5 (.palette 3 5 [70, 75, 79, 87, 99, 139] []) .size) (.composite (.composite (.prime (.exponent 5 (.palette 3 5 [69, 71, 74, 77, 81, 90] []) .size) .size)))))))))))) .size) (.prime (.exponent 4 (.composite (.composite (.prime (.exponent 5 (.palette 6 5 [72, 81, 96, 122, 185, 581] []) .size) (.composite (.prime (.exponent 5 (.prime (.exponent 6 (.palette 3 5 [79, 90, 108, 146, 352] [66929552183]) .size) (.composite (.prime (.exponent 6 (.palette 3 5 [78, 85, 97, 123, 226] []) .size) (.composite (.composite (.prime (.palette 3 5 [76, 81, 89, 103, 149] [362881513]) (.composite (.composite (.prime (.exponent 6 (.palette 3 5 [74, 78, 82, 89, 108] []) .size) .size))))))))) .size) (.prime (.exponent 5 (.composite (.prime (.exponent 6 (.palette 3 5 [77, 84, 95, 120, 216] [105124183649]) .size) (.composite (.composite (.prime (.palette 3 5 [75, 80, 87, 100, 142] [3626895057, 3558268531, 3009256323, 2872003271]) (.composite (.composite (.prime (.palette 3 5 [73, 77, 81, 87, 103] [1520535679, 4561607037, 6922927981, 5682654057]) .size)))))))) .size) (.composite (.prime (.exponent 5 (.composite (.composite (.prime (.exponent 6 (.palette 3 5 [74, 78, 85, 96, 130] []) .size) (.composite (.composite (.prime (.palette 3 5 [72, 75, 78, 83, 94] [2105546033]) .size)))))) .size) (.composite (.composite (.prime (.exponent 5 (.palette 3 5 [68, 70, 73, 75, 78, 84] []) .size) .size))))))))))) .size) (.composite (.composite (.prime (.exponent 4 (.palette 5 5 [64, 69, 76, 86, 102, 134, 295] []) .size) (.composite (.prime (.exponent 4 (.prime (.exponent 5 (.composite (.prime (.palette 3 5 [73, 79, 87, 104, 163] [3112226279]) (.composite (.composite (.prime (.palette 3 5 [71, 74, 80, 87, 108] [1853231621]) .size))))) .size) (.composite (.prime (.exponent 5 (.palette 3 5 [66, 70, 73, 77, 83, 98] []) .size) .size))) .size) (.prime (.exponent 4 (.composite (.prime (.exponent 5 (.composite (.composite (.prime (.palette 3 5 [69, 72, 76, 81, 94] [2424841123]) .size))) .size) .size)) .size) .size)))))))))))) (.exponent 3 (.composite (.prime (.exponent 4 (.palette 3 5 [45, 48, 53, 58, 66, 82, 143] []) .size) (.composite (.composite (.prime (.exponent 4 (.palette 3 5 [43, 46, 48, 50, 53, 57, 62] []) .size) .size))))) .size)) _ (by decide) (by decide) (by decide)

theorem node4398 : (⟨[⟨3,4,true⟩,⟨13,1,true⟩,⟨19,1,true⟩,⟨23,1,true⟩,⟨31,1,false⟩],33,7⟩ : Box).ClosedBelow (10^21) :=
  sound (cuts := []) (by simp) (.exponent 4 (.composite (.composite (.prime (.exponent 5 (.palette 3 5 [111, 135, 181, 283, 656, 7312] []) (.exponent 5 (.composite (.prime (.palette 3 5 [65, 73, 85, 107, 197] [1838851689, 1448786747]) (.prime (.palette 4 5 [65, 70, 78, 90, 132] [287035123]) (.composite (.prime (.palette 4 5 [64, 67, 70, 75, 85] [1690652927]) .size))))) .size)) (.composite (.prime (.exponent 5 (.prime (.exponent 6 (.composite (.prime (.exponent 7 (.palette 3 5 [170, 251, 520, 4435] [26328735303]) (.palette 3 5 [65, 69, 75, 94] [2176046883, 1185400169])) (.composite (.composite (.prime (.palette 4 5 [165, 233, 456, 3111] [1935935319]) (.composite (.composite (.prime (.palette 3 5 [161, 222, 406, 2322] [2599332313, 2455256459]) (.prime (.palette 3 5 [159, 213, 370, 1877] [2645487167, 2593721021]) (.composite (.composite (.prime (.palette 3 5 [156, 202, 338, 1449] [1531411521, 1922864323]) (.composite (.prime (.palette 3 5 [153, 197, 311, 1170] [1971883877, 572911151]) (.prime (.exponent 7 (.palette 3 5 [152, 190, 288, 933] [35218502379, 105655507137]) .size) (.composite (.composite (.prime (.palette 3 5 [149, 182, 261, 702] [588680973, 1766042919]) (.composite (.prime (.palette 4 5 [147, 175, 235, 549] [946533009]) (.composite (.composite (.prime (.palette 3 5 [145, 166, 213, 442] [822691003, 2468073009]) (.composite (.composite (.composite (.prime (.exponent 7 (.palette 3 5 [142, 159, 198, 368] [99044741091, 35339939753]) .size) (.composite (.prime (.palette 3 5 [140, 156, 189, 327] [698496327, 2095488981]) (.prime (.palette 3 5 [140, 153, 181, 292] [2344813829, 1691701007]) .ratio)))))))))))))))))))))))))))))) (.exponent 6 (.palette 3 5 [62, 66, 71, 79, 103] [5070215067]) .size)) (.composite (.prime (.exponent 6 (.palette 4 5 [129, 161, 226, 436, 2846] []) .size) (.composite (.composite (.prime (.exponent 6 (.palette 3 5 [126, 152, 207, 365, 1884] []) .size) (.composite (.composite (.prime (.exponent 6 (.palette 4 5 [123, 147, 192, 316, 1368] []) .size) (.prime (.exponent 6 (.palette 3 5 [122, 143, 180, 284, 1021] []) .size) (.composite (.composite (.prime (.exponent 6 (.composite (.prime (.palette 3 5 [137, 170, 249, 750] [2671903293, 3887228599]) (.prime (.palette 3 5 [136, 164, 230, 599] [1184837011, 3554511033]) (.composite (.composite (.prime (.palette 3 5 [134, 157, 209, 450] [1617441957, 723844591]) (.composite (.prime (.palette 3 5 [132, 151, 188, 352] [4076270601, 3971849243]) .ratio)))))))) .size) (.composite (.prime (.exponent 6 (.palette 3 5 [119, 134, 161, 224, 565] []) .size) (.prime (.exponent 6 (.composite (.composite (.prime (.palette 3 5 [131, 152, 200, 413] [3871435703, 2628789029]) .ratio))) .size) .ratio)))))))))))))))) (.exponent 5 (.prime (.palette 3 5 [62, 67, 73, 81, 108] [1226808089, 3680424267, 3569242081]) .size) .size)) (.prime (.exponent 5 (.composite (.prime (.exponent 6 (.composite (.composite (.prime (.palette 4 5 [159, 223, 426, 2714] [1201614657]) (.composite (.composite (.prime (.palette 3 5 [155, 212, 379, 2026] [2373058319, 1013185837]) (.prime (.palette 3 5 [154, 203, 345, 1637] [1544516761, 1580555723]) (.composite (.composite (.prime (.palette 3 5 [150, 193, 316, 1264] [1953006823, 2806025909]) (.composite (.prime (.exponent 7 (.palette 3 5 [148, 188, 291, 1020] []) .size) (.prime (.palette 3 5 [147, 181, 269, 814] [2336169677, 902519911]) (.composite (.composite (.prime (.palette 3 5 [144, 174, 243, 612] [651564539, 1954693617]) (.composite (.prime (.palette 3 5 [142, 167, 220, 479] [1613306647, 1786925381]) (.composite (.composite (.prime (.palette 3 5 [140, 158, 199, 386] [2739463549, 2112401527]) (.composite (.composite (.composite (.prime (.palette 3 5 [137, 152, 185, 321] [2167312533, 395948479]) .ratio))))))))))))))))))))))))) .size) (.composite (.composite (.prime (.exponent 6 (.palette 3 5 [125, 151, 204, 357, 1796] []) .size) (.composite (.composite (.prime (.exponent 6 (.prime (.palette 3 5 [145, 189, 308, 1304] [1916007893, 1931780479]) (.composite (.composite (.prime (.palette 3 5 [142, 179, 282, 1007] [2086178219, 2442291457]) (.composite (.prime (.palette 3 5 [140, 174, 259, 813] [839899063, 2519697189]) (.prime (.palette 3 5 [139, 168, 240, 648] [450947001, 1352841003]) (.composite (.composite (.prime (.palette 3 5 [136, 161, 217, 488] [2976962287, 1298400461]) (.composite (.prime (.palette 3 5 [135, 155, 196, 381] [3523176731, 2937043793]) .ratio)))))))))))) .size) (.prime (.exponent 6 (.palette 3 5 [121, 141, 177, 277, 974] []) .size) (.composite (.composite (.prime (.exponent 6 (.composite (.prime (.palette 3 5 [136, 167, 243, 715] [5046270277, 2163583951, 6490751853]) (.prime (.palette 3 5 [135, 161, 225, 571] [3663816459, 10991449377, 7023894371]) (.composite (.composite (.prime (.palette 3 5 [132, 154, 204, 429] [5684959213, 4079650759, 12238952277]) .ratio)))))) .size) (.composite (.prime (.exponent 6 (.palette 4 5 [118, 133, 158, 219, 538] []) .size) (.prime (.exponent 6 (.composite (.composite (.prime (.palette 3 5 [129, 150, 195, 394] [1981737167, 5945211501, 3715534663]) .ratio))) .size) .ratio))))))))))))))) .size) (.composite (.prime (.exponent 5 (.composite (.composite (.prime (.exponent 6 (.palette 3 5 [122, 147, 198, 341, 1643] []) .size) (.composite (.composite (.prime (.exponent 6 (.palette 4 5 [120, 142, 183, 295, 1193] []) .size) (.prime (.exponent 6 (.palette 3 5 [119, 138, 172, 265, 891] []) .size) (.composite (.composite (.prime (.exponent 6 (.composite (.prime (.palette 3 5 [133, 162, 233, 655] [498717259, 1496151777]) (.prime (.palette 4 5 [132, 156, 215, 522] [1648461413]) (.composite (.composite (.prime (.exponent 7 (.palette 3 5 [129, 150, 195, 393] [373011920931, 364113471593]) .size) .ratio)))))) .size) (.composite (.prime (.exponent 6 (.palette 3 5 [116, 130, 153, 209, 493] []) .size) .ratio)))))))))))) .size) (.composite (.composite (.prime (.exponent 5 (.palette 3 5 [104, 117, 138, 176, 277, 1058] []) .size) (.composite (.composite (.prime (.exponent 5 (.prime (.exponent 6 (.palette 3 5 [114, 130, 159, 236, 710] []) .size) (.composite (.composite (.prime (.exponent 6 (.composite (.prime (.palette 3 5 [125, 150, 208, 521] [3076297727, 3331062781]) .ratio)) .size) .ratio)))) .size) (.prime (.exponent 5 (.palette 3 5 [102, 111, 124, 149, 204, 504] []) .size) .ratio))))))))))))))) (.exponent 4 (.composite (.composite (.prime (.exponent 5 (.palette 3 5 [62, 68, 76, 90, 117, 235] []) .size) (.composite (.prime (.exponent 5 (.palette 4 5 [61, 66, 72, 80, 93, 143] []) .size) (.prime (.exponent 5 (.composite (.prime (.palette 3 5 [64, 67, 70, 76, 87] [461322731, 1383968193]) .size)) .size) .size)))))) .size)) _ (by decide) (by decide) (by decide)

theorem node4399 : (⟨[⟨3,4,true⟩,⟨13,1,true⟩,⟨19,1,true⟩,⟨23,1,true⟩,⟨29,1,false⟩],31,7⟩ : Box).ClosedBelow (10^21) :=
  sound (cuts := []) (by simp) (.exponent 4 (.prime (.exponent 5 (.composite (.composite (.prime (.exponent 6 (.palette 3 5 [145, 199, 333, 887, 14876] []) (.exponent 6 (.palette 3 5 [70, 81, 100, 145, 402] [19301233103]) .size)) (.composite (.prime (.exponent 6 (.palette 4 5 [142, 192, 307, 741, 9329] []) (.exponent 6 (.palette 3 5 [67, 76, 89, 115, 227] [47197490349, 66872163847]) .size)) (.prime (.exponent 6 (.composite (.prime (.palette 4 5 [185, 282, 618, 6270] [1511762489]) (.composite (.composite (.prime (.exponent 7 (.palette 3 5 [180, 261, 542, 4398] []) (.palette 3 5 [66, 69, 74, 82] [739906287, 311597261])) (.composite (.composite (.prime (.palette 4 5 [175, 249, 482, 3283] [1398331637]) (.prime (.exponent 7 (.palette 3 5 [174, 239, 440, 2653] []) .size) (.composite (.composite (.prime (.palette 3 5 [170, 227, 402, 2049] [1743996349, 1415745847]) (.composite (.prime (.palette 4 5 [167, 221, 370, 1654] [1511368273]) (.prime (.palette 4 5 [166, 213, 342, 1319] [1443822271]) (.composite (.composite (.prime (.palette 3 5 [163, 204, 310, 993] [1648159577, 1128235531]) (.composite (.prime (.palette 3 5 [161, 196, 280, 776] [1706666701, 1303756903]) (.composite (.composite (.prime (.palette 3 5 [158, 186, 253, 625] [5082447, 15247341]) (.composite (.composite (.composite (.prime (.palette 3 5 [155, 179, 236, 520] [1657057239, 1154928517]) (.composite (.prime (.palette 3 5 [153, 175, 224, 463] [1119123883, 1449250049]) (.prime (.palette 4 5 [152, 172, 216, 414] [1393800561]) (.composite (.prime (.palette 3 5 [151, 168, 206, 335] [610546469, 1831639407]) (.prime (.palette 3 5 [150, 165, 189, 274] [634355187, 1903065561]) (.composite (.prime (.palette 4 5 [149, 157, 172, 218] [746988391]) (.composite (.composite (.composite (.composite (.composite (.composite (.prime (.palette 3 5 [145, 150, 157, 177] [1460945929, 566594587]) (.palette 3 5 [141, 143, 146, 150, 151] [452337783, 1357013349]))))))))))))))))))))))))))))))))))))))))))) (.exponent 6 (.palette 3 5 [66, 72, 80, 94, 145] [8111828143]) .size)) (.composite (.prime (.exponent 6 (.palette 4 5 [138, 176, 254, 519, 4024] []) (.exponent 6 (.palette 3 5 [64, 67, 70, 75, 85] [91629502941, 79132579223]) .size)) (.composite (.composite (.prime (.exponent 6 (.palette 3 5 [135, 166, 233, 434, 2664] []) .size) (.composite (.composite (.prime (.exponent 6 (.palette 4 5 [132, 160, 215, 375, 1934] []) .size) (.prime (.exponent 6 (.palette 3 5 [131, 155, 202, 337, 1444] []) .size) (.composite (.composite (.prime (.exponent 6 (.composite (.prime (.exponent 7 (.palette 3 5 [150, 190, 296, 1061] []) .size) (.prime (.palette 3 5 [149, 184, 274, 846] [2671644359, 2117102677]) (.composite (.composite (.prime (.exponent 7 (.palette 3 5 [146, 176, 248, 637] [168503858833, 33685144499]) .size) (.composite (.prime (.palette 3 5 [144, 169, 224, 498] [1390473829, 1222506287]) (.composite (.composite (.prime (.palette 3 5 [141, 161, 203, 401] [1230466263, 742483589]) (.composite (.composite (.composite (.prime (.exponent 7 (.palette 3 5 [138, 154, 189, 334] [3287468831, 9862406493]) .size) (.composite (.prime (.palette 3 5 [137, 151, 180, 297] [412737107, 1238211321]) (.prime (.palette 3 5 [136, 148, 173, 265] [3899369, 11698107]) .ratio)))))))))))))))))) .size) (.composite (.prime (.exponent 6 (.palette 3 5 [127, 146, 180, 266, 799] []) .size) (.prime (.exponent 6 (.composite (.composite (.prime (.palette 3 5 [143, 171, 238, 584] [3016777307, 2632104721]) (.composite (.prime (.palette 3 5 [141, 164, 214, 457] [2755398391, 1847967973]) (.composite (.composite (.prime (.palette 3 5 [138, 156, 194, 368] [2749928477, 1831558231]) (.composite (.composite (.composite (.prime (.palette 3 5 [135, 150, 181, 306] [405776949, 1217330847]) (.composite (.prime (.palette 3 5 [134, 147, 172, 272] [40199153, 120597459]) (.prime (.palette 3 5 [133, 144, 166, 243] [1690710051, 1863016553]) .ratio))))))))))))))) .size) (.composite (.composite (.prime (.exponent 6 (.composite (.prime (.palette 3 5 [138, 160, 206, 422] [3100558817, 2363052451]) (.composite (.composite (.prime (.palette 3 5 [136, 152, 187, 340] [1410253099, 761447297]) (.composite (.composite (.composite (.prime (.palette 3 5 [133, 146, 174, 283] [113662163, 340986489]) (.composite (.prime (.palette 3 5 [131, 143, 165, 252] [3028878711, 2148012133]) .ratio))))))))))) .size) (.composite (.prime (.exponent 6 (.palette 4 5 [123, 134, 149, 182, 324] []) .size) (.composite (.composite (.prime (.exponent 6 (.palette 3 5 [122, 129, 140, 164, 251] []) .size) .ratio))))))))))))))))))))))))))))) (.exponent 5 (.palette 4 5 [65, 73, 84, 106, 159, 479] []) .size)) (.composite (.composite (.prime (.exponent 5 (.palette 3 5 [112, 137, 184, 290, 679, 7816] []) (.exponent 5 (.palette 4 5 [61, 66, 74, 87, 111, 211] []) .size)) (.composite (.prime (.exponent 5 (.palette 4 5 [110, 133, 173, 257, 537, 4741] []) (.exponent 5 (.prime (.palette 4 5 [63, 68, 74, 83, 115] [1824686233]) (.composite (.prime (.palette 3 5 [62, 65, 67, 70, 74] [1570031677, 40075831]) .size))) .size)) (.prime (.exponent 5 (.composite (.prime (.exponent 6 (.palette 4 5 [129, 162, 228, 440, 2901] []) .size) (.composite (.composite (.prime (.exponent 6 (.palette 3 5 [126, 153, 209, 369, 1920] []) .size) (.composite (.composite (.prime (.exponent 6 (.palette 4 5 [124, 148, 193, 319, 1394] []) .size) (.prime (.exponent 6 (.composite (.composite (.prime (.palette 3 5 [143, 181, 286, 1041] [2714258079, 748803037]) (.composite (.prime (.exponent 7 (.palette 3 5 [141, 176, 264, 840] []) .size) (.prime (.palette 3 5 [140, 170, 244, 670] [3504041141, 3118152223]) (.composite (.composite (.prime (.exponent 7 (.palette 3 5 [137, 163, 221, 504] [207133686867, 29883364601]) .size) (.composite (.prime (.palette 3 5 [136, 156, 199, 394] [3438203471, 2920639213]) (.composite (.composite (.prime (.palette 3 5 [133, 149, 181, 318] [3247953637, 2349889711]) .ratio)))))))))))))) .size) (.composite (.composite (.prime (.exponent 6 (.composite (.prime (.palette 3 5 [138, 171, 252, 765] [3710989189, 3023450767]) (.prime (.palette 3 5 [137, 165, 233, 610] [3220505803, 1552000609]) (.composite (.composite (.prime (.palette 3 5 [134, 158, 211, 459] [3745801261, 3127886983]) (.composite (.prime (.palette 3 5 [133, 152, 190, 359] [2099705393, 2244357779]) .ratio)))))))) .size) (.composite (.prime (.exponent 6 (.palette 3 5 [119, 135, 162, 226, 576] []) .size) (.prime (.exponent 6 (.composite (.composite (.prime (.palette 3 5 [131, 153, 202, 421] [3555551119, 1841590957]) (.composite (.prime (.palette 3 5 [130, 147, 182, 329] [353906747, 1061720241]) .ratio))))) .size) .ratio))))))))))))))) .size) (.composite (.prime (.exponent 5 (.palette 4 5 [108, 124, 150, 202, 353, 1757] []) .size) (.composite (.composite (.prime (.exponent 5 (.palette 3 5 [105, 119, 140, 180, 287, 1131] []) .size) (.composite (.composite (.prime (.exponent 5 (.palette 4 5 [104, 115, 132, 163, 244, 758] []) .size) (.prime (.exponent 5 (.composite (.composite (.prime (.exponent 6 (.composite (.prime (.palette 3 5 [126, 152, 211, 539] [1766921507, 5300764521]) (.prime (.palette 3 5 [125, 147, 195, 430] [5318814989, 4529398567]) .ratio))) .size) (.composite (.prime (.exponent 6 (.palette 3 5 [111, 124, 144, 190, 406] []) .size) .ratio))))) .size) .ratio)))))))))))))))) (.exponent 4 (.palette 3 5 [59, 66, 74, 86, 108, 164, 512] []) .size)) _ (by decide) (by decide) (by decide)

theorem node4400 : (⟨[⟨3,4,true⟩,⟨13,1,true⟩,⟨19,1,true⟩],25,9⟩ : Box).ClosedBelow (10^21) :=
  sound (cuts := []) (by simp) (.composite (.composite (.prime (.exponent 3 (.prime (.exponent 4 (.composite (.composite (.prime (.exponent 5 (.palette 3 5 [107, 129, 170, 262, 584, 5799] []) (.exponent 5 (.composite (.prime (.palette 4 5 [62, 69, 78, 96, 156] [1914270203]) (.prime (.palette 3 5 [62, 66, 72, 80, 105] [1647860761, 2401227083]) .size))) .size)) (.composite (.prime (.exponent 5 (.prime (.exponent 6 (.composite (.prime (.palette 3 5 [160, 233, 463, 3517] [673538567, 2020615701]) (.composite (.composite (.prime (.palette 3 5 [156, 216, 406, 2467] [660292933, 1980878799]) (.composite (.composite (.prime (.palette 3 5 [152, 206, 361, 1842] [2913614411, 2062417633]) (.prime (.palette 3 5 [150, 197, 329, 1488] [2489638909, 790491127]) (.composite (.composite (.prime (.palette 3 5 [147, 187, 301, 1149] [2665398147, 1317768841]) (.composite (.prime (.palette 3 5 [145, 182, 277, 927] [1057268719, 3171806157]) (.prime (.exponent 7 (.palette 3 5 [144, 176, 256, 740] [60310765313, 180932295939]) .size) (.composite (.composite (.prime (.palette 4 5 [141, 168, 232, 557] [1203814631]) .ratio)))))))))))))))))) (.exponent 6 (.palette 3 5 [59, 62, 66, 70, 81] [17231507729]) .size)) (.composite (.prime (.exponent 6 (.palette 4 5 [123, 152, 209, 388, 2257] []) .size) (.composite (.composite (.prime (.exponent 6 (.palette 3 5 [120, 144, 192, 325, 1494] []) .size) (.composite (.composite (.prime (.exponent 6 (.palette 4 5 [118, 139, 177, 281, 1085] []) .size) (.prime (.exponent 6 (.palette 3 5 [117, 134, 167, 253, 810] []) .size) (.composite (.composite (.prime (.exponent 6 (.composite (.prime (.palette 3 5 [129, 157, 222, 595] [1122565751, 3367697253]) .ratio)) .size) .ratio))))))))))))) (.exponent 5 (.prime (.palette 3 5 [59, 63, 67, 72, 85] [1681540363, 5044621089, 5793824867]) .size) .size)) (.prime (.exponent 5 (.composite (.prime (.exponent 6 (.composite (.composite (.prime (.palette 3 5 [150, 206, 379, 2152] [3032199299, 1464111497]) (.composite (.composite (.prime (.palette 3 5 [146, 196, 337, 1606] [1171469933, 3514409799]) (.prime (.palette 3 5 [145, 188, 307, 1298] [882815627, 2648446881]) (.composite (.composite (.prime (.palette 3 5 [142, 179, 281, 1002] [1259428341, 3778285023]) (.composite (.prime (.palette 3 5 [140, 174, 259, 809] [1510974057, 716678971]) (.prime (.palette 3 5 [139, 168, 239, 645] [3142451239, 1794867317]) .ratio))))))))))))) .size) (.composite (.composite (.prime (.exponent 6 (.palette 3 5 [119, 142, 189, 318, 1424] []) .size) (.composite (.composite (.prime (.exponent 6 (.prime (.palette 3 5 [137, 175, 274, 1034] [2013072191, 1268912573]) (.composite (.composite (.prime (.palette 3 5 [134, 166, 251, 798] [4253548353, 3220037059]) (.composite (.prime (.palette 3 5 [132, 161, 231, 644] [2804538981, 3643312943]) .ratio)))))) .size) (.prime (.exponent 6 (.palette 3 5 [116, 133, 164, 247, 772] []) .size) (.composite (.composite (.prime (.exponent 6 (.composite (.prime (.palette 3 5 [128, 154, 217, 567] [1876961679, 5630885037, 673621511]) .ratio)) .size) .ratio)))))))))))) .size) (.composite (.prime (.exponent 5 (.composite (.composite (.prime (.exponent 6 (.palette 3 5 [117, 139, 183, 304, 1303] []) .size) (.composite (.composite (.prime (.exponent 6 (.palette 4 5 [114, 134, 169, 262, 946] []) .size) (.prime (.exponent 6 (.palette 3 5 [114, 130, 159, 236, 706] []) .size) .ratio))))))) .size) (.composite (.composite (.prime (.exponent 5 (.palette 3 5 [100, 112, 130, 163, 247, 839] []) .size) (.composite (.composite (.prime (.exponent 5 (.prime (.exponent 6 (.palette 3 5 [109, 123, 148, 210, 563] []) .size) .ratio) .size) .ratio)))))))))))))) (.exponent 4 (.composite (.composite (.prime (.exponent 5 (.palette 3 5 [60, 65, 72, 83, 105, 187] []) .size) (.composite (.prime (.exponent 5 (.palette 4 5 [59, 63, 68, 74, 83, 113] []) .size) .size))))) .size)) (.composite (.composite (.prime (.exponent 4 (.palette 3 5 [89, 102, 121, 153, 219, 424, 2947] []) (.exponent 4 (.composite (.prime (.exponent 5 (.palette 4 5 [55, 58, 62, 65, 69, 79] []) .size) .size)) .size)) (.composite (.prime (.exponent 4 (.prime (.exponent 5 (.composite (.prime (.exponent 6 (.palette 4 5 [115, 140, 188, 330, 1627] []) .size) (.composite (.composite (.prime (.exponent 6 (.palette 3 5 [113, 132, 172, 276, 1077] []) .size) (.composite (.composite (.prime (.exponent 6 (.palette 4 5 [110, 128, 159, 238, 782] []) .size) .ratio)))))))) .size) (.composite (.prime (.exponent 5 (.palette 4 5 [98, 111, 130, 167, 264, 985] []) .size) (.composite (.composite (.prime (.exponent 5 .ratio .size) .ratio)))))) .size) (.prime (.exponent 4 (.composite (.prime (.exponent 5 (.composite (.composite (.prime (.exponent 6 (.palette 3 5 [109, 128, 164, 258, 939] []) .size) (.composite (.composite (.prime (.exponent 6 (.palette 4 5 [107, 124, 152, 223, 682] []) .size) .ratio)))))) .size) .ratio)) .size) .ratio))))))) (.exponent 3 (.palette 3 5 [52, 56, 61, 66, 73, 85, 108, 199] []) .size)) (.prime (.exponent 3 (.composite (.composite (.prime (.exponent 4 (.palette 5 5 [88, 101, 119, 151, 214, 410, 2757] []) (.exponent 4 (.composite (.prime (.exponent 5 (.prime (.palette 3 5 [58, 61, 64, 67, 74] [3100230349, 2182096487]) .size) .size) .size)) .size)) (.composite (.prime (.exponent 4 (.prime (.exponent 5 (.composite (.prime (.exponent 6 (.composite (.composite (.prime (.palette 3 5 [138, 183, 319, 1522] [1288398591, 3865195773]) (.composite (.composite (.prime (.palette 4 5 [134, 175, 284, 1136] [3602357937]) (.prime (.palette 3 5 [133, 168, 258, 918] [1294600103, 3883800309]) (.composite (.composite (.prime (.palette 3 5 [130, 159, 236, 709] [2454544089, 2020891787]) .ratio)))))))))) .size) (.composite (.composite (.prime (.exponent 6 (.palette 3 5 [111, 130, 168, 267, 1007] []) .size) (.composite (.composite (.prime (.exponent 6 (.prime (.palette 3 5 [126, 155, 231, 731] [6147644779, 5086083137]) .ratio) .size) .ratio)))))))) .size) (.composite (.prime (.exponent 5 (.composite (.composite (.prime (.exponent 6 (.palette 3 5 [109, 127, 163, 255, 922] []) .size) .ratio))) .size) .ratio))) .size) (.prime (.exponent 4 (.composite (.prime (.exponent 5 (.composite (.composite (.prime (.exponent 6 (.palette 3 5 [108, 126, 161, 249, 879] []) .size) .ratio))) .size) .ratio)) .size) .ratio)))))) (.exponent 3 (.composite (.composite (.prime (.exponent 4 (.palette 3 5 [54, 56, 60, 64, 68, 73, 88] []) .size) .size))) .size)) (.composite (.composite (.prime (.exponent 3 (.palette 4 5 [77, 85, 95, 110, 132, 173, 292, 1275] []) .size) .ratio))))))) _ (by decide) (by decide) (by decide)

theorem node4401 : (⟨[⟨3,4,true⟩,⟨13,1,true⟩,⟨19,1,true⟩],21,9⟩ : Box).ClosedBelow (10^21) :=
  sound (cuts := [(⟨[⟨3,4,true⟩,⟨13,1,true⟩,⟨19,1,true⟩,⟨23,1,true⟩,⟨29,1,false⟩],31,7⟩ : Box),(⟨[⟨3,4,true⟩,⟨13,1,true⟩,⟨19,1,true⟩,⟨23,1,true⟩,⟨31,1,false⟩],33,7⟩ : Box),(⟨[⟨3,4,true⟩,⟨13,1,true⟩,⟨19,1,true⟩],25,9⟩ : Box)]) (List.forall_mem_cons.mpr ⟨node4399,(List.forall_mem_cons.mpr ⟨node4398,(List.forall_mem_cons.mpr ⟨node4400,(by simp)⟩)⟩)⟩) (.composite (.prime (.exponent 3 (.composite (.composite (.prime (.cut 0) (.prime (.cut 1) (.composite (.composite (.prime (.exponent 4 (.palette 3 5 [92, 106, 127, 163, 237, 476, 3716] []) (.exponent 4 (.composite (.prime (.exponent 5 (.palette 4 5 [58, 61, 66, 71, 78, 100] []) .size) .size)) .size)) (.composite (.prime (.exponent 4 (.prime (.exponent 5 (.composite (.prime (.exponent 6 (.palette 4 5 [121, 149, 203, 370, 2052] []) .size) (.composite (.composite (.prime (.exponent 6 (.palette 3 5 [118, 140, 186, 310, 1358] []) .size) (.composite (.composite (.prime (.exponent 6 (.palette 4 5 [115, 136, 172, 268, 986] []) .size) (.prime (.exponent 6 (.composite (.composite (.prime (.palette 3 5 [131, 161, 241, 736] [4642986571, 3577400033]) (.composite (.prime (.palette 3 5 [129, 157, 222, 594] [2121562327, 1188907141]) .ratio))))) .size) (.composite (.composite (.prime (.exponent 6 (.composite (.prime (.palette 3 5 [126, 152, 211, 541] [4266528681, 1446262523]) .ratio)) .size) .ratio)))))))))))) .size) (.composite (.prime (.exponent 5 (.palette 4 5 [102, 116, 137, 180, 297, 1242] []) .size) (.composite (.composite (.prime (.exponent 5 (.palette 3 5 [100, 111, 129, 160, 241, 800] []) .size) (.composite (.composite (.prime (.exponent 5 (.palette 4 5 [98, 108, 121, 145, 205, 536] []) .size) .ratio))))))))) .size) (.prime (.exponent 4 (.composite (.prime (.exponent 5 (.composite (.composite (.prime (.exponent 6 (.palette 3 5 [115, 136, 177, 290, 1185] []) .size) (.composite (.composite (.prime (.exponent 6 (.palette 4 5 [112, 131, 164, 250, 860] []) .size) (.prime (.exponent 6 (.composite (.composite (.prime (.palette 3 5 [127, 154, 225, 642] [3232208493, 3781448519]) (.composite (.prime (.palette 3 5 [125, 150, 207, 518] [5799419841, 5567905603]) .ratio))))) .size) .ratio))))))) .size) (.composite (.composite (.prime (.exponent 5 (.palette 3 5 [99, 110, 127, 158, 236, 762] []) .size) (.composite (.composite (.prime (.exponent 5 (.prime (.exponent 6 (.composite (.composite (.prime (.palette 3 5 [120, 143, 201, 511] [3652575449, 3563755147]) .ratio))) .size) .ratio) .size) .ratio)))))))) .size) (.composite (.prime (.exponent 4 (.composite (.composite (.prime (.exponent 5 (.palette 3 5 [97, 108, 124, 153, 225, 698] []) .size) .ratio))) .size) .ratio)))))))))))) (.exponent 3 (.composite (.composite (.prime (.exponent 4 (.prime (.exponent 5 (.composite (.composite (.prime (.palette 3 5 [77, 91, 117, 185, 646] [9211173, 27633519, 82900557]) (.composite (.prime (.exponent 6 (.palette 4 5 [76, 87, 108, 154, 405] [28832126483]) .size) (.prime (.exponent 6 (.palette 3 5 [75, 84, 99, 128, 272] [100535527307, 37808770721, 113426312163]) .size) (.composite (.prime (.exponent 6 (.palette 3 5 [74, 80, 89, 108, 174] [9078642149, 27235926447]) .size) (.composite (.composite (.prime (.palette 4 5 [72, 76, 81, 90, 115] [1194199317, 584895551]) (.composite (.composite (.prime (.palette 3 5 [70, 73, 75, 78, 84] [2139734139, 423797617, 1271392851]) .size)))))))))))))) .size) (.composite (.composite (.prime (.exponent 5 (.palette 3 5 [66, 73, 84, 102, 141, 339] []) .size) (.composite (.prime (.exponent 5 (.prime (.exponent 6 (.palette 3 5 [71, 79, 90, 112, 206] [27983923111, 26245998133]) .size) (.composite (.prime (.exponent 6 (.palette 3 5 [70, 75, 81, 94, 132] [12404171977]) .size) (.composite (.composite (.prime (.palette 3 5 [68, 71, 74, 78, 87] [1027155641, 458477323]) .size)))))) .size) (.prime (.exponent 5 (.composite (.prime (.exponent 6 (.palette 3 5 [69, 74, 80, 91, 126] [48791757233, 14476366099]) .size) (.composite (.composite (.prime (.palette 3 5 [67, 70, 73, 76, 83] [2342357089, 2905230467, 472009801]) .size))))) .size) (.composite (.prime (.exponent 5 (.composite (.composite (.prime (.palette 4 5 [66, 68, 71, 73, 76] [417672623]) .size))) .size) .size))))))))) .size) (.prime (.exponent 4 (.composite (.composite (.prime (.exponent 5 (.palette 6 5 [65, 72, 82, 99, 136, 317] []) .size) (.composite (.prime (.exponent 5 (.prime (.palette 3 5 [70, 77, 88, 108, 192] [3976584103, 3536185589, 2214990047]) (.composite (.prime (.exponent 6 (.palette 3 5 [69, 73, 79, 91, 123] [3145940361, 9437821083]) .size) (.composite (.composite (.prime (.palette 3 5 [67, 69, 73, 76, 81] [771562873, 2314688619, 2747282497]) .size)))))) .size) (.prime (.exponent 5 (.composite (.prime (.palette 3 5 [68, 73, 78, 88, 118] [12351986043, 10676177009, 5648749907, 12135404331, 10459595297, 3756359161]) (.composite (.composite (.prime (.palette 3 5 [66, 69, 71, 74, 78] [3550177, 10650531, 31951593, 60353009, 67453363, 95854779]) .size))))) .size) .size)))))) .size) (.composite (.composite (.prime (.exponent 4 (.palette 5 5 [59, 62, 67, 74, 83, 99, 161] []) .size) (.composite (.prime (.exponent 4 (.prime (.exponent 5 (.composite (.prime (.palette 3 5 [64, 68, 71, 77, 89] [4855184919, 3024400517, 3302624431]) .size)) .size) .size) .size) .size))))))))) .size)) (.cut 2))) _ (by decide) (by decide) (by decide)

theorem node4402 : (⟨[⟨3,4,true⟩,⟨13,1,true⟩,⟨23,1,false⟩],25,9⟩ : Box).ClosedBelow (10^21) :=
  sound (cuts := []) (by simp) (.exponent 2 (.composite (.composite (.prime (.exponent 3 (.prime (.exponent 4 (.composite (.composite (.prime (.exponent 5 (.composite (.prime (.exponent 6 (.palette 3 5 [124, 162, 246, 531, 4790] []) (.exponent 6 (.palette 3 5 [59, 64, 71, 83, 116] [39988397643]) .size)) (.prime (.exponent 6 (.composite (.prime (.palette 3 5 [157, 226, 443, 3220] [1420946143]) (.composite (.composite (.prime (.palette 3 5 [152, 209, 389, 2258] [1123275597]) (.composite (.composite (.prime (.palette 3 5 [148, 200, 346, 1686] [1316284099]) (.prime (.palette 3 5 [147, 191, 315, 1362] [2699526341]) (.composite (.composite (.prime (.palette 3 5 [144, 182, 288, 1052] [1916668603]) (.composite (.prime (.palette 3 5 [142, 177, 265, 849] [889563911]) (.prime (.palette 3 5 [141, 171, 245, 677] [865192297]) .ratio))))))))))))))) (.exponent 6 (.palette 3 5 [58, 61, 64, 67, 74] []) .size)) (.composite (.prime (.exponent 6 (.palette 3 5 [121, 149, 203, 372, 2066] []) .size) (.composite (.composite (.prime (.exponent 6 (.palette 3 5 [118, 141, 186, 311, 1368] []) .size) (.composite (.composite (.prime (.exponent 6 (.palette 3 5 [116, 136, 172, 269, 993] []) .size) (.prime (.exponent 6 (.palette 3 5 [115, 132, 162, 242, 741] []) .size) .ratio)))))))))))) (.exponent 5 (.palette 3 5 [56, 60, 66, 73, 87, 129] []) .size)) (.composite (.prime (.exponent 5 (.palette 3 5 [101, 121, 153, 218, 421, 2905] []) (.exponent 5 (.prime (.palette 3 5 [57, 60, 63, 65, 70] [350062597]) .size) .size)) (.prime (.exponent 5 (.composite (.prime (.exponent 6 (.palette 3 5 [117, 143, 193, 345, 1778] []) .size) (.composite (.composite (.prime (.exponent 6 (.palette 3 5 [115, 135, 177, 289, 1177] []) .size) (.composite (.composite (.prime (.exponent 6 (.palette 3 5 [112, 131, 164, 249, 854] []) .size) .ratio)))))))) .size) (.composite (.prime (.exponent 5 (.palette 3 5 [99, 113, 132, 172, 276, 1076] []) .size) .ratio)))))))) (.exponent 4 (.palette 3 5 [54, 58, 62, 69, 78, 95, 154] []) .size)) (.composite (.composite (.prime (.exponent 4 (.composite (.prime (.exponent 5 (.palette 3 5 [98, 116, 146, 206, 385, 2434] []) .size) (.prime (.exponent 5 (.composite (.prime (.exponent 6 (.palette 3 5 [113, 137, 182, 315, 1489] []) .size) (.composite (.composite (.prime (.exponent 6 (.palette 3 5 [111, 130, 167, 264, 986] []) .size) .ratio))))) .size) (.composite (.prime (.exponent 5 (.palette 3 5 [96, 109, 127, 162, 253, 902] []) .size) .ratio))))) .size) (.composite (.prime (.exponent 4 (.palette 3 5 [85, 96, 111, 134, 176, 300, 1344] []) .size) .ratio)))))) (.exponent 3 (.palette 3 5 [51, 55, 59, 63, 70, 80, 98, 165] []) .size)) (.prime (.exponent 3 (.composite (.composite (.prime (.exponent 4 (.composite (.prime (.exponent 5 (.prime (.exponent 6 (.composite (.prime (.palette 3 5 [144, 201, 372, 2277] [1005059467]) (.composite (.composite (.prime (.palette 3 5 [140, 186, 327, 1597] [4243092753]) (.composite (.composite (.prime (.palette 3 5 [136, 178, 290, 1192] [1832966719]) (.prime (.palette 3 5 [135, 170, 265, 963] [441563625]) .ratio))))))))) .size) (.composite (.prime (.exponent 6 (.palette 3 5 [113, 137, 181, 312, 1461] []) .size) (.composite (.composite (.prime (.exponent 6 (.palette 3 5 [110, 129, 166, 262, 967] []) .size) .ratio)))))) .size) (.prime (.exponent 5 (.composite (.prime (.exponent 6 (.composite (.composite (.prime (.palette 3 5 [135, 178, 305, 1393] [955350167]) (.composite (.composite (.prime (.exponent 7 (.palette 3 5 [131, 170, 271, 1040] []) .size) .ratio)))))) .size) (.composite (.composite (.prime (.exponent 6 (.palette 3 5 [109, 127, 163, 255, 922] []) .size) .ratio))))) .size) (.composite (.prime (.exponent 5 (.composite (.composite (.prime (.exponent 6 .ratio .size) .ratio))) .size) .ratio))))) .size) (.composite (.prime (.exponent 4 (.prime (.exponent 5 (.composite (.prime (.exponent 6 (.palette 3 5 [109, 131, 172, 290, 1257] []) .size) .ratio)) .size) .ratio) .size) .ratio))))) (.exponent 3 (.composite (.composite (.prime (.exponent 4 (.composite (.prime (.exponent 5 (.palette 3 5 [55, 58, 61, 64, 66, 73] []) .size) .size)) .size) .size))) .size)) (.composite (.composite (.prime (.exponent 3 (.composite (.prime (.exponent 4 (.prime (.exponent 5 (.composite (.prime (.exponent 6 (.palette 3 5 [106, 126, 162, 265, 1053] []) .size) .ratio)) .size) .ratio) .size) .ratio)) .size) .ratio))))))) (.exponent 2 (.composite (.composite (.prime (.exponent 3 (.prime (.exponent 4 (.composite (.composite (.prime (.exponent 5 (.composite (.prime (.palette 3 5 [66, 74, 86, 110, 208] [1656660647, 4969981941]) (.prime (.palette 3 5 [66, 71, 79, 92, 140] [122583869, 367751607]) (.composite (.prime (.palette 3 5 [64, 68, 71, 77, 89] [4959499761, 3487230163]) .size))))) .size) (.composite (.prime (.exponent 5 (.prime (.palette 3 5 [64, 70, 76, 87, 126] [1955019579]) (.composite (.prime (.palette 3 5 [63, 66, 69, 73, 81] [1699341671]) .size))) .size) (.prime (.exponent 5 (.composite (.prime (.exponent 6 (.palette 3 5 [62, 65, 68, 71, 77] [66921415037]) .size) .size)) .size) .size)))))) .size) (.composite (.composite (.prime (.exponent 4 (.composite (.prime (.exponent 5 (.prime (.exponent 6 (.palette 3 5 [62, 67, 72, 80, 105] [35736854177]) .size) .size) .size) .size)) .size) .size)))) .size) (.prime (.exponent 3 (.composite (.composite (.prime (.exponent 4 (.composite (.prime (.exponent 5 (.prime (.palette 3 5 [61, 65, 70, 77, 99] [3448519233, 2371669315]) .size) .size) .size)) .size) .size))) .size) .size)))) .size)) _ (by decide) (by decide) (by decide)

theorem node4403 : (⟨[⟨3,4,true⟩,⟨13,1,true⟩,⟨17,1,false⟩],19,9⟩ : Box).ClosedBelow (10^21) :=
  sound (cuts := [(⟨[⟨3,4,true⟩,⟨13,1,true⟩,⟨17,2,true⟩,⟨19,1,false⟩],21,8⟩ : Box)]) (List.forall_mem_cons.mpr ⟨node4397,(by simp)⟩) (.exponent 2 (.palette 3 5 [72, 85, 103, 128, 170, 248, 454, 1476, 46379] []) (.exponent 2 (.prime (.cut 0) (.composite (.prime (.exponent 3 (.composite (.composite (.prime (.exponent 4 (.palette 3 5 [65, 73, 84, 101, 134, 227, 978] []) .size) (.prime (.exponent 4 (.composite (.composite (.prime (.exponent 5 (.composite (.prime (.exponent 6 (.palette 3 5 [78, 91, 114, 168, 480] []) .size) (.prime (.exponent 6 (.palette 3 5 [78, 88, 105, 140, 323] [6191300495]) .size) (.composite (.prime (.palette 3 5 [76, 84, 94, 117, 207] [497616139]) (.composite (.composite (.prime (.exponent 6 (.palette 3 5 [74, 79, 86, 98, 137] []) .size) (.composite (.composite (.prime (.palette 3 5 [73, 76, 80, 85, 99] [2154237375]) .size))))))))))) .size) (.composite (.prime (.exponent 5 (.palette 3 5 [69, 76, 86, 101, 133, 291] []) .size) (.prime (.exponent 5 (.composite (.prime (.exponent 6 (.palette 3 5 [74, 80, 90, 109, 178] []) .size) (.composite (.composite (.prime (.palette 3 5 [72, 76, 82, 91, 118] [2111687775]) (.composite (.composite (.prime (.palette 3 5 [71, 73, 76, 79, 85] [457278289]) .size)))))))) .size) (.composite (.prime (.exponent 5 (.palette 3 5 [67, 71, 74, 80, 87, 108] []) .size) .size)))))))) .size) (.composite (.composite (.prime (.exponent 4 (.composite (.prime (.exponent 5 (.palette 3 5 [67, 73, 82, 95, 122, 244] []) .size) (.prime (.exponent 5 (.composite (.prime (.exponent 6 (.palette 3 5 [71, 77, 84, 100, 149] []) .size) (.composite (.composite (.prime (.palette 3 5 [70, 73, 77, 83, 98] [2046316333]) .size))))) .size) (.composite (.prime (.exponent 5 (.palette 3 5 [65, 68, 71, 75, 80, 90] []) .size) .size))))) .size) (.composite (.prime (.exponent 4 (.palette 3 5 [61, 65, 70, 75, 82, 95, 134] []) .size) (.prime (.exponent 4 (.composite (.prime (.exponent 5 (.palette 3 5 [64, 66, 68, 71, 74, 77] []) .size) .size)) .size) .size)))))))))) .size) (.composite (.composite (.prime (.exponent 3 (.prime (.exponent 4 (.composite (.composite (.prime (.exponent 5 (.composite (.prime (.palette 3 5 [75, 86, 106, 149, 381] [3025591607]) (.prime (.palette 3 5 [74, 83, 97, 125, 256] [2664265069]) (.composite (.prime (.exponent 6 (.palette 3 5 [73, 79, 87, 104, 164] []) .size) (.composite (.composite (.prime (.palette 3 5 [71, 74, 80, 87, 108] [2042254579]) (.composite (.composite (.prime (.palette 3 5 [69, 72, 74, 75, 79] [923496573]) .size))))))))))) .size) (.composite (.prime (.exponent 5 (.palette 3 5 [66, 73, 81, 94, 118, 231] []) .size) (.prime (.exponent 5 (.composite (.prime (.exponent 6 (.palette 3 5 [71, 76, 83, 97, 141] []) .size) (.composite (.composite (.prime (.palette 3 5 [69, 72, 76, 81, 93] [437550941]) .size))))) .size) (.composite (.prime (.exponent 5 (.palette 3 5 [65, 68, 70, 74, 78, 85] []) .size) .size)))))))) .size) (.composite (.composite (.prime (.exponent 4 (.composite (.prime (.exponent 5 (.palette 3 5 [64, 70, 77, 88, 108, 193] []) .size) (.prime (.exponent 5 (.composite (.prime (.palette 3 5 [68, 73, 78, 89, 118] [1580682797]) (.composite (.composite (.prime (.palette 3 5 [66, 69, 72, 74, 78] [663451463]) .size))))) .size) .size))) .size) (.composite (.prime (.exponent 4 (.palette 3 5 [59, 63, 67, 71, 75, 84, 107] []) .size) .size)))))) .size) (.prime (.exponent 3 (.composite (.composite (.prime (.exponent 4 (.composite (.prime (.exponent 5 (.prime (.palette 3 5 [69, 76, 86, 105, 181] [2393477425]) (.composite (.prime (.palette 3 5 [68, 72, 78, 88, 116] [4073493685]) (.composite (.composite (.prime (.palette 3 5 [66, 68, 71, 73, 77] [1691308079]) .size)))))) .size) (.prime (.exponent 5 (.composite (.prime (.palette 3 5 [67, 71, 76, 86, 110] [8804926589, 12502188151, 342505799, 7737028923]) (.palette 3 5 [63, 66, 67, 70, 72, 73] [10366392819, 3273995225, 2185180937, 1912977365]))) .size) .size))) .size) (.composite (.prime (.exponent 4 (.prime (.exponent 5 (.composite (.prime (.palette 3 5 [66, 70, 74, 81, 100] [4263658235]) .size)) .size) .size) .size) .size))))) .size) (.composite (.composite (.prime (.exponent 3 (.composite (.prime (.exponent 4 (.prime (.exponent 5 (.composite (.prime (.palette 3 5 [63, 67, 69, 74, 83] [3026783633]) .size)) .size) .size) .size) .size)) .size) .size)))))))))) (.exponent 2 (.palette 3 5 [38, 42, 46, 49, 54, 60, 68, 86, 160] []) .size))) _ (by decide) (by decide) (by decide)

theorem node4404 : (⟨[⟨3,4,true⟩,⟨13,2,false⟩],15,10⟩ : Box).ClosedBelow (10^21) :=
  sound (cuts := []) (by simp) (.exponent 1 (.composite (.prime (.exponent 2 (.palette 3 5 [54, 62, 71, 83, 101, 131, 193, 409, 3567] []) (.exponent 2 (.prime (.exponent 3 (.composite (.prime (.exponent 4 (.palette 3 5 [47, 52, 57, 64, 75, 99, 209] []) .size) (.composite (.composite (.prime (.exponent 4 (.palette 3 5 [46, 49, 52, 55, 60, 69, 91] []) .size) .size))))) .size) (.composite (.prime (.exponent 3 (.palette 3 5 [42, 45, 47, 50, 53, 57, 63, 75] []) .size) .size))) .size)) (.prime (.exponent 2 (.composite (.prime (.exponent 3 (.composite (.composite (.prime (.exponent 4 (.palette 4 5 [66, 75, 87, 105, 141, 246, 1144] []) .size) (.prime (.exponent 4 (.composite (.composite (.prime (.exponent 5 (.palette 3 5 [72, 81, 95, 120, 182, 562] []) .size) (.composite (.prime (.exponent 5 (.palette 4 5 [71, 78, 89, 107, 144, 341] []) .size) (.prime (.exponent 5 (.composite (.prime (.exponent 6 (.palette 3 5 [76, 84, 94, 118, 208] [7802271771]) .size) (.composite (.composite (.prime (.exponent 6 (.palette 3 5 [74, 79, 86, 99, 138] []) .size) (.composite (.composite (.prime (.exponent 6 (.palette 3 5 [73, 76, 80, 85, 100] [12021048463]) .size) .size)))))))) .size) (.composite (.prime (.exponent 5 (.palette 4 5 [69, 73, 77, 84, 94, 126] []) .size) (.composite (.composite (.prime (.exponent 5 (.palette 3 5 [68, 70, 72, 75, 77, 81] []) .size) .size))))))))))) .size) (.composite (.composite (.prime (.exponent 4 (.palette 3 5 [64, 69, 76, 85, 100, 132, 285] []) .size) (.composite (.prime (.exponent 4 (.palette 4 5 [63, 67, 72, 78, 86, 102, 157] []) .size) (.prime (.exponent 4 (.composite (.prime (.exponent 5 (.palette 4 5 [66, 68, 71, 75, 80, 91] []) .size) .size)) .size) .size)))))))))) .size) (.composite (.composite (.prime (.exponent 3 (.prime (.exponent 4 (.composite (.composite (.prime (.exponent 5 (.palette 3 5 [69, 77, 89, 111, 162, 446] []) .size) (.composite (.prime (.exponent 5 (.palette 4 5 [68, 75, 84, 99, 128, 270] []) .size) (.prime (.exponent 5 (.composite (.prime (.exponent 6 (.palette 3 5 [73, 79, 87, 105, 165] [4123853457]) .size) (.composite (.composite (.prime (.exponent 6 (.palette 3 5 [71, 75, 80, 88, 109] []) .size) (.composite (.composite (.prime (.palette 3 5 [70, 72, 74, 76, 79] [143861327, 431583981]) .size)))))))) .size) (.composite (.prime (.exponent 5 (.palette 4 5 [67, 70, 73, 78, 84, 100] []) .size) .size)))))))) .size) (.composite (.composite (.prime (.exponent 4 (.palette 3 5 [62, 66, 72, 81, 93, 117, 226] []) .size) (.composite (.prime (.exponent 4 (.palette 4 5 [61, 64, 69, 74, 79, 91, 125] []) .size) .size)))))) .size) (.prime (.exponent 3 (.composite (.composite (.prime (.exponent 4 (.palette 3 5 [61, 65, 71, 79, 91, 113, 212] []) .size) (.composite (.prime (.exponent 4 (.prime (.exponent 5 (.composite (.prime (.palette 3 5 [68, 72, 78, 88, 117] [95269431, 285808293]) (.composite (.composite (.prime (.palette 3 5 [66, 68, 71, 74, 77] [249194709, 747584127]) .size))))) .size) .size) .size) .size))))) .size) (.composite (.composite (.prime (.exponent 3 (.palette 3 5 [56, 59, 62, 66, 69, 73, 81, 98] []) .size) .size))))))))) (.exponent 2 (.composite (.prime (.exponent 3 (.palette 4 5 [41, 43, 46, 48, 50, 53, 56, 60] []) .size) .size)) .size)) (.composite (.prime (.exponent 2 (.composite (.composite (.prime (.exponent 3 (.palette 3 5 [56, 62, 67, 74, 85, 104, 147, 368] []) .size) (.prime (.exponent 3 (.composite (.composite (.prime (.exponent 4 (.composite (.prime (.exponent 5 (.palette 3 5 [63, 69, 76, 85, 103, 175] []) .size) (.prime (.exponent 5 (.composite (.prime (.palette 3 5 [67, 71, 75, 84, 107] [647937167]) .size)) .size) .size))) .size) (.composite (.prime (.exponent 4 (.palette 3 5 [59, 62, 65, 69, 73, 80, 96] []) .size) .size))))) .size) (.composite (.composite (.prime (.exponent 3 (.composite (.prime (.exponent 4 (.palette 3 5 [57, 60, 63, 66, 69, 73, 81] []) .size) .size)) .size) .size))))))) .size) (.composite (.composite (.prime (.exponent 2 (.prime (.exponent 3 (.composite (.composite (.prime (.exponent 4 (.composite (.prime (.exponent 5 (.palette 3 5 [61, 65, 71, 79, 92, 138] []) .size) (.prime (.exponent 5 (.composite (.prime (.palette 3 5 [64, 67, 70, 75, 85] [840705773]) .size)) .size) .size))) .size) (.composite (.prime (.exponent 4 (.palette 3 5 [57, 59, 62, 65, 67, 71, 76] []) .size) .size))))) .size) .size) .size) .size)))))))) (.exponent 1 (.composite (.prime (.palette 3 5 [41, 45, 49, 54, 60, 69, 82, 113, 274] []) (.prime (.exponent 2 (.composite (.prime (.exponent 3 (.composite (.composite (.prime (.exponent 4 (.prime (.exponent 5 (.composite (.composite (.prime (.palette 4 5 [52, 55, 60, 68, 88] [88248273]) .size))) .size) .size) .size) .size))) .size) .size)) .size) .size))) .size)) _ (by decide) (by decide) (by decide)

theorem node4405 : (⟨[⟨3,4,true⟩],15,11⟩ : Box).ClosedBelow (10^21) :=
  sound (cuts := []) (by simp) (.composite (.prime (.exponent 1 (.prime (.exponent 2 (.composite (.prime (.palette 4 5 [79, 92, 110, 137, 186, 304, 776, 11376] []) (.composite (.composite (.prime (.palette 4 5 [77, 88, 102, 122, 159, 240, 511, 4434] []) (.prime (.palette 4 5 [76, 85, 96, 113, 141, 196, 358, 2108] []) .ratio)))))) (.palette 3 5 [50, 55, 60, 67, 76, 89, 114, 178, 598] [])) (.composite (.prime (.exponent 2 (.composite (.composite (.prime (.palette 4 5 [75, 86, 99, 118, 152, 225, 464, 3663] []) (.prime (.palette 4 5 [75, 83, 93, 109, 135, 184, 325, 1741] []) .ratio)))) (.exponent 2 (.composite (.composite (.prime (.palette 4 5 [51, 55, 58, 63, 69, 79, 96, 159] []) (.prime (.palette 4 5 [50, 53, 55, 58, 61, 64, 67, 75] []) .size)))) .size)) .ratio))) (.exponent 1 (.prime (.exponent 2 (.composite (.prime (.exponent 3 (.composite (.composite (.prime (.exponent 4 (.palette 3 5 [61, 69, 78, 92, 118, 188, 669] []) .size) (.prime (.exponent 4 (.composite (.composite (.prime (.exponent 5 (.palette 3 5 [66, 73, 83, 100, 139, 328] []) .size) (.composite (.prime (.exponent 5 (.palette 3 5 [65, 70, 78, 89, 110, 199] []) .size) (.prime (.exponent 5 (.composite (.prime (.palette 3 5 [68, 73, 79, 90, 122] [1748300699, 3869628733]) (.composite (.composite (.prime (.palette 3 5 [67, 69, 72, 75, 80] [3603024961, 115746247]) .size))))) .size) (.composite (.prime (.exponent 5 (.palette 3 5 [63, 66, 68, 70, 72, 73] []) .size) .size)))))))) .size) (.composite (.composite (.prime (.exponent 4 (.palette 3 5 [59, 63, 68, 75, 84, 100, 167] []) .size) (.composite (.prime (.exponent 4 (.palette 3 5 [58, 61, 65, 68, 72, 78, 92] []) .size) .size))))))))) .size) (.composite (.composite (.prime (.exponent 3 (.prime (.exponent 4 (.composite (.composite (.prime (.exponent 5 (.palette 3 5 [63, 69, 78, 93, 124, 260] []) .size) (.composite (.prime (.exponent 5 (.palette 3 5 [62, 67, 74, 82, 98, 158] []) .size) (.prime (.exponent 5 (.composite (.prime (.palette 3 5 [65, 69, 73, 80, 96] [2432642833, 1337607031]) .size)) .size) .size)))))) .size) (.composite (.composite (.prime (.exponent 4 (.palette 3 5 [57, 60, 65, 70, 78, 89, 132] []) .size) (.composite (.prime (.exponent 4 (.palette 3 5 [56, 59, 62, 64, 66, 70, 73] []) .size) .size)))))) .size) (.prime (.exponent 3 (.composite (.composite (.prime (.exponent 4 (.palette 5 5 [57, 60, 64, 69, 76, 86, 124] []) .size) .size))) .size) .size)))))) .size) (.composite (.prime (.exponent 2 (.composite (.composite (.prime (.exponent 3 (.palette 4 5 [53, 57, 61, 67, 75, 87, 112, 215] []) .size) (.prime (.exponent 3 (.composite (.composite (.prime (.exponent 4 (.composite (.prime (.exponent 5 (.palette 4 5 [58, 62, 66, 71, 79, 102] []) .size) .size)) .size) .size))) .size) .size)))) .size) (.composite (.composite (.prime (.exponent 2 (.prime (.exponent 3 .ratio .size) .size) .size) .size)))))) .size)) (.prime (.exponent 1 (.composite (.prime (.exponent 2 (.composite (.composite (.prime (.exponent 3 (.prime (.exponent 4 (.composite (.composite (.prime (.exponent 5 (.palette 4 6 [97, 115, 148, 217, 439, 3277] []) (.exponent 5 (.palette 4 6 [53, 56, 60, 65, 72, 88] []) .size)) (.composite (.prime (.exponent 5 (.palette 4 6 [95, 112, 139, 192, 348, 1988] []) .size) .ratio))))) (.exponent 4 (.palette 4 6 [51, 54, 58, 62, 69, 78, 105] []) .size)) (.composite (.composite (.prime (.exponent 4 (.palette 4 6 [82, 92, 108, 133, 181, 318, 1665] []) .size) .ratio)))) (.exponent 3 (.prime (.exponent 4 (.composite (.composite (.prime (.exponent 5 (.palette 4 6 [55, 58, 63, 70, 81, 113] []) .size) (.composite (.prime (.exponent 5 (.palette 4 6 [54, 57, 60, 62, 64, 68] [2655041573]) .size) .size))))) .size) .size) .size)) .ratio))) (.exponent 2 (.composite (.composite (.prime (.exponent 3 (.prime (.exponent 4 (.composite (.composite (.prime (.exponent 5 (.palette 4 6 [57, 61, 67, 76, 91, 142] []) .size) (.composite (.prime (.exponent 5 (.prime (.palette 4 6 [59, 63, 67, 72, 86] [1605860453]) .size) .size) .size))))) .size) (.composite (.composite (.prime (.exponent 4 (.palette 4 6 [52, 55, 57, 60, 63, 66, 72] []) .size) .size)))) .size) (.prime (.exponent 3 (.composite (.composite (.prime (.exponent 4 .ratio .size) .size))) .size) .size)))) .size)) .ratio)) (.exponent 1 (.composite (.prime (.exponent 2 (.composite (.composite (.prime (.exponent 3 (.palette 4 6 [51, 55, 59, 64, 70, 81, 100, 172] []) .size) (.prime (.exponent 3 (.composite (.composite (.prime (.exponent 4 (.palette 4 6 [53, 56, 59, 62, 66, 70, 82] []) .size) .size))) .size) .size)))) .size) .size)) .size)) .ratio))) _ (by decide) (by decide) (by decide)

theorem node4407 (cut4406 : (⟨[⟨3,4,true⟩,⟨7,1,false⟩],9,10⟩ : Box).ClosedBelow (10^21)) : (⟨[⟨3,4,true⟩],7,11⟩ : Box).ClosedBelow (10^21) :=
  sound (cuts := [(⟨[⟨3,4,true⟩,⟨7,1,false⟩],9,10⟩ : Box),(⟨[⟨3,4,true⟩,⟨13,1,true⟩,⟨17,1,false⟩],19,9⟩ : Box),(⟨[⟨3,4,true⟩,⟨13,1,true⟩,⟨19,1,true⟩],21,9⟩ : Box),(⟨[⟨3,4,true⟩,⟨13,1,true⟩,⟨23,1,false⟩],25,9⟩ : Box),(⟨[⟨3,4,true⟩,⟨13,2,false⟩],15,10⟩ : Box),(⟨[⟨3,4,true⟩],15,11⟩ : Box)]) (List.forall_mem_cons.mpr ⟨cut4406,(List.forall_mem_cons.mpr ⟨node4403,(List.forall_mem_cons.mpr ⟨node4401,(List.forall_mem_cons.mpr ⟨node4402,(List.forall_mem_cons.mpr ⟨node4404,(List.forall_mem_cons.mpr ⟨node4405,(by simp)⟩)⟩)⟩)⟩)⟩)⟩) (.prime (.cut 0) (.composite (.prime (.exponent 1 (.prime (.palette 3 5 [76, 91, 115, 150, 209, 337, 704, 2919, 198168] []) (.composite (.prime (.palette 3 5 [73, 87, 106, 131, 175, 259, 480, 1605, 54812] []) (.prime (.palette 3 5 [73, 84, 98, 119, 150, 208, 352, 965, 17581] []) (.composite (.prime (.palette 3 5 [71, 80, 91, 106, 129, 169, 260, 577, 5661] []) (.composite (.composite (.prime (.palette 3 5 [69, 77, 85, 96, 113, 142, 197, 360, 2134] []) (.prime (.exponent 2 (.composite (.composite (.prime (.exponent 3 (.composite (.prime (.exponent 4 (.palette 3 5 [81, 90, 103, 122, 155, 248, 924] []) .size) .ratio)) .size) .ratio))) .size) .ratio)))))))))) (.exponent 1 (.prime (.palette 3 5 [58, 68, 81, 100, 129, 185, 316, 880, 18015] []) (.composite (.prime (.palette 3 5 [56, 64, 75, 88, 108, 142, 215, 483, 4982] []) (.prime (.palette 3 5 [55, 62, 69, 79, 93, 114, 158, 291, 1598] []) (.composite (.prime (.palette 3 5 [54, 59, 65, 71, 79, 93, 117, 174, 514] []) (.composite (.composite (.prime (.palette 3 5 [53, 57, 60, 64, 70, 78, 88, 108, 194] []) (.prime (.palette 3 5 [52, 55, 57, 60, 63, 67, 70, 75, 84] []) .size)))))))))) (.exponent 1 (.prime (.palette 3 5 [44, 50, 58, 67, 80, 101, 142, 265, 1637] []) (.composite (.prime (.palette 3 5 [43, 48, 53, 59, 67, 78, 97, 145, 452] []) (.prime (.palette 3 5 [42, 46, 49, 53, 57, 62, 71, 87, 145] []) .size)))) (.exponent 1 (.prime (.palette 3 5 [34, 37, 41, 45, 49, 55, 64, 80, 148] []) .size) .size)))) (.prime (.exponent 1 (.composite (.prime (.cut 1) (.prime (.exponent 2 (.cut 2) (.exponent 2 (.composite (.prime (.exponent 3 (.composite (.composite (.prime (.exponent 4 (.palette 4 5 [63, 70, 80, 95, 124, 203, 782] []) .size) (.prime (.exponent 4 (.composite (.composite (.prime (.exponent 5 (.palette 3 5 [68, 75, 86, 106, 150, 384] []) .size) (.composite (.prime (.exponent 5 (.palette 4 5 [66, 73, 81, 94, 119, 233] []) .size) (.prime (.exponent 5 (.composite (.prime (.exponent 6 (.palette 3 5 [71, 76, 83, 97, 142] [18764686085]) .size) (.composite (.composite (.prime (.palette 3 5 [69, 72, 76, 81, 94] [1096430389, 865976735]) .size))))) .size) (.composite (.prime (.exponent 5 (.palette 4 5 [65, 68, 70, 74, 78, 86] []) .size) .size)))))))) .size) (.composite (.composite (.prime (.exponent 4 (.palette 3 5 [60, 64, 70, 78, 88, 109, 195] []) .size) (.composite (.prime (.exponent 4 (.palette 4 5 [59, 63, 67, 71, 76, 85, 108] []) .size) .size))))))))) .size) (.composite (.composite (.prime (.exponent 3 (.prime (.exponent 4 (.composite (.composite (.prime (.exponent 5 (.palette 3 5 [65, 71, 81, 98, 134, 305] []) .size) (.composite (.prime (.exponent 5 (.palette 4 5 [64, 69, 77, 87, 106, 185] []) .size) (.prime (.exponent 5 (.composite (.prime (.exponent 6 (.palette 3 5 [67, 72, 77, 87, 113] [16386463439]) .size) (.composite (.composite (.prime (.palette 4 5 [66, 68, 70, 72, 74] [1433630047]) .size))))) .size) .size)))))) .size) (.composite (.composite (.prime (.exponent 4 (.palette 3 5 [58, 62, 67, 73, 82, 97, 155] []) .size) (.composite (.prime (.exponent 4 (.palette 4 5 [58, 60, 64, 67, 70, 75, 85] []) .size) .size)))))) .size) (.prime (.exponent 3 (.composite (.composite (.prime (.exponent 4 (.palette 3 5 [58, 61, 66, 72, 80, 94, 145] []) .size) (.composite (.prime (.exponent 4 (.prime (.exponent 5 (.composite (.prime (.palette 3 5 [63, 66, 68, 73, 80] [1826807401, 1239621947]) .size)) .size) .size) .size) .size))))) .size) .size)))))) .size)) (.composite (.prime (.cut 3) (.composite (.composite (.prime (.exponent 2 (.prime (.exponent 3 (.composite (.composite (.prime (.exponent 4 (.composite (.prime (.exponent 5 (.prime (.exponent 6 (.composite (.prime (.palette 4 5 [136, 186, 331, 1806] [797116129]) (.composite (.composite (.prime (.palette 4 5 [132, 173, 291, 1267] [4896643571]) .ratio))))) .size) (.composite (.prime (.exponent 6 (.palette 4 5 [108, 129, 167, 278, 1159] []) .size) .ratio))) .size) (.prime (.exponent 5 (.composite (.prime (.exponent 6 (.composite (.composite (.prime (.palette 4 5 [127, 165, 272, 1105] [3558024453]) .ratio))) .size) .ratio)) .size) .ratio))) .size) .ratio))) .size) .ratio) .size) .ratio)))))))) (.cut 4)) (.cut 5))))) _ (by decide) (by decide) (by decide)
end RankTwelveCertificate

theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H4_R1_H3_R1_H2_R1_H2_R1_H4_R1.H1 := by
  intro cut4406
  apply (RankTwelveExport.closed_iff ([(3,4,true)],7,11)).mpr
  exact RankTwelveCertificate.node4407 ((RankTwelveExport.closed_iff ([(3,4,true),(7,1,false)],9,10)).mp cut4406)
