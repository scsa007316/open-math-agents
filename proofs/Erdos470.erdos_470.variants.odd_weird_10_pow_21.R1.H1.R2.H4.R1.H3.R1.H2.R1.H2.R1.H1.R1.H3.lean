import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1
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

theorem node2638 : (⟨[⟨3,1,true⟩,⟨5,2,true⟩,⟨7,1,true⟩,⟨37,1,true⟩],43,8⟩ : Box).ClosedBelow (10^21) :=
  sound (cuts := []) (by simp) (.prime (.exponent 4 (.composite (.prime .primitive (.composite (.composite (.prime .primitive (.composite (.composite (.prime .primitive (.prime .primitive (.composite (.composite (.prime .primitive (.composite (.prime .primitive (.prime .primitive (.composite (.composite (.prime .primitive (.composite (.prime .primitive (.composite (.composite (.prime .primitive (.composite (.composite (.composite (.prime .primitive (.composite (.prime .primitive (.prime .primitive (.composite (.prime .primitive (.prime .primitive (.composite (.prime .primitive (.composite (.composite (.composite (.composite (.composite (.composite (.prime .primitive .size)))))))))))))))))))))))))))))))))))))))))) (.exponent 4 (.palette 3 2 [83, 91, 102, 117, 145, 215, 652] []) .size)) (.composite (.prime (.exponent 4 (.palette 3 2 [140, 165, 203, 275, 440, 1098, 16535] []) (.exponent 4 (.palette 3 2 [81, 87, 94, 105, 122, 160, 351] []) .size)) (.composite (.composite (.prime (.exponent 4 (.palette 3 2 [138, 159, 193, 251, 384, 881, 9837] []) (.exponent 4 (.composite (.composite (.prime .primitive (.prime .primitive .size)))) .size)) (.composite (.composite (.prime (.exponent 4 (.palette 3 2 [136, 155, 184, 234, 345, 722, 6281] []) (.exponent 4 (.prime .primitive .size) .size)) (.prime (.exponent 4 (.composite (.composite (.prime .primitive (.composite (.prime .primitive (.prime (.exponent 5 (.palette 3 2 [150, 171, 204, 270, 451, 2022] []) .size) (.composite (.composite (.prime (.exponent 5 (.palette 3 2 [148, 166, 195, 246, 384, 1433] []) .size) (.composite (.prime (.exponent 5 (.palette 3 2 [147, 162, 185, 226, 336, 1058] []) .size) (.composite (.composite (.prime (.exponent 5 (.palette 3 2 [145, 157, 176, 211, 296, 805] []) .size) (.composite (.composite (.composite (.prime (.exponent 5 (.composite (.prime .primitive (.prime .primitive (.composite (.prime .primitive (.prime .primitive (.composite (.prime .primitive (.composite (.composite (.composite (.composite (.composite (.composite (.prime .primitive .size))))))))))))))) .size) (.composite (.prime (.exponent 5 (.palette 3 2 [142, 151, 165, 190, 248, 484] []) .size) (.prime (.exponent 5 (.composite (.prime .primitive (.prime .primitive (.composite (.prime .primitive (.composite (.composite (.composite (.composite (.composite (.composite (.prime .primitive .size)))))))))))) .size) (.composite (.prime (.exponent 5 (.palette 3 2 [141, 148, 159, 171, 196, 280] []) .size) (.prime (.exponent 5 (.palette 3 2 [140, 146, 152, 160, 173, 216] []) .size) (.composite (.prime (.exponent 5 (.palette 3 2 [139, 142, 145, 148, 153, 158] []) .size) .size)))))))))))))))))))))))))) .size) (.composite (.composite (.prime (.exponent 4 (.composite (.prime (.exponent 5 (.palette 3 2 [148, 171, 208, 282, 504, 2618] []) .size) (.prime (.exponent 5 (.palette 3 2 [148, 167, 200, 262, 431, 1840] []) .size) (.composite (.composite (.prime (.exponent 5 (.palette 3 2 [146, 163, 190, 238, 366, 1304] []) .size) (.composite (.prime (.exponent 5 (.palette 3 2 [144, 159, 180, 219, 321, 963] []) .size) (.composite (.composite (.prime (.exponent 5 (.palette 3 2 [143, 154, 172, 204, 282, 733] []) .size) (.composite (.composite (.composite (.prime (.exponent 5 (.composite (.prime .primitive (.prime .primitive (.composite (.prime .primitive (.prime .primitive (.composite (.prime .primitive (.composite (.composite (.composite (.composite (.composite (.composite (.prime .primitive .size))))))))))))))) .size) (.composite (.prime (.exponent 5 (.palette 3 2 [140, 149, 162, 185, 236, 441] []) .size) (.prime (.exponent 5 (.composite (.prime .primitive (.prime .primitive (.composite (.prime .primitive (.composite (.composite (.composite (.composite (.composite (.composite (.prime .primitive .size)))))))))))) .size) (.composite (.prime (.exponent 5 (.palette 3 2 [138, 145, 155, 166, 187, 255] []) .size) (.prime (.exponent 5 (.palette 3 2 [138, 144, 148, 155, 165, 196] []) .size) .size))))))))))))))))))))) .size) (.composite (.prime (.exponent 4 (.palette 3 2 [132, 146, 165, 197, 257, 418, 1737] []) .size) (.prime (.exponent 4 (.palette 3 2 [132, 144, 160, 186, 231, 351, 1197] []) .size) (.composite (.composite (.prime (.exponent 4 (.palette 3 2 [130, 140, 154, 173, 208, 295, 817] []) .size) (.composite (.prime (.exponent 4 (.palette 3 2 [129, 138, 148, 163, 190, 254, 592] []) .size) (.composite (.composite (.prime (.exponent 4 (.palette 3 2 [128, 134, 142, 154, 174, 221, 434] []) .size) (.composite (.composite (.composite (.prime (.exponent 4 (.composite (.prime (.exponent 5 (.palette 3 2 [131, 138, 147, 163, 196, 304] []) .size) (.prime (.exponent 5 (.composite (.prime (.exponent 6 (.palette 3 2 [136, 144, 157, 175, 234] []) .size) (.prime (.exponent 6 (.palette 3 2 [136, 143, 148, 158, 183] []) .size) .size))) .size) (.composite (.prime (.exponent 5 (.palette 3 2 [130, 135, 141, 146, 155, 176] []) .size) .size))))) .size) (.composite (.prime (.exponent 4 (.palette 3 2 [126, 130, 135, 143, 155, 171, 225] []) .size) (.prime (.exponent 4 (.composite (.prime (.exponent 5 (.palette 3 2 [129, 133, 139, 144, 150, 166] []) .size) .size)) .size) .size))))))))))))))))))))))))))))))) _ (by decide) (by decide) (by decide)

theorem node2639 : (⟨[⟨3,1,true⟩,⟨5,2,true⟩,⟨7,1,true⟩,⟨43,1,true⟩],63,8⟩ : Box).ClosedBelow (10^21) :=
  sound (cuts := []) (by simp) (.composite (.composite (.prime (.exponent 4 (.composite (.prime (.exponent 5 (.palette 3 2 [145, 166, 200, 268, 467, 2253] []) .size) (.prime (.exponent 5 (.composite (.composite (.prime .primitive (.composite (.prime .primitive (.composite (.composite (.prime .primitive (.composite (.composite (.composite (.prime .primitive (.composite (.prime .primitive (.prime .primitive (.composite (.prime .primitive (.prime .primitive (.composite (.prime .primitive (.composite (.composite (.composite (.composite (.composite (.composite (.prime .primitive (.composite (.prime .primitive .size))))))))))))))))))))))))))))) .size) (.composite (.composite (.prime (.exponent 5 (.palette 3 2 [142, 158, 183, 226, 340, 1122] []) .size) (.composite (.prime (.exponent 5 (.palette 3 2 [141, 155, 174, 209, 297, 828] []) .size) (.composite (.composite (.prime (.exponent 5 (.palette 3 2 [139, 150, 165, 194, 262, 631] []) .size) (.composite (.composite (.composite (.prime (.exponent 5 (.composite (.prime .primitive (.prime .primitive (.composite (.prime .primitive (.prime .primitive (.composite (.prime .primitive .size)))))))) .size) (.composite (.prime (.exponent 5 (.palette 3 2 [136, 144, 156, 175, 219, 379] []) .size) (.prime (.exponent 5 (.composite (.prime (.exponent 6 (.palette 3 2 [143, 153, 169, 195, 292] []) .size) (.prime (.exponent 6 (.palette 3 2 [142, 151, 160, 176, 228] []) .size) (.composite (.prime (.exponent 6 (.palette 3 2 [141, 145, 150, 157, 179] []) .size) .size))))) .size) (.composite (.prime (.exponent 5 (.palette 3 2 [135, 141, 149, 158, 173, 220] []) .size) (.prime (.exponent 5 (.palette 3 2 [135, 139, 143, 147, 153, 169] []) .size) .size))))))))))))))))))))) .size) (.composite (.prime (.exponent 4 (.palette 3 2 [129, 142, 161, 190, 244, 388, 1494] []) .size) (.prime (.exponent 4 (.composite (.composite (.prime (.exponent 5 (.palette 3 2 [140, 156, 179, 220, 325, 1030] []) .size) (.composite (.prime (.exponent 5 (.palette 3 2 [139, 152, 170, 203, 285, 760] []) .size) (.composite (.composite (.prime (.exponent 5 (.palette 3 2 [137, 147, 162, 189, 251, 579] []) .size) (.composite (.composite (.composite (.prime (.exponent 5 (.composite (.prime (.exponent 6 (.palette 3 2 [144, 156, 177, 227, 456] []) .size) (.prime (.exponent 6 (.composite (.prime .primitive (.prime .primitive (.composite (.prime .primitive (.composite (.composite (.composite (.composite (.composite (.composite (.prime .primitive (.composite (.prime .primitive .size)))))))))))))) .size) (.composite (.prime (.exponent 6 (.palette 3 2 [142, 152, 168, 193, 285] []) .size) (.prime (.exponent 6 (.palette 3 2 [141, 150, 158, 174, 222] []) .size) (.composite (.prime (.exponent 6 (.palette 3 2 [140, 144, 149, 155, 174] []) .size) .size)))))))) .size) (.composite (.prime (.exponent 5 (.palette 3 2 [134, 142, 152, 171, 210, 348] []) .size) (.prime (.exponent 5 (.composite (.prime (.exponent 6 (.palette 3 2 [140, 149, 164, 187, 268] []) .size) (.prime (.exponent 6 (.palette 3 2 [140, 147, 155, 169, 209] []) .size) (.composite (.prime (.exponent 6 (.palette 3 2 [139, 142, 146, 151, 164] []) .size) .size))))) .size) (.composite (.prime (.exponent 5 (.palette 3 2 [133, 139, 146, 153, 166, 202] []) .size) (.prime (.exponent 5 (.palette 3 2 [133, 137, 140, 143, 147, 155] []) .size) .size)))))))))))))))))) .size) (.composite (.composite (.prime (.exponent 4 (.palette 3 2 [127, 137, 149, 167, 197, 274, 703] []) .size) (.composite (.prime (.exponent 4 (.palette 3 2 [127, 134, 143, 157, 181, 235, 509] []) .size) (.composite (.composite (.prime (.exponent 4 (.palette 3 2 [125, 131, 138, 149, 166, 205, 374] []) .size) (.composite (.composite (.composite (.prime (.exponent 4 (.composite (.prime (.exponent 5 (.palette 3 2 [128, 134, 142, 155, 182, 262] []) .size) (.prime (.exponent 5 (.composite (.prime (.exponent 6 (.palette 3 2 [132, 139, 149, 162, 202] []) .size) (.prime (.exponent 6 (.palette 3 2 [132, 137, 141, 147, 157] []) .size) .size))) .size) (.composite (.prime (.exponent 5 (.palette 3 2 [127, 131, 136, 139, 144, 152] []) .size) .size))))) .size) (.composite (.prime (.exponent 4 (.palette 3 2 [123, 127, 131, 138, 147, 159, 194] []) .size) (.prime (.exponent 4 (.composite (.prime (.exponent 5 (.palette 3 2 [126, 129, 134, 136, 140, 143] []) .size) .size)) .size) .size))))))))))))))))))))) _ (by decide) (by decide) (by decide)

theorem node2640 : (⟨[⟨3,1,true⟩,⟨5,2,true⟩,⟨7,1,true⟩,⟨61,1,false⟩],63,8⟩ : Box).ClosedBelow (10^21) :=
  sound (cuts := []) (by simp) (.exponent 3 (.composite (.composite (.prime (.exponent 4 (.composite (.prime (.exponent 5 (.palette 3 2 [136, 155, 183, 239, 392, 1588] []) .size) (.prime (.exponent 5 (.composite (.composite (.prime .primitive (.composite (.prime (.exponent 6 (.palette 3 2 [150, 171, 207, 297, 856] []) .size) (.composite (.composite (.prime (.exponent 6 (.palette 3 2 [148, 164, 194, 266, 664] []) .size) (.composite (.composite (.composite (.prime (.exponent 6 (.composite (.prime .primitive (.prime .primitive (.composite (.prime .primitive (.prime .primitive (.composite (.prime .primitive (.composite (.composite (.composite (.composite (.composite (.composite (.prime .primitive (.composite (.prime .primitive .size))))))))))))))))) .size) (.composite (.prime (.exponent 6 (.palette 3 2 [144, 157, 179, 229, 465] []) .size) (.prime (.exponent 6 (.composite (.prime .primitive (.prime .primitive (.composite (.prime .primitive (.composite (.composite (.composite (.composite (.composite (.composite (.prime .primitive (.composite (.prime .primitive .size)))))))))))))) .size) (.composite (.prime (.exponent 6 (.palette 3 2 [142, 152, 169, 195, 291] []) .size) (.prime (.exponent 6 (.palette 3 2 [142, 150, 159, 176, 227] []) .size) (.composite (.prime (.exponent 6 (.palette 3 2 [141, 145, 150, 157, 178] []) .size) .size)))))))))))))))))))) .size) (.composite (.composite (.prime (.exponent 5 (.palette 3 2 [134, 148, 168, 201, 285, 791] []) .size) (.composite (.prime (.exponent 5 (.palette 3 2 [133, 144, 159, 186, 250, 584] []) .size) (.composite (.composite (.prime (.exponent 5 (.palette 3 2 [131, 140, 152, 173, 220, 444] []) .size) (.composite (.composite (.composite (.prime (.exponent 5 (.composite (.prime (.exponent 6 (.palette 3 2 [136, 146, 162, 198, 350] []) .size) (.prime (.exponent 6 (.composite (.prime .primitive (.prime .primitive (.composite (.prime .primitive .size))))) .size) (.composite (.prime (.exponent 6 (.palette 3 2 [135, 142, 153, 169, 219] []) .size) (.prime (.exponent 6 (.palette 3 2 [134, 140, 145, 153, 171] []) .size) .size)))))) .size) (.composite (.prime (.exponent 5 (.palette 3 2 [129, 134, 143, 156, 184, 267] []) .size) (.prime (.exponent 5 (.composite (.prime (.exponent 6 (.palette 3 2 [133, 140, 150, 164, 206] []) .size) (.prime (.exponent 6 (.palette 3 2 [132, 138, 142, 148, 161] []) .size) .size))) .size) (.composite (.prime (.exponent 5 (.palette 3 2 [127, 131, 137, 140, 145, 155] []) .size) .size)))))))))))))))))))) .size) (.composite (.prime (.exponent 4 (.palette 3 2 [123, 134, 150, 174, 217, 326, 1053] []) .size) (.prime (.exponent 4 (.composite (.composite (.prime (.exponent 5 (.palette 3 2 [132, 145, 164, 196, 273, 726] []) .size) (.composite (.prime (.exponent 5 (.palette 3 2 [131, 142, 156, 180, 239, 536] []) .size) (.composite (.composite (.prime (.exponent 5 (.palette 3 2 [129, 137, 148, 168, 210, 408] []) .size) (.composite (.composite (.composite (.prime (.exponent 5 (.composite (.prime (.exponent 6 (.palette 3 2 [134, 143, 158, 190, 321] []) .size) (.prime (.exponent 6 (.composite (.prime .primitive (.prime .primitive (.composite (.prime .primitive .size))))) .size) (.composite (.prime (.exponent 6 (.palette 3 2 [132, 139, 149, 162, 201] []) .size) (.prime (.exponent 6 (.palette 3 2 [132, 137, 141, 146, 157] []) .size) .size)))))) .size) (.composite (.prime (.exponent 5 (.palette 3 2 [127, 132, 140, 152, 176, 245] []) .size) (.prime (.exponent 5 (.composite (.prime (.exponent 6 (.palette 3 2 [131, 137, 146, 157, 189] []) .size) (.prime (.exponent 6 (.palette 3 2 [130, 135, 138, 142, 147] []) .size) .size))) .size) (.composite (.prime (.exponent 5 (.palette 3 2 [125, 129, 134, 136, 139, 142] []) .size) .size))))))))))))))))) .size) (.composite (.composite (.prime (.exponent 4 (.palette 3 2 [121, 129, 139, 153, 176, 230, 495] []) .size) (.composite (.prime (.exponent 4 (.palette 3 2 [120, 127, 134, 144, 161, 197, 359] []) .size) (.composite (.composite (.prime (.exponent 4 (.palette 3 2 [119, 123, 129, 136, 148, 172, 263] []) .size) (.composite (.composite (.composite (.prime (.exponent 4 (.composite (.prime (.exponent 5 (.palette 3 2 [121, 125, 130, 138, 153, 184] []) .size) (.prime (.exponent 5 (.composite (.prime (.exponent 6 (.palette 3 2 [123, 127, 133, 136, 142] []) .size) .size)) .size) .size))) .size) .size)))))))))))))))))) .size) _ (by decide) (by decide) (by decide)

theorem node2641 : (⟨[⟨3,1,true⟩,⟨5,2,true⟩,⟨7,1,true⟩,⟨43,1,false⟩],45,8⟩ : Box).ClosedBelow (10^21) :=
  sound (cuts := [(⟨[⟨3,1,true⟩,⟨5,2,true⟩,⟨7,1,true⟩,⟨43,1,true⟩],63,8⟩ : Box)]) (List.forall_mem_cons.mpr ⟨node2639,(by simp)⟩) (.exponent 3 (.composite (.prime (.exponent 4 (.palette 3 2 [137, 161, 197, 265, 419, 1019, 14228] []) (.exponent 4 (.composite (.composite (.prime .primitive (.composite (.composite (.prime .primitive (.prime .primitive (.composite (.composite (.prime .primitive .size)))))))))) .size)) (.composite (.composite (.prime (.exponent 4 (.palette 3 2 [135, 155, 187, 242, 365, 817, 8465] []) (.exponent 4 (.composite (.composite (.prime .primitive (.prime .primitive .size)))) .size)) (.composite (.composite (.prime (.exponent 4 (.palette 3 2 [133, 151, 178, 225, 328, 669, 5405] []) (.exponent 4 (.prime (.exponent 5 (.composite (.composite (.prime .primitive .size))) .size) .size) .size)) (.prime (.exponent 4 (.composite (.composite (.prime (.exponent 5 (.composite (.prime .primitive (.prime .primitive (.composite (.composite (.prime .primitive (.composite (.prime .primitive (.composite (.composite (.prime .primitive (.composite (.composite (.composite (.prime .primitive (.composite (.prime .primitive (.prime .primitive (.composite (.prime .primitive (.prime .primitive (.composite (.prime .primitive (.composite (.composite (.composite (.composite (.composite (.composite (.prime .primitive (.composite (.prime .primitive .size)))))))))))))))))))))))))))))))) .size) (.composite (.prime (.exponent 5 (.palette 3 2 [147, 169, 205, 277, 489, 2475] []) .size) (.prime (.exponent 5 (.composite (.composite (.prime .primitive (.composite (.prime .primitive (.composite (.composite (.prime .primitive (.composite (.composite (.composite (.prime .primitive (.composite (.prime .primitive (.prime .primitive (.composite (.prime .primitive (.prime .primitive (.composite (.prime .primitive (.composite (.composite (.composite (.composite (.composite (.composite (.prime .primitive (.composite (.prime .primitive .size))))))))))))))))))))))))))))) .size) (.composite (.composite (.prime (.exponent 5 (.palette 3 2 [144, 161, 187, 234, 356, 1233] []) .size) (.composite (.prime (.exponent 5 (.palette 3 2 [143, 157, 178, 215, 312, 910] []) .size) (.composite (.composite (.prime (.exponent 5 (.palette 3 2 [141, 153, 169, 200, 274, 693] []) .size) (.composite (.composite (.composite (.prime (.exponent 5 (.composite (.prime .primitive (.prime .primitive (.composite (.prime .primitive (.prime .primitive (.composite (.prime .primitive (.composite (.composite (.composite (.composite (.composite (.composite (.prime .primitive .size))))))))))))))) .size) (.composite (.prime (.exponent 5 (.palette 3 2 [138, 147, 159, 181, 230, 417] []) .size) (.prime (.exponent 5 (.composite (.prime .primitive (.prime .primitive (.composite (.prime .primitive .size))))) .size) (.composite (.prime (.exponent 5 (.palette 3 2 [137, 144, 153, 163, 181, 241] []) .size) (.prime (.exponent 5 (.palette 3 2 [137, 142, 146, 152, 160, 186] []) .size) .size)))))))))))))))))))))))) .size) (.cut 0)))))))))) (.exponent 3 (.palette 3 2 [75, 80, 86, 93, 103, 119, 155, 330] []) .size)) _ (by decide) (by decide) (by decide)

theorem node2642 : (⟨[⟨3,1,true⟩,⟨5,2,true⟩,⟨7,1,true⟩],21,9⟩ : Box).ClosedBelow (10^21) :=
  sound (cuts := [(⟨[⟨3,1,true⟩,⟨5,2,true⟩,⟨7,1,true⟩,⟨37,1,true⟩],43,8⟩ : Box),(⟨[⟨3,1,true⟩,⟨5,2,true⟩,⟨7,1,true⟩,⟨43,1,false⟩],45,8⟩ : Box),(⟨[⟨3,1,true⟩,⟨5,2,true⟩,⟨7,1,true⟩,⟨61,1,false⟩],63,8⟩ : Box)]) (List.forall_mem_cons.mpr ⟨node2638,(List.forall_mem_cons.mpr ⟨node2641,(List.forall_mem_cons.mpr ⟨node2640,(by simp)⟩)⟩)⟩) (.composite (.prime (.exponent 3 (.palette 3 2 [130, 161, 212, 301, 496, 1121, 5481, 566924] []) (.exponent 3 (.composite (.composite (.prime .primitive (.prime .primitive (.composite (.composite (.prime .primitive (.composite (.prime .primitive (.prime .primitive (.composite (.prime .primitive (.composite (.composite (.prime .primitive (.composite (.composite (.prime .primitive (.prime .primitive (.composite (.composite (.prime .primitive (.composite (.prime .primitive .size)))))))))))))))))))))))) (.exponent 3 (.palette 3 2 [59, 65, 74, 86, 103, 138, 238, 1071] []) .size))) (.composite (.composite (.prime (.exponent 3 (.palette 3 2 [126, 154, 196, 268, 424, 884, 3610, 221004] []) (.exponent 3 (.prime .primitive (.composite (.composite (.prime .primitive (.composite (.prime .primitive (.prime .primitive (.composite (.prime (.exponent 4 (.palette 3 2 [90, 98, 109, 126, 155, 230, 727] []) .size) (.composite (.composite (.prime (.exponent 4 (.palette 3 2 [88, 94, 103, 115, 135, 184, 432] []) .size) (.composite (.composite (.prime (.exponent 4 (.palette 3 2 [87, 92, 98, 107, 121, 151, 276] []) .size) (.prime (.exponent 4 (.composite (.composite (.prime .primitive (.composite (.prime .primitive .size))))) .size) (.composite (.composite (.prime (.palette 3 2 [85, 88, 91, 95, 99, 105, 115] []) .size))))))))))))))))))) (.exponent 3 (.palette 3 2 [54, 59, 63, 69, 78, 93, 124, 262] []) .size))) (.prime (.palette 3 2 [125, 149, 185, 248, 376, 723, 2531, 105067] []) (.composite (.composite (.prime (.exponent 3 (.composite (.prime (.exponent 4 (.palette 3 2 [143, 175, 228, 329, 583, 1804, 48613] []) (.exponent 4 (.prime .primitive (.composite (.prime .primitive (.composite (.composite (.prime .primitive (.composite (.composite (.prime .primitive (.prime .primitive (.composite (.composite (.prime .primitive (.composite (.prime .primitive .size))))))))))))))) .size)) (.cut 0))) (.exponent 3 (.palette 3 2 [78, 85, 96, 110, 133, 175, 296, 1313] []) .size)) (.composite (.prime (.exponent 3 (.palette 3 2 [121, 140, 168, 212, 292, 493, 1341, 25333] []) (.exponent 3 (.prime (.exponent 4 (.composite (.prime .primitive (.composite (.composite (.prime .primitive (.composite (.composite (.prime .primitive (.prime .primitive (.composite (.composite (.prime .primitive .size)))))))))))) .size) (.composite (.prime (.exponent 4 (.palette 3 2 [81, 87, 94, 106, 123, 163, 363] []) .size) (.composite (.composite (.prime (.exponent 4 (.palette 3 2 [80, 84, 90, 97, 107, 130, 216] []) .size) (.composite (.composite (.prime (.exponent 4 (.palette 3 2 [79, 82, 85, 90, 96, 107, 138] []) .size) .size))))))))) .size)) (.prime (.cut 1) (.composite (.prime (.exponent 3 (.palette 3 2 [119, 133, 153, 184, 237, 354, 782, 7744] []) (.exponent 3 (.composite (.composite (.prime (.exponent 4 (.palette 3 2 [77, 80, 85, 90, 98, 114, 164] []) .size) (.composite (.composite (.prime (.exponent 4 (.palette 3 2 [75, 78, 81, 84, 88, 93, 105] []) .size) .size)))))) .size)) (.composite (.composite (.prime (.exponent 3 (.palette 3 2 [117, 129, 146, 171, 214, 306, 603, 4385] []) .size) (.composite (.composite (.prime (.exponent 3 (.palette 3 2 [115, 126, 141, 161, 197, 268, 482, 2611] []) .size) (.prime (.cut 2) (.composite (.composite (.prime (.exponent 3 (.composite (.prime (.exponent 4 (.palette 3 2 [121, 132, 147, 170, 211, 311, 959] []) .size) (.prime (.exponent 4 (.composite (.composite (.prime (.exponent 5 (.palette 3 2 [130, 142, 160, 190, 260, 661] []) .size) (.composite (.prime (.exponent 5 (.palette 3 2 [129, 139, 152, 175, 228, 488] []) .size) (.composite (.composite (.prime (.exponent 5 (.palette 3 2 [127, 135, 145, 163, 201, 371] []) .size) (.composite (.composite (.composite (.prime (.exponent 5 (.composite (.prime (.exponent 6 (.palette 3 2 [131, 140, 153, 181, 292] []) .size) (.prime (.exponent 6 (.composite (.prime .primitive (.prime .primitive (.composite (.prime .primitive .size))))) .size) (.composite (.prime (.exponent 6 (.palette 3 2 [130, 136, 144, 154, 183] []) .size) (.prime (.exponent 6 (.palette 3 2 [129, 134, 136, 139, 143] []) .size) .size)))))) .size) (.composite (.prime (.exponent 5 (.palette 3 2 [125, 130, 136, 147, 168, 223] []) .size) (.prime (.exponent 5 (.composite (.prime (.exponent 6 (.palette 3 2 [128, 134, 142, 150, 172] []) .size) .size)) .size) .size))))))))))))))) .size) (.composite (.composite (.prime (.exponent 4 (.palette 3 2 [120, 127, 137, 149, 170, 219, 451] []) .size) (.composite (.prime (.exponent 4 (.palette 3 2 [119, 125, 131, 140, 156, 188, 327] []) .size) (.composite (.composite (.prime (.exponent 4 (.palette 3 2 [118, 121, 126, 133, 143, 164, 240] []) .size) (.composite (.composite (.composite (.prime (.exponent 4 (.composite (.prime (.exponent 5 (.palette 3 2 [119, 123, 127, 134, 146, 168] []) .size) .size)) .size) .size))))))))))))))) .size) (.composite (.prime (.exponent 3 (.palette 3 2 [113, 120, 129, 141, 158, 186, 253, 624] []) .size) (.prime (.exponent 3 (.composite (.composite (.prime (.exponent 4 (.palette 3 2 [118, 125, 134, 146, 165, 210, 414] []) .size) (.composite (.prime (.exponent 4 (.palette 3 2 [117, 123, 129, 137, 151, 180, 300] []) .size) (.composite (.composite (.prime (.exponent 4 (.palette 3 2 [116, 120, 124, 130, 139, 157, 220] []) .size) (.composite (.composite (.composite (.prime (.exponent 4 (.composite (.prime (.exponent 5 (.palette 3 2 [117, 120, 124, 130, 140, 154] []) .size) .size)) .size) .size)))))))))))) .size) (.composite (.composite (.prime (.exponent 3 (.palette 3 2 [111, 116, 121, 127, 135, 147, 173, 277] []) .size) (.composite (.prime (.exponent 3 (.palette 3 2 [110, 114, 117, 121, 126, 133, 148, 193] []) .size) .size)))))))))))))))))))))))))))))))) _ (by decide) (by decide) (by decide)

theorem node2643 : (⟨[⟨3,1,true⟩,⟨5,2,true⟩,⟨11,2,true⟩],25,9⟩ : Box).ClosedBelow (10^21) :=
  sound (cuts := []) (by simp) (.composite (.composite (.prime (.exponent 3 (.palette 3 2 [88, 102, 122, 151, 208, 341, 868, 12785] []) (.exponent 3 (.prime (.palette 3 2 [63, 69, 77, 89, 111, 161, 440] []) (.composite (.composite (.prime (.exponent 4 (.composite (.prime (.exponent 5 (.palette 3 2 [66, 72, 80, 93, 116, 224] []) .size) (.prime (.exponent 5 (.composite (.prime .primitive (.composite (.composite (.prime .primitive .size))))) .size) (.composite (.prime (.exponent 5 (.palette 3 2 [64, 67, 70, 73, 76, 83] []) .size) .size))))) .size) (.composite (.prime (.exponent 4 (.palette 3 2 [61, 64, 69, 73, 79, 91, 123] []) .size) .size)))))) .size)) (.prime (.palette 3 2 [87, 99, 115, 140, 184, 279, 608, 6078] []) (.composite (.composite (.prime (.exponent 3 (.composite (.prime (.exponent 4 (.palette 3 2 [95, 109, 129, 161, 225, 434, 2812] []) .size) (.prime (.exponent 4 (.composite (.prime (.exponent 5 (.palette 3 2 [106, 122, 147, 197, 339, 1624] []) .size) (.composite (.composite (.prime (.exponent 5 (.palette 3 2 [104, 117, 138, 175, 276, 1045] []) .size) (.composite (.composite (.prime (.exponent 5 (.palette 3 2 [102, 113, 130, 159, 235, 701] []) .size) (.prime (.exponent 5 (.composite (.composite (.prime (.exponent 6 (.composite (.prime (.palette 3 2 [124, 148, 203, 498] [1619604801]) (.prime (.palette 3 2 [123, 143, 188, 397] [3602087119]) (.composite (.composite (.prime (.palette 3 2 [121, 137, 170, 299] [786695369]) (.composite (.prime (.palette 3 2 [119, 131, 153, 234] [3932095997]) (.composite (.composite (.prime (.palette 3 2 [117, 125, 139, 188] [4320126687]) (.composite (.composite (.composite (.prime (.palette 3 2 [114, 120, 129, 156] [2928758375]) (.composite (.prime (.palette 3 2 [113, 117, 123, 139] [1714051963]) .size))))))))))))))))) .size) (.composite (.prime (.exponent 6 (.palette 3 2 [109, 121, 140, 182, 375] []) .size) (.prime (.exponent 6 (.palette 3 2 [109, 118, 133, 163, 274] []) .size) (.composite (.composite (.prime (.exponent 6 (.palette 3 2 [107, 114, 124, 141, 198] []) .size) (.composite (.prime (.exponent 6 (.palette 3 2 [106, 111, 116, 125, 152] []) .size) (.composite (.composite (.prime (.exponent 6 (.palette 3 2 [104, 107, 109, 112, 118] []) .size) .size)))))))))))))) .size) (.composite (.composite (.prime (.exponent 5 (.composite (.prime (.exponent 6 (.palette 3 2 [107, 118, 136, 174, 341] []) .size) (.prime (.exponent 6 (.palette 3 2 [107, 115, 129, 155, 250] []) .size) (.composite (.composite (.prime (.exponent 6 (.palette 3 2 [105, 112, 120, 135, 180] []) .size) (.composite (.prime (.exponent 6 (.palette 3 2 [104, 108, 112, 119, 138] []) .size) .size)))))))) .size) (.composite (.prime (.exponent 5 (.palette 3 2 [99, 105, 114, 126, 151, 236] []) .size) (.prime (.exponent 5 (.palette 3 2 [99, 103, 109, 117, 129, 165] []) .size) (.composite (.composite (.prime (.exponent 5 (.palette 3 2 [97, 101, 104, 106, 110, 117] []) .size) .size)))))))))))))))))) .size) (.composite (.prime (.exponent 4 (.palette 3 2 [93, 103, 115, 135, 170, 264, 956] []) .size) (.composite (.composite (.prime (.exponent 4 (.palette 3 2 [92, 99, 109, 123, 148, 212, 569] []) .size) (.composite (.composite (.prime (.exponent 4 (.palette 3 2 [90, 96, 104, 114, 133, 173, 363] []) .size) (.prime (.exponent 4 (.composite (.composite (.prime (.exponent 5 (.composite (.prime (.exponent 6 (.palette 3 2 [100, 108, 121, 146, 240] []) .size) (.prime (.exponent 6 (.palette 3 2 [99, 106, 115, 130, 176] []) .size) (.composite (.composite (.prime (.exponent 6 (.palette 3 2 [98, 102, 107, 113, 127] [12974363725]) .size) .size)))))) .size) (.composite (.prime (.exponent 5 (.palette 3 2 [93, 98, 104, 112, 127, 166] []) .size) (.prime (.exponent 5 (.palette 3 2 [93, 96, 100, 104, 108, 116] []) .size) .size)))))) .size) (.composite (.composite (.prime (.exponent 4 (.composite (.prime (.exponent 5 (.palette 3 2 [92, 96, 102, 109, 121, 151] []) .size) (.prime (.exponent 5 (.palette 3 2 [92, 94, 98, 101, 103, 106] []) .size) .size))) .size) .size))))))))))))))) (.exponent 3 (.palette 3 2 [54, 57, 59, 62, 65, 67, 71, 76] []) .size)) (.composite (.prime (.exponent 3 (.palette 3 2 [84, 93, 104, 120, 143, 191, 322, 1465] []) .size) (.prime (.exponent 3 (.composite (.prime (.exponent 4 (.palette 3 2 [91, 100, 111, 130, 162, 245, 823] []) .size) (.composite (.composite (.prime (.exponent 4 (.palette 3 2 [90, 96, 106, 118, 141, 196, 489] []) .size) (.composite (.composite (.prime (.exponent 4 (.palette 3 2 [88, 94, 101, 110, 127, 161, 312] []) .size) (.prime (.exponent 4 (.composite (.composite (.prime (.exponent 5 (.composite (.prime (.exponent 6 (.palette 3 2 [97, 104, 115, 135, 207] []) .size) (.prime (.exponent 6 (.palette 3 2 [97, 102, 109, 121, 151] [4507159659]) .size) (.composite (.composite (.prime (.exponent 6 (.palette 3 2 [95, 98, 102, 105, 109] []) .size) .size)))))) .size) (.composite (.prime (.exponent 5 (.palette 3 2 [91, 95, 100, 107, 117, 143] []) .size) .size))))) .size) (.composite (.composite (.prime (.exponent 4 (.composite (.prime (.exponent 5 (.palette 3 2 [90, 94, 98, 104, 112, 130] []) .size) .size)) .size) .size)))))))))))) .size) (.composite (.prime (.exponent 3 (.palette 3 2 [83, 89, 95, 104, 116, 137, 188, 448] []) .size) (.composite (.composite (.prime (.exponent 3 (.palette 3 2 [82, 86, 91, 97, 104, 118, 145, 253] []) .size) (.composite (.composite (.prime (.exponent 3 (.palette 3 2 [81, 84, 87, 91, 96, 103, 115, 151] []) .size) .size)))))))))))))))))) _ (by decide) (by decide) (by decide)

theorem node2644 : (⟨[⟨3,1,true⟩,⟨5,2,true⟩,⟨13,1,true⟩,⟨17,2,true⟩],25,8⟩ : Box).ClosedBelow (10^21) :=
  sound (cuts := []) (by simp) (.composite (.composite (.prime (.exponent 4 (.palette 3 4 [102, 125, 160, 225, 392, 1134, 24294] []) (.exponent 4 (.palette 3 4 [63, 71, 81, 97, 127, 210, 837] []) .size)) (.prime (.palette 3 4 [101, 120, 149, 204, 334, 839, 11941] []) (.composite (.composite (.prime (.exponent 4 (.composite (.prime (.exponent 5 (.palette 4 4 [115, 140, 184, 279, 608, 6068] []) (.exponent 5 (.prime .primitive (.composite (.prime .primitive .size))) .size)) (.prime (.exponent 5 (.composite (.prime .primitive (.composite (.composite (.prime .primitive (.composite (.composite (.prime .primitive (.prime .primitive (.composite (.composite (.prime .primitive (.composite (.prime .primitive (.prime .primitive (.composite (.composite (.prime .primitive (.composite (.prime .primitive (.composite (.composite (.prime .primitive (.composite (.composite (.composite (.prime .primitive (.composite (.prime .primitive .size))))))))))))))))))))))))))))) (.exponent 5 (.palette 4 4 [61, 64, 67, 70, 76, 86] []) .size)) (.composite (.prime (.exponent 5 (.palette 4 4 [112, 130, 159, 220, 399, 2249] []) .size) (.composite (.composite (.prime (.exponent 5 (.palette 4 4 [110, 125, 149, 195, 325, 1448] []) .size) (.composite (.composite (.prime (.exponent 5 (.palette 3 4 [108, 121, 141, 177, 277, 971] []) .size) (.prime (.exponent 5 (.composite (.composite (.prime .primitive (.composite (.prime .primitive (.prime .primitive (.composite (.composite (.prime (.exponent 6 (.composite (.prime .primitive (.composite (.composite (.prime .primitive (.composite (.composite (.composite (.prime .primitive (.palette 4 4 [114, 118, 124, 133, 164] [3494503435])))))))))) .size) (.composite (.prime (.exponent 6 (.palette 3 4 [113, 120, 129, 147, 210] [2580750681]) .size) (.composite (.composite (.prime (.exponent 6 (.palette 3 4 [112, 116, 121, 132, 163] []) .size) (.composite (.composite (.composite (.prime (.exponent 6 (.palette 4 4 [110, 112, 115, 120, 133] [48632841057, 58585873221]) .size) .size)))))))))))))))))) .size) (.composite (.composite (.prime (.exponent 5 (.palette 3 4 [106, 115, 128, 151, 205, 473] []) .size) (.composite (.prime (.exponent 5 (.palette 4 4 [105, 113, 123, 141, 178, 326] []) .size) (.prime (.exponent 5 (.palette 3 4 [104, 110, 118, 131, 152, 229] []) .size) (.composite (.composite (.prime (.exponent 5 (.composite (.prime (.exponent 6 (.palette 3 4 [107, 113, 119, 129, 162] []) .size) (.composite (.composite (.prime (.exponent 6 (.palette 3 4 [106, 108, 111, 116, 126] []) .size) .size))))) .size) (.composite (.prime (.exponent 5 (.palette 4 4 [102, 105, 107, 109, 113, 120] []) .size) .size))))))))))))))))))))))) (.exponent 4 (.palette 4 4 [59, 63, 68, 74, 83, 100, 164] []) .size)) (.composite (.prime (.exponent 4 (.palette 4 4 [97, 112, 133, 168, 239, 473, 3351] []) (.exponent 4 (.prime (.exponent 5 (.palette 4 4 [60, 63, 66, 69, 74, 81] [14368486963, 11236199279]) .size) .size) .size)) (.prime (.exponent 4 (.composite (.prime (.exponent 5 (.palette 4 4 [109, 127, 153, 209, 370, 1935] []) .size) (.composite (.composite (.prime (.exponent 5 (.palette 4 4 [107, 121, 144, 186, 301, 1245] []) .size) (.composite (.composite (.prime (.exponent 5 (.palette 3 4 [105, 118, 136, 168, 256, 835] []) .size) (.prime (.exponent 5 (.composite (.composite (.prime (.exponent 6 (.palette 3 4 [115, 129, 157, 222, 594] []) .size) (.composite (.prime (.exponent 6 (.palette 3 4 [113, 127, 148, 199, 447] [4080250787]) .size) (.prime (.exponent 6 (.palette 4 4 [113, 123, 141, 178, 327] [50754980183, 38598728627]) .size) (.composite (.composite (.prime (.exponent 6 (.composite (.prime .primitive (.composite (.composite (.prime .primitive (.palette 4 4 [111, 115, 120, 130, 158] [19194181])))))) .size) (.composite (.prime (.exponent 6 (.palette 3 4 [110, 116, 123, 136, 181] [7449128151]) .size) (.composite (.composite (.prime (.exponent 6 (.palette 3 4 [108, 111, 115, 122, 140] []) .size) (.composite (.composite (.composite (.prime (.exponent 6 (.palette 3 4 [106, 108, 110, 111, 114] [12401686639, 62008433195, 25079126999, 38308074801, 66280808169, 1378768605, 29351501973]) .size) .size)))))))))))))))))) .size) (.composite (.composite (.prime (.exponent 5 (.palette 3 4 [103, 111, 124, 144, 190, 407] []) .size) (.composite (.prime (.exponent 5 (.palette 4 4 [102, 109, 119, 134, 165, 281] []) .size) (.prime (.exponent 5 (.composite (.composite (.prime (.exponent 6 (.palette 4 4 [107, 114, 124, 141, 197] [1182751209]) .size) (.composite (.prime (.exponent 6 (.palette 3 4 [106, 111, 116, 124, 151] [21488242403]) .size) (.composite (.composite (.prime (.exponent 6 (.palette 3 4 [104, 106, 109, 112, 117] []) .size) .size)))))))) .size) (.composite (.composite (.prime (.exponent 5 (.composite (.prime (.exponent 6 (.palette 3 4 [104, 109, 113, 120, 140] []) .size) .size)) .size) .size)))))))))))))))))) .size) (.composite (.prime (.exponent 4 (.palette 4 4 [96, 106, 119, 141, 180, 288, 1139] []) .size) (.composite (.composite (.prime (.exponent 4 (.palette 4 4 [94, 102, 113, 129, 157, 231, 678] []) .size) (.composite (.composite (.prime (.exponent 4 (.palette 3 4 [92, 99, 108, 119, 141, 189, 433] []) .size) (.prime (.exponent 4 (.composite (.composite (.prime (.exponent 5 (.palette 3 4 [97, 104, 113, 128, 159, 287] []) .size) (.composite (.prime (.exponent 5 (.palette 4 4 [96, 102, 109, 119, 138, 198] []) .size) (.prime (.exponent 5 (.composite (.composite (.prime (.exponent 6 (.palette 3 4 [100, 104, 110, 118, 139] [6833559007, 14606324827, 12468799885, 680095497]) .size) .size))) .size) .size)))))) .size) (.composite (.composite (.prime (.exponent 4 (.palette 3 4 [91, 95, 100, 106, 115, 132, 180] []) .size) (.composite (.prime (.exponent 4 (.palette 4 4 [90, 93, 97, 101, 105, 109, 119] []) .size) .size)))))))))))))))))))))))) _ (by decide) (by decide) (by decide)

theorem node2645 : (⟨[⟨3,1,true⟩,⟨5,2,true⟩,⟨13,1,true⟩,⟨19,1,true⟩,⟨43,1,true⟩,⟨61,1,true⟩],69,6⟩ : Box).ClosedBelow (10^21) :=
  sound (cuts := []) (by simp) (.composite (.prime (.exponent 6 (.palette 3 4 [196, 251, 369, 778, 6804] []) .size) (.prime (.exponent 6 (.composite (.composite (.prime .primitive (.composite (.prime (.exponent 7 (.palette 3 4 [241, 336, 627, 3895] []) .size) (.composite (.composite (.prime (.exponent 7 (.palette 3 4 [237, 319, 568, 3139] []) .size) (.composite (.composite (.composite (.prime (.exponent 7 (.palette 3 4 [232, 306, 528, 2610] [66696721249, 58730969317, 30850837555, 22885085623]) .size) (.composite (.prime (.exponent 7 (.palette 3 4 [229, 300, 503, 2323] []) .size) (.prime (.exponent 7 (.palette 3 4 [228, 294, 484, 2076] []) .size) (.composite (.prime (.exponent 7 (.palette 3 4 [226, 289, 462, 1684] []) .size) (.prime (.exponent 7 (.palette 3 4 [225, 283, 424, 1375] [13812151481]) .size) (.composite (.prime (.exponent 7 (.palette 3 4 [223, 269, 387, 1094] []) .size) (.composite (.composite (.composite (.composite (.composite (.composite (.prime (.exponent 7 (.palette 3 4 [217, 256, 351, 889] [40179746239, 21468437691, 45694004525, 26982695977]) .size) (.composite (.prime (.exponent 7 (.palette 3 4 [215, 250, 336, 758] []) .size) (.composite (.composite (.prime (.exponent 7 (.palette 3 4 [212, 245, 315, 657] []) .size) (.prime (.exponent 7 (.palette 4 4 [212, 238, 300, 574] []) .size) (.composite (.composite (.composite (.composite (.prime (.exponent 7 (.palette 3 4 [208, 232, 282, 489] []) .size) (.prime (.exponent 7 (.palette 4 4 [207, 228, 270, 436] []) .size) (.composite (.composite (.prime (.exponent 7 (.palette 3 4 [205, 222, 256, 381] [37814638709, 78331059273, 54025329839, 94541750403]) .size) (.composite (.composite (.prime (.exponent 7 (.palette 3 4 [203, 217, 244, 334] [54388078155, 42045327223, 113793230737, 101450479805]) .size) (.composite (.prime (.exponent 7 (.palette 3 4 [202, 213, 233, 301] []) .size) (.composite (.composite (.prime (.exponent 7 (.palette 3 4 [200, 208, 224, 263] []) .size) (.composite (.composite (.prime (.palette 4 4 [199, 205, 213, 236] [248242875]) (.prime (.exponent 7 (.palette 3 4 [198, 201, 205, 214] []) .size) .size)))))))))))))))))))))))))))))))))))))))))))))))))))))) .size) (.composite (.composite (.prime (.exponent 6 (.palette 4 4 [191, 236, 327, 602, 3599] []) .size) (.composite (.prime (.exponent 6 (.palette 3 4 [190, 229, 306, 533, 2760] []) .size) (.composite (.composite (.prime (.exponent 6 (.palette 3 4 [187, 220, 286, 478, 2141] []) .size) (.composite (.composite (.composite (.prime (.exponent 6 (.composite (.prime (.exponent 7 (.palette 3 4 [214, 273, 436, 1748] []) .size) (.prime (.exponent 7 (.palette 3 4 [213, 268, 420, 1562] []) .size) (.composite (.prime (.exponent 7 (.palette 3 4 [211, 262, 401, 1267] []) .size) (.prime (.exponent 7 (.palette 3 4 [210, 258, 368, 1035] [6377575009]) .size) (.composite (.prime (.exponent 7 (.palette 3 4 [208, 245, 335, 823] []) .size) (.composite (.composite (.composite (.composite (.composite (.composite (.prime (.exponent 7 (.palette 3 4 [202, 233, 305, 669] [86707163863, 77099966003, 102880749045, 93273551185]) .size) (.composite (.prime (.exponent 7 (.palette 3 4 [200, 227, 291, 570] []) .size) (.composite (.composite (.prime (.exponent 7 (.palette 3 4 [198, 223, 273, 495] []) .size) (.prime (.exponent 7 (.palette 3 4 [197, 217, 260, 432] [18036244103]) .size) (.composite (.composite (.composite (.composite (.prime (.exponent 7 (.palette 3 4 [194, 211, 245, 368] []) .size) (.prime (.exponent 7 (.palette 3 4 [193, 207, 234, 328] [2976894509]) .size) (.composite (.composite (.prime (.exponent 7 (.palette 3 4 [191, 202, 222, 286] [47743430781, 92058651761, 27174171975, 71489392955]) .size) (.composite (.composite (.prime (.exponent 7 (.palette 3 4 [189, 198, 212, 251] [145117447747, 116675989327, 17130884857, 140917238789]) .size) (.composite (.prime (.exponent 7 (.palette 3 4 [188, 194, 202, 226] []) .size) (.composite (.composite (.prime (.palette 3 4 [187, 189, 194, 198] [7419245, 37096225, 140965655, 170642635]) .size)))))))))))))))))))))))))))))))))))))) .size) (.composite (.prime (.exponent 6 (.palette 3 4 [182, 210, 264, 411, 1501] []) .size) (.prime (.exponent 6 (.palette 3 4 [182, 207, 257, 389, 1193] []) .size) (.composite (.prime (.exponent 6 (.palette 3 4 [180, 204, 249, 350, 938] []) .size) (.prime (.exponent 6 (.palette 4 4 [179, 202, 236, 316, 733] []) .size) (.composite (.prime (.exponent 6 (.palette 3 4 [178, 194, 222, 282, 574] []) .size) (.composite (.composite (.composite (.composite (.composite (.composite (.prime (.exponent 6 (.composite (.prime (.palette 4 4 [187, 208, 254, 435] [160429821]) (.composite (.composite (.prime (.exponent 7 (.palette 3 4 [185, 204, 238, 378] []) .size) (.prime (.exponent 7 (.palette 3 4 [184, 198, 227, 330] [14118183769]) .size) (.composite (.composite (.composite (.composite (.prime (.palette 4 4 [181, 193, 214, 281] [132912347]) (.prime (.palette 4 4 [180, 189, 204, 251] [628944929]) (.composite (.composite (.prime (.palette 3 4 [179, 185, 194, 219] [141583907, 707919535, 265360537, 831696165]) (.composite (.composite (.prime (.palette 3 4 [177, 181, 185, 192] [761150237, 168650641, 1125819175, 533319579]) .size)))))))))))))))))) .size) (.composite (.prime (.exponent 6 (.palette 3 4 [173, 184, 202, 235, 366] []) .size) (.composite (.composite (.prime (.exponent 6 (.palette 3 4 [171, 181, 193, 219, 305] []) .size) (.prime (.exponent 6 (.palette 4 4 [171, 177, 187, 204, 257] []) .size) (.composite (.composite (.composite (.composite (.prime (.exponent 6 (.palette 3 4 [169, 173, 179, 189, 214] []) .size) (.prime (.exponent 6 (.palette 4 4 [168, 171, 174, 178, 184] []) .size) .size)))))))))))))))))))))))))))))))))))))))))) _ (by decide) (by decide) (by decide)

theorem node2646 : (⟨[⟨3,1,true⟩,⟨5,2,true⟩,⟨13,1,true⟩,⟨19,1,true⟩,⟨43,1,true⟩,⟨67,1,false⟩],69,6⟩ : Box).ClosedBelow (10^21) :=
  sound (cuts := []) (by simp) (.exponent 5 (.composite (.prime (.exponent 6 (.palette 3 4 [192, 245, 357, 742, 6194] []) .size) (.prime (.exponent 6 (.composite (.composite (.prime (.exponent 7 (.palette 3 4 [238, 339, 663, 4534] [12038580181]) .size) (.composite (.prime (.exponent 7 (.palette 3 4 [235, 326, 598, 3546] []) .size) (.composite (.composite (.prime (.exponent 7 (.palette 3 4 [231, 309, 542, 2857] []) .size) (.composite (.composite (.composite (.prime (.exponent 7 (.composite (.prime .primitive (.prime .primitive (.composite (.prime .primitive (.prime .primitive (.composite (.prime .primitive (.composite (.composite (.composite (.composite (.composite (.composite (.prime .primitive (.palette 4 4 [226, 272, 383, 1060] [369575967])))))))))))))))) .size) (.composite (.prime (.exponent 7 (.palette 3 4 [224, 291, 480, 2115] []) .size) (.prime (.exponent 7 (.palette 3 4 [223, 285, 462, 1890] []) .size) (.composite (.prime (.exponent 7 (.palette 3 4 [221, 280, 441, 1533] []) .size) (.prime (.exponent 7 (.palette 3 4 [220, 275, 405, 1252] [10756345543]) .size) (.composite (.prime (.exponent 7 (.palette 3 4 [218, 261, 369, 996] []) .size) (.composite (.composite (.composite (.composite (.composite (.composite (.prime (.exponent 7 (.palette 3 4 [212, 248, 335, 810] [4228818113, 21144090565, 80347544147, 97262816599]) .size) (.composite (.prime (.exponent 7 (.palette 3 4 [210, 242, 320, 690] []) .size) (.composite (.composite (.prime (.exponent 7 (.palette 3 4 [208, 237, 300, 599] []) .size) (.prime (.exponent 7 (.palette 3 4 [207, 231, 286, 522] [19716891793]) .size) (.composite (.composite (.composite (.composite (.prime (.exponent 7 (.palette 3 4 [203, 225, 269, 445] []) .size) (.prime (.exponent 7 (.palette 3 4 [203, 221, 257, 397] [5915878107]) .size) (.composite (.composite (.prime (.exponent 7 (.palette 3 4 [201, 215, 245, 347] [121070510347, 119516091703, 114075626449, 112521207805]) .size) (.composite (.composite (.prime (.exponent 7 (.palette 3 4 [199, 211, 233, 304] [91467542069, 79123250953, 98953975279, 86609684163]) .size) (.composite (.prime (.palette 4 4 [197, 207, 222, 274] [67362601]) (.composite (.composite (.prime (.exponent 7 (.palette 3 4 [196, 202, 213, 239] []) .size) (.composite (.composite (.prime (.palette 4 4 [194, 199, 203, 214] [195978437]) .size))))))))))))))))))))))))))))))))))))))))))))))))))))) .size) (.composite (.composite (.prime (.exponent 6 (.palette 4 4 [188, 231, 317, 575, 3277] []) .size) (.composite (.prime (.exponent 6 (.palette 3 4 [186, 224, 296, 508, 2513] []) .size) (.composite (.composite (.prime (.exponent 6 (.palette 3 4 [183, 215, 278, 456, 1949] []) .size) (.composite (.composite (.composite (.prime (.exponent 6 (.composite (.prime (.exponent 7 (.palette 3 4 [209, 264, 416, 1592] []) .size) (.prime (.exponent 7 (.palette 3 4 [208, 259, 400, 1422] []) .size) (.composite (.prime (.exponent 7 (.palette 3 4 [206, 254, 382, 1154] []) .size) (.prime (.exponent 7 (.palette 4 4 [205, 250, 351, 942] []) .size) (.composite (.prime (.exponent 7 (.palette 3 4 [203, 237, 320, 749] []) .size) (.composite (.composite (.composite (.composite (.composite (.composite (.prime (.exponent 7 (.palette 3 4 [197, 226, 291, 609] [43018460073, 84782418509, 35491450251, 77255408687]) .size) (.composite (.prime (.exponent 7 (.palette 3 4 [195, 220, 278, 519] []) .size) (.composite (.composite (.prime (.exponent 7 (.palette 3 4 [193, 216, 260, 450] []) .size) (.prime (.exponent 7 (.palette 3 4 [193, 210, 248, 393] [23528609785]) .size) (.composite (.composite (.composite (.composite (.prime (.exponent 7 (.palette 3 4 [189, 204, 233, 335] []) .size) (.prime (.exponent 7 (.palette 3 4 [189, 201, 223, 299] [7197217107]) .size) (.composite (.composite (.prime (.exponent 7 (.palette 3 4 [187, 196, 212, 261] [157716073219, 145175324431, 101282703673, 88741954885]) .size) (.composite (.composite (.prime (.exponent 7 (.palette 3 4 [185, 192, 202, 229] [112113096253, 59686872881, 126634395271, 74208171899]) .size) (.composite (.prime (.palette 3 4 [184, 188, 193, 206] [405394513, 1008926613, 576174083, 161660231]) .size))))))))))))))))))))))))))))))))))) .size) (.composite (.prime (.exponent 6 (.palette 3 4 [179, 206, 256, 392, 1366] []) .size) (.prime (.exponent 6 (.palette 3 4 [178, 203, 249, 371, 1086] []) .size) (.composite (.prime (.exponent 6 (.palette 3 4 [177, 200, 242, 334, 854] []) .size) (.prime (.exponent 6 (.palette 4 4 [176, 197, 228, 302, 667] []) .size) (.composite (.prime (.exponent 6 (.palette 3 4 [175, 190, 215, 269, 523] []) .size) (.composite (.composite (.composite (.composite (.composite (.composite (.prime (.exponent 6 (.composite (.prime (.exponent 7 (.palette 3 4 [183, 201, 243, 396] []) .size) (.composite (.composite (.prime (.palette 4 4 [181, 197, 228, 344] [156862081]) (.prime (.palette 4 4 [180, 192, 217, 300] [49377595]) (.composite (.composite (.composite (.composite (.prime (.exponent 7 (.palette 3 4 [177, 187, 204, 256] []) .size) (.prime (.palette 4 4 [176, 183, 195, 228] [468137311]) (.composite (.composite (.prime (.palette 3 4 [175, 179, 185, 199] [1322592861, 1294193617, 1194796263, 1166397019]) .size))))))))))))))) .size) (.composite (.prime (.exponent 6 (.palette 3 4 [170, 179, 195, 224, 333] []) .size) (.composite (.composite (.prime (.exponent 6 (.palette 3 4 [168, 177, 187, 209, 278] []) .size) (.prime (.exponent 6 (.palette 4 4 [168, 173, 181, 195, 234] []) .size) (.composite (.composite (.composite (.composite (.prime (.exponent 6 (.palette 3 4 [165, 169, 174, 180, 194] []) .size) .size))))))))))))))))))))))))))))))))))))))))) .size) _ (by decide) (by decide) (by decide)

theorem node2647 : (⟨[⟨3,1,true⟩,⟨5,2,true⟩,⟨13,1,true⟩,⟨19,1,true⟩,⟨43,1,true⟩],63,7⟩ : Box).ClosedBelow (10^21) :=
  sound (cuts := [(⟨[⟨3,1,true⟩,⟨5,2,true⟩,⟨13,1,true⟩,⟨19,1,true⟩,⟨43,1,true⟩,⟨67,1,false⟩],69,6⟩ : Box)]) (List.forall_mem_cons.mpr ⟨node2646,(by simp)⟩) (.composite (.composite (.prime (.cut 0) (.composite (.prime (.exponent 5 (.palette 3 4 [161, 189, 235, 333, 644, 4278] []) .size) (.prime (.exponent 5 (.composite (.composite (.prime (.exponent 6 (.palette 4 4 [185, 226, 308, 551, 3007] []) .size) (.composite (.prime (.exponent 6 (.palette 3 4 [183, 219, 288, 487, 2307] []) .size) (.composite (.composite (.prime (.exponent 6 (.palette 3 4 [180, 211, 270, 437, 1789] []) .size) (.composite (.composite (.composite (.prime (.exponent 6 (.composite (.prime (.exponent 7 (.palette 3 4 [204, 257, 399, 1461] []) .size) (.prime (.exponent 7 (.palette 3 4 [203, 252, 384, 1306] []) .size) (.composite (.prime (.exponent 7 (.palette 3 4 [201, 247, 366, 1059] []) .size) (.prime (.exponent 7 (.palette 3 4 [200, 243, 336, 865] [2640121397]) .size) (.composite (.prime (.exponent 7 (.palette 3 4 [199, 231, 307, 688] []) .size) (.composite (.composite (.composite (.composite (.composite (.composite (.prime (.exponent 7 (.palette 3 4 [193, 220, 278, 559] [85684427107, 2998697711, 68118176345, 127240259557]) .size) (.composite (.prime (.exponent 7 (.palette 3 4 [191, 214, 266, 476] []) .size) (.composite (.composite (.prime (.exponent 7 (.palette 3 4 [189, 210, 249, 413] []) .size) (.prime (.exponent 7 (.palette 3 4 [188, 204, 238, 361] [22984412883]) .size) (.composite (.composite (.composite (.composite (.prime (.palette 4 4 [185, 198, 224, 307] [396682345]) (.prime (.palette 4 4 [185, 195, 214, 274] [134636395]) (.composite (.composite (.prime (.palette 3 4 [183, 190, 203, 239] [23643265, 118216325, 449222035, 543795095]) (.composite (.composite (.prime (.palette 3 4 [181, 186, 194, 210] [117927743, 589638715, 24880045, 496591017]) .size))))))))))))))))))))))))))))))))) .size) (.composite (.prime (.exponent 6 (.palette 3 4 [176, 201, 249, 376, 1254] []) .size) (.prime (.exponent 6 (.palette 3 4 [175, 198, 242, 355, 997] []) .size) (.composite (.prime (.exponent 6 (.palette 3 4 [174, 195, 235, 320, 784] []) .size) (.prime (.exponent 6 (.palette 4 4 [173, 193, 222, 289, 612] []) .size) (.composite (.prime (.exponent 6 (.palette 3 4 [172, 186, 209, 258, 480] []) .size) (.composite (.composite (.composite (.composite (.composite (.composite (.prime (.exponent 6 (.composite (.prime (.palette 3 4 [179, 196, 232, 364] [1378568705, 1104769541, 146472467, 1319691799]) (.composite (.composite (.prime (.palette 4 4 [177, 192, 218, 316] [420408235]) (.prime (.exponent 7 (.palette 3 4 [176, 186, 208, 275] [11857388685]) .size) (.composite (.composite (.composite (.composite (.prime (.palette 4 4 [173, 181, 195, 235] [978953399]) (.prime (.palette 3 4 [173, 178, 187, 209] [208937717, 1044688585, 1075779631, 464512003]) (.composite (.composite (.prime (.palette 3 4 [171, 174, 178, 183] [53485983, 267429915, 1016233677, 1230177609]) .size))))))))))))))) .size) (.composite (.prime (.exponent 6 (.palette 3 4 [167, 175, 190, 215, 306] []) .size) (.composite (.composite (.prime (.exponent 6 (.palette 3 4 [165, 173, 182, 200, 255] []) .size) (.prime (.exponent 6 (.palette 4 4 [165, 169, 176, 187, 214] []) .size) (.composite (.composite (.composite (.composite (.prime (.exponent 6 (.palette 3 4 [163, 166, 169, 172, 178] []) .size) .size)))))))))))))))))))))))))))))))))))))) .size) (.composite (.composite (.prime (.exponent 5 (.palette 4 4 [158, 180, 215, 280, 468, 2131] []) .size) (.composite (.prime (.exponent 5 (.palette 3 4 [157, 176, 204, 258, 410, 1573] []) .size) (.composite (.composite (.prime (.exponent 5 (.palette 3 4 [155, 170, 194, 240, 361, 1198] []) .size) (.composite (.composite (.composite (.prime (.exponent 5 (.composite (.prime (.exponent 6 (.palette 3 4 [166, 187, 226, 326, 943] []) .size) (.prime (.exponent 6 (.palette 3 4 [165, 185, 220, 308, 750] []) .size) (.composite (.prime (.exponent 6 (.palette 3 4 [164, 182, 214, 278, 590] []) .size) (.prime (.exponent 6 (.palette 4 4 [164, 180, 202, 251, 461] []) .size) (.composite (.prime (.exponent 6 (.palette 3 4 [162, 173, 190, 224, 361] []) .size) (.composite (.composite (.composite (.composite (.composite (.composite (.prime (.exponent 6 (.composite (.prime (.palette 3 4 [167, 178, 202, 274] [1375748841, 1129778829, 1227044683, 981074671]) (.composite (.composite (.prime (.exponent 7 (.palette 3 4 [165, 174, 189, 237] []) .size) (.prime (.palette 3 4 [164, 170, 180, 207] [1420647441, 1354271829, 163796291, 97420679]) (.composite (.composite (.composite (.composite (.prime (.palette 3 4 [161, 165, 169, 176] [1299579535, 748932299, 1696149661, 1145502425]) .size))))))))))) .size) (.composite (.prime (.exponent 6 (.palette 3 4 [158, 163, 173, 186, 230] []) .size) (.composite (.composite (.prime (.exponent 6 (.palette 3 4 [156, 161, 165, 173, 192] []) .size) .size)))))))))))))))))))) .size) (.composite (.prime (.exponent 5 (.palette 3 4 [152, 164, 183, 217, 302, 720] []) .size) (.prime (.exponent 5 (.palette 3 4 [151, 162, 179, 209, 269, 555] []) .size) (.composite (.prime (.exponent 5 (.palette 3 4 [150, 160, 175, 195, 239, 417] []) .size) (.prime (.exponent 5 (.palette 4 4 [150, 159, 168, 182, 211, 321] []) .size) (.composite (.prime (.exponent 5 (.palette 3 4 [149, 154, 160, 169, 187, 235] []) .size) (.composite (.composite (.composite (.composite (.composite (.composite (.prime (.exponent 5 (.composite (.prime (.exponent 6 (.palette 3 4 [149, 153, 158, 163, 176] []) .size) .size)) .size) .size))))))))))))))))))))))))))))))))) _ (by decide) (by decide) (by decide)

theorem node2648 : (⟨[⟨3,1,true⟩,⟨5,2,true⟩,⟨13,1,true⟩,⟨19,1,true⟩,⟨61,1,true⟩,⟨67,1,false⟩],69,6⟩ : Box).ClosedBelow (10^21) :=
  sound (cuts := []) (by simp) (.exponent 5 (.composite (.prime (.exponent 6 (.palette 3 4 [179, 224, 318, 623, 4366] []) .size) (.prime (.exponent 6 (.composite (.composite (.prime (.exponent 7 (.palette 3 4 [218, 302, 556, 3196] [8376230227]) .size) (.composite (.prime (.exponent 7 (.palette 3 4 [216, 290, 502, 2500] []) .size) (.composite (.composite (.prime (.exponent 7 (.palette 3 4 [212, 275, 455, 2014] []) .size) (.composite (.composite (.composite (.prime (.exponent 7 (.palette 3 4 [207, 264, 423, 1675] [26588615257, 26788648381, 80565978267, 80766011391]) .size) (.composite (.prime (.exponent 7 (.palette 3 4 [205, 259, 403, 1491] []) .size) (.prime (.exponent 7 (.palette 3 4 [204, 254, 388, 1332] []) .size) (.composite (.prime (.exponent 7 (.palette 3 4 [202, 249, 370, 1080] []) .size) (.prime (.exponent 7 (.palette 3 4 [201, 244, 340, 882] [17777447153]) .size) (.composite (.prime (.exponent 7 (.palette 3 4 [200, 232, 310, 702] []) .size) (.composite (.composite (.composite (.composite (.composite (.composite (.prime (.exponent 7 (.palette 3 4 [194, 221, 281, 571] [13979173319, 69895866595, 126953611717, 44219623649]) .size) (.composite (.prime (.exponent 7 (.palette 3 4 [192, 216, 269, 486] []) .size) (.composite (.composite (.prime (.exponent 7 (.palette 3 4 [190, 211, 252, 422] []) .size) (.prime (.exponent 7 (.palette 3 4 [189, 205, 240, 368] [9311625335]) .size) (.composite (.composite (.composite (.composite (.prime (.palette 4 4 [186, 200, 226, 314] [501461397]) (.prime (.palette 4 4 [186, 196, 216, 280] [566555183]) (.composite (.composite (.prime (.exponent 7 (.palette 3 4 [184, 191, 205, 244] [106161176781, 17365079553, 134446076215, 45649978987]) .size) (.composite (.composite (.prime (.palette 4 4 [182, 188, 196, 214] [657754611]) (.composite (.prime (.palette 3 4 [181, 184, 187, 193] [123097759, 615488795, 172440525, 664831561]) .size))))))))))))))))))))))))))))))))))))))))))))))) .size) (.composite (.composite (.prime (.exponent 6 (.palette 4 4 [175, 211, 282, 483, 2310] []) .size) (.composite (.prime (.exponent 6 (.palette 3 4 [173, 205, 264, 427, 1771] []) .size) (.composite (.composite (.prime (.exponent 6 (.palette 3 4 [171, 197, 247, 383, 1374] []) .size) (.composite (.composite (.composite (.prime (.exponent 6 (.composite (.prime (.exponent 7 (.palette 3 4 [191, 235, 349, 1122] []) .size) (.prime (.palette 4 4 [190, 231, 336, 1003] [125970679]) (.composite (.prime (.exponent 7 (.palette 3 4 [188, 226, 321, 813] []) .size) (.prime (.palette 4 4 [188, 222, 295, 664] [1250859077]) (.composite (.prime (.exponent 7 (.palette 3 4 [186, 211, 269, 528] []) .size) (.composite (.composite (.composite (.composite (.composite (.composite (.prime (.palette 4 4 [180, 201, 244, 429] [1186526239]) (.composite (.prime (.exponent 7 (.palette 3 4 [179, 196, 233, 366] []) .size) (.composite (.composite (.prime (.exponent 7 (.palette 3 4 [177, 192, 219, 317] []) .size) (.prime (.exponent 7 (.palette 3 4 [176, 187, 208, 277] [4945728591]) .size) (.composite (.composite (.composite (.composite (.prime (.palette 3 4 [173, 182, 196, 236] [385537437, 493167889, 152614823, 260245275]) (.prime (.palette 4 4 [173, 179, 187, 211] [285429703]) (.composite (.composite (.prime (.exponent 7 (.palette 3 4 [171, 174, 178, 184] [115611700373, 124750404329, 156735868175, 165874572131]) .size) .size)))))))))))))))))))))))))))))) .size) (.composite (.prime (.exponent 6 (.palette 3 4 [167, 188, 228, 329, 963] []) .size) (.prime (.exponent 6 (.palette 3 4 [166, 186, 222, 311, 766] []) .size) (.composite (.prime (.exponent 6 (.palette 3 4 [165, 183, 215, 280, 602] []) .size) (.prime (.exponent 6 (.palette 4 4 [164, 180, 203, 253, 470] []) .size) (.composite (.prime (.exponent 6 (.palette 3 4 [163, 174, 191, 226, 368] []) .size) (.composite (.composite (.composite (.composite (.composite (.composite (.prime (.exponent 6 (.composite (.prime (.palette 3 4 [167, 179, 204, 279] [338197781, 1690988905, 804784271, 283917539]) (.composite (.composite (.prime (.palette 3 4 [165, 176, 191, 242] [1349111303, 1124582947, 1275562629, 1051034273]) (.prime (.palette 4 4 [165, 171, 182, 211] [1087067677]) (.composite (.composite (.composite (.composite (.prime (.palette 3 4 [162, 166, 171, 180] [1177583619, 266944527, 1763852345, 853213253]) .size))))))))))) .size) (.composite (.prime (.exponent 6 (.palette 3 4 [158, 164, 174, 188, 235] []) .size) (.composite (.composite (.prime (.exponent 6 (.palette 3 4 [157, 162, 166, 175, 196] []) .size) .size))))))))))))))))))))))))))))))))))) .size) _ (by decide) (by decide) (by decide)

theorem node2649 : (⟨[⟨3,1,true⟩,⟨5,2,true⟩,⟨13,1,true⟩,⟨19,1,true⟩],63,8⟩ : Box).ClosedBelow (10^21) :=
  sound (cuts := []) (by simp) (.composite (.composite (.prime (.exponent 4 (.composite (.prime (.exponent 5 (.palette 3 4 [149, 173, 210, 287, 516, 2746] []) .size) (.prime (.exponent 5 (.composite (.composite (.prime (.exponent 6 (.palette 4 4 [169, 202, 266, 441, 1930] []) .size) (.composite (.prime (.exponent 6 (.palette 3 4 [167, 196, 248, 390, 1480] []) .size) (.composite (.composite (.prime (.exponent 6 (.palette 3 4 [165, 189, 233, 350, 1148] []) .size) (.composite (.composite (.composite (.prime (.exponent 6 (.composite (.prime (.exponent 7 (.palette 3 4 [183, 221, 319, 937] []) .size) (.prime (.palette 4 4 [182, 217, 307, 838] [54551043]) (.composite (.prime (.palette 4 4 [180, 213, 293, 679] [148521183]) (.prime (.palette 4 4 [179, 209, 269, 555] [224335849]) (.composite (.prime (.palette 4 4 [178, 199, 246, 441] [216394757]) (.composite (.composite (.composite (.composite (.composite (.composite (.prime (.exponent 7 (.palette 3 4 [173, 189, 223, 359] [111753105483, 120450470263, 150891246993, 159588611773]) .size) (.composite (.prime (.exponent 7 (.palette 3 4 [171, 185, 213, 306] []) .size) (.composite (.composite (.prime (.palette 3 4 [169, 181, 200, 265] [340954701, 1704773505, 1341634743, 993285355]) (.prime (.palette 4 4 [169, 176, 190, 231] [1493918015]) (.composite (.composite (.composite (.composite (.prime (.palette 3 4 [166, 171, 179, 197] [1094887457, 337932709, 256843379, 1212056823]) (.prime (.palette 3 4 [165, 168, 171, 176] [887624979, 1013788511, 1455360873, 1581524405]) .size))))))))))))))))))))))))))) .size) (.composite (.prime (.exponent 6 (.palette 3 4 [161, 180, 214, 301, 805] []) .size) (.prime (.exponent 6 (.palette 3 4 [160, 177, 209, 285, 640] []) .size) (.composite (.prime (.exponent 6 (.palette 3 4 [159, 175, 203, 256, 503] []) .size) (.prime (.exponent 6 (.palette 4 4 [158, 173, 191, 232, 393] []) .size) (.composite (.prime (.exponent 6 (.palette 3 4 [157, 166, 180, 207, 308] []) .size) (.composite (.composite (.composite (.composite (.composite (.composite (.prime (.exponent 6 (.composite (.prime (.palette 4 4 [160, 169, 186, 233] [1575866361]) (.composite (.composite (.prime (.palette 3 4 [158, 165, 175, 202] [152010835, 760054175, 651904553, 1259947893]) (.prime (.palette 3 4 [158, 161, 166, 176] [1050779553, 781295141, 2074401011, 1804916599]) .size)))))) .size) (.composite (.prime (.exponent 6 (.palette 3 4 [153, 157, 164, 172, 196] []) .size) (.composite (.composite (.prime (.exponent 6 (.palette 3 4 [151, 155, 157, 160, 164] []) .size) .size)))))))))))))))))))))))))))))))) .size) (.composite (.composite (.prime (.exponent 5 (.palette 4 4 [147, 165, 192, 242, 375, 1368] []) .size) (.composite (.prime (.exponent 5 (.palette 3 4 [146, 161, 183, 223, 328, 1010] []) .size) (.composite (.composite (.prime (.exponent 5 (.palette 3 4 [144, 156, 174, 207, 289, 769] []) .size) (.composite (.composite (.composite (.prime (.exponent 5 (.composite (.prime (.exponent 6 (.palette 3 4 [152, 168, 195, 261, 605] []) .size) (.prime (.exponent 6 (.palette 3 4 [151, 165, 190, 247, 481] []) .size) (.composite (.prime (.exponent 6 (.palette 3 4 [150, 163, 184, 222, 378] []) .size) (.prime (.exponent 6 (.palette 4 4 [150, 161, 174, 201, 295] []) .size) (.composite (.prime (.exponent 6 (.palette 3 4 [149, 155, 164, 179, 232] []) .size) (.composite (.composite (.composite (.composite (.composite (.composite (.prime (.exponent 6 (.composite (.prime (.palette 3 4 [149, 153, 161, 175] [872542625, 1401124901, 1770368755, 2298951031]) .size)) .size) .size))))))))))))))) .size) (.composite (.prime (.exponent 5 (.palette 3 4 [141, 150, 164, 187, 242, 462] []) .size) (.prime (.exponent 5 (.palette 3 4 [140, 148, 160, 181, 216, 356] []) .size) (.composite (.prime (.exponent 5 (.palette 3 4 [140, 147, 157, 168, 191, 268] []) .size) (.prime (.exponent 5 (.palette 4 4 [139, 145, 150, 157, 169, 206] []) .size) (.composite (.prime (.exponent 5 (.palette 3 4 [138, 141, 143, 146, 150, 151] []) .size) .size))))))))))))))))))))))) .size) (.composite (.prime (.exponent 4 (.palette 3 4 [133, 147, 167, 199, 261, 428, 1821] []) .size) (.prime (.exponent 4 (.composite (.composite (.prime (.exponent 5 (.palette 4 4 [145, 162, 188, 235, 359, 1255] []) .size) (.composite (.prime (.exponent 5 (.palette 3 4 [143, 158, 179, 216, 314, 927] []) .size) (.composite (.composite (.prime (.exponent 5 (.palette 3 4 [142, 153, 170, 201, 277, 705] []) .size) (.composite (.composite (.composite (.prime (.exponent 5 (.composite (.prime (.exponent 6 (.palette 3 4 [149, 164, 189, 250, 556] []) .size) (.prime (.exponent 6 (.palette 3 4 [149, 162, 185, 236, 442] []) .size) (.composite (.prime (.exponent 6 (.palette 3 4 [148, 159, 179, 213, 347] []) .size) (.prime (.exponent 6 (.palette 4 4 [147, 157, 169, 192, 271] []) .size) (.composite (.prime (.exponent 6 (.palette 3 4 [146, 151, 159, 172, 212] []) .size) (.composite (.composite (.composite (.composite (.composite (.composite (.prime (.exponent 6 (.composite (.prime (.palette 3 4 [146, 149, 155, 161] [521611787, 2608058935, 241909457, 2328356605]) .size)) .size) .size))))))))))))))) .size) (.composite (.prime (.exponent 5 (.palette 3 4 [139, 148, 160, 182, 232, 424] []) .size) (.prime (.exponent 5 (.palette 3 4 [138, 146, 157, 175, 207, 327] []) .size) (.composite (.prime (.exponent 5 (.palette 3 4 [138, 144, 153, 164, 183, 246] []) .size) (.prime (.exponent 5 (.palette 4 4 [137, 143, 147, 153, 162, 189] []) .size) .size)))))))))))))))))) .size) (.composite (.composite (.prime (.exponent 4 (.palette 4 4 [131, 142, 156, 175, 211, 302, 856] []) .size) (.composite (.prime (.exponent 4 (.palette 3 4 [130, 139, 149, 165, 193, 260, 620] []) .size) (.composite (.composite (.prime (.exponent 4 (.palette 3 4 [129, 135, 143, 156, 177, 227, 456] []) .size) (.composite (.composite (.composite (.prime (.exponent 4 (.composite (.prime (.exponent 5 (.palette 3 4 [132, 139, 149, 166, 201, 319] []) .size) (.prime (.exponent 5 (.palette 3 4 [132, 138, 146, 160, 179, 246] []) .size) (.composite (.prime (.exponent 5 (.palette 3 4 [131, 136, 143, 149, 159, 185] []) .size) .size))))) .size) (.composite (.prime (.exponent 4 (.palette 3 4 [127, 131, 137, 145, 157, 176, 236] []) .size) (.prime (.exponent 4 (.palette 3 4 [126, 130, 135, 141, 146, 154, 174] []) .size) .size))))))))))))))))))))) _ (by decide) (by decide) (by decide)

theorem node2650 : (⟨[⟨3,1,true⟩,⟨5,2,true⟩,⟨13,1,true⟩,⟨19,1,true⟩],45,8⟩ : Box).ClosedBelow (10^21) :=
  sound (cuts := [(⟨[⟨3,1,true⟩,⟨5,2,true⟩,⟨13,1,true⟩,⟨19,1,true⟩,⟨61,1,true⟩,⟨67,1,false⟩],69,6⟩ : Box),(⟨[⟨3,1,true⟩,⟨5,2,true⟩,⟨13,1,true⟩,⟨19,1,true⟩],63,8⟩ : Box)]) (List.forall_mem_cons.mpr ⟨node2648,(List.forall_mem_cons.mpr ⟨node2649,(by simp)⟩)⟩) (.composite (.prime (.exponent 4 (.palette 3 4 [141, 166, 205, 278, 447, 1125, 17339] []) (.exponent 4 (.composite (.composite (.prime (.exponent 5 (.palette 3 4 [87, 95, 106, 124, 164, 368] []) .size) (.composite (.composite (.prime (.exponent 5 (.palette 3 4 [86, 92, 100, 112, 139, 247] []) .size) (.prime (.palette 3 4 [85, 90, 95, 104, 120, 175] []) (.composite (.composite (.prime (.exponent 5 (.composite (.prime (.exponent 6 (.palette 3 4 [87, 91, 96, 103, 120] []) .size) .size)) .size) .size)))))))))) .size)) (.composite (.composite (.prime (.exponent 4 (.palette 3 4 [139, 160, 195, 254, 390, 902, 10315] []) (.exponent 4 (.composite (.composite (.prime (.exponent 5 (.palette 3 4 [82, 88, 94, 103, 124, 194] []) .size) (.prime (.exponent 5 (.composite (.composite (.prime (.exponent 6 (.palette 3 4 [85, 90, 96, 107, 138] [6631920521, 33159602605, 281120171, 26808802255]) .size) (.composite (.prime (.palette 4 4 [85, 88, 91, 96, 104] [225487277]) .size))))) .size) .size)))) .size)) (.composite (.composite (.prime (.exponent 4 (.palette 3 4 [137, 157, 186, 236, 350, 739, 6587] []) (.exponent 4 (.prime (.exponent 5 (.composite (.composite (.prime (.exponent 6 (.palette 3 4 [82, 85, 90, 96, 111] [36371026281, 26356167309, 17220654923, 7205795951]) .size) .size))) .size) .size) .size)) (.prime (.exponent 4 (.composite (.composite (.prime (.cut 0) (.composite (.prime (.exponent 5 (.palette 3 4 [152, 176, 215, 296, 540, 3016] []) .size) (.prime (.exponent 5 (.composite (.composite (.prime (.exponent 6 (.palette 4 4 [172, 207, 274, 462, 2120] []) .size) (.composite (.prime (.exponent 6 (.palette 3 4 [170, 201, 256, 409, 1626] []) .size) (.composite (.composite (.prime (.exponent 6 (.palette 3 4 [168, 193, 240, 367, 1261] []) .size) (.composite (.composite (.composite (.prime (.exponent 6 (.composite (.prime (.exponent 7 (.palette 3 4 [187, 229, 335, 1030] []) .size) (.prime (.palette 4 4 [186, 224, 322, 920] [1305655293]) (.composite (.prime (.palette 4 4 [184, 220, 307, 746] [45903265]) (.prime (.palette 4 4 [184, 216, 282, 609] [1190818455]) (.composite (.prime (.exponent 7 (.palette 3 4 [182, 205, 257, 485] []) .size) (.composite (.composite (.composite (.composite (.composite (.composite (.prime (.exponent 7 (.palette 3 4 [177, 195, 234, 394] [91467186997, 57695735817, 139315756271, 105544305091]) .size) (.composite (.prime (.exponent 7 (.palette 3 4 [175, 190, 223, 336] []) .size) (.composite (.composite (.prime (.exponent 7 (.palette 3 4 [173, 187, 209, 291] []) .size) (.prime (.exponent 7 (.palette 3 4 [173, 182, 199, 254] [42067919685]) .size) (.composite (.composite (.composite (.composite (.prime (.palette 3 4 [170, 177, 188, 217] [1363561439, 573429083, 930154893, 140022537]) (.prime (.palette 3 4 [169, 174, 179, 193] [952642797, 79930401, 928173335, 55460939]) .size))))))))))))))))))))))))))) .size) (.composite (.prime (.exponent 6 (.palette 3 4 [164, 184, 221, 316, 884] []) .size) (.prime (.exponent 6 (.palette 3 4 [163, 182, 216, 298, 703] []) .size) (.composite (.prime (.exponent 6 (.palette 3 4 [162, 179, 209, 269, 552] []) .size) (.prime (.exponent 6 (.palette 4 4 [161, 177, 197, 243, 431] []) .size) (.composite (.prime (.exponent 6 (.palette 3 4 [160, 170, 186, 216, 338] []) .size) (.composite (.composite (.composite (.composite (.composite (.composite (.prime (.exponent 6 (.composite (.prime (.palette 3 4 [164, 174, 195, 256] [1515218567, 1459151011, 243424261, 187356705]) (.composite (.composite (.prime (.palette 3 4 [162, 171, 183, 222] [1136314157, 1603609569, 1200162903, 1667458315]) (.prime (.palette 4 4 [161, 166, 174, 194] [1428011743]) .size)))))) .size) (.composite (.prime (.exponent 6 (.palette 3 4 [156, 161, 169, 180, 215] []) .size) (.composite (.composite (.prime (.exponent 6 (.palette 3 4 [154, 158, 162, 168, 180] []) .size) .size)))))))))))))))))))))))))))))))) .size) (.composite (.composite (.prime (.exponent 5 (.palette 4 4 [149, 168, 197, 250, 393, 1502] []) .size) (.composite (.prime (.exponent 5 (.palette 3 4 [148, 164, 187, 230, 344, 1109] []) .size) (.composite (.composite (.prime (.exponent 5 (.palette 3 4 [146, 159, 178, 214, 303, 844] []) .size) (.composite (.composite (.composite (.prime (.exponent 5 (.composite (.prime (.exponent 6 (.palette 3 4 [155, 172, 201, 274, 665] []) .size) (.prime (.exponent 6 (.palette 3 4 [154, 169, 196, 259, 529] []) .size) (.composite (.prime (.exponent 6 (.palette 3 4 [153, 167, 190, 233, 416] []) .size) (.prime (.exponent 6 (.palette 4 4 [152, 164, 180, 210, 324] []) .size) (.composite (.prime (.exponent 6 (.palette 3 4 [151, 158, 169, 188, 254] []) .size) (.composite (.composite (.composite (.composite (.composite (.composite (.prime (.exponent 6 (.composite (.prime (.palette 4 4 [153, 158, 169, 193] [881256671]) (.composite (.composite (.prime (.palette 3 4 [151, 155, 159, 167] [2320912373, 803475401, 892989231, 2075823875]) .size))))) .size) (.composite (.prime (.exponent 6 (.palette 3 4 [147, 150, 154, 156, 162] []) .size) .size))))))))))))))))) .size) (.composite (.prime (.exponent 5 (.palette 3 4 [143, 153, 167, 193, 254, 508] []) .size) (.prime (.exponent 5 (.palette 3 4 [143, 151, 164, 186, 226, 391] []) .size) (.composite (.prime (.exponent 5 (.palette 3 4 [142, 149, 160, 174, 200, 294] []) .size) (.prime (.exponent 5 (.palette 4 4 [141, 148, 154, 162, 177, 226] []) .size) (.composite (.prime (.exponent 5 (.palette 3 4 [140, 143, 147, 150, 157, 165] []) .size) .size)))))))))))))))))))))))))) .size) (.cut 1)))))))))) _ (by decide) (by decide) (by decide)

theorem node2651 : (⟨[⟨3,1,true⟩,⟨5,2,true⟩,⟨13,1,true⟩,⟨19,1,true⟩],35,8⟩ : Box).ClosedBelow (10^21) :=
  sound (cuts := [(⟨[⟨3,1,true⟩,⟨5,2,true⟩,⟨13,1,true⟩,⟨19,1,true⟩,⟨43,1,true⟩,⟨61,1,true⟩],69,6⟩ : Box),(⟨[⟨3,1,true⟩,⟨5,2,true⟩,⟨13,1,true⟩,⟨19,1,true⟩,⟨43,1,true⟩],63,7⟩ : Box),(⟨[⟨3,1,true⟩,⟨5,2,true⟩,⟨13,1,true⟩,⟨19,1,true⟩],45,8⟩ : Box)]) (List.forall_mem_cons.mpr ⟨node2645,(List.forall_mem_cons.mpr ⟨node2647,(List.forall_mem_cons.mpr ⟨node2650,(by simp)⟩)⟩)⟩) (.composite (.prime (.exponent 4 (.palette 4 4 [146, 181, 241, 364, 692, 2372, 92306] []) (.exponent 4 (.palette 3 4 [87, 99, 117, 147, 207, 390, 2494] []) (.exponent 4 (.palette 3 4 [52, 54, 57, 59, 62, 64, 67] []) .size))) (.composite (.prime (.exponent 4 (.palette 3 4 [144, 176, 230, 332, 592, 1848, 50975] []) (.exponent 4 (.prime (.exponent 5 (.composite (.prime .primitive (.composite (.composite (.prime .primitive (.composite (.composite (.prime (.exponent 6 (.palette 3 4 [104, 120, 145, 208, 597] []) .size) (.prime (.exponent 6 (.composite (.composite (.prime .primitive (.composite (.prime .primitive (.prime .primitive (.composite (.composite (.prime .primitive (.composite (.prime .primitive (.composite (.composite (.prime .primitive (.composite (.composite (.composite (.prime .primitive .size)))))))))))))))))) .size) (.composite (.composite (.prime (.exponent 6 (.palette 3 4 [102, 111, 129, 164, 327] [13155735431, 12081947299, 17273143813, 16199355681]) .size) (.composite (.prime (.exponent 6 (.palette 3 4 [101, 109, 122, 148, 246] []) .size) (.prime (.exponent 6 (.composite (.composite (.prime .primitive (.composite (.prime .primitive (.palette 3 4 [100, 103, 105, 108, 113] [9348500141, 7786049633, 2317472855, 755022347])))))) .size) (.composite (.composite (.prime (.exponent 6 (.palette 4 4 [98, 103, 108, 114, 130] []) .size) .size)))))))))))))))))) .size) (.composite (.prime (.exponent 5 (.palette 3 4 [93, 105, 121, 153, 231, 752] []) .size) (.composite (.composite (.prime (.exponent 5 (.palette 3 4 [91, 100, 113, 135, 188, 484] []) .size) (.composite (.composite (.prime (.exponent 5 (.palette 3 4 [90, 97, 107, 123, 160, 325] []) .size) (.prime (.exponent 5 (.composite (.composite (.prime (.exponent 6 (.palette 3 4 [95, 102, 114, 138, 231] [17089483569, 9783843957, 22045892259, 14740252647]) .size) (.composite (.prime (.exponent 6 (.palette 3 4 [94, 100, 108, 124, 174] []) .size) (.prime (.exponent 6 (.palette 3 4 [93, 97, 103, 111, 127] [4862721531, 24313607655, 10051937505, 2056233101]) .size) .size)))))) .size) (.composite (.composite (.prime (.exponent 5 (.composite (.prime (.exponent 6 (.palette 3 4 [92, 98, 105, 118, 158] []) .size) (.prime (.exponent 6 (.palette 3 4 [91, 95, 100, 106, 115] [4361181253, 21805906265, 22657019423, 9999032243]) .size) .size))) .size) (.composite (.prime (.exponent 5 (.palette 3 4 [87, 90, 94, 98, 103, 109] []) .size) .size))))))))))))))) .size)) (.prime (.exponent 4 (.composite (.prime (.exponent 5 (.palette 3 4 [172, 219, 304, 519, 1445, 29436] []) (.exponent 5 (.composite (.composite (.prime (.exponent 6 (.palette 3 4 [101, 116, 143, 210, 626] []) .size) (.composite (.composite (.prime (.exponent 6 (.palette 3 4 [99, 112, 133, 182, 454] []) .size) (.prime (.palette 3 4 [98, 108, 125, 163, 339] []) (.composite (.composite (.prime (.exponent 6 (.composite (.prime .primitive (.prime .primitive (.palette 4 4 [96, 101, 108, 120, 149] [5462107159])))) .size) (.composite (.prime (.exponent 6 (.palette 3 4 [95, 102, 111, 129, 187] []) .size) (.prime (.exponent 6 (.palette 3 4 [95, 99, 105, 115, 137] [15763287773, 2271421393, 18837403623, 5345537243]) .size) .size))))))))))))) .size)) (.composite (.composite (.prime (.exponent 5 (.palette 3 4 [169, 209, 284, 461, 1176, 18952] []) (.exponent 5 (.composite (.composite (.prime (.exponent 6 (.palette 3 4 [94, 105, 122, 161, 357] []) .size) (.prime (.exponent 6 (.palette 4 4 [93, 102, 115, 145, 267] [21398207377]) .size) (.composite (.composite (.prime (.exponent 6 (.palette 3 4 [92, 98, 108, 127, 196] [9376634095, 17141685163, 29448621245, 7472187001]) .size) (.composite (.prime (.exponent 6 (.palette 3 4 [91, 96, 102, 114, 147] []) .size) (.prime (.exponent 6 (.palette 3 4 [90, 93, 97, 102, 108] [3393403045, 16967015225, 32108923839, 13316802003]) .size) .size)))))))))) .size)) (.composite (.composite (.prime (.exponent 5 (.palette 3 4 [166, 203, 268, 418, 1002, 12714] []) (.exponent 5 (.prime (.exponent 6 (.palette 3 4 [90, 96, 107, 130, 215] [22423072113, 11498383797, 23570463075, 12645774759]) .size) (.composite (.composite (.prime (.exponent 6 (.palette 3 4 [88, 93, 101, 114, 158] [20721844111, 30039818187, 25868026269, 35186000345]) .size) (.composite (.prime (.exponent 6 (.palette 3 4 [87, 91, 95, 103, 119] []) .size) .size)))))) .size)) (.prime (.exponent 5 (.composite (.composite (.prime (.exponent 6 (.composite (.prime .primitive (.prime .primitive (.composite (.composite (.prime .primitive (.composite (.prime .primitive (.composite (.composite (.prime .primitive (.composite (.composite (.composite (.prime (.exponent 7 (.palette 3 4 [237, 315, 551, 2844] [50142949027, 61358198063, 5933296153, 17148545189]) .size) (.composite (.prime (.exponent 7 (.palette 3 4 [234, 309, 525, 2531] []) .size) (.prime (.exponent 7 (.palette 3 4 [233, 303, 505, 2262] []) .size) (.composite (.prime (.exponent 7 (.palette 3 4 [231, 297, 482, 1835] []) .size) (.prime (.exponent 7 (.palette 3 4 [230, 292, 443, 1498] [13749045931]) .size) (.composite (.prime (.exponent 7 (.palette 3 4 [228, 277, 404, 1192] []) .size) (.composite (.composite (.composite (.composite (.composite (.composite (.prime (.exponent 7 (.palette 3 4 [221, 264, 367, 969] [46564566717, 67940942257, 60317310983, 81693686523]) .size) (.composite (.prime (.exponent 7 (.palette 3 4 [220, 257, 350, 826] []) .size) (.composite (.composite (.prime (.exponent 7 (.palette 3 4 [217, 252, 329, 716] []) .size) (.prime (.exponent 7 (.palette 3 4 [216, 245, 313, 625] [5323249485]) .size) (.composite (.composite (.composite (.composite (.prime (.exponent 7 (.palette 3 4 [213, 239, 294, 533] []) .size) (.prime (.exponent 7 (.palette 4 4 [212, 234, 281, 475] []) .size) (.composite (.composite (.prime (.exponent 7 (.palette 3 4 [210, 228, 268, 415] [47053069279, 31739261787, 79903977869, 64590170377]) .size) (.composite (.composite (.prime (.exponent 7 (.palette 3 4 [208, 224, 255, 364] [72427308641, 45254158309, 2961862963, 81416174263]) .size) (.composite (.prime (.exponent 7 (.palette 3 4 [207, 219, 243, 328] []) .size) (.composite (.composite (.prime (.exponent 7 (.palette 3 4 [205, 214, 234, 286] []) .size) (.composite (.composite (.prime (.palette 4 4 [203, 211, 222, 257] [477718193]) (.prime (.exponent 7 (.palette 3 4 [202, 207, 214, 233] []) .size) (.composite (.composite (.composite (.composite (.prime (.palette 3 4 [200, 202, 205, 212] [228518397, 498522097, 477430215, 103364027]) .size)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (.exponent 6 (.palette 3 4 [85, 89, 95, 105, 134] []) .size)) (.cut 0)))) (.exponent 5 (.palette 3 4 [83, 87, 91, 99, 110, 148] []) .size)) (.cut 1)))))))))) (.exponent 4 (.palette 3 4 [83, 92, 103, 118, 148, 220, 684] []) .size)) (.cut 2)))))) _ (by decide) (by decide) (by decide)

theorem node2652 : (⟨[⟨3,1,true⟩,⟨5,2,true⟩,⟨13,1,true⟩,⟨37,1,true⟩,⟨43,1,false⟩],45,7⟩ : Box).ClosedBelow (10^21) :=
  sound (cuts := []) (by simp) (.exponent 4 (.composite (.prime (.exponent 5 (.palette 4 4 [154, 191, 257, 415, 1035, 15115] []) (.exponent 5 (.palette 3 4 [81, 88, 98, 115, 151, 321] []) .size)) (.composite (.composite (.prime (.exponent 5 (.palette 4 4 [151, 183, 241, 369, 842, 9732] []) (.exponent 5 (.composite (.composite (.prime (.exponent 6 (.palette 3 4 [82, 89, 98, 115, 183] []) .size) (.prime (.palette 4 4 [82, 86, 92, 104, 137] [3771020859, 2234862503]) (.composite (.composite (.prime (.exponent 6 (.palette 3 4 [80, 83, 87, 91, 100] [98627612837, 210593953721, 205337437213, 45667574203, 269600255971, 40411057695, 264343739463]) .size) .size))))))) .size)) (.composite (.composite (.prime (.exponent 5 (.palette 3 4 [148, 178, 227, 335, 718, 6529] []) (.exponent 5 (.prime (.exponent 6 (.palette 3 4 [78, 82, 86, 93, 110] [187311243067, 299315362471, 222095106627, 270444637605, 175832449981, 193224381761, 98612194137]) .size) .size) .size)) (.prime (.exponent 5 (.composite (.composite (.prime (.exponent 6 (.composite (.prime (.exponent 7 (.palette 3 4 [217, 312, 620, 4641] [46981780973]) .size) (.prime (.exponent 7 (.palette 3 4 [215, 301, 574, 3702] []) .size) (.composite (.composite (.prime (.exponent 7 (.palette 3 4 [211, 288, 519, 2786] [18924501419, 94622507095, 65869658033, 43669040733]) .size) (.composite (.prime (.palette 4 4 [208, 277, 469, 2179] [5873035803, 4890523271]) (.composite (.composite (.prime (.palette 4 4 [205, 263, 425, 1756] [5752096937, 4285828941]) (.composite (.composite (.composite (.prime (.exponent 7 (.palette 3 4 [200, 252, 395, 1460] [56497853025, 282489265125, 213188194169, 570263511551, 422617270023, 500962440595, 353316199067]) .size) (.composite (.prime (.palette 4 4 [198, 247, 376, 1300] [3675320365, 20610017]) (.prime (.exponent 7 (.palette 3 4 [197, 242, 362, 1161] []) .size) (.composite (.prime (.palette 4 4 [195, 238, 345, 942] [4441351811, 3850767247]) (.prime (.exponent 7 (.palette 3 4 [195, 233, 317, 769] [19104838073, 95524190365, 93770710203, 35579455903]) .size) (.composite (.prime (.palette 4 4 [193, 222, 289, 612] [5613362001, 3592154261]) (.composite (.composite (.composite (.composite (.composite (.composite (.prime (.palette 3 4 [187, 211, 263, 497] [5283636927, 1943528891, 3598980519, 215065313, 5772177113, 1870516941, 1308964805]) (.composite (.prime (.exponent 7 (.palette 3 4 [186, 206, 251, 424] [229107490153]) .size) .ratio)))))))))))))))))))))))))))))))) .size) (.composite (.prime (.exponent 6 (.palette 4 4 [171, 212, 295, 557, 3493] []) .size) (.prime (.exponent 6 (.palette 3 4 [170, 206, 280, 498, 2557] []) .size) (.composite (.composite (.prime (.exponent 6 (.composite (.prime (.exponent 7 (.palette 3 4 [200, 262, 432, 1848] []) .size) (.composite (.composite (.prime (.exponent 7 (.palette 3 4 [196, 249, 391, 1489] []) .size) (.composite (.composite (.composite (.prime (.exponent 7 (.palette 3 4 [192, 239, 364, 1238] [59646135137, 16052291813, 4563032115, 102058380727]) .size) (.composite (.prime (.exponent 7 (.palette 3 4 [190, 234, 346, 1102] []) .size) (.prime (.exponent 7 (.palette 3 4 [189, 229, 333, 985] []) .size) (.composite (.prime (.exponent 7 (.palette 3 4 [188, 225, 318, 799] []) .size) (.prime (.exponent 7 (.palette 3 4 [187, 221, 292, 652] [15262468281]) .size) (.composite (.prime (.exponent 7 (.palette 3 4 [185, 210, 266, 519] []) .size) .ratio))))))))))))))))) .size) (.composite (.prime (.exponent 6 (.palette 4 4 [166, 194, 245, 382, 1417] []) .size) (.composite (.composite (.prime (.exponent 6 (.palette 3 4 [164, 187, 229, 343, 1099] []) .size) (.composite (.composite (.composite (.prime (.exponent 6 (.composite (.prime (.palette 3 4 [181, 218, 312, 897] [6659166887, 6841610947, 7753831247, 6537565049, 6902453169, 7449785349, 7814673469]) (.prime (.palette 4 4 [180, 214, 301, 802] [1307507877, 6537539385]) (.composite (.prime (.palette 3 4 [178, 210, 287, 650] [7357110505, 1513254541, 7566272705, 2297612791, 8246049855, 8350630955, 5480993523]) (.prime (.palette 4 4 [177, 206, 263, 531] [4147926543, 3103483723]) .ratio)))))) .size) (.composite (.prime (.exponent 6 (.palette 4 4 [159, 178, 211, 295, 770] []) .size) (.prime (.exponent 6 (.palette 3 4 [159, 175, 206, 279, 613] []) .size) (.composite (.prime (.exponent 6 .ratio .size) .ratio))))))))))))))))))))))) .size) (.composite (.composite (.prime (.exponent 5 (.composite (.prime (.exponent 6 (.palette 4 4 [168, 207, 286, 532, 3181] []) .size) (.prime (.exponent 6 (.palette 3 4 [167, 202, 271, 475, 2328] []) .size) (.composite (.composite (.prime (.exponent 6 (.composite (.prime (.palette 4 4 [195, 254, 412, 1682] [1542627173]) (.composite (.composite (.prime (.exponent 7 (.palette 3 4 [192, 241, 373, 1356] []) .size) (.composite (.composite (.composite (.prime (.exponent 7 (.palette 3 4 [188, 231, 347, 1128] [6822097439, 34110487195, 129619851341, 2165256393]) .size) (.composite (.prime (.exponent 7 (.palette 3 4 [186, 227, 330, 1003] []) .size) (.prime (.palette 3 4 [185, 222, 318, 897] [1503701225, 1202465933, 148142411, 1425917167]) (.composite (.prime (.exponent 7 (.palette 3 4 [183, 218, 303, 727] []) .size) (.prime (.exponent 7 (.palette 3 4 [182, 214, 279, 594] [13956677831]) .size) .ratio))))))))))))))) .size) (.composite (.prime (.exponent 6 (.palette 4 4 [163, 189, 237, 364, 1290] []) .size) (.composite (.composite (.prime (.exponent 6 (.palette 3 4 [160, 182, 222, 327, 1001] []) .size) (.composite (.composite (.composite (.prime (.exponent 6 (.composite (.prime (.palette 3 4 [177, 212, 298, 817] [7502075993, 8496070333, 3794605489, 6682351623, 8670340303, 1980886779, 3968875459]) (.prime (.palette 3 4 [176, 208, 287, 730] [5478455771, 8049405767, 1561282659, 7867161413, 3337624861, 1379038305, 6520938297]) (.composite (.prime (.palette 3 4 [174, 204, 274, 592] [4821717399, 4765713907, 4485696447, 3505635337, 3393628353, 3225617877, 3113610893]) .ratio))))) .size) (.composite (.prime (.exponent 6 (.palette 4 4 [156, 174, 205, 281, 701] []) .size) (.prime (.exponent 6 (.palette 3 4 [156, 171, 200, 266, 558] []) .size) .ratio)))))))))))))))))) .size) (.composite (.prime (.exponent 5 (.palette 4 4 [144, 165, 199, 266, 461, 2197] []) .size) (.prime (.exponent 5 (.palette 3 4 [143, 162, 191, 247, 394, 1544] []) .size) (.composite (.composite (.prime (.exponent 5 (.composite (.prime (.exponent 6 (.palette 3 4 [157, 182, 224, 335, 1094] []) .size) (.composite (.composite (.prime (.exponent 6 (.palette 3 4 [155, 175, 210, 301, 849] []) .size) (.composite (.composite (.composite (.prime (.exponent 6 (.composite (.prime (.palette 4 4 [169, 200, 274, 693] [875525977]) (.prime (.palette 4 4 [169, 196, 264, 619] [129439451]) .ratio))) .size) (.composite (.prime (.exponent 6 (.palette 3 4 [151, 167, 194, 259, 595] []) .size) .ratio))))))))))) .size) (.composite (.prime (.exponent 5 (.palette 4 4 [140, 154, 173, 207, 294, 808] []) .size) (.composite (.composite (.prime (.exponent 5 (.palette 3 4 [139, 149, 164, 192, 259, 615] []) .size) .ratio))))))))))))))))))))))) (.exponent 4 (.palette 4 4 [76, 82, 90, 100, 118, 157, 351] []) .size)) _ (by decide) (by decide) (by decide)

theorem node2653 : (⟨[⟨3,1,true⟩,⟨5,2,true⟩,⟨13,1,true⟩],39,9⟩ : Box).ClosedBelow (10^21) :=
  sound (cuts := []) (by simp) (.composite (.prime (.exponent 3 (.palette 4 4 [112, 128, 152, 187, 250, 401, 984, 13641] []) (.exponent 3 (.prime (.exponent 4 (.composite (.prime (.exponent 5 (.palette 4 4 [81, 89, 99, 116, 153, 332] []) .size) (.composite (.composite (.prime (.exponent 5 (.palette 4 4 [80, 85, 92, 103, 125, 214] []) .size) (.composite (.composite (.prime (.exponent 5 (.palette 3 4 [78, 83, 87, 93, 106, 143] []) .size) (.prime (.exponent 5 (.composite (.composite (.prime (.palette 4 4 [80, 83, 87, 92, 102] [2048469525, 2082550441]) .size))) .size) .size))))))))) .size) (.composite (.prime (.exponent 4 (.palette 4 4 [74, 79, 83, 90, 100, 119, 195] []) .size) (.composite (.composite (.prime (.exponent 4 (.palette 4 4 [73, 76, 79, 83, 87, 95, 116] []) .size) .size)))))) .size)) (.prime (.exponent 3 (.composite (.prime (.exponent 4 (.palette 4 4 [126, 145, 174, 227, 341, 747, 7661] []) (.exponent 4 (.composite (.composite (.prime (.exponent 5 (.palette 4 4 [76, 80, 86, 94, 109, 163] []) .size) (.composite (.composite (.prime (.exponent 5 (.palette 3 4 [75, 78, 81, 85, 92, 109] []) .size) .size)))))) .size)) (.composite (.composite (.prime (.exponent 4 (.palette 4 4 [123, 140, 165, 207, 297, 600, 4558] []) (.exponent 4 (.composite (.composite (.prime (.exponent 5 (.palette 3 4 [72, 74, 77, 79, 82, 86] []) .size) .size))) .size)) (.composite (.composite (.prime (.exponent 4 (.palette 3 4 [122, 137, 158, 193, 267, 491, 2910] []) .size) (.prime (.exponent 4 (.composite (.composite (.prime (.exponent 5 (.composite (.prime (.exponent 6 (.palette 4 4 [152, 183, 242, 414, 1929] []) .size) (.prime (.exponent 6 (.composite (.composite (.prime (.palette 4 4 [178, 230, 370, 1412] [10293929523, 3808475903, 7127086587]) (.composite (.prime (.palette 3 4 [176, 221, 334, 1104] [3911968943, 7644551787, 2476880151, 2262968817, 9728134505, 9010590109, 4560462869]) (.composite (.composite (.prime (.exponent 7 (.palette 3 4 [173, 209, 302, 890] []) .size) (.composite (.composite (.composite (.prime (.palette 3 4 [169, 201, 281, 740] [10103448797, 2856072273, 2365068437, 6604201475, 4024741355, 6113197639, 3533737519]) .ratio)))))))))))) .size) (.composite (.composite (.prime (.exponent 6 (.composite (.prime (.palette 4 4 [172, 215, 321, 1020] [1483372685, 2264304321]) (.composite (.composite (.prime (.exponent 7 (.palette 3 4 [169, 204, 291, 822] []) .size) .ratio))))) .size) (.composite (.prime (.exponent 6 (.palette 4 4 [147, 167, 201, 283, 782] []) .size) .ratio)))))))) .size) (.composite (.prime (.exponent 5 (.palette 4 4 [132, 149, 175, 225, 359, 1332] []) .size) (.prime (.exponent 5 (.composite (.composite (.prime (.exponent 6 (.composite (.prime (.palette 4 4 [169, 209, 307, 936] [1630289839, 2544252523]) .ratio)) .size) .ratio))) .size) .ratio)))))) .size) (.composite (.composite (.prime (.exponent 4 (.composite (.prime (.exponent 5 (.palette 4 4 [130, 147, 171, 218, 343, 1213] []) .size) (.prime (.exponent 5 (.composite (.composite (.prime (.exponent 6 (.composite (.prime (.exponent 7 (.palette 3 4 [165, 202, 293, 852] []) .size) .ratio)) .size) .ratio))) .size) .ratio))) .size) (.composite (.prime (.exponent 4 (.palette 4 4 [118, 128, 142, 162, 199, 285, 804] []) .size) .ratio)))))))))))))) (.exponent 3 (.palette 4 4 [69, 73, 77, 82, 88, 97, 114, 178] []) .size)) (.composite (.prime (.exponent 3 (.palette 4 4 [110, 122, 138, 162, 203, 288, 573, 4170] []) (.exponent 3 (.composite (.composite (.prime (.exponent 4 (.palette 4 4 [70, 72, 75, 77, 79, 83, 88] []) .size) .size))) .size)) (.composite (.composite (.prime (.exponent 3 (.palette 4 4 [108, 118, 132, 151, 183, 249, 442, 2361] []) .size) (.composite (.composite (.prime (.exponent 3 (.palette 3 4 [107, 116, 127, 143, 169, 218, 353, 1406] []) .size) .ratio))))))))))) _ (by decide) (by decide) (by decide)

theorem node2654 : (⟨[⟨3,1,true⟩,⟨5,2,true⟩,⟨13,1,true⟩,⟨23,1,false⟩],25,8⟩ : Box).ClosedBelow (10^21) :=
  sound (cuts := []) (by simp) (.exponent 3 (.palette 4 4 [120, 147, 191, 266, 425, 912, 4022, 305267] []) (.exponent 3 (.composite (.composite (.prime (.exponent 4 (.palette 3 4 [94, 113, 142, 194, 320, 838, 13272] []) (.exponent 4 (.palette 3 4 [58, 64, 72, 83, 104, 155, 457] []) .size)) (.prime (.palette 3 4 [93, 109, 132, 175, 273, 620, 6523] []) (.composite (.composite (.prime (.exponent 4 (.composite (.prime (.exponent 5 (.palette 4 4 [104, 124, 158, 228, 449, 3315] []) (.exponent 5 (.palette 4 4 [56, 59, 62, 66, 70, 80] [9723175157, 17188093889, 23084905653]) .size)) (.prime (.exponent 5 (.composite (.prime (.exponent 6 (.palette 4 4 [120, 148, 202, 368, 2028] []) .size) (.composite (.composite (.prime (.exponent 6 (.palette 4 4 [118, 140, 185, 308, 1343] []) .size) (.composite (.composite (.prime (.exponent 6 (.palette 3 4 [115, 135, 171, 266, 975] []) .size) (.prime (.exponent 6 (.composite (.composite (.prime .primitive (.composite (.prime .primitive (.prime .primitive (.composite (.composite (.prime .primitive (.composite (.prime .primitive (.composite (.composite (.prime .primitive (.composite (.composite (.composite (.prime .primitive (.composite (.prime .primitive (.palette 3 4 [114, 118, 121, 128, 147] [23183394579, 16398703583, 32234383259, 13020560141, 49210312805, 28856239817, 15286857825]))))))))))))))))))))) .size) (.composite (.composite (.prime (.exponent 6 (.palette 5 4 [112, 126, 151, 210, 535] [480107949, 2400539745]) .size) (.composite (.prime (.exponent 6 (.palette 4 4 [111, 123, 143, 189, 402] []) .size) (.prime (.exponent 6 (.palette 3 4 [110, 120, 136, 169, 294] []) .size) (.composite (.composite (.prime (.palette 3 4 [109, 116, 127, 146, 213] []) (.composite (.prime (.exponent 6 (.palette 4 4 [107, 113, 119, 129, 163] []) .size) (.composite (.composite (.prime (.exponent 6 (.palette 3 4 [106, 109, 111, 116, 126] []) .size) .size))))))))))))))))))))))) .size) (.composite (.prime (.exponent 5 (.palette 4 4 [101, 116, 137, 180, 295, 1228] []) .size) (.composite (.composite (.prime (.exponent 5 (.palette 4 4 [99, 110, 128, 160, 240, 791] []) .size) (.composite (.composite (.prime (.exponent 5 (.palette 3 4 [98, 107, 121, 145, 204, 530] []) .size) (.prime (.exponent 5 (.composite (.composite (.prime (.exponent 6 (.palette 3 4 [105, 115, 135, 176, 377] [34661020475, 19504140711, 20620222723, 62976750181, 32662990653, 64092832193, 33779072665]) .size) (.composite (.prime (.exponent 6 (.palette 4 4 [103, 113, 128, 158, 284] []) .size) (.prime (.exponent 6 (.palette 3 4 [103, 110, 121, 142, 207] []) .size) (.composite (.composite (.prime (.palette 3 4 [101, 106, 113, 123, 150] []) (.composite (.prime (.palette 4 4 [100, 103, 106, 108, 115] [511027627, 293359287, 335907011]) .size))))))))))) .size) (.composite (.composite (.prime (.exponent 5 (.composite (.prime (.exponent 6 (.palette 3 4 [101, 110, 124, 151, 258] [27449207075]) .size) (.prime (.exponent 6 (.palette 3 4 [101, 107, 117, 135, 189] []) .size) (.composite (.composite (.prime (.palette 3 4 [99, 104, 110, 117, 136] []) .size)))))) .size) (.composite (.prime (.exponent 5 (.palette 4 4 [95, 100, 106, 115, 131, 178] []) .size) (.prime (.exponent 5 (.palette 3 4 [94, 98, 102, 107, 112, 125] []) .size) .size)))))))))))))))))) (.exponent 4 (.palette 4 4 [54, 57, 60, 64, 68, 73, 89] []) .size)) (.composite (.prime (.exponent 4 (.palette 4 4 [89, 101, 118, 144, 195, 350, 1830] []) .size) (.prime (.exponent 4 (.composite (.prime (.exponent 5 (.palette 4 4 [99, 112, 132, 171, 273, 1057] []) .size) (.composite (.composite (.prime (.exponent 5 (.palette 4 4 [97, 107, 123, 152, 222, 680] []) .size) (.composite (.composite (.prime (.exponent 5 (.palette 3 4 [95, 104, 116, 138, 189, 456] []) .size) (.prime (.exponent 5 (.composite (.composite (.prime (.exponent 6 (.palette 3 4 [101, 111, 128, 164, 324] [47708431765, 60456834793, 35156187917, 80167916875, 16622060915, 54867269999, 80364076055]) .size) (.composite (.prime (.exponent 6 (.palette 3 4 [100, 109, 121, 147, 244] [23974889171]) .size) (.prime (.exponent 6 (.palette 4 4 [100, 106, 115, 131, 178] [53150661703, 71954573539, 69074765231]) .size) (.composite (.composite (.prime (.palette 3 4 [98, 103, 108, 114, 129] []) .size))))))))) .size) (.composite (.composite (.prime (.exponent 5 (.composite (.prime (.exponent 6 (.palette 3 4 [98, 106, 118, 140, 222] [27335521709]) .size) (.prime (.exponent 6 (.palette 3 4 [98, 103, 112, 125, 162] [79882029049, 80579968349, 84069664849, 43145239783, 44541118383, 46634936283, 48030814883]) .size) (.composite (.composite (.prime (.palette 3 4 [96, 100, 104, 109, 117] []) .size)))))) .size) (.composite (.prime (.exponent 5 (.palette 4 4 [92, 97, 102, 109, 122, 153] []) .size) (.prime (.exponent 5 (.composite (.composite (.prime (.palette 3 4 [95, 98, 101, 104, 108] []) .size))) .size) .size))))))))))))))) .size) (.composite (.prime (.exponent 4 (.palette 4 4 [88, 95, 105, 121, 147, 213, 622] []) .size) (.composite (.composite (.prime (.exponent 4 (.palette 4 4 [86, 92, 100, 110, 128, 171, 370] []) .size) (.composite (.composite (.prime (.exponent 4 (.palette 3 4 [85, 90, 95, 103, 115, 140, 236] []) .size) (.prime (.exponent 4 (.composite (.composite (.prime (.exponent 5 (.composite (.prime (.exponent 6 (.palette 3 4 [92, 97, 105, 118, 156] [34191792443]) .size) (.prime (.palette 3 4 [91, 95, 99, 105, 114] [518961455, 571110411, 831855191, 732613489, 836911401, 993358269, 1097656181]) .size))) .size) (.composite (.prime (.exponent 5 (.palette 4 4 [87, 90, 93, 97, 102, 108] []) .size) .size))))) .size) .size))))))))))))))))))) (.exponent 3 (.palette 3 4 [55, 60, 67, 75, 88, 112, 174, 577] []) .size))) _ (by decide) (by decide) (by decide)

theorem node2655 : (⟨[⟨3,1,true⟩,⟨5,2,true⟩,⟨13,1,true⟩],21,9⟩ : Box).ClosedBelow (10^21) :=
  sound (cuts := [(⟨[⟨3,1,true⟩,⟨5,2,true⟩,⟨13,1,true⟩,⟨23,1,false⟩],25,8⟩ : Box),(⟨[⟨3,1,true⟩,⟨5,2,true⟩,⟨13,1,true⟩,⟨37,1,true⟩,⟨43,1,false⟩],45,7⟩ : Box),(⟨[⟨3,1,true⟩,⟨5,2,true⟩,⟨13,1,true⟩],39,9⟩ : Box)]) (List.forall_mem_cons.mpr ⟨node2654,(List.forall_mem_cons.mpr ⟨node2652,(List.forall_mem_cons.mpr ⟨node2653,(by simp)⟩)⟩)⟩) (.composite (.prime (.cut 0) (.composite (.composite (.prime (.exponent 3 (.palette 3 4 [117, 141, 177, 237, 363, 719, 2649, 119002] []) (.exponent 3 (.palette 3 4 [76, 87, 101, 120, 156, 234, 492, 4103] []) (.exponent 3 (.palette 3 4 [50, 54, 57, 61, 67, 76, 91, 141] []) .size))) (.prime (.palette 3 4 [116, 136, 167, 219, 322, 588, 1857, 56574] []) (.composite (.composite (.prime (.exponent 3 (.composite (.prime (.exponent 4 (.palette 4 4 [131, 158, 201, 281, 474, 1324, 26176] []) (.exponent 4 (.prime (.exponent 5 (.composite (.prime (.exponent 6 (.palette 3 4 [96, 111, 137, 206, 638] [32840325235]) .size) (.composite (.composite (.prime (.exponent 6 (.palette 3 4 [93, 105, 126, 173, 422] [13930331273]) .size) (.composite (.composite (.prime (.exponent 6 (.palette 3 4 [91, 101, 116, 149, 306] []) .size) (.prime (.exponent 6 (.palette 3 4 [91, 98, 109, 134, 229] [122136717459, 145575147807, 107731153051, 130313317901, 22154032101, 92469323145, 139346183841]) .size) (.composite (.composite (.prime (.exponent 6 (.palette 3 4 [89, 94, 103, 118, 168] [8413942701, 42069713505, 40308922981, 119165978419, 16437875483, 117405187895, 14677084959]) .size) (.composite (.prime (.palette 4 4 [88, 92, 97, 106, 126] [684705089, 922942437]) .size)))))))))))))) .size) (.composite (.prime (.exponent 5 (.palette 4 4 [83, 92, 102, 122, 165, 386] []) .size) (.composite (.composite (.prime (.exponent 5 (.palette 4 4 [82, 87, 96, 108, 134, 248] []) .size) (.composite (.composite (.prime (.exponent 5 (.palette 3 4 [80, 85, 90, 98, 114, 167] []) .size) (.prime (.exponent 5 (.composite (.composite (.prime (.palette 4 4 [83, 86, 91, 99, 118] [2551067227, 2184689783]) .size))) .size) .size)))))))))) .size)) (.prime (.cut 1) (.composite (.prime (.exponent 4 (.palette 4 4 [128, 149, 179, 235, 358, 806, 8903] []) (.exponent 4 (.palette 3 4 [74, 78, 83, 90, 99, 117, 189] []) .size)) (.composite (.composite (.prime (.exponent 4 (.palette 4 4 [126, 143, 170, 215, 312, 646, 5297] []) (.exponent 4 (.composite (.composite (.prime (.exponent 5 (.palette 3 4 [74, 77, 79, 83, 88, 99] []) .size) .size))) .size)) (.composite (.composite (.prime (.exponent 4 (.palette 3 4 [124, 140, 162, 200, 280, 529, 3382] []) .size) (.prime (.exponent 4 (.composite (.composite (.prime (.exponent 5 (.composite (.prime (.exponent 6 (.palette 4 4 [157, 190, 254, 446, 2242] []) .size) (.prime (.exponent 6 (.palette 3 4 [156, 185, 241, 399, 1641] []) .size) (.composite (.composite (.prime (.exponent 6 (.composite (.prime (.exponent 7 (.palette 3 4 [179, 226, 346, 1186] []) .size) (.composite (.composite (.prime (.palette 3 4 [176, 215, 313, 955] [2093397601, 1567113189, 1950086451, 1423802039]) (.composite (.composite (.composite (.prime (.exponent 7 (.palette 3 4 [172, 206, 291, 795] [56466886233, 64287498173, 200683106459, 208503718399]) .size) (.composite (.prime (.exponent 7 (.palette 3 4 [170, 202, 277, 707] []) .size) .ratio))))))))))) .size) (.composite (.prime (.exponent 6 (.palette 4 4 [152, 174, 211, 306, 909] []) .size) (.composite (.composite (.prime (.exponent 6 (.palette 3 4 [150, 167, 198, 274, 705] []) .size) .ratio))))))))))) .size) (.composite (.prime (.exponent 5 (.palette 4 4 [136, 154, 182, 237, 387, 1548] []) .size) (.prime (.exponent 5 (.palette 3 4 [135, 151, 175, 220, 331, 1088] []) .size) (.composite (.composite (.prime (.exponent 5 (.composite (.prime (.exponent 6 (.palette 3 4 [147, 167, 200, 281, 771] []) .size) .ratio)) .size) .ratio))))))))) .size) (.composite (.composite (.prime (.exponent 4 (.composite (.prime (.exponent 5 (.palette 4 4 [134, 151, 178, 230, 369, 1410] []) .size) (.prime (.exponent 5 (.palette 3 4 [133, 148, 171, 213, 316, 991] []) .size) (.composite (.composite (.prime (.exponent 5 (.composite (.prime (.exponent 6 (.palette 3 4 [144, 163, 194, 269, 702] []) .size) .ratio)) .size) .ratio)))))) .size) (.composite (.prime (.exponent 4 (.palette 4 4 [121, 132, 146, 168, 209, 307, 935] []) .size) .ratio))))))))))))))))) (.exponent 3 (.palette 4 4 [72, 78, 86, 98, 114, 142, 217, 707] []) .size)) (.cut 2)))))))))) _ (by decide) (by decide) (by decide)

theorem node2656 : (⟨[⟨3,1,true⟩,⟨5,2,true⟩,⟨13,1,true⟩],15,9⟩ : Box).ClosedBelow (10^21) :=
  sound (cuts := [(⟨[⟨3,1,true⟩,⟨5,2,true⟩,⟨13,1,true⟩,⟨17,2,true⟩],25,8⟩ : Box),(⟨[⟨3,1,true⟩,⟨5,2,true⟩,⟨13,1,true⟩,⟨19,1,true⟩],35,8⟩ : Box),(⟨[⟨3,1,true⟩,⟨5,2,true⟩,⟨13,1,true⟩],21,9⟩ : Box)]) (List.forall_mem_cons.mpr ⟨node2644,(List.forall_mem_cons.mpr ⟨node2651,(List.forall_mem_cons.mpr ⟨node2655,(by simp)⟩)⟩)⟩) (.composite (.prime (.exponent 3 (.palette 4 4 [125, 163, 227, 343, 626, 1607, 10061, 2354243] []) (.exponent 3 (.prime (.exponent 4 (.composite (.prime .primitive (.composite (.composite (.prime .primitive (.prime .primitive (.composite (.composite (.prime .primitive (.composite (.prime .primitive (.prime .primitive (.composite (.prime .primitive (.composite (.composite (.prime .primitive (.composite (.composite (.prime .primitive (.prime .primitive (.composite (.composite (.prime .primitive (.composite (.prime .primitive (.prime .primitive (.composite (.composite (.prime .primitive (.composite (.prime .primitive (.composite (.composite (.prime .primitive (.composite (.composite (.composite (.prime .primitive .size))))))))))))))))))))))))))))))))))))))) (.exponent 4 (.palette 4 4 [71, 86, 108, 147, 234, 559, 7288] []) (.exponent 4 (.composite (.prime .primitive (.composite (.composite (.prime .primitive (.prime .primitive .size)))))) .size))) (.composite (.prime (.exponent 4 (.palette 4 4 [106, 132, 176, 260, 483, 1622, 55983] []) (.exponent 4 (.composite (.composite (.prime .primitive (.prime .primitive (.composite (.composite (.prime .primitive (.composite (.prime .primitive (.prime .primitive (.composite (.prime .primitive (.composite (.composite (.prime .primitive .size))))))))))))))) (.exponent 4 (.palette 3 4 [43, 46, 50, 54, 59, 70, 105] []) .size))) (.cut 0)))) (.exponent 3 (.palette 3 4 [61, 72, 88, 110, 151, 243, 591, 8146] []) (.exponent 3 (.prime (.exponent 4 (.composite (.prime .primitive (.composite (.composite (.prime .primitive (.prime .primitive (.composite (.composite (.prime .primitive .size))))))))) .size) (.composite (.prime (.exponent 4 (.palette 4 4 [47, 51, 56, 63, 73, 95, 193] []) .size) (.composite (.composite (.prime (.exponent 4 (.palette 3 4 [45, 48, 51, 54, 59, 66, 84] []) .size) .size)))))) .size)))) (.prime (.exponent 3 (.composite (.prime (.exponent 4 (.palette 3 4 [156, 207, 304, 515, 1198, 6326, 851534] []) (.exponent 4 (.composite (.composite (.prime .primitive (.prime .primitive (.composite (.composite (.prime .primitive (.composite (.prime .primitive (.prime .primitive (.composite (.prime .primitive (.composite (.composite (.prime (.exponent 5 (.palette 3 4 [111, 126, 152, 199, 335, 1540] []) .size) (.composite (.composite (.prime (.exponent 5 (.palette 3 4 [109, 123, 143, 181, 285, 1033] []) .size) (.prime (.exponent 5 (.composite (.composite (.prime .primitive (.composite (.prime .primitive (.prime .primitive (.composite (.composite (.prime .primitive (.composite (.prime .primitive (.composite (.composite (.prime .primitive (.composite (.composite (.composite (.prime .primitive .size)))))))))))))))))) .size) (.composite (.composite (.prime (.exponent 5 (.composite (.prime .primitive (.prime .primitive (.composite (.composite (.prime .primitive (.composite (.prime .primitive (.composite (.composite (.prime .primitive (.composite (.composite (.composite (.prime .primitive .size))))))))))))))) .size) (.composite (.prime (.exponent 5 (.palette 3 4 [106, 114, 125, 144, 183, 347] []) .size) (.prime (.exponent 5 (.composite (.composite (.prime .primitive (.composite (.prime .primitive (.composite (.composite (.prime .primitive (.composite (.composite (.composite (.prime .primitive .size)))))))))))) .size) (.composite (.composite (.prime (.palette 3 4 [104, 109, 114, 121, 133, 173] []) (.composite (.prime (.exponent 5 (.palette 3 4 [103, 106, 109, 112, 117, 127] []) .size) .size)))))))))))))))))))))))))))))) (.exponent 4 (.palette 3 4 [64, 73, 86, 107, 148, 275, 1609] []) (.exponent 4 (.composite (.composite (.prime .primitive .size))) .size)))) (.composite (.composite (.prime (.exponent 4 (.palette 3 4 [151, 197, 276, 446, 972, 4425, 369533] []) (.exponent 4 (.palette 3 4 [93, 112, 141, 192, 316, 821, 12742] []) (.exponent 4 (.palette 3 4 [58, 64, 71, 82, 103, 152, 439] []) .size))) (.prime (.palette 3 4 [150, 190, 258, 404, 828, 3273, 181635] []) (.composite (.cut 1)))))))) (.exponent 3 (.palette 4 4 [85, 103, 127, 168, 246, 449, 1451, 44817] []) (.exponent 3 (.composite (.prime (.exponent 4 (.palette 3 4 [67, 77, 93, 118, 168, 332, 2358] []) (.exponent 4 (.composite (.composite (.prime .primitive .size))) .size)) (.composite (.composite (.prime (.exponent 4 (.palette 3 4 [65, 74, 85, 102, 136, 232, 1023] []) .size) (.prime (.palette 3 4 [64, 71, 79, 92, 116, 172, 503] []) (.composite (.composite (.prime (.exponent 4 (.palette 4 4 [63, 67, 74, 83, 97, 124, 255] []) .size) (.composite (.prime (.exponent 4 (.palette 3 4 [62, 66, 71, 76, 83, 97, 141] []) .size) (.prime (.exponent 4 (.composite (.prime (.exponent 5 (.palette 3 4 [64, 67, 69, 72, 76, 81] []) .size) .size)) .size) .size)))))))))))) (.exponent 3 (.composite (.prime (.exponent 4 (.palette 4 4 [44, 47, 52, 56, 63, 76, 124] []) .size) .size)) .size)))) (.cut 2)))) _ (by decide) (by decide) (by decide)

theorem node2657 : (⟨[⟨3,1,true⟩,⟨5,2,true⟩,⟨17,2,true⟩,⟨19,1,false⟩],21,8⟩ : Box).ClosedBelow (10^21) :=
  sound (cuts := []) (by simp) (.exponent 3 (.composite (.prime (.exponent 4 (.palette 4 6 [100, 124, 163, 237, 426, 1341, 38304] []) (.exponent 4 (.composite (.composite (.prime (.exponent 5 (.palette 4 6 [73, 87, 108, 149, 279, 1665] []) .primitive) (.prime (.palette 4 6 [72, 83, 99, 131, 219, 911] []) (.composite (.composite (.prime (.exponent 5 (.palette 4 6 [70, 78, 91, 114, 168, 478] []) .size) (.composite (.prime (.exponent 5 (.palette 4 6 [69, 76, 86, 101, 133, 290] []) .size) (.prime (.exponent 5 (.composite (.prime .primitive (.composite (.composite (.prime .primitive (.composite (.composite (.prime .primitive .size)))))))) .size) (.composite (.prime (.exponent 5 (.palette 4 6 [67, 71, 74, 80, 87, 107] []) .size) .size)))))))))))) (.exponent 4 (.palette 4 6 [41, 43, 46, 49, 52, 58, 72] []) .size))) (.composite (.composite (.prime (.exponent 4 (.palette 4 6 [97, 118, 148, 205, 345, 938, 16622] []) (.exponent 4 (.prime (.palette 4 6 [67, 75, 88, 112, 174, 573] []) (.composite (.composite (.prime (.exponent 5 (.palette 4 6 [65, 71, 81, 98, 133, 301] []) .size) (.composite (.prime (.exponent 5 (.palette 4 6 [64, 69, 76, 86, 105, 182] []) .size) (.prime (.exponent 5 (.composite (.prime .primitive (.palette 4 6 [63, 66, 68, 70, 72, 74] [384686585]))) .size) .size))))))) .size)) (.prime (.palette 4 6 [96, 113, 138, 186, 294, 694, 8170] []) (.composite (.composite (.prime (.exponent 4 (.palette 4 6 [94, 108, 130, 167, 246, 503, 4152] []) (.exponent 4 (.palette 4 6 [56, 59, 63, 68, 73, 82, 112] []) .size)) (.composite (.prime (.exponent 4 (.palette 4 6 [92, 105, 123, 153, 210, 391, 2293] []) .size) (.prime (.exponent 4 (.composite (.prime (.exponent 5 (.palette 4 6 [103, 117, 140, 184, 306, 1324] []) .size) (.composite (.composite (.prime (.exponent 5 (.palette 4 6 [101, 112, 131, 164, 249, 852] []) .size) (.composite (.composite (.prime (.exponent 5 (.palette 4 6 [99, 109, 123, 148, 212, 571] []) .size) (.prime (.exponent 5 (.composite (.composite (.prime (.exponent 6 (.palette 4 6 [106, 118, 138, 183, 406] []) .size) (.composite (.prime (.exponent 6 (.palette 4 6 [105, 115, 131, 165, 306] []) .size) (.prime (.exponent 6 (.palette 4 6 [104, 112, 124, 147, 224] [3355066541]) .size) (.composite (.composite (.prime (.exponent 6 (.palette 4 6 [103, 109, 116, 127, 161] []) .size) (.composite (.prime (.exponent 6 (.palette 4 6 [102, 105, 108, 113, 124] []) .size) .size))))))))))) .size) (.composite (.composite (.prime (.exponent 5 (.palette 4 6 [97, 103, 112, 127, 157, 278] []) .size) (.composite (.prime (.exponent 5 (.palette 4 6 [96, 101, 108, 118, 136, 192] []) .size) (.prime (.exponent 5 (.composite (.composite (.prime (.exponent 6 (.palette 4 6 [99, 104, 109, 116, 135] []) .size) .size))) .size) .size))))))))))))))) .size) (.composite (.prime (.exponent 4 (.palette 4 6 [90, 99, 110, 128, 159, 238, 779] []) .size) (.composite (.composite (.prime (.exponent 4 (.palette 4 6 [89, 95, 104, 117, 138, 191, 464] []) .size) (.composite (.composite (.prime (.exponent 4 (.palette 4 6 [88, 93, 100, 109, 124, 156, 296] []) .size) (.prime (.exponent 4 (.composite (.composite (.prime (.exponent 5 (.palette 4 6 [91, 96, 103, 113, 132, 196] []) .size) (.composite (.prime (.exponent 5 (.palette 4 6 [90, 94, 99, 105, 114, 135] []) .size) .size))))) .size) (.composite (.composite (.prime (.exponent 4 (.palette 4 6 [86, 89, 93, 96, 102, 109, 123] []) .size) .size)))))))))))))))))))))))) (.exponent 3 (.palette 4 6 [57, 66, 75, 90, 113, 159, 307, 2016] []) (.exponent 3 (.composite (.prime (.exponent 4 (.palette 4 6 [43, 46, 50, 54, 59, 70, 106] []) .size) .size)) .size))) _ (by decide) (by decide) (by decide)

theorem node2658 : (⟨[⟨3,1,true⟩,⟨5,2,true⟩,⟨19,1,true⟩],21,9⟩ : Box).ClosedBelow (10^21) :=
  sound (cuts := []) (by simp) (.composite (.prime (.exponent 3 (.palette 4 6 [114, 139, 179, 246, 386, 804, 3327, 208867] []) (.exponent 3 (.composite (.composite (.prime (.exponent 4 (.palette 4 6 [89, 106, 131, 176, 282, 693, 9081] []) (.exponent 4 (.prime (.palette 4 6 [60, 67, 76, 92, 128, 313] []) (.composite (.composite (.prime (.exponent 5 (.palette 4 6 [59, 63, 70, 80, 98, 164] []) .size) (.composite (.prime (.exponent 5 (.palette 4 6 [58, 61, 66, 71, 78, 99] []) .size) .size)))))) .size)) (.prime (.palette 4 6 [88, 102, 123, 160, 240, 513, 4463] []) (.composite (.composite (.prime (.exponent 4 (.palette 4 6 [86, 97, 115, 144, 201, 371, 2268] []) .size) (.composite (.prime (.exponent 4 (.palette 4 6 [85, 95, 109, 131, 172, 289, 1252] []) .size) (.prime (.exponent 4 (.composite (.prime (.exponent 5 (.palette 4 6 [93, 104, 120, 150, 226, 723] []) .size) (.composite (.composite (.prime (.exponent 5 (.palette 4 6 [91, 99, 112, 134, 184, 465] []) .size) (.composite (.composite (.prime (.exponent 5 (.palette 4 6 [89, 96, 106, 121, 157, 312] []) .size) (.prime (.exponent 5 (.composite (.composite (.prime (.exponent 6 (.palette 4 6 [94, 101, 113, 135, 222] [1195580791]) .size) (.composite (.prime (.exponent 6 (.palette 4 6 [93, 99, 107, 121, 167] []) .size) (.prime (.exponent 6 (.palette 4 6 [92, 96, 101, 108, 122] [12075176317]) .size) .size)))))) .size) (.composite (.composite (.prime (.exponent 5 (.composite (.prime (.exponent 6 (.palette 4 6 [91, 97, 103, 116, 152] []) .size) (.prime (.exponent 6 (.palette 4 6 [91, 94, 98, 103, 111] [796690051]) .size) .size))) .size) (.composite (.prime (.exponent 5 (.palette 4 6 [87, 90, 93, 96, 100, 105] []) .size) .size)))))))))))))) .size) (.composite (.prime (.exponent 4 (.palette 4 6 [83, 90, 97, 110, 130, 176, 426] []) .size) (.composite (.composite (.prime (.exponent 4 (.palette 4 6 [82, 86, 92, 100, 113, 141, 253] []) .size) (.composite (.composite (.prime (.exponent 4 (.palette 4 6 [80, 84, 88, 93, 102, 115, 161] []) .size) (.prime (.exponent 4 (.composite (.composite (.prime (.exponent 5 (.composite (.prime (.exponent 6 (.palette 4 6 [85, 88, 92, 97, 107] []) .size) .size)) .size) .size))) .size) .size))))))))))))))))))) (.exponent 3 (.palette 4 6 [52, 57, 63, 70, 80, 99, 144, 394] []) .size))) (.composite (.composite (.prime (.exponent 3 (.palette 4 6 [111, 134, 166, 219, 330, 633, 2191, 81422] []) (.exponent 3 (.prime (.palette 4 6 [82, 94, 112, 142, 206, 407, 2807] []) (.composite (.composite (.prime (.exponent 4 (.palette 4 6 [80, 90, 105, 128, 172, 295, 1426] []) .size) (.composite (.prime (.exponent 4 (.palette 4 6 [79, 88, 100, 117, 147, 229, 787] []) .size) (.prime (.exponent 4 (.composite (.prime (.exponent 5 (.palette 4 6 [86, 95, 107, 129, 179, 455] []) .size) (.composite (.composite (.prime (.exponent 5 (.palette 4 6 [84, 90, 100, 114, 146, 292] []) .size) (.composite (.composite (.prime (.exponent 5 (.palette 4 6 [83, 88, 94, 104, 124, 196] []) .size) (.prime (.exponent 5 (.composite (.composite (.prime (.palette 4 6 [86, 90, 97, 107, 139] []) (.composite (.prime (.exponent 6 (.palette 4 6 [85, 88, 91, 96, 105] []) .size) .size))))) .size) .size))))))))) .size) (.composite (.prime (.exponent 4 (.palette 4 6 [78, 83, 89, 98, 111, 139, 268] []) .size) (.composite (.composite (.prime (.exponent 4 (.palette 4 6 [76, 80, 84, 89, 97, 112, 159] []) .size) (.composite (.composite (.prime (.exponent 4 (.palette 4 6 [75, 78, 80, 83, 87, 91, 101] []) .size) .size))))))))))))))) (.exponent 3 (.palette 4 6 [48, 51, 54, 57, 61, 67, 75, 96] []) .size))) (.prime (.palette 4 6 [110, 129, 156, 203, 293, 518, 1536, 38709] []) (.composite (.composite (.prime (.exponent 3 (.palette 4 6 [108, 124, 148, 187, 256, 418, 1095, 17910] []) (.exponent 3 (.palette 4 6 [68, 74, 81, 90, 103, 125, 180, 484] []) .size)) (.composite (.prime (.exponent 3 (.palette 4 6 [106, 121, 142, 174, 228, 354, 814, 9333] []) (.exponent 3 (.prime (.exponent 4 (.composite (.prime (.exponent 5 (.palette 4 6 [76, 82, 90, 102, 127, 227] []) .size) (.composite (.composite (.prime (.exponent 5 (.palette 4 6 [75, 79, 84, 91, 103, 146] []) .size) (.composite (.composite (.prime (.exponent 5 (.palette 4 6 [74, 76, 79, 82, 88, 98] []) .size) .size)))))))) .size) (.composite (.prime (.exponent 4 (.palette 4 6 [70, 74, 77, 82, 88, 98, 134] []) .size) .size))) .size)) (.prime (.exponent 3 (.composite (.prime (.exponent 4 (.palette 4 6 [119, 136, 161, 206, 300, 618, 5242] []) (.exponent 4 (.composite (.composite (.prime (.exponent 5 (.palette 4 6 [72, 74, 78, 83, 90, 111] []) .size) .size))) .size)) (.composite (.composite (.prime (.exponent 4 (.palette 4 6 [117, 131, 153, 189, 262, 496, 3118] []) .size) .ratio))))) (.exponent 3 (.palette 4 6 [66, 69, 73, 76, 80, 85, 94, 121] []) .size)) (.composite (.prime (.exponent 3 (.palette 4 6 [105, 115, 129, 150, 184, 254, 474, 2853] []) .size) .ratio)))))))))))))) _ (by decide) (by decide) (by decide)

theorem node2659 : (⟨[⟨3,1,true⟩,⟨5,2,true⟩],21,10⟩ : Box).ClosedBelow (10^21) :=
  sound (cuts := []) (by simp) (.composite (.prime (.exponent 2 (.composite (.composite (.prime (.palette 4 6 [109, 130, 161, 211, 315, 594, 1992, 67262] []) (.prime (.palette 4 6 [108, 126, 151, 195, 279, 486, 1396, 31977] []) (.composite (.composite (.prime (.palette 4 6 [105, 121, 143, 180, 244, 392, 995, 14795] []) (.composite (.prime (.palette 4 6 [104, 118, 138, 167, 217, 332, 739, 7710] []) (.prime (.palette 4 6 [103, 116, 132, 155, 196, 282, 562, 4330] []) .ratio)))))))))) (.exponent 2 (.composite (.composite (.prime (.exponent 3 (.palette 4 6 [73, 83, 95, 113, 143, 209, 415, 2924] []) (.exponent 3 (.prime (.palette 4 6 [51, 54, 57, 62, 68, 77, 100] []) .size) .size)) (.prime (.palette 4 6 [73, 80, 90, 104, 127, 171, 291, 1390] []) (.composite (.composite (.prime (.exponent 3 (.composite (.prime (.exponent 4 (.palette 4 6 [77, 85, 96, 111, 138, 207, 643] []) .size) (.prime (.exponent 4 (.composite (.prime (.exponent 5 (.palette 4 6 [83, 91, 101, 120, 162, 371] []) .size) (.composite (.composite (.prime (.exponent 5 (.palette 4 6 [81, 87, 95, 107, 132, 239] []) .size) (.composite (.composite (.prime (.exponent 5 (.palette 4 6 [80, 84, 90, 97, 112, 160] []) .size) .ratio)))))))) .size) (.composite (.prime (.exponent 4 (.palette 4 6 [75, 80, 85, 93, 104, 126, 218] []) .size) (.composite (.composite (.prime (.exponent 4 (.palette 4 6 [74, 77, 81, 85, 90, 101, 130] []) .size) .size)))))))) .size) (.composite (.prime (.exponent 3 (.palette 4 6 [70, 75, 82, 89, 99, 116, 154, 335] []) .size) (.prime (.exponent 3 (.composite (.prime (.exponent 4 (.palette 4 6 [74, 78, 83, 89, 99, 117, 188] []) .size) .ratio)) .size) .ratio)))))))))) (.exponent 2 (.composite (.composite (.prime (.palette 4 6 [49, 53, 56, 60, 65, 73, 86, 127] []) .size))) .size))) (.composite (.composite (.prime (.exponent 2 (.prime (.palette 4 6 [105, 121, 146, 186, 263, 450, 1243, 25361] []) (.composite (.composite (.prime (.palette 4 6 [102, 117, 138, 171, 230, 363, 886, 11734] []) (.composite (.prime (.palette 4 6 [101, 114, 133, 159, 205, 307, 658, 6115] []) .ratio)))))) (.exponent 2 (.prime (.palette 4 6 [68, 75, 83, 95, 113, 146, 230, 874] []) (.composite (.composite (.prime (.exponent 3 (.composite (.prime (.exponent 4 (.palette 4 6 [72, 78, 87, 99, 118, 164, 404] []) .size) (.prime (.exponent 4 (.composite (.prime (.exponent 5 (.palette 4 6 [77, 83, 90, 103, 128, 233] []) .size) (.composite (.composite (.prime (.exponent 5 (.palette 4 6 [75, 79, 85, 92, 104, 150] []) .size) .ratio))))) .size) (.composite (.prime (.exponent 4 (.palette 4 6 [71, 74, 78, 83, 89, 100, 137] []) .size) .size))))) .size) (.composite (.prime (.exponent 3 (.palette 4 6 [66, 70, 75, 81, 88, 100, 122, 210] []) .size) .ratio)))))) .size)) (.prime (.exponent 2 (.composite (.composite (.prime (.palette 4 6 [101, 116, 136, 169, 226, 355, 857, 10977] []) (.composite (.prime (.palette 4 6 [100, 113, 131, 157, 201, 300, 637, 5720] []) .ratio))))) (.exponent 2 (.composite (.composite (.prime (.palette 4 6 [66, 71, 77, 85, 96, 113, 154, 354] []) (.composite (.prime (.palette 4 6 [65, 69, 74, 79, 85, 95, 114, 184] []) .ratio))))) .size)) (.composite (.composite (.prime (.exponent 2 (.composite (.prime (.exponent 3 (.prime (.exponent 4 (.composite (.prime (.exponent 5 (.composite (.composite (.prime (.palette 7 6 [152, 193, 283, 583, 4792] []) .ratio))) (.exponent 5 (.palette 4 6 [67, 70, 73, 78, 85, 101] []) .size)) .ratio)) (.exponent 4 (.composite (.prime (.exponent 5 (.composite (.composite (.prime (.palette 4 6 [71, 75, 80, 88, 111] [2028126105]) .ratio))) .size) .size)) .size)) .ratio) (.exponent 3 (.prime (.exponent 4 (.composite (.prime (.exponent 5 (.composite (.composite (.prime (.palette 4 6 [72, 76, 82, 91, 116] [2328460539]) .ratio))) .size) .size)) .size) .size) .size)) .ratio)) (.exponent 2 (.composite (.prime (.exponent 3 (.prime (.exponent 4 (.composite (.prime (.exponent 5 (.composite (.composite (.prime (.palette 4 6 [73, 78, 85, 95, 129] [969093495]) .ratio))) .size) .ratio)) .size) .size) .size) .size)) .size)) .ratio))))))))) _ (by decide) (by decide) (by decide)

theorem node2660 : (⟨[⟨3,1,true⟩,⟨5,2,true⟩,⟨17,1,false⟩],19,9⟩ : Box).ClosedBelow (10^21) :=
  sound (cuts := [(⟨[⟨3,1,true⟩,⟨5,2,true⟩,⟨17,2,true⟩,⟨19,1,false⟩],21,8⟩ : Box)]) (List.forall_mem_cons.mpr ⟨node2657,(by simp)⟩) (.exponent 2 (.prime (.palette 4 6 [119, 151, 198, 288, 481, 1095, 5532, 651173] []) (.composite (.prime (.palette 4 6 [116, 142, 183, 252, 397, 834, 3517, 233439] []) (.composite (.composite (.prime (.palette 4 6 [113, 136, 169, 224, 340, 657, 2317, 91001] []) (.prime (.palette 3 6 [112, 131, 159, 207, 301, 537, 1624, 43263] []) (.composite (.composite (.prime (.palette 4 6 [109, 126, 151, 191, 263, 434, 1158, 20017] []) (.composite (.prime (.palette 4 6 [108, 123, 145, 177, 234, 367, 860, 10431] []) (.prime (.palette 4 6 [107, 121, 139, 165, 212, 311, 653, 5858] []) (.composite (.prime (.palette 4 6 [106, 117, 132, 154, 190, 263, 501, 3188] []) .ratio))))))))))))))) (.exponent 2 (.prime (.cut 0) (.composite (.prime (.exponent 3 (.palette 4 6 [81, 94, 114, 143, 195, 324, 853, 13731] []) (.exponent 3 (.composite (.composite (.prime (.exponent 4 (.palette 4 6 [60, 67, 76, 89, 114, 177, 597] []) .size) (.prime (.palette 4 6 [60, 65, 71, 81, 97, 131, 293] []) (.composite (.composite (.prime (.exponent 4 (.composite (.prime (.exponent 5 (.palette 4 6 [62, 66, 73, 81, 95, 149] []) .size) (.prime (.exponent 5 (.composite (.prime (.palette 4 6 [65, 68, 71, 78, 91] [13114376757, 12774460953, 3804932579]) .size)) .size) .size))) .size) (.composite (.prime (.exponent 4 (.palette 4 6 [57, 60, 63, 66, 69, 74, 82] []) .size) .size))))))))) .size)) (.composite (.composite (.prime (.exponent 3 (.palette 4 6 [79, 90, 105, 127, 167, 255, 561, 5353] []) (.exponent 3 (.prime (.palette 4 6 [56, 60, 65, 72, 83, 104, 184] []) (.composite (.composite (.prime (.exponent 4 (.composite (.prime (.exponent 5 (.palette 4 6 [57, 60, 65, 69, 75, 93] []) .size) .size)) .size) .size)))) .size)) (.prime (.palette 4 6 [78, 87, 99, 117, 148, 209, 394, 2544] []) (.composite (.composite (.prime (.exponent 3 (.composite (.prime (.exponent 4 (.palette 4 6 [84, 94, 108, 129, 168, 280, 1177] []) .size) (.prime (.exponent 4 (.composite (.prime (.exponent 5 (.palette 4 6 [92, 103, 118, 147, 219, 679] []) .size) (.composite (.composite (.prime (.exponent 5 (.palette 4 6 [90, 98, 111, 131, 178, 437] []) .size) (.composite (.composite (.prime (.exponent 5 (.palette 4 6 [88, 95, 104, 119, 152, 293] []) .size) (.prime (.exponent 5 (.composite (.composite (.prime (.exponent 6 (.palette 4 6 [93, 99, 111, 131, 208] []) .size) (.composite (.prime (.exponent 6 (.palette 4 6 [92, 97, 105, 118, 157] []) .size) (.prime (.exponent 6 (.palette 4 6 [91, 95, 99, 105, 115] []) .size) .size)))))) .size) (.composite (.composite (.prime (.exponent 5 (.palette 4 6 [86, 90, 95, 101, 112, 143] []) .size) .size)))))))))))) .size) (.composite (.prime (.exponent 4 (.palette 4 6 [82, 89, 96, 108, 127, 170, 400] []) .size) (.composite (.composite (.prime (.exponent 4 (.palette 4 6 [81, 85, 91, 99, 111, 137, 238] []) .size) (.composite (.composite (.prime (.exponent 4 (.palette 4 6 [80, 83, 87, 92, 99, 112, 152] []) .size) (.prime (.exponent 4 (.composite (.composite (.prime (.exponent 5 (.palette 4 6 [82, 84, 87, 90, 94, 100] []) .size) .size))) .size) .size)))))))))))) .size) (.composite (.prime (.exponent 3 (.palette 4 6 [76, 82, 90, 100, 115, 142, 208, 613] []) .size) (.prime (.exponent 3 (.composite (.prime (.exponent 4 (.palette 4 6 [80, 86, 93, 104, 121, 158, 344] []) .size) (.composite (.composite (.prime (.exponent 4 (.palette 4 6 [79, 83, 89, 95, 105, 127, 205] []) .size) (.composite (.composite (.prime (.exponent 4 (.palette 4 6 [78, 81, 85, 88, 95, 104, 130] []) .size) .size)))))))) .size) (.composite (.prime (.exponent 3 (.palette 4 6 [74, 78, 82, 87, 93, 102, 121, 187] []) .size) (.composite (.composite (.prime (.exponent 3 (.palette 4 6 [73, 76, 78, 81, 84, 88, 93, 106] []) .size) .size)))))))))))))))))) (.exponent 2 (.prime (.palette 4 6 [58, 67, 77, 92, 116, 165, 325, 2253] []) (.composite (.prime (.palette 4 6 [57, 63, 71, 81, 96, 126, 206, 807] []) (.composite (.composite (.prime (.palette 4 6 [55, 60, 65, 72, 82, 99, 136, 314] []) (.prime (.palette 4 6 [55, 58, 62, 66, 73, 81, 95, 149] []) .size))))))) (.exponent 2 (.prime (.exponent 3 (.composite (.prime (.exponent 4 (.palette 4 6 [44, 48, 52, 57, 64, 78, 132] []) .size) .size)) .size) .size) .size)))) _ (by decide) (by decide) (by decide)

theorem node2661 : (⟨[⟨3,1,true⟩,⟨5,2,true⟩,⟨11,1,false⟩],13,9⟩ : Box).ClosedBelow (10^21) :=
  sound (cuts := [(⟨[⟨3,1,true⟩,⟨5,2,true⟩,⟨11,2,true⟩],25,9⟩ : Box)]) (List.forall_mem_cons.mpr ⟨node2643,(by simp)⟩) (.exponent 2 (.palette 3 2 [102, 132, 177, 257, 416, 811, 2407, 19424, 9202950] []) (.exponent 2 (.prime (.exponent 3 (.composite (.prime .primitive (.prime .primitive (.composite (.prime .primitive (.composite (.composite (.prime .primitive (.prime .primitive (.composite (.composite (.prime .primitive (.composite (.prime .primitive (.prime .primitive (.composite (.prime (.exponent 4 (.palette 3 2 [108, 122, 141, 175, 241, 445, 2722] []) .size) (.composite (.composite (.prime (.exponent 4 (.palette 3 2 [106, 118, 134, 160, 210, 357, 1619] []) .size) (.composite (.composite (.prime (.exponent 4 (.palette 3 2 [105, 115, 128, 149, 189, 293, 1034] []) .size) (.prime (.exponent 4 (.composite (.composite (.prime .primitive (.composite (.prime .primitive (.prime .primitive (.composite (.composite (.prime .primitive (.composite (.prime .primitive (.composite (.composite (.prime .primitive .size)))))))))))))) .size) (.composite (.composite (.prime (.exponent 4 (.composite (.prime .primitive (.prime .primitive (.composite (.composite (.prime .primitive (.composite (.prime .primitive (.composite (.composite (.prime .primitive .size))))))))))) .size) (.composite (.prime (.exponent 4 (.palette 3 2 [102, 108, 115, 125, 140, 169, 286] []) .size) (.prime (.exponent 4 (.composite (.composite (.prime .primitive (.composite (.prime .primitive .size))))) .size) (.composite (.composite (.prime (.exponent 4 (.composite (.prime .primitive .size)) .size) .size))))))))))))))))))))))))))))))))) (.exponent 3 (.palette 3 2 [71, 87, 112, 154, 234, 460, 1624, 64356] []) (.exponent 3 (.composite (.prime .primitive (.prime .primitive (.composite (.prime .primitive (.composite (.composite (.prime .primitive (.prime .primitive (.composite (.composite (.prime .primitive .size)))))))))))) (.exponent 3 (.composite (.prime .primitive (.prime .primitive (.composite (.prime .primitive .size))))) .size)))) (.composite (.prime (.exponent 3 (.palette 3 2 [94, 119, 156, 219, 358, 763, 3297, 252935] []) (.exponent 3 (.prime .primitive (.composite (.prime .primitive (.composite (.composite (.prime (.exponent 4 (.palette 3 2 [74, 86, 102, 129, 186, 371, 2610] []) (.exponent 4 (.prime .primitive .size) .size)) (.prime (.palette 3 2 [74, 83, 95, 117, 158, 275, 1282] []) (.composite (.composite (.prime (.exponent 4 (.composite (.prime .primitive (.prime .primitive (.composite (.prime .primitive (.composite (.composite (.prime .primitive (.composite (.composite (.prime .primitive .size))))))))))) .size) (.composite (.prime (.exponent 4 (.palette 3 2 [71, 77, 85, 96, 113, 155, 360] []) .size) (.prime (.exponent 4 (.palette 4 2 [70, 75, 81, 88, 99, 121, 207] []) .size) (.composite (.prime (.exponent 4 (.palette 3 2 [69, 73, 76, 80, 85, 94, 122] []) .size) .size))))))))))))))) (.exponent 3 (.palette 3 2 [46, 53, 60, 70, 86, 115, 193, 875] []) (.exponent 3 (.prime .primitive .size) .size)))) (.prime (.palette 3 2 [93, 114, 143, 194, 295, 569, 2073, 91487] []) (.composite (.prime (.exponent 3 (.palette 3 2 [91, 107, 132, 170, 243, 433, 1318, 32797] []) (.exponent 3 (.composite (.composite (.prime (.exponent 4 (.palette 3 2 [68, 78, 91, 111, 152, 274, 1425] []) .size) (.prime (.palette 3 2 [67, 75, 84, 100, 129, 203, 700] []) (.composite (.composite (.prime (.exponent 4 (.composite (.prime (.exponent 5 (.palette 3 2 [71, 79, 90, 108, 147, 356] []) .size) (.prime (.exponent 5 (.composite (.prime .primitive (.composite (.composite (.prime .primitive (.composite (.composite (.prime .primitive .size)))))))) .size) (.composite (.prime (.exponent 5 (.palette 3 2 [70, 74, 78, 85, 96, 132] []) .size) (.composite (.composite (.prime (.exponent 5 (.palette 3 2 [68, 70, 73, 76, 78, 84] []) .size) .size)))))))) .size) (.composite (.prime (.exponent 4 (.palette 3 2 [65, 70, 75, 82, 92, 114, 196] []) .size) (.prime (.exponent 4 (.composite (.prime (.exponent 5 (.palette 3 2 [68, 72, 75, 81, 89, 113] []) .size) .size)) .size) .size)))))))))) (.exponent 3 (.palette 3 2 [41, 43, 46, 48, 50, 53, 57, 61] []) .size))) (.cut 0))))))) (.exponent 2 (.palette 3 2 [59, 72, 89, 115, 159, 244, 486, 1765, 76057] []) (.exponent 2 (.prime (.exponent 3 (.composite (.prime .primitive (.prime .primitive (.composite (.prime .primitive (.composite (.composite (.prime .primitive (.prime .primitive (.composite (.composite (.prime .primitive .size)))))))))))) (.exponent 3 (.palette 3 2 [39, 43, 50, 59, 70, 93, 147, 531] []) .size)) (.composite (.prime (.exponent 3 (.palette 3 2 [52, 60, 70, 84, 108, 154, 299, 2090] []) (.exponent 3 (.prime .primitive .size) .size)) (.prime (.exponent 3 (.palette 3 2 [51, 57, 64, 74, 88, 115, 188, 756] []) .size) (.composite (.prime (.exponent 3 (.palette 3 2 [50, 54, 59, 65, 73, 87, 119, 271] []) .size) (.composite (.composite (.prime (.exponent 3 (.palette 3 2 [48, 51, 54, 58, 62, 69, 78, 105] []) .size) .size))))))))) (.exponent 2 (.palette 3 2 [35, 39, 45, 51, 61, 73, 98, 160, 628] []) (.exponent 2 (.prime (.exponent 3 (.composite (.prime .primitive .size)) .size) .size) .size)))))) _ (by decide) (by decide) (by decide)

theorem node2668 : (⟨[⟨3,1,true⟩,⟨5,2,true⟩],7,10⟩ : Box).ClosedBelow (10^21) :=
  sound (cuts := [(⟨[⟨3,1,true⟩,⟨5,2,true⟩,⟨7,1,true⟩],21,9⟩ : Box),(⟨[⟨3,1,true⟩,⟨5,2,true⟩,⟨11,1,false⟩],13,9⟩ : Box),(⟨[⟨3,1,true⟩,⟨5,2,true⟩,⟨13,1,true⟩],15,9⟩ : Box),(⟨[⟨3,1,true⟩,⟨5,2,true⟩,⟨17,1,false⟩],19,9⟩ : Box),(⟨[⟨3,1,true⟩,⟨5,2,true⟩,⟨19,1,true⟩],21,9⟩ : Box),(⟨[⟨3,1,true⟩,⟨5,2,true⟩],21,10⟩ : Box)]) (List.forall_mem_cons.mpr ⟨node2642,(List.forall_mem_cons.mpr ⟨node2661,(List.forall_mem_cons.mpr ⟨node2656,(List.forall_mem_cons.mpr ⟨node2660,(List.forall_mem_cons.mpr ⟨node2658,(List.forall_mem_cons.mpr ⟨node2659,(by simp)⟩)⟩)⟩)⟩)⟩)⟩) (.prime (.exponent 2 (.composite (.prime .primitive (.prime .primitive (.composite (.prime .primitive (.prime (.exponent 3 (.palette 3 2 [133, 171, 230, 344, 601, 1473, 8621, 1581421] []) (.exponent 3 (.palette 3 2 [92, 112, 141, 191, 288, 552, 1977, 83232] []) (.exponent 3 (.palette 3 2 [63, 73, 86, 106, 138, 206, 453, 4380] []) (.exponent 3 (.composite (.prime .primitive (.composite (.composite (.prime .primitive .size))))) .size)))) (.cut 0))))))) (.exponent 2 (.palette 3 2 [86, 111, 152, 219, 358, 711, 2067, 16879, 7700427] []) (.exponent 2 (.palette 3 2 [69, 87, 115, 158, 242, 437, 1080, 6379, 1100061] []) (.exponent 2 (.composite (.prime .primitive (.prime .primitive (.composite (.prime .primitive (.prime .primitive (.composite (.prime .primitive (.composite (.composite (.prime (.exponent 3 (.palette 3 2 [60, 67, 74, 83, 98, 126, 194, 644] []) .size) (.prime (.palette 3 2 [60, 64, 70, 77, 87, 103, 136, 306] []) (.composite (.composite (.prime (.exponent 3 (.composite (.prime .primitive (.prime .primitive .size))) .size) (.composite (.prime (.exponent 3 (.palette 3 2 [58, 61, 63, 66, 68, 70, 72, 73] []) .size) .size))))))))))))))))) (.exponent 2 (.palette 3 2 [45, 53, 66, 82, 111, 165, 295, 911, 22450] []) (.exponent 2 (.composite (.prime .primitive (.prime .primitive (.composite (.prime .primitive (.prime .primitive .size)))))) (.exponent 2 (.palette 3 2 [29, 33, 37, 43, 51, 62, 80, 130, 458] []) (.exponent 2 (.palette 3 2 [23, 26, 28, 31, 34, 38, 42, 49, 65] []) .size)))))))) (.composite (.prime (.cut 1) (.prime (.exponent 2 (.cut 2) (.exponent 2 (.palette 3 4 [75, 90, 113, 148, 205, 329, 683, 2790, 181095] []) (.exponent 2 (.composite (.prime (.palette 3 4 [65, 78, 96, 123, 173, 290, 773, 13930] []) (.prime (.exponent 3 (.palette 4 4 [65, 75, 88, 109, 142, 216, 486, 5038] []) (.exponent 3 (.palette 3 4 [44, 49, 54, 60, 68, 81, 111, 265] []) .size)) (.composite (.prime (.exponent 3 (.palette 3 4 [63, 71, 81, 95, 117, 165, 309, 1806] []) (.exponent 3 (.composite (.composite (.prime (.exponent 4 (.palette 3 4 [45, 48, 50, 53, 58, 64, 78] []) .size) .size))) .size)) (.composite (.composite (.prime (.exponent 3 (.palette 3 4 [61, 68, 75, 85, 100, 130, 203, 704] []) .size) (.prime (.palette 3 4 [61, 65, 71, 78, 89, 106, 142, 334] []) (.composite (.composite (.prime (.exponent 3 (.composite (.prime (.exponent 4 (.palette 3 4 [63, 67, 72, 78, 85, 101, 154] []) .size) (.prime (.exponent 4 (.composite (.prime (.exponent 5 (.palette 3 4 [65, 68, 71, 75, 79, 89] []) .size) .size)) .size) .size))) .size) (.composite (.prime (.exponent 3 (.palette 3 4 [59, 61, 64, 67, 69, 72, 75, 80] []) .size) .size)))))))))))))) (.exponent 2 (.composite (.prime (.exponent 3 (.palette 3 4 [47, 54, 63, 73, 91, 123, 214, 1071] []) (.exponent 3 (.prime .primitive .size) .size)) (.prime (.exponent 3 (.composite (.prime (.exponent 4 (.palette 3 4 [52, 57, 65, 75, 92, 134, 387] []) .size) (.composite (.composite (.prime (.exponent 4 (.palette 3 4 [50, 54, 59, 65, 74, 94, 168] []) .size) (.prime (.palette 3 4 [50, 52, 55, 59, 63, 69, 82] []) .size)))))) .size) (.composite (.prime (.exponent 3 (.palette 3 4 [46, 49, 53, 57, 62, 70, 85, 138] []) .size) .size))))) (.exponent 2 (.palette 3 4 [32, 34, 37, 41, 44, 48, 52, 59, 82] []) .size))))) (.composite (.prime (.cut 3) (.prime (.exponent 2 (.cut 4) (.exponent 2 (.composite (.prime (.palette 4 6 [79, 91, 110, 137, 185, 301, 763, 10993] []) (.composite (.composite (.prime (.palette 4 6 [77, 88, 101, 122, 158, 237, 502, 4285] []) (.prime (.palette 4 6 [76, 85, 96, 112, 140, 194, 352, 2037] []) (.composite (.composite (.prime (.exponent 3 (.palette 4 6 [74, 81, 90, 103, 122, 156, 251, 942] []) .size) (.composite (.prime (.exponent 3 (.prime (.exponent 4 (.composite (.prime (.exponent 5 (.composite (.composite (.prime (.palette 7 6 [96, 109, 132, 186, 491] []) (.composite (.composite (.prime (.exponent 6 (.palette 4 6 [94, 105, 122, 161, 356] []) .size) (.prime (.exponent 6 (.palette 4 6 [93, 102, 115, 145, 266] [26908948719]) .size) (.composite (.composite (.prime (.exponent 6 (.palette 4 6 [92, 98, 108, 127, 195] [27793399185]) .size) (.composite (.prime (.exponent 6 (.palette 4 6 [91, 96, 102, 114, 147] [13989850101]) .size) (.prime (.palette 4 6 [90, 93, 97, 102, 107] [565545051]) .size))))))))))))) .size) (.composite (.composite (.prime (.palette 6 6 [85, 92, 102, 117, 151, 316] []) (.composite (.composite (.prime (.exponent 5 (.palette 4 6 [84, 89, 96, 106, 129, 212] []) .size) (.prime (.exponent 5 (.composite (.composite (.prime (.exponent 6 (.palette 4 6 [87, 92, 99, 111, 150] [55932781323]) .size) (.composite (.prime (.exponent 6 (.palette 4 6 [86, 90, 94, 100, 113] [54713047959]) .size) .size))))) .size) (.composite (.composite (.prime (.exponent 5 .ratio .size) .size)))))))))))) .size) (.composite (.prime (.exponent 4 (.composite (.composite (.prime (.palette 6 6 [84, 90, 100, 114, 145, 289] []) (.composite (.composite (.prime (.exponent 5 (.palette 4 6 [82, 88, 94, 103, 123, 194] []) .size) (.prime (.exponent 5 (.composite (.composite (.prime (.exponent 6 (.palette 4 6 [85, 90, 96, 107, 137] [20795368311]) .size) .ratio))) .size) .size))))))) .size) (.composite (.composite (.prime (.palette 5 6 [77, 81, 86, 91, 99, 116, 172] []) (.composite (.composite (.prime (.exponent 4 (.palette 4 6 [76, 79, 82, 85, 89, 95, 109] []) .size) .size))))))))) .size) (.prime (.exponent 3 (.composite (.prime (.exponent 4 (.composite (.composite (.prime (.palette 6 6 [83, 89, 98, 112, 141, 275] []) (.composite (.composite (.prime (.exponent 5 (.palette 4 6 [82, 87, 93, 102, 120, 185] []) .size) (.prime (.exponent 5 (.composite (.composite (.prime (.exponent 6 (.palette 4 6 [85, 89, 95, 104, 131] [15974226861]) .size) .ratio))) .size) .size))))))) .size) (.composite (.composite (.prime (.palette 5 6 [77, 80, 85, 90, 98, 113, 164] []) .ratio))))) .size) (.composite (.prime (.exponent 3 (.composite (.composite (.prime (.palette 5 6 [76, 79, 83, 88, 95, 108, 150] []) .ratio))) .size) .size)))))))))))))) (.exponent 2 (.composite (.prime (.exponent 3 (.palette 4 6 [55, 60, 67, 76, 88, 112, 175, 578] []) .size) (.composite (.composite (.prime (.exponent 3 (.palette 4 6 [53, 57, 62, 67, 75, 89, 115, 225] []) .size) (.prime (.palette 4 6 [53, 55, 58, 62, 67, 72, 80, 107] []) .size)))))) .size))) (.cut 5)))))))) _ (by decide) (by decide) (by decide)
end RankTwelveCertificate

theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1.H3 := by
  apply (RankTwelveExport.closed_iff ([(3,1,true),(5,2,true)],7,10)).mpr
  exact RankTwelveCertificate.node2668
