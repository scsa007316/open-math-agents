import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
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

theorem node3961 : (⟨[⟨3,2,true⟩,⟨7,1,true⟩,⟨17,2,true⟩,⟨19,1,true⟩,⟨23,1,true⟩],33,7⟩ : Box).ClosedBelow (10^21) :=
  sound (cuts := []) (by simp) (.composite (.composite (.prime (.exponent 5 (.palette 4 3 [122, 152, 209, 344, 879, 13109] []) (.exponent 5 (.palette 4 3 [67, 74, 84, 103, 144, 354] []) .size)) (.composite (.prime (.exponent 5 (.palette 4 3 [120, 148, 197, 305, 696, 7951] []) (.exponent 5 (.prime .primitive (.composite (.prime .primitive (.composite (.composite (.prime .primitive .size)))))) .size)) (.prime (.exponent 5 (.composite (.prime .primitive (.composite (.composite (.prime .primitive (.composite (.composite (.prime .primitive (.prime .primitive (.composite (.composite (.prime .primitive (.composite (.prime (.exponent 6 (.palette 4 3 [132, 154, 192, 293, 966] []) .size) (.prime (.exponent 6 (.composite (.composite (.prime .primitive (.composite (.prime .primitive (.composite (.composite (.prime .primitive (.composite (.composite (.composite (.prime .primitive (.composite (.prime .primitive (.prime .primitive (.composite (.prime .primitive (.prime .primitive (.composite (.prime .primitive .size)))))))))))))))))))) .size) (.composite (.composite (.prime (.exponent 6 (.composite (.prime .primitive (.composite (.composite (.prime .primitive (.composite (.composite (.composite (.prime .primitive (.composite (.prime .primitive (.prime .primitive (.composite (.prime .primitive (.prime .primitive (.palette 4 3 [129, 134, 137, 140, 143] [4455489739])))))))))))))))) .size) (.composite (.prime (.exponent 6 (.palette 4 3 [128, 141, 159, 200, 392] []) .size) (.composite (.composite (.prime (.exponent 6 (.palette 4 3 [126, 135, 149, 180, 304] []) .size) (.composite (.composite (.composite (.prime (.exponent 6 (.palette 4 3 [124, 131, 142, 164, 248] []) .size) (.composite (.prime (.exponent 6 (.palette 4 3 [123, 129, 137, 155, 213] []) .size) (.prime (.exponent 6 (.palette 4 3 [123, 127, 134, 146, 169] [7842947347]) .size) .size)))))))))))))))))))))))))))))) (.exponent 5 (.palette 4 3 [63, 67, 72, 77, 87, 113] []) .size)) (.composite (.prime (.exponent 5 (.palette 4 3 [117, 138, 171, 241, 457, 2947] []) .size) (.composite (.composite (.prime (.exponent 5 (.palette 4 3 [115, 132, 160, 214, 372, 1897] []) .size) (.composite (.composite (.prime (.exponent 5 (.palette 4 3 [113, 128, 151, 194, 317, 1272] []) .size) (.prime (.exponent 5 (.composite (.composite (.prime (.exponent 6 (.palette 4 3 [125, 144, 181, 274, 904] []) .size) (.composite (.prime (.exponent 6 (.palette 4 3 [123, 141, 171, 246, 681] []) .size) (.prime (.exponent 6 (.composite (.composite (.prime .primitive (.composite (.prime .primitive (.composite (.composite (.prime .primitive (.composite (.composite (.composite (.prime .primitive (.composite (.prime .primitive (.prime .primitive (.composite (.prime .primitive (.palette 4 3 [123, 126, 131, 134, 137] [1376524011])))))))))))))))))) .size) (.composite (.composite (.prime (.exponent 6 (.composite (.prime .primitive (.composite (.composite (.prime .primitive (.composite (.composite (.composite (.prime .primitive (.composite (.prime .primitive (.palette 4 3 [121, 126, 133, 147, 192] [1432345357])))))))))))) .size) (.composite (.prime (.exponent 6 (.palette 4 3 [119, 129, 142, 168, 276] []) .size) (.composite (.composite (.prime (.exponent 6 (.palette 4 3 [118, 124, 133, 151, 214] []) .size) (.composite (.composite (.composite (.prime (.exponent 6 (.palette 4 3 [116, 120, 126, 138, 175] []) .size) (.composite (.prime (.exponent 6 (.palette 4 3 [115, 118, 122, 130, 150] []) .size) .size)))))))))))))))))))) .size) (.composite (.composite (.prime (.exponent 5 (.palette 4 3 [111, 121, 137, 166, 234, 620] []) .size) (.composite (.prime (.exponent 5 (.palette 4 3 [109, 119, 132, 154, 203, 428] []) .size) (.prime (.exponent 5 (.composite (.composite (.prime (.exponent 6 (.composite (.prime .primitive (.composite (.composite (.prime (.palette 4 3 [125, 136, 158, 242] [12300659641]) (.composite (.composite (.composite (.prime (.palette 4 3 [122, 130, 146, 201] [8636082417]) (.composite (.prime (.palette 4 3 [121, 127, 139, 179] [4401498749]) (.prime (.palette 4 3 [120, 125, 134, 160] [12977634183]) .size)))))))))))) .size) (.composite (.prime (.exponent 6 (.palette 4 3 [115, 123, 133, 154, 230] []) .size) (.composite (.composite (.prime (.exponent 6 (.palette 4 3 [114, 118, 125, 138, 179] []) .size) (.composite (.composite (.composite (.prime (.exponent 6 (.palette 4 3 [112, 115, 119, 126, 146] []) .size) .size)))))))))))) .size) (.composite (.composite (.prime (.exponent 5 (.composite (.prime (.exponent 6 (.palette 4 3 [113, 121, 130, 148, 213] []) .size) (.composite (.composite (.prime (.exponent 6 (.palette 4 3 [112, 116, 122, 133, 165] []) .size) (.composite (.composite (.composite (.prime (.exponent 6 (.palette 4 3 [110, 112, 116, 121, 135] []) .size) .size))))))))) .size) (.composite (.prime (.exponent 5 (.palette 4 3 [107, 111, 115, 120, 129, 157] []) .size) (.composite (.composite (.prime (.exponent 5 (.palette 4 3 [105, 107, 109, 111, 114, 119] []) .size) .size))))))))))))))))))))))))))))) _ (by decide) (by decide) (by decide)

theorem node3962 : (⟨[⟨3,2,true⟩,⟨7,1,true⟩,⟨17,2,true⟩,⟨19,1,true⟩,⟨29,1,true⟩],33,7⟩ : Box).ClosedBelow (10^21) :=
  sound (cuts := []) (by simp) (.composite (.composite (.prime (.exponent 5 (.palette 4 3 [117, 145, 197, 319, 783, 10397] []) (.exponent 5 (.palette 4 3 [64, 70, 80, 95, 128, 281] []) .size)) (.composite (.prime (.exponent 5 (.palette 4 3 [115, 141, 186, 283, 620, 6306] []) (.exponent 5 (.prime .primitive (.composite (.prime (.palette 4 3 [66, 69, 73, 81, 98] [1659195803]) .size))) .size)) (.prime (.exponent 5 (.composite (.prime (.exponent 6 (.palette 4 3 [137, 174, 250, 508, 3859] []) (.exponent 6 (.palette 4 3 [63, 66, 69, 74, 82] [151126783183]) .size)) (.composite (.composite (.prime (.exponent 6 (.palette 4 3 [134, 165, 229, 425, 2554] []) .size) (.composite (.composite (.prime (.exponent 6 (.palette 4 3 [131, 159, 212, 367, 1854] []) .size) (.prime (.exponent 6 (.composite (.composite (.prime .primitive (.composite (.prime .primitive (.prime .primitive (.composite (.composite (.prime .primitive (.composite (.prime .primitive (.composite (.composite (.prime .primitive (.composite (.composite (.composite (.prime .primitive (.composite (.prime .primitive (.prime .primitive (.composite (.prime .primitive (.prime .primitive (.palette 4 3 [130, 135, 138, 142, 147] [6572532827]))))))))))))))))))))))))) .size) (.composite (.composite (.prime (.exponent 6 (.palette 4 3 [128, 148, 188, 290, 1018] []) .size) (.composite (.prime (.exponent 6 (.palette 4 3 [126, 145, 178, 261, 766] []) .size) (.prime (.exponent 6 (.composite (.composite (.prime .primitive (.composite (.prime .primitive (.composite (.composite (.prime .primitive (.composite (.composite (.composite (.prime .primitive (.composite (.prime .primitive (.prime (.palette 4 3 [132, 142, 162, 233] [6052340913]) (.composite (.prime (.palette 4 3 [131, 139, 155, 189] [4077266277]) (.prime (.palette 4 3 [130, 137, 142, 154] [2285723571]) .size)))))))))))))))))) .size) (.composite (.composite (.prime (.exponent 6 (.composite (.prime .primitive (.composite (.composite (.prime .primitive (.composite (.composite (.composite (.prime (.palette 4 3 [131, 144, 170, 271] [6805192769]) (.composite (.prime (.palette 4 3 [130, 141, 162, 241] [7092049293]) (.prime (.palette 4 3 [129, 138, 156, 216] [2480699831]) (.palette 4 3 [124, 128, 136, 149, 175] [8261650593]))))))))))))) .size) (.composite (.prime (.exponent 6 (.palette 4 3 [122, 133, 147, 178, 310] []) .size) (.composite (.composite (.prime (.exponent 6 (.palette 4 3 [121, 128, 138, 160, 241] []) .size) (.composite (.composite (.composite (.prime (.exponent 6 (.palette 4 3 [119, 124, 131, 146, 196] []) .size) (.composite (.prime (.exponent 6 (.palette 4 3 [118, 122, 127, 138, 169] []) .size) (.prime (.exponent 6 (.palette 4 3 [117, 120, 124, 130, 134] [11661328249]) .size) .size)))))))))))))))))))))))))))))) (.exponent 5 (.palette 4 3 [61, 64, 68, 71, 77, 89] []) .size)) (.composite (.prime (.exponent 5 (.palette 4 3 [113, 131, 161, 223, 407, 2337] []) .size) (.composite (.composite (.prime (.exponent 5 (.palette 4 3 [111, 126, 151, 198, 331, 1504] []) .size) (.composite (.composite (.prime (.exponent 5 (.palette 4 3 [109, 122, 142, 179, 282, 1009] []) .size) (.prime (.exponent 5 (.composite (.composite (.prime (.exponent 6 (.palette 4 3 [119, 136, 167, 244, 717] []) .size) (.composite (.prime (.exponent 6 (.palette 4 3 [118, 133, 158, 219, 540] []) .size) (.prime (.exponent 6 (.composite (.composite (.prime (.palette 4 3 [129, 150, 195, 395] [1708219183]) (.composite (.prime (.palette 4 3 [128, 144, 176, 309] [12568197979]) (.composite (.composite (.prime (.palette 4 3 [125, 137, 160, 249] [2833009513]) (.composite (.composite (.composite (.prime (.palette 4 3 [123, 131, 148, 207] [13623538081]) (.composite (.prime (.palette 4 3 [122, 129, 141, 184] [9603144557]) (.prime (.palette 4 3 [121, 126, 136, 164] [4723445719]) (.palette 4 3 [117, 120, 124, 130, 133] [3112217857])))))))))))))))) .size) (.composite (.composite (.prime (.exponent 6 (.composite (.prime (.palette 4 3 [125, 140, 169, 285] [15397321373]) (.composite (.composite (.prime (.palette 4 3 [123, 133, 154, 230] [1369984831]) (.palette 4 3 [115, 120, 128, 143, 191] [11074633959])))))) .size) (.composite (.prime (.exponent 6 (.palette 4 3 [114, 121, 131, 150, 219] []) .size) (.composite (.composite (.prime (.exponent 6 (.palette 4 3 [112, 117, 123, 134, 170] []) .size) (.composite (.composite (.composite (.prime (.exponent 6 (.palette 4 3 [110, 113, 117, 123, 138] []) .size) .size)))))))))))))))))) .size) (.composite (.composite (.prime (.exponent 5 (.palette 4 3 [106, 115, 130, 153, 209, 491] []) .size) (.composite (.prime (.exponent 5 (.palette 4 3 [105, 113, 124, 143, 181, 339] []) .size) (.prime (.exponent 5 (.composite (.composite (.prime (.exponent 6 (.palette 4 3 [111, 120, 132, 155, 238] [1661405363]) .size) (.composite (.prime (.exponent 6 (.palette 4 3 [110, 116, 123, 137, 183] []) .size) (.composite (.composite (.prime (.exponent 6 (.palette 4 3 [108, 112, 116, 123, 142] []) .size) (.composite (.composite (.composite (.prime (.exponent 6 (.palette 4 3 [107, 108, 110, 112, 116] []) .size) .size)))))))))))) .size) (.composite (.composite (.prime (.exponent 5 (.composite (.prime (.exponent 6 (.palette 4 3 [108, 114, 120, 132, 169] []) .size) (.composite (.composite (.prime (.exponent 6 (.palette 4 3 [107, 109, 113, 118, 131] []) .size) .size))))) .size) (.composite (.prime (.exponent 5 (.palette 4 3 [103, 106, 108, 111, 115, 124] []) .size) .size)))))))))))))))))))))))))) _ (by decide) (by decide) (by decide)

theorem node3963 : (⟨[⟨3,2,true⟩,⟨7,1,true⟩,⟨17,2,true⟩,⟨19,1,true⟩,⟨31,1,true⟩],45,7⟩ : Box).ClosedBelow (10^21) :=
  sound (cuts := []) (by simp) (.composite (.prime (.exponent 5 (.composite (.composite (.prime (.exponent 6 (.palette 4 3 [130, 158, 218, 394, 2186] []) .size) (.composite (.composite (.prime (.exponent 6 (.palette 4 3 [127, 153, 201, 340, 1587] []) .size) (.prime (.exponent 6 (.palette 4 3 [126, 148, 189, 306, 1185] []) .size) (.composite (.composite (.prime (.exponent 6 (.palette 4 3 [124, 142, 178, 268, 871] []) .size) (.composite (.prime (.exponent 6 (.palette 4 3 [122, 139, 169, 241, 655] []) .size) (.prime (.exponent 6 (.composite (.composite (.prime (.palette 4 3 [136, 160, 215, 480] [1369786231]) (.composite (.prime (.palette 4 3 [134, 154, 194, 375] [5821884483]) (.composite (.composite (.prime (.palette 4 3 [132, 146, 176, 302] [12089478241]) (.composite (.composite (.composite (.prime (.palette 4 3 [129, 140, 164, 251] [4482772057]) (.composite (.prime (.palette 4 3 [128, 137, 156, 224] [5383176389]) (.prime (.palette 4 3 [127, 135, 150, 200] [11738148063]) (.composite (.prime (.palette 4 3 [126, 132, 143, 162] [5646590827]) .size))))))))))))))))) .size) (.composite (.composite (.prime (.exponent 6 (.composite (.prime (.palette 4 3 [131, 150, 187, 347] [8086305141]) (.composite (.composite (.prime (.palette 4 3 [129, 142, 169, 279] [11655496327]) (.composite (.composite (.composite (.prime (.palette 4 3 [126, 136, 157, 232] [10424574799]) (.composite (.prime (.palette 4 3 [125, 134, 150, 206] [4961912003]) (.prime (.palette 4 3 [124, 131, 144, 185] [10325190201]) (.palette 4 3 [120, 123, 129, 138, 150] [4200177903]))))))))))))) .size) (.composite (.prime (.exponent 6 (.palette 4 3 [119, 128, 140, 165, 266] []) .size) (.composite (.composite (.prime (.exponent 6 (.palette 4 3 [117, 123, 131, 148, 206] []) .size) (.composite (.composite (.composite (.prime (.exponent 6 (.palette 4 3 [115, 119, 125, 135, 168] []) .size) (.composite (.prime (.exponent 6 (.palette 4 3 [114, 117, 121, 127, 144] []) .size) .size))))))))))))))))))))))))))) .size) (.composite (.composite (.prime (.exponent 5 (.palette 4 3 [109, 124, 148, 193, 320, 1407] []) .size) (.composite (.composite (.prime (.exponent 5 (.prime (.exponent 6 (.palette 4 3 [120, 140, 175, 273, 944] []) .size) (.composite (.composite (.prime (.exponent 6 (.palette 4 3 [118, 135, 165, 240, 694] []) .size) (.composite (.prime (.exponent 6 (.palette 4 3 [117, 132, 156, 215, 522] []) .size) (.prime (.exponent 6 (.composite (.composite (.prime (.palette 4 3 [128, 148, 192, 382] [3192762363]) (.composite (.prime (.palette 4 3 [127, 143, 173, 299] [7046896919]) (.composite (.composite (.prime (.palette 4 3 [124, 135, 157, 241] [455424893]) (.palette 4 3 [116, 122, 130, 146, 200] [10290613877]))))))))) .size) (.composite (.composite (.prime (.exponent 6 (.composite (.prime (.palette 4 3 [124, 139, 167, 276] [7106601153]) (.composite (.composite (.prime (.palette 4 3 [122, 132, 151, 222] [13607180491]) (.composite (.composite (.composite (.prime (.palette 4 3 [119, 126, 140, 185] [6586487667]) (.composite (.prime (.palette 4 3 [118, 124, 134, 164] [10048251799]) (.prime (.palette 4 3 [118, 121, 129, 147] [4456998133]) .size)))))))))))) .size) (.composite (.prime (.exponent 6 (.palette 4 3 [113, 120, 130, 147, 212] []) .size) (.composite (.composite (.prime (.exponent 6 (.palette 4 3 [112, 116, 121, 132, 164] []) .size) (.composite (.composite (.composite (.prime (.exponent 6 (.palette 4 3 [110, 112, 116, 120, 134] []) .size) .size))))))))))))))))))) .size) (.prime (.exponent 5 (.palette 4 3 [107, 117, 133, 163, 236, 671] []) .size) (.composite (.composite (.prime (.exponent 5 (.palette 4 3 [105, 114, 128, 150, 202, 460] []) .size) (.composite (.prime (.exponent 5 (.palette 4 3 [104, 112, 122, 139, 175, 317] []) .size) (.prime (.exponent 5 (.composite (.composite (.prime (.exponent 6 (.palette 4 3 [110, 118, 129, 150, 223] [17427690739, 52283072217, 1025028773]) .size) (.composite (.prime (.exponent 6 (.palette 4 3 [109, 114, 121, 132, 171] []) .size) (.composite (.composite (.prime (.exponent 6 (.palette 4 3 [107, 110, 113, 119, 132] []) .size) .size)))))))) .size) (.composite (.composite (.prime (.exponent 5 (.composite (.prime (.exponent 6 (.palette 4 3 [107, 112, 118, 127, 158] []) .size) (.composite (.composite (.prime (.exponent 6 (.palette 4 3 [105, 108, 110, 114, 122] []) .size) .size))))) .size) (.composite (.prime (.exponent 5 (.palette 4 3 [101, 104, 106, 108, 111, 116] []) .size) .size)))))))))))))))))))) _ (by decide) (by decide) (by decide)

theorem node3964 : (⟨[⟨3,2,true⟩,⟨7,1,true⟩,⟨17,2,true⟩,⟨19,1,true⟩,⟨43,1,false⟩],45,7⟩ : Box).ClosedBelow (10^21) :=
  sound (cuts := []) (by simp) (.exponent 4 (.composite (.prime (.exponent 5 (.composite (.composite (.prime (.exponent 6 (.palette 4 3 [121, 146, 195, 334, 1576] []) .size) (.composite (.composite (.prime (.exponent 6 (.palette 4 3 [119, 141, 181, 289, 1144] []) .size) (.prime (.exponent 6 (.composite (.composite (.prime (.palette 4 3 [136, 170, 259, 854] [3583234827]) (.composite (.prime (.palette 4 3 [134, 165, 239, 689] [2399958679]) (.prime (.palette 4 3 [133, 159, 221, 550] [1761496793]) (.composite (.composite (.prime (.palette 4 3 [131, 152, 200, 414] [2686137551]) (.composite (.prime (.palette 4 3 [129, 146, 180, 324] [11455534203]) (.composite (.composite (.prime (.palette 4 3 [127, 139, 163, 261] [3950159561]) (.composite (.composite (.composite (.prime (.palette 4 3 [124, 133, 152, 217] [10520505217]) (.composite (.prime (.palette 4 3 [123, 131, 145, 193] [9551933389]) (.palette 4 3 [118, 122, 128, 139, 172] [3165864929]))))))))))))))))))))) .size) (.composite (.composite (.prime (.exponent 6 (.palette 4 3 [116, 131, 160, 228, 628] []) .size) (.composite (.prime (.exponent 6 (.palette 4 3 [115, 128, 151, 205, 472] []) .size) (.prime (.exponent 6 (.composite (.composite (.prime (.palette 4 3 [125, 144, 183, 346] [12627251387]) (.composite (.prime (.palette 4 3 [123, 138, 165, 270] [15625911511]) (.composite (.composite (.prime (.palette 4 3 [121, 131, 149, 218] [10087119037]) (.composite (.composite (.composite (.prime (.palette 4 3 [119, 125, 139, 181] [4110899669]) (.composite (.prime (.palette 4 3 [118, 123, 132, 161] [14817318673]) (.palette 4 3 [114, 117, 121, 127, 144] [16193417653]))))))))))))))) .size) (.composite (.composite (.prime (.exponent 6 (.composite (.prime (.palette 4 3 [121, 134, 158, 250] [2142052097]) (.composite (.composite (.prime (.palette 4 3 [119, 128, 144, 201] [381298059]) (.composite (.composite (.composite (.prime (.palette 4 3 [116, 122, 133, 167] [16107141683]) (.composite (.prime (.palette 4 3 [115, 120, 127, 149] [10306129751]) (.palette 4 3 [112, 115, 117, 122, 133] [15953677651])))))))))))) .size) (.composite (.prime (.exponent 6 (.palette 4 3 [111, 117, 125, 140, 191] []) .size) (.composite (.composite (.prime (.exponent 6 (.palette 4 3 [109, 113, 117, 126, 148] []) .size) (.composite (.composite (.composite (.prime (.exponent 6 (.palette 4 3 [108, 109, 112, 115, 121] []) .size) .size))))))))))))))))))))))))) .size) (.composite (.composite (.prime (.exponent 5 (.palette 4 3 [104, 116, 137, 173, 272, 1014] []) .size) (.composite (.composite (.prime (.exponent 5 (.prime (.exponent 6 (.composite (.composite (.prime (.palette 4 3 [129, 157, 231, 680] [15136958911]) (.composite (.prime (.palette 4 3 [127, 153, 213, 549] [789870747]) (.palette 4 3 [113, 126, 147, 197, 438] [3821072637])))))) .size) (.composite (.composite (.prime (.exponent 6 (.palette 4 3 [111, 124, 148, 203, 500] []) .size) (.composite (.prime (.exponent 6 (.palette 4 3 [109, 121, 140, 183, 376] []) .size) (.prime (.exponent 6 (.composite (.composite (.prime (.exponent 7 (.palette 4 3 [118, 133, 163, 275] [499188164271]) .size) (.composite (.prime (.palette 4 3 [117, 128, 147, 215] [16465103323]) (.composite (.composite (.prime (.palette 4 3 [115, 121, 133, 173] [17691221481]) (.composite (.composite (.composite (.prime (.palette 4 3 [112, 116, 124, 144] [1442312097]) (.composite (.prime (.palette 4 3 [111, 114, 118, 128] [17442003309]) .size)))))))))))))) .size) (.composite (.composite (.prime (.exponent 6 (.palette 4 3 [107, 114, 124, 141, 199] [5013239783]) .size) (.composite (.prime (.exponent 6 (.palette 4 3 [106, 111, 116, 125, 152] []) .size) (.composite (.composite (.prime (.exponent 6 (.palette 4 3 [105, 107, 109, 112, 118] []) .size) .size))))))))))))))) .size) (.prime (.exponent 5 (.composite (.composite (.prime (.exponent 6 (.palette 4 3 [110, 123, 146, 200, 484] []) .size) (.composite (.prime (.exponent 6 (.palette 4 3 [109, 120, 139, 180, 364] []) .size) (.prime (.exponent 6 (.palette 4 3 [108, 117, 132, 160, 266] [54887986077, 35756573911, 61947441739]) .size) (.composite (.composite (.prime (.exponent 6 (.palette 4 3 [106, 113, 123, 139, 192] [4920332459, 14760997377, 34442327213]) .size) (.composite (.prime (.exponent 6 (.palette 4 3 [105, 110, 115, 123, 147] []) .size) (.composite (.composite (.prime (.exponent 6 (.palette 4 3 [104, 106, 108, 110, 114] []) .size) .size)))))))))))))) .size) (.composite (.composite (.prime (.exponent 5 (.palette 4 3 [100, 107, 117, 134, 171, 331] []) .size) (.composite (.prime (.exponent 5 (.palette 4 3 [99, 105, 113, 125, 149, 229] []) .size) (.prime (.exponent 5 (.composite (.composite (.prime (.exponent 6 (.composite (.prime (.palette 4 3 [108, 116, 127, 161] [74193504061, 56248403383, 20358202027]) (.composite (.composite (.prime (.palette 4 3 [106, 110, 115, 129] [38354843167, 31898475101, 18985738969]) .size))))) .size) (.composite (.prime (.exponent 6 (.palette 4 3 [102, 105, 108, 112, 123] []) .size) .size))))) .size) (.composite (.composite (.prime (.exponent 5 (.composite (.prime (.exponent 6 (.palette 4 3 [100, 103, 105, 108, 114] []) .size) .size)) .size) .size)))))))))))))))))) .size) _ (by decide) (by decide) (by decide)

theorem node3965 : (⟨[⟨3,2,true⟩,⟨7,1,true⟩,⟨17,2,true⟩,⟨19,1,true⟩,⟨31,1,false⟩],33,7⟩ : Box).ClosedBelow (10^21) :=
  sound (cuts := [(⟨[⟨3,2,true⟩,⟨7,1,true⟩,⟨17,2,true⟩,⟨19,1,true⟩,⟨31,1,true⟩],45,7⟩ : Box)]) (List.forall_mem_cons.mpr ⟨node3963,(by simp)⟩) (.exponent 4 (.composite (.composite (.prime (.exponent 5 (.palette 4 3 [116, 143, 194, 312, 757, 9726] []) (.exponent 5 (.palette 4 3 [63, 69, 78, 93, 124, 262] []) .size)) (.composite (.prime (.exponent 5 (.palette 4 3 [114, 139, 183, 276, 599, 5899] []) (.exponent 5 (.prime (.palette 4 3 [66, 72, 80, 93, 143] [6848621951, 2942043773, 12732709497]) (.composite (.prime (.palette 4 3 [65, 68, 72, 78, 92] [647519419, 1942558257, 4532635933]) .size))) .size)) (.prime (.exponent 5 (.composite (.prime (.exponent 6 (.composite (.composite (.prime .primitive (.composite (.composite (.prime .primitive (.prime .primitive (.composite (.composite (.prime .primitive (.composite (.prime .primitive (.prime .primitive (.composite (.composite (.prime .primitive (.composite (.prime .primitive (.composite (.composite (.prime .primitive (.composite (.composite (.composite (.prime .primitive (.composite (.prime .primitive (.prime .primitive (.composite (.prime .primitive (.prime .primitive (.composite (.prime .primitive .size))))))))))))))))))))))))))))))))) (.palette 4 3 [62, 65, 67, 71, 76] [144046479, 432139437, 109232873])) (.composite (.composite (.prime (.exponent 6 (.palette 4 3 [132, 162, 224, 411, 2389] []) .size) (.composite (.composite (.prime (.exponent 6 (.prime .primitive (.composite (.composite (.prime .primitive (.composite (.prime .primitive (.prime .primitive (.composite (.composite (.prime .primitive (.composite (.prime .primitive (.composite (.composite (.prime .primitive (.composite (.composite (.composite (.prime .primitive (.composite (.prime .primitive (.prime .primitive (.composite (.prime .primitive (.prime .primitive (.palette 4 3 [129, 134, 136, 139, 142] [7120093847])))))))))))))))))))))))))) .size) (.prime (.exponent 6 (.palette 4 3 [128, 151, 195, 319, 1295] []) .size) (.composite (.composite (.prime (.exponent 6 (.palette 4 3 [126, 146, 184, 281, 952] []) .size) (.composite (.prime (.exponent 6 (.palette 4 3 [125, 143, 174, 252, 716] []) .size) (.prime (.exponent 6 (.composite (.composite (.prime .primitive (.composite (.prime .primitive (.composite (.composite (.prime (.palette 4 3 [135, 150, 184, 330] [18869374543, 23341701869, 32286356521]) (.composite (.composite (.composite (.prime (.palette 4 3 [132, 144, 171, 275] [9768175831, 29304527493, 1844387297]) (.composite (.prime (.palette 4 3 [130, 141, 163, 244] [12675022507, 4758645761, 22192314029]) (.palette 4 3 [124, 130, 139, 157, 218] [16053246327, 14893317221, 12573459009]))))))))))))))) .size) (.composite (.composite (.prime (.exponent 6 (.composite (.prime (.palette 4 3 [134, 154, 195, 379] [32599117563, 25869954289, 12411627741]) (.composite (.composite (.prime (.palette 4 3 [132, 147, 177, 305] [15854309961, 11599230683, 3089072127]) (.composite (.composite (.composite (.prime (.palette 4 3 [129, 140, 164, 254] [28635609857, 13979431171, 20630772999]) (.composite (.prime (.palette 4 3 [128, 138, 157, 226] [14682782029, 8084646887, 30852075803]) (.prime (.palette 4 3 [127, 135, 151, 202] [9160247543, 27480742629, 28158033601]) (.composite (.prime (.palette 4 3 [126, 133, 144, 164] [19909416547, 23764550441, 31474818229]) .size)))))))))))))) .size) (.composite (.prime (.exponent 6 (.palette 4 3 [121, 130, 144, 173, 290] []) .size) (.composite (.composite (.prime (.exponent 6 (.palette 4 3 [119, 125, 135, 155, 225] []) .size) (.composite (.composite (.composite (.prime (.exponent 6 (.composite (.prime (.palette 4 3 [121, 129, 141, 184] [425077621]) (.prime (.palette 4 3 [121, 126, 136, 164] [2188821487]) (.palette 4 3 [117, 120, 124, 130, 133] [5170955561])))) .size) (.composite (.prime (.exponent 6 (.palette 4 3 [116, 120, 124, 133, 158] []) .size) .size))))))))))))))))))))))))))))) (.exponent 5 (.composite (.prime (.palette 4 3 [63, 67, 70, 75, 83] [1127411913]) .size)) .size)) (.cut 0))))))) (.exponent 4 (.composite (.composite (.prime (.exponent 5 (.palette 4 3 [65, 72, 82, 99, 136, 313] []) .size) (.composite (.prime (.exponent 5 (.palette 4 3 [64, 70, 77, 88, 107, 190] []) .size) (.prime (.exponent 5 (.composite (.prime (.exponent 6 (.palette 4 3 [68, 72, 78, 88, 116] []) .size) (.palette 4 3 [64, 66, 68, 71, 73, 77] [986057043]))) .size) .size)))))) .size)) _ (by decide) (by decide) (by decide)

theorem node3966 : (⟨[⟨3,2,true⟩,⟨7,1,true⟩,⟨17,2,true⟩,⟨19,1,true⟩,⟨29,1,false⟩],31,7⟩ : Box).ClosedBelow (10^21) :=
  sound (cuts := [(⟨[⟨3,2,true⟩,⟨7,1,true⟩,⟨17,2,true⟩,⟨19,1,true⟩,⟨29,1,true⟩],33,7⟩ : Box)]) (List.forall_mem_cons.mpr ⟨node3962,(by simp)⟩) (.exponent 4 (.prime (.exponent 5 (.composite (.composite (.prime .primitive (.composite (.prime .primitive (.prime .primitive (.composite (.prime .primitive (.composite (.composite (.prime .primitive (.composite (.composite (.prime .primitive (.prime .primitive (.composite (.composite (.prime .primitive (.composite (.prime (.exponent 6 (.palette 4 3 [135, 157, 198, 307, 1063] []) .size) (.prime (.exponent 6 (.composite (.composite (.prime .primitive (.composite (.prime .primitive (.composite (.composite (.prime .primitive (.composite (.composite (.composite (.prime .primitive (.composite (.prime .primitive (.prime .primitive (.composite (.prime .primitive (.prime .primitive (.composite (.prime .primitive .size)))))))))))))))))))) .size) (.composite (.composite (.prime (.exponent 6 (.composite (.prime .primitive (.composite (.composite (.prime .primitive (.composite (.composite (.composite (.prime .primitive (.composite (.prime .primitive (.prime .primitive (.composite (.prime .primitive (.prime .primitive (.composite (.prime .primitive .size))))))))))))))))) .size) (.composite (.prime (.exponent 6 (.palette 4 3 [131, 144, 164, 210, 431] []) .size) (.composite (.composite (.prime (.exponent 6 (.palette 4 3 [129, 138, 154, 189, 334] []) .size) (.composite (.composite (.composite (.prime (.exponent 6 (.palette 4 3 [127, 134, 147, 172, 273] []) .size) (.composite (.prime (.exponent 6 (.palette 4 3 [126, 132, 142, 162, 234] []) .size) (.prime (.exponent 6 (.composite (.prime .primitive (.prime .primitive .size))) .size) (.composite (.prime (.exponent 6 (.palette 4 3 [124, 128, 134, 138, 146] []) .size) .size)))))))))))))))))))))))))))))))))))))) (.exponent 5 (.palette 4 3 [68, 77, 90, 116, 183, 638] []) .size)) (.cut 0)) (.exponent 4 (.prime (.exponent 5 (.composite (.composite (.prime .primitive (.composite (.prime .primitive (.prime .primitive (.composite (.prime .primitive (.composite (.composite (.prime .primitive (.composite (.composite (.prime .primitive .size)))))))))))))) .size) (.composite (.composite (.prime (.exponent 5 (.palette 4 3 [67, 74, 85, 103, 145, 358] []) .size) (.composite (.prime (.exponent 5 (.palette 4 3 [66, 72, 80, 92, 115, 217] []) .size) (.prime (.exponent 5 (.composite (.prime (.palette 4 3 [70, 75, 81, 94, 133] [8142555943, 12191581109, 8053544721]) (.composite (.composite (.prime (.palette 4 3 [68, 71, 74, 79, 88] [7220757157, 9426184751, 1600953219]) .size))))) .size) (.composite (.prime (.exponent 5 (.composite (.composite (.prime (.palette 4 3 [67, 69, 72, 75, 80] [908358059]) .size))) .size) .size))))))))) .size)) _ (by decide) (by decide) (by decide)

theorem node3967 : (⟨[⟨3,2,true⟩,⟨7,1,true⟩,⟨17,2,true⟩,⟨19,1,true⟩],21,8⟩ : Box).ClosedBelow (10^21) :=
  sound (cuts := [(⟨[⟨3,2,true⟩,⟨7,1,true⟩,⟨17,2,true⟩,⟨19,1,true⟩,⟨23,1,true⟩],33,7⟩ : Box),(⟨[⟨3,2,true⟩,⟨7,1,true⟩,⟨17,2,true⟩,⟨19,1,true⟩,⟨29,1,false⟩],31,7⟩ : Box),(⟨[⟨3,2,true⟩,⟨7,1,true⟩,⟨17,2,true⟩,⟨19,1,true⟩,⟨31,1,false⟩],33,7⟩ : Box),(⟨[⟨3,2,true⟩,⟨7,1,true⟩,⟨17,2,true⟩,⟨19,1,true⟩,⟨43,1,false⟩],45,7⟩ : Box)]) (List.forall_mem_cons.mpr ⟨node3961,(List.forall_mem_cons.mpr ⟨node3966,(List.forall_mem_cons.mpr ⟨node3965,(List.forall_mem_cons.mpr ⟨node3964,(by simp)⟩)⟩)⟩)⟩) (.composite (.prime (.exponent 4 (.composite (.composite (.prime (.exponent 5 (.palette 4 3 [127, 169, 247, 451, 1463, 45600] []) (.exponent 5 (.prime .primitive (.composite (.composite (.prime .primitive (.composite (.prime .primitive (.prime .primitive (.composite (.prime .primitive (.composite (.composite (.prime .primitive (.composite (.composite (.prime .primitive (.prime .primitive .size)))))))))))))))) (.exponent 5 (.palette 4 3 [41, 44, 46, 47, 50, 54] []) .size))) (.prime (.exponent 5 (.composite (.composite (.prime .primitive (.composite (.prime .primitive (.prime .primitive (.composite (.prime .primitive (.composite (.composite (.prime .primitive (.composite (.composite (.prime .primitive (.prime .primitive (.composite (.composite (.prime .primitive (.composite (.prime .primitive (.prime .primitive (.composite (.composite (.prime .primitive (.composite (.prime .primitive (.composite (.composite (.prime .primitive (.composite (.composite (.composite (.prime .primitive (.composite (.prime .primitive (.prime .primitive (.composite (.prime .primitive (.prime .primitive .size))))))))))))))))))))))))))))))))))))))) (.exponent 5 (.palette 4 3 [71, 81, 96, 126, 206, 804] []) .size)) (.cut 0))))) (.exponent 4 (.composite (.composite (.prime (.exponent 5 (.palette 4 3 [75, 90, 113, 158, 305, 1982] []) (.exponent 5 (.palette 4 3 [43, 46, 48, 51, 56, 68] [11727201829]) .size)) (.prime (.exponent 5 (.composite (.composite (.prime .primitive (.composite (.prime .primitive (.prime .primitive (.composite (.prime .primitive (.composite (.composite (.prime .primitive (.composite (.composite (.prime .primitive (.prime .primitive .size))))))))))))))) .size) (.composite (.composite (.prime (.exponent 5 (.palette 4 3 [72, 81, 95, 121, 183, 569] []) .size) (.composite (.prime (.exponent 5 (.palette 4 3 [71, 79, 90, 107, 145, 345] []) .size) (.prime (.exponent 5 (.composite (.prime .primitive (.composite (.composite (.prime .primitive (.composite (.composite (.prime .primitive .size)))))))) .size) (.composite (.prime (.exponent 5 (.palette 4 3 [69, 73, 78, 84, 95, 128] []) .size) (.composite (.composite (.prime (.exponent 5 (.palette 4 3 [68, 70, 73, 75, 77, 82] []) .size) .size))))))))))))))) (.exponent 4 (.composite (.composite (.prime (.exponent 5 (.palette 4 3 [44, 48, 51, 55, 63, 86] []) .size) .size))) .size))) (.composite (.composite (.prime (.cut 1) (.prime (.cut 2) (.composite (.composite (.prime (.exponent 4 (.palette 4 3 [96, 111, 134, 175, 261, 549, 4943] []) (.exponent 4 (.palette 4 3 [57, 60, 65, 71, 78, 90, 133] []) .size)) (.composite (.prime (.exponent 4 (.palette 4 3 [95, 108, 128, 160, 223, 427, 2729] []) .size) (.prime (.cut 3) (.composite (.prime (.exponent 4 (.composite (.composite (.prime (.exponent 5 (.palette 4 3 [102, 114, 134, 168, 260, 928] []) .size) (.composite (.composite (.prime (.exponent 5 (.palette 4 3 [100, 111, 126, 153, 221, 622] []) .size) (.prime (.exponent 5 (.composite (.composite (.prime (.exponent 6 (.palette 4 3 [108, 120, 142, 191, 442] []) .size) (.composite (.prime (.exponent 6 (.palette 4 3 [107, 118, 135, 172, 333] []) .size) (.prime (.exponent 6 (.palette 4 3 [106, 114, 128, 153, 244] [4164340339]) .size) (.composite (.composite (.prime (.exponent 6 (.palette 4 3 [105, 111, 119, 133, 176] [5283350213]) .size) (.composite (.prime (.exponent 6 (.palette 4 3 [103, 108, 112, 118, 135] []) .size) .size))))))))))) .size) (.composite (.composite (.prime (.exponent 5 (.palette 4 3 [98, 105, 115, 130, 164, 303] []) .size) (.composite (.prime (.exponent 5 (.palette 4 3 [97, 103, 110, 121, 142, 209] []) .size) (.prime (.exponent 5 (.composite (.composite (.prime (.exponent 6 (.palette 4 3 [101, 106, 113, 122, 147] [6172731241]) .size) (.composite (.prime (.exponent 6 (.palette 4 3 [100, 103, 105, 107, 113] []) .size) .size))))) .size) .size))))))))))))) .size) (.composite (.composite (.prime (.exponent 4 (.palette 4 3 [91, 98, 108, 122, 147, 208, 552] []) .size) (.composite (.composite (.prime (.exponent 4 (.prime (.exponent 5 (.composite (.composite (.prime (.exponent 6 (.palette 4 3 [103, 113, 132, 171, 352] []) .size) (.composite (.prime (.exponent 6 (.palette 4 3 [102, 111, 125, 153, 265] []) .size) (.prime (.exponent 6 (.composite (.composite (.prime (.palette 4 3 [108, 118, 137, 194] [6053529673]) (.composite (.prime (.palette 4 3 [107, 114, 123, 152] [467130749]) (.palette 4 3 [101, 105, 108, 112, 122] [9474719367])))))) .size) (.composite (.composite (.prime (.exponent 6 (.palette 4 3 [100, 105, 111, 119, 140] [15911518929]) .size) (.composite (.prime (.palette 4 3 [99, 102, 103, 105, 107] [52525477]) .size))))))))))) .size) (.composite (.composite (.prime (.exponent 5 (.palette 4 3 [94, 100, 108, 121, 146, 241] []) .size) (.composite (.prime (.exponent 5 (.palette 4 3 [94, 98, 104, 112, 127, 166] []) .size) (.prime (.exponent 5 (.composite (.composite (.prime (.exponent 6 (.palette 4 3 [96, 100, 104, 108, 117] [30930679653]) .size) .size))) .size) .size))))))) .size) (.prime (.exponent 4 (.composite (.composite (.prime (.exponent 5 (.palette 4 3 [94, 99, 108, 119, 144, 233] []) .size) (.composite (.prime (.exponent 5 (.palette 4 3 [93, 98, 103, 111, 125, 161] []) .size) (.prime (.exponent 5 (.composite (.composite (.prime (.exponent 6 (.palette 4 3 [96, 99, 103, 107, 113] [99521328369, 64186922707, 110706642583]) .size) .size))) .size) .size)))))) .size) (.composite (.composite (.prime (.exponent 4 (.palette 4 3 [88, 92, 96, 101, 108, 119, 147] []) .size) .size)))))))))))))))))))))))) _ (by decide) (by decide) (by decide)

theorem node3968 : (⟨[⟨3,2,true⟩,⟨7,1,true⟩,⟨17,2,true⟩,⟨23,1,true⟩],33,8⟩ : Box).ClosedBelow (10^21) :=
  sound (cuts := []) (by simp) (.composite (.composite (.prime (.exponent 4 (.composite (.prime (.exponent 5 (.palette 4 3 [107, 129, 167, 244, 499, 4083] []) (.exponent 5 (.prime (.palette 4 3 [61, 66, 71, 77, 99] [3311045027]) .size) .size)) (.prime (.exponent 5 (.composite (.prime (.exponent 6 (.palette 4 3 [126, 156, 216, 409, 2498] []) .size) (.composite (.composite (.prime (.exponent 6 (.palette 4 3 [123, 148, 198, 342, 1654] []) .size) (.composite (.composite (.prime (.exponent 6 (.palette 4 3 [120, 142, 183, 296, 1200] []) .size) (.prime (.exponent 6 (.composite (.composite (.prime (.palette 4 3 [138, 172, 266, 896] [1189056581]) (.composite (.prime (.palette 4 3 [136, 168, 245, 724] [10631869945]) (.prime (.palette 4 3 [135, 162, 226, 577] [10159227799]) (.composite (.composite (.prime (.palette 4 3 [132, 155, 205, 434] [9722808897]) (.composite (.prime (.palette 4 3 [131, 149, 185, 339] [3511963605]) (.composite (.composite (.prime (.palette 4 3 [128, 141, 167, 273] [11754199719]) (.composite (.composite (.composite (.prime (.palette 4 3 [126, 135, 156, 227] [5325343343]) (.palette 4 3 [119, 124, 133, 148, 202] [231970319]))))))))))))))))))) .size) (.composite (.composite (.prime (.exponent 6 (.palette 4 3 [117, 133, 162, 233, 659] []) .size) (.composite (.prime (.exponent 6 (.palette 4 3 [116, 130, 154, 210, 496] []) .size) (.prime (.exponent 6 (.palette 4 3 [115, 127, 146, 187, 363] []) .size) (.composite (.composite (.prime (.exponent 6 (.composite (.prime (.palette 4 3 [123, 137, 162, 262] [13999363311]) (.composite (.composite (.prime (.palette 4 3 [120, 130, 147, 211] [8065117637]) (.composite (.composite (.composite (.prime (.palette 4 3 [118, 124, 137, 175] [13739945629]) (.composite (.prime (.palette 4 3 [117, 122, 130, 156] [6261204793]) (.prime (.palette 4 3 [116, 119, 125, 139] [9954224251]) .size)))))))))))) .size) (.composite (.prime (.exponent 6 (.palette 4 3 [112, 119, 127, 144, 201] []) .size) (.composite (.composite (.prime (.exponent 6 (.palette 4 3 [111, 114, 119, 129, 156] []) .size) (.composite (.composite (.composite (.prime (.exponent 6 (.palette 4 3 [109, 111, 114, 117, 127] []) .size) .size))))))))))))))))))))))))))) .size) (.composite (.prime (.exponent 5 (.palette 4 3 [105, 120, 144, 193, 327, 1513] []) .size) (.composite (.composite (.prime (.exponent 5 (.palette 4 3 [103, 115, 135, 171, 266, 974] []) .size) (.composite (.composite (.prime (.exponent 5 (.palette 4 3 [101, 112, 127, 155, 227, 653] []) .size) (.prime (.exponent 5 (.composite (.composite (.prime (.exponent 6 (.palette 4 3 [109, 122, 144, 196, 464] []) .size) (.composite (.prime (.exponent 6 (.palette 4 3 [108, 119, 137, 176, 349] []) .size) (.prime (.exponent 6 (.palette 4 3 [107, 116, 130, 157, 256] []) .size) (.composite (.composite (.prime (.exponent 6 (.palette 4 3 [106, 112, 121, 136, 185] [4056869099]) .size) (.composite (.prime (.exponent 6 (.palette 4 3 [104, 109, 113, 120, 141] []) .size) (.composite (.composite (.prime (.palette 4 3 [103, 105, 106, 108, 110] [237164429]) .size)))))))))))))) .size) (.composite (.composite (.prime (.exponent 5 (.palette 4 3 [99, 106, 116, 132, 168, 318] []) .size) (.composite (.prime (.exponent 5 (.palette 4 3 [98, 104, 112, 123, 146, 219] []) .size) (.prime (.exponent 5 (.palette 4 3 [97, 102, 107, 114, 124, 154] []) .size) (.composite (.composite (.prime (.exponent 5 (.composite (.prime (.palette 4 3 [99, 102, 104, 106, 109] [193678373]) .size)) .size) .size))))))))))))))))))))) (.exponent 4 (.palette 4 3 [56, 59, 62, 67, 73, 82, 110] []) .size)) (.composite (.prime (.exponent 4 (.palette 4 3 [92, 105, 123, 152, 209, 388, 2255] []) .size) (.prime (.exponent 4 (.composite (.prime (.exponent 5 (.palette 4 3 [102, 117, 139, 183, 304, 1302] []) .size) (.composite (.composite (.prime (.exponent 5 (.palette 4 3 [100, 112, 130, 163, 247, 838] []) .size) (.composite (.composite (.prime (.exponent 5 (.palette 4 3 [98, 109, 123, 148, 210, 562] []) .size) (.prime (.exponent 5 (.composite (.composite (.prime (.exponent 6 (.palette 4 3 [106, 117, 137, 182, 399] []) .size) (.composite (.prime (.exponent 6 (.palette 4 3 [105, 115, 130, 163, 300] []) .size) (.prime (.exponent 6 (.composite (.composite (.prime (.palette 4 3 [112, 123, 146, 220] [21040228925]) (.composite (.prime (.palette 4 3 [110, 119, 131, 172] [4805852033]) (.composite (.composite (.prime (.palette 4 3 [108, 113, 119, 138] [3323143947]) (.composite (.composite (.composite (.prime (.palette 4 3 [106, 108, 111, 115] [17933221811]) .size)))))))))))) .size) (.composite (.composite (.prime (.exponent 6 (.palette 4 3 [102, 108, 115, 126, 159] [22494339941]) .size) (.composite (.prime (.exponent 6 (.palette 4 3 [101, 105, 108, 112, 122] []) .size) .size))))))))))) .size) (.composite (.composite (.prime (.exponent 5 (.palette 4 3 [96, 103, 112, 126, 156, 274] []) .size) (.composite (.prime (.exponent 5 (.palette 4 3 [95, 101, 107, 117, 135, 189] []) .size) (.prime (.exponent 5 (.composite (.composite (.prime (.exponent 6 (.composite (.prime (.palette 4 3 [103, 109, 115, 133] [4521453619]) (.palette 4 3 [99, 101, 103, 105, 107] [9350011017]))) .size) .size))) .size) .size))))))))))))))) .size) (.composite (.prime (.exponent 4 (.palette 4 3 [90, 99, 110, 127, 158, 236, 767] []) .size) (.composite (.composite (.prime (.exponent 4 (.palette 4 3 [89, 95, 104, 116, 138, 189, 456] []) .size) (.composite (.composite (.prime (.exponent 4 (.palette 4 3 [87, 93, 99, 108, 124, 155, 291] []) .size) (.prime (.exponent 4 (.composite (.composite (.prime (.exponent 5 (.palette 4 3 [91, 96, 103, 112, 131, 193] []) .size) (.composite (.prime (.exponent 5 (.palette 4 3 [90, 94, 98, 104, 113, 133] []) .size) .size))))) .size) (.composite (.composite (.prime (.exponent 4 (.palette 4 3 [86, 89, 92, 96, 101, 108, 121] []) .size) .size)))))))))))))))))) _ (by decide) (by decide) (by decide)

theorem node3969 : (⟨[⟨3,2,true⟩,⟨7,1,true⟩,⟨17,2,true⟩,⟨23,1,true⟩],31,8⟩ : Box).ClosedBelow (10^21) :=
  sound (cuts := [(⟨[⟨3,2,true⟩,⟨7,1,true⟩,⟨17,2,true⟩,⟨23,1,true⟩],33,8⟩ : Box)]) (List.forall_mem_cons.mpr ⟨node3968,(by simp)⟩) (.prime (.exponent 4 (.composite (.composite (.prime (.exponent 5 (.composite (.prime (.exponent 6 (.palette 4 3 [138, 185, 292, 688, 8035] []) (.exponent 6 (.palette 4 3 [65, 73, 84, 107, 195] [182888224959]) .size)) (.prime (.exponent 6 (.composite (.prime .primitive (.composite (.composite (.prime .primitive (.composite (.composite (.prime .primitive (.prime .primitive (.composite (.composite (.prime .primitive (.composite (.prime .primitive (.prime .primitive (.composite (.composite (.prime .primitive (.composite (.prime .primitive (.composite (.composite (.prime .primitive (.composite (.composite (.composite (.prime .primitive (.composite (.prime .primitive (.prime .primitive (.composite (.prime .primitive (.prime .primitive (.composite (.prime .primitive (.composite (.composite (.composite (.composite (.composite (.composite (.prime .primitive .size)))))))))))))))))))))))))))))))))))))))))) (.exponent 6 (.palette 4 3 [64, 69, 76, 87, 125] []) .size)) (.composite (.prime (.exponent 6 (.palette 4 3 [134, 170, 241, 481, 3466] []) (.exponent 6 (.palette 4 3 [62, 64, 67, 70, 73] []) .size)) (.composite (.composite (.prime (.exponent 6 (.palette 4 3 [131, 160, 221, 403, 2294] []) .size) (.composite (.composite (.prime (.exponent 6 (.palette 4 3 [128, 155, 205, 348, 1665] []) .size) (.prime (.exponent 6 (.palette 4 3 [127, 150, 192, 313, 1244] []) .size) (.composite (.composite (.prime (.exponent 6 (.palette 4 3 [125, 144, 181, 275, 914] []) .size) (.composite (.prime (.exponent 6 (.palette 4 3 [124, 141, 171, 247, 688] []) .size) (.prime (.exponent 6 (.palette 4 3 [123, 137, 163, 221, 503] []) .size) (.composite (.composite (.prime (.exponent 6 (.composite (.prime (.palette 4 3 [133, 152, 191, 364] [4239364923]) (.composite (.composite (.prime (.palette 4 3 [131, 145, 173, 293] [10235273481]) (.composite (.composite (.composite (.prime (.palette 4 3 [128, 139, 161, 244] [7085675457]) (.composite (.prime (.palette 4 3 [127, 136, 153, 217] [3975867149]) (.palette 4 3 [121, 126, 133, 148, 194] [4000234529])))))))))))) .size) (.composite (.prime (.exponent 6 (.palette 4 3 [120, 129, 142, 169, 279] []) .size) (.composite (.composite (.prime (.exponent 6 (.palette 4 3 [118, 124, 133, 152, 216] []) .size) (.composite (.composite (.composite (.prime (.exponent 6 (.palette 4 3 [116, 120, 127, 138, 176] []) .size) (.composite (.prime (.exponent 6 (.palette 4 3 [115, 118, 123, 130, 151] []) .size) .size)))))))))))))))))))))))))))))))) (.exponent 5 (.palette 4 3 [61, 67, 75, 87, 113, 217] []) .size)) (.composite (.prime (.exponent 5 (.palette 4 3 [111, 134, 174, 259, 545, 4873] []) (.exponent 5 (.prime (.palette 4 3 [63, 69, 75, 85, 118] [4420381265]) (.palette 4 3 [59, 62, 65, 67, 71, 76] [6996644763])) .size)) (.prime (.exponent 5 (.composite (.prime (.exponent 6 (.palette 4 3 [130, 163, 230, 447, 2982] []) .size) (.composite (.composite (.prime (.exponent 6 (.palette 4 3 [127, 154, 210, 374, 1974] []) .size) (.composite (.composite (.prime (.exponent 6 (.palette 4 3 [124, 149, 195, 323, 1433] []) .size) (.prime (.exponent 6 (.palette 4 3 [124, 144, 183, 290, 1070] []) .size) (.composite (.composite (.prime (.exponent 6 (.palette 4 3 [121, 139, 172, 255, 786] []) .size) (.composite (.prime (.exponent 6 (.palette 4 3 [120, 136, 163, 229, 592] []) .size) (.prime (.exponent 6 (.composite (.composite (.prime (.palette 4 3 [132, 155, 205, 433] [12964315735]) (.composite (.prime (.palette 4 3 [131, 149, 185, 339] [2079042723]) (.composite (.composite (.prime (.palette 4 3 [128, 141, 167, 273] [5975706753]) (.composite (.composite (.composite (.prime (.palette 4 3 [126, 135, 155, 227] [4248234873]) (.palette 4 3 [119, 124, 133, 148, 202] [12881721561]))))))))))))) .size) (.composite (.composite (.prime (.exponent 6 (.composite (.prime (.palette 4 3 [128, 145, 177, 313] [9487174677]) (.composite (.composite (.prime (.palette 4 3 [126, 137, 161, 252] [7392878439]) (.palette 4 3 [117, 123, 132, 149, 210] [10619595471])))))) .size) (.composite (.prime (.exponent 6 (.palette 4 3 [116, 124, 135, 157, 240] []) .size) (.composite (.composite (.prime (.exponent 6 (.palette 4 3 [115, 120, 127, 141, 186] []) .size) (.composite (.composite (.composite (.prime (.exponent 6 (.palette 4 3 [113, 116, 121, 128, 152] []) .size) (.composite (.prime (.exponent 6 (.palette 4 3 [112, 114, 117, 121, 130] []) .size) .size))))))))))))))))))))))))))))) .size) (.composite (.prime (.exponent 5 (.palette 4 3 [108, 125, 151, 204, 358, 1806] []) .size) (.composite (.composite (.prime (.exponent 5 (.palette 4 3 [106, 119, 141, 181, 291, 1162] []) .size) (.composite (.composite (.prime (.exponent 5 (.palette 4 3 [104, 116, 133, 165, 248, 780] []) .size) (.prime (.exponent 5 (.palette 4 3 [103, 113, 127, 153, 214, 554] []) .size) (.composite (.composite (.prime (.exponent 5 (.palette 4 3 [102, 110, 122, 141, 183, 380] []) .size) (.composite (.prime (.exponent 5 (.palette 4 3 [101, 108, 117, 131, 159, 262] []) .size) (.prime (.exponent 5 (.composite (.composite (.prime (.exponent 6 (.palette 4 3 [105, 112, 121, 136, 184] [17944700061]) .size) (.composite (.prime (.exponent 6 (.palette 4 3 [104, 109, 113, 120, 141] []) .size) (.composite (.composite (.prime (.palette 4 3 [103, 105, 106, 108, 109] [199098795]) .size)))))))) .size) (.composite (.composite (.prime (.exponent 5 (.composite (.prime (.exponent 6 (.palette 4 3 [103, 107, 110, 116, 130] []) .size) .size)) .size) .size)))))))))))))))))))))))) (.exponent 4 (.palette 4 3 [58, 63, 69, 78, 93, 123, 259] []) .size)) (.cut 0)) _ (by decide) (by decide) (by decide)

theorem node3970 : (⟨[⟨3,2,true⟩,⟨7,1,true⟩,⟨17,2,true⟩,⟨29,1,true⟩,⟨31,1,false⟩],33,7⟩ : Box).ClosedBelow (10^21) :=
  sound (cuts := []) (by simp) (.exponent 4 (.composite (.composite (.prime (.exponent 5 (.composite (.prime (.exponent 6 (.palette 4 3 [132, 174, 271, 613, 6372] []) (.exponent 6 (.palette 4 3 [62, 69, 78, 95, 155] [292678575997]) .size)) (.prime (.exponent 6 (.composite (.prime .primitive (.composite (.composite (.prime .primitive (.composite (.composite (.prime .primitive (.prime .primitive (.composite (.composite (.prime (.palette 4 3 [154, 200, 332, 1399] [4458936717]) (.composite (.prime (.palette 4 3 [152, 194, 306, 1129] [7816762209]) (.prime (.palette 4 3 [151, 188, 283, 901] [7251588783]) (.composite (.composite (.prime (.palette 4 3 [148, 180, 256, 678] [5727766761]) (.composite (.prime (.exponent 7 (.palette 4 3 [146, 173, 231, 530] []) .size) (.composite (.composite (.prime (.palette 4 3 [144, 164, 209, 427] [1821198911]) (.composite (.composite (.composite (.prime (.palette 4 3 [141, 157, 195, 355] [6602102087]) (.composite (.prime (.palette 4 3 [139, 154, 185, 316] [4141861979]) (.prime (.palette 4 3 [138, 151, 178, 282] [2817547393]) (.composite (.prime (.palette 4 3 [137, 148, 170, 229] [3510478197]) (.prime (.palette 4 3 [137, 146, 156, 187] [7912658211]) (.palette 4 3 [130, 135, 138, 142, 149] [8341888999])))))))))))))))))))))))))))))))))) (.exponent 6 (.palette 4 3 [61, 66, 71, 77, 99] []) .size)) (.composite (.prime (.exponent 6 (.palette 4 3 [128, 160, 223, 429, 2748] []) .size) (.composite (.composite (.prime (.exponent 6 (.palette 4 3 [125, 151, 205, 359, 1819] []) .size) (.composite (.composite (.prime (.exponent 6 (.palette 4 3 [122, 146, 189, 310, 1321] []) .size) (.prime (.exponent 6 (.palette 4 3 [122, 141, 178, 279, 986] []) .size) (.composite (.composite (.prime (.exponent 6 (.palette 4 3 [119, 136, 168, 245, 725] []) .size) (.composite (.prime (.exponent 6 (.palette 4 3 [118, 133, 159, 220, 545] []) .size) (.prime (.exponent 6 (.palette 4 3 [117, 130, 151, 196, 399] []) .size) (.composite (.composite (.prime (.exponent 6 (.composite (.prime (.palette 4 3 [125, 141, 170, 288] [6896618481]) (.composite (.composite (.prime (.palette 4 3 [123, 134, 154, 232] [6082694107]) (.composite (.composite (.composite (.prime (.palette 4 3 [121, 128, 143, 193] [9903750659]) (.palette 4 3 [115, 119, 126, 137, 172] [13347282723])))))))))) .size) (.composite (.prime (.exponent 6 (.palette 4 3 [114, 122, 132, 151, 221] []) .size) (.composite (.composite (.prime (.exponent 6 (.palette 4 3 [113, 117, 123, 135, 171] []) .size) (.composite (.composite (.composite (.prime (.exponent 6 (.palette 4 3 [111, 113, 117, 123, 140] []) .size) .size)))))))))))))))))))))))))))))) (.exponent 5 (.palette 4 3 [59, 64, 70, 81, 100, 172] []) .size)) (.composite (.prime (.exponent 5 (.palette 4 3 [106, 128, 164, 240, 485, 3865] []) (.exponent 5 (.prime (.palette 4 3 [61, 65, 69, 75, 94] [3748630963]) .size) .size)) (.prime (.exponent 5 (.composite (.prime (.exponent 6 (.palette 4 3 [124, 154, 213, 398, 2365] []) .size) (.composite (.composite (.prime (.exponent 6 (.palette 4 3 [121, 145, 195, 333, 1565] []) .size) (.composite (.composite (.prime (.exponent 6 (.palette 4 3 [119, 140, 180, 288, 1136] []) .size) (.prime (.exponent 6 (.palette 4 3 [118, 136, 169, 258, 849] []) .size) (.composite (.composite (.prime (.exponent 6 (.palette 4 3 [116, 131, 159, 227, 623] []) .size) (.composite (.prime (.exponent 6 (.palette 4 3 [114, 128, 151, 204, 469] []) .size) (.prime (.exponent 6 (.composite (.composite (.prime (.palette 4 3 [125, 143, 182, 343] [10970314309]) (.composite (.prime (.palette 4 3 [123, 138, 164, 268] [3828420137]) (.composite (.composite (.prime (.palette 4 3 [121, 131, 149, 216] [953864259]) (.composite (.composite (.composite (.prime (.palette 4 3 [119, 125, 138, 180] [9449015083]) (.composite (.prime (.palette 4 3 [117, 123, 132, 160] [14015354351]) (.prime (.palette 4 3 [117, 120, 127, 143] [9544536957]) .size))))))))))))))) .size) (.composite (.composite (.prime (.exponent 6 (.composite (.prime (.palette 4 3 [121, 134, 158, 248] [14469025279]) (.composite (.composite (.prime (.exponent 7 (.palette 4 3 [119, 127, 143, 200] []) .size) (.composite (.composite (.composite (.prime (.palette 4 3 [116, 122, 133, 166] [11639192781]) (.composite (.prime (.palette 4 3 [115, 120, 127, 148] [4056710057]) (.palette 4 3 [112, 114, 117, 122, 132] [14127024557])))))))))))) .size) (.composite (.prime (.exponent 6 (.palette 4 3 [111, 117, 125, 140, 190] []) .size) (.composite (.composite (.prime (.exponent 6 (.palette 4 3 [109, 113, 117, 125, 147] []) .size) (.composite (.composite (.composite (.prime (.exponent 6 (.palette 4 3 [107, 109, 112, 114, 120] []) .size) .size))))))))))))))))))))))))))) .size) (.composite (.prime (.exponent 5 (.palette 4 3 [104, 119, 142, 189, 318, 1432] []) .size) (.composite (.composite (.prime (.exponent 5 (.palette 4 3 [102, 114, 133, 168, 259, 922] []) .size) (.composite (.composite (.prime (.exponent 5 (.palette 4 3 [100, 111, 126, 152, 221, 618] []) .size) (.prime (.exponent 5 (.palette 4 3 [100, 108, 120, 142, 191, 439] []) .size) (.composite (.composite (.prime (.exponent 5 (.palette 4 3 [98, 105, 115, 130, 163, 301] []) .size) (.composite (.prime (.exponent 5 (.palette 4 3 [97, 103, 110, 121, 142, 208] []) .size) (.prime (.exponent 5 (.composite (.composite (.prime (.exponent 6 (.palette 4 3 [101, 106, 112, 121, 146] [2969390487]) .size) (.composite (.prime (.exponent 6 (.palette 4 3 [100, 103, 105, 107, 112] []) .size) .size))))) .size) .size))))))))))))))))))))) (.exponent 4 (.palette 4 3 [57, 61, 66, 74, 86, 110, 205] []) .size)) _ (by decide) (by decide) (by decide)

theorem node3971 : (⟨[⟨3,2,true⟩,⟨7,1,true⟩,⟨17,2,true⟩,⟨31,1,true⟩,⟨37,1,false⟩],39,7⟩ : Box).ClosedBelow (10^21) :=
  sound (cuts := []) (by simp) (.exponent 4 (.composite (.prime (.exponent 5 (.palette 4 3 [102, 122, 155, 221, 429, 3029] []) (.exponent 5 (.palette 4 3 [55, 58, 61, 64, 67, 73] [30805317987, 25521430057, 14953654197]) .size)) (.prime (.exponent 5 (.composite (.prime (.exponent 6 (.composite (.composite (.prime (.palette 4 3 [145, 196, 352, 1853] [9815976785]) (.composite (.composite (.prime (.palette 4 3 [141, 187, 313, 1383] [12755462143]) (.prime (.palette 4 3 [140, 179, 285, 1118] [9872852521]) (.composite (.composite (.prime (.palette 4 3 [137, 170, 261, 863] [8784743255]) (.composite (.prime (.palette 4 3 [135, 165, 240, 697] [11946981779]) (.prime (.palette 4 3 [134, 160, 222, 556] [948794269]) (.composite (.composite (.prime (.palette 4 3 [131, 153, 201, 418] [2952613291]) (.composite (.prime (.palette 4 3 [129, 147, 181, 327] [11701585031]) (.composite (.composite (.prime (.palette 4 3 [127, 140, 164, 263] [11373372749]) (.composite (.composite (.composite (.prime (.palette 4 3 [125, 134, 153, 219] [7054033381]) (.composite (.prime (.palette 4 3 [123, 131, 145, 195] [956380129]) (.palette 4 3 [118, 123, 129, 140, 174] [930953157])))))))))))))))))))))))))))) .size) (.composite (.composite (.prime (.exponent 6 (.palette 4 3 [116, 137, 180, 295, 1227] []) .size) (.composite (.composite (.prime (.exponent 6 (.prime (.palette 4 3 [132, 166, 255, 891] [9659951909]) (.composite (.composite (.prime (.palette 4 3 [129, 158, 233, 688] [6245216347]) (.composite (.prime (.palette 4 3 [127, 153, 214, 555] [14555052839]) (.prime (.palette 4 3 [126, 148, 198, 443] [11816180553]) (.composite (.composite (.prime (.palette 4 3 [124, 142, 179, 333] [10053799391]) (.composite (.prime (.palette 4 3 [122, 136, 162, 260] [924992203]) (.palette 4 3 [113, 120, 129, 147, 210] [8443324369]))))))))))))) .size) (.prime (.exponent 6 (.palette 4 3 [112, 128, 156, 229, 665] []) .size) (.composite (.composite (.prime (.exponent 6 (.palette 4 3 [110, 123, 147, 201, 489] []) .size) (.composite (.prime (.exponent 6 (.palette 4 3 [109, 121, 139, 181, 368] []) .size) (.prime (.exponent 6 (.palette 4 3 [108, 117, 132, 161, 269] []) .size) (.composite (.composite (.prime (.exponent 6 (.palette 4 3 [107, 114, 124, 140, 194] [55368412023, 29443179109, 45923741761]) .size) (.composite (.prime (.exponent 6 (.palette 4 3 [106, 110, 115, 124, 149] []) .size) (.composite (.composite (.prime (.exponent 6 (.palette 4 3 [104, 106, 108, 111, 115] []) .size) .size))))))))))))))))))))))) .size) (.composite (.prime (.exponent 5 (.composite (.composite (.prime (.exponent 6 (.palette 4 3 [113, 134, 174, 282, 1122] []) .size) (.composite (.composite (.prime (.exponent 6 (.palette 4 3 [111, 129, 161, 243, 815] []) .size) (.prime (.exponent 6 (.palette 4 3 [110, 125, 151, 219, 608] []) .size) (.composite (.composite (.prime (.exponent 6 (.palette 4 3 [108, 120, 143, 192, 447] []) .size) (.composite (.prime (.exponent 6 (.palette 4 3 [107, 118, 135, 173, 336] []) .size) (.prime (.exponent 6 (.palette 4 3 [106, 115, 128, 154, 246] []) .size) (.composite (.composite (.prime (.exponent 6 (.palette 4 3 [105, 111, 120, 134, 178] [18875108281]) .size) (.composite (.prime (.exponent 6 (.palette 4 3 [104, 108, 112, 118, 136] []) .size) .size)))))))))))))))))) .size) (.composite (.composite (.prime (.exponent 5 (.palette 4 3 [98, 108, 125, 155, 229, 722] []) .size) (.composite (.composite (.prime (.exponent 5 (.prime (.exponent 6 (.palette 4 3 [105, 118, 140, 195, 484] []) .size) (.composite (.composite (.prime (.exponent 6 (.palette 4 3 [103, 114, 132, 172, 356] []) .size) (.composite (.prime (.exponent 6 (.palette 4 3 [102, 111, 125, 154, 268] []) .size) (.prime (.exponent 6 (.palette 4 3 [102, 108, 119, 138, 196] []) .size) (.composite (.composite (.prime (.exponent 6 (.palette 4 3 [100, 105, 111, 119, 141] [5244445813]) .size) (.composite (.prime (.palette 4 3 [99, 102, 104, 105, 108] [173727769]) .size)))))))))))) .size) (.prime (.exponent 5 (.palette 4 3 [96, 103, 113, 131, 169, 344] []) .size) (.composite (.composite (.prime (.exponent 5 (.palette 4 3 [94, 100, 108, 120, 145, 236] []) .size) (.composite (.prime (.exponent 5 (.palette 4 3 [93, 98, 103, 112, 125, 163] []) .size) (.prime (.exponent 5 (.palette 4 3 [93, 96, 100, 103, 107, 114] []) .size) .size)))))))))))))))))) (.exponent 4 (.palette 4 3 [53, 56, 59, 62, 66, 70, 81] []) .size)) _ (by decide) (by decide) (by decide)

theorem node3972 : (⟨[⟨3,2,true⟩,⟨7,1,true⟩,⟨17,2,true⟩],33,9⟩ : Box).ClosedBelow (10^21) :=
  sound (cuts := []) (by simp) (.composite (.composite (.prime (.exponent 3 (.composite (.prime (.exponent 4 (.palette 4 3 [86, 97, 112, 135, 178, 306, 1401] []) .size) (.prime (.exponent 4 (.composite (.prime (.exponent 5 (.composite (.composite (.prime (.exponent 6 (.palette 4 3 [106, 123, 156, 239, 809] []) .size) (.composite (.composite (.prime (.exponent 6 (.palette 4 3 [104, 119, 144, 207, 587] []) .size) (.prime (.exponent 6 (.composite (.composite (.prime (.palette 4 3 [115, 136, 186, 438] [8469024061]) (.composite (.prime (.palette 4 3 [114, 132, 171, 354] [17315231697]) (.prime (.palette 4 3 [113, 127, 158, 282] [17928990015]) (.composite (.composite (.prime (.palette 4 3 [111, 122, 143, 212] [814397657]) (.composite (.prime (.palette 4 3 [109, 117, 129, 166] [20873116237]) (.composite (.composite (.prime (.palette 4 3 [107, 111, 117, 134] [10540679119]) (.palette 4 3 [103, 105, 107, 109, 111] [11380867831]))))))))))))))) .size) (.composite (.composite (.prime (.exponent 6 (.palette 4 3 [101, 111, 128, 163, 322] []) .size) (.composite (.prime (.exponent 6 (.palette 4 3 [100, 109, 121, 147, 242] []) .size) (.prime (.exponent 6 (.palette 4 3 [100, 106, 115, 131, 177] []) .size) (.composite (.composite (.prime (.exponent 6 (.palette 4 3 [98, 102, 107, 113, 128] [2700674997]) .size) .size)))))))))))))))) .size) (.composite (.composite (.prime (.exponent 5 (.palette 4 3 [93, 101, 115, 139, 195, 521] []) .size) (.composite (.composite (.prime (.exponent 5 (.prime (.exponent 6 (.palette 4 3 [99, 109, 126, 166, 349] [17593016699]) .size) (.composite (.composite (.prime (.exponent 6 (.palette 4 3 [97, 105, 118, 146, 256] []) .size) (.composite (.prime (.exponent 6 (.palette 4 3 [96, 103, 112, 131, 193] []) .size) (.prime (.exponent 6 (.palette 4 3 [95, 100, 106, 117, 141] []) .size) .size))))))) .size) (.prime (.exponent 5 (.composite (.composite (.prime (.exponent 6 (.palette 4 3 [96, 104, 117, 143, 248] []) .size) (.composite (.prime (.exponent 6 (.palette 4 3 [95, 102, 111, 129, 187] []) .size) (.prime (.exponent 6 (.palette 4 3 [95, 99, 105, 115, 136] []) .size) .size)))))) .size) (.composite (.composite (.prime (.exponent 5 (.palette 4 3 [89, 93, 99, 107, 123, 170] []) .size) (.composite (.prime (.exponent 5 (.palette 4 3 [88, 92, 95, 100, 106, 117] []) .size) .size)))))))))))))) .size) (.composite (.prime (.exponent 4 (.composite (.composite (.prime (.exponent 5 (.palette 4 3 [91, 100, 113, 135, 186, 476] []) .size) (.composite (.composite (.prime (.exponent 5 (.palette 4 3 [90, 97, 106, 122, 158, 319] []) .size) (.prime (.exponent 5 (.composite (.composite (.prime (.exponent 6 (.palette 4 3 [94, 102, 114, 137, 227] []) .size) (.composite (.prime (.exponent 6 (.palette 4 3 [93, 99, 108, 123, 171] []) .size) (.prime (.exponent 6 (.palette 4 3 [93, 97, 102, 110, 125] []) .size) .size)))))) .size) (.composite (.composite (.prime (.exponent 5 (.palette 4 3 [88, 92, 97, 104, 117, 155] []) .size) (.composite (.prime (.exponent 5 (.palette 4 3 [87, 90, 93, 97, 102, 107] []) .size) .size)))))))))))) .size) (.composite (.composite (.prime (.exponent 4 (.palette 4 3 [83, 88, 95, 103, 117, 149, 283] []) .size) (.composite (.composite (.prime (.exponent 4 (.prime (.exponent 5 (.composite (.composite (.prime (.exponent 6 (.palette 4 3 [90, 96, 105, 122, 181] []) .size) (.composite (.prime (.exponent 6 (.palette 4 3 [89, 94, 100, 110, 136] []) .size) .size))))) .size) (.composite (.composite (.prime (.exponent 5 (.palette 4 3 [84, 88, 92, 97, 105, 124] []) .size) .size)))) .size) (.prime (.exponent 4 (.composite (.composite (.prime (.exponent 5 (.palette 4 3 [84, 87, 91, 96, 103, 120] []) .size) .size))) .size) .size)))))))))))) .size) (.composite (.prime (.exponent 3 (.palette 4 3 [77, 84, 93, 104, 120, 151, 227, 730] []) .size) (.prime (.exponent 3 (.composite (.prime (.exponent 4 (.composite (.composite (.prime (.exponent 5 (.palette 4 3 [89, 97, 109, 128, 173, 410] []) .size) (.composite (.composite (.prime (.exponent 5 (.palette 4 3 [87, 94, 103, 116, 147, 275] []) .size) (.prime (.exponent 5 (.composite (.composite (.prime (.exponent 6 (.palette 4 3 [92, 98, 108, 127, 195] []) .size) (.composite (.prime (.exponent 6 (.palette 4 3 [91, 96, 102, 114, 147] []) .size) .ratio))))) .size) (.composite (.composite (.prime (.exponent 5 (.palette 4 3 [86, 89, 94, 99, 109, 134] []) .size) .size)))))))))) .size) (.composite (.composite (.prime (.exponent 4 (.palette 4 3 [81, 86, 92, 99, 112, 138, 244] []) .size) (.composite (.composite (.prime (.exponent 4 (.prime (.exponent 5 (.composite (.composite (.prime (.exponent 6 (.palette 4 3 [88, 92, 100, 113, 155] []) .size) .ratio))) .size) .ratio) .size) .ratio)))))))) .size) (.composite (.prime (.exponent 3 (.composite (.composite (.prime (.exponent 4 (.palette 4 3 [80, 84, 90, 97, 108, 132, 223] []) .size) (.composite (.composite (.prime (.exponent 4 (.palette 4 3 [79, 82, 86, 90, 97, 108, 142] []) .size) .size)))))) .size) (.composite (.composite (.prime (.exponent 3 (.palette 4 3 [75, 77, 81, 84, 88, 93, 102, 126] []) .size) .size))))))))))) _ (by decide) (by decide) (by decide)

theorem node3973 : (⟨[⟨3,2,true⟩,⟨7,1,true⟩,⟨17,2,true⟩,⟨29,1,false⟩],31,8⟩ : Box).ClosedBelow (10^21) :=
  sound (cuts := [(⟨[⟨3,2,true⟩,⟨7,1,true⟩,⟨17,2,true⟩,⟨29,1,true⟩,⟨31,1,false⟩],33,7⟩ : Box)]) (List.forall_mem_cons.mpr ⟨node3970,(by simp)⟩) (.exponent 3 (.prime (.cut 0) (.composite (.composite (.prime (.exponent 4 (.composite (.prime (.exponent 5 (.palette 4 3 [103, 123, 157, 226, 444, 3238] []) (.exponent 5 (.palette 4 3 [55, 58, 62, 65, 69, 78] [466051427]) .size)) (.prime (.exponent 5 (.composite (.prime (.exponent 6 (.palette 4 3 [120, 147, 200, 364, 1981] []) .size) (.composite (.composite (.prime (.exponent 6 (.palette 4 3 [117, 139, 184, 305, 1311] []) .size) (.composite (.composite (.prime (.exponent 6 (.palette 4 3 [115, 134, 170, 263, 952] []) .size) (.prime (.exponent 6 (.composite (.composite (.prime (.palette 4 3 [130, 160, 237, 711] [15209356047]) (.composite (.prime (.palette 4 3 [128, 155, 218, 574] [15051741099]) (.prime (.palette 4 3 [127, 150, 201, 458] [9198623493]) (.composite (.composite (.prime (.palette 4 3 [125, 143, 182, 344] [749233411]) (.composite (.prime (.palette 4 3 [123, 138, 165, 269] [6894048063]) (.palette 4 3 [114, 121, 131, 149, 217] [9542676589])))))))))))) .size) (.composite (.composite (.prime (.exponent 6 (.palette 4 3 [112, 125, 150, 208, 522] []) .size) (.composite (.prime (.exponent 6 (.palette 4 3 [110, 123, 142, 187, 393] []) .size) (.prime (.exponent 6 (.palette 4 3 [110, 119, 135, 167, 288] []) .size) (.composite (.composite (.prime (.exponent 6 (.palette 4 3 [108, 116, 126, 145, 208] [6733198391]) .size) (.composite (.prime (.exponent 6 (.palette 4 3 [107, 112, 118, 128, 159] []) .size) (.composite (.composite (.prime (.exponent 6 (.palette 4 3 [105, 108, 110, 115, 123] []) .size) .size))))))))))))))))))))))) .size) (.composite (.prime (.exponent 5 (.palette 4 3 [101, 115, 136, 178, 291, 1200] []) .size) (.composite (.composite (.prime (.exponent 5 (.palette 4 3 [99, 110, 127, 158, 237, 772] []) .size) (.composite (.composite (.prime (.exponent 5 (.palette 4 3 [97, 107, 120, 144, 202, 518] []) .size) (.prime (.exponent 5 (.composite (.composite (.prime (.exponent 6 (.palette 4 3 [104, 115, 134, 174, 368] []) .size) (.composite (.prime (.exponent 6 (.palette 4 3 [103, 112, 127, 157, 277] []) .size) (.prime (.exponent 6 (.palette 4 3 [102, 109, 120, 140, 203] []) .size) (.composite (.composite (.prime (.exponent 6 (.palette 4 3 [101, 106, 112, 121, 146] [3632536833]) .size) (.composite (.prime (.exponent 6 (.palette 4 3 [100, 103, 105, 107, 112] []) .size) .size))))))))))) .size) (.composite (.composite (.prime (.exponent 5 (.palette 4 3 [95, 101, 110, 123, 149, 252] []) .size) (.composite (.prime (.exponent 5 (.palette 4 3 [94, 99, 105, 114, 130, 174] []) .size) (.prime (.exponent 5 (.palette 4 3 [94, 97, 101, 106, 111, 122] []) .size) .size)))))))))))))))))) (.exponent 4 (.palette 4 3 [54, 56, 60, 63, 68, 73, 87] []) .size)) (.composite (.prime (.exponent 4 (.palette 4 3 [89, 101, 117, 144, 194, 346, 1788] []) .size) (.prime (.exponent 4 (.composite (.prime (.exponent 5 (.palette 4 3 [98, 112, 131, 169, 270, 1032] []) .size) (.composite (.composite (.prime (.exponent 5 (.palette 4 3 [96, 107, 123, 151, 220, 664] []) .size) (.composite (.composite (.prime (.exponent 5 (.palette 4 3 [95, 104, 116, 137, 187, 446] []) .size) (.prime (.exponent 5 (.composite (.composite (.prime (.exponent 6 (.palette 4 3 [101, 110, 127, 162, 317] []) .size) (.composite (.prime (.exponent 6 (.palette 4 3 [100, 108, 120, 145, 238] []) .size) (.prime (.exponent 6 (.composite (.composite (.prime (.palette 4 3 [105, 114, 130, 174] [5796626679]) (.palette 4 3 [99, 104, 110, 117, 136] [6757662521])))) .size) (.composite (.composite (.prime (.exponent 6 (.palette 4 3 [98, 102, 107, 112, 126] [2462756847]) .size) .size))))))))) .size) (.composite (.composite (.prime (.exponent 5 (.palette 4 3 [93, 98, 106, 117, 139, 217] []) .size) (.composite (.prime (.exponent 5 (.palette 4 3 [92, 96, 101, 109, 120, 150] []) .size) (.prime (.exponent 5 (.composite (.composite (.prime (.palette 4 3 [94, 97, 101, 103, 105] [138496219]) .size))) .size) .size))))))))))))))) .size) (.composite (.prime (.exponent 4 (.palette 4 3 [87, 95, 105, 120, 146, 210, 608] []) .size) (.composite (.composite (.prime (.exponent 4 (.palette 4 3 [86, 91, 99, 110, 127, 169, 361] []) .size) (.composite (.composite (.prime (.exponent 4 (.palette 4 3 [85, 89, 95, 102, 114, 138, 231] []) .size) (.prime (.exponent 4 (.composite (.composite (.prime (.exponent 5 (.palette 4 3 [87, 91, 97, 104, 116, 153] []) .size) (.composite (.prime (.exponent 5 (.palette 4 3 [87, 90, 93, 97, 101, 105] []) .size) .size))))) .size) .size)))))))))))))))) (.exponent 3 (.prime (.exponent 4 (.composite (.composite (.prime (.exponent 5 (.composite (.prime (.palette 4 3 [67, 75, 88, 113, 219] [7507176195, 5613481481, 1826092053]) (.prime (.palette 4 3 [66, 72, 81, 94, 147] [14235792369, 8891282899, 15110311063]) (.composite (.prime (.palette 4 3 [65, 69, 72, 79, 94] [9426778741, 11372289119, 15263309875]) .size))))) .size) (.composite (.prime (.exponent 5 (.palette 4 3 [60, 65, 71, 78, 90, 133] []) .size) (.prime (.exponent 5 (.composite (.prime (.palette 4 3 [63, 66, 69, 73, 81] [9332436027, 8419569329, 6593835933]) .size)) .size) .size)))))) .size) (.composite (.composite (.prime (.exponent 4 (.composite (.prime (.exponent 5 (.palette 4 3 [59, 63, 67, 73, 82, 111] []) .size) .size)) .size) .size)))) .size)) _ (by decide) (by decide) (by decide)

theorem node3974 : (⟨[⟨3,2,true⟩,⟨7,1,true⟩,⟨17,2,true⟩],21,9⟩ : Box).ClosedBelow (10^21) :=
  sound (cuts := [(⟨[⟨3,2,true⟩,⟨7,1,true⟩,⟨17,2,true⟩,⟨23,1,true⟩],31,8⟩ : Box),(⟨[⟨3,2,true⟩,⟨7,1,true⟩,⟨17,2,true⟩,⟨29,1,false⟩],31,8⟩ : Box),(⟨[⟨3,2,true⟩,⟨7,1,true⟩,⟨17,2,true⟩,⟨31,1,true⟩,⟨37,1,false⟩],39,7⟩ : Box),(⟨[⟨3,2,true⟩,⟨7,1,true⟩,⟨17,2,true⟩],33,9⟩ : Box)]) (List.forall_mem_cons.mpr ⟨node3969,(List.forall_mem_cons.mpr ⟨node3973,(List.forall_mem_cons.mpr ⟨node3971,(List.forall_mem_cons.mpr ⟨node3972,(by simp)⟩)⟩)⟩)⟩) (.composite (.prime (.exponent 3 (.composite (.composite (.prime (.exponent 4 (.palette 4 3 [97, 117, 148, 204, 344, 930, 16347] []) (.exponent 4 (.prime (.exponent 5 (.composite (.composite (.prime .primitive (.composite (.prime .primitive (.prime .primitive (.composite (.prime (.palette 4 3 [72, 77, 85, 101, 152] [2276402173]) (.composite (.composite (.prime (.palette 4 3 [70, 73, 78, 84, 100] [2690316807]) .size))))))))))) .size) (.composite (.composite (.prime (.exponent 5 (.composite (.prime (.exponent 6 (.palette 4 3 [71, 81, 97, 132, 296] []) .size) (.prime (.palette 4 3 [70, 78, 89, 110, 199] [2794747003]) (.composite (.prime (.palette 4 3 [69, 74, 80, 92, 127] [2646832615]) (.composite (.composite (.prime (.palette 4 3 [67, 70, 73, 77, 84] [991357221]) .size)))))))) .size) (.composite (.prime (.exponent 5 (.palette 4 3 [64, 69, 76, 86, 104, 179] []) .size) (.prime (.exponent 5 (.composite (.prime (.palette 4 3 [67, 71, 76, 85, 109] [4538466921]) .size)) .size) .size))))))) .size)) (.cut 0)))) (.exponent 3 (.composite (.composite (.prime (.exponent 4 (.palette 4 3 [62, 69, 79, 93, 120, 194, 710] []) .size) (.prime (.exponent 4 (.composite (.composite (.prime (.exponent 5 (.composite (.prime (.exponent 6 (.palette 4 3 [73, 84, 102, 143, 349] []) .size) (.prime (.exponent 6 (.palette 4 3 [73, 81, 94, 119, 234] [38022098975]) .size) (.composite (.prime (.palette 4 3 [71, 77, 85, 100, 150] [688810715]) (.composite (.composite (.prime (.palette 4 3 [70, 73, 78, 84, 99] [379350529]) .size)))))))) .size) (.composite (.prime (.exponent 5 (.palette 4 3 [65, 71, 79, 91, 113, 211] []) .size) (.prime (.exponent 5 (.composite (.prime (.exponent 6 (.palette 4 3 [69, 74, 80, 93, 129] []) .size) (.composite (.composite (.prime (.palette 4 3 [68, 70, 74, 78, 85] [1717326319]) .size))))) .size) (.composite (.prime (.exponent 5 (.palette 4 3 [64, 66, 69, 72, 74, 78] []) .size) .size)))))))) .size) (.composite (.composite (.prime (.exponent 4 (.composite (.prime (.exponent 5 (.palette 4 3 [63, 69, 76, 86, 104, 177] []) .size) (.prime (.exponent 5 (.composite (.prime (.palette 4 3 [67, 71, 76, 85, 108] [447546031]) .size)) .size) .size))) .size) (.composite (.prime (.exponent 4 (.palette 4 3 [59, 62, 66, 69, 73, 81, 98] []) .size) .size))))))))) .size)) (.composite (.composite (.prime (.cut 1) (.prime (.exponent 3 (.composite (.composite (.prime (.cut 2) (.composite (.prime (.exponent 4 (.palette 4 3 [88, 100, 116, 141, 189, 334, 1673] []) .size) (.prime (.exponent 4 (.composite (.prime (.exponent 5 (.composite (.composite (.prime (.exponent 6 (.palette 4 3 [110, 129, 166, 261, 966] []) .size) (.composite (.composite (.prime (.exponent 6 (.palette 4 3 [108, 124, 153, 226, 701] []) .size) (.prime (.exponent 6 (.palette 4 3 [107, 121, 144, 203, 523] []) .size) (.composite (.composite (.prime (.exponent 6 (.palette 4 3 [105, 116, 136, 178, 385] []) .size) (.composite (.prime (.exponent 6 (.palette 4 3 [104, 114, 128, 160, 289] []) .size) (.prime (.exponent 6 (.palette 4 3 [103, 111, 122, 143, 212] [22158456241]) .size) (.composite (.composite (.prime (.exponent 6 (.palette 4 3 [102, 107, 114, 124, 153] [25091635639]) .size) (.composite (.prime (.exponent 6 (.palette 4 3 [101, 104, 106, 110, 117] []) .size) .size)))))))))))))))))) .size) (.composite (.composite (.prime (.exponent 5 (.palette 4 3 [95, 105, 121, 147, 213, 622] []) .size) (.composite (.composite (.prime (.exponent 5 (.prime (.exponent 6 (.palette 4 3 [102, 114, 134, 181, 417] []) .size) (.composite (.composite (.prime (.exponent 6 (.palette 4 3 [100, 110, 126, 159, 306] []) .size) (.composite (.prime (.exponent 6 (.palette 4 3 [99, 107, 119, 143, 230] []) .size) (.prime (.exponent 6 (.palette 4 3 [99, 104, 113, 128, 169] [20019769741]) .size) (.composite (.composite (.prime (.exponent 6 (.palette 4 3 [97, 101, 106, 111, 122] [25839972667]) .size) .size)))))))))) .size) (.prime (.exponent 5 (.palette 4 3 [93, 100, 109, 124, 156, 296] []) .size) (.composite (.composite (.prime (.exponent 5 (.palette 4 3 [92, 97, 104, 114, 134, 203] []) .size) (.composite (.prime (.exponent 5 (.palette 4 3 [91, 95, 100, 106, 116, 140] []) .size) .size)))))))))))))) .size) (.composite (.prime (.exponent 4 (.composite (.composite (.prime (.exponent 5 (.palette 4 3 [94, 103, 118, 143, 203, 569] []) .size) (.composite (.composite (.prime (.exponent 5 (.palette 4 3 [92, 100, 111, 130, 173, 381] []) .size) (.prime (.exponent 5 (.palette 4 3 [92, 98, 106, 121, 150, 271] []) .size) (.composite (.composite (.prime (.exponent 5 (.palette 4 3 [90, 95, 102, 111, 128, 186] []) .size) (.composite (.prime (.exponent 5 (.palette 4 3 [89, 93, 97, 103, 111, 128] []) .size) .size)))))))))))) .size) (.composite (.composite (.prime (.exponent 4 (.palette 4 3 [85, 90, 98, 108, 124, 163, 338] []) .size) (.composite (.composite (.prime (.exponent 4 (.prime (.exponent 5 (.palette 4 3 [88, 94, 100, 112, 133, 216] []) .size) (.composite (.composite (.prime (.exponent 5 (.palette 4 3 [87, 91, 96, 103, 114, 148] []) .size) (.composite (.prime (.exponent 5 (.palette 4 3 [86, 89, 92, 95, 99, 102] []) .size) .size)))))) .size) (.prime (.exponent 4 (.palette 4 3 [83, 86, 90, 95, 101, 112, 143] []) .size) .size))))))))))))))) (.exponent 3 (.composite (.composite (.prime (.exponent 4 (.composite (.prime (.exponent 5 (.palette 4 3 [57, 61, 65, 70, 77, 97] []) .size) .size)) .size) .size))) .size)) (.cut 3))))))) _ (by decide) (by decide) (by decide)

theorem node4135 : (⟨[⟨3,2,true⟩,⟨7,1,true⟩,⟨29,1,true⟩,⟨31,1,true⟩,⟨37,1,false⟩],39,7⟩ : Box).ClosedBelow (10^21) :=
  sound (cuts := []) (by simp) (.exponent 4 (.composite (.prime (.exponent 5 (.palette 4 3 [150, 193, 275, 477, 1357, 30191] []) (.exponent 5 (.prime (.exponent 6 (.palette 4 3 [92, 108, 138, 211, 736] [8224690391, 24674071173, 11046087403]) .size) (.composite (.prime (.exponent 6 (.composite (.composite (.prime (.palette 4 3 [103, 124, 177, 472] [3697451029]) (.composite (.composite (.prime (.palette 4 3 [100, 118, 158, 352] [10707794043]) (.prime (.palette 4 3 [99, 113, 144, 285] [4927142477]) (.composite (.composite (.prime (.palette 4 3 [97, 108, 131, 220] [6827490611]) (.composite (.prime (.palette 4 3 [96, 105, 121, 177] [13071836767]) (.prime (.palette 4 3 [95, 101, 112, 141] [6027535249]) (.palette 4 3 [90, 93, 97, 101, 106] [4215129177])))))))))))))) .size) (.composite (.composite (.prime (.exponent 6 (.palette 4 3 [88, 97, 114, 149, 312] [16894018523]) .size) (.composite (.composite (.prime (.exponent 6 (.palette 4 3 [86, 94, 105, 128, 227] [15175982741]) .size) (.prime (.exponent 6 (.palette 4 3 [85, 91, 99, 115, 169] []) .size) (.composite (.composite (.prime (.exponent 6 (.palette 4 3 [84, 87, 93, 101, 124] [57573925919, 24551496797, 7609632147]) .size) .size))))))))))))) .size)) (.prime (.exponent 5 (.composite (.prime (.exponent 6 (.composite (.composite (.prime (.exponent 7 (.palette 4 3 [258, 422, 1112, 18475] [18227119663]) (.exponent 7 (.palette 4 3 [95, 112, 152, 348] []) .size)) (.composite (.composite (.prime (.exponent 7 (.palette 4 3 [251, 403, 989, 13791] [4331740801]) (.palette 4 3 [90, 103, 128, 233] [103599219])) (.prime (.exponent 7 (.palette 4 3 [249, 386, 902, 11146] []) (.palette 4 3 [89, 98, 115, 182] [398750499])) (.composite (.composite (.prime (.exponent 7 (.palette 4 3 [243, 367, 824, 8606] [21408038697]) (.palette 4 3 [85, 90, 100, 128] [67047971])) (.composite (.prime (.exponent 7 (.palette 4 3 [240, 357, 759, 6947] [17668967149]) (.palette 4 3 [82, 86, 90, 97] [35686699])) (.prime (.exponent 7 (.palette 4 3 [238, 344, 702, 5542] []) .size) (.composite (.composite (.prime (.exponent 7 (.palette 4 3 [233, 330, 636, 4171] [31522052821]) .size) .ratio)))))))))))))))) (.exponent 6 (.palette 4 3 [87, 98, 117, 162, 393] []) .size)) (.composite (.composite (.prime (.exponent 6 (.composite (.composite (.prime (.exponent 7 (.palette 4 3 [244, 387, 931, 12230] [25826047699]) (.palette 4 3 [88, 99, 121, 207] [395289161])) (.prime (.exponent 7 (.palette 4 3 [242, 371, 849, 9884] []) (.palette 4 3 [86, 94, 108, 162] [420801881])) (.composite (.composite (.prime (.exponent 7 (.palette 4 3 [236, 353, 776, 7632] [13772834123]) (.palette 4 3 [82, 86, 94, 113] [257886809])) (.composite (.prime (.exponent 7 (.palette 4 3 [233, 343, 715, 6161] [29502054871]) .size) (.prime (.exponent 7 (.palette 4 3 [231, 331, 661, 4915] []) .size) .ratio)))))))))) (.exponent 6 (.palette 4 3 [83, 90, 103, 128, 230] []) .size)) (.composite (.composite (.prime (.exponent 6 (.prime (.exponent 7 (.palette 4 3 [235, 358, 805, 8879] []) (.palette 4 3 [84, 91, 103, 145] [445913207])) (.composite (.composite (.prime (.exponent 7 (.palette 4 3 [230, 340, 735, 6856] [11410223141]) (.palette 4 3 [80, 83, 89, 102] [253352823])) (.composite (.prime (.exponent 7 (.palette 4 3 [226, 331, 677, 5534] [36348032857]) .size) (.prime (.exponent 7 (.palette 4 3 [225, 319, 626, 4415] []) .size) .ratio))))))) (.exponent 6 (.palette 4 3 [79, 85, 92, 104, 150] [91015397471, 76010221853, 984343763]) .size)) (.prime (.exponent 6 (.palette 4 3 [178, 228, 336, 723, 6631] []) (.exponent 6 (.palette 4 3 [78, 81, 85, 92, 108] [545633133]) .size)) (.composite (.composite (.prime (.exponent 6 (.composite (.prime (.exponent 7 (.palette 4 3 [219, 317, 636, 4873] [40818017729]) .size) .ratio)) .size) .ratio)))))))))))) (.exponent 5 (.composite (.prime (.exponent 6 (.palette 4 3 [88, 100, 120, 169, 429] [13964074673]) .size) (.composite (.composite (.prime (.exponent 6 (.palette 4 3 [86, 95, 110, 142, 284] [12925265507]) .size) (.composite (.composite (.prime (.exponent 6 (.palette 4 3 [84, 92, 102, 122, 206] [6011391629]) .size) (.prime (.exponent 6 (.palette 4 3 [84, 89, 96, 110, 154] []) .size) (.composite (.composite (.prime (.exponent 6 (.palette 4 3 [82, 85, 90, 96, 113] [26970298133]) .size) .size)))))))))))) .size)) (.composite (.prime (.exponent 5 (.composite (.composite (.prime (.exponent 6 (.composite (.composite (.prime (.exponent 7 (.palette 4 3 [238, 376, 891, 11189] [8691342431]) (.palette 4 3 [86, 96, 116, 189] [267687469])) (.prime (.exponent 7 (.palette 4 3 [236, 360, 812, 9043] []) (.palette 4 3 [84, 91, 104, 148] [280373629])) (.composite (.composite (.prime (.exponent 7 (.palette 4 3 [231, 342, 742, 6982] [30582890167]) (.palette 4 3 [80, 84, 90, 104] [521693821])) (.composite (.prime (.exponent 7 (.palette 4 3 [227, 333, 684, 5636] [2790229619]) .size) (.prime (.exponent 7 (.palette 4 3 [226, 321, 632, 4496] []) .size) .ratio)))))))))) (.exponent 6 (.palette 4 3 [81, 88, 100, 122, 211] []) .size)) (.composite (.composite (.prime (.exponent 6 (.prime (.exponent 7 (.palette 4 3 [230, 347, 770, 8123] []) (.palette 4 3 [82, 88, 98, 133] [110907283])) (.composite (.composite (.prime (.exponent 7 (.composite (.prime (.palette 4 3 [330, 703, 6272] [23278459199]) (.prime (.palette 4 3 [327, 667, 5365] [35080593073]) .ratio))) (.palette 4 3 [78, 81, 86, 93] [423370387])) (.composite (.prime (.exponent 7 (.palette 4 3 [221, 321, 648, 5063] [34804439933]) .size) .ratio)))))) (.exponent 6 (.palette 4 3 [78, 83, 89, 100, 137] [19043653457]) .size)) (.prime (.exponent 6 (.palette 4 3 [175, 223, 327, 692, 6067] []) (.exponent 6 (.palette 4 3 [77, 79, 83, 88, 99] [11763963617]) .size)) (.composite (.composite (.prime (.exponent 6 (.composite (.prime (.exponent 7 (.palette 4 3 [214, 308, 608, 4459] [19515625861]) .size) .ratio)) .size) .ratio)))))))))) (.exponent 5 (.palette 4 3 [77, 83, 91, 104, 130, 238] []) .size)) (.composite (.composite (.prime (.exponent 5 (.composite (.composite (.prime (.exponent 6 (.prime (.exponent 7 (.palette 4 3 [223, 334, 725, 7204] []) (.palette 4 3 [80, 84, 92, 118] [563643817])) (.composite (.composite (.prime (.exponent 7 (.composite (.prime (.palette 4 3 [317, 662, 5562] [16359611501]) (.prime (.palette 4 3 [314, 628, 4758] [45809571427]) .ratio))) (.palette 4 3 [76, 78, 80, 83] [355398313])) (.composite (.prime (.exponent 7 .ratio .size) .ratio)))))) (.exponent 6 (.palette 4 3 [76, 80, 85, 94, 122] [37165912643]) .size)) (.prime (.exponent 6 (.palette 4 3 [171, 216, 314, 651, 5380] []) (.exponent 6 (.palette 4 3 [75, 77, 79, 83, 88] [24513793523]) .size)) .ratio)))) (.exponent 5 (.palette 4 3 [74, 77, 82, 88, 99, 135] []) .size)) (.composite (.composite (.prime (.exponent 5 (.prime (.exponent 6 (.palette 4 3 [167, 210, 303, 617, 4833] []) .size) .ratio) .size) .ratio))))))))))) (.exponent 4 (.palette 4 3 [74, 82, 93, 111, 143, 223, 815] []) .size)) _ (by decide) (by decide) (by decide)

theorem node4136 : (⟨[⟨3,2,true⟩,⟨7,1,true⟩,⟨29,1,true⟩,⟨31,1,true⟩],33,8⟩ : Box).ClosedBelow (10^21) :=
  sound (cuts := [(⟨[⟨3,2,true⟩,⟨7,1,true⟩,⟨29,1,true⟩,⟨31,1,true⟩,⟨37,1,false⟩],39,7⟩ : Box)]) (List.forall_mem_cons.mpr ⟨node4135,(by simp)⟩) (.composite (.composite (.prime (.cut 0) (.composite (.prime (.exponent 4 (.palette 4 3 [123, 146, 184, 251, 408, 1056, 16673] []) (.exponent 4 (.prime (.exponent 5 (.composite (.prime (.exponent 6 (.composite (.composite (.prime (.palette 4 3 [99, 118, 165, 406] [7640824731]) (.composite (.composite (.prime (.palette 4 3 [96, 113, 146, 303] [8232211157]) (.palette 4 3 [87, 96, 108, 133, 245] [1279973143]))))))) .size) (.composite (.composite (.prime (.exponent 6 (.palette 4 3 [85, 94, 108, 138, 269] [5895491957]) .size) (.composite (.composite (.prime (.exponent 6 (.palette 4 3 [83, 90, 100, 119, 195] [18552513819]) .size) (.prime (.exponent 6 (.palette 4 3 [83, 87, 94, 107, 145] []) .size) (.composite (.composite (.prime (.exponent 6 (.composite (.prime (.palette 4 3 [84, 88, 94, 107] [77744662791, 61668399893, 67069879643]) .size)) .size) .size)))))))))))) .size) (.composite (.prime (.exponent 5 (.composite (.composite (.prime (.exponent 6 (.palette 4 3 [84, 91, 105, 132, 246] [4691010313]) .size) (.composite (.composite (.prime (.exponent 6 (.palette 4 3 [82, 88, 97, 114, 178] [9018976711]) .size) (.prime (.exponent 6 (.palette 4 3 [81, 85, 91, 102, 133] []) .size) .ratio))))))) .size) (.composite (.composite (.prime (.exponent 5 (.composite (.composite (.prime (.exponent 6 (.palette 4 3 [80, 86, 93, 107, 158] [273094789]) .size) (.prime (.exponent 6 (.palette 4 3 [79, 83, 88, 96, 118] []) .size) .size)))) .size) .ratio)))))) .size)) (.prime (.exponent 4 (.composite (.prime (.exponent 5 (.composite (.composite (.prime (.exponent 6 (.composite (.composite (.prime (.exponent 7 (.palette 4 3 [229, 357, 826, 9628] [29786289329]) (.exponent 7 (.palette 4 3 [82, 91, 107, 163] [1752286256131]) .size)) (.prime (.exponent 7 (.palette 4 3 [227, 342, 753, 7781] []) (.palette 4 3 [81, 87, 96, 127] [371647411])) (.composite (.composite (.prime (.exponent 7 (.palette 4 3 [222, 326, 688, 6008] [16448234713]) (.palette 4 3 [77, 80, 84, 89] [575951539])) (.composite (.prime (.exponent 7 (.palette 4 3 [219, 316, 634, 4850] [25607314781]) .size) .ratio))))))))) (.exponent 6 (.palette 4 3 [79, 85, 95, 113, 181] []) .size)) (.composite (.composite (.prime (.exponent 6 (.prime (.exponent 7 (.palette 4 3 [221, 330, 714, 6990] []) (.palette 4 3 [79, 84, 91, 114] [231399997])) (.composite (.composite (.prime (.exponent 7 (.palette 4 3 [216, 314, 652, 5397] [28304062711]) .size) .ratio)))) (.exponent 6 (.palette 4 3 [75, 80, 84, 93, 118] [36118498463]) .size)) (.prime (.exponent 6 (.palette 4 3 [170, 215, 311, 642, 5220] []) (.exponent 6 (.palette 4 3 [74, 76, 79, 82, 85] [39166911503]) .size)) .ratio))))))) (.exponent 5 (.composite (.composite (.prime (.exponent 6 (.palette 4 3 [81, 87, 99, 120, 204] [24351218213]) .size) (.composite (.composite (.prime (.exponent 6 (.palette 4 3 [79, 84, 91, 104, 148] [31677700971]) .size) (.prime (.palette 4 3 [78, 82, 86, 93, 111] []) .size))))))) .size)) (.composite (.composite (.prime (.exponent 5 (.composite (.composite (.prime (.exponent 6 (.prime (.exponent 7 (.palette 4 3 [215, 317, 672, 6198] []) (.palette 4 3 [77, 80, 86, 101] [231727303])) (.composite (.composite (.prime (.exponent 7 .ratio .size) .ratio)))) (.exponent 6 (.palette 4 3 [74, 77, 81, 87, 105] [37899601037]) .size)) .ratio))) (.exponent 5 (.palette 4 3 [72, 75, 79, 84, 92, 116] []) .size)) .ratio))))) (.exponent 4 (.composite (.prime (.exponent 5 (.composite (.composite (.prime (.exponent 6 (.composite (.composite (.prime (.palette 4 3 [89, 102, 126, 223] [24500950163]) (.prime (.palette 4 3 [89, 97, 114, 180] [17897597557]) (.composite (.composite (.prime (.palette 4 3 [86, 93, 105, 139] [21169260811]) (.composite (.prime (.palette 4 3 [85, 90, 96, 112] [24193125527]) .size))))))))) .size) (.composite (.composite (.prime (.exponent 6 (.palette 4 3 [80, 86, 94, 108, 162] [16393896559]) .size) (.prime (.exponent 6 (.palette 4 3 [80, 83, 88, 97, 121] []) .size) .ratio))))))) .size) (.composite (.composite (.prime (.exponent 5 (.composite (.composite (.prime (.exponent 6 (.palette 4 3 [78, 84, 90, 102, 144] [22097868541]) .size) (.prime (.exponent 6 (.palette 4 3 [78, 81, 85, 92, 107] []) .size) .size)))) .size) .ratio))))) .size)) (.composite (.prime (.exponent 4 (.composite (.composite (.prime (.exponent 5 (.composite (.composite (.prime (.exponent 6 (.prime (.exponent 7 (.palette 4 3 [210, 308, 643, 5671] []) (.palette 4 3 [75, 78, 82, 92] [530134307])) .ratio) (.exponent 6 (.palette 4 3 [72, 76, 79, 83, 96] [3262280833]) .size)) .ratio))) (.exponent 5 (.palette 4 3 [71, 74, 78, 82, 88, 107] []) .size)) .ratio))) (.exponent 4 (.composite (.composite (.prime (.exponent 5 (.composite (.composite (.prime (.exponent 6 (.palette 4 3 [76, 80, 85, 93, 120] [19351605301]) .size) .ratio))) .size) .size))) .size)) .ratio)))))))) _ (by decide) (by decide) (by decide)

theorem node4137 : (⟨[⟨3,2,true⟩,⟨7,1,true⟩,⟨29,1,true⟩],31,9⟩ : Box).ClosedBelow (10^21) :=
  sound (cuts := [(⟨[⟨3,2,true⟩,⟨7,1,true⟩,⟨29,1,true⟩,⟨31,1,true⟩],33,8⟩ : Box)]) (List.forall_mem_cons.mpr ⟨node4136,(by simp)⟩) (.prime (.exponent 3 (.cut 0) (.exponent 3 (.composite (.composite (.prime (.exponent 4 (.composite (.prime (.exponent 5 (.palette 4 3 [84, 97, 116, 151, 243, 973] []) .size) (.prime (.exponent 5 (.composite (.prime (.exponent 6 (.palette 4 3 [94, 109, 134, 199, 595] [9789752549]) .size) (.composite (.composite (.prime (.exponent 6 (.palette 4 3 [92, 103, 123, 167, 394] [9854336831]) .size) (.composite (.composite (.prime (.exponent 6 (.prime (.palette 4 3 [99, 114, 144, 286] [5415918917]) (.composite (.composite (.prime (.palette 4 3 [97, 108, 132, 221] [14466462011]) (.palette 4 3 [90, 96, 105, 121, 178] [2296564337]))))) .size) (.prime (.exponent 6 (.palette 4 3 [89, 96, 107, 129, 213] []) .size) (.composite (.composite (.prime (.exponent 6 (.palette 4 3 [88, 93, 101, 114, 157] [14341248409]) .size) .ratio)))))))))))) .size) (.composite (.prime (.exponent 5 (.composite (.composite (.prime (.exponent 6 (.palette 4 3 [90, 101, 119, 160, 360] [478986619]) .size) (.composite (.composite (.prime (.exponent 6 (.palette 4 3 [88, 97, 110, 138, 262] [17798456053]) .size) (.prime (.exponent 6 (.palette 4 3 [88, 94, 104, 124, 195] []) .size) (.composite (.composite (.prime (.exponent 6 (.palette 4 3 [86, 91, 98, 109, 143] [9600503741]) .size) .ratio)))))))))) .size) (.composite (.composite (.prime (.exponent 5 (.composite (.composite (.prime (.exponent 6 (.palette 4 3 [86, 94, 106, 130, 232] [17693873647]) .size) (.prime (.exponent 6 (.palette 4 3 [86, 91, 100, 117, 173] []) .size) .ratio)))) .size) (.composite (.composite (.prime (.exponent 5 (.prime (.exponent 6 (.palette 4 3 [84, 89, 96, 110, 155] []) .size) .ratio) .size) .ratio))))))))))) .size) (.composite (.prime (.exponent 4 (.palette 4 3 [75, 82, 92, 106, 130, 189, 537] []) .size) (.prime (.exponent 4 (.composite (.prime (.exponent 5 (.composite (.composite (.prime (.exponent 6 (.palette 4 3 [88, 97, 113, 148, 310] [5599768021]) .size) (.composite (.composite (.prime (.exponent 6 (.prime (.palette 4 3 [94, 105, 128, 225] [3277458007]) (.composite (.composite (.prime (.palette 4 3 [91, 100, 117, 174] [1681802281]) .ratio)))) .size) (.prime (.exponent 6 (.palette 4 3 [85, 91, 99, 115, 168] []) .size) .ratio))))))) .size) (.composite (.composite (.prime (.exponent 5 (.composite (.composite (.prime (.exponent 6 (.palette 4 3 [84, 91, 101, 120, 199] [9285139873]) .size) (.prime (.exponent 6 (.palette 4 3 [83, 88, 95, 108, 149] []) .size) .ratio)))) .size) .ratio))))) .size) (.composite (.prime (.exponent 4 (.composite (.composite (.prime (.exponent 5 (.composite (.composite (.prime (.exponent 6 (.palette 4 3 [82, 89, 98, 115, 182] [18841451237]) .size) .ratio))) .size) .ratio))) .size) .ratio)))))))) .size)) (.composite (.composite (.prime (.exponent 3 (.composite (.prime (.exponent 4 (.palette 4 3 [120, 142, 177, 240, 385, 967, 13969] []) (.exponent 4 (.prime (.exponent 5 (.composite (.prime (.exponent 6 (.palette 4 3 [84, 95, 111, 151, 340] [14744468949]) .size) (.composite (.composite (.prime (.exponent 6 (.palette 4 3 [82, 89, 102, 126, 225] [11153263631]) .size) (.composite (.composite (.prime (.exponent 6 (.palette 4 3 [80, 86, 94, 109, 163] [8597160097]) .size) (.prime (.exponent 6 (.palette 4 3 [80, 84, 89, 98, 122] [38855821501, 23688667063]) .size) .ratio))))))))) .size) (.composite (.prime (.exponent 5 (.composite (.composite (.prime (.exponent 6 (.palette 4 3 [81, 87, 99, 121, 206] [16567119499]) .size) (.composite (.composite (.prime (.exponent 6 (.palette 4 3 [79, 84, 91, 104, 149] [22527205093]) .size) .ratio)))))) .size) (.composite (.composite (.prime (.exponent 5 (.composite (.composite (.prime (.exponent 6 (.palette 4 3 [77, 82, 88, 98, 132] [33389983807]) .size) .ratio))) .size) .ratio)))))) .size)) (.prime (.exponent 4 (.composite (.prime (.exponent 5 (.composite (.composite (.prime (.exponent 6 (.composite (.composite (.prime (.exponent 7 (.palette 4 3 [219, 337, 756, 8066] [26943597827]) (.palette 4 3 [79, 86, 98, 136] [431206873])) (.prime (.exponent 7 (.palette 4 3 [218, 323, 689, 6519] [24730214533]) (.palette 4 3 [78, 82, 88, 106] [405413353])) .ratio)))) (.exponent 6 (.palette 4 3 [76, 81, 89, 103, 152] []) .size)) (.composite (.composite (.prime (.exponent 6 (.prime (.exponent 7 (.palette 4 3 [212, 311, 653, 5856] [40459016971]) (.palette 4 3 [75, 79, 83, 96] [471700711])) .ratio) (.exponent 6 (.palette 4 3 [73, 76, 80, 85, 99] [40701828589]) .size)) .ratio)))))) (.exponent 5 (.palette 4 3 [73, 78, 84, 93, 110, 171] []) .size)) (.composite (.composite (.prime (.exponent 5 .ratio (.exponent 5 (.palette 4 3 [70, 73, 76, 79, 84, 97] []) .size)) .ratio))))) (.exponent 4 (.composite (.prime (.exponent 5 (.composite (.composite (.prime (.exponent 6 (.palette 4 3 [79, 85, 96, 115, 187] [14943034771]) .size) (.composite (.composite (.prime (.exponent 6 (.palette 4 3 [77, 82, 89, 99, 136] [16953485917]) .size) .ratio)))))) .size) (.composite (.composite (.prime (.exponent 5 (.composite (.composite (.prime (.exponent 6 .ratio .size) .ratio))) .size) .size))))) .size)) .ratio))) (.exponent 3 (.palette 4 3 [66, 71, 78, 86, 97, 115, 159, 377] []) .size)) (.composite (.prime (.exponent 3 (.palette 4 3 [103, 117, 136, 165, 214, 325, 718, 7279] []) (.exponent 3 (.prime (.exponent 4 (.composite (.prime (.exponent 5 (.composite (.composite (.prime (.exponent 6 (.palette 4 3 [78, 84, 94, 112, 177] [7270440901]) .size) (.composite (.composite (.prime (.exponent 6 .ratio .size) .ratio)))))) .size) .ratio)) .size) .ratio) .size)) .ratio)))))) _ (by decide) (by decide) (by decide)

theorem node4138 : (⟨[⟨3,2,true⟩,⟨7,1,true⟩,⟨29,1,false⟩],31,9⟩ : Box).ClosedBelow (10^21) :=
  sound (cuts := [(⟨[⟨3,2,true⟩,⟨7,1,true⟩,⟨29,1,true⟩],31,9⟩ : Box)]) (List.forall_mem_cons.mpr ⟨node4137,(by simp)⟩) (.exponent 2 (.cut 0) (.exponent 2 (.prime (.exponent 3 (.composite (.composite (.prime (.exponent 4 (.composite (.prime (.exponent 5 (.palette 4 3 [85, 98, 118, 155, 252, 1041] []) .size) (.prime (.exponent 5 (.composite (.prime (.exponent 6 (.palette 4 3 [95, 111, 137, 206, 637] [18921178429, 17990684599, 13338215449]) .size) (.composite (.composite (.prime (.exponent 6 (.palette 4 3 [93, 105, 126, 173, 421] [7449580885]) .size) (.composite (.composite (.prime (.exponent 6 (.palette 4 3 [91, 101, 116, 149, 306] [19672971881, 10552852283, 13418317653]) .size) (.prime (.exponent 6 (.palette 4 3 [91, 98, 109, 134, 228] []) .size) (.composite (.composite (.prime (.palette 4 3 [89, 94, 103, 118, 168] []) .ratio)))))))))))) .size) (.composite (.prime (.exponent 5 (.composite (.composite (.prime (.exponent 6 (.composite (.composite (.prime (.palette 4 3 [102, 122, 165, 385] [14561910187]) (.prime (.palette 4 3 [102, 117, 150, 311] [8363885981]) (.composite (.composite (.prime (.palette 4 3 [99, 111, 137, 240] []) (.palette 4 3 [92, 98, 108, 127, 194] [2625181289])))))))) .size) (.composite (.composite (.prime (.exponent 6 (.prime (.palette 4 3 [99, 113, 143, 280] [344227187]) (.composite (.composite (.prime (.palette 4 3 [97, 107, 130, 216] []) (.composite (.prime (.palette 4 3 [95, 104, 120, 174] [5260258017]) .ratio)))))) .size) (.prime (.exponent 6 (.palette 4 3 [89, 96, 106, 128, 209] []) .size) (.composite (.composite (.prime (.palette 4 3 [87, 92, 100, 112, 153] []) .ratio)))))))))) .size) (.composite (.composite (.prime (.exponent 5 (.composite (.composite (.prime (.exponent 6 (.palette 4 3 [87, 96, 108, 134, 248] [14256302693]) .size) (.prime (.exponent 6 (.palette 4 3 [87, 93, 102, 121, 185] []) .size) .ratio)))) .size) (.composite (.composite (.prime (.exponent 5 (.prime (.exponent 6 (.palette 4 3 [85, 90, 98, 114, 166] []) .size) .ratio) .size) .ratio))))))))))) .size) (.composite (.prime (.exponent 4 (.palette 4 3 [76, 83, 94, 108, 132, 196, 574] []) .size) (.prime (.exponent 4 (.composite (.prime (.exponent 5 (.composite (.composite (.prime (.exponent 6 (.palette 4 3 [89, 99, 116, 153, 332] [84456455]) .size) (.composite (.composite (.prime (.exponent 6 (.palette 4 3 [87, 95, 107, 132, 241] [14983181353]) .size) (.prime (.exponent 6 (.palette 4 3 [86, 92, 101, 119, 180] []) .size) .ratio))))))) .size) (.composite (.composite (.prime (.exponent 5 (.composite (.composite (.prime (.exponent 6 (.palette 4 3 [85, 92, 103, 124, 213] [10495480907]) .size) (.prime (.exponent 6 (.palette 4 3 [84, 89, 97, 112, 159] []) .size) .ratio)))) .size) .ratio))))) .size) (.composite (.prime (.exponent 4 (.composite (.composite (.prime (.exponent 5 (.composite (.composite (.prime (.exponent 6 (.palette 4 3 [83, 90, 100, 119, 195] [9513437623]) .size) .ratio))) .size) .ratio))) .size) .ratio)))))))) .size) (.composite (.composite (.prime (.exponent 3 (.composite (.prime (.exponent 4 (.palette 4 3 [74, 81, 90, 103, 125, 179, 481] []) .size) (.prime (.exponent 4 (.composite (.prime (.exponent 5 (.composite (.composite (.prime (.exponent 6 (.palette 4 3 [86, 94, 109, 140, 278] [5996305829]) .size) (.composite (.composite (.prime (.exponent 6 (.prime (.palette 4 3 [91, 101, 121, 201] [10392223559]) .ratio) .size) .ratio)))))) .size) (.composite (.composite (.prime (.exponent 5 (.composite (.composite (.prime (.exponent 6 (.palette 4 3 [82, 88, 97, 114, 179] [11430533681]) .size) .ratio))) .size) .ratio))))) .size) .ratio))) .size) (.composite (.prime (.exponent 3 (.palette 4 3 [68, 72, 78, 84, 92, 106, 133, 251] []) .size) .ratio)))))) .size)) _ (by decide) (by decide) (by decide)

theorem node4141 (cut4139 : (⟨[⟨3,2,true⟩,⟨7,1,true⟩,⟨23,1,false⟩],25,9⟩ : Box).ClosedBelow (10^21)) (cut4140 : (⟨[⟨3,2,true⟩,⟨7,1,true⟩,⟨19,1,false⟩],21,9⟩ : Box).ClosedBelow (10^21)) : (⟨[⟨3,2,true⟩,⟨7,1,true⟩],15,10⟩ : Box).ClosedBelow (10^21) :=
  sound (cuts := [(⟨[⟨3,2,true⟩,⟨7,1,true⟩,⟨17,2,true⟩,⟨19,1,true⟩],21,8⟩ : Box),(⟨[⟨3,2,true⟩,⟨7,1,true⟩,⟨17,2,true⟩],21,9⟩ : Box),(⟨[⟨3,2,true⟩,⟨7,1,true⟩,⟨19,1,false⟩],21,9⟩ : Box),(⟨[⟨3,2,true⟩,⟨7,1,true⟩,⟨23,1,false⟩],25,9⟩ : Box),(⟨[⟨3,2,true⟩,⟨7,1,true⟩,⟨29,1,false⟩],31,9⟩ : Box)]) (List.forall_mem_cons.mpr ⟨node3967,(List.forall_mem_cons.mpr ⟨node3974,(List.forall_mem_cons.mpr ⟨cut4140,(List.forall_mem_cons.mpr ⟨cut4139,(List.forall_mem_cons.mpr ⟨node4138,(by simp)⟩)⟩)⟩)⟩)⟩) (.composite (.prime (.exponent 2 (.prime (.palette 4 3 [122, 154, 204, 298, 503, 1161, 6036, 775206] []) (.composite (.prime (.palette 4 3 [119, 145, 188, 261, 415, 884, 3837, 277904] []) (.composite (.composite (.prime (.palette 4 3 [115, 139, 174, 232, 355, 697, 2528, 108335] []) (.prime (.palette 4 3 [114, 134, 164, 215, 314, 570, 1772, 51503] []) (.composite (.composite (.prime (.palette 4 3 [112, 129, 155, 198, 275, 460, 1263, 23830] []) (.composite (.prime (.palette 4 3 [110, 126, 149, 184, 245, 389, 938, 12418] []) (.prime (.palette 4 3 [110, 124, 143, 171, 221, 330, 713, 6974] []) (.composite (.prime (.palette 4 3 [108, 120, 136, 159, 198, 279, 547, 3796] []) .ratio))))))))))))))) (.exponent 2 (.prime (.exponent 3 (.cut 0) (.exponent 3 (.composite (.prime (.exponent 4 (.palette 4 3 [67, 78, 94, 118, 169, 335, 2400] []) (.exponent 4 (.palette 4 3 [43, 46, 50, 54, 59, 70, 104] []) .size)) (.composite (.composite (.prime (.exponent 4 (.palette 4 3 [65, 74, 85, 102, 137, 234, 1041] []) .size) (.prime (.exponent 4 (.composite (.composite (.prime (.exponent 5 (.palette 4 3 [71, 79, 93, 116, 173, 511] []) .size) (.composite (.prime (.exponent 5 (.palette 4 3 [70, 77, 87, 103, 137, 310] []) .size) (.prime (.exponent 5 (.composite (.prime (.palette 4 3 [75, 82, 91, 112, 190] [2785533329]) (.composite (.composite (.prime (.palette 4 3 [73, 77, 84, 94, 125] [2308607747]) (.composite (.composite (.prime (.palette 4 3 [71, 75, 77, 81, 91] [283649517]) .size)))))))) .size) (.composite (.prime (.exponent 5 (.palette 4 3 [68, 72, 76, 81, 90, 115] []) .size) .size)))))))) .size) (.composite (.composite (.prime (.exponent 4 (.palette 4 3 [63, 68, 74, 83, 97, 125, 260] []) .size) (.composite (.prime (.exponent 4 (.palette 4 3 [62, 66, 71, 76, 83, 98, 143] []) .size) (.prime (.exponent 4 (.composite (.prime (.exponent 5 (.palette 4 3 [64, 67, 70, 73, 76, 82] []) .size) .size)) .size) .size)))))))))))) (.exponent 3 (.composite (.prime (.exponent 4 (.composite (.composite (.prime (.exponent 5 (.palette 4 3 [47, 52, 56, 63, 77, 126] []) .size) (.prime (.exponent 5 (.palette 4 3 [47, 49, 52, 55, 60, 69] [23924004353]) .size) .size)))) .size) .size)) .size))) (.cut 1)) (.exponent 2 (.prime (.palette 4 3 [60, 68, 79, 96, 122, 175, 355, 2682] []) (.composite (.prime (.palette 4 3 [58, 64, 73, 84, 100, 133, 225, 961] []) (.composite (.composite (.prime (.palette 4 3 [56, 62, 67, 74, 86, 105, 148, 374] []) (.prime (.palette 4 3 [56, 60, 63, 69, 76, 86, 104, 178] []) (.composite (.composite (.prime (.palette 4 3 [55, 57, 60, 63, 66, 69, 74, 82] []) .size)))))))))) (.exponent 2 (.prime (.exponent 3 (.composite (.prime (.exponent 4 (.composite (.composite (.prime (.exponent 5 (.palette 4 3 [49, 54, 60, 68, 86, 157] []) .size) (.prime (.exponent 5 (.composite (.composite (.prime .primitive .size))) .size) .size)))) .size) (.composite (.composite (.prime (.exponent 4 (.prime (.exponent 5 (.palette 4 3 [47, 49, 52, 55, 60, 68] [4622577819]) .size) .size) .size) .size))))) .size) .size) .size)))) (.prime (.cut 2) (.composite (.prime (.cut 3) (.composite (.composite (.prime (.cut 4) (.prime (.exponent 2 (.composite (.composite (.prime (.exponent 3 (.composite (.prime (.exponent 4 (.palette 4 3 [118, 140, 175, 236, 376, 935, 13068] []) (.exponent 4 (.prime (.exponent 5 (.composite (.prime (.exponent 6 (.palette 4 3 [83, 93, 109, 146, 318] [6298743701, 18896231103]) .size) (.composite (.composite (.prime (.exponent 6 (.palette 4 3 [81, 88, 100, 122, 210] [18204203245]) .size) (.composite (.composite (.prime (.exponent 6 (.palette 4 3 [79, 85, 92, 105, 153] [25167619681, 75502859043]) .size) .ratio)))))))) .size) (.composite (.prime (.exponent 5 (.composite (.composite (.prime (.exponent 6 (.palette 4 3 [80, 86, 97, 117, 193] [13094371937]) .size) (.composite (.composite (.prime (.exponent 6 (.palette 4 3 [78, 83, 89, 101, 140] [31617263087]) .size) .ratio)))))) .size) .ratio))) .size)) (.prime (.exponent 4 (.composite (.prime (.exponent 5 (.composite (.composite (.prime (.exponent 6 (.composite (.composite (.prime (.exponent 7 (.palette 4 3 [216, 329, 731, 7546] [34219655113]) (.palette 4 3 [78, 84, 95, 127] [335537099])) (.prime (.exponent 7 (.palette 4 3 [214, 316, 667, 6099] []) (.palette 4 3 [76, 80, 85, 99] [754047995])) .ratio)))) (.exponent 6 (.palette 4 3 [75, 80, 87, 100, 142] []) .size)) .ratio))) (.exponent 5 (.palette 4 3 [72, 77, 82, 91, 106, 160] []) .size)) .ratio)) (.exponent 4 (.composite (.prime (.exponent 5 (.composite (.composite (.prime (.exponent 6 (.palette 4 3 [78, 84, 94, 111, 175] [9808838009]) .size) (.composite (.composite (.prime (.exponent 6 (.palette 4 3 [76, 81, 87, 96, 127] [15628038743]) .size) .ratio)))))) .size) .ratio)) .size)) .ratio))) (.exponent 3 (.palette 4 3 [66, 71, 77, 85, 96, 113, 153, 353] []) .size)) (.composite (.prime (.exponent 3 (.palette 4 3 [102, 116, 135, 163, 210, 318, 695, 6810] []) (.exponent 3 (.prime (.exponent 4 (.composite (.prime (.exponent 5 (.composite (.composite (.prime (.exponent 6 (.palette 4 3 [77, 83, 92, 108, 166] [31852560527, 13936657099]) .size) .ratio))) .size) .ratio)) .size) .ratio) .size)) .ratio))))) (.exponent 2 (.composite (.composite (.prime (.exponent 3 (.composite (.prime (.exponent 4 (.palette 4 3 [72, 79, 88, 100, 119, 168, 421] []) .size) (.prime (.exponent 4 (.composite (.prime (.exponent 5 (.composite (.composite (.prime (.exponent 6 (.palette 4 3 [83, 91, 105, 131, 243] [10048089677]) .size) (.composite (.composite (.prime (.exponent 6 (.palette 4 3 [82, 88, 97, 113, 176] [22137523139]) .size) .ratio)))))) .size) .ratio)) .size) .ratio))) .size) (.composite (.prime (.exponent 3 (.palette 4 3 [66, 71, 76, 82, 89, 101, 124, 219] []) .size) .ratio))))) .size)) (.composite (.composite (.prime (.exponent 2 (.composite (.prime (.exponent 3 .ratio (.exponent 3 (.prime (.exponent 4 .ratio .size) .ratio) .size)) .ratio)) (.exponent 2 (.composite (.prime (.palette 4 3 [64, 67, 72, 76, 81, 90, 104, 154] []) .ratio)) .size)) .ratio)))))))))))) _ (by decide) (by decide) (by decide)
end RankTwelveCertificate

theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro cut4140 cut4139
  apply (RankTwelveExport.closed_iff ([(3,2,true),(7,1,true)],15,10)).mpr
  exact RankTwelveCertificate.node4141 ((RankTwelveExport.closed_iff ([(3,2,true),(7,1,true),(23,1,false)],25,9)).mp cut4139) ((RankTwelveExport.closed_iff ([(3,2,true),(7,1,true),(19,1,false)],21,9)).mp cut4140)
