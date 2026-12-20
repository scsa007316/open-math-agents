import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H4_R1_H3_R1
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

theorem node3920 : (⟨[⟨3,1,true⟩,⟨11,1,true⟩,⟨17,1,true⟩,⟨19,2,false⟩],21,8⟩ : Box).ClosedBelow (10^21) :=
  sound (cuts := []) (by simp) (.exponent 3 (.composite (.prime (.exponent 4 (.composite (.composite (.prime (.exponent 5 (.prime (.exponent 6 (.composite (.composite (.prime (.exponent 7 (.palette 5 7 [283, 539, 1913, 77891] []) (.exponent 7 (.palette 5 7 [114, 162, 314, 2105] [1678786981289]) (.palette 5 7 [46, 48, 51, 56] [1164455477]))) (.composite (.prime (.exponent 7 (.prime (.palette 5 7 [513, 1697, 54377] [32108178187]) .ratio) (.palette 5 7 [109, 148, 265, 1326] [438729521])) .ratio))))) (.exponent 6 (.palette 5 7 [94, 120, 171, 343, 2512] [22251155231]) (.exponent 6 (.palette 5 7 [47, 50, 54, 61, 81] [1181039929601]) .size))) (.composite (.composite (.prime (.exponent 6 (.palette 5 7 [182, 264, 484, 1553, 45559] []) (.exponent 6 (.palette 5 7 [88, 107, 145, 255, 1231] [20053159799]) .size)) .ratio)))) (.exponent 5 (.prime (.exponent 6 (.composite (.composite (.prime (.palette 5 7 [122, 175, 355, 2685] [21960756625]) (.composite (.prime (.palette 5 7 [119, 167, 315, 1875] [6391390445]) .ratio))))) (.palette 5 7 [48, 51, 55, 63, 86] [868942315])) (.composite (.composite (.prime (.exponent 6 (.palette 5 7 [92, 113, 157, 288, 1571] []) .size) .ratio)))) (.exponent 5 (.palette 5 7 [45, 49, 52, 57, 65, 92] [23768151911]) .size))) (.prime (.exponent 5 (.composite (.composite (.prime (.exponent 6 .ratio (.exponent 6 (.palette 5 7 [87, 105, 142, 247, 1151] [12065971237]) .size)) .ratio))) (.exponent 5 (.composite (.composite (.prime (.exponent 6 (.palette 5 7 [90, 110, 150, 269, 1374] []) .size) .ratio))) .size)) .ratio)))) (.exponent 4 (.composite (.composite (.prime (.exponent 5 (.prime (.exponent 6 (.palette 5 7 [100, 129, 189, 398, 3386] [16179844327]) (.palette 5 7 [50, 54, 60, 71, 109] [375125017])) (.composite (.composite (.prime (.exponent 6 (.palette 5 7 [97, 120, 170, 324, 1980] []) .size) .ratio)))) (.exponent 5 (.prime (.palette 5 7 [51, 55, 61, 74, 116] [15665049683]) (.composite (.composite (.prime (.palette 5 7 [49, 52, 55, 60, 68] [18124277081]) .size)))) .size)) (.prime (.exponent 5 (.composite (.composite (.prime (.exponent 6 (.palette 5 7 [95, 118, 166, 313, 1853] []) .size) .ratio))) (.exponent 5 (.palette 5 7 [46, 48, 50, 53, 56, 59] [29628616949]) .size)) .ratio)))) (.exponent 4 (.composite (.composite (.prime (.exponent 5 (.prime (.palette 5 7 [53, 59, 66, 83, 147] [20582750129]) (.composite (.composite (.prime (.palette 5 7 [51, 55, 59, 67, 86] [13284122627]) .size)))) .size) (.prime (.exponent 5 (.palette 5 7 [48, 51, 54, 58, 65, 80] [21854807821]) .size) .size)))) .size))) .ratio)) (.exponent 3 (.composite (.prime (.exponent 4 (.composite (.composite (.prime (.exponent 5 (.prime (.exponent 6 (.palette 5 7 [104, 135, 202, 438, 4099] [21536424539]) (.palette 5 7 [52, 57, 64, 78, 132] [718937669])) (.composite (.composite (.prime (.exponent 6 (.palette 5 7 [101, 126, 181, 356, 2397] []) (.palette 5 7 [49, 51, 54, 58, 64] [5707661])) .ratio)))) (.exponent 5 (.prime (.palette 5 7 [53, 58, 65, 81, 141] [16374995671]) (.palette 5 7 [48, 51, 54, 59, 66, 82] [6370358281])) .size)) (.prime (.exponent 5 (.composite (.composite (.prime (.exponent 6 .ratio (.palette 5 7 [48, 50, 53, 56, 60] [349182439])) .ratio))) (.exponent 5 (.composite (.composite (.prime (.palette 5 7 [50, 52, 56, 61, 72] [23790826813]) .size))) .size)) .ratio)))) (.exponent 4 (.composite (.composite (.prime (.exponent 5 (.prime (.palette 5 7 [55, 61, 71, 91, 178] [3671046493]) (.composite (.composite (.prime (.palette 5 7 [53, 57, 63, 74, 104] [16632121159]) .ratio)))) .size) (.prime (.exponent 5 (.composite (.composite (.prime (.palette 5 7 [53, 56, 62, 71, 97] [12880979861]) .ratio))) .size) .size)))) .size)) .ratio)) (.exponent 3 (.composite (.prime (.exponent 4 (.composite (.composite (.prime (.exponent 5 (.prime (.palette 5 7 [58, 65, 75, 100, 215] [6531469721]) (.composite (.composite (.prime (.palette 5 7 [56, 60, 67, 81, 126] [3544971323]) .ratio)))) .size) (.prime (.exponent 5 (.composite (.composite (.prime (.palette 5 7 [55, 59, 66, 79, 118] [10156044913]) .ratio))) .size) .ratio)))) .size) .ratio)) .size))) _ (by decide) (by decide) (by decide)

theorem node3921 : (⟨[⟨3,1,true⟩,⟨11,1,true⟩,⟨17,2,false⟩],19,9⟩ : Box).ClosedBelow (10^21) :=
  sound (cuts := []) (by simp) (.exponent 2 (.prime (.exponent 3 (.composite (.prime (.exponent 4 (.composite (.composite (.prime (.exponent 5 (.prime (.exponent 6 (.composite (.composite (.prime (.exponent 7 (.palette 5 7 [291, 560, 2022, 87055] []) (.palette 5 7 [118, 168, 332, 2352] [308610523])) (.composite (.prime (.exponent 7 (.palette 5 7 [284, 532, 1794, 60774] [38266464107]) (.palette 5 7 [112, 154, 280, 1482] [326061427])) .ratio))))) (.exponent 6 (.composite (.composite (.prime (.palette 5 7 [123, 178, 363, 2808] [11564659321]) (.composite (.prime (.palette 5 7 [120, 169, 322, 1960] [27567538997]) (.prime (.palette 5 7 [118, 162, 283, 1362] [5867400439]) .ratio)))))) (.exponent 6 (.palette 5 7 [48, 52, 56, 65, 90] [230306954467]) .size))) (.composite (.composite (.prime (.exponent 6 (.palette 5 7 [186, 271, 502, 1642, 50919] []) (.exponent 6 (.composite (.prime (.palette 5 7 [110, 150, 270, 1376] [40086096893]) .ratio)) .size)) .ratio)))) (.exponent 5 (.prime (.exponent 6 (.composite (.composite (.prime (.palette 5 7 [125, 182, 375, 3001] [1080584339]) (.composite (.prime (.palette 5 7 [122, 173, 333, 2095] [8989245223]) (.prime (.palette 5 7 [120, 165, 293, 1456] [7042873661]) .ratio)))))) (.palette 5 7 [49, 53, 58, 67, 96] [892256993])) (.composite (.composite (.prime (.exponent 6 (.palette 5 7 [94, 117, 163, 305, 1755] []) .size) .ratio)))) (.exponent 5 (.palette 5 7 [46, 50, 54, 59, 69, 103] [26283109717]) .size))) (.prime (.exponent 5 (.composite (.composite (.prime (.exponent 6 (.palette 5 7 [183, 267, 491, 1588, 47634] []) (.exponent 6 (.composite (.prime (.palette 5 7 [108, 147, 261, 1287] [10425891127]) .ratio)) .size)) .ratio))) (.exponent 5 (.composite (.composite (.prime (.exponent 6 (.palette 5 7 [92, 113, 156, 285, 1536] []) .size) .ratio))) .size)) .ratio)))) (.exponent 4 (.composite (.composite (.prime (.exponent 5 (.prime (.exponent 6 (.palette 5 7 [103, 133, 197, 421, 3785] [13749875669]) (.palette 5 7 [51, 56, 62, 75, 122] [469831499])) (.composite (.composite (.prime (.exponent 6 (.palette 5 7 [99, 124, 176, 342, 2213] []) (.palette 5 7 [48, 50, 53, 56, 59] [378024131])) .ratio)))) (.exponent 5 (.palette 5 7 [48, 52, 57, 64, 78, 130] [19120150631]) .size)) (.prime (.exponent 5 (.composite (.composite (.prime (.exponent 6 (.palette 5 7 [98, 122, 172, 331, 2071] []) .size) .ratio))) (.exponent 5 (.palette 5 7 [47, 49, 51, 55, 59, 66] [2297992351]) .size)) .ratio)))) (.exponent 4 (.composite (.composite (.prime (.exponent 5 (.palette 5 7 [50, 55, 60, 69, 87, 164] [18341770093]) .size) (.prime (.exponent 5 (.palette 5 7 [49, 52, 55, 60, 69, 90] [2163076487]) .size) .size)))) .size))) .ratio)) (.exponent 3 (.composite (.prime (.exponent 4 (.composite (.composite (.prime (.exponent 5 (.prime (.exponent 6 (.composite (.composite (.prime (.palette 5 7 [139, 209, 464, 4581] [8940003229]) (.composite (.prime (.palette 5 7 [136, 199, 411, 3198] [6490293833]) (.prime (.palette 5 7 [134, 190, 362, 2222] [1675996051]) .ratio)))))) (.exponent 6 (.palette 5 7 [53, 59, 66, 83, 147] [409844437423]) .size)) (.composite (.composite (.prime (.exponent 6 (.palette 5 7 [103, 130, 188, 376, 2679] []) (.palette 5 7 [50, 52, 56, 61, 72] [352377607])) .ratio)))) (.exponent 5 (.prime (.palette 5 7 [54, 60, 68, 86, 157] [9237884837]) (.composite (.composite (.prime (.palette 5 7 [52, 56, 61, 69, 92] [4567856159]) .size)))) .size)) (.prime (.exponent 5 (.composite (.composite (.prime (.exponent 6 (.palette 5 7 [101, 128, 184, 364, 2507] []) (.palette 5 7 [49, 51, 55, 59, 67] [364416725])) .ratio))) (.exponent 5 (.palette 5 7 [48, 51, 54, 58, 65, 80] [21643778003]) .size)) .ratio)))) (.exponent 4 (.composite (.composite (.prime (.exponent 5 (.prime (.palette 5 7 [57, 63, 73, 96, 199] [2962510391]) (.composite (.composite (.prime (.palette 5 7 [55, 59, 66, 78, 116] [6258177413]) .ratio)))) .size) (.prime (.exponent 5 (.composite (.composite (.prime (.palette 5 7 [54, 58, 64, 76, 109] [15636125215]) .ratio))) .size) .size)))) .size)) .ratio)) (.exponent 3 (.composite (.prime (.exponent 4 (.composite (.composite (.prime (.exponent 5 (.prime (.palette 5 7 [59, 66, 78, 106, 241] [6818173867]) (.composite (.composite (.prime (.palette 5 7 [57, 62, 70, 86, 141] [1560317521]) .ratio)))) .size) (.prime (.exponent 5 (.composite (.composite (.prime (.palette 5 7 [56, 61, 69, 83, 131] [4075244339]) .ratio))) .size) .ratio)))) .size) .ratio)) .size))) .ratio) (.exponent 2 (.prime (.exponent 3 (.composite (.prime (.exponent 4 (.composite (.composite (.prime (.palette 5 7 [88, 109, 143, 217, 490, 5120] []) (.prime (.exponent 5 (.composite (.composite (.prime (.exponent 6 (.palette 5 7 [104, 131, 191, 385, 2802] []) (.palette 5 7 [50, 53, 57, 63, 75] [448605151])) .ratio))) (.exponent 5 (.composite (.composite (.prime (.palette 5 7 [52, 55, 60, 69, 90] [11572357477]) .size))) .size)) .ratio)))) (.exponent 4 (.composite (.composite (.prime (.palette 5 7 [52, 58, 65, 76, 102, 222] []) (.prime (.exponent 5 (.palette 5 7 [52, 55, 60, 67, 80, 121] [8900814353]) .size) .ratio)))) .size)) .ratio)) (.exponent 3 (.composite (.prime (.exponent 4 (.composite (.composite (.prime (.palette 5 7 [54, 60, 68, 81, 112, 269] []) (.prime (.exponent 5 (.composite (.composite (.prime (.palette 5 7 [57, 63, 71, 88, 147] [2973450553]) .ratio))) .size) .ratio)))) .size) .ratio)) .size)) .ratio) (.exponent 2 (.prime (.exponent 3 (.composite (.prime (.exponent 4 (.composite (.composite (.prime (.exponent 5 (.prime (.palette 5 7 [62, 70, 84, 118, 301] [1537535683]) (.composite (.composite (.prime (.palette 5 7 [59, 65, 75, 96, 176] [7090427929]) .ratio)))) .size) (.prime (.exponent 5 (.composite (.composite (.prime (.palette 5 7 [59, 64, 74, 93, 164] [6896799371]) .ratio))) .size) .ratio)))) .size) .ratio)) .size) .ratio) .size))) _ (by decide) (by decide) (by decide)

theorem node3923 : (⟨[⟨3,1,true⟩,⟨11,2,true⟩,⟨13,1,true⟩,⟨17,1,true⟩,⟨23,1,true⟩,⟨29,1,false⟩],31,6⟩ : Box).ClosedBelow (10^21) :=
  sound (cuts := []) (by simp) (.exponent 5 (.prime (.exponent 6 (.composite (.composite (.prime (.exponent 7 (.composite (.prime (.palette 4 7 [735, 3040, 196635] [19269974531]) (.prime (.palette 4 7 [723, 2839, 152114] [3360524017]) (.composite (.prime (.palette 4 7 [702, 2557, 110862] [3074521973]) (.composite (.composite (.prime (.palette 4 7 [674, 2282, 85418] [10846795247]) (.composite (.composite (.prime (.palette 4 7 [651, 2127, 67570] [8749021889]) (.prime (.palette 4 7 [644, 1996, 56149] [5896579351]) (.composite (.composite (.prime (.palette 4 7 [624, 1850, 46919] [12084053353]) (.composite (.prime (.palette 4 7 [612, 1773, 39792] [8647963181]) (.prime (.palette 4 7 [606, 1680, 34039] [639581347]) (.composite (.composite (.prime (.palette 4 7 [590, 1576, 27920] [4800683029]) .ratio))))))))))))))))))))) (.exponent 7 (.palette 4 7 [144, 220, 499, 5314] [75199114783]) (.palette 4 7 [58, 66, 82, 143] [293199859]))) (.composite (.prime (.exponent 7 (.palette 4 7 [348, 699, 2697, 137273] [14912447087]) (.exponent 7 (.palette 4 7 [137, 202, 421, 3348] [581416190167]) (.palette 4 7 [54, 58, 65, 81] [281127167]))) (.prime (.exponent 7 (.palette 4 7 [344, 668, 2372, 95393] []) (.palette 4 7 [134, 190, 361, 2218] [341529343])) (.composite (.prime (.exponent 7 (.palette 4 7 [336, 623, 2025, 67244] [18003441641]) (.exponent 7 (.palette 4 7 [128, 172, 295, 1430] [107769342823]) .size)) (.composite (.composite (.prime (.exponent 7 (.composite (.composite (.prime (.palette 4 7 [577, 1777, 47171] [21687966961]) (.prime (.palette 4 7 [571, 1668, 39198] [3203428199]) (.composite (.composite (.prime (.palette 4 7 [553, 1546, 32755] [21587867417]) (.composite (.prime (.palette 4 7 [543, 1481, 27779] [10583089309]) .ratio))))))))) (.palette 4 7 [121, 153, 244, 890] [258163903])) (.composite (.composite (.prime (.exponent 7 (.palette 4 7 [317, 551, 1581, 35212] [18948799973]) (.palette 4 7 [114, 141, 205, 596] [486951007])) (.prime (.exponent 7 (.palette 4 7 [315, 528, 1441, 28459] []) (.palette 4 7 [112, 134, 184, 466] [344308687])) .ratio))))))))))))))) (.exponent 6 (.composite (.composite (.prime (.palette 4 7 [151, 234, 546, 6343] [15167146021]) (.composite (.prime (.palette 4 7 [147, 222, 484, 4428] [5505073457]) (.prime (.palette 4 7 [145, 212, 426, 3077] [7478102539]) (.composite (.prime (.palette 4 7 [142, 198, 363, 2169] [2083137911]) (.composite (.composite (.prime (.palette 4 7 [138, 183, 319, 1521] [8478470549]) (.composite (.composite (.prime (.palette 4 7 [134, 175, 283, 1135] [5720906363]) (.prime (.palette 4 7 [133, 168, 258, 918] [7628426317]) .ratio))))))))))))))) (.exponent 6 (.palette 4 7 [57, 64, 74, 98, 204] []) .size))) (.composite (.composite (.prime (.exponent 6 (.composite (.prime (.exponent 7 (.palette 4 7 [333, 659, 2468, 115013] [17826626141]) (.palette 4 7 [131, 191, 385, 2805] [554080021])) (.prime (.exponent 7 (.palette 4 7 [329, 629, 2171, 79924] []) (.palette 4 7 [128, 179, 331, 1858] [347018509])) (.composite (.prime (.exponent 7 (.composite (.composite (.prime (.palette 4 7 [587, 1853, 56340] [25051984351]) (.composite (.composite (.prime (.palette 4 7 [566, 1728, 44567] [13054585297]) (.prime (.palette 4 7 [560, 1621, 37035] [4929798023]) (.composite (.composite (.prime (.palette 4 7 [543, 1503, 30947] [7554107129]) .ratio)))))))))) (.palette 4 7 [122, 162, 270, 1198] [11781829])) (.composite (.composite (.prime (.exponent 7 (.composite (.composite (.prime (.palette 4 7 [544, 1627, 39522] [15729150403]) (.prime (.palette 4 7 [538, 1527, 32842] [8178113477]) .ratio)))) (.palette 4 7 [115, 144, 223, 745] [277171789])) (.composite (.composite (.prime (.exponent 7 .ratio (.palette 4 7 [109, 133, 188, 500] [327982381])) .ratio))))))))))) (.exponent 6 (.palette 4 7 [106, 135, 197, 405, 3108] [22365250753]) (.exponent 6 (.palette 4 7 [51, 54, 59, 66, 84] [530844833389]) .size))) (.composite (.prime (.exponent 6 (.prime (.exponent 7 (.palette 4 7 [320, 608, 2062, 72126] []) (.palette 4 7 [125, 173, 314, 1677] [420675833])) (.composite (.prime (.exponent 7 (.composite (.composite (.prime (.palette 4 7 [567, 1761, 50843] [25244698307]) (.composite (.composite (.prime (.palette 4 7 [547, 1641, 40219] [12232991789]) (.prime (.palette 4 7 [541, 1540, 33421] [11831910091]) .ratio))))))) (.palette 4 7 [119, 157, 256, 1081] [649430993])) (.composite (.composite (.prime (.exponent 7 (.palette 4 7 [304, 526, 1545, 35666] [31083642829]) (.palette 4 7 [112, 140, 212, 672] [191273273])) .ratio)))))) (.exponent 6 (.prime (.palette 4 7 [126, 176, 322, 1759] [5308308379]) (.composite (.prime (.palette 4 7 [124, 164, 275, 1240] [8395142471]) (.composite (.composite (.prime (.palette 4 7 [120, 152, 241, 869] [21565785989]) .ratio)))))) .size)) (.prime (.exponent 6 (.palette 4 7 [212, 310, 558, 1719, 48478] []) (.exponent 6 (.palette 4 7 [100, 121, 159, 262, 1127] [14834557153]) .size)) (.composite (.prime (.exponent 6 .ratio (.exponent 6 (.palette 4 7 [96, 112, 139, 210, 661] [339401593]) .size)) .ratio))))))))) (.exponent 5 (.palette 4 7 [92, 115, 153, 239, 564, 6780] []) (.exponent 5 (.prime (.exponent 6 (.palette 4 7 [59, 66, 77, 104, 233] [379685256847]) .size) (.composite (.composite (.prime (.palette 4 7 [56, 61, 69, 85, 136] [10221697981]) (.palette 4 7 [53, 55, 59, 64, 71, 85] [12465508177]))))) .size))) _ (by decide) (by decide) (by decide)

theorem node3924 : (⟨[⟨3,1,true⟩,⟨11,2,true⟩,⟨13,1,true⟩,⟨17,1,true⟩,⟨23,2,false⟩],25,7⟩ : Box).ClosedBelow (10^21) :=
  sound (cuts := []) (by simp) (.exponent 4 (.composite (.composite (.prime (.exponent 5 (.prime (.exponent 6 (.composite (.composite (.prime (.palette 4 7 [163, 258, 633, 8549] [6537323837]) (.composite (.prime (.palette 4 7 [159, 245, 562, 5968] [6478169449]) (.prime (.palette 4 7 [157, 234, 494, 4147] [2866538483]) (.composite (.prime (.palette 4 7 [153, 219, 422, 2923] [6408316927]) (.composite (.composite (.prime (.exponent 7 (.palette 4 7 [149, 203, 370, 2050] [166379141293]) .size) (.composite (.composite (.prime (.palette 4 7 [145, 193, 329, 1530] [1486020451]) (.prime (.palette 4 7 [143, 185, 300, 1237] [1437298469]) .ratio))))))))))))))) (.exponent 6 (.palette 4 7 [61, 69, 82, 113, 275] [17308939199]) .size)) (.composite (.composite (.prime (.exponent 6 (.composite (.prime (.palette 4 7 [152, 231, 514, 5000] [10837681387]) (.prime (.palette 4 7 [150, 221, 452, 3474] [13281857609]) (.composite (.prime (.palette 4 7 [147, 206, 386, 2449] [8555034541]) (.composite (.composite (.prime (.palette 4 7 [142, 191, 339, 1718] [942151159]) (.composite (.composite (.prime (.palette 4 7 [138, 182, 301, 1282] [3950057113]) .ratio))))))))))) (.exponent 6 (.palette 4 7 [56, 61, 69, 84, 135] [15365542391]) .size)) (.composite (.prime (.exponent 6 (.prime (.palette 4 7 [146, 214, 430, 3135] [1859983813]) (.composite (.prime (.palette 4 7 [143, 199, 367, 2210] [12964261337]) (.composite (.composite (.prime (.palette 4 7 [139, 185, 322, 1550] [12965368763]) .ratio)))))) (.palette 4 7 [54, 57, 62, 67, 76] [178650239])) (.prime (.exponent 6 (.palette 4 7 [113, 141, 196, 358, 2107] []) .size) (.composite (.prime (.exponent 6 (.composite (.composite (.prime (.palette 4 7 [134, 176, 301, 1352] [1845867389]) .ratio))) .size) .ratio))))))))) (.exponent 5 (.palette 4 7 [55, 61, 70, 84, 117, 294] []) .size)) (.prime (.exponent 5 (.composite (.composite (.prime (.exponent 6 (.composite (.prime (.palette 4 7 [149, 226, 497, 4677] [11895452609]) (.prime (.palette 4 7 [147, 216, 437, 3250] [13788134971]) (.composite (.prime (.palette 4 7 [144, 202, 373, 2291] [14213099879]) (.composite (.composite (.prime (.palette 4 7 [140, 187, 328, 1607] [1547806565]) .ratio)))))))) (.palette 4 7 [56, 60, 68, 81, 126] [218758261])) (.composite (.prime (.exponent 6 (.prime (.palette 4 7 [144, 209, 416, 2933] [4920718127]) (.composite (.prime (.palette 4 7 [140, 195, 355, 2067] [6268611883]) (.composite (.composite (.prime (.palette 4 7 [136, 180, 311, 1450] [8378976241]) .ratio)))))) (.palette 4 7 [53, 56, 60, 64, 71] [203794525])) (.prime (.exponent 6 (.palette 4 7 [112, 139, 192, 346, 1971] []) .size) .ratio)))))) (.exponent 5 (.composite (.composite (.prime (.palette 4 7 [58, 63, 72, 89, 150] [4281258439]) (.composite (.prime (.palette 4 7 [56, 61, 66, 74, 94] [8352503363]) .size))))) .size)) (.composite (.composite (.prime (.exponent 5 (.composite (.prime (.exponent 6 (.prime (.palette 4 7 [137, 197, 380, 2457] [19495252253]) (.composite (.prime (.palette 4 7 [134, 184, 325, 1732] [3989740849]) .ratio))) .size) (.prime (.exponent 6 (.palette 4 7 [108, 133, 181, 317, 1652] []) .size) .ratio))) (.exponent 5 (.palette 4 7 [50, 53, 55, 59, 62, 66] [10970268739]) .size)) (.composite (.prime (.exponent 5 (.prime (.exponent 6 (.palette 4 7 [105, 129, 175, 301, 1490] []) .size) .ratio) .size) .ratio))))))))) (.exponent 4 (.composite (.composite (.prime (.exponent 5 (.prime (.palette 4 7 [64, 74, 90, 132, 371] [2709143383]) (.composite (.composite (.prime (.palette 4 7 [62, 69, 81, 107, 217] [8261396629]) (.composite (.prime (.palette 4 7 [61, 66, 75, 89, 136] [3504115553]) (.prime (.palette 4 7 [60, 64, 69, 74, 91] [7108643611]) .size))))))) .size) (.prime (.exponent 5 (.composite (.composite (.prime (.palette 4 7 [61, 68, 79, 103, 203] [7269990911]) (.composite (.prime (.palette 4 7 [60, 65, 73, 86, 127] [8778992227]) (.prime (.palette 4 7 [59, 63, 67, 72, 85] [3294442769]) .size)))))) .size) (.composite (.composite (.prime (.exponent 5 (.composite (.prime (.palette 4 7 [58, 62, 69, 79, 106] [6495043321]) (.palette 4 7 [55, 57, 60, 63, 66, 71] [7092076001]))) .size) .size))))))) .size)) _ (by decide) (by decide) (by decide)

theorem node3925 : (⟨[⟨3,1,true⟩,⟨11,2,true⟩,⟨13,1,true⟩,⟨17,2,true⟩],21,8⟩ : Box).ClosedBelow (10^21) :=
  sound (cuts := []) (by simp) (.composite (.prime (.exponent 4 (.composite (.composite (.prime (.exponent 5 (.prime (.exponent 6 (.composite (.composite (.prime (.palette 4 7 [175, 285, 737, 11566] [4876320203]) (.composite (.prime (.palette 4 7 [171, 271, 654, 8074] [4186428031]) (.prime (.palette 4 7 [169, 259, 575, 5611] [8279763077]) (.composite (.prime (.palette 4 7 [165, 242, 491, 3955] [2531101273]) (.composite (.composite (.prime (.palette 4 7 [160, 224, 431, 2774] [3735555547]) (.composite (.composite (.prime (.exponent 7 (.palette 4 7 [156, 214, 383, 2071] [403975378069]) .size) (.prime (.palette 4 7 [155, 205, 349, 1674] [6124432931]) .ratio))))))))))))))) (.exponent 6 (.palette 4 7 [64, 74, 91, 132, 373] [102288340361]) .size)) (.composite (.composite (.prime (.exponent 6 (.composite (.prime (.palette 4 7 [164, 256, 598, 6765] [4249127053]) (.prime (.palette 4 7 [162, 244, 526, 4701] [2354139071]) (.composite (.prime (.palette 4 7 [158, 228, 449, 3314] [8587223419]) (.composite (.composite (.prime (.palette 4 7 [153, 211, 394, 2324] [8795455201]) (.composite (.composite (.prime (.palette 4 7 [149, 202, 351, 1735] [10198389487]) .ratio))))))))))) (.exponent 6 (.palette 4 7 [60, 66, 76, 98, 182] [371100548849]) .size)) (.composite (.prime (.exponent 6 (.prime (.palette 4 7 [158, 236, 500, 4242] [1856774947]) (.composite (.prime (.palette 4 7 [154, 220, 427, 2990] [6357447023]) (.composite (.composite (.prime (.palette 4 7 [149, 204, 374, 2098] [2811059837]) (.composite (.composite (.prime (.palette 4 7 [146, 195, 333, 1566] [9752193299]) .ratio))))))))) (.exponent 6 (.palette 4 7 [57, 62, 68, 78, 103] [103830931961]) .size)) (.prime (.exponent 6 (.palette 4 7 [120, 152, 217, 417, 2851] []) .size) (.composite (.prime (.exponent 6 (.composite (.composite (.prime (.palette 4 7 [144, 195, 350, 1830] [2557284491]) .ratio))) .size) .ratio))))))))) (.exponent 5 (.palette 4 7 [57, 65, 75, 93, 136, 398] []) .size)) (.prime (.exponent 5 (.composite (.composite (.prime (.exponent 6 (.composite (.prime (.palette 4 7 [161, 250, 579, 6328] [3391996903]) (.prime (.palette 4 7 [159, 239, 509, 4398] [10476274045]) (.composite (.prime (.palette 4 7 [155, 223, 434, 3100] [6508458289]) (.composite (.composite (.prime (.palette 4 7 [151, 207, 381, 2174] [1994466787]) (.composite (.composite (.prime (.palette 4 7 [147, 197, 339, 1623] [6692732685]) .ratio))))))))))) (.exponent 6 (.palette 4 7 [59, 65, 75, 95, 171] [178621107283]) .size)) (.composite (.prime (.exponent 6 (.prime (.palette 4 7 [155, 231, 483, 3969] [8254938281]) (.composite (.prime (.palette 4 7 [151, 215, 413, 2797] [6244686349]) (.composite (.composite (.prime (.palette 4 7 [147, 200, 362, 1962] [8552862007]) .ratio)))))) (.exponent 6 (.palette 4 7 [57, 61, 67, 75, 96] [30030149035]) .size)) (.prime (.exponent 6 (.palette 4 7 [119, 150, 212, 403, 2667] []) .size) (.composite (.prime (.exponent 6 (.composite (.composite (.prime (.palette 4 7 [142, 191, 338, 1712] [5592858721]) .ratio))) .size) .ratio)))))))) (.exponent 5 (.composite (.composite (.prime (.palette 4 7 [61, 68, 79, 104, 204] [5551272673]) (.composite (.prime (.palette 4 7 [60, 65, 73, 86, 128] [4788169949]) (.prime (.palette 4 7 [59, 63, 67, 72, 86] [6888797647]) .size)))))) .size)) (.composite (.composite (.prime (.exponent 5 (.composite (.prime (.exponent 6 (.prime (.palette 4 7 [148, 218, 442, 3325] [11837419499]) (.composite (.prime (.palette 4 7 [145, 203, 378, 2344] [580849495]) .ratio))) (.palette 4 7 [55, 58, 63, 69, 81] [165713937])) (.prime (.exponent 6 (.palette 4 7 [114, 143, 200, 369, 2235] []) .size) .ratio))) (.exponent 5 (.composite (.prime (.palette 4 7 [56, 60, 65, 72, 89] [12646115333]) .size)) .size)) (.composite (.prime (.exponent 5 (.prime (.exponent 6 (.palette 4 7 [112, 140, 193, 350, 2017] []) .size) .ratio) .size) .ratio))))))))) (.exponent 4 (.composite (.composite (.prime (.exponent 5 (.prime (.palette 4 7 [68, 80, 100, 153, 502] [5475962057]) (.composite (.composite (.prime (.palette 4 7 [66, 74, 90, 124, 294] [5784073731]) (.composite (.prime (.palette 4 7 [65, 72, 83, 104, 184] [3523554527]) (.prime (.palette 4 7 [64, 69, 76, 86, 123] [2036402029]) (.composite (.prime (.palette 4 7 [63, 66, 68, 73, 79] [3611804761]) .size))))))))) .size) (.prime (.exponent 5 (.composite (.composite (.prime (.palette 4 7 [65, 73, 88, 120, 275] [5474632563, 16423897689, 7141892287, 19758417137, 10476411735, 2861666057, 11919517619]) (.composite (.prime (.palette 4 7 [64, 70, 81, 100, 172] [15796325767, 6926436245, 18287817251, 11909419213, 3039529691, 16892402181, 15197648455]) (.prime (.palette 4 7 [63, 68, 74, 84, 115] [8004192989, 3781308439, 19789694417, 7121040767, 2898156217, 10460773095, 14490781085]) (.composite (.prime (.palette 4 7 [62, 65, 67, 70, 74] [13349320977, 19816692403, 6052793301, 5223637051, 11691008477, 10861852227, 17992501329]) .size)))))))) .size) (.composite (.composite (.prime (.exponent 5 (.composite (.prime (.palette 4 7 [61, 67, 76, 92, 144] [21163230309, 15440423423, 9717616537, 16573829631, 10851022745, 17707235839, 6205846221]) (.prime (.palette 4 7 [61, 65, 70, 76, 97] [11798207823, 11369989717, 10941771611, 9657117293, 9228899187, 7944244869, 22119862183]) .size))) .size) (.composite (.prime (.exponent 5 (.prime (.exponent 6 (.palette 4 7 [60, 63, 68, 73, 87] []) .size) .size) .size) .size))))))))) .size)) (.composite (.composite (.prime (.exponent 4 (.prime (.exponent 5 (.composite (.composite (.prime (.exponent 6 (.composite (.prime (.palette 4 7 [152, 232, 515, 5019] [10552103669]) (.prime (.palette 4 7 [150, 221, 453, 3488] [13294363703]) (.composite (.prime (.palette 4 7 [147, 206, 387, 2458] [8613446227]) .ratio))))) (.exponent 6 (.palette 4 7 [56, 61, 69, 84, 135] [38716019257]) .size)) (.composite (.prime (.exponent 6 (.prime (.palette 4 7 [146, 214, 430, 3147] [14388734651]) (.composite (.prime (.palette 4 7 [143, 199, 367, 2218] [15125717479]) .ratio))) (.palette 4 7 [54, 57, 62, 67, 76] [1717313])) (.prime (.exponent 6 (.palette 4 7 [113, 141, 196, 359, 2115] []) .size) .ratio)))))) (.exponent 5 (.composite (.composite (.prime (.palette 4 7 [58, 64, 73, 92, 161] [10196500339]) (.composite (.prime (.palette 4 7 [57, 62, 68, 77, 101] [1448689703]) (.palette 4 7 [54, 57, 60, 62, 64, 68] [2633021623])))))) .size)) (.composite (.composite (.prime (.exponent 5 (.composite (.prime (.exponent 6 (.prime (.palette 4 7 [140, 202, 394, 2637] [8759106593]) .ratio) (.palette 4 7 [52, 55, 58, 61, 64] [296216579])) .ratio)) (.exponent 5 (.palette 4 7 [51, 53, 56, 60, 64, 71] [9848820727]) .size)) .ratio)))) (.exponent 4 (.prime (.exponent 5 (.composite (.composite (.prime (.palette 4 7 [59, 65, 75, 95, 173] [996361999, 79476811]) (.composite (.prime (.palette 5 7 [58, 63, 69, 80, 108] [121956787]) (.prime (.palette 4 7 [57, 61, 64, 66, 72] [287296001, 1436480005]) .size)))))) .size) (.composite (.composite (.prime (.exponent 5 (.composite (.prime (.palette 4 7 [56, 60, 65, 73, 90] [2793494681, 2324432093]) .size)) .size) .size)))) .size)) (.prime (.exponent 4 (.composite (.composite (.prime (.exponent 5 (.composite (.prime (.exponent 6 (.palette 4 7 [109, 137, 197, 381, 2467] [163951041]) .size) .ratio)) (.exponent 5 (.palette 4 7 [50, 53, 55, 59, 62, 66] [7483759093]) .size)) .ratio))) (.exponent 4 (.composite (.composite (.prime (.exponent 5 (.palette 4 7 [52, 54, 58, 62, 68, 79] [12639072247]) .size) .size))) .size)) .ratio)))))) _ (by decide) (by decide) (by decide)

theorem node3926 : (⟨[⟨3,1,true⟩,⟨11,2,true⟩,⟨13,1,true⟩,⟨17,1,true⟩],19,8⟩ : Box).ClosedBelow (10^21) :=
  sound (cuts := [(⟨[⟨3,1,true⟩,⟨11,2,true⟩,⟨13,1,true⟩,⟨17,1,true⟩,⟨23,1,true⟩,⟨29,1,false⟩],31,6⟩ : Box),(⟨[⟨3,1,true⟩,⟨11,2,true⟩,⟨13,1,true⟩,⟨17,1,true⟩,⟨23,2,false⟩],25,7⟩ : Box)]) (List.forall_mem_cons.mpr ⟨node3923,(List.forall_mem_cons.mpr ⟨node3924,(by simp)⟩)⟩) (.prime (.palette 4 7 [130, 174, 250, 422, 950, 4573, 486413] []) (.composite (.prime (.exponent 4 (.composite (.composite (.prime (.cut 0) (.prime (.exponent 5 (.composite (.composite (.prime (.exponent 6 (.composite (.prime (.exponent 7 (.palette 4 7 [327, 644, 2387, 107592] [26726027863]) (.palette 4 7 [129, 186, 372, 2624] [397381247])) (.prime (.exponent 7 (.palette 4 7 [323, 616, 2100, 74767] []) (.palette 4 7 [126, 175, 320, 1738] [537610343])) (.composite (.prime (.exponent 7 (.palette 4 7 [316, 574, 1793, 52705] [14823185473]) (.exponent 7 (.palette 4 7 [120, 159, 261, 1121] []) .size)) (.composite (.composite (.prime (.exponent 7 (.palette 4 7 [307, 532, 1573, 36972] [25030302739]) (.palette 4 7 [113, 141, 216, 697] [472269863])) .ratio)))))))) (.exponent 6 (.composite (.prime (.palette 4 7 [132, 193, 392, 2907] [21389689291]) (.prime (.palette 4 7 [131, 184, 345, 2020] [5234389001]) (.composite (.prime (.palette 4 7 [128, 172, 294, 1424] [7357461229]) (.composite (.composite (.prime (.palette 4 7 [124, 159, 258, 999] [9713422807]) .ratio)))))))) (.exponent 6 (.palette 4 7 [51, 53, 58, 64, 78] [201211752071]) .size))) (.composite (.prime (.exponent 6 (.prime (.exponent 7 (.palette 4 7 [315, 595, 1995, 67473] []) (.palette 4 7 [123, 169, 304, 1569] [578076715])) (.composite (.prime (.exponent 7 (.composite (.composite (.prime (.palette 4 7 [555, 1703, 47563] [19012648201]) (.composite (.composite (.prime (.exponent 8 (.palette 4 7 [535, 1587, 37624] [449809174471]) (.palette 4 7 [137, 206, 637] [2346688997])) .ratio)))))) (.palette 4 7 [117, 153, 248, 1011] [216653491])) (.composite (.composite (.prime (.exponent 7 (.palette 4 7 [299, 514, 1495, 33365] [11423315111]) (.palette 4 7 [110, 137, 205, 629] [473908459])) .ratio)))))) (.exponent 6 (.prime (.palette 4 7 [124, 172, 311, 1645] [14622804113]) (.composite (.prime (.palette 4 7 [121, 161, 266, 1160] [17152822165]) (.composite (.composite (.prime (.palette 4 7 [118, 149, 233, 813] [6285103183]) .ratio)))))) .size)) (.prime (.exponent 6 (.palette 4 7 [209, 304, 546, 1663, 45351] []) (.exponent 6 (.palette 4 7 [98, 119, 155, 253, 1054] [13353549539]) .size)) .ratio)))))) (.exponent 5 (.composite (.composite (.prime (.exponent 6 (.composite (.prime (.exponent 7 (.palette 4 7 [138, 205, 428, 3470] [768959174089]) (.palette 4 7 [54, 59, 66, 84] [13819715489])) (.prime (.palette 4 7 [137, 196, 377, 2411] [13201110803]) (.composite (.prime (.palette 4 7 [134, 182, 322, 1700] [10786010911]) (.composite (.composite (.prime (.palette 4 7 [130, 169, 282, 1192] [4601630605]) .ratio)))))))) (.palette 4 7 [52, 56, 61, 70, 93] [57578909])) (.composite (.prime (.exponent 6 (.prime (.palette 4 7 [133, 189, 358, 2176] [19316277031]) (.composite (.prime (.palette 4 7 [130, 176, 305, 1534] [4824306563]) (.composite (.composite (.prime (.palette 4 7 [126, 163, 268, 1076] [11451867641]) .ratio)))))) .size) (.prime (.exponent 6 (.palette 4 7 [105, 129, 173, 298, 1462] []) .size) .ratio)))))) (.exponent 5 (.palette 4 7 [51, 54, 58, 65, 77, 111] []) .size))) (.composite (.composite (.prime (.exponent 5 (.composite (.prime (.exponent 6 (.prime (.exponent 7 (.palette 4 7 [301, 561, 1826, 56531] []) (.palette 4 7 [117, 160, 278, 1314] [439289041])) (.composite (.prime (.exponent 7 (.palette 4 7 [295, 523, 1559, 39850] [24329043143]) (.palette 4 7 [112, 145, 227, 847] [554058985])) .ratio))) (.exponent 6 (.palette 4 7 [97, 119, 162, 285, 1378] [20531043041]) .size)) (.prime (.exponent 6 (.palette 4 7 [202, 291, 515, 1522, 37996] []) (.exponent 6 (.palette 4 7 [95, 113, 147, 232, 883] [36045139961]) .size)) .ratio))) (.exponent 5 (.composite (.prime (.exponent 6 (.palette 4 7 [99, 122, 168, 300, 1527] [24763053589]) .size) (.prime (.exponent 6 (.palette 4 7 [98, 118, 154, 250, 1026] []) .size) .ratio))) .size)) (.composite (.prime (.exponent 5 .ratio (.exponent 5 (.prime (.exponent 6 .ratio .size) .ratio) .size)) .ratio))))))))) (.cut 1)) (.composite (.composite (.prime (.exponent 4 (.prime (.exponent 5 (.composite (.composite (.prime (.exponent 6 (.composite (.prime (.exponent 7 (.palette 4 7 [309, 596, 2126, 85332] [22613108293]) (.palette 4 7 [122, 173, 332, 2081] [253328573])) (.prime (.exponent 7 (.palette 4 7 [305, 570, 1870, 59298] []) (.palette 4 7 [119, 162, 285, 1379] [375787637])) (.composite (.prime (.exponent 7 (.palette 4 7 [298, 531, 1596, 41800] [12026148739]) (.palette 4 7 [114, 147, 232, 889] [620073197])) .ratio))))) (.exponent 6 (.composite (.prime (.palette 4 7 [125, 179, 349, 2306] [18629366689]) (.prime (.palette 4 7 [123, 171, 307, 1602] [22675987163]) (.composite (.prime (.palette 4 7 [121, 159, 262, 1129] [839836807]) .ratio))))) (.exponent 6 (.palette 4 7 [48, 50, 53, 57, 62] [105672103637]) .size))) (.composite (.prime (.exponent 6 (.prime (.exponent 7 (.palette 4 7 [297, 551, 1776, 53513] []) (.palette 4 7 [116, 157, 270, 1244] [464687809])) .ratio) (.exponent 6 (.palette 4 7 [96, 117, 159, 277, 1305] [30458743121]) .size)) .ratio))))) (.exponent 5 (.composite (.composite (.prime (.exponent 6 (.composite (.prime (.palette 4 7 [131, 189, 381, 2752] [6300463003]) (.prime (.palette 4 7 [129, 181, 335, 1912] [14830855961]) (.composite (.prime (.palette 4 7 [126, 169, 286, 1348] [15183156829]) .ratio))))) (.exponent 6 (.palette 4 7 [50, 53, 57, 62, 74] [888920386199]) .size)) (.composite (.prime (.exponent 6 (.palette 4 7 [101, 126, 175, 319, 1726] [14791225831]) .size) .ratio))))) (.exponent 5 (.palette 4 7 [49, 52, 55, 60, 68, 88] []) .size))) (.composite (.composite (.prime (.exponent 5 (.composite (.prime (.exponent 6 (.prime (.exponent 7 (.palette 4 7 [284, 519, 1626, 44835] []) (.palette 4 7 [111, 148, 248, 1042] [791090227])) .ratio) (.exponent 6 (.palette 4 7 [92, 112, 150, 254, 1093] [8413573283]) .size)) .ratio)) (.exponent 5 (.composite (.prime (.exponent 6 (.palette 4 7 [94, 115, 155, 267, 1211] [24830186719]) .size) .ratio)) .size)) .ratio)))) (.exponent 4 (.palette 4 7 [76, 88, 105, 133, 194, 394, 2942] []) (.exponent 4 (.prime (.exponent 5 (.palette 4 7 [50, 53, 57, 63, 73, 101] [9248602841]) .size) .size) .size))) (.prime (.exponent 4 (.composite (.composite (.prime (.exponent 5 (.composite (.prime (.exponent 6 (.prime (.exponent 7 (.palette 4 7 [280, 508, 1573, 41943] []) (.exponent 7 (.palette 4 7 [109, 145, 239, 975] [1765422373721]) .size)) .ratio) (.exponent 6 (.palette 4 7 [91, 110, 147, 245, 1023] [26936317801]) .size)) .ratio)) (.exponent 5 (.composite (.prime (.exponent 6 (.prime (.palette 4 7 [113, 152, 258, 1133] [16775222327]) .ratio) .size) .ratio)) .size)) .ratio))) (.exponent 4 (.composite (.composite (.prime (.exponent 5 (.composite (.prime (.exponent 6 (.palette 4 7 [96, 118, 161, 282, 1353] [15773984879]) .size) .ratio)) .size) .ratio))) .size)) .ratio))))))) _ (by decide) (by decide) (by decide)

theorem node3927 : (⟨[⟨3,1,true⟩,⟨11,2,true⟩,⟨13,2,true⟩,⟨17,1,true⟩,⟨23,1,false⟩],25,7⟩ : Box).ClosedBelow (10^21) :=
  sound (cuts := []) (by simp) (.exponent 4 (.composite (.composite (.prime (.exponent 5 (.prime (.exponent 6 (.composite (.composite (.prime (.palette 4 7 [188, 312, 843, 15125] [2774028967]) (.composite (.prime (.palette 4 7 [183, 297, 748, 10559] [5950079339]) (.prime (.palette 4 7 [181, 284, 657, 7337] [5516837353]) (.composite (.prime (.palette 4 7 [177, 265, 561, 5172] [3472389197]) (.composite (.composite (.prime (.palette 4 7 [171, 245, 493, 3628] [1428718583]) (.composite (.composite (.prime (.palette 4 7 [167, 234, 438, 2708] [2195865401]) (.prime (.palette 4 7 [166, 224, 399, 2189] []) (.composite (.composite (.prime (.palette 4 7 [162, 213, 365, 1690] [828870817]) .ratio)))))))))))))))))) (.exponent 6 (.palette 4 7 [68, 79, 99, 151, 487] [36760449469]) .size)) (.composite (.composite (.prime (.exponent 6 (.composite (.prime (.palette 4 7 [175, 280, 684, 8847] [7770109457]) (.prime (.palette 4 7 [173, 267, 602, 6148] [5736178219]) (.composite (.prime (.palette 4 7 [169, 249, 514, 4333] [4227867671]) (.composite (.composite (.prime (.palette 4 7 [164, 231, 451, 3040] [3447694709]) (.composite (.composite (.prime (.palette 4 7 [160, 221, 401, 2269] [5670448283]) (.prime (.palette 4 7 [158, 211, 365, 1834] []) .ratio)))))))))))) (.exponent 6 (.palette 4 7 [63, 71, 84, 112, 239] [198722708101]) .size)) (.composite (.prime (.exponent 6 (.prime (.palette 4 7 [168, 258, 572, 5548] [6715250783]) (.composite (.prime (.palette 4 7 [165, 241, 488, 3911] [1445795227]) (.composite (.composite (.prime (.palette 4 7 [160, 223, 428, 2743] [7614595393]) (.composite (.composite (.prime (.palette 4 7 [156, 213, 381, 2048] [6091743631]) .ratio))))))))) (.exponent 6 (.palette 4 7 [61, 66, 75, 89, 135] [243423002029]) .size)) (.prime (.exponent 6 (.palette 4 7 [127, 163, 237, 476, 3729] []) (.exponent 6 (.palette 4 7 [59, 63, 67, 72, 86] [355712437861]) .size)) (.composite (.prime (.exponent 6 (.composite (.composite (.prime (.palette 4 7 [154, 213, 400, 2393] [4951259239]) .ratio))) .size) .ratio))))))))) (.exponent 5 (.palette 4 7 [60, 69, 81, 101, 156, 521] []) .size)) (.prime (.exponent 5 (.composite (.composite (.prime (.exponent 6 (.composite (.prime (.palette 4 7 [172, 274, 662, 8276] [4227084019]) (.prime (.palette 4 7 [170, 261, 582, 5751] [2444668481]) (.composite (.prime (.palette 4 7 [166, 244, 497, 4054] [2236611589]) (.composite (.composite (.prime (.palette 4 7 [161, 226, 436, 2844] [7933926559]) (.composite (.composite (.prime (.palette 4 7 [157, 216, 388, 2123] [1781707537]) .ratio))))))))))) (.exponent 6 (.palette 4 7 [62, 69, 82, 108, 223] [188447062991]) .size)) (.composite (.prime (.exponent 6 (.prime (.palette 4 7 [166, 253, 553, 5190] [1571536093]) (.composite (.prime (.palette 4 7 [162, 236, 472, 3658] [5246255633]) (.composite (.composite (.prime (.palette 4 7 [157, 218, 414, 2566] [7674152579]) (.composite (.composite (.prime (.palette 4 7 [153, 208, 368, 1915] [4179220589]) .ratio))))))))) (.exponent 6 (.palette 4 7 [60, 65, 73, 86, 126] [97591936007]) .size)) (.prime (.exponent 6 (.palette 4 7 [125, 160, 232, 461, 3488] []) (.exponent 6 (.palette 4 7 [59, 62, 66, 70, 81] [196646596271]) .size)) (.composite (.prime (.exponent 6 (.composite (.composite (.prime (.palette 4 7 [152, 209, 387, 2238] [3372802805]) .ratio))) .size) .ratio)))))))) (.exponent 5 (.composite (.composite (.prime (.palette 4 7 [65, 73, 87, 118, 266] [1910602709]) (.composite (.prime (.palette 4 7 [63, 70, 80, 99, 167] [1554432577]) (.prime (.exponent 6 (.palette 4 7 [63, 68, 73, 82, 112] []) .size) (.composite (.prime (.palette 4 7 [62, 64, 66, 69, 72] [4910325223]) .size)))))))) .size)) (.composite (.composite (.prime (.exponent 5 (.composite (.prime (.exponent 6 (.prime (.palette 4 7 [158, 238, 506, 4348] [1523571271]) (.composite (.prime (.palette 4 7 [155, 222, 432, 3065] [3536168483]) (.composite (.composite (.prime (.palette 4 7 [150, 206, 379, 2150] [10312652633]) .ratio)))))) (.exponent 6 (.palette 4 7 [58, 62, 69, 79, 106] [313525490021]) .size)) (.prime (.exponent 6 (.palette 4 7 [121, 153, 219, 422, 2922] []) (.palette 4 7 [57, 60, 62, 64, 67] [145655645])) .ratio))) (.exponent 5 (.composite (.prime (.palette 4 7 [59, 64, 71, 83, 117] [4889733673]) (.palette 4 7 [55, 58, 62, 65, 69, 78] [3228036113]))) .size)) (.composite (.prime (.exponent 5 (.prime (.exponent 6 (.palette 4 7 [118, 149, 211, 401, 2637] []) .size) .ratio) .size) .ratio))))))))) (.exponent 4 (.composite (.composite (.prime (.exponent 5 (.prime (.palette 4 7 [72, 85, 109, 175, 657] [4454949173]) (.composite (.composite (.prime (.palette 4 7 [70, 80, 98, 142, 384] [3863481959]) (.composite (.prime (.palette 4 7 [68, 77, 91, 119, 241] [2541111403]) (.prime (.palette 4 7 [67, 74, 83, 99, 162] [4338546641]) (.composite (.prime (.palette 4 7 [66, 70, 75, 83, 104] [3969308629]) .size))))))))) .size) (.prime (.exponent 5 (.composite (.composite (.prime (.palette 4 7 [69, 78, 96, 138, 359] [3666326221]) (.composite (.prime (.palette 4 7 [67, 75, 89, 115, 225] [2804398265]) (.prime (.palette 4 7 [67, 73, 81, 96, 151] [3996119011]) (.composite (.prime (.palette 4 7 [65, 69, 73, 80, 97] [1566656303]) .size)))))))) .size) (.composite (.composite (.prime (.exponent 5 (.composite (.prime (.palette 4 7 [65, 72, 83, 105, 189] [3449669579]) (.prime (.palette 4 7 [64, 70, 77, 88, 127] [4002884593]) (.composite (.prime (.palette 4 7 [63, 66, 69, 73, 81] [4053969965]) .size))))) .size) (.composite (.prime (.exponent 5 (.prime (.palette 4 7 [63, 68, 74, 83, 114] [5432341829]) .ratio) .size) .size))))))))) .size)) _ (by decide) (by decide) (by decide)

theorem node3928 : (⟨[⟨3,1,true⟩,⟨11,2,true⟩,⟨13,2,true⟩],15,9⟩ : Box).ClosedBelow (10^21) :=
  sound (cuts := [(⟨[⟨3,1,true⟩,⟨11,2,true⟩,⟨13,2,true⟩,⟨17,1,true⟩,⟨23,1,false⟩],25,7⟩ : Box)]) (List.forall_mem_cons.mpr ⟨node3927,(by simp)⟩) (.composite (.prime (.exponent 3 (.prime (.palette 4 7 [90, 113, 149, 222, 404, 1268, 37416] []) (.composite (.prime (.cut 0) (.composite (.composite (.prime (.exponent 4 (.prime (.exponent 5 (.composite (.composite (.prime (.exponent 6 (.composite (.prime (.palette 4 7 [162, 253, 589, 6564] [5850844441]) (.prime (.palette 4 7 [160, 242, 518, 4561] [8552100227]) (.composite (.prime (.palette 4 7 [157, 226, 442, 3215] [6917483983]) (.composite (.composite (.prime (.palette 4 7 [152, 209, 388, 2255] [7541589277]) .ratio)))))))) (.exponent 6 (.palette 4 7 [60, 66, 76, 96, 177] [236520545453]) .size)) (.composite (.prime (.exponent 6 (.prime (.palette 4 7 [156, 234, 492, 4116] [4982282839]) (.composite (.prime (.palette 4 7 [153, 218, 420, 2901] [7815500531]) .ratio))) (.exponent 6 (.palette 4 7 [57, 61, 67, 76, 100] [457220069717]) .size)) (.prime (.exponent 6 (.palette 4 7 [119, 151, 215, 410, 2766] []) .size) .ratio)))))) (.exponent 5 (.composite (.composite (.prime (.palette 4 7 [62, 69, 80, 105, 211] [7095758231]) (.composite (.prime (.palette 4 7 [60, 66, 74, 88, 132] [8313400147]) (.prime (.palette 4 7 [60, 64, 68, 73, 89] [3070522529]) .size)))))) .size)) (.composite (.composite (.prime (.exponent 5 (.composite (.prime (.exponent 6 (.prime (.palette 4 7 [150, 220, 451, 3448] [9405993397]) .ratio) (.exponent 6 (.palette 4 7 [55, 59, 64, 70, 84] [438567931631]) .size)) .ratio)) (.exponent 5 (.composite (.prime (.palette 4 7 [56, 60, 66, 74, 93] [4133130643]) .size)) .size)) .ratio)))) (.exponent 4 (.palette 4 7 [52, 57, 63, 70, 82, 109, 226] []) .size)) (.prime (.exponent 4 (.composite (.composite (.prime (.exponent 5 (.composite (.prime (.exponent 6 (.prime (.palette 4 7 [147, 216, 436, 3226] [5581281791]) .ratio) (.palette 4 7 [54, 58, 62, 68, 78] [15142861])) .ratio)) (.exponent 5 (.composite (.prime (.palette 4 7 [56, 59, 64, 71, 87] [5324650097]) .size)) .size)) .ratio))) (.exponent 4 (.composite (.composite (.prime (.exponent 5 (.composite (.prime (.palette 4 7 [58, 62, 68, 78, 104] [4368166451]) .ratio)) .size) .size))) .size)) .ratio))))))) (.exponent 3 (.prime (.palette 4 7 [60, 71, 85, 109, 157, 307, 2200] []) (.composite (.prime (.exponent 4 (.composite (.composite (.prime (.exponent 5 (.prime (.palette 4 7 [77, 92, 121, 204, 889] [2924491187]) (.composite (.composite (.prime (.exponent 6 (.palette 4 7 [74, 86, 109, 166, 520] [112568410601]) .size) (.composite (.prime (.palette 4 7 [72, 83, 100, 138, 326] [2473634437]) (.prime (.palette 4 7 [72, 80, 92, 115, 219] [523579559]) (.composite (.prime (.palette 4 7 [70, 76, 83, 97, 140] [326398531]) (.composite (.composite (.prime (.palette 4 7 [69, 72, 76, 81, 93] [1710551449]) .size)))))))))))) .size) (.prime (.exponent 5 (.composite (.composite (.prime (.palette 4 7 [73, 84, 106, 160, 486] [2305093435]) (.composite (.prime (.exponent 6 (.palette 4 7 [71, 81, 98, 134, 305] [85592468015]) .size) (.prime (.palette 4 7 [71, 79, 90, 111, 205] [2873150485]) (.composite (.prime (.palette 4 7 [70, 75, 81, 93, 131] [2303035433]) .ratio)))))))) .size) (.composite (.composite (.prime (.exponent 5 (.composite (.prime (.palette 4 7 [69, 78, 92, 122, 255] [2501017565]) (.prime (.palette 4 7 [68, 75, 85, 102, 171] [3441207535]) (.composite (.prime (.palette 4 7 [67, 71, 76, 85, 110] [4501578923]) .ratio))))) .size) (.composite (.prime (.exponent 5 (.prime (.palette 4 7 [67, 73, 82, 97, 155] [4604268467]) .ratio) .size) .ratio))))))))) .size) (.composite (.composite (.prime (.exponent 4 (.prime (.exponent 5 (.composite (.composite (.prime (.palette 4 7 [70, 80, 98, 143, 386] [2916523633]) (.composite (.prime (.palette 4 7 [68, 77, 91, 119, 242] [4264906061]) (.prime (.palette 4 7 [68, 74, 83, 99, 162] [2509566847]) .ratio)))))) .size) (.composite (.composite (.prime (.exponent 5 (.composite (.prime (.palette 4 7 [66, 73, 85, 109, 202] [5390830943]) (.prime (.palette 4 7 [65, 71, 78, 91, 136] [2102610061]) .ratio))) .size) (.composite (.prime (.exponent 5 .ratio .size) .ratio)))))) .size) (.prime (.exponent 4 (.composite (.composite (.prime (.exponent 5 (.composite (.prime (.exponent 6 (.palette 4 7 [65, 72, 84, 105, 189] [176248956805]) .size) (.prime (.palette 4 7 [64, 70, 77, 88, 127] [1966957799]) .ratio))) .size) .ratio))) .size) .ratio))))))) (.exponent 3 (.prime (.palette 4 7 [40, 44, 48, 53, 61, 74, 129] []) .size) .size))) (.prime (.palette 4 7 [73, 86, 104, 132, 182, 301, 797, 13533] []) (.composite (.prime (.exponent 3 (.composite (.composite (.prime (.exponent 4 (.prime (.exponent 5 (.composite (.composite (.prime (.exponent 6 (.composite (.prime (.palette 5 7 [150, 229, 507, 4851] [4633367359, 13900102077]) (.prime (.exponent 7 (.palette 5 7 [149, 219, 446, 3371] []) (.palette 5 7 [58, 62, 68, 78] [8930707151, 12585933933])) .ratio))) (.exponent 6 (.palette 5 7 [56, 61, 68, 83, 131] [494995142027, 432979855521]) .size)) .ratio))) (.exponent 5 (.composite (.composite (.prime (.palette 5 7 [58, 63, 73, 91, 156] [1840066889, 5520200667]) (.composite (.prime (.palette 5 7 [57, 61, 67, 76, 98] [10431991333, 8094092079]) .size))))) .size)) .ratio) (.exponent 4 (.palette 5 7 [50, 54, 59, 65, 74, 94, 167] []) .size)) .ratio))) (.exponent 3 (.composite (.composite (.prime (.exponent 4 (.prime (.exponent 5 (.composite (.composite (.prime (.palette 5 7 [62, 68, 80, 105, 210] [5713663873, 8526932739]) (.composite (.prime (.palette 5 7 [60, 66, 74, 88, 132] [1584550301, 4753650903]) .ratio))))) .size) .ratio) .size) .ratio))) .size)) .ratio))))) _ (by decide) (by decide) (by decide)

theorem node3929 : (⟨[⟨3,1,true⟩,⟨11,2,true⟩,⟨13,1,false⟩],15,9⟩ : Box).ClosedBelow (10^21) :=
  sound (cuts := [(⟨[⟨3,1,true⟩,⟨11,2,true⟩,⟨13,1,true⟩,⟨17,1,true⟩],19,8⟩ : Box),(⟨[⟨3,1,true⟩,⟨11,2,true⟩,⟨13,1,true⟩,⟨17,2,true⟩],21,8⟩ : Box),(⟨[⟨3,1,true⟩,⟨11,2,true⟩,⟨13,2,true⟩],15,9⟩ : Box)]) (List.forall_mem_cons.mpr ⟨node3926,(List.forall_mem_cons.mpr ⟨node3925,(List.forall_mem_cons.mpr ⟨node3928,(by simp)⟩)⟩)⟩) (.exponent 2 (.composite (.prime (.exponent 3 (.cut 0) (.exponent 3 (.prime (.exponent 4 (.composite (.prime (.palette 6 7 [109, 142, 207, 369, 1109, 28612] []) (.composite (.composite (.prime (.exponent 5 (.palette 4 7 [104, 133, 184, 304, 811, 14001] []) (.exponent 5 (.palette 4 7 [59, 68, 79, 99, 150, 482] []) .size)) (.prime (.exponent 5 (.composite (.composite (.prime (.palette 7 7 [127, 169, 267, 637, 7661] []) (.composite (.prime (.exponent 6 (.palette 4 7 [124, 163, 246, 532, 4804] []) (.exponent 6 (.palette 4 7 [59, 64, 71, 83, 117] [26749014559]) .size)) (.prime (.exponent 6 (.palette 4 7 [123, 157, 226, 443, 3229] []) (.exponent 6 (.palette 4 7 [58, 61, 64, 67, 75] []) .size)) (.composite (.prime (.exponent 6 (.palette 4 7 [121, 149, 203, 372, 2072] []) .size) (.composite (.composite (.prime (.exponent 6 (.palette 4 7 [118, 141, 186, 312, 1371] []) .size) .ratio))))))))))) (.exponent 5 (.palette 4 7 [58, 64, 71, 85, 114, 247] []) .size)) (.composite (.composite (.prime (.palette 6 7 [100, 120, 155, 232, 487, 4025] []) (.composite (.prime (.exponent 5 (.palette 4 7 [98, 116, 146, 206, 385, 2441] []) .size) (.prime (.exponent 5 (.palette 4 7 [98, 113, 137, 182, 316, 1494] []) .size) .ratio)))))))))))) (.exponent 4 (.palette 4 7 [57, 66, 78, 99, 138, 254, 1505] []) (.exponent 4 (.composite (.prime (.palette 6 7 [40, 43, 47, 51, 58, 79] []) .size)) .size))) (.cut 1)) (.exponent 3 (.prime (.palette 4 7 [58, 67, 80, 102, 143, 269, 1683] []) (.composite (.prime (.exponent 4 (.composite (.composite (.prime (.palette 4 7 [63, 73, 86, 111, 178, 680] []) (.prime (.exponent 5 (.composite (.composite (.prime (.exponent 6 (.palette 4 7 [69, 79, 97, 140, 372] [61161725711]) .size) (.composite (.prime (.palette 4 7 [68, 76, 90, 117, 233] [3973647667]) (.prime (.exponent 6 (.palette 4 7 [67, 73, 82, 97, 156] []) .size) (.composite (.prime (.palette 4 7 [66, 70, 74, 82, 100] [3360491461]) .size)))))))) .size) (.composite (.composite (.prime (.exponent 5 (.composite (.prime (.palette 4 7 [65, 73, 84, 107, 195] [3724362601]) (.prime (.palette 4 7 [65, 70, 77, 89, 131] [3138842867]) .ratio))) .size) (.composite (.prime (.exponent 5 (.prime (.palette 4 7 [63, 68, 75, 85, 118] [5700145159]) .ratio) .size) .ratio))))))))) .size) (.composite (.composite (.prime (.palette 4 7 [54, 60, 66, 74, 90, 125, 295] []) (.prime (.exponent 4 (.composite (.composite (.prime (.exponent 5 (.composite (.prime (.palette 4 7 [62, 67, 76, 92, 145] [7020648113]) .ratio)) .size) .ratio))) .size) .ratio))))))) (.exponent 3 (.prime (.exponent 4 (.composite (.prime (.palette 6 7 [42, 45, 50, 55, 65, 99] []) .size)) .size) .size) .size)))) (.prime (.exponent 3 (.composite (.prime (.palette 5 7 [125, 159, 222, 347, 708, 2875, 175936] []) (.composite (.composite (.prime (.exponent 4 (.palette 5 7 [121, 152, 201, 300, 575, 2011, 76349] []) (.exponent 4 (.palette 5 7 [74, 86, 102, 129, 187, 373, 2632] []) (.exponent 4 (.palette 5 7 [46, 49, 52, 55, 60, 69, 90] []) .size))) .ratio))))) (.exponent 3 (.composite (.prime (.palette 5 7 [82, 97, 123, 166, 265, 659, 9259] []) (.composite (.composite (.prime (.palette 5 7 [79, 93, 112, 144, 215, 461, 4018] []) .ratio))))) (.exponent 3 (.composite (.prime (.palette 5 7 [54, 59, 68, 79, 99, 151, 487] []) (.composite (.composite (.prime (.exponent 4 (.palette 5 7 [52, 57, 62, 68, 80, 105, 211] []) .size) .ratio))))) .size))) (.composite (.prime (.exponent 3 (.composite (.composite (.prime (.exponent 4 (.prime (.exponent 5 (.composite (.composite (.prime (.exponent 6 (.composite (.prime (.exponent 7 (.palette 5 7 [286, 539, 1828, 63071] [27629410867, 37242121881]) (.palette 5 7 [113, 156, 285, 1538] [435319547, 219146481])) .ratio)) (.exponent 6 (.palette 5 7 [94, 116, 161, 300, 1704] [30924793871, 12293081133]) .size)) .ratio))) (.exponent 5 (.composite (.composite (.prime (.exponent 6 (.palette 5 7 [97, 121, 171, 328, 2034] [16440481397, 15596304351]) .size) .ratio))) (.exponent 5 (.palette 5 7 [46, 49, 51, 54, 58, 65] []) .size))) .ratio) (.exponent 4 (.palette 5 7 [72, 84, 99, 123, 175, 339, 2174] []) (.exponent 4 (.prime (.exponent 5 (.palette 5 7 [47, 50, 53, 57, 63, 74] [815556479, 2446669437]) .size) .size) .size))) .ratio))) (.exponent 3 (.composite (.composite (.prime (.exponent 4 (.prime (.exponent 5 (.composite (.composite (.prime (.exponent 6 (.composite (.prime (.palette 5 7 [130, 189, 381, 2742] [21998374469, 15911196367]) .ratio)) (.exponent 6 (.palette 5 7 [50, 53, 56, 62, 74] [470162711497, 483276485211]) .size)) .ratio))) (.exponent 5 (.palette 5 7 [49, 52, 55, 60, 68, 88] [7958070943, 3424648869]) .size)) .ratio) (.exponent 4 (.palette 5 7 [46, 49, 52, 56, 61, 70, 94] []) .size)) .ratio))) (.exponent 3 (.composite (.composite (.prime (.exponent 4 (.prime (.exponent 5 (.composite (.composite (.prime (.palette 5 7 [55, 59, 66, 79, 119] [3216327803, 9648983409]) .ratio))) .size) .ratio) .size) .size))) .size))) .ratio))))) (.exponent 2 (.cut 2) (.exponent 2 (.composite (.prime (.palette 4 7 [54, 62, 74, 89, 117, 171, 351, 2878] []) (.prime (.exponent 3 (.composite (.prime (.palette 5 7 [60, 68, 79, 96, 128, 221, 1041] []) (.composite (.composite (.prime (.exponent 4 (.palette 4 7 [58, 64, 72, 83, 104, 154, 451] []) .size) (.prime (.exponent 4 (.composite (.composite (.prime (.palette 6 7 [62, 67, 75, 88, 114, 222] []) .ratio))) .size) .ratio)))))) (.exponent 3 (.palette 4 7 [36, 39, 41, 44, 46, 48, 50, 54] []) .size)) (.composite (.prime (.exponent 3 (.composite (.composite (.prime (.exponent 4 (.prime (.exponent 5 (.composite (.composite (.prime (.exponent 6 (.composite (.prime (.palette 5 7 [79, 97, 140, 373] [87134183803, 76644484209]) (.prime (.palette 5 7 [78, 93, 123, 259] [1444145561, 4332436683]) .ratio))) .size) .ratio))) .size) .ratio) .size) .ratio))) .size) .ratio))))) (.exponent 2 (.composite (.prime (.exponent 3 (.prime (.palette 4 7 [43, 48, 53, 61, 73, 97, 221] []) (.composite (.prime (.exponent 4 (.composite (.composite (.prime (.exponent 5 (.palette 4 7 [45, 48, 52, 56, 64, 89] [21878987701]) .size) .size))) .size) .size))) .size) (.prime (.exponent 3 (.composite (.prime (.palette 5 7 [41, 44, 47, 50, 54, 61, 80] []) .size)) .size) .size))) .size)))) _ (by decide) (by decide) (by decide)

theorem node3930 : (⟨[⟨3,1,true⟩,⟨11,3,true⟩,⟨13,1,true⟩,⟨17,1,true⟩,⟨19,1,true⟩,⟨23,1,false⟩],25,6⟩ : Box).ClosedBelow (10^21) :=
  sound (cuts := []) (by simp) (.exponent 5 (.composite (.composite (.prime (.exponent 6 (.prime (.exponent 7 (.palette 4 7 [231, 427, 1378, 44219] [68950483223]) (.palette 4 7 [98, 135, 247, 1426] [3023949833])) (.composite (.composite (.prime (.palette 4 7 [221, 389, 1170, 29166] [3303585749]) (.composite (.prime (.palette 4 7 [216, 370, 1038, 20361] [2549368993]) (.prime (.palette 4 7 [213, 353, 913, 14149] [2430793691]) (.composite (.prime (.exponent 7 (.palette 4 7 [208, 329, 780, 9974] [149167155079]) (.palette 4 7 [79, 91, 113, 212] [3173769257])) (.composite (.composite (.prime (.palette 4 7 [202, 305, 684, 6996] [2573575621]) (.composite (.composite (.prime (.palette 4 7 [197, 291, 608, 5222] [3212290507]) (.prime (.palette 4 7 [195, 279, 555, 4221] []) (.composite (.composite (.prime (.exponent 7 (.palette 4 7 [191, 265, 507, 3259] []) .size) (.composite (.prime (.palette 4 7 [188, 258, 467, 2631] [2968667503]) (.prime (.palette 4 7 [187, 249, 432, 2098] [2256618881]) (.composite (.composite (.prime (.palette 4 7 [183, 238, 391, 1579] [2354220647]) (.composite (.prime (.palette 4 7 [181, 229, 353, 1235] [2326106611]) .ratio))))))))))))))))))))))))))) (.exponent 6 (.palette 4 7 [79, 99, 139, 256, 1524] []) (.palette 4 7 [40, 43, 45, 47, 52] [48341633]))) (.prime (.exponent 6 (.composite (.composite (.prime (.exponent 7 (.palette 4 7 [218, 380, 1132, 27284] []) (.palette 4 7 [88, 114, 186, 737] [3199117843])) (.composite (.prime (.palette 4 7 [212, 362, 1004, 19047] [3435981347]) (.prime (.exponent 7 (.palette 4 7 [210, 345, 883, 13236] []) (.palette 4 7 [82, 98, 134, 307] [2912110963])) (.composite (.prime (.exponent 7 (.palette 4 7 [205, 322, 754, 9330] [156360872021]) (.palette 4 7 [78, 89, 110, 198] [2603414203])) (.composite (.composite (.prime (.exponent 7 (.palette 4 7 [199, 299, 662, 6545] [8645515919]) (.palette 4 7 [73, 79, 90, 123] [1802555443])) (.composite (.composite (.prime (.exponent 7 (.palette 4 7 [194, 285, 588, 4885] [99202426913]) (.palette 4 7 [70, 73, 76, 82] [1873489747])) (.prime (.palette 4 7 [192, 273, 536, 3948] []) (.composite (.composite (.prime (.palette 4 7 [187, 260, 490, 3049] [2553698761]) (.composite (.prime (.palette 4 7 [185, 252, 451, 2461] [1558488077]) (.prime (.palette 4 7 [183, 243, 418, 1963] [1981548739]) (.composite (.composite (.prime (.palette 4 7 [180, 233, 378, 1477] [3504770293]) (.composite (.prime (.palette 4 7 [178, 224, 341, 1155] [1970387609]) .ratio)))))))))))))))))))))))))) (.exponent 6 (.palette 4 7 [76, 92, 121, 203, 880] [99736355077]) .size)) (.composite (.composite (.prime (.exponent 6 (.palette 4 7 [147, 203, 341, 919, 15958] []) (.exponent 6 (.palette 4 7 [71, 82, 102, 151, 431] [85359988813]) .size)) (.composite (.prime (.exponent 6 (.prime (.palette 4 7 [195, 315, 768, 10008] [2427683639]) (.composite (.prime (.palette 4 7 [191, 293, 656, 7054] [4647519571]) (.composite (.composite (.prime (.exponent 7 (.palette 4 7 [185, 272, 575, 4948] [223600411369]) (.palette 4 7 [68, 72, 79, 93] [2722002533])) (.composite (.composite (.prime (.palette 4 7 [180, 259, 512, 3694] [2945896423]) (.prime (.palette 4 7 [179, 249, 466, 2985] []) (.composite (.composite (.prime (.palette 4 7 [175, 236, 426, 2305] [4666311551]) (.composite (.prime (.palette 4 7 [172, 230, 393, 1861] [3844728667]) .ratio))))))))))))))) (.exponent 6 (.palette 4 7 [68, 77, 91, 120, 244] [9975057397]) .size)) (.prime (.exponent 6 (.palette 4 7 [143, 189, 289, 640, 6726] []) (.exponent 6 (.palette 4 7 [67, 73, 82, 97, 156] [18614865133]) .size)) (.composite (.prime (.exponent 6 (.composite (.composite (.prime (.palette 4 7 [179, 260, 537, 4317] [1964728447]) (.composite (.composite (.prime (.exponent 7 (.palette 4 7 [174, 248, 478, 3222] [113658912049]) .size) (.prime (.palette 4 7 [173, 238, 436, 2604] []) (.composite (.composite (.prime (.palette 4 7 [169, 226, 398, 2011] [4176109913]) (.composite (.prime (.palette 4 7 [166, 219, 367, 1623] [987749341]) .ratio)))))))))))) (.exponent 6 (.palette 4 7 [65, 68, 72, 78, 91] [116831270053]) .size)) (.composite (.composite (.prime (.exponent 6 (.composite (.composite (.prime (.palette 4 7 [169, 238, 450, 2857] [1517099491]) (.prime (.palette 4 7 [168, 228, 410, 2309] []) (.composite (.composite (.prime (.palette 4 7 [164, 217, 375, 1783] [5427419867]) .ratio))))))) .size) (.composite (.composite (.prime (.exponent 6 (.prime (.palette 4 7 [163, 220, 389, 2074] []) .ratio) .size) .ratio)))))))))))))))))) (.exponent 5 (.composite (.composite (.prime (.exponent 6 (.palette 4 7 [82, 105, 150, 287, 1922] [70688505631]) (.palette 4 7 [42, 45, 48, 53, 66] [1124320619])) (.prime (.exponent 6 (.palette 4 7 [81, 99, 133, 236, 1186] [49104587549]) .size) (.composite (.composite (.prime (.exponent 6 (.palette 4 7 [78, 92, 120, 191, 693] []) .size) (.composite (.prime (.exponent 6 (.palette 4 7 [77, 89, 110, 160, 435] [32483565259]) .size) (.prime (.palette 4 7 [76, 86, 101, 133, 292] [354308873]) (.composite (.prime (.palette 4 7 [75, 82, 91, 112, 187] [439909357]) (.composite (.composite (.prime (.exponent 6 (.palette 4 7 [73, 77, 83, 93, 124] [4804064983]) .size) (.composite (.composite (.prime (.palette 4 7 [71, 74, 77, 81, 90] [2701820761]) .size)))))))))))))))))) (.exponent 5 (.palette 4 7 [41, 44, 48, 52, 59, 83] [34880529013]) .size))) _ (by decide) (by decide) (by decide)

theorem node3931 : (⟨[⟨3,1,true⟩,⟨11,3,true⟩,⟨13,1,true⟩,⟨17,1,true⟩],21,8⟩ : Box).ClosedBelow (10^21) :=
  sound (cuts := []) (by simp) (.composite (.prime (.exponent 4 (.composite (.composite (.prime (.exponent 5 (.prime (.exponent 6 (.composite (.composite (.prime (.palette 4 7 [196, 330, 916, 17875] [4469699921]) (.composite (.prime (.palette 4 7 [191, 314, 813, 12479] [3618992557]) (.prime (.exponent 7 (.palette 4 7 [188, 300, 715, 8672] []) (.palette 4 7 [73, 85, 109, 201] [5164678493])) (.composite (.prime (.palette 4 7 [184, 280, 610, 6113] [5327232091]) (.composite (.composite (.prime (.palette 4 7 [179, 259, 536, 4288] [4296471169]) (.composite (.composite (.prime (.palette 4 7 [174, 247, 476, 3201] [5396283343]) (.prime (.palette 4 7 [173, 237, 434, 2587] []) .ratio))))))))))))))) (.exponent 6 (.palette 4 7 [70, 83, 105, 164, 576] [160341687467]) .size)) (.composite (.composite (.prime (.exponent 6 (.composite (.prime (.palette 4 7 [182, 296, 744, 10455] [6238811191]) (.prime (.palette 4 7 [180, 283, 654, 7265] [5479151597]) (.composite (.prime (.palette 4 7 [176, 264, 558, 5121] [3008384353]) (.composite (.composite (.prime (.palette 4 7 [171, 244, 490, 3592] [1398143347]) (.composite (.composite (.prime (.palette 4 7 [167, 233, 436, 2682] [5133830269]) .ratio))))))))))) (.exponent 6 (.palette 4 7 [65, 74, 88, 122, 282] [104611793123]) .size)) (.composite (.prime (.exponent 6 (.prime (.palette 4 7 [176, 273, 621, 6556] [2188978009]) (.composite (.prime (.exponent 7 (.palette 4 7 [172, 255, 530, 4622] [8174297981]) (.palette 4 7 [65, 70, 77, 98] [6187290643])) (.composite (.composite (.prime (.palette 4 7 [167, 236, 466, 3242] [2617954439]) .ratio)))))) (.exponent 6 (.palette 4 7 [63, 69, 79, 97, 159] [185397783227]) .size)) (.prime (.exponent 6 (.palette 4 7 [131, 170, 251, 518, 4407] []) (.exponent 6 (.palette 4 7 [62, 66, 71, 79, 102] [231824636483]) .size)) (.composite (.prime (.exponent 6 (.composite (.composite (.prime (.palette 4 7 [161, 226, 435, 2828] [3436686737]) .ratio))) .size) .ratio))))))))) (.exponent 5 (.palette 4 7 [62, 71, 84, 107, 170, 616] []) .size)) (.prime (.exponent 5 (.composite (.composite (.prime (.exponent 6 (.composite (.prime (.palette 4 7 [179, 289, 720, 9781] [1162013285]) (.prime (.palette 4 7 [177, 277, 633, 6797] [4112653063]) (.composite (.prime (.palette 4 7 [173, 258, 540, 4791] [2235435107]) (.composite (.composite (.prime (.palette 4 7 [168, 239, 474, 3361] [5909877017]) .ratio)))))))) (.exponent 6 (.palette 4 7 [65, 72, 87, 118, 264] [23382794089]) .size)) (.composite (.prime (.exponent 6 (.prime (.palette 4 7 [173, 267, 601, 6133] [5102763083]) (.composite (.prime (.palette 4 7 [169, 249, 513, 4323] [5343670711]) (.composite (.composite (.prime (.palette 4 7 [164, 231, 450, 3033] [3840602965]) .ratio)))))) (.exponent 6 (.palette 4 7 [62, 68, 77, 93, 149] [150470748913]) .size)) (.prime (.exponent 6 (.palette 4 7 [129, 167, 245, 501, 4122] []) (.exponent 6 (.palette 4 7 [61, 65, 70, 76, 95] [260843664265]) .size)) .ratio)))))) (.exponent 5 (.composite (.composite (.prime (.palette 4 7 [67, 76, 92, 129, 315] [3690062899]) (.composite (.prime (.palette 4 7 [65, 73, 85, 108, 197] [3901913159]) (.prime (.palette 4 7 [65, 70, 78, 90, 132] [4674631069]) .ratio)))))) .size)) (.composite (.composite (.prime (.exponent 5 (.composite (.prime (.exponent 6 (.prime (.palette 4 7 [165, 252, 550, 5139] [4958742065]) (.composite (.prime (.palette 4 7 [162, 235, 470, 3622] [1930928053]) .ratio))) (.exponent 6 (.palette 4 7 [60, 65, 73, 85, 125] [240970459075]) .size)) (.prime (.exponent 6 (.palette 4 7 [125, 160, 231, 459, 3454] []) (.palette 4 7 [59, 62, 66, 70, 80] [142825483])) .ratio))) (.exponent 5 (.composite (.prime (.palette 4 7 [61, 67, 75, 90, 138] [3702449375]) (.prime (.palette 4 7 [60, 64, 69, 75, 93] [2757655717]) .size))) .size)) (.composite (.prime (.exponent 5 (.prime (.exponent 6 .ratio (.exponent 6 (.palette 4 7 [57, 60, 63, 66, 72] [13532099519]) .size)) .ratio) (.exponent 5 (.prime (.palette 4 7 [58, 61, 64, 68, 76] [4407583501]) .size) .size)) .ratio))))))))) (.exponent 4 (.composite (.composite (.prime (.exponent 5 (.prime (.palette 4 7 [75, 89, 116, 191, 777] [2390152339]) (.composite (.composite (.prime (.palette 4 7 [72, 83, 104, 155, 454] [3105355657]) (.composite (.prime (.palette 4 7 [70, 80, 96, 129, 285] [2006229509]) (.prime (.palette 4 7 [70, 77, 88, 108, 191] [2577158503]) (.composite (.prime (.palette 4 7 [69, 73, 79, 90, 122] [100614467]) .ratio))))))))) .size) (.prime (.exponent 5 (.composite (.composite (.prime (.palette 4 7 [71, 82, 101, 150, 425] [4159825499]) (.composite (.prime (.exponent 6 (.palette 4 7 [70, 79, 94, 125, 266] [126787961551]) .size) (.prime (.palette 4 7 [69, 76, 86, 104, 179] [1656246005]) (.composite (.prime (.palette 4 7 [68, 72, 77, 87, 115] [4200791689]) .ratio)))))))) .size) (.composite (.composite (.prime (.exponent 5 (.composite (.prime (.palette 4 7 [67, 75, 88, 114, 223] [2256183421]) (.prime (.palette 4 7 [66, 73, 81, 95, 150] [3233010191]) .ratio))) .size) (.composite (.prime (.exponent 5 (.prime (.palette 4 7 [65, 71, 78, 90, 135] [5186663731]) .ratio) .size) .ratio))))))))) .size)) (.composite (.composite (.prime (.exponent 4 (.prime (.exponent 5 (.composite (.composite (.prime (.exponent 6 (.composite (.prime (.palette 4 7 [169, 268, 641, 7757] [2530428143]) (.prime (.palette 4 7 [167, 256, 563, 5390] [4499321941]) (.composite (.prime (.palette 4 7 [164, 239, 481, 3800] [8888916329]) .ratio))))) (.exponent 6 (.palette 4 7 [62, 68, 80, 105, 209] [128518696699]) .size)) (.composite (.prime (.exponent 6 (.prime (.palette 4 7 [163, 247, 535, 4864] [9381565217]) (.composite (.prime (.palette 4 7 [159, 231, 457, 3429] [4785216613]) .ratio))) (.exponent 6 (.palette 4 7 [59, 64, 71, 83, 118] [147395717011]) .size)) .ratio))))) (.exponent 5 (.composite (.composite (.prime (.palette 4 7 [64, 71, 85, 115, 250] [3431905753]) (.composite (.prime (.exponent 6 (.palette 4 7 [62, 69, 78, 96, 156] [198243080981]) .size) (.prime (.palette 4 7 [62, 66, 72, 80, 105] [7042473367]) .size)))))) .size)) (.composite (.composite (.prime (.exponent 5 (.composite (.prime (.exponent 6 (.prime (.palette 4 7 [156, 233, 490, 4075] [3689150291]) .ratio) (.exponent 6 (.palette 4 7 [57, 61, 67, 76, 99] [287735269513]) .size)) .ratio)) (.exponent 5 (.composite (.prime (.palette 4 7 [58, 63, 70, 80, 110] [9308600669]) .ratio)) .size)) .ratio)))) (.exponent 4 (.palette 4 7 [54, 59, 65, 73, 87, 119, 267] []) .size)) (.prime (.exponent 4 (.composite (.composite (.prime (.exponent 5 (.composite (.prime (.exponent 6 (.prime (.palette 4 7 [153, 228, 474, 3813] [1956958393]) .ratio) (.exponent 6 (.palette 4 7 [56, 60, 66, 74, 93] [232809049307]) .size)) .ratio)) (.exponent 5 (.composite (.prime (.palette 4 7 [57, 62, 68, 77, 103] [692977879]) .ratio)) .size)) .ratio))) (.exponent 4 (.composite (.composite (.prime (.exponent 5 (.composite (.prime (.palette 4 7 [59, 65, 72, 85, 123] [8062613773]) .ratio)) .size) .ratio))) .size)) .ratio)))))) _ (by decide) (by decide) (by decide)

theorem node3932 : (⟨[⟨3,1,true⟩,⟨11,3,true⟩,⟨13,1,true⟩,⟨17,1,true⟩],19,8⟩ : Box).ClosedBelow (10^21) :=
  sound (cuts := [(⟨[⟨3,1,true⟩,⟨11,3,true⟩,⟨13,1,true⟩,⟨17,1,true⟩,⟨19,1,true⟩,⟨23,1,false⟩],25,6⟩ : Box),(⟨[⟨3,1,true⟩,⟨11,3,true⟩,⟨13,1,true⟩,⟨17,1,true⟩],21,8⟩ : Box)]) (List.forall_mem_cons.mpr ⟨node3930,(List.forall_mem_cons.mpr ⟨node3931,(by simp)⟩)⟩) (.prime (.exponent 4 (.composite (.prime (.cut 0) (.composite (.composite (.prime (.exponent 5 (.prime (.exponent 6 (.composite (.composite (.prime (.palette 4 7 [205, 352, 1008, 21639] [4317109117]) (.composite (.prime (.exponent 7 (.palette 4 7 [200, 335, 894, 15106] [95346880169]) (.palette 4 7 [79, 97, 139, 368] [1519291009])) (.prime (.palette 4 7 [198, 320, 787, 10497] [2945978803]) (.composite (.prime (.exponent 7 (.palette 4 7 [193, 298, 671, 7400] [19273468607]) (.palette 4 7 [74, 82, 98, 157] [3725716081])) (.composite (.composite (.prime (.palette 4 7 [188, 276, 589, 5191] [3013830893]) (.composite (.composite (.prime (.palette 4 7 [183, 264, 524, 3875] [2307146531]) (.prime (.palette 4 7 [181, 253, 478, 3131] []) (.composite (.composite (.prime (.palette 4 7 [177, 240, 437, 2418] [2806965787]) (.composite (.prime (.palette 4 7 [174, 233, 402, 1952] [2050228199]) .ratio)))))))))))))))))))) (.exponent 6 (.palette 4 7 [73, 87, 112, 181, 698] [30592049359]) .size)) (.composite (.composite (.prime (.exponent 6 (.palette 4 7 [140, 191, 315, 819, 12656] []) (.exponent 6 (.palette 4 7 [68, 77, 94, 134, 342] [113521685671]) .size)) (.composite (.prime (.exponent 6 (.prime (.palette 4 7 [184, 291, 684, 7937] [4019897573]) (.composite (.prime (.palette 4 7 [180, 272, 584, 5595] [5523988537]) (.composite (.composite (.prime (.palette 4 7 [175, 252, 512, 3925] [3495312763]) (.composite (.composite (.prime (.palette 4 7 [170, 240, 456, 2929] [3875212021]) (.prime (.palette 4 7 [169, 230, 415, 2368] []) .ratio)))))))))) (.exponent 6 (.palette 4 7 [65, 73, 84, 106, 193] [74546264479]) .size)) (.prime (.exponent 6 (.palette 4 7 [136, 178, 267, 570, 5334] []) (.exponent 6 (.palette 4 7 [64, 69, 76, 86, 124] [113018454151]) .size)) (.composite (.prime (.exponent 6 (.composite (.composite (.prime (.exponent 7 (.palette 4 7 [169, 240, 478, 3423] [170583232189]) .size) (.composite (.composite (.prime (.palette 4 7 [165, 229, 425, 2555] [1722682963]) .ratio)))))) (.palette 4 7 [62, 64, 66, 69, 72] [96520111])) (.composite (.composite (.prime (.exponent 6 (.composite (.composite (.prime (.palette 4 7 [160, 220, 401, 2266] [1093301737]) .ratio))) .size) .ratio)))))))))))) (.exponent 5 (.palette 4 7 [64, 74, 88, 114, 187, 746] []) .size)) (.prime (.exponent 5 (.composite (.composite (.prime (.exponent 6 (.palette 4 7 [139, 188, 308, 792, 11840] []) (.exponent 6 (.palette 4 7 [67, 76, 92, 130, 320] [32968116149]) .size)) (.composite (.prime (.exponent 6 (.prime (.palette 4 7 [181, 285, 661, 7425] [3880510447]) (.composite (.prime (.palette 4 7 [177, 266, 565, 5234] [3128263403]) (.composite (.composite (.prime (.exponent 7 (.palette 4 7 [172, 246, 495, 3671] [33460020017]) .size) (.composite (.composite (.prime (.palette 4 7 [167, 235, 441, 2740] [6077736479]) (.prime (.palette 4 7 [166, 225, 402, 2215] []) .ratio)))))))))) (.exponent 6 (.palette 4 7 [64, 71, 82, 103, 181] [239246946461]) .size)) (.prime (.exponent 6 (.palette 4 7 [134, 175, 261, 551, 4990] []) (.exponent 6 (.palette 4 7 [63, 68, 74, 84, 116] [165201942869]) .size)) (.composite (.prime (.exponent 6 (.composite (.composite (.prime (.palette 4 7 [166, 235, 463, 3203] [7124435831]) (.composite (.composite (.prime (.palette 4 7 [162, 224, 412, 2391] [7552473017]) .ratio)))))) .size) .ratio)))))))) (.exponent 5 (.composite (.composite (.prime (.exponent 6 (.palette 4 7 [69, 79, 98, 142, 381] []) .size) (.composite (.prime (.palette 4 7 [68, 77, 90, 118, 239] [4363450171]) (.prime (.exponent 6 (.palette 4 7 [67, 74, 83, 99, 160] []) .size) (.composite (.prime (.palette 4 7 [66, 70, 75, 83, 103] [1935713533]) .size)))))))) .size)) (.composite (.composite (.prime (.exponent 5 (.palette 4 7 [108, 131, 173, 268, 605, 6221] []) (.exponent 5 (.composite (.prime (.palette 4 7 [63, 70, 80, 99, 168] [3826230259]) (.prime (.palette 4 7 [63, 68, 74, 83, 113] [2682532673]) (.palette 4 7 [59, 62, 64, 66, 69, 72] [4611476459])))) .size)) (.composite (.prime (.exponent 5 (.prime (.exponent 6 (.palette 4 7 [127, 163, 238, 479, 3773] []) (.exponent 6 (.palette 4 7 [60, 63, 68, 73, 87] [337489058899]) .size)) .ratio) (.exponent 5 (.prime (.palette 4 7 [60, 64, 69, 74, 92] [5335495817]) .size) .size)) .ratio))))))))))) (.exponent 4 (.composite (.prime (.exponent 5 (.composite (.composite (.prime (.exponent 6 (.palette 4 7 [86, 111, 160, 316, 2327] [10422381107]) (.palette 4 7 [43, 47, 52, 58, 80] [1445109391])) (.prime (.exponent 6 (.palette 4 7 [84, 104, 142, 259, 1436] [57341395801]) .size) (.composite (.composite (.prime (.exponent 6 (.palette 4 7 [81, 97, 127, 210, 839] []) .size) (.composite (.prime (.exponent 6 (.palette 4 7 [80, 93, 118, 176, 526] [48841018991]) .size) (.prime (.exponent 6 (.palette 4 7 [79, 90, 108, 146, 354] []) .size) (.composite (.prime (.exponent 6 (.palette 4 7 [78, 86, 97, 123, 227] [36289696745]) .size) (.composite (.composite (.prime (.exponent 6 (.palette 4 7 [76, 81, 89, 103, 150] [47457554315]) .size) (.composite (.composite (.prime (.palette 4 7 [74, 78, 82, 89, 109] [1349144549]) .size)))))))))))))))))) (.exponent 5 (.palette 4 7 [42, 45, 50, 56, 65, 101] [43058468753]) .size)) (.composite (.composite (.prime (.exponent 5 (.prime (.exponent 6 (.palette 4 7 [81, 98, 132, 231, 1138] [54163394251]) .size) (.composite (.composite (.prime (.exponent 6 (.palette 4 7 [78, 91, 118, 187, 666] []) .size) (.composite (.prime (.palette 4 7 [76, 88, 109, 156, 417] [18539021]) (.prime (.palette 4 7 [75, 85, 100, 130, 280] [2567398207]) (.composite (.prime (.palette 4 7 [74, 81, 90, 109, 180] [494679803]) (.composite (.composite (.prime (.palette 4 7 [72, 76, 82, 92, 119] [491720417]) .ratio)))))))))))) .size) (.prime (.exponent 5 (.composite (.composite (.prime (.exponent 6 (.palette 4 7 [77, 90, 115, 181, 623] []) .size) (.composite (.prime (.palette 4 7 [75, 87, 106, 151, 390] [59662567]) (.prime (.palette 4 7 [74, 84, 98, 126, 262] [2776590461]) (.composite (.prime (.exponent 6 (.palette 4 7 [73, 79, 88, 106, 168] [61747608625]) .size) (.composite (.composite (.prime (.palette 4 7 [71, 75, 80, 89, 111] [1064562403]) .ratio))))))))))) .size) (.composite (.composite (.prime (.exponent 5 (.palette 4 7 [66, 72, 83, 100, 138, 327] []) .size) (.composite (.prime (.exponent 5 (.prime (.palette 4 7 [70, 78, 89, 110, 198] [3242150251]) (.composite (.prime (.palette 4 7 [69, 74, 80, 92, 127] [3133700183]) .ratio))) .size) (.prime (.exponent 5 (.palette 4 7 [64, 68, 73, 79, 90, 121] []) .size) .ratio)))))))))))) (.exponent 4 (.composite (.prime (.exponent 5 (.palette 4 7 [43, 47, 53, 59, 72, 122] [10638776317]) .size) (.composite (.composite (.prime (.exponent 5 (.palette 4 7 [42, 44, 47, 49, 53, 59] [43069048759]) .size) .size))))) .size))) (.cut 1)) _ (by decide) (by decide) (by decide)

theorem node3933 : (⟨[⟨3,1,true⟩,⟨11,3,true⟩,⟨13,1,true⟩],19,9⟩ : Box).ClosedBelow (10^21) :=
  sound (cuts := []) (by simp) (.prime (.exponent 3 (.composite (.prime (.exponent 4 (.composite (.composite (.prime (.exponent 5 (.prime (.exponent 6 (.composite (.composite (.prime (.palette 5 7 [190, 318, 867, 15994] [3601539643, 4508247729]) (.composite (.prime (.palette 5 7 [185, 302, 769, 11165] [3403739951, 3914848653]) (.prime (.palette 5 7 [183, 289, 676, 7759] [4709698837, 1536354111]) (.composite (.prime (.exponent 7 (.palette 5 7 [179, 270, 577, 5469] [214634464553, 39451758459]) (.palette 5 7 [68, 74, 84, 116] [2959106599, 2580948597])) (.composite (.composite (.prime (.palette 5 7 [174, 250, 507, 3836] [6197065547, 5998454241]) (.composite (.composite (.prime (.palette 5 7 [169, 238, 450, 2864] [3005619749, 2720488047]) .ratio)))))))))))))) (.exponent 6 (.palette 5 7 [69, 80, 101, 155, 515] [39601451161, 118804353483]) .size)) (.composite (.composite (.prime (.exponent 6 (.palette 5 7 [132, 177, 285, 704, 9355] []) (.exponent 6 (.palette 5 7 [64, 72, 85, 115, 252] [252420811009, 203575290627]) .size)) (.composite (.prime (.exponent 6 (.prime (.palette 5 7 [171, 263, 588, 5866] [8091307667, 7745948601]) (.composite (.prime (.palette 5 7 [167, 245, 502, 4135] [7226856223, 5152594269]) .ratio))) (.exponent 6 (.palette 5 7 [61, 67, 76, 91, 143] [3509376841, 10528130523]) .size)) (.prime (.exponent 6 (.palette 5 7 [128, 165, 242, 490, 3943] []) (.exponent 6 (.palette 5 7 [60, 64, 69, 74, 91] [95681130529, 287043391587]) .size)) .ratio))))))) (.exponent 5 (.palette 5 7 [61, 70, 82, 103, 161, 551] []) .size)) (.prime (.exponent 5 (.composite (.composite (.prime (.exponent 6 (.palette 5 7 [130, 174, 279, 681, 8751] []) (.exponent 6 (.palette 5 7 [63, 70, 83, 111, 236] [210535009091, 41005408713]) .size)) (.composite (.prime (.exponent 6 (.prime (.palette 5 7 [168, 257, 569, 5488] [3730532473, 2376677739]) (.composite (.prime (.palette 5 7 [164, 240, 485, 3868] [1162422557, 3487267671]) .ratio))) (.exponent 6 (.palette 5 7 [61, 66, 74, 88, 133] [106082650139, 318247950417]) .size)) (.prime (.exponent 6 (.palette 5 7 [127, 162, 236, 474, 3688] []) (.exponent 6 (.palette 5 7 [59, 63, 67, 72, 85] [70283911331, 210851733993]) .size)) .ratio)))))) (.exponent 5 (.composite (.composite (.prime (.palette 5 7 [65, 74, 88, 122, 282] [6043870577, 5105993811]) (.composite (.prime (.palette 5 7 [64, 71, 82, 102, 177] [5136526669, 2383962087]) (.prime (.palette 5 7 [63, 69, 75, 85, 118] [2777169023, 1818698109]) .ratio)))))) .size)) (.composite (.composite (.prime (.exponent 5 (.palette 5 7 [102, 123, 161, 243, 520, 4598] []) (.exponent 5 (.composite (.prime (.palette 5 7 [60, 65, 72, 85, 124] [4332667861, 3769884543]) .ratio)) .size)) .ratio))))))) (.exponent 4 (.composite (.composite (.prime (.exponent 5 (.prime (.exponent 6 (.palette 5 7 [73, 87, 112, 180, 695] [140846380817, 132381369651]) .size) (.composite (.composite (.prime (.exponent 6 (.palette 5 7 [70, 81, 100, 146, 406] []) .size) (.composite (.prime (.palette 5 7 [69, 78, 92, 122, 255] [2439312247, 2784221541]) (.prime (.palette 5 7 [68, 75, 85, 102, 171] [2114985389, 1811240967]) .ratio))))))) .size) (.prime (.exponent 5 (.composite (.composite (.prime (.palette 5 7 [69, 79, 98, 142, 380] [4001925929, 2333852027]) (.composite (.prime (.exponent 6 (.palette 5 7 [68, 76, 90, 118, 238] [59991744293, 179975232879]) .size) (.prime (.palette 5 7 [67, 74, 83, 98, 160] [4230767431, 3020376533]) .ratio)))))) .size) (.composite (.composite (.prime (.exponent 5 (.palette 5 7 [61, 66, 73, 85, 108, 199] []) .size) .ratio))))))) .size)) (.composite (.composite (.prime (.exponent 4 (.prime (.exponent 5 (.composite (.composite (.prime (.exponent 6 (.palette 5 7 [124, 165, 258, 606, 6940] []) (.exponent 6 (.palette 5 7 [60, 66, 77, 99, 187] [29508889097, 88526667291]) .size)) (.composite (.prime (.exponent 6 (.prime (.exponent 7 (.palette 5 7 [159, 238, 506, 4352] []) (.palette 5 7 [62, 68, 77, 101] [10083672577, 8213718531])) .ratio) (.exponent 6 (.palette 5 7 [58, 62, 69, 79, 106] [436403819153, 405157492659]) .size)) .ratio))))) (.exponent 5 (.composite (.composite (.prime (.exponent 6 (.palette 5 7 [62, 69, 82, 108, 223] []) .size) (.composite (.prime (.palette 5 7 [61, 67, 76, 91, 140] [2557884583, 7673653749]) .ratio))))) .size)) .ratio) (.exponent 4 (.palette 5 7 [53, 58, 63, 71, 84, 112, 239] []) .size)) .ratio))))) (.exponent 3 (.composite (.prime (.exponent 4 (.composite (.composite (.prime (.exponent 5 (.prime (.exponent 6 (.palette 4 7 [76, 91, 119, 198, 841] [26996218429, 80988655287, 111059096857, 75176103925]) .size) (.composite (.composite (.prime (.exponent 6 (.palette 4 7 [73, 85, 107, 161, 492] []) .size) (.composite (.prime (.exponent 6 (.palette 4 7 [72, 82, 98, 134, 308] [150231239339, 135835805697, 63858637487, 134914991795]) .size) (.prime (.palette 4 7 [71, 79, 90, 112, 207] [23487913, 70463739, 305342869, 587197825]) .ratio))))))) .size) (.prime (.exponent 5 (.composite (.composite (.prime (.exponent 6 (.palette 4 7 [72, 83, 104, 156, 460] []) .size) (.composite (.prime (.exponent 6 (.palette 4 7 [71, 80, 96, 130, 288] [120902601409, 26859364419, 60415839181, 167853296857]) .size) (.prime (.palette 4 7 [70, 78, 88, 108, 194] [2399931707, 3201599409, 3211742207, 25356995]) .ratio)))))) .size) (.composite (.composite (.prime (.exponent 5 (.palette 4 7 [63, 68, 77, 91, 119, 242] []) .size) .ratio))))))) .size) (.composite (.composite (.prime (.exponent 4 (.prime (.exponent 5 (.composite (.composite (.prime (.palette 5 7 [69, 79, 96, 139, 365] [3409089311, 231778653]) (.composite (.prime (.palette 5 7 [67, 76, 89, 116, 229] [3929768707, 1793816841]) .ratio))))) .size) (.composite (.composite (.prime (.exponent 5 (.palette 4 7 [60, 65, 72, 84, 106, 191] []) .size) .ratio)))) .size) (.prime (.exponent 4 .ratio .size) .ratio)))))) .size)) (.composite (.prime (.exponent 3 (.composite (.composite (.prime (.exponent 4 (.prime (.exponent 5 (.composite (.composite (.prime (.exponent 6 (.composite (.prime (.palette 5 7 [157, 242, 551, 5733] [6291464057, 6911286891]) .ratio)) (.exponent 6 (.palette 5 7 [58, 63, 72, 90, 154] [56474713741, 169424141223]) .size)) .ratio))) (.exponent 5 (.composite (.composite (.prime (.palette 5 7 [60, 66, 77, 99, 184] [3173748607, 9521245821]) .ratio))) .size)) .ratio) (.exponent 4 (.palette 5 7 [51, 56, 61, 67, 78, 102, 197] []) .size)) .ratio))) (.exponent 3 (.composite (.composite (.prime (.exponent 4 (.prime (.exponent 5 (.composite (.composite (.prime (.palette 5 7 [64, 71, 85, 114, 249] [7041020999, 6615174357]) .ratio))) .size) .ratio) .size) .ratio))) .size)) .ratio))) _ (by decide) (by decide) (by decide)

theorem node3934 : (⟨[⟨3,1,true⟩,⟨11,3,true⟩,⟨13,2,true⟩,⟨17,1,false⟩],19,8⟩ : Box).ClosedBelow (10^21) :=
  sound (cuts := []) (by simp) (.exponent 3 (.prime (.exponent 4 (.composite (.prime (.exponent 5 (.composite (.composite (.prime (.exponent 6 (.prime (.palette 4 7 [122, 181, 382, 3401] [22428629171]) (.composite (.composite (.prime (.palette 4 7 [116, 165, 324, 2243] [16289111273]) (.composite (.prime (.exponent 7 (.palette 4 7 [113, 157, 288, 1566] [231496933861]) .size) (.prime (.palette 4 7 [112, 150, 253, 1088] [11862947207]) (.composite (.prime (.palette 4 7 [109, 140, 216, 767] [5928314083]) (.palette 4 7 [92, 106, 130, 189, 538] [859600301])))))))))) (.palette 4 7 [47, 52, 59, 71, 117] [881047249])) (.prime (.exponent 6 (.palette 4 7 [91, 114, 161, 314, 2098] [8470228039]) (.palette 4 7 [46, 48, 51, 56, 67] [621691609])) (.composite (.composite (.prime (.exponent 6 (.palette 4 7 [88, 107, 145, 255, 1227] []) .size) (.composite (.prime (.exponent 6 (.palette 4 7 [86, 103, 134, 213, 769] [37644164849]) .size) (.prime (.exponent 6 (.palette 4 7 [85, 99, 123, 177, 517] []) .size) (.composite (.prime (.exponent 6 (.palette 4 7 [84, 94, 110, 149, 332] [14517450167]) .size) (.composite (.composite (.prime (.exponent 6 (.palette 4 7 [82, 89, 101, 124, 219] [54102892373]) .size) (.composite (.composite (.prime (.exponent 6 (.palette 4 7 [80, 86, 93, 107, 159] [79673609531]) .size) (.prime (.palette 4 7 [79, 83, 88, 97, 119] []) .size))))))))))))))))))) (.exponent 5 (.palette 4 7 [45, 49, 55, 63, 79, 147] [19316769743]) .size)) (.composite (.composite (.prime (.exponent 5 (.prime (.exponent 6 (.palette 4 7 [87, 108, 149, 279, 1664] [22043072533]) (.palette 4 7 [43, 45, 47, 50, 53] [399943243])) (.composite (.composite (.prime (.exponent 6 (.palette 4 7 [84, 101, 134, 227, 973] []) .size) (.composite (.prime (.exponent 6 (.palette 4 7 [82, 97, 124, 189, 610] [58351206803]) .size) (.prime (.exponent 6 (.palette 4 7 [81, 94, 113, 158, 410] []) .size) (.composite (.prime (.exponent 6 (.palette 4 7 [80, 89, 102, 132, 263] [90056030309]) .size) (.composite (.composite (.prime (.exponent 6 (.palette 4 7 [78, 84, 93, 111, 174] [55839916991]) .size) (.composite (.composite (.prime (.exponent 6 (.palette 4 7 [76, 81, 86, 96, 126] [58400256497]) .size) .ratio))))))))))))))) (.exponent 5 (.palette 4 7 [41, 44, 46, 48, 51, 57] []) .size)) (.prime (.exponent 5 (.composite (.composite (.prime (.exponent 6 (.palette 4 7 [83, 99, 131, 219, 910] []) .size) (.composite (.prime (.exponent 6 (.palette 4 7 [81, 95, 121, 183, 571] [14688120697]) .size) (.prime (.exponent 6 (.palette 4 7 [80, 92, 111, 153, 383] []) .size) (.composite (.prime (.exponent 6 (.palette 4 7 [79, 87, 100, 128, 246] [54577216111]) .size) (.composite (.composite (.prime (.palette 4 7 [77, 82, 91, 107, 163] [1113509629]) .ratio))))))))))) .size) (.composite (.composite (.prime (.exponent 5 (.palette 4 7 [70, 78, 91, 114, 168, 478] []) .size) (.composite (.prime (.exponent 5 (.prime (.exponent 6 (.palette 4 7 [76, 86, 101, 133, 290] []) .size) (.composite (.prime (.palette 4 7 [75, 81, 91, 111, 186] [2620504841]) .ratio))) .size) (.prime (.exponent 5 (.palette 4 7 [68, 74, 80, 89, 109, 177] []) .size) .ratio)))))))))))) (.exponent 4 (.composite (.prime (.exponent 5 (.palette 4 7 [46, 51, 58, 68, 87, 179] [10534511395]) .size) (.composite (.composite (.prime (.exponent 5 (.palette 4 7 [45, 48, 51, 56, 64, 87] [11396072617]) .size) .size))))) .size)) (.composite (.prime (.exponent 4 (.composite (.composite (.prime (.exponent 5 (.prime (.exponent 6 (.palette 4 7 [84, 103, 140, 254, 1375] [55782405449]) .size) (.composite (.composite (.prime (.exponent 6 (.palette 4 7 [81, 96, 126, 206, 804] [36351471947]) .size) (.composite (.prime (.exponent 6 (.palette 4 7 [79, 92, 116, 172, 504] [23545948159]) .size) (.prime (.exponent 6 (.palette 4 7 [78, 89, 106, 143, 339] []) .size) (.composite (.prime (.exponent 6 (.palette 4 7 [77, 85, 96, 120, 217] [10788541657]) .size) .ratio))))))))) .size) (.prime (.exponent 5 (.composite (.composite (.prime (.exponent 6 (.palette 4 7 [80, 94, 123, 199, 752] [92835957409]) .size) (.composite (.prime (.exponent 6 (.palette 4 7 [78, 91, 113, 166, 471] [74504696765]) .size) (.prime (.palette 4 7 [77, 88, 104, 139, 317] [584537167]) (.composite (.prime (.palette 4 7 [76, 83, 94, 116, 203] [534789323]) .ratio)))))))) .size) (.composite (.composite (.prime (.exponent 5 (.composite (.prime (.exponent 6 (.palette 4 7 [75, 87, 107, 152, 395] [8119843175]) .size) (.prime (.exponent 6 (.palette 4 7 [75, 84, 98, 127, 265] []) .size) .ratio))) .size) (.composite (.prime (.exponent 5 (.prime (.exponent 6 (.palette 4 7 [73, 82, 95, 120, 239] []) .size) .ratio) .size) .ratio))))))))) (.exponent 4 (.composite (.composite (.prime (.exponent 5 (.palette 4 7 [42, 44, 47, 49, 53, 59] [51278378113]) .size) .size))) .size)) (.composite (.composite (.prime (.exponent 4 (.prime (.exponent 5 (.composite (.composite (.prime (.palette 4 7 [76, 89, 114, 177, 596] [2727695011]) (.composite (.prime (.palette 4 7 [74, 86, 105, 148, 374] [2386301687]) (.prime (.exponent 6 (.palette 4 7 [74, 83, 96, 123, 251] []) .size) .ratio)))))) .size) (.composite (.composite (.prime (.exponent 5 (.composite (.prime (.palette 4 7 [72, 82, 99, 136, 313] [2067108341]) .ratio)) .size) .ratio)))) .size) (.prime (.exponent 4 (.composite (.composite (.prime (.exponent 5 (.composite (.prime (.palette 4 7 [71, 81, 97, 131, 293] [2115027871]) .ratio)) .size) .ratio))) .size) .ratio))))))) (.exponent 3 (.prime (.exponent 4 (.composite (.prime (.exponent 5 (.composite (.composite (.prime (.palette 4 7 [52, 60, 70, 92, 200] [25775159773]) (.prime (.palette 4 7 [51, 56, 62, 76, 123] [18169093847]) (.composite (.composite (.prime (.palette 4 7 [50, 52, 56, 61, 72] [8109328661]) .size))))))) .size) (.composite (.composite (.prime (.exponent 5 (.palette 4 7 [45, 49, 53, 58, 67, 97] [13795827419]) .size) .size))))) .size) (.composite (.prime (.exponent 4 (.composite (.composite (.prime (.exponent 5 (.palette 4 7 [44, 47, 50, 54, 61, 80] [2814050407]) .size) .size))) .size) .size))) .size)) _ (by decide) (by decide) (by decide)

theorem node3935 : (⟨[⟨3,1,true⟩,⟨11,3,true⟩,⟨13,1,true⟩],15,9⟩ : Box).ClosedBelow (10^21) :=
  sound (cuts := [(⟨[⟨3,1,true⟩,⟨11,3,true⟩,⟨13,1,true⟩,⟨17,1,true⟩],19,8⟩ : Box),(⟨[⟨3,1,true⟩,⟨11,3,true⟩,⟨13,1,true⟩],19,9⟩ : Box)]) (List.forall_mem_cons.mpr ⟨node3932,(List.forall_mem_cons.mpr ⟨node3933,(by simp)⟩)⟩) (.composite (.prime (.exponent 3 (.cut 0) (.exponent 3 (.prime (.exponent 4 (.composite (.prime (.exponent 5 (.composite (.composite (.prime (.exponent 6 (.palette 4 7 [87, 114, 166, 334, 2601] [12768927289]) (.palette 4 7 [44, 49, 54, 62, 89] [1481787341])) (.prime (.exponent 6 (.palette 4 7 [86, 107, 148, 274, 1604] [45200797931]) .size) (.composite (.composite (.prime (.exponent 6 (.palette 4 7 [83, 100, 132, 223, 938] []) .size) (.composite (.prime (.exponent 6 (.palette 4 7 [82, 96, 122, 186, 588] [78572028781]) .size) (.prime (.exponent 6 (.palette 4 7 [81, 93, 112, 155, 395] []) .size) (.composite (.prime (.exponent 6 (.palette 4 7 [79, 88, 101, 130, 253] [71626109083]) .size) (.composite (.composite (.prime (.exponent 6 (.palette 4 7 [77, 83, 92, 109, 168] [32744721217]) .size) (.composite (.composite (.prime (.exponent 6 (.palette 4 7 [76, 80, 85, 94, 122] [98420710159]) .size) (.prime (.palette 4 7 [75, 78, 80, 84, 91] []) .size))))))))))))))))))) (.exponent 5 (.palette 4 7 [43, 46, 52, 58, 69, 113] [35067960147]) .size)) (.composite (.composite (.prime (.exponent 5 (.prime (.exponent 6 (.palette 4 7 [82, 101, 137, 244, 1272] [45847111937]) .size) (.composite (.composite (.prime (.exponent 6 (.palette 4 7 [79, 94, 122, 198, 744] []) .size) (.composite (.prime (.exponent 6 (.palette 4 7 [78, 91, 113, 165, 466] [17844572167]) .size) (.prime (.exponent 6 (.palette 4 7 [77, 87, 104, 138, 313] []) .size) (.composite (.prime (.exponent 6 (.palette 4 7 [76, 83, 93, 116, 201] [26812304401]) .size) (.composite (.composite (.prime (.palette 4 7 [74, 78, 85, 97, 133] [2501946499]) .ratio)))))))))))) .size) (.prime (.exponent 5 (.composite (.composite (.prime (.exponent 6 (.palette 4 7 [78, 92, 120, 192, 696] []) .size) (.composite (.prime (.exponent 6 (.palette 4 7 [77, 89, 110, 160, 436] [18284645333]) .size) (.prime (.exponent 6 (.palette 4 7 [76, 86, 101, 133, 293] []) .size) (.composite (.prime (.exponent 6 (.palette 4 7 [75, 82, 91, 112, 188] [68730548339]) .size) (.composite (.composite (.prime (.exponent 6 (.palette 4 7 [73, 77, 84, 94, 124] [4419010121]) .size) .ratio))))))))))) .size) (.composite (.composite (.prime (.exponent 5 (.palette 4 7 [67, 74, 85, 104, 146, 365] []) .size) (.composite (.prime (.exponent 5 (.prime (.exponent 6 (.palette 4 7 [72, 80, 92, 116, 221] []) .size) (.composite (.prime (.palette 4 7 [71, 76, 83, 97, 142] [2463701029]) .ratio))) .size) (.prime (.exponent 5 (.palette 4 7 [65, 70, 75, 82, 95, 135] []) .size) .ratio)))))))))))) (.exponent 4 (.composite (.prime (.exponent 5 (.palette 4 7 [44, 48, 54, 62, 76, 136] [34161668951]) .size) (.composite (.composite (.prime (.exponent 5 (.palette 4 7 [43, 45, 48, 51, 56, 66] [39659187653]) .size) .size))))) .size)) (.composite (.prime (.exponent 4 (.composite (.composite (.prime (.exponent 5 (.prime (.exponent 6 (.palette 4 7 [79, 96, 128, 222, 1051] [14061555301]) .size) (.composite (.composite (.prime (.palette 4 7 [76, 90, 115, 180, 615] [108288223]) (.composite (.prime (.palette 4 7 [75, 86, 106, 150, 385] [2528689091]) (.prime (.palette 4 7 [74, 83, 97, 125, 259] [2832511537]) (.composite (.prime (.palette 4 7 [73, 79, 87, 105, 166] [2977015733]) .ratio))))))))) .size) (.prime (.exponent 5 (.composite (.composite (.prime (.exponent 6 (.palette 4 7 [75, 88, 112, 174, 575] [46198080605]) .size) (.composite (.prime (.palette 4 7 [74, 85, 104, 145, 360] [2638348297]) (.prime (.exponent 6 (.palette 4 7 [73, 82, 95, 121, 242] []) .size) (.composite (.prime (.palette 4 7 [72, 78, 86, 102, 155] [2849902687]) .ratio)))))))) .size) (.composite (.composite (.prime (.exponent 5 (.composite (.prime (.palette 4 7 [71, 81, 98, 133, 302] [2738378635]) (.prime (.exponent 6 (.palette 4 7 [71, 78, 90, 111, 203] []) .size) .ratio))) .size) (.composite (.prime (.exponent 5 (.prime (.palette 4 7 [69, 76, 87, 105, 183] [3447329989]) .ratio) .size) .ratio))))))))) .size) (.composite (.composite (.prime (.exponent 4 (.prime (.exponent 5 (.composite (.composite (.prime (.palette 4 7 [72, 83, 104, 155, 456] [2645966039]) (.composite (.prime (.palette 4 7 [71, 80, 96, 129, 286] [3370031323]) (.prime (.palette 4 7 [70, 77, 88, 108, 192] [3400590521]) .ratio)))))) .size) (.composite (.composite (.prime (.exponent 5 (.composite (.prime (.palette 4 7 [68, 77, 90, 118, 239] [3952747489]) .ratio)) .size) .ratio)))) .size) (.prime (.exponent 4 (.composite (.composite (.prime (.exponent 5 (.composite (.prime (.palette 4 7 [67, 75, 88, 115, 224] [2401929443]) .ratio)) .size) .ratio))) .size) .ratio))))))) (.exponent 3 (.prime (.exponent 4 (.composite (.prime (.exponent 5 (.palette 4 7 [45, 49, 56, 64, 81, 153] [20370233893]) .size) (.composite (.composite (.prime (.palette 4 7 [43, 47, 49, 53, 59, 74] []) .size))))) .size) (.composite (.prime (.exponent 4 (.composite (.composite (.prime (.palette 4 7 [42, 45, 47, 50, 53, 61] []) .size))) .size) .size))) .size))) (.cut 1))) _ (by decide) (by decide) (by decide)

theorem node3936 : (⟨[⟨3,1,true⟩,⟨11,4,true⟩,⟨13,1,true⟩,⟨17,1,false⟩],19,8⟩ : Box).ClosedBelow (10^21) :=
  sound (cuts := []) (by simp) (.exponent 3 (.prime (.exponent 4 (.composite (.prime (.exponent 5 (.composite (.composite (.prime (.exponent 6 (.palette 4 7 [95, 127, 192, 415, 4019] [16330495483]) (.palette 4 7 [48, 54, 62, 77, 138] [518337527])) (.prime (.exponent 6 (.palette 4 7 [94, 119, 171, 341, 2480] [10584811697]) (.palette 4 7 [47, 50, 54, 61, 80] [886064687])) (.composite (.composite (.prime (.exponent 6 (.palette 4 7 [91, 111, 153, 277, 1450] []) .size) (.composite (.prime (.exponent 6 (.palette 4 7 [89, 107, 141, 231, 909] [45190522327]) .size) (.prime (.exponent 6 (.palette 4 7 [88, 103, 130, 193, 611] []) .size) (.composite (.prime (.exponent 6 (.palette 4 7 [87, 98, 117, 162, 392] [51192780481]) .size) (.composite (.composite (.prime (.exponent 6 (.palette 4 7 [85, 93, 107, 135, 259] [8641507219]) .size) (.composite (.composite (.prime (.exponent 6 (.palette 4 7 [83, 89, 99, 117, 188] [41044833373]) .size) .ratio)))))))))))))))))) (.exponent 5 (.palette 4 7 [46, 51, 58, 67, 86, 174] [187746409]) .size)) (.composite (.composite (.prime (.exponent 5 (.prime (.exponent 6 (.composite (.composite (.prime (.palette 4 7 [112, 158, 304, 1967] [4313034647]) (.composite (.prime (.palette 4 7 [110, 150, 269, 1373] [3892250779]) (.prime (.palette 4 7 [108, 143, 237, 954] [21832711673]) (.composite (.prime (.palette 4 7 [106, 134, 202, 672] [47606676637]) (.composite (.composite (.prime (.palette 4 7 [103, 124, 177, 471] [28495052263]) (.composite (.composite (.prime (.palette 4 7 [100, 118, 158, 352] [46728757321]) (.prime (.palette 4 7 [99, 113, 144, 284] [17945105999]) (.composite (.composite (.prime (.palette 4 7 [97, 108, 131, 219] [14787386417]) (.composite (.prime (.palette 4 7 [96, 105, 121, 177] [16149292309]) .ratio)))))))))))))))))))) (.palette 4 7 [45, 47, 50, 54, 63] [120561869])) (.composite (.composite (.prime (.exponent 6 (.palette 4 7 [87, 105, 142, 246, 1150] []) .size) (.composite (.prime (.exponent 6 (.palette 4 7 [85, 101, 131, 206, 721] [65464718149]) .size) (.prime (.exponent 6 (.palette 4 7 [84, 98, 120, 172, 484] []) .size) (.composite (.prime (.exponent 6 (.palette 4 7 [83, 93, 108, 144, 311] [21254911747]) .size) (.composite (.composite (.prime (.exponent 6 (.palette 4 7 [81, 87, 99, 120, 206] [26199868153]) .size) .ratio)))))))))))) (.exponent 5 (.palette 4 7 [43, 46, 48, 51, 56, 67] []) .size)) (.prime (.exponent 5 (.composite (.composite (.prime (.exponent 6 (.palette 4 7 [86, 103, 138, 238, 1076] []) .size) (.composite (.prime (.exponent 6 (.palette 4 7 [84, 99, 128, 199, 675] [50537326991]) .size) (.prime (.exponent 6 (.palette 4 7 [83, 96, 117, 166, 453] []) .size) (.composite (.prime (.exponent 6 (.palette 4 7 [82, 91, 105, 139, 291] [29938134473]) .size) .ratio)))))))) .size) (.composite (.composite (.prime (.exponent 5 (.palette 4 7 [72, 81, 95, 120, 182, 565] []) .size) (.composite (.prime (.exponent 5 (.prime (.exponent 6 (.palette 4 7 [78, 89, 107, 144, 343] []) .size) .ratio) .size) .ratio))))))))))) (.exponent 4 (.composite (.prime (.exponent 5 (.composite (.composite (.prime (.palette 4 7 [53, 60, 71, 95, 211] [13747459897]) (.palette 4 7 [48, 52, 57, 64, 78, 130] [2830382453])))) .size) (.composite (.composite (.prime (.exponent 5 (.palette 4 7 [46, 50, 54, 59, 69, 103] [19307111711]) .size) .size))))) .size)) (.composite (.prime (.exponent 4 (.composite (.composite (.prime (.exponent 5 (.prime (.exponent 6 (.palette 4 7 [86, 107, 148, 276, 1625] [44194338367]) .size) (.composite (.composite (.prime (.exponent 6 (.palette 4 7 [83, 100, 133, 224, 950] [29761948621]) .size) (.composite (.prime (.exponent 6 (.palette 4 7 [82, 96, 123, 187, 596] [10798720697]) .size) (.prime (.exponent 6 (.palette 4 7 [81, 93, 112, 156, 400] []) .size) (.composite (.prime (.exponent 6 (.palette 4 7 [80, 88, 101, 131, 257] [63634278191]) .size) .ratio))))))))) (.exponent 5 (.palette 4 7 [41, 44, 46, 48, 51, 56] []) .size)) (.prime (.exponent 5 (.composite (.composite (.prime (.exponent 6 (.palette 4 7 [82, 98, 130, 217, 889] [50925296039]) .size) (.composite (.prime (.exponent 6 (.palette 4 7 [81, 95, 120, 181, 557] [69574440043]) .size) (.prime (.exponent 6 (.palette 4 7 [80, 91, 110, 151, 374] []) .size) .ratio)))))) .size) (.composite (.composite (.prime (.exponent 5 (.composite (.prime (.exponent 6 (.palette 4 7 [78, 91, 113, 166, 467] [9495807889]) .size) (.prime (.exponent 6 (.palette 4 7 [77, 87, 104, 138, 314] []) .size) .ratio))) .size) (.composite (.prime (.exponent 5 (.prime (.exponent 6 .ratio .size) .ratio) .size) .ratio))))))))) (.exponent 4 (.composite (.composite (.prime (.exponent 5 (.palette 4 7 [43, 46, 49, 52, 57, 70] [25919884199]) .size) .size))) .size)) (.composite (.composite (.prime (.exponent 4 (.prime (.exponent 5 (.composite (.composite (.prime (.exponent 6 (.palette 4 7 [79, 93, 120, 193, 705] [40389027893]) .size) (.composite (.prime (.exponent 6 (.palette 4 7 [77, 89, 111, 161, 442] [16809648001]) .size) .ratio))))) .size) (.composite (.composite (.prime (.exponent 5 (.composite (.prime (.exponent 6 (.palette 4 7 [74, 85, 105, 147, 370] [80791678963]) .size) .ratio)) .size) .ratio)))) .size) (.prime (.exponent 4 (.composite (.composite (.prime (.exponent 5 (.composite (.prime (.exponent 6 (.palette 4 7 [73, 84, 102, 143, 346] [83937121817]) .size) .ratio)) .size) .ratio))) .size) .ratio))))))) (.exponent 3 (.prime (.exponent 4 (.composite (.prime (.exponent 5 (.palette 4 7 [49, 54, 62, 74, 100, 236] [16067679871]) .size) (.composite (.composite (.prime (.exponent 5 (.palette 4 7 [47, 51, 55, 61, 73, 115] [24009368477]) .size) (.prime (.exponent 5 (.palette 4 7 [46, 48, 51, 54, 57, 63] [26362073981, 79086221943, 43209678705, 24180740191, 76904888153, 57875949639, 30121675965]) .size) .size)))))) .size) (.composite (.prime (.exponent 4 (.composite (.composite (.prime (.exponent 5 (.palette 4 7 [45, 49, 53, 57, 67, 95] [31149675281]) .size) .size))) .size) .size))) .size)) _ (by decide) (by decide) (by decide)

theorem node3937 : (⟨[⟨3,1,true⟩,⟨11,3,true⟩],13,10⟩ : Box).ClosedBelow (10^21) :=
  sound (cuts := [(⟨[⟨3,1,true⟩,⟨11,3,true⟩,⟨13,1,true⟩],15,9⟩ : Box),(⟨[⟨3,1,true⟩,⟨11,3,true⟩,⟨13,2,true⟩,⟨17,1,false⟩],19,8⟩ : Box)]) (List.forall_mem_cons.mpr ⟨node3935,(List.forall_mem_cons.mpr ⟨node3934,(by simp)⟩)⟩) (.prime (.exponent 2 (.cut 0) (.exponent 2 (.composite (.prime (.cut 1) (.prime (.exponent 3 (.composite (.prime (.exponent 4 (.composite (.composite (.prime (.exponent 5 (.prime (.exponent 6 (.palette 4 7 [82, 100, 135, 240, 1230] [52076430307, 73926724521, 18573062791, 67372261675]) .size) (.composite (.composite (.prime (.exponent 6 (.palette 4 7 [79, 93, 121, 195, 719] []) .size) (.composite (.prime (.exponent 6 (.palette 4 7 [77, 90, 112, 163, 451] [46651613237, 31932721311, 66360380081, 86069146925]) .size) (.prime (.exponent 6 (.palette 4 7 [77, 87, 102, 136, 303] []) .size) (.composite (.prime (.exponent 6 (.palette 4 7 [75, 82, 92, 114, 194] [54486145811, 40004587833, 91050647543, 4161299675]) .size) .ratio))))))))) .size) (.prime (.exponent 5 (.composite (.composite (.prime (.exponent 6 (.palette 4 7 [78, 92, 118, 188, 673] []) .size) (.composite (.prime (.exponent 6 (.palette 4 7 [76, 88, 109, 157, 422] [49681778143, 33821741469, 69745151059, 89808523975]) .size) (.prime (.exponent 6 (.palette 4 7 [76, 85, 100, 131, 283] []) .size) .ratio)))))) .size) (.composite (.composite (.prime (.exponent 5 (.palette 4 7 [67, 74, 84, 103, 144, 353] []) .size) (.composite (.prime (.exponent 5 (.prime (.exponent 6 .ratio .size) .ratio) .size) .ratio))))))))) (.exponent 4 (.composite (.composite (.prime (.palette 4 7 [41, 43, 45, 47, 50, 53] [1174131659, 1546990497, 1435880207, 1697628755]) .size))) .size)) (.composite (.composite (.prime (.exponent 4 (.prime (.exponent 5 (.composite (.composite (.prime (.exponent 6 (.palette 4 7 [74, 86, 109, 168, 533] []) .size) (.composite (.prime (.exponent 6 (.palette 4 7 [73, 83, 101, 140, 334] [101981120221, 17884378263, 29489142073, 101026655125]) .size) .ratio))))) .size) (.composite (.composite (.prime (.exponent 5 (.palette 4 7 [64, 70, 80, 95, 128, 280] []) .size) .ratio)))) .size) (.prime (.exponent 4 (.composite (.composite (.prime (.exponent 5 (.palette 4 7 [63, 69, 78, 93, 124, 262] []) .size) .ratio))) .size) .ratio)))))) (.exponent 3 (.composite (.prime (.exponent 4 (.composite (.composite (.prime (.exponent 5 (.palette 4 7 [42, 45, 48, 50, 55, 64] [31855932463, 46572050829, 22161149539, 12466366615]) .size) .size))) .size) .size)) .size)) (.composite (.prime (.exponent 3 (.composite (.composite (.prime (.exponent 4 (.prime (.exponent 5 (.composite (.composite (.prime (.exponent 6 (.palette 5 7 [72, 82, 103, 152, 441] [107265002149, 9045254127]) .size) .ratio))) .size) .ratio) .size) .ratio))) .size) .ratio))))) (.exponent 2 (.composite (.prime (.palette 4 7 [40, 44, 49, 55, 64, 77, 106, 261] []) (.prime (.exponent 3 (.composite (.prime (.exponent 4 (.composite (.composite (.prime (.exponent 5 (.prime (.palette 4 7 [49, 52, 57, 66, 94] [1333381039, 4000143117, 17333953507, 33334525975]) .size) .size) .size))) .size) .size)) .size) .size))) .size))) (.composite (.prime (.exponent 2 (.prime (.exponent 3 (.composite (.prime (.exponent 4 (.composite (.composite (.prime (.exponent 5 (.prime (.exponent 6 (.composite (.composite (.prime (.palette 5 7 [178, 291, 758, 12230] [6722419727]) (.composite (.prime (.palette 5 7 [173, 277, 672, 8538] [5671679539]) (.prime (.palette 5 7 [171, 264, 591, 5933] [3336980993]) .ratio)))))) (.exponent 6 (.palette 5 7 [65, 75, 92, 136, 394] [166559885429]) .size)) (.composite (.composite (.prime (.exponent 6 (.palette 5 7 [125, 166, 261, 615, 7153] []) (.exponent 6 (.palette 5 7 [61, 67, 78, 101, 193] [2261520701]) .size)) .ratio)))) (.exponent 5 (.prime (.palette 5 7 [66, 76, 94, 140, 421] [3453906151]) (.composite (.composite (.prime (.palette 5 7 [64, 71, 85, 114, 246] [3489339973]) .ratio)))) .size)) (.prime (.exponent 5 (.composite (.composite (.prime (.exponent 6 (.palette 5 7 [124, 163, 255, 595, 6692] []) (.exponent 6 (.palette 5 7 [60, 66, 76, 97, 180] [103922606839]) .size)) .ratio))) (.exponent 5 (.composite (.composite (.prime (.palette 5 7 [62, 69, 81, 106, 215] [5169078253]) .ratio))) .size)) .ratio)))) (.exponent 4 (.composite (.composite (.prime (.exponent 5 (.prime (.palette 5 7 [69, 81, 102, 158, 531] [3506803213]) (.composite (.composite (.prime (.palette 5 7 [67, 75, 91, 128, 311] [4671096919]) .ratio)))) .size) (.prime (.exponent 5 (.composite (.composite (.prime (.exponent 6 (.palette 5 7 [66, 74, 89, 124, 290] []) .size) .ratio))) .size) .ratio)))) .size)) .ratio)) (.exponent 3 (.composite (.prime (.exponent 4 (.composite (.composite (.prime (.exponent 5 (.prime (.palette 5 7 [72, 85, 109, 173, 643] [2816077961]) (.composite (.composite (.prime (.palette 5 7 [69, 79, 97, 141, 376] [3401417483]) .ratio)))) .size) (.prime (.exponent 5 (.composite (.composite (.prime (.palette 5 7 [68, 78, 95, 136, 352] [1668829153]) .ratio))) .size) .ratio)))) .size) (.composite (.composite (.prime (.exponent 4 (.prime (.exponent 5 .ratio .size) .ratio) .size) .ratio))))) .size)) .ratio) (.exponent 2 (.prime (.exponent 3 (.composite (.prime (.exponent 4 (.composite (.composite (.prime (.exponent 5 (.prime (.exponent 6 (.composite (.composite (.prime (.palette 5 7 [87, 113, 183, 719] [70925376031]) (.composite (.prime (.palette 5 7 [85, 107, 163, 502] [101049112067]) (.prime (.palette 5 7 [84, 102, 143, 349] [134880434929]) .ratio)))))) .size) (.composite (.composite (.prime (.palette 5 7 [71, 81, 101, 149, 420] [2503949761]) (.composite (.prime (.palette 5 7 [69, 78, 93, 124, 263] [49693277]) .ratio)))))) .size) (.prime (.exponent 5 (.composite (.composite (.prime (.palette 5 7 [70, 80, 99, 144, 393] [4188910979]) .ratio))) .size) .ratio)))) .size) (.composite (.composite (.prime (.exponent 4 (.prime (.exponent 5 (.composite (.composite (.prime (.palette 5 7 [67, 76, 91, 128, 312] [3203213513, 5163691391]) .ratio))) .size) .ratio) .size) .ratio))))) .size) .ratio) .size)) .ratio))) _ (by decide) (by decide) (by decide)

theorem node3938 : (⟨[⟨3,1,true⟩,⟨11,3,false⟩],13,10⟩ : Box).ClosedBelow (10^21) :=
  sound (cuts := [(⟨[⟨3,1,true⟩,⟨11,3,true⟩],13,10⟩ : Box),(⟨[⟨3,1,true⟩,⟨11,4,true⟩,⟨13,1,true⟩,⟨17,1,false⟩],19,8⟩ : Box)]) (List.forall_mem_cons.mpr ⟨node3937,(List.forall_mem_cons.mpr ⟨node3936,(by simp)⟩)⟩) (.exponent 1 (.cut 0) (.exponent 1 (.prime (.exponent 2 (.composite (.prime (.cut 1) (.prime (.exponent 3 (.composite (.prime (.exponent 4 (.composite (.composite (.prime (.exponent 5 (.prime (.exponent 6 (.palette 5 7 [85, 104, 143, 261, 1454] [59227969781, 39155141343]) .size) (.composite (.composite (.prime (.exponent 6 (.palette 5 7 [82, 97, 128, 212, 850] []) .size) (.composite (.prime (.exponent 6 (.palette 5 7 [80, 94, 118, 177, 533] [3920360371, 11761081113]) .size) (.prime (.exponent 6 (.palette 5 7 [79, 90, 108, 147, 358] []) .size) .ratio))))))) .size) (.prime (.exponent 5 (.composite (.composite (.prime (.exponent 6 (.palette 5 7 [81, 96, 125, 205, 795] []) .size) (.composite (.prime (.exponent 6 (.palette 5 7 [79, 92, 115, 171, 498] [50001955289, 53035728267]) .size) (.prime (.exponent 6 (.palette 5 7 [78, 89, 106, 143, 335] []) .size) .ratio)))))) .size) (.composite (.composite (.prime (.exponent 5 (.palette 5 7 [69, 76, 88, 109, 157, 418] []) .size) .ratio))))))) (.exponent 4 (.composite (.composite (.prime (.exponent 5 (.palette 5 7 [42, 45, 47, 50, 54, 63] [1141933357, 3425800071]) .size) .size))) .size)) (.composite (.composite (.prime (.exponent 4 (.prime (.exponent 5 (.composite (.composite (.prime (.exponent 6 (.palette 5 7 [77, 90, 116, 182, 630] []) .size) (.composite (.prime (.exponent 6 (.palette 5 7 [75, 87, 107, 152, 395] [48852167243, 25343829729]) .size) .ratio))))) .size) .ratio) .size) .ratio))))) (.exponent 3 (.composite (.prime (.exponent 4 (.composite (.composite (.prime (.exponent 5 (.palette 4 7 [44, 47, 50, 53, 59, 76] [35783840969, 24883615707, 11616442997, 28682998625]) .size) .size))) .size) .size)) .size)) (.composite (.prime (.exponent 3 (.composite (.composite (.prime (.exponent 4 (.prime (.exponent 5 (.composite (.composite (.prime (.exponent 6 (.palette 5 7 [74, 86, 109, 166, 521] [29852759747, 89558279241]) .size) .ratio))) .size) .ratio) .size) .ratio))) .size) .ratio))))) (.exponent 2 (.composite (.prime (.exponent 3 (.prime (.exponent 4 (.composite (.prime (.exponent 5 (.composite (.composite (.prime (.palette 4 7 [57, 67, 81, 115, 309] [2240925991]) (.prime (.palette 4 7 [56, 63, 72, 94, 190] [14143804469]) (.composite (.composite (.prime (.palette 4 7 [54, 58, 65, 76, 111] [15520692047]) (.palette 4 7 [51, 53, 56, 60, 64, 69] [14058978539])))))))) .size) (.composite (.composite (.prime (.exponent 5 (.prime (.palette 4 7 [54, 59, 67, 84, 151] [3168554303]) (.composite (.composite (.prime (.palette 4 7 [52, 55, 60, 68, 88] [16992537389]) .size)))) .size) (.prime (.exponent 5 (.palette 4 7 [48, 51, 54, 59, 66, 82] [8422945987]) .size) .size)))))) .size) (.composite (.prime (.exponent 4 (.composite (.composite (.prime (.exponent 5 (.prime (.palette 4 7 [52, 56, 63, 76, 125] [14242342459]) (.palette 4 7 [47, 50, 52, 56, 62, 73] [8625677029])) .size) (.prime (.exponent 5 (.composite (.composite (.prime (.palette 4 7 [49, 52, 55, 60, 68] [4693700483]) .size))) .size) .size)))) .size) .size))) .size) (.prime (.exponent 3 (.composite (.prime (.exponent 4 (.composite (.composite (.prime (.exponent 5 (.palette 5 7 [46, 50, 55, 60, 72, 111] [26778436247, 23748780741]) .size) (.prime (.palette 5 7 [46, 48, 50, 53, 56, 61] [895040773, 798904719]) .size)))) .size) .size)) .size) .size))) .size)) (.composite (.prime (.exponent 2 (.prime (.exponent 3 (.composite (.prime (.exponent 4 (.composite (.composite (.prime (.exponent 5 (.prime (.exponent 6 (.palette 5 7 [80, 97, 130, 228, 1111] [71484391009]) .size) (.composite (.composite (.prime (.exponent 6 (.palette 5 7 [77, 91, 117, 185, 650] []) .size) .ratio)))) .size) (.prime (.exponent 5 (.composite (.composite (.prime (.exponent 6 (.palette 5 7 [76, 89, 114, 179, 608] []) .size) .ratio))) .size) .ratio)))) .size) .ratio)) (.exponent 3 (.composite (.prime (.exponent 4 (.composite (.composite (.prime (.exponent 5 (.prime (.palette 5 7 [44, 46, 49, 52, 58] [37802135611]) .size) .size) .size))) .size) .size)) .size)) .ratio) (.exponent 2 (.prime (.exponent 3 (.composite (.prime (.exponent 4 (.composite (.composite (.prime (.exponent 5 (.palette 5 7 [42, 45, 48, 50, 55, 65] [328561487]) .size) .size))) .size) .size)) .size) .size) .size)) .ratio))) (.exponent 1 (.prime (.exponent 2 (.composite (.prime (.exponent 3 (.prime (.palette 4 7 [46, 52, 59, 69, 86, 125, 365] []) (.composite (.prime (.exponent 4 (.composite (.composite (.prime (.exponent 5 (.palette 4 7 [49, 53, 59, 66, 83, 147] [15867012227]) .size) (.prime (.exponent 5 (.palette 4 7 [48, 51, 54, 58, 65, 80] [22216681033]) .size) .size)))) .size) (.composite (.composite (.prime (.exponent 4 (.prime (.exponent 5 (.palette 4 7 [46, 48, 51, 54, 58, 64] [12693967771]) .size) .size) .size) .size)))))) .size) (.prime (.exponent 3 (.composite (.prime (.palette 5 7 [44, 48, 52, 57, 64, 78, 132] []) .size)) .size) .size))) .size) (.composite (.prime (.exponent 2 (.prime (.exponent 3 (.composite (.prime (.palette 5 7 [43, 46, 49, 53, 58, 68, 101] []) .size)) .size) .size) .size) .size))) .size))) _ (by decide) (by decide) (by decide)

theorem node3940 (cut3922 : (⟨[⟨3,1,true⟩,⟨11,1,true⟩,⟨13,1,false⟩],15,9⟩ : Box).ClosedBelow (10^21)) : (⟨[⟨3,1,true⟩,⟨11,1,false⟩],13,10⟩ : Box).ClosedBelow (10^21) :=
  sound (cuts := [(⟨[⟨3,1,true⟩,⟨11,1,true⟩,⟨13,1,false⟩],15,9⟩ : Box),(⟨[⟨3,1,true⟩,⟨11,1,true⟩,⟨17,1,true⟩,⟨19,2,false⟩],21,8⟩ : Box),(⟨[⟨3,1,true⟩,⟨11,1,true⟩,⟨17,2,false⟩],19,9⟩ : Box),(⟨[⟨3,1,true⟩,⟨11,2,true⟩,⟨13,1,false⟩],15,9⟩ : Box),(⟨[⟨3,1,true⟩,⟨11,3,false⟩],13,10⟩ : Box)]) (List.forall_mem_cons.mpr ⟨cut3922,(List.forall_mem_cons.mpr ⟨node3920,(List.forall_mem_cons.mpr ⟨node3921,(List.forall_mem_cons.mpr ⟨node3929,(List.forall_mem_cons.mpr ⟨node3938,(by simp)⟩)⟩)⟩)⟩)⟩) (.exponent 1 (.prime (.cut 0) (.composite (.prime (.exponent 2 (.prime (.exponent 3 (.composite (.prime (.exponent 4 (.composite (.composite (.prime (.exponent 5 (.prime (.exponent 6 (.composite (.composite (.prime (.exponent 7 (.palette 5 7 [591, 1440, 8340, 1479940] []) (.exponent 7 (.palette 5 7 [239, 432, 1371, 39998] [60590302091]) (.exponent 7 (.palette 5 7 [97, 129, 225, 1081] []) .size))) (.composite (.prime (.exponent 7 (.prime (.exponent 8 (.palette 5 7 [1370, 7399, 1033165] []) (.palette 5 7 [391, 1128, 24027] [2323487731])) .ratio) (.exponent 7 (.palette 5 7 [227, 397, 1155, 25199] [70895543459]) (.exponent 7 (.palette 5 7 [90, 115, 180, 614] []) .size))) .ratio))))) (.exponent 6 (.composite (.composite (.prime (.exponent 7 (.palette 5 7 [250, 458, 1497, 47740] []) (.palette 5 7 [101, 137, 246, 1290] [1250973461])) (.composite (.prime (.exponent 7 (.palette 5 7 [244, 436, 1329, 33327] [51111522949]) (.palette 5 7 [96, 126, 207, 812] [1045736189])) .ratio))))) (.exponent 6 (.palette 5 7 [86, 106, 146, 269, 1540] [53279230739]) .size))) .ratio) (.exponent 5 (.prime (.exponent 6 (.composite (.composite (.prime (.exponent 7 (.palette 5 7 [255, 468, 1548, 51032] []) (.palette 5 7 [103, 140, 254, 1379] [965095879])) (.composite (.prime (.exponent 7 (.palette 5 7 [248, 446, 1374, 35626] [4689752471]) (.palette 5 7 [98, 129, 214, 868] [772217791])) .ratio))))) (.exponent 6 (.composite (.composite (.prime (.palette 5 7 [108, 149, 278, 1646] [53361934813]) (.composite (.prime (.palette 5 7 [105, 141, 246, 1149] [7329095561]) .ratio))))) (.palette 5 7 [43, 45, 47, 49, 53] [29683951]))) (.composite (.composite (.prime (.exponent 6 (.palette 5 7 [167, 237, 420, 1257, 29849] []) (.exponent 6 (.palette 5 7 [81, 96, 126, 206, 806] [81271574809]) .size)) .ratio)))) (.exponent 5 (.prime (.exponent 6 (.palette 5 7 [88, 109, 152, 287, 1759] [16096709819]) (.palette 5 7 [44, 46, 48, 51, 56] [350283749])) (.composite (.composite (.prime (.exponent 6 (.palette 5 7 [85, 102, 136, 233, 1029] []) .size) .ratio)))) (.exponent 5 (.palette 5 7 [42, 45, 47, 49, 53, 60] [47850490921]) .size)))) .ratio))) (.exponent 4 (.composite (.composite (.prime (.exponent 5 (.prime (.exponent 6 (.composite (.composite (.prime (.exponent 7 (.palette 5 7 [270, 506, 1739, 64345] []) (.palette 5 7 [109, 152, 285, 1739] [1392364717])) (.composite (.prime (.exponent 7 (.palette 5 7 [263, 481, 1542, 44920] [60139933853]) (.palette 5 7 [104, 139, 240, 1095] [422677333])) .ratio))))) (.exponent 6 (.palette 5 7 [91, 114, 161, 312, 2075] [7894231483]) (.palette 5 7 [45, 48, 51, 56, 66] [17297893]))) (.composite (.composite (.prime (.exponent 6 (.palette 5 7 [175, 251, 454, 1412, 37635] []) (.exponent 6 (.palette 5 7 [85, 102, 136, 232, 1017] [29402896627]) .size)) .ratio)))) (.exponent 5 (.prime (.exponent 6 (.palette 5 7 [92, 116, 164, 322, 2218] [17423677097]) (.palette 5 7 [46, 49, 52, 57, 71] [472558007])) (.composite (.composite (.prime (.exponent 6 (.palette 5 7 [89, 108, 147, 262, 1297] []) .size) .ratio)))) (.exponent 5 (.palette 5 7 [44, 47, 50, 53, 59, 76] [11716327843]) .size))) (.prime (.exponent 5 .ratio (.exponent 5 (.composite (.composite (.prime (.exponent 6 .ratio .size) .ratio))) .size)) .ratio)))) (.exponent 4 (.composite (.composite (.prime (.exponent 5 (.prime (.exponent 6 (.palette 5 7 [96, 123, 178, 362, 2797] [13233302051]) (.palette 5 7 [48, 52, 56, 65, 90] [781399421])) (.composite (.composite (.prime (.exponent 6 (.palette 5 7 [93, 115, 159, 294, 1636] []) .size) .ratio)))) (.exponent 5 (.palette 5 7 [45, 49, 53, 57, 67, 96] [1100592289]) .size)) (.prime (.exponent 5 .ratio .size) .ratio)))) (.exponent 4 (.composite (.composite (.prime (.exponent 5 (.palette 5 7 [47, 51, 56, 62, 75, 121] [2734953547]) .size) (.prime (.exponent 5 .ratio .size) .size)))) .size)))) .ratio)) (.cut 1)) .ratio) (.cut 2)) .ratio))) (.exponent 1 (.prime (.cut 3) (.composite (.prime (.exponent 2 (.prime (.exponent 3 (.composite (.prime (.palette 5 7 [120, 152, 210, 324, 647, 2514, 134540] []) .ratio)) (.exponent 3 (.composite (.prime (.palette 5 7 [79, 93, 116, 155, 242, 576, 7081] []) (.composite (.composite (.prime (.palette 5 7 [76, 89, 106, 134, 197, 403, 3072] []) .ratio))))) (.exponent 3 (.composite (.prime (.palette 5 7 [51, 57, 64, 74, 90, 132, 372] []) (.composite (.composite (.prime (.palette 5 7 [50, 54, 58, 64, 73, 92, 161] []) .ratio))))) .size))) .ratio) (.exponent 2 (.prime (.exponent 3 (.composite (.prime (.palette 5 7 [80, 95, 119, 160, 251, 609, 7914] []) (.composite (.composite (.prime (.exponent 4 (.palette 5 7 [77, 90, 108, 138, 204, 426, 3434] []) (.exponent 4 (.prime (.exponent 5 (.composite (.composite (.prime (.palette 5 7 [55, 59, 66, 79, 118] [38011151]) .ratio))) .size) .ratio) .size)) .ratio))))) (.exponent 3 (.composite (.prime (.palette 5 7 [52, 58, 66, 76, 94, 139, 416] []) (.composite (.composite (.prime (.palette 5 7 [51, 55, 60, 66, 76, 97, 180] []) .ratio))))) .size)) .ratio) (.exponent 2 (.prime (.exponent 3 (.composite (.prime (.palette 5 7 [53, 59, 67, 78, 97, 147, 465] []) (.composite (.composite (.prime (.palette 5 7 [51, 56, 61, 68, 79, 103, 202] []) .ratio))))) .size) .ratio) .size))) .ratio))) (.cut 4))) _ (by decide) (by decide) (by decide)
end RankTwelveCertificate

theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H4_R1_H3_R1.H1 := by
  intro cut3922
  apply (RankTwelveExport.closed_iff ([(3,1,true),(11,1,false)],13,10)).mpr
  exact RankTwelveCertificate.node3940 ((RankTwelveExport.closed_iff ([(3,1,true),(11,1,true),(13,1,false)],15,9)).mp cut3922)
