import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H4_R1_H3_R1_H2_R1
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

theorem node3905 : (⟨[⟨3,1,true⟩,⟨11,1,true⟩,⟨13,2,true⟩,⟨17,1,true⟩,⟨19,1,true⟩,⟨23,1,true⟩,⟨31,1,false⟩],33,5⟩ : Box).ClosedBelow (10^21) :=
  sound (cuts := []) (by simp) (.exponent 6 (.composite (.composite (.prime (.exponent 7 (.palette 5 7 [380, 800, 3454, 253954] []) (.exponent 7 (.palette 5 7 [154, 240, 567, 6863] [112597902631]) (.palette 5 7 [62, 72, 93, 185] [264517723]))) (.composite (.prime (.exponent 7 (.prime (.palette 5 7 [761, 3065, 177288] [15017022053]) (.composite (.prime (.palette 5 7 [739, 2761, 129210] [4696316857]) (.composite (.composite (.prime (.palette 5 7 [710, 2464, 99555] [9617553403]) (.composite (.composite (.prime (.palette 5 7 [685, 2297, 78752] [13249721461]) (.prime (.palette 5 7 [677, 2155, 65442] []) (.composite (.composite (.prime (.palette 5 7 [656, 1997, 54684] [4563103037]) (.composite (.prime (.palette 5 7 [644, 1914, 46378] [14841363409]) (.prime (.palette 5 7 [638, 1814, 39673] [16996425023]) (.composite (.composite (.prime (.palette 5 7 [621, 1701, 32540] [1933241561]) (.composite (.prime (.palette 5 7 [611, 1603, 26502] [1840073293]) (.composite (.composite (.prime (.palette 5 7 [597, 1483, 21779] [5918320591]) (.composite (.composite (.composite (.prime (.palette 5 7 [580, 1392, 18818] [5955991127]) (.composite (.prime (.palette 5 7 [572, 1351, 17060] [7739936299]) (.prime (.palette 5 7 [569, 1312, 15807] [15842171633]) (.composite (.prime (.palette 5 7 [561, 1276, 14409] [5558236837]) (.prime (.palette 5 7 [558, 1241, 12139] [4520459891]) .ratio)))))))))))))))))))))))))))))))))) (.exponent 7 (.palette 5 7 [146, 220, 478, 4324] [382418846239]) (.palette 5 7 [57, 64, 74, 105] [155867399]))) (.prime (.exponent 7 (.palette 5 7 [366, 727, 2696, 123200] []) (.exponent 7 (.palette 5 7 [143, 207, 411, 2865] [594754032391]) (.palette 5 7 [55, 59, 62, 66] [238857877]))) (.composite (.prime (.exponent 7 (.composite (.composite (.prime (.palette 5 7 [678, 2301, 86846] [12110189629]) (.composite (.composite (.prime (.palette 5 7 [654, 2145, 68699] [6597722323]) (.prime (.palette 5 7 [647, 2013, 57088] []) (.composite (.composite (.prime (.palette 5 7 [627, 1866, 47703] [880238411]) (.composite (.prime (.palette 5 7 [615, 1787, 40457] [2198873047]) (.prime (.palette 5 7 [609, 1694, 34608] [1340186009]) (.composite (.composite (.prime (.palette 5 7 [594, 1589, 28386] [5665215503]) (.composite (.prime (.palette 5 7 [584, 1497, 23119] [7030766779]) (.composite (.composite (.prime (.palette 5 7 [570, 1385, 18998] [8521492873]) (.composite (.composite (.composite (.prime (.palette 5 7 [554, 1300, 16416] [5815720001]) (.composite (.prime (.palette 5 7 [547, 1261, 14882] [12125783437]) (.prime (.palette 5 7 [543, 1226, 13789] [7929119159]) (.composite (.prime (.palette 5 7 [536, 1191, 12569] [2730108451]) .ratio)))))))))))))))))))))))))))))) (.exponent 7 (.palette 5 7 [137, 188, 335, 1847] [48113014831]) .size)) (.composite (.composite (.prime (.exponent 7 (.composite (.composite (.prime (.palette 5 7 [629, 2020, 60922] [5942455657]) (.prime (.palette 5 7 [622, 1895, 50625] []) (.composite (.composite (.prime (.palette 5 7 [603, 1757, 42303] [7516517969]) (.composite (.prime (.palette 5 7 [591, 1683, 35877] [21562037173]) (.prime (.palette 5 7 [586, 1596, 30690] [1509225371]) (.composite (.composite (.prime (.palette 5 7 [570, 1496, 25173] [17441807837]) (.composite (.prime (.palette 5 7 [561, 1410, 20501] [14757843361]) (.composite (.composite (.prime (.palette 5 7 [548, 1304, 16847] [12780577387]) (.composite (.composite (.composite (.prime (.palette 5 7 [533, 1224, 14557] [4515819539]) (.composite (.prime (.palette 5 7 [525, 1188, 13197] [12127732663]) .ratio)))))))))))))))))))))))) (.exponent 7 (.palette 5 7 [129, 167, 277, 1149] [1137846523591]) .size)) (.composite (.composite (.prime (.exponent 7 (.palette 5 7 [338, 600, 1796, 45477] [23518111421]) (.palette 5 7 [122, 154, 233, 770] [281984359])) (.prime (.palette 5 7 [336, 575, 1638, 36755] []) (.composite (.composite (.prime (.exponent 7 (.palette 5 7 [328, 547, 1497, 28380] []) (.palette 5 7 [114, 134, 182, 423] [261044311])) (.composite (.prime (.exponent 7 (.prime (.palette 5 7 [531, 1378, 22909] [10464744113]) (.composite (.composite (.prime (.palette 5 7 [517, 1293, 18791] [6349841591]) (.composite (.prime (.palette 5 7 [509, 1218, 15304] [26408955523]) .ratio)))))) (.palette 5 7 [111, 128, 163, 322] [201385279])) (.prime (.exponent 7 (.palette 5 7 [321, 513, 1275, 18276] [24131137303]) (.palette 5 7 [109, 122, 149, 250] [380466271])) (.composite (.composite (.prime (.exponent 7 (.composite (.prime (.palette 5 7 [491, 1155, 13754] [30907712027]) .ratio)) (.palette 5 7 [105, 114, 129, 174] [29838319])) .ratio)))))))))))))))))))))))) (.exponent 6 (.composite (.composite (.prime (.palette 5 7 [161, 254, 620, 8192] [12198419197]) (.composite (.prime (.palette 5 7 [157, 242, 550, 5718] [1511428649]) (.prime (.palette 5 7 [155, 231, 484, 3974] [9327903283]) (.composite (.prime (.palette 5 7 [152, 216, 413, 2801] [6396095807]) (.composite (.composite (.prime (.exponent 7 (.palette 5 7 [147, 200, 362, 1965] [113502006893]) .size) (.composite (.composite (.prime (.palette 5 7 [143, 191, 322, 1467] [4243641251]) (.prime (.palette 5 7 [142, 183, 294, 1185] []) (.composite (.composite (.prime (.palette 5 7 [139, 174, 268, 915] [11798101147]) (.composite (.prime (.palette 5 7 [137, 169, 247, 739] [8833624679]) (.prime (.palette 5 7 [136, 163, 229, 589] [676824073]) (.composite (.composite (.prime (.palette 5 7 [133, 156, 207, 443] [2215345951]) .ratio)))))))))))))))))))))))) (.exponent 6 (.palette 5 7 [60, 68, 81, 111, 264] []) .size))) _ (by decide) (by decide) (by decide)

theorem node3906 : (⟨[⟨3,1,true⟩,⟨11,1,true⟩,⟨13,2,true⟩,⟨17,1,true⟩,⟨19,1,true⟩,⟨23,1,true⟩,⟨29,1,false⟩],31,5⟩ : Box).ClosedBelow (10^21) :=
  sound (cuts := []) (by simp) (.exponent 6 (.prime (.exponent 7 (.composite (.composite (.prime .primitive (.composite (.prime .primitive (.prime .primitive (.composite (.prime (.palette 5 7 [829, 3282, 182676] [2452378453]) (.composite (.composite (.prime (.palette 5 7 [797, 2930, 140751] [7902581647]) (.composite (.composite (.prime (.palette 5 7 [769, 2731, 111340] [7510556449]) (.prime (.palette 5 7 [760, 2563, 92522] []) (.composite (.composite (.prime (.palette 5 7 [737, 2375, 77313] [2264041673]) (.composite (.prime (.palette 5 7 [723, 2275, 65569] [2307518221]) (.prime (.palette 5 7 [716, 2157, 56089] [580873667]) (.composite (.composite (.prime (.palette 5 7 [697, 2023, 46005] [4994314229]) (.composite (.prime (.palette 5 7 [686, 1906, 37468] [2266503577]) (.composite (.composite (.prime (.palette 5 7 [670, 1763, 30791] [11800819219]) (.composite (.composite (.composite (.prime (.palette 5 7 [651, 1655, 26605] [4568276603]) (.composite (.prime (.palette 5 7 [642, 1606, 24119] [6671681791]) (.prime (.palette 5 7 [638, 1560, 22349] [5481095597]) (.composite (.prime (.palette 5 7 [630, 1517, 20371] [2666016913]) (.prime (.palette 5 7 [626, 1476, 17163] [277621799]) (.composite (.prime (.palette 5 7 [619, 1367, 14280] [4781122507]) (.composite (.composite (.composite (.composite (.composite (.composite (.prime (.palette 5 7 [595, 1270, 11779] [4923368933]) (.composite (.prime (.palette 5 7 [589, 1223, 10762] [9500465161]) (.composite (.composite (.prime (.palette 5 7 [580, 1187, 9462] [9173021443]) (.prime (.palette 5 7 [578, 1138, 8584] [11050309169]) (.composite (.composite (.composite (.composite (.prime (.palette 5 7 [564, 1092, 7600] [5092891759]) (.prime (.palette 5 7 [562, 1064, 6947] [11378397341]) (.composite (.composite (.prime (.palette 5 7 [555, 1024, 6282] [1584935063]) (.composite (.composite (.prime (.palette 5 7 [548, 993, 5701] [2867538857]) (.composite (.prime (.palette 5 7 [543, 963, 5191] [7088897773]) .ratio)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (.exponent 7 (.palette 5 7 [171, 286, 755, 13276] [319179104261]) (.palette 5 7 [72, 91, 135, 428] [258538331]))) (.composite (.composite (.prime (.exponent 7 (.palette 5 7 [387, 818, 3571, 271468] []) (.exponent 7 (.palette 5 7 [157, 245, 587, 7336] [218554098509]) (.exponent 7 (.palette 5 7 [63, 73, 96, 198] []) .size))) (.composite (.prime (.exponent 7 (.prime (.palette 5 7 [778, 3169, 189515] [8725005367]) (.composite (.prime (.palette 5 7 [755, 2854, 138121] [1539555923]) (.composite (.composite (.prime (.palette 5 7 [726, 2547, 106421] [14897267177]) (.composite (.composite (.prime (.palette 5 7 [700, 2374, 84184] [4197859559]) (.prime (.palette 5 7 [692, 2228, 69955] []) (.composite (.composite (.prime (.palette 5 7 [671, 2065, 58456] [12022281343]) (.composite (.prime (.palette 5 7 [658, 1979, 49576] [10222597211]) (.prime (.palette 5 7 [652, 1876, 42409] [1864518997]) (.composite (.composite (.prime (.palette 5 7 [635, 1759, 34784] [13827484339]) (.composite (.prime (.palette 5 7 [625, 1657, 28330] [3176041007]) (.composite (.composite (.prime (.palette 5 7 [610, 1533, 23281] [11199383429]) (.composite (.composite (.composite (.prime (.palette 5 7 [593, 1439, 20116] [6989601373]) (.composite (.prime (.palette 5 7 [585, 1396, 18236] [9079769081]) (.prime (.palette 5 7 [581, 1357, 16898] [6272970427]) (.composite (.prime (.palette 5 7 [574, 1319, 15402] [11400680183]) (.prime (.palette 5 7 [571, 1283, 12977] [4319278609]) (.composite (.prime (.palette 5 7 [564, 1189, 10797] [11500541837]) (.composite (.composite (.composite (.composite (.composite (.composite (.prime (.palette 5 7 [542, 1104, 8906] [15754484803]) .ratio))))))))))))))))))))))))))))))))))))))))))) (.exponent 7 (.palette 5 7 [149, 225, 494, 4622] [293058065141]) (.palette 5 7 [58, 65, 77, 112] [169233901]))) (.prime (.exponent 7 (.palette 5 7 [372, 743, 2787, 131697] []) (.exponent 7 (.palette 5 7 [145, 212, 425, 3062] [308805531629]) (.palette 5 7 [56, 60, 64, 71] [368735303]))) (.composite (.prime (.exponent 7 (.composite (.composite (.prime (.palette 5 7 [693, 2379, 92835] [12317288831]) (.composite (.composite (.prime (.palette 5 7 [669, 2218, 73437] [2111792177]) (.prime (.palette 5 7 [662, 2081, 61025] []) (.composite (.composite (.prime (.palette 5 7 [641, 1929, 50993] [17899274329]) (.composite (.prime (.palette 5 7 [629, 1848, 43247] [16377779933]) (.prime (.palette 5 7 [623, 1752, 36995] [17176642291]) (.composite (.composite (.prime (.exponent 8 (.palette 5 7 [607, 1643, 30344] [655915867717]) (.palette 5 7 [141, 184, 384] [5305409323])) (.composite (.prime (.palette 5 7 [597, 1548, 24713] [10279226921]) (.composite (.composite (.prime (.palette 5 7 [583, 1432, 20309] [1195294787]) (.composite (.composite (.composite (.prime (.palette 5 7 [567, 1344, 17548] [15931205419]) (.composite (.prime (.palette 5 7 [559, 1304, 15908] [14218216943]) (.prime (.palette 5 7 [556, 1267, 14740] [15887373181]) (.composite (.prime (.palette 5 7 [549, 1232, 13436] [16485055649]) (.prime (.palette 5 7 [545, 1199, 11320] [7158879127]) .ratio))))))))))))))))))))))))))))))) (.exponent 7 (.palette 5 7 [139, 192, 347, 1975] [427486479269]) .size)) (.composite (.composite (.prime (.exponent 7 (.palette 5 7 [353, 643, 2088, 65123] [16539813457]) (.exponent 7 (.palette 5 7 [131, 171, 286, 1228] [649382714669]) .size)) (.composite (.composite (.prime (.exponent 7 (.prime (.palette 5 7 [613, 1857, 48613] []) (.composite (.composite (.prime (.palette 5 7 [594, 1722, 40622] [9705118357]) (.composite (.prime (.palette 5 7 [583, 1649, 34451] [7875639689]) (.prime (.palette 5 7 [578, 1563, 29470] [7971760903]) (.composite (.composite (.prime (.palette 5 7 [563, 1466, 24172] [15436026961]) (.composite (.prime (.palette 5 7 [553, 1381, 19686] [702067493]) (.composite (.composite (.prime (.palette 5 7 [541, 1278, 16178] [20864648471]) (.composite (.composite (.composite (.prime (.palette 5 7 [525, 1199, 13979] [9989656927]) (.composite (.prime (.palette 5 7 [518, 1164, 12672] [11172016019]) (.prime (.palette 5 7 [515, 1131, 11742] [7639336873]) .ratio)))))))))))))))))))))) (.palette 5 7 [124, 157, 241, 823] [286601741])) (.prime (.palette 5 7 [341, 588, 1693, 39290] []) (.composite (.composite (.prime (.exponent 7 (.palette 5 7 [333, 559, 1548, 30338] []) (.palette 5 7 [116, 137, 189, 452] [254621789])) (.composite (.prime (.exponent 7 (.prime (.palette 5 7 [543, 1425, 24489] [17655739387]) (.composite (.composite (.prime (.palette 5 7 [529, 1337, 20087] [6285292669]) (.composite (.prime (.palette 5 7 [520, 1259, 16359] [25403874497]) (.composite (.composite (.prime (.palette 5 7 [508, 1165, 13444] [2202234059]) .ratio))))))))) (.exponent 7 (.palette 5 7 [113, 131, 169, 344] [1623861949781]) .size)) (.prime (.exponent 7 (.composite (.composite (.prime (.palette 5 7 [524, 1318, 19536] [9325582163]) (.composite (.prime (.palette 5 7 [515, 1242, 15911] [19364125519]) (.composite (.composite (.prime (.palette 5 7 [504, 1149, 13075] [25315486693]) .ratio)))))))) (.palette 5 7 [111, 125, 154, 267] [189492149])) (.composite (.composite (.prime (.exponent 7 (.palette 5 7 [320, 502, 1194, 14702] [15179222699]) (.palette 5 7 [107, 117, 134, 186] [43236581])) .ratio))))))))))))))))))))))))) (.exponent 6 (.palette 5 7 [123, 174, 292, 781, 14192] []) (.exponent 6 (.palette 5 7 [62, 75, 95, 145, 489] [251025197981]) .size))) _ (by decide) (by decide) (by decide)

theorem node3907 : (⟨[⟨3,1,true⟩,⟨11,1,true⟩,⟨13,2,true⟩,⟨17,1,true⟩,⟨19,1,true⟩,⟨23,2,false⟩],25,6⟩ : Box).ClosedBelow (10^21) :=
  sound (cuts := []) (by simp) (.exponent 5 (.composite (.composite (.prime (.exponent 6 (.prime (.palette 5 7 [184, 315, 877, 17894] [6391081117]) (.composite (.composite (.prime (.palette 5 7 [176, 287, 744, 11802] [8190449671]) (.composite (.prime (.palette 5 7 [172, 273, 660, 8239] [5898572747]) (.prime (.exponent 7 (.palette 5 7 [170, 261, 581, 5725] []) (.palette 5 7 [66, 74, 88, 133] [4481312923])) (.composite (.prime (.palette 5 7 [166, 243, 496, 4036] [4587461741]) (.composite (.composite (.prime (.palette 5 7 [161, 226, 435, 2831] [1263577559]) (.composite (.composite (.prime (.palette 5 7 [157, 215, 387, 2113] [1727864153]) (.prime (.palette 5 7 [156, 206, 353, 1708] []) (.composite (.composite (.prime (.palette 5 7 [152, 196, 322, 1319] [7394114881]) (.composite (.prime (.palette 5 7 [150, 191, 297, 1064] [2790472037]) (.prime (.palette 5 7 [149, 184, 274, 849] [5229301099]) (.composite (.composite (.prime (.palette 5 7 [146, 176, 249, 639] []) (.composite (.prime (.palette 5 7 [144, 169, 224, 500] [8707700369]) .ratio))))))))))))))))))))))))))) (.exponent 6 (.palette 5 7 [65, 79, 102, 162, 617] []) .size)) (.prime (.exponent 6 (.composite (.composite (.prime (.exponent 7 (.palette 5 7 [173, 281, 720, 11041] []) (.palette 5 7 [70, 84, 118, 298] [3530206577])) (.composite (.prime (.palette 5 7 [169, 267, 639, 7708] [7548789793]) (.prime (.palette 5 7 [167, 255, 562, 5356] [7197683291]) (.composite (.prime (.palette 5 7 [163, 238, 479, 3775] [4799188999]) (.composite (.composite (.prime (.palette 5 7 [158, 221, 421, 2648] [7951290181]) (.composite (.composite (.prime (.exponent 7 (.palette 5 7 [154, 211, 374, 1977] [9513828427]) .size) (.prime (.palette 5 7 [153, 202, 341, 1598] []) (.composite (.composite (.prime (.palette 5 7 [149, 192, 312, 1233] [4341005699]) (.composite (.prime (.palette 5 7 [147, 186, 287, 996] [4359160303]) (.prime (.palette 5 7 [146, 180, 265, 794] [6922696961]) (.composite (.composite (.prime (.palette 5 7 [143, 172, 240, 598] []) .ratio)))))))))))))))))))))))) (.exponent 6 (.palette 5 7 [64, 73, 89, 129, 356] [122268548183]) .size)) (.composite (.composite (.prime (.exponent 6 (.palette 5 7 [123, 162, 252, 585, 6458] []) (.exponent 6 (.palette 5 7 [59, 65, 75, 96, 174] [291011697647]) .size)) (.composite (.prime (.exponent 6 (.prime (.palette 5 7 [156, 233, 488, 4050] [10688306941]) (.composite (.prime (.palette 5 7 [152, 217, 417, 2854] [1965239729]) (.composite (.composite (.prime (.exponent 7 (.composite (.composite (.prime (.exponent 8 (.palette 5 7 [201, 366, 2002] [38999927029369]) .size) (.prime (.palette 5 7 [199, 343, 1664] []) (.composite (.composite (.prime (.palette 5 7 [193, 318, 1390] [69063220193]) (.composite (.prime (.palette 5 7 [189, 305, 1179] [651707371141]) (.prime (.palette 5 7 [187, 289, 1008] [470862207947]) (.composite (.composite (.prime (.palette 5 7 [182, 271, 827] []) (.composite (.prime (.palette 5 7 [179, 255, 673] [191138581297]) .ratio))))))))))))))) .size) (.composite (.composite (.prime (.exponent 7 (.palette 5 7 [144, 192, 325, 1495] [220451762957]) .size) (.prime (.palette 5 7 [143, 184, 296, 1208] []) (.composite (.composite (.prime (.exponent 7 (.palette 5 7 [139, 175, 271, 932] []) .size) (.composite (.prime (.palette 5 7 [137, 170, 250, 753] [8542106633]) .ratio))))))))))))))) (.exponent 6 (.palette 5 7 [57, 61, 67, 76, 98] [106635704423]) .size)) (.prime (.exponent 6 (.palette 5 7 [119, 150, 213, 407, 2722] []) .size) (.composite (.prime (.exponent 6 (.composite (.composite (.prime (.palette 5 7 [143, 192, 342, 1747] [7030393493]) (.composite (.composite (.prime (.palette 5 7 [139, 183, 304, 1304] [1810264571]) (.prime (.palette 5 7 [138, 176, 277, 1054] []) (.composite (.composite (.prime (.palette 5 7 [135, 167, 253, 813] [1176509107]) .ratio)))))))))) .size) (.composite (.composite (.prime (.exponent 6 (.composite (.composite (.prime (.exponent 7 (.palette 5 7 [135, 176, 286, 1156] [283380005729]) .size) (.prime (.palette 5 7 [134, 169, 261, 934] []) (.composite (.composite (.prime (.palette 5 7 [131, 160, 238, 721] [14406169993]) .ratio))))))) .size) (.composite (.composite (.prime (.exponent 6 (.prime (.palette 5 7 [130, 163, 247, 839] []) .ratio) .size) .ratio)))))))))))))))))) (.exponent 5 (.composite (.composite (.prime (.exponent 6 (.palette 5 7 [69, 84, 111, 182, 778] [26950245749]) .size) (.prime (.palette 5 7 [68, 79, 98, 150, 480] [4667160991]) (.composite (.composite (.prime (.palette 5 7 [65, 74, 88, 121, 280] [5903389933]) (.composite (.prime (.palette 5 7 [64, 71, 81, 101, 176] [4019361881]) (.prime (.palette 5 7 [63, 68, 75, 84, 118] [4611943747]) (.composite (.prime (.palette 5 7 [62, 65, 67, 71, 75] [1651968143]) .size)))))))))))) .size)) _ (by decide) (by decide) (by decide)

theorem node3908 : (⟨[⟨3,1,true⟩,⟨11,1,true⟩,⟨13,2,true⟩,⟨17,1,true⟩,⟨19,1,true⟩],25,7⟩ : Box).ClosedBelow (10^21) :=
  sound (cuts := []) (by simp) (.composite (.composite (.prime (.exponent 5 (.prime (.exponent 6 (.composite (.composite (.prime (.exponent 7 (.palette 5 7 [359, 741, 3076, 201411] []) (.exponent 7 (.palette 5 7 [145, 222, 505, 5443] [506612783797]) (.palette 5 7 [59, 66, 83, 147] [345875281]))) (.composite (.prime (.exponent 7 (.prime (.palette 5 7 [704, 2729, 140608] [12642819311]) (.composite (.prime (.palette 5 7 [684, 2458, 102477] [8854036459]) (.composite (.composite (.prime (.palette 5 7 [657, 2194, 78957] [8653589041]) (.composite (.composite (.prime (.palette 5 7 [634, 2045, 62459] [10654953247]) (.prime (.palette 5 7 [627, 1919, 51902] []) (.composite (.composite (.prime (.palette 5 7 [608, 1779, 43370] [8748384119]) (.composite (.prime (.palette 5 7 [596, 1704, 36782] [1072333363]) (.prime (.palette 5 7 [590, 1616, 31464] [3953947901]) (.composite (.composite (.prime (.palette 5 7 [575, 1515, 25808] [7688506187]) (.composite (.prime (.palette 5 7 [566, 1427, 21019] [5269758631]) (.composite (.composite (.prime (.palette 5 7 [553, 1320, 17273] [18762973357]) .ratio)))))))))))))))))))))))) (.exponent 7 (.palette 5 7 [138, 204, 426, 3429] [519736241053]) (.palette 5 7 [54, 59, 66, 83] [39874133]))) (.prime (.exponent 7 (.palette 5 7 [346, 673, 2401, 97710] []) (.palette 5 7 [135, 192, 366, 2272] [347139157])) (.composite (.prime (.exponent 7 (.palette 5 7 [338, 628, 2049, 68878] [19975699619]) (.exponent 7 (.palette 5 7 [129, 174, 298, 1465] [565817379277]) .size)) (.composite (.composite (.prime (.exponent 7 (.palette 5 7 [328, 582, 1799, 48317] [20864606681]) (.exponent 7 (.palette 5 7 [121, 155, 247, 911] [213115766677]) .size)) (.composite (.composite (.prime (.exponent 7 (.palette 5 7 [319, 555, 1600, 36068] [20955278327]) (.palette 5 7 [115, 142, 208, 611] [192238453])) (.prime (.palette 5 7 [317, 532, 1458, 29150] []) (.composite (.composite (.prime (.exponent 7 (.palette 5 7 [309, 506, 1333, 22508] []) (.palette 5 7 [108, 124, 162, 335] [482695237])) .ratio)))))))))))))))))) (.exponent 6 (.composite (.composite (.prime (.palette 5 7 [152, 235, 552, 6497] [4910312119]) (.composite (.prime (.palette 5 7 [148, 224, 490, 4535] [5963015483]) (.prime (.palette 5 7 [146, 214, 431, 3151] [13353362521]) (.composite (.prime (.palette 5 7 [143, 199, 368, 2221] [525028349]) (.composite (.composite (.prime (.palette 5 7 [139, 185, 323, 1558] [14981167751]) (.composite (.composite (.prime (.palette 5 7 [135, 176, 287, 1163] [11594885417]) (.prime (.palette 5 7 [134, 169, 262, 940] []) (.composite (.composite (.prime (.palette 5 7 [131, 161, 239, 726] [14662808209]) (.composite (.prime (.palette 5 7 [129, 156, 220, 586] [13394466293]) .ratio)))))))))))))))))))) (.exponent 6 (.palette 5 7 [57, 64, 75, 99, 209] []) .size))) (.composite (.composite (.prime (.exponent 6 (.palette 5 7 [220, 335, 664, 2498, 117806] []) (.exponent 6 (.palette 5 7 [106, 135, 199, 410, 3183] [21313625707]) (.exponent 6 (.palette 5 7 [51, 55, 59, 67, 86] []) .size))) (.composite (.prime (.exponent 6 (.prime (.exponent 7 (.palette 5 7 [322, 613, 2087, 73878] []) (.palette 5 7 [126, 175, 318, 1718] [342683987])) (.composite (.prime (.exponent 7 (.palette 5 7 [315, 572, 1782, 52078] [19472096629]) (.exponent 7 (.palette 5 7 [120, 158, 259, 1108] [892599946907]) .size)) (.composite (.composite (.prime (.exponent 7 (.palette 5 7 [306, 530, 1564, 36532] [19898930671]) (.exponent 7 (.palette 5 7 [113, 141, 214, 689] [775007308307]) .size)) (.composite (.composite (.prime (.exponent 7 (.palette 5 7 [298, 506, 1391, 27270] [16862321857]) (.palette 5 7 [107, 130, 181, 462] [454633523])) .ratio))))))))) (.exponent 6 (.palette 5 7 [102, 127, 177, 326, 1801] [11389191043]) .size)) (.prime (.exponent 6 (.palette 5 7 [213, 311, 563, 1740, 49656] []) (.exponent 6 (.composite (.prime (.palette 5 7 [121, 160, 265, 1154] [18021946661]) (.composite (.composite (.prime (.palette 5 7 [118, 149, 232, 810] [6381344639]) (.composite (.composite (.prime (.palette 5 7 [115, 142, 207, 604] [16385659313]) .ratio)))))))) .size)) (.composite (.prime (.exponent 6 (.composite (.composite (.prime (.exponent 7 (.palette 5 7 [296, 506, 1461, 31869] [14633732713]) (.palette 5 7 [109, 134, 200, 601] [619778021])) (.composite (.composite (.prime (.exponent 7 (.palette 5 7 [288, 483, 1299, 23789] [21249466471]) (.exponent 7 (.palette 5 7 [104, 124, 169, 403] [2437759011269]) .size)) .ratio)))))) (.exponent 6 (.palette 5 7 [97, 113, 140, 213, 678] [18572463187]) .size)) .ratio))))))))) (.exponent 5 (.palette 5 7 [93, 116, 154, 241, 571, 6945] []) (.exponent 5 (.prime (.palette 5 7 [59, 66, 78, 106, 239] [10168938373]) (.composite (.composite (.prime (.palette 5 7 [57, 62, 70, 86, 140] [11398414399]) (.composite (.prime (.palette 5 7 [56, 59, 65, 71, 87] [7364001443]) .size)))))) .size))) (.prime (.exponent 5 (.composite (.composite (.prime (.exponent 6 (.palette 5 7 [217, 329, 649, 2416, 110206] []) (.exponent 6 (.composite (.prime (.palette 5 7 [133, 195, 397, 2978] [5866739353]) (.prime (.palette 5 7 [132, 186, 349, 2069] [19390059011]) (.composite (.prime (.palette 5 7 [129, 173, 298, 1459] [15215431759]) (.composite (.composite (.prime (.palette 5 7 [125, 161, 261, 1023] [4986146461]) (.composite (.composite (.prime (.palette 5 7 [122, 153, 232, 764] [22980007027]) (.prime (.palette 5 7 [121, 147, 212, 617] []) .ratio)))))))))))) (.exponent 6 (.palette 5 7 [51, 54, 58, 65, 80] []) .size))) (.composite (.prime (.exponent 6 (.prime (.exponent 7 (.palette 5 7 [317, 600, 2019, 69112] []) (.palette 5 7 [123, 171, 307, 1607] [240601273])) (.composite (.prime (.exponent 7 (.palette 5 7 [310, 559, 1723, 48718] [23014276511]) (.palette 5 7 [118, 155, 251, 1036] [670518673])) (.composite (.composite (.prime (.exponent 7 (.palette 5 7 [301, 518, 1513, 34175] [29951453069]) (.palette 5 7 [111, 138, 207, 644] [364647673])) (.composite (.composite (.prime (.exponent 7 (.palette 5 7 [293, 495, 1345, 25511] [32740357763]) (.palette 5 7 [105, 127, 175, 432] [266782297])) .ratio))))))))) (.exponent 6 (.palette 5 7 [101, 125, 174, 315, 1685] [19852476617]) .size)) (.prime (.exponent 6 (.palette 5 7 [210, 306, 550, 1683, 46452] []) (.exponent 6 (.palette 5 7 [99, 119, 157, 256, 1080] [15025427873]) .size)) (.composite (.prime (.exponent 6 (.composite (.composite (.prime (.exponent 7 (.palette 5 7 [291, 495, 1413, 29812] [16245526907]) (.palette 5 7 [107, 131, 194, 562] [367616239])) .ratio))) (.exponent 6 (.composite (.composite (.prime (.palette 5 7 [111, 137, 206, 634] [5078692981]) .ratio))) .size)) .ratio)))))))) (.exponent 5 (.composite (.composite (.prime (.exponent 6 (.palette 5 7 [109, 139, 206, 434, 3555] []) (.exponent 6 (.palette 5 7 [53, 56, 62, 71, 96] [190896999263]) .size)) (.composite (.prime (.exponent 6 (.palette 5 7 [107, 134, 191, 362, 2229] [221711407]) .size) (.prime (.exponent 6 (.palette 5 7 [106, 130, 175, 302, 1498] []) .size) (.composite (.prime (.exponent 6 (.composite (.composite (.prime (.palette 5 7 [123, 157, 253, 961] [14388125477]) (.composite (.composite (.prime (.palette 5 7 [120, 150, 225, 717] [12499149419]) .ratio)))))) .size) .ratio)))))))) (.exponent 5 (.palette 5 7 [51, 55, 59, 65, 77, 114] []) .size))) (.composite (.composite (.prime (.exponent 5 (.palette 5 7 [157, 205, 303, 565, 1848, 57905] []) (.exponent 5 (.composite (.prime (.exponent 6 (.palette 5 7 [99, 123, 169, 303, 1565] [17245867783]) .size) (.prime (.exponent 6 (.palette 5 7 [98, 119, 155, 253, 1051] []) .size) (.composite (.prime (.exponent 6 .ratio .size) .ratio))))) .size)) (.composite (.prime (.exponent 5 (.prime (.exponent 6 (.palette 5 7 [199, 286, 501, 1463, 35122] []) (.exponent 6 (.palette 5 7 [93, 111, 143, 223, 816] [21094218343]) .size)) .ratio) (.exponent 5 (.prime (.exponent 6 (.palette 5 7 [94, 113, 145, 228, 856] []) .size) .ratio) .size)) .ratio))))))))) _ (by decide) (by decide) (by decide)

theorem node3909 : (⟨[⟨3,1,true⟩,⟨11,1,true⟩,⟨13,2,true⟩,⟨17,1,true⟩,⟨19,2,true⟩,⟨23,1,false⟩],25,6⟩ : Box).ClosedBelow (10^21) :=
  sound (cuts := []) (by simp) (.exponent 5 (.composite (.composite (.prime (.exponent 6 (.prime (.palette 5 7 [193, 336, 965, 21662] [4468646489]) (.composite (.composite (.prime (.palette 5 7 [185, 306, 819, 14287] [4916252027]) (.composite (.prime (.palette 5 7 [180, 291, 727, 9974] [4083989359]) (.prime (.palette 5 7 [178, 278, 639, 6931] [2212901333]) (.composite (.prime (.palette 5 7 [174, 260, 545, 4886] [5254494697]) (.composite (.composite (.prime (.palette 5 7 [169, 241, 479, 3427] [3159312523]) (.composite (.composite (.prime (.palette 5 7 [165, 230, 426, 2558] [2347932901]) (.prime (.palette 5 7 [163, 220, 388, 2067] []) (.composite (.composite (.prime (.palette 5 7 [159, 209, 355, 1596] [6059651117]) (.composite (.prime (.palette 5 7 [157, 203, 327, 1288] [1136577409]) (.prime (.palette 5 7 [156, 196, 302, 1028] [4769391503]) (.composite (.composite (.prime (.palette 5 7 [153, 188, 273, 773] [5230702601]) (.composite (.prime (.palette 5 7 [151, 181, 247, 605] [4804430653]) .ratio))))))))))))))))))))))))))) (.exponent 6 (.palette 5 7 [68, 83, 109, 179, 746] []) .size)) (.prime (.exponent 6 (.composite (.composite (.prime (.palette 5 7 [182, 300, 792, 13366] [1210050865]) (.composite (.prime (.exponent 7 (.palette 5 7 [177, 285, 703, 9330] [200632611341]) (.palette 5 7 [70, 82, 109, 227] [2448588613])) (.prime (.palette 5 7 [175, 272, 618, 6484] [7138122943]) (.composite (.prime (.palette 5 7 [171, 254, 528, 4570] [6858742523]) (.composite (.composite (.prime (.palette 5 7 [166, 235, 463, 3206] [7246176353]) (.composite (.composite (.prime (.palette 5 7 [162, 224, 412, 2393] [2196453359]) (.prime (.palette 5 7 [160, 215, 375, 1934] []) (.composite (.composite (.prime (.palette 5 7 [157, 204, 343, 1493] [2854883527]) (.composite (.prime (.palette 5 7 [154, 199, 316, 1205] [1933824707]) (.prime (.palette 5 7 [153, 192, 292, 961] [5472177517]) (.composite (.composite (.prime (.palette 5 7 [150, 184, 264, 723] [4178122843]) (.composite (.prime (.palette 5 7 [149, 177, 239, 566] [6670904567]) .ratio)))))))))))))))))))))))))) (.exponent 6 (.palette 5 7 [66, 77, 95, 142, 431] [165687531595]) .size)) (.composite (.composite (.prime (.exponent 6 (.palette 5 7 [127, 170, 269, 643, 7817] []) (.exponent 6 (.palette 5 7 [62, 68, 80, 105, 211] [121703570563]) .size)) (.composite (.prime (.exponent 6 (.prime (.palette 5 7 [163, 248, 537, 4902] [9781462841]) (.composite (.prime (.palette 5 7 [160, 231, 459, 3456] [6149729245]) (.composite (.composite (.prime (.palette 5 7 [155, 214, 403, 2424] [9463516327]) (.composite (.composite (.prime (.palette 5 7 [151, 204, 358, 1809] [2154412681]) (.prime (.palette 5 7 [150, 196, 326, 1462] []) (.composite (.composite (.prime (.palette 5 7 [146, 186, 298, 1129] [9751833713]) (.composite (.prime (.palette 5 7 [144, 181, 275, 911] [8632269397]) .ratio))))))))))))))) (.exponent 6 (.palette 5 7 [59, 64, 72, 83, 119] [137592695131]) .size)) (.prime (.exponent 6 (.palette 5 7 [124, 158, 228, 448, 3295] []) (.palette 5 7 [58, 61, 65, 68, 76] [69060835])) (.composite (.prime (.exponent 6 (.composite (.composite (.prime (.palette 5 7 [150, 205, 376, 2114] [6994198897]) (.composite (.composite (.prime (.palette 5 7 [146, 195, 334, 1578] [8831411167]) (.prime (.palette 5 7 [145, 187, 305, 1275] []) (.composite (.composite (.prime (.palette 5 7 [141, 178, 278, 985] [9675844151]) .ratio)))))))))) .size) (.composite (.composite (.prime (.exponent 6 (.composite (.composite (.prime (.palette 5 7 [141, 188, 315, 1399] [4885518925]) (.prime (.palette 5 7 [140, 180, 287, 1131] []) (.composite (.composite (.prime (.palette 5 7 [137, 171, 262, 873] [5661634517]) .ratio))))))) .size) (.composite (.composite (.prime (.exponent 6 (.prime (.palette 5 7 [137, 174, 272, 1016] []) .ratio) .size) .ratio)))))))))))))))))) (.exponent 5 (.composite (.composite (.prime (.palette 5 7 [71, 88, 118, 201, 941] [3770917537]) (.prime (.palette 5 7 [70, 83, 105, 165, 581] [4244043107]) (.composite (.composite (.prime (.palette 5 7 [68, 77, 94, 134, 339] [2655466073]) (.composite (.prime (.palette 5 7 [66, 74, 87, 112, 213] [2125558069]) (.prime (.palette 5 7 [66, 72, 80, 93, 143] [2026694903]) (.composite (.prime (.palette 5 7 [65, 68, 72, 78, 91] [5398156147]) .size)))))))))))) .size)) _ (by decide) (by decide) (by decide)

theorem node3910 : (⟨[⟨3,1,true⟩,⟨11,1,true⟩,⟨13,2,true⟩,⟨17,1,true⟩,⟨19,2,false⟩],21,7⟩ : Box).ClosedBelow (10^21) :=
  sound (cuts := [(⟨[⟨3,1,true⟩,⟨11,1,true⟩,⟨13,2,true⟩,⟨17,1,true⟩,⟨19,2,true⟩,⟨23,1,false⟩],25,6⟩ : Box)]) (List.forall_mem_cons.mpr ⟨node3909,(by simp)⟩) (.exponent 4 (.composite (.prime (.cut 0) (.composite (.composite (.prime (.exponent 5 (.prime (.exponent 6 (.composite (.composite (.prime (.exponent 7 (.palette 5 7 [172, 277, 705, 10600] []) (.palette 5 7 [69, 83, 116, 286] [3144753943])) (.composite (.prime (.palette 5 7 [167, 264, 626, 7400] [9559368167]) (.prime (.palette 5 7 [165, 252, 550, 5142] [5528324989]) (.composite (.prime (.palette 5 7 [162, 235, 470, 3625] [4442605361]) (.composite (.composite (.prime (.palette 5 7 [157, 218, 412, 2543] [7940558819]) (.composite (.composite (.prime (.palette 5 7 [153, 208, 367, 1898] [1742014733]) (.prime (.palette 5 7 [151, 199, 334, 1534] []) (.composite (.composite (.prime (.palette 5 7 [148, 189, 305, 1184] [2397162901]) (.composite (.prime (.palette 5 7 [146, 184, 281, 956] [2397865097]) .ratio)))))))))))))))))))) (.exponent 6 (.palette 5 7 [63, 72, 88, 126, 341] [240731708737]) .size)) (.composite (.composite (.prime (.exponent 6 (.palette 5 7 [122, 160, 249, 573, 6200] []) (.exponent 6 (.palette 5 7 [59, 65, 74, 94, 167] [350799397993]) .size)) (.composite (.prime (.exponent 6 (.prime (.palette 5 7 [154, 229, 478, 3888] [7059751019]) (.composite (.prime (.palette 5 7 [151, 214, 408, 2740] [12380451031]) (.composite (.composite (.prime (.palette 5 7 [146, 198, 358, 1922] [3579517429]) (.composite (.composite (.prime (.palette 5 7 [142, 189, 319, 1435] [9647977243]) (.prime (.palette 5 7 [141, 181, 291, 1160] []) .ratio)))))))))) (.exponent 6 (.palette 5 7 [56, 61, 66, 74, 94] [288081582097]) .size)) (.prime (.exponent 6 (.palette 5 7 [118, 149, 211, 399, 2613] []) .size) (.composite (.prime (.exponent 6 (.composite (.composite (.prime (.palette 5 7 [141, 189, 335, 1677] [9236345107]) (.composite (.composite (.prime (.palette 5 7 [138, 181, 298, 1252] [10992570589]) .ratio)))))) .size) (.composite (.composite (.prime (.exponent 6 (.composite (.composite (.prime (.palette 5 7 [133, 174, 280, 1110] [10941575911]) .ratio))) .size) .ratio)))))))))))) (.exponent 5 (.palette 5 7 [57, 64, 74, 90, 131, 365] []) .size)) (.prime (.exponent 5 (.composite (.composite (.prime (.exponent 6 (.palette 5 7 [120, 157, 243, 554, 5800] []) (.exponent 6 (.palette 5 7 [58, 64, 73, 91, 156] [309028134299]) .size)) (.composite (.prime (.exponent 6 (.prime (.palette 5 7 [152, 224, 463, 3637] [619080961]) (.composite (.prime (.palette 5 7 [148, 209, 395, 2564] [13486094789]) (.composite (.composite (.prime (.palette 5 7 [144, 194, 347, 1798] [10177152479]) (.composite (.composite (.prime (.palette 5 7 [140, 185, 308, 1342] [6168953297]) (.prime (.palette 5 7 [139, 177, 281, 1085] []) .ratio)))))))))) (.exponent 6 (.palette 5 7 [56, 60, 65, 72, 88] [334227838259]) .size)) (.prime (.exponent 6 (.palette 5 7 [116, 146, 206, 386, 2444] []) .size) (.composite (.prime (.exponent 6 (.composite (.composite (.prime (.palette 5 7 [139, 185, 324, 1569] [1085105657]) (.composite (.composite (.prime (.palette 5 7 [135, 177, 288, 1171] [8293487063]) .ratio)))))) .size) .ratio)))))))) (.exponent 5 (.composite (.composite (.prime (.palette 5 7 [60, 66, 77, 99, 187] [871545833]) (.composite (.prime (.palette 5 7 [59, 64, 71, 83, 117] [8324682037]) (.palette 5 7 [55, 58, 62, 65, 69, 78] [2337702173])))))) .size)) (.composite (.composite (.prime (.exponent 5 (.palette 5 7 [96, 114, 145, 212, 424, 3047] []) (.exponent 5 (.composite (.prime (.palette 5 7 [55, 58, 63, 69, 82] [4531491949]) .size)) .size)) (.composite (.prime (.exponent 5 (.prime (.exponent 6 (.palette 5 7 [110, 137, 188, 335, 1848] []) .size) .ratio) .size) .ratio))))))))))) (.exponent 4 (.composite (.prime (.exponent 5 (.composite (.composite (.prime (.palette 5 7 [74, 92, 126, 221, 1140] [3151410941]) (.prime (.palette 5 7 [73, 87, 112, 181, 703] [4277458999]) (.composite (.composite (.prime (.palette 5 7 [71, 81, 100, 147, 411] [4573854517]) (.composite (.prime (.palette 5 7 [69, 78, 93, 123, 258] [2675771009]) (.prime (.palette 5 7 [68, 75, 85, 102, 173] [2231856763]) (.composite (.prime (.palette 5 7 [67, 71, 76, 86, 111] [385705127]) (.palette 5 7 [63, 66, 67, 70, 72, 73] [4391370409]))))))))))))) (.exponent 5 (.palette 5 7 [37, 39, 42, 44, 46, 49] [5118249023]) .size)) (.composite (.composite (.prime (.exponent 5 (.prime (.palette 5 7 [70, 82, 104, 161, 557] [5366141413]) (.composite (.composite (.prime (.palette 5 7 [67, 76, 93, 131, 326] [4495956319]) (.composite (.prime (.palette 5 7 [66, 74, 86, 109, 204] [148489283]) (.prime (.palette 5 7 [65, 71, 79, 91, 137] [5599020721]) (.composite (.prime (.palette 5 7 [64, 67, 71, 76, 88] [3661149749]) .size))))))))) .size) (.prime (.exponent 5 (.composite (.composite (.prime (.palette 5 7 [66, 75, 91, 127, 305] [1916432861]) (.composite (.prime (.palette 5 7 [65, 72, 84, 106, 191] [2920728457]) (.prime (.palette 5 7 [64, 70, 77, 88, 128] [3920737619]) (.composite (.prime (.palette 5 7 [63, 66, 69, 74, 82] [729289951]) .size)))))))) .size) (.composite (.composite (.prime (.exponent 5 (.palette 5 7 [58, 63, 69, 79, 97, 160] []) .size) (.composite (.prime (.exponent 5 (.prime (.palette 5 7 [61, 65, 70, 77, 97] [7394475589]) .size) .size) .size))))))))))) (.exponent 4 (.composite (.prime (.exponent 5 (.palette 5 7 [39, 41, 44, 47, 50, 60] [6726032851]) .size) .size)) .size))) _ (by decide) (by decide) (by decide)

theorem node3911 : (⟨[⟨3,1,true⟩,⟨11,1,true⟩,⟨13,2,true⟩,⟨17,1,true⟩,⟨23,1,true⟩],25,7⟩ : Box).ClosedBelow (10^21) :=
  sound (cuts := []) (by simp) (.composite (.composite (.prime (.exponent 5 (.prime (.exponent 6 (.composite (.composite (.prime (.exponent 7 (.composite (.prime (.exponent 8 (.palette 5 7 [695, 2796, 166383] [830739389797]) (.palette 5 7 [201, 436, 4058] [15197416157])) (.prime (.palette 5 7 [684, 2611, 128711] [11954854919]) (.composite (.prime (.palette 5 7 [664, 2352, 93807] [21246053731]) (.composite (.composite (.prime (.palette 5 7 [638, 2099, 72277] [13181743129]) (.composite (.composite (.prime (.palette 5 7 [615, 1957, 57174] [22399463863]) (.prime (.palette 5 7 [609, 1836, 47511] []) (.composite (.composite (.prime (.palette 5 7 [590, 1702, 39701] [1129797071]) (.composite (.prime (.palette 5 7 [579, 1630, 33670] [5615496427]) (.prime (.palette 5 7 [573, 1546, 28802] [8306103749]) .ratio)))))))))))))))))) (.palette 5 7 [138, 208, 459, 4496] [536178281])) (.composite (.prime (.exponent 7 (.prime (.palette 5 7 [661, 2481, 116154] [20976802123]) (.composite (.prime (.palette 5 7 [642, 2234, 84655] [4542431927]) (.composite (.composite (.prime (.palette 5 7 [616, 1994, 65226] [15094363733]) (.composite (.composite (.prime (.palette 5 7 [595, 1859, 51596] [7508424251]) (.prime (.palette 5 7 [588, 1744, 42876] []) (.composite (.composite (.prime (.palette 5 7 [570, 1617, 35828] [21455356147]) (.composite (.prime (.palette 5 7 [559, 1549, 30385] [18809966879]) (.prime (.palette 5 7 [554, 1468, 25992] [19342582993]) .ratio)))))))))))))))) (.exponent 7 (.palette 5 7 [131, 191, 387, 2833] [959987700209]) (.palette 5 7 [52, 55, 60, 69] [164928649]))) (.prime (.exponent 7 (.palette 5 7 [330, 631, 2182, 80717] []) (.exponent 7 (.palette 5 7 [128, 180, 332, 1877] [587827659401]) .size)) (.composite (.prime (.exponent 7 (.composite (.composite (.prime (.palette 5 7 [589, 1863, 56899] [22003395059]) (.composite (.composite (.prime (.palette 5 7 [568, 1736, 45009] [21741572093]) (.prime (.palette 5 7 [562, 1629, 37402] []) (.composite (.composite (.prime (.palette 5 7 [545, 1510, 31254] [28714973701]) (.composite (.prime (.palette 5 7 [534, 1447, 26506] [7805248697]) .ratio)))))))))))) (.palette 5 7 [123, 163, 271, 1210] [397155041])) (.composite (.composite (.prime (.exponent 7 (.palette 5 7 [313, 546, 1635, 39914] [25076134813]) (.palette 5 7 [116, 145, 224, 753] [484590281])) (.composite (.composite (.prime (.exponent 7 (.palette 5 7 [304, 521, 1454, 29795] [9127554931]) (.exponent 7 (.palette 5 7 [110, 133, 189, 505] [1141473366569]) .size)) .ratio)))))))))))))) (.exponent 6 (.palette 5 7 [110, 145, 221, 502, 5367] [16562060639]) (.exponent 6 (.palette 5 7 [55, 61, 70, 90, 173] []) .size))) (.composite (.composite (.prime (.exponent 6 (.composite (.prime (.exponent 7 (.palette 5 7 [319, 623, 2271, 97318] [13552379707]) (.palette 5 7 [126, 180, 354, 2373] [312960707])) (.prime (.exponent 7 (.palette 5 7 [315, 595, 1997, 67628] []) (.palette 5 7 [123, 170, 304, 1572] [704485643])) (.composite (.prime (.exponent 7 (.palette 5 7 [308, 555, 1705, 47672] [24155832061]) (.exponent 7 (.palette 5 7 [117, 153, 248, 1014] []) .size)) (.composite (.composite (.prime (.exponent 7 (.palette 5 7 [299, 515, 1496, 33441] [14973103879]) (.palette 5 7 [111, 137, 205, 630] [200889803])) .ratio)))))))) (.exponent 6 (.palette 5 7 [102, 129, 187, 373, 2630] [14705209271]) (.exponent 6 (.palette 5 7 [49, 52, 56, 61, 71] [701063501483]) .size))) (.composite (.prime (.exponent 6 (.prime (.exponent 7 (.palette 5 7 [307, 575, 1897, 61030] []) (.palette 5 7 [120, 164, 289, 1419] [259988671])) (.composite (.prime (.exponent 7 (.composite (.composite (.prime (.palette 5 7 [536, 1619, 43021] [732342949]) (.composite (.composite (.prime (.palette 5 7 [518, 1510, 34031] [36963384043]) .ratio)))))) (.palette 5 7 [114, 148, 236, 915] [622373671])) (.composite (.composite (.prime (.exponent 7 (.palette 5 7 [292, 497, 1421, 30179] [24857504843]) (.exponent 7 (.palette 5 7 [108, 132, 195, 569] [2227340135551]) .size)) .ratio)))))) (.exponent 6 (.palette 5 7 [98, 121, 166, 296, 1488] [10592927279]) .size)) (.prime (.exponent 6 (.palette 5 7 [205, 297, 528, 1581, 41020] []) (.exponent 6 (.palette 5 7 [96, 116, 150, 241, 953] [12879427991]) .size)) .ratio))))))) (.exponent 5 (.palette 5 7 [90, 111, 147, 226, 519, 5737] []) (.exponent 5 (.prime (.palette 5 7 [57, 63, 73, 96, 197] [9558082169]) (.palette 5 7 [51, 55, 59, 66, 78, 115] [8739090599])) .size))) (.prime (.exponent 5 (.composite (.composite (.prime (.exponent 6 (.composite (.prime (.exponent 7 (.palette 5 7 [314, 609, 2196, 91040] [27656033393]) (.exponent 7 (.palette 5 7 [124, 176, 343, 2220] [245384649481]) .size)) (.prime (.exponent 7 (.palette 5 7 [310, 582, 1932, 63265] []) (.exponent 7 (.palette 5 7 [121, 166, 294, 1471] [48625849825]) .size)) (.composite (.prime (.exponent 7 (.palette 5 7 [303, 543, 1649, 44596] [20885619767]) (.palette 5 7 [115, 150, 240, 948] [313471609])) (.composite (.composite (.prime (.exponent 7 (.palette 5 7 [294, 503, 1447, 31284] [36195005141]) (.palette 5 7 [109, 134, 198, 590] [349183009])) .ratio)))))))) (.exponent 6 (.composite (.prime (.palette 5 7 [127, 183, 361, 2460] [15369931613]) (.prime (.palette 5 7 [125, 174, 317, 1709] [748490287]) (.composite (.prime (.palette 5 7 [123, 163, 271, 1205] [14013670955]) (.composite (.composite (.prime (.palette 5 7 [119, 151, 238, 845] [3293618417]) .ratio)))))))) (.exponent 6 (.palette 5 7 [49, 51, 54, 59, 66] [1033942838977]) .size))) (.composite (.prime (.exponent 6 (.prime (.exponent 7 (.palette 5 7 [302, 563, 1835, 57092] []) (.palette 5 7 [118, 160, 279, 1327] [685357565])) (.composite (.prime (.exponent 7 (.palette 5 7 [296, 525, 1566, 40245] [24629251771]) (.palette 5 7 [113, 145, 228, 856] [849562421])) .ratio))) (.exponent 6 (.palette 5 7 [97, 119, 163, 286, 1392] [12862269517]) .size)) (.prime (.exponent 6 (.palette 5 7 [202, 292, 516, 1529, 38373] []) (.exponent 6 (.palette 5 7 [95, 114, 147, 233, 892] [36842621317]) .size)) .ratio)))))) (.exponent 5 (.composite (.composite (.prime (.exponent 6 (.palette 5 7 [105, 133, 194, 394, 2936] [22010996167]) (.palette 5 7 [51, 53, 58, 64, 79] [255421051])) (.composite (.prime (.exponent 6 (.prime (.palette 5 7 [128, 179, 329, 1841] [12410370209]) (.composite (.prime (.palette 5 7 [125, 167, 281, 1298] [6303277285]) .ratio))) .size) (.prime (.exponent 6 (.palette 5 7 [102, 123, 164, 274, 1237] []) .size) .ratio)))))) (.exponent 5 (.palette 5 7 [49, 52, 56, 61, 70, 94] []) .size))) (.composite (.composite (.prime (.exponent 5 (.composite (.prime (.exponent 6 (.prime (.exponent 7 (.palette 5 7 [289, 530, 1679, 47834] []) (.palette 5 7 [113, 151, 256, 1112] [646009895])) (.composite (.prime (.exponent 7 (.composite (.composite (.prime (.palette 5 7 [495, 1434, 33719] [14633625245]) .ratio))) (.palette 5 7 [108, 137, 209, 717] [909939791])) .ratio))) (.exponent 6 (.palette 5 7 [94, 114, 153, 262, 1166] [29095369495]) .size)) (.prime (.exponent 6 .ratio (.exponent 6 (.composite (.prime (.palette 5 7 [109, 139, 213, 747] [29168463857]) .ratio)) .size)) .ratio))) (.exponent 5 (.composite (.prime (.exponent 6 (.palette 5 7 [96, 117, 159, 276, 1292] [22642168643]) .size) (.prime (.exponent 6 (.palette 5 7 [95, 113, 146, 230, 868] []) .size) .ratio))) .size)) .ratio))))))) _ (by decide) (by decide) (by decide)

theorem node3912 : (⟨[⟨3,1,true⟩,⟨11,1,true⟩,⟨13,2,true⟩,⟨17,1,true⟩],21,8⟩ : Box).ClosedBelow (10^21) :=
  sound (cuts := [(⟨[⟨3,1,true⟩,⟨11,1,true⟩,⟨13,2,true⟩,⟨17,1,true⟩,⟨23,1,true⟩],25,7⟩ : Box)]) (List.forall_mem_cons.mpr ⟨node3911,(by simp)⟩) (.composite (.prime (.exponent 4 (.cut 0) (.exponent 4 (.composite (.composite (.prime (.exponent 5 (.prime (.exponent 6 (.composite (.composite (.prime (.palette 5 7 [156, 244, 583, 7234] [13537905499]) (.composite (.prime (.palette 5 7 [152, 232, 517, 5050] [8805000143]) (.prime (.palette 5 7 [150, 222, 455, 3509] [10022180341]) (.composite (.prime (.palette 5 7 [147, 207, 388, 2473] [4109106569]) (.composite (.composite (.prime (.palette 5 7 [143, 192, 340, 1735] [13410353771]) (.composite (.composite (.prime (.palette 5 7 [139, 183, 303, 1295] [13469275397]) (.prime (.palette 5 7 [138, 175, 276, 1047] []) .ratio))))))))))))))) (.exponent 6 (.palette 5 7 [59, 66, 77, 104, 233] [414428833753]) .size)) (.composite (.composite (.prime (.exponent 6 (.composite (.prime (.palette 5 7 [145, 219, 473, 4231] [4328720189]) (.prime (.palette 5 7 [144, 209, 416, 2940] [12626970703]) (.composite (.prime (.palette 5 7 [141, 195, 355, 2072] [12966192587]) (.composite (.composite (.prime (.palette 5 7 [136, 181, 312, 1453] [8990725073]) .ratio)))))))) (.exponent 6 (.palette 5 7 [54, 59, 65, 77, 114] [218943839137]) .size)) (.composite (.prime (.exponent 6 (.prime (.palette 5 7 [140, 202, 395, 2653] [9113206451]) (.composite (.prime (.palette 5 7 [137, 188, 337, 1870] [6774929599]) (.composite (.composite (.prime (.palette 5 7 [133, 175, 296, 1312] [7047289261]) .ratio)))))) (.palette 5 7 [52, 55, 58, 61, 64] [313002313])) (.prime (.exponent 6 (.palette 5 7 [109, 135, 185, 329, 1783] []) .size) .ratio))))))) (.exponent 5 (.palette 5 7 [53, 59, 67, 79, 108, 249] []) .size)) (.prime (.exponent 5 (.composite (.composite (.prime (.exponent 6 (.composite (.prime (.palette 5 7 [143, 214, 458, 3958] [6800389303]) (.prime (.palette 5 7 [141, 204, 402, 2750] [8132496749]) (.composite (.prime (.palette 5 7 [138, 191, 343, 1938] [2161967329]) (.composite (.composite (.prime (.palette 5 7 [134, 177, 301, 1360] [11947602931]) .ratio)))))))) (.exponent 6 (.palette 5 7 [54, 58, 64, 75, 106] [54016825187]) .size)) (.composite (.prime (.exponent 6 (.palette 5 7 [109, 138, 197, 382, 2482] [17519258227]) .size) (.prime (.exponent 6 (.palette 5 7 [108, 133, 181, 319, 1668] []) .size) .ratio)))))) (.exponent 5 (.palette 5 7 [52, 56, 60, 68, 82, 127] [7798830197]) .size)) (.composite (.composite (.prime (.exponent 5 (.composite (.prime (.exponent 6 (.palette 5 7 [105, 132, 186, 350, 2079] [19210787305]) .size) (.prime (.exponent 6 (.palette 5 7 [104, 127, 171, 292, 1397] []) .size) .ratio))) .size) (.composite (.prime (.exponent 5 .ratio .size) .ratio))))))))) (.exponent 4 (.composite (.composite (.prime (.exponent 5 (.prime (.palette 5 7 [62, 71, 85, 121, 314] [3866892401]) (.composite (.composite (.prime (.palette 5 7 [60, 66, 77, 98, 183] [9762589763]) (.composite (.prime (.palette 5 7 [59, 64, 71, 82, 115] [3904813591]) (.prime (.palette 5 7 [58, 62, 65, 68, 77] [3021618317]) .size))))))) .size) (.prime (.exponent 5 (.composite (.composite (.prime (.palette 5 7 [59, 65, 75, 95, 172] [3012688777]) (.composite (.prime (.palette 5 7 [58, 63, 69, 79, 107] [3242002949]) (.palette 5 7 [55, 57, 60, 63, 66, 72] [4206303949])))))) .size) (.composite (.composite (.prime (.exponent 5 (.palette 5 7 [53, 56, 60, 65, 73, 90] [878858647]) .size) .size))))))) .size))) (.composite (.composite (.prime (.exponent 4 (.prime (.exponent 5 (.composite (.composite (.prime (.exponent 6 (.composite (.prime (.exponent 7 (.palette 5 7 [296, 564, 1956, 72204] [9403773971]) (.palette 5 7 [117, 163, 305, 1761] [581063131])) (.prime (.exponent 7 (.palette 5 7 [293, 539, 1720, 50175] []) (.palette 5 7 [114, 153, 262, 1166] [894807139])) .ratio))) (.exponent 6 (.palette 5 7 [96, 120, 169, 321, 1951] [15216063343]) .size)) (.composite (.prime (.exponent 6 (.prime (.exponent 7 (.palette 5 7 [285, 521, 1634, 45280] []) (.palette 5 7 [111, 148, 249, 1053] [792700343])) .ratio) (.exponent 6 (.palette 5 7 [93, 112, 151, 255, 1104] [24029127847]) .size)) .ratio))))) (.exponent 5 (.composite (.composite (.prime (.exponent 6 (.composite (.prime (.palette 5 7 [125, 179, 351, 2329] [4419971981]) (.prime (.palette 5 7 [124, 171, 309, 1618] [16701783487]) (.composite (.prime (.palette 5 7 [121, 160, 263, 1140] [11472143483]) .ratio))))) (.palette 5 7 [48, 50, 53, 57, 62] [251301073])) (.composite (.prime (.exponent 6 (.palette 5 7 [98, 121, 165, 293, 1460] [30084529697]) .size) .ratio))))) (.exponent 5 (.palette 5 7 [47, 50, 53, 57, 63, 75] []) .size))) (.composite (.composite (.prime (.exponent 5 (.composite (.prime (.exponent 6 (.prime (.exponent 7 (.palette 5 7 [273, 491, 1496, 37937] []) (.palette 5 7 [106, 140, 228, 882] [364425269])) .ratio) (.exponent 6 (.palette 5 7 [89, 107, 142, 233, 925] [27716290501]) .size)) .ratio)) (.exponent 5 (.composite (.prime (.exponent 6 (.palette 5 7 [91, 110, 147, 245, 1025] [27945429833]) .size) .ratio)) .size)) .ratio)))) (.exponent 4 (.palette 5 7 [74, 86, 101, 127, 183, 363, 2489] []) (.exponent 4 (.prime (.exponent 5 (.palette 5 7 [49, 51, 55, 59, 67, 85] [6827403487]) .size) .size) .size))) (.prime (.exponent 4 .ratio (.exponent 4 (.composite (.composite (.prime (.exponent 5 (.composite (.prime (.exponent 6 .ratio .size) .ratio)) .size) .ratio))) .size)) .ratio)))))) _ (by decide) (by decide) (by decide)

theorem node3913 : (⟨[⟨3,1,true⟩,⟨11,1,true⟩,⟨13,2,true⟩,⟨17,2,true⟩,⟨19,1,true⟩,⟨23,1,false⟩],25,6⟩ : Box).ClosedBelow (10^21) :=
  sound (cuts := []) (by simp) (.exponent 5 (.composite (.composite (.prime (.exponent 6 (.prime (.palette 5 7 [199, 349, 1020, 24210] [6044729323]) (.composite (.composite (.prime (.palette 4 7 [190, 318, 866, 15968] [5239423249, 5551352523]) (.composite (.prime (.exponent 7 (.palette 4 7 [185, 302, 768, 11147] [45454826093, 139975702911]) (.palette 4 7 [73, 87, 120, 271] [635089573, 4203316071])) (.prime (.palette 4 7 [183, 289, 676, 7746] [4959879391, 4475719557]) (.composite (.prime (.palette 4 7 [179, 269, 577, 5460] [4400058779, 2304665433]) (.composite (.composite (.prime (.palette 4 7 [174, 250, 506, 3830] [5733651521, 5951413467]) (.composite (.composite (.prime (.palette 4 7 [169, 238, 450, 2859] [1969390607, 1397136789]) (.prime (.palette 4 7 [168, 228, 410, 2311] []) (.composite (.composite (.prime (.palette 5 7 [164, 217, 375, 1784] [2893412839]) (.composite (.prime (.palette 4 7 [162, 211, 345, 1440] [1180757603, 5992250481]) (.prime (.palette 4 7 [160, 203, 319, 1149] [6379243981, 3966256287]) (.composite (.composite (.prime (.palette 4 7 [157, 195, 289, 864] [5321271547, 1289205369]) (.composite (.prime (.palette 4 7 [155, 187, 261, 676] [2725529111, 2396722797]) (.composite (.composite (.prime (.palette 4 7 [153, 178, 236, 545] [2105467517, 5071213359]) .ratio)))))))))))))))))))))))))))))) (.exponent 6 (.palette 4 7 [70, 85, 113, 189, 834] []) .size)) (.prime (.exponent 6 (.composite (.composite (.prime (.palette 4 7 [187, 311, 837, 14938] [1950697331, 4344178977]) (.composite (.prime (.palette 4 7 [182, 296, 743, 10428] [6306606727, 4593870909]) (.prime (.palette 4 7 [180, 282, 653, 7247] [5210541149, 2614185423]) (.composite (.prime (.palette 4 7 [176, 263, 558, 5108] [4032673681, 5329370187]) (.composite (.composite (.prime (.palette 5 7 [171, 244, 490, 3583] [4097165059]) (.composite (.composite (.prime (.palette 4 7 [166, 233, 435, 2675] [2510415853, 5649536511]) (.prime (.palette 4 7 [165, 223, 397, 2162] []) (.composite (.composite (.prime (.palette 4 7 [161, 212, 363, 1669] [3653191541, 1986873687]) (.composite (.prime (.palette 4 7 [159, 206, 334, 1347] [5683729897, 1583239059]) (.prime (.palette 4 7 [158, 199, 309, 1075] [5717148839, 2485550493]) (.composite (.composite (.prime (.palette 4 7 [155, 191, 280, 809] [2486571953, 5005751211]) (.composite (.prime (.palette 4 7 [153, 183, 252, 632] [1867687429, 2102911623]) .ratio)))))))))))))))))))))))))) (.exponent 6 (.palette 4 7 [68, 79, 99, 150, 481] [91691272577, 119190517659]) .size)) (.composite (.composite (.prime (.exponent 6 (.palette 4 7 [130, 174, 279, 680, 8737] []) (.exponent 6 (.palette 4 7 [63, 70, 83, 111, 236] [106627364393, 147086027091]) .size)) (.composite (.prime (.exponent 6 (.prime (.palette 4 7 [168, 257, 568, 5479] [6633734539, 6954270633]) (.composite (.prime (.palette 4 7 [164, 240, 485, 3862] [1249548791, 6555202317]) (.composite (.composite (.prime (.palette 4 7 [159, 222, 426, 2709] [7433604629, 1368148023]) (.composite (.composite (.prime (.palette 4 7 [155, 212, 378, 2022] [1456125563, 3071903481]) (.prime (.palette 4 7 [154, 203, 345, 1634] []) (.composite (.composite (.prime (.palette 4 7 [150, 193, 315, 1262] [6150787891, 2975582817]) (.composite (.prime (.palette 4 7 [148, 188, 290, 1018] [1592873567, 6764099589]) .ratio))))))))))))))) (.exponent 6 (.palette 4 7 [61, 66, 74, 88, 133] [22516563377, 236235737259]) .size)) (.prime (.exponent 6 (.palette 4 7 [126, 162, 236, 473, 3682] []) (.exponent 6 (.palette 4 7 [59, 63, 67, 72, 85] [143908956233, 210063941811]) .size)) (.composite (.prime (.exponent 6 (.composite (.composite (.prime (.palette 4 7 [154, 212, 397, 2363] [1967968307, 1358734689]) (.composite (.composite (.prime (.palette 4 7 [150, 203, 353, 1764] [7384260029, 2624664303]) (.prime (.palette 4 7 [149, 194, 322, 1426] []) (.composite (.composite (.prime (.palette 4 7 [145, 185, 294, 1101] [5420662213, 1383932871]) (.composite (.prime (.palette 4 7 [143, 179, 271, 888] [1031499641, 7139926467]) .ratio)))))))))))) .size) (.composite (.composite (.prime (.exponent 6 (.composite (.composite (.prime (.palette 4 7 [145, 195, 333, 1564] [1150859591, 7773824637]) (.prime (.palette 4 7 [144, 187, 303, 1264] []) (.composite (.composite (.prime (.palette 4 7 [141, 177, 277, 976] [10228871647, 8236614789]) .ratio))))))) .size) (.composite (.composite (.prime (.exponent 6 (.prime (.palette 4 7 [140, 180, 287, 1136] []) (.composite (.composite (.prime (.palette 4 7 [137, 171, 263, 877] [12830547409, 9878117643]) .ratio)))) .size) .ratio)))))))))))))))))) (.exponent 5 (.composite (.composite (.prime (.palette 5 7 [73, 91, 122, 212, 1052] [3559356851]) (.prime (.exponent 6 (.composite (.composite (.prime (.palette 4 7 [85, 109, 174, 649] [21520746757, 103854253959]) (.composite (.prime (.palette 4 7 [83, 104, 155, 453] [143572292369, 58804626123]) (.prime (.palette 4 7 [82, 99, 136, 315] [81405452203, 130054939401]) (.composite (.prime (.palette 4 7 [80, 92, 116, 222] [128628353687, 132524190189]) (.composite (.composite (.prime (.palette 4 7 [78, 86, 102, 155] [24027802613, 12476125911]) (.palette 4 7 [72, 76, 82, 90, 116] [924449209, 24960128643])))))))))))) .size) (.composite (.composite (.prime (.exponent 6 (.palette 4 7 [69, 79, 98, 141, 379] []) .size) (.composite (.prime (.palette 4 7 [68, 76, 90, 118, 238] [1790145839, 3595883733]) (.prime (.palette 4 7 [67, 74, 83, 98, 160] [3325314133, 307373751]) (.composite (.prime (.palette 4 7 [66, 70, 74, 82, 102] [821270537, 2290724979]) .size)))))))))))) .size)) _ (by decide) (by decide) (by decide)

theorem node3914 : (⟨[⟨3,1,true⟩,⟨11,1,true⟩,⟨13,2,true⟩,⟨17,2,true⟩],21,8⟩ : Box).ClosedBelow (10^21) :=
  sound (cuts := []) (by simp) (.composite (.prime (.exponent 4 (.composite (.composite (.prime (.exponent 5 (.prime (.exponent 6 (.composite (.composite (.prime (.palette 4 7 [168, 270, 678, 9787] [1039990621, 7369182927]) (.composite (.prime (.palette 4 7 [164, 257, 601, 6832] [4727045897, 3366856179]) (.prime (.palette 4 7 [162, 245, 529, 4748] [2580619219, 7545027393]) (.composite (.prime (.palette 4 7 [158, 229, 451, 3347] [4784568671, 4919971077]) (.composite (.composite (.prime (.palette 4 7 [154, 212, 396, 2347] [7564424909, 7489116063]) (.composite (.composite (.prime (.palette 4 7 [150, 202, 352, 1752] [5215542083, 6200971281]) (.prime (.palette 4 7 [148, 194, 321, 1416] []) .ratio))))))))))))))) (.exponent 6 (.palette 4 7 [62, 71, 86, 121, 315] [15751200367, 103945067829]) .size)) (.composite (.composite (.prime (.exponent 6 (.composite (.prime (.palette 4 7 [157, 242, 550, 5724] [4432782731, 9013058217]) (.prime (.palette 4 7 [155, 231, 484, 3978] [9946093897, 10309692339]) (.composite (.prime (.palette 4 7 [152, 216, 413, 2804] [9361253933, 6815910591]) (.composite (.composite (.prime (.palette 4 7 [147, 200, 363, 1967] [8069472407, 8828501229]) (.composite (.composite (.prime (.palette 4 7 [143, 191, 322, 1468] [8707802009, 1469605923]) .ratio))))))))))) (.exponent 6 (.palette 4 7 [58, 63, 72, 90, 154] [1824659143, 49265796861]) .size)) (.composite (.prime (.exponent 6 (.prime (.palette 4 7 [151, 223, 460, 3590] [9970229189, 10961345223]) (.composite (.prime (.palette 4 7 [148, 208, 392, 2530] [9410875801, 9450111267]) (.composite (.composite (.prime (.palette 4 7 [143, 193, 344, 1775] [652300699, 4020811353]) .ratio)))))) (.exponent 6 (.palette 4 7 [56, 59, 64, 71, 87] [155746238527, 302177964069]) .size)) (.prime (.exponent 6 (.palette 4 7 [116, 146, 205, 383, 2412] []) .size) (.composite (.prime (.exponent 6 (.composite (.composite (.prime (.palette 4 7 [139, 184, 322, 1548] [13251494557, 533126799]) .ratio))) .size) .ratio))))))))) (.exponent 5 (.palette 4 7 [56, 63, 72, 88, 125, 337] []) .size)) (.prime (.exponent 5 (.composite (.composite (.prime (.exponent 6 (.composite (.prime (.exponent 7 (.palette 4 7 [154, 237, 532, 5355] [498799406689, 245960025147]) (.palette 4 7 [61, 68, 83, 130] [1928422265, 12717329859])) (.prime (.palette 4 7 [152, 226, 468, 3721] [1873382171, 11231247321]) (.composite (.prime (.palette 4 7 [149, 211, 400, 2623] [876709831, 10554475005]) (.composite (.composite (.prime (.palette 4 7 [145, 195, 351, 1840] [11171818117, 13071899655]) .ratio)))))))) (.exponent 6 (.palette 4 7 [57, 62, 71, 87, 144] [200476158101, 70566326199]) .size)) (.composite (.prime (.exponent 6 (.prime (.palette 4 7 [149, 218, 445, 3358] [12483679375, 3619265301]) (.composite (.prime (.palette 4 7 [145, 204, 380, 2367] [11112783371, 10097257257]) (.composite (.composite (.prime (.palette 4 7 [141, 189, 333, 1660] [10401803921, 5398206795]) .ratio)))))) (.palette 5 7 [55, 58, 63, 69, 81] [245354621])) (.prime (.exponent 6 (.palette 4 7 [115, 144, 201, 371, 2257] []) .size) .ratio)))))) (.exponent 5 (.composite (.composite (.prime (.palette 4 7 [59, 65, 75, 95, 172] [10029590615, 3017828205]) (.composite (.prime (.palette 4 7 [58, 63, 69, 79, 108] [2781097051, 110907225]) (.palette 5 7 [55, 57, 61, 63, 66, 72] [6912531731])))))) .size)) (.composite (.composite (.prime (.exponent 5 (.composite (.prime (.exponent 6 (.prime (.palette 4 7 [142, 206, 407, 2813] [3675889597, 13170738159]) (.composite (.prime (.palette 4 7 [139, 192, 347, 1983] [4461919601, 17177892075]) .ratio))) (.palette 4 7 [53, 56, 59, 63, 68] [346086695, 326616093])) (.prime (.exponent 6 (.palette 4 7 [111, 137, 189, 339, 1891] []) .size) .ratio))) (.exponent 5 (.palette 5 7 [51, 54, 57, 61, 66, 76] [7384234955]) .size)) (.composite (.prime (.exponent 5 (.prime (.exponent 6 (.palette 4 7 [108, 134, 183, 322, 1706] []) .size) .ratio) .size) .ratio))))))))) (.exponent 4 (.composite (.composite (.prime (.exponent 5 (.prime (.palette 4 7 [66, 77, 95, 141, 425] [2662595639, 4783001373]) (.composite (.composite (.prime (.palette 4 7 [64, 71, 85, 114, 248] [1626255077, 6627175479]) (.composite (.prime (.palette 4 7 [62, 69, 78, 95, 156] [5286698209, 1070347563]) (.prime (.palette 4 7 [62, 66, 72, 79, 104] [2092949003, 4315226841]) .size))))))) .size) (.prime (.exponent 5 (.composite (.composite (.prime (.palette 5 7 [63, 70, 83, 111, 232] [3269166175]) (.composite (.prime (.palette 4 7 [62, 68, 77, 92, 146] [7799876675, 3807443217]) (.prime (.palette 4 7 [61, 65, 70, 77, 98] [3737821105, 5479988139]) .size)))))) .size) (.composite (.composite (.prime (.exponent 5 (.composite (.prime (.palette 4 7 [59, 65, 72, 84, 122] [3659973689, 4372286883]) (.prime (.palette 4 7 [59, 62, 66, 70, 82] [3709386547, 5706434049]) .size))) .size) (.composite (.prime (.exponent 5 (.prime (.palette 4 7 [58, 61, 64, 67, 74] [2316943799, 10363086333]) .size) .size) .size))))))))) .size)) (.composite (.composite (.prime (.exponent 4 (.prime (.exponent 5 (.composite (.composite (.prime (.exponent 6 (.composite (.prime (.palette 4 7 [146, 219, 474, 4247] [2098816483, 7480455921]) (.prime (.palette 4 7 [144, 209, 417, 2951] [9627179921, 13995912267]) (.composite (.prime (.palette 4 7 [141, 195, 356, 2080] [9854389909, 3734718903]) .ratio))))) (.exponent 6 (.palette 4 7 [55, 59, 65, 77, 114] [280414012799, 286237514853]) .size)) (.composite (.prime (.exponent 6 (.prime (.palette 4 7 [140, 202, 396, 2663] [9150983917, 11493902079]) (.composite (.prime (.palette 4 7 [137, 189, 338, 1877] [15312418913, 14756956731]) .ratio))) (.palette 4 7 [52, 55, 58, 61, 64] [420741431, 141796557])) .ratio))))) (.exponent 5 (.composite (.composite (.prime (.exponent 6 (.palette 4 7 [57, 61, 69, 85, 137] [134273320133, 63890768871]) .size) (.palette 5 7 [53, 55, 59, 64, 71, 85] [773098601])))) .size)) (.composite (.composite (.prime (.exponent 5 (.composite (.prime (.exponent 6 (.palette 4 7 [107, 134, 191, 362, 2231] [18949946173, 16698431151]) .size) .ratio)) .size) .ratio)))) (.exponent 4 (.palette 4 7 [49, 53, 57, 62, 71, 88, 146] []) .size)) (.prime (.exponent 4 (.composite (.composite (.prime (.exponent 5 (.composite (.prime (.exponent 6 (.palette 5 7 [105, 132, 186, 350, 2087] [18236434103]) .size) .ratio)) .size) .ratio))) (.exponent 4 (.composite (.composite (.prime (.exponent 5 (.palette 4 7 [50, 53, 56, 59, 63, 67] [10207463329, 4249976571]) .size) .size))) .size)) .ratio)))))) _ (by decide) (by decide) (by decide)

theorem node3915 : (⟨[⟨3,1,true⟩,⟨11,1,true⟩,⟨13,2,true⟩,⟨17,2,true⟩],19,8⟩ : Box).ClosedBelow (10^21) :=
  sound (cuts := [(⟨[⟨3,1,true⟩,⟨11,1,true⟩,⟨13,2,true⟩,⟨17,2,true⟩,⟨19,1,true⟩,⟨23,1,false⟩],25,6⟩ : Box),(⟨[⟨3,1,true⟩,⟨11,1,true⟩,⟨13,2,true⟩,⟨17,2,true⟩],21,8⟩ : Box)]) (List.forall_mem_cons.mpr ⟨node3913,(List.forall_mem_cons.mpr ⟨node3914,(by simp)⟩)⟩) (.prime (.exponent 4 (.composite (.prime (.cut 0) (.composite (.composite (.prime (.exponent 5 (.prime (.exponent 6 (.composite (.composite (.prime (.palette 5 7 [177, 288, 746, 11847] [4165681817]) (.composite (.prime (.exponent 7 (.palette 4 7 [172, 274, 662, 8271] [95104646869, 30781395063]) (.palette 4 7 [68, 79, 103, 201] [6108143309, 961238943])) (.prime (.palette 5 7 [170, 261, 582, 5747] [6393996503]) (.composite (.prime (.exponent 7 (.palette 4 7 [166, 244, 497, 4051] [207447336307, 216331481889]) (.palette 4 7 [63, 67, 72, 86] [4964585981, 4602797487])) (.composite (.composite (.prime (.palette 4 7 [161, 226, 436, 2842] [3070936393, 5250668211]) (.composite (.composite (.prime (.palette 4 7 [157, 216, 388, 2121] [7585252231, 6325573437]) (.prime (.palette 4 7 [156, 207, 353, 1714] []) (.composite (.composite (.prime (.palette 4 7 [152, 196, 323, 1324] [754886687, 3123137349]) (.composite (.prime (.palette 4 7 [150, 191, 297, 1068] [5817074299, 1731777273]) .ratio)))))))))))))))))))) (.exponent 6 (.palette 4 7 [65, 75, 91, 134, 382] [78260963459, 238578184593]) .size)) (.composite (.composite (.prime (.exponent 6 (.palette 4 7 [124, 165, 258, 606, 6929] []) (.exponent 6 (.palette 4 7 [60, 66, 77, 99, 187] [74099661371, 103570849017]) .size)) (.composite (.prime (.exponent 6 (.prime (.palette 4 7 [158, 238, 506, 4345] [4558239073, 9811558971]) (.composite (.prime (.palette 4 7 [155, 222, 432, 3063] [10676780837, 5120842599]) (.composite (.composite (.prime (.palette 4 7 [150, 206, 379, 2148] [9254388863, 694528101]) (.composite (.composite (.prime (.palette 4 7 [146, 196, 337, 1604] [2170300721, 1967671467]) (.prime (.palette 4 7 [145, 188, 307, 1296] []) .ratio)))))))))) (.exponent 6 (.palette 4 7 [58, 62, 69, 79, 105] [46697647379, 331557794433]) .size)) (.prime (.exponent 6 (.palette 4 7 [121, 153, 219, 422, 2920] []) (.palette 4 7 [57, 59, 62, 64, 67] [12713051, 73583577])) (.composite (.prime (.exponent 6 (.composite (.composite (.prime (.palette 4 7 [145, 197, 354, 1874] [4595971289, 7594303203]) (.composite (.composite (.prime (.palette 4 7 [141, 188, 315, 1399] [10052156663, 12526181901]) (.prime (.palette 4 7 [140, 180, 287, 1131] []) .ratio))))))) .size) (.composite (.composite (.prime (.exponent 6 (.composite (.composite (.prime (.palette 4 7 [137, 180, 296, 1240] [10654303637, 10986009399]) .ratio))) .size) .ratio)))))))))))) (.exponent 5 (.palette 4 7 [58, 66, 76, 93, 138, 408] []) .size)) (.prime (.exponent 5 (.composite (.composite (.prime (.exponent 6 (.palette 4 7 [123, 162, 252, 586, 6482] []) (.exponent 6 (.palette 4 7 [59, 65, 75, 96, 175] [310844854129, 298432360683]) .size)) (.composite (.prime (.exponent 6 (.prime (.palette 4 7 [156, 233, 489, 4065] [5701232867, 8959340529]) (.composite (.prime (.palette 4 7 [152, 217, 418, 2865] [2388515503, 4084107381]) (.composite (.composite (.prime (.palette 5 7 [148, 201, 367, 2010] [9412404157]) (.composite (.composite (.prime (.palette 4 7 [144, 192, 326, 1500] [9069506899, 3253441473]) (.prime (.palette 4 7 [143, 184, 297, 1212] []) .ratio)))))))))) (.exponent 6 (.palette 4 7 [57, 61, 67, 76, 99] [484342852921, 191259266307]) .size)) (.prime (.exponent 6 (.palette 4 7 [119, 151, 214, 408, 2732] []) .size) (.composite (.prime (.exponent 6 (.composite (.composite (.prime (.palette 4 7 [143, 192, 342, 1753] [4355130571, 7132184937]) (.composite (.composite (.prime (.palette 4 7 [139, 183, 304, 1309] [13272942757, 13193390439]) .ratio)))))) .size) (.composite (.composite (.prime (.exponent 6 .ratio .size) .ratio))))))))))) (.exponent 5 (.composite (.composite (.prime (.palette 5 7 [62, 68, 80, 105, 209] [1993588363]) (.composite (.prime (.palette 4 7 [60, 66, 74, 87, 131] [1581383711, 6993211077]) (.prime (.palette 4 7 [60, 64, 68, 73, 88] [8358045637, 2516300199]) .size)))))) .size)) (.composite (.composite (.prime (.exponent 5 (.palette 4 7 [97, 116, 149, 220, 448, 3406] []) (.exponent 5 (.palette 5 7 [53, 56, 60, 66, 73, 92] [11468304079]) .size)) (.composite (.prime (.exponent 5 (.prime (.exponent 6 (.palette 4 7 [113, 140, 195, 355, 2066] []) .size) (.composite (.prime (.exponent 6 .ratio .size) .ratio))) .size) .ratio))))))))))) (.exponent 4 (.composite (.prime (.exponent 5 (.composite (.composite (.prime (.palette 4 7 [76, 95, 130, 234, 1274] [3344416279, 3994436781]) (.prime (.exponent 6 (.palette 4 7 [75, 89, 116, 192, 786] [34283222981, 5062457799]) .size) (.composite (.composite (.prime (.palette 4 7 [72, 83, 104, 156, 459] [3287745599, 2464328421]) (.composite (.prime (.palette 5 7 [71, 80, 96, 130, 288] [360805411]) (.prime (.palette 5 7 [70, 77, 88, 108, 193] [1873234001]) (.composite (.prime (.palette 5 7 [69, 74, 79, 91, 124] [664511317]) (.composite (.composite (.prime (.exponent 6 (.palette 4 7 [67, 69, 73, 76, 82] [5474461135, 147810450645]) .size) .size))))))))))))))) (.exponent 5 (.palette 4 7 [38, 40, 43, 46, 48, 55] [52446903085, 90328718799]) .size)) (.composite (.composite (.prime (.exponent 5 (.prime (.exponent 6 (.palette 4 7 [71, 84, 108, 171, 623] [73672860431, 16486025877]) .size) (.composite (.composite (.prime (.exponent 6 (.palette 4 7 [69, 79, 96, 139, 364] []) .size) (.composite (.prime (.palette 5 7 [67, 76, 89, 116, 228] [1951314361]) (.prime (.palette 4 7 [67, 73, 82, 96, 153] [68512307, 1849832289]) (.composite (.prime (.palette 4 7 [66, 69, 73, 81, 98] [1483606543, 4097042181]) .size))))))))) .size) (.prime (.exponent 5 (.composite (.composite (.prime (.palette 4 7 [68, 77, 94, 134, 341] [4427885047, 4479825933]) (.composite (.prime (.palette 4 7 [67, 74, 87, 112, 213] [1991138939, 4443721209]) (.prime (.palette 4 7 [66, 72, 80, 93, 143] [3555172249, 2835260451]) (.composite (.prime (.palette 4 7 [65, 68, 72, 78, 92] [3718959293, 1777840623]) .size)))))))) .size) (.composite (.composite (.prime (.exponent 5 (.palette 4 7 [59, 64, 71, 82, 102, 179] []) .size) (.composite (.prime (.exponent 5 (.prime (.palette 4 7 [62, 67, 73, 81, 108] [5210710031, 4039899813]) .size) .size) .size))))))))))) (.exponent 4 (.composite (.prime (.exponent 5 (.palette 4 7 [39, 42, 45, 49, 53, 67] [28943925017, 525130659]) .size) .size)) .size))) (.cut 1)) _ (by decide) (by decide) (by decide)

theorem node3916 : (⟨[⟨3,1,true⟩,⟨11,1,true⟩,⟨13,2,true⟩,⟨19,1,true⟩,⟨23,1,false⟩],25,7⟩ : Box).ClosedBelow (10^21) :=
  sound (cuts := []) (by simp) (.exponent 4 (.composite (.composite (.prime (.exponent 5 (.prime (.exponent 6 (.composite (.composite (.prime (.exponent 7 (.palette 5 7 [333, 670, 2645, 148869] []) (.palette 5 7 [135, 201, 434, 4023] [359018563, 402444489])) (.composite (.prime (.exponent 7 (.prime (.palette 5 7 [637, 2346, 103927] [24435451769, 16639014507]) (.composite (.prime (.palette 5 7 [618, 2113, 75744] [27178591261, 24868432983]) (.composite (.composite (.prime (.palette 5 7 [594, 1886, 58360] [4856257639, 14568772917]) (.composite (.composite (.prime (.palette 5 7 [573, 1758, 46165] [27893754313, 27013922139]) (.prime (.palette 5 7 [567, 1650, 38362] []) (.composite (.composite (.prime (.palette 5 7 [549, 1529, 32056] [27100500401, 24634160403]) .ratio))))))))))))) (.palette 5 7 [128, 184, 366, 2534] [387093787, 486670161])) (.prime (.exponent 7 (.palette 5 7 [320, 608, 2064, 72221] []) (.exponent 7 (.palette 5 7 [125, 173, 314, 1679] [586442384803, 482288152809]) .size)) (.composite (.prime (.exponent 7 (.composite (.composite (.prime (.palette 5 7 [567, 1762, 50909] [14915261617, 12364447251]) (.composite (.composite (.prime (.palette 5 7 [548, 1642, 40272] [22179835039, 1776829917]) (.prime (.palette 5 7 [541, 1541, 33465] []) .ratio))))))) (.palette 5 7 [119, 157, 257, 1083] [298539883, 221008449])) (.composite (.composite (.prime (.exponent 7 (.composite (.composite (.prime (.palette 5 7 [526, 1546, 35712] [17301406861, 15475215783]) .ratio))) (.palette 5 7 [112, 140, 212, 673] [167286883, 501860649])) .ratio))))))))))) (.exponent 6 (.composite (.composite (.prime (.palette 5 7 [141, 213, 475, 4802] [1809010801, 5427032403]) (.composite (.prime (.palette 5 7 [137, 202, 421, 3352] [6227796557, 18683389671]) (.prime (.palette 5 7 [136, 193, 370, 2329] [6911807359, 20735422077]) (.composite (.prime (.palette 5 7 [133, 180, 316, 1642] [7214378171, 709105713]) (.composite (.composite (.prime (.palette 5 7 [129, 167, 277, 1152] [19037069729, 15243151587]) .ratio))))))))))) (.exponent 6 (.palette 5 7 [54, 59, 67, 85, 154] []) .size))) (.composite (.composite (.prime (.exponent 6 (.palette 5 7 [207, 310, 600, 2148, 87074] []) (.exponent 6 (.composite (.prime (.palette 5 7 [126, 180, 353, 2353] [6698770133, 20096310399]) (.prime (.palette 5 7 [124, 172, 310, 1635] [16734342871, 20541217413]) (.composite (.prime (.palette 5 7 [121, 160, 265, 1152] [26038883699, 18793028697]) .ratio))))) (.exponent 6 (.palette 5 7 [48, 51, 54, 58, 63] []) .size))) (.composite (.prime (.exponent 6 (.prime (.exponent 7 (.palette 5 7 [299, 554, 1794, 54606] []) (.palette 5 7 [116, 158, 273, 1269] [484269173, 567380319])) (.composite (.prime (.exponent 7 (.palette 5 7 [292, 517, 1532, 38492] [20859887491, 20079156873]) (.palette 5 7 [111, 143, 223, 818] [556860653, 785154759])) .ratio))) (.exponent 6 (.prime (.palette 5 7 [118, 160, 280, 1331] [6044640079, 18133920237]) (.composite (.prime (.palette 5 7 [115, 150, 239, 938] [9394415051, 28183245153]) .ratio))) .size)) (.prime (.exponent 6 (.palette 5 7 [201, 289, 509, 1496, 36702] []) (.exponent 6 (.palette 5 7 [94, 112, 145, 228, 853] [21815624893, 25539405879]) .size)) .ratio))))))) (.exponent 5 (.palette 5 7 [88, 109, 143, 218, 491, 5133] []) (.exponent 5 (.prime (.palette 5 7 [55, 61, 70, 91, 177] [4814977267, 14444931801]) (.palette 5 7 [50, 53, 57, 63, 74, 103] [7258637677, 4025205831])) .size))) (.prime (.exponent 5 (.composite (.composite (.prime (.exponent 6 (.palette 5 7 [204, 305, 587, 2077, 81457] []) (.exponent 6 (.palette 5 7 [99, 123, 176, 341, 2201] [15808427927, 15786018501]) (.palette 5 7 [48, 50, 52, 56, 59] [21880331, 20666913]))) (.composite (.prime (.exponent 6 (.prime (.exponent 7 (.palette 5 7 [294, 542, 1736, 51083] []) (.palette 5 7 [114, 154, 264, 1187] [270228127, 810684381])) (.composite (.prime (.exponent 7 .ratio (.palette 5 7 [109, 140, 216, 766] [372410887, 172776981])) .ratio))) (.exponent 6 (.palette 5 7 [95, 116, 157, 271, 1245] [30677009423, 14540688429]) .size)) .ratio))))) (.exponent 5 (.composite (.composite (.prime (.exponent 6 (.palette 5 7 [102, 129, 187, 373, 2627] []) (.exponent 6 (.palette 5 7 [49, 52, 56, 61, 71] [696031580297, 124482839451]) .size)) (.composite (.prime (.exponent 6 (.prime (.palette 5 7 [124, 172, 311, 1647] [27763095211, 24674004993]) (.composite (.prime (.palette 5 7 [122, 161, 266, 1161] [9187541399, 27562624197]) .ratio))) .size) (.prime (.exponent 6 .ratio .size) .ratio)))))) (.exponent 5 (.palette 5 7 [48, 51, 54, 59, 67, 84] []) .size))) (.composite (.composite (.prime (.exponent 5 (.palette 5 7 [149, 193, 281, 511, 1589, 42799] []) (.exponent 5 (.composite (.prime (.exponent 6 (.palette 5 7 [93, 114, 153, 261, 1156] [22225828897, 25150951011]) .size) .ratio)) .size)) .ratio))))))) (.exponent 4 (.composite (.composite (.prime (.exponent 5 (.prime (.exponent 6 (.composite (.composite (.prime (.palette 5 7 [152, 235, 551, 6472] [7531424297, 7050106491]) (.composite (.prime (.exponent 7 (.palette 5 7 [148, 224, 489, 4518] [171337339429, 514012018287]) (.palette 5 7 [58, 64, 76, 110] [3041581469, 9124744407])) (.prime (.palette 5 7 [146, 214, 430, 3140] [2504113223, 7512339669]) (.composite (.prime (.palette 5 7 [143, 199, 367, 2213] [9566989987, 13156803561]) (.composite (.composite (.prime (.palette 5 7 [139, 185, 322, 1552] [1445066713, 4335200139]) .ratio))))))))))) (.exponent 6 (.palette 5 7 [57, 64, 75, 99, 208] [144859549619, 434578648857]) .size)) (.composite (.composite (.prime (.exponent 6 (.palette 5 7 [110, 141, 211, 447, 3785] []) (.exponent 6 (.palette 5 7 [53, 57, 63, 73, 102] [95177056811, 285531170433]) .size)) (.composite (.prime (.exponent 6 (.prime (.palette 5 7 [136, 195, 374, 2374] [637498993, 1912496979]) (.composite (.prime (.palette 5 7 [133, 181, 319, 1673] [11001142517, 12601709151]) .ratio))) .size) (.prime (.exponent 6 (.palette 5 7 [107, 132, 179, 311, 1595] []) .size) .ratio))))))) (.exponent 5 (.palette 5 7 [52, 58, 65, 76, 102, 223] []) .size)) (.prime (.exponent 5 (.composite (.composite (.prime (.exponent 6 (.palette 5 7 [109, 139, 206, 433, 3541] []) (.palette 5 7 [53, 56, 62, 71, 95] [427540609, 246344067])) (.composite (.prime (.exponent 6 (.prime (.palette 5 7 [134, 190, 361, 2221] [12310905107, 15170882361]) (.composite (.prime (.palette 5 7 [131, 177, 309, 1565] [18671452063, 12490690269]) .ratio))) .size) (.prime (.exponent 6 (.palette 5 7 [106, 129, 175, 301, 1492] []) .size) .ratio)))))) (.exponent 5 (.composite (.composite (.prime (.palette 5 7 [54, 59, 65, 77, 114] [11852935483, 3401812209]) (.palette 5 7 [51, 53, 56, 60, 65, 71] [4439190631, 13317571893])))) .size)) (.composite (.composite (.prime (.exponent 5 (.palette 5 7 [88, 103, 128, 179, 331, 1860] []) .size) .ratio))))))) (.exponent 4 (.composite (.composite (.prime (.exponent 5 (.prime (.palette 5 7 [61, 69, 82, 115, 281] [5047628443, 3969637329]) (.composite (.composite (.prime (.palette 5 7 [59, 64, 74, 93, 164] [7852850209, 1212054627]) (.composite (.prime (.palette 5 7 [57, 62, 68, 78, 103] [7904273213, 1366323639]) (.palette 5 7 [54, 57, 60, 62, 65, 69] [51009733, 153029199]))))))) .size) (.prime (.exponent 5 (.composite (.composite (.prime (.palette 5 7 [58, 63, 72, 90, 153] [3573741731, 10721225193]) (.composite (.prime (.palette 5 7 [57, 61, 67, 75, 96] [1771653367, 5314960101]) .size))))) .size) (.composite (.composite (.prime (.exponent 5 (.palette 5 7 [52, 55, 58, 63, 69, 80] []) .size) .size))))))) .size))) _ (by decide) (by decide) (by decide)

theorem node3917 : (⟨[⟨3,1,true⟩,⟨11,1,true⟩,⟨13,2,true⟩,⟨17,1,false⟩],19,8⟩ : Box).ClosedBelow (10^21) :=
  sound (cuts := [(⟨[⟨3,1,true⟩,⟨11,1,true⟩,⟨13,2,true⟩,⟨17,1,true⟩,⟨19,1,true⟩,⟨23,1,true⟩,⟨29,1,false⟩],31,5⟩ : Box),(⟨[⟨3,1,true⟩,⟨11,1,true⟩,⟨13,2,true⟩,⟨17,1,true⟩,⟨19,1,true⟩,⟨23,1,true⟩,⟨31,1,false⟩],33,5⟩ : Box),(⟨[⟨3,1,true⟩,⟨11,1,true⟩,⟨13,2,true⟩,⟨17,1,true⟩,⟨19,1,true⟩,⟨23,2,false⟩],25,6⟩ : Box),(⟨[⟨3,1,true⟩,⟨11,1,true⟩,⟨13,2,true⟩,⟨17,1,true⟩,⟨19,1,true⟩],25,7⟩ : Box),(⟨[⟨3,1,true⟩,⟨11,1,true⟩,⟨13,2,true⟩,⟨17,1,true⟩,⟨19,2,false⟩],21,7⟩ : Box),(⟨[⟨3,1,true⟩,⟨11,1,true⟩,⟨13,2,true⟩,⟨17,1,true⟩],21,8⟩ : Box),(⟨[⟨3,1,true⟩,⟨11,1,true⟩,⟨13,2,true⟩,⟨17,2,true⟩],19,8⟩ : Box)]) (List.forall_mem_cons.mpr ⟨node3906,(List.forall_mem_cons.mpr ⟨node3905,(List.forall_mem_cons.mpr ⟨node3907,(List.forall_mem_cons.mpr ⟨node3908,(List.forall_mem_cons.mpr ⟨node3910,(List.forall_mem_cons.mpr ⟨node3912,(List.forall_mem_cons.mpr ⟨node3915,(by simp)⟩)⟩)⟩)⟩)⟩)⟩)⟩) (.exponent 3 (.prime (.exponent 4 (.composite (.prime (.exponent 5 (.composite (.composite (.prime (.cut 0) (.prime (.cut 1) (.composite (.composite (.prime (.exponent 6 (.palette 5 7 [230, 355, 717, 2805, 148539] []) (.exponent 6 (.composite (.prime (.palette 5 7 [144, 215, 461, 4014] [11776276241]) (.prime (.palette 5 7 [142, 205, 405, 2789] [10400770987]) (.composite (.prime (.palette 5 7 [139, 191, 346, 1966] [14059536023]) (.composite (.composite (.prime (.palette 5 7 [135, 177, 304, 1379] [15490037237]) (.composite (.composite (.prime (.palette 5 7 [131, 169, 270, 1029] [10596678299]) (.prime (.palette 5 7 [130, 162, 246, 832] []) (.composite (.composite (.prime (.palette 5 7 [127, 154, 225, 642] []) (.palette 5 7 [112, 125, 150, 207, 518] [2305984441])))))))))))))))) (.exponent 6 (.palette 5 7 [54, 58, 64, 75, 108] []) .size))) (.composite (.prime (.exponent 6 (.prime (.exponent 7 (.palette 5 7 [342, 662, 2344, 93151] []) (.exponent 7 (.palette 5 7 [133, 189, 357, 2166] [190390861361]) .size)) (.composite (.prime (.exponent 7 (.composite (.composite (.prime (.palette 5 7 [618, 2001, 65664] [19907483819]) (.composite (.composite (.prime (.palette 5 7 [596, 1865, 51943] [16154159813]) (.prime (.palette 5 7 [589, 1750, 43164] []) (.composite (.composite (.prime (.palette 5 7 [571, 1622, 36068] [21456734221]) (.composite (.prime (.palette 5 7 [560, 1554, 30589] [15937993697]) (.prime (.palette 5 7 [555, 1473, 26167] [14104059439]) (.composite (.composite (.prime (.palette 5 7 [541, 1382, 21463] [17551906153]) (.composite (.prime (.palette 5 7 [532, 1302, 17480] [7181821469]) .ratio)))))))))))))))))) (.palette 5 7 [127, 171, 291, 1397] [418682441])) (.composite (.composite (.prime (.exponent 7 (.composite (.composite (.prime (.palette 5 7 [573, 1756, 46063] [15588373727]) (.prime (.palette 5 7 [566, 1648, 38277] []) (.composite (.composite (.prime (.palette 5 7 [549, 1528, 31985] [3450833719]) (.composite (.prime (.palette 5 7 [538, 1463, 27126] [17802368243]) (.prime (.palette 5 7 [533, 1387, 23204] [18100600381]) (.composite (.composite (.prime (.palette 5 7 [519, 1301, 19033] [13820773387]) .ratio))))))))))))) (.palette 5 7 [120, 152, 241, 869] [352893041])) (.composite (.composite (.prime (.exponent 7 (.palette 5 7 [316, 546, 1562, 34385] [26111789611]) (.exponent 7 (.palette 5 7 [114, 140, 203, 582] [1785103634129]) .size)) (.prime (.palette 5 7 [313, 524, 1424, 27790] []) (.composite (.composite (.prime (.exponent 7 (.palette 5 7 [306, 498, 1302, 21458] []) (.palette 5 7 [107, 122, 159, 320] [509588321])) (.composite (.prime (.exponent 7 (.palette 5 7 [301, 484, 1199, 17322] [35077209679]) (.palette 5 7 [103, 116, 142, 243] [321948089])) .ratio))))))))))))))) (.exponent 6 (.palette 5 7 [107, 135, 192, 366, 2271] [20756395969]) .size)) (.prime (.exponent 6 (.palette 5 7 [223, 330, 608, 1954, 62610] []) (.exponent 6 (.palette 5 7 [105, 129, 173, 298, 1456] [124418521]) .size)) (.composite (.prime (.exponent 6 (.composite (.composite (.prime (.exponent 7 (.composite (.composite (.prime (.palette 5 7 [547, 1640, 40182] [12290412281]) (.prime (.palette 5 7 [541, 1539, 33391] []) (.composite (.composite (.prime (.palette 5 7 [524, 1427, 27902] [19141762657]) (.composite (.prime (.palette 5 7 [514, 1367, 23663] [2362965509]) (.prime (.palette 5 7 [510, 1296, 20242] [19364965963]) .ratio)))))))))) (.palette 5 7 [116, 145, 225, 758] [530679863])) (.composite (.composite (.prime (.exponent 7 (.palette 5 7 [305, 522, 1459, 29995] [24812968333]) (.exponent 7 (.palette 5 7 [110, 134, 189, 508] [1671575427287]) .size)) (.prime (.palette 5 7 [302, 500, 1330, 24242] []) (.composite (.composite (.prime (.exponent 7 (.palette 5 7 [295, 476, 1216, 18719] []) (.palette 5 7 [103, 117, 148, 279] [8549063])) .ratio)))))))))) (.exponent 6 (.composite (.composite (.prime (.palette 5 7 [119, 151, 239, 854] [7672693517]) (.composite (.composite (.prime (.palette 5 7 [116, 144, 212, 638] [3505285379]) (.prime (.palette 5 7 [115, 138, 194, 515] []) (.composite (.composite (.prime (.palette 5 7 [113, 131, 177, 398] [4365043963]) .ratio)))))))))) .size)) (.composite (.composite (.prime (.exponent 6 (.composite (.composite (.prime (.exponent 7 (.palette 5 7 [296, 502, 1374, 26599] [20285603767]) (.palette 5 7 [106, 128, 178, 450] [262784693])) (.prime (.palette 5 7 [293, 481, 1252, 21498] []) .ratio)))) (.exponent 6 (.palette 5 7 [97, 109, 133, 188, 501] [833035801]) .size)) (.composite (.composite (.prime (.exponent 6 (.prime (.palette 5 7 [286, 464, 1187, 19312] []) .ratio) (.exponent 6 (.prime (.palette 5 7 [103, 119, 154, 327] []) .ratio) .size)) .ratio)))))))))))))))))) (.cut 2)) (.cut 3))) (.cut 4)) (.cut 5)) (.exponent 3 (.cut 6) (.exponent 3 (.prime (.exponent 4 (.composite (.prime (.exponent 5 (.composite (.composite (.prime (.palette 4 7 [77, 98, 135, 247, 1424] []) (.prime (.exponent 6 (.palette 4 7 [76, 92, 121, 203, 878] [35109759151, 8904706677]) .size) (.composite (.composite (.prime (.palette 5 7 [74, 86, 108, 165, 513] [3044912413]) (.composite (.prime (.palette 4 7 [72, 82, 100, 137, 322] [2837316041, 3243565107]) (.prime (.palette 4 7 [72, 80, 92, 114, 216] [146139667, 277572609]) (.composite (.prime (.palette 4 7 [70, 76, 82, 96, 139] [211749023, 2049025221]) (.composite (.composite (.prime (.palette 4 7 [69, 71, 75, 80, 92] [2817806477, 2716806879]) .size))))))))))))))) (.exponent 5 (.palette 4 7 [39, 41, 44, 47, 51, 61] [53050086647, 80009862669]) .size)) (.composite (.composite (.prime (.palette 4 7 [63, 73, 87, 112, 180, 696] []) (.prime (.exponent 5 (.composite (.composite (.prime (.palette 5 7 [69, 79, 98, 142, 381] [1864698629]) (.composite (.prime (.palette 4 7 [68, 76, 90, 118, 239] [251284753, 1893757131]) (.prime (.palette 4 7 [67, 74, 83, 99, 160] [2514448811, 4308012297]) (.composite (.prime (.palette 4 7 [66, 70, 74, 83, 103] [3549201559, 2900749293]) .size)))))))) .size) (.composite (.composite (.prime (.exponent 5 (.palette 4 7 [61, 66, 73, 85, 108, 200] []) .size) (.composite (.prime (.exponent 5 (.prime (.exponent 6 (.palette 4 7 [64, 69, 75, 86, 121] []) .size) (.palette 5 7 [60, 63, 65, 68, 72, 77] [3815945743])) .size) .ratio))))))))))) (.exponent 4 (.composite (.prime (.palette 5 7 [40, 43, 47, 50, 56, 74] [2198622379]) .size)) .size)) (.composite (.prime (.exponent 4 (.composite (.composite (.prime (.palette 4 7 [61, 70, 83, 105, 164, 575] []) (.prime (.exponent 5 (.composite (.composite (.prime (.palette 4 7 [67, 76, 92, 129, 315] [2008231417, 1400191299]) (.composite (.prime (.palette 4 7 [65, 73, 85, 107, 197] [1526007989, 118393623]) (.prime (.palette 4 7 [65, 70, 78, 89, 132] [1864504183, 3388673421]) .ratio)))))) .size) (.composite (.composite (.prime (.exponent 5 (.composite (.prime (.palette 4 7 [63, 70, 80, 98, 165] [1169492687, 3697994709]) (.prime (.palette 5 7 [63, 67, 73, 82, 111] [2087596789]) .ratio))) .size) (.composite (.prime (.exponent 5 (.prime (.palette 4 7 [61, 66, 71, 78, 100] [5757904193, 1399080411]) .size) .size) .size))))))))) .size) (.composite (.composite (.prime (.palette 4 7 [53, 58, 64, 71, 85, 115, 249] []) (.prime (.exponent 4 (.composite (.composite (.prime (.exponent 5 (.composite (.prime (.palette 4 7 [59, 65, 72, 85, 122] [4240064071, 2968498557]) .ratio)) .size) .ratio))) .size) .size))))))) (.exponent 3 (.prime (.exponent 4 (.composite (.prime (.exponent 5 (.palette 4 7 [41, 44, 48, 52, 60, 83] [29526202913, 48886572411]) .size) .size)) .size) .size) .size)))) _ (by decide) (by decide) (by decide)

theorem node3918 : (⟨[⟨3,1,true⟩,⟨11,1,true⟩,⟨13,4,true⟩],15,9⟩ : Box).ClosedBelow (10^21) :=
  sound (cuts := []) (by simp) (.composite (.prime (.exponent 3 (.prime (.exponent 4 (.composite (.prime (.exponent 5 (.composite (.composite (.prime (.exponent 6 (.palette 4 7 [86, 112, 162, 323, 2435] [62741957309, 25892149743]) (.palette 4 7 [44, 48, 52, 60, 83] [541097761, 1777788027])) (.prime (.exponent 6 (.palette 4 7 [85, 105, 144, 265, 1502] [6262867831, 32224348557]) .size) (.composite (.composite (.prime (.exponent 6 (.palette 4 7 [82, 98, 129, 215, 878] []) .size) (.composite (.prime (.exponent 6 (.palette 4 7 [80, 94, 119, 180, 551] [27477970241, 23321511387]) .size) (.prime (.exponent 6 (.palette 4 7 [80, 91, 110, 150, 370] []) .size) (.composite (.prime (.exponent 6 (.palette 4 7 [78, 87, 99, 126, 237] [48541774823, 78770174301]) .size) (.composite (.composite (.prime (.exponent 6 (.palette 4 7 [76, 82, 90, 105, 157] [75005053157, 61863152679]) .size) (.composite (.composite (.prime (.exponent 6 (.palette 5 7 [75, 79, 83, 91, 114] [80861739179]) .size) .ratio)))))))))))))))))) (.exponent 5 (.palette 4 7 [42, 46, 51, 57, 67, 105] [6674552447, 32379293349]) .size)) (.composite (.composite (.prime (.exponent 5 (.prime (.exponent 6 (.palette 4 7 [81, 99, 134, 236, 1191] [7916952997, 42666377319]) .size) (.composite (.composite (.prime (.exponent 6 (.palette 4 7 [78, 92, 120, 192, 697] []) .size) (.composite (.prime (.exponent 6 (.palette 4 7 [77, 89, 110, 160, 437] [86837085827, 99027301329]) .size) (.prime (.palette 5 7 [76, 86, 101, 133, 293] [50116849]) (.composite (.prime (.palette 4 7 [75, 82, 91, 112, 188] [500881781, 157296087]) .ratio))))))))) .size) (.prime (.exponent 5 (.composite (.composite (.prime (.exponent 6 (.palette 4 7 [77, 91, 117, 185, 652] []) .size) (.composite (.prime (.palette 5 7 [76, 88, 108, 155, 408] [2817822793]) (.prime (.palette 4 7 [75, 85, 99, 129, 274] [432069011, 259773057]) (.composite (.prime (.exponent 6 (.palette 4 7 [74, 80, 89, 108, 176] [52572092959, 50715681093]) .size) .ratio)))))))) .size) (.composite (.composite (.prime (.exponent 5 (.palette 4 7 [66, 73, 84, 102, 142, 342] []) .size) (.composite (.prime (.exponent 5 (.prime (.palette 4 7 [71, 79, 90, 112, 207] [3295573381, 2900144007]) .ratio) .size) .ratio))))))))))) (.exponent 4 (.composite (.prime (.exponent 5 (.palette 4 7 [44, 48, 53, 60, 74, 128] [32330795155, 17367769089]) .size) (.composite (.composite (.prime (.palette 5 7 [42, 45, 47, 50, 54, 62] [1466254057]) .size))))) .size)) (.composite (.prime (.exponent 4 (.composite (.composite (.prime (.exponent 5 (.prime (.exponent 6 (.palette 4 7 [78, 95, 125, 215, 984] [83159263001, 89549045667]) .size) (.composite (.composite (.prime (.palette 5 7 [75, 88, 112, 174, 575] [52512443]) (.composite (.prime (.exponent 6 (.palette 4 7 [74, 85, 104, 145, 361] [36586868911, 44704373877]) .size) (.prime (.palette 4 7 [73, 82, 95, 121, 242] [343600277, 2861281719]) .ratio))))))) .size) (.prime (.exponent 5 (.composite (.composite (.prime (.exponent 6 (.palette 4 7 [74, 87, 110, 168, 538] [63884136433, 34489110123]) .size) (.composite (.prime (.palette 5 7 [73, 83, 101, 141, 337] [3319600589]) (.prime (.palette 5 7 [72, 81, 93, 117, 227] [2687736319]) .ratio)))))) .size) (.composite (.composite (.prime (.exponent 5 (.composite (.prime (.exponent 6 (.palette 4 7 [70, 80, 96, 129, 283] [62177731223, 142826116077]) .size) (.prime (.palette 4 7 [70, 77, 88, 107, 190] [2870359309, 294728031]) .ratio))) .size) .ratio))))))) .size) (.composite (.composite (.prime (.exponent 4 (.prime (.exponent 5 (.composite (.composite (.prime (.exponent 6 (.palette 4 7 [71, 82, 102, 150, 427] [121286160019, 23990602113]) .size) (.composite (.prime (.palette 4 7 [70, 79, 94, 125, 267] [1895323943, 4123624221]) .ratio))))) .size) (.composite (.composite (.prime (.exponent 5 (.composite (.prime (.palette 4 7 [67, 75, 88, 115, 224] [4860963269, 4264144263]) .ratio)) .size) .ratio)))) .size) (.prime (.exponent 4 (.composite (.composite (.prime (.exponent 5 .ratio .size) .ratio))) .size) .ratio))))))) (.exponent 3 (.prime (.exponent 4 (.composite (.prime (.exponent 5 (.palette 5 7 [45, 49, 55, 63, 78, 143] [13726902233]) .size) (.composite (.composite (.prime (.exponent 5 (.palette 5 7 [43, 46, 49, 52, 57, 70] [40759215371]) .size) .size))))) .size) (.composite (.prime (.exponent 4 (.composite (.composite (.prime (.exponent 5 (.palette 4 7 [42, 44, 46, 48, 52, 57] [7106812183, 27743161581]) .size) .size))) .size) .size))) .size)) (.prime (.exponent 3 (.composite (.prime (.exponent 4 (.composite (.composite (.prime (.exponent 5 (.prime (.exponent 6 (.palette 5 7 [76, 92, 121, 203, 880] [66601489363, 85743565689]) .size) (.composite (.composite (.prime (.exponent 6 (.palette 5 7 [74, 86, 108, 165, 515] []) .size) (.composite (.prime (.palette 5 7 [72, 83, 100, 138, 323] [2194312133, 3018533199]) (.prime (.palette 5 7 [72, 80, 92, 115, 217] [3252754471, 2629457013]) .ratio))))))) .size) (.prime (.exponent 5 (.composite (.composite (.prime (.exponent 6 (.palette 5 7 [73, 84, 106, 159, 481] []) .size) (.composite (.prime (.exponent 6 (.palette 5 7 [71, 81, 98, 133, 302] [9273534607, 27820603821]) .size) .ratio))))) .size) (.composite (.composite (.prime (.exponent 5 (.palette 5 7 [63, 69, 78, 92, 122, 253] []) .size) .ratio))))))) .size) (.composite (.composite (.prime (.exponent 4 (.prime (.exponent 5 (.composite (.composite (.prime (.exponent 6 (.palette 5 7 [69, 79, 98, 142, 382] []) .size) (.composite (.prime (.palette 5 7 [68, 77, 90, 118, 239] [2471230189, 2661152967]) .ratio))))) .size) .ratio) .size) .ratio))))) .size) (.composite (.prime (.exponent 3 (.composite (.composite (.prime (.exponent 4 (.prime (.exponent 5 (.composite (.composite (.prime (.exponent 6 (.palette 5 7 [67, 76, 92, 129, 315] [200359755061, 167647836063]) .size) .ratio))) .size) .ratio) .size) .ratio))) .size) .ratio))))) _ (by decide) (by decide) (by decide)

theorem node3919 : (⟨[⟨3,1,true⟩,⟨11,1,true⟩,⟨13,2,true⟩],15,9⟩ : Box).ClosedBelow (10^21) :=
  sound (cuts := [(⟨[⟨3,1,true⟩,⟨11,1,true⟩,⟨13,2,true⟩,⟨17,1,false⟩],19,8⟩ : Box),(⟨[⟨3,1,true⟩,⟨11,1,true⟩,⟨13,2,true⟩,⟨19,1,true⟩,⟨23,1,false⟩],25,7⟩ : Box)]) (List.forall_mem_cons.mpr ⟨node3917,(List.forall_mem_cons.mpr ⟨node3916,(by simp)⟩)⟩) (.composite (.prime (.cut 0) (.prime (.exponent 3 (.composite (.prime (.cut 1) (.composite (.composite (.prime (.exponent 4 (.prime (.exponent 5 (.composite (.composite (.prime (.exponent 6 (.palette 5 7 [195, 288, 543, 1850, 64603] []) (.exponent 6 (.palette 5 7 [94, 116, 163, 304, 1746] [30266617349, 11701688847]) .size)) (.composite (.prime (.exponent 6 .ratio (.exponent 6 (.palette 5 7 [91, 109, 145, 241, 988] [20989941101, 14538360903]) .size)) .ratio))))) (.exponent 5 (.composite (.composite (.prime (.exponent 6 (.palette 5 7 [98, 122, 173, 332, 2083] []) .size) (.composite (.prime (.exponent 6 (.palette 5 7 [96, 117, 159, 277, 1306] [22868655211, 31971415233]) .size) .ratio))))) (.exponent 5 (.palette 5 7 [47, 49, 51, 55, 59, 67] []) .size))) .ratio) (.exponent 4 (.palette 5 7 [73, 84, 99, 124, 177, 343, 2227] []) (.exponent 4 (.prime (.exponent 5 (.palette 5 7 [48, 50, 53, 57, 63, 76] [16074038741, 886897023]) .size) .size) .size))) .ratio))))) (.exponent 3 (.composite (.prime (.exponent 4 (.composite (.composite (.prime (.exponent 5 (.prime (.exponent 6 (.composite (.composite (.prime (.palette 5 7 [159, 251, 606, 7835] [2747829109, 8243487327]) (.composite (.prime (.palette 5 7 [155, 238, 538, 5469] [11256275393, 8066139459]) (.prime (.palette 5 7 [153, 228, 473, 3801] [11629333051, 9185312433]) (.composite (.prime (.palette 5 7 [150, 212, 404, 2679] [8452139879, 12505076277]) (.composite (.composite (.prime (.palette 5 7 [145, 197, 354, 1879] [9920075621, 4057540143]) .ratio))))))))))) (.exponent 6 (.palette 5 7 [59, 67, 79, 108, 252] [355655210743, 269379134949]) .size)) (.composite (.composite (.prime (.exponent 6 (.palette 5 7 [115, 148, 225, 492, 4582] []) (.exponent 6 (.palette 5 7 [55, 60, 67, 81, 123] [523389475087, 440053418541]) .size)) (.composite (.prime (.exponent 6 (.prime (.palette 5 7 [143, 207, 411, 2874] [11084994461, 16387595223]) (.composite (.prime (.palette 5 7 [140, 193, 351, 2025] [5117262289, 15351786867]) .ratio))) (.exponent 6 (.palette 5 7 [53, 56, 60, 64, 70] [438570469063, 623746888149]) .size)) (.prime (.exponent 6 (.palette 5 7 [111, 138, 190, 343, 1931] []) .size) .ratio))))))) (.exponent 5 (.palette 5 7 [54, 60, 68, 81, 112, 270] []) .size)) (.prime (.exponent 5 (.composite (.composite (.prime (.exponent 6 (.palette 5 7 [113, 146, 220, 476, 4287] []) (.exponent 6 (.palette 5 7 [55, 59, 66, 78, 115] [110487055085, 331461165255]) .size)) (.composite (.prime (.exponent 6 (.prime (.palette 5 7 [140, 203, 398, 2688] [3586604311, 10759812933]) (.composite (.prime (.palette 5 7 [137, 189, 340, 1895] [10554674867, 13672143897]) .ratio))) (.palette 5 7 [52, 55, 58, 62, 65] [73329557, 219988671])) (.prime (.exponent 6 (.palette 5 7 [110, 136, 186, 332, 1807] []) .size) .ratio)))))) (.exponent 5 (.composite (.composite (.prime (.palette 5 7 [57, 62, 70, 85, 138] [7146249887, 8145641373]) (.composite (.prime (.exponent 6 (.palette 5 7 [55, 59, 64, 71, 86] [434422297219, 186645795465]) .size) .size))))) .size)) (.composite (.composite (.prime (.exponent 5 (.palette 5 7 [91, 107, 134, 191, 364, 2252] []) .size) .ratio))))))) (.exponent 4 (.composite (.composite (.prime (.exponent 5 (.prime (.palette 5 7 [63, 72, 88, 126, 340] [1530614591, 4591843773]) (.composite (.composite (.prime (.palette 5 7 [61, 67, 79, 102, 199] [6534470813, 1096139319]) (.composite (.prime (.exponent 6 (.palette 5 7 [60, 65, 73, 85, 124] [361372024441, 306810602283]) .size) (.prime (.palette 5 7 [59, 63, 67, 71, 83] [4761880787, 5032005801]) .size))))))) .size) (.prime (.exponent 5 (.composite (.composite (.prime (.palette 5 7 [60, 66, 77, 99, 186] [8202422887, 4866177333]) (.composite (.prime (.palette 5 7 [59, 64, 71, 83, 116] [6439206443, 9447073665]) (.prime (.palette 5 7 [58, 62, 65, 69, 78] [4991970601, 5105366139]) .size)))))) .size) (.composite (.composite (.prime (.exponent 5 (.palette 5 7 [54, 57, 61, 67, 76, 97] []) .size) .size))))))) .size)) (.composite (.composite (.prime (.exponent 4 (.prime (.exponent 5 (.composite (.composite (.prime (.exponent 6 (.palette 5 7 [108, 138, 203, 424, 3400] []) (.exponent 6 (.palette 5 7 [52, 56, 61, 69, 91] [679963805831, 533071408533]) .size)) (.composite (.prime (.exponent 6 (.prime (.palette 5 7 [133, 188, 354, 2132] [18199687813, 9619361679]) .ratio) .size) .ratio))))) (.exponent 5 (.composite (.composite (.prime (.palette 5 7 [54, 58, 64, 76, 109] [14949972077, 11617145511]) (.palette 5 7 [51, 53, 56, 59, 63, 68] [4808249969, 14424749907])))) .size)) .ratio) (.exponent 4 (.palette 5 7 [48, 51, 55, 59, 66, 78, 117] []) .size)) .ratio))))) (.exponent 3 (.composite (.prime (.exponent 4 (.composite (.composite (.prime (.exponent 5 (.prime (.palette 5 7 [66, 76, 94, 139, 412] [6454823827, 4101393081]) (.composite (.composite (.prime (.palette 5 7 [63, 71, 84, 113, 241] [7470673801, 7148943003]) (.composite (.prime (.exponent 6 (.palette 5 7 [62, 68, 77, 94, 151] [272356618757, 176020563471]) .size) (.prime (.palette 5 7 [61, 66, 71, 78, 101] [571491559, 1714474677]) .size))))))) .size) (.prime (.exponent 5 (.composite (.composite (.prime (.palette 5 7 [62, 70, 82, 109, 225] [6282982619, 2568330897]) (.composite (.prime (.palette 5 7 [61, 67, 76, 91, 141] [3486023503, 2317762029]) (.prime (.palette 5 7 [61, 65, 69, 76, 95] [862859381, 2588578143]) .size)))))) .size) (.composite (.composite (.prime (.exponent 5 (.palette 5 7 [55, 59, 64, 71, 83, 118] []) .size) .ratio))))))) .size) (.composite (.composite (.prime (.exponent 4 (.prime (.exponent 5 (.composite (.composite (.prime (.palette 5 7 [60, 66, 76, 97, 178] [1193601233, 3580803699]) (.composite (.prime (.palette 5 7 [58, 63, 70, 81, 112] [4799854381, 4224177543]) .ratio))))) .size) .ratio) .size) .ratio))))) .size))) (.composite (.prime (.exponent 3 (.composite (.composite (.prime (.exponent 4 (.prime (.exponent 5 (.composite (.composite (.prime (.exponent 6 (.composite (.prime (.exponent 7 (.prime (.palette 5 7 [510, 1681, 53368] [30467066783, 37567226589]) .ratio) (.palette 5 7 [108, 148, 262, 1301] [722057389, 884410887])) .ratio)) (.exponent 6 (.palette 5 7 [91, 111, 153, 276, 1442] [26722383097, 32708251371]) .size)) .ratio))) (.exponent 5 (.composite (.composite (.prime (.exponent 6 (.palette 5 7 [94, 116, 162, 302, 1721] [30184399459, 11003888937]) .size) .ratio))) .size)) .ratio) (.exponent 4 (.palette 5 7 [71, 81, 95, 118, 166, 312, 1840] []) (.exponent 4 (.prime (.exponent 5 (.palette 5 7 [46, 48, 51, 54, 57, 63] [6281173513, 18843520539]) .size) .size) .size))) .ratio))) (.exponent 3 (.composite (.composite (.prime (.exponent 4 (.prime (.exponent 5 (.composite (.composite (.prime (.exponent 6 (.composite (.prime (.palette 5 7 [125, 179, 350, 2320] [20892056083, 3608335929]) .ratio)) (.palette 5 7 [48, 50, 53, 57, 62] [485581679, 679536717])) .ratio))) (.exponent 5 (.palette 5 7 [47, 50, 53, 57, 62, 74] [2908435241, 8725305723]) .size)) .ratio) (.exponent 4 (.palette 5 7 [45, 48, 51, 54, 58, 65, 80] []) .size)) .ratio))) (.exponent 3 (.composite (.composite (.prime (.exponent 4 (.prime (.exponent 5 (.palette 5 7 [50, 53, 57, 63, 73, 100] [8753606017, 8383621251]) .size) .size) .size) .size))) .size))) .ratio))))) _ (by decide) (by decide) (by decide)

theorem node3922 (cut3904 : (⟨[⟨3,1,true⟩,⟨11,1,true⟩,⟨13,1,true⟩],17,9⟩ : Box).ClosedBelow (10^21)) : (⟨[⟨3,1,true⟩,⟨11,1,true⟩,⟨13,1,false⟩],15,9⟩ : Box).ClosedBelow (10^21) :=
  sound (cuts := [(⟨[⟨3,1,true⟩,⟨11,1,true⟩,⟨13,1,true⟩],17,9⟩ : Box),(⟨[⟨3,1,true⟩,⟨11,1,true⟩,⟨13,2,true⟩],15,9⟩ : Box),(⟨[⟨3,1,true⟩,⟨11,1,true⟩,⟨13,4,true⟩],15,9⟩ : Box)]) (List.forall_mem_cons.mpr ⟨cut3904,(List.forall_mem_cons.mpr ⟨node3919,(List.forall_mem_cons.mpr ⟨node3918,(by simp)⟩)⟩)⟩) (.exponent 2 (.composite (.cut 0)) (.exponent 2 (.cut 1) (.exponent 2 (.composite (.prime (.palette 4 7 [73, 88, 110, 144, 213, 382, 1166, 31660] []) (.prime (.exponent 3 (.composite (.prime (.exponent 4 (.composite (.composite (.prime (.exponent 5 (.prime (.exponent 6 (.composite (.composite (.prime (.palette 5 7 [175, 284, 733, 11451] [7294940587, 4337557761]) (.composite (.prime (.exponent 7 (.palette 5 7 [171, 271, 650, 7994] [351322779359, 316983250077]) (.palette 5 7 [67, 78, 101, 194] [865171399, 2595514197])) (.prime (.palette 5 7 [169, 258, 572, 5555] [5256852133, 6996924399]) (.composite (.prime (.palette 5 7 [165, 241, 488, 3916] [4062768377, 3414673131]) (.composite (.composite (.prime (.palette 5 7 [160, 223, 429, 2747] [2278510523, 6835531569]) .ratio))))))))))) (.exponent 6 (.palette 5 7 [64, 74, 90, 131, 369] [131210470249, 121374642747]) .size)) (.composite (.composite (.prime (.exponent 6 (.palette 5 7 [124, 163, 255, 595, 6698] []) (.exponent 6 (.palette 5 7 [60, 66, 76, 97, 181] [134537497681, 17846861043]) .size)) (.composite (.prime (.exponent 6 (.prime (.palette 5 7 [157, 235, 497, 4200] [7171184003, 9998160009]) (.composite (.prime (.palette 5 7 [154, 220, 424, 2960] [4355795407, 1551994221]) .ratio))) (.exponent 6 (.palette 5 7 [57, 62, 68, 77, 102] [110443993369, 331331980107]) .size)) (.prime (.exponent 6 (.palette 5 7 [120, 152, 216, 414, 2823] []) .size) .ratio))))))) (.exponent 5 (.palette 5 7 [57, 65, 75, 92, 136, 394] []) .size)) (.prime (.exponent 5 (.composite (.composite (.prime (.exponent 6 (.palette 5 7 [122, 160, 249, 576, 6265] []) (.exponent 6 (.palette 5 7 [59, 65, 74, 94, 169] [156552988979, 58175626137]) .size)) (.composite (.prime (.exponent 6 (.prime (.palette 5 7 [155, 230, 481, 3929] [4702619977, 1824775131]) (.composite (.prime (.palette 5 7 [151, 215, 411, 2769] [904948013, 2714844039]) .ratio))) (.exponent 6 (.palette 5 7 [57, 61, 66, 75, 95] [451780940171, 347544958113]) .size)) .ratio))))) (.exponent 5 (.composite (.composite (.prime (.palette 5 7 [61, 68, 79, 103, 202] [69840833, 209522499]) (.composite (.prime (.palette 5 7 [60, 65, 73, 86, 126] [3383231581, 1074469143]) (.prime (.palette 5 7 [59, 63, 67, 72, 85] [3859027247, 2501856141]) .size)))))) .size)) (.composite (.composite (.prime (.exponent 5 (.palette 5 7 [97, 115, 148, 217, 440, 3292] []) (.exponent 5 (.composite (.prime (.palette 5 7 [56, 60, 65, 72, 88] [11734930789, 9487083567]) .size)) .size)) .ratio))))))) (.exponent 4 (.composite (.composite (.prime (.exponent 5 (.prime (.exponent 6 (.palette 5 7 [68, 80, 100, 152, 497] [64520179553, 193560538659]) .size) (.composite (.composite (.prime (.palette 5 7 [66, 74, 89, 124, 291] [4712869139, 1503663417]) (.composite (.prime (.palette 5 7 [64, 71, 82, 103, 182] [6102093223, 5671335669]) (.prime (.exponent 6 (.palette 5 7 [64, 69, 76, 86, 122] []) .size) .ratio))))))) .size) (.prime (.exponent 5 (.composite (.composite (.prime (.palette 5 7 [65, 73, 87, 120, 272] [6677668601, 6555732203]) (.composite (.prime (.palette 5 7 [64, 70, 81, 100, 170] [5368760757, 2629008671]) (.prime (.exponent 6 (.palette 5 7 [63, 68, 74, 83, 114] []) .size) .ratio)))))) .size) (.composite (.composite (.prime (.exponent 5 (.palette 5 7 [57, 61, 67, 76, 91, 143] []) .size) .ratio))))))) .size)) (.composite (.composite (.prime (.exponent 4 (.prime (.exponent 5 (.composite (.composite (.prime (.exponent 6 (.palette 5 7 [116, 151, 231, 513, 4969] []) (.exponent 6 (.palette 5 7 [56, 61, 69, 84, 134] [145446336473, 436339009419]) .size)) (.composite (.prime (.exponent 6 (.prime (.palette 5 7 [146, 213, 428, 3116] [11883091099, 4941561297]) .ratio) (.exponent 6 (.palette 5 7 [54, 57, 61, 66, 76] [310525502177, 301702842531]) .size)) .ratio))))) (.exponent 5 (.composite (.composite (.prime (.palette 5 7 [58, 64, 73, 92, 160] [1541850371, 4625551113]) (.composite (.prime (.palette 5 7 [57, 61, 67, 77, 100] [5264997847, 4450961541]) .ratio))))) .size)) .ratio) (.exponent 4 (.palette 5 7 [50, 55, 59, 65, 75, 95, 171] []) .size)) .ratio))))) (.exponent 3 (.composite (.prime (.exponent 4 (.composite (.composite (.prime (.exponent 5 (.prime (.exponent 6 (.palette 5 7 [71, 84, 106, 168, 602] [64077108301, 25093635303]) .size) (.composite (.composite (.prime (.palette 5 7 [68, 78, 95, 136, 352] [1596861463, 4790584389]) (.composite (.prime (.exponent 6 (.palette 5 7 [67, 75, 88, 114, 221] [28320683291, 84962049873]) .size) (.prime (.palette 5 7 [66, 72, 81, 95, 148] [1738442617, 5215327851]) .ratio))))))) .size) (.prime (.exponent 5 (.composite (.composite (.prime (.palette 5 7 [67, 77, 93, 132, 329] [4447951877, 2201342991]) (.composite (.prime (.palette 5 7 [66, 74, 86, 110, 206] [3062815249, 3617189427]) (.prime (.exponent 6 (.palette 5 7 [65, 71, 79, 92, 139] []) .size) .ratio)))))) .size) (.composite (.composite (.prime (.exponent 5 (.palette 5 7 [59, 64, 71, 81, 101, 173] []) .size) .ratio))))))) .size) (.composite (.composite (.prime (.exponent 4 (.prime (.exponent 5 (.composite (.composite (.prime (.exponent 6 (.palette 5 7 [64, 72, 86, 117, 261] []) .size) (.composite (.prime (.palette 5 7 [63, 70, 80, 98, 164] [1804764403, 5414293209]) .ratio))))) .size) .ratio) .size) .ratio))))) .size)) (.composite (.prime (.exponent 3 (.composite (.composite (.prime (.exponent 4 (.prime (.exponent 5 (.composite (.composite (.prime (.exponent 6 (.composite (.prime (.palette 5 7 [144, 217, 466, 4105] [16626626633, 16540078299]) .ratio)) (.exponent 6 (.palette 5 7 [54, 58, 65, 76, 110] [343783571869, 414125704407]) .size)) .ratio))) (.exponent 5 (.composite (.composite (.prime (.palette 5 7 [56, 61, 69, 83, 132] [6304534063, 5300763789]) .ratio))) .size)) .ratio) (.exponent 4 (.palette 5 7 [49, 53, 57, 62, 70, 86, 141] []) .size)) .ratio))) (.exponent 3 (.composite (.composite (.prime (.exponent 4 (.prime (.exponent 5 (.composite (.composite (.prime (.palette 5 7 [60, 66, 76, 97, 178] [76238711, 228716133]) .ratio))) .size) .ratio) .size) .ratio))) .size)) .ratio))))) (.exponent 2 (.cut 2) (.exponent 2 (.composite (.prime (.exponent 3 (.prime (.exponent 4 (.composite (.prime (.exponent 5 (.palette 4 7 [47, 51, 59, 69, 89, 187] [20053047757, 13186421919]) .size) (.composite (.composite (.prime (.exponent 5 (.palette 4 7 [45, 48, 52, 57, 65, 91] [11350297639, 28433895453]) .size) .size))))) .size) (.composite (.prime (.exponent 4 (.composite (.composite (.prime (.exponent 5 (.palette 4 7 [43, 47, 50, 53, 59, 75] [35667746147, 3845860209]) .size) .size))) .size) .size))) .size) (.prime (.exponent 3 (.composite (.prime (.exponent 4 (.composite (.composite (.prime (.exponent 5 (.palette 5 7 [43, 46, 48, 51, 56, 67] [35083697281, 12576378243]) .size) .size))) .size) .size)) .size) .size))) .size))))) _ (by decide) (by decide) (by decide)
end RankTwelveCertificate

theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H4_R1_H3_R1_H2_R1.H1 := by
  intro cut3904
  apply (RankTwelveExport.closed_iff ([(3,1,true),(11,1,true),(13,1,false)],15,9)).mpr
  exact RankTwelveCertificate.node3922 ((RankTwelveExport.closed_iff ([(3,1,true),(11,1,true),(13,1,true)],17,9)).mp cut3904)
