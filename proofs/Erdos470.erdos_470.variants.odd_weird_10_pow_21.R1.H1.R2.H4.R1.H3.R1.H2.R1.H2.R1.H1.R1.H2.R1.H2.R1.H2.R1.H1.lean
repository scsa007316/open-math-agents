import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1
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

theorem node1126 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨13,1,true⟩,⟨19,1,true⟩,⟨31,1,true⟩,⟨37,2,true⟩],63,6⟩ : Box).ClosedBelow (10^21) :=
  sound (cuts := []) (by simp) (.composite (.composite (.prime (.palette 4 4 [156, 191, 263, 481, 2793] []) (.composite (.prime (.exponent 6 (.prime (.exponent 7 (.palette 4 4 [187, 249, 432, 2102] []) .size) (.composite (.composite (.prime (.exponent 7 (.palette 4 4 [183, 239, 391, 1582] [17537853607]) .size) (.composite (.prime (.exponent 7 (.palette 4 4 [181, 229, 353, 1237] [41364158771]) .size) (.composite (.composite (.prime (.exponent 7 (.palette 4 4 [178, 218, 320, 997] [64031506097]) .size) (.composite (.composite (.composite (.prime (.exponent 7 (.palette 4 4 [174, 209, 297, 829] [38118997033]) .size) (.composite (.prime (.exponent 7 (.palette 4 4 [172, 204, 283, 738] [5909848661]) .size) (.prime (.exponent 7 (.palette 4 4 [171, 201, 273, 659] []) .size) (.composite (.prime (.exponent 7 (.palette 4 4 [170, 197, 260, 535] [37379625179]) .size) (.prime (.exponent 7 (.palette 4 4 [169, 193, 239, 437] [41357090317]) .size) (.composite (.prime (.exponent 7 (.palette 4 4 [167, 184, 218, 347] []) .size) (.composite (.composite (.composite (.composite (.composite (.composite (.prime (.exponent 7 (.palette 4 4 [162, 175, 198, 282] [64518467575]) .size) (.composite (.prime (.palette 4 4 [161, 170, 189, 240] [288255491]) (.composite (.composite (.prime (.palette 4 4 [159, 167, 177, 209] [715559681]) (.prime (.palette 4 4 [159, 162, 169, 182] [88822459]) .size)))))))))))))))))))))))))))))))))) .size) (.prime (.exponent 6 (.palette 4 4 [154, 182, 236, 386, 1539] []) .size) (.composite (.composite (.prime (.exponent 6 (.composite (.prime (.exponent 7 (.palette 4 4 [176, 221, 335, 1112] [6720100939]) .size) (.composite (.composite (.prime (.exponent 7 (.palette 4 4 [173, 210, 303, 896] [22802544313]) .size) (.composite (.composite (.composite (.prime (.exponent 7 (.palette 4 4 [169, 201, 282, 745] [5633739761]) .size) (.composite (.prime (.palette 4 4 [168, 197, 268, 663] [801304957]) (.prime (.exponent 7 (.palette 4 4 [167, 194, 258, 593] []) .size) (.composite (.prime (.exponent 7 (.palette 4 4 [165, 190, 247, 480] [18152231731]) .size) (.prime (.palette 4 4 [164, 186, 226, 392] [105912053]) (.composite (.prime (.palette 4 4 [163, 177, 206, 312] [145003489]) (.composite (.composite (.composite (.composite (.composite (.composite (.prime (.palette 4 4 [158, 169, 187, 254] [217960751]) (.composite (.prime (.palette 4 4 [157, 164, 179, 216] [365280667]) (.composite (.composite (.prime (.palette 4 4 [155, 161, 168, 187] [684971401]) (.prime (.palette 4 4 [155, 157, 160, 163] [489370643]) .size)))))))))))))))))))))))))))))) .size) (.composite (.prime (.exponent 6 (.composite (.composite (.prime (.exponent 7 (.composite (.composite (.composite (.prime (.palette 4 4 [207, 296, 853] [11795111117]) (.composite (.prime (.palette 4 4 [204, 287, 773] [1514208169]) (.prime (.palette 4 4 [202, 279, 716] [23692216523]) (.composite (.prime (.palette 4 4 [200, 271, 653] [51309495367]) (.prime (.palette 4 4 [199, 264, 550] [39875544641]) (.composite (.prime (.palette 4 4 [196, 244, 457] [22945037053]) (.composite (.composite (.composite (.composite (.composite (.composite (.prime (.palette 4 4 [189, 227, 377] [44429975507]) (.composite (.prime (.palette 4 4 [187, 219, 345] [39581177359]) (.composite (.composite (.prime (.palette 4 4 [184, 212, 303] [3898994437]) (.palette 4 4 [171, 183, 203, 275] [444139949]))))))))))))))))))))))))) .size) (.composite (.composite (.composite (.prime (.palette 4 4 [167, 198, 275, 709] [119296837]) (.composite (.prime (.palette 4 4 [165, 194, 262, 631] [64245185]) (.prime (.palette 4 4 [165, 190, 252, 564] [844369555]) (.composite (.prime (.exponent 7 (.palette 4 4 [163, 187, 241, 457] [83313065135]) .size) (.prime (.palette 4 4 [162, 183, 221, 373] [121707673]) (.composite (.prime (.exponent 7 (.palette 4 4 [161, 174, 201, 297] []) .size) (.composite (.composite (.composite (.composite (.composite (.composite (.prime (.exponent 7 (.palette 4 4 [156, 166, 183, 241] [9836925019]) .size) (.composite (.prime (.palette 4 4 [155, 162, 175, 206] [185338679]) (.composite (.composite (.prime (.exponent 7 (.palette 4 4 [153, 159, 164, 178] [6447528125]) .size) .size))))))))))))))))))))))))))) .size) (.composite (.composite (.prime (.exponent 6 (.composite (.composite (.composite (.prime (.exponent 7 (.palette 4 4 [164, 193, 266, 661] [13218616951]) .size) (.composite (.prime (.exponent 7 (.palette 4 4 [163, 190, 253, 588] [82110453707]) .size) (.prime (.exponent 7 (.palette 4 4 [162, 186, 243, 526] []) .size) (.composite (.prime (.palette 4 4 [160, 182, 232, 426] [743222021]) (.prime (.palette 4 4 [160, 179, 213, 348] [254924563]) (.composite (.prime (.palette 4 4 [158, 170, 194, 277] [117379079]) (.composite (.composite (.composite (.composite (.composite (.composite (.prime (.palette 4 4 [154, 162, 177, 225] [676209001]) (.composite (.prime (.palette 4 4 [152, 158, 169, 192] [329903837]) (.composite (.composite (.prime (.palette 4 4 [151, 155, 158, 166] [481091231]) .size)))))))))))))))))))))))) .size) (.composite (.composite (.composite (.prime (.exponent 6 (.composite (.prime (.palette 4 4 [159, 184, 242, 540] [12759667]) (.prime (.exponent 7 (.palette 4 4 [158, 181, 233, 483] []) .size) (.composite (.prime (.palette 4 4 [157, 177, 223, 391] [21281245]) (.prime (.exponent 7 (.palette 4 4 [156, 174, 204, 319] [107997702011]) .size) (.composite (.prime (.palette 4 4 [155, 165, 186, 254] [868572367]) (.composite (.composite (.composite (.composite (.composite (.composite (.prime (.palette 4 4 [150, 157, 169, 206] [337008929]) (.composite (.prime (.palette 4 4 [149, 154, 162, 176] [553062133]) .size))))))))))))))))) .size) (.composite (.prime (.exponent 6 (.prime (.palette 4 4 [157, 178, 228, 463] [1027603957]) (.composite (.prime (.palette 4 4 [155, 175, 218, 376] [181604729]) (.prime (.palette 4 4 [155, 172, 200, 307] [735096319]) (.composite (.prime (.exponent 7 (.palette 4 4 [153, 163, 183, 244] []) .size) (.composite (.composite (.composite (.composite (.composite (.composite (.prime (.palette 4 4 [149, 155, 166, 198] [841511149]) (.composite (.prime (.palette 4 4 [148, 151, 158, 169] [415326641]) .size))))))))))))))) .size) (.prime (.exponent 6 (.palette 4 4 [143, 154, 174, 216, 368] []) .size) (.composite (.prime (.exponent 6 (.prime (.palette 4 4 [152, 168, 194, 290] [35593105]) (.composite (.prime (.palette 4 4 [151, 160, 177, 230] [236754701]) (.composite (.composite (.composite (.composite (.composite (.composite (.prime (.palette 4 4 [147, 152, 161, 187] [888202435]) (.composite (.prime (.palette 4 4 [145, 149, 154, 159] [927599039]) .size)))))))))))) .size) (.prime (.exponent 6 (.composite (.prime (.palette 4 4 [150, 159, 176, 226] [135627979]) (.composite (.composite (.composite (.composite (.composite (.composite (.prime (.palette 4 4 [146, 151, 159, 184] [740887781]) (.composite (.prime (.palette 4 4 [145, 148, 152, 156] [709796617]) .size))))))))))) .size) (.composite (.prime (.exponent 6 (.palette 4 4 [141, 145, 150, 157, 177] []) .size) .size)))))))))))))))))))))))))) _ (by decide) (by decide) (by decide)

theorem node1127 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨13,1,true⟩,⟨19,1,true⟩,⟨31,1,true⟩,⟨37,2,true⟩],45,6⟩ : Box).ClosedBelow (10^21) :=
  sound (cuts := [(⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨13,1,true⟩,⟨19,1,true⟩,⟨31,1,true⟩,⟨37,2,true⟩],63,6⟩ : Box)]) (List.forall_mem_cons.mpr ⟨node1126,(by simp)⟩) (.composite (.prime (.exponent 6 (.composite (.composite (.prime .primitive (.composite (.composite (.prime (.exponent 7 (.palette 4 4 [218, 335, 749, 7903] [10513336451]) (.exponent 7 (.palette 4 4 [78, 86, 97, 133] [1049079176281]) .size)) (.prime (.exponent 7 (.palette 4 4 [217, 321, 682, 6387] []) (.palette 4 4 [77, 81, 87, 104] [399966313])) (.composite (.composite (.prime (.palette 4 4 [211, 305, 624, 4932] []) (.composite (.prime (.exponent 7 (.palette 4 4 [208, 296, 574, 3981] [23545743815]) .size) (.prime (.exponent 7 (.palette 4 4 [207, 286, 531, 3176] []) .size) (.composite (.composite (.prime (.exponent 7 (.palette 4 4 [203, 274, 481, 2390] [29789340031]) .size) (.composite (.prime (.exponent 7 (.palette 4 4 [200, 263, 434, 1869] [26580627179]) .size) (.composite (.composite (.prime (.exponent 7 (.palette 4 4 [197, 250, 393, 1506] [27203725721]) .size) (.composite (.composite (.composite (.prime (.exponent 7 (.palette 4 4 [193, 239, 366, 1253] [22255159249]) .size) (.composite (.prime (.exponent 7 (.palette 4 4 [191, 235, 348, 1115] [21009495005]) .size) (.prime (.exponent 7 (.palette 4 4 [190, 230, 335, 996] []) .size) (.composite (.prime (.exponent 7 (.palette 4 4 [188, 226, 320, 808] [35331578579]) .size) (.prime (.exponent 7 (.palette 4 4 [187, 222, 294, 660] [1293851221]) .size) (.composite (.prime (.exponent 7 (.palette 4 4 [186, 211, 268, 525] []) .size) (.composite (.composite (.composite (.composite (.composite (.composite (.prime (.exponent 7 (.palette 4 4 [180, 201, 243, 427] [1880453455]) .size) (.composite (.prime (.exponent 7 (.palette 4 4 [179, 196, 232, 364] [2783840315]) .size) (.composite (.composite (.prime (.exponent 7 (.palette 4 4 [177, 192, 218, 315] [28442791529]) .size) (.prime (.exponent 7 (.palette 4 4 [176, 186, 208, 275] [32254599091]) .size) (.composite (.composite (.composite (.composite (.prime (.exponent 7 (.palette 4 4 [173, 181, 195, 235] [61280070701]) .size) (.prime (.palette 4 4 [173, 178, 187, 209] [132485239]) (.composite (.composite (.prime (.palette 4 4 [171, 174, 177, 183] [297010597]) .size))))))))))))))))))))))))))))))))))))))))))))))))))))))) (.exponent 6 (.palette 4 4 [77, 85, 97, 122, 225] []) .size)) (.composite (.composite (.prime (.exponent 6 (.composite (.composite (.prime (.exponent 7 (.palette 4 4 [212, 321, 705, 7008] [12063325049]) (.palette 4 4 [76, 82, 91, 118] [93694939])) (.prime (.exponent 7 (.palette 4 4 [210, 308, 643, 5664] []) (.palette 4 4 [75, 78, 82, 92] [225670411])) (.composite (.composite (.prime (.palette 4 4 [205, 293, 587, 4374] []) (.composite (.prime (.exponent 7 (.palette 4 4 [202, 285, 541, 3530] [17756385413]) .size) (.prime (.exponent 7 (.palette 4 4 [201, 275, 500, 2816] []) .size) (.composite (.composite (.prime (.exponent 7 (.palette 4 4 [197, 263, 453, 2119] [2942773549]) .size) (.composite (.prime (.exponent 7 (.palette 4 4 [194, 253, 409, 1658] [13693159217]) .size) (.composite (.composite (.prime (.exponent 7 (.palette 4 4 [191, 240, 370, 1336] [27823298459]) .size) (.composite (.composite (.composite (.prime (.exponent 7 (.palette 4 4 [187, 230, 344, 1111] [4406696899]) .size) (.composite (.prime (.exponent 7 (.palette 4 4 [185, 225, 328, 989] [33770543015]) .size) (.prime (.exponent 7 (.palette 4 4 [184, 221, 316, 883] []) .size) (.composite (.prime (.exponent 7 (.palette 4 4 [182, 217, 301, 716] [50444516201]) .size) (.prime (.exponent 7 (.palette 4 4 [182, 213, 276, 585] [53895796879]) .size) (.composite (.prime (.exponent 7 (.palette 4 4 [180, 202, 252, 465] []) .size) (.composite (.composite (.composite (.composite (.composite (.composite (.prime (.exponent 7 (.palette 4 4 [175, 193, 229, 378] [34695846301]) .size) (.composite (.prime (.exponent 7 (.palette 4 4 [173, 188, 219, 322] [55819947041]) .size) (.composite (.composite (.prime (.exponent 7 (.palette 4 4 [172, 184, 205, 280] [12302915339]) .size) (.prime (.exponent 7 (.palette 4 4 [171, 179, 195, 244] [21889699849]) .size) (.composite (.composite (.composite (.composite (.prime (.palette 4 4 [168, 174, 184, 208] [467386775]) (.prime (.palette 4 4 [167, 171, 176, 185] [324141973]) .size))))))))))))))))))))))))))))))))))))))))))))))))) (.exponent 6 (.palette 4 4 [74, 78, 85, 96, 132] [13291975607]) .size)) (.composite (.composite (.prime (.exponent 6 (.prime (.exponent 7 (.palette 4 4 [205, 297, 609, 5088] []) (.palette 4 4 [73, 75, 78, 83] [279643237])) (.composite (.composite (.prime (.palette 4 4 [200, 282, 557, 3929] []) (.composite (.prime (.exponent 7 (.palette 4 4 [197, 275, 513, 3171] [24959798027]) .size) (.prime (.exponent 7 (.palette 4 4 [196, 265, 474, 2530] []) .size) (.composite (.composite (.prime (.exponent 7 (.palette 4 4 [192, 254, 429, 1904] [6499882723]) .size) (.composite (.prime (.exponent 7 (.palette 4 4 [189, 244, 387, 1489] [4116095519]) .size) (.composite (.composite (.prime (.exponent 7 (.palette 4 4 [186, 231, 351, 1200] [46224381653]) .size) (.composite (.composite (.composite (.prime (.exponent 7 (.palette 4 4 [182, 222, 326, 998] [21950185261]) .size) (.composite (.prime (.exponent 7 (.palette 4 4 [180, 218, 311, 888] [5647250057]) .size) (.prime (.exponent 7 (.palette 4 4 [179, 213, 299, 794] []) .size) (.composite (.prime (.exponent 7 (.palette 4 4 [178, 209, 285, 644] [56059080551]) .size) (.prime (.exponent 7 (.palette 4 4 [177, 206, 262, 526] [65112148513]) .size) (.composite (.prime (.exponent 7 (.palette 4 4 [175, 195, 239, 418] []) .size) (.composite (.composite (.composite (.composite (.composite (.composite (.prime (.exponent 7 (.palette 4 4 [170, 186, 217, 340] [41932482931]) .size) (.composite (.prime (.exponent 7 (.palette 4 4 [169, 181, 207, 290] [6820669487]) .size) (.composite (.composite (.prime (.palette 4 4 [167, 178, 194, 251] [479562341]) (.prime (.palette 4 4 [166, 173, 185, 219] [176630983]) (.composite (.composite (.composite (.composite (.prime (.palette 4 4 [164, 168, 174, 187] [396266393]) .size))))))))))))))))))))))))))))))))))))))))))))) (.exponent 6 (.palette 4 4 [71, 73, 76, 79, 86] [23724631127]) .size)) (.prime (.exponent 6 (.palette 4 4 [159, 198, 279, 547, 3800] []) .size) (.cut 0)))))))))) _ (by decide) (by decide) (by decide)

theorem node1318 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨13,1,true⟩,⟨19,1,true⟩,⟨31,1,true⟩,⟨47,2,true⟩],61,6⟩ : Box).ClosedBelow (10^21) :=
  sound (cuts := []) (by simp) (.prime (.palette 4 4 [145, 176, 238, 431, 2355] []) (.composite (.composite (.prime (.exponent 6 (.composite (.prime (.palette 4 4 [169, 224, 379, 1730] [872323435]) (.prime (.exponent 7 (.palette 4 4 [168, 216, 350, 1380] [6092812613]) .size) (.composite (.composite (.prime (.exponent 7 (.palette 4 4 [165, 207, 317, 1039] [19973351491]) .size) (.composite (.prime (.palette 4 4 [163, 199, 286, 812] [56975103]) (.composite (.composite (.prime (.exponent 7 (.palette 4 4 [160, 189, 259, 655] [80645899381]) .size) (.composite (.composite (.composite (.prime (.exponent 7 (.palette 4 4 [156, 181, 241, 544] [81933672397]) .size) (.composite (.prime (.exponent 7 (.palette 4 4 [155, 178, 229, 484] [46491321001]) .size) (.prime (.exponent 7 (.palette 4 4 [154, 174, 221, 433] []) .size) (.composite (.prime (.palette 4 4 [153, 171, 211, 351] [33914183]) (.prime (.palette 4 4 [152, 168, 193, 287] [1042572609]) (.composite (.prime (.palette 4 4 [151, 160, 176, 228] [51584509]) (.composite (.composite (.composite (.composite (.composite (.composite (.prime (.palette 4 4 [146, 152, 160, 185] [184495315]) (.composite (.prime (.palette 4 4 [145, 148, 153, 158] [145270543]) .size)))))))))))))))))))))))))))))))) .size) (.composite (.prime (.exponent 6 (.prime (.exponent 7 (.palette 4 4 [166, 212, 340, 1303] [65844871417]) .size) (.composite (.composite (.prime (.exponent 7 (.palette 4 4 [162, 203, 308, 980] [33212489647]) .size) (.composite (.prime (.exponent 7 (.palette 4 4 [160, 195, 278, 767] [25885982939]) .size) (.composite (.composite (.prime (.palette 4 4 [158, 185, 252, 618] [700319465]) (.composite (.composite (.composite (.prime (.palette 4 4 [154, 178, 234, 514] [1098885793]) (.composite (.prime (.exponent 7 (.palette 4 4 [153, 174, 223, 457] [114620394605]) .size) (.prime (.palette 4 4 [152, 171, 214, 408] [774765655]) (.composite (.prime (.exponent 7 (.palette 4 4 [150, 168, 205, 331] [101726650691]) .size) (.prime (.palette 4 4 [150, 165, 188, 270] [764177509]) (.composite (.prime (.palette 4 4 [148, 156, 171, 215] [592811921]) (.composite (.composite (.composite (.composite (.composite (.composite (.prime (.exponent 7 (.palette 4 4 [144, 149, 156, 175] [21393487999]) .size) .size)))))))))))))))))))))))))))) .size) (.prime (.exponent 6 (.composite (.composite (.prime (.palette 4 4 [161, 201, 304, 953] [818054977]) (.composite (.prime (.palette 4 4 [159, 194, 274, 746] [706511061]) (.composite (.composite (.prime (.exponent 7 (.palette 4 4 [156, 184, 248, 601] [44537729959]) .size) (.composite (.composite (.composite (.prime (.palette 4 4 [153, 176, 231, 500] [653908847]) (.composite (.prime (.palette 4 4 [152, 173, 220, 445] [983610979]) (.prime (.palette 4 4 [151, 169, 212, 397] [1173728537]) (.composite (.prime (.palette 4 4 [149, 166, 202, 322] [906077933]) (.prime (.exponent 7 (.palette 4 4 [149, 163, 185, 263] [5172958699]) .size) (.composite (.prime (.palette 4 4 [147, 155, 169, 209] [190510463]) (.composite (.composite (.composite (.composite (.composite (.composite (.prime (.palette 4 4 [143, 148, 153, 170] [753961841]) .size))))))))))))))))))))))))))) .size) (.composite (.composite (.prime (.exponent 6 (.composite (.prime (.palette 4 4 [156, 189, 263, 689] [1137787699]) (.composite (.composite (.prime (.palette 4 4 [153, 179, 239, 555] [1119251633]) (.composite (.composite (.composite (.prime (.palette 4 4 [150, 172, 222, 462] [933542441]) (.composite (.prime (.palette 4 4 [149, 168, 211, 411] [678725717]) (.prime (.palette 4 4 [148, 165, 203, 367] [1092776079]) (.composite (.prime (.palette 4 4 [146, 162, 194, 298] [640666331]) (.prime (.palette 4 4 [146, 159, 178, 243] [213324813]) (.composite (.prime (.palette 4 4 [144, 151, 162, 193] [721184409]) (.composite (.composite (.composite (.composite (.composite (.composite (.prime (.palette 4 4 [140, 144, 147, 157] [9843191]) .size)))))))))))))))))))))))) .size) (.composite (.prime (.exponent 6 (.composite (.composite (.prime (.palette 4 4 [151, 176, 233, 528] [999039749]) (.composite (.composite (.composite (.prime (.palette 4 4 [148, 169, 216, 439] [930654685]) (.composite (.prime (.palette 4 4 [147, 165, 206, 391] [799611257]) (.prime (.palette 4 4 [146, 162, 198, 349] [889635643]) (.composite (.prime (.palette 4 4 [145, 159, 189, 283] [449958263]) (.prime (.palette 4 4 [144, 156, 174, 231] [578845585]) (.composite (.prime (.palette 4 4 [143, 149, 158, 184] [1075484429]) (.palette 4 4 [136, 139, 141, 144, 149] [581696701])))))))))))))))) .size) (.composite (.composite (.prime (.exponent 6 (.composite (.composite (.composite (.prime (.palette 4 4 [146, 165, 209, 410] [539624191]) (.composite (.prime (.palette 4 4 [144, 162, 199, 365] [1282311347]) (.prime (.palette 4 4 [143, 158, 192, 326] [1328093449]) (.composite (.prime (.palette 4 4 [142, 156, 183, 264] [1237621661]) (.prime (.palette 4 4 [141, 153, 168, 216] [1054615483]) (.composite (.prime (.palette 4 4 [140, 145, 153, 171] [1094595599]) .size)))))))))))) .size) (.composite (.composite (.composite (.prime (.exponent 6 (.composite (.prime (.palette 4 4 [141, 157, 191, 334] [1246937115]) (.prime (.palette 4 4 [140, 154, 183, 299] [114441153]) (.composite (.prime (.palette 4 4 [139, 151, 175, 242] [954754485]) (.prime (.palette 4 4 [138, 148, 161, 198] [1300873955]) (.composite (.prime (.palette 4 4 [137, 141, 147, 157] [805845143]) .size)))))))) .size) (.composite (.prime (.exponent 6 (.prime (.palette 4 4 [139, 152, 180, 287] [923302669]) (.composite (.prime (.palette 4 4 [138, 149, 172, 233] [1536518513]) (.prime (.palette 4 4 [137, 146, 157, 190] [130657351]) (.composite (.prime (.palette 4 4 [136, 139, 144, 151] [1586363243]) .size)))))) .size) (.prime (.exponent 6 (.palette 4 4 [130, 137, 148, 170, 228] []) .size) (.composite (.prime (.exponent 6 (.prime (.palette 4 4 [135, 144, 153, 179] [572388553]) (.composite (.prime (.palette 4 4 [134, 136, 139, 143] [1247931749]) .size))) .size) (.prime (.exponent 6 (.composite (.prime (.palette 4 4 [133, 136, 138, 140] [1294496179]) .size)) .size) .size))))))))))))))))))))))))) _ (by decide) (by decide) (by decide)

theorem node1353 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨13,1,true⟩,⟨19,1,true⟩,⟨31,1,true⟩,⟨37,1,false⟩],39,6⟩ : Box).ClosedBelow (10^21) :=
  sound (cuts := [(⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨13,1,true⟩,⟨19,1,true⟩,⟨31,1,true⟩,⟨37,2,true⟩],45,6⟩ : Box)]) (List.forall_mem_cons.mpr ⟨node1127,(by simp)⟩) (.exponent 5 (.palette 4 4 [248, 356, 604, 1416, 7320, 908176] []) (.exponent 5 (.composite (.prime (.exponent 6 (.prime .primitive (.composite (.prime .primitive (.composite (.composite (.prime .primitive (.composite (.composite (.prime .primitive (.prime .primitive (.composite (.composite (.prime .primitive (.composite (.prime (.exponent 7 (.palette 4 4 [216, 310, 615, 4564] [29435567201]) .size) (.prime (.exponent 7 (.palette 4 4 [214, 299, 569, 3641] []) .size) (.composite (.composite (.prime (.exponent 7 (.palette 4 4 [210, 287, 515, 2740] [6165527017]) .size) (.composite (.prime (.exponent 7 (.palette 4 4 [207, 275, 465, 2143] [18320794781]) .size) (.composite (.composite (.prime (.exponent 7 (.palette 4 4 [204, 261, 421, 1727] [28793786687]) .size) (.composite (.composite (.composite (.prime (.exponent 7 (.palette 4 4 [199, 251, 392, 1436] [33467159623]) .size) (.composite (.prime (.exponent 7 (.palette 4 4 [197, 246, 373, 1278] [4965134171]) .size) (.prime (.exponent 7 (.palette 4 4 [196, 241, 359, 1142] []) .size) (.composite (.prime (.exponent 7 (.prime .primitive (.composite (.prime .primitive (.composite (.composite (.composite (.composite (.composite (.composite (.prime .primitive (.composite (.prime .primitive (.composite (.composite (.prime .primitive (.prime .primitive (.composite (.composite (.composite (.composite (.prime .primitive (.prime .primitive (.composite (.composite (.prime .primitive (.composite (.composite (.prime .primitive (.composite (.prime .primitive (.composite (.composite (.prime .primitive (.composite (.composite (.prime .primitive (.palette 4 4 [195, 200, 204, 217] [1290111605]))))))))))))))))))))))))))))))))))))) .size) (.prime (.exponent 7 (.composite (.prime .primitive (.composite (.composite (.composite (.composite (.composite (.composite (.prime .primitive (.composite (.prime .primitive (.composite (.composite (.prime .primitive (.prime .primitive (.composite (.composite (.composite (.composite (.prime .primitive (.prime .primitive (.composite (.composite (.prime .primitive (.composite (.composite (.prime .primitive (.composite (.prime .primitive (.composite (.composite (.prime .primitive (.composite (.composite (.prime .primitive (.prime .primitive .size)))))))))))))))))))))))))))))))))))) .size) (.composite (.prime (.exponent 7 (.palette 4 4 [192, 221, 287, 602] []) .size) (.composite (.composite (.composite (.composite (.composite (.composite (.prime (.exponent 7 (.palette 4 4 [186, 210, 260, 489] [39749987737]) .size) (.composite (.prime (.exponent 7 (.palette 4 4 [185, 205, 249, 417] [48973918925]) .size) (.composite (.composite (.prime (.exponent 7 (.palette 4 4 [183, 201, 233, 362] [5923674095]) .size) (.prime (.exponent 7 (.palette 4 4 [182, 195, 222, 315] [10939755157]) .size) (.composite (.composite (.composite (.composite (.prime (.exponent 7 (.palette 4 4 [179, 190, 209, 269] [28627261067]) .size) (.prime (.exponent 7 (.palette 4 4 [179, 187, 200, 240] []) .size) (.composite (.composite (.prime (.palette 4 4 [177, 182, 190, 209] [393608275]) (.composite (.composite (.prime (.palette 4 4 [175, 178, 181, 184] [376520941]) .size))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (.exponent 6 (.palette 4 4 [82, 96, 123, 187, 598] [6340586639]) .size)) (.prime (.exponent 6 (.composite (.prime .primitive (.composite (.composite (.prime .primitive (.composite (.composite (.prime .primitive (.prime .primitive (.composite (.composite (.prime (.palette 4 4 [216, 314, 652, 5391] []) (.composite (.prime (.exponent 7 (.palette 4 4 [213, 305, 601, 4352] [24587719963]) .size) (.prime (.exponent 7 (.palette 4 4 [212, 294, 555, 3471] []) .size) (.composite (.composite (.prime (.exponent 7 (.palette 4 4 [208, 282, 503, 2612] [22052886899]) .size) (.composite (.prime (.exponent 7 (.palette 4 4 [205, 271, 454, 2043] [4544372719]) .size) (.composite (.composite (.prime (.exponent 7 (.palette 4 4 [201, 257, 411, 1646] [13691520709]) .size) (.composite (.composite (.composite (.prime (.exponent 7 (.palette 4 4 [197, 247, 382, 1369] [40139276189]) .size) (.composite (.prime (.exponent 7 (.palette 4 4 [195, 242, 364, 1219] [14542812217]) .size) (.prime (.exponent 7 (.palette 4 4 [194, 237, 350, 1089] []) .size) (.composite (.prime (.exponent 7 (.palette 4 4 [192, 233, 334, 883] [4371114679]) .size) (.prime (.exponent 7 (.palette 4 4 [191, 228, 307, 721] [36501936209]) .size) (.composite (.prime (.exponent 7 (.palette 4 4 [190, 217, 280, 574] []) .size) (.composite (.composite (.composite (.composite (.composite (.composite (.prime (.exponent 7 (.palette 4 4 [184, 207, 254, 466] [46367237891]) .size) (.composite (.prime (.exponent 7 (.palette 4 4 [183, 201, 243, 397] [26943736063]) .size) (.composite (.composite (.prime (.exponent 7 (.palette 4 4 [181, 198, 228, 345] [57111717205]) .size) (.prime (.exponent 7 (.palette 4 4 [180, 192, 217, 301] [33284860439]) .size) (.composite (.composite (.composite (.composite (.prime (.exponent 7 (.palette 4 4 [177, 187, 204, 256] [39538937929]) .size) (.prime (.exponent 7 (.palette 4 4 [176, 184, 195, 229] []) .size) (.composite (.composite (.prime (.exponent 7 (.palette 4 4 [175, 179, 186, 200] [18660322145]) .size) .size))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (.exponent 6 (.composite (.prime .primitive (.composite (.composite (.prime .primitive (.palette 4 4 [80, 87, 98, 119, 200] [1023312887])))))) .size)) (.cut 0)))) (.exponent 5 (.palette 4 4 [74, 84, 99, 127, 197, 663] []) .size))) _ (by decide) (by decide) (by decide)

theorem node2042 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨13,2,true⟩,⟨31,1,true⟩,⟨37,1,true⟩,⟨41,1,true⟩],49,6⟩ : Box).ClosedBelow (10^21) :=
  sound (cuts := []) (by simp) (.composite (.composite (.prime (.exponent 6 (.composite (.composite (.prime (.exponent 7 (.prime (.palette 4 4 [352, 810, 9244] []) (.composite (.composite (.prime (.palette 4 4 [342, 750, 7724] [14116060729]) (.composite (.prime (.palette 4 4 [335, 719, 6551] [15709198397]) (.prime (.palette 4 4 [332, 682, 5604] [21584021395]) (.composite (.composite (.prime (.palette 4 4 [323, 639, 4596] [16571587237]) (.composite (.prime (.palette 4 4 [318, 602, 3743] [16648569353]) (.composite (.composite (.prime (.palette 4 4 [311, 557, 3076] [15526193891]) (.composite (.composite (.composite (.prime (.palette 4 4 [302, 523, 2658] [15244664011]) (.composite (.prime (.palette 4 4 [298, 507, 2409] [16319895311]) (.prime (.palette 4 4 [296, 493, 2233] [23999701213]) (.composite (.prime (.palette 4 4 [292, 479, 2035] [18121615745]) (.prime (.palette 4 4 [290, 466, 1714] [16011106231]) (.composite (.prime (.palette 4 4 [287, 432, 1426] [9441615131]) (.composite (.composite (.composite (.composite (.composite (.composite (.prime (.palette 4 4 [276, 401, 1176] [1343046037]) (.composite (.prime (.palette 4 4 [273, 386, 1075] [11288033657]) (.composite (.composite (.prime (.palette 4 4 [269, 375, 945] [13269244115]) (.prime (.palette 4 4 [268, 359, 857] [22315300129]) (.composite (.composite (.composite (.composite (.prime (.palette 4 4 [262, 345, 759] [4721632127]) .ratio))))))))))))))))))))))))))))))))))))))))))))) (.palette 4 4 [82, 90, 105, 156] [1864468241])) (.prime (.palette 4 4 [225, 338, 738, 7471] []) (.composite (.composite (.prime (.exponent 7 (.palette 4 4 [220, 321, 675, 5769] [122239129379]) (.palette 4 4 [77, 79, 82, 86] [287785889])) (.composite (.prime (.exponent 7 (.palette 4 4 [217, 312, 621, 4657] [78957618703]) .size) (.prime (.exponent 7 (.palette 4 4 [215, 301, 575, 3715] []) .size) (.composite (.composite (.prime (.exponent 7 (.composite (.prime (.palette 4 4 [289, 520, 2795] [8958383869]) (.composite (.composite (.prime (.palette 4 4 [282, 481, 2297] [13435407199]) (.composite (.composite (.composite (.prime (.palette 4 4 [274, 452, 1985] [3003510119]) (.composite (.prime (.palette 4 4 [270, 438, 1799] [15356984827]) (.prime (.palette 4 4 [268, 426, 1667] [5964508001]) (.composite (.prime (.palette 4 4 [265, 414, 1520] [4232171989]) (.prime (.palette 4 4 [263, 403, 1280] [23712548291]) (.composite (.prime (.palette 4 4 [260, 373, 1065] [5722519543]) (.composite (.composite (.composite (.composite (.composite (.composite (.prime (.palette 4 4 [250, 347, 878] [5091690617]) .ratio)))))))))))))))))))))))) .size) (.composite (.prime (.exponent 7 (.palette 4 4 [208, 277, 469, 2186] [134380505107]) .size) (.composite (.composite (.prime (.exponent 7 (.palette 4 4 [205, 263, 426, 1762] [19709776465]) .size) (.composite (.composite (.composite (.prime (.exponent 7 (.palette 4 4 [200, 252, 396, 1465] [116150858441]) .size) (.composite (.prime (.palette 4 4 [198, 247, 377, 1304] [1937391733]) (.prime (.exponent 7 (.palette 4 4 [197, 243, 362, 1165] []) .size) (.composite (.prime (.exponent 7 (.palette 4 4 [196, 238, 346, 945] [197064954043]) .size) .ratio))))))))))))))))))))))))))) (.exponent 6 (.palette 4 4 [78, 84, 93, 111, 174] [69190012069]) .size)) (.composite (.composite (.prime (.exponent 6 (.prime (.palette 4 4 [219, 326, 699, 6711] []) (.composite (.composite (.prime (.exponent 7 (.palette 4 4 [214, 310, 639, 5182] [21392572877]) .size) (.composite (.prime (.exponent 7 (.prime (.palette 4 4 [301, 589, 4183] [1781563801]) (.composite (.composite (.prime (.palette 4 4 [293, 552, 3431] [26587058191]) (.composite (.prime (.palette 4 4 [288, 520, 2794] [14020077755]) (.composite (.composite (.prime (.palette 4 4 [282, 481, 2296] [7268093321]) (.composite (.composite (.composite (.prime (.palette 4 4 [274, 452, 1984] [9332612161]) (.composite (.prime (.palette 4 4 [270, 438, 1798] [11841255821]) (.prime (.palette 4 4 [268, 426, 1666] [8475368887]) (.composite (.prime (.palette 4 4 [265, 414, 1519] [19327824419]) (.prime (.palette 4 4 [263, 403, 1280] [22529191045]) (.composite (.prime (.palette 4 4 [260, 373, 1065] [19444944689]) .ratio))))))))))))))))))))) .size) (.prime (.exponent 7 (.palette 4 4 [210, 291, 545, 3337] []) .size) (.composite (.composite (.prime (.exponent 7 (.palette 4 4 [205, 278, 493, 2511] [14258844713]) .size) (.composite (.prime (.exponent 7 (.palette 4 4 [203, 267, 445, 1964] [15647198173]) .size) (.composite (.composite (.prime (.exponent 7 (.palette 4 4 [199, 254, 403, 1583] [15378669823]) .size) (.composite (.composite (.composite (.prime (.exponent 7 (.palette 4 4 [195, 243, 375, 1316] [2252051975]) .size) (.composite (.prime (.exponent 7 (.palette 4 4 [193, 239, 357, 1171] [33219556891]) .size) (.prime (.exponent 7 (.palette 4 4 [192, 234, 344, 1047] []) .size) .ratio)))))))))))))))))))))) (.exponent 6 (.palette 4 4 [75, 79, 83, 91, 113] [17392931461]) .size)) (.prime (.palette 4 4 [168, 212, 306, 629, 5012] []) (.composite (.composite (.prime (.exponent 6 (.composite (.prime (.exponent 7 (.palette 4 4 [204, 289, 552, 3683] [142808226377]) .size) (.prime (.exponent 7 (.palette 4 4 [203, 278, 511, 2938] []) .size) (.composite (.composite (.prime (.exponent 7 (.palette 4 4 [199, 267, 463, 2211] [10699336465]) .size) (.composite (.prime (.exponent 7 (.palette 4 4 [197, 256, 418, 1729] [178762596581]) .size) (.composite (.composite (.prime (.exponent 7 (.palette 4 4 [193, 243, 378, 1394] [39374683223]) .size) (.composite (.composite (.composite (.prime (.palette 4 4 [189, 233, 352, 1159] [1663985311]) (.composite (.prime (.palette 4 4 [187, 229, 335, 1031] [113060819]) .ratio))))))))))))))))) .size) (.composite (.prime (.exponent 6 (.prime (.exponent 7 (.palette 4 4 [200, 273, 496, 2773] []) .size) (.composite (.composite (.prime (.palette 4 4 [196, 262, 449, 2087] [2067796853]) (.composite (.prime (.exponent 7 (.palette 4 4 [194, 251, 406, 1632] [148876518169]) .size) (.composite (.composite (.prime (.exponent 7 (.palette 4 4 [190, 239, 368, 1315] [8912510611]) .size) (.composite (.composite (.composite (.prime (.palette 4 4 [186, 229, 342, 1094] [1517585147]) (.composite (.prime (.palette 4 4 [184, 224, 325, 973] [1484133247]) .ratio))))))))))))))) .size) (.prime (.exponent 6 (.palette 4 4 [162, 195, 259, 443, 2029] []) .size) (.composite (.composite (.prime (.exponent 6 (.composite (.prime (.exponent 7 (.palette 4 4 [189, 243, 384, 1467] [44122554977]) .size) (.composite (.composite (.prime (.exponent 7 (.palette 4 4 [185, 230, 348, 1182] [44535306923]) .size) (.composite (.composite (.composite (.prime (.exponent 7 (.palette 4 4 [181, 221, 324, 983] [55107020371]) .size) .ratio))))))))) .size) (.composite (.prime (.exponent 6 (.composite (.composite (.prime (.exponent 7 (.palette 4 4 [183, 227, 340, 1125] [19687953799]) .size) .ratio))) .size) .ratio)))))))))))))))))) _ (by decide) (by decide) (by decide)

theorem node2043 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨13,2,true⟩,⟨31,1,true⟩,⟨37,1,true⟩],45,7⟩ : Box).ClosedBelow (10^21) :=
  sound (cuts := []) (by simp) (.composite (.prime (.exponent 5 (.composite (.composite (.prime (.exponent 6 (.composite (.composite (.prime (.exponent 7 (.palette 4 4 [219, 337, 756, 8064] [6533216461]) (.palette 4 4 [79, 86, 98, 136] [2105066135])) (.prime (.palette 4 4 [218, 323, 689, 6517] []) (.composite (.composite (.prime (.exponent 7 (.palette 4 4 [213, 307, 630, 5032] [58232646485]) .size) (.composite (.prime (.exponent 7 (.palette 4 4 [209, 298, 580, 4062] [126311736649]) .size) (.prime (.exponent 7 (.palette 4 4 [208, 288, 537, 3240] []) .size) (.composite (.composite (.prime (.exponent 7 (.palette 4 4 [204, 276, 486, 2439] [3010137617]) .size) (.composite (.prime (.exponent 7 (.palette 4 4 [201, 265, 438, 1907] [37333639141]) .size) (.composite (.composite (.prime (.palette 4 4 [198, 251, 397, 1537] [2049761623]) (.composite (.composite (.composite (.prime (.palette 4 4 [194, 241, 369, 1278] [2237488031]) (.composite (.prime (.palette 4 4 [192, 236, 352, 1137] [70137043]) .ratio)))))))))))))))))))))))) (.exponent 6 (.palette 4 4 [76, 81, 89, 103, 152] [107204255779]) .size)) (.composite (.composite (.prime (.exponent 6 (.prime (.palette 4 4 [212, 311, 653, 5854] []) (.composite (.composite (.prime (.exponent 7 (.palette 4 4 [207, 296, 597, 4520] [6514872635]) .size) (.composite (.prime (.exponent 7 (.palette 4 4 [204, 288, 550, 3649] [29313416071]) .size) (.prime (.exponent 7 (.palette 4 4 [203, 278, 509, 2911] []) .size) (.composite (.composite (.prime (.exponent 7 (.palette 4 4 [199, 266, 461, 2190] [27383357759]) .size) (.composite (.prime (.exponent 7 (.palette 4 4 [196, 256, 416, 1713] [34266950059]) .size) (.composite (.composite (.prime (.exponent 7 (.palette 4 4 [193, 243, 377, 1380] [43605004249]) .size) (.composite (.composite (.composite (.prime (.exponent 7 (.palette 4 4 [189, 233, 350, 1148] [13189512209]) .size) .ratio))))))))))))))))))) (.exponent 6 (.palette 4 4 [73, 76, 80, 85, 99] [19196242243]) .size)) (.prime (.palette 4 4 [164, 205, 293, 587, 4372] []) (.composite (.composite (.prime (.exponent 6 (.composite (.prime (.palette 4 4 [198, 276, 516, 3213] [1935560735]) (.prime (.palette 4 4 [196, 266, 477, 2563] [1802933713]) (.composite (.composite (.prime (.palette 4 4 [192, 255, 432, 1929] [2842842775]) (.composite (.prime (.exponent 7 (.palette 4 4 [190, 245, 390, 1509] [23533172195]) .size) (.composite (.composite (.prime (.palette 4 4 [187, 233, 353, 1216] [2621354561]) .ratio))))))))))) .size) (.composite (.prime (.exponent 6 (.prime (.exponent 7 (.palette 4 4 [193, 261, 464, 2419] []) .size) (.composite (.composite (.prime (.exponent 7 (.palette 4 4 [190, 250, 420, 1820] [40894814675]) .size) (.composite (.prime (.palette 4 4 [187, 240, 379, 1424] [2305759183]) (.composite (.composite (.prime (.exponent 7 (.palette 4 4 [184, 228, 343, 1147] [25446686053]) .size) .ratio))))))))) .size) (.prime (.exponent 6 (.palette 4 4 [158, 188, 248, 414, 1770] []) .size) (.composite (.composite (.prime (.exponent 6 (.composite (.prime (.exponent 7 (.palette 4 4 [182, 232, 359, 1279] [3058734023]) .size) .ratio)) .size) .ratio)))))))))))))))) (.exponent 5 (.palette 4 4 [73, 78, 84, 93, 110, 171] []) .size)) (.composite (.composite (.prime (.exponent 5 (.composite (.composite (.prime (.exponent 6 (.prime (.palette 4 4 [206, 299, 615, 5192] []) (.composite (.composite (.prime (.exponent 7 (.palette 4 4 [201, 284, 562, 4009] [15808935713]) .size) (.composite (.prime (.exponent 7 (.palette 4 4 [198, 276, 518, 3236] [24601907653]) .size) (.prime (.exponent 7 (.palette 4 4 [197, 267, 479, 2581] []) .size) (.composite (.composite (.prime (.exponent 7 (.palette 4 4 [193, 255, 434, 1942] [41502487661]) .size) (.composite (.prime (.exponent 7 (.palette 4 4 [190, 246, 391, 1519] [4283274097]) .size) (.composite (.composite (.prime (.exponent 7 (.palette 4 4 [187, 233, 355, 1224] [30941744731]) .size) .ratio))))))))))))))) (.exponent 6 (.palette 4 4 [71, 74, 76, 80, 88] [141909155257]) .size)) (.prime (.palette 4 4 [160, 199, 281, 553, 3877] []) (.composite (.composite (.prime (.exponent 6 (.composite (.prime (.palette 4 4 [192, 265, 486, 2849] [1812371213]) (.prime (.palette 4 4 [190, 256, 449, 2273] [2523872707]) (.composite (.composite (.prime (.exponent 7 (.palette 4 4 [187, 245, 407, 1710] [43250386933]) .size) (.composite (.prime (.exponent 7 (.palette 4 4 [184, 235, 367, 1338] [225776718233]) .size) .ratio)))))))) .size) (.composite (.prime (.exponent 6 (.prime (.exponent 7 (.palette 4 4 [188, 251, 436, 2145] []) .size) (.composite (.composite (.prime (.palette 4 4 [184, 240, 395, 1614] [2252589161]) (.composite (.prime (.palette 4 4 [182, 231, 357, 1262] [1268417821]) .ratio)))))) .size) (.prime (.exponent 6 (.palette 4 4 [154, 183, 238, 390, 1570] []) .size) .ratio)))))))))) (.exponent 5 (.composite (.composite (.prime (.palette 4 4 [73, 76, 79, 84, 97] [439247479]) .size))) .size)) (.composite (.composite (.prime (.exponent 5 (.prime (.palette 4 4 [157, 194, 271, 524, 3483] []) (.composite (.composite (.prime (.exponent 6 (.composite (.prime (.exponent 7 (.palette 4 4 [187, 256, 460, 2560] [43841457923]) .size) (.prime (.exponent 7 (.palette 4 4 [185, 247, 426, 2042] []) .size) (.composite (.composite (.prime (.exponent 7 (.composite (.prime (.palette 4 4 [236, 386, 1536] [54613825433]) (.composite (.composite (.prime (.palette 4 4 [231, 357, 1263] [28081119251]) .ratio))))) .size) .ratio)))))) .size) (.composite (.prime (.exponent 6 (.prime (.exponent 7 (.palette 4 4 [183, 242, 414, 1927] []) .size) (.composite (.composite (.prime (.exponent 7 (.palette 4 4 [179, 232, 375, 1450] [1085002343]) .size) .ratio)))) .size) (.prime (.exponent 6 (.palette 4 4 [151, 178, 230, 369, 1410] []) .size) .ratio))))))) .size) (.prime (.palette 4 4 [133, 153, 185, 253, 453, 2476] []) (.composite (.composite (.prime (.exponent 5 (.composite (.prime (.exponent 6 (.prime (.exponent 7 (.palette 4 4 [177, 232, 388, 1697] []) .size) (.composite (.composite (.prime (.palette 4 4 [173, 222, 351, 1277] [4112026111]) .ratio)))) .size) .ratio)) .size) .ratio)))))))))))) _ (by decide) (by decide) (by decide)

theorem node2044 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨13,2,true⟩,⟨31,1,true⟩,⟨37,1,true⟩],43,7⟩ : Box).ClosedBelow (10^21) :=
  sound (cuts := [(⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨13,2,true⟩,⟨31,1,true⟩,⟨37,1,true⟩],45,7⟩ : Box)]) (List.forall_mem_cons.mpr ⟨node2043,(by simp)⟩) (.prime (.exponent 5 (.composite (.prime (.exponent 6 (.composite (.composite (.prime (.exponent 7 (.palette 4 4 [238, 378, 944, 13315] [62404683581]) (.palette 4 4 [88, 100, 129, 251] [574454761])) (.composite (.composite (.prime (.exponent 7 (.palette 4 4 [231, 361, 840, 9939] [21072879059]) (.palette 4 4 [83, 92, 109, 168] [1217468233])) (.prime (.palette 4 4 [229, 346, 765, 8033] []) (.composite (.composite (.prime (.exponent 7 (.palette 4 4 [224, 329, 700, 6203] [52451329099]) (.palette 4 4 [78, 81, 85, 92] [1063440217])) (.composite (.prime (.exponent 7 (.palette 4 4 [221, 320, 644, 5007] [7026097367]) .size) (.prime (.exponent 7 (.palette 4 4 [219, 309, 596, 3994] []) .size) (.composite (.composite (.prime (.exponent 7 (.palette 4 4 [215, 296, 540, 3006] [20021327119]) .size) (.composite (.prime (.exponent 7 (.palette 4 4 [212, 284, 487, 2351] [72056500667]) .size) (.composite (.composite (.prime (.exponent 7 (.palette 4 4 [209, 270, 441, 1894] [33360261257]) .size) (.composite (.composite (.composite (.prime (.exponent 7 (.palette 4 4 [204, 258, 410, 1576] [120534804289]) .size) (.composite (.prime (.exponent 7 (.palette 4 4 [202, 253, 390, 1402] [35427289229]) .size) (.prime (.exponent 7 (.palette 4 4 [201, 249, 376, 1253] []) .size) (.composite (.prime (.exponent 7 (.palette 4 4 [199, 244, 359, 1016] [157093540643]) .size) .ratio)))))))))))))))))))))))))))))) (.exponent 6 (.palette 4 4 [81, 90, 105, 137, 283] []) .size)) (.composite (.composite (.prime (.exponent 6 (.composite (.composite (.prime (.exponent 7 (.palette 4 4 [224, 347, 791, 8814] [13579572329]) (.palette 4 4 [81, 89, 102, 149] [481083307])) (.prime (.palette 4 4 [223, 332, 721, 7124] []) (.composite (.composite (.prime (.exponent 7 (.palette 4 4 [217, 316, 659, 5500] [33549112657]) .size) (.composite (.prime (.exponent 7 (.palette 4 4 [214, 307, 607, 4440] [101361561269]) .size) (.prime (.exponent 7 (.palette 4 4 [213, 296, 561, 3542] []) .size) (.composite (.composite (.prime (.exponent 7 (.palette 4 4 [209, 284, 508, 2665] [2431668445]) .size) (.composite (.prime (.exponent 7 (.palette 4 4 [206, 273, 458, 2085] [129820385441]) .size) (.composite (.composite (.prime (.palette 4 4 [202, 259, 416, 1680] [1730713451]) (.composite (.composite (.composite (.prime (.exponent 7 (.palette 4 4 [198, 248, 386, 1397] [116883062035]) .size) (.composite (.prime (.exponent 7 (.palette 4 4 [196, 243, 368, 1243] [158949481655]) .size) (.prime (.exponent 7 (.palette 4 4 [195, 239, 354, 1111] []) .size) .ratio))))))))))))))))))))))))) (.exponent 6 (.palette 4 4 [77, 83, 92, 108, 166] [29701753799]) .size)) (.composite (.composite (.prime (.exponent 6 (.prime (.palette 4 4 [217, 321, 683, 6399] []) (.composite (.composite (.prime (.exponent 7 (.palette 4 4 [212, 305, 624, 4941] [9283010047]) .size) (.composite (.prime (.exponent 7 (.palette 4 4 [209, 296, 575, 3988] [26817813467]) .size) (.prime (.exponent 7 (.palette 4 4 [207, 286, 532, 3182] []) .size) (.composite (.composite (.prime (.exponent 7 (.palette 4 4 [203, 274, 481, 2394] [26910062131]) .size) (.composite (.prime (.exponent 7 (.palette 4 4 [201, 263, 434, 1873] [18591816623]) .size) (.composite (.composite (.prime (.exponent 7 (.palette 4 4 [197, 250, 394, 1509] [17972115461]) .size) (.composite (.composite (.composite (.prime (.exponent 7 (.palette 4 4 [193, 240, 366, 1255] [2342053597]) .size) (.composite (.prime (.exponent 7 (.palette 4 4 [191, 235, 348, 1117] [31471764089]) .size) .ratio))))))))))))))))))))) (.exponent 6 (.palette 4 4 [74, 78, 82, 88, 108] [25379920487]) .size)) (.prime (.palette 4 4 [167, 210, 302, 614, 4779] []) (.composite (.composite (.prime (.exponent 6 (.composite (.prime (.palette 4 4 [202, 284, 539, 3512] [2200070035]) (.prime (.palette 4 4 [201, 274, 499, 2802] [2212758941]) (.composite (.composite (.prime (.exponent 7 (.palette 4 4 [197, 263, 452, 2108] [16102431659]) .size) (.composite (.prime (.exponent 7 (.palette 4 4 [194, 252, 408, 1649] [154840377991]) .size) (.composite (.composite (.prime (.exponent 7 (.palette 4 4 [191, 240, 370, 1329] [35060262733]) .size) (.composite (.composite (.composite (.prime (.palette 4 4 [187, 230, 343, 1105] [2214388709]) .ratio))))))))))))))) .size) (.composite (.prime (.exponent 6 (.prime (.palette 4 4 [198, 269, 485, 2644] [2708115889]) (.composite (.composite (.prime (.palette 4 4 [194, 258, 439, 1990] [2609520055]) (.composite (.prime (.palette 4 4 [191, 247, 396, 1556] [1906195331]) (.composite (.composite (.prime (.exponent 7 (.palette 4 4 [188, 235, 359, 1254] [28994232353]) .size) (.composite (.composite (.composite (.prime (.palette 4 4 [184, 225, 334, 1043] [1602003481]) .ratio))))))))))))) .size) (.prime (.exponent 6 (.palette 4 4 [161, 192, 255, 433, 1935] []) .size) (.composite (.composite (.prime (.exponent 6 (.composite (.prime (.exponent 7 (.palette 4 4 [186, 239, 375, 1398] [52197250843]) .size) (.composite (.composite (.prime (.exponent 7 (.palette 4 4 [183, 227, 340, 1127] [37694553001]) .size) .ratio))))) .size) (.composite (.prime (.exponent 6 (.composite (.composite (.prime (.palette 4 4 [181, 223, 332, 1072] [1863915869]) .ratio))) .size) .ratio)))))))))))))))))))) (.exponent 5 (.composite (.prime (.exponent 6 (.palette 4 4 [83, 92, 108, 144, 309] [8313363811]) .size) (.composite (.composite (.prime (.exponent 6 (.palette 4 4 [81, 87, 99, 120, 204] [36938893849]) .size) (.composite (.composite (.prime (.exponent 6 (.palette 4 4 [79, 84, 91, 104, 148] [19645422007]) .size) (.prime (.palette 4 4 [78, 82, 86, 93, 111] []) .size))))))))) .size)) (.cut 0)) _ (by decide) (by decide) (by decide)

theorem node2045 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨13,2,true⟩,⟨31,1,true⟩,⟨41,1,true⟩],45,7⟩ : Box).ClosedBelow (10^21) :=
  sound (cuts := []) (by simp) (.composite (.prime (.exponent 5 (.composite (.composite (.prime (.exponent 6 (.composite (.composite (.prime (.exponent 7 (.palette 4 4 [214, 325, 718, 7277] [9378797753]) (.palette 4 4 [77, 83, 93, 123] [504729499])) (.prime (.palette 4 4 [212, 312, 655, 5881] []) (.composite (.composite (.prime (.exponent 7 (.palette 4 4 [207, 296, 598, 4541] [51343035937]) .size) (.composite (.prime (.exponent 7 (.palette 4 4 [204, 288, 551, 3666] [68994376901]) .size) (.prime (.exponent 7 (.palette 4 4 [203, 278, 510, 2924] [185034290059]) .size) (.composite (.composite (.prime (.palette 4 4 [199, 266, 462, 2201] [1839800173]) (.composite (.prime (.palette 4 4 [196, 256, 416, 1721] [1536072305]) (.composite (.composite (.prime (.exponent 7 (.palette 4 4 [193, 243, 378, 1387] [11202857819]) .size) (.composite (.composite (.composite (.prime (.exponent 7 (.palette 4 4 [189, 233, 351, 1153] [49344323971]) .size) .ratio)))))))))))))))))))))) (.exponent 6 (.palette 4 4 [74, 79, 86, 98, 137] [74604728951]) .size)) (.composite (.composite (.prime (.exponent 6 (.prime (.palette 4 4 [206, 301, 621, 5283] []) (.composite (.composite (.prime (.exponent 7 (.palette 4 4 [202, 286, 567, 4079] [15098742319]) .size) (.composite (.prime (.exponent 7 (.palette 4 4 [199, 278, 522, 3293] [27401317067]) .size) (.prime (.exponent 7 (.palette 4 4 [197, 268, 483, 2627] [13407516133]) .size) (.composite (.composite (.prime (.exponent 7 (.palette 4 4 [194, 257, 437, 1977] [15444956323]) .size) (.composite (.prime (.exponent 7 (.palette 4 4 [191, 247, 395, 1546] [17213100767]) .size) (.composite (.composite (.prime (.exponent 7 (.palette 4 4 [188, 234, 358, 1246] [44208058133]) .size) .ratio))))))))))))))) (.exponent 6 (.palette 4 4 [71, 74, 77, 80, 89] [27034000151]) .size)) (.prime (.palette 4 4 [161, 200, 283, 558, 3946] []) (.composite (.composite (.prime (.exponent 6 (.composite (.prime (.exponent 7 (.palette 4 4 [193, 266, 490, 2900] [197074859011]) .size) (.prime (.palette 4 4 [191, 257, 453, 2313] [2085773357]) (.composite (.composite (.prime (.palette 4 4 [187, 246, 410, 1741] [1886712731]) (.composite (.prime (.exponent 7 (.palette 4 4 [185, 237, 370, 1361] [61337458999]) .size) .ratio)))))))) .size) (.composite (.prime (.exponent 6 (.prime (.palette 4 4 [188, 252, 440, 2183] [1978906753]) (.composite (.composite (.prime (.palette 4 4 [185, 242, 399, 1643] [2043802471]) (.composite (.prime (.exponent 7 (.palette 4 4 [182, 232, 360, 1285] [238227634931]) .size) .ratio)))))) .size) (.prime (.exponent 6 (.composite (.composite (.prime (.palette 4 4 [183, 239, 393, 1598] [2537662217]) (.composite (.prime (.palette 4 4 [181, 230, 355, 1249] [2499569725]) .ratio))))) .size) .ratio))))))))))))) (.exponent 5 (.composite (.composite (.prime (.exponent 6 (.palette 4 4 [76, 81, 90, 104, 154] [82255273421]) .size) (.composite (.composite (.prime (.exponent 6 (.palette 4 4 [75, 79, 83, 90, 112] [13147723331]) .size) (.palette 4 4 [72, 74, 76, 78, 81, 83] [777001585]))))))) .size)) (.composite (.composite (.prime (.exponent 5 (.composite (.composite (.prime (.exponent 6 (.prime (.palette 4 4 [200, 289, 584, 4685] []) (.composite (.composite (.prime (.exponent 7 (.palette 4 4 [196, 275, 534, 3617] [17388240445]) .size) (.composite (.prime (.exponent 7 (.palette 4 4 [193, 267, 492, 2920] [21508681937]) .size) (.prime (.exponent 7 (.palette 4 4 [192, 258, 455, 2329] [4274341951]) .size) (.composite (.composite (.prime (.exponent 7 (.palette 4 4 [188, 247, 412, 1753] [27916765657]) .size) (.composite (.prime (.exponent 7 (.palette 4 4 [185, 237, 372, 1371] [9089846093]) .size) .ratio)))))))))))) (.exponent 6 (.palette 4 4 [70, 72, 74, 76, 79] [25156678517]) .size)) (.prime (.palette 4 4 [157, 194, 272, 525, 3499] []) (.composite (.composite (.prime (.exponent 6 (.composite (.prime (.palette 4 4 [187, 256, 462, 2571] [3611753977]) (.prime (.palette 4 4 [186, 247, 427, 2051] [3364341143]) (.composite (.composite (.prime (.palette 4 4 [182, 237, 387, 1544] [2422895681]) .ratio)))))) .size) (.composite (.prime (.exponent 6 (.prime (.palette 4 4 [183, 242, 415, 1936] [2869515475]) (.composite (.composite (.prime (.palette 4 4 [179, 232, 375, 1457] [1828466533]) .ratio)))) .size) (.prime (.exponent 6 (.composite (.composite (.prime (.exponent 7 (.composite (.prime (.palette 4 4 [230, 370, 1417] [51535630345]) .ratio)) .size) .ratio))) .size) .ratio)))))))))) (.exponent 5 (.composite (.composite (.prime (.palette 4 4 [71, 74, 77, 80, 88] [615575291]) .size))) .size)) (.composite (.composite (.prime (.exponent 5 (.prime (.palette 4 4 [153, 189, 262, 498, 3143] []) (.composite (.composite (.prime (.exponent 6 (.composite (.prime (.exponent 7 (.palette 4 4 [182, 247, 437, 2310] [12979954135]) .size) (.prime (.exponent 7 (.palette 4 4 [181, 238, 405, 1843] [51026165657]) .size) (.composite (.composite (.prime (.exponent 7 (.palette 4 4 [177, 228, 366, 1387] [27355447823]) .size) .ratio)))))) .size) (.composite (.prime (.exponent 6 (.prime (.exponent 7 (.palette 4 4 [178, 234, 393, 1739] [25117375261]) .size) .ratio) .size) .ratio)))))) .size) (.prime (.palette 4 4 [131, 150, 180, 244, 430, 2234] []) (.composite (.composite (.prime (.exponent 5 (.composite (.prime (.exponent 6 (.prime (.palette 4 4 [172, 224, 369, 1531] [4750168613]) .ratio) .size) .ratio)) .size) .ratio)))))))))))) _ (by decide) (by decide) (by decide)

theorem node2046 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨13,2,true⟩,⟨31,1,true⟩,⟨43,1,false⟩],45,7⟩ : Box).ClosedBelow (10^21) :=
  sound (cuts := []) (by simp) (.exponent 4 (.composite (.prime (.exponent 5 (.composite (.composite (.prime (.exponent 6 (.composite (.composite (.prime (.palette 4 4 [211, 320, 701, 6939] [2278043491]) (.prime (.palette 4 4 [210, 307, 639, 5608] []) (.composite (.composite (.prime (.exponent 7 (.palette 4 4 [205, 292, 584, 4330] [174733892699]) .size) (.composite (.prime (.exponent 7 (.palette 4 4 [202, 284, 538, 3495] [82864609063]) .size) (.prime (.exponent 7 (.palette 4 4 [200, 274, 498, 2788] [48536821577]) .size) (.composite (.composite (.prime (.exponent 7 (.palette 4 4 [196, 262, 451, 2098] [30106724831]) .size) (.composite (.prime (.exponent 7 (.palette 4 4 [194, 252, 407, 1641] [68180537035]) .size) (.composite (.composite (.prime (.palette 4 4 [191, 239, 369, 1322] [69376057]) .ratio)))))))))))))))))) (.exponent 6 (.palette 4 4 [74, 78, 85, 96, 130] [81016383661]) .size)) (.composite (.composite (.prime (.exponent 6 (.prime (.palette 4 4 [204, 296, 606, 5037] []) (.composite (.composite (.prime (.exponent 7 (.palette 4 4 [199, 282, 554, 3890] [17042206229]) .size) (.composite (.prime (.exponent 7 (.palette 4 4 [196, 274, 510, 3140] [5613636361]) .size) (.prime (.exponent 7 (.palette 4 4 [195, 264, 472, 2505] [30198292871]) .size) (.composite (.composite (.prime (.exponent 7 (.palette 4 4 [191, 253, 427, 1885] [37268013521]) .size) (.composite (.prime (.exponent 7 (.palette 4 4 [189, 243, 385, 1474] [48146202277]) .size) .ratio)))))))))))) (.exponent 6 (.palette 4 4 [71, 73, 76, 78, 85] [160215948685]) .size)) (.prime (.palette 4 4 [159, 198, 278, 545, 3762] []) (.composite (.composite (.prime (.exponent 6 (.composite (.prime (.palette 4 4 [190, 262, 479, 2765] [2742977777]) (.prime (.palette 4 4 [189, 253, 443, 2205] [2621744671]) (.composite (.composite (.prime (.palette 4 4 [185, 242, 401, 1660] [3061370617]) (.composite (.prime (.exponent 7 (.palette 4 4 [183, 233, 362, 1298] [85069883117]) .size) .ratio)))))))) .size) (.composite (.prime (.exponent 6 (.prime (.palette 4 4 [186, 248, 430, 2081] [3170822267]) (.composite (.composite (.prime (.exponent 7 (.palette 4 4 [183, 238, 389, 1566] [18259899389]) .size) .ratio)))) .size) (.prime (.exponent 6 (.composite (.composite (.prime (.palette 4 4 [181, 236, 384, 1523] [3599939539]) .ratio))) .size) .ratio))))))))))))) (.exponent 5 (.composite (.composite (.prime (.exponent 6 (.palette 4 4 [75, 80, 88, 102, 147] [72188567551]) .size) (.composite (.composite (.prime (.palette 4 4 [74, 78, 82, 88, 107] [226571185]) .size)))))) .size)) (.composite (.composite (.prime (.exponent 5 (.composite (.composite (.prime (.exponent 6 (.prime (.palette 4 4 [198, 285, 571, 4467] []) (.composite (.composite (.prime (.exponent 7 (.composite (.prime (.palette 4 4 [270, 522, 3449] [44784209977]) (.prime (.palette 4 4 [268, 494, 2950] [4363628375]) (.composite (.composite (.prime (.palette 4 4 [261, 464, 2420] [36225001601]) (.composite (.prime (.palette 4 4 [257, 437, 1971] [42139550485]) (.composite (.composite (.prime (.palette 4 4 [251, 404, 1619] [19397803111]) (.composite (.composite (.composite (.prime (.palette 4 4 [244, 379, 1399] [31843806767]) .ratio))))))))))))))) .size) (.composite (.prime (.exponent 7 (.palette 4 4 [191, 263, 480, 2784] [13849394923]) .size) (.prime (.exponent 7 (.palette 4 4 [189, 254, 444, 2221] [11859764165]) .size) (.composite (.composite (.prime (.exponent 7 (.palette 4 4 [186, 243, 402, 1671] [25432250819]) .size) (.composite (.prime (.exponent 7 (.palette 4 4 [183, 233, 363, 1307] [34345275007]) .size) .ratio)))))))))))) .size) (.prime (.palette 4 4 [155, 192, 267, 513, 3336] []) (.composite (.composite (.prime (.exponent 6 (.composite (.prime (.exponent 7 (.palette 4 4 [185, 252, 451, 2452] [99038133539]) .size) (.prime (.exponent 7 (.palette 4 4 [183, 243, 417, 1956] [68225632525]) .size) (.composite (.composite (.prime (.palette 4 4 [180, 233, 377, 1472] [2778273211]) .ratio)))))) .size) (.composite (.prime (.exponent 6 (.prime (.palette 4 4 [181, 238, 405, 1846] [1257709793]) (.composite (.composite (.prime (.palette 4 4 [177, 228, 367, 1389] [2734629383]) .ratio)))) .size) (.prime (.exponent 6 .ratio .size) .ratio)))))))))) (.exponent 5 (.composite (.composite (.prime (.palette 4 4 [70, 73, 75, 78, 84] [1822149145]) .size))) .size)) (.composite (.composite (.prime (.exponent 5 (.prime (.palette 4 4 [152, 187, 258, 486, 2997] []) (.composite (.composite (.prime (.exponent 6 (.composite (.prime (.exponent 7 (.palette 4 4 [180, 243, 427, 2202] [42268728269]) .size) (.prime (.exponent 7 (.palette 4 4 [178, 235, 395, 1757] [59705183491]) .size) .ratio))) .size) (.composite (.prime (.exponent 6 (.prime (.exponent 7 (.palette 4 4 [176, 230, 384, 1658] [36696452975]) .size) .ratio) .size) .ratio)))))) .size) (.prime (.palette 4 4 [130, 148, 178, 240, 420, 2130] []) (.composite (.composite (.prime (.exponent 5 (.composite (.prime (.exponent 6 (.prime (.palette 4 4 [170, 220, 360, 1460] [2848977991]) .ratio) .size) .ratio)) .size) .ratio)))))))))))) (.exponent 4 (.composite (.prime (.exponent 5 (.composite (.composite (.prime (.exponent 6 (.palette 4 4 [77, 82, 91, 107, 161] [15120431603]) .size) (.composite (.composite (.prime (.palette 4 4 [75, 79, 84, 92, 117] [1064892413]) (.prime (.palette 4 4 [75, 77, 79, 83, 87] []) .size))))))) .size) (.composite (.composite (.prime (.exponent 5 (.composite (.composite (.prime (.palette 4 4 [73, 77, 81, 87, 103] [843942407]) .size))) .size) .size))))) .size)) _ (by decide) (by decide) (by decide)

theorem node2047 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨13,2,true⟩,⟨31,1,true⟩,⟨41,1,false⟩],43,7⟩ : Box).ClosedBelow (10^21) :=
  sound (cuts := [(⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨13,2,true⟩,⟨31,1,true⟩,⟨41,1,true⟩],45,7⟩ : Box)]) (List.forall_mem_cons.mpr ⟨node2045,(by simp)⟩) (.exponent 4 (.prime (.exponent 5 (.composite (.prime (.exponent 6 (.composite (.composite (.prime (.exponent 7 (.palette 4 4 [232, 366, 897, 12016] [17612825449]) (.palette 4 4 [85, 97, 123, 226] [1469228261])) (.composite (.composite (.prime (.exponent 7 (.palette 4 4 [225, 349, 798, 8970] [19625125735]) (.palette 4 4 [81, 89, 103, 152] [121327301])) (.prime (.palette 4 4 [223, 334, 727, 7249] []) (.composite (.composite (.prime (.exponent 7 (.palette 4 4 [218, 318, 665, 5597] [61939074815]) (.palette 4 4 [76, 78, 81, 83] [800415893])) (.composite (.prime (.exponent 7 (.palette 4 4 [215, 309, 612, 4518] [26843539675]) .size) (.prime (.exponent 7 (.palette 4 4 [214, 298, 566, 3604] [26848139477]) .size) (.composite (.composite (.prime (.exponent 7 (.palette 4 4 [209, 286, 512, 2712] [15287970611]) .size) (.composite (.prime (.palette 4 4 [207, 274, 462, 2122] [6583471]) (.composite (.composite (.prime (.exponent 7 (.palette 4 4 [203, 261, 419, 1709] [7126698757]) .size) (.composite (.composite (.composite (.prime (.palette 4 4 [199, 250, 390, 1422] [1912070621]) (.composite (.prime (.exponent 7 (.palette 4 4 [197, 245, 371, 1265] [164892410233]) .size) (.prime (.exponent 7 (.palette 4 4 [196, 240, 357, 1131] []) .size) .ratio)))))))))))))))))))))))))))) (.exponent 6 (.palette 4 4 [79, 88, 101, 130, 255] [83104384723]) .size)) (.composite (.composite (.prime (.exponent 6 (.composite (.composite (.prime (.exponent 7 (.palette 4 4 [219, 335, 751, 7954] [21637426021]) (.palette 4 4 [79, 86, 97, 134] [1357213919])) (.prime (.palette 4 4 [217, 321, 685, 6429] []) (.composite (.composite (.prime (.exponent 7 (.palette 4 4 [212, 305, 626, 4964] [72921657773]) .size) (.composite (.prime (.exponent 7 (.palette 4 4 [209, 297, 576, 4007] [148355186689]) .size) (.prime (.exponent 7 (.palette 4 4 [207, 286, 533, 3196] [26709810191]) .size) (.composite (.composite (.prime (.palette 4 4 [203, 274, 483, 2405] [2104840841]) (.composite (.prime (.exponent 7 (.composite (.composite (.prime (.palette 4 4 [264, 435, 1881] [174299811845]) (.composite (.composite (.composite (.prime (.palette 4 4 [256, 409, 1626] [36445265629]) (.composite (.prime (.palette 4 4 [253, 397, 1474] [7784733305]) (.prime (.palette 4 4 [251, 385, 1365] [7633573435]) (.composite (.prime (.palette 4 4 [248, 375, 1244] [157823828087]) .ratio)))))))))))) .size) (.composite (.composite (.prime (.palette 4 4 [197, 250, 395, 1516] [2262307231]) (.composite (.composite (.composite (.prime (.exponent 7 (.palette 4 4 [193, 240, 367, 1261] [14221230503]) .size) (.composite (.prime (.exponent 7 (.palette 4 4 [191, 235, 349, 1122] [141226857787]) .size) .ratio)))))))))))))))))))))))) (.exponent 6 (.palette 4 4 [76, 81, 89, 103, 150] [44076810763]) .size)) (.composite (.composite (.prime (.exponent 6 (.prime (.palette 4 4 [211, 310, 649, 5775] []) (.composite (.composite (.prime (.exponent 7 (.palette 4 4 [206, 295, 593, 4459] [23597676131]) .size) (.composite (.prime (.exponent 7 (.palette 4 4 [203, 286, 546, 3599] [34061953615]) .size) (.prime (.exponent 7 (.palette 4 4 [202, 276, 505, 2871] [27251130017]) .size) (.composite (.composite (.prime (.exponent 7 (.palette 4 4 [198, 265, 457, 2161] [17672403527]) .size) (.composite (.prime (.exponent 7 (.palette 4 4 [195, 254, 413, 1690] [30714461011]) .size) (.composite (.composite (.prime (.exponent 7 (.palette 4 4 [192, 241, 374, 1362] [17087505937]) .size) (.composite (.composite (.composite (.prime (.exponent 7 (.palette 4 4 [188, 231, 348, 1133] [28305696905]) .size) .ratio))))))))))))))))))) (.exponent 6 (.palette 4 4 [73, 76, 79, 84, 97] [132924498475]) .size)) (.prime (.palette 4 4 [163, 204, 291, 583, 4313] []) (.composite (.composite (.prime (.exponent 6 (.composite (.prime (.exponent 7 (.palette 4 4 [197, 274, 512, 3169] [100702163495]) .size) (.prime (.exponent 7 (.palette 4 4 [195, 265, 474, 2528] [80604460105]) .size) (.composite (.composite (.prime (.palette 4 4 [192, 254, 429, 1903] [1601707231]) (.composite (.prime (.exponent 7 (.palette 4 4 [189, 244, 387, 1488] [142318583243]) .size) (.composite (.composite (.prime (.palette 4 4 [186, 231, 351, 1199] [2347801913]) .ratio))))))))))) .size) (.composite (.prime (.exponent 6 (.prime (.exponent 7 (.palette 4 4 [193, 260, 460, 2386] [166116104333]) .size) (.composite (.composite (.prime (.palette 4 4 [189, 249, 417, 1795] [2438189627]) (.composite (.prime (.palette 4 4 [187, 239, 376, 1404] [2433338455]) (.composite (.composite (.prime (.palette 4 4 [183, 227, 341, 1131] [2654503741]) .ratio))))))))) .size) (.prime (.exponent 6 (.composite (.composite (.prime (.palette 4 4 [188, 247, 411, 1746] [3200376181]) (.composite (.prime (.palette 4 4 [185, 237, 371, 1366] [2197079321]) .ratio))))) .size) (.composite (.composite (.prime (.exponent 6 (.composite (.prime (.exponent 7 (.palette 4 4 [182, 231, 357, 1262] [41901883535]) .size) .ratio)) .size) .ratio)))))))))))))))))) (.exponent 5 (.composite (.prime (.exponent 6 (.palette 4 4 [81, 90, 104, 136, 279] [11759100599]) .size) (.composite (.composite (.prime (.exponent 6 (.palette 4 4 [79, 85, 95, 114, 184] [74099118677]) .size) (.composite (.composite (.prime (.exponent 6 (.prime (.palette 4 4 [82, 88, 99, 134] []) (.palette 4 4 [77, 80, 84, 90, 103] [1791764027])) .size) (.prime (.palette 4 4 [77, 80, 83, 89, 100] []) .size))))))))) .size)) (.cut 0)) (.exponent 4 (.prime (.exponent 5 (.composite (.prime (.exponent 6 (.palette 4 4 [82, 91, 106, 140, 293] [73844093557]) .size) (.composite (.composite (.prime (.exponent 6 (.palette 4 4 [80, 86, 97, 117, 194] [71515472623]) .size) (.composite (.composite (.prime (.palette 4 4 [78, 83, 90, 101, 140] [1637522881]) (.prime (.palette 4 4 [77, 81, 84, 91, 105] []) .size))))))))) .size) (.composite (.prime (.exponent 5 (.composite (.composite (.prime (.exponent 6 (.palette 4 4 [78, 84, 94, 112, 177] [68025800171]) .size) (.composite (.composite (.prime (.exponent 6 (.palette 4 4 [77, 81, 87, 96, 128] [17174839685]) .size) (.prime (.palette 4 4 [76, 79, 82, 87, 96] []) .size))))))) .size) (.composite (.composite (.prime (.exponent 5 (.composite (.composite (.prime (.exponent 6 (.palette 4 4 [75, 79, 83, 91, 114] [4100419871]) .size) (.prime (.palette 4 4 [74, 76, 78, 82, 85] []) .size)))) .size) .size)))))) .size)) _ (by decide) (by decide) (by decide)

theorem node2048 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨13,2,true⟩,⟨31,1,true⟩,⟨37,1,false⟩],39,7⟩ : Box).ClosedBelow (10^21) :=
  sound (cuts := [(⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨13,2,true⟩,⟨31,1,true⟩,⟨37,1,true⟩,⟨41,1,true⟩],49,6⟩ : Box),(⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨13,2,true⟩,⟨31,1,true⟩,⟨37,1,true⟩],43,7⟩ : Box)]) (List.forall_mem_cons.mpr ⟨node2042,(List.forall_mem_cons.mpr ⟨node2044,(by simp)⟩)⟩) (.exponent 4 (.composite (.prime (.exponent 5 (.prime (.exponent 6 (.composite (.prime (.exponent 7 (.palette 4 4 [253, 427, 1152, 21759] [64988213945]) (.palette 4 4 [96, 118, 168, 462] [997745047])) (.composite (.composite (.prime (.exponent 7 (.palette 4 4 [246, 396, 1011, 15264] [72156073211]) (.palette 4 4 [91, 105, 138, 288] [864853615])) (.composite (.composite (.prime (.exponent 7 (.palette 4 4 [239, 378, 899, 11394] [15972200309]) (.palette 4 4 [86, 97, 117, 193] [214955023])) (.prime (.palette 4 4 [237, 362, 819, 9209] []) (.composite (.composite (.prime (.exponent 7 (.palette 4 4 [232, 344, 749, 7110] [97931796541]) (.palette 4 4 [81, 84, 91, 106] [307764607])) (.composite (.prime (.exponent 7 (.palette 4 4 [228, 335, 690, 5740] [93063215825]) .size) (.prime (.exponent 7 (.palette 4 4 [227, 323, 638, 4579] []) .size) (.composite (.composite (.prime (.exponent 7 (.palette 4 4 [222, 309, 578, 3446] [19008037849]) .size) (.composite (.prime (.exponent 7 (.palette 4 4 [220, 297, 521, 2695] [11829374285]) .size) (.composite (.composite (.prime (.exponent 7 (.palette 4 4 [216, 282, 473, 2172] [7705069775]) .size) (.composite (.composite (.composite (.prime (.exponent 7 (.palette 4 4 [211, 271, 439, 1806] [68525428567]) .size) (.composite (.prime (.exponent 7 (.palette 4 4 [209, 265, 418, 1607] [145256637227]) .size) (.prime (.exponent 7 (.palette 4 4 [208, 260, 402, 1437] []) .size) (.composite (.prime (.exponent 7 (.palette 4 4 [206, 255, 384, 1165] [55664460197]) .size) (.prime (.exponent 7 (.palette 4 4 [205, 251, 353, 951] [4269091699]) .size) (.composite (.prime (.exponent 7 (.palette 4 4 [203, 238, 322, 757] [173239757543]) .size) .ratio))))))))))))))))))))))))))))))))))) (.exponent 6 (.palette 4 4 [85, 99, 122, 175, 506] [49969522021]) .size)) (.composite (.prime (.exponent 6 (.composite (.composite (.prime (.exponent 7 (.palette 4 4 [240, 385, 967, 13965] [14128343335]) (.palette 4 4 [89, 102, 132, 263] [842155883])) (.composite (.composite (.prime (.exponent 7 (.palette 4 4 [234, 367, 860, 10424] [11596634377]) (.palette 4 4 [84, 94, 112, 176] [470285195])) (.prime (.palette 4 4 [232, 352, 784, 8425] []) (.composite (.composite (.prime (.exponent 7 (.palette 4 4 [227, 334, 716, 6505] [11926078193]) (.palette 4 4 [79, 82, 87, 97] [1302890171])) (.composite (.prime (.exponent 7 (.palette 4 4 [223, 325, 660, 5251] [22374819541]) .size) (.prime (.exponent 7 (.palette 4 4 [222, 313, 610, 4189] []) .size) (.composite (.composite (.prime (.exponent 7 (.palette 4 4 [218, 300, 553, 3152] [3390953981]) .size) (.composite (.prime (.exponent 7 (.palette 4 4 [215, 289, 499, 2466] [64542052417]) .size) (.composite (.composite (.prime (.exponent 7 (.palette 4 4 [211, 274, 452, 1987] [25833939787]) .size) (.composite (.composite (.composite (.prime (.palette 4 4 [207, 263, 420, 1652] [116255219]) (.composite (.prime (.exponent 7 (.palette 4 4 [205, 257, 400, 1470] [146849205271]) .size) (.prime (.exponent 7 (.palette 4 4 [204, 252, 385, 1314] []) .size) (.composite (.prime (.exponent 7 (.palette 4 4 [202, 248, 367, 1066] [79447611385]) .size) (.prime (.exponent 7 (.palette 4 4 [201, 243, 337, 870] [35054381951]) .size) .ratio))))))))))))))))))))))))))))))) (.exponent 6 (.palette 4 4 [82, 92, 106, 141, 297] []) .size)) (.cut 0)))) (.exponent 5 (.prime (.exponent 6 (.palette 4 4 [86, 100, 124, 179, 530] [8274611999]) .size) (.composite (.prime (.exponent 6 (.palette 4 4 [84, 95, 111, 151, 340] [44769874651]) .size) (.composite (.composite (.prime (.exponent 6 (.palette 4 4 [82, 89, 102, 126, 225] [72863431681]) .size) (.composite (.composite (.prime (.exponent 6 (.palette 4 4 [80, 86, 94, 109, 163] [6030649423]) .size) (.prime (.palette 4 4 [80, 84, 89, 98, 122] []) (.composite (.composite (.prime (.palette 4 4 [78, 80, 83, 86, 89] [1098721319]) .size))))))))))))) .size)) (.cut 1))) (.exponent 4 (.composite (.prime (.exponent 5 (.prime (.exponent 6 (.palette 4 4 [87, 102, 128, 189, 588] [6635589355]) .size) (.composite (.prime (.exponent 6 (.palette 4 4 [86, 97, 115, 159, 377] [56256118487]) .size) (.composite (.composite (.prime (.exponent 6 (.palette 4 4 [84, 92, 105, 133, 249] [61796998325]) .size) (.composite (.composite (.prime (.exponent 6 (.palette 4 4 [82, 89, 97, 115, 181] [49998299]) .size) (.prime (.palette 4 4 [82, 86, 92, 103, 135] []) (.composite (.composite (.prime (.palette 4 4 [80, 83, 86, 90, 99] []) .size))))))))))))) .size) (.prime (.exponent 5 (.composite (.prime (.exponent 6 (.palette 4 4 [85, 96, 113, 155, 359] [32816503501]) .size) (.composite (.composite (.prime (.exponent 6 (.palette 4 4 [83, 91, 104, 130, 238] [65710445431]) .size) (.composite (.composite (.prime (.exponent 6 (.palette 4 4 [81, 88, 96, 112, 172] [12574614457]) .size) (.prime (.palette 4 4 [81, 85, 90, 101, 129] []) (.composite (.composite (.prime (.palette 4 4 [79, 82, 85, 88, 94] []) .size)))))))))))) .size) (.composite (.prime (.exponent 5 (.composite (.composite (.prime (.exponent 6 (.palette 4 4 [82, 89, 101, 124, 217] [29370759827]) .size) (.composite (.composite (.prime (.exponent 6 (.palette 4 4 [80, 86, 93, 107, 158] [1608749405]) .size) (.prime (.palette 4 4 [79, 83, 88, 96, 118] []) .size))))))) .size) (.composite (.composite (.prime (.exponent 5 (.composite (.composite (.prime (.exponent 6 (.palette 4 4 [78, 83, 89, 101, 140] [11813857319]) .size) (.prime (.palette 4 4 [77, 80, 84, 90, 104] []) .size)))) .size) (.composite (.composite (.prime (.exponent 5 (.prime (.palette 4 4 [76, 78, 81, 86, 94] []) .size) .size) .size))))))))))) .size)) _ (by decide) (by decide) (by decide)

theorem node2049 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨13,2,true⟩,⟨31,2,false⟩],33,8⟩ : Box).ClosedBelow (10^21) :=
  sound (cuts := []) (by simp) (.exponent 3 (.composite (.composite (.prime (.exponent 4 (.composite (.prime (.exponent 5 (.prime (.exponent 6 (.composite (.prime (.palette 4 4 [107, 136, 206, 701] [38107360871]) (.composite (.composite (.prime (.palette 4 4 [104, 126, 181, 492] [7789701413]) (.composite (.composite (.prime (.palette 4 4 [101, 120, 161, 367] [7862683307]) (.prime (.palette 4 4 [100, 115, 147, 297] []) (.composite (.composite (.prime (.palette 4 4 [98, 109, 134, 229] [41969086051]) (.composite (.prime (.palette 4 4 [97, 106, 123, 185] [7971642191]) (.prime (.palette 4 4 [96, 102, 114, 147] [38519572129]) (.palette 4 4 [91, 94, 98, 103, 111] [4501053097])))))))))))))))) .size) (.composite (.prime (.exponent 6 (.palette 4 4 [89, 102, 122, 173, 450] [9844406669]) .size) (.composite (.composite (.prime (.exponent 6 (.palette 4 4 [87, 96, 112, 145, 298] [21731754839]) .size) (.composite (.composite (.prime (.exponent 6 (.palette 4 4 [85, 93, 103, 125, 216] [13269035321]) .size) (.prime (.palette 4 4 [84, 90, 97, 113, 161] []) (.composite (.composite (.prime (.exponent 6 (.palette 4 4 [83, 86, 92, 99, 118] [4204663201]) .size) .size))))))))))))) .size) (.prime (.exponent 5 (.composite (.prime (.exponent 6 (.palette 4 4 [88, 100, 120, 169, 429] [9201528895]) .size) (.composite (.composite (.prime (.exponent 6 (.palette 4 4 [86, 95, 110, 142, 284] [56865036781]) .size) (.composite (.composite (.prime (.exponent 6 (.palette 4 4 [84, 92, 102, 122, 206] [8813154211]) .size) (.prime (.palette 4 4 [84, 89, 96, 110, 154] []) (.composite (.composite (.prime (.exponent 6 (.palette 4 4 [82, 85, 90, 96, 113] [41137247387]) .size) .size)))))))))))) .size) (.composite (.prime (.exponent 5 (.composite (.composite (.prime (.exponent 6 (.palette 4 4 [85, 93, 107, 135, 260] [15720508385]) .size) (.composite (.composite (.prime (.exponent 6 (.palette 4 4 [83, 89, 99, 117, 188] [13986983279]) .size) (.prime (.palette 4 4 [82, 87, 93, 105, 141] []) (.composite (.composite (.prime (.palette 4 4 [81, 83, 87, 92, 103] [325134151]) .size)))))))))) .size) (.composite (.composite (.prime (.exponent 5 (.composite (.composite (.prime (.exponent 6 (.palette 4 4 [81, 87, 95, 110, 167] [8275992701]) .size) (.prime (.palette 4 4 [80, 84, 89, 99, 125] []) (.composite (.composite (.prime (.exponent 6 (.palette 4 4 [79, 81, 84, 87, 91] [74696949445]) .size) .size))))))) .size) (.composite (.composite (.prime (.exponent 5 (.prime (.palette 4 4 [79, 82, 86, 94, 112] []) .size) .size) .size))))))))))) .size) (.composite (.prime (.exponent 4 (.prime (.exponent 5 (.composite (.prime (.exponent 6 (.palette 4 4 [86, 98, 116, 161, 387] [64018970531]) .size) (.composite (.composite (.prime (.exponent 6 (.palette 4 4 [84, 92, 106, 134, 256] [70609722905]) .size) (.composite (.composite (.prime (.exponent 6 (.prime (.palette 4 4 [89, 98, 116, 186] []) (.composite (.composite (.prime (.palette 4 4 [87, 93, 106, 143] [13524410429]) (.composite (.prime (.palette 4 4 [86, 91, 98, 116] [4589355217]) .size)))))) .size) (.prime (.palette 4 4 [82, 86, 92, 104, 139] []) (.composite (.composite (.prime (.palette 4 4 [80, 83, 87, 92, 102] [39707599]) .size)))))))))))) .size) (.composite (.prime (.exponent 5 (.composite (.composite (.prime (.exponent 6 (.palette 4 4 [83, 90, 103, 129, 234] [6374833405]) .size) (.composite (.composite (.prime (.exponent 6 (.palette 4 4 [81, 87, 95, 111, 170] [12581552659]) .size) (.prime (.palette 4 4 [81, 84, 90, 100, 127] []) (.composite (.composite (.prime (.palette 4 4 [79, 81, 84, 88, 93] [1018445963]) .size)))))))))) .size) (.composite (.composite (.prime (.exponent 5 (.composite (.composite (.prime (.exponent 6 (.palette 4 4 [79, 85, 92, 105, 151] [3401760745]) .size) (.prime (.palette 4 4 [79, 82, 86, 94, 112] []) .size)))) .size) (.composite (.composite (.prime (.exponent 5 (.prime (.palette 4 4 [77, 80, 83, 89, 101] []) .size) .size) .size))))))))) .size) (.prime (.exponent 4 (.composite (.prime (.exponent 5 (.composite (.composite (.prime (.exponent 6 (.palette 4 4 [82, 89, 102, 126, 223] [47264814095]) .size) (.composite (.composite (.prime (.exponent 6 (.palette 4 4 [80, 86, 94, 108, 162] [12327413921]) .size) (.prime (.palette 4 4 [80, 83, 88, 97, 121] []) (.palette 4 4 [76, 78, 80, 83, 86, 89] [1185742363])))))))) .size) (.composite (.composite (.prime (.exponent 5 (.composite (.composite (.prime (.exponent 6 (.palette 4 4 [78, 84, 90, 102, 144] [417445427]) .size) (.prime (.palette 4 4 [78, 81, 85, 92, 107] []) .size)))) .size) (.composite (.composite (.prime (.exponent 5 (.prime (.palette 4 4 [76, 79, 82, 87, 96] []) .size) .size) .size)))))))) .size) (.composite (.prime (.exponent 4 (.composite (.composite (.prime (.exponent 5 (.composite (.composite (.prime (.exponent 6 (.palette 4 4 [77, 82, 88, 98, 131] [17458740799]) .size) (.prime (.palette 4 4 [76, 79, 82, 88, 98] []) .size)))) .size) (.composite (.composite (.prime (.exponent 5 (.prime (.palette 4 4 [75, 77, 79, 83, 88] []) .size) .size) .size)))))) .size) .size)))))))) .size) _ (by decide) (by decide) (by decide)

theorem node2050 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨13,2,true⟩,⟨37,1,true⟩,⟨41,1,true⟩],43,7⟩ : Box).ClosedBelow (10^21) :=
  sound (cuts := []) (by simp) (.prime (.exponent 5 (.composite (.prime (.exponent 6 (.composite (.composite (.prime (.palette 4 4 [221, 345, 821, 10067] [2444307883]) (.composite (.composite (.prime (.exponent 7 (.palette 4 4 [216, 329, 730, 7515] [6545032645]) (.palette 4 4 [77, 84, 95, 127] [1909200383])) (.prime (.palette 4 4 [214, 315, 665, 6074] []) (.composite (.composite (.prime (.exponent 7 (.palette 4 4 [209, 300, 608, 4690] [165738822413]) .size) (.composite (.prime (.exponent 7 (.palette 4 4 [206, 291, 560, 3786] [52562512609]) .size) (.prime (.exponent 7 (.palette 4 4 [204, 281, 518, 3020] []) .size) (.composite (.composite (.prime (.exponent 7 (.palette 4 4 [200, 269, 469, 2273] [35496197225]) .size) (.composite (.prime (.palette 4 4 [198, 259, 423, 1777] [2185102621]) (.composite (.composite (.prime (.exponent 7 (.palette 4 4 [194, 246, 384, 1432] [3507137215]) .size) .ratio))))))))))))))))))))) (.exponent 6 (.palette 4 4 [77, 84, 95, 119, 214] []) .size)) (.composite (.composite (.prime (.exponent 6 (.composite (.composite (.prime (.palette 4 4 [209, 316, 687, 6664] [2626738399]) (.prime (.palette 4 4 [207, 303, 627, 5386] []) (.composite (.composite (.prime (.palette 4 4 [203, 288, 573, 4159] [2685968567]) (.composite (.prime (.exponent 7 (.palette 4 4 [200, 280, 527, 3357] [26500479475]) .size) (.prime (.palette 4 4 [198, 270, 488, 2678] [2237054909]) (.composite (.composite (.prime (.palette 4 4 [194, 259, 442, 2015] [2032015115]) (.composite (.prime (.exponent 7 (.palette 4 4 [192, 249, 399, 1576] [94907143015]) .size) .ratio))))))))))))))) (.exponent 6 (.palette 4 4 [73, 77, 84, 94, 125] [92196309361]) .size)) (.composite (.composite (.prime (.exponent 6 (.prime (.palette 4 4 [202, 292, 594, 4838] []) (.composite (.composite (.prime (.exponent 7 (.palette 4 4 [197, 278, 543, 3736] [9747032825]) .size) (.composite (.prime (.exponent 7 (.palette 4 4 [194, 270, 500, 3015] [24558278653]) .size) (.prime (.exponent 7 (.palette 4 4 [193, 260, 462, 2406] []) .size) (.composite (.composite (.prime (.exponent 7 (.palette 4 4 [189, 250, 419, 1810] [33127772261]) .size) (.composite (.prime (.exponent 7 (.palette 4 4 [187, 240, 378, 1416] [18510566089]) .size) .ratio)))))))))))) (.exponent 6 (.palette 4 4 [70, 73, 75, 77, 82] [62950950673]) .size)) (.prime (.palette 4 4 [158, 196, 275, 534, 3613] []) (.composite (.composite (.prime (.exponent 6 (.composite (.prime (.palette 4 4 [188, 259, 469, 2655] [1748722949]) (.prime (.exponent 7 (.palette 4 4 [187, 250, 434, 2118] []) .size) (.composite (.composite (.prime (.palette 4 4 [183, 239, 393, 1594] [1217665453]) .ratio)))))) .size) (.composite (.prime (.exponent 6 (.prime (.exponent 7 (.palette 4 4 [184, 245, 421, 1999] []) .size) (.composite (.composite (.prime (.palette 4 4 [181, 235, 382, 1504] [1568984321]) .ratio)))) .size) (.prime (.exponent 6 (.palette 4 4 [152, 179, 232, 376, 1463] []) .size) .ratio))))))))))))))) (.exponent 5 (.composite (.prime (.exponent 6 (.palette 4 4 [78, 86, 98, 125, 234] [87164850869]) .size) (.composite (.composite (.prime (.exponent 6 (.composite (.composite (.prime (.palette 4 4 [81, 90, 104, 154] [56699728573]) (.palette 4 4 [76, 81, 86, 95, 125] [1437175055])))) .size) (.composite (.composite (.prime (.exponent 6 (.palette 4 4 [75, 79, 83, 90, 112] [19508104769]) .size) (.prime (.palette 4 4 [74, 76, 78, 81, 84] []) .size))))))))) .size)) (.composite (.prime (.exponent 5 (.composite (.composite (.prime (.exponent 6 (.composite (.composite (.prime (.palette 4 4 [205, 307, 657, 6097] [2650163867]) (.prime (.palette 4 4 [203, 294, 599, 4928] []) (.composite (.composite (.prime (.exponent 7 (.palette 4 4 [198, 279, 548, 3805] [121516720723]) .size) (.composite (.prime (.exponent 7 (.prime (.palette 4 4 [272, 504, 3071] [164281758215]) (.composite (.composite (.prime (.palette 4 4 [265, 473, 2519] [22092043601]) (.composite (.prime (.palette 4 4 [260, 446, 2051] [13146851365]) (.composite (.composite (.prime (.palette 4 4 [254, 412, 1686] [19609791511]) (.composite (.composite (.composite (.prime (.palette 4 4 [247, 387, 1457] [9001660511]) .ratio))))))))))))) .size) (.prime (.palette 4 4 [194, 262, 467, 2450] [2556729841]) (.composite (.composite (.prime (.palette 4 4 [190, 251, 422, 1844] [2975846263]) (.composite (.prime (.exponent 7 (.palette 4 4 [188, 241, 381, 1442] [97654004291]) .size) .ratio))))))))))))))) (.exponent 6 (.palette 4 4 [72, 76, 81, 90, 115] [55883749109]) .size)) (.composite (.composite (.prime (.exponent 6 (.prime (.palette 4 4 [198, 284, 568, 4426] []) (.composite (.composite (.prime (.exponent 7 (.palette 4 4 [193, 270, 519, 3418] [23845926301]) .size) (.composite (.prime (.exponent 7 (.palette 4 4 [190, 262, 478, 2759] [25990328753]) .size) (.prime (.exponent 7 (.palette 4 4 [189, 253, 442, 2201] []) .size) (.composite (.composite (.prime (.exponent 7 (.palette 4 4 [185, 242, 400, 1656] [4823155129]) .size) .ratio)))))))))) .size) (.prime (.palette 4 4 [155, 191, 267, 511, 3306] []) (.composite (.composite (.prime (.exponent 6 (.composite (.prime (.palette 4 4 [184, 251, 449, 2429] [3810763225]) (.prime (.palette 4 4 [183, 242, 415, 1938] [2452690871]) .ratio))) .size) (.composite (.prime (.exponent 6 (.prime (.palette 4 4 [180, 238, 403, 1829] [1979628403]) .ratio) .size) .ratio)))))))))))) (.exponent 5 (.palette 4 4 [70, 74, 78, 85, 95, 129] []) .size)) (.composite (.composite (.prime (.exponent 5 (.composite (.composite (.prime (.exponent 6 (.prime (.palette 4 4 [192, 273, 535, 3925] []) (.composite (.composite (.prime (.exponent 7 (.palette 4 4 [187, 259, 489, 3031] [34852466407]) .size) (.composite (.prime (.exponent 7 (.palette 4 4 [184, 252, 450, 2446] [26704674659]) .size) (.prime (.exponent 7 (.palette 4 4 [183, 243, 416, 1952] []) .size) .ratio))))))) .size) (.prime (.palette 4 4 [151, 186, 256, 481, 2931] []) (.composite (.composite (.prime (.exponent 6 (.composite (.prime (.palette 4 4 [179, 241, 422, 2154] [3343382107]) (.prime (.palette 4 4 [177, 233, 391, 1718] [3721908053]) .ratio))) .size) (.composite (.prime (.exponent 6 (.prime (.palette 4 4 [175, 228, 379, 1622] [3974266441]) .ratio) .size) .ratio))))))))) .size) (.composite (.composite (.prime (.exponent 5 (.prime (.palette 4 4 [148, 181, 247, 456, 2633] []) (.composite (.composite (.prime (.exponent 6 (.composite (.prime (.palette 4 4 [174, 233, 400, 1935] [935179285]) .ratio)) .size) .ratio)))) .size) (.prime (.palette 4 4 [127, 144, 173, 230, 394, 1872] []) .ratio)))))))))) _ (by decide) (by decide) (by decide)

theorem node2051 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨13,2,true⟩,⟨37,1,true⟩],39,8⟩ : Box).ClosedBelow (10^21) :=
  sound (cuts := [(⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨13,2,true⟩,⟨37,1,true⟩,⟨41,1,true⟩],43,7⟩ : Box)]) (List.forall_mem_cons.mpr ⟨node2050,(by simp)⟩) (.composite (.prime (.exponent 4 (.cut 0) (.exponent 4 (.prime (.exponent 5 (.composite (.prime (.exponent 6 (.palette 4 4 [79, 87, 100, 128, 245] [16225994767]) .size) (.composite (.composite (.prime (.exponent 6 (.palette 4 4 [77, 82, 91, 107, 162] [59270434525]) .size) (.composite (.composite (.prime (.exponent 6 (.palette 4 4 [75, 80, 84, 92, 118] [4347677491]) .size) (.prime (.palette 4 4 [75, 77, 79, 83, 88] []) .size))))))))) .size) (.composite (.prime (.exponent 5 (.composite (.composite (.prime (.exponent 6 (.palette 4 4 [76, 81, 89, 102, 148] [12817241873]) .size) (.composite (.composite (.prime (.exponent 6 (.palette 4 4 [74, 78, 82, 88, 107] [15724868159]) .size) .size)))))) .size) (.composite (.composite (.prime (.exponent 5 (.composite (.composite (.prime (.palette 4 4 [72, 75, 79, 83, 95] [516100541]) .size))) .size) .size)))))) .size)) (.prime (.exponent 4 (.composite (.prime (.exponent 5 (.composite (.composite (.prime (.exponent 6 (.composite (.composite (.prime (.palette 4 4 [202, 302, 642, 5813] [2409529849]) (.prime (.palette 4 4 [200, 289, 585, 4698] []) (.composite (.composite (.prime (.palette 4 4 [196, 275, 535, 3628] [2216522081]) (.composite (.prime (.exponent 7 (.palette 4 4 [193, 267, 493, 2928] [76575066373]) .size) (.prime (.exponent 7 (.palette 4 4 [192, 258, 456, 2336] []) .size) (.composite (.composite (.prime (.exponent 7 (.palette 4 4 [188, 247, 412, 1758] [23202907565]) .size) .ratio))))))))))))) (.exponent 6 (.palette 4 4 [71, 75, 80, 88, 109] [33904882999]) .size)) (.composite (.composite (.prime (.exponent 6 (.prime (.palette 4 4 [195, 279, 555, 4221] []) (.composite (.composite (.prime (.exponent 7 (.palette 4 4 [191, 265, 507, 3259] [15642413807]) .size) (.composite (.prime (.exponent 7 (.palette 4 4 [188, 258, 467, 2630] [13728520843]) .size) (.prime (.exponent 7 (.palette 4 4 [187, 249, 432, 2098] []) .size) (.composite (.composite (.prime (.exponent 7 (.palette 4 4 [183, 238, 391, 1579] [18549154403]) .size) .ratio)))))))))) .size) (.prime (.palette 4 4 [153, 189, 262, 499, 3152] []) (.composite (.composite (.prime (.exponent 6 (.composite (.prime (.palette 4 4 [182, 247, 438, 2316] [3321027011]) (.prime (.palette 4 4 [181, 239, 405, 1848] [2026120813]) .ratio))) .size) (.composite (.prime (.exponent 6 (.prime (.exponent 7 (.palette 4 4 [178, 234, 393, 1744] []) .size) .ratio) .size) .ratio)))))))))))) (.exponent 5 (.palette 4 4 [69, 73, 77, 83, 93, 123] []) .size)) (.composite (.composite (.prime (.exponent 5 (.composite (.composite (.prime (.exponent 6 (.prime (.palette 4 4 [189, 268, 522, 3743] []) (.composite (.composite (.prime (.exponent 7 (.palette 4 4 [185, 255, 477, 2890] [36822961277]) .size) (.composite (.prime (.exponent 7 (.palette 4 4 [182, 248, 440, 2333] [39708032017]) .size) (.prime (.exponent 7 (.palette 4 4 [181, 239, 407, 1861] []) .size) .ratio))))))) .size) (.prime (.palette 4 4 [150, 183, 252, 469, 2795] []) (.composite (.composite (.prime (.exponent 6 (.composite (.prime (.palette 4 4 [177, 237, 412, 2054] [3444414521]) .ratio)) .size) .ratio))))))) .size) (.composite (.composite (.prime (.exponent 5 (.prime (.palette 4 4 [147, 179, 243, 445, 2511] []) (.composite (.composite (.prime (.exponent 6 (.composite (.prime (.palette 4 4 [172, 229, 391, 1845] [986696855]) .ratio)) .size) .ratio)))) .size) (.prime (.palette 4 4 [126, 143, 170, 227, 384, 1785] []) .ratio))))))))) (.exponent 4 (.composite (.prime (.exponent 5 (.composite (.composite (.prime (.palette 4 4 [74, 79, 86, 97, 135] [379845545]) (.composite (.composite (.prime (.palette 4 4 [73, 76, 79, 84, 98] [212701607]) .size)))))) .size) (.composite (.composite (.prime (.exponent 5 (.composite (.composite (.prime (.palette 4 4 [71, 74, 76, 79, 87] [1625228309]) .size))) .size) .size))))) .size)) (.composite (.prime (.exponent 4 (.composite (.composite (.prime (.exponent 5 (.composite (.composite (.prime (.exponent 6 (.prime (.palette 4 4 [185, 260, 499, 3424] []) (.composite (.composite (.prime (.exponent 7 (.palette 4 4 [181, 247, 457, 2644] [24613813297]) .size) (.composite (.prime (.exponent 7 (.palette 4 4 [178, 240, 420, 2134] [55105064213]) .size) .ratio)))))) .size) (.prime (.palette 4 4 [147, 179, 245, 449, 2557] []) (.composite (.composite (.prime (.exponent 6 (.composite (.prime (.exponent 7 (.palette 4 4 [173, 230, 394, 1879] [323732893405]) .size) .ratio)) .size) .ratio))))))) .size) (.composite (.composite (.prime (.exponent 5 (.prime (.palette 4 4 [144, 175, 236, 426, 2297] []) (.composite (.composite (.prime (.exponent 6 .ratio .size) .ratio)))) .size) .ratio)))))) .size) (.composite (.composite (.prime (.exponent 4 (.composite (.composite (.prime (.exponent 5 (.prime (.palette 4 4 [141, 169, 227, 401, 2037] []) .ratio) .size) .ratio))) .size) .ratio)))))))) _ (by decide) (by decide) (by decide)

theorem node2052 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨13,2,true⟩],33,9⟩ : Box).ClosedBelow (10^21) :=
  sound (cuts := [(⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨13,2,true⟩,⟨37,1,true⟩],39,8⟩ : Box)]) (List.forall_mem_cons.mpr ⟨node2051,(by simp)⟩) (.composite (.composite (.prime (.exponent 3 (.cut 0) (.exponent 3 (.composite (.prime (.exponent 4 (.prime (.exponent 5 (.composite (.prime (.exponent 6 (.palette 4 4 [80, 90, 103, 135, 272] [14095641755]) .size) (.composite (.composite (.prime (.exponent 6 (.palette 4 4 [79, 85, 94, 113, 180] [25212513281]) .size) (.composite (.composite (.prime (.exponent 6 (.palette 4 4 [77, 82, 87, 97, 130] [15874072847]) .size) (.prime (.palette 4 4 [76, 79, 82, 87, 97] []) .size))))))))) .size) (.composite (.prime (.exponent 5 (.composite (.composite (.prime (.palette 4 4 [77, 83, 92, 108, 164] [1132804741]) (.composite (.composite (.prime (.exponent 6 (.palette 4 4 [75, 80, 85, 93, 119] [24772190347]) .size) (.prime (.palette 4 4 [75, 77, 80, 84, 89] []) .size))))))) .size) (.composite (.composite (.prime (.exponent 5 (.composite (.composite (.prime (.palette 4 4 [74, 77, 81, 88, 106] [915600769]) .size))) .size) .size)))))) .size) (.prime (.exponent 4 (.composite (.prime (.exponent 5 (.composite (.composite (.prime (.exponent 6 (.palette 4 4 [76, 82, 90, 105, 157] [59168979431]) .size) (.composite (.composite (.prime (.palette 4 4 [75, 79, 83, 91, 114] [1536891977]) (.prime (.palette 4 4 [74, 76, 78, 82, 85] []) .size))))))) .size) (.composite (.composite (.prime (.exponent 5 (.composite (.composite (.prime (.exponent 6 (.palette 4 4 [73, 76, 80, 85, 101] [16773987371]) .size) .size))) .size) .size))))) .size) (.composite (.prime (.exponent 4 (.composite (.composite (.prime (.exponent 5 (.composite (.composite (.prime (.palette 4 4 [72, 75, 78, 82, 92] [862614679]) .size))) .size) .size))) .size) .size))))) .size)) (.composite (.prime (.exponent 3 (.prime (.exponent 4 (.composite (.prime (.exponent 5 (.composite (.composite (.prime (.exponent 6 (.composite (.composite (.prime (.exponent 7 (.palette 4 4 [197, 292, 610, 5246] [22328504501, 24910012959]) (.palette 4 4 [71, 75, 79, 88] [497306575, 1491919725])) (.prime (.palette 4 4 [195, 280, 556, 4240] []) (.composite (.composite (.prime (.palette 4 4 [191, 266, 508, 3274] [2863613821, 1578258039]) (.composite (.prime (.palette 4 4 [188, 258, 468, 2643] [1763980049, 1785648435]) (.prime (.palette 4 4 [187, 249, 433, 2108] [2099902975, 2793417213]) .ratio)))))))))) (.exponent 6 (.palette 4 4 [70, 73, 77, 83, 98] [166188483515, 126768666417]) .size)) (.composite (.composite (.prime (.exponent 6 (.prime (.palette 4 4 [190, 270, 527, 3809] []) (.composite (.composite (.prime (.exponent 7 (.palette 4 4 [186, 256, 482, 2941] [13685560723, 41056682169]) .size) (.composite (.prime (.exponent 7 (.palette 4 4 [183, 249, 443, 2374] [12519468095, 37558404285]) .size) (.prime (.exponent 7 (.palette 4 4 [182, 240, 410, 1894] [8568777649, 25706332947]) .size) .ratio))))))) .size) (.prime (.palette 4 4 [150, 184, 254, 474, 2844] []) (.composite (.composite (.prime (.exponent 6 (.composite (.prime (.palette 4 4 [177, 239, 416, 2090] [2914974103, 4329592005]) .ratio)) .size) .ratio)))))))))) (.exponent 5 (.composite (.composite (.prime (.palette 5 4 [71, 75, 80, 89, 111] [2465710937]) (.composite (.composite (.prime (.palette 4 4 [70, 72, 74, 76, 81] [93297431, 279892293]) .size)))))) .size)) (.composite (.composite (.prime (.exponent 5 (.composite (.composite (.prime (.exponent 6 (.prime (.palette 4 4 [185, 259, 496, 3377] []) (.composite (.composite (.prime (.exponent 7 (.palette 4 4 [180, 246, 453, 2608] [24507507625, 13915563771]) .size) (.composite (.prime (.exponent 7 (.palette 4 4 [178, 239, 418, 2105] [58337873261, 48787118151]) .size) .ratio)))))) .size) (.prime (.palette 4 4 [147, 179, 244, 446, 2522] []) (.composite (.composite (.prime (.exponent 6 (.composite (.prime (.exponent 7 (.palette 4 4 [172, 229, 392, 1854] [69897937141, 209693811423]) .size) .ratio)) .size) .ratio))))))) .size) (.composite (.composite (.prime (.exponent 5 (.prime (.palette 4 4 [144, 174, 235, 423, 2266] []) .ratio) .size) .ratio)))))))) (.exponent 4 (.composite (.prime (.exponent 5 (.composite (.composite (.prime (.palette 4 4 [73, 77, 83, 93, 122] [1027378981, 288614127]) (.composite (.composite (.prime (.palette 5 4 [71, 74, 77, 80, 88] [1538421739]) .size)))))) .size) .size)) .size)) (.composite (.prime (.exponent 4 (.composite (.composite (.prime (.exponent 5 (.composite (.composite (.prime (.exponent 6 (.prime (.palette 4 4 [180, 252, 474, 3090] []) (.composite (.composite (.prime (.exponent 7 (.palette 4 4 [176, 239, 434, 2386] [29915867405, 24721828647]) .size) (.composite (.prime (.exponent 7 (.palette 4 4 [174, 232, 399, 1926] [11745059041, 35235177123]) .size) .ratio)))))) .size) (.prime (.palette 4 4 [144, 175, 236, 427, 2308] []) .ratio)))) .size) (.composite (.composite (.prime (.exponent 5 (.prime (.palette 4 4 [141, 170, 228, 404, 2073] []) .ratio) .size) .ratio)))))) .size) (.composite (.composite (.prime (.exponent 4 (.composite (.composite (.prime (.exponent 5 (.prime (.palette 4 4 [138, 165, 219, 381, 1838] []) .ratio) .size) .ratio))) .size) .ratio)))))) (.exponent 3 (.prime (.exponent 4 (.composite (.prime (.exponent 5 (.composite (.composite (.prime (.exponent 6 (.palette 4 4 [73, 78, 84, 95, 127] [70633277663, 68058389661]) .size) (.composite (.composite (.prime (.palette 4 4 [72, 75, 78, 82, 92] [1552360913, 1993352307]) .size)))))) .size) (.composite (.composite (.prime (.exponent 5 (.composite (.composite (.prime (.palette 4 4 [70, 73, 75, 77, 82] [396570179, 1189710537]) .size))) .size) .size))))) .size) .size) .size)) (.prime (.exponent 3 (.composite (.prime (.exponent 4 (.composite (.composite (.prime (.exponent 5 (.composite (.composite (.prime (.exponent 6 (.prime (.palette 4 4 [178, 248, 463, 2946] []) (.composite (.composite (.prime (.exponent 7 (.palette 4 4 [174, 235, 423, 2275] [18298894783]) .size) (.composite (.prime (.palette 4 4 [172, 229, 390, 1836] [971122331]) .ratio)))))) .size) (.prime (.palette 4 4 [143, 173, 233, 416, 2200] []) .ratio)))) .size) (.composite (.composite (.prime (.exponent 5 (.prime (.palette 4 4 [140, 168, 225, 395, 1976] []) .ratio) .size) .ratio)))))) .size) .ratio)) .size) .ratio)))))) _ (by decide) (by decide) (by decide)

theorem node2635 (cut1319 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨13,1,true⟩,⟨19,1,true⟩,⟨31,1,true⟩,⟨47,1,true⟩],49,6⟩ : Box).ClosedBelow (10^21)) (cut1350 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨13,1,true⟩,⟨19,1,true⟩,⟨31,1,true⟩],49,7⟩ : Box).ClosedBelow (10^21)) (cut1351 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨13,1,true⟩,⟨19,1,true⟩,⟨31,1,true⟩,⟨43,1,false⟩],45,6⟩ : Box).ClosedBelow (10^21)) (cut1352 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨13,1,true⟩,⟨19,1,true⟩,⟨31,1,true⟩,⟨41,1,false⟩],43,6⟩ : Box).ClosedBelow (10^21)) (cut1367 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨13,1,true⟩,⟨19,1,true⟩,⟨31,2,false⟩],33,7⟩ : Box).ClosedBelow (10^21)) (cut1499 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨13,1,true⟩,⟨19,1,true⟩],33,8⟩ : Box).ClosedBelow (10^21)) (cut1500 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨13,1,true⟩,⟨19,1,true⟩,⟨23,1,false⟩],25,7⟩ : Box).ClosedBelow (10^21)) (cut1583 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨13,1,true⟩,⟨19,2,false⟩],21,8⟩ : Box).ClosedBelow (10^21)) (cut1884 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨13,1,true⟩],21,9⟩ : Box).ClosedBelow (10^21)) (cut2053 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨13,2,true⟩,⟨23,1,false⟩],25,8⟩ : Box).ClosedBelow (10^21)) (cut2054 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨13,2,true⟩,⟨19,1,false⟩],21,8⟩ : Box).ClosedBelow (10^21)) (cut2089 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨13,3,false⟩],15,9⟩ : Box).ClosedBelow (10^21)) : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨13,1,false⟩],15,9⟩ : Box).ClosedBelow (10^21) :=
  sound (cuts := [(⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨13,1,true⟩,⟨19,1,true⟩,⟨23,1,false⟩],25,7⟩ : Box),(⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨13,1,true⟩,⟨19,1,true⟩,⟨31,1,true⟩,⟨37,1,false⟩],39,6⟩ : Box),(⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨13,1,true⟩,⟨19,1,true⟩,⟨31,1,true⟩,⟨41,1,false⟩],43,6⟩ : Box),(⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨13,1,true⟩,⟨19,1,true⟩,⟨31,1,true⟩,⟨43,1,false⟩],45,6⟩ : Box),(⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨13,1,true⟩,⟨19,1,true⟩,⟨31,1,true⟩,⟨47,1,true⟩],49,6⟩ : Box),(⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨13,1,true⟩,⟨19,1,true⟩,⟨31,1,true⟩,⟨47,2,true⟩],61,6⟩ : Box),(⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨13,1,true⟩,⟨19,1,true⟩,⟨31,1,true⟩],49,7⟩ : Box),(⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨13,1,true⟩,⟨19,1,true⟩,⟨31,2,false⟩],33,7⟩ : Box),(⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨13,1,true⟩,⟨19,1,true⟩],33,8⟩ : Box),(⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨13,1,true⟩,⟨19,2,false⟩],21,8⟩ : Box),(⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨13,1,true⟩],21,9⟩ : Box),(⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨13,2,true⟩,⟨19,1,false⟩],21,8⟩ : Box),(⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨13,2,true⟩,⟨23,1,false⟩],25,8⟩ : Box),(⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨13,2,true⟩,⟨31,1,true⟩,⟨37,1,false⟩],39,7⟩ : Box),(⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨13,2,true⟩,⟨31,1,true⟩,⟨41,1,false⟩],43,7⟩ : Box),(⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨13,2,true⟩,⟨31,1,true⟩,⟨43,1,false⟩],45,7⟩ : Box),(⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨13,2,true⟩,⟨31,2,false⟩],33,8⟩ : Box),(⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨13,2,true⟩],33,9⟩ : Box),(⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨13,3,false⟩],15,9⟩ : Box)]) (List.forall_mem_cons.mpr ⟨cut1500,(List.forall_mem_cons.mpr ⟨node1353,(List.forall_mem_cons.mpr ⟨cut1352,(List.forall_mem_cons.mpr ⟨cut1351,(List.forall_mem_cons.mpr ⟨cut1319,(List.forall_mem_cons.mpr ⟨node1318,(List.forall_mem_cons.mpr ⟨cut1350,(List.forall_mem_cons.mpr ⟨cut1367,(List.forall_mem_cons.mpr ⟨cut1499,(List.forall_mem_cons.mpr ⟨cut1583,(List.forall_mem_cons.mpr ⟨cut1884,(List.forall_mem_cons.mpr ⟨cut2054,(List.forall_mem_cons.mpr ⟨cut2053,(List.forall_mem_cons.mpr ⟨node2048,(List.forall_mem_cons.mpr ⟨node2047,(List.forall_mem_cons.mpr ⟨node2046,(List.forall_mem_cons.mpr ⟨node2049,(List.forall_mem_cons.mpr ⟨node2052,(List.forall_mem_cons.mpr ⟨cut2089,(by simp)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩) (.exponent 2 (.composite (.prime (.palette 4 4 [153, 206, 297, 473, 936, 2748, 22498, 11771215] []) (.prime (.exponent 3 (.composite (.prime (.cut 0) (.composite (.composite (.prime (.palette 5 4 [191, 258, 381, 666, 1663, 9895, 1847669] []) (.prime (.exponent 4 (.composite (.composite (.prime (.cut 1) (.composite (.prime (.cut 2) (.prime (.cut 3) (.composite (.prime (.exponent 5 (.cut 4) (.exponent 5 (.composite (.composite (.prime (.exponent 6 (.composite (.composite (.prime (.exponent 7 (.palette 4 4 [188, 274, 555, 4343] [50505628529]) (.palette 4 4 [67, 70, 72, 73] [71248963])) (.prime (.palette 4 4 [186, 263, 506, 3510] []) (.composite (.composite (.prime (.exponent 7 (.palette 4 4 [182, 250, 462, 2710] [49117034905]) .size) (.composite (.prime (.exponent 7 (.palette 4 4 [179, 242, 426, 2188] [27351686429]) .size) (.prime (.exponent 7 (.palette 4 4 [178, 234, 394, 1745] [19086786739]) .size) (.composite (.composite (.prime (.exponent 7 (.palette 4 4 [175, 224, 356, 1313] [31305463429]) .size) (.composite (.prime (.exponent 7 (.palette 4 4 [173, 215, 322, 1027] [33754377065]) .size) (.composite (.composite (.prime (.palette 4 4 [170, 204, 292, 828] [48058883]) (.composite (.composite (.composite (.prime (.exponent 7 (.palette 4 4 [166, 196, 271, 688] [28252162795]) .size) (.composite (.prime (.exponent 7 (.palette 4 4 [164, 192, 258, 612] [42581661359]) .size) (.prime (.exponent 7 (.palette 4 4 [163, 188, 248, 547] []) .size) (.composite (.prime (.palette 4 4 [162, 185, 237, 444] [56303585]) (.prime (.palette 4 4 [161, 182, 218, 362] [199538263]) (.composite (.prime (.exponent 7 (.palette 4 4 [160, 173, 198, 288] []) .size) (.composite (.composite (.composite (.composite (.composite (.composite (.prime (.exponent 7 (.palette 4 4 [155, 164, 180, 234] [18813101941]) .size) (.composite (.prime (.palette 4 4 [154, 160, 172, 200] [266061017]) (.composite (.composite (.prime (.palette 4 4 [152, 157, 161, 173] [133249523]) .size)))))))))))))))))))))))))))))))))))))))))) (.exponent 6 (.palette 4 4 [67, 69, 73, 76, 81] [30788101695]) .size)) (.composite (.composite (.prime (.exponent 6 (.prime (.palette 4 4 [181, 253, 479, 3153] []) (.composite (.composite (.prime (.exponent 7 (.palette 4 4 [177, 241, 438, 2435] [1385373751]) .size) (.composite (.prime (.exponent 7 (.palette 4 4 [175, 234, 403, 1965] [34994388467]) .size) (.prime (.exponent 7 (.palette 4 4 [173, 226, 373, 1568] [64140342589]) .size) (.composite (.composite (.prime (.exponent 7 (.palette 4 4 [170, 216, 338, 1180] [71556146443]) .size) (.composite (.prime (.palette 4 4 [168, 208, 305, 923] [931192679]) (.composite (.composite (.prime (.palette 4 4 [165, 197, 276, 743] [944762093]) (.composite (.composite (.composite (.prime (.exponent 7 (.palette 4 4 [161, 189, 257, 618] [41986096261]) .size) (.composite (.prime (.exponent 7 (.palette 4 4 [160, 185, 244, 550] [22812407297]) .size) (.prime (.exponent 7 (.palette 4 4 [159, 182, 235, 492] []) .size) (.composite (.prime (.exponent 7 (.palette 4 4 [158, 178, 225, 399] [18648350831]) .size) (.prime (.exponent 7 (.palette 4 4 [157, 175, 206, 326] [89709820633]) .size) (.composite (.prime (.palette 4 4 [155, 166, 188, 259] [795645749]) (.composite (.composite (.composite (.composite (.composite (.composite (.prime (.palette 4 4 [151, 158, 171, 210] [325775131]) (.composite (.prime (.palette 4 4 [150, 154, 163, 179] [908615927]) .size)))))))))))))))))))))))))))))))))))) .size) (.cut 5))))))) (.exponent 5 (.palette 4 4 [66, 69, 71, 76, 81, 92] []) .size))) (.cut 6))))))))) (.cut 7)) (.cut 8))))))) (.cut 9)) (.cut 10)))) (.exponent 2 (.composite (.prime (.palette 4 4 [111, 142, 193, 283, 492, 1168, 6239, 905478] []) (.prime (.cut 11) (.composite (.prime (.cut 12) (.composite (.composite (.prime (.palette 4 4 [103, 123, 151, 195, 286, 523, 1643, 45770] []) (.prime (.exponent 3 (.composite (.composite (.prime (.cut 13) (.composite (.prime (.cut 14) (.prime (.cut 15) (.composite (.prime (.exponent 4 (.composite (.composite (.prime (.exponent 5 (.composite (.composite (.prime (.exponent 6 (.prime (.palette 4 4 [194, 276, 546, 4087] []) (.composite (.composite (.prime (.exponent 7 (.palette 4 4 [189, 263, 499, 3156] [25182565963]) .size) (.composite (.prime (.exponent 7 (.palette 4 4 [186, 255, 459, 2547] [14158886615]) .size) (.prime (.exponent 7 (.palette 4 4 [185, 246, 425, 2032] [11615173273]) .size) (.composite (.composite (.prime (.exponent 7 (.palette 4 4 [181, 236, 385, 1529] [9626304271]) .size) .ratio)))))))))) .size) (.prime (.palette 4 4 [152, 188, 260, 491, 3052] []) (.composite (.composite (.prime (.exponent 6 (.composite (.prime (.palette 4 4 [181, 245, 431, 2243] [1097349103]) (.prime (.palette 4 4 [179, 236, 399, 1789] [3725437697]) .ratio))) .size) (.composite (.prime (.exponent 6 (.prime (.exponent 7 (.palette 4 4 [177, 231, 387, 1688] [5095854373]) .size) .ratio) .size) .ratio))))))))) .size) (.composite (.composite (.prime (.exponent 5 (.prime (.palette 4 4 [149, 183, 251, 465, 2742] []) (.composite (.composite (.prime (.exponent 6 (.composite (.prime (.exponent 7 (.palette 4 4 [176, 236, 408, 2015] [40662497473]) .size) (.prime (.palette 4 4 [175, 228, 378, 1607] [34352975]) .ratio))) .size) (.composite (.prime (.exponent 6 (.prime (.exponent 7 (.palette 4 4 [172, 223, 367, 1517] [19807837291]) .size) .ratio) .size) .ratio)))))) .size) (.prime (.palette 4 4 [128, 145, 174, 233, 402, 1949] []) .ratio))))))) (.exponent 4 (.composite (.composite (.prime (.exponent 5 (.composite (.composite (.prime (.palette 4 4 [71, 74, 76, 79, 86] [546915119]) .size))) .size) .size))) .size)) (.composite (.composite (.prime (.exponent 4 (.composite (.composite (.prime (.exponent 5 (.prime (.palette 4 4 [146, 177, 241, 438, 2431] []) (.composite (.composite (.prime (.exponent 6 (.composite (.prime (.exponent 7 (.palette 4 4 [171, 227, 385, 1787] [59584543123]) .size) .ratio)) .size) .ratio)))) .size) (.prime (.palette 4 4 [125, 142, 169, 224, 378, 1728] []) .ratio)))) .size) (.composite (.composite (.prime (.exponent 4 (.prime (.palette 4 4 [123, 139, 165, 216, 359, 1552] []) .ratio) .size) .ratio)))))))))))))) (.cut 16)) (.cut 17)))))))))) (.cut 18))) _ (by decide) (by decide) (by decide)
end RankTwelveCertificate

theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro cut1500 cut1352 cut1351 cut1319 cut1350 cut1367 cut1499 cut1583 cut1884 cut2054 cut2053 cut2089
  apply (RankTwelveExport.closed_iff ([(3,1,true),(5,1,true),(13,1,false)],15,9)).mpr
  exact RankTwelveCertificate.node2635 ((RankTwelveExport.closed_iff ([(3,1,true),(5,1,true),(13,1,true),(19,1,true),(31,1,true),(47,1,true)],49,6)).mp cut1319) ((RankTwelveExport.closed_iff ([(3,1,true),(5,1,true),(13,1,true),(19,1,true),(31,1,true)],49,7)).mp cut1350) ((RankTwelveExport.closed_iff ([(3,1,true),(5,1,true),(13,1,true),(19,1,true),(31,1,true),(43,1,false)],45,6)).mp cut1351) ((RankTwelveExport.closed_iff ([(3,1,true),(5,1,true),(13,1,true),(19,1,true),(31,1,true),(41,1,false)],43,6)).mp cut1352) ((RankTwelveExport.closed_iff ([(3,1,true),(5,1,true),(13,1,true),(19,1,true),(31,2,false)],33,7)).mp cut1367) ((RankTwelveExport.closed_iff ([(3,1,true),(5,1,true),(13,1,true),(19,1,true)],33,8)).mp cut1499) ((RankTwelveExport.closed_iff ([(3,1,true),(5,1,true),(13,1,true),(19,1,true),(23,1,false)],25,7)).mp cut1500) ((RankTwelveExport.closed_iff ([(3,1,true),(5,1,true),(13,1,true),(19,2,false)],21,8)).mp cut1583) ((RankTwelveExport.closed_iff ([(3,1,true),(5,1,true),(13,1,true)],21,9)).mp cut1884) ((RankTwelveExport.closed_iff ([(3,1,true),(5,1,true),(13,2,true),(23,1,false)],25,8)).mp cut2053) ((RankTwelveExport.closed_iff ([(3,1,true),(5,1,true),(13,2,true),(19,1,false)],21,8)).mp cut2054) ((RankTwelveExport.closed_iff ([(3,1,true),(5,1,true),(13,3,false)],15,9)).mp cut2089)
