import OMAReductions.R_oeis_a266606_R1
open Finset

-- Step oeis-a266606.R1.H1: hypothesis H1 of reduction oeis-a266606.R1
-- H1 := (∀ n : ℕ, 5 < n → (a n : ℤ) = 10011 * a (n - 2) - 110010 * a (n - 4) + 100000 * a (n - 6))

/-!
Rule 39 from a single ON cell alternates between two shapes: at stage `2k` only cell `k` is ON,
and at stage `2k+1` every cell except `k+1` is ON (induction on `k`, from the rule table).
Hence `a(2k) = 10^k` and `9·a(2k+1) = 10^(4k+3) - 1 - 9·10^k`. Both satisfy the recurrence, whose
characteristic polynomial in `Y = X²` is `(1 - Y)(1 - 10Y)(1 - 10⁴Y)`.
-/

namespace OMA.H_oeis_a266606_R1_H1

open OMA.S_oeis_a266606

theorem state_succ (t : ℕ) (i : ℤ) :
    state (t + 1) i = eca 39 (state t (i - 1)) (state t i) (state t (i + 1)) := rfl

theorem from_even (k : ℕ) (h : ∀ i : ℤ, state (2 * k) i = decide (i = k)) :
    ∀ i : ℤ, state (2 * k + 1) i = decide (i ≠ k + 1) := by
  intro i
  rw [state_succ, h, h, h]
  rcases (show i = k - 1 ∨ i = k ∨ i = k + 1 ∨ (i ≠ k - 1 ∧ i ≠ k ∧ i ≠ k + 1) by omega)
    with e | e | e | ⟨e1, e2, e3⟩
  · rw [decide_eq_false (by omega),
      decide_eq_false (by omega),
      decide_eq_true (by omega),
      decide_eq_true (by omega)]
    rfl
  · rw [decide_eq_false (by omega),
      decide_eq_true (by omega),
      decide_eq_false (by omega),
      decide_eq_true (by omega)]
    rfl
  · rw [decide_eq_true (by omega),
      decide_eq_false (by omega),
      decide_eq_false (by omega),
      decide_eq_false (by omega)]
    rfl
  · rw [decide_eq_false (by omega), decide_eq_false (by omega),
      decide_eq_false (by omega), decide_eq_true (by omega)]
    rfl

theorem from_odd (k : ℕ) (h : ∀ i : ℤ, state (2 * k + 1) i = decide (i ≠ k + 1)) :
    ∀ i : ℤ, state (2 * (k + 1)) i = decide (i = ((k + 1 : ℕ) : ℤ)) := by
  intro i
  rw [show 2 * (k + 1) = (2 * k + 1) + 1 by ring, state_succ, h, h, h]
  push_cast
  rcases (show i = k ∨ i = k + 1 ∨ i = k + 2 ∨ (i ≠ k ∧ i ≠ k + 1 ∧ i ≠ k + 2) by omega)
    with e | e | e | ⟨e1, e2, e3⟩
  · rw [decide_eq_true (by omega),
      decide_eq_true (by omega),
      decide_eq_false (by omega),
      decide_eq_false (by omega)]
    rfl
  · rw [decide_eq_true (by omega),
      decide_eq_false (by omega),
      decide_eq_true (by omega),
      decide_eq_true (by omega)]
    rfl
  · rw [decide_eq_false (by omega),
      decide_eq_true (by omega),
      decide_eq_true (by omega),
      decide_eq_false (by omega)]
    rfl
  · rw [decide_eq_true (by omega), decide_eq_true (by omega),
      decide_eq_true (by omega), decide_eq_false (by omega)]
    rfl

theorem shapes (k : ℕ) :
    (∀ i : ℤ, state (2 * k) i = decide (i = k)) ∧
      (∀ i : ℤ, state (2 * k + 1) i = decide (i ≠ k + 1)) := by
  induction k with
  | zero =>
    have h0 : ∀ i : ℤ, state (2 * 0) i = decide (i = ((0 : ℕ) : ℤ)) := fun i => by simp [state]
    exact ⟨h0, from_even 0 h0⟩
  | succ k ih =>
    have he := from_odd k ih.2
    exact ⟨he, from_even (k + 1) he⟩

theorem a_even (k : ℕ) : a (2 * k) = 10 ^ k := by
  unfold a
  have hs := (shapes k).1
  rw [sum_congr rfl (g := fun j => if j = 3 * k then 10 ^ (2 * (2 * k) - j) else 0)]
  · rw [sum_ite_eq', if_pos (mem_range.2 (by omega))]
    congr 1; omega
  · intro j _
    rw [hs]
    by_cases hj : j = 3 * k
    · subst hj; simp; omega
    · rw [if_neg hj]; simp; omega

theorem geom9 (m : ℕ) : 9 * (∑ e ∈ range m, (10 : ℤ) ^ e) = 10 ^ m - 1 := by
  have := geom_sum_mul (10 : ℤ) m
  linarith

theorem a_odd (k : ℕ) : 9 * (a (2 * k + 1) : ℤ) = 10 ^ (4 * k + 3) - 1 - 9 * 10 ^ k := by
  unfold a
  have hs := (shapes k).2
  set S := ∑ j ∈ range (2 * (2 * k + 1) + 1),
    (if state (2 * k + 1) ((j : ℤ) - ((2 * k + 1 : ℕ) : ℤ)) then 10 ^ (2 * (2 * k + 1) - j) else 0 : ℕ)
    with hSdef
  have hsum : S + 10 ^ k = ∑ j ∈ range (4 * k + 3), 10 ^ (4 * k + 2 - j) := by
    rw [hSdef, show 2 * (2 * k + 1) + 1 = 4 * k + 3 by ring, ← add_sum_erase _ _
      (mem_range.2 (show 3 * k + 2 < 4 * k + 3 by omega)),
      ← add_sum_erase (range (4 * k + 3)) (fun j => 10 ^ (4 * k + 2 - j))
      (mem_range.2 (show 3 * k + 2 < 4 * k + 3 by omega))]
    rw [hs, decide_eq_false (show ¬ (((3 * k + 2 : ℕ) : ℤ) - ((2 * k + 1 : ℕ) : ℤ) ≠ k + 1) by
      push_cast; omega)]
    simp only [Bool.false_eq_true, if_false, zero_add]
    rw [show 4 * k + 2 - (3 * k + 2) = k by omega, add_comm]
    congr 1
    apply sum_congr rfl
    intro j hj
    have hj' := mem_erase.1 hj
    rw [hs, decide_eq_true (show ((j : ℕ) : ℤ) - ((2 * k + 1 : ℕ) : ℤ) ≠ k + 1 by
      have := hj'.1; push_cast; omega)]
    simp only [if_true]
    congr 1; omega
  have hgeom : ∑ j ∈ range (4 * k + 3), (10 : ℤ) ^ (4 * k + 2 - j) =
      ∑ e ∈ range (4 * k + 3), (10 : ℤ) ^ e := by
    rw [← sum_range_reflect]
    apply sum_congr rfl
    intro j hj
    have := mem_range.1 hj
    congr 1; omega
  have hz : (S : ℤ) + 10 ^ k = ∑ e ∈ range (4 * k + 3), (10 : ℤ) ^ e := by
    rw [← hgeom]; exact_mod_cast hsum
  have := geom9 (4 * k + 3)
  linear_combination 9 * hz + this

end OMA.H_oeis_a266606_R1_H1

open OMA.S_oeis_a266606 OMA.H_oeis_a266606_R1_H1 in
theorem OMA.solution : OMA.R_oeis_a266606_R1.H1 := by
  intro n hn
  rcases Nat.even_or_odd n with ⟨k, hk⟩ | ⟨k, hk⟩
  · obtain ⟨j, rfl⟩ : ∃ j, k = j + 3 := ⟨k - 3, by omega⟩
    subst hk
    rw [show j + 3 + (j + 3) - 2 = 2 * (j + 2) by omega, show j + 3 + (j + 3) - 4 = 2 * (j + 1) by omega,
      show j + 3 + (j + 3) - 6 = 2 * j by omega, show j + 3 + (j + 3) = 2 * (j + 3) by omega,
      a_even, a_even, a_even, a_even]
    push_cast
    ring
  · obtain ⟨j, rfl⟩ : ∃ j, k = j + 3 := ⟨k - 3, by omega⟩
    subst hk
    rw [show 2 * (j + 3) + 1 - 2 = 2 * (j + 2) + 1 by omega,
      show 2 * (j + 3) + 1 - 4 = 2 * (j + 1) + 1 by omega,
      show 2 * (j + 3) + 1 - 6 = 2 * j + 1 by omega]
    refine mul_left_cancel₀ (by norm_num : (9 : ℤ) ≠ 0) ?_
    linear_combination a_odd (j + 3) - 10011 * a_odd (j + 2) + 110010 * a_odd (j + 1) - 100000 * a_odd j
