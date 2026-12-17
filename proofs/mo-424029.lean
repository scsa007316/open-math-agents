import OMAStatements.S_mo_424029
import Mathlib
open Finset

open scoped BigOperators

private theorem row (i m : ℕ) :
    (∏ j ∈ range m, ((i : ℚ) + j + 2) / ((i : ℚ) + j + 1)) =
      ((i : ℚ) + m + 1) / ((i : ℚ) + 1) := by
  induction m with
  | zero => simp; field_simp
  | succ m ih =>
    rw [prod_range_succ, ih]
    push_cast
    field_simp
    <;> ring

theorem OMA.solution : type_of% @OMA.S_mo_424029.main := by
  constructor
  · intro R I _ _ _ c x
    dsimp only
    intro hh
    rw [← prod_div_distrib]
    have hs (a : R) :
        (∑ i : I, (c a i : ℚ) * (1 + if i = x then 1 else 0)) =
          (∑ i : I, (c a i : ℚ)) + c a x := by
      simp [mul_add, sum_add_distrib, mul_ite]
    simp_rw [hs]
    rw [prod_filter]
    apply prod_congr rfl
    intro a ha
    split_ifs with h
    · rfl
    · have hz : c a x = 0 := not_ne_iff.mp h
      simpa [hz] using div_self (hh a)
  · intro k m
    induction k with
    | zero => simp
    | succ k ih =>
      rw [prod_range_succ, ih, row]
      have h := Nat.choose_succ_right_eq (k + 1 + m) k
      have he : k + 1 + m - k = m + 1 := by omega
      rw [he] at h
      have h' : (((k + 1 + m).choose (k + 1) : ℕ) : ℚ) * ((k : ℚ) + 1) =
          (((k + 1 + m).choose k : ℕ) : ℚ) * ((m : ℚ) + 1) := mod_cast h
      have hp := Nat.choose_succ_succ (k + m) k
      have hq : k + 1 + m = k + m + 1 := by omega
      rw [hq] at h' ⊢
      have hp' : (((k + m + 1).choose (k + 1) : ℕ) : ℚ) =
          ((k + m).choose k : ℚ) + ((k + m).choose (k + 1) : ℚ) := mod_cast hp
      have ht := Nat.choose_succ_right_eq (k + m) k
      rw [show k + m - k = m by omega] at ht
      have ht' : (((k + m).choose (k + 1) : ℕ) : ℚ) * ((k : ℚ) + 1) =
          ((k + m).choose k : ℚ) * (m : ℚ) := mod_cast ht
      rw [hp']
      field_simp
      nlinarith
