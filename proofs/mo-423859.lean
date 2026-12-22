import OMAStatements.S_mo_423859

-- Shortening of the chain-count argument on upstream main at 45a8ef7697.
open Finset

theorem OMA.solution : type_of% @OMA.S_mo_423859.main := by
  intro d a
  constructor
  · rintro ⟨c, h⟩
    constructor
    · intro i hi
      rw [h i hi, h (d-i) (by omega), Nat.sub_sub_self hi, min_comm]
    · intro i hi
      rw [h i (by omega), h (i+1) (by omega),
        min_eq_left (by omega : i ≤ d-i), min_eq_left (by omega : i+1 ≤ d-(i+1)),
        sum_range_succ c (i+1)]
      omega
  · rintro ⟨s, inc⟩
    let c := fun j => if j = 0 then a 0 else a j - a (j-1)
    have t (k : ℕ) (hk : 2*k ≤ d) : ∑ j ∈ range (k+1), c j = a k := by
      induction k with
      | zero => simp [c]
      | succ k ih =>
        rw [sum_range_succ, ih (by omega)]
        simp [c, Nat.add_sub_of_le (inc k hk)]
    refine ⟨c, fun i hi => ?_⟩
    rw [t (min i (d-i)) (by omega)]
    rcases min_choice i (d-i) with h | h <;> rw [h]
    exact s i hi
