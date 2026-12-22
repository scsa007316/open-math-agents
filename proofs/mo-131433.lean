import OMAStatements.S_mo_131433
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_131433.main := by
  constructor
  · intro N h d h_hi h_lo h_d u
    unfold OMA.S_mo_131433.mixedHodgePoly OMA.S_mo_131433.logHodgePoly
    apply Finset.sum_congr rfl
    intro p hp
    rw [Finset.sum_comm]
    simp only [one_pow, mul_one, h_d, Nat.cast_sum, Finset.mul_sum, Finset.sum_mul]
    let f := fun k : ℕ => ∑ r ∈ Finset.range N, (-1 : ℤ) ^ k * (h p r k : ℤ) * u ^ p
    change (∑ k ∈ Finset.range N, f k) = ∑ q ∈ Finset.range N, f (p + q)
    have hi : (∑ i ∈ Finset.range p, f (N + i)) = 0 := by
      apply Finset.sum_eq_zero
      intro i _
      simp [f, show ∀ r, h p r (N + i) = 0 from fun r => h_hi p r _ (by omega)]
    have lo : (∑ i ∈ Finset.range p, f i) = 0 := by
      apply Finset.sum_eq_zero
      intro i hi'
      simp [f, show ∀ r, h p r i = 0 from fun r => h_lo p r i (Finset.mem_range.mp hi')]
    have e := Finset.sum_range_add f N p
    rw [Nat.add_comm N p, Finset.sum_range_add f p N, hi, lo, add_zero, zero_add] at e
    exact e.symm
  · refine ⟨2,
      fun p q k => if (p = 0 ∧ q = 0 ∧ k = 0) ∨ (p = 1 ∧ q = 1 ∧ k = 1) then 1 else 0,
      fun p q => ∑ r ∈ Finset.range 2,
        if (p = 0 ∧ r = 0 ∧ p + q = 0) ∨ (p = 1 ∧ r = 1 ∧ p + q = 1) then 1 else 0,
      ?_, ?_, ?_, ?_⟩
    · intro p r k hk
      dsimp only
      split_ifs with h
      · omega
      · rfl
    · intro p r k hk
      dsimp only
      split_ifs with h
      · omega
      · rfl
    · intro p q
      rfl
    · intro heq
      have hval := congrArg (fun F => F 1 2) heq
      norm_num [OMA.S_mo_131433.mixedHodgePoly, OMA.S_mo_131433.logHodgePoly,
        Finset.sum_range_succ] at hval
