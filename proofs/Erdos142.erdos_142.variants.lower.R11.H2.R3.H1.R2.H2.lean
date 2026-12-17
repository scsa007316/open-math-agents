import OMAReductions.R_Erdos142_erdos_142_variants_lower_R11_H2_R3_H1_R2
open Finset

/-! A dyadic upper bound for the reciprocal sum of a finite set. -/

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R11_H2_R3_H1_R2.H2 := by
  intro S
  let n := S.sup (Nat.log 2) + 1
  let w (x j : ℕ) : ℝ := if 2 ^ j ≤ x ∧ x < 2 ^ (j + 1) then ((2 : ℝ) ^ j)⁻¹ else 0
  have hw (x j : ℕ) : 0 ≤ w x j := by
    unfold w
    split <;> positivity
  refine ⟨n, ?_⟩
  calc
    _ ≤ ∑ x ∈ S, ∑ j ∈ range n, w x j := by
      apply sum_le_sum
      intro x hx
      by_cases hz : x = 0
      · subst x
        simpa using Finset.sum_nonneg (s := range n) (fun j _ => hw 0 j)
      let j := Nat.log 2 x
      have hj : j ∈ range n :=
        mem_range.mpr (Nat.lt_succ_of_le (le_sup (f := Nat.log 2) hx))
      have hl : 2 ^ j ≤ x := Nat.pow_log_le_self 2 hz
      have hu : x < 2 ^ (j + 1) := Nat.lt_pow_succ_log_self (by decide) x
      apply le_trans _ (single_le_sum (fun i _ => hw x i) hj)
      simp [w, hl, hu]
      apply inv_anti₀ (by positivity)
      exact_mod_cast hl
    _ = ∑ j ∈ range n, ∑ x ∈ S, w x j := sum_comm
    _ = _ := by
      apply sum_congr rfl
      intro j _
      simp [w, ← sum_filter, div_eq_mul_inv]
