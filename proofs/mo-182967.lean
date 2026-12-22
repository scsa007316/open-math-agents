import OMAStatements.S_mo_182967

-- Finite subset expansion as in #270772, grouped by subset size.
open OMA.S_mo_182967 Real Finset

theorem OMA.solution : type_of% @OMA.S_mo_182967.main := by
  intro a b c _ hb hc
  let f (n : ℕ) := (n + (c + 1)) ^ b
  have hp (n : ℕ) : 0 < (n : ℝ) + (c+1) := by positivity
  have hf : Summable f := by
    simpa [f, abs_of_pos (hp _), rpow_neg (hp _).le] using
      (summable_one_div_nat_add_rpow (c+1) (-b)).2 (by linarith)
  have hs := (summable_finsetProd_of_summable_norm (hf.mul_left a).norm).hasSum
  refine ⟨_, hasProd_one_add_of_hasSum_prod hs, (hs.tsum_fiberwise card).congr_fun ?_⟩
  intro k
  rw [coefficient, ← tsum_mul_left]
  exact tsum_congr fun s => by simp [f, prod_mul_distrib, s.property]
