import OMAStatements.S_arxiv_1812_00047
open Finset

open scoped BigOperators

theorem OMA.solution : type_of% @OMA.S_arxiv_1812_00047.main := by
  intro K _ _ n x y hx hy
  classical
  rw [← prod_sub]
  calc
    _ = ∏ i, (1 / 2 : K) * (1 / (2 * x i) - 1 / (2 * y i)) := by
      apply prod_congr rfl
      intro i hi
      field_simp [hx i, hy i]
      <;> ring
    _ = _ := by
      rw [prod_mul_distrib, prod_const, card_univ, Fintype.card_fin]
