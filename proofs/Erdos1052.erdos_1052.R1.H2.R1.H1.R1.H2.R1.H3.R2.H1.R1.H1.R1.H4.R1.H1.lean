import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H3_R2_H1_R1_H1_R1_H4_R1

/- References:
Édouard Lucas, Lucas primality test (1891), https://leanprover-community.github.io/mathlib4_docs/Mathlib/NumberTheory/LucasPrimality.html
usjpin, Reduction of the odd prime factors of the exponent for z = 5 (2026), https://github.com/lefttosolve2/open-math-agents/pull/98351
Parallel branch proof and source of the primality certificate (2026), https://lefttosolve.com/p/Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H3.R2.H1.R1.H1.R1.H2.R1.H1
-/

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H3_R2_H1_R1_H1_R1_H4_R1
  (closed_of dvd_of_odd_factor dvd_split3)

private theorem prime_95110361 : Nat.Prime 95110361 := by norm_num

private theorem dvd_two_pow_422_add_one : 95110361 ∣ (2 ^ (2 * 211) + 1 : ℕ) := by
  exact dvd_split3 (c := 95110361) (a := 141) (b := 141) (d := 140) (by norm_num)

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H3_R2_H1_R1_H1_R1_H4_R1.H1 := by
  refine ⟨0, ?_⟩
  intro n hn hu _ _ _ _ _ ha4 h211 _ _ hclean _ _
  have hD : 2 ^ (2 * 211) + 1 ∣ 2 ^ padicValNat 2 n + 1 :=
    dvd_of_odd_factor ha4 (by norm_num) h211
  obtain ⟨P, seed, _, residue⟩ := closed_of hn hu hclean hD
  have hp : 95110361 ∈ P :=
    seed 95110361 prime_95110361 (by norm_num) (by norm_num) dvd_two_pow_422_add_one
  exact (residue 95110361 hp (by norm_num)).elim
