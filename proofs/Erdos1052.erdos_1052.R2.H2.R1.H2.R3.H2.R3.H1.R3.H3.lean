import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R1_H2_R3_H2_R3_H1_R3

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H2_R1_H2_R3_H2_R3_H1_R3.H3 := by
  intro n ha hprod
  have hn : n ≠ 0 := by
    rintro rfl
    simp at ha
  have hdvd : 1 + 2 ^ n.factorization 2 ∣ 2 * n := by
    rw [← hprod]
    exact Finset.dvd_prod_of_mem _ (Nat.mem_primeFactors.mpr ⟨Nat.prime_two, Nat.dvd_of_factorization_pos (by omega), hn⟩)
  have hcop : Nat.Coprime (2 ^ n.factorization 2 + 1) (2 ^ (n.factorization 2 + 1)) := by
    apply Nat.Coprime.pow_right
    rw [Nat.coprime_two_right]
    exact (Nat.even_pow.mpr ⟨even_two, by omega⟩).add_one
  have h2n' : 2 * n = 2 ^ (n.factorization 2 + 1) * (n / 2 ^ n.factorization 2) := by
    rw [pow_succ]
    conv_lhs => rw [← Nat.mul_div_cancel' (Nat.ordProj_dvd n 2)]
    ring
  rw [h2n', add_comm] at hdvd
  exact hcop.dvd_of_dvd_mul_left hdvd
