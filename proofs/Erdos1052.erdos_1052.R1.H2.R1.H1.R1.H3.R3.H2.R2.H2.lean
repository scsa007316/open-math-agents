import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R3_H2_R2
open Nat
open Finset

-- Step Erdos1052.erdos_1052.R2.H1.R1.H2.R1.H1.R3.H2: hypothesis H2 of reduction Erdos1052.erdos_1052.R2.H1.R1.H2.R1.H1.R3

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R3_H2_R2.H2 := by
  intro n hn h
  have D : 2 ^ (n.primeFactors.erase 2).card ∣ 2 * n := by
    rw [← h, ← prod_const]
    exact (prod_dvd_prod_of_dvd _ _ fun p hp =>
      ((prime_of_mem_primeFactors (mem_of_mem_erase hp)).odd_of_ne_two
        (ne_of_mem_erase hp)).pow.one_add.two_dvd).trans
      (prod_dvd_prod_of_subset _ _ _ (erase_subset _ _))
  simpa [Nat.factorization_mul two_ne_zero hn.ne', prime_two.factorization_self, Nat.add_comm]
    using (prime_two.pow_dvd_iff_le_factorization (by positivity)).1 D
