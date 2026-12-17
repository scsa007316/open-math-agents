-- Step Erdos1052.erdos_1052.R2.H2.R1.H2.R1.H2.R2.H2.R3.H3

import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R1_H2_R1_H2_R2_H2_R3
import Mathlib

namespace OMA.Fable

theorem odd_primes_le (n : ℕ) (hn : 0 < n)
    (h : ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) = 2 * n) :
    (n.primeFactors.erase 2).card ≤ n.factorization 2 + 1 := by
  have h1 : ∏ _p ∈ n.primeFactors.erase 2, 2 ∣
      ∏ p ∈ n.primeFactors.erase 2, (1 + p ^ n.factorization p) := by
    refine Finset.prod_dvd_prod_of_dvd _ _ (fun p hp => ?_)
    rw [Finset.mem_erase] at hp
    exact even_iff_two_dvd.mp (odd_one.add_odd ((Nat.mem_primeFactors.mp hp.2).1.eq_two_or_odd'.resolve_left hp.1).pow)
  rw [Finset.prod_const] at h1
  have h3 : 2 ^ (n.primeFactors.erase 2).card ∣ 2 * n :=
    h ▸ h1.trans (Finset.prod_dvd_prod_of_subset _ _ _ (Finset.erase_subset _ _))
  have h4 := (Nat.prime_two.pow_dvd_iff_le_factorization (by omega : 2 * n ≠ 0)).mp h3
  rw [Nat.factorization_mul (by norm_num) (by omega), Finsupp.add_apply,
    Nat.prime_two.factorization_self] at h4
  omega

end OMA.Fable

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H2_R1_H2_R1_H2_R2_H2_R3.H3 :=
  OMA.Fable.odd_primes_le
