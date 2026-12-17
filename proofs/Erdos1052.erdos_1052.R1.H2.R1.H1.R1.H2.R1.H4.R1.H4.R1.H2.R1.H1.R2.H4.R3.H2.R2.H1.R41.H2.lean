import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R2_H4_R3_H2_R2_H1_R41

open OMA.R_Erdos1052_erdos_1052_R1
open scoped BigOperators

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R2_H4_R3_H2_R2_H1_R41.H2 := by
  intro n p hn hpS hp2 hsmall he
  have hp := Nat.prime_of_mem_primeFactors hpS
  have hp1 : 0 < p + 1 := by positivity
  obtain ⟨hnpos, hsum⟩ := sum_udiv_of_isUnitaryPerfect hn
  rw [sum_udiv_eq_prod hnpos.ne'] at hsum
  have hpn : p + 1 ∣ 2 * n := by
    rw [← hsum]
    simpa [he, add_comm] using
      (Finset.dvd_prod_of_mem (fun q => 1 + q ^ n.factorization q) hpS)
  have htwo : 2 ∣ p + 1 := (hp.odd_of_ne_two hp2).add_one.two_dvd
  have hset : (p + 1).primeFactors = {2} := by
    apply Finset.Subset.antisymm
    · intro q hq
      rw [Finset.mem_singleton]
      by_contra hq2
      have hqp := Nat.prime_of_mem_primeFactors hq
      have hqd := Nat.dvd_of_mem_primeFactors hq
      have hcop' := hqp.coprime_iff_not_dvd.mpr ((Nat.prime_dvd_prime_iff_eq hqp Nat.prime_two).not.mpr hq2)
      have hmin := hsmall q (Nat.mem_primeFactors.mpr ⟨hqp, hcop'.dvd_of_dvd_mul_left (hqd.trans hpn), hnpos.ne'⟩) hq2
      have hle := Nat.le_of_dvd hp1 (hcop'.symm.mul_dvd_of_dvd_of_dvd htwo hqd)
      have := hp.two_le
      omega
    · exact Finset.singleton_subset_iff.mpr
        (Nat.mem_primeFactors.mpr ⟨Nat.prime_two, htwo, hp1.ne'⟩)
  have hprod := prod_primeFactors_pow_self hp1.ne'
  rw [hset, Finset.prod_singleton] at hprod
  exact ⟨_, hprod.symm⟩
