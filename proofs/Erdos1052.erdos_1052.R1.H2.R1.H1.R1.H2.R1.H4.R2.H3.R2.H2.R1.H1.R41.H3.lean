import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R2_H3_R2_H2_R1_H1_R41

open Finset

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R2_H3_R2_H2_R1_H1_R41.H3 := by
  intro n P hn hP hmax
  have hPprime : P.Prime := Nat.prime_of_mem_primeFactors hP
  have hn0 : n ≠ 0 := (Nat.mem_primeFactors.mp hP).2.2
  have hPdvdprod : P ∣ ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) := by
    rw [OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.prod_eq_two_mul hn]
    exact (Nat.dvd_of_mem_primeFactors hP).mul_left 2
  obtain ⟨r, hrPF, hrDvd⟩ :=
    (Prime.dvd_finsetProd_iff (Nat.prime_iff.mp hPprime) _).mp hPdvdprod
  by_cases hr2 : r = 2
  · left
    subst hr2
    rwa [Nat.factorization_def n Nat.prime_two, add_comm (1 : ℕ) _] at hrDvd
  · right
    refine ⟨r, hrPF, hr2, ?_, hrDvd⟩
    have hrprime : r.Prime := Nat.prime_of_mem_primeFactors hrPF
    have hpos : 0 < n.factorization r :=
      hrprime.factorization_pos_of_dvd hn0 (Nat.dvd_of_mem_primeFactors hrPF)
    by_contra hlt
    have he : n.factorization r = 1 := by omega
    rw [he, pow_one] at hrDvd
    have hle : P ≤ 1 + r := Nat.le_of_dvd (by omega) hrDvd
    by_cases hrP : r = P
    · subst hrP
      rw [add_comm (1 : ℕ) r] at hrDvd
      exact hrprime.not_dvd_one ((Nat.dvd_add_right dvd_rfl).mp hrDvd)
    · have hrlt : r < P := lt_of_le_of_ne (hmax r hrPF) hrP
      have heq : 1 + r = P := by omega
      have hP2 : P = 2 := (Nat.Prime.even_iff hPprime).mp (by rw [← heq, add_comm (1 : ℕ) r]; exact (hrprime.odd_of_ne_two hr2).add_one)
      have hr2le : 2 ≤ r := hrprime.two_le
      omega
