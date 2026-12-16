import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R7_H1_R3_H1_R2_H2_R1
import Mathlib

-- Step Erdos1052.erdos_1052.R2.H2.R7.H1.R3.H1.R2.H2.R1.H1: a prime q of S dividing x+1 and y+1 for two different members would make q^2 divide 2b times the squarefree product

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H2_R7_H1_R3_H1_R2_H2_R1.H1 := by
  have core : ∀ (b u : ℕ) (S : Finset ℕ), (∀ p ∈ S, p.Prime ∧ p ≠ 2 ∧ ¬ p ∣ b) →
      u * (∏ p ∈ S, (1 + p)) = (2 * b) * (∏ p ∈ S, p) →
      ∀ q ∈ S, ∀ x ∈ S, ∀ y ∈ S, q ∣ x + 1 → q ∣ y + 1 → x = y := by
    intro b u S hS heq q hq x hx y hy hqx hqy
    by_contra hne
    obtain ⟨hqp, hq2, hqb⟩ := hS q hq
    have h1 : (x + 1) * (y + 1) ∣ ∏ p ∈ S, (1 + p) := by
      rw [← Finset.mul_prod_erase S (fun p => 1 + p) hx, add_comm x 1, add_comm y 1]
      exact mul_dvd_mul_left _ (Finset.dvd_prod_of_mem (fun p => 1 + p) (Finset.mem_erase.mpr ⟨fun h => hne h.symm, hy⟩))
    have h4 : q * q ∣ (2 * b) * (∏ p ∈ S, p) := by
      rw [← heq]
      exact Dvd.dvd.mul_left ((mul_dvd_mul hqx hqy).trans h1) u
    rw [← Finset.mul_prod_erase S (fun p => p) hq] at h4
    have h5 : q * q ∣ q * ((2 * b) * ∏ p ∈ S.erase q, p) := by
      rw [← show (2 * b) * (q * ∏ p ∈ S.erase q, p) = q * ((2 * b) * ∏ p ∈ S.erase q, p) by ring]
      exact h4
    rcases (Nat.Prime.dvd_mul hqp).mp (Nat.dvd_of_mul_dvd_mul_left hqp.pos h5) with h | h
    · rcases (Nat.Prime.dvd_mul hqp).mp h with h | h
      · exact hq2 ((Nat.prime_dvd_prime_iff_eq hqp Nat.prime_two).mp h)
      · exact hqb h
    · obtain ⟨p', hp', hqp'⟩ := (Prime.dvd_finset_prod_iff hqp.prime _).mp h
      have hp'm := Finset.mem_erase.mp hp'
      exact hp'm.1 ((Nat.prime_dvd_prime_iff_eq hqp (hS p' hp'm.2).1).mp hqp').symm
  intro b u S hS heq
  exact core b u S (fun p hp => ⟨(hS p hp).2.1, by have := (hS p hp).1; omega, (hS p hp).2.2⟩) heq
