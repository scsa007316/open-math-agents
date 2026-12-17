import OMAReductions.R_mse_2161989_R1_H2_R2
import Mathlib
open Finset

-- Step mse-2161989.R1.H2.R2.H1
-- Proof: a prime p with f p = b gives p b^2 = c (c + 2) with c + 1 the Pell numerator; p divides c or
-- c + 2, so p = (b^2/k - 2)/k or p = (b^2/k + 2)/k for a divisor k of b^2.

namespace OMA.P_mse2161989R1H2R2H1

open OMA.S_mse_2161989

lemma fiber_card (s b : ℕ) (hb : 0 < b) :
    ((range s).filter (fun p => p.Prime ∧ f p = b)).card ≤ 2 * (b ^ 2).divisors.card := by
  classical
  have hb2 : 0 < b ^ 2 := by positivity
  calc ((range s).filter (fun p => p.Prime ∧ f p = b)).card
      ≤ ((b ^ 2).divisors.image (fun k => (b ^ 2 / k - 2) / k) ∪
          (b ^ 2).divisors.image (fun k => (b ^ 2 / k + 2) / k)).card := card_le_card ?_
    _ ≤ 2 * (b ^ 2).divisors.card := (card_union_le _ _).trans
          (by rw [two_mul]; exact add_le_add card_image_le card_image_le)
  intro p hp
  simp only [mem_filter, mem_range] at hp
  obtain ⟨_, hpp, hfb⟩ := hp
  obtain ⟨_, r, hr⟩ := OMA.R_mse_2161989_R1_H2_R2.f_prime_spec hpp
  rw [hfb] at hr
  have hr1 : 1 ≤ r := by
    rcases Nat.eq_zero_or_pos r with h | h
    · rw [h] at hr; omega
    · exact h
  obtain ⟨c, rfl⟩ : ∃ c, r = c + 1 := ⟨r - 1, by omega⟩
  have hc : p * b ^ 2 = c * (c + 2) := by nlinarith
  have hdvd : p ∣ c * (c + 2) := hc ▸ dvd_mul_right p (b ^ 2)
  rcases hpp.dvd_mul.1 hdvd with ⟨k, hk⟩ | ⟨k, hk⟩
  · subst hk
    have hbk : b ^ 2 = k * (p * k + 2) := by
      have h' : p * b ^ 2 = p * (k * (p * k + 2)) := by rw [hc]; ring
      exact Nat.eq_of_mul_eq_mul_left hpp.pos h'
    have hk0 : 0 < k := by
      rcases Nat.eq_zero_or_pos k with h | h
      · rw [h, zero_mul] at hbk; omega
      · exact h
    apply mem_union_left
    refine mem_image.2 ⟨k, Nat.mem_divisors.2 ⟨⟨_, hbk⟩, hb2.ne'⟩, ?_⟩
    rw [hbk, Nat.mul_div_cancel_left _ hk0, Nat.add_sub_cancel, Nat.mul_div_cancel _ hk0]
  · have hbk : b ^ 2 = k * c := by
      have h' : p * b ^ 2 = p * (k * c) := by rw [hc, hk]; ring
      exact Nat.eq_of_mul_eq_mul_left hpp.pos h'
    have hk0 : 0 < k := by
      rcases Nat.eq_zero_or_pos k with h | h
      · rw [h, mul_zero] at hk; omega
      · exact h
    apply mem_union_right
    refine mem_image.2 ⟨k, Nat.mem_divisors.2 ⟨⟨_, hbk⟩, hb2.ne'⟩, ?_⟩
    rw [hbk, Nat.mul_div_cancel_left _ hk0, hk, Nat.mul_div_cancel _ hk0]

theorem h1 : OMA.R_mse_2161989_R1_H2_R2.H1 := by
  intro s B
  classical
  calc ((range s).filter (fun p => p.Prime ∧ f p ≤ B)).card
      ≤ ((Finset.Icc 1 B).biUnion fun b =>
          (range s).filter (fun p => p.Prime ∧ f p = b)).card := by
        apply card_le_card
        intro p hp
        simp only [mem_filter, mem_range] at hp
        simp only [mem_biUnion, mem_Icc, mem_filter, mem_range]
        exact ⟨f p, ⟨(OMA.R_mse_2161989_R1_H2_R2.f_prime_spec hp.2.1).1, hp.2.2⟩, hp.1, hp.2.1, rfl⟩
    _ ≤ ∑ b ∈ Finset.Icc 1 B, ((range s).filter (fun p => p.Prime ∧ f p = b)).card :=
        card_biUnion_le
    _ ≤ ∑ b ∈ Finset.Icc 1 B, 2 * (b ^ 2).divisors.card :=
        sum_le_sum fun b hb => fiber_card s b (mem_Icc.1 hb).1
    _ = 2 * ∑ b ∈ Finset.Icc 1 B, (b ^ 2).divisors.card := (mul_sum _ _ _).symm

end OMA.P_mse2161989R1H2R2H1

theorem OMA.solution : OMA.R_mse_2161989_R1_H2_R2.H1 :=
  OMA.P_mse2161989R1H2R2H1.h1
