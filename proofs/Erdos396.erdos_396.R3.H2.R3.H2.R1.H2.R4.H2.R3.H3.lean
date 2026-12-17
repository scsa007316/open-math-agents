import OMAReductions.R_Erdos396_erdos_396_R3_H2_R3_H2_R1_H2_R4_H2_R3
import Mathlib

/-!
# Proof of `Erdos396.erdos_396.R3.H2.R3.H2.R1.H2.R4.H2.R3.H3`

Term-by-term Euclidean division gives `(2 * q) / p ^ j - 2 * (q / p ^ j) = if p ^ j ≤ 2 * (q % p ^ j) then 1 else 0`,
so the Legendre quotient-difference sum on `Icc 1 (Nat.log p (2 * q))` equals the Kummer
carry count `(Nat.centralBinom q).factorization p`.
-/

open Finset

private lemma carry_indicator {d n : ℕ} (hd : 0 < d) :
    (2 * n) / d - 2 * (n / d) = if d ≤ 2 * (n % d) then 1 else 0 := by
  have := Nat.mod_lt n hd
  have h2 : 2 * n = d * (2 * (n / d)) + 2 * (n % d) := by
    have := Nat.div_add_mod n d
    rw [Nat.mul_left_comm]
    omega
  rw [h2, Nat.mul_add_div hd, Nat.add_sub_cancel_left]
  split_ifs with h
  · exact Nat.div_eq_of_lt_le (by omega) (by omega)
  · exact Nat.div_eq_of_lt (by omega)

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R3_H2_R3_H2_R1_H2_R4_H2_R3.H3 := by
  intro p q hp
  have hcb_fac : (Nat.centralBinom q).factorization p =
      ((Ico 1 (Nat.log p (q + q) + 1)).filter (fun j => p ^ j ≤ q % p ^ j + q % p ^ j)).card := by
    rw [Nat.centralBinom_eq_two_mul_choose, two_mul,
      Nat.factorization_choose' hp (Nat.lt_succ_self (Nat.log p (q + q)))]
  rw [hcb_fac]
  have hsum_eq :
      ∑ j ∈ Icc 1 (Nat.log p (2 * q)), ((2 * q) / p ^ j - 2 * (q / p ^ j)) =
      ((Icc 1 (Nat.log p (2 * q))).filter (fun j => p ^ j ≤ 2 * (q % p ^ j))).card := by
    rw [Finset.card_filter]
    exact Finset.sum_congr rfl fun j _ => carry_indicator (pow_pos hp.pos j)
  rw [hsum_eq]
  apply Finset.card_le_card
  intro j hj
  rw [mem_filter, mem_Icc] at hj
  rw [mem_filter, mem_Ico]
  refine ⟨⟨hj.1.1, ?_⟩, ?_⟩
  · rw [← two_mul]; omega
  · omega

