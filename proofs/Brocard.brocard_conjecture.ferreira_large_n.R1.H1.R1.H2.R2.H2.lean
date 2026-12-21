import OMAReductions.R_Brocard_brocard_conjecture_ferreira_large_n_R1_H1_R1_H2_R2
import Mathlib

/-! # Counting and weighting composite prime powers above a square -/

open Finset

namespace Brocard

/-- At most one integral kth power can enter this interval when k ≥ 3. -/
theorem next_power_past_short_square_gap {p g a b k : ℕ}
    (hg : g^3 ≤ p) (ha : 1 ≤ a) (hab : a < b) (hk : 3 ≤ k)
    (hlo : p^2 < a^k) : (p+g)^2 ≤ b^k := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hk
  let t := a^(1+j)
  have he : a^(3+j) = a^2*t := by
    rw [show 3+j = 2+(1+j) by omega, pow_add]
  have hcube : a^(3+j) ≤ t^3 := by
    dsimp [t]
    rw [← pow_mul]
    exact Nat.pow_le_pow_right ha (by omega)
  have hg6 : (g^2)^3 ≤ p^2 := by
    calc
      _ = (g^3)^2 := by ring
      _ ≤ _ := Nat.pow_le_pow_left hg 2
  have hgt : g^2 ≤ t := by
    by_contra! h
    have := Nat.pow_le_pow_left h.le 3
    omega
  have hpg : p*g ≤ a*t := by
    have hprod := Nat.mul_le_mul (hlo.le.trans he.le) hgt
    by_contra! h
    have bad := Nat.pow_lt_pow_left h (by decide : 2 ≠ 0)
    nlinarith only [hprod, bad]
  have hend : b^(3+j) = b^2 * b^(1+j) := by
    rw [show 3+j = 2+(1+j) by omega, pow_add]
  have hs : (a+1)^2 * t ≤ b^2 * b^(1+j) :=
    Nat.mul_le_mul (Nat.pow_le_pow_left hab 2) (Nat.pow_le_pow_left hab.le _)
  rw [hend]
  apply le_trans _ hs
  rw [he] at hlo
  nlinarith only [hlo, hpg, hgt]

private abbrev compositeWindow (x : ℕ) :=
  (Ioo (x^2) (x*(x+1))).filter (fun n => IsPrimePow n ∧ ¬ n.Prime)
private abbrev exponent (n : ℕ) := n.factorization n.minFac
private abbrev expDiv (n : ℕ) := (exponent n).minFac

private theorem window_rep {x : ℕ} {n : ℕ} (hn : n ∈ compositeWindow x) :
    ∃ a : ℕ, 1 ≤ a ∧ a^(expDiv n) = n ∧ (expDiv n).Prime ∧
      3 ≤ expDiv n ∧ expDiv n ≤ Nat.log 2 (x*(x+1)) := by
  obtain ⟨hi, hp, hc⟩ := mem_filter.mp hn
  obtain ⟨hl, hu⟩ := mem_Ioo.mp hi
  have he : n.minFac^(exponent n) = n := hp.minFac_pow_factorization_eq
  have hk : 2 ≤ exponent n := by
    by_contra! h
    rcases (show exponent n = 0 ∨ exponent n = 1 by omega) with hz | ho
    · rw [hz, pow_zero] at he
      exact hp.ne_one he.symm
    · rw [ho, pow_one] at he
      exact hc (he ▸ Nat.minFac_prime hp.ne_one)
  have hd : (expDiv n).Prime := Nat.minFac_prime (by omega : exponent n ≠ 1)
  obtain ⟨t, ht⟩ := Nat.minFac_dvd (exponent n)
  let a := n.minFac^t
  have ha : a^(expDiv n) = n := by
    change (n.minFac^t)^(exponent n).minFac = n
    rw [← pow_mul, Nat.mul_comm t, ← ht]
    exact he
  have hodd : expDiv n ≠ 2 := by
    intro h
    rw [h] at ha
    have hxa : x < a := by nlinarith
    nlinarith [Nat.mul_self_le_mul_self (show x+1 ≤ a by omega)]
  refine ⟨a, Nat.one_le_pow _ _ (Nat.minFac_pos _), ha, hd, ?_, ?_⟩
  · have := hd.two_le
    omega
  · apply (Nat.minFac_le (by omega : 0 < exponent n)).trans
    apply Nat.le_log_of_pow_le (by decide)
    exact (Nat.pow_le_pow_left (Nat.minFac_prime hp.ne_one).two_le _).trans (he.le.trans hu.le)

private theorem expDiv_injective (x : ℕ) : Set.InjOn expDiv (compositeWindow x) := by
  intro n hn m hm same
  obtain ⟨a, ha, en, _, hk, _⟩ := window_rep hn
  obtain ⟨b, hb, em, _, _, _⟩ := window_rep hm
  rw [← same] at em
  have ni := mem_Ioo.mp (mem_filter.mp hn).1
  have mi := mem_Ioo.mp (mem_filter.mp hm).1
  have hunit : 1^3 ≤ x := by nlinarith [ni.1, ni.2]
  have hmid : x*(x+1) ≤ (x+1)^2 := by nlinarith
  rcases lt_trichotomy a b with h | h | h
  · have := next_power_past_short_square_gap hunit ha h hk (show x^2 < a^(expDiv n) by rw [en]; exact ni.1)
    omega
  · exact en.symm.trans ((congrArg (fun z : ℕ => z^(expDiv n)) h).trans em)
  · have := next_power_past_short_square_gap hunit hb h hk (show x^2 < b^(expDiv n) by rw [em]; exact mi.1)
    omega

/-- The window contains at most one composite prime power per odd prime
divisor selected from its exponent. The base after regrouping may be composite. -/
theorem composite_prime_power_odd_exponents (x : ℕ) :
    ((Ioo (x^2) (x*(x+1))).filter (fun n => IsPrimePow n ∧ ¬ n.Prime)).card ≤
      ((Icc 3 (Nat.log 2 (x*(x+1)))).filter Nat.Prime).card := by
  apply card_le_card_of_injOn expDiv
  · intro n hn
    obtain ⟨_, _, _, prime, lo, hi⟩ := window_rep hn
    exact mem_filter.mpr ⟨mem_Icc.mpr ⟨lo, hi⟩, prime⟩
  · exact expDiv_injective x

open ArithmeticFunction

open Nat Filter Real

/- The Chebyshev annulus argument adapts ordinarybob, open-math-agents PR 189816. -/
end Brocard

theorem OMA.solution : OMA.R_Brocard_brocard_conjecture_ferreira_large_n_R1_H1_R1_H2_R2.H2 :=
  Brocard.composite_prime_power_odd_exponents
