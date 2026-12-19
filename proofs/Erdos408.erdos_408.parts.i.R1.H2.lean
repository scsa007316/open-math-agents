import OMAReductions.R_Erdos408_erdos_408_parts_i_R1
import Mathlib
open Function (iterate_succ_apply')
open Nat (totient)
open Real
-- Step Erdos408.erdos_408.parts.i.R1.H2: Pillai's bound f(n) <= log2(n) + 1 <= (2 / log 2) * log n.
-- The totient of an even number is at most half of it, and every iterate of the totient beyond the
-- first is even until it reaches 1, so the (k+1)-st iterate is 1 or at most n / 2^k.

namespace OMA.P_e408

theorem tot_half : ∀ m : ℕ, Even m → totient m ≤ m / 2 := by
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    intro hm
    obtain ⟨t, rfl⟩ : ∃ t, m = 2 * t := ⟨m / 2, by have := hm.two_dvd; omega⟩
    rw [Nat.mul_div_cancel_left _ (by norm_num)]
    rcases Nat.eq_zero_or_pos t with h0 | hpos
    · subst h0
      simp
    by_cases ht : 2 ∣ t
    · rw [Nat.totient_mul_of_prime_of_dvd Nat.prime_two ht]
      have := ih t (by omega) (even_iff_two_dvd.mpr ht)
      omega
    · rw [Nat.totient_mul_of_prime_of_not_dvd Nat.prime_two ht]
      have := Nat.totient_le t
      omega

theorem iter_pos (n : ℕ) (hn : 0 < n) : ∀ k : ℕ, 0 < totient^[k] n
  | 0 => hn
  | k + 1 => by
    rw [iterate_succ_apply']
    exact Nat.totient_pos.mpr (iter_pos n hn k)

theorem iter_bound (n : ℕ) (hn : 0 < n) :
    ∀ k : ℕ, totient^[k + 1] n = 1 ∨ totient^[k + 1] n * 2 ^ k ≤ n
  | 0 => by
    right
    simpa using Nat.totient_le n
  | k + 1 => by
    rw [iterate_succ_apply']
    rcases iter_bound n hn k with h | h
    · left
      rw [h]
      rfl
    · by_cases h1 : totient^[k + 1] n = 1
      · left
        rw [h1]
        rfl
      · right
        have hpos := iter_pos n hn (k + 1)
        have hx : 2 < totient^[k] n := by
          by_contra hle
          have hxpos := iter_pos n hn k
          rw [iterate_succ_apply'] at h1
          have : totient^[k] n = 1 ∨ totient^[k] n = 2 := by omega
          rcases this with h2 | h2 <;> rw [h2] at h1 <;> exact h1 (by decide)
        have heven : Even (totient^[k + 1] n) := by
          rw [iterate_succ_apply']
          exact Nat.totient_even hx
        have hhalf := tot_half _ heven
        have h3 : totient (totient^[k + 1] n) * 2 ≤ totient^[k + 1] n := by omega
        calc totient (totient^[k + 1] n) * 2 ^ (k + 1)
            = totient (totient^[k + 1] n) * 2 * 2 ^ k := by ring
          _ ≤ totient^[k + 1] n * 2 ^ k := Nat.mul_le_mul_right _ h3
          _ ≤ n := h

theorem f_le (n : ℕ) (hn : 0 < n) : Erdos408.f n ≤ Nat.log 2 n + 1 := by
  have h1 : totient^[Nat.log 2 n + 1] n = 1 := by
    rcases iter_bound n hn (Nat.log 2 n) with h | h
    · exact h
    · have hlt : n < 2 ^ (Nat.log 2 n + 1) := Nat.lt_pow_succ_log_self (by norm_num) n
      have hpos := iter_pos n hn (Nat.log 2 n + 1)
      have h2 : totient^[Nat.log 2 n + 1] n * 2 ^ Nat.log 2 n < 2 * 2 ^ Nat.log 2 n := by
        rw [pow_succ] at hlt
        omega
      have h3 := Nat.lt_of_mul_lt_mul_right h2
      omega
  exact Nat.sInf_le ⟨by omega, h1⟩

end OMA.P_e408

theorem OMA.solution : OMA.R_Erdos408_erdos_408_parts_i_R1.H2 := by
  refine ⟨2 / log 2, fun n hn => ?_⟩
  have hL : 0 < log 2 := log_pos (by norm_num)
  have h1 := OMA.P_e408.f_le n (by omega)
  have h2 : 2 ^ Nat.log 2 n ≤ n := Nat.pow_log_le_self 2 (by omega)
  have h3 : ((2 : ℝ)) ^ Nat.log 2 n ≤ (n : ℝ) := mod_cast h2
  have h4 : (Nat.log 2 n : ℝ) * log 2 ≤ log n := by
    rw [← log_pow]
    exact log_le_log (by positivity) h3
  have h5 : log 2 ≤ log n := log_le_log (by norm_num) (by exact_mod_cast hn)
  have h6 : (Erdos408.f n : ℝ) ≤ (Nat.log 2 n : ℝ) + 1 := mod_cast h1
  have h7 : (Nat.log 2 n : ℝ) ≤ log n / log 2 := by
    rw [le_div_iff₀ hL]
    exact h4
  have h8 : (1 : ℝ) ≤ log n / log 2 := by
    rw [le_div_iff₀ hL]
    linarith
  have h9 : 2 / log 2 * log n = log n / log 2 + log n / log 2 := by
    ring
  linarith
