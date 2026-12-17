import OMAReductions.R_mo_343425_R1
import Mathlib
open Real
open Finset

namespace OMA.MO343425aux

/-- The key real inequality behind the telescoping comparison. -/
theorem keyB (x : ℝ) (hx : x = 2 ∨ 3 ≤ x) :
    x * (x + 2) * log (x + 1) ≤ (x + 1) ^ 2 * log x + x + 1 := by
  rcases hx with rfl | hx
  · have e : (2 : ℝ) + 1 = 3 := by norm_num
    rw [e]
    have h35 : log ((3 : ℝ) ^ 5) ≤ log ((2 : ℝ) ^ 8) :=
      log_le_log (by positivity) (by norm_num)
    rw [log_pow, log_pow] at h35
    push_cast at h35
    have h2 := log_two_lt_d9
    linarith
  · have hx0 : 0 < x := by linarith
    have hx1 : 0 < x + 1 := by linarith
    have hL : 1 ≤ log x := by
      have h3 : exp 1 ≤ x := le_trans (le_of_lt exp_one_lt_three) hx
      have h4 := log_le_log (exp_pos 1) h3
      rwa [log_exp] at h4
    have h1 : log ((x + 1) / x) ≤ (x + 1) / x - 1 :=
      log_le_sub_one_of_pos (by positivity)
    rw [log_div hx1.ne' hx0.ne'] at h1
    have h2 : x * (log (x + 1) - log x) ≤ x * ((x + 1) / x - 1) :=
      mul_le_mul_of_nonneg_left h1 hx0.le
    have h3 : x * ((x + 1) / x - 1) = 1 := by
      field_simp
      ring
    rw [h3] at h2
    have h4 := mul_le_mul_of_nonneg_right h2 (by linarith : (0 : ℝ) ≤ x + 2)
    nlinarith

/-- The comparison function. -/
noncomputable def g (m : ℕ) : ℝ := (log m + 1) / m

theorem g_nonneg (m : ℕ) : 0 ≤ g m :=
  div_nonneg (add_nonneg (log_natCast_nonneg m) zero_le_one) (Nat.cast_nonneg m)

theorem stepS (k n : ℕ) (hk : 2 ≤ k) (hn : 2 ≤ n) :
    log ((n + 1 : ℕ) : ℝ) / ((n + 1 : ℕ) : ℝ) ^ k ≤ g n - g (n + 1) := by
  have hx2 : (2 : ℝ) ≤ (n : ℝ) := mod_cast hn
  have hx0 : (0 : ℝ) < (n : ℝ) := by linarith
  have hx1 : (0 : ℝ) < (n : ℝ) + 1 := by linarith
  have hcase : (n : ℝ) = 2 ∨ (3 : ℝ) ≤ (n : ℝ) := by
    rcases Nat.eq_or_lt_of_le hn with h | h
    · left; rw [← h]; norm_num
    · right; exact_mod_cast h
  have B := keyB (n : ℝ) hcase
  have hL1 : 0 ≤ log ((n : ℝ) + 1) := log_nonneg (by linarith)
  unfold g
  push_cast
  have hpow : ((n : ℝ) + 1) ^ 2 ≤ ((n : ℝ) + 1) ^ k :=
    pow_le_pow_right₀ (by linarith) hk
  have hA : log ((n : ℝ) + 1) / ((n : ℝ) + 1) ^ k
      ≤ log ((n : ℝ) + 1) / ((n : ℝ) + 1) ^ 2 :=
    div_le_div_of_nonneg_left hL1 (by positivity) hpow
  refine le_trans hA ?_
  rw [div_sub_div _ _ hx0.ne' hx1.ne', div_le_div_iff₀ (by positivity) (by positivity)]
  have B' := mul_le_mul_of_nonneg_right B hx1.le
  nlinarith

theorem main (k N : ℕ) (hk : 2 ≤ k) (hN : 2 ≤ N) :
    (∑' n : ℕ, log n / (n : ℝ) ^ k) ≤
      (∑ n ∈ range (N + 1), log n / (n : ℝ) ^ k) + (log N + 1) / N := by
  have hnn : ∀ n : ℕ, 0 ≤ log n / (n : ℝ) ^ k := fun n =>
    div_nonneg (log_natCast_nonneg n) (pow_nonneg (Nat.cast_nonneg n) k)
  have hstep : ∀ j : ℕ, (∑ i ∈ range (N + 1 + j), log i / (i : ℝ) ^ k) ≤
      (∑ n ∈ range (N + 1), log n / (n : ℝ) ^ k) + g N - g (N + j) := by
    intro j
    induction j with
    | zero => simp
    | succ j ih =>
      have e : N + 1 + (j + 1) = (N + 1 + j) + 1 := by omega
      rw [e, Finset.sum_range_succ]
      have e2 : N + 1 + j = (N + j) + 1 := by omega
      have hs : log ((N + 1 + j : ℕ) : ℝ) / ((N + 1 + j : ℕ) : ℝ) ^ k
          ≤ g (N + j) - g (N + j + 1) := by
        rw [e2]
        exact stepS k (N + j) hk (by omega)
      have e3 : N + (j + 1) = N + j + 1 := by omega
      rw [e3]
      linarith
  apply tsum_le_of_sum_range_le hnn
  intro M
  have hg : (log N + 1) / N = g N := rfl
  rw [hg]
  rcases Nat.lt_or_ge M (N + 1) with hM | hM
  · have h1 : (∑ i ∈ range M, log i / (i : ℝ) ^ k) ≤
        ∑ n ∈ range (N + 1), log n / (n : ℝ) ^ k :=
      sum_le_sum_of_subset_of_nonneg (range_mono hM.le) (fun i _ _ => hnn i)
    linarith [g_nonneg N]
  · obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hM
    have := hstep j
    linarith [g_nonneg (N + j)]

end OMA.MO343425aux

open OMA.MO343425aux in
theorem OMA.solution : OMA.R_mo_343425_R1.H1 := by
  intro k N hk hN
  exact main k N hk hN
