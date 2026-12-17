import OMAStatements.S_mo_345052
open Real

open OMA.S_mo_345052

theorem OMA.solution : type_of% @OMA.S_mo_345052.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro p hp L
    have hpR : 0 < (p : ℝ) := by exact_mod_cast hp.pos
    constructor
    · intro h
      have h₁ := h 1
      rw [rpow_def_of_pos hpR] at h₁
      have h₂ := exp_injective h₁
      linarith
    · rintro rfl s
      rw [rpow_def_of_pos hpR, mul_comm]
  · intro n p hp hn hlo hhi
    have hpR : 0 < (p : ℝ) := by exact_mod_cast hp.pos
    have h₁ : (10 : ℝ) ^ (n - 1) ≤ (p : ℝ) := mod_cast hlo
    have h₂ : (p : ℝ) < (10 : ℝ) ^ n := mod_cast hhi
    have h₃ := log_le_log (show 0 < (10 : ℝ) ^ (n - 1) by positivity) h₁
    have h₄ := log_lt_log hpR h₂
    rw [log_pow, Nat.cast_sub hn, Nat.cast_one] at h₃
    rw [log_pow] at h₄
    exact ⟨h₃, h₄⟩
  · have h := log_lt_log (show 0 < (2 : ℝ) ^ (83 : ℕ) by positivity)
      (show (2 : ℝ) ^ (83 : ℕ) < (10 : ℝ) ^ (25 : ℕ) by norm_num)
    rw [log_pow, log_pow] at h
    norm_num at h
    linarith [log_two_gt_d9]
  · have h := log_lt_log (show 0 < (10 : ℝ) ^ (3 : ℕ) by positivity)
      (show (10 : ℝ) ^ (3 : ℕ) < (2 : ℝ) ^ (10 : ℕ) by norm_num)
    rw [log_pow, log_pow] at h
    norm_num at h
    linarith [log_two_lt_d9]
