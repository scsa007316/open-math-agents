import OMAReductions.R_Erdos695_erdos_695_variants_upperBound_R1_H2_R1
open Real

-- Step Erdos695.erdos_695.variants.upperBound.R1.H2.R1.H2: hypothesis H2 of reduction Erdos695.erdos_695.variants.upperBound.R1.H2.R1
-- H2 := ∀ (C : ℝ), 0 ≤ C → ∀ y : ℕ → ℝ,     y 0 ≤ 1 + log 2 → (∀ n, 0 < y n) →     (∀ n, y (n + 1) ≤ y n + C * log (y n)) →     ∃ D : ℝ, 0 < D ∧ ∀ n, y n ≤ D * ((n : ℝ) + 1) * log ((n : ℝ) + 2)

theorem OMA.solution : OMA.R_Erdos695_erdos_695_variants_upperBound_R1_H2_R1.H2 := by
  intro C hC y hy0 hpos hstep
  have hl2 : (0.5 : ℝ) < log 2 := by
    have := log_two_gt_d9
    linarith
  have hl2' : log 2 < 1 := by
    have := log_two_lt_d9
    linarith
  obtain ⟨s, hs⟩ : ∃ s : ℝ, s = 4 * C + 3 := ⟨_, rfl⟩
  have hs3 : 3 ≤ s := by linarith
  have hlogs : log s ≤ s - 1 := log_le_sub_one_of_pos (by linarith)
  have hK : C * (4 * s - 2) ≤ s * s := by
    have : s * s - C * (4 * s - 2) = 3 * s + 2 * C := by
      rw [hs]
      ring
    linarith
  refine ⟨s * s, by positivity, ?_⟩
  intro n
  induction n with
  | zero =>
    simp only [Nat.cast_zero, zero_add, mul_one]
    have h9 : 9 ≤ s * s := by nlinarith
    have h := mul_le_mul_of_nonneg_right h9 (by linarith : (0 : ℝ) ≤ log 2)
    linarith
  | succ n ih =>
    obtain ⟨x, hx⟩ : ∃ x : ℝ, x = (n : ℝ) := ⟨_, rfl⟩
    have hx0 : 0 ≤ x := by
      rw [hx]
      exact Nat.cast_nonneg n
    have e1 : ((n + 1 : ℕ) : ℝ) = x + 1 := by
      rw [hx]
      push_cast
      ring
    rw [e1]
    rw [← hx] at ih
    have hL2 : log 2 ≤ log (x + 2) :=
      log_le_log (by norm_num) (by linarith)
    have hL : (0.5 : ℝ) < log (x + 2) := by linarith
    have hLL : log (x + 2) ≤ log (x + 1 + 2) :=
      log_le_log (by linarith) (by linarith)
    have hss : 0 < s * s := by positivity
    have hx1 : 0 < x + 1 := by linarith
    have hLpos : 0 < log (x + 2) := by linarith
    have hB : 0 < s * s * (x + 1) * log (x + 2) := by positivity
    have h1 := hstep n
    have h2 : log (y n) ≤ log (s * s * (x + 1) * log (x + 2)) :=
      log_le_log (hpos n) ih
    have h3 : log (s * s * (x + 1) * log (x + 2)) =
        log s + log s + log (x + 1) + log (log (x + 2)) := by
      rw [log_mul (by positivity) hLpos.ne', log_mul hss.ne' hx1.ne',
        log_mul (by linarith) (by linarith)]
    have h4 : log (x + 1) ≤ log (x + 2) :=
      log_le_log hx1 (by linarith)
    have h5 : log (log (x + 2)) ≤ log (x + 2) - 1 :=
      log_le_sub_one_of_pos hLpos
    have h6 := mul_le_mul_of_nonneg_left hL.le (by linarith : (0 : ℝ) ≤ 4 * s - 4)
    have hA : log (s * s * (x + 1) * log (x + 2)) ≤ (4 * s - 2) * log (x + 2) := by
      rw [h3]
      linarith
    have hCB : C * log (y n) ≤ C * ((4 * s - 2) * log (x + 2)) :=
      mul_le_mul_of_nonneg_left (h2.trans hA) hC
    have hCL := mul_le_mul_of_nonneg_right hK hLpos.le
    have h7 : y (n + 1) ≤ s * s * (x + 1 + 1) * log (x + 2) := by linarith
    have h8 : s * s * (x + 1 + 1) * log (x + 2) ≤
        s * s * (x + 1 + 1) * log (x + 1 + 2) :=
      mul_le_mul_of_nonneg_left hLL (by positivity)
    linarith
