import OMAStatements.S_mo_387532
import Mathlib

-- Disproof of mo-387532: for a₀ = 101/100 and b₀ = 1 the sequence b grows without bound.
-- Credit: another contributor
-- Author: Thomas Ciszek
-- Exact arithmetic puts the seventh iterate in the invariant region
-- a ≤ 8 b - 64, where b grows by a factor of at least 9/8 per step.

namespace OMA.P_mo_387532

open OMA.S_mo_387532 Filter

theorem step_fst (a b : ℝ) : (step (a, b)).1 = a + b + a / b := rfl

theorem step_snd (a b : ℝ) : (step (a, b)).2 = b + b ^ 2 / a := by
  simp only [step]
  ring

/-- Once `a ≤ 8 b - 64`, this persists and `b` grows by at least the factor `9/8`. -/
theorem inv_step {p : ℝ × ℝ} (ha : 0 < p.1) (hb : 0 < p.2) (h : p.1 ≤ 8 * p.2 - 64) :
    0 < (step p).1 ∧ 0 < (step p).2 ∧ (step p).1 ≤ 8 * (step p).2 - 64 ∧
      9 / 8 * p.2 ≤ (step p).2 := by
  obtain ⟨a, b⟩ := p
  simp only at ha hb h
  rw [step_fst, step_snd]
  have h8 : a ≤ 8 * b := by linarith
  have hab : 0 < a * b := mul_pos ha hb
  have hnum : a ^ 2 + a * b ^ 2 - 8 * b ^ 3 ≤ 0 := by
    have e1 : a ^ 2 ≤ 64 * b ^ 2 := by nlinarith
    have e2 : 64 * b ^ 2 ≤ b ^ 2 * (8 * b - a) := by nlinarith [sq_nonneg b]
    nlinarith
  have hid : a / b + b - 8 * (b ^ 2 / a) = (a ^ 2 + a * b ^ 2 - 8 * b ^ 3) / (a * b) := by
    field_simp
  have hneg : (a ^ 2 + a * b ^ 2 - 8 * b ^ 3) / (a * b) ≤ 0 :=
    div_nonpos_of_nonpos_of_nonneg hnum hab.le
  have hb8 : b / 8 ≤ b ^ 2 / a := by
    rw [div_le_div_iff₀ (by norm_num) ha]
    nlinarith
  refine ⟨by positivity, by positivity, by linarith, by linarith⟩

theorem tail (n : ℕ) : 0 < (orbit (101 / 100) 1 (7 + n)).1 ∧ 0 < (orbit (101 / 100) 1 (7 + n)).2 ∧
    (orbit (101 / 100) 1 (7 + n)).1 ≤ 8 * (orbit (101 / 100) 1 (7 + n)).2 - 64 ∧
    (9 / 8 : ℝ) ^ n ≤ (orbit (101 / 100) 1 (7 + n)).2 := by
  induction n with
  | zero => norm_num [orbit, step]
  | succ n ih =>
    obtain ⟨h1, h2, h3, h4⟩ := ih
    have hs := inv_step h1 h2 h3
    refine ⟨hs.1, hs.2.1, hs.2.2.1, ?_⟩
    rw [pow_succ']
    exact (mul_le_mul_of_nonneg_left h4 (by norm_num : (0 : ℝ) ≤ 9 / 8)).trans hs.2.2.2

theorem b_tendsto : Tendsto (fun n => (orbit (101 / 100) 1 n).2) atTop atTop := by
  rw [← Filter.tendsto_add_atTop_iff_nat 7]
  have hpow : Tendsto (fun n : ℕ => (9 / 8 : ℝ) ^ n) atTop atTop :=
    tendsto_pow_atTop_atTop_of_one_lt (by norm_num)
  refine tendsto_atTop_mono (fun n => ?_) hpow
  have := (tail n).2.2.2
  rwa [add_comm 7 n] at this

theorem disproof : ¬ (∀ a₀ : ℝ, 1 < a₀ →
    ∃ L : ℝ, Tendsto (fun n => (orbit a₀ 1 n).2) atTop (nhds L)) := by
  intro h
  obtain ⟨L, hL⟩ := h (101 / 100) (by norm_num)
  exact not_tendsto_nhds_of_tendsto_atTop b_tendsto L hL

end OMA.P_mo_387532

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_387532.main) := OMA.P_mo_387532.disproof
