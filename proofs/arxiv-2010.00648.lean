import OMAStatements.S_arxiv_2010_00648
open Real

open OMA.S_arxiv_2010_00648

private theorem profile_bound (a b c y : ℝ) (hb : 0 < b) (hc : 0 < c)
    (h : 0 ≤ 1 - a + log (c * b)) :
    y ≤ c * exp (-a + b * y) := by
  have h₀ : b * y ≤ exp (b * y - 1) := by
    linarith [add_one_le_exp (b * y - 1)]
  apply le_of_mul_le_mul_left _ hb
  calc
    b * y ≤ exp (b * y - 1) := h₀
    _ ≤ exp (log (c * b) + (-a + b * y)) := by
      apply exp_le_exp.mpr
      linarith
    _ = b * (c * exp (-a + b * y)) := by
      rw [exp_add, exp_log (mul_pos hc hb)]
      ring

theorem OMA.solution : type_of% @OMA.S_arxiv_2010_00648.main := by
  intro A B K k hA hB hK₁ hK₂ hk₁ hk₂ h₁ h₂ y hy
  have hK : 0 < K := by linarith
  have hk : 0 < k := by linarith
  have hBp : 0 < B := lt_trans (by positivity : 0 < 2 / K) hB
  have h₁' : 0 ≤ 1 - A + log (K / 2 * B) := by
    convert h₁ using 2 <;> ring
  constructor
  · have H := profile_bound A B (K / 2) y hBp (by positivity) h₁'
    convert H using 2 <;> unfold profile <;> ring
  · have h₂' : 0 ≤ 1 - k * A + log (1 * (k * B)) := by simpa using h₂
    have H := profile_bound (k * A) (k * B) 1 y (mul_pos hk hBp) (by norm_num) h₂'
    rw [one_mul] at H
    convert H using 2 <;> unfold profile <;> ring
