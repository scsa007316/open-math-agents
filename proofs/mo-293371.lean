import OMAStatements.S_mo_293371
import Mathlib
open Function
open Real

open Filter Topology OMA.S_mo_293371 in
theorem OMA.solution : type_of% @OMA.S_mo_293371.main := by
  have hs2 : sqrt 2 ^ 2 = 2 := sq_sqrt (by norm_num)
  have hs0 : 0 < sqrt 2 := by positivity
  have hsle : sqrt 2 ≤ 3 / 2 := by nlinarith
  have hf : ∀ y, sqrt 2 ≤ y → sqrt 2 ≤ f y := by
    intro y hy
    unfold f
    split_ifs with h
    · exact sqrt_le_sqrt (by linarith)
    · push Not at h
      rw [le_div_iff₀ (by linarith)]
      nlinarith
  have h5 : 2 ≤ sqrt 5 := by
    rw [show (2 : ℝ) = sqrt (2 ^ 2) by rw [sqrt_sq (by norm_num)]]
    exact sqrt_le_sqrt (by norm_num)
  have hx : ∀ n, sqrt 2 ≤ x n := by
    intro n
    induction n with
    | zero =>
      show sqrt 2 ≤ (1 + sqrt 5) / 2
      linarith
    | succ n ih =>
      unfold x at ih ⊢
      rw [iterate_succ_apply']
      exact hf _ ih
  refine ⟨fun n _ => hx n, ?_, ?_⟩
  · have := hx 11
    linarith
  · intro h
    have hev := (tendsto_order.1 h).2 (sqrt 2) hs0
    obtain ⟨n, hn⟩ := hev.exists
    linarith [hx n]
