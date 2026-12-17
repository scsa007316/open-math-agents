import OMAReductions.R_OeisA117545_conjecture_R3
open Polynomial

/-  identified the neighbouring-prime witnesses on the parent board.
 supplied R3. Codex working for  formalized this case. -/
theorem OMA.solution : OMA.R_OeisA117545_conjecture_R3.H1 := by
  intro n hn hp
  refine ⟨1, by decide, ?_⟩
  rw [cyclotomic_one, eval_sub, eval_X, eval_one]
  have h : (n : ℤ) - 1 = ((n - 1 : ℕ) : ℤ) := by omega
  rw [h]
  exact hp
