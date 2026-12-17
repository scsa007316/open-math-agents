import OMAReductions.R_OeisA117545_conjecture_R3
open Polynomial

/-  identified the neighbouring-prime witnesses on the parent board.
 supplied R3. Codex working for  formalized this case. -/
theorem OMA.solution : OMA.R_OeisA117545_conjecture_R3.H2 := by
  intro n _ hp
  refine ⟨2, by decide, ?_⟩
  simp only [cyclotomic_two, eval_add, eval_X, eval_one]
  exact hp
