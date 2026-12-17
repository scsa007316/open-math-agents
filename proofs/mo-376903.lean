import OMAStatements.S_mo_376903
open Real

open OMA.S_mo_376903

theorem OMA.solution : type_of% @OMA.S_mo_376903.main := by
  refine ⟨exp, contDiff_exp, ?_, ?_, ?_⟩
  · intro x
    rw [Real.deriv_exp]
    exact (exp_pos x).ne'
  · rintro ⟨x, hx⟩
    exact (exp_pos x).ne' hx
  · intro ε hε
    refine ⟨fun x => exp x - ε / 2, contDiff_exp.sub contDiff_const, ?_, ?_, ?_, ?_⟩
    · intro x
      have h : deriv (fun x => exp x - ε / 2) x = exp x := by
        simp
      rw [h]
      exact (exp_pos x).ne'
    · refine ⟨ε / 2, by linarith, by linarith, ?_⟩
      intro x
      rw [dist_eq]
      have : exp x - (exp x - ε / 2) = ε / 2 := by ring
      rw [this, abs_of_pos (by linarith)]
    · refine ⟨log (ε / 2), ?_⟩
      simp only
      rw [exp_log (by linarith)]
      ring
    · rintro ⟨e⟩
      have hpos : (0 : ℝ) < ε / 2 := by linarith
      have hz : exp (log (ε / 2)) - ε / 2 = 0 := by
        rw [exp_log hpos]; ring
      obtain ⟨y, hy⟩ := e.symm ⟨log (ε / 2), hz⟩
      exact (exp_pos y).ne' hy
