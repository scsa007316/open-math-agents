import OMAStatements.S_mo_371839

theorem OMA.solution : type_of% @OMA.S_mo_371839.main := by
  intro K _ _ _ ⟨n, f, h0, h1⟩
  obtain ⟨_, A, -, -⟩ := h0 ⟨0, by rw [norm_zero]; exact zero_le_one⟩
  obtain ⟨_, B, -, -⟩ := h1 ⟨0, by simp⟩
  have := (A.toLinearEquiv.trans B.toLinearEquiv.symm).finrank_eq
  simp at this
