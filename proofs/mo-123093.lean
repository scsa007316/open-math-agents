import OMAStatements.S_mo_123093

-- Shortening of the translated-diagonal homeomorphism on main at 45a8ef7697.
theorem OMA.solution : type_of% @OMA.S_mo_123093.main := by
  intro E _ _ _ S
  exact ⟨{
    toFun := fun p => (p.1.1, ⟨p.1.2 - p.1.1, p.2⟩)
    invFun := fun q => ⟨(q.1, q.1 + q.2.1), by simpa [add_sub_cancel_left] using q.2.2⟩
    left_inv := fun p => by ext <;> first | rfl | simp
    right_inv := fun q => by ext <;> first | rfl | simp
    continuous_toFun := by fun_prop
    continuous_invFun := by fun_prop
  }⟩
