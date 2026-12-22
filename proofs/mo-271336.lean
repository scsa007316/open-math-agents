import OMAStatements.S_mo_271336

-- Shortening of the basis-vector argument on upstream main at 8501b3fb85.
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_271336.main) := by
  rintro ⟨n, hn, A, skew, ell⟩
  let z : Fin n := ⟨0, by omega⟩
  let e : Fin n → ℝ := fun i => if i = z then 1 else 0
  have he : e ≠ 0 := by
    intro h
    have := congrFun h z
    simp [e] at this
  apply he
  apply (ell e he e he).1
  funext k
  simp only [Pi.zero_apply, mul_zero, Finset.sum_const_zero]
  apply Finset.sum_eq_zero
  intro p _
  have d : A k p z z = 0 := by linarith [skew k p z z]
  simp [e, d]
