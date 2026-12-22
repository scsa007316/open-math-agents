import OMAStatements.S_mo_290112

-- Shortening of the fiber argument on upstream main at 8501b3fb85.
theorem OMA.solution : type_of% @OMA.S_mo_290112.main := by
  intro K _ H _ μ v h ⟨x, hx⟩ e
  simp only [Set.ext_iff, Set.mem_preimage, Set.mem_singleton_iff, Set.mem_setOf_eq] at e
  have a := (e x).2 hx
  have b := (e (x * x)).2 (by rw [map_mul, toAdd_mul]; exact add_pos hx hx)
  rw [map_mul, a] at b
  have := (e 1).1 (by simp [mul_eq_left.mp b])
  simp at this
