import OMAStatements.S_mo_116023

-- Shortening of the modular generator proof on upstream main at 8501b3fb85.
open ModularGroup

theorem OMA.solution : type_of% @OMA.S_mo_116023.main := by
  intro r ρ h g
  have s : ρ S = 1 := h S (isOfFinOrder_iff_pow_eq_one.mpr ⟨4, by decide, by
    ext i j; fin_cases i <;> fin_cases j <;> decide⟩)
  have t : ρ (S * T) = 1 := h (S * T) (isOfFinOrder_iff_pow_eq_one.mpr ⟨6, by decide, by
    ext i j; fin_cases i <;> fin_cases j <;> decide⟩)
  rw [map_mul, s, one_mul] at t
  suffices ht : ⊤ ≤ ρ.ker from ht (Subgroup.mem_top g)
  rw [← SpecialLinearGroup.SL2Z_generators, Subgroup.closure_le]
  intro x hx
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
  rcases hx with rfl | rfl
  · exact s
  · exact t
