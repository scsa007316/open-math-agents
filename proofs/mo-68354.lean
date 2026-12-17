import OMAStatements.S_mo_68354
open Real

theorem OMA.solution : type_of% @OMA.S_mo_68354.main := by
  intro x y z
  constructor
  · rintro ⟨a, b, ha, hb, rfl, rfl, rfl⟩
    exact ⟨sq_nonneg _, mul_nonneg ha hb, sq_nonneg _, by ring⟩
  · rintro ⟨hx, hy, hz, h⟩
    refine ⟨√x, √z, sqrt_nonneg _, sqrt_nonneg _, sq_sqrt hx, ?_,
      sq_sqrt hz⟩
    rw [← sqrt_mul hx, ← h, sqrt_sq hy]
