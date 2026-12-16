import OMAStatements.S_mo_354580

open OMA.S_mo_354580

theorem OMA.solution : type_of% @OMA.S_mo_354580.main := by
  intro V _ _ σ hσ v
  have hσσ : ∀ x, σ (σ x) = x := fun x => by
    simpa using LinearMap.congr_fun hσ x
  refine ⟨((1/2:ℂ) • (v + σ v), (1/2:ℂ) • (v - σ v)), ⟨?_, ?_, ?_⟩, ?_⟩
  · simp only [map_smul, map_add, hσσ]
    module
  · simp only [map_smul, map_sub, hσσ]
    module
  · module
  · rintro ⟨a, b⟩ ⟨ha, hb, rfl⟩
    simp only at ha hb
    simp only [map_add, ha, hb]
    ext <;> (
      simp only
      module)
