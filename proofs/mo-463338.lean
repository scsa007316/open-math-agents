import OMAStatements.S_mo_463338

open Set MeasureTheory

theorem OMA.solution : type_of% @OMA.S_mo_463338.main := by
  intro n d hnd v
  let W := Submodule.span ℝ (Set.range v)
  have hW : W ≠ ⊤ := by
    intro h
    have hle := finrank_le_of_span_eq_top h
    simp at hle
    omega
  let S : Set (Fin d → ℝ) := {x | ‖x‖ ≤ 1 ∧
      ∃ c : Fin n → ℝ, (∀ i, 0 ≤ c i) ∧ x = ∑ i, c i • v i}
  have hsub : S ⊆ W := by
    rintro x ⟨_,c,_,rfl⟩
    exact W.sum_mem fun i _ => W.smul_mem _ (Submodule.subset_span (Set.mem_range_self _))
  have hnull : volume S = 0 := measure_mono_null hsub (Measure.addHaar_submodule volume W hW)
  exact ⟨volume.interior_eq_empty_of_null hnull, hnull⟩
