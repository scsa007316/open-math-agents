import OMAStatements.S_mo_172606

-- Shortening of the properness argument on main at 45a8ef7697.
theorem OMA.solution : type_of% @OMA.S_mo_172606.main := by
  intro G φ _ hc hφ _ hf K hk sub
  have e : G ∩ φ ⁻¹' K = closure G ∩ φ ⁻¹' K := by
    refine Set.Subset.antisymm (Set.inter_subset_inter_left _ subset_closure) ?_
    rintro z ⟨hz, h⟩
    refine ⟨?_, h⟩
    by_contra hn
    have lt : ‖φ z‖ < 1 := by
      simpa [Metric.mem_ball] using sub (show φ z ∈ K from h)
    exact lt.ne (hf z ⟨hz, fun hi => hn (interior_subset hi)⟩)
  rw [e]
  exact hc.of_isClosed_subset (hφ.preimage_isClosed_of_isClosed isClosed_closure hk.isClosed)
    Set.inter_subset_left
