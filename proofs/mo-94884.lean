import OMAStatements.S_mo_94884

-- Shortening of @bigdegenenergy's proof using the real scalar action on ℂ.
theorem OMA.solution : type_of% @OMA.S_mo_94884.main := by
  intro U x z f hU hf
  obtain ⟨φ, hs, -, hc, -, hx⟩ := exists_contDiff_tsupport_subset (n := 1) hU
  refine ⟨fun y => f y + φ y • (z - f x), hf.add (hc.smul (contDiff_const (c := z - f x))), ?_, ?_⟩
  · intro y hy
    have h : φ y = 0 := Classical.byContradiction fun e => hs (subset_tsupport φ e) hy
    simp [h]
  · simp [hx]
