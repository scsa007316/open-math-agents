import OMAStatements.S_mo_72143

open Matrix

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_72143.main) := by
  intro h
  obtain ⟨F, hF⟩ := h 2
  have e (b : ℂ) : !![0, 1; 1, b]⁻¹ *ᵥ ![0, 1] = ![1, 0] := by
    ext i; fin_cases i <;> simp [inv_def, adjugate_fin_two, det_fin_two]
  have t (b : ℂ) := hF !![0, 1; 1, b] 2 ![0, 1] (by simp [det_fin_two])
  have h0 := t 0 (by norm_num [one_fin_two, det_fin_two])
  have h1 := t 1 (by norm_num [one_fin_two, det_fin_two])
  rw [e] at h0 h1
  have := congrFun (h0.trans h1.symm) 0
  norm_num [one_fin_two, inv_def, adjugate_fin_two, det_fin_two, mulVec, dotProduct, Fin.sum_univ_two] at this
