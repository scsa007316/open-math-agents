import OMAStatements.S_mo_222255

/-! For the identity function, the constant pair (1,1) and the pair (0,2)
produce identical sums of translates. The constant pair stays constant
under every permutation. -/

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_222255.main) := by
  intro h
  obtain ⟨σ, hσ⟩ := h 2 id monotone_id ⟨0, 1, by norm_num⟩ (fun _ => 1) ![0, 2] (by
    funext t
    simp [OMA.S_mo_222255.c, Fin.sum_univ_two] <;> ring)
  simpa using congrFun hσ 0
