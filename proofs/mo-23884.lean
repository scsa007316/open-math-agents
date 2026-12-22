import OMAStatements.S_mo_23884

theorem OMA.solution : type_of% @OMA.S_mo_23884.main := by
  intro P L _ _ W F hF
  dsimp only
  refine ⟨fun x y hxy => sInf_le_sInf ?_, fun x => sInf_le ⟨x, .refl, rfl⟩,
    fun G hG hW hGF x => le_sInf ?_⟩
  · rintro z ⟨w, hw, rfl⟩
    exact ⟨w, hxy.trans hw, rfl⟩
  · rintro z ⟨y, hy, rfl⟩
    refine le_trans ?_ (hGF y)
    induction hy with
    | refl => exact le_rfl
    | tail _ hs ih => exact ih.trans (Or.elim hs (fun h => hG h) (fun h => (hW _ _ h).ge))
