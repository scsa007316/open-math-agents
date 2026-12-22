import OMAStatements.S_mo_444436
open CategoryTheory Opposite OMA.S_mo_444436
theorem OMA.solution : type_of% @OMA.S_mo_444436.main := by
  rintro M _ points E _ X A B D f g ⟨hz, hl⟩
  refine ⟨fun U a => congrArg (fun t : A ⟶ D => t.app (op U.obj) a) hz, ?_⟩
  · intro U b hb x
    obtain ⟨V,h,he,hx,ha⟩ := hl U.obj b hb x
    have hv : E V.hom := by
      rw [← Over.w h]
      exact E.comp_mem _ _ he U.property
    exact ⟨⟨V,hv⟩, ⟨h⟩, he,hx,ha⟩
