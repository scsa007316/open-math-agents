import OMAStatements.S_mo_150415
open CategoryTheory HomotopicalAlgebra OMA.S_mo_150415
theorem OMA.solution : type_of% @OMA.S_mo_150415.main := by
  rintro C _ _ _ A B L _ _ h hsat ⟨_, inc, inst⟩
  rw [sup_eq_right.mpr h] at inst
  letI := inst
  apply le_antisymm inc
  intro X Y f hf
  let F := Localization.lift (W B).Q (Localization.inverts (W B).Q (W B)) (W L).Q
  haveI := Localization.inverts (W L).Q (W L) f hf
  exact hsat f ((NatIso.isIso_map_iff (Localization.fac _ _ _) f).mp (F.map_isIso _))
