import OMAStatements.S_mo_278216

-- Shortening of @pankajarm's proof. The ideal argument adapts
-- Mathlib's Module.FaithfullyFlat.of_comap_surjective to maximal ideals.
theorem OMA.solution : type_of% @OMA.S_mo_278216.main := by
  intro A B _ _ _ _ hmax M N _ _ _ _ f g hfg
  haveI : Module.FaithfullyFlat A B := by
    refine ⟨fun m hm ↦ ?_⟩
    obtain ⟨p, hp, h⟩ := hmax m hm
    rw [Ideal.smul_top_eq_map, ← h]
    exact (Submodule.restrictScalars_eq_top_iff _ _ _).ne.mpr
      fun top ↦ hp.ne_top <| top_le_iff.mp <| top ▸ Ideal.map_comap_le
  rw [← sub_eq_zero, Module.FaithfullyFlat.zero_iff_lTensor_zero A B,
    LinearMap.lTensor_sub, hfg]
  exact sub_self (g.lTensor B)
