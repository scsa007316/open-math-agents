import OMAStatements.S_mo_136995

-- Shortening of @pankajarm's affine degree-zero pullback proof.
theorem OMA.solution : type_of% @OMA.S_mo_136995.main := by
  intro R _ I J E _ _
  exact ⟨LinearMap.baseChangeHom R (R ⧸ I) (R ⧸ J) E,
    fun f s x => LinearMap.baseChange_tmul f s x⟩
