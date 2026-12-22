import OMAStatements.S_mo_103275

theorem OMA.solution : type_of% @OMA.S_mo_103275.main := by
  intro w hw
  refine ⟨by simp [OMA.S_mo_103275.solution], fun t ht => ?_⟩
  unfold OMA.S_mo_103275.solution
  exact mul_pos (Real.exp_pos _) (intervalIntegral.intervalIntegral_pos_of_pos
    (Continuous.intervalIntegrable (by fun_prop) _ _) (fun _ => Real.exp_pos _) ht)
