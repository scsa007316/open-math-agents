import OMAStatements.S_mo_396775
open Real

-- Problem: mo-396775

theorem OMA.solution : type_of% @OMA.S_mo_396775.main := by
  intro x y hx hy
  rcases le_total x y with h | h
  · rw [min_eq_left h, max_eq_right h,
      abs_of_nonpos (sub_nonpos.2 (log_le_log hx h)), neg_neg, exp_sub,
      exp_log hx, exp_log hy]
  · rw [min_eq_right h, max_eq_left h,
      abs_of_nonneg (sub_nonneg.2 (log_le_log hy h)), neg_sub, exp_sub,
      exp_log hx, exp_log hy]
