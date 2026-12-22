import OMAStatements.S_mo_290429

/-!
Shortening of the Frobenius proof on upstream main at 8501b3fb85.
Reducedness can be tested at the single exponent p^n when n is positive.
-/
theorem OMA.solution : type_of% @OMA.S_mo_290429.main := by
  intro p _ R _ _
  have hp := (Fact.out : p.Prime)
  constructor
  · intro n P hP
    ext x
    simp only [Ideal.mem_comap, iterateFrobenius_def]
    exact hP.pow_mem_iff_mem _ (Nat.pow_pos hp.pos)
  · intro n hn
    simp only [injective_iff_map_eq_zero,
      isReduced_iff_pow_one_lt (p ^ n) (one_lt_pow₀ hp.one_lt hn.ne'),
      iterateFrobenius_def]
