import OMAStatements.S_mo_406386

open OMA.S_mo_406386

theorem OMA.solution : type_of% @OMA.S_mo_406386.main := by
  intro R _ n m f
  simp only [Ideal.Quotient.eq_zero_iff_mem]
  constructor
  · intro h i
    simpa [koszulEntry, Finset.filter_singleton] using h ∅ {i}
  · intro h t s
    refine m.sum_mem fun i _ => ?_
    split
    · exact m.mul_mem_left _ (h i)
    · exact m.zero_mem
