import OMAStatements.S_mo_508555

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_508555.main) := by
  classical
  rintro ⟨Q, _, _, _, H, hi, h⟩
  obtain ⟨t, ht, _⟩ := AddSubgroup.index_eq_two_iff_exists_notMem_and.mp hi
  let F : Finset Q := {0, 1, t}
  obtain ⟨x, y, hxy⟩ := h F
  have row (a : Q) (ha : a ∈ F) : (a + x) * t ∈ H := by
    have e : (a + x) * (t + y) - (a + x) * (0 + y) ∈ H := by
      rw [sub_eq_add_neg, AddSubgroup.add_mem_iff_of_index_two hi, H.neg_mem_iff]
      exact iff_of_false (hxy a ha t (by simp [F])) (hxy a ha 0 (by simp [F]))
    simpa [← mul_sub] using e
  exact ht (by simpa [← sub_mul] using H.sub_mem (row 1 (by simp [F])) (row 0 (by simp [F])))
