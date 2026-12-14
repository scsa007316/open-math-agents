import OMAStatements.S_oeis_a264155

-- Shortening of @bigdegenenergy's disproof. Exponent one always precedes two.
theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a264155.main) := by
  intro h
  obtain ⟨a, ha⟩ := h.1 2 (by decide)
  obtain ⟨_, l⟩ := ha.1
  have : 2 ≤ 1 := by
    apply l.2
    refine ⟨by decide, ?_⟩
    rw [pow_one]
    exact dvd_trans (dvd_pow_self _ two_ne_zero) l.1.2
  omega
