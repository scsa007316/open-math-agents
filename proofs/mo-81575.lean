import OMAStatements.S_mo_81575

theorem OMA.solution : type_of% @OMA.S_mo_81575.main := by
  intro f F γ v P _ hF hFc hP hγ h0 h1 hball hd hint
  have hmem : ∀ t ∈ Set.Icc (0:ℝ) 1, γ t ∈ Metric.ball (0 : ℂ) 1 ∪ {P} := by
    intro t ht
    rcases eq_or_lt_of_le ht.1 with h | h
    · right; rw [← h, h0]; rfl
    rcases eq_or_lt_of_le ht.2 with h' | h'
    · right; rw [h', h1]; rfl
    · left; exact hball t ⟨h, h'⟩
  have hder : ∀ t ∈ Set.Ioo (0:ℝ) 1, HasDerivAt (F ∘ γ) (f (γ t) * v t) t := by
    intro t ht
    simpa [mul_comm] using (hF (γ t) (hball t ht)).scomp t (hd t ht)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le (zero_le_one' ℝ) (hFc.comp hγ hmem) hder hint]
  simp [h0, h1]
