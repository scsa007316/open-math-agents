import OMAStatements.S_mo_224745

open OMA.S_mo_224745

theorem OMA.solution : type_of% @OMA.S_mo_224745.main := by
  intro V _ _ _ ω J halt hJinv hpos
  have hpos_loop :
      ∀ ξ : Loop V, (∃ t, ξ.toFun t ≠ 0) →
        0 < loopForm ω ξ (loopMap J ξ) := by
    intro ξ ⟨t, ht⟩
    have per : Function.Periodic ξ.toFun 1 := ξ.periodic
    have he : ξ.toFun (Int.fract t) = ξ.toFun t := by
      simpa only [Int.fract, mul_one] using per.sub_int_mul_eq (x := t) ⌊t⌋
    unfold loopForm loopMap
    dsimp only
    have hcont : Continuous (fun x => ω (ξ.toFun x) (J (ξ.toFun x))) :=
      ω.continuous₂.comp (ξ.continuous_toFun.prodMk (J.continuous.comp ξ.continuous_toFun))
    have hnonneg : ∀ x ∈ Set.Ioc (0 : ℝ) 1, 0 ≤ ω (ξ.toFun x) (J (ξ.toFun x)) := by
      intro x _
      by_cases hx : ξ.toFun x = 0
      · simp [hx]
      · exact le_of_lt (hpos _ hx)
    exact intervalIntegral.integral_pos (by norm_num : (0 : ℝ) < 1)
      hcont.continuousOn hnonneg ⟨Int.fract t,
        ⟨Int.fract_nonneg t, (Int.fract_lt_one t).le⟩, hpos _ (by rw [he]; exact ht)⟩
  refine ⟨?_, ?_, ?_, hpos_loop, ?_⟩
  · intro t₀
    obtain ⟨v₀, hv₀⟩ := exists_ne (0 : V)
    let ξ : Loop V := {
      toFun := fun t => (Real.sin (Real.pi * (t - t₀))) ^ 2 • v₀
      continuous_toFun := by fun_prop
      periodic := fun t => by
        have h1 : Real.pi * (t + 1 - t₀) = Real.pi * (t - t₀) + Real.pi := by ring
        rw [h1, Real.sin_add_pi, neg_sq]
    }
    refine ⟨ξ, ⟨t₀ + 1 / 2, ?_⟩, ?_⟩
    · simp only [ξ]
      have h1 : Real.pi * (t₀ + 1 / 2 - t₀) = Real.pi / 2 := by ring
      rw [h1, Real.sin_pi_div_two]
      simpa using hv₀
    · intro η
      unfold evalPullback
      simp [ξ]
  · intro ξ
    unfold loopForm
    simp [halt]
  · intro ξ η
    unfold loopForm loopMap
    simp [hJinv]
  · intro ξ hξ
    exact ⟨loopMap J ξ, ne_of_gt (hpos_loop ξ hξ)⟩
