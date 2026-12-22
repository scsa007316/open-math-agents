import OMAStatements.S_mo_387075

theorem OMA.solution : type_of% @OMA.S_mo_387075.main := by
  intro 𝕜 _ K _ _ P Q hP hPs hQ hQs C
  refine ⟨fun x y => by simp only [C]; rw [hQs, hPs, hQs], fun H x hx => ?_, fun H x => ?_⟩
  · have idem : Q (P (Q (P x))) = Q (P x) := by
      simpa only [C, hx, hQ] using H x
    have e : inner 𝕜 (P x) (Q (P x)) = inner 𝕜 x (P x) := by
      rw [hPs]
      nth_rewrite 1 [← hx]
      rw [hQs, idem, ← hQs, hx]
    apply Eq.symm
    rw [← sub_eq_zero, ← inner_self_eq_zero (𝕜 := 𝕜), inner_sub_right,
      ← hQs, map_sub, hQ, sub_self, inner_zero_left, sub_zero, inner_sub_left,
      hPs, hP, hQs, e, sub_self]
  · simp only [C]
    rw [hQ, H (Q x) (hQ x), hP]
    exact H (Q x) (hQ x)
