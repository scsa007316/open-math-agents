import OMAStatements.S_mo_146311

open OMA.S_mo_146311

theorem OMA.solution : type_of% @OMA.S_mo_146311.main := by
  intro g hg
  constructor
  · intro s c x y
    -- The two cross terms cancel after summation.
    let a := s * sympForm g y c
    let b := s * sympForm g x c
    calc
      _ = sympForm g x y + a * sympForm g x c - b * sympForm g y c := by
        unfold sympForm
        rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib,
          ← Finset.sum_sub_distrib]
        apply Finset.sum_congr rfl
        intro i _
        unfold dehnTwistAction a b
        ring
      _ = _ := by unfold a b; ring
  · have h : (fun _ : Fin (2 * g) => (0 : ℤ)) ≠ fun _ => 1 :=
      fun e => zero_ne_one (congrFun e ⟨0, by omega⟩)
    refine ⟨_, _, h, fun twists => ?_⟩
    induction twists with
    | nil => exact h
    | cons a l ih =>
      obtain ⟨s, c⟩ := a
      have hz : dehnTwistAction g s c (fun _ => 0) = fun _ => 0 := by
        ext
        simp [dehnTwistAction, sympForm]
      rwa [applyTwists, hz]
