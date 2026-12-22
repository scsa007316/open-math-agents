import OMAStatements.S_mo_259261
import Mathlib

open CategoryTheory CategoryTheory.Limits in
theorem OMA.solution : type_of% @OMA.S_mo_259261.main := by
  intro C _ T
  constructor
  · intro h
    exact inferInstanceAs (T.free ⋙ T.forget).IsRightAdjoint
  · intro _ h
    have : (T.free ⋙ T.forget).IsRightAdjoint := h
    apply isRightAdjoint_triangle_lift T.free T.adj
    intro X
    simp only [Monad.adj_counit]
    exact ⟨_, _, _, _, Monad.beckAlgebraCoequalizer X⟩
