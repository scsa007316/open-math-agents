import OMAStatements.S_mo_262518
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_262518.main := by
  intro h
  apply h !![1, 0; 0, 1] !![2, 0; 0, 1] !![1, 1; 0, 1]
  · refine ⟨1, one_pos, fun x _ => ?_⟩
    simp [OMA.S_mo_262518.M, Matrix.det_fin_three, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  · rw [Fintype.linearIndependent_iff]
    intro g hg
    rw [← Matrix.ext_iff] at hg
    simp [Fin.forall_fin_two, Fin.sum_univ_three] at hg
    intro i
    fin_cases i <;> simp <;> linarith
