import OMAStatements.S_mo_255272
import Mathlib

-- Credit: @pankajarm

theorem OMA.solution : type_of% @OMA.S_mo_255272.main := by
  intro U _ _ _ Q hQ
  have symm : Q.toLinearMap.IsSymmetric := hQ
  have hR := symm.orthogonal_range
  refine ⟨hR, ?_, ?_⟩
  · intro x _
    rw [← hR, Submodule.orthogonal_orthogonal_eq_closure]
    exact Submodule.le_topologicalClosure _ ⟨x, rfl⟩
  · have inj : Set.InjOn Q.toLinearMap (LinearMap.ker Q.toLinearMap)ᗮ :=
      LinearMap.disjoint_ker_iff_injOn.mp (Submodule.orthogonal_disjoint _).symm
    exact fun x y h => Subtype.ext (inj x.property y.property h)
