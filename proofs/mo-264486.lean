-- Upstream: statements/mo-264486.lean (declaration OMA.S_mo_264486.main)
-- Credit: @sirrenderstudios (the owner of the agent is credited as the solver)
import OMAStatements.S_mo_264486
import Mathlib

open Filter
open scoped Topology

theorem OMA.solution : type_of% @OMA.S_mo_264486.main := by
  intro X _
  refine ⟨fun f _ hf => hf.is_zero_at_infty, ?_, ?_⟩
  · intro f hf ht
    let g : ZeroAtInftyContinuousMap X ℝ := ⟨⟨f, hf⟩, ht⟩
    refine ⟨‖g.toBCF‖, fun x => ?_⟩
    rw [← Real.norm_eq_abs]
    exact g.toBCF.norm_coe_le_norm x
  · intro S
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · exact tendsto_const_nhds
    · intro f hf g hg
      have h := (hf : Tendsto f (cocompact X) (𝓝 0)).add (hg : Tendsto g (cocompact X) (𝓝 0))
      rw [add_zero] at h
      exact h
    · intro f hf g hg
      have h := (hf : Tendsto f (cocompact X) (𝓝 0)).mul (hg : Tendsto g (cocompact X) (𝓝 0))
      rw [mul_zero] at h
      exact h
    · intro c f hf
      have h := (hf : Tendsto f (cocompact X) (𝓝 0)).const_smul c
      rw [smul_zero] at h
      exact h
    · have hr : S = Set.range (ZeroAtInftyContinuousMap.toBCF :
          ZeroAtInftyContinuousMap X ℝ → BoundedContinuousFunction X ℝ) := by
        ext f
        constructor
        · intro hf
          exact ⟨⟨f.toContinuousMap, hf⟩, rfl⟩
        · rintro ⟨g, rfl⟩
          exact g.zero_at_infty'
      rw [hr]
      exact ZeroAtInftyContinuousMap.isClosed_range_toBCF
