import OMAStatements.S_mo_272830
open Real

open scoped ContDiff Manifold

theorem OMA.solution : type_of% @OMA.S_mo_272830.main := by
  intro n M _ _ _ _ _ _
  refine ⟨⟨fun f => ⟨fun x => exp (f.val x), ?_, ?_⟩,
      fun g => ⟨fun x => log (g.val x), ?_⟩, ?_, ?_⟩, ?_, ?_, ?_⟩
  · exact contDiff_exp.contMDiff.comp f.2
  · intro x; exact exp_pos _
  · intro x
    exact ((contDiffAt_log.mpr (g.2.2 x).ne').contMDiffAt).comp x (g.2.1 x)
  · intro f; ext x; exact log_exp _
  · intro g; ext x; exact exp_log (g.2.2 x)
  · intro f x; rfl
  · intro c hc
    exact contDiff_exp.contMDiff.comp hc
  · intro c hc p
    exact ((contDiffAt_log.mpr ((c p.1).2.2 p.2).ne').contMDiffAt).comp p (hc p)
