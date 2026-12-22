import OMAStatements.S_mo_244271
import Mathlib.Topology.Algebra.Module.Basic

-- Shortening of @xor2k's proper subspace lemma.
theorem OMA.solution : type_of% @OMA.S_mo_244271.main := by
  intro B _ _ E hE
  have h := Set.not_nonempty_iff_eq_empty.mp (mt E.eq_top_of_nonempty_interior' hE)
  exact ⟨h, fun hc => by rw [IsNowhereDense, hc.closure_eq, h]⟩
