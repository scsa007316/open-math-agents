import OMAStatements.S_mo_250714
import Mathlib

open MeasureTheory Metric OMA.S_mo_250714

-- An open neighborhood of a countable dense set can have arbitrarily small
-- volume. Inside the unit ball, any closed cover still contains the whole ball.
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_250714.main) := by
  intro h
  obtain ⟨D, hc, hd⟩ := TopologicalSpace.exists_countable_dense (Fin 1 → ℝ)
  obtain ⟨U, hDU, ho, hu⟩ := D.exists_isOpen_lt_of_lt 1
    (show volume D < 1 by rw [hc.measure_zero volume]; exact zero_lt_one)
  let B := ball (0 : Fin 1 → ℝ) 1
  have hb : IsOpen B := isOpen_ball
  obtain ⟨K, c, hs, hv⟩ := h 1 le_rfl (B ∩ U) (hb.inter ho)
    (isBounded_ball.subset Set.inter_subset_left) 1 one_pos
  have hF : IsClosed (⋃ j, dyadicCube 1 (c j).1 (c j).2) :=
    isClosed_iUnion_of_finite fun j => isClosed_set_pi fun i _ => isClosed_Icc
  have hsub := (hd.open_subset_closure_inter hb).trans
    (closure_minimal ((Set.inter_subset_inter_right B hDU).trans hs) hF)
  have small : volume (B ∩ U) ≤ 1 := (measure_mono Set.inter_subset_right).trans hu.le
  have bad := (measure_mono hsub).trans_lt
    (hv.trans_le (add_le_add small le_rfl))
  unfold B at bad
  norm_num [Real.volume_pi_ball _ (by norm_num : (0 : ℝ) < 1)] at bad
