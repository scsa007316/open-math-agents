import OMAReductions.R_Erdos101_erdos_101_R1_H2_R2_H2_R2_H2_R3_H3_R1
open EuclideanSpace
-- Step Erdos101.erdos_101.R1.H2.R2.H2.R2.H2.R3.H3.R1.H1: hypothesis H1 of reduction Erdos101.erdos_101.R1.H2.R2.H2.R2.H2.R3.H3.R1
open EuclideanGeometry 
open scoped BigOperators Classical
/-! Opus-D () helper lemmas: four-point line counting. -/
theorem OMA.solution : OMA.R_Erdos101_erdos_101_R1_H2_R2_H2_R2_H2_R3_H3_R1.H1 := by
  unfold OMA.R_Erdos101_erdos_101_R1_H2_R2_H2_R2_H2_R3_H3_R1.H1
  intro c S hS
  rw [collinear_iff_exists_forall_eq_smul_vadd]
  refine ⟨single 0 c, single 1 1, fun p hp => ⟨p 1, ?_⟩⟩
  have h := hS p hp
  ext i
  fin_cases i <;> simp [single_apply, h] <;> linarith
