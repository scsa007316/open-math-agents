import OMAReductions.R_Erdos101_erdos_101_R1_H2_R2_H2_R2_H2_R3_H3_R3
open MvPolynomial

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R1_H2_R2_H2_R2_H2_R3_H3_R3.H2 := by
  intro F
  rw [totalDegree]
  apply Finset.sup_le
  intro m hm
  rw [mem_support_iff, coeff_pderiv] at hm
  have hmem : m + Finsupp.single 1 1 ∈ F.support := by
    rw [mem_support_iff]
    intro h0
    apply hm
    simp [h0]
  have hle := le_totalDegree hmem
  refine le_trans ?_ hle
  simp [Finsupp.sum_add_index']
