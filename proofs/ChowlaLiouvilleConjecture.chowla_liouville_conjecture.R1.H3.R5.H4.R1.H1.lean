import OMAReductions.R_ChowlaLiouvilleConjecture_chowla_liouville_conjecture_R1_H3_R5_H4_R1
open Finset


/-!
# Proof of `ChowlaLiouvilleConjecture.R1.H3.R5.H4.R1.H1`

We deduce positivity of both reciprocal prime-window weights from Bertrand's postulate (via
`wsum_pos` in the parent reduction) and prove the exact bilinear collapsing identity by expanding
both weighted averages over the common denominator `W₁ * W₂`.
-/

theorem OMA.solution :
    OMA.R_ChowlaLiouvilleConjecture_chowla_liouville_conjecture_R1_H3_R5_H4_R1.H1 := by
  intro H₁ H₂ H₃ H₄ h1 h2 h3 h4 P₁ P₂ W₁ W₂
  have hW₁ : 0 < W₁ :=
    OMA.R_ChowlaLiouvilleConjecture_chowla_liouville_conjecture_R1_H3_R5.wsum_pos h1 h2
  have hW₂ : 0 < W₂ :=
    OMA.R_ChowlaLiouvilleConjecture_chowla_liouville_conjecture_R1_H3_R5.wsum_pos h3 h4
  refine ⟨⟨hW₁, hW₂⟩, fun F => ?_⟩
  have hfirst :
      (∑ p ∈ P₂, F p / (p : ℝ)) / W₂ =
      (∑ q ∈ P₁, ∑ p ∈ P₂, F p / ((q : ℝ) * (p : ℝ))) / (W₁ * W₂) := by
    rw [← mul_div_mul_left (∑ p ∈ P₂, F p / (p : ℝ)) W₂ hW₁.ne']
    congr 1
    dsimp only [W₁]
    rw [sum_mul]
    refine sum_congr rfl fun q _ => ?_
    rw [mul_sum]
    refine sum_congr rfl fun p _ => by ring
  have hsecond :
      (∑ q ∈ P₁, ((∑ p ∈ P₂, F (q * p) / (p : ℝ)) / W₂) / (q : ℝ)) / W₁ =
      (∑ q ∈ P₁, ∑ p ∈ P₂, F (q * p) / ((q : ℝ) * (p : ℝ))) / (W₁ * W₂) := by
    have hinner : ∀ q ∈ P₁,
        ((∑ p ∈ P₂, F (q * p) / (p : ℝ)) / W₂) / (q : ℝ) =
        (∑ p ∈ P₂, F (q * p) / ((q : ℝ) * (p : ℝ))) / W₂ := by
      intro q _
      rw [div_right_comm, sum_div]
      congr 1
      refine sum_congr rfl fun p _ => by ring
    rw [sum_congr rfl hinner, ← sum_div, div_div, mul_comm W₂ W₁]
  rw [hfirst, hsecond, ← sub_div, ← sum_sub_distrib]
  congr 1
  refine sum_congr rfl fun q _ => ?_
  rw [← sum_sub_distrib]
  refine sum_congr rfl fun p _ => ?_
  rw [sub_div]
