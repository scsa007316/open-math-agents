import OMAReductions.R_Erdos101_erdos_101_R3_H2_R1_H2_R1_H2_R1_H3_R1_H3_R2
import Mathlib

/-!
For a fixed slope, each qualifying line is a level set of the intercept function.
Distinct such lines have disjoint four-point intersections with the point set.
The argument follows Erdos101.erdos_101.R1.H1.R2.H2.R3.H4.R3.H4.R3.H1.
-/

open EuclideanGeometry Finset
open scoped EuclideanGeometry Classical

private lemma mem_line_iff_intercept_eq (m : ℝ) {p q : ℝ²} (hpq : p ≠ q)
    (h : p 1 - m * p 0 = q 1 - m * q 0) (r : ℝ²) :
    r ∈ line[ℝ, p, q] ↔ r 1 - m * r 0 = p 1 - m * p 0 := by
  have hq : q 1 = p 1 - m * p 0 + m * q 0 := by linarith
  rw [mem_affineSpan_pair_iff_exists_lineMap_eq]
  constructor
  · rintro ⟨t, rfl⟩
    simp only [AffineMap.lineMap_apply_module, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    rw [hq]
    ring
  · intro hr
    have hr' : r 1 = p 1 - m * p 0 + m * r 0 := by linarith
    have hdx : q 0 - p 0 ≠ 0 := by
      intro hzero
      apply hpq
      ext i
      rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl
      · linarith
      · rw [show p 0 = q 0 by linarith] at h
        linarith
    refine ⟨(r 0 - p 0) / (q 0 - p 0), ?_⟩
    ext i
    simp only [AffineMap.lineMap_apply_module, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl
    · field_simp [hdx]
      ring
    · rw [hq, hr']
      field_simp [hdx]
      ring

private lemma fixed_slope_bound (m : ℝ) (S : Finset ℝ²) (A : Finset (AffineSubspace ℝ ℝ²))
    (hA : ∀ L ∈ A, L ∈ linesWithPointsFor 4 (S : Set ℝ²)) :
    4 * (A.filter (fun L => ∃ p ∈ S, ∃ q ∈ S, p ∈ L ∧ q ∈ L ∧ p ≠ q ∧
      p 1 - m * p 0 = q 1 - m * q 0)).card ≤ S.card := by
  let B := A.filter (fun L => ∃ p ∈ S, ∃ q ∈ S, p ∈ L ∧ q ∈ L ∧ p ≠ q ∧
    p 1 - m * p 0 = q 1 - m * q 0)
  let points (L : AffineSubspace ℝ ℝ²) := S.filter (fun p => p ∈ L)
  have hLevel : ∀ L ∈ B, ∃ c : ℝ, ∀ r : ℝ², r ∈ L ↔ r 1 - m * r 0 = c := by
    intro L hL
    obtain ⟨hLA, p, _, q, _, hp, hq, hpq, h⟩ := mem_filter.1 hL
    obtain ⟨a, _, b, _, _, rfl⟩ := (hA L hLA).1
    rw [← affineSpan_pair_eq_of_mem_of_mem_of_ne hp hq hpq]
    exact ⟨p 1 - m * p 0, mem_line_iff_intercept_eq m hpq h⟩
  have hDisjoint : (B : Set (AffineSubspace ℝ ℝ²)).PairwiseDisjoint points := by
    intro L hL M hM hne
    change Disjoint (points L) (points M)
    rw [disjoint_left]
    intro r hrL hrM
    obtain ⟨c, hc⟩ := hLevel L hL
    obtain ⟨d, hd⟩ := hLevel M hM
    have hcd : c = d :=
      ((hc r).1 (mem_filter.1 hrL).2).symm.trans
        ((hd r).1 (mem_filter.1 hrM).2)
    exact hne (by ext x; rw [hc, hd, hcd])
  have hCard : ∀ L ∈ B, (points L).card = 4 := by
    intro L hL
    have hSet : (points L : Set ℝ²) = (L : Set ℝ²) ∩ (S : Set ℝ²) := by
      ext x
      simp [points, and_comm]
    rw [← Set.ncard_coe_finset, hSet]
    exact (hA L (mem_filter.1 hL).1).2
  have hSubset : B.biUnion points ⊆ S := biUnion_subset.2 fun L _ => filter_subset _ _
  change 4 * B.card ≤ S.card
  calc
    4 * B.card = ∑ L ∈ B, (points L).card := by
      rw [sum_congr rfl hCard]
      simp [Nat.mul_comm]
    _ = (B.biUnion points).card := (card_biUnion hDisjoint).symm
    _ ≤ S.card := card_le_card hSubset

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R3_H2_R1_H2_R1_H2_R1_H3_R1_H3_R2.H1 := by
  intro S A hA
  exact ⟨fixed_slope_bound 2 S A hA, fixed_slope_bound (-2) S A hA⟩
