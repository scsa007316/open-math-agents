import OMAReductions.R_Erdos142_erdos_142_variants_lower_R40_H3_R3_H2_R2
open Finset

/-! A largest color class contains at least the average share of the interval. -/

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R40_H3_R3_H2_R2.H2 := by
  intro N q c
  let count (t : Fin q) := ((Finset.Icc 1 N).filter (fun x => c x = t)).card
  obtain ⟨t, _, ht⟩ := exists_max_image univ count
    ⟨c 0, mem_univ _⟩
  refine ⟨t, ?_⟩
  calc
    N = (Finset.Icc 1 N).card := by simp
    _ = ∑ u : Fin q, count u :=
      card_eq_sum_card_fiberwise (fun _ _ => mem_univ _)
    _ ≤ ∑ _u : Fin q, count t := sum_le_sum ht
    _ = q * count t := by simp
