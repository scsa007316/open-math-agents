import OMAStatements.S_arxiv_2502_09072
import Mathlib
open Finset

theorem OMA.solution : type_of% @OMA.S_arxiv_2502_09072.main := by
  intro n r s E _hE u v _hu _hv hrefine
  have h1 : E.filter (fun e => u e.1 < u e.2) =
      E.filter (fun e => v e.1 < v e.2) ∪ E.filter (fun e => v e.1 = v e.2 ∧ u e.1 < u e.2) := by
    rw [← filter_or]
    refine filter_congr (fun e _ => ?_)
    constructor
    · intro hu
      rcases lt_trichotomy (v e.1) (v e.2) with h | h | h
      · exact Or.inl h
      · exact Or.inr ⟨h, hu⟩
      · exact absurd (hrefine _ _ h) (lt_asymm hu)
    · rintro (hv | ⟨_, hu⟩)
      · exact hrefine _ _ hv
      · exact hu
  have hdisj : Disjoint (E.filter (fun e => v e.1 < v e.2))
      (E.filter (fun e => v e.1 = v e.2 ∧ u e.1 < u e.2)) := by
    rw [disjoint_filter]
    intro e _ h1 h2
    exact (ne_of_lt h1) h2.1
  rw [h1, card_union_of_disjoint hdisj]
  congr 1
  rw [card_eq_sum_card_fiberwise (f := fun e => v e.1) (t := univ)
    (fun _ _ => mem_univ _)]
  refine sum_congr rfl (fun c _ => ?_)
  rw [filter_filter]
  congr 1
  refine filter_congr (fun e _ => ?_)
  constructor
  · rintro ⟨⟨h1, h2⟩, h3⟩
    exact ⟨h3, h1 ▸ h3, h2⟩
  · rintro ⟨h1, h2, h3⟩
    exact ⟨⟨h1.trans h2.symm, h3⟩, h1⟩

