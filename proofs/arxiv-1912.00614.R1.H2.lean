import OMAReductions.R_arxiv_1912_00614_R1
import Mathlib
open Finset

open OMA.S_arxiv_1912_00614

theorem OMA.solution : OMA.R_arxiv_1912_00614_R1.H2 := by
  intro m k C hC
  show ∃ T : Finset (Fin m),
      IsKWiseIntersecting k (C.filter fun S ↦ Disjoint S T) ∧
      ∀ i ∈ Tᶜ, ∃ j ∈ Tᶜ, i ≠ j ∧ ∀ S ∈ C.filter (fun S ↦ Disjoint S T), i ∈ S ∨ j ∈ S
  classical
  have hne : (univ.filter fun T : Finset (Fin m) =>
      IsKWiseIntersecting k (C.filter fun S ↦ Disjoint S T)).Nonempty := by
    refine ⟨∅, mem_filter.2 ⟨mem_univ _, ?_⟩⟩
    rw [filter_true_of_mem (fun S _ => disjoint_empty_right S)]
    exact hC
  obtain ⟨T, hT, hmax⟩ := exists_max_image
    (univ.filter fun T : Finset (Fin m) =>
      IsKWiseIntersecting k (C.filter fun S ↦ Disjoint S T)) card hne
  have hTk : IsKWiseIntersecting k (C.filter fun S ↦ Disjoint S T) := (mem_filter.1 hT).2
  refine ⟨T, hTk, ?_⟩
  intro i hi
  have hiT : i ∉ T := mem_compl.1 hi
  have hins : C.filter (fun S ↦ Disjoint S (insert i T)) =
      (C.filter fun S ↦ Disjoint S T).filter (fun S ↦ i ∉ S) := by
    ext S
    simp only [mem_filter, disjoint_insert_right]
    tauto
  have hnot : ¬ IsKWiseIntersecting k
      ((C.filter fun S ↦ Disjoint S T).filter (fun S ↦ i ∉ S)) := by
    intro h
    rw [← hins] at h
    have h2 := hmax (insert i T) (mem_filter.2 ⟨mem_univ _, h⟩)
    rw [card_insert_of_notMem hiT] at h2
    omega
  have hC'ne : ((C.filter fun S ↦ Disjoint S T).filter (fun S ↦ i ∉ S)).Nonempty := by
    by_contra hemp
    apply hTk.2.2
    refine ⟨i, fun S hS => ?_⟩
    by_contra hiS
    exact hemp ⟨S, mem_filter.2 ⟨hS, hiS⟩⟩
  have hkw : ∀ F : Fin k → Finset (Fin m),
      (∀ j, F j ∈ (C.filter fun S ↦ Disjoint S T).filter (fun S ↦ i ∉ S)) →
      ∃ e : Fin m, ∀ j, e ∈ F j :=
    fun F hF => hTk.2.1 F fun j => (mem_filter.1 (hF j)).1
  have hcommon : ∃ e : Fin m,
      ∀ S ∈ (C.filter fun S ↦ Disjoint S T).filter (fun S ↦ i ∉ S), e ∈ S := by
    by_contra h
    exact hnot ⟨hC'ne, hkw, h⟩
  obtain ⟨e, he⟩ := hcommon
  obtain ⟨S0, hS0⟩ := hC'ne
  have heS0 := he S0 hS0
  have hS0' := mem_filter.1 hS0
  have hS0C := mem_filter.1 hS0'.1
  refine ⟨e, ?_, ?_, ?_⟩
  · rw [mem_compl]
    exact disjoint_left.1 hS0C.2 heS0
  · intro hie
    rw [hie] at hS0'
    exact hS0'.2 heS0
  · intro S hS
    by_cases hiS : i ∈ S
    · exact Or.inl hiS
    · exact Or.inr (he S (mem_filter.2 ⟨hS, hiS⟩))
