import OMAStatements.S_mo_297066
open Set

open OMA.S_mo_297066

namespace OMA.P_mo_297066

theorem hU : ({()} : Set Unit) = univ := by
  ext a
  simp

theorem hne : (univ : Set Unit) ≠ ∅ := by
  intro h
  have : () ∈ (univ : Set Unit) := mem_univ _
  rw [h] at this
  exact this

end OMA.P_mo_297066

open OMA.P_mo_297066 in
theorem OMA.solution : type_of% @OMA.S_mo_297066.main := by
  refine ⟨{∅, {univ}}, {{∅}, {univ}}, {{∅, univ}}, ?_, ?_, ?_, ?_⟩
  · simp [faceZeroTwo, faceOneTwo, faceZeroOne, image_insert_eq, image_singleton,
      sUnion_insert, sUnion_singleton, pair_comm]
  · simp [faceZeroTwo, faceTwoTwo, faceOneOne, image_insert_eq, image_singleton,
      sUnion_singleton, hU]
  · simp [faceTwoTwo, faceOneOne, image_insert_eq, image_singleton, hU]
  · rintro ⟨t, h0, h2, h3⟩
    have key : ∀ s ∈ t, faceOneTwo s = faceTwoTwo s := by
      intro s hs
      apply image_congr
      intro e he
      have hx : e ∈ faceZeroThree t := ⟨s, hs, he⟩
      rw [h0] at hx
      simp only [mem_insert_iff, mem_singleton_iff] at hx
      rcases hx with rfl | rfl
      · simp [faceZeroOne, faceOneOne]
      · simp [faceZeroOne, faceOneOne, hU]
    have hyz : ({{∅}, {univ}} : P₃) = {{∅, univ}} := by
      rw [← h2, ← h3]
      exact image_congr key
    have hm : ({∅} : P₂) ∈ ({{∅}, {univ}} : P₃) := mem_insert _ _
    rw [hyz] at hm
    have h1 : (univ : P₁) ∈ ({∅} : P₂) := by
      rw [mem_singleton_iff.mp hm]
      exact mem_insert_of_mem _ rfl
    exact hne (mem_singleton_iff.mp h1)
