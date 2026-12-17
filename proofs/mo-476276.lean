import OMAStatements.S_mo_476276
import Mathlib
open Function
open Finset

theorem OMA.solution : type_of% @OMA.S_mo_476276.main := by
  intro r k l hl
  constructor
  · intro n B hB hT
    have hdisj : ((univ : Finset (Fin r)) : Set (Fin r)).PairwiseDisjoint
        (fun i => (B i).powersetCard l) := by
      intro i _ j _ hij
      rw [onFun, disjoint_left]
      intro T h1 h2
      rw [mem_powersetCard] at h1 h2
      exact hij (hT T h1.2 i j h1.1 h2.1)
    have hsub : (univ : Finset (Fin r)).biUnion (fun i => (B i).powersetCard l)
        ⊆ (univ : Finset (Fin n)).powersetCard l := by
      intro T hT'
      rw [mem_biUnion] at hT'
      obtain ⟨i, _, hi⟩ := hT'
      rw [mem_powersetCard] at hi ⊢
      exact ⟨subset_univ _, hi.2⟩
    have := card_le_card hsub
    rw [card_biUnion hdisj, card_powersetCard] at this
    simpa [card_powersetCard, hB] using this
  · refine ⟨fun i => (univ : Finset (Fin k)).map
      ⟨fun j => finProdFinEquiv (i, j), fun a b h => by simpa using h⟩, ?_, ?_⟩
    · intro i
      simp
    · intro T hT i j hi hj
      have hne : T.Nonempty := by
        rw [← card_pos, hT]; exact hl
      obtain ⟨x, hx⟩ := hne
      have h1 := hi hx
      have h2 := hj hx
      simp only [mem_map, mem_univ, true_and] at h1 h2
      obtain ⟨a, ha⟩ := h1
      obtain ⟨b, hb⟩ := h2
      have := finProdFinEquiv.injective (ha.trans hb.symm)
      exact (Prod.mk.inj this).1
