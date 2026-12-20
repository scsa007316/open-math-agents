import OMAStatements.S_mo_57440
import Mathlib
open Finset

/-!
Lower bound: a set with fewer than q elements misses some row r (among the first
coordinates) and some column c (among the second ones), so (r, c) is not dominated.
Upper bound: the diagonal has q elements and dominates every pair.
-/

theorem OMA.solution : type_of% @OMA.S_mo_57440.main := by
  intro q
  constructor
  · intro S hS
    by_contra hlt
    rw [not_le] at hlt
    obtain ⟨r, -, hr⟩ := exists_mem_notMem_of_card_lt_card
      (s := S.image Prod.fst) (t := univ)
      (by rw [card_univ, Fintype.card_fin]; exact lt_of_le_of_lt card_image_le hlt)
    obtain ⟨c, -, hc⟩ := exists_mem_notMem_of_card_lt_card
      (s := S.image Prod.snd) (t := univ)
      (by rw [card_univ, Fintype.card_fin]; exact lt_of_le_of_lt card_image_le hlt)
    obtain ⟨y, hy, hxy⟩ := hS (r, c)
    rcases hxy with h | h
    · exact hr (mem_image.2 ⟨y, hy, h.symm⟩)
    · exact hc (mem_image.2 ⟨y, hy, h.symm⟩)
  · refine ⟨univ.image (fun i : Fin q => (i, i)), ?_,
      fun x => ⟨(x.1, x.1), mem_image.2 ⟨x.1, mem_univ _, rfl⟩, Or.inl rfl⟩⟩
    rw [card_image_of_injective _ (fun a b h => congrArg Prod.fst h), card_univ,
      Fintype.card_fin]
