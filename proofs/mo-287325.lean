import OMAStatements.S_mo_287325
open Function
open Finset

open OMA.S_mo_287325

theorem OMA.solution : type_of% @OMA.S_mo_287325.main := by
  intro n hn
  rw [eq_empty_iff_forall_notMem]
  intro f hf
  simp only [outputs, mem_filter, mem_univ, true_and] at hf
  have hU : (univ : Finset (Fin n → Bool)).card = 2 ^ n := by
    simp [card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
  have hpos : 2 ≤ 2 ^ n := by
    calc 2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ n := Nat.pow_le_pow_right (by norm_num) (by omega)
  obtain ⟨x0, hx0⟩ : ∃ x0, x0 ∉ models f := by
    by_contra hcon
    push_neg at hcon
    have : models f = univ := eq_univ_iff_forall.mpr hcon
    rw [this, hU] at hf
    omega
  have hx0' := hx0
  simp only [models, mem_filter, mem_univ, true_and, not_forall,
    not_exists, not_and] at hx0'
  obtain ⟨c, hc, hcx⟩ := hx0'
  obtain ⟨j, -, hj⟩ : ∃ j, j ∈ (univ : Finset (Fin n)) ∧ j ∉ c.val.image Prod.fst := by
    apply exists_mem_notMem_of_card_lt_card
    have h1 := card_image_le (s := c.val) (f := Prod.fst)
    have h2 := c.property
    simp only [card_univ, Fintype.card_fin]
    omega
  set x1 : Fin n → Bool := update x0 j (!x0 j) with hx1def
  have hne : x1 ≠ x0 := by
    intro h
    have := congrFun h j
    simp [x1] at this
  have hx1 : x1 ∉ models f := by
    simp only [models, mem_filter, mem_univ, true_and, not_forall]
    refine ⟨c, hc, ?_⟩
    rintro ⟨l, hl, hl2⟩
    have hlj : l.1 ≠ j := by
      intro h
      apply hj
      exact mem_image.mpr ⟨l, hl, h⟩
    have : x1 l.1 = x0 l.1 := by
      simp [x1, update_of_ne hlj]
    exact hcx l hl (this ▸ hl2)
  have hsub : models f ⊆ (univ.erase x0).erase x1 := by
    intro y hy
    simp only [mem_erase, mem_univ, and_true]
    exact ⟨fun h => hx1 (h ▸ hy), fun h => hx0 (h ▸ hy)⟩
  have hc1 := card_le_card hsub
  rw [card_erase_of_mem (by simp [hne]), card_erase_of_mem (mem_univ _),
    hU] at hc1
  omega
