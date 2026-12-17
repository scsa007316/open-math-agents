import OMAReductions.R_Erdos101_erdos_101_R7_H2_R4_H2_R2_H2_R1
open Finset

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R7_H2_R4_H2_R2_H2_R1.H1 := by
  classical
  intro U B D T hB hD hT
  set S := B ×ˢ D with hS
  set P := (T ×ˢ T).filter (fun z => z.1.2 = z.2.2) with hP
  have h1 : T.card = ∑ s ∈ S, (T.filter (fun t => t.2 = s)).card :=
    card_eq_sum_card_fiberwise hT
  have hPS : ∀ z ∈ P, z.1.2 ∈ S := by
    intro z hz
    rw [hP, mem_filter, mem_product] at hz
    exact hT _ hz.1.1
  have h2 : P.card = ∑ s ∈ S, (T.filter (fun t => t.2 = s)).card ^ 2 := by
    rw [card_eq_sum_card_fiberwise hPS]
    refine sum_congr rfl (fun s _ => ?_)
    rw [sq, ← card_product]
    congr 1
    ext z
    simp only [hP, mem_filter, mem_product]
    constructor
    · rintro ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩
      exact ⟨⟨h1, h4⟩, h2, h3 ▸ h4⟩
    · rintro ⟨⟨h1, h4⟩, h2, h5⟩
      exact ⟨⟨⟨h1, h2⟩, h4.trans h5.symm⟩, h4⟩
  have h3 := sq_sum_le_card_mul_sum_sq (s := S)
    (f := fun s => (T.filter (fun t => t.2 = s)).card)
  have hSc : S.card ≤ U.card ^ 2 := by
    rw [hS, card_product, sq]
    exact Nat.mul_le_mul (card_le_card hB) (card_le_card hD)
  have key : T.card ^ 2 ≤ U.card ^ 2 * P.card := by
    rw [h1, h2]
    exact h3.trans (Nat.mul_le_mul_right _ hSc)
  exact_mod_cast key
