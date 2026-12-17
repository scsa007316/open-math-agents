import OMAReductions.R_Erdos101_erdos_101_R19_H2_R3_H2_R2_H1_R1
open Finset

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R19_H2_R3_H2_R2_H1_R1.H2 := by
  classical
  intro G d hne hcard
  by_contra hcon
  push_neg at hcon
  set L := G.image Prod.fst
  set R := G.image Prod.snd
  have hsub : G ⊆ L ×ˢ R := by
    intro p hp
    exact mem_product.mpr ⟨mem_image_of_mem _ hp, mem_image_of_mem _ hp⟩
  have h1 : G.card ≤ L.card * R.card := by
    rw [← card_product]; exact card_le_card hsub
  have hL : L.card * (d + 1) ≤ G.card := by
    rw [card_eq_sum_card_fiberwise (f := Prod.fst) (t := L)
      (fun p hp => mem_image_of_mem _ hp)]
    rw [card_eq_sum_ones, sum_mul]
    apply sum_le_sum
    intro x hx
    obtain ⟨p, hp, rfl⟩ := mem_image.mp hx
    have := (hcon p hp).1
    omega
  have hR : R.card * (d + 1) ≤ G.card := by
    rw [card_eq_sum_card_fiberwise (f := Prod.snd) (t := R)
      (fun p hp => mem_image_of_mem _ hp)]
    rw [card_eq_sum_ones, sum_mul]
    apply sum_le_sum
    intro x hx
    obtain ⟨p, hp, rfl⟩ := mem_image.mp hx
    have := (hcon p hp).2
    omega
  have hpos : 0 < G.card := card_pos.mpr hne
  have h2 : G.card * (d + 1) ^ 2 ≤ G.card * G.card := by
    calc G.card * (d + 1) ^ 2 ≤ (L.card * R.card) * (d + 1) ^ 2 :=
          Nat.mul_le_mul_right _ h1
      _ = (L.card * (d + 1)) * (R.card * (d + 1)) := by ring
      _ ≤ G.card * G.card := Nat.mul_le_mul hL hR
  have h3 : (d + 1) ^ 2 ≤ G.card := Nat.le_of_mul_le_mul_left h2 hpos
  nlinarith
