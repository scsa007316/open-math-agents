import OMAReductions.R_oeis_a326410_R1
open Finset

theorem OMA.solution : OMA.R_oeis_a326410_R1.H3 := by
  intro n hn v hinj hpos hsmall hadj
  unfold OMA.S_oeis_a326410.a
  rw [if_neg hn]
  congr 1
  have hset : ((range (4 * n + 10)).filter
      (fun m => 1 ≤ m ∧ m.Prime ∧ OMA.S_oeis_a326410.adj m n)) =
      (univ.filter fun i => (v i).Prime).image v := by
    ext m
    simp only [mem_filter, mem_range, mem_image, mem_univ, true_and]
    constructor
    · rintro ⟨-, -, hp, ha⟩
      obtain ⟨i, rfl⟩ := (hadj m).1 ha
      exact ⟨i, hp, rfl⟩
    · rintro ⟨i, hp, rfl⟩
      exact ⟨hsmall i, hpos i, hp, (hadj (v i)).2 ⟨i, rfl⟩⟩
  rw [hset, card_image_of_injective _ hinj]
