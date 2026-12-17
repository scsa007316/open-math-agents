import OMAReductions.R_mo_496898_R1
open Finset

-- Step mo-496898.R1.H2: hypothesis H2 of reduction mo-496898.R1
-- H2 := ∀ p : ℕ, p.Prime → ∃ c : Fin p, ∀ n : ℕ, (n+2).factorial % p ≠ c.val

/-- The counting argument below was posted by  in step note #1058250. -/
theorem OMA.solution : OMA.R_mo_496898_R1.H2 := by
  intro p hp
  let residue (n : ℕ) := (n + 2).factorial % p
  let early := (range (p - 2)).image residue
  have early_bound : early.card ≤ p - 2 :=
    card_range (p - 2) ▸ card_image_le
  have hcard : (insert 0 early).card < (range p).card := by
    rw [card_range]
    have := card_insert_le 0 early
    have := hp.two_le
    omega
  obtain ⟨c, hc, omitted⟩ := exists_mem_notMem_of_card_lt_card hcard
  refine ⟨⟨c, mem_range.mp hc⟩, ?_⟩
  intro n h
  apply omitted
  change residue n = c at h
  rw [← h]
  by_cases hn : n + 2 < p
  · apply mem_insert_of_mem
    exact mem_image.mpr ⟨n, mem_range.mpr (by omega), rfl⟩
  · have hd := Nat.dvd_factorial hp.pos (show p ≤ n + 2 by omega)
    simp [residue, Nat.mod_eq_zero_of_dvd hd]

