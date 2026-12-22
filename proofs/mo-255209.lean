import OMAStatements.S_mo_255209

-- Shortening of the residue-class proof on main at 8501b3fb85.

theorem OMA.solution : type_of% @OMA.S_mo_255209.main := by
  intro p hp h2
  letI := Fact.mk hp
  rw [GaussianInt.prime_iff_mod_four_eq_three_of_nat_prime p]
  have hodd : p % 4 = 1 ∨ p % 4 = 3 := by
    have := Nat.odd_iff.mp (hp.odd_of_ne_two h2)
    omega
  rcases hodd with h | h
  · rw [ZMod.χ₄_nat_one_mod_four h]
    omega
  · rw [ZMod.χ₄_nat_three_mod_four h]
    omega
