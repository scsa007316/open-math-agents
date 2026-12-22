import OMAStatements.S_mo_263248

open OMA.S_mo_263248

/-!
Shortening of the calculation on main at 8501b3fb85.
The value at discriminant 8 is a unit for every prime.
-/
private lemma lval_eight : LValNegOne 8 = -1 := by
  have h8_mod : (8 % 4 = 1) = False := by decide
  have h8_div : ((8 / 4) % 4 = 3) = False := by decide
  have h8_one : (8 / 8 : ℕ) = 1 := rfl
  simp only [LValNegOne, quadChar, h8_mod, h8_div, h8_one, ↓reduceIte, jacobiSym.one_right,
    Finset.sum_range_succ, Finset.sum_range_zero]
  norm_num

theorem OMA.solution : type_of% @OMA.S_mo_263248.main := by
  intro p hp _
  refine ⟨8, ⟨by decide, Or.inr ⟨by decide, ?_, Or.inl (by decide)⟩⟩, ?_⟩
  · exact (Nat.prime_iff.mp (by decide : Nat.Prime 2)).squarefree
  · rw [lval_eight, Rat.num_neg_eq_neg_num, Rat.num_one, dvd_neg,
      Rat.den_neg_eq_den, Rat.den_one]
    exact ⟨fun h => hp.not_dvd_one (Int.natCast_dvd_natCast.mp h), hp.not_dvd_one⟩
