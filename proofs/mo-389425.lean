import OMAStatements.S_mo_389425

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_389425.main) := by
  intro h
  obtain ⟨n, f, g, hfg⟩ := h (fun p => if p.1 = p.2 then (1 : ℝ) else 0)
  -- Restrict the diagonal to a square larger than the proposed factorization.
  let A : Matrix (Fin (n+1)) (Fin n) ℝ := Matrix.of fun i k => f k i
  let B : Matrix (Fin n) (Fin (n+1)) ℝ := Matrix.of fun k j => g k j
  have e : A * B = 1 := by
    ext i j
    simpa only [Matrix.mul_apply, A, B, Matrix.of_apply, Matrix.one_apply, Fin.val_inj]
      using (hfg i j).symm
  have bound := (Matrix.rank_mul_le_left A B).trans A.rank_le_card_width
  rw [e, Matrix.rank_one, Fintype.card_fin, Fintype.card_fin] at bound
  omega
