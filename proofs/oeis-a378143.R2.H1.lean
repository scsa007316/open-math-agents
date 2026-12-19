import OMAReductions.R_oeis_a378143_R2

-- Step oeis-a378143.R2.H1: hypothesis H1 of reduction oeis-a378143.R2
-- Divisor witnesses for n = 2 through 13 from https://oeis.org/A185121

private theorem excludeFactor {N : ℕ} (hp : N.Prime) (d : ℕ)
    (hd : 1 < d ∧ d < N ∧ N % d = 0 := by decide +kernel) : False :=
  (Nat.prime_def_lt'.mp hp).2 d hd.1 hd.2.1 (Nat.dvd_of_mod_eq_zero hd.2.2)

theorem OMA.solution : OMA.R_oeis_a378143_R2.H1 := by
  intro n lo hi hp
  interval_cases n
  · left
    exact (by decide : Nat.Prime 17)
  · exact (excludeFactor hp 73).elim
  · exact (excludeFactor hp 17).elim
  · exact (excludeFactor hp 353).elim
  · exact (excludeFactor hp 19841).elim
  · exact (excludeFactor hp 1265011073).elim
  · exact (excludeFactor hp 257).elim
  · exact (excludeFactor hp 10753).elim
  · exact (excludeFactor hp 1514497).elim
  · exact (excludeFactor hp 1856104284667693057).elim
  · exact (excludeFactor hp 106907803649).elim
  · exact (excludeFactor hp 458924033).elim
  · exact (excludeFactor hp 3635898263938497962802538435084289).elim
