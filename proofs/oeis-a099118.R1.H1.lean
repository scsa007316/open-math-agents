import OMAReductions.R_oeis_a099118_R1

open OMA.S_oeis_a099118

lemma a099118_kempner_pp_dvd (k p e : ℕ) (hk : k ≠ 0) (hp : Nat.Prime p)
    (hs : kempner k = p ^ e) : p ∣ k := by
  have hpos : 0 < p ^ e := pow_pos hp.pos e
  have hspec : ∀ (inst : DecidablePred (dividesFactorial k)) (H : ∃ m, dividesFactorial k m),
      dividesFactorial k (@Nat.find _ inst H) := fun inst H => @Nat.find_spec _ inst H
  have hmin : ∀ (inst : DecidablePred (dividesFactorial k)) (H : ∃ m, dividesFactorial k m)
      (m : ℕ), m < @Nat.find _ inst H → ¬ dividesFactorial k m :=
    fun inst H m hm => @Nat.find_min _ inst H m hm
  have h1 : dividesFactorial k (kempner k) := by
    rw [kempner, dif_neg hk]
    exact hspec _ _
  rw [hs] at h1
  have h2 : ¬ dividesFactorial k (p ^ e - 1) := by
    have hlt : p ^ e - 1 < kempner k := by
      rw [hs]
      omega
    rw [kempner, dif_neg hk] at hlt
    exact hmin _ _ _ hlt
  by_contra hndvd
  have hcop : Nat.Coprime k (p ^ e) :=
    ((Nat.Prime.coprime_iff_not_dvd hp).2 hndvd).symm.pow_right e
  apply h2
  unfold dividesFactorial at h1 ⊢
  rw [← Nat.mul_factorial_pred hpos.ne'] at h1
  exact hcop.dvd_of_dvd_mul_left h1

theorem OMA.solution : OMA.R_oeis_a099118_R1.H1 := by
  intro k hk hpp heq
  obtain ⟨p, e, hp, _he, hs⟩ := (isPrimePow_nat_iff _).mp hpp
  have h4 := Nat.le_of_dvd Nat.one_pos ((Nat.dvd_add_right (a099118_kempner_pp_dvd k p e (by omega) hp hs.symm)).mp (a099118_kempner_pp_dvd (k + 1) p e (by omega) hp (by rw [← heq]; exact hs.symm)))
  have h5 := hp.one_lt
  omega
