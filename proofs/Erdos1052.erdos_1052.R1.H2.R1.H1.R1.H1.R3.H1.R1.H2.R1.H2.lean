import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R3_H1_R1_H2_R1

private lemma two_mem_primeFactors_of_isUnitaryPerfect {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) :
    2 ∈ n.primeFactors := by
  have hpos : 0 < n := hn.2
  have hprod := OMA.R_Erdos1052_erdos_1052_R1.prod_eq_two_mul hn
  by_contra h2
  have hndvd : ¬ 2 ∣ n := fun hd => h2 (Nat.mem_primeFactors.mpr ⟨Nat.prime_two, hd, hpos.ne'⟩)
  have hev : ∀ p ∈ n.primeFactors, 2 ∣ 1 + p ^ n.factorization p := by
    intro p hp
    have hpp := Nat.prime_of_mem_primeFactors hp
    rw [add_comm, ← even_iff_two_dvd]
    exact ((hpp.odd_of_ne_two fun heq => h2 (heq ▸ hp)).pow).add_one
  have hdvd : 2 ^ n.primeFactors.card ∣ 2 * n := by
    rw [← hprod, ← Finset.prod_const]
    exact Finset.prod_dvd_prod_of_dvd _ _ hev
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hle := (padicValNat_dvd_iff_le (by omega : 2 * n ≠ 0)).mp hdvd
  rw [padicValNat.mul (by norm_num) hpos.ne', padicValNat_self, padicValNat.eq_zero_of_not_dvd hndvd] at hle
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp (by omega : n.primeFactors.card ≤ 1) with hc0 | hc1
  · rw [Finset.card_eq_zero.mp hc0, Finset.prod_empty] at hprod; omega
  · obtain ⟨p, hp⟩ := Finset.card_eq_one.mp hc1
    have hself := OMA.R_Erdos1052_erdos_1052_R1.prod_primeFactors_pow_self hpos.ne'
    rw [hp, Finset.prod_singleton] at hprod hself
    have hpmem : p ∈ n.primeFactors := by simp [hp]
    have hpp := Nat.prime_of_mem_primeFactors hpmem
    have hfac : 1 ≤ n.factorization p :=
      (hpp.dvd_iff_one_le_factorization hpos.ne').mp (Nat.dvd_of_mem_primeFactors hpmem)
    have hpow : 2 ≤ p ^ n.factorization p :=
      hpp.two_le.trans ((pow_one p).symm.le.trans (Nat.pow_le_pow_right hpp.pos hfac))
    omega

private lemma fermat_and_balance {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) :
    1 + 2 ^ padicValNat 2 n ∣ n / 2 ^ padicValNat 2 n ∧
    padicValNat 2 n + 1 = ∑ p ∈ n.primeFactors.erase 2, padicValNat 2 (1 + p ^ n.factorization p) ∧
    (∀ q ∈ n.primeFactors.erase 2, ∀ r : ℕ, r.Prime → r ≠ 2 →
      r ∣ 1 + q ^ n.factorization q → r ∈ n.primeFactors.erase 2 ∧ r ≠ q) := by
  have hpos : 0 < n := hn.2
  have hprod := OMA.R_Erdos1052_erdos_1052_R1.prod_eq_two_mul hn
  have h2mem := two_mem_primeFactors_of_isUnitaryPerfect hn
  have hfac2 : n.factorization 2 = padicValNat 2 n := Nat.factorization_def n Nat.prime_two
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hvpos : 1 ≤ padicValNat 2 n := by
    rw [← hfac2]
    exact (Nat.prime_two.dvd_iff_one_le_factorization hpos.ne').mp (Nat.dvd_of_mem_primeFactors h2mem)
  have hsplit : (1 + 2 ^ padicValNat 2 n) *
      ∏ p ∈ n.primeFactors.erase 2, (1 + p ^ n.factorization p) = 2 * n := by
    rw [← hfac2, Finset.mul_prod_erase n.primeFactors (fun p => 1 + p ^ n.factorization p) h2mem, hprod]
  have hndvd_ferm : ¬ 2 ∣ 1 + 2 ^ padicValNat 2 n := by
    intro hd; have : 2 ∣ 1 := (Nat.dvd_add_left (dvd_pow_self 2 (by omega))).mp hd; omega
  refine ⟨?_, ?_, ?_⟩
  · have hdvd2n : 1 + 2 ^ padicValNat 2 n ∣ 2 * n := ⟨_, hsplit.symm⟩
    rw [← show 2 ^ (padicValNat 2 n + 1) * (n / 2 ^ padicValNat 2 n) = 2 * n by
      rw [pow_succ', mul_assoc, Nat.mul_div_cancel' pow_padicValNat_dvd]] at hdvd2n
    exact Nat.Coprime.dvd_of_dvd_mul_left ((Nat.prime_two.coprime_iff_not_dvd.mpr hndvd_ferm).symm.pow_right _) hdvd2n
  · have hv := congrArg (fun m : ℕ => m.factorization 2) hprod
    rw [Nat.factorization_prod (fun _ _ => by positivity), Finsupp.finsetSum_apply,
      Nat.factorization_mul (by norm_num) hpos.ne', Finsupp.add_apply,
      Nat.prime_two.factorization_self,
      ← Finset.add_sum_erase n.primeFactors (fun p => (1 + p ^ n.factorization p).factorization 2) h2mem] at hv
    have hodd2 : (1 + 2 ^ n.factorization 2).factorization 2 = 0 := by
      rw [hfac2]; exact Nat.factorization_eq_zero_of_not_dvd hndvd_ferm
    rw [hodd2, zero_add, hfac2] at hv
    have hsum_eq : ∑ p ∈ n.primeFactors.erase 2, (1 + p ^ n.factorization p).factorization 2 =
        ∑ p ∈ n.primeFactors.erase 2, padicValNat 2 (1 + p ^ n.factorization p) :=
      Finset.sum_congr rfl fun p _ => Nat.factorization_def _ Nat.prime_two
    omega
  · intro q hq r hr hr2 hrdvd
    have hdvd2n : 1 + q ^ n.factorization q ∣ 2 * n := by
      rw [← hprod]; exact Finset.dvd_prod_of_mem _ (Finset.mem_of_mem_erase hq)
    have hrn : r ∣ n := by
      rcases (Nat.Prime.dvd_mul hr).mp (hrdvd.trans hdvd2n) with h | h
      · exact absurd ((Nat.prime_dvd_prime_iff_eq hr Nat.prime_two).mp h) hr2
      · exact h
    have hrneq : r ≠ q := by
      intro heq; subst heq
      have hfacq : 1 ≤ n.factorization r := (hr.dvd_iff_one_le_factorization hpos.ne').mp hrn
      exact hr.not_dvd_one ((Nat.dvd_add_left (dvd_pow_self r (by omega))).mp hrdvd)
    exact ⟨Finset.mem_erase.mpr ⟨hr2, Nat.mem_primeFactors.mpr ⟨hr, hrn, hpos.ne'⟩⟩, hrneq⟩

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R3_H1_R1_H2_R1.H2 := by
  intro n hn
  intros
  have h := fermat_and_balance hn; exact ⟨h.1, h.2.1⟩
