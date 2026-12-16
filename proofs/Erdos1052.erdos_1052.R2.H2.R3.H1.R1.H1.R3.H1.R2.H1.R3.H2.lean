import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R1_H1_R3_H1_R2_H1_R3

/-! Proof of Erdos1052.erdos_1052.R2.H2.R3.H1.R1.H1.R3.H1.R2.H1.R3.H2: largest-prime divisibility and strict squarefree abundancy bound. -/

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R1_H1_R3_H1_R2_H1_R3.H2 := by
  intro c a S hc ha hcard hS hbal
  set b := 2 ^ a * c
  set u := ∏ p ∈ b.primeFactors, (1 + p ^ b.factorization p)
  have hcpos : 0 < c := by obtain ⟨k, rfl⟩ := hc; omega
  have hbpos : 0 < b := Nat.mul_pos (pow_pos (by norm_num) a) hcpos
  have hne : S.Nonempty := Finset.card_pos.mp (by omega)
  have hbu : b < u := by
    rw [← OMA.R_Erdos1052_erdos_1052_R2.prod_primeFactors_pow_self hbpos.ne']
    refine Finset.prod_lt_prod_of_nonempty
      (fun p hp => pow_pos (Nat.prime_of_mem_primeFactors hp).pos _)
      (fun p _ => by omega)
      ⟨2, Nat.mem_primeFactors.mpr ⟨Nat.prime_two, dvd_mul_of_dvd_left (dvd_pow_self 2 (by omega)) c, hbpos.ne'⟩⟩
  have hlt : b * ∏ p ∈ S, (1 + p) < b * (2 * ∏ p ∈ S, p) := by
    calc b * ∏ p ∈ S, (1 + p)
        < u * ∏ p ∈ S, (1 + p) := Nat.mul_lt_mul_of_pos_right hbu (Finset.prod_pos fun _ _ => by omega)
      _ = (2 * b) * ∏ p ∈ S, p := hbal
      _ = b * (2 * ∏ p ∈ S, p) := by ring
  exact ⟨⟨S.max' hne, Finset.max'_mem S hne, fun p hp => Finset.le_max' S p hp,
    OMA.R_Erdos1052_erdos_1052_R2.max_dvd_denominator hne (fun p hp =>
      ⟨(hS p hp).1, fun h2 => (hS p hp).2 (h2 ▸ dvd_mul_of_dvd_left (dvd_pow_self 2 (by omega)) c)⟩) hbal⟩,
    Nat.lt_of_mul_lt_mul_left hlt⟩
