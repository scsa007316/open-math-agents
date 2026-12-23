import OMAStatements.S_mo_178134

theorem OMA.solution : type_of% @OMA.S_mo_178134.main := by
  intro n r hn hr ⟨m, hm⟩
  have hr0 : (r : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hr_pos : 0 < r := by omega
  obtain ⟨p, hp, hnp1, hnp2⟩ := Nat.bertrand (n / 2) (by omega)
  have hp_le_n : p ≤ n := le_trans hnp2 (by omega)
  have hp_mem : p ∈ Finset.Icc 1 n := Finset.mem_Icc.mpr ⟨hp.one_lt.le, hp_le_n⟩
  have hp_not_dvd : ∀ k ∈ (Finset.Icc 1 n).erase p, ¬ p ∣ k := by
    intro k hk hpk
    rw [Finset.mem_erase, Finset.mem_Icc] at hk
    obtain ⟨hkp, hk1, hkn⟩ := hk
    obtain ⟨c, rfl⟩ := hpk
    have hc1 : c ≠ 1 := by rintro rfl; exact hkp (mul_one p)
    have hc0 : c ≠ 0 := by rintro rfl; omega
    have hc2 : 2 ≤ c := by omega
    have h2p : n < p * 2 := by omega
    nlinarith
  let S := (Finset.Icc 1 n).erase p
  let D : ℕ := ∏ k ∈ S, k
  have hp_ndvd_D : ¬ p ∣ D := by
    intro h
    rw [hp.prime.dvd_finsetProd_iff] at h
    obtain ⟨k, hk, hpk⟩ := h
    exact hp_not_dvd k hk hpk
  have hrpow_pow : ∀ k : ℕ, ((k : ℝ) ^ ((1 : ℝ) / r)) ^ r = (k : ℝ) := by
    intro k
    rw [← Real.rpow_mul_natCast (Nat.cast_nonneg k)]
    rw [one_div_mul_cancel hr0, Real.rpow_one]
  have h_int_rpow : ∀ k : ℕ, IsIntegral ℤ ((k : ℝ) ^ ((1 : ℝ) / r)) := by
    intro k
    refine IsIntegral.of_pow hr_pos ?_
    rw [hrpow_pow k]
    simpa using isIntegral_algebraMap (R := ℤ) (A := ℝ) (x := (k : ℤ))
  have h_sum_split :
      ∑ k ∈ Finset.Icc 1 n, 1 / (k : ℝ) ^ ((1 : ℝ) / r) =
        1 / (p : ℝ) ^ ((1 : ℝ) / r) + ∑ k ∈ S, 1 / (k : ℝ) ^ ((1 : ℝ) / r) := by
    rw [← Finset.add_sum_erase _ _ hp_mem]
  have h_eq :
      (D : ℝ) / (p : ℝ) ^ ((1 : ℝ) / r) =
        (D : ℝ) * (m : ℝ) - ∑ k ∈ S, (D : ℝ) / (k : ℝ) ^ ((1 : ℝ) / r) := by
    have hmul := congrArg ((D : ℝ) * ·) hm
    rw [h_sum_split, mul_add, Finset.mul_sum] at hmul
    simp only [mul_one_div] at hmul
    linarith
  have h_int_rhs :
      IsIntegral ℤ ((D : ℝ) * (m : ℝ) - ∑ k ∈ S, (D : ℝ) / (k : ℝ) ^ ((1 : ℝ) / r)) := by
    refine IsIntegral.sub ?_ (IsIntegral.sum _ fun k hk => ?_)
    · simpa using isIntegral_algebraMap (R := ℤ) (A := ℝ) (x := (D : ℤ) * m)
    · have hk_dvd : k ∣ D := Finset.dvd_prod_of_mem _ hk
      obtain ⟨c, hc⟩ := hk_dvd
      have hk_pos : (0 : ℝ) < (k : ℝ) := by
        have hk1 := (Finset.mem_Icc.mp (Finset.mem_erase.mp hk).2).1
        exact Nat.cast_pos.mpr hk1
      have hkr_pos : (k : ℝ) ^ ((1 : ℝ) / r) ≠ 0 := (Real.rpow_pos_of_pos hk_pos _).ne'
      have h_eq_term :
          (D : ℝ) / (k : ℝ) ^ ((1 : ℝ) / r) =
            (c : ℝ) * ((k : ℝ) ^ ((1 : ℝ) / r)) ^ (r - 1) := by
        rw [div_eq_iff hkr_pos, mul_assoc, ← pow_succ, Nat.sub_add_cancel hr_pos, hrpow_pow]
        exact_mod_cast hc.trans (mul_comm k c)
      rw [h_eq_term]
      have hc_int : IsIntegral ℤ (c : ℝ) := by
        simpa using isIntegral_algebraMap (R := ℤ) (A := ℝ) (x := (c : ℤ))
      exact hc_int.mul ((h_int_rpow k).pow (r - 1))
  rw [← h_eq] at h_int_rhs
  have h_int_pow := h_int_rhs.pow r
  have h_pow_eq :
      ((D : ℝ) / (p : ℝ) ^ ((1 : ℝ) / r)) ^ r =
        (((D ^ r : ℚ) / (p : ℚ) : ℚ) : ℝ) := by
    rw [div_pow, hrpow_pow p]
    push_cast
    rfl
  rw [h_pow_eq] at h_int_pow
  change IsIntegral ℤ (algebraMap ℚ ℝ ((D ^ r : ℚ) / (p : ℚ))) at h_int_pow
  have h_int_rat : IsIntegral ℤ ((D ^ r : ℚ) / (p : ℚ)) :=
    (isIntegral_algebraMap_iff (RingHom.injective (algebraMap ℚ ℝ))).mp h_int_pow
  let _ : IsIntegrallyClosed ℤ := GCDMonoid.toIsIntegrallyClosed
  obtain ⟨z, hz⟩ := IsIntegrallyClosed.isIntegral_iff.mp h_int_rat
  have hz' : (z : ℚ) = (D ^ r : ℚ) / (p : ℚ) := by simpa using hz
  rw [eq_div_iff (Nat.cast_ne_zero.mpr hp.ne_zero), mul_comm] at hz'
  have hz_int : (p : ℤ) * z = ↑(D ^ r) := by exact_mod_cast hz'
  exact hp_ndvd_D (hp.dvd_of_dvd_pow (Int.natCast_dvd_natCast.mp ⟨z, hz_int.symm⟩))
