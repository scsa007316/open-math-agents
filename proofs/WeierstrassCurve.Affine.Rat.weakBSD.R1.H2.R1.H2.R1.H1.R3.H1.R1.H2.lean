import OMAReductions.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H2_R1_H2_R1_H1_R3_H1_R1

-- Step WeierstrassCurve.Affine.Rat.weakBSD.R1.H2.R1.H2.R1.H1.R3.H1.R1.H2

theorem OMA.solution :
    OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H2_R1_H2_R1_H1_R3_H1_R1.H2 := by
  intro M d hM p hp hpM
  have hp3 : (p : ℤ) ^ 3 ∣ 1 - d := (pow_dvd_pow_of_dvd (Int.ofNat_dvd.mpr hpM) 3).trans hM
  refine ⟨?_, 1, by simpa using hp3⟩
  intro hpd
  have hp1d : (p : ℤ) ∣ 1 - d := (dvd_pow_self (p : ℤ) (by decide : 3 ≠ 0)).trans hp3
  have hp1 : (p : ℤ) ∣ 1 := by
    simpa using (dvd_add hp1d hpd)
  exact hp.not_dvd_one (Int.ofNat_dvd.mp hp1)
