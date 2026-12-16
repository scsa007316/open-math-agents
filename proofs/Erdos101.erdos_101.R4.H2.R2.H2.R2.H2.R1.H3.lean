import OMAReductions.R_Erdos101_erdos_101_R4_H2_R2_H2_R2_H2_R1

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R4_H2_R2_H2_R2_H2_R1.H3 := by
  intro F P Q hF hF3 hP hQ hP2 hQ2 hPF hQF
  obtain ⟨R, hR⟩ := hPF
  have hR0 : R ≠ 0 := by
    rintro rfl
    exact hF (by simp [hR])
  have hP0 : P ≠ 0 := hP.ne_zero
  have hdegF : F.totalDegree = P.totalDegree + R.totalDegree := by
    rw [hR, MvPolynomial.totalDegree_mul_of_isDomain hP0 hR0]
  refine ⟨by omega, ?_⟩
  by_contra hPQ
  obtain ⟨R', hR'⟩ := hQF
  rcases (UniqueFactorizationMonoid.irreducible_iff_prime.mp hP).dvd_or_dvd ⟨R, hR'.symm.trans hR⟩ with h | ⟨R'', hR''⟩
  · exact hPQ h
  · have hR''0 : R'' ≠ 0 := by
      rintro rfl
      exact hF (by simp [hR', hR''])
    have hdeg2 : F.totalDegree = Q.totalDegree + (P.totalDegree + R''.totalDegree) := by
      rw [hR', hR'', MvPolynomial.totalDegree_mul_of_isDomain hQ.ne_zero (mul_ne_zero hP0 hR''0),
        MvPolynomial.totalDegree_mul_of_isDomain hP0 hR''0]
    omega
