import OMAReductions.R_Erdos699_erdos_699_R2

theorem OMA.solution : OMA.R_Erdos699_erdos_699_R2.H1 := by
  intro n i j hi1 hi2 hij hjn
  have hj_le_n : j ≤ n := by omega
  have hmul : n.choose j * j.choose i = n.choose i * (n - i).choose (j - i) :=
    Nat.choose_mul hij.le
  have hg_ne1 : Nat.gcd (n.choose i) (n.choose j) ≠ 1 := by
    intro hg1
    have hle : n.choose i ≤ j.choose i := Nat.le_of_dvd (Nat.choose_pos hij.le) (Nat.Coprime.dvd_of_dvd_mul_left hg1 ⟨(n - i).choose (j - i), hmul⟩)
    have hlt : j.choose i < n.choose i := by
      rcases (by omega : i = 1 ∨ i = 2) with rfl | rfl
      · simp only [Nat.choose_one_right]; omega
      · simp only [Nat.choose_two_right]
        have hj1 : j - 1 + 1 = j := by omega
        have hn1 : n - 1 + 1 = n := by omega
        have hjn2 : 2 * j ≤ n := by omega
        have h1 : j * (j - 1) + 2 ≤ n * (n - 1) := by nlinarith
        omega
    omega
  obtain ⟨p, hp, hpdvd⟩ := Nat.exists_prime_and_dvd hg_ne1
  exact ⟨p, hp, le_trans hi2 hp.two_le, hpdvd⟩
