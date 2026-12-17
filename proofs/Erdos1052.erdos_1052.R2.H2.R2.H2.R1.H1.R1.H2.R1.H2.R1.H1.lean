import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1
import Mathlib
-- Step Erdos1052.erdos_1052.R2.H2.R2.H2.R1.H1.R1.H2.R1.H2.R1.H1: hypothesis H1 of reduction Erdos1052.erdos_1052.R2.H2.R2.H2.R1.H1.R1.H2.R1.H2.R1

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1.H1 := by
  intro a c S ha hc hS u heq
  have hodd : ∀ s ∈ S, Odd s := by
    intro s hs
    refine (hS s hs).1.odd_of_ne_two ?_
    rintro rfl
    exact (hS 2 hs).2 (Dvd.dvd.mul_right (dvd_pow_self 2 ha.ne') c)
  have h1 : 2 ^ S.card ∣ ∏ s ∈ S, (1 + s) := by
    rw [← Finset.prod_const]
    apply Finset.prod_dvd_prod_of_dvd
    intro s hs
    obtain ⟨k, hk⟩ := hodd s hs
    exact ⟨k + 1, by omega⟩
  have h2 : 2 ^ S.card ∣ 2 ^ (a + 1) * (c * ∏ s ∈ S, s) := by
    have h3 : 2 ^ S.card ∣ u * ∏ s ∈ S, (1 + s) := Dvd.dvd.mul_left h1 u
    rw [heq] at h3
    convert h3 using 1
    ring
  have hcop : Nat.Coprime (2 ^ S.card) (c * ∏ s ∈ S, s) :=
    (Nat.Coprime.mul_right (Nat.coprime_two_left.mpr hc) (Nat.Coprime.prod_right fun s hs => Nat.coprime_two_left.mpr (hodd s hs))).pow_left _
  exact (Nat.pow_dvd_pow_iff_le_right (by norm_num)).mp (hcop.dvd_of_dvd_mul_right h2)
