import OMAReductions.R_Erdos1204_erdos_1204_variants_A_lower_R1
import Mathlib.NumberTheory.Harmonic.Bounds
import Mathlib.RingTheory.Radical.NatInt

/-! Group the harmonic sum by radical. For radical d put D = d^z. Each n in
the group gives a distinct divisor b = dD/n of D with φ(b) = (D/n)φ(d).
The identity summing φ over the divisors of D bounds the group's contribution. -/
namespace OMA.SieveDenominator
open Finset UniqueFactorizationMonoid

lemma fiber (z d : ℕ) (hz : 1 ≤ z) (hd : Squarefree d) :
    ∑ n ∈ (Icc 1 z).filter (fun n => radical n = d), (n : ℝ)⁻¹ ≤ (d.totient : ℝ)⁻¹ := by
  classical
  let D := d ^ z
  let S := (Icc 1 z).filter fun n => radical n = d
  let b := fun n => D / n * d
  have hD : D ≠ 0 := pow_ne_zero _ hd.ne_zero
  have hd0 := Nat.pos_of_ne_zero hd.ne_zero
  have facts (n : ℕ) (hn : n ∈ S) :
      b n ∈ D.divisors ∧ (b n).totient * n = D * d.totient := by
    obtain ⟨hI,hr⟩ := mem_filter.1 hn
    obtain ⟨hLo, hHi⟩ := mem_Icc.1 hI
    have hnd : n ∣ D := by
      calc n ∣ radical n ^ n := Nat.dvd_radical_pow_self (by omega)
           _ ∣ D := by rw [hr]; exact pow_dvd_pow d hHi
    have hmul := Nat.div_mul_cancel hnd
    have hdn : d ∣ n := hr ▸ radical_dvd_self
    have hb : b n ∣ D := by
      rw [← hmul]
      exact Nat.mul_dvd_mul_left _ hdn
    have hbp : (b n).primeFactors = d.primeFactors := by
      exact Subset.antisymm (by simpa only [D, Nat.primeFactors_pow d (show z ≠ 0 by omega)] using Nat.primeFactors_mono hb hD)
        (Nat.primeFactors_mono (dvd_mul_left d (D/n)) (fun e => hD (by simpa [e] using hb)))
    have ht : (b n).totient = D / n * d.totient := by
      rw [Nat.totient_eq_div_primeFactors_mul (b n), hbp, Nat.prod_primeFactors_of_squarefree hd,
        Nat.totient_eq_div_primeFactors_mul d, Nat.prod_primeFactors_of_squarefree hd,
        Nat.div_self hd0, one_mul]
      simp only [b, Nat.mul_div_cancel _ hd0]
    exact ⟨Nat.mem_divisors.2 ⟨hb,hD⟩, by rw [ht, Nat.mul_right_comm,hmul]⟩
  have inj : Set.InjOn b (S : Set ℕ) := by
    intro i hi j hj he
    have hi' := (facts i hi).2
    rw [he] at hi'
    exact Nat.eq_of_mul_eq_mul_left (Nat.totient_pos.2 (Nat.pos_of_mem_divisors (facts j hj).1))
      (hi'.trans (facts j hj).2.symm)
  have sub : S.image b ⊆ D.divisors := image_subset_iff.2 fun n hn => (facts n hn).1
  have bound : ∑ n ∈ S, (b n).totient ≤ D := calc
    _ = ∑ m ∈ S.image b, m.totient := (sum_image inj).symm
    _ ≤ ∑ m ∈ D.divisors, m.totient := sum_le_sum_of_subset sub
    _ = D := Nat.sum_totient D
  have hDR : 0 < (D : ℝ) := mod_cast Nat.pos_of_ne_zero hD
  have hFR : 0 < (d.totient : ℝ) := mod_cast Nat.totient_pos.2 hd0
  change ∑ n ∈ S, (n : ℝ)⁻¹ ≤ _
  calc
    _ = ∑ n ∈ S, ((b n).totient : ℝ) / ((D : ℝ) * d.totient) := by
      refine sum_congr rfl fun n hn => ?_
      have hn0 : (n : ℝ) ≠ 0 := mod_cast (show n ≠ 0 by have := (mem_Icc.1 (mem_filter.1 hn).1).1; omega)
      have ht : ((b n).totient : ℝ) * n = D * (d.totient : ℝ) := mod_cast (facts n hn).2
      field_simp
      linarith
    _ = (↑(∑ n ∈ S, (b n).totient) : ℝ) / ((D : ℝ) * d.totient) := by simp [sum_div]
    _ ≤ (D : ℝ) / ((D : ℝ) * d.totient) := by gcongr
    _ = _ := by field_simp

end OMA.SieveDenominator

open Finset UniqueFactorizationMonoid in
theorem OMA.solution : OMA.R_Erdos1204_erdos_1204_variants_A_lower_R1.H2 := by
  classical
  intro z hz
  have maps (n : ℕ) (hn : n ∈ Icc 1 z) : radical n ∈ (Icc 1 z).filter Squarefree := by
    obtain ⟨hn,hnz⟩ := mem_Icc.1 hn
    exact mem_filter.2 ⟨mem_Icc.2 ⟨Nat.radical_pos n,
      (Nat.radical_le_self_iff.2 (by omega)).trans hnz⟩, squarefree_radical⟩
  calc
    _ ≤ (harmonic z : ℝ) := by simpa using log_add_one_le_harmonic z
    _ = ∑ n ∈ Icc 1 z, (n : ℝ)⁻¹ := by simp [harmonic_eq_sum_Icc]
    _ = ∑ d ∈ (Icc 1 z).filter Squarefree, ∑ n ∈ (Icc 1 z).filter (fun n => radical n = d),
        (n : ℝ)⁻¹ := (sum_fiberwise_of_maps_to maps _).symm
    _ ≤ _ := sum_le_sum fun d hd => by
      simpa only [one_div] using OMA.SieveDenominator.fiber z d hz (mem_filter.1 hd).2
