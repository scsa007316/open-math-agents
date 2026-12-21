import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1
import Mathlib
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (mem_udiv self_mem_udiv proper_eq_erase factorization_of_mem_udiv ppart_ne_zero factorization_ppart primeFactors_ppart ppart_mem_udiv eq_ppart_of_mem_udiv)
-- https://github.com/lefttosolve2/open-math-agents/blob/0564b0fbc/proofs/Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H1.R1.H1.R3.H1.R3.H1.lean
namespace OMA.SWMaster
open Finset

theorem prod_eq_two_mul {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n) :
    ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) = 2 * n := by
  obtain ⟨hs, hpos⟩ := h
  have hn : n ≠ 0 := hpos.ne'
  have hsum : ∑ d ∈ Finset.filter (fun d => Nat.Coprime d (n / d)) n.divisors, d = 2 * n := by
    rw [proper_eq_erase] at hs
    have hadd := Finset.sum_erase_add (Finset.filter (fun d => Nat.Coprime d (n / d)) n.divisors)
      (fun d => d) (self_mem_udiv hn)
    omega
  rw [← hsum, Finset.prod_one_add]
  symm
  exact Finset.sum_nbij' (fun d => d.primeFactors) (fun S => ∏ p ∈ S, p ^ n.factorization p)
    (fun d hd => Finset.mem_powerset.mpr (Nat.primeFactors_mono (mem_udiv.mp hd).1 hn))
    (fun S hS => ppart_mem_udiv hn (Finset.mem_powerset.mp hS))
    (fun d hd => (eq_ppart_of_mem_udiv hd).symm)
    (fun S hS => primeFactors_ppart (Finset.mem_powerset.mp hS))
    (fun d hd => eq_ppart_of_mem_udiv hd)
end OMA.SWMaster

private theorem once {n q : ℕ} (hn : n ≠ 0)
    (hs : ∀ p : ℕ, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 257)
    (hd : q ∣ n) (hp : q.Prime := by norm_num) (h2 : q ≠ 2 := by decide) (hx : q ≠ 257 := by decide) :
    n.factorization q = 1 := by
  have lo := hp.factorization_pos_of_dvd hn hd
  have hi : ¬ 2 ≤ n.factorization q :=
    fun h => hx ((hs q).mp ⟨hp, h2, (hp.pow_dvd_iff_le_factorization hn).mpr h⟩)
  omega

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.H3 := by
  refine ⟨0, ?_⟩
  intro n hn hs _ _ _ _ h5 h19 h7 h31 h223 h607 h3967 hnot _ _ _ _ h126943 _ h8191 _ _ _ h19423 h131071 h263071
  exfalso
  have nz : n ≠ 0 := hn.2.ne'
  have prod := OMA.SWMaster.prod_eq_two_mul hn
  have h8221 : 8221 ∣ n := by
    have hm : 263071 ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨by norm_num, h263071, nz⟩
    have d := Finset.dvd_prod_of_mem (fun q => 1 + q ^ n.factorization q) hm
    rw [prod, once nz hs h263071, pow_one] at d
    exact (show Nat.Coprime 8221 2 by decide).dvd_of_dvd_mul_left
      (dvd_trans (by decide : 8221 ∣ 1 + 263071) d)
  apply hnot
  have hm : 8221 ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨by norm_num, h8221, nz⟩
  have d := Finset.dvd_prod_of_mem (fun q => 1 + q ^ n.factorization q) hm
  rw [prod, once nz hs h8221, pow_one] at d
  exact (show Nat.Coprime 4111 2 by decide).dvd_of_dvd_mul_left
    (dvd_trans (by decide : 4111 ∣ 1 + 8221) d)
