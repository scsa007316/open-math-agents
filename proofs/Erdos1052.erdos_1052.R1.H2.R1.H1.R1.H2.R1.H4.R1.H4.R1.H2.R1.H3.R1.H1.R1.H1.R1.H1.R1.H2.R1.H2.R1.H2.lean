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

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.H2 := by
  refine ⟨0, ?_⟩
  intro n hn hs _ _ _ _ h5 h19 h7 h31 h223 h607 h3967 _ _ _ _ _ h126943 _ h8191 _ _ _ h19423 h131071 h253951
  exfalso
  have nz : n ≠ 0 := hn.2.ne'
  have prod := OMA.SWMaster.prod_eq_two_mul hn
  have ha : 3967 ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨by norm_num, h3967, nz⟩
  have hb : 253951 ∈ n.primeFactors.erase 3967 :=
    Finset.mem_erase.mpr ⟨by decide, Nat.mem_primeFactors.mpr ⟨by norm_num, h253951, nz⟩⟩
  rw [← Finset.mul_prod_erase _ _ ha, ← Finset.mul_prod_erase _ _ hb,
    once nz hs h3967,
    once nz hs h253951, pow_one, pow_one] at prod
  have h : 31^2 ∣ 2*n := by
    rw [← prod, ← mul_assoc]
    exact dvd_mul_of_dvd_left (by decide) _
  have h' : (31:ℕ)^2 ∣ n := (show Nat.Coprime (31^2) 2 by decide).dvd_of_dvd_mul_left h
  exact (by decide : (31:ℕ) ≠ 257) ((hs 31).mp ⟨by norm_num, by decide, h'⟩)
