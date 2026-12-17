import OMAStatements.S_arxiv_2410_20498
import Mathlib
open Complex

open Finset

theorem OMA.solution : type_of% @OMA.S_arxiv_2410_20498.main := by
  intro k d hk hkd hall
  set q : ℕ → ℕ := fun a => ∑ i ∈ (range (d + 1)).filter (fun i => i % k = a), d.choose i
    with hq
  set ω := exp (2 * Real.pi * Complex.I / k)
  have hprim : IsPrimitiveRoot ω k := isPrimitiveRoot_exp k (by omega)
  -- (1 + ω)^d = Σ_a q a ω^a
  have h1 : (1 + ω) ^ d = ∑ a ∈ range k, (q a : ℂ) * ω ^ a := by
    rw [add_comm, add_pow]
    simp only [one_pow, mul_one]
    rw [← sum_fiberwise_of_maps_to (g := fun i => i % k) (t := range k)
      (fun i _ => mem_range.mpr (Nat.mod_lt i (by omega)))]
    refine sum_congr rfl fun a ha => ?_
    simp only [hq]
    push_cast
    rw [sum_mul]
    refine sum_congr rfl fun i hi => ?_
    have hia : i % k = a := (mem_filter.mp hi).2
    have : ω ^ i = ω ^ a := by
      conv_lhs => rw [← Nat.mod_add_div i k]
      rw [pow_add, pow_mul, hprim.pow_eq_one, one_pow, mul_one, hia]
    rw [this, mul_comm]
  have hc : ∀ a ∈ range k, (q a : ℂ) * ω ^ a = (q 0 : ℂ) * ω ^ a :=
    fun a ha => by rw [show q a = q 0 from hall a (mem_range.mp ha) 0 (by omega)]
  rw [sum_congr rfl hc, ← mul_sum, hprim.geom_sum_eq_zero (by omega), mul_zero] at h1
  have h2 : 1 + ω = 0 := pow_eq_zero_iff (by omega) |>.mp h1
  have := hprim.eq_orderOf
  rw [show ω = -1 by linear_combination h2] at this
  simp [ringChar.eq_zero] at this
  omega
