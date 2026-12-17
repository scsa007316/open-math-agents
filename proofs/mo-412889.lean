import OMAStatements.S_mo_412889
import Mathlib
open Complex
open Finset

open OMA.S_mo_412889

namespace OMAH412889
theorem key {G : Type*} [AddCommGroup G] [Fintype G] (h : G) (χ ψ : AddChar G ℂ) :
    ∑ g, χ (-g) * ψ (-(h - g)) = if ψ = χ then (Fintype.card G : ℂ) * χ (-h) else 0 := by
  classical
  have e : ∀ g, χ (-g) * ψ (-(h - g)) = ψ (-h) * (χ⁻¹ * ψ) g := by
    intro g
    rw [AddChar.mul_apply, AddChar.inv_apply, show -(h - g) = -h + g by abel, AddChar.map_add_eq_mul]
    ring
  simp_rw [e, ← mul_sum]
  rw [AddChar.sum_eq_ite]
  have iff : χ⁻¹ * ψ = 0 ↔ ψ = χ := by
    rw [← AddChar.one_eq_zero, inv_mul_eq_one, eq_comm]
  by_cases h1 : ψ = χ
  · rw [if_pos (iff.mpr h1), if_pos h1, h1]; ring
  · rw [if_neg (fun h2 => h1 (iff.mp h2)), if_neg h1, mul_zero]

end OMAH412889

open OMAH412889 in
theorem OMA.solution : type_of% @OMA.S_mo_412889.main := by
  intro G _ _ X h
  classical
  set n : ℂ := (Fintype.card G : ℂ)
  set E : AddChar G ℂ → ℂ := fun χ => exp (∑ s, χ s * X s) with hE
  have hE2 : ∀ χ : AddChar G ℂ, exp (∑ s, χ s * (2 * X s)) = E χ * E χ := by
    intro χ
    rw [hE, ← exp_add, ← sum_add_distrib]
    congr 1; refine sum_congr rfl fun s _ => ?_; ring
  unfold tau
  simp_rw [hE2]
  change ∑ g, (1 / n * ∑ χ : AddChar G ℂ, χ (-g) * E χ) * (1 / n * ∑ ψ : AddChar G ℂ, ψ (-(h - g)) * E ψ) =
    1 / n * ∑ χ : AddChar G ℂ, χ (-h) * (E χ * E χ)
  have hn : n ≠ 0 := by simp [n]
  calc ∑ g, (1 / n * ∑ χ : AddChar G ℂ, χ (-g) * E χ) * (1 / n * ∑ ψ : AddChar G ℂ, ψ (-(h - g)) * E ψ)
      = ∑ g, ∑ χ : AddChar G ℂ, ∑ ψ : AddChar G ℂ, (1 / n) ^ 2 * (E χ * E ψ) * (χ (-g) * ψ (-(h - g))) := by
        refine sum_congr rfl fun g _ => ?_
        rw [mul_mul_mul_comm, sum_mul_sum, mul_sum]
        refine sum_congr rfl fun χ _ => ?_
        rw [mul_sum]
        refine sum_congr rfl fun ψ _ => ?_
        ring
    _ = ∑ χ : AddChar G ℂ, ∑ ψ : AddChar G ℂ, (1 / n) ^ 2 * (E χ * E ψ) * ∑ g, (χ (-g) * ψ (-(h - g))) := by
        rw [sum_comm]
        refine sum_congr rfl fun χ _ => ?_
        rw [sum_comm]
        refine sum_congr rfl fun ψ _ => ?_
        rw [mul_sum]
    _ = ∑ χ : AddChar G ℂ, (1 / n) ^ 2 * (E χ * E χ) * (n * χ (-h)) := by
        refine sum_congr rfl fun χ _ => ?_
        simp_rw [key h χ, mul_ite, mul_zero]
        rw [sum_ite_eq']
        simp [n]
    _ = 1 / n * ∑ χ : AddChar G ℂ, χ (-h) * (E χ * E χ) := by
        rw [mul_sum]
        refine sum_congr rfl fun χ _ => ?_
        field_simp
