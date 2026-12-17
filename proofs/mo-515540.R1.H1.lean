import OMAReductions.R_mo_515540_R1
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
open Real

open Finset

theorem fejer515540_dirichlet (θ : ℝ) (m : ℕ) :
    (1 + 2 * ∑ h ∈ Icc 1 m, cos (2 * (h : ℝ) * θ)) * sin θ =
      sin ((2 * (m : ℝ) + 1) * θ) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [sum_Icc_succ_top (by omega : 1 ≤ m + 1)]
    have ht : sin ((2 * ((m + 1 : ℕ) : ℝ) + 1) * θ) =
        sin ((2 * (m : ℝ) + 1) * θ) +
          2 * cos (2 * ((m + 1 : ℕ) : ℝ) * θ) * sin θ := by
      have e1 : (2 * ((m + 1 : ℕ) : ℝ) + 1) * θ = 2 * ((m + 1 : ℕ) : ℝ) * θ + θ := by ring
      have e2 : (2 * (m : ℝ) + 1) * θ = 2 * ((m + 1 : ℕ) : ℝ) * θ - θ := by push_cast; ring
      rw [e1, e2, sin_add, sin_sub]
      ring
    linear_combination ih - ht

theorem fejer515540_sq_sub (u v : ℝ) :
    sin u ^ 2 - sin v ^ 2 = sin (u + v) * sin (u - v) := by
  rw [sin_add, sin_sub]
  linear_combination (sin v ^ 2) * sin_sq_add_cos_sq u -
    (sin u ^ 2) * sin_sq_add_cos_sq v

theorem fejer515540_identity (θ : ℝ) (N : ℕ) :
    ((N : ℝ) + 1 + 2 * ∑ h ∈ Icc 1 N, ((N : ℝ) + 1 - h) * cos (2 * (h : ℝ) * θ)) *
        sin θ ^ 2 = sin (((N : ℝ) + 1) * θ) ^ 2 := by
  induction N with
  | zero => simp
  | succ N ih =>
    have hD := fejer515540_dirichlet θ (N + 1)
    simp only [Nat.cast_add, Nat.cast_one] at hD ⊢
    have hsplit : ∑ h ∈ Icc 1 (N + 1), ((N : ℝ) + 1 + 1 - h) * cos (2 * (h : ℝ) * θ) =
        ∑ h ∈ Icc 1 N, ((N : ℝ) + 1 - h) * cos (2 * (h : ℝ) * θ) +
          ∑ h ∈ Icc 1 (N + 1), cos (2 * (h : ℝ) * θ) := by
      rw [sum_Icc_succ_top (by omega : 1 ≤ N + 1), sum_Icc_succ_top (by omega : 1 ≤ N + 1)]
      have hs : ∑ h ∈ Icc 1 N, ((N : ℝ) + 1 + 1 - h) * cos (2 * (h : ℝ) * θ) =
          ∑ h ∈ Icc 1 N, ((N : ℝ) + 1 - h) * cos (2 * (h : ℝ) * θ) +
            ∑ h ∈ Icc 1 N, cos (2 * (h : ℝ) * θ) := by
        rw [← sum_add_distrib]
        apply sum_congr rfl
        intro h _
        ring
      rw [hs]
      push_cast
      ring
    have hsq := fejer515540_sq_sub (((N : ℝ) + 1 + 1) * θ) (((N : ℝ) + 1) * θ)
    rw [show ((N : ℝ) + 1 + 1) * θ + ((N : ℝ) + 1) * θ = (2 * ((N : ℝ) + 1) + 1) * θ by ring,
      show ((N : ℝ) + 1 + 1) * θ - ((N : ℝ) + 1) * θ = θ by ring] at hsq
    linear_combination ih + sin θ * hD - hsq + 2 * sin θ ^ 2 * hsplit

theorem fejer515540_bound (N : ℕ) (y c : ℝ) (hc : c ≤ sin (Real.pi * y) ^ 2)
    (hNc : 2 < ((N : ℝ) + 1) * c) :
    1 + 2 * ∑ h ∈ Icc 1 N, (1 - (h : ℝ) / ((N + 1 : ℕ) : ℝ)) *
      cos (2 * Real.pi * (h : ℝ) * y) < 1 / 2 := by
  have hF := fejer515540_identity (Real.pi * y) N
  have hpos : (0 : ℝ) < (N : ℝ) + 1 := by positivity
  have hc0 : 0 < c := by
    by_contra hneg
    push Not at hneg
    nlinarith
  obtain ⟨E, hE⟩ : ∃ E : ℝ, E = 1 + 2 * ∑ h ∈ Icc 1 N, (1 - (h : ℝ) / ((N + 1 : ℕ) : ℝ)) *
      cos (2 * Real.pi * (h : ℝ) * y) := ⟨_, rfl⟩
  rw [← hE]
  have hne : (N : ℝ) + 1 ≠ 0 := hpos.ne'
  have hterm : ∀ h ∈ Icc 1 N, ((N : ℝ) + 1) * ((1 - (h : ℝ) / ((N + 1 : ℕ) : ℝ)) *
      cos (2 * Real.pi * (h : ℝ) * y)) =
        ((N : ℝ) + 1 - h) * cos (2 * (h : ℝ) * (Real.pi * y)) := by
    intro h _
    push_cast
    rw [show 2 * (h : ℝ) * (Real.pi * y) = 2 * Real.pi * (h : ℝ) * y by ring]
    have hc' : (h : ℝ) / ((N : ℝ) + 1) * ((N : ℝ) + 1) = h := div_mul_cancel₀ _ hne
    linear_combination (-(cos (2 * Real.pi * (h : ℝ) * y))) * hc'
  have hmul : ((N : ℝ) + 1) * E =
      (N : ℝ) + 1 + 2 * ∑ h ∈ Icc 1 N, ((N : ℝ) + 1 - h) * cos (2 * (h : ℝ) * (Real.pi * y)) := by
    rw [hE, ← sum_congr rfl hterm, ← mul_sum]
    ring
  have h1 : ((N : ℝ) + 1) * E * sin (Real.pi * y) ^ 2 ≤ 1 := by
    rw [hmul, hF]
    exact sin_sq_le_one _
  by_contra hge
  push Not at hge
  have hEnn : 0 ≤ ((N : ℝ) + 1) * E := mul_nonneg hpos.le (by linarith)
  have h2 : ((N : ℝ) + 1) * (1 / 2) * c ≤ ((N : ℝ) + 1) * E * sin (Real.pi * y) ^ 2 :=
    mul_le_mul (mul_le_mul_of_nonneg_left hge hpos.le) hc hc0.le hEnn
  linarith

theorem fejer515540_sin_lower (q : ℕ) (hq : 1 ≤ q) (x : ℝ)
    (hx : Int.fract x ≤ 1 - 1 / (q : ℝ)) :
    1 / (q : ℝ) ^ 2 ≤ sin (Real.pi * (x + 1 / (2 * (q : ℝ)))) ^ 2 := by
  have hq0 : (0 : ℝ) < q := mod_cast hq
  have hq1 : (1 : ℝ) ≤ q := mod_cast hq
  obtain ⟨t, ht⟩ : ∃ t : ℝ, t = Int.fract x + 1 / (2 * (q : ℝ)) := ⟨_, rfl⟩
  have hxt : Real.pi * (x + 1 / (2 * (q : ℝ))) = Real.pi * t + (⌊x⌋ : ℝ) * Real.pi := by
    rw [ht]
    linear_combination (-Real.pi) * Int.floor_add_fract x
  have hs : sin (Real.pi * (x + 1 / (2 * (q : ℝ)))) ^ 2 = sin (Real.pi * t) ^ 2 := by
    rw [hxt, sin_add_int_mul_pi]
    rcases Int.even_or_odd ⌊x⌋ with he | ho
    · rw [he.neg_one_zpow]
      ring
    · rw [ho.neg_one_zpow]
      ring
  rw [hs]
  have hf0 := Int.fract_nonneg x
  have hd : 1 / (2 * (q : ℝ)) = 1 / (q : ℝ) / 2 := by
    ring
  have hinv : 0 < 1 / (q : ℝ) := by positivity
  have hinv1 : 1 / (q : ℝ) ≤ 1 := by
    rw [div_le_one hq0]
    exact hq1
  have htlo : 1 / (q : ℝ) / 2 ≤ t := by
    rw [ht, hd]
    linarith
  have hthi : t ≤ 1 - 1 / (q : ℝ) / 2 := by
    rw [ht, hd]
    linarith
  have key : 1 / (q : ℝ) ≤ sin (Real.pi * t) := by
    have hpi := pi_pos
    rcases le_or_gt t (1 / 2) with h | h
    · have hs1 := mul_le_sin (x := Real.pi * t) (by nlinarith) (by nlinarith)
      have e : 2 / Real.pi * (Real.pi * t) = 2 * t := by
        rw [← mul_assoc, div_mul_cancel₀ 2 pi_ne_zero]
      rw [e] at hs1
      linarith
    · rw [← sin_pi_sub]
      have hs1 := mul_le_sin (x := Real.pi - Real.pi * t) (by nlinarith) (by nlinarith)
      have e : 2 / Real.pi * (Real.pi - Real.pi * t) = 2 * (1 - t) := by
        rw [show Real.pi - Real.pi * t = Real.pi * (1 - t) by ring, ← mul_assoc,
          div_mul_cancel₀ 2 pi_ne_zero]
      rw [e] at hs1
      linarith
  have hsq := pow_le_pow_left₀ hinv.le key 2
  calc 1 / (q : ℝ) ^ 2 = (1 / (q : ℝ)) ^ 2 := by ring
    _ ≤ sin (Real.pi * t) ^ 2 := hsq

theorem OMA.solution : OMA.R_mo_515540_R1.H1 := by
  intro q hq x hx
  have hq0 : (0 : ℝ) < q := by exact_mod_cast (show 0 < q by omega)
  apply fejer515540_bound (2 * q ^ 2) (x + 1 / (2 * (q : ℝ))) (1 / (q : ℝ) ^ 2)
  · exact fejer515540_sin_lower q (by omega) x hx
  · push_cast
    rw [mul_one_div, lt_div_iff₀ (by positivity)]
    linarith
