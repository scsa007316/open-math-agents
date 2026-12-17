import OMAStatements.S_arxiv_2606_31649
import Mathlib
open Real

namespace OMA.P_arxiv_2606_31649
open OMA.S_arxiv_2606_31649 Finset

theorem sum_inv_sqrt (N : ℕ) : ∑ n ∈ Icc 1 N, 1 / sqrt n ≤ 2 * sqrt N := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [sum_Icc_succ_top (by omega)]
    push_cast
    have h1 : 0 < sqrt ((N:ℝ) + 1) := sqrt_pos.2 (by positivity)
    have h2 : sqrt N ≤ sqrt ((N:ℝ) + 1) := sqrt_le_sqrt (by linarith)
    have h3 : sqrt ((N:ℝ) + 1) ^ 2 = (N:ℝ) + 1 := sq_sqrt (by positivity)
    have h4 : sqrt (N:ℝ) ^ 2 = (N:ℝ) := sq_sqrt (by positivity)
    have h5 : 0 ≤ sqrt (N:ℝ) := sqrt_nonneg _
    have : 1 / sqrt ((N:ℝ) + 1) ≤ 2 * sqrt ((N:ℝ) + 1) - 2 * sqrt N := by
      rw [div_le_iff₀ h1]
      nlinarith
    linarith

end OMA.P_arxiv_2606_31649

open OMA.P_arxiv_2606_31649 Finset in
theorem OMA.solution : type_of% @OMA.S_arxiv_2606_31649.main := by
  intro F hF hF0 hFsq c₀ hc₀ hFp x z hx hz
  classical
  set y := log x with hy
  have hy0 : 0 ≤ y := log_nonneg (by linarith)
  set P := (range (⌊y⌋₊ + 1)).filter Nat.Prime with hP
  set S := OMA.S_arxiv_2606_31649.smoothRange x z with hS
  have hz0 : 0 < sqrt z := sqrt_pos.2 (by linarith)
  have memS : ∀ n ∈ S, z ≤ (n:ℝ) ∧ ∀ p, Nat.Prime p → p ∣ n → (p:ℝ) ≤ y := by
    intro n hn
    simp only [hS, OMA.S_arxiv_2606_31649.smoothRange, mem_filter] at hn
    exact ⟨hn.2.1, hn.2.2.2⟩
  -- step 1: Rankin
  have step1 : ∑ n ∈ S, F n ≤ (∑ n ∈ S, F n * sqrt n) / sqrt z := by
    rw [Finset.sum_div]
    apply Finset.sum_le_sum
    intro n hn
    have h1 : sqrt z ≤ sqrt n := sqrt_le_sqrt (memS n hn).1
    rw [le_div_iff₀ hz0]
    exact mul_le_mul_of_nonneg_left h1 (hF0 n)
  -- step 2: compare with the Euler product
  have step2 : ∑ n ∈ S, F n * sqrt n ≤ ∏ p ∈ P, (1 + F p * sqrt p) := by
    rw [Finset.prod_one_add]
    have e1 : ∑ n ∈ S, F n * sqrt n = ∑ n ∈ S.filter Squarefree, F n * sqrt n := by
      rw [Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro n _
      split_ifs with h
      · rfl
      · rw [hFsq n h, zero_mul]
    have hinj : Set.InjOn Nat.primeFactors (S.filter Squarefree : Set ℕ) := by
      intro a ha b hb hab
      have ha' := (mem_filter.1 ha).2
      have hb' := (mem_filter.1 hb).2
      rw [← Nat.prod_primeFactors_of_squarefree ha', ← Nat.prod_primeFactors_of_squarefree hb', hab]
    have e2 : ∑ n ∈ S.filter Squarefree, F n * sqrt n =
        ∑ T ∈ (S.filter Squarefree).image Nat.primeFactors, ∏ p ∈ T, F p * sqrt p := by
      rw [Finset.sum_image hinj]
      apply Finset.sum_congr rfl
      intro n hn
      have hsq := (mem_filter.1 hn).2
      conv_lhs => rw [← Nat.prod_primeFactors_of_squarefree hsq]
      rw [hF.map_prod_of_prime _ (fun p hp => Nat.prime_of_mem_primeFactors hp), Nat.cast_prod,
        sqrt_prod _ (fun i _ => by positivity), ← Finset.prod_mul_distrib]
    rw [e1, e2]
    apply Finset.sum_le_sum_of_subset_of_nonneg
    · intro T hT
      obtain ⟨n, hn, rfl⟩ := mem_image.1 hT
      rw [mem_powerset]
      intro p hp
      have hp' := Nat.prime_of_mem_primeFactors hp
      have := (memS n (mem_filter.1 hn).1).2 p hp' (Nat.dvd_of_mem_primeFactors hp)
      rw [hP, mem_filter, mem_range]
      refine ⟨?_, hp'⟩
      have := Nat.le_floor this
      omega
    · intro T _ _
      exact Finset.prod_nonneg (fun p _ => mul_nonneg (hF0 p) (sqrt_nonneg _))
  -- step 3: exponential bound
  have hPp : ∀ p ∈ P, Nat.Prime p ∧ p ≤ ⌊y⌋₊ := by
    intro p hp
    rw [hP, mem_filter, mem_range] at hp
    exact ⟨hp.2, by omega⟩
  have step3 : ∏ p ∈ P, (1 + F p * sqrt p) ≤ exp (c₀ * ∑ p ∈ P, 1 / sqrt p) := by
    rw [Finset.mul_sum, exp_sum]
    apply Finset.prod_le_prod
    · intro p _; exact add_nonneg zero_le_one (mul_nonneg (hF0 p) (sqrt_nonneg _))
    · intro p hp
      have hpr := (hPp p hp).1
      have hp0 : (0:ℝ) < p := by exact_mod_cast hpr.pos
      have hsp : 0 < sqrt p := sqrt_pos.2 hp0
      have hss : sqrt p * sqrt p = p := mul_self_sqrt hp0.le
      have h1 : F p * sqrt p ≤ c₀ * (1 / sqrt p) := by
        have := hFp p hpr
        rw [le_div_iff₀ hp0] at this
        rw [mul_one_div, le_div_iff₀ hsp, mul_assoc, hss]
        exact this
      calc 1 + F p * sqrt p ≤ exp (F p * sqrt p) := by
            linarith [add_one_le_exp (F p * sqrt p)]
        _ ≤ exp (c₀ * (1 / sqrt p)) := exp_le_exp.2 h1
  have step4 : ∑ p ∈ P, 1 / sqrt p ≤ 2 * sqrt y := by
    calc ∑ p ∈ P, 1 / sqrt p ≤ ∑ n ∈ Icc 1 ⌊y⌋₊, 1 / sqrt n := by
          apply Finset.sum_le_sum_of_subset_of_nonneg
          · intro p hp
            have := hPp p hp
            rw [mem_Icc]; exact ⟨this.1.one_lt.le, this.2⟩
          · intro _ _ _; positivity
      _ ≤ 2 * sqrt ⌊y⌋₊ := sum_inv_sqrt _
      _ ≤ 2 * sqrt y := by
          gcongr
          exact Nat.floor_le hy0
  calc ∑ n ∈ S, F n ≤ (∑ n ∈ S, F n * sqrt n) / sqrt z := step1
    _ ≤ exp (c₀ * ∑ p ∈ P, 1 / sqrt p) / sqrt z := by
        gcongr; exact step2.trans step3
    _ ≤ exp (2 * c₀ * sqrt y) / sqrt z :=
        div_le_div_of_nonneg_right (exp_le_exp.2 (by nlinarith)) hz0.le
