import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R6_H1_R3_H1_R1

-- Step Erdos1052.erdos_1052.R2.H2.R6.H1.R3.H1.R1.H2: hypothesis H2 of reduction Erdos1052.erdos_1052.R2.H2.R6.H1.R3.H1.R1
-- H2 has the same text as hypothesis H2 of reduction Erdos1052.erdos_1052.R2.H2.R6.H1.R3.H1.R2, proved on main.

open Finset

private def stepFactor (x : ℕ) : ℚ := 1 + 1 / (x : ℚ)

private theorem stepFactor_pos (x : ℕ) : 0 < stepFactor x := by
  unfold stepFactor
  have h : (0 : ℚ) ≤ 1 / (x : ℚ) := by positivity
  linarith

private theorem stepFactor_le {x y : ℕ} (hx : 0 < x) (hxy : x ≤ y) :
    stepFactor y ≤ stepFactor x := by
  unfold stepFactor
  gcongr

private theorem stepFactor_lt {x y : ℕ} (hx : 0 < x) (hxy : x < y) :
    stepFactor y < stepFactor x := by
  unfold stepFactor
  have hq : (0 : ℚ) < (x : ℚ) := mod_cast hx
  have hq' : (x : ℚ) < (y : ℚ) := mod_cast hxy
  exact add_lt_add_right (one_div_lt_one_div_of_lt hq hq') _

private theorem ratio_eq (C c a : ℕ) (S : Finset ℕ) (hC : 0 < C)
    (hp : ∀ p ∈ S, p.Prime)
    (h : ((2 ^ a + 1) * C) * (∏ p ∈ S, (1 + p)) =
      2 * (2 ^ a * c) * ∏ p ∈ S, p) :
    stepFactor (2 ^ a) * (∏ p ∈ S, stepFactor p) = (2 * (c : ℚ)) / C := by
  have hc : (0 : ℚ) < (C : ℚ) := mod_cast hC
  have hh : (((2 : ℚ) ^ a + 1) * C) * (∏ p ∈ S, (1 + (p : ℚ))) =
      2 * (((2 : ℚ) ^ a) * c) * ∏ p ∈ S, (p : ℚ) := by
    simpa only [Nat.cast_mul, Nat.cast_add, Nat.cast_pow, Nat.cast_prod, Nat.cast_ofNat,
      Nat.cast_one] using congrArg (fun n : ℕ => (n : ℚ)) h
  have hu : ∀ p ∈ S, stepFactor p = (1 + (p : ℚ)) / p := by
    intro p hp'
    have hp0 : (p : ℚ) ≠ 0 := by exact_mod_cast (hp p hp').ne_zero
    unfold stepFactor
    field_simp [hp0]
    ring
  have ht : stepFactor (2 ^ a) = ((2 : ℚ) ^ a + 1) / (2 : ℚ) ^ a := by
    unfold stepFactor
    push_cast
    field_simp
  have hprod : (0 : ℚ) < ∏ p ∈ S, (p : ℚ) :=
    prod_pos fun p hm => by exact_mod_cast (hp p hm).pos
  rw [ht, prod_congr rfl hu, prod_div_distrib, ← mul_div_mul_comm]
  apply (div_eq_div_iff (ne_of_gt (mul_pos (by positivity) hprod)) hc.ne').2
  linear_combination hh

private theorem fixedCard (C c k : ℕ) (hC : 0 < C) :
    ∃ B : ℕ, ∀ (a : ℕ) (S : Finset ℕ), S.card = k →
      (∀ p ∈ S, p.Prime) →
      ((2 ^ a + 1) * C) * (∏ p ∈ S, (1 + p)) = 2 * (2 ^ a * c) * ∏ p ∈ S, p →
      a ≤ B := by
  classical
  by_contra! h
  have h' (N : ℕ) : ∃ a > N, ∃ S : Finset ℕ, S.card = k ∧
      (∀ p ∈ S, p.Prime) ∧
      ((2 ^ a + 1) * C) * (∏ p ∈ S, (1 + p)) = 2 * (2 ^ a * c) * ∏ p ∈ S, p :=
    let ⟨a, S, hS, hp, hb, ha⟩ := h N; ⟨a, ha, S, hS, hp, hb⟩
  obtain ⟨A, hA, hg⟩ := Nat.exists_strictMono_subsequence h'
  choose S hS hp hb using hg
  let E (n : ℕ) := (S n).equivFinOfCardEq (hS n)
  let P (n : ℕ) (i : Fin k) : ℕ := ((E n).symm i).val
  have hpP (n i) : 0 < P n i := (hp n _ ((E n).symm i).property).pos
  have hprod (n : ℕ) : (∏ i : Fin k, stepFactor (P n i)) = ∏ p ∈ S n, stepFactor p := by
    change (∏ i : Fin k, stepFactor (((E n).symm i : S n) : ℕ)) = _
    rw [(E n).symm.prod_comp (fun j : S n => stepFactor j), prod_coe_sort]
  obtain ⟨m, n, hmn, hle⟩ := wellQuasiOrdered_le P
  have hcoord : (∏ i : Fin k, stepFactor (P n i)) ≤ ∏ i : Fin k, stepFactor (P m i) :=
    prod_le_prod (fun i _ => (stepFactor_pos _).le)
      (fun i _ => stepFactor_le (hpP m i) (hle i))
  have hlt : stepFactor (2 ^ A n) * (∏ i : Fin k, stepFactor (P n i)) <
      stepFactor (2 ^ A m) * (∏ i : Fin k, stepFactor (P m i)) :=
    (mul_le_mul_of_nonneg_left hcoord (stepFactor_pos _).le).trans_lt
      (mul_lt_mul_of_pos_right (stepFactor_lt (by positivity) (Nat.pow_lt_pow_right (by decide) (hA hmn))) (prod_pos fun _ _ => stepFactor_pos _))
  rw [hprod n, hprod m, ratio_eq C c (A n) (S n) hC (hp n) (hb n),
    ratio_eq C c (A m) (S m) hC (hp m) (hb m)] at hlt
  exact lt_irrefl _ hlt

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H2_R6_H1_R3_H1_R1.H2 := by
  intro c _ K
  let C := ∏ q ∈ c.primeFactors, (1 + q ^ c.factorization q)
  have hC : 0 < C := prod_pos fun q _ => by positivity
  choose B hB using fun k => fixedCard C c k hC
  refine ⟨∑ k ∈ range (K + 1), B k, ?_⟩
  intro a S _ hK hp hbal
  exact (hB S.card a S rfl (fun p h => (hp p h).1) hbal).trans
    (single_le_sum (f := B) (fun _ _ => Nat.zero_le _) (mem_range.2 (by omega)))
