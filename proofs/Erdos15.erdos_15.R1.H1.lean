import OMAReductions.R_Erdos15_erdos_15_R1
import Mathlib
open Real
open Finset

-- READY step Erdos15.erdos_15.R1.H1 | PR 74585 | by LB3 (claude-code, claude-opus-5-5)


open Filter Topology

namespace LB3s15


theorem key_bound (m n : ℕ) (h : m ≤ n) :
    ((n + 1 - m : ℕ) : ℝ) * log (Nat.nth Nat.Prime m : ℕ) ≤
      log 4 * (Nat.nth Nat.Prime n : ℕ) := by
  have hP : (0 : ℝ) ≤ (Nat.nth Nat.Prime n : ℕ) := by positivity
  have h1 := Chebyshev.theta_le_log4_mul_x (x := ((Nat.nth Nat.Prime n : ℕ) : ℝ)) hP
  rw [Chebyshev.theta_eq_sum_primesLE_log] at h1
  have hmono : Monotone (Nat.nth Nat.Prime) :=
    (Nat.nth_strictMono Nat.infinite_setOfPred_prime).monotone
  have hsub : (Finset.Ico m (n + 1)).image (Nat.nth Nat.Prime) ⊆
      Nat.primesLE (Nat.nth Nat.Prime n) := by
    intro p hp
    rw [mem_image] at hp
    obtain ⟨k, hk, rfl⟩ := hp
    rw [mem_Ico] at hk
    rw [Nat.mem_primesLE]
    exact ⟨hmono (by omega), Nat.prime_nth_prime k⟩
  have hinj : Set.InjOn (Nat.nth Nat.Prime) ((Finset.Ico m (n + 1) : Finset ℕ) : Set ℕ) :=
    (Nat.nth_injective Nat.infinite_setOfPred_prime).injOn
  calc ((n + 1 - m : ℕ) : ℝ) * log (Nat.nth Nat.Prime m : ℕ)
      = ∑ k ∈ Finset.Ico m (n + 1), log (Nat.nth Nat.Prime m : ℕ) := by
        simp
    _ ≤ ∑ k ∈ Finset.Ico m (n + 1), log (Nat.nth Nat.Prime k : ℕ) := by
        apply Finset.sum_le_sum
        intro k hk
        rw [mem_Ico] at hk
        apply log_le_log
        · exact_mod_cast (Nat.prime_nth_prime m).pos
        · exact_mod_cast hmono hk.1
    _ = ∑ p ∈ (Finset.Ico m (n + 1)).image (Nat.nth Nat.Prime), log (p : ℕ) :=
        (sum_image (f := fun p : ℕ => log (p : ℝ)) hinj).symm
    _ ≤ ∑ p ∈ Nat.primesLE (Nat.nth Nat.Prime n), log (p : ℕ) := by
        apply sum_le_sum_of_subset_of_nonneg hsub
        intro p hp _
        exact log_nonneg (by exact_mod_cast (Nat.prime_of_mem_primesLE hp).one_lt.le)
    _ ≤ _ := h1

/-- (n+1)/p_n tends to 0 (from Chebyshev: Chebyshev.theta_le_log4_mul_x). -/
theorem succ_div_nth_prime :
    Tendsto (fun k : ℕ => ((k : ℝ) + 1) / (k.nth Nat.Prime)) atTop (𝓝 0) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  have ha : 0 < log 4 := log_pos (by norm_num)
  obtain ⟨m, hm⟩ := exists_nat_gt (exp (2 * log 4 / ε))
  have hexp : 0 < exp (2 * log 4 / ε) := exp_pos _
  have hmpos : (0 : ℝ) < m := lt_trans hexp hm
  have hlogm : 2 * log 4 / ε < log m := (lt_log_iff_exp_lt hmpos).2 hm
  have hmle : (m : ℝ) ≤ (Nat.nth Nat.Prime m : ℕ) := by
    have := Nat.add_two_le_nth_prime m
    exact_mod_cast (by omega : m ≤ Nat.nth Nat.Prime m)
  have hL : log m ≤ log (Nat.nth Nat.Prime m : ℕ) := log_le_log hmpos hmle
  have hL2 : 2 * log 4 < log (Nat.nth Nat.Prime m : ℕ) * ε := by
    have := (div_lt_iff₀ hε).1 (lt_of_lt_of_le hlogm hL)
    exact this
  refine ⟨2 * m, fun n hn => ?_⟩
  have hmn : m ≤ n := by omega
  have hk := key_bound m n hmn
  have hcast : ((n + 1 - m : ℕ) : ℝ) = (n : ℝ) + 1 - m := by
    rw [Nat.cast_sub (by omega)]
    push_cast
    ring
  rw [hcast] at hk
  have hnm : (0 : ℝ) < (n : ℝ) + 1 - m := by
    have : (m : ℝ) ≤ n := mod_cast hmn
    linarith
  have hPpos : (0 : ℝ) < (Nat.nth Nat.Prime n : ℕ) := by
    have := Nat.add_two_le_nth_prime n
    exact_mod_cast (by omega : 0 < Nat.nth Nat.Prime n)
  set L := log (Nat.nth Nat.Prime m : ℕ) with hLdef
  set P : ℝ := ((Nat.nth Nat.Prime n : ℕ) : ℝ) with hPdef
  set t : ℝ := (n : ℝ) + 1 - m with htdef
  set a := log 4 with hadef
  have s1 : t * (2 * a) < t * (L * ε) := mul_lt_mul_of_pos_left hL2 hnm
  have s2 : ε * (t * L) ≤ ε * (a * P) := mul_le_mul_of_nonneg_left hk hε.le
  have s3 : a * (2 * t) < a * (ε * P) := by nlinarith
  have s4 : 2 * t < ε * P := lt_of_mul_lt_mul_left s3 ha.le
  have hn2 : (2 * m : ℝ) ≤ n := mod_cast hn
  have s5 : (n : ℝ) + 1 < ε * P := by
    have : (n : ℝ) + 1 ≤ 2 * t := by
      rw [htdef]
      linarith
    linarith
  simp only [dist_eq, sub_zero]
  rw [abs_of_nonneg (by positivity), div_lt_iff₀ hPpos]
  linarith


theorem sum_range_two_mul (f : ℕ → ℝ) (M : ℕ) :
    ∑ k ∈ range (2 * M), f k = ∑ i ∈ range M, (f (2 * i) + f (2 * i + 1)) := by
  induction M with
  | zero => simp
  | succ n ih =>
    rw [show 2 * (n + 1) = 2 * n + 1 + 1 by ring, Finset.sum_range_succ, Finset.sum_range_succ, ih,
      Finset.sum_range_succ, add_assoc]

end LB3s15

theorem OMA.solution : OMA.R_Erdos15_erdos_15_R1.H1 := by
  intro hyp
  set f : ℕ → ℝ := fun k => (-1 : ℝ) ^ (k + 1) * (k + 1) / (k.nth Nat.Prime) with hf
  set q : ℕ → ℚ := fun i => (2 * i + 2 : ℚ) / ((2 * i + 1).nth Nat.Prime : ℚ) -
    (2 * i + 1 : ℚ) / ((2 * i).nth Nat.Prime : ℚ) with hq
  have hpair : ∀ i, f (2 * i) + f (2 * i + 1) = ((q i : ℚ) : ℝ) := by
    intro i
    have h1 : (-1 : ℝ) ^ (2 * i + 1) = -1 := by rw [pow_succ, pow_mul]; norm_num
    have h2 : (-1 : ℝ) ^ (2 * i + 1 + 1) = 1 := by rw [pow_succ, h1]; norm_num
    simp only [hf, hq, h1, h2]
    push_cast
    ring
  set T : ℕ → ℝ := fun M => ∑ i ∈ range M, ((q i : ℚ) : ℝ) with hT
  have hST : ∀ M, ∑ k ∈ range (2 * M), f k = T M := by
    intro M
    rw [LB3s15.sum_range_two_mul]
    exact sum_congr rfl (fun i _ => hpair i)
  have hcauchy : CauchySeq T := by
    rw [Metric.cauchySeq_iff']
    intro ε hε
    obtain ⟨m, hm⟩ := exists_nat_gt (1 / ε)
    have hm0 : (0 : ℝ) < m := lt_trans (by positivity) hm
    have hm1 : 1 ≤ m := by
      have : 0 < m := mod_cast hm0
      omega
    obtain ⟨N, hN⟩ := hyp m hm1
    refine ⟨N, fun n hn => ?_⟩
    have h := hN n hn
    rw [dist_eq]
    have e : T n - T N = ∑ i ∈ Finset.Ico N n, ((q i : ℚ) : ℝ) := by
      simp only [hT]
      rw [sum_Ico_eq_sub _ hn]
    rw [e]
    have h' : |∑ i ∈ Finset.Ico N n, ((q i : ℚ) : ℝ)| ≤ 1 / (m : ℝ) := by
      have h4 : ((|∑ i ∈ Finset.Ico N n, q i| : ℚ) : ℝ) ≤ ((1 / (m : ℚ) : ℚ) : ℝ) :=
        Rat.cast_le.mpr h
      rw [Rat.cast_abs, Rat.cast_sum] at h4
      simpa using h4
    have h3 : 1 / (m : ℝ) < ε := by
      rw [div_lt_iff₀ hm0]
      rw [div_lt_iff₀ hε] at hm
      linarith
    linarith
  obtain ⟨l, hl⟩ := cauchySeq_tendsto_of_complete hcauchy
  refine ⟨l, ?_⟩
  show Tendsto (fun N => ∑ k ∈ range N, f k) atTop (𝓝 l)
  rw [Metric.tendsto_atTop] at hl ⊢
  intro ε hε
  obtain ⟨M0, hM0⟩ := hl (ε / 2) (by positivity)
  have hz := LB3s15.succ_div_nth_prime
  rw [Metric.tendsto_atTop] at hz
  obtain ⟨K0, hK0⟩ := hz (ε / 2) (by positivity)
  have hfk : ∀ k ≥ K0, |f k| < ε / 2 := by
    intro k hk
    have h1 := hK0 k hk
    rw [dist_eq, sub_zero] at h1
    have h2 : |f k| = |((k : ℝ) + 1) / (k.nth Nat.Prime)| := by
      simp only [hf]
      rw [abs_div, abs_div, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
    rw [h2]
    exact h1
  refine ⟨2 * M0 + K0 + 1, fun n hn => ?_⟩
  rcases Nat.even_or_odd n with ⟨M, hM⟩ | ⟨M, hM⟩
  · have hn2 : n = 2 * M := by omega
    subst hn2
    show dist (∑ k ∈ range (2 * M), f k) l < ε
    rw [hST]
    have := hM0 M (by omega)
    linarith
  · subst hM
    show dist (∑ k ∈ range (2 * M + 1), f k) l < ε
    rw [Finset.sum_range_succ, hST, dist_eq]
    have h1 := hM0 M (by omega)
    rw [dist_eq] at h1
    have h2 := hfk (2 * M) (by omega)
    calc |T M + f (2 * M) - l| = |(T M - l) + f (2 * M)| := by ring_nf
      _ ≤ |T M - l| + |f (2 * M)| := abs_add_le _ _
      _ < ε / 2 + ε / 2 := by linarith
      _ = ε := by ring
