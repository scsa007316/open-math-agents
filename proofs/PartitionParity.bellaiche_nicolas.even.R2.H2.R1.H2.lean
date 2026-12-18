import OMAReductions.R_PartitionParity_bellaiche_nicolas_even_R2_H2_R1
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Nat.Sqrt
import Mathlib.Data.Set.Card
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Order.Interval.Finset.SuccPred
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
open Real

namespace PartitionTuranKubilius

open Filter Finset
open scoped BigOperators Classical

/-! ### Part 1: Euler's elementary lower bound `∑_{3 ≤ p ≤ Z, p prime} 1/p ≥ log(log Z) - 2` -/

private lemma log_succ_le_harmonic : ∀ Z : ℕ,
    log ((Z : ℝ) + 1) ≤ ∑ n ∈ Finset.Icc 1 Z, (1 : ℝ) / (n : ℝ)
  | 0 => by simp
  | Z + 1 => by
    have hZ1 : (0 : ℝ) < (Z : ℝ) + 1 := by positivity
    have hstep : log (((Z + 1 : ℕ) : ℝ) + 1) - log ((Z : ℝ) + 1) ≤
        (1 : ℝ) / ((Z + 1 : ℕ) : ℝ) := by
      have hdiv_pos : (0 : ℝ) < (((Z + 1 : ℕ) : ℝ) + 1) / ((Z : ℝ) + 1) := by positivity
      have hlog := log_le_sub_one_of_pos hdiv_pos
      rw [log_div (by positivity) hZ1.ne'] at hlog
      have heq : (((Z + 1 : ℕ) : ℝ) + 1) / ((Z : ℝ) + 1) - 1 =
          (1 : ℝ) / ((Z + 1 : ℕ) : ℝ) := by
        push_cast
        field_simp
        ring
      linarith
    have ih := log_succ_le_harmonic Z
    rw [sum_Icc_succ_top (by omega : 1 ≤ Z + 1)]
    linarith

private lemma one_sub_mul_geom_sum (r : ℝ) :
    ∀ n : ℕ, (1 - r) * ∑ e ∈ range n, r ^ e = 1 - r ^ n
  | 0 => by simp
  | n + 1 => by
    rw [Finset.sum_range_succ, mul_add, one_sub_mul_geom_sum r n]
    ring

private lemma geom_inv_sum_le {q : ℕ} (hq : 2 ≤ q) (Z : ℕ) :
    (∑ e ∈ range (Z + 1), (1 : ℝ) / ((q ^ e : ℕ) : ℝ)) ≤
      1 / (1 - 1 / (q : ℝ)) := by
  let r : ℝ := 1 / (q : ℝ)
  have hq_pos : (0 : ℝ) < q := by positivity
  have hr_nonneg : 0 ≤ r := by positivity
  have hr_lt : r < 1 := by
    dsimp [r]
    rw [div_lt_one hq_pos]
    have : (2 : ℝ) ≤ q := mod_cast hq
    linarith
  have h1r : 0 < 1 - r := by linarith
  have hsum_eq : (∑ e ∈ range (Z + 1), (1 : ℝ) / ((q ^ e : ℕ) : ℝ)) =
      ∑ e ∈ range (Z + 1), r ^ e := by
    refine sum_congr rfl fun e _ => ?_
    dsimp [r]
    rw [Nat.cast_pow, one_div_pow]
  rw [hsum_eq, le_div_iff₀' h1r, one_sub_mul_geom_sum]
  have hrpow : 0 ≤ r ^ (Z + 1) := pow_nonneg hr_nonneg _
  linarith

private noncomputable def smoothSet (Q : Finset ℕ) (Z : ℕ) : Finset ℕ :=
  (Finset.Icc 1 Z).filter (fun n => ∀ p : ℕ, p.Prime → p ∣ n → p ∈ Q)

private lemma smooth_harmonic_le_euler (Z : ℕ) :
    ∀ (Q : Finset ℕ), (∀ p ∈ Q, p.Prime) →
      (∑ n ∈ smoothSet Q Z, (1 : ℝ) / (n : ℝ)) ≤
        ∏ p ∈ Q, (1 : ℝ) / (1 - 1 / (p : ℝ)) := by
  intro Q
  refine Finset.induction_on Q ?_ ?_
  · intro _
    have hsub : smoothSet ∅ Z ⊆ {1} := by
      intro n hn
      have hn_mem := mem_filter.mp hn
      have hn1 : 1 ≤ n := (mem_Icc.mp hn_mem.1).1
      by_cases h1 : n = 1
      · exact mem_singleton.mpr h1
      · exfalso
        have hp : n.minFac.Prime := Nat.minFac_prime h1
        have hd : n.minFac ∣ n := Nat.minFac_dvd n
        exact notMem_empty _ (hn_mem.2 n.minFac hp hd)
    calc (∑ n ∈ smoothSet ∅ Z, (1 : ℝ) / (n : ℝ))
        ≤ ∑ n ∈ ({1} : Finset ℕ), (1 : ℝ) / (n : ℝ) :=
          sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)
      _ = 1 := by simp
      _ = ∏ p ∈ (∅ : Finset ℕ), (1 : ℝ) / (1 - 1 / (p : ℝ)) := by simp
  · intro q Q hq_not_mem ih hQ
    have hq_prime : q.Prime := hQ q (mem_insert_self q Q)
    have hQ_sub : ∀ p ∈ Q, p.Prime := fun p hp => hQ p (mem_insert_of_mem hp)
    let B := range (Z + 1) ×ˢ smoothSet Q Z
    let g : ℕ × ℕ → ℕ := fun eu => q ^ eu.1 * eu.2
    have hsub : smoothSet (insert q Q) Z ⊆ B.image g := by
      intro n hn
      have hn_mem := mem_filter.mp hn
      obtain ⟨hn1, hnZ⟩ := mem_Icc.mp hn_mem.1
      have hn0 : n ≠ 0 := by omega
      let e := n.factorization q
      let u := ordCompl[q] n
      have he_lt : e < n := Nat.factorization_lt q hn0
      have he_mem : e ∈ range (Z + 1) := mem_range.mpr (by omega)
      have hu_pos : 0 < u := Nat.ordCompl_pos q hn0
      have hu_le : u ≤ n := Nat.ordCompl_le n q
      have hu_smooth : u ∈ smoothSet Q Z := by
        refine mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega, by omega⟩, ?_⟩
        intro p hp hpu
        have hpn : p ∣ n := dvd_trans hpu (Nat.ordCompl_dvd n q)
        have hp_ins : p ∈ insert q Q := hn_mem.2 p hp hpn
        rcases mem_insert.mp hp_ins with rfl | hpQ
        · exact absurd hpu (Nat.not_dvd_ordCompl hq_prime hn0)
        · exact hpQ
      refine mem_image.mpr ⟨(e, u), mem_product.mpr ⟨he_mem, hu_smooth⟩, ?_⟩
      change q ^ (n.factorization q) * ordCompl[q] n = n
      exact Nat.ordProj_mul_ordCompl_eq_self n q
    have hstep1 : (∑ n ∈ smoothSet (insert q Q) Z, (1 : ℝ) / (n : ℝ)) ≤
        ∑ x ∈ B, (1 : ℝ) / ((g x : ℕ) : ℝ) := by
      calc (∑ n ∈ smoothSet (insert q Q) Z, (1 : ℝ) / (n : ℝ))
          ≤ ∑ n ∈ B.image g, (1 : ℝ) / (n : ℝ) :=
            sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)
        _ ≤ ∑ x ∈ B, (1 : ℝ) / ((g x : ℕ) : ℝ) :=
            sum_image_le_of_nonneg (fun _ _ => by positivity)
    have hfact : (∑ x ∈ B, (1 : ℝ) / ((g x : ℕ) : ℝ)) =
        (∑ e ∈ range (Z + 1), (1 : ℝ) / ((q ^ e : ℕ) : ℝ)) *
          (∑ u ∈ smoothSet Q Z, (1 : ℝ) / (u : ℝ)) := by
      rw [sum_product]
      dsimp only [g]
      have hinner : ∀ e : ℕ, (∑ u ∈ smoothSet Q Z, (1 : ℝ) / ((q ^ e * u : ℕ) : ℝ)) =
          ((1 : ℝ) / ((q ^ e : ℕ) : ℝ)) * ∑ u ∈ smoothSet Q Z, (1 : ℝ) / (u : ℝ) := by
        intro e
        rw [mul_sum]
        refine sum_congr rfl fun u _ => ?_
        push_cast
        ring
      simp_rw [hinner]
      rw [← sum_mul]
    have hprod_nonneg : 0 ≤ ∏ p ∈ Q, (1 : ℝ) / (1 - 1 / (p : ℝ)) := by
      refine prod_nonneg fun p hp => ?_
      have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast (hQ_sub p hp).two_le
      have hp0 : (0 : ℝ) < p := by positivity
      have hlt : 1 / (p : ℝ) < 1 := (div_lt_one hp0).mpr (by linarith)
      exact div_nonneg zero_le_one (by linarith)
    have hq_fac_nonneg : 0 ≤ (1 : ℝ) / (1 - 1 / (q : ℝ)) := by
      have hq2 : (2 : ℝ) ≤ q := by exact_mod_cast hq_prime.two_le
      have hq0 : (0 : ℝ) < q := by positivity
      have hlt : 1 / (q : ℝ) < 1 := (div_lt_one hq0).mpr (by linarith)
      exact div_nonneg zero_le_one (by linarith)
    rw [prod_insert hq_not_mem]
    calc (∑ n ∈ smoothSet (insert q Q) Z, (1 : ℝ) / (n : ℝ))
        ≤ (∑ e ∈ range (Z + 1), (1 : ℝ) / ((q ^ e : ℕ) : ℝ)) *
            (∑ u ∈ smoothSet Q Z, (1 : ℝ) / (u : ℝ)) := hstep1.trans_eq hfact
      _ ≤ ((1 : ℝ) / (1 - 1 / (q : ℝ))) * ∏ p ∈ Q, (1 : ℝ) / (1 - 1 / (p : ℝ)) :=
          mul_le_mul (geom_inv_sum_le hq_prime.two_le Z) (ih hQ_sub)
            (sum_nonneg fun _ _ => by positivity) hq_fac_nonneg

private lemma sum_telescoping_two_eq (n : ℕ) :
    ∑ m ∈ Finset.Icc 2 (n + 2), ((1 : ℝ) / ((m : ℝ) - 1) - (1 : ℝ) / (m : ℝ)) =
      1 - 1 / ((n + 2 : ℕ) : ℝ) := by
  induction n with
  | zero =>
    have h2 : Finset.Icc 2 2 = {2} := by decide
    rw [h2]
    norm_num
  | succ k ih =>
    rw [show k + 1 + 2 = (k + 2) + 1 by omega, sum_Icc_succ_top (by omega), ih]
    push_cast
    ring

private lemma sum_telescoping_two_le : ∀ Z : ℕ,
    ∑ m ∈ Finset.Icc 2 Z, ((1 : ℝ) / ((m : ℝ) - 1) - (1 : ℝ) / (m : ℝ)) ≤ 1
  | 0 | 1 => by simp
  | n + 2 => by
    rw [sum_telescoping_two_eq n]
    have : (0 : ℝ) ≤ 1 / ((n + 2 : ℕ) : ℝ) := by positivity
    linarith

private lemma sum_telescoping_three_eq (n : ℕ) :
    ∑ m ∈ Finset.Icc 3 (n + 3), ((1 : ℝ) / ((m : ℝ) - 1) - (1 : ℝ) / (m : ℝ)) =
      1 / 2 - 1 / ((n + 3 : ℕ) : ℝ) := by
  induction n with
  | zero =>
    have h3 : Finset.Icc 3 3 = {3} := by decide
    rw [h3]
    norm_num
  | succ k ih =>
    rw [show k + 1 + 3 = (k + 3) + 1 by omega, sum_Icc_succ_top (by omega), ih]
    push_cast
    ring

private lemma sum_telescoping_three_le : ∀ Z : ℕ,
    ∑ m ∈ Finset.Icc 3 Z, ((1 : ℝ) / ((m : ℝ) - 1) - (1 : ℝ) / (m : ℝ)) ≤ 1 / 2
  | 0 | 1 | 2 => by simp
  | n + 3 => by
    rw [sum_telescoping_three_eq n]
    have : (0 : ℝ) ≤ 1 / ((n + 3 : ℕ) : ℝ) := by positivity
    linarith

private lemma sum_inv_odd_primes_ge {Z : ℕ} (hZ : 3 ≤ Z) :
    log (log (Z : ℝ)) - 2 ≤
      ∑ p ∈ (Finset.Icc 3 Z).filter Nat.Prime, (1 : ℝ) / (p : ℝ) := by
  let P := (Finset.Icc 2 Z).filter Nat.Prime
  let S := (Finset.Icc 3 Z).filter Nat.Prime
  have hsmooth_all : smoothSet P Z = Finset.Icc 1 Z := by
    ext n
    simp only [smoothSet, mem_filter]
    refine ⟨fun h => h.1, fun hn => ⟨hn, fun p hp hpn => ?_⟩⟩
    have hnZ := (mem_Icc.mp hn).2
    have hn_pos : 0 < n := by have := (mem_Icc.mp hn).1; omega
    have hp_le : p ≤ Z := (Nat.le_of_dvd hn_pos hpn).trans hnZ
    exact mem_filter.mpr ⟨mem_Icc.mpr ⟨hp.two_le, hp_le⟩, hp⟩
  have hZ_r : (3 : ℝ) ≤ Z := mod_cast hZ
  have hlogZ_pos : 0 < log (Z : ℝ) := log_pos (by linarith)
  have hlog_le_harm : log (Z : ℝ) ≤ ∑ n ∈ Finset.Icc 1 Z, (1 : ℝ) / (n : ℝ) := by
    have h1 : log (Z : ℝ) ≤ log ((Z : ℝ) + 1) :=
      log_le_log (by positivity) (by linarith)
    exact h1.trans (log_succ_le_harmonic Z)
  have hharm_le_euler : (∑ n ∈ Finset.Icc 1 Z, (1 : ℝ) / (n : ℝ)) ≤
      ∏ p ∈ P, (1 : ℝ) / (1 - 1 / (p : ℝ)) := by
    rw [← hsmooth_all]
    exact smooth_harmonic_le_euler Z P (fun p hp => (mem_filter.mp hp).2)
  have heuler_le_exp : (∏ p ∈ P, (1 : ℝ) / (1 - 1 / (p : ℝ))) ≤
      exp (∑ p ∈ P, (1 : ℝ) / ((p : ℝ) - 1)) := by
    rw [exp_sum]
    refine Finset.prod_le_prod ?_ ?_
    · intro p hp
      have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast (mem_filter.mp hp).2.two_le
      have hp0 : (0 : ℝ) < p := by positivity
      have hlt : 1 / (p : ℝ) < 1 := (div_lt_one hp0).mpr (by linarith)
      exact div_nonneg zero_le_one (by linarith)
    · intro p hp
      have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast (mem_filter.mp hp).2.two_le
      have hp0 : (0 : ℝ) < p := by linarith
      have hp1 : (0 : ℝ) < (p : ℝ) - 1 := by linarith
      have hid : (1 : ℝ) / (1 - 1 / (p : ℝ)) = 1 + 1 / ((p : ℝ) - 1) := by
        field_simp
        ring
      rw [hid, add_comm]
      exact add_one_le_exp _
  have hsum_P_le : (∑ p ∈ P, (1 : ℝ) / ((p : ℝ) - 1)) ≤
      3 / 2 + ∑ p ∈ S, (1 : ℝ) / (p : ℝ) := by
    have hsplit : (∑ p ∈ P, (1 : ℝ) / ((p : ℝ) - 1)) =
        (∑ p ∈ P, (1 : ℝ) / (p : ℝ)) +
          ∑ p ∈ P, ((1 : ℝ) / ((p : ℝ) - 1) - (1 : ℝ) / (p : ℝ)) := by
      rw [← sum_add_distrib]
      refine sum_congr rfl fun p _ => by ring
    have hrem : (∑ p ∈ P, ((1 : ℝ) / ((p : ℝ) - 1) - (1 : ℝ) / (p : ℝ))) ≤ 1 := by
      have hsub : P ⊆ Finset.Icc 2 Z := filter_subset _ _
      have hnn : ∀ m ∈ Finset.Icc 2 Z, m ∉ P →
          0 ≤ (1 : ℝ) / ((m : ℝ) - 1) - (1 : ℝ) / (m : ℝ) := by
        intro m hm _
        have hm2 : (2 : ℝ) ≤ m := by exact_mod_cast (mem_Icc.mp hm).1
        have hm0 : (0 : ℝ) < m := by linarith
        have hm1 : (0 : ℝ) < (m : ℝ) - 1 := by linarith
        rw [div_sub_div _ _ hm1.ne' hm0.ne']
        exact div_nonneg (by linarith) (mul_nonneg hm1.le hm0.le)
      exact (sum_le_sum_of_subset_of_nonneg hsub hnn).trans (sum_telescoping_two_le Z)
    have hP_sub : P ⊆ insert 2 S := by
      intro p hp
      obtain ⟨hp_Icc, hp_pr⟩ := mem_filter.mp hp
      obtain ⟨hp2, hpZ⟩ := mem_Icc.mp hp_Icc
      by_cases h2 : p = 2
      · exact mem_insert.mpr (Or.inl h2)
      · exact mem_insert.mpr (Or.inr (mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega, hpZ⟩, hp_pr⟩))
    have h2_not_S : (2 : ℕ) ∉ S := by
      intro hmem
      have := (mem_Icc.mp (mem_filter.mp hmem).1).1
      omega
    have hmain : (∑ p ∈ P, (1 : ℝ) / (p : ℝ)) ≤ 1 / 2 + ∑ p ∈ S, (1 : ℝ) / (p : ℝ) := by
      calc (∑ p ∈ P, (1 : ℝ) / (p : ℝ))
          ≤ ∑ p ∈ insert 2 S, (1 : ℝ) / (p : ℝ) :=
            sum_le_sum_of_subset_of_nonneg hP_sub (fun _ _ _ => by positivity)
        _ = 1 / 2 + ∑ p ∈ S, (1 : ℝ) / (p : ℝ) := by
            rw [sum_insert h2_not_S]
            norm_num
    linarith
  have hlog_le_exp : log (Z : ℝ) ≤ exp (3 / 2 + ∑ p ∈ S, (1 : ℝ) / (p : ℝ)) :=
    (hlog_le_harm.trans hharm_le_euler).trans (heuler_le_exp.trans (exp_le_exp.mpr hsum_P_le))
  have hll : log (log (Z : ℝ)) ≤ 3 / 2 + ∑ p ∈ S, (1 : ℝ) / (p : ℝ) := by
    have h := log_le_log hlogZ_pos hlog_le_exp
    rwa [log_exp] at h
  linarith

/-! ### Part 2: Progression counts for `d ∣ 8m + k` (`Odd d`) on `Finset.range N` -/

private lemma coprime_eight_of_odd {d : ℕ} (hd : Odd d) : d.Coprime 8 := by
  have hd2 : d.Coprime 2 := by
    refine (Nat.prime_two.coprime_iff_not_dvd.mpr ?_).symm
    intro h2d
    obtain ⟨r, rfl⟩ := hd
    obtain ⟨c, hc⟩ := h2d
    omega
  simpa using (hd2.mul_right hd2).mul_right hd2

private lemma dvd_sub_of_mod_eq {a b d : ℕ} (hmod : a % d = b % d) (hle : b ≤ a) :
    d ∣ a - b := by
  have ha := Nat.div_add_mod a d
  have hb := Nat.div_add_mod b d
  refine ⟨a / d - b / d, ?_⟩
  rw [Nat.mul_sub_left_distrib]
  have hle_div : b / d ≤ a / d := Nat.div_le_div_right hle
  have hle_mul : d * (b / d) ≤ d * (a / d) := Nat.mul_le_mul_left d hle_div
  omega

private lemma prog_card_le (N k d : ℕ) (hd : Odd d) :
    ((range N).filter (fun m => d ∣ 8 * m + k)).card ≤ N / d + 1 := by
  let F := (range N).filter (fun m => d ∣ 8 * m + k)
  by_cases hne : F.Nonempty
  · let m₀ := F.min' hne
    have hm₀_mem : m₀ ∈ F := min'_mem F hne
    have hd₀ : d ∣ 8 * m₀ + k := (mem_filter.mp hm₀_mem).2
    have hcop : d.Coprime 8 := coprime_eight_of_odd hd
    let f : ℕ → ℕ := fun m => (m - m₀) / d
    have hmaps : ∀ m ∈ F, f m ∈ range (N / d + 1) := by
      intro m hm
      have hm_lt : m < N := mem_range.mp (mem_filter.mp hm).1
      have hdiff_le : m - m₀ ≤ N := by omega
      exact mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right hdiff_le))
    have hinj : Set.InjOn f F := by
      intro m₁ hm₁ m₂ hm₂ heq
      have hm₁_ge : m₀ ≤ m₁ := min'_le F m₁ hm₁
      have hm₂_ge : m₀ ≤ m₂ := min'_le F m₂ hm₂
      have hd₁ : d ∣ 8 * m₁ + k := (mem_filter.mp hm₁).2
      have hd₂ : d ∣ 8 * m₂ + k := (mem_filter.mp hm₂).2
      have hsub1 : d ∣ 8 * (m₁ - m₀) := by
        rw [show 8 * (m₁ - m₀) = (8 * m₁ + k) - (8 * m₀ + k) by omega]
        exact Nat.dvd_sub hd₁ hd₀
      have hsub2 : d ∣ 8 * (m₂ - m₀) := by
        rw [show 8 * (m₂ - m₀) = (8 * m₂ + k) - (8 * m₀ + k) by omega]
        exact Nat.dvd_sub hd₂ hd₀
      have hdvd1 : d ∣ m₁ - m₀ := hcop.dvd_of_dvd_mul_left hsub1
      have hdvd2 : d ∣ m₂ - m₀ := hcop.dvd_of_dvd_mul_left hsub2
      have he1 : m₁ - m₀ = d * f m₁ := (Nat.mul_div_cancel' hdvd1).symm
      have he2 : m₂ - m₀ = d * f m₂ := (Nat.mul_div_cancel' hdvd2).symm
      have hdiff : m₁ - m₀ = m₂ - m₀ := by rw [he1, he2, heq]
      omega
    simpa [F] using Finset.card_le_card_of_injOn f hmaps hinj
  · rw [not_nonempty_iff_eq_empty] at hne
    simp [F, hne]

private lemma exists_residue_in_block (q k d : ℕ) (hd : Odd d) :
    ∃ j : ℕ, j < d ∧ d ∣ 8 * (q * d + j) + k := by
  have hd_pos : 0 < d := by obtain ⟨r, rfl⟩ := hd; omega
  have hcop : d.Coprime 8 := coprime_eight_of_odd hd
  let g : Fin d → Fin d := fun j => ⟨(8 * (q * d + j.val) + k) % d, Nat.mod_lt _ hd_pos⟩
  have hinj : Function.Injective g := by
    intro j₁ j₂ heq
    have hmod : (8 * (q * d + j₁.val) + k) % d = (8 * (q * d + j₂.val) + k) % d :=
      congrArg Fin.val heq
    rcases le_total j₁.val j₂.val with hle | hle
    · have hdvd8 : d ∣ 8 * (j₂.val - j₁.val) := by
        have h := dvd_sub_of_mod_eq hmod.symm (by omega)
        rwa [show (8 * (q * d + j₂.val) + k) - (8 * (q * d + j₁.val) + k) =
          8 * (j₂.val - j₁.val) by omega] at h
      have hdvd : d ∣ j₂.val - j₁.val := hcop.dvd_of_dvd_mul_left hdvd8
      by_cases hdiff : j₂.val - j₁.val = 0
      · exact Fin.ext (by omega)
      · have := Nat.le_of_dvd (by omega) hdvd
        omega
    · have hdvd8 : d ∣ 8 * (j₁.val - j₂.val) := by
        have h := dvd_sub_of_mod_eq hmod (by omega)
        rwa [show (8 * (q * d + j₁.val) + k) - (8 * (q * d + j₂.val) + k) =
          8 * (j₁.val - j₂.val) by omega] at h
      have hdvd : d ∣ j₁.val - j₂.val := hcop.dvd_of_dvd_mul_left hdvd8
      by_cases hdiff : j₁.val - j₂.val = 0
      · exact Fin.ext (by omega)
      · have := Nat.le_of_dvd (by omega) hdvd
        omega
  obtain ⟨j₀, hj₀⟩ := Finite.surjective_of_injective hinj ⟨0, hd_pos⟩
  have hzero : (8 * (q * d + j₀.val) + k) % d = 0 := congrArg Fin.val hj₀
  exact ⟨j₀.val, j₀.isLt, Nat.dvd_of_mod_eq_zero hzero⟩

private lemma prog_card_ge (N k d : ℕ) (hd : Odd d) :
    N / d ≤ ((range N).filter (fun m => d ∣ 8 * m + k)).card := by
  have hd_pos : 0 < d := by obtain ⟨r, rfl⟩ := hd; omega
  let wit : ℕ → ℕ := fun q => q * d + Classical.choose (exists_residue_in_block q k d hd)
  have hwit_spec : ∀ q : ℕ,
      Classical.choose (exists_residue_in_block q k d hd) < d ∧
        d ∣ 8 * (wit q) + k :=
    fun q => Classical.choose_spec (exists_residue_in_block q k d hd)
  have hmaps : ∀ q ∈ range (N / d),
      wit q ∈ (range N).filter (fun m => d ∣ 8 * m + k) := by
    intro q hq
    have hq_lt : q < N / d := mem_range.mp hq
    have hmul_le : (N / d) * d ≤ N := Nat.div_mul_le_self N d
    have hqp1 : (q + 1) * d ≤ (N / d) * d := Nat.mul_le_mul_right d (by omega)
    have hj_lt := (hwit_spec q).1
    have hw_lt : wit q < N := by
      dsimp [wit]
      nlinarith
    exact mem_filter.mpr ⟨mem_range.mpr hw_lt, (hwit_spec q).2⟩
  have hinj : Set.InjOn wit (range (N / d)) := by
    intro q₁ _ q₂ _ heq
    have hj₁ := (hwit_spec q₁).1
    have hj₂ := (hwit_spec q₂).1
    dsimp [wit] at heq
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have : (q₁ + 1) * d ≤ q₂ * d := Nat.mul_le_mul_right d (by omega)
      nlinarith
    · have : (q₂ + 1) * d ≤ q₁ * d := Nat.mul_le_mul_right d (by omega)
      nlinarith
  have hcard := card_le_card_of_injOn wit hmaps hinj
  simpa using hcard

private lemma prog_card_real_bounds (N k d : ℕ) (hd : Odd d) :
    (N : ℝ) / (d : ℝ) - 1 ≤
      (((range N).filter (fun m => d ∣ 8 * m + k)).card : ℝ) ∧
    (((range N).filter (fun m => d ∣ 8 * m + k)).card : ℝ) ≤
      (N : ℝ) / (d : ℝ) + 1 := by
  have hd_pos_nat : 0 < d := by obtain ⟨r, rfl⟩ := hd; omega
  have hd_pos : (0 : ℝ) < d := by positivity
  constructor
  · have hge : N / d ≤ ((range N).filter (fun m => d ∣ 8 * m + k)).card :=
      prog_card_ge N k d hd
    have hge_r : ((N / d : ℕ) : ℝ) ≤
        (((range N).filter (fun m => d ∣ 8 * m + k)).card : ℝ) := mod_cast hge
    have hmod_lt : N < (N / d + 1) * d := by
      have h1 := Nat.div_add_mod N d
      have h2 := Nat.mod_lt N hd_pos_nat
      nlinarith
    have hmod_r : (N : ℝ) < (((N / d : ℕ) : ℝ) + 1) * (d : ℝ) := mod_cast hmod_lt
    have hdiv_lt : (N : ℝ) / (d : ℝ) < ((N / d : ℕ) : ℝ) + 1 := (div_lt_iff₀ hd_pos).mpr hmod_r
    linarith
  · have hle : ((range N).filter (fun m => d ∣ 8 * m + k)).card ≤ N / d + 1 :=
      prog_card_le N k d hd
    have hle_r : (((range N).filter (fun m => d ∣ 8 * m + k)).card : ℝ) ≤
        ((N / d : ℕ) : ℝ) + 1 := mod_cast hle
    have hmul_le : ((N / d : ℕ) : ℝ) * (d : ℝ) ≤ (N : ℝ) := by
      exact_mod_cast Nat.div_mul_le_self N d
    have hdiv_le : ((N / d : ℕ) : ℝ) ≤ (N : ℝ) / (d : ℝ) := (le_div_iff₀ hd_pos).mpr hmul_le
    linarith

/-! ### Part 3: Square sieve & Turán–Kubilius variance on `8m + k` -/

private lemma odd_of_prime_ge_three {p : ℕ} (hp : p.Prime) (hp3 : 3 ≤ p) : Odd p :=
  hp.odd_of_ne_two (by omega)

private lemma sum_sq_factors_le (N Z k : ℕ) (hZ : Z ≤ N / 2) :
    (∑ m ∈ range N,
      (((Finset.Icc 3 Z).filter Nat.Prime).filter (fun p => p ^ 2 ∣ 8 * m + k)).card : ℝ) ≤
        (N : ℝ) := by
  let S := (Finset.Icc 3 Z).filter Nat.Prime
  have hswap : (∑ m ∈ range N, ((S.filter (fun p => p ^ 2 ∣ 8 * m + k)).card : ℝ)) =
      ∑ p ∈ S, (((range N).filter (fun m => p ^ 2 ∣ 8 * m + k)).card : ℝ) := by
    simp only [card_filter, Nat.cast_sum, Nat.cast_ite, Nat.cast_one, Nat.cast_zero]
    exact Finset.sum_comm
  rw [hswap]
  have hterm : ∀ p ∈ S, (((range N).filter (fun m => p ^ 2 ∣ 8 * m + k)).card : ℝ) ≤
      (N : ℝ) * ((1 : ℝ) / ((p : ℝ) - 1) - (1 : ℝ) / (p : ℝ)) + 1 := by
    intro p hp
    obtain ⟨hp_Icc, hp_pr⟩ := mem_filter.mp hp
    have hp3 : 3 ≤ p := (mem_Icc.mp hp_Icc).1
    have hodd_sq : Odd (p ^ 2) := (odd_of_prime_ge_three hp_pr hp3).pow
    have hbd := (prog_card_real_bounds N k (p ^ 2) hodd_sq).2
    have hp_r : (3 : ℝ) ≤ p := mod_cast hp3
    have hp_pos : (0 : ℝ) < p := by linarith
    have hp1_pos : (0 : ℝ) < (p : ℝ) - 1 := by linarith
    have hinv_le : (1 : ℝ) / ((p ^ 2 : ℕ) : ℝ) ≤
        (1 : ℝ) / ((p : ℝ) - 1) - (1 : ℝ) / (p : ℝ) := by
      push_cast
      rw [div_sub_div _ _ hp1_pos.ne' hp_pos.ne',
        div_le_div_iff₀ (by positivity) (mul_pos hp1_pos hp_pos)]
      nlinarith
    have hmul : (N : ℝ) / ((p ^ 2 : ℕ) : ℝ) ≤
        (N : ℝ) * ((1 : ℝ) / ((p : ℝ) - 1) - (1 : ℝ) / (p : ℝ)) := by
      rw [div_eq_mul_one_div]
      exact mul_le_mul_of_nonneg_left hinv_le (Nat.cast_nonneg N)
    linarith
  have hsum_le := Finset.sum_le_sum hterm
  have hsplit : (∑ p ∈ S, ((N : ℝ) * ((1 : ℝ) / ((p : ℝ) - 1) - (1 : ℝ) / (p : ℝ)) + 1)) =
      (N : ℝ) * (∑ p ∈ S, ((1 : ℝ) / ((p : ℝ) - 1) - (1 : ℝ) / (p : ℝ))) + (S.card : ℝ) := by
    rw [sum_add_distrib, ← mul_sum, sum_const, nsmul_eq_mul, mul_one]
  have htel : (∑ p ∈ S, ((1 : ℝ) / ((p : ℝ) - 1) - (1 : ℝ) / (p : ℝ))) ≤ 1 / 2 := by
    have hsub : S ⊆ Finset.Icc 3 Z := filter_subset _ _
    have hnn : ∀ m ∈ Finset.Icc 3 Z, m ∉ S →
        0 ≤ (1 : ℝ) / ((m : ℝ) - 1) - (1 : ℝ) / (m : ℝ) := by
      intro m hm _
      have hm3 : (3 : ℝ) ≤ m := by exact_mod_cast (mem_Icc.mp hm).1
      have hm0 : (0 : ℝ) < m := by linarith
      have hm1 : (0 : ℝ) < (m : ℝ) - 1 := by linarith
      rw [div_sub_div _ _ hm1.ne' hm0.ne']
      exact div_nonneg (by linarith) (mul_nonneg hm1.le hm0.le)
    exact (sum_le_sum_of_subset_of_nonneg hsub hnn).trans (sum_telescoping_three_le Z)
  have hScard : S.card ≤ Z := by
    calc S.card ≤ (Finset.Icc 3 Z).card := card_le_card (filter_subset _ _)
      _ ≤ Z := by rw [Nat.card_Icc]; omega
  have hScard_r : (S.card : ℝ) ≤ (N : ℝ) / 2 := by
    have h1 : (S.card : ℝ) ≤ (Z : ℝ) := mod_cast hScard
    have h2 : 2 * Z ≤ N := by omega
    have h3 : 2 * (Z : ℝ) ≤ (N : ℝ) := mod_cast h2
    linarith
  have hmain : (N : ℝ) * (∑ p ∈ S, ((1 : ℝ) / ((p : ℝ) - 1) - (1 : ℝ) / (p : ℝ))) ≤
      (N : ℝ) * (1 / 2 : ℝ) :=
    mul_le_mul_of_nonneg_left htel (Nat.cast_nonneg N)
  linarith

private lemma turan_kubilius_variance_le (N Z k : ℕ) :
    let S := (Finset.Icc 3 Z).filter Nat.Prime
    let μ : ℝ := ∑ p ∈ S, (1 : ℝ) / (p : ℝ)
    (∑ m ∈ range N,
      (((S.filter (fun p => p ∣ 8 * m + k)).card : ℝ) - μ) ^ 2) ≤
      (N : ℝ) * μ + (S.card : ℝ) ^ 2 + 2 * μ * (S.card : ℝ) := by
  intro S μ
  let W : ℕ → ℝ := fun m => ((S.filter (fun p => p ∣ 8 * m + k)).card : ℝ)
  let I : ℕ → ℕ → ℝ := fun p m => if p ∣ 8 * m + k then 1 else 0
  have hW_eq : ∀ m : ℕ, W m = ∑ p ∈ S, I p m := by
    intro m
    simp only [W, I, card_filter, Nat.cast_sum, Nat.cast_ite, Nat.cast_one, Nat.cast_zero]
  have hexp : (∑ m ∈ range N, (W m - μ) ^ 2) =
      (∑ m ∈ range N, (W m) ^ 2) - 2 * μ * (∑ m ∈ range N, W m) +
        (N : ℝ) * μ ^ 2 := by
    have h1 : ∀ m : ℕ, (W m - μ) ^ 2 = (W m) ^ 2 - 2 * μ * W m + μ ^ 2 := fun m => by ring
    simp_rw [h1, sum_add_distrib, sum_sub_distrib, ← mul_sum,
      sum_const, card_range, nsmul_eq_mul]
  have hfirst : (N : ℝ) * μ - (S.card : ℝ) ≤ ∑ m ∈ range N, W m := by
    have hswap : (∑ m ∈ range N, W m) =
        ∑ p ∈ S, (((range N).filter (fun m => p ∣ 8 * m + k)).card : ℝ) := by
      simp_rw [hW_eq]
      rw [Finset.sum_comm]
      refine sum_congr rfl fun p _ => ?_
      simp only [I, card_filter, Nat.cast_sum, Nat.cast_ite, Nat.cast_one, Nat.cast_zero]
    rw [hswap]
    have hge : ∀ p ∈ S, (N : ℝ) / (p : ℝ) - 1 ≤
        (((range N).filter (fun m => p ∣ 8 * m + k)).card : ℝ) := by
      intro p hp
      obtain ⟨hp_Icc, hp_pr⟩ := mem_filter.mp hp
      exact (prog_card_real_bounds N k p
        (odd_of_prime_ge_three hp_pr (mem_Icc.mp hp_Icc).1)).1
    calc (N : ℝ) * μ - (S.card : ℝ)
        = ∑ p ∈ S, ((N : ℝ) / (p : ℝ) - 1) := by
            rw [sum_sub_distrib, sum_const, nsmul_eq_mul, mul_one]
            congr 1
            rw [mul_sum]
            refine sum_congr rfl fun p _ => by ring
      _ ≤ ∑ p ∈ S, (((range N).filter (fun m => p ∣ 8 * m + k)).card : ℝ) :=
          Finset.sum_le_sum hge
  have hsecond : (∑ m ∈ range N, (W m) ^ 2) ≤
      (N : ℝ) * μ + (N : ℝ) * μ ^ 2 + (S.card : ℝ) ^ 2 := by
    have hsq_swap : (∑ m ∈ range N, (W m) ^ 2) =
        ∑ p ∈ S, ∑ q ∈ S,
          (((range N).filter (fun m => p ∣ 8 * m + k ∧ q ∣ 8 * m + k)).card : ℝ) := by
      have hw2 : ∀ m : ℕ, (W m) ^ 2 = ∑ p ∈ S, ∑ q ∈ S, I p m * I q m := by
        intro m
        rw [sq, hW_eq, sum_mul]
        refine sum_congr rfl fun p _ => mul_sum _ _ _
      simp_rw [hw2]
      rw [Finset.sum_comm]
      refine sum_congr rfl fun p _ => ?_
      rw [Finset.sum_comm]
      refine sum_congr rfl fun q _ => ?_
      have hij : ∀ m : ℕ, I p m * I q m = if (p ∣ 8 * m + k ∧ q ∣ 8 * m + k) then 1 else 0 := by
        intro m
        by_cases hp : p ∣ 8 * m + k <;> by_cases hq : q ∣ 8 * m + k <;> simp [I, hp, hq]
      simp_rw [hij]
      simp only [card_filter, Nat.cast_sum, Nat.cast_ite, Nat.cast_one, Nat.cast_zero]
    rw [hsq_swap]
    have hpair : ∀ p ∈ S, ∀ q ∈ S,
        (((range N).filter (fun m => p ∣ 8 * m + k ∧ q ∣ 8 * m + k)).card : ℝ) ≤
          (if p = q then (N : ℝ) / (p : ℝ) else 0) + (N : ℝ) / ((p : ℝ) * (q : ℝ)) + 1 := by
      intro p hp q hq
      obtain ⟨hp_Icc, hp_pr⟩ := mem_filter.mp hp
      obtain ⟨hq_Icc, hq_pr⟩ := mem_filter.mp hq
      have hp_odd := odd_of_prime_ge_three hp_pr (mem_Icc.mp hp_Icc).1
      have hq_odd := odd_of_prime_ge_three hq_pr (mem_Icc.mp hq_Icc).1
      by_cases hpq : p = q
      · subst hpq
        have heq_f : (range N).filter (fun m => p ∣ 8 * m + k ∧ p ∣ 8 * m + k) =
            (range N).filter (fun m => p ∣ 8 * m + k) := by
          ext m; simp
        rw [heq_f, if_pos rfl]
        have hbd := (prog_card_real_bounds N k p hp_odd).2
        have hnn : (0 : ℝ) ≤ (N : ℝ) / ((p : ℝ) * (p : ℝ)) := by positivity
        linarith
      · rw [if_neg hpq]
        have hcop_pq : p.Coprime q := (Nat.coprime_primes hp_pr hq_pr).mpr hpq
        have hsub : (range N).filter (fun m => p ∣ 8 * m + k ∧ q ∣ 8 * m + k) ⊆
            (range N).filter (fun m => p * q ∣ 8 * m + k) := by
          intro m hm
          obtain ⟨hmr, hpm, hqm⟩ := mem_filter.mp hm
          exact mem_filter.mpr ⟨hmr, hcop_pq.mul_dvd_of_dvd_of_dvd hpm hqm⟩
        have hcard_le : (((range N).filter (fun m => p ∣ 8 * m + k ∧ q ∣ 8 * m + k)).card : ℝ) ≤
            (((range N).filter (fun m => p * q ∣ 8 * m + k)).card : ℝ) := by
          exact_mod_cast card_le_card hsub
        have hbd := (prog_card_real_bounds N k (p * q) (hp_odd.mul hq_odd)).2
        push_cast at hbd
        linarith
    have hsum1 : (∑ p ∈ S, ∑ q ∈ S,
        (((range N).filter (fun m => p ∣ 8 * m + k ∧ q ∣ 8 * m + k)).card : ℝ)) ≤
        ∑ p ∈ S, ∑ q ∈ S,
          ((if p = q then (N : ℝ) / (p : ℝ) else 0) + (N : ℝ) / ((p : ℝ) * (q : ℝ)) + 1) :=
      Finset.sum_le_sum fun p hp => Finset.sum_le_sum fun q hq => hpair p hp q hq
    have hrhs : (∑ p ∈ S, ∑ q ∈ S,
        ((if p = q then (N : ℝ) / (p : ℝ) else 0) + (N : ℝ) / ((p : ℝ) * (q : ℝ)) + 1)) =
        (N : ℝ) * μ + (N : ℝ) * μ ^ 2 + (S.card : ℝ) ^ 2 := by
      simp_rw [sum_add_distrib]
      have hd : (∑ x ∈ S, ∑ y ∈ S, if x = y then (N : ℝ) / (x : ℝ) else 0) = (N : ℝ) * μ := by
        have hin : ∀ x ∈ S, (∑ y ∈ S, if x = y then (N : ℝ) / (x : ℝ) else 0) =
            (N : ℝ) / (x : ℝ) := by
          intro x hx
          simp [hx]
        rw [sum_congr rfl hin, mul_sum]
        refine sum_congr rfl fun x _ => by ring
      have hoff : (∑ x ∈ S, ∑ y ∈ S, (N : ℝ) / ((x : ℝ) * (y : ℝ))) = (N : ℝ) * μ ^ 2 := by
        have hrew : ∀ x y : ℕ, (N : ℝ) / ((x : ℝ) * (y : ℝ)) =
            (N : ℝ) * (((1 : ℝ) / (x : ℝ)) * ((1 : ℝ) / (y : ℝ))) := fun x y => by ring
        simp_rw [hrew, ← mul_sum]
        rw [← sum_mul]
        dsimp only [μ]
        ring
      have h1s : (∑ _x ∈ S, ∑ _y ∈ S, (1 : ℝ)) = (S.card : ℝ) ^ 2 := by
        simp [sq, nsmul_eq_mul]
      rw [hd, hoff, h1s]
    linarith
  have hμ_nn : 0 ≤ μ := sum_nonneg fun _ _ => by positivity
  have hmul_first : 2 * μ * ((N : ℝ) * μ - (S.card : ℝ)) ≤
      2 * μ * (∑ m ∈ range N, W m) :=
    mul_le_mul_of_nonneg_left hfirst (by positivity)
  nlinarith

/-! ### Part 4: Scale estimates for `Z = Nat.sqrt (Nat.sqrt N)` and final assembly -/

private lemma exp_nat_ge_two_pow (n : ℕ) : (2 : ℝ) ^ n ≤ exp (n : ℝ) := by
  have h2 : (2 : ℝ) ≤ exp 1 := by linarith [add_one_le_exp (1 : ℝ)]
  calc (2 : ℝ) ^ n ≤ (exp 1) ^ n := pow_le_pow_left₀ (by positivity) h2 n
    _ = exp (n : ℝ) := by rw [← exp_nat_mul, mul_one]

private lemma z_fourth_bounds {x : ℝ} (hx : 100000 ≤ x) :
    17 ≤ Nat.sqrt (Nat.sqrt (⌊x⌋₊ + 1)) ∧
      (Nat.sqrt (Nat.sqrt (⌊x⌋₊ + 1))) ^ 4 ≤ ⌊x⌋₊ + 1 ∧
      x ≤ 16 * ((Nat.sqrt (Nat.sqrt (⌊x⌋₊ + 1)) : ℕ) : ℝ) ^ 4 := by
  set N := ⌊x⌋₊ + 1
  set Z := Nat.sqrt (Nat.sqrt N)
  have hx_nn : 0 ≤ x := by linarith
  have hN_ge : 100000 ≤ N := by
    have : 100000 ≤ ⌊x⌋₊ := Nat.le_floor hx
    omega
  have hs1 : 316 ≤ Nat.sqrt N := Nat.le_sqrt.mpr ((by norm_num : 316 * 316 ≤ 100000).trans hN_ge)
  have hZ17 : 17 ≤ Z := Nat.le_sqrt.mpr ((by norm_num : 17 * 17 ≤ 316).trans hs1)
  have hZ2_le : Z * Z ≤ Nat.sqrt N := Nat.sqrt_le (Nat.sqrt N)
  have hs_le : Nat.sqrt N * Nat.sqrt N ≤ N := Nat.sqrt_le N
  have hZ4_le : Z ^ 4 ≤ N := by
    calc Z ^ 4 = (Z * Z) * (Z * Z) := by ring
      _ ≤ Nat.sqrt N * Nat.sqrt N := Nat.mul_le_mul hZ2_le hZ2_le
      _ ≤ N := hs_le
  have hlt1 : N < (Nat.sqrt N + 1) * (Nat.sqrt N + 1) := Nat.lt_succ_sqrt N
  have hlt2 : Nat.sqrt N < (Z + 1) * (Z + 1) := Nat.lt_succ_sqrt (Nat.sqrt N)
  have hle_s : Nat.sqrt N + 1 ≤ (Z + 1) * (Z + 1) := by omega
  have hN_le : N ≤ ((Z + 1) * (Z + 1)) * ((Z + 1) * (Z + 1)) :=
    le_of_lt (lt_of_lt_of_le hlt1 (Nat.mul_le_mul hle_s hle_s))
  have h16 : ((Z + 1) * (Z + 1)) * ((Z + 1) * (Z + 1)) ≤ 16 * Z ^ 4 := by
    have hz2 : Z + 1 ≤ 2 * Z := by omega
    have hsq : (Z + 1) * (Z + 1) ≤ (2 * Z) * (2 * Z) := Nat.mul_le_mul hz2 hz2
    calc ((Z + 1) * (Z + 1)) * ((Z + 1) * (Z + 1))
        ≤ ((2 * Z) * (2 * Z)) * ((2 * Z) * (2 * Z)) := Nat.mul_le_mul hsq hsq
      _ = 16 * Z ^ 4 := by ring
  have hx_lt_N : x < (N : ℝ) := by
    change x < ((⌊x⌋₊ + 1 : ℕ) : ℝ)
    push_cast
    exact Nat.lt_floor_add_one x
  have hN_le_r : (N : ℝ) ≤ 16 * (Z : ℝ) ^ 4 := by exact_mod_cast (hN_le.trans h16)
  exact ⟨hZ17, hZ4_le, hx_lt_N.le.trans hN_le_r⟩

theorem normal_order_sieve :
    ∀ᶠ x : ℝ in atTop, ∀ (k B : ℕ), Odd k → (k : ℝ) ≤ x →
      (B : ℝ) ≤ (1 / 2 : ℝ) * log (log x) →
      (({m : ℕ | (m : ℝ) ≤ x ∧
          ({p : ℕ | Nat.Prime p ∧ p ≠ 2 ∧ p ∣ 8 * m + k ∧ ¬ p ^ 2 ∣ 8 * m + k}.ncard < B)}.ncard : ℝ)
        ≤ x / 8) := by
  have htend_ll : Tendsto (fun x : ℝ => log (log x)) atTop atTop :=
    tendsto_log_atTop.comp tendsto_log_atTop
  filter_upwards [eventually_ge_atTop (100000 : ℝ),
    htend_ll.eventually_ge_atTop (1030 : ℝ)] with x hx1 hllx
  intro k B hk _hkx hB
  obtain ⟨hZ17, hZ4_le, hx_le_16Z4⟩ := z_fourth_bounds hx1
  set N := ⌊x⌋₊ + 1
  set Z := Nat.sqrt (Nat.sqrt N)
  let S := (Finset.Icc 3 Z).filter Nat.Prime
  let μ : ℝ := ∑ p ∈ S, (1 : ℝ) / (p : ℝ)
  -- Step 1: Lower bound `μ ≥ Real.log (Real.log x) - 5 ≥ 1025`
  have hlog16 : log 16 ≤ 4 := by
    have h16 : (16 : ℝ) ≤ exp 4 := by
      calc (16 : ℝ) = (2 : ℝ) ^ 4 := by norm_num
        _ ≤ exp (4 : ℕ) := exp_nat_ge_two_pow 4
        _ = exp 4 := by norm_num
    have h := log_le_log (by positivity) h16
    rwa [log_exp] at h
  have hlog8 : log 8 ≤ 3 := by
    have h8 : (8 : ℝ) ≤ exp 3 := by
      calc (8 : ℝ) = (2 : ℝ) ^ 3 := by norm_num
        _ ≤ exp (3 : ℕ) := exp_nat_ge_two_pow 3
        _ = exp 3 := by norm_num
    have h := log_le_log (by positivity) h8
    rwa [log_exp] at h
  have hlogx_pos : 0 < log x := log_pos (by linarith)
  have hlogx_ge : 1030 ≤ log x := by
    have h1 : 1030 ≤ exp 1030 := by linarith [add_one_le_exp (1030 : ℝ)]
    have h2 : exp 1030 ≤ exp (log (log x)) := exp_le_exp.mpr hllx
    rw [exp_log hlogx_pos] at h2
    linarith
  have hZ_pos : (0 : ℝ) < Z := by exact_mod_cast (by omega : 0 < Z)
  have hlogx_le_Z : log x ≤ 4 + 4 * log (Z : ℝ) := by
    have h := log_le_log (by linarith) hx_le_16Z4
    rw [log_mul (by positivity) (by positivity), log_pow] at h
    push_cast at h
    linarith
  have hlogZ_ge : log x / 8 ≤ log (Z : ℝ) := by linarith
  have hllZ_ge : log (log x) - 3 ≤ log (log (Z : ℝ)) := by
    have h := log_le_log (by positivity) hlogZ_ge
    rw [log_div hlogx_pos.ne' (by positivity)] at h
    linarith
  have hμ_ge_ll : log (log x) - 5 ≤ μ := by
    have h := sum_inv_odd_primes_ge (by omega : 3 ≤ Z)
    linarith
  have hμ_ge : 1025 ≤ μ := by linarith
  -- Step 2: Reduce target `Set.ncard` to a subset of `Finset.range N`
  let W : ℕ → ℕ := fun m => (S.filter (fun p => p ∣ 8 * m + k)).card
  let Q : ℕ → ℕ := fun m => (S.filter (fun p => p ^ 2 ∣ 8 * m + k)).card
  let badSq := (range N).filter (fun m => 32 ≤ Q m)
  let badTK := (range N).filter (fun m => (W m : ℝ) ≤ (B : ℝ) + 32)
  have htarget_sub :
      {m : ℕ | (m : ℝ) ≤ x ∧
        ({p : ℕ | Nat.Prime p ∧ p ≠ 2 ∧ p ∣ 8 * m + k ∧ ¬ p ^ 2 ∣ 8 * m + k}.ncard < B)} ⊆
        ((badSq ∪ badTK : Finset ℕ) : Set ℕ) := by
    intro m ⟨hmx, hncard_lt⟩
    have hm_le_fl : m ≤ ⌊x⌋₊ := Nat.le_floor hmx
    have hm_mem : m ∈ range N := mem_range.mpr (by omega)
    by_cases hsq : 32 ≤ Q m
    · exact mem_coe.mpr (mem_union.mpr (Or.inl (mem_filter.mpr ⟨hm_mem, hsq⟩)))
    · refine mem_coe.mpr (mem_union.mpr (Or.inr (mem_filter.mpr ⟨hm_mem, ?_⟩)))
      let G := S.filter (fun p => p ∣ 8 * m + k ∧ ¬ p ^ 2 ∣ 8 * m + k)
      have hfin_outer : ({p : ℕ | Nat.Prime p ∧ p ≠ 2 ∧ p ∣ 8 * m + k ∧ ¬ p ^ 2 ∣ 8 * m + k}).Finite := by
        refine (Set.finite_le_nat (8 * m + k)).subset ?_
        intro p hp
        have hk_pos : 0 < 8 * m + k := by obtain ⟨r, rfl⟩ := hk; omega
        exact Nat.le_of_dvd hk_pos hp.2.2.1
      have hG_sub : (G : Set ℕ) ⊆
          {p : ℕ | Nat.Prime p ∧ p ≠ 2 ∧ p ∣ 8 * m + k ∧ ¬ p ^ 2 ∣ 8 * m + k} := by
        intro p hp
        obtain ⟨hpS, hd1, hd2⟩ := mem_filter.mp (mem_coe.mp hp)
        obtain ⟨hp_Icc, hp_pr⟩ := mem_filter.mp hpS
        have hp3 : 3 ≤ p := (mem_Icc.mp hp_Icc).1
        exact ⟨hp_pr, by omega, hd1, hd2⟩
      have hG_le : G.card ≤
          {p : ℕ | Nat.Prime p ∧ p ≠ 2 ∧ p ∣ 8 * m + k ∧ ¬ p ^ 2 ∣ 8 * m + k}.ncard := by
        have h := Set.ncard_le_ncard hG_sub hfin_outer
        rwa [Set.ncard_coe_finset] at h
      have hW_sub : S.filter (fun p => p ∣ 8 * m + k) ⊆
          G ∪ S.filter (fun p => p ^ 2 ∣ 8 * m + k) := by
        intro p hp
        obtain ⟨hpS, hpd⟩ := mem_filter.mp hp
        by_cases hp2 : p ^ 2 ∣ 8 * m + k
        · exact mem_union.mpr (Or.inr (mem_filter.mpr ⟨hpS, hp2⟩))
        · exact mem_union.mpr (Or.inl (mem_filter.mpr ⟨hpS, hpd, hp2⟩))
      have hW_le : W m ≤ G.card + Q m :=
        (card_le_card hW_sub).trans (card_union_le _ _)
      have hW_nat : W m ≤ B + 32 := by omega
      exact_mod_cast hW_nat
  have hncard_le : ({m : ℕ | (m : ℝ) ≤ x ∧
      ({p : ℕ | Nat.Prime p ∧ p ≠ 2 ∧ p ∣ 8 * m + k ∧ ¬ p ^ 2 ∣ 8 * m + k}.ncard < B)}.ncard : ℝ) ≤
      (badSq.card : ℝ) + (badTK.card : ℝ) := by
    have h1 := Set.ncard_le_ncard htarget_sub (finite_toSet _)
    rw [Set.ncard_coe_finset] at h1
    have h2 : (badSq ∪ badTK).card ≤ badSq.card + badTK.card := card_union_le _ _
    exact_mod_cast (h1.trans h2)
  -- Step 3: Bound `badSq.card ≤ N / 32`
  have hZ4_expand : Z ^ 4 = (Z * Z) * (Z * Z) := by ring
  have hZ2_ge : 289 ≤ Z * Z := by nlinarith
  have hZ_half : Z ≤ N / 2 := by
    have : 2 * Z ≤ Z ^ 4 := by nlinarith
    omega
  have hbadSq_le : 32 * (badSq.card : ℝ) ≤ (N : ℝ) := by
    calc 32 * (badSq.card : ℝ)
        = ∑ _m ∈ badSq, (32 : ℝ) := by rw [sum_const, nsmul_eq_mul, mul_comm]
      _ ≤ ∑ m ∈ badSq, (Q m : ℝ) :=
          Finset.sum_le_sum fun m hm => by exact_mod_cast (mem_filter.mp hm).2
      _ ≤ ∑ m ∈ range N, (Q m : ℝ) :=
          sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => by positivity)
      _ ≤ (N : ℝ) := sum_sq_factors_le N Z k hZ_half
  -- Step 4: Bound `badTK.card ≤ N / 32` via Turán–Kubilius variance
  have hScard_Z : S.card ≤ Z := by
    calc S.card ≤ (Finset.Icc 3 Z).card := card_le_card (filter_subset _ _)
      _ ≤ Z := by rw [Nat.card_Icc]; omega
  have hμ_le_Z : μ ≤ (Z : ℝ) := by
    calc μ ≤ ∑ _p ∈ S, (1 : ℝ) := by
          refine Finset.sum_le_sum fun p hp => ?_
          have hp3 : (3 : ℝ) ≤ p := by exact_mod_cast (mem_Icc.mp (mem_filter.mp hp).1).1
          rw [div_le_one (by linarith)]
          linarith
      _ = (S.card : ℝ) := by simp
      _ ≤ (Z : ℝ) := mod_cast hScard_Z
  have hvar_err : (S.card : ℝ) ^ 2 + 2 * μ * (S.card : ℝ) ≤ (N : ℝ) * μ := by
    have hSc_r : (S.card : ℝ) ≤ (Z : ℝ) := mod_cast hScard_Z
    have h3Z2_nat : 3 * (Z * Z) ≤ N := by nlinarith
    have h3Z2 : 3 * (Z : ℝ) ^ 2 ≤ (N : ℝ) := by
      have : 3 * ((Z : ℝ) * (Z : ℝ)) ≤ (N : ℝ) := mod_cast h3Z2_nat
      linarith [show (Z : ℝ) ^ 2 = (Z : ℝ) * (Z : ℝ) by ring]
    have hSc_nn : (0 : ℝ) ≤ S.card := Nat.cast_nonneg _
    nlinarith
  have hvar : (∑ m ∈ range N, ((W m : ℝ) - μ) ^ 2) ≤ 2 * (N : ℝ) * μ := by
    have hv := turan_kubilius_variance_le N Z k
    dsimp only [S, μ] at hv
    linarith
  have hgap : (1 / 4 : ℝ) * μ ≤ μ - ((B : ℝ) + 32) := by linarith
  have hbadTK_sq : (badTK.card : ℝ) * ((1 / 16 : ℝ) * μ ^ 2) ≤ 2 * (N : ℝ) * μ := by
    calc (badTK.card : ℝ) * ((1 / 16 : ℝ) * μ ^ 2)
        = ∑ _m ∈ badTK, ((1 / 16 : ℝ) * μ ^ 2) := by rw [sum_const, nsmul_eq_mul]
      _ ≤ ∑ m ∈ badTK, ((W m : ℝ) - μ) ^ 2 := by
          refine Finset.sum_le_sum fun m hm => ?_
          have hWm : (W m : ℝ) ≤ (B : ℝ) + 32 := (mem_filter.mp hm).2
          have hdiff : (1 / 4 : ℝ) * μ ≤ μ - (W m : ℝ) := by linarith
          nlinarith
      _ ≤ ∑ m ∈ range N, ((W m : ℝ) - μ) ^ 2 :=
          sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => sq_nonneg _)
      _ ≤ 2 * (N : ℝ) * μ := hvar
  have hbadTK_le : 32 * (badTK.card : ℝ) ≤ (N : ℝ) := by
    have h1 : (badTK.card : ℝ) * μ ≤ 32 * (N : ℝ) := by nlinarith
    have h2 : (badTK.card : ℝ) * 1024 ≤ (badTK.card : ℝ) * μ :=
      mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg _)
    linarith
  -- Step 5: Conclude `(badSq.card + badTK.card) ≤ N / 16 ≤ x / 8`
  have hN_le_2x : (N : ℝ) ≤ 2 * x := by
    have hfl : (⌊x⌋₊ : ℝ) ≤ x := Nat.floor_le (by linarith)
    dsimp [N]
    push_cast
    linarith
  linarith

end PartitionTuranKubilius

theorem OMA.solution :
    OMA.R_PartitionParity_bellaiche_nicolas_even_R2_H2_R1.H2 :=
  PartitionTuranKubilius.normal_order_sieve
