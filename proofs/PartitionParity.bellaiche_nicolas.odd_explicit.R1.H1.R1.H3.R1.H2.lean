import OMAReductions.R_PartitionParity_bellaiche_nicolas_odd_explicit_R1_H1_R1_H3_R1
import Mathlib
open Real
open Finset

namespace PP85Transfer

theorem inner_le (N p : ℕ) (M : ℕ) (hN : N ≠ 0) (hp : p.Prime) (y : ℝ) (hNy : (N : ℝ) ≤ y) :
    ∑ k ∈ range M, (if Odd k ∧ p ^ k ≤ N then log (p : ℝ) else 0) ≤ log y := by
  have hp1 : 1 < p := hp.one_lt
  rw [← sum_filter, sum_const, nsmul_eq_mul]
  have hcard : ((range M).filter (fun k => Odd k ∧ p ^ k ≤ N)).card ≤ Nat.log p N := by
    calc ((range M).filter (fun k => Odd k ∧ p ^ k ≤ N)).card
        ≤ (Finset.Icc 1 (Nat.log p N)).card := card_le_card (fun k hk => by
          rw [mem_filter] at hk
          rw [mem_Icc]
          exact ⟨hk.2.1.pos, Nat.le_log_of_pow_le hp1 hk.2.2⟩)
      _ = Nat.log p N := by simp
  have hlogp : 0 ≤ log (p : ℝ) := log_natCast_nonneg p
  have hpos : (0 : ℝ) < (p : ℝ) ^ Nat.log p N := pow_pos (by exact_mod_cast hp.pos) _
  have hle : (p : ℝ) ^ Nat.log p N ≤ y :=
    le_trans (by exact_mod_cast Nat.pow_log_le_self p hN) hNy
  calc (((range M).filter (fun k => Odd k ∧ p ^ k ≤ N)).card : ℝ) * log (p : ℝ)
      ≤ (Nat.log p N : ℝ) * log (p : ℝ) :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) hlogp
    _ = log ((p : ℝ) ^ Nat.log p N) := by rw [log_pow]
    _ ≤ log y := log_le_log hpos hle

theorem transfer (y : ℝ) (hy : 8000000000 ≤ y)
    (h : 0.2495 * y ≤
      ∑ p ∈ (range (⌊y⌋₊ + 1)).filter (fun p => Nat.Prime p ∧ p % 8 = 5),
        ∑ k ∈ range (Nat.log 2 ⌊y⌋₊ + 1),
          (if Odd k ∧ p ^ k ≤ ⌊y⌋₊ then log (p : ℝ) else 0)) :
    0.249 * y / log y ≤
      (({p : ℕ | (p : ℝ) ≤ y ∧ Nat.Prime p ∧ p % 8 = 5}.ncard : ℕ) : ℝ) := by
  have hy0 : (0 : ℝ) < y := by linarith
  have hN1 : 1 ≤ ⌊y⌋₊ := Nat.le_floor (by
    norm_num
    linarith)
  have hNy : ((⌊y⌋₊ : ℕ) : ℝ) ≤ y := Nat.floor_le hy0.le
  have hL : 0 < log y := log_pos (by linarith)
  have hset : {p : ℕ | (p : ℝ) ≤ y ∧ Nat.Prime p ∧ p % 8 = 5} =
      ↑((range (⌊y⌋₊ + 1)).filter (fun p => Nat.Prime p ∧ p % 8 = 5)) := by
    ext p
    simp only [Set.mem_setOf_eq, coe_filter, mem_range, Nat.lt_succ_iff]
    rw [Nat.le_floor_iff hy0.le]
  rw [hset, Set.ncard_coe_finset]
  have hsum := sum_le_sum (s := (range (⌊y⌋₊ + 1)).filter
      (fun p => Nat.Prime p ∧ p % 8 = 5))
    (f := fun p => ∑ k ∈ range (Nat.log 2 ⌊y⌋₊ + 1),
          (if Odd k ∧ p ^ k ≤ ⌊y⌋₊ then log (p : ℝ) else 0))
    (g := fun _ => log y)
    (fun p hp => inner_le ⌊y⌋₊ p _ (by omega) (mem_filter.mp hp).2.1 y hNy)
  rw [sum_const, nsmul_eq_mul] at hsum
  rw [div_le_iff₀ hL]
  linarith

end PP85Transfer

open PP85Transfer in
theorem OMA.solution : OMA.R_PartitionParity_bellaiche_nicolas_odd_explicit_R1_H1_R1_H3_R1.H2 := by
  exact fun y hy h => transfer y hy h
