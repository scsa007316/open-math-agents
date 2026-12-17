import OMAStatements.S_mo_265784
import Mathlib
open Real
open Finset

/-! Use Mathlib's pointwise finite sumsets for the counting obstruction. Membership
of a list sum comes from `Finset.mem_nsmul`, and zero-padding from sumset monotonicity. -/
open scoped Pointwise

namespace OMA.P_mo_265784

open OMA.S_mo_265784

noncomputable def c (n : ℕ) : ℕ := ⌊(n : ℝ) ^ log n⌋₊

noncomputable def d (n : ℕ) : ℕ := if n = 0 then 0 else c n

lemma c_mono {a b : ℕ} (ha : 1 ≤ a) (hab : a ≤ b) : c a ≤ c b := by
  unfold c
  apply Nat.floor_le_floor
  have ha' : (1 : ℝ) ≤ a := mod_cast ha
  have hab' : (a : ℝ) ≤ b := mod_cast hab
  have hl : 0 ≤ log a := log_nonneg ha'
  calc (a : ℝ) ^ log a ≤ (b : ℝ) ^ log a :=
        rpow_le_rpow (by linarith) hab' hl
    _ ≤ (b : ℝ) ^ log b :=
        rpow_le_rpow_of_exponent_le (by linarith)
          (log_le_log (by linarith) hab')

lemma c_big (h N₀ : ℕ) :
    (3 ^ (h + 1) * (N₀ + 2)) ^ (h + 1) ≤ c (3 ^ (h + 1) * (N₀ + 2)) := by
  unfold c
  apply Nat.le_floor
  set L : ℕ := 3 ^ (h + 1) * (N₀ + 2) with hL
  have hL3 : 3 ^ (h + 1) ≤ L := Nat.le_mul_of_pos_right _ (by omega)
  have hL3' : ((3 : ℝ) ^ (h + 1)) ≤ (L : ℝ) := mod_cast hL3
  have h3pos : (0 : ℝ) < 3 ^ (h + 1) := by positivity
  have hlog3 : 1 < log 3 := by
    rw [lt_log_iff_exp_lt (by norm_num)]
    have := exp_one_lt_d9
    linarith
  have hlogL : ((h + 1 : ℕ) : ℝ) ≤ log L := by
    calc ((h + 1 : ℕ) : ℝ) ≤ (h + 1 : ℕ) * log 3 := by
          have : (0 : ℝ) ≤ ((h + 1 : ℕ) : ℝ) := by positivity
          nlinarith
      _ = log ((3 : ℝ) ^ (h + 1)) := by rw [log_pow]
      _ ≤ log L := log_le_log h3pos hL3'
  have hL1 : (1 : ℝ) ≤ L := by
    have : (1 : ℝ) ≤ 3 ^ (h + 1) := one_le_pow₀ (by norm_num)
    linarith
  push_cast
  rw [← rpow_natCast]
  exact rpow_le_rpow_of_exponent_le hL1 (by exact_mod_cast hlogL)

lemma sum_mem (T : Finset ℕ) (h0 : 0 ∈ T) (l : List ℕ) (hl : ∀ x ∈ l, x ∈ T)
    (k : ℕ) (hk : l.length ≤ k) : l.sum ∈ k • T := by
  apply nsmul_subset_nsmul_right h0 hk
  exact mem_nsmul.2 ⟨fun i => ⟨l.get i, hl _ (List.get_mem _ _)⟩, by simp⟩

end OMA.P_mo_265784

open OMA.S_mo_265784 OMA.P_mo_265784 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_265784.main) := by
  rintro ⟨h, N₀, hb⟩
  set L : ℕ := 3 ^ (h + 1) * (N₀ + 2) with hL
  have hLN : N₀ + 2 ≤ L := Nat.le_mul_of_pos_left _ (by positivity)
  set T : Finset ℕ := (range L).image d with hT
  have h0 : 0 ∈ T := mem_image.2 ⟨0, by simp; omega, by simp [d]⟩
  have hTc : T.card ≤ L := by
    calc T.card ≤ (range L).card := card_image_le
      _ = L := card_range L
  have hsub : Finset.Ico N₀ (c L) ⊆ h • T := by
    intro m hm
    rw [mem_Ico] at hm
    obtain ⟨l, hlen, hC, hsum⟩ := hb m hm.1
    rw [← hsum]
    apply sum_mem T h0 l _ h hlen
    intro x hx
    obtain ⟨n, hn1, rfl⟩ := hC x hx
    have hxle : ⌊(n : ℝ) ^ log n⌋₊ ≤ m := hsum ▸ List.le_sum_of_mem hx
    have hnL : n < L := by
      by_contra hcon
      have := c_mono (a := L) (by omega) (not_lt.1 hcon)
      have hcn : c n = ⌊(n : ℝ) ^ log n⌋₊ := rfl
      omega
    refine mem_image.2 ⟨n, mem_range.2 hnL, ?_⟩
    simp [d, c, show n ≠ 0 by omega]
  have hcard := card_le_card hsub
  rw [Nat.card_Ico] at hcard
  have h1 := card_nsmul_le (s := T) (n := h)
  have h2 : T.card ^ h ≤ L ^ h := Nat.pow_le_pow_left hTc h
  have h3 := c_big h N₀
  rw [← hL] at h3
  have h4 : L ^ h + N₀ + 1 ≤ L ^ (h + 1) := by
    have hLh : 1 ≤ L ^ h := Nat.one_le_pow _ _ (by omega)
    rw [pow_succ]
    nlinarith
  omega
