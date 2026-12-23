import OMAStatements.S_mo_478343
import Mathlib

open Finset OMA.S_mo_478343

private def blocks (m : ℕ) : Finset ℕ :=
  (range m).biUnion fun j => Ico (2 * m * j + 1) (2 * m * j + m + 1)

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_478343.main) := by
  intro h
  obtain ⟨b, hb, hgood⟩ := h (1 / 2) (by norm_num)
  let m : ℕ := ⌈1 / b⌉₊ + 1
  have hm1 : 1 ≤ m := Nat.le_add_left 1 _
  have hb1 : 1 / b ≤ (⌈1 / b⌉₊ : ℝ) := Nat.le_ceil _
  have hsub : blocks m ⊆ Icc 1 (2 * m * m) := fun x hx => by
    obtain ⟨j, hj, hx⟩ := mem_biUnion.mp hx
    rw [mem_range] at hj; rw [mem_Ico] at hx; rw [mem_Icc]
    exact ⟨by omega, by have := Nat.mul_le_mul_left (2 * m) hj; nlinarith⟩
  have hcardA : (blocks m).card = m * m := by
    rw [blocks, card_biUnion]
    · simp
    · intro i _ j _ hij
      dsimp only [Function.onFun]; rw [disjoint_iff_ne]; intro x hx y hy
      rw [mem_Ico] at hx hy
      rcases Nat.lt_or_gt_of_ne hij with hlt | hgt
      · have := Nat.mul_le_mul_left (2 * m) hlt; nlinarith
      · have := Nat.mul_le_mul_left (2 * m) hgt; nlinarith
  obtain ⟨I, hIA, hIc, hIg⟩ := hgood (2 * m * m) (by nlinarith) (blocks m) hsub
    (by rw [hcardA]; push_cast; nlinarith)
  have hbig : (m : ℝ) < b * ((2 * m * m : ℕ) : ℝ) := by
    have hbL : 1 < (m : ℝ) * b := (div_lt_iff₀ hb).mp (show 1 / b < (m : ℝ) by dsimp [m]; push_cast; linarith)
    have hm0 : (0 : ℝ) < m := by exact_mod_cast hm1
    push_cast; nlinarith
  rcases I.eq_empty_or_nonempty with rfl | hIne
  · simp only [card_empty, Nat.cast_zero] at hIc
    have : (0 : ℝ) < m := by exact_mod_cast hm1
    linarith
  obtain ⟨j, _, hj⟩ := mem_biUnion.mp (hIA (I.min'_mem hIne))
  rw [mem_Ico] at hj
  let u := 2 * m * j + m
  have hIsub : I ⊆ Ico (2 * m * j + 1) (u + 1) := by
    intro z hz
    refine mem_Ico.mpr ⟨hj.1.trans (I.min'_le z hz), ?_⟩
    by_contra! h
    let S := I.filter (u < ·)
    let P := I.filter (· ≤ u)
    have hs : S.Nonempty := ⟨z, mem_filter.mpr ⟨hz, h⟩⟩
    have hp : P.Nonempty := ⟨_, mem_filter.mpr ⟨I.min'_mem hIne, Nat.le_of_lt_succ hj.2⟩⟩
    let x := P.max' hp
    let y := S.min' hs
    obtain ⟨hx, hxu⟩ := mem_filter.mp (P.max'_mem hp)
    obtain ⟨hy, huy⟩ := mem_filter.mp (S.min'_mem hs)
    have hxy : x < y := hxu.trans_lt huy
    have hgap := hIg x hx y hy hxy (by
      rintro t ht ⟨hxt, hty⟩
      rcases le_or_gt t u with hl | hr
      · exact hxt.not_ge (P.le_max' t (mem_filter.mpr ⟨ht, hl⟩))
      · exact hty.not_ge (S.min'_le t (mem_filter.mpr ⟨ht, hr⟩)))
    obtain ⟨k, _, hk⟩ := mem_biUnion.mp (hIA hy)
    rw [mem_Ico] at hk
    have hjk : j < k := by
      by_contra! hkj
      have := Nat.mul_le_mul_left (2 * m) hkj
      unfold u at huy
      omega
    have hdist : m < y - x := by
      have hm := Nat.mul_le_mul_left (2 * m) hjk
      rw [Nat.mul_succ] at hm
      unfold u at hxu
      omega
    have : ((y - x : ℕ) : ℝ) ≤ ⌈1 / b⌉₊ := by rw [Nat.cast_sub hxy.le]; linarith
    exact hdist.not_ge ((Nat.cast_le.mp this).trans (Nat.le_succ _))
  have hIcard : (I.card : ℝ) ≤ m := by
    exact_mod_cast (card_le_card hIsub).trans_eq (by simp [u])
  linarith
