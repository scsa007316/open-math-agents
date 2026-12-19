import OMAReductions.R_Erdos142_erdos_142_variants_lower_R11_H2_R2_H1_R1
open Finset (Icc mem_Icc mem_filter mem_sdiff sum_le_sum univ)

/-! Average translated digit sums after discarding the lower boundary of the interval. -/

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R11_H2_R2_H1_R1.H2 := by
  classical
  intro k n hk δ hδ
  obtain ⟨j, hj⟩ := pow_unbounded_of_one_lt ((n * k : ℕ) / (δ / 2) : ℝ)
    (by norm_num : (1 : ℝ) < 4)
  have hbound := (div_lt_iff₀ (show 0 < δ / 2 by positivity)).mp hj
  let N := 4 ^ j
  let D := n * k
  let d (w : Fin n → Fin k) := ∑ p, (w p : ℕ)
  have hd (w) : d w ≤ D := by
    calc
      _ ≤ ∑ _p : Fin n, k := sum_le_sum fun p _ => (w p).isLt.le
      _ = _ := by simp [D]
  refine ⟨j, ?_⟩
  intro S hS hcard
  let T := S \ Icc 1 D
  have hsmall : S.card ≤ T.card + D := by
    have h := Finset.card_le_card (show S ⊆ T ∪ Icc 1 D by
      intro x hx
      by_cases h : x ∈ Icc 1 D <;> simp [T, hx, h])
    exact h.trans (by simpa using Finset.card_union_le T (Icc 1 D))
  have hlarge : δ / 2 * (N : ℝ) < T.card := by
    have h : (S.card : ℝ) ≤ T.card + D := mod_cast hsmall
    dsimp [D, N] at *
    push_cast at *
    linarith
  let U : Finset (Fin n → Fin k) := univ
  let A (b : ℕ) := U.filter fun w => b + d w ∈ S
  have hcol (w) : T.card ≤ ((Icc 1 N).filter fun b => b + d w ∈ S).card := by
    apply Finset.card_le_card_of_injOn (fun x => x - d w)
    · intro x hx
      obtain ⟨hs, hout⟩ := mem_sdiff.mp hx
      obtain ⟨hx1, hxN⟩ := mem_Icc.mp (hS hs)
      have hD : D < x := by simpa [mem_Icc, hx1] using hout
      have hw := hd w
      have he : x - d w + d w = x := by omega
      change 1 ≤ x at hx1
      refine mem_filter.mpr ⟨mem_Icc.mpr ⟨?_, (Nat.sub_le x _).trans hxN⟩, ?_⟩
      · change 1 ≤ x - d w
        omega
      · change x - d w + d w ∈ S
        rwa [he]
    · intro x hx y hy he
      have aux : ∀ z ∈ T, d w ≤ z := by
        intro z hz
        obtain ⟨hs, hout⟩ := mem_sdiff.mp hz
        have hz1 := (mem_Icc.mp (hS hs)).1
        have hD : D < z := by simpa [mem_Icc, hz1] using hout
        exact (hd w).trans hD.le
      have := aux x hx
      have := aux y hy
      dsimp at he
      omega
  have htotal : U.card * T.card ≤ ∑ b ∈ Icc 1 N, (A b).card := by
    calc
      _ = ∑ _w ∈ U, T.card := by simp
      _ ≤ _ := sum_le_sum fun w _ => hcol w
      _ = _ := by simp only [A, Finset.card_filter]; rw [Finset.sum_comm]
  by_contra! h
  have hrow (b : ℕ) : ((A b).card : ℝ) < δ / 2 * (k : ℝ) ^ n := by
    by_contra! hle
    obtain ⟨w, hw, hbad⟩ := h b (A b) hle
    exact hbad (mem_filter.mp hw).2
  have hsum := sum_le_sum (s := Icc 1 N) (fun b _ => (hrow b).le)
  have hc : U.card = k ^ n := by simp [U]
  rw [hc] at htotal
  have ht : (k : ℝ)^n * T.card ≤ ∑ b ∈ Icc 1 N, ((A b).card : ℝ) := mod_cast htotal
  simp only [Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul] at hsum
  have hkpos : 0 < (k : ℝ)^n := pow_pos (by exact_mod_cast (show 0 < k by omega)) _
  nlinarith [mul_lt_mul_of_pos_left hlarge hkpos, ht.trans hsum]
