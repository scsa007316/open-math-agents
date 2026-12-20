import OMAReductions.R_oeis_a054408_R1_H2_R1

open Finset OMA.S_oeis_a054408
open scoped BigOperators

namespace GreedyDefect

private theorem parity_indices_succ (n : ℕ) :
    Icc 1 (n + 1) = insert (n + 1) (Icc 1 n) := by
  ext i
  simp only [mem_Icc, mem_insert]
  omega

private theorem parity_partialSum_succ (a : ℕ → ℕ) (n : ℕ) :
    partialSum a (n + 1) = partialSum a n + a (n + 1) := by
  rw [partialSum, parity_indices_succ, sum_insert (by simp [mem_Icc]), partialSum, add_comm]

private theorem indices_one : Icc (1 : ℕ) 1 = {1} := by
  ext i
  simp

private theorem parity_partialSum_one (a : ℕ → ℕ) : partialSum a 1 = a 1 := by
  simp [partialSum]

theorem a_one {a : ℕ → ℕ} (ha : IsGreedy a) : a 1 = 2 := by
  have hprime : (a 1).Prime := by simpa [partialSum] using (ha 0).1.2.2
  have htwo : eligible a 0 2 := by simp [eligible, used, partialSum, Nat.prime_two]
  exact le_antisymm ((ha 0).2 2 htwo) hprime.two_le

theorem a_two {a : ℕ → ℕ} (ha : IsGreedy a) : a 2 = 1 := by
  have hone : eligible a 1 1 := by
    simp [eligible, used, parity_partialSum_one, a_one ha, Nat.prime_three]
  exact le_antisymm ((ha 1).2 1 hone) (ha 1).1.1

private theorem parity_partialSum_two {a : ℕ → ℕ} (ha : IsGreedy a) : partialSum a 2 = 3 := by
  change partialSum a (1 + 1) = 3
  rw [parity_partialSum_succ, parity_partialSum_one, a_one ha, a_two ha]

theorem partialSum_odd {a : ℕ → ℕ} (ha : IsGreedy a) {n : ℕ} (hn : 2 ≤ n) :
    Odd (partialSum a n) := by
  have hlarge : 2 < partialSum a n := by
    induction n, hn using Nat.le_induction with
    | base => simp [parity_partialSum_two ha]
    | succ n _ ih =>
        rw [parity_partialSum_succ]
        exact ih.trans (Nat.lt_add_of_pos_right (ha n).1.1)
  have hprime : (partialSum a n).Prime := by
    obtain ⟨m, rfl⟩ : ∃ m : ℕ, n = m + 1 := ⟨n - 1, by omega⟩
    simpa only [parity_partialSum_succ] using (ha m).1.2.2
  exact hprime.odd_of_ne_two hlarge.ne'

theorem even_term {a : ℕ → ℕ} (ha : IsGreedy a) {i : ℕ} (hi : 3 ≤ i) : Even (a i) := by
  obtain ⟨n, rfl⟩ : ∃ n : ℕ, i = n + 1 := ⟨i - 1, by omega⟩
  obtain ⟨p, hp⟩ := partialSum_odd ha (show 2 ≤ n by omega)
  obtain ⟨q, hq⟩ := partialSum_odd ha (show 2 ≤ n + 1 by omega)
  rw [parity_partialSum_succ] at hq
  exact ⟨q - p, by omega⟩

theorem exists_even_halves {a : ℕ → ℕ} (ha : IsGreedy a) {n : ℕ} (hn : 2 ≤ n) :
    ∃ E : Finset ℕ, E.card = n - 1 ∧ 0 ∉ E ∧
      partialSum a n = 1 + 2 * ∑ x ∈ E, x ∧
      ∀ k : ℕ, k ∈ E ↔ ∃ i ∈ Finset.Icc 1 n, a i = 2 * k := by
  induction n, hn using Nat.le_induction with
  | base =>
      refine ⟨{1}, by decide, by decide, by simp [parity_partialSum_two ha], ?_⟩
      intro k
      change k ∈ ({1} : Finset ℕ) ↔ ∃ i ∈ Icc 1 (1 + 1), a i = 2 * k
      simp only [parity_indices_succ 1, indices_one, mem_singleton, exists_mem_insert,
        exists_eq_left, a_one ha, a_two ha]
      omega
  | succ n hn ih =>
      obtain ⟨E, hcard, hzero, hsum, hmem⟩ := ih
      obtain ⟨k, hk⟩ := even_term ha (show 3 ≤ n + 1 by omega)
      have hnext : a (n + 1) = 2 * k := by omega
      have hkpos : 0 < k := by
        have hpos := (ha n).1.1
        omega
      have hknew : k ∉ E := by
        intro hm
        obtain ⟨i, hi, heq⟩ := (hmem k).mp hm
        exact (ha n).1.2.1 (mem_image.mpr ⟨i, hi, heq.trans hnext.symm⟩)
      refine ⟨insert k E, ?_, ?_, ?_, ?_⟩
      · rw [card_insert_of_notMem hknew, hcard]
        omega
      · simp [hkpos.ne, hzero]
      · rw [sum_insert hknew, parity_partialSum_succ, hsum, hnext]
        omega
      · intro j
        rw [mem_insert, hmem j, parity_indices_succ n, exists_mem_insert, hnext]
        exact or_congr (by omega) Iff.rfl

end GreedyDefect

open Finset
open scoped BigOperators

namespace GreedyDefect

private theorem two_sum_Icc (m : ℕ) : 2 * (∑ x ∈ Icc 1 m, x) = m * (m + 1) := by
  induction m with
  | zero => simp
  | succ m ih =>
    have hinterval : Icc 1 (m + 1) = insert (m + 1) (Icc 1 m) := by
      ext x
      simp only [mem_Icc, mem_insert]
      omega
    change 2 * (∑ x ∈ Icc 1 (m + 1), x) = (m + 1) * ((m + 1) + 1)
    rw [hinterval, sum_insert (by simp [mem_Icc]), mul_add, ih]
    ring

/-- The first `E.card` positive integers minimize the sum. -/
theorem card_mul_succ_le_two_sum (E : Finset ℕ) (hE : 0 ∉ E) :
    E.card * (E.card + 1) ≤ 2 * (∑ x ∈ E, x) := by
  let I := Icc 1 E.card
  have hcard : I.card = E.card := by simp [I, Nat.card_Icc]
  have hswap : (I \ E).card = (E \ I).card := card_sdiff_comm hcard
  have hlow : (∑ x ∈ I \ E, x) ≤ (I \ E).card * E.card := by
    simpa [sum_const, nsmul_eq_mul] using
      (sum_le_sum fun x hx => (mem_Icc.mp (mem_sdiff.mp hx).1).2 :
        (∑ x ∈ I \ E, x) ≤ ∑ _x ∈ I \ E, E.card)
  have hhigh : (E \ I).card * E.card ≤ ∑ x ∈ E \ I, x := by
    have hbound (x : ℕ) (hx : x ∈ E \ I) : E.card ≤ x := by
      have ⟨hxE, hxI⟩ := mem_sdiff.mp hx
      have hx0 : x ≠ 0 := fun h => hE (h ▸ hxE)
      exact (Nat.le_of_lt (lt_of_not_ge fun hxle => hxI (mem_Icc.mpr ⟨by omega, hxle⟩)))
    simpa [sum_const, nsmul_eq_mul] using
      (sum_le_sum hbound : (∑ _x ∈ E \ I, E.card) ≤ ∑ x ∈ E \ I, x)
  have hsumI : (∑ x ∈ I \ E, x) + (∑ x ∈ I ∩ E, x) = ∑ x ∈ I, x := by
    have hdiff : I \ (I ∩ E) = I \ E := by
      ext x
      simp only [mem_sdiff, mem_inter]
      tauto
    simpa only [hdiff] using (sum_sdiff (f := fun x => x) (inter_subset_left : I ∩ E ⊆ I))
  have hsumE : (∑ x ∈ E \ I, x) + (∑ x ∈ I ∩ E, x) = ∑ x ∈ E, x := by
    have hdiff : E \ (I ∩ E) = E \ I := by
      ext x
      simp only [mem_sdiff, mem_inter]
      tauto
    simpa only [hdiff] using (sum_sdiff (f := fun x => x) (inter_subset_right : I ∩ E ⊆ E))
  have htri : 2 * (∑ x ∈ I, x) = E.card * (E.card + 1) := two_sum_Icc E.card
  rw [hswap] at hlow
  omega

/-- Adjoining disjoint holes increases the cardinality in the triangular bound. -/
theorem two_sum_add_holes (E F : Finset ℕ) (hE : 0 ∉ E)
    (hF : F ⊆ Icc 1 E.card) (hdisj : Disjoint E F) :
    (E.card + F.card) * (E.card + F.card + 1) ≤
      2 * (∑ x ∈ E, x) + 2 * (∑ x ∈ F, x) := by
  have hzero : 0 ∉ E ∪ F := by
    intro hz
    rcases mem_union.mp hz with hz | hz
    · exact hE hz
    · exact (by decide : ¬ 1 ≤ (0 : ℕ)) (mem_Icc.mp (hF hz)).1
  simpa only [card_union_of_disjoint hdisj, sum_union hdisj, mul_add] using
    card_mul_succ_le_two_sum (E ∪ F) hzero

end GreedyDefect

namespace GreedyDefect
open Finset OMA.S_oeis_a054408

theorem prefix_holes {a : ℕ → ℕ} (ha : IsGreedy a) {n : ℕ} (hn : 2 ≤ n) (F : Finset ℕ)
    (hF : F ⊆ Finset.Icc 1 (n-1)) (hmiss : ∀ j ∈ F, ∀ i ∈ Finset.Icc 1 n, a i ≠ 2*j) :
    1 + (n-1+F.card)*(n-1+F.card+1) ≤ partialSum a n + 2*(∑ j ∈ F, j) := by
  obtain ⟨E,hc,hz,hs,hm⟩ := exists_even_halves ha hn
  have hd : Disjoint E F := by
    apply Finset.disjoint_left.mpr
    intro j hj hf
    obtain ⟨i,hi,he⟩ := (hm j).mp hj
    exact hmiss j hf i hi he
  have h := two_sum_add_holes E F hz (hc.symm ▸ hF) hd
  rw [hc] at h
  omega

end GreedyDefect
theorem OMA.solution : OMA.R_oeis_a054408_R1_H2_R1.H2 := by
  intro a ha n hn F hf hm
  exact GreedyDefect.prefix_holes ha hn F hf hm
