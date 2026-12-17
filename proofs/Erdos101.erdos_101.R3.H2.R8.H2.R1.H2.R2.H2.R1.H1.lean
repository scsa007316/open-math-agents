import OMAReductions.R_Erdos101_erdos_101_R3_H2_R8_H2_R1_H2_R2_H2_R1
open Finset

-- Step Erdos101.erdos_101.R3.H2.R8.H2.R1.H2.R2.H2.R1.H1: hypothesis H1 of reduction Erdos101.erdos_101.R3.H2.R8.H2.R1.H2.R2.H2.R1
-- H1 := a dense count of rectangles forces a complete bipartite K(m,m).
-- Proof (Kovari-Sos-Turan counting): with K = (2s)^4 and e = number of related pairs,
-- sum c^2 <= n sum c = n sum_y deg(y)^2 <= n^2 e gives n^2 <= K e. Power mean gives
-- e^m <= n^(m-1) sum_y deg(y)^m = n^(m-1) sum_u |common(u)| over u in X^m, so
-- n^(m+1) <= K^m sum_u |common(u)|. Non-injective u are at most m^2 n^(m-1); if every injective
-- u had < m common neighbours the sum would be <= (m + m^2) n^m, impossible for n > K^m (m + m^2).

open EuclideanGeometry
open scoped Classical

namespace OMA.E101E1K

lemma noninj_card {α : Type} [DecidableEq α] (X : Finset α) (k : ℕ) :
    ((Fintype.piFinset (fun _ : Fin (k + 1) => X)).filter (fun u => ¬ Function.Injective u)).card
      ≤ ((k + 1) * (k + 1)) * X.card ^ k := by
  have hsub : (Fintype.piFinset (fun _ : Fin (k + 1) => X)).filter (fun u => ¬ Function.Injective u) ⊆
      (univ ×ˢ univ : Finset (Fin (k + 1) × Fin (k + 1))).biUnion (fun ij =>
        ((Fintype.piFinset (fun _ : Fin (k + 1) => X)).filter
          (fun u => ij.1 ≠ ij.2 ∧ u ij.1 = u ij.2))) := by
    intro u hu
    obtain ⟨hP, hni⟩ := mem_filter.1 hu
    simp only [Function.Injective, not_forall] at hni
    obtain ⟨i, j, hij, hne⟩ := hni
    exact mem_biUnion.2 ⟨(i, j), mem_product.2 ⟨mem_univ _, mem_univ _⟩,
      mem_filter.2 ⟨hP, hne, hij⟩⟩
  refine (card_le_card hsub).trans (card_biUnion_le.trans ?_)
  have hb : ∀ ij : Fin (k + 1) × Fin (k + 1), ((Fintype.piFinset (fun _ : Fin (k + 1) => X)).filter
      (fun u => ij.1 ≠ ij.2 ∧ u ij.1 = u ij.2)).card ≤ X.card ^ k := by
    rintro ⟨i, j⟩
    refine (card_le_card_of_injOn (fun u => Fin.removeNth j u) ?_ ?_).trans
      (le_of_eq (Fintype.card_piFinset_const X k))
    · intro u hu
      have hu' := Fintype.mem_piFinset.1 (mem_filter.1 hu).1
      exact Fintype.mem_piFinset.2 fun t => hu' _
    · intro u hu v hv huv
      simp only [coe_filter, Set.mem_setOf_eq] at hu hv
      obtain ⟨-, hij, hu2⟩ := hu
      obtain ⟨-, -, hv2⟩ := hv
      obtain ⟨z, hz⟩ := Fin.exists_succAbove_eq hij
      have huv' : Fin.removeNth j u = Fin.removeNth j v := huv
      have hj : u j = v j := by
        rw [← hu2, ← hv2, ← hz]
        exact congrFun huv' z
      calc u = Fin.insertNth j (u j) (Fin.removeNth j u) := (Fin.insertNth_self_removeNth j u).symm
        _ = Fin.insertNth j (v j) (Fin.removeNth j v) := by rw [hj, huv']
        _ = v := Fin.insertNth_self_removeNth j v
  calc ∑ ij ∈ (univ ×ˢ univ : Finset (Fin (k + 1) × Fin (k + 1))),
        ((Fintype.piFinset (fun _ : Fin (k + 1) => X)).filter
          (fun u => ij.1 ≠ ij.2 ∧ u ij.1 = u ij.2)).card
      ≤ ∑ _ij ∈ (univ ×ˢ univ : Finset (Fin (k + 1) × Fin (k + 1))), X.card ^ k :=
        sum_le_sum fun ij _ => hb ij
    _ = _ := by simp

end OMA.E101E1K

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R3_H2_R8_H2_R1_H2_R2_H2_R1.H1 := by
  intro s m hs
  cases m with
  | zero =>
    exact ⟨0, fun n _ X Y _ _ R _ => ⟨∅, empty_subset _, ∅, empty_subset _,
      card_empty, card_empty, fun x hx => absurd hx (notMem_empty x)⟩⟩
  | succ k =>
  set K := (2 * s) ^ 4 with hK
  refine ⟨K ^ (k + 1) * ((k + 1) + (k + 1) * (k + 1)) + 1, ?_⟩
  intro n hn X Y hX hY R hR
  have hnpos : 0 < n := by omega
  let dY : ℝ² → ℕ := fun y => (X.filter (fun x => R x y)).card
  let e := ∑ y ∈ Y, dY y
  let c : ℝ² × ℝ² → ℕ := fun xx => (Y.filter (fun y => R xx.1 y ∧ R xx.2 y)).card
  have hc : ∀ xx, c xx ≤ n := fun xx => (card_filter_le _ _).trans hY
  have hd : ∀ y, dY y ≤ n := fun y => (card_filter_le _ _).trans hX
  have I2 : ∑ xx ∈ X ×ˢ X, c xx = ∑ y ∈ Y, dY y ^ 2 := by
    simp only [c, card_filter]
    rw [sum_comm]
    refine sum_congr rfl fun y _ => ?_
    rw [← card_filter, sq]
    simp only [dY]
    rw [← card_product]
    congr 1
    ext x
    simp only [mem_filter, mem_product]
    tauto
  have h1 : n ^ 2 ≤ K * e := by
    have a1 : ∑ xx ∈ X ×ˢ X, c xx ^ 2 ≤ n * ∑ xx ∈ X ×ˢ X, c xx := by
      rw [mul_sum]
      exact sum_le_sum fun xx _ => by rw [sq]; exact Nat.mul_le_mul_right _ (hc xx)
    have a2 : ∑ y ∈ Y, dY y ^ 2 ≤ n * e := by
      simp only [e]; rw [mul_sum]
      exact sum_le_sum fun y _ => by rw [sq]; exact Nat.mul_le_mul_right _ (hd y)
    have a3 : n ^ 2 * n ^ 2 ≤ n ^ 2 * (K * e) := by
      calc n ^ 2 * n ^ 2 = n ^ 4 := by ring
        _ ≤ K * ∑ xx ∈ X ×ˢ X, c xx ^ 2 := hR
        _ ≤ K * (n * (n * e)) :=
          Nat.mul_le_mul_left _ (a1.trans (Nat.mul_le_mul_left _ ((le_of_eq I2).trans a2)))
        _ = n ^ 2 * (K * e) := by ring
    exact Nat.le_of_mul_le_mul_left a3 (by positivity)
  let P := Fintype.piFinset (fun _ : Fin (k + 1) => X)
  let com : (Fin (k + 1) → ℝ²) → ℕ := fun u => (Y.filter (fun y => ∀ i, R (u i) y)).card
  have hS : ∑ u ∈ P, com u = ∑ y ∈ Y, dY y ^ (k + 1) := by
    simp only [com, card_filter]
    rw [sum_comm]
    refine sum_congr rfl fun y _ => ?_
    rw [← card_filter]
    have : P.filter (fun u => ∀ i, R (u i) y) =
        Fintype.piFinset (fun _ : Fin (k + 1) => X.filter (fun x => R x y)) := by
      ext u
      simp only [P, mem_filter, Fintype.mem_piFinset]
      constructor
      · rintro ⟨h1, h2⟩ i; exact ⟨h1 i, h2 i⟩
      · intro h; exact ⟨fun i => (h i).1, fun i => (h i).2⟩
    rw [this, Fintype.card_piFinset_const]
  have hpm : e ^ (k + 1) ≤ n ^ k * ∑ y ∈ Y, dY y ^ (k + 1) := by
    have := pow_sum_le_card_mul_sum_pow (s := Y) (f := dY) (fun _ _ => Nat.zero_le _) k
    exact this.trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hY k))
  have h2 : n ^ (k + 2) ≤ K ^ (k + 1) * ∑ u ∈ P, com u := by
    have b1 : (n ^ 2) ^ (k + 1) ≤ (K * e) ^ (k + 1) := Nat.pow_le_pow_left h1 _
    have b2 : n ^ k * n ^ (k + 2) ≤ n ^ k * (K ^ (k + 1) * ∑ u ∈ P, com u) := by
      calc n ^ k * n ^ (k + 2) = (n ^ 2) ^ (k + 1) := by ring
        _ ≤ (K * e) ^ (k + 1) := b1
        _ = K ^ (k + 1) * e ^ (k + 1) := by ring
        _ ≤ K ^ (k + 1) * (n ^ k * ∑ y ∈ Y, dY y ^ (k + 1)) := Nat.mul_le_mul_left _ hpm
        _ = n ^ k * (K ^ (k + 1) * ∑ u ∈ P, com u) := by rw [hS]; ring
    exact Nat.le_of_mul_le_mul_left b2 (by positivity)
  by_contra hno
  have hsmall : ∀ u ∈ P, Function.Injective u → com u ≤ k := by
    intro u hu hinj
    by_contra hbig
    push_neg at hbig
    apply hno
    obtain ⟨D, hD, hDc⟩ := exists_subset_card_eq (show k + 1 ≤ com u from hbig)
    refine ⟨univ.image u, ?_, D, fun y hy => (mem_filter.1 (hD hy)).1, ?_, hDc, ?_⟩
    · intro x hx
      obtain ⟨i, -, rfl⟩ := mem_image.1 hx
      exact Fintype.mem_piFinset.1 hu i
    · rw [card_image_of_injective _ hinj, card_univ, Fintype.card_fin]
    · intro x hx y hy
      obtain ⟨i, -, rfl⟩ := mem_image.1 hx
      exact (mem_filter.1 (hD hy)).2 i
  have hsplit := sum_filter_add_sum_filter_not P (fun u => Function.Injective u) com
  have hPc : P.card ≤ n ^ (k + 1) := by
    simp only [P]; rw [Fintype.card_piFinset_const]; exact Nat.pow_le_pow_left hX _
  have s1 : ∑ u ∈ P.filter (fun u => Function.Injective u), com u ≤ n ^ (k + 1) * k := by
    calc _ ≤ ∑ _u ∈ P.filter (fun u => Function.Injective u), k :=
          sum_le_sum fun u hu =>
            hsmall u (mem_filter.1 hu).1 (mem_filter.1 hu).2
      _ = (P.filter (fun u => Function.Injective u)).card * k := by
          rw [sum_const, smul_eq_mul]
      _ ≤ n ^ (k + 1) * k := Nat.mul_le_mul_right _ ((card_filter_le _ _).trans hPc)
  have s2 : ∑ u ∈ P.filter (fun u => ¬ Function.Injective u), com u ≤
      ((k + 1) * (k + 1)) * n ^ k * n := by
    calc _ ≤ ∑ _u ∈ P.filter (fun u => ¬ Function.Injective u), n :=
          sum_le_sum fun u _ => (card_filter_le _ _).trans hY
      _ = (P.filter (fun u => ¬ Function.Injective u)).card * n := by
          rw [sum_const, smul_eq_mul]
      _ ≤ ((k + 1) * (k + 1)) * X.card ^ k * n :=
          Nat.mul_le_mul_right _ (OMA.E101E1K.noninj_card X k)
      _ ≤ ((k + 1) * (k + 1)) * n ^ k * n :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hX _))
  have htot : ∑ u ∈ P, com u ≤ n ^ (k + 1) * ((k + 1) + (k + 1) * (k + 1)) := by
    rw [← hsplit]
    calc _ ≤ n ^ (k + 1) * k + ((k + 1) * (k + 1)) * n ^ k * n := Nat.add_le_add s1 s2
      _ = n ^ (k + 1) * (k + (k + 1) * (k + 1)) := by ring
      _ ≤ n ^ (k + 1) * ((k + 1) + (k + 1) * (k + 1)) := Nat.mul_le_mul_left _ (by omega)
  have hfin : n ^ (k + 1) * n ≤ n ^ (k + 1) * (K ^ (k + 1) * ((k + 1) + (k + 1) * (k + 1))) := by
    calc n ^ (k + 1) * n = n ^ (k + 2) := by ring
      _ ≤ K ^ (k + 1) * ∑ u ∈ P, com u := h2
      _ ≤ K ^ (k + 1) * (n ^ (k + 1) * ((k + 1) + (k + 1) * (k + 1))) := Nat.mul_le_mul_left _ htot
      _ = n ^ (k + 1) * (K ^ (k + 1) * ((k + 1) + (k + 1) * (k + 1))) := by ring
  have := Nat.le_of_mul_le_mul_left hfin (by positivity)
  omega
