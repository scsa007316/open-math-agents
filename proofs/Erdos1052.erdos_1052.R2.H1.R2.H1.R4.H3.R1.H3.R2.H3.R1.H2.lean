import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R2_H1_R4_H3_R1_H3_R2_H3_R1
import Mathlib.Order.WellQuasiOrder
open Finset (le_sup)
open Set

private lemma fixed_bound (n : ℕ) : ∃ M : ℕ, ∀ x : Fin n → ℕ,
    (∏ i, (x i + 1)) = 2 * ∏ i, x i → (∏ i, x i) ≤ M := by
  classical
  let S : Set (Fin n → ℕ) := {x | (∏ i, (x i + 1)) = 2 * ∏ i, x i}
  have ha : IsAntichain (· ≤ ·) S := by
    intro x hx y hy hne hle
    simp only [S, mem_setOf_eq] at hx hy
    have hpos (i : Fin n) : 0 < x i := Nat.pos_of_ne_zero fun h => by
      simp [Finset.prod_eq_zero (f := x) (Finset.mem_univ i) h, Finset.prod_eq_zero_iff] at hx
    obtain ⟨i, hi⟩ : ∃ i, x i < y i := by
      by_contra! h
      exact hne (funext fun i => le_antisymm (hle i) (h i))
    have hlt : (∏ j, x j * (y j + 1)) < ∏ j, (x j + 1) * y j := by
      refine Finset.prod_lt_prod (fun j _ => Nat.mul_pos (hpos j) (Nat.succ_pos _))
        (fun j _ => by simpa [Nat.mul_add, Nat.add_mul] using Nat.add_le_add_left (hle j) (x j * y j))
        ⟨i, Finset.mem_univ i, by simpa [Nat.mul_add, Nat.add_mul] using hi⟩
    rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib, hx, hy] at hlt
    nlinarith
  have hf := WellQuasiOrderedLE.finite_of_isAntichain ha
  exact ⟨hf.toFinset.sup (fun x => ∏ i, x i), fun x hx =>
    le_sup (f := fun x => ∏ i, x i) (hf.mem_toFinset.2 hx)⟩

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H1_R2_H1_R4_H3_R1_H3_R2_H3_R1.H2 := by
  classical
  intro k
  choose B hB using fixed_bound
  refine ⟨(Finset.range (k + 1)).sup B, ?_⟩
  intro s a hk he
  let e := Fintype.equivFinOfCardEq (show Fintype.card s = s.card by simp)
  have transport (f : ℕ → ℕ) : (∏ i : Fin s.card, f (e.symm i)) = ∏ i ∈ s, f i := by
    rw [← Finset.prod_coe_sort (s := s) (f := f)]
    exact Fintype.prod_equiv e.symm _ _ fun _ => rfl
  have h := hB s.card (fun i => a (e.symm i))
  rw [transport (fun i => a i + 1), transport a] at h
  exact (h he).trans (le_sup (f := B) (Finset.mem_range.2 (by omega)))
