import OMAReductions.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R1_H1_R1_H1_R2_H2_R3
import Mathlib

/-!
# A set with no k-term progression in [1, M] has at most r_k(M) elements

2, every S ⊆ [1, M] containing no a + i d, i < k, with d > 0 has |S| ≤ r_k(M). This unfolds the
definition of r_k.

Proof. S is progression-free in the sense of the definition of r_k (lemma xl.Dp), and r_k(M) is
the supremum of the sizes of such subsets of [1, M], a set of numbers bounded by M (lemma le_r).
-/

/-
Borrowed code: the lemma `xl.Dp` below (a set is progression-free exactly when there are no a and
d > 0 with a + i d in the set for all i < k) is taken unchanged from the merged proof of step
-/

section
namespace xl
open Erdos142 Finset
theorem Dp {k : ℕ} (hk : 2 ≤ k) (S : Set ℕ) :
    S.IsAPOfLengthFree k ↔ ∀ a d : ℕ, 0 < d → ¬ (∀ i < k, a + i * d ∈ S) := by
  constructor
  · intro h a d hd yW
    have hinj : Function.Injective (a + · * d) := fun i j hij => Nat.eq_of_mul_eq_mul_right hd (by simpa using hij)
    have : k ≤ 1 := by
      exact_mod_cast h ((range k).image (a + · * d) : Set ℕ)
        (fun x hx => by obtain ⟨i, hi, rfl⟩ := mem_image.1 (mem_coe.1 hx); exact yW i (mem_range.1 hi))
        ⟨a, d, by
          show Set.encard _ = _
          rw [Set.encard_coe_eq_coe_finsetCard, card_image_of_injective _ hinj, card_range], by ext x; simp [smul_eq_mul]⟩
    omega
  · rintro h t ht ⟨a, d, fE, heq⟩
    exfalso
    rcases Nat.eq_zero_or_pos d with hd | hd
    · subst hd
      have : t = {a} := by
        rw [heq]
        ext x
        simp only [smul_zero, add_zero, Set.mem_ofPred_eq, Set.mem_singleton_iff]
        constructor
        · rintro ⟨n, -, rfl⟩
          rfl
        · rintro rfl
          exact ⟨0, by exact_mod_cast (by omega : 0 < k), rfl⟩
      simp [this] at fE
      have : k = 1 := by exact_mod_cast fE.symm
      omega
    · apply h a d hd
      intro i hi
      apply ht
      rw [heq]
      exact ⟨i, by exact_mod_cast hi, by simp [smul_eq_mul]⟩
end xl
end

namespace OMADel

open Erdos142

/-- A progression-free subset of [1, N] has at most r_k(N) elements. -/
theorem le_r (k N : ℕ) (S : Finset ℕ) (hS : S ⊆ Finset.Icc 1 N)
    (hf : (S : Set ℕ).IsAPOfLengthFree k) : S.card ≤ r k N := by
  show S.card ≤ Set.IsAPOfLengthFree.maxCard k N
  unfold Set.IsAPOfLengthFree.maxCard
  apply le_csSup
  · refine ⟨N, ?_⟩
    rintro _ ⟨T, hT, _, rfl⟩
    simpa using Finset.card_le_card hT
  · exact ⟨S, hS, hf, rfl⟩

end OMADel

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R1_H1_R1_H1_R2_H2_R3.H1 := by
  intro k M hk S hS hno
  exact OMADel.le_r k M S hS ((xl.Dp hk _).2
    (fun a d hd hall => hno ⟨a, d, hd, fun i hi => Finset.mem_coe.mp (hall i hi)⟩))
