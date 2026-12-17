import OMAReductions.R_Erdos142_erdos_142_variants_lower_R30_H1_R3_H2_R3_H1_R2

-- Step Erdos142.erdos_142.variants.lower.R30.H1.R3.H2.R3.H1.R2.H2: hypothesis H2 of reduction Erdos142.erdos_142.variants.lower.R30.H1.R3.H2.R3.H1.R2
-- H2 := r k N <= r l N for 3 <= k <= l.
-- Proof: a set without nontrivial k-term progressions has no nontrivial l-term progressions
-- (the first k terms of one would be a k-term progression), so every competitor for r k N is
-- a competitor for r l N; the sets of sizes are bounded by N, so the suprema compare.

open Erdos142

namespace OMA.ST3mono

lemma isAPOfLengthFree_iff {k : ℕ} (hk : 2 ≤ k) (S : Set ℕ) :
    S.IsAPOfLengthFree k ↔ ∀ a d : ℕ, 0 < d → ¬ ∀ i < k, a + i * d ∈ S := by
  constructor
  · intro h a d hd hall
    have hinj : Function.Injective (fun i : ℕ => a + i * d) := fun i j hij =>
      Nat.eq_of_mul_eq_mul_right hd (by simpa using hij)
    have : (k : ℕ∞) ≤ 1 := h (((Finset.range k).image (fun i => a + i * d) : Finset ℕ) : Set ℕ)
      (fun x hx => by
        obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hx)
        exact hall i (Finset.mem_range.1 hi))
      ⟨a, d, by
        show Set.encard _ = _
        rw [Set.encard_coe_eq_coe_finsetCard, Finset.card_image_of_injective _ hinj, Finset.card_range],
        by ext; simp [smul_eq_mul]⟩
    have : k ≤ 1 := by exact_mod_cast this
    omega
  · rintro h t ht ⟨a, d, hcard, heq⟩
    exfalso
    rcases Nat.eq_zero_or_pos d with rfl | hd
    · have : t = {a} := by
        rw [heq]
        ext x
        exact ⟨by rintro ⟨n, -, rfl⟩; simp,
          fun hx => ⟨0, by exact_mod_cast (by omega : 0 < k), by simp [Set.mem_singleton_iff.1 hx]⟩⟩
      rw [this] at hcard
      simp at hcard
      have : k = 1 := by exact_mod_cast hcard.symm
      omega
    · exact h a d hd fun i hi => ht (by rw [heq]; exact ⟨i, by exact_mod_cast hi, by simp [smul_eq_mul]⟩)

theorem mono : ∀ k l N : ℕ, 3 ≤ k → k ≤ l → r k N ≤ r l N := by
  intro k l N hk hkl
  unfold r Set.IsAPOfLengthFree.maxCard
  apply csSup_le_csSup
  · refine ⟨N, ?_⟩
    rintro n ⟨S, hS, _, rfl⟩
    simpa using Finset.card_le_card hS
  · refine ⟨0, ∅, Finset.empty_subset _, ?_, rfl⟩
    rw [isAPOfLengthFree_iff (by omega)]
    intro a d _ h
    simpa using h 0 (by omega)
  · rintro n ⟨S, hS, hf, rfl⟩
    refine ⟨S, hS, ?_, rfl⟩
    rw [isAPOfLengthFree_iff (by omega)] at hf ⊢
    intro a d hd h
    exact hf a d hd (fun i hi => h i (by omega))

end OMA.ST3mono

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R30_H1_R3_H2_R3_H1_R2.H2 :=
  OMA.ST3mono.mono
