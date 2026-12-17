import OMAReductions.R_Erdos142_erdos_142_variants_lower_R30_H1_R3_H2_R2_H1_R2

-- Step Erdos142.erdos_142.variants.lower.R30.H1.R3.H2.R2.H1.R2.H2: hypothesis H2 of reduction Erdos142.erdos_142.variants.lower.R30.H1.R3.H2.R2.H1.R2
-- H2 := r k (2^b) / 2^b <= r k (2^a) / 2^a for a <= b.
-- Proof: r k (2N) <= 2 r k N, since a k-AP-free S in [1, 2N] splits into its part in [1, N]
-- and its part in [N+1, 2N], which shifted down by N is a k-AP-free subset of [1, N];
-- then induction on b.

open Erdos142 Finset

namespace OMA.ST3dbl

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

lemma card_le_r {k N : ℕ} {S : Finset ℕ} (hS : S ⊆ Finset.Icc 1 N)
    (hf : (S : Set ℕ).IsAPOfLengthFree k) : S.card ≤ r k N := by
  unfold r Set.IsAPOfLengthFree.maxCard
  refine le_csSup ?_ ⟨S, hS, hf, rfl⟩
  refine ⟨N, ?_⟩
  rintro _ ⟨U, hU, -, rfl⟩
  simpa using Finset.card_le_card hU

lemma key (k N : ℕ) (hk : 2 ≤ k) (S : Finset ℕ) (hS : S ⊆ Finset.Icc 1 (2 * N))
    (hf : (S : Set ℕ).IsAPOfLengthFree k) : S.card ≤ 2 * r k N := by
  rw [isAPOfLengthFree_iff hk] at hf
  have hc := Finset.card_filter_add_card_filter_not (s := S) (fun x => x ≤ N)
  have h1 : (S.filter (fun x => x ≤ N)).card ≤ r k N := by
    apply card_le_r
    · intro x hx
      have hx' := mem_filter.mp hx
      have := mem_Icc.mp (hS hx'.1)
      exact mem_Icc.mpr ⟨this.1, hx'.2⟩
    · rw [isAPOfLengthFree_iff hk]
      intro a d hd h
      exact hf a d hd (fun i hi => (mem_filter.mp (h i hi)).1)
  have hinj : Set.InjOn (fun x => x - N) ((S.filter (fun x => ¬ x ≤ N)) : Set ℕ) := by
    intro x hx y hy hxy
    have hx' := (mem_filter.mp hx).2
    have hy' := (mem_filter.mp hy).2
    simp only at hxy
    omega
  have h2 : (S.filter (fun x => ¬ x ≤ N)).card ≤ r k N := by
    rw [← Finset.card_image_of_injOn hinj]
    apply card_le_r
    · intro y hy
      obtain ⟨x, hx, rfl⟩ := mem_image.mp hy
      have hx' := mem_filter.mp hx
      have := mem_Icc.mp (hS hx'.1)
      have := hx'.2
      exact mem_Icc.mpr ⟨by omega, by omega⟩
    · rw [isAPOfLengthFree_iff hk]
      intro a d hd h
      apply hf (a + N) d hd
      intro i hi
      obtain ⟨x, hx, hxe⟩ := mem_image.mp (h i hi)
      have hx' := mem_filter.mp hx
      have hxN := hx'.2
      have : a + N + i * d = x := by omega
      rw [this]
      exact hx'.1
  omega

lemma double (k N : ℕ) (hk : 2 ≤ k) : r k (2 * N) ≤ 2 * r k N := by
  have hne : ({Finset.card S | (S) (_ : S ⊆ Finset.Icc 1 (2 * N))
      (_ : (S : Set ℕ).IsAPOfLengthFree k)} : Set ℕ).Nonempty := by
    refine ⟨0, ∅, Finset.empty_subset _, ?_, rfl⟩
    rw [isAPOfLengthFree_iff hk]
    intro a d _ h
    simpa using h 0 (by omega)
  show sSup _ ≤ _
  apply csSup_le hne
  rintro n ⟨S, hS, hf, rfl⟩
  exact key k N hk S hS hf

end OMA.ST3dbl

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R30_H1_R3_H2_R2_H1_R2.H2 := by
  intro k a b hk hab
  induction b, hab using Nat.le_induction with
  | base => exact le_refl _
  | succ n hn ih =>
    refine le_trans ?_ ih
    have h := OMA.ST3dbl.double k (2 ^ n) (by omega)
    have h' : (r k (2 ^ (n + 1)) : ℝ) ≤ 2 * r k (2 ^ n) := by
      rw [show (2 : ℕ) ^ (n + 1) = 2 * 2 ^ n by ring]
      exact_mod_cast h
    have hP : (0 : ℝ) < 2 ^ n := by positivity
    have hp2 : (2 : ℝ) ^ (n + 1) = 2 ^ n * 2 := pow_succ _ _
    rw [div_le_div_iff₀ (by positivity) hP, hp2]
    nlinarith [mul_le_mul_of_nonneg_right h' hP.le]
