import OMAReductions.R_Erdos142_erdos_142_variants_lower_R1_H2_R1_H1_R1_H2_R3_H2_R3_H2_R1

/-!
Helpers for Erdős 142 glue steps. `card_le_maxCard`, `maxCard_monotone`,
`isAPOfLength_translate`, `maxCard_add_le`, `maxCard_zero`, `maxCard_mul_le` and
`density_almost_decreasing` are the lemmas of the merged files
`proofs/Erdos142.erdos_142.variants.lower.R22.H1.R3.H2.lean` and
`proofs/Erdos142.erdos_142.variants.lower.R1.H2.R14.H1.lean`; `free_of_noAP` is the lemma of
the merged reduction `Erdos142.erdos_142.variants.lower.R2.H1.R1`. They are reproduced here
because this file only sees its own parent reduction.
-/

namespace OMA.GK4E142

open Set.IsAPOfLengthFree

theorem card_le_maxCard {k N : ℕ} {S : Finset ℕ} (hS : S ⊆ Finset.Icc 1 N)
    (hfree : (S : Set ℕ).IsAPOfLengthFree k) :
    S.card ≤ maxCard k N := by
  unfold maxCard
  apply le_csSup
  · refine ⟨N, ?_⟩
    rintro _ ⟨U, hU, _, rfl⟩
    exact (Finset.card_mono hU).trans_eq (Nat.card_Icc 1 N)
  · exact ⟨S, hS, hfree, rfl⟩

theorem maxCard_monotone (k : ℕ) : Monotone (maxCard k) := by
  intro M N hMN
  apply csSup_le'
  rintro _ ⟨S, hS, hfree, rfl⟩
  exact card_le_maxCard (hS.trans (Finset.Icc_subset_Icc_right hMN)) hfree

theorem free_of_noAP {V : Finset ℕ} {k : ℕ} (hk : 1 < k)
    (hno : ¬ ∃ a d : ℕ, 0 < d ∧ ∀ i < k, a + i * d ∈ V) :
    (V : Set ℕ).IsAPOfLengthFree k := by
  have hk' : (1 : ℕ∞) < (k : ℕ∞) := by exact_mod_cast hk
  intro T hsub hT
  obtain ⟨a, d, hcard, hterms⟩ := hT
  have hmem (i : ℕ) (hi : i < k) : a + i * d ∈ T := by
    rw [hterms]
    exact ⟨i, by exact_mod_cast hi, by simp⟩
  have hd : 0 < d := by
    by_contra! h
    have he : d = 0 := Nat.eq_zero_of_le_zero h
    have hs : T = {a} := by
      apply Set.Subset.antisymm
      · rw [hterms, he]
        rintro _ ⟨i, -, rfl⟩
        simp
      · apply Set.singleton_subset_iff.mpr
        simpa using hmem 0 (by omega)
    rw [hs] at hcard
    exact hk'.ne (by simpa using hcard)
  exact (hno ⟨a, d, hd, fun i hi => hsub (hmem i hi)⟩).elim

/-- Windows of a progression-free subset of `ZMod n`: the elements `x` with
`(x - t).val < M`, shifted to `[1, M]`, form a progression-free set when `M ≤ n`. -/
theorem zmod_window_card_le {n k M : ℕ} [NeZero n] (hk : 2 ≤ k) (hMn : M ≤ n)
    (E : Finset (ZMod n))
    (hE : ¬ ∃ a d : ZMod n, d ≠ 0 ∧ ∀ i : ℕ, i < k → a + (i : ZMod n) * d ∈ E) (t : ZMod n) :
    (E.filter (fun x => (x - t).val < M)).card ≤ maxCard k M := by
  classical
  set F := E.filter (fun x => (x - t).val < M) with hF
  have hinj : Set.InjOn (fun x : ZMod n => (x - t).val + 1) F := by
    intro x _ y _ h
    have h' : (x - t).val = (y - t).val := by simp only at h; omega
    exact sub_left_injective (ZMod.val_injective n h')
  have hcard : (F.image (fun x : ZMod n => (x - t).val + 1)).card = F.card :=
    Finset.card_image_of_injOn hinj
  rw [← hcard]
  apply card_le_maxCard
  · intro y hy
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hy
    have := (Finset.mem_filter.mp hx).2
    exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
  · apply free_of_noAP (by omega)
    rintro ⟨a, d, hd, hall⟩
    apply hE
    have hmem : ∀ i < k, ∃ x ∈ F, (x - t).val + 1 = a + i * d := by
      intro i hi
      obtain ⟨x, hx, h⟩ := Finset.mem_image.mp (hall i hi)
      exact ⟨x, hx, h⟩
    obtain ⟨x0, -, h0⟩ := hmem 0 (by omega)
    obtain ⟨x1, hx1F, h1⟩ := hmem 1 (by omega)
    have hx1 := (Finset.mem_filter.mp hx1F).2
    simp only [zero_mul, add_zero, one_mul] at h0 h1
    have hdn : d < n := by omega
    refine ⟨t + ((a - 1 : ℕ) : ZMod n), (d : ZMod n), ?_, ?_⟩
    · intro hz
      have hv := congrArg ZMod.val hz
      rw [ZMod.val_natCast, ZMod.val_zero, Nat.mod_eq_of_lt hdn] at hv
      omega
    · intro i hi
      obtain ⟨x, hx, h⟩ := hmem i hi
      have e : a - 1 + i * d = (x - t).val := by omega
      have hx' : t + ((a - 1 : ℕ) : ZMod n) + (i : ZMod n) * (d : ZMod n) = x := by
        have : ((a - 1 + i * d : ℕ) : ZMod n) = x - t := by
          rw [e, ZMod.natCast_zmod_val]
        push_cast at this
        rw [add_assoc, this]
        ring
      rw [hx']
      exact (Finset.mem_filter.mp hx).1

/-- A progression-free subset of `ZMod n` has at most `r_k(n)` elements. -/
theorem zmod_card_le {n k : ℕ} [NeZero n] (hk : 2 ≤ k) (E : Finset (ZMod n))
    (hE : ¬ ∃ a d : ZMod n, d ≠ 0 ∧ ∀ i : ℕ, i < k → a + (i : ZMod n) * d ∈ E) :
    E.card ≤ maxCard k n := by
  classical
  have h := zmod_window_card_le hk le_rfl E hE 0
  have hf : E.filter (fun x => (x - 0).val < n) = E :=
    Finset.filter_true_of_mem (fun x _ => by simpa using ZMod.val_lt x)
  rwa [hf] at h

end OMA.GK4E142

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R1_H1_R1_H2_R3_H2_R3_H2_R1.H1 := by
  intro k p hk hp E hE
  haveI : NeZero p := ⟨hp.ne_zero⟩
  exact (OMA.GK4E142.zmod_card_le (by omega) E hE).trans
    (OMA.GK4E142.maxCard_monotone k (Nat.lt_pow_succ_log_self (by norm_num) p).le)
