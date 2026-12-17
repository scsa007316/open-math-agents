import OMAStatements.S_mo_336391
open Finset

theorem OMA.solution : type_of% @OMA.S_mo_336391.main := by
  intro n a b M ha hb hM hdet
  have hperm : ∃ σ : Equiv.Perm (Fin n), ∀ i : Fin n, M (σ i) i ≠ 0 := by
    by_contra h
    push Not at h
    apply hdet
    rw [Matrix.det_apply]
    apply sum_eq_zero
    intro σ _
    rcases h σ with ⟨i, hi⟩
    have hprod : ∏ j : Fin n, M (σ j) j = 0 :=
      prod_eq_zero (mem_univ i) hi
    simp [hprod]
  rcases hperm with ⟨σ, hσ⟩
  have hle : ∀ i : Fin n, a i ≤ b (σ i) := by
    intro i
    by_contra hlt
    push Not at hlt
    exact hσ i (hM i (σ i) hlt)
  have hpoint : ∀ k : Fin n, a k ≤ b k := by
    intro k
    by_contra hlt
    push Not at hlt
    let S : Finset (Fin n) := univ.filter (fun i : Fin n => i ≤ k)
    let T : Finset (Fin n) := univ.filter (fun j : Fin n => j < k)
    have hmaps : Set.MapsTo (fun i => σ i) (S : Set (Fin n)) (T : Set (Fin n)) := by
      intro i hi
      simp only [mem_coe, S, mem_filter, mem_univ, true_and] at hi
      simp only [mem_coe, T, mem_filter, mem_univ, true_and]
      have h1 : b k < b (σ i) := by
        have hai : a k ≤ a i := ha hi
        have hbi : a i ≤ b (σ i) := hle i
        linarith
      by_contra hge
      push Not at hge
      have h2 : b (σ i) ≤ b k := hb hge
      linarith
    have hcard : S.card ≤ T.card :=
      card_le_card_of_injOn (fun i => σ i) hmaps (fun _ _ _ _ h => σ.injective h)
    have hTsub : T ⊂ S := by
      rw [Finset.ssubset_iff_subset_ne]
      refine ⟨?_, ?_⟩
      · intro j hj
        simp only [T, S, mem_filter, mem_univ, true_and] at hj ⊢
        exact le_of_lt hj
      · intro heq
        have hkS : k ∈ S := by simp [S]
        rw [← heq] at hkS
        simp [T] at hkS
    exact not_lt_of_ge hcard (card_lt_card hTsub)
  exact ⟨hpoint, sum_le_sum fun i _ => hpoint i⟩
