import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R6_H1_R1_H2_R2_H2_R1
open Finset


/-!
# Proof of `Erdos1052.erdos_1052.R2.H2.R6.H1.R1.H2.R2.H2.R1.H1`

Greedy matching extraction for a loopless partial injection `f` on `T : Finset ℕ`:
by strong induction on `T.card`, extracting pairwise disjoint pairs `{p, f p}` yields
a subset `M ⊆ T` with `Disjoint M (M.image f)` and `T.card ≤ 3 * M.card`.
-/

private lemma extract_disjoint_pairs_aux2 :
    ∀ (n : ℕ) (T : Finset ℕ) (f : ℕ → ℕ), T.card = n → Set.InjOn f (T : Set ℕ) →
      ∃ M ⊆ T, T.card ≤ 3 * M.card ∧
        ∀ p ∈ M, ∀ q ∈ M, p ≠ q → Disjoint ({p, f p} : Finset ℕ) {q, f q} := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro T f hcard hinj
    classical
    rcases T.eq_empty_or_nonempty with rfl | ⟨p, hpT⟩
    · exact ⟨∅, Finset.Subset.refl _, by simp, by simp⟩
    · let bad := T.filter (fun q => q = p ∨ q = f p ∨ f q = p ∨ f q = f p)
      have hp_bad : p ∈ bad := mem_filter.mpr ⟨hpT, Or.inl rfl⟩
      have hbad_sub : bad ⊆ ({p, f p} : Finset ℕ) ∪ T.filter (fun q => f q = p) := by
        intro q hq
        obtain ⟨hqT, hcond⟩ := mem_filter.mp hq
        rcases hcond with rfl | h1 | h2 | h3
        · exact mem_union_left _ (by simp)
        · exact mem_union_left _ (by simp [h1])
        · exact mem_union_right _ (mem_filter.mpr ⟨hqT, h2⟩)
        · have hqp : q = p := hinj hqT hpT h3
          exact mem_union_left _ (by simp [hqp])
      have hpre_card : (T.filter (fun q => f q = p)).card ≤ 1 := by
        refine card_le_one.mpr ?_
        intro a ha b hb
        exact hinj (mem_filter.mp ha).1 (mem_filter.mp hb).1
          ((mem_filter.mp ha).2.trans (mem_filter.mp hb).2.symm)
      have hpair_card : ({p, f p} : Finset ℕ).card ≤ 2 := card_le_two
      have hbad_card : bad.card ≤ 3 := by
        have := (card_le_card hbad_sub).trans (card_union_le _ _)
        omega
      let T' := T \ bad
      have hT'_ssub : T' ⊂ T := Finset.ssubset_iff_subset_ne.mpr
        ⟨sdiff_subset, fun heq => (mem_sdiff.mp (heq ▸ hpT)).2 hp_bad⟩
      have hT'_lt : T'.card < n := hcard ▸ card_lt_card hT'_ssub
      have hT'_card_sum : T.card ≤ T'.card + 3 := by
        have h1 := card_sdiff_add_card_inter T bad
        have h2 : (T ∩ bad).card ≤ bad.card := card_le_card inter_subset_right
        change T'.card + (T ∩ bad).card = T.card at h1
        omega
      obtain ⟨M', hM'T', hM'card, hM'disj⟩ :=
        ih T'.card hT'_lt T' f rfl (hinj.mono sdiff_subset)
      have hp_not_M' : p ∉ M' := fun h => (mem_sdiff.mp (hM'T' h)).2 hp_bad
      refine ⟨insert p M', insert_subset_iff.mpr ⟨hpT, hM'T'.trans sdiff_subset⟩, ?_, ?_⟩
      · rw [card_insert_of_notMem hp_not_M']
        omega
      · intro a ha b hb hab
        rcases mem_insert.mp ha with rfl | ha' <;> rcases mem_insert.mp hb with rfl | hb'
        · exact absurd rfl hab
        · have hb_not_bad : b ∉ bad := (mem_sdiff.mp (hM'T' hb')).2
          have hbT : b ∈ T := sdiff_subset (hM'T' hb')
          have hnb : ¬ (b = a ∨ b = f a ∨ f b = a ∨ f b = f a) :=
            fun h => hb_not_bad (mem_filter.mpr ⟨hbT, h⟩)
          rw [disjoint_left]
          intro z hz1 hz2
          simp only [mem_insert, mem_singleton] at hz1 hz2
          rcases hz1 with rfl | rfl <;> rcases hz2 with h | h <;> exact hnb (by tauto)
        · have ha_not_bad : a ∉ bad := (mem_sdiff.mp (hM'T' ha')).2
          have haT : a ∈ T := sdiff_subset (hM'T' ha')
          have hna : ¬ (a = b ∨ a = f b ∨ f a = b ∨ f a = f b) :=
            fun h => ha_not_bad (mem_filter.mpr ⟨haT, h⟩)
          rw [disjoint_left]
          intro z hz1 hz2
          simp only [mem_insert, mem_singleton] at hz1 hz2
          rcases hz1 with rfl | rfl <;> rcases hz2 with h | h <;> exact hna (by tauto)
        · exact hM'disj a ha' b hb' hab

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H2_R6_H1_R1_H2_R2_H2_R1.H1 := by
  classical
  intro T f hinj hnoloopless
  obtain ⟨M, hMT, hcard, hdisj⟩ := extract_disjoint_pairs_aux2 T.card T f rfl hinj
  refine ⟨M, hMT, ?_, hcard⟩
  rw [disjoint_left]
  intro x hxM hxIm
  obtain ⟨q, hqM, hfq⟩ := mem_image.mp hxIm
  by_cases hqx : q = x
  · subst hqx
    exact hnoloopless q (hMT hxM) hfq
  · have hd := hdisj x hxM q hqM (Ne.symm hqx)
    exact (disjoint_left.mp hd) (by simp : x ∈ ({x, f x} : Finset ℕ))
      (by simp [hfq] : x ∈ ({q, f q} : Finset ℕ))
