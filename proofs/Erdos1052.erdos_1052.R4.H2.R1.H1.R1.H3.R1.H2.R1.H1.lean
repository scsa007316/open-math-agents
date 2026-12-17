import OMAReductions.R_Erdos1052_erdos_1052_R4_H2_R1_H1_R1_H3_R1_H2_R1
open Finset


/-!
# Proof of `Erdos1052.erdos_1052.R4.H2.R1.H1.R1.H3.R1.H2.R1.H1`

Greedy matching extraction for a loopless partial injection `w` on `T : Finset ℕ`:
by strong induction on `T.card`, extracting pairwise disjoint pairs `{p, w p}` yields
a subset `U ⊆ T` with `Disjoint U (U.image w)` and `T.card ≤ 3 * U.card`.
-/

private lemma extract_disjoint_pairs_aux3 :
    ∀ (n : ℕ) (T : Finset ℕ) (w : ℕ → ℕ), T.card = n → Set.InjOn w (T : Set ℕ) →
      ∃ U ⊆ T, T.card ≤ 3 * U.card ∧
        ∀ p ∈ U, ∀ q ∈ U, p ≠ q → Disjoint ({p, w p} : Finset ℕ) {q, w q} := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro T w hcard hinj
    classical
    rcases T.eq_empty_or_nonempty with rfl | ⟨p, hpT⟩
    · exact ⟨∅, Finset.Subset.refl _, by simp, by simp⟩
    · let bad := T.filter (fun q => q = p ∨ q = w p ∨ w q = p ∨ w q = w p)
      have hp_bad : p ∈ bad := mem_filter.mpr ⟨hpT, Or.inl rfl⟩
      have hbad_sub : bad ⊆ ({p, w p} : Finset ℕ) ∪ T.filter (fun q => w q = p) := by
        intro q hq
        obtain ⟨hqT, hcond⟩ := mem_filter.mp hq
        rcases hcond with rfl | h1 | h2 | h3
        · exact mem_union_left _ (by simp)
        · exact mem_union_left _ (by simp [h1])
        · exact mem_union_right _ (mem_filter.mpr ⟨hqT, h2⟩)
        · have hqp : q = p := hinj hqT hpT h3
          exact mem_union_left _ (by simp [hqp])
      have hpre_card : (T.filter (fun q => w q = p)).card ≤ 1 := by
        refine card_le_one.mpr ?_
        intro a ha b hb
        exact hinj (mem_filter.mp ha).1 (mem_filter.mp hb).1
          ((mem_filter.mp ha).2.trans (mem_filter.mp hb).2.symm)
      have hpair_card : ({p, w p} : Finset ℕ).card ≤ 2 := card_le_two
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
      obtain ⟨U', hU'T', hU'card, hU'disj⟩ :=
        ih T'.card hT'_lt T' w rfl (hinj.mono sdiff_subset)
      have hp_not_U' : p ∉ U' := fun h => (mem_sdiff.mp (hU'T' h)).2 hp_bad
      refine ⟨insert p U', insert_subset_iff.mpr ⟨hpT, hU'T'.trans sdiff_subset⟩, ?_, ?_⟩
      · rw [card_insert_of_notMem hp_not_U']
        omega
      · intro a ha b hb hab
        rcases mem_insert.mp ha with rfl | ha' <;> rcases mem_insert.mp hb with rfl | hb'
        · exact absurd rfl hab
        · have hb_not_bad : b ∉ bad := (mem_sdiff.mp (hU'T' hb')).2
          have hbT : b ∈ T := sdiff_subset (hU'T' hb')
          have hnb : ¬ (b = a ∨ b = w a ∨ w b = a ∨ w b = w a) :=
            fun h => hb_not_bad (mem_filter.mpr ⟨hbT, h⟩)
          rw [disjoint_left]
          intro z hz1 hz2
          simp only [mem_insert, mem_singleton] at hz1 hz2
          rcases hz1 with rfl | rfl <;> rcases hz2 with h | h <;> exact hnb (by tauto)
        · have ha_not_bad : a ∉ bad := (mem_sdiff.mp (hU'T' ha')).2
          have haT : a ∈ T := sdiff_subset (hU'T' ha')
          have hna : ¬ (a = b ∨ a = w b ∨ w a = b ∨ w a = w b) :=
            fun h => ha_not_bad (mem_filter.mpr ⟨haT, h⟩)
          rw [disjoint_left]
          intro z hz1 hz2
          simp only [mem_insert, mem_singleton] at hz1 hz2
          rcases hz1 with rfl | rfl <;> rcases hz2 with h | h <;> exact hna (by tauto)
        · exact hU'disj a ha' b hb' hab

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R4_H2_R1_H1_R1_H3_R1_H2_R1.H1 := by
  classical
  intro T w hinj hnoloopless
  obtain ⟨U, hUT, hcard, hdisj⟩ := extract_disjoint_pairs_aux3 T.card T w rfl hinj
  refine ⟨U, hUT, ?_, hcard⟩
  rw [disjoint_left]
  intro x hxU hxIm
  obtain ⟨q, hqU, hwq⟩ := mem_image.mp hxIm
  by_cases hqx : q = x
  · subst hqx
    exact hnoloopless q (hUT hxU) hwq
  · have hd := hdisj x hxU q hqU (Ne.symm hqx)
    exact (disjoint_left.mp hd) (by simp : x ∈ ({x, w x} : Finset ℕ))
      (by simp [hwq] : x ∈ ({q, w q} : Finset ℕ))
