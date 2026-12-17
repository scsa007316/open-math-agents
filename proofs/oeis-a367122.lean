import OMAStatements.S_oeis_a367122

open Finset OMA.S_oeis_a367122
namespace OMA.P_oeis_a367122

lemma point_card (n : ℕ) : Fintype.card (Point n) = 4*n+4 := by
  simp [Point]; omega

lemma side_card (n : ℕ) (i : Fin 4) : (side n i).card = n+2 := by
  have hi : i ≠ i+1 := by fin_cases i <;> decide
  simp [side, hi]; omega

lemma side_inter_card (n : ℕ) (i j : Fin 4) (h : i ≠ j) :
    (side n i ∩ side n j).card ≤ 1 := by
  have corner_unique : ∀ i j p q : Fin 4, i ≠ j →
      ((p=i ∨ p=i+1) ∧ (p=j ∨ p=j+1)) →
      ((q=i ∨ q=i+1) ∧ (q=j ∨ q=j+1)) → p=q := by decide
  apply Finset.card_le_one.mpr
  intro p hp q hq
  cases p with
  | inl p =>
    cases q with
    | inl q =>
      simp [side] at hp hq
      exact congrArg Sum.inl (corner_unique i j p q h hp hq)
    | inr q =>
      simp only [mem_inter, side, inr_mem_disjSum, mem_product, mem_singleton, mem_univ, and_true] at hq
      exact False.elim (h (hq.1.symm.trans hq.2))
  | inr p =>
    simp only [mem_inter, side, inr_mem_disjSum, mem_product, mem_singleton, mem_univ, and_true] at hp
    exact False.elim (h (hp.1.symm.trans hp.2))

-- shorter proof of `card_split` adapted from merged proofs/oeis-a367118.lean
lemma card_split {α : Type*} [Fintype α] [DecidableEq α]
    (s : Finset α) (k l : ℕ) :
    ((univ.powersetCard (k+l)).filter fun q => (q ∩ s).card = k).card =
      s.card.choose k * (Fintype.card α - s.card).choose l := by
  classical
  have h : ((univ.powersetCard (k+l)).filter fun q => (q ∩ s).card = k).card =
      (s.powersetCard k ×ˢ (univ \ s).powersetCard l).card := by
    apply card_bij (fun q _ => (q ∩ s, q \ s))
    · intro q hq
      simp only [mem_filter, mem_powersetCard, subset_univ, true_and] at hq
      have := card_inter_add_card_sdiff q s
      simp only [mem_product, mem_powersetCard]
      exact ⟨⟨inter_subset_right, hq.2⟩, ⟨by grind, by omega⟩⟩
    · intro q hq r hr he
      have := congrArg (fun p : Finset α × Finset α => p.2 ∪ p.1) he
      simpa [sdiff_union_inter] using this
    · rintro ⟨u,v⟩ huv
      simp only [mem_product, mem_powersetCard] at huv
      have hd : Disjoint u v := disjoint_left.mpr (by grind)
      have hu : (u ∪ v) ∩ s = u := by ext; grind
      have hv : (u ∪ v) \ s = v := by ext; grind
      refine ⟨u ∪ v, ?_, Prod.ext hu hv⟩
      simp [mem_powersetCard, hu, card_union_of_disjoint hd, huv.1.2, huv.2.2]
  rw [h, card_product, card_powersetCard, card_powersetCard,
    card_sdiff_of_subset (subset_univ _), card_univ]

-- shorter proof of `bad_card` adapted from merged proofs/oeis-a367119.lean
lemma bad_card {α : Type*} [Fintype α] [DecidableEq α] (s : Finset α) :
    ((univ.powersetCard 4).filter fun q => 2 < (q ∩ s).card).card =
      s.card.choose 4 + s.card.choose 3 * (Fintype.card α - s.card) := by
  classical
  have he : (univ.powersetCard 4).filter (fun q => 2 < (q ∩ s).card) =
      ((univ.powersetCard 4).filter fun q => (q ∩ s).card = 3) ∪
      ((univ.powersetCard 4).filter fun q => (q ∩ s).card = 4) := by
    ext q
    simp only [mem_filter, mem_union]
    have := card_le_card (inter_subset_left : q ∩ s ⊆ q)
    simp [mem_powersetCard]
    omega
  rw [he, card_union_of_disjoint]
  · simpa [add_comm] using congrArg₂ (· + ·) (card_split s 3 1) (card_split s 4 0)
  · exact disjoint_left.mpr fun q h3 h4 => by grind

lemma chords_count (n : ℕ) :
    (chords n).card + 4 * (n+2).choose 2 = (4*n+4).choose 2 := by
  classical
  have hd : ((univ : Finset (Fin 4)) : Set (Fin 4)).PairwiseDisjoint
      (fun i => (side n i).powersetCard 2) := by
    intro i hi j hj hij
    apply disjoint_left.mpr
    intro c hc hc'
    have hci := mem_powersetCard.mp hc
    have hcj := mem_powersetCard.mp hc'
    have hh := card_le_card (subset_inter hci.1 hcj.1)
    have := side_inter_card n i j hij
    omega
  have he : ((univ.powersetCard 2).filter fun c => ¬ ∀ i : Fin 4, ¬ c ⊆ side n i) =
      univ.biUnion (fun i => (side n i).powersetCard 2) := by
    ext c
    simp only [mem_filter, mem_powersetCard, subset_univ, true_and, not_forall,
      not_not, mem_biUnion, mem_univ, true_and]
    tauto
  have hh := card_filter_add_card_filter_not (s := (univ : Finset (Point n)).powersetCard 2)
    (fun c => ∀ i : Fin 4, ¬ c ⊆ side n i)
  rw [he, card_biUnion hd] at hh
  simpa [chords, card_powersetCard, side_card, point_card, add_comm] using hh

lemma crossings_count (n : ℕ) :
    (crossings n).card + 4 * ((n+2).choose 4 + (n+2).choose 3 * (3*n+2)) =
      (4*n+4).choose 4 := by
  classical
  let B := fun i : Fin 4 => (univ.powersetCard 4).filter
    fun q : Finset (Point n) => 2 < (q ∩ side n i).card
  have hd : ((univ : Finset (Fin 4)) : Set (Fin 4)).PairwiseDisjoint B := by
    intro i hi j hj hij
    apply disjoint_left.mpr
    intro q hqi hqj
    simp only [B, mem_filter, mem_powersetCard, subset_univ, true_and] at hqi hqj
    have hu : (q ∩ side n i) ∪ (q ∩ side n j) ⊆ q :=
      union_subset inter_subset_left inter_subset_left
    have hI : (q ∩ side n i) ∩ (q ∩ side n j) ⊆ side n i ∩ side n j := by
      intro x hx
      simp only [mem_inter] at hx ⊢
      exact ⟨hx.1.2, hx.2.2⟩
    have huc := card_le_card hu
    have hic := card_le_card hI
    have hs := side_inter_card n i j hij
    have hcard := card_union_add_card_inter (q ∩ side n i) (q ∩ side n j)
    omega
  have he : ((univ.powersetCard 4).filter fun q =>
      ¬ ∀ i : Fin 4, (q ∩ side n i).card ≤ 2) = univ.biUnion B := by
    ext q
    simp only [B, mem_filter, mem_biUnion, mem_univ, true_and, not_forall, not_le]
    tauto
  have hB : ∀ i : Fin 4, (B i).card =
      (n+2).choose 4 + (n+2).choose 3 * (3*n+2) := by
    intro i
    dsimp [B]
    rw [bad_card, side_card, point_card]
    congr 2
    omega
  have hh := card_filter_add_card_filter_not (s := (univ : Finset (Point n)).powersetCard 4)
    (fun q => ∀ i : Fin 4, (q ∩ side n i).card ≤ 2)
  rw [he, card_biUnion hd] at hh
  simpa [crossings, card_powersetCard, hB, point_card, add_comm] using hh

lemma result (n : ℕ) :
    (a n : ℚ) = 17 * (n : ℚ)^4 + 38 * (n : ℚ)^3 +
      37 * (n : ℚ)^2 + 24 * (n : ℚ) + 8 := by
  have hd : ((chords n).card : ℚ) + 4 * ((n+2).choose 2 : ℚ) =
      ((4*n+4).choose 2 : ℚ) := by exact_mod_cast chords_count n
  have hx : ((crossings n).card : ℚ) +
      4 * (((n+2).choose 4 : ℚ) + ((n+2).choose 3 : ℚ) * (3*(n:ℚ)+2)) =
      ((4*n+4).choose 4 : ℚ) := by exact_mod_cast crossings_count n
  norm_num [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right] at hd hx
  simp only [a, point_card, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat]
  nlinarith

end OMA.P_oeis_a367122

theorem OMA.solution : type_of% @OMA.S_oeis_a367122.main := by
  intro n
  exact OMA.P_oeis_a367122.result n
