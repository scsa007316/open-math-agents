import OMAReductions.R_Erdos723_erdos_723_variants_leq_11_R1_H2_R2_H4_R2

/-!
Pure-kernel proof of `Erdos723.erdos_723.variants.leq_11.R1.H2.R2.H4.R2.H1`:
every indecomposable weight-19 codeword in the extended binary code of a
projective plane of order 10 has line-intersection profile `(n₁ = 68, n₃ = 37, n₅ = 6)`,
point-degree identity `d₃ + 2 d₅ = 9` (on `S`) or `4` (off `S`), and is orthogonal
to the dual code.
-/

-- Step Erdos723.erdos_723.variants.leq_11.R1.H2.R2.H4.R2.H1: hypothesis H1 of reduction Erdos723.erdos_723.variants.leq_11.R1.H2.R2.H4.R2

open Finset

private lemma zmod2_eq_one_of_ne_zero {x : ZMod 2} (hx : x ≠ 0) : x = 1 := by
  fin_cases x
  · exact (hx rfl).elim
  · rfl

private lemma zmod2_add_self (x : ZMod 2) : x + x = 0 := by
  fin_cases x <;> decide

private lemma zmod2_cast_eq_one_iff (m : ℕ) : (m : ZMod 2) = 1 ↔ m % 2 = 1 := by
  have h : (m : ZMod 2) = ((m % 2 : ℕ) : ZMod 2) := by
    rw [ZMod.natCast_mod]
  rw [h]
  rcases Nat.mod_two_eq_zero_or_one m with hm | hm
  · rw [hm]; decide
  · rw [hm]; decide

private lemma sum_ite_mem_univ {α β : Type*} [Fintype α] [DecidableEq α] [AddCommMonoid β]
    (S : Finset α) (f : α → β) :
    (∑ x : α, if x ∈ S then f x else 0) = ∑ x ∈ S, f x := by
  rw [sum_ite_mem, univ_inter]

theorem OMA.solution : OMA.R_Erdos723_erdos_723_variants_leq_11_R1_H2_R2_H4_R2.H1 := by
  intro incidence hLine hPt hLL hPP
  dsimp only
  intro a hwt hind
  let word : (Fin 111 → ZMod 2) → Fin 112 → ZMod 2 := fun c =>
    Fin.cons (∑ l, c l) (fun p : Fin 111 => ∑ l, c l * (if incidence l p = true then 1 else 0))
  let wt : (Fin 111 → ZMod 2) → ℕ := fun c => hammingNorm (fun p : Fin 111 => word c p.succ)
  let k (S : Finset (Fin 111)) (l : Fin 111) : ℕ := (S.filter fun p => incidence l p = true).card
  let n (S : Finset (Fin 111)) (j : ℕ) : ℕ := (univ.filter fun l => k S l = j).card
  let d (S : Finset (Fin 111)) (p : Fin 111) (j : ℕ) : ℕ :=
    (univ.filter fun l => k S l = j ∧ incidence l p = true).card
  let S : Finset (Fin 111) := univ.filter fun p => word a p.succ ≠ 0
  have hS_card : S.card = 19 := by
    simpa [S, wt, word, hammingNorm] using hwt
  have hword_succ : ∀ c p, word c p.succ = ∑ l, c l * (if incidence l p = true then (1 : ZMod 2) else 0) := by
    intro c p
    simp [word]
  have hword_S : ∀ p, word a p.succ = if p ∈ S then 1 else 0 := by
    intro p
    by_cases hp : p ∈ S
    · rw [if_pos hp]
      exact zmod2_eq_one_of_ne_zero (mem_filter.mp hp).2
    · rw [if_neg hp]
      have : ¬ word a p.succ ≠ 0 := fun h => hp (mem_filter.mpr ⟨mem_univ p, h⟩)
      exact not_not.mp this
  have h_orth : ∀ z : Fin 111 → ZMod 2,
      (∀ l, (∑ p, (if incidence l p = true then (1 : ZMod 2) else 0) * z p) = 0) →
      (∑ p ∈ S, z p) = 0 := by
    intro z hz
    calc
      (∑ p ∈ S, z p)
          = ∑ p : Fin 111, if p ∈ S then z p else 0 := (sum_ite_mem_univ S z).symm
      _ = ∑ p : Fin 111, word a p.succ * z p := by
            refine sum_congr rfl ?_
            intro p _
            rw [hword_S p]
            by_cases hp : p ∈ S <;> simp [hp]
      _ = ∑ p : Fin 111, (∑ l : Fin 111, a l * (if incidence l p = true then (1 : ZMod 2) else 0)) * z p := by
            refine sum_congr rfl ?_
            intro p _
            rw [hword_succ]
      _ = ∑ l : Fin 111, a l * (∑ p : Fin 111, (if incidence l p = true then (1 : ZMod 2) else 0) * z p) := by
            simp_rw [sum_mul, mul_assoc]
            rw [sum_comm]
            refine sum_congr rfl ?_
            intro l _
            rw [← mul_sum]
      _ = 0 := by
            refine sum_eq_zero ?_
            intro l _
            rw [hz l, mul_zero]
  have h_sum_a : (∑ l : Fin 111, a l) = 1 := by
    have h1 : (∑ p : Fin 111, word a p.succ) = 1 := by
      calc
        (∑ p : Fin 111, word a p.succ)
            = ∑ p : Fin 111, if p ∈ S then (1 : ZMod 2) else 0 := by
              refine sum_congr rfl ?_
              intro p _; exact hword_S p
        _ = ∑ _p ∈ S, (1 : ZMod 2) := sum_ite_mem_univ S (fun _ => (1 : ZMod 2))
        _ = (S.card : ZMod 2) := by rw [sum_const, nsmul_eq_mul, mul_one]
        _ = ((19 : ℕ) : ZMod 2) := by rw [hS_card]
        _ = 1 := by decide
    have h2 : (∑ p : Fin 111, word a p.succ) = ∑ l : Fin 111, a l := by
      calc
        (∑ p : Fin 111, word a p.succ)
            = ∑ p : Fin 111, ∑ l : Fin 111, a l * (if incidence l p = true then (1 : ZMod 2) else 0) := by
              refine sum_congr rfl ?_
              intro p _
              rw [hword_succ]
        _ = ∑ l : Fin 111, a l * (∑ p : Fin 111, (if incidence l p = true then (1 : ZMod 2) else 0)) := by
              rw [sum_comm]
              refine sum_congr rfl ?_
              intro l _
              rw [← mul_sum]
        _ = ∑ l : Fin 111, a l := by
              refine sum_congr rfl ?_
              intro l _
              have hc : (∑ p : Fin 111, (if incidence l p = true then (1 : ZMod 2) else 0)) = 1 := by
                rw [← sum_filter, sum_const, nsmul_eq_mul, mul_one, hLine l]
                decide
              rw [hc, mul_one]
    exact h2.symm.trans h1
  have h_k_odd : ∀ l : Fin 111, k S l % 2 = 1 := by
    intro l
    rw [← zmod2_cast_eq_one_iff]
    have h1 : (k S l : ZMod 2) = ∑ p : Fin 111, word a p.succ * (if incidence l p = true then (1 : ZMod 2) else 0) := by
      calc
        (k S l : ZMod 2)
            = ∑ _p ∈ S.filter (fun p => incidence l p = true), (1 : ZMod 2) := by
              dsimp [k]; rw [sum_const, nsmul_eq_mul, mul_one]
        _ = ∑ p ∈ S, (if incidence l p = true then (1 : ZMod 2) else 0) := by
              rw [sum_filter]
        _ = ∑ p : Fin 111, if p ∈ S then (if incidence l p = true then (1 : ZMod 2) else 0) else 0 :=
              (sum_ite_mem_univ S (fun p => if incidence l p = true then (1 : ZMod 2) else 0)).symm
        _ = ∑ p : Fin 111, word a p.succ * (if incidence l p = true then (1 : ZMod 2) else 0) := by
              refine sum_congr rfl ?_
              intro p _
              rw [hword_S p]
              by_cases hp : p ∈ S <;> by_cases hlp : incidence l p = true <;> simp [hp, hlp]
    have h2 : (∑ p : Fin 111, word a p.succ * (if incidence l p = true then (1 : ZMod 2) else 0)) = 1 := by
      calc
        (∑ p : Fin 111, word a p.succ * (if incidence l p = true then (1 : ZMod 2) else 0))
            = ∑ p : Fin 111, (∑ l' : Fin 111, a l' * (if incidence l' p = true then (1 : ZMod 2) else 0)) *
                (if incidence l p = true then (1 : ZMod 2) else 0) := by
              refine sum_congr rfl ?_
              intro p _
              rw [hword_succ]
        _ = ∑ l' : Fin 111, a l' *
              (∑ p : Fin 111, (if incidence l' p = true then (1 : ZMod 2) else 0) *
                (if incidence l p = true then (1 : ZMod 2) else 0)) := by
              simp_rw [sum_mul, mul_assoc]
              rw [sum_comm]
              refine sum_congr rfl ?_
              intro l' _
              rw [← mul_sum]
        _ = ∑ l' : Fin 111, a l' := by
              refine sum_congr rfl ?_
              intro l' _
              have hinter : (∑ p : Fin 111, (if incidence l' p = true then (1 : ZMod 2) else 0) *
                  (if incidence l p = true then (1 : ZMod 2) else 0)) = 1 := by
                by_cases heq : l' = l
                · subst heq
                  have : ∀ p : Fin 111,
                      (if incidence l' p = true then (1 : ZMod 2) else 0) *
                        (if incidence l' p = true then (1 : ZMod 2) else 0) =
                      (if incidence l' p = true then (1 : ZMod 2) else 0) := by
                    intro p; by_cases h : incidence l' p = true <;> simp [h]
                  simp_rw [this]
                  rw [← sum_filter, sum_const, nsmul_eq_mul, mul_one, hLine l']
                  decide
                · rcases hLL l' l heq with ⟨p0, ⟨hp0l', hp0l⟩, hp0u⟩
                  rw [sum_eq_single p0]
                  · simp [hp0l', hp0l]
                  · intro p _ hpne
                    by_cases h1' : incidence l' p = true <;> by_cases h2' : incidence l p = true
                    · exact (hpne (hp0u p ⟨h1', h2'⟩)).elim
                    · simp [h1', h2']
                    · simp [h1', h2']
                    · simp [h1', h2']
                  · intro hmem; exact (hmem (mem_univ p0)).elim
              rw [hinter, mul_one]
        _ = 1 := h_sum_a
    exact h1.trans h2
  have h_k_le_5 : ∀ l : Fin 111, k S l ≤ 5 := by
    intro l
    by_contra hgt
    have hk_ge : 7 ≤ k S l := by
      have hodd := h_k_odd l
      omega
    let e : Fin 111 → ZMod 2 := fun m => if m = l then 1 else 0
    let b : Fin 111 → ZMod 2 := fun m => a m + e m
    have hword_add : word a = word b + word e := by
      ext i
      refine Fin.cases ?_ ?_ i
      · simp only [word, Pi.add_apply, Fin.cons_zero, b]
        rw [← sum_add_distrib]
        refine sum_congr rfl ?_
        intro m _
        rw [add_assoc, zmod2_add_self, add_zero]
      · intro p
        simp only [word, Pi.add_apply, Fin.cons_succ, b]
        rw [← sum_add_distrib]
        refine sum_congr rfl ?_
        intro m _
        rw [← add_mul, add_assoc, zmod2_add_self, add_zero]
    have hword_e : ∀ p : Fin 111, word e p.succ = if incidence l p = true then 1 else 0 := by
      intro p
      rw [hword_succ]
      rw [sum_eq_single l]
      · simp [e]
      · intro m _ hne; simp [e, hne]
      · intro hmem; exact (hmem (mem_univ l)).elim
    have hwt_e : wt e < 19 := by
      have he11 : wt e = 11 := by
        dsimp [wt, hammingNorm]
        have hfilt : (univ.filter fun p : Fin 111 => word e p.succ ≠ 0) =
            (univ.filter fun p : Fin 111 => incidence l p = true) := by
          ext p
          rw [mem_filter, mem_filter, hword_e p]
          by_cases h : incidence l p = true <;> simp [h]
        rw [hfilt, hLine l]
      omega
    have hwt_b : wt b < 19 := by
      let L : Finset (Fin 111) := univ.filter fun p => incidence l p = true
      have hL_card : L.card = 11 := hLine l
      have hSL_card : (S ∩ L).card = k S l := by
        have : S ∩ L = S.filter (fun p => incidence l p = true) := by
          ext p; simp only [L, mem_inter, mem_filter, mem_univ, true_and]
        rw [this]
      have hfilt_b : (univ.filter fun p : Fin 111 => word b p.succ ≠ 0) = (S \ L) ∪ (L \ S) := by
        ext p
        simp only [mem_filter, mem_univ, true_and, mem_union, mem_sdiff]
        have hbp : word b p.succ = word a p.succ + word e p.succ := by
          have := congrFun hword_add p.succ
          simp only [Pi.add_apply] at this
          calc
            word b p.succ = word b p.succ + (word e p.succ + word e p.succ) := by
              rw [zmod2_add_self, add_zero]
            _ = (word b p.succ + word e p.succ) + word e p.succ := by rw [add_assoc]
            _ = word a p.succ + word e p.succ := by rw [← this]
        rw [hbp, hword_S p, hword_e p]
        by_cases hpS : p ∈ S <;> by_cases hpL : incidence l p = true
        · have hLmem : p ∈ L := mem_filter.mpr ⟨mem_univ p, hpL⟩
          simp [hpS, hpL, hLmem, zmod2_add_self]
        · have hLmem : p ∉ L := fun h => hpL (mem_filter.mp h).2
          simp [hpS, hpL, hLmem]
        · have hLmem : p ∈ L := mem_filter.mpr ⟨mem_univ p, hpL⟩
          simp [hpS, hpL, hLmem]
        · have hLmem : p ∉ L := fun h => hpL (mem_filter.mp h).2
          simp [hpS, hpL, hLmem]
      have hdisj : Disjoint (S \ L) (L \ S) := by
        rw [disjoint_left]
        intro p hp1 hp2
        exact (mem_sdiff.mp hp1).2 (mem_sdiff.mp hp2).1
      have hcard_b : wt b = (S \ L).card + (L \ S).card := by
        dsimp [wt, hammingNorm]
        rw [hfilt_b, card_union_of_disjoint hdisj]
      have h1 : (S \ L).card + (S ∩ L).card = S.card := card_sdiff_add_card_inter S L
      have h2 : (L \ S).card + (L ∩ S).card = L.card := card_sdiff_add_card_inter L S
      rw [inter_comm] at h2
      omega
    exact hind b e hwt_b hwt_e hword_add
  have h_k_vals : ∀ l : Fin 111, k S l = 1 ∨ k S l = 3 ∨ k S l = 5 := by
    intro l
    have hodd := h_k_odd l
    have hle := h_k_le_5 l
    omega
  have h_d : ∀ p : Fin 111, d S p 3 + 2 * d S p 5 = if p ∈ S then 9 else 4 := by
    intro p
    let Lp : Finset (Fin 111) := univ.filter fun l => incidence l p = true
    have hLp_card : Lp.card = 11 := hPt p
    have hU : Lp = (Lp.filter fun l => k S l = 1) ∪ ((Lp.filter fun l => k S l = 3) ∪ (Lp.filter fun l => k S l = 5)) := by
      ext l
      simp only [mem_union, mem_filter]
      constructor
      · intro hl
        rcases h_k_vals l with h | h | h
        · exact Or.inl ⟨hl, h⟩
        · exact Or.inr (Or.inl ⟨hl, h⟩)
        · exact Or.inr (Or.inr ⟨hl, h⟩)
      · rintro (⟨hl, _⟩ | ⟨hl, _⟩ | ⟨hl, _⟩) <;> exact hl
    have hd1 : Disjoint (Lp.filter fun l => k S l = 1) ((Lp.filter fun l => k S l = 3) ∪ (Lp.filter fun l => k S l = 5)) := by
      rw [disjoint_left]
      intro l hl1 hl2
      have h1 := (mem_filter.mp hl1).2
      rcases mem_union.mp hl2 with h3 | h5
      · have := (mem_filter.mp h3).2; omega
      · have := (mem_filter.mp h5).2; omega
    have hd35 : Disjoint (Lp.filter fun l => k S l = 3) (Lp.filter fun l => k S l = 5) := by
      rw [disjoint_left]
      intro l hl3 hl5
      have h3 := (mem_filter.mp hl3).2
      have h5 := (mem_filter.mp hl5).2
      omega
    have hcard_eq : ∀ j, (Lp.filter fun l => k S l = j).card = d S p j := by
      intro j
      dsimp only [d]
      apply congrArg card
      ext l
      simp only [Lp, mem_filter, mem_univ, true_and]
      exact ⟨fun ⟨h1, h2⟩ => ⟨h2, h1⟩, fun ⟨h1, h2⟩ => ⟨h2, h1⟩⟩
    have h_part : d S p 1 + d S p 3 + d S p 5 = 11 := by
      have := congrArg card hU
      rw [hLp_card, card_union_of_disjoint hd1, card_union_of_disjoint hd35,
          hcard_eq 1, hcard_eq 3, hcard_eq 5] at this
      omega
    have h_sum1 : (∑ l ∈ Lp, k S l) = d S p 1 + 3 * d S p 3 + 5 * d S p 5 := by
      conv_lhs => rw [hU]
      rw [sum_union hd1, sum_union hd35]
      have hs : ∀ j, (∑ l ∈ Lp.filter (fun l => k S l = j), k S l) = j * d S p j := by
        intro j
        calc
          (∑ l ∈ Lp.filter (fun l => k S l = j), k S l)
              = ∑ _l ∈ Lp.filter (fun l => k S l = j), j := by
                refine sum_congr rfl ?_
                intro l hl; exact (mem_filter.mp hl).2
          _ = (Lp.filter (fun l => k S l = j)).card * j := by rw [sum_const, smul_eq_mul]
          _ = j * d S p j := by rw [hcard_eq j, mul_comm]
      rw [hs 1, hs 3, hs 5]
      omega
    have h_sum2 : (∑ l ∈ Lp, k S l) = if p ∈ S then 29 else 19 := by
      have hswap : (∑ l ∈ Lp, k S l) = ∑ q ∈ S, (Lp.filter fun l => incidence l q = true).card := by
        calc
          (∑ l ∈ Lp, k S l)
              = ∑ l ∈ Lp, ∑ q ∈ S, (if incidence l q = true then 1 else 0) := by
                refine sum_congr rfl ?_
                intro l _
                dsimp only [k]
                rw [card_filter]
          _ = ∑ q ∈ S, ∑ l ∈ Lp, (if incidence l q = true then 1 else 0) := sum_comm
          _ = ∑ q ∈ S, (Lp.filter fun l => incidence l q = true).card := by
                refine sum_congr rfl ?_
                intro q _
                rw [card_filter]
      rw [hswap]
      have hterm : ∀ q ∈ S, (Lp.filter fun l => incidence l q = true).card = if q = p then 11 else 1 := by
        intro q _
        by_cases hqp : q = p
        · subst hqp
          rw [if_pos rfl]
          have : (Lp.filter fun l => incidence l q = true) = Lp := by
            ext l; simp only [Lp, mem_filter, mem_univ, true_and, and_self]
          rw [this, hLp_card]
        · rw [if_neg hqp]
          rcases hPP p q (Ne.symm hqp) with ⟨l0, ⟨hl0p, hl0q⟩, hl0u⟩
          have : (Lp.filter fun l => incidence l q = true) = {l0} := by
            ext l
            simp only [mem_filter, Lp, mem_univ, true_and, mem_singleton]
            constructor
            · rintro ⟨hlp, hlq⟩; exact hl0u l ⟨hlp, hlq⟩
            · rintro rfl; exact ⟨hl0p, hl0q⟩
          rw [this, card_singleton]
      rw [sum_congr rfl hterm]
      by_cases hpS : p ∈ S
      · rw [if_pos hpS]
        rw [← add_sum_erase S _ hpS, if_pos rfl]
        have hrest : (∑ q ∈ S.erase p, if q = p then 11 else 1) = (S.erase p).card := by
          calc
            (∑ q ∈ S.erase p, if q = p then 11 else 1)
                = ∑ _q ∈ S.erase p, 1 := by
                  refine sum_congr rfl ?_
                  intro q hq
                  rw [if_neg (mem_erase.mp hq).1]
            _ = (S.erase p).card := by rw [sum_const, smul_eq_mul, mul_one]
        rw [hrest, card_erase_of_mem hpS, hS_card]
      · rw [if_neg hpS]
        have hrest : (∑ q ∈ S, if q = p then 11 else 1) = S.card := by
          calc
            (∑ q ∈ S, if q = p then 11 else 1)
                = ∑ _q ∈ S, 1 := by
                  refine sum_congr rfl ?_
                  intro q hq
                  have hqp : q ≠ p := fun h => hpS (h ▸ hq)
                  rw [if_neg hqp]
            _ = S.card := by rw [sum_const, smul_eq_mul, mul_one]
        rw [hrest, hS_card]
    by_cases hpS : p ∈ S
    · rw [if_pos hpS] at h_sum2 ⊢; omega
    · rw [if_neg hpS] at h_sum2 ⊢; omega
  have h_n : n S 1 = 68 ∧ n S 3 = 37 ∧ n S 5 = 6 := by
    let U : Finset (Fin 111) := univ
    have hU : U = (U.filter fun l => k S l = 1) ∪ ((U.filter fun l => k S l = 3) ∪ (U.filter fun l => k S l = 5)) := by
      ext l
      simp only [U, mem_union, mem_filter, mem_univ, true_and, true_iff]
      exact h_k_vals l
    have hd1 : Disjoint (U.filter fun l => k S l = 1) ((U.filter fun l => k S l = 3) ∪ (U.filter fun l => k S l = 5)) := by
      rw [disjoint_left]
      intro l hl1 hl2
      have h1 := (mem_filter.mp hl1).2
      rcases mem_union.mp hl2 with h3 | h5
      · have := (mem_filter.mp h3).2; omega
      · have := (mem_filter.mp h5).2; omega
    have hd35 : Disjoint (U.filter fun l => k S l = 3) (U.filter fun l => k S l = 5) := by
      rw [disjoint_left]
      intro l hl3 hl5
      have h3 := (mem_filter.mp hl3).2
      have h5 := (mem_filter.mp hl5).2
      omega
    have hcard_n : ∀ j, (U.filter fun l => k S l = j).card = n S j := fun _ => rfl
    have h_eq0 : n S 1 + n S 3 + n S 5 = 111 := by
      have := congrArg card hU
      rw [card_union_of_disjoint hd1, card_union_of_disjoint hd35,
          hcard_n 1, hcard_n 3, hcard_n 5] at this
      have hUc : U.card = 111 := by simp [U]
      rw [hUc] at this
      omega
    have h_sum_k : (∑ l ∈ U, k S l) = n S 1 + 3 * n S 3 + 5 * n S 5 := by
      conv_lhs => rw [hU]
      rw [sum_union hd1, sum_union hd35]
      have hs : ∀ j, (∑ l ∈ U.filter (fun l => k S l = j), k S l) = j * n S j := by
        intro j
        calc
          (∑ l ∈ U.filter (fun l => k S l = j), k S l)
              = ∑ _l ∈ U.filter (fun l => k S l = j), j := by
                refine sum_congr rfl ?_
                intro l hl; exact (mem_filter.mp hl).2
          _ = (U.filter (fun l => k S l = j)).card * j := by rw [sum_const, smul_eq_mul]
          _ = j * n S j := by rw [hcard_n j, mul_comm]
      rw [hs 1, hs 3, hs 5]
      omega
    have h_eq1 : n S 1 + 3 * n S 3 + 5 * n S 5 = 209 := by
      rw [← h_sum_k]
      calc
        (∑ l ∈ U, k S l)
            = ∑ l ∈ U, ∑ p ∈ S, (if incidence l p = true then 1 else 0) := by
              refine sum_congr rfl ?_
              intro l _
              dsimp only [k]
              rw [card_filter]
        _ = ∑ p ∈ S, ∑ l ∈ U, (if incidence l p = true then 1 else 0) := sum_comm
        _ = ∑ _p ∈ S, 11 := by
              refine sum_congr rfl ?_
              intro p _
              rw [← card_filter]
              exact hPt p
        _ = S.card * 11 := by rw [sum_const, smul_eq_mul]
        _ = 209 := by rw [hS_card]
    have h_sum_k2 : (∑ l ∈ U, k S l * (k S l - 1)) = 6 * n S 3 + 20 * n S 5 := by
      conv_lhs => rw [hU]
      rw [sum_union hd1, sum_union hd35]
      have hs : ∀ j, (∑ l ∈ U.filter (fun l => k S l = j), k S l * (k S l - 1)) = (j * (j - 1)) * n S j := by
        intro j
        calc
          (∑ l ∈ U.filter (fun l => k S l = j), k S l * (k S l - 1))
              = ∑ _l ∈ U.filter (fun l => k S l = j), (j * (j - 1)) := by
                refine sum_congr rfl ?_
                intro l hl; rw [(mem_filter.mp hl).2]
          _ = (U.filter (fun l => k S l = j)).card * (j * (j - 1)) := by rw [sum_const, smul_eq_mul]
          _ = (j * (j - 1)) * n S j := by rw [hcard_n j, mul_comm]
      rw [hs 1, hs 3, hs 5]
      omega
    have h_eq2 : 6 * n S 3 + 20 * n S 5 = 342 := by
      rw [← h_sum_k2]
      have hterm : ∀ l : Fin 111, k S l * (k S l - 1) =
          (S.offDiag.filter fun pq => incidence l pq.1 = true ∧ incidence l pq.2 = true).card := by
        intro l
        have hsub : (S.filter fun p => incidence l p = true).offDiag =
            (S.offDiag.filter fun pq => incidence l pq.1 = true ∧ incidence l pq.2 = true) := by
          ext ⟨p, q⟩
          simp [mem_offDiag, and_assoc, and_left_comm, and_comm]
        rw [← hsub, offDiag_card]
        dsimp only [k]
        cases hkl : (S.filter fun p => incidence l p = true).card with
        | zero => simp
        | succ m =>
          have hmul : (m + 1) * (m + 1) = (m + 1) * m + (m + 1) := by ring
          rw [Nat.add_sub_cancel, hmul, Nat.add_sub_cancel]
      calc
        (∑ l ∈ U, k S l * (k S l - 1))
            = ∑ l ∈ U, ∑ pq ∈ S.offDiag, (if incidence l pq.1 = true ∧ incidence l pq.2 = true then 1 else 0) := by
              refine sum_congr rfl ?_
              intro l _
              rw [hterm l, card_filter]
        _ = ∑ pq ∈ S.offDiag, ∑ l ∈ U, (if incidence l pq.1 = true ∧ incidence l pq.2 = true then 1 else 0) :=
              sum_comm
        _ = ∑ _pq ∈ S.offDiag, 1 := by
              refine sum_congr rfl ?_
              intro pq hpq
              have hne : pq.1 ≠ pq.2 := (mem_offDiag.mp hpq).2.2
              rcases hPP pq.1 pq.2 hne with ⟨l0, ⟨hl01, hl02⟩, hl0u⟩
              rw [sum_eq_single l0]
              · simp [hl01, hl02]
              · intro l _ hlne
                rw [if_neg]
                rintro ⟨h1, h2⟩
                exact hlne (hl0u l ⟨h1, h2⟩)
              · intro hmem; exact (hmem (mem_univ l0)).elim
        _ = S.offDiag.card := by rw [sum_const, smul_eq_mul, mul_one]
        _ = 342 := by
              rw [offDiag_card, hS_card]
    omega
  exact ⟨S, ⟨hS_card, h_k_vals, h_n, h_d⟩, h_orth⟩
