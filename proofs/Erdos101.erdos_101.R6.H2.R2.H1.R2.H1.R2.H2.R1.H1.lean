import OMAReductions.R_Erdos101_erdos_101_R6_H2_R2_H1_R2_H1_R2_H2_R1
import Mathlib
open Finset

/-!
# Proof of `Erdos101.erdos_101.R6.H2.R2.H1.R2.H1.R2.H2.R1.H1`

Order `U` lexicographically by first coordinate and split it into `K` chunks of size at most
`⌈|U|/K⌉`. Any vertex `q ∈ Q` hitting two distinct points in the same chunk is uniquely
determined by that pair, removing at most `4 * K * (|U|/K + 1)^2` incidences.
Pigeonholing the four occupied chunks and the chunk of the popular line, then applying
Markov's inequality using `deg_Q(a) ≤ |U|`, yields the required subset `S ⊆ T ∩ B k`.
-/

namespace Erdos101R6H1Proof

open EuclideanGeometry
open scoped Classical BigOperators

private noncomputable def qOfPair (p : ℝ² × ℝ²) : ℝ² :=
  !₂[(p.1 1 - p.2 1) / (p.1 0 - p.2 0),
    p.1 0 * ((p.1 1 - p.2 1) / (p.1 0 - p.2 0)) - p.1 1]

private lemma eq_qOfPair {a b q : ℝ²} (hne : a ≠ b)
    (ha : q 1 = a 0 * q 0 - a 1) (hb : q 1 = b 0 * q 0 - b 1) :
    q = qOfPair (a, b) := by
  have hx : a 0 ≠ b 0 := by
    intro h0
    apply hne
    rw [h0] at ha
    have h1 : a 1 = b 1 := by linarith
    ext i
    fin_cases i
    · exact h0
    · exact h1
  have hsub : a 0 - b 0 ≠ 0 := sub_ne_zero.mpr hx
  have hq0 : q 0 = (a 1 - b 1) / (a 0 - b 0) := by
    field_simp [hsub]
    linarith
  have hq1 : q 1 = a 0 * ((a 1 - b 1) / (a 0 - b 0)) - a 1 := by
    rw [ha, hq0]
  ext i
  fin_cases i
  · exact hq0
  · exact hq1

private lemma div_block_card_le {n K c : ℕ} (hK : 0 < K) :
    ((univ : Finset (Fin n)).filter (fun i => i.val * K / n = c)).card ≤ n / K + 1 := by
  by_cases hn : n = 0
  · subst hn
    simp
  let s := ((univ : Finset (Fin n)).filter (fun i => i.val * K / n = c)).image Fin.val
  have hcard : ((univ : Finset (Fin n)).filter (fun i => i.val * K / n = c)).card = s.card :=
    (card_image_of_injective _ Fin.val_injective).symm
  rw [hcard]
  by_cases hs : s.Nonempty
  · let m := s.min' hs
    have hm_mem : m ∈ s := min'_mem s hs
    have hsub : s ⊆ Finset.Ico m (m + (n / K + 1)) := by
      intro x hx
      have hmx : m ≤ x := min'_le s x hx
      obtain ⟨i, hi, rfl⟩ := mem_image.mp hx
      obtain ⟨j, hj, hjm⟩ := mem_image.mp hm_mem
      have hi_eq : i.val * K / n = c := (mem_filter.mp hi).2
      have hj_eq : j.val * K / n = c := (mem_filter.mp hj).2
      have hm_lo : c * n ≤ j.val * K := by
        rw [← hj_eq]
        exact Nat.div_mul_le_self _ n
      have hi_hi : i.val * K < (c + 1) * n := by
        rw [← hi_eq, add_mul, one_mul]
        exact Nat.lt_div_mul_add (Nat.pos_of_ne_zero hn)
      have hjm_le : j.val ≤ i.val := hjm.symm ▸ hmx
      have hdiff_mul : (i.val - j.val) * K < n := by
        rw [Nat.sub_mul]
        have : (c + 1) * n = c * n + n := by ring
        omega
      have hdiv_lt : i.val - j.val ≤ n / K := by
        by_contra! hbig
        have h1 : (n / K + 1) * K ≤ (i.val - j.val) * K := Nat.mul_le_mul_right K hbig
        have h2 : n < (n / K + 1) * K := by
          have := Nat.lt_div_mul_add (a := n) hK
          linarith
        omega
      exact mem_Ico.mpr ⟨hmx, by omega⟩
    exact (card_le_card hsub).trans (by simp)
  · rw [not_nonempty_iff_eq_empty.mp hs]
    simp

private lemma markov_subset {α : Type*} [DecidableEq α] (A U : Finset α) (hAU : A ⊆ U) (d : α → ℕ)
    (η : ℝ) (hη : 0 ≤ η) (hpos : 0 < (U.card : ℝ))
    (hub : ∀ a ∈ A, d a ≤ U.card)
    (hlb : 2 * η * (U.card : ℝ) ^ 2 ≤ ∑ a ∈ A, (d a : ℝ)) :
    η * (U.card : ℝ) ≤ ((A.filter (fun a => η * (U.card : ℝ) ≤ (d a : ℝ))).card : ℝ) := by
  let S : Finset α := A.filter (fun a => η * (U.card : ℝ) ≤ (d a : ℝ))
  have hsplit : ∑ a ∈ A, (d a : ℝ) = ∑ a ∈ S, (d a : ℝ) + ∑ a ∈ A \ S, (d a : ℝ) := by
    rw [← sum_sdiff (filter_subset (fun a => η * (U.card : ℝ) ≤ (d a : ℝ)) A),
      add_comm]
  have hs1 : ∑ a ∈ S, (d a : ℝ) ≤ (S.card : ℝ) * (U.card : ℝ) := by
    calc ∑ a ∈ S, (d a : ℝ)
        ≤ ∑ _a ∈ S, (U.card : ℝ) :=
          sum_le_sum fun a ha => by exact_mod_cast hub a (mem_filter.mp ha).1
      _ = (S.card : ℝ) * (U.card : ℝ) := by rw [sum_const, nsmul_eq_mul]
  have hcard_le : ((A \ S).card : ℝ) ≤ U.card :=
    Nat.cast_le.mpr (card_le_card (sdiff_subset.trans hAU))
  have hs2 : ∑ a ∈ A \ S, (d a : ℝ) ≤ (U.card : ℝ) * (η * (U.card : ℝ)) := by
    calc ∑ a ∈ A \ S, (d a : ℝ)
        ≤ ∑ _a ∈ A \ S, (η * (U.card : ℝ)) := by
          refine sum_le_sum fun a ha => ?_
          have hnot : ¬ η * (U.card : ℝ) ≤ (d a : ℝ) := fun hle =>
            (mem_sdiff.mp ha).2 (mem_filter.mpr ⟨(mem_sdiff.mp ha).1, hle⟩)
          linarith
      _ = ((A \ S).card : ℝ) * (η * (U.card : ℝ)) := by rw [sum_const, nsmul_eq_mul]
      _ ≤ (U.card : ℝ) * (η * (U.card : ℝ)) := mul_le_mul_of_nonneg_right hcard_le (by positivity)
  have hcomb : 2 * η * (U.card : ℝ) ^ 2 ≤ (S.card : ℝ) * (U.card : ℝ) + η * (U.card : ℝ) ^ 2 := by
    linarith
  have hmul : η * (U.card : ℝ) * (U.card : ℝ) ≤ (S.card : ℝ) * (U.card : ℝ) := by nlinarith
  exact le_of_mul_le_mul_right hmul hpos

private def lexR (a b : ℝ²) : Prop :=
  a 0 < b 0 ∨ (a 0 = b 0 ∧ a 1 ≤ b 1)

private lemma lexR_trans : ∀ a b c : ℝ², lexR a b → lexR b c → lexR a c := by
  intro a b c hab hbc
  rcases hab with h1 | ⟨h1, h2⟩ <;> rcases hbc with h3 | ⟨h3, h4⟩
  · exact Or.inl (lt_trans h1 h3)
  · exact Or.inl (h3 ▸ h1)
  · exact Or.inl (h1.symm ▸ h3)
  · exact Or.inr ⟨h1.trans h3, le_trans h2 h4⟩

private lemma lexR_antisymm : ∀ a b : ℝ², lexR a b → lexR b a → a = b := by
  intro a b hab hba
  have h0 : a 0 = b 0 := by
    rcases hab with h1 | ⟨h1, _⟩ <;> rcases hba with h2 | ⟨h2, _⟩
    · linarith
    · linarith
    · linarith
    · exact h1
  have h1 : a 1 = b 1 := by
    rcases hab with ha | ⟨_, h2⟩
    · linarith
    · rcases hba with hb | ⟨_, h4⟩
      · linarith
      · exact le_antisymm h2 h4
  ext i
  fin_cases i
  · exact h0
  · exact h1

private lemma lexR_total : ∀ a b : ℝ², lexR a b ∨ lexR b a := by
  intro a b
  rcases lt_trichotomy (a 0) (b 0) with h | h | h
  · exact Or.inl (Or.inl h)
  · rcases le_total (a 1) (b 1) with h1 | h1
    · exact Or.inl (Or.inr ⟨h, h1⟩)
    · exact Or.inr (Or.inr ⟨h.symm, h1⟩)
  · exact Or.inr (Or.inl h)

private instance : IsTrans ℝ² lexR := ⟨lexR_trans⟩
private instance : Std.Antisymm lexR := ⟨lexR_antisymm⟩
private instance : Std.Total lexR := ⟨lexR_total⟩

theorem h1 : OMA.R_Erdos101_erdos_101_R6_H2_R2_H1_R2_H1_R2_H2_R1.H1 := by
  intro ε hε
  let K : ℕ := Nat.ceil (32 / ε ^ 2) + 1
  have hKpos : 0 < K := Nat.succ_pos _
  have hKreal : 32 / ε ^ 2 ≤ (K : ℝ) :=
    (Nat.le_ceil _).trans (by exact_mod_cast Nat.le_succ _)
  let η : ℝ := ε ^ 2 / (16 * (K : ℝ) ^ 4)
  have hηpos : 0 < η := by positivity
  refine ⟨η, hηpos, K, ?_⟩
  intro U Q T hNU hTU hT hfour hdeg
  let n : ℕ := U.card
  have hn_ge : K ≤ n := hNU
  have hnpos : 0 < n := lt_of_lt_of_le hKpos hn_ge
  have hn_real_pos : (0 : ℝ) < n := mod_cast hnpos
  let l : List ℝ² := U.sort lexR
  have hl_len : l.length = n := U.length_sort lexR
  have hl_nodup : l.Nodup := U.sort_nodup lexR
  have hl_sorted : l.Pairwise lexR := pairwise_sort U lexR
  let elem : Fin n → ℝ² := fun i => l[i.val]'(Nat.lt_of_lt_of_eq i.isLt hl_len.symm)
  have helem_mem : ∀ i : Fin n, elem i ∈ U := fun i =>
    (U.mem_sort lexR).mp (List.getElem_mem _)
  have helem_inj : Function.Injective elem := by
    intro i j hij
    have hfin : (⟨i.val, Nat.lt_of_lt_of_eq i.isLt hl_len.symm⟩ : Fin l.length) =
        ⟨j.val, Nat.lt_of_lt_of_eq j.isLt hl_len.symm⟩ :=
      (List.nodup_iff_injective_getElem.mp hl_nodup) hij
    exact Fin.ext (congrArg (Fin.val : Fin l.length → ℕ) hfin)
  let C : Fin K → Finset ℝ² := fun c =>
    ((univ : Finset (Fin n)).filter (fun i => i.val * K / n = c.val)).image elem
  have hC_sub : ∀ c, C c ⊆ U := by
    intro c a ha
    obtain ⟨i, _, rfl⟩ := mem_image.mp ha
    exact helem_mem i
  have hC_card : ∀ c, (C c).card ≤ n / K + 1 := fun c =>
    (card_image_le).trans (div_block_card_le hKpos)
  have hC_disj : ∀ c₁ c₂, c₁ ≠ c₂ → Disjoint (C c₁) (C c₂) := by
    intro c₁ c₂ hne
    rw [disjoint_left]
    intro a ha₁ ha₂
    obtain ⟨i, hi, rfl⟩ := mem_image.mp ha₁
    obtain ⟨j, hj, hij⟩ := mem_image.mp ha₂
    have hij_val : j = i := helem_inj hij
    rw [hij_val] at hj
    have hi_eq : i.val * K / n = c₁.val := (mem_filter.mp hi).2
    have hj_eq : i.val * K / n = c₂.val := (mem_filter.mp hj).2
    apply hne
    ext
    omega
  have hC_ord : ∀ c₁ c₂, c₁ < c₂ → ∀ a ∈ C c₁, ∀ b ∈ C c₂, a 0 ≤ b 0 := by
    intro c₁ c₂ hlt a ha b hb
    obtain ⟨i, hi, rfl⟩ := mem_image.mp ha
    obtain ⟨j, hj, rfl⟩ := mem_image.mp hb
    have hi_eq : i.val * K / n = c₁.val := (mem_filter.mp hi).2
    have hj_eq : j.val * K / n = c₂.val := (mem_filter.mp hj).2
    have hij_lt : i.val < j.val := by
      by_contra! hji
      have : j.val * K / n ≤ i.val * K / n := Nat.div_le_div_right (Nat.mul_le_mul_right K hji)
      omega
    have hlex : lexR (elem i) (elem j) :=
      (List.pairwise_iff_getElem.mp hl_sorted) i.val j.val
        (Nat.lt_of_lt_of_eq i.isLt hl_len.symm) (Nat.lt_of_lt_of_eq j.isLt hl_len.symm) hij_lt
    rcases hlex with h0 | ⟨h0, _⟩
    · exact h0.le
    · exact h0.le
  have hU_cov : ∀ a ∈ U, ∃ c : Fin K, a ∈ C c := by
    intro a ha
    have ha_l : a ∈ l := (U.mem_sort lexR).mpr ha
    obtain ⟨k, hk, hka⟩ := List.mem_iff_getElem.mp ha_l
    have hk_n : k < n := hl_len ▸ hk
    have hc_lt : k * K / n < K := by
      apply Nat.div_lt_of_lt_mul
      rw [mul_comm k K, mul_comm n K]
      exact Nat.mul_lt_mul_of_pos_left hk_n hKpos
    refine ⟨⟨k * K / n, hc_lt⟩, mem_image.mpr ⟨⟨k, hk_n⟩, ?_, hka⟩⟩
    exact mem_filter.mpr ⟨mem_univ _, rfl⟩
  let inc (a q : ℝ²) : Prop := q 1 = a 0 * q 0 - a 1
  let badQ : Finset ℝ² :=
    Q.filter (fun q => ∃ c : Fin K, 2 ≤ ((C c).filter (fun a => inc a q)).card)
  have hbadQ_sub : badQ ⊆ univ.biUnion (fun c : Fin K => ((C c).offDiag).image qOfPair) := by
    intro q hq
    obtain ⟨_, c, hc⟩ := mem_filter.mp hq
    obtain ⟨a, ha, b, hb, hab⟩ := one_lt_card.mp hc
    obtain ⟨haC, haq⟩ := mem_filter.mp ha
    obtain ⟨hbC, hbq⟩ := mem_filter.mp hb
    refine mem_biUnion.mpr ⟨c, mem_univ _, mem_image.mpr ⟨(a, b), ?_, ?_⟩⟩
    · exact mem_offDiag.mpr ⟨haC, hbC, hab⟩
    · exact (eq_qOfPair hab haq hbq).symm
  have hbadQ_card : (badQ.card : ℝ) ≤ (K : ℝ) * (2 * ((n : ℝ) / K)) ^ 2 := by
    have h1 : badQ.card ≤ ∑ c : Fin K, (C c).card ^ 2 := by
      calc badQ.card
          ≤ (univ.biUnion (fun c : Fin K => ((C c).offDiag).image qOfPair)).card :=
            card_le_card hbadQ_sub
        _ ≤ ∑ c : Fin K, (((C c).offDiag).image qOfPair).card := card_biUnion_le
        _ ≤ ∑ c : Fin K, ((C c).offDiag).card :=
            sum_le_sum fun c _ => card_image_le
        _ ≤ ∑ c : Fin K, (C c).card ^ 2 := by
            refine sum_le_sum fun c _ => ?_
            rw [offDiag_card, sq]
            exact Nat.sub_le _ _
    have h1r : (badQ.card : ℝ) ≤ ∑ c : Fin K, ((C c).card : ℝ) ^ 2 := mod_cast h1
    have hdiv_le : ∀ c : Fin K, ((C c).card : ℝ) ≤ 2 * ((n : ℝ) / K) := by
      intro c
      have hck : (C c).card ≤ n / K + 1 := hC_card c
      have hnk : 1 ≤ n / K := Nat.div_pos hn_ge hKpos
      have h2 : ((C c).card : ℝ) ≤ ((n / K : ℕ) : ℝ) + 1 := mod_cast hck
      have h3 : ((n / K : ℕ) : ℝ) ≤ (n : ℝ) / K := Nat.cast_div_le
      have h4 : (1 : ℝ) ≤ (n : ℝ) / K := le_trans (by exact_mod_cast hnk) h3
      linarith
    calc (badQ.card : ℝ)
        ≤ ∑ c : Fin K, ((C c).card : ℝ) ^ 2 := h1r
      _ ≤ ∑ _c : Fin K, (2 * ((n : ℝ) / K)) ^ 2 :=
          sum_le_sum fun c _ => pow_le_pow_left₀ (Nat.cast_nonneg _) (hdiv_le c) 2
      _ = (K : ℝ) * (2 * ((n : ℝ) / K)) ^ 2 := by
          rw [sum_const, card_fin, nsmul_eq_mul]
  have hbadQ_bound : (badQ.card : ℝ) ≤ ε ^ 2 / 8 * (n : ℝ) ^ 2 := by
    have hK_real_pos : (0 : ℝ) < K := mod_cast hKpos
    have hrhs : (K : ℝ) * (2 * ((n : ℝ) / K)) ^ 2 = 4 / K * (n : ℝ) ^ 2 := by
      field_simp [hK_real_pos.ne']
      norm_num
    rw [hrhs] at hbadQ_card
    have h4K : 4 / (K : ℝ) ≤ ε ^ 2 / 8 := by
      rw [div_le_iff₀ hK_real_pos]
      have := mul_le_mul_of_nonneg_left hKreal (show 0 ≤ ε ^ 2 / 8 by positivity)
      have hcancel : ε ^ 2 / 8 * (32 / ε ^ 2) = 4 := by
        field_simp [hε.ne']
        norm_num
      linarith
    exact hbadQ_card.trans (mul_le_mul_of_nonneg_right h4K (sq_nonneg _))
  let Q' := Q \ badQ
  have hQ'_sub : Q' ⊆ Q := sdiff_subset
  have hQ'_hits : ∀ q ∈ Q', ∀ c : Fin K, ((C c).filter (fun a => inc a q)).card ≤ 1 := by
    intro q hq c
    by_contra! hgt
    exact (mem_sdiff.mp hq).2 (mem_filter.mpr ⟨hQ'_sub hq, c, hgt⟩)
  let hits (q : ℝ²) : Finset (Fin K) :=
    univ.filter (fun c => ((C c).filter (fun a => inc a q)).Nonempty)
  have hhits_card : ∀ q ∈ Q', (hits q).card = 4 := by
    intro q hq
    have hpart : U.filter (fun a => inc a q) =
        (univ : Finset (Fin K)).biUnion (fun c => (C c).filter (fun a => inc a q)) := by
      ext a
      simp only [mem_filter, mem_biUnion, mem_univ, true_and]
      constructor
      · rintro ⟨haU, haq⟩
        obtain ⟨c, hc⟩ := hU_cov a haU
        exact ⟨c, hc, haq⟩
      · rintro ⟨c, hc, haq⟩
        exact ⟨hC_sub c hc, haq⟩
    have hdisj_f : ∀ c₁ ∈ (univ : Finset (Fin K)), ∀ c₂ ∈ univ, c₁ ≠ c₂ →
        Disjoint ((C c₁).filter (fun a => inc a q)) ((C c₂).filter (fun a => inc a q)) :=
      fun c₁ _ c₂ _ hne => (hC_disj c₁ c₂ hne).mono (filter_subset _ _) (filter_subset _ _)
    have hsum : (U.filter (fun a => inc a q)).card =
        ∑ c : Fin K, ((C c).filter (fun a => inc a q)).card := by
      rw [hpart, card_biUnion hdisj_f]
    have h4 : ∑ c : Fin K, ((C c).filter (fun a => inc a q)).card = 4 := by
      rw [← hsum]
      exact hfour q (hQ'_sub hq)
    have hones : ∀ c : Fin K, ((C c).filter (fun a => inc a q)).card =
        if c ∈ hits q then 1 else 0 := by
      intro c
      split_ifs with h
      · exact le_antisymm (hQ'_hits q hq c) (card_pos.mpr (mem_filter.mp h).2)
      · rw [mem_filter] at h
        push Not at h
        exact card_eq_zero.mpr (h (mem_univ c))
    simp_rw [hones, sum_ite_mem, univ_inter, sum_const, smul_eq_mul,
      mul_one] at h4
    exact h4
  let pairs := (T ×ˢ Q).filter (fun aq => inc aq.1 aq.2)
  have hpairs_lb : ε ^ 2 * (n : ℝ) ^ 2 ≤ pairs.card := by
    have hsum_t : (∑ a ∈ T, (Q.filter (fun q => inc a q)).card) = pairs.card := by
      rw [card_filter, sum_product]
      refine sum_congr rfl fun a _ => ?_
      rw [card_filter]
    have h1 : (T.card : ℝ) * (ε * n) ≤ pairs.card := by
      calc (T.card : ℝ) * (ε * n)
          = ∑ _a ∈ T, (ε * n) := by rw [sum_const, nsmul_eq_mul]
        _ ≤ ∑ a ∈ T, ((Q.filter (fun q => inc a q)).card : ℝ) :=
            sum_le_sum fun a ha => hdeg a ha
        _ = pairs.card := mod_cast hsum_t
    calc ε ^ 2 * (n : ℝ) ^ 2 = (ε * n) * (ε * n) := by ring
      _ ≤ (T.card : ℝ) * (ε * n) := mul_le_mul_of_nonneg_right hT (by positivity)
      _ ≤ pairs.card := h1
  let badPairs := (T ×ˢ badQ).filter (fun aq => inc aq.1 aq.2)
  have hbadPairs_ub : (badPairs.card : ℝ) ≤ ε ^ 2 / 2 * (n : ℝ) ^ 2 := by
    have hsum_q : (∑ q ∈ badQ, (T.filter (fun a => inc a q)).card) = badPairs.card := by
      rw [card_filter, sum_product_right]
      refine sum_congr rfl fun q _ => ?_
      rw [card_filter]
    have h1 : badPairs.card ≤ 4 * badQ.card := by
      rw [← hsum_q]
      calc ∑ q ∈ badQ, (T.filter (fun a => inc a q)).card
          ≤ ∑ q ∈ badQ, (U.filter (fun a => inc a q)).card :=
            sum_le_sum fun q _ => card_le_card (filter_subset_filter _ hTU)
        _ = ∑ _q ∈ badQ, 4 := sum_congr rfl fun q hq => hfour q (mem_filter.mp hq).1
        _ = 4 * badQ.card := by rw [sum_const, smul_eq_mul, mul_comm]
    have h1r : (badPairs.card : ℝ) ≤ 4 * (badQ.card : ℝ) := mod_cast h1
    linarith [hbadQ_bound]
  let goodPairs := (T ×ˢ Q').filter (fun aq => inc aq.1 aq.2)
  have hgoodPairs_lb : ε ^ 2 / 2 * (n : ℝ) ^ 2 ≤ goodPairs.card := by
    have hsub : pairs ⊆ badPairs ∪ goodPairs := by
      intro aq haq
      obtain ⟨haq_prod, hinc⟩ := mem_filter.mp haq
      obtain ⟨haT, hqQ⟩ := mem_product.mp haq_prod
      by_cases hbad : aq.2 ∈ badQ
      · exact mem_union_left _ (mem_filter.mpr ⟨mem_product.mpr ⟨haT, hbad⟩, hinc⟩)
      · exact mem_union_right _ (mem_filter.mpr
          ⟨mem_product.mpr ⟨haT, mem_sdiff.mpr ⟨hqQ, hbad⟩⟩, hinc⟩)
    have hle : pairs.card ≤ badPairs.card + goodPairs.card :=
      (card_le_card hsub).trans (card_union_le _ _)
    have hler : (pairs.card : ℝ) ≤ badPairs.card + goodPairs.card := mod_cast hle
    linarith
  let tag : ℝ² × ℝ² → (Fin 4 → Fin K) × Fin 4 := fun aq =>
    if hq : aq.2 ∈ Q' then
      let iso := (hits aq.2).orderIsoOfFin (hhits_card aq.2 hq)
      if hk : ∃ k : Fin 4, aq.1 ∈ C (iso k).1 then (fun i => (iso i).1, hk.choose)
      else (fun i => (iso i).1, 0)
    else (fun _ => ⟨0, hKpos⟩, 0)
  have hsum_tags : ∑ t : (Fin 4 → Fin K) × Fin 4,
      (goodPairs.filter (fun aq => tag aq = t)).card = goodPairs.card := by
    rw [← card_biUnion]
    · congr 1
      ext aq
      simp only [mem_biUnion, mem_univ, mem_filter, true_and]
      exact ⟨fun ⟨_, h⟩ => h.1, fun h => ⟨tag aq, h, rfl⟩⟩
    · intro t₁ _ t₂ _ hne
      exact disjoint_left.mpr fun aq h₁ h₂ =>
        hne ((mem_filter.mp h₁).2.symm.trans (mem_filter.mp h₂).2)
  have hex_tag : ∃ t₀ : (Fin 4 → Fin K) × Fin 4,
      2 * η * (n : ℝ) ^ 2 ≤ ((goodPairs.filter (fun aq => tag aq = t₀)).card : ℝ) := by
    by_contra! hlt
    have hcard_univ : (univ : Finset ((Fin 4 → Fin K) × Fin 4)).card = 4 * K ^ 4 := by
      simp only [card_univ, Fintype.card_prod, Fintype.card_pi, Fintype.card_fin,
        prod_const, mul_comm]
    have hsum_lt : (∑ t : (Fin 4 → Fin K) × Fin 4,
        ((goodPairs.filter (fun aq => tag aq = t)).card : ℝ)) <
        (4 * (K : ℝ) ^ 4) * (2 * η * (n : ℝ) ^ 2) := by
      calc ∑ t : (Fin 4 → Fin K) × Fin 4, ((goodPairs.filter (fun aq => tag aq = t)).card : ℝ)
          < ∑ _t : (Fin 4 → Fin K) × Fin 4, (2 * η * (n : ℝ) ^ 2) :=
            sum_lt_sum_of_nonempty univ_nonempty fun t _ => hlt t
        _ = (4 * (K : ℝ) ^ 4) * (2 * η * (n : ℝ) ^ 2) := by
            rw [sum_const, hcard_univ, nsmul_eq_mul]
            push_cast
            ring
    have hsum_eq : (∑ t : (Fin 4 → Fin K) × Fin 4,
        ((goodPairs.filter (fun aq => tag aq = t)).card : ℝ)) = goodPairs.card :=
      mod_cast hsum_tags
    have hprod_eq : (4 * (K : ℝ) ^ 4) * (2 * η * (n : ℝ) ^ 2) = ε ^ 2 / 2 * (n : ℝ) ^ 2 := by
      dsimp only [η]
      have hK0 : (K : ℝ) ≠ 0 := by positivity
      field_simp [hK0]
      norm_num
    linarith
  obtain ⟨⟨r, k⟩, hF_lb⟩ := hex_tag
  let F := goodPairs.filter (fun aq => tag aq = (r, k))
  have hF_pos : 0 < F.card := by
    have : (0 : ℝ) < F.card := lt_of_lt_of_le (by positivity) hF_lb
    exact_mod_cast this
  obtain ⟨aq₀, haq₀⟩ := card_pos.mp hF_pos
  have haq₀_good : aq₀ ∈ goodPairs := (mem_filter.mp haq₀).1
  have haq₀_Q' : aq₀.2 ∈ Q' := (mem_product.mp (mem_filter.mp haq₀_good).1).2
  have haq₀_tag : tag aq₀ = (r, k) := (mem_filter.mp haq₀).2
  have hr_mono : StrictMono r := by
    dsimp only [tag] at haq₀_tag
    rw [dif_pos haq₀_Q'] at haq₀_tag
    split_ifs at haq₀_tag <;> cases haq₀_tag
    · intro i j hij
      exact ((hits aq₀.2).orderIsoOfFin (hhits_card aq₀.2 haq₀_Q')).strictMono hij
    · intro i j hij
      exact ((hits aq₀.2).orderIsoOfFin (hhits_card aq₀.2 haq₀_Q')).strictMono hij
  let B : Fin 4 → Finset ℝ² := fun i => C (r i)
  have hB_sub : ∀ i, B i ⊆ U := fun i => hC_sub (r i)
  have hB_disj : ∀ i j, i < j → Disjoint (B i) (B j) := fun i j hij =>
    hC_disj (r i) (r j) (hr_mono hij).ne
  have hB_ord : ∀ i j, i < j → ∀ a ∈ B i, ∀ b ∈ B j, a 0 ≤ b 0 := fun i j hij a ha b hb =>
    hC_ord (r i) (r j) (hr_mono hij) a ha b hb
  let Q_good : Finset ℝ² := Q'.filter (fun q => ∀ i : Fin 4, ∃ b ∈ B i, inc b q)
  have hF_sub : F ⊆ ((T ∩ B k) ×ˢ Q_good).filter (fun aq => inc aq.1 aq.2) := by
    intro aq haq
    obtain ⟨haq_good, htag⟩ := mem_filter.mp haq
    obtain ⟨haq_prod, hinc⟩ := mem_filter.mp haq_good
    obtain ⟨haT, hqQ'⟩ := mem_product.mp haq_prod
    have haU : aq.1 ∈ U := hTU haT
    obtain ⟨c, hac⟩ := hU_cov aq.1 haU
    have hc_hits : c ∈ hits aq.2 :=
      mem_filter.mpr ⟨mem_univ _, ⟨aq.1, mem_filter.mpr ⟨hac, hinc⟩⟩⟩
    let iso := (hits aq.2).orderIsoOfFin (hhits_card aq.2 hqQ')
    let k' : Fin 4 := iso.symm ⟨c, hc_hits⟩
    have hk'_val : (iso k').1 = c := congrArg Subtype.val (iso.apply_symm_apply ⟨c, hc_hits⟩)
    have hex_C : ∃ j : Fin 4, aq.1 ∈ C (iso j).1 := ⟨k', hk'_val.symm ▸ hac⟩
    dsimp only [tag] at htag
    rw [dif_pos hqQ', dif_pos hex_C] at htag
    have hr_eq : (fun i => (iso i).1) = r := (Prod.mk.inj htag).1
    have hk_eq : hex_C.choose = k := (Prod.mk.inj htag).2
    have haBk : aq.1 ∈ B k := by
      dsimp only [B]
      rw [← hr_eq, ← hk_eq]
      exact hex_C.choose_spec
    have hq_all : ∀ i : Fin 4, ∃ b ∈ B i, inc b aq.2 := by
      intro i
      have hi_mem : (iso i).1 ∈ hits aq.2 := (iso i).2
      obtain ⟨b, hb⟩ := (mem_filter.mp hi_mem).2
      obtain ⟨hbC, hbinc⟩ := mem_filter.mp hb
      refine ⟨b, ?_, hbinc⟩
      dsimp only [B]
      rw [← hr_eq]
      exact hbC
    exact mem_filter.mpr ⟨mem_product.mpr
      ⟨mem_inter.mpr ⟨haT, haBk⟩, mem_filter.mpr ⟨hqQ', hq_all⟩⟩, hinc⟩
  have hsum_deg_lb : 2 * η * (n : ℝ) ^ 2 ≤
      ∑ a ∈ T ∩ B k, ((Q_good.filter (fun q => inc a q)).card : ℝ) := by
    have hle : F.card ≤ ∑ a ∈ T ∩ B k, (Q_good.filter (fun q => inc a q)).card := by
      calc F.card
          ≤ (((T ∩ B k) ×ˢ Q_good).filter (fun aq => inc aq.1 aq.2)).card :=
            card_le_card hF_sub
        _ = ∑ a ∈ T ∩ B k, (Q_good.filter (fun q => inc a q)).card := by
            rw [card_filter, sum_product]
            refine sum_congr rfl fun a _ => ?_
            rw [card_filter]
    exact hF_lb.trans (by exact_mod_cast hle)
  have hdeg_ub : ∀ a ∈ T ∩ B k, (Q_good.filter (fun q => inc a q)).card ≤ U.card := by
    intro a _
    have hsub_q : Q_good.filter (fun q => inc a q) ⊆ U.image (fun b => qOfPair (a, b)) := by
      intro q hq
      obtain ⟨hq_good, hqa⟩ := mem_filter.mp hq
      have hqQ : q ∈ Q := hQ'_sub (mem_filter.mp hq_good).1
      have h4 : (U.filter (fun b => inc b q)).card = 4 := hfour q hqQ
      obtain ⟨b₁, hb₁, b₂, hb₂, hbne⟩ :=
        one_lt_card.mp (by omega : 1 < (U.filter (fun b => inc b q)).card)
      by_cases h1a : b₁ = a
      · have h2a : b₂ ≠ a := h1a ▸ hbne.symm
        obtain ⟨hb₂U, hqb₂⟩ := mem_filter.mp hb₂
        exact mem_image.mpr ⟨b₂, hb₂U, (eq_qOfPair h2a.symm hqa hqb₂).symm⟩
      · obtain ⟨hb₁U, hqb₁⟩ := mem_filter.mp hb₁
        exact mem_image.mpr ⟨b₁, hb₁U, (eq_qOfPair (Ne.symm h1a) hqa hqb₁).symm⟩
    exact (card_le_card hsub_q).trans card_image_le
  let deg : ℝ² → ℕ := fun a => (Q_good.filter (fun q => inc a q)).card
  have hS_lb := markov_subset (T ∩ B k) U (inter_subset_left.trans hTU)
    deg η hηpos.le hn_real_pos hdeg_ub hsum_deg_lb
  let S := (T ∩ B k).filter (fun a => η * (U.card : ℝ) ≤ (deg a : ℝ))
  refine ⟨B, k, S, hB_sub, hB_disj, hB_ord,
    (filter_subset _ _).trans inter_subset_left,
    (filter_subset _ _).trans inter_subset_right, hS_lb, ?_⟩
  intro a ha
  have hdeg_S : η * (U.card : ℝ) ≤ (deg a : ℝ) := (mem_filter.mp ha).2
  refine hdeg_S.trans (Nat.cast_le.mpr (card_le_card ?_))
  intro q hq
  obtain ⟨hq_good, hqa⟩ := mem_filter.mp hq
  obtain ⟨hqQ', hqB⟩ := mem_filter.mp hq_good
  exact mem_filter.mpr ⟨hQ'_sub hqQ', hqa, hqB⟩

end Erdos101R6H1Proof

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R6_H2_R2_H1_R2_H1_R2_H2_R1.H1 :=
  Erdos101R6H1Proof.h1
