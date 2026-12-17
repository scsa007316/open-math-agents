import OMAReductions.R_arxiv_2606_12271_R2
open Finset

/-. -/

open OMA.S_arxiv_2606_12271

namespace OMA.H1aux

open Classical in
noncomputable def inc {n m : ℕ} (ends : Ends n m) (v : Fin n) : Finset (Fin m) :=
  (univ : Finset (Fin m)).filter fun e => Incident ends e v

theorem mem_inc {n m : ℕ} (ends : Ends n m) (v : Fin n) (e : Fin m) :
    e ∈ inc ends v ↔ Incident ends e v := by
  unfold inc; simp

theorem card_inc_le {n m : ℕ} (ends : Ends n m) (v : Fin n) :
    (inc ends v).card ≤ maxDegree ends := by
  classical
  unfold maxDegree inc
  have := le_sup (f := fun v => ((univ : Finset (Fin m)).filter fun e => Incident ends e v).card) (mem_univ v)
  exact this

theorem sum_card_inc {n m : ℕ} (ends : Ends n m) (h : ∀ e, (ends e).1 ≠ (ends e).2) :
    ∑ v, (inc ends v).card = 2 * m := by
  classical
  have h1 : ∀ v, (inc ends v).card = ∑ e : Fin m, if Incident ends e v then 1 else 0 := by
    intro v
    rw [← card_filter]
    congr 1
  have h2 : ∀ e : Fin m, (∑ v : Fin n, if Incident ends e v then 1 else 0) = 2 := by
    intro e
    have : (univ.filter fun v => Incident ends e v) = {(ends e).1, (ends e).2} := by
      ext v; simp [Incident, eq_comm]
    rw [← card_filter, this, card_pair (h e)]
  simp only [h1]
  rw [sum_comm]
  simp [h2, mul_comm]

theorem no_zero {n m : ℕ} (ends : Ends n m) (hcrit : EdgeCritical ends) (v : Fin n)
    (h0 : (inc ends v).card = 0) : False := by
  obtain ⟨_, hnc, hmin⟩ := hcrit
  apply hnc
  apply hmin (univ.erase v) univ
  · intro e _
    have hne : e ∉ inc ends v := by
      intro hm
      rw [card_eq_zero] at h0
      rw [h0] at hm
      simp at hm
    rw [mem_inc] at hne
    unfold Incident at hne
    push_neg at hne
    simp [mem_erase, hne.1, hne.2]
  · left
    intro h
    have : v ∈ univ.erase v := by rw [h]; exact mem_univ v
    simp at this

theorem key {n m : ℕ} (ends : Ends n m) (hl : ∀ e, (ends e).1 ≠ (ends e).2)
    (hd : maxDegree ends = 2) (v : Fin n) (e : Fin m) (hv : inc ends v = {e})
    (f g : Fin m) (hf : f ≠ e) (hg : g ≠ e) (u u' : Fin n)
    (hfu : Incident ends f u) (heu : Incident ends e u)
    (hgu : Incident ends g u') (heu' : Incident ends e u') : f = g := by
  have hev : Incident ends e v := by
    rw [← mem_inc, hv]; simp
  have huv : u ≠ v := by
    intro h
    subst h
    have : f ∈ inc ends u := (mem_inc _ _ _).2 hfu
    rw [hv] at this
    simp at this
    exact hf this
  have huv' : u' ≠ v := by
    intro h
    subst h
    have : g ∈ inc ends u' := (mem_inc _ _ _).2 hgu
    rw [hv] at this
    simp at this
    exact hg this
  have hh := hl e
  have huu : u = u' := by
    unfold Incident at heu heu' hev
    rcases heu with h1 | h1 <;> rcases heu' with h2 | h2 <;> rcases hev with h3 | h3 <;>
      first
      | exact h1.symm.trans h2
      | exact absurd (h1.symm.trans h3) huv
      | exact absurd (h2.symm.trans h3) huv'
      | exact absurd (h1.trans h3.symm) hh
      | exact absurd (h3.trans h1.symm) hh
      | skip
  subst huu
  by_contra hfg
  have hsub : ({e, f, g} : Finset (Fin m)) ⊆ inc ends u := by
    intro x hx
    simp only [mem_insert, mem_singleton] at hx
    rw [mem_inc]
    rcases hx with rfl | rfl | rfl <;> assumption
  have hc : ({e, f, g} : Finset (Fin m)).card = 3 := by
    rw [card_insert_of_notMem, card_pair hfg]
    simp only [mem_insert, mem_singleton]
    rintro (h | h)
    · exact hf h.symm
    · exact hg h.symm
  have := card_le_card hsub
  have := card_inc_le ends u
  omega

theorem no_one {n m : ℕ} (ends : Ends n m) (hl : ∀ e, (ends e).1 ≠ (ends e).2)
    (hd : maxDegree ends = 2) (hcrit : EdgeCritical ends) (v : Fin n)
    (h1 : (inc ends v).card = 1) : False := by
  obtain ⟨e, hv⟩ := card_eq_one.1 h1
  obtain ⟨_, hnc, hmin⟩ := hcrit
  have hcol : Colorable ends (univ.erase e) (maxDegree ends) := by
    apply hmin univ (univ.erase e)
    · intro e' _
      exact ⟨mem_univ _, mem_univ _⟩
    · right
      intro h
      have : e ∈ univ.erase e := by rw [h]; exact mem_univ e
      simp at this
  apply hnc
  rw [hd] at hcol ⊢
  obtain ⟨c, hc⟩ := hcol
  have hex : ∃ col : Fin 2, ∀ (f : Fin m) (hf : f ≠ e),
      (∃ u, Incident ends f u ∧ Incident ends e u) →
        c ⟨f, mem_erase.2 ⟨hf, mem_univ _⟩⟩ ≠ col := by
    by_cases hs : ∃ (f : Fin m), ∃ (_ : f ≠ e), ∃ u, Incident ends f u ∧ Incident ends e u
    · obtain ⟨f0, hf0, hu0⟩ := hs
      obtain ⟨col, hcol⟩ : ∃ col : Fin 2,
          col ≠ c ⟨f0, mem_erase.2 ⟨hf0, mem_univ _⟩⟩ := by
        generalize c ⟨f0, mem_erase.2 ⟨hf0, mem_univ _⟩⟩ = x
        revert x; decide
      refine ⟨col, fun f hf hu => ?_⟩
      obtain ⟨u, hu1, hu2⟩ := hu
      obtain ⟨u', hu1', hu2'⟩ := hu0
      have : f = f0 := key ends hl hd v e hv f f0 hf hf0 u u' hu1 hu2 hu1' hu2'
      subst this
      exact hcol.symm
    · exact ⟨0, fun f hf hu => absurd ⟨f, hf, hu⟩ hs⟩
  obtain ⟨col, hcol⟩ := hex
  refine ⟨fun x => if hx : x.val = e then col
    else c ⟨x.val, mem_erase.2 ⟨hx, mem_univ _⟩⟩, ?_⟩
  intro x y w hxy hxw hyw
  by_cases hx : x.val = e <;> by_cases hy : y.val = e
  · exact absurd (Subtype.ext (hx.trans hy.symm)) hxy
  · simp only [dif_pos hx, dif_neg hy]
    have hew : Incident ends e w := by rwa [hx] at hxw
    exact (hcol y.val hy ⟨w, hyw, hew⟩).symm
  · simp only [dif_neg hx, dif_pos hy]
    have hew : Incident ends e w := by rwa [hy] at hyw
    exact hcol x.val hx ⟨w, hxw, hew⟩
  · simp only [dif_neg hx, dif_neg hy]
    exact hc ⟨x.val, mem_erase.2 ⟨hx, mem_univ _⟩⟩
      ⟨y.val, mem_erase.2 ⟨hy, mem_univ _⟩⟩ w
      (fun h => hxy (Subtype.ext (Subtype.mk.inj h))) hxw hyw

end OMA.H1aux

theorem OMA.solution : OMA.R_arxiv_2606_12271_R2.H1 := by
  intro n m ends hl hd hcrit
  have h2 : ∀ v, 2 ≤ (OMA.H1aux.inc ends v).card := by
    intro v
    by_contra hlt
    push_neg at hlt
    have h01 : (OMA.H1aux.inc ends v).card = 0 ∨ (OMA.H1aux.inc ends v).card = 1 := by omega
    rcases h01 with h | h
    · exact OMA.H1aux.no_zero ends hcrit v h
    · exact OMA.H1aux.no_one ends hl hd hcrit v h
  have hs := OMA.H1aux.sum_card_inc ends hl
  have h3 : ∑ v : Fin n, 2 ≤ ∑ v, (OMA.H1aux.inc ends v).card :=
    sum_le_sum fun v _ => h2 v
  rw [sum_const, card_univ, Fintype.card_fin, smul_eq_mul] at h3
  rw [hd]
  omega
