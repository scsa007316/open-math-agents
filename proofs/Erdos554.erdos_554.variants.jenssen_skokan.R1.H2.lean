import OMAReductions.R_Erdos554_erdos_554_variants_jenssen_skokan_R1

/-! This step is the statement of Erdos554.erdos_554.variants.lower_bound, and the proof below
is the one merged for it in open-math-agents (proofs/Erdos554.erdos_554.variants.lower_bound.lean,
pull request 633,), reused unchanged apart from the name of the final statement. -/

/-! The lower-bound coloring uses binary labels on blocks of size twice the cycle parameter. -/

open SimpleGraph Finset

namespace OMA

noncomputable def cliqueEdgeColor {m k : ℕ} (C : TopEdgeLabeling (Fin m) (Fin (k + 1)))
    (s : Finset (Fin m)) : Fin (k + 1) :=
  if hs : s.Nonempty then
    if h : s.min' hs ≠ s.max' hs then C.get (s.min' hs) (s.max' hs) h else 0
  else 0

-- shorter proof of `cycleRamseyFinite` adapted from merged proofs/Erdos554.erdos_554.variants.day_johnson.lean
private lemma cycleRamseyFinite (t k : ℕ) :
    {N : ℕ | ∀ C : TopEdgeLabeling (Fin N) (Fin (k + 1)), ∃ i, (cycleGraph t).IsContained (C.labelGraph i)}.Nonempty := by
  classical
  have fmc (k : ℕ) : ∃ N, ∀ {m} (c : Finset (Fin m) → Fin (k + 1)) (V : Finset (Fin m)), N ≤ V.card →
      ∃ i, ∃ S ⊆ V, S.card = t ∧ ∀ e ⊆ S, e.card = 2 → c e = i := by
    induction k with
    | zero =>
      refine ⟨t, fun c V hV => let ⟨S, hSV, hS⟩ := exists_subset_card_eq hV; ⟨0, S, hSV, hS, fun e _ _ => Fin.ext (by have := (c e).isLt; omega)⟩⟩
    | succ k ih =>
      obtain ⟨N, hN⟩ := ih; refine ⟨(N + t).choose N, fun c V hV => ?_⟩
      rcases Combinatorics.Diagonal.hasRamseyProperty_choose N t (fun e => decide ((c e).1 = k + 1)) V hV with ⟨U, hUV, hU, hu⟩ | ⟨S, hSV, hS, hs⟩
      · obtain ⟨i, S, hSU, hS, hs⟩ := hN (fun e => if h : (c e).1 < k + 1 then ⟨(c e).1, h⟩ else 0) U hU.ge
        refine ⟨i.castSucc, S, hSU.trans hUV, hS, fun e he hc => Fin.ext ?_⟩
        have h1 : (c e).1 ≠ k + 1 := of_decide_eq_false (hu e (he.trans hSU) hc)
        have h2 : (c e).1 < k + 1 := by have := (c e).isLt; omega
        simpa only [dif_pos h2, Fin.val_castSucc] using congrArg Fin.val (hs e he hc)
      · exact ⟨Fin.last (k + 1), S, hSV, hS, fun e he hc => Fin.ext (of_decide_eq_true (hs e he hc))⟩
  obtain ⟨N, hN⟩ := fmc k; refine ⟨N, fun C => ?_⟩
  let ec (s : Finset (Fin N)) : Fin (k + 1) := if hs : s.Nonempty then if h : s.min' hs ≠ s.max' hs then C.get (s.min' hs) (s.max' hs) h else 0 else 0
  obtain ⟨i, S, _, hS, hs⟩ := hN ec univ (by simp)
  let f : Fin t ≃ S := Fintype.equivOfCardEq (by simpa using hS.symm)
  refine ⟨i, isContained_iff_exists_le_comap.mpr ⟨f.toEmbedding.trans (.subtype _), fun v w hvw => ?_⟩⟩
  rw [comap_adj, TopEdgeLabeling.labelGraph_adj]
  have hne : (f v).1 ≠ (f w).1 := fun h => hvw.ne (f.injective (Subtype.ext h))
  refine ⟨hne, ?_⟩
  have hep : ec {(f v).1, (f w).1} = C.get (f v).1 (f w).1 hne := by
    dsimp only [ec]; rw [dif_pos (insert_nonempty ..)]
    by_cases hle : (f v).1 ≤ (f w).1
    · simp [min_eq_left hle, max_eq_right hle, hne]
    · have hyx := le_of_not_ge hle
      simpa [min'_pair, max'_pair, min_eq_right hyx, max_eq_left hyx, hne.symm] using EdgeLabeling.get_comm (C := C) (f v).1 (f w).1 hne.symm
  show C.get (f v).1 (f w).1 hne = i
  rw [← hep]; exact hs _ (insert_subset (f v).2 (singleton_subset_iff.mpr (f w).2)) (card_pair hne)

noncomputable def bitDifferences {k : ℕ} (a b : Fin k → Bool) : Finset (Fin k) :=
  Finset.univ.filter (fun i ↦ a i ≠ b i)

noncomputable def bitColor {k : ℕ} (a b : Fin k → Bool) : Fin (k + 1) :=
  if h : (bitDifferences a b).Nonempty then ((bitDifferences a b).min' h).succ else 0

theorem bitColor_symm {k : ℕ} (a b : Fin k → Bool) : bitColor b a = bitColor a b := by
  have h : bitDifferences b a = bitDifferences a b := by
    ext i
    simp [bitDifferences, ne_comm]
  simp [bitColor, h]

theorem bitColor_zero {k : ℕ} {a b : Fin k → Bool} (h : bitColor a b = 0) : a = b := by
  classical
  by_contra hn
  have hd : (bitDifferences a b).Nonempty := by
    obtain ⟨i, hi⟩ := Function.ne_iff.mp hn
    exact ⟨i, by simp [bitDifferences, hi]⟩
  simp [bitColor, hd] at h

theorem bitColor_succ {k : ℕ} {a b : Fin k → Bool} {i : Fin k}
    (h : bitColor a b = i.succ) : a i ≠ b i := by
  classical
  by_cases hd : (bitDifferences a b).Nonempty
  · have hi : (bitDifferences a b).min' hd = i := by simpa [bitColor, hd] using h
    have hmem := Finset.min'_mem (bitDifferences a b) hd
    rw [hi] at hmem
    simpa [bitDifferences] using hmem
  · simp only [bitColor, dif_neg hd] at h
    exact (Fin.succ_ne_zero _ h.symm).elim

theorem oddCycleBadColoring {n k N : ℕ} (hn : 1 ≤ n) (hN : N ≤ n * 2 ^ (k + 1)) :
    ∃ C : TopEdgeLabeling (Fin N) (Fin (k + 1)),
      ∀ i, ¬ (cycleGraph (2 * n + 1)).IsContained (C.labelGraph i) := by
  classical
  have hcard : Fintype.card (Fin (2 * n) × (Fin k → Bool)) = n * 2 ^ (k + 1) := by
    simp [pow_succ]
    ring
  let e : Fin N ↪ (Fin (2 * n) × (Fin k → Bool)) :=
    (Fin.castLEEmb (hN.trans hcard.symm.le)).trans (Fintype.equivFin _).symm.toEmbedding
  let C : TopEdgeLabeling (Fin N) (Fin (k + 1)) :=
    EdgeLabeling.mk (fun x y _ ↦ bitColor (e x).2 (e y).2) (fun x y _ ↦ bitColor_symm _ _)
  refine ⟨C, fun i hi ↦ ?_⟩
  obtain ⟨f⟩ := hi
  have hcolor {v w : Fin (2 * n + 1)} (hvw : (cycleGraph (2 * n + 1)).Adj v w) :
      bitColor (e (f v)).2 (e (f w)).2 = i := by
    obtain ⟨h, hh⟩ := (TopEdgeLabeling.labelGraph_adj _ _).mp (f.toHom.map_adj hvw)
    simpa [C, EdgeLabeling.get_mk] using hh
  refine Fin.cases (motive := fun j ↦
    (∀ {v w : Fin (2 * n + 1)}, (cycleGraph (2 * n + 1)).Adj v w →
      bitColor (e (f v)).2 (e (f w)).2 = j) → False) ?_ (fun j ↦ ?_) i hcolor
  · intro h
    have hsame (v w : Fin (2 * n + 1)) : (e (f v)).2 = (e (f w)).2 := by
      obtain ⟨p⟩ := cycleGraph_preconnected v w
      induction p with
      | nil => rfl
      | cons hvw _ ih => exact (bitColor_zero (h hvw)).trans ih
    have hinj : Function.Injective (fun v ↦ (e (f v)).1) := by
      intro v w heq
      exact f.injective (e.injective (Prod.ext heq (hsame v w)))
    have hle := Fintype.card_le_of_injective _ hinj
    simp at hle
  · intro h
    have hproper : (cycleGraph (2 * n + 1)).Colorable 2 := by
      let col (v : Fin (2 * n + 1)) : Fin 2 := if (e (f v)).2 j then 1 else 0
      refine ⟨SimpleGraph.Coloring.mk col fun {v w} hvw hEq ↦ ?_⟩
      have hj := bitColor_succ (h hvw)
      by_cases hv : (e (f v)).2 j <;> by_cases hw : (e (f w)).2 j <;> simp_all [col]
    have hle := hproper.chromaticNumber_le
    rw [chromaticNumber_cycleGraph_of_odd _ (by omega) (by exact ⟨n, by omega⟩)] at hle
    norm_num at hle

end OMA

theorem OMA.solution : OMA.R_Erdos554_erdos_554_variants_jenssen_skokan_R1.H2 := by
  intro n hn k hk
  obtain ⟨k, rfl⟩ : ∃ k' : ℕ, k = k' + 1 := ⟨k - 1, by omega⟩
  unfold multicolourGraphRamsey
  refine le_csInf (OMA.cycleRamseyFinite (2 * n + 1) k) ?_
  intro N hN
  by_contra! hlt
  obtain ⟨C, hbad⟩ := OMA.oddCycleBadColoring hn (by omega : N ≤ n * 2 ^ (k + 1))
  obtain ⟨i, hi⟩ := hN C
  exact hbad i hi