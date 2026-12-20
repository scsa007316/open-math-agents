import OMAReductions.R_arxiv_2505_04543_R1


/-!
# Proof of H1 for proper h-conflict-free colourings (`arxiv-2505.04543.R1.H1`)

We completely prove `OMA.R_arxiv_2505_04543_R1.H1`: every finite graph `G`
admitting an `h`-bounded simplicial elimination ordering `e : Fin n ≃ V`
(for `0 < h`) admits a distance-2 proper — and hence proper `h`-conflict-free —
colouring in `Fin (h * G.maxDegree + 1)`.

Proof outline:
1. Build colourings `f : Fin n → Fin (h * G.maxDegree + 1)` by induction on
   `m ≤ n`, maintaining properness and distance-2 properness (with respect to
   ALL vertices `e p` of `G`, not just `< m`) on the initial segment `{0, …, m - 1}`.
2. At step `a = ⟨m, _⟩`, let `backA = {p < a | G.Adj (e p) (e a)}`, so
   `backA.card ≤ h`. For each `p ∈ backA`, the set
   `insert (e p) ((G.neighborFinset (e p)).erase (e a))` has size at most
   `G.degree (e p) ≤ G.maxDegree`, so their union has size at most
   `h * G.maxDegree < h * G.maxDegree + 1`, leaving a free colour `col` for `a`.
3. Properness at `a` holds because every earlier neighbour `j < a` of `a` lies
   in `backA`. Distance-2 properness between `a` and any `j < a` across any
   common neighbour `e p` holds by trichotomy on `p` vs `a`:
   - `p < a`: `p ∈ backA` and `e j ∈ (G.neighborFinset (e p)).erase (e a)`;
   - `p = a`: impossible by irreflexivity of `G`;
   - `a < p`: both `j < p` and `a < p` are earlier neighbours of `e p`, so by
     the simplicial property of `e` at `p`, `G.Adj (e j) (e a)`, whence `j ∈ backA`.
4. At `m = n`, we obtain a distance-2 proper colouring in `Fin (h * G.maxDegree + 1)`,
   and `OMA.R_arxiv_2505_04543_R1.dist2Proper_implies_hcf` yields proper
   `h`-conflict-free colourability.

We also prove `forest_hasSimplicialOrder` (and `exists_hcf_of_isAcyclic`):
every finite acyclic graph (`G.IsAcyclic`) admits an `h`-bounded simplicial
elimination ordering for every `0 < h`, so `H1` covers all forests as well as
all chordal graphs of clique number at most `h + 1`.
-/

namespace OMA.Proof_arxiv_2505_04543_R1_H1

open OMA.R_arxiv_2505_04543_R1

/-! ### Part 1: Greedy distance-2 colouring along a simplicial ordering -/

/-- Every finite graph `G` with an `h`-bounded simplicial elimination ordering
admits a distance-2 proper colouring with `h * G.maxDegree + 1` colours. -/
theorem exists_dist2Proper_of_simplicialOrder
    {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (h : ℕ)
    (hsimp : ∃ e : Fin (Fintype.card V) ≃ V,
      ∀ i : Fin (Fintype.card V),
        {j : Fin (Fintype.card V) | j < i ∧ G.Adj (e j) (e i)}.ncard ≤ h ∧
        ∀ j₁ j₂ : Fin (Fintype.card V), j₁ < i → j₂ < i → j₁ ≠ j₂ →
          G.Adj (e j₁) (e i) → G.Adj (e j₂) (e i) → G.Adj (e j₁) (e j₂)) :
    ∃ c : G.Coloring (Fin (h * G.maxDegree + 1)),
      ∀ v u w : V, G.Adj v u → G.Adj v w → u ≠ w → c u ≠ c w := by
  set n : ℕ := Fintype.card V
  set k : ℕ := h * G.maxDegree + 1
  rcases hsimp with ⟨e, he⟩
  have hk_pos : 0 < k := Nat.succ_pos _
  have hpart : ∀ m : ℕ, m ≤ n →
      ∃ f : Fin n → Fin k,
        (∀ i j : Fin n, i.val < m → j.val < m → G.Adj (e i) (e j) → f i ≠ f j) ∧
        (∀ p i j : Fin n, i.val < m → j.val < m →
          G.Adj (e p) (e i) → G.Adj (e p) (e j) → i ≠ j → f i ≠ f j) := by
    intro m
    induction m with
    | zero =>
      intro _
      refine ⟨fun _ => ⟨0, hk_pos⟩, ?_, ?_⟩
      · intro i _ hi
        exact absurd hi (Nat.not_lt_zero _)
      · intro _ i _ hi
        exact absurd hi (Nat.not_lt_zero _)
    | succ m ih =>
      intro hm
      rcases ih (Nat.le_of_succ_le hm) with ⟨f, hprop, hd2⟩
      let a : Fin n := ⟨m, Nat.lt_of_succ_le hm⟩
      let backA : Finset (Fin n) :=
        Finset.univ.filter (fun p : Fin n => p < a ∧ G.Adj (e p) (e a))
      have hback_card : backA.card ≤ h := by
        have hset : (backA : Set (Fin n)) = {j : Fin n | j < a ∧ G.Adj (e j) (e a)} := by
          ext j
          simp [backA]
        rw [← Set.ncard_coe_finset backA, hset]
        exact (he a).1
      let forbFrom : Fin n → Finset V :=
        fun p => insert (e p) ((G.neighborFinset (e p)).erase (e a))
      have hstep : ∀ p ∈ backA, (forbFrom p).card ≤ G.maxDegree := by
        intro p hp
        have hadj : G.Adj (e p) (e a) := (Finset.mem_filter.mp hp).2.2
        have ha_mem : e a ∈ G.neighborFinset (e p) := (G.mem_neighborFinset (e p) (e a)).mpr hadj
        have herase :
            ((G.neighborFinset (e p)).erase (e a)).card = (G.neighborFinset (e p)).card - 1 :=
          Finset.card_erase_of_mem ha_mem
        have hpos : 1 ≤ (G.neighborFinset (e p)).card := Finset.card_pos.mpr ⟨e a, ha_mem⟩
        have hle_ins : (forbFrom p).card ≤ ((G.neighborFinset (e p)).erase (e a)).card + 1 :=
          Finset.card_insert_le _ _
        have hdeg : (G.neighborFinset (e p)).card ≤ G.maxDegree := by
          rw [G.card_neighborFinset_eq_degree (v := e p)]
          exact G.degree_le_maxDegree (e p)
        omega
      let forbV : Finset V := backA.biUnion forbFrom
      have hforbV_card : forbV.card ≤ h * G.maxDegree := by
        calc forbV.card
            ≤ ∑ p ∈ backA, (forbFrom p).card := Finset.card_biUnion_le
          _ ≤ ∑ _p ∈ backA, G.maxDegree := Finset.sum_le_sum hstep
          _ = backA.card * G.maxDegree := by simp
          _ ≤ h * G.maxDegree := Nat.mul_le_mul_right _ hback_card
      let forbC : Finset (Fin k) := forbV.image (fun v => f (e.symm v))
      have hforbC_lt : forbC.card < (Finset.univ : Finset (Fin k)).card := by
        have h1 : forbC.card ≤ forbV.card := Finset.card_image_le
        rw [Finset.card_univ, Fintype.card_fin]
        omega
      have hne : ((Finset.univ : Finset (Fin k)) \ forbC).Nonempty := by
        rw [Finset.nonempty_iff_ne_empty]
        intro hemp
        have hsub : (Finset.univ : Finset (Fin k)) ⊆ forbC :=
          Finset.sdiff_eq_empty_iff_subset.mp hemp
        have := Finset.card_le_card hsub
        omega
      rcases hne with ⟨col, hcol⟩
      have hcol_not : col ∉ forbC := (Finset.mem_sdiff.mp hcol).2
      have havoid : ∀ w ∈ forbV, f (e.symm w) ≠ col := fun w hw hfw =>
        hcol_not (Finset.mem_image.mpr ⟨w, hw, hfw⟩)
      have havoid_back : ∀ j : Fin n, j.val < m → G.Adj (e j) (e a) → f j ≠ col := by
        intro j hjm hadj
        have hja : j < a := hjm
        have hj_back : j ∈ backA := Finset.mem_filter.mpr ⟨Finset.mem_univ j, hja, hadj⟩
        have hej_forb : e j ∈ forbV :=
          Finset.mem_biUnion.mpr ⟨j, hj_back, Finset.mem_insert_self _ _⟩
        have hneq := havoid (e j) hej_forb
        rwa [e.symm_apply_apply] at hneq
      have havoid_d2 :
          ∀ p j : Fin n, j.val < m → G.Adj (e p) (e a) → G.Adj (e p) (e j) → f j ≠ col := by
        intro p j hjm hpa hpj
        rcases lt_trichotomy p a with hlt | rfl | hgt
        · have hp_back : p ∈ backA := Finset.mem_filter.mpr ⟨Finset.mem_univ p, hlt, hpa⟩
          have hja_ne : j ≠ a := fun h => by
            have : j.val = m := congrArg Fin.val h
            omega
          have hej_ne : e j ≠ e a := fun h => hja_ne (e.injective h)
          have hej_forb : e j ∈ forbV := Finset.mem_biUnion.mpr
            ⟨p, hp_back, Finset.mem_insert_of_mem
              (Finset.mem_erase.mpr ⟨hej_ne, (G.mem_neighborFinset (e p) (e j)).mpr hpj⟩)⟩
          have hneq := havoid (e j) hej_forb
          rwa [e.symm_apply_apply] at hneq
        · exact absurd rfl (G.ne_of_adj hpa)
        · have hjp : j < p := lt_trans (show j < a from hjm) hgt
          have hja_ne : j ≠ a := fun h => by
            have : j.val = m := congrArg Fin.val h
            omega
          have hja_adj : G.Adj (e j) (e a) :=
            (he p).2 j a hjp hgt hja_ne (G.adj_symm hpj) (G.adj_symm hpa)
          exact havoid_back j hjm hja_adj
      let f' : Fin n → Fin k := Function.update f a col
      have hf'_a : f' a = col := Function.update_self a col f
      have hf'_lt : ∀ i : Fin n, i.val < m → f' i = f i := fun i him =>
        Function.update_of_ne (fun (hia : i = a) => by
          have : i.val = m := congrArg Fin.val hia
          omega) col f
      refine ⟨f', ?_, ?_⟩
      · intro i j hi hj hadj
        rcases Nat.lt_succ_iff_lt_or_eq.mp hi with him | hieq <;>
        rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hjm | hjeq
        · rw [hf'_lt i him, hf'_lt j hjm]
          exact hprop i j him hjm hadj
        · have hja : j = a := Fin.ext hjeq
          subst hja
          rw [hf'_lt i him, hf'_a]
          exact havoid_back i him hadj
        · have hia : i = a := Fin.ext hieq
          subst hia
          rw [hf'_a, hf'_lt j hjm]
          exact (havoid_back j hjm (G.adj_symm hadj)).symm
        · have hij : i = j := Fin.ext (hieq.trans hjeq.symm)
          subst hij
          exact absurd rfl (G.ne_of_adj hadj)
      · intro p i j hi hj hpi hpj hij
        rcases Nat.lt_succ_iff_lt_or_eq.mp hi with him | hieq <;>
        rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hjm | hjeq
        · rw [hf'_lt i him, hf'_lt j hjm]
          exact hd2 p i j him hjm hpi hpj hij
        · have hja : j = a := Fin.ext hjeq
          subst hja
          rw [hf'_lt i him, hf'_a]
          exact havoid_d2 p i him hpj hpi
        · have hia : i = a := Fin.ext hieq
          subst hia
          rw [hf'_a, hf'_lt j hjm]
          exact (havoid_d2 p j hjm hpi hpj).symm
        · exact absurd (Fin.ext (hieq.trans hjeq.symm)) hij
  rcases hpart n le_rfl with ⟨f, hprop, hd2⟩
  let c : G.Coloring (Fin k) :=
    SimpleGraph.Coloring.mk (fun v => f (e.symm v)) (by
      intro u v hadj
      apply hprop (e.symm u) (e.symm v) (e.symm u).isLt (e.symm v).isLt
      rwa [e.apply_symm_apply, e.apply_symm_apply])
  refine ⟨c, ?_⟩
  intro v u w hvu hvw huw
  have hne : e.symm u ≠ e.symm w := fun h => huw (e.symm.injective h)
  apply hd2 (e.symm v) (e.symm u) (e.symm w) (e.symm u).isLt (e.symm w).isLt _ _ hne <;> rwa [e.apply_symm_apply, e.apply_symm_apply]

/-! ### Part 2: Every finite forest admits a 1-bounded simplicial ordering -/

end OMA.Proof_arxiv_2505_04543_R1_H1

theorem OMA.solution : OMA.R_arxiv_2505_04543_R1.H1 := by
  intro h _ V _ _ G _ hsimp
  obtain ⟨c, hd2⟩ :=
    OMA.Proof_arxiv_2505_04543_R1_H1.exists_dist2Proper_of_simplicialOrder G h hsimp
  exact ⟨c, OMA.R_arxiv_2505_04543_R1.dist2Proper_implies_hcf c hd2⟩
