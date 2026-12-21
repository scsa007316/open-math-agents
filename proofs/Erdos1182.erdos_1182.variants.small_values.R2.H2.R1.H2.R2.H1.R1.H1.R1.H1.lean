import OMAReductions.R_Erdos1182_erdos_1182_variants_small_values_R2_H2_R1_H2_R2_H1_R1_H1_R1
set_option maxHeartbeats 0 in
section

/-! ## Bit-parallel extension checks

A mask over the `2^k` neighbourhoods `s < 2^k` is a natural number whose bit `s` records a property of `s`.
`ind k t` has bit `s` equal to bit `t` of `s`; Boolean combinations of these masks then decide a property
for every neighbourhood at once. -/

namespace E1182BP

/-- Edge `i j` of the graph coded by `p` (triangular bit positions). -/
def edge (p i j : ℕ) : Bool := i != j && p.testBit (max i j * (max i j - 1) / 2 + min i j)

theorem testBit_foldr_or {α : Type*} (l : List α) (f : α → ℕ) (s : ℕ) :
    (l.foldr (fun a acc => f a ||| acc) 0).testBit s = true ↔ ∃ a ∈ l, (f a).testBit s = true := by
  induction l with
  | nil => simp
  | cons a l ih => simp [Nat.testBit_or, ih]

/-! ### Fast isomorphism check: adjacency matrices packed in one number -/

theorem edge_iff (p i j : ℕ) :
    edge p i j = true ↔ (i ≠ j ∧ p.testBit (max i j * (max i j - 1) / 2 + min i j) = true) := by
  simp [edge]

end E1182BP

/-! ### Swapping two index bits of a mask over neighbourhoods -/

/-! ### Closure under automorphisms of the parent -/

/-! ### Canonical deletion: invariants, case 4, and the one-step lemma for canonical chains -/

namespace E1182BP
open SimpleGraph

/-- Neighbours of `a` below `m` in the relation `R`. -/
def nbr (R : ℕ → ℕ → Bool) (m a : ℕ) : List ℕ := (List.range m).filter (R a)

def sR (R : ℕ → ℕ → Bool) (m a : ℕ) : ℕ := ((nbr R m a).map (fun b => (nbr R m b).length)).sum

/-- The vertex invariant (degree, sum of neighbour degrees, sum over neighbours of their sums), packed. -/
def invR (R : ℕ → ℕ → Bool) (m a : ℕ) : ℕ :=
  ((nbr R m a).length * 256 + sR R m a) * 4096 + ((nbr R m a).map (sR R m)).sum

theorem range_map_perm {m : ℕ} {φ : ℕ → ℕ} (hb : ∀ x < m, φ x < m)
    (hi : ∀ x < m, ∀ y < m, φ x = φ y → x = y) : ((List.range m).map φ).Perm (List.range m) := by
  have hnd : ((List.range m).map φ).Nodup :=
    List.Nodup.map_on (fun x hx y hy e => hi x (List.mem_range.1 hx) y (List.mem_range.1 hy) e) List.nodup_range
  apply (List.perm_ext_iff_of_nodup hnd List.nodup_range).2
  intro a
  simp only [List.mem_map, List.mem_range]
  constructor
  · rintro ⟨x, hx, rfl⟩; exact hb x hx
  · intro ha
    have hinj : Set.InjOn φ (Finset.range m : Set ℕ) := fun x hx y hy e =>
      hi x (by simpa using hx) y (by simpa using hy) e
    have hsub : (Finset.range m).image φ ⊆ Finset.range m := by
      intro y hy
      simp only [Finset.mem_image, Finset.mem_range] at hy ⊢
      obtain ⟨x, hx, rfl⟩ := hy
      exact hb x hx
    have hcard : ((Finset.range m).image φ).card = (Finset.range m).card := Finset.card_image_of_injOn hinj
    have heq := Finset.eq_of_subset_of_card_le hsub (le_of_eq hcard.symm)
    have : a ∈ (Finset.range m).image φ := by rw [heq]; simpa using ha
    simpa using this

theorem filter_comp_len {m : ℕ} {φ : ℕ → ℕ} (hb : ∀ x < m, φ x < m)
    (hi : ∀ x < m, ∀ y < m, φ x = φ y → x = y) (P : ℕ → Bool) :
    ((List.range m).filter (fun b => P (φ b))).length = ((List.range m).filter P).length := by
  have h := ((range_map_perm hb hi).filter P).length_eq
  rw [← h, List.filter_map, List.length_map]
  rfl

theorem filter_comp_sum {m : ℕ} {φ : ℕ → ℕ} (hb : ∀ x < m, φ x < m)
    (hi : ∀ x < m, ∀ y < m, φ x = φ y → x = y) (P : ℕ → Bool) (g : ℕ → ℕ) :
    (((List.range m).filter (fun b => P (φ b))).map (fun b => g (φ b))).sum =
      (((List.range m).filter P).map g).sum := by
  have h := (((range_map_perm hb hi).filter P).map g).sum_eq
  rw [← h, List.filter_map, List.map_map]
  rfl

/-- The invariant is preserved by relabelling. -/
theorem invR_perm {m : ℕ} {φ : ℕ → ℕ} (hb : ∀ x < m, φ x < m)
    (hi : ∀ x < m, ∀ y < m, φ x = φ y → x = y) {R R' : ℕ → ℕ → Bool}
    (h : ∀ a < m, ∀ b < m, R' a b = R (φ a) (φ b)) (u : ℕ) (hu : u < m := by omega) :
    invR R' m u = invR R m (φ u) := by
  have hn : ∀ a < m, nbr R' m a = (List.range m).filter (fun b => R (φ a) (φ b)) := by
    intro a ha
    unfold nbr
    apply List.filter_congr
    intro b hb'
    rw [h a ha b (List.mem_range.1 hb')]
  have hlen : ∀ a < m, (nbr R' m a).length = (nbr R m (φ a)).length := by
    intro a ha
    rw [hn a ha]
    exact filter_comp_len hb hi (R (φ a))
  have hmem : ∀ a b, b ∈ nbr R' m a → b < m := fun a b hb' =>
    List.mem_range.1 (List.mem_of_mem_filter hb')
  have hs : ∀ a < m, sR R' m a = sR R m (φ a) := by
    intro a ha
    unfold sR
    rw [List.map_congr_left (fun b hb' => hlen b (hmem a b hb')), hn a ha]
    exact filter_comp_sum hb hi (R (φ a)) (fun b => (nbr R m b).length)
  unfold invR
  rw [hlen u hu, hs u hu, List.map_congr_left (fun b hb' => hs b (hmem u b hb')), hn u hu]
  congr 1
  exact filter_comp_sum hb hi (R (φ u)) (sR R m)

/-! #### Statement-level notions (these unfold to the `let`s of the hypotheses) -/

def MMc (TN TM m q : ℕ) : Prop :=
  (∀ a < m, ∀ b < m, a ≠ b → edge q a b = false → ∃ z < m, edge q a z = true ∧ edge q b z = true) ∧
  ¬∃ f : Fin TN ↪ Fin m, ∀ i j : Fin TN, i < j → TM.testBit (i.val * TN + j.val) = false →
    edge q (f i) (f j) = false

def STc (TN TM m p q : ℕ) : Prop :=
  MMc TN TM (m + 1) q ∧ (∀ u ≤ m, invR (edge q) (m + 1) 0 ≤ invR (edge q) (m + 1) u) ∧
  ∀ a < m, ∀ b < m, edge q (a + 1) (b + 1) = (edge p a b && !(edge q 0 (a + 1) && edge q 0 (b + 1)))

/-- The relabelling of the extension that fixes `0` and moves the old vertices by `e`. -/
def liftE {k : ℕ} (e : Fin k ≃ Fin k) : Fin (k + 1) ≃ Fin (k + 1) :=
  (finSuccEquiv k).trans (e.optionCongr.trans (finSuccEquiv k).symm)

theorem liftE_zero {k : ℕ} (e : Fin k ≃ Fin k) : liftE e 0 = 0 :=
  (finSuccEquiv k).injective (by simp [liftE])

theorem liftE_succ {k : ℕ} (e : Fin k ≃ Fin k) (i : Fin k) : liftE e i.succ = (e i).succ :=
  (finSuccEquiv k).injective (by simp [liftE])

theorem liftE_symm_zero {k : ℕ} (e : Fin k ≃ Fin k) : (liftE e).symm 0 = 0 := by
  rw [Equiv.symm_apply_eq, liftE_zero]

theorem liftE_symm_succ {k : ℕ} (e : Fin k ≃ Fin k) (i : Fin k) : (liftE e).symm i.succ = (e.symm i).succ := by
  rw [Equiv.symm_apply_eq, liftE_succ, Equiv.apply_symm_apply]

end E1182BP

/-! ### Every maximal triangle-free graph avoiding the template has a canonical deletion chain -/

namespace E1182BP
open SimpleGraph

theorem tri_lt {a b : ℕ} (h : b < a) : a * (a - 1) / 2 + b < (a + 1) * a / 2 := by
  have h2 : (a + 1) * a = a * (a - 1) + 2 * a := by
    rcases a with _ | a
    · simp
    · simp only [Nat.add_sub_cancel]; ring
  rw [h2, Nat.add_mul_div_left _ _ (by norm_num : 0 < 2)]
  omega

theorem tri_mono {a c : ℕ} (h : a ≤ c) : a * (a - 1) / 2 ≤ c * (c - 1) / 2 :=
  Nat.div_le_div_right (Nat.mul_le_mul h (by omega))

theorem tri_inj {a b c d : ℕ} (hb : b < a) (hd : d < c) (e : a * (a - 1) / 2 + b = c * (c - 1) / 2 + d) :
    a = c ∧ b = d := by
  rcases Nat.lt_trichotomy a c with h | h | h
  · have h1 := tri_lt hb
    have h2 : (a + 1) * (a + 1 - 1) / 2 ≤ c * (c - 1) / 2 := tri_mono h
    simp only [Nat.add_sub_cancel] at h2
    omega
  · subst h; omega
  · have h1 := tri_lt hd
    have h2 : (c + 1) * (c + 1 - 1) / 2 ≤ a * (a - 1) / 2 := tri_mono h
    simp only [Nat.add_sub_cancel] at h2
    omega

/-- A code for a graph on `Fin m` (classical). -/
noncomputable def gcode {m : ℕ} (H : SimpleGraph (Fin m)) : ℕ := by
  classical
  exact ((List.range m).flatMap (fun a => (List.range a).map (fun b => (a, b)))).foldr
    (fun ab acc => (if h : ab.1 < m ∧ ab.2 < m then (if H.Adj ⟨ab.1, h.1⟩ ⟨ab.2, h.2⟩
      then 2 ^ (ab.1 * (ab.1 - 1) / 2 + ab.2) else 0) else 0) ||| acc) 0

theorem gcode_edge {m : ℕ} (H : SimpleGraph (Fin m)) (a b : Fin m) :
    edge (gcode H) a b = true ↔ H.Adj a b := by
  classical
  rw [edge_iff]
  by_cases hab : a = b
  · subst hab; simp
  have hne : a.val ≠ b.val := fun h => hab (Fin.ext h)
  simp only [ne_eq, hne, not_false_eq_true, true_and]
  unfold gcode
  rw [testBit_foldr_or]
  constructor
  · rintro ⟨ab, hmem, hbit⟩
    simp only [List.mem_flatMap, List.mem_range, List.mem_map] at hmem
    obtain ⟨x, hx, y, hy, rfl⟩ := hmem
    split at hbit
    · rename_i hh
      split at hbit
      · rename_i hadj
        simp only [Nat.testBit_two_pow, decide_eq_true_eq] at hbit
        have hm : max a.val b.val * (max a.val b.val - 1) / 2 + min a.val b.val = x * (x - 1) / 2 + y := hbit.symm
        have hmn : min a.val b.val < max a.val b.val := by omega
        obtain ⟨h1, h2⟩ := tri_inj hmn hy hm
        rcases le_total a.val b.val with hle | hle
        · rw [max_eq_right hle] at h1; rw [min_eq_left hle] at h2
          have e1 : (⟨x, hh.1⟩ : Fin m) = b := Fin.ext h1.symm
          have e2 : (⟨y, hh.2⟩ : Fin m) = a := Fin.ext h2.symm
          rw [e1, e2] at hadj; exact hadj.symm
        · rw [max_eq_left hle] at h1; rw [min_eq_right hle] at h2
          have e1 : (⟨x, hh.1⟩ : Fin m) = a := Fin.ext h1.symm
          have e2 : (⟨y, hh.2⟩ : Fin m) = b := Fin.ext h2.symm
          rw [e1, e2] at hadj; exact hadj
      · simp at hbit
    · simp at hbit
  · intro hadj
    rcases lt_or_gt_of_ne hne with hlt | hlt
    · refine ⟨(b.val, a.val), ?_, ?_⟩
      · simp only [List.mem_flatMap, List.mem_range, List.mem_map]
        exact ⟨b.val, b.isLt, a.val, hlt, rfl⟩
      · simp only [b.isLt, a.isLt, and_self, dif_pos, Fin.eta, hadj.symm, if_true]
        simp [max_eq_right hlt.le, min_eq_left hlt.le]
    · refine ⟨(a.val, b.val), ?_, ?_⟩
      · simp only [List.mem_flatMap, List.mem_range, List.mem_map]
        exact ⟨a.val, a.isLt, b.val, hlt, rfl⟩
      · simp only [b.isLt, a.isLt, and_self, dif_pos, Fin.eta, hadj, if_true]
        simp [max_eq_left hlt.le, min_eq_right hlt.le]

/-- Relabel a graph by an equivalence. -/
def relab {m : ℕ} (H : SimpleGraph (Fin m)) (σ : Fin m ≃ Fin m) : SimpleGraph (Fin m) := H.map σ.toEmbedding

theorem relab_adj {m : ℕ} (H : SimpleGraph (Fin m)) (σ : Fin m ≃ Fin m) (a b : Fin m) :
    (relab H σ).Adj (σ a) (σ b) ↔ H.Adj a b := by
  simp only [relab]; exact SimpleGraph.map_adj_apply

theorem relab_adj' {m : ℕ} (H : SimpleGraph (Fin m)) (σ : Fin m ≃ Fin m) (a b : Fin m) :
    (relab H σ).Adj a b ↔ H.Adj (σ.symm a) (σ.symm b) := by
  have := relab_adj H σ (σ.symm a) (σ.symm b)
  simpa using this

theorem maxTF_relab {m : ℕ} {H : SimpleGraph (Fin m)} (σ : Fin m ≃ Fin m)
    (hm : Maximal (fun D : SimpleGraph (Fin m) => D.CliqueFree 3) H) :
    Maximal (fun D : SimpleGraph (Fin m) => D.CliqueFree 3) (relab H σ) := by
  have iso1 : H ≃g relab H σ := { toEquiv := σ, map_rel_iff' := fun {a b} => relab_adj H σ a b }
  constructor
  · exact hm.1.comap ⟨iso1.symm.toEmbedding.toCopy⟩
  · intro D hD hle
    have iso2 : D ≃g relab D σ.symm :=
      { toEquiv := σ.symm, map_rel_iff' := fun {a b} => relab_adj D σ.symm a b }
    have hD' : (relab D σ.symm).CliqueFree 3 := hD.comap ⟨iso2.symm.toEmbedding.toCopy⟩
    have hle' : H ≤ relab D σ.symm := by
      intro a b h
      rw [relab_adj', Equiv.symm_symm]
      exact hle ((relab_adj H σ a b).mpr h)
    have h3 := hm.2 hD' hle'
    intro a b h
    rw [relab_adj']
    apply h3
    rw [relab_adj', Equiv.symm_symm, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
    exact h

theorem avoid_relab {n m : ℕ} {G : SimpleGraph (Fin n)} {H : SimpleGraph (Fin m)} (σ : Fin m ≃ Fin m)
    (hav : ¬ G ⊑ Hᶜ) : ¬ G ⊑ (relab H σ)ᶜ := by
  rintro ⟨c⟩
  apply hav
  let φ : (relab H σ)ᶜ →g Hᶜ :=
    { toFun := σ.symm
      map_rel' := fun {a b} h => by
        simp only [SimpleGraph.compl_adj] at h ⊢
        refine ⟨fun e => h.1 (σ.symm.injective e), fun e => h.2 ?_⟩
        rw [relab_adj']; exact e }
  exact ⟨(φ.comp c.toHom).toCopy (σ.symm.injective.comp c.injective)⟩

/-- Template copies in code form versus `G ⊑ Hᶜ`. -/
theorem avoid_code {TN TM m : ℕ} {G : SimpleGraph (Fin TN)}
    (hG : ∀ i j : Fin TN, G.Adj i j → (i < j ∧ TM.testBit (i.val * TN + j.val) = false) ∨
      (j < i ∧ TM.testBit (j.val * TN + i.val) = false))
    {H : SimpleGraph (Fin m)} (hav : ¬ G ⊑ Hᶜ) :
    ¬∃ f : Fin TN ↪ Fin m, ∀ i j : Fin TN, i < j → TM.testBit (i.val * TN + j.val) = false →
      edge (gcode H) (f i) (f j) = false := by
  rintro ⟨f, hf⟩
  apply hav
  let φ : G →g Hᶜ :=
    { toFun := f
      map_rel' := fun {a b} h => by
        simp only [SimpleGraph.compl_adj]
        refine ⟨f.injective.ne h.ne, fun e => ?_⟩
        rcases hG a b h with ⟨hab, hb⟩ | ⟨hab, hb⟩
        · have := hf a b hab hb; have h' := (gcode_edge H (f a) (f b)).mpr e; simp [h'] at this
        · have := hf b a hab hb; have h' := (gcode_edge H (f b) (f a)).mpr e.symm; simp [h'] at this }
  exact ⟨φ.toCopy f.injective⟩

theorem cn_code {m : ℕ} {H : SimpleGraph (Fin m)}
    (hm : Maximal (fun D : SimpleGraph (Fin m) => D.CliqueFree 3) H) :
    ∀ a < m, ∀ b < m, a ≠ b → edge (gcode H) a b = false →
      ∃ z < m, edge (gcode H) a z = true ∧ edge (gcode H) b z = true := by
  classical
  intro a ha b hb hab hn
  have hn' : ¬ H.Adj ⟨a, ha⟩ ⟨b, hb⟩ := by
    intro h; have := (gcode_edge H ⟨a, ha⟩ ⟨b, hb⟩).mpr h; simp_all
  obtain ⟨z, h1, h2⟩ := BBHFinite.saturation_witness hm (fun e => hab (congrArg Fin.val e)) hn'
  exact ⟨z.val, z.isLt, (gcode_edge H ⟨a, ha⟩ z).mpr h1, (gcode_edge H ⟨b, hb⟩ z).mpr h2⟩

/-- The canonical chain: every maximal avoider has a chain of canonical one-vertex extensions. -/
theorem chain_exists {TN TM : ℕ} (G : SimpleGraph (Fin TN))
    (hG : ∀ i j : Fin TN, G.Adj i j → (i < j ∧ TM.testBit (i.val * TN + j.val) = false) ∨
      (j < i ∧ TM.testBit (j.val * TN + i.val) = false)) :
    ∀ (k : ℕ) (H : SimpleGraph (Fin k)), Maximal (fun D : SimpleGraph (Fin k) => D.CliqueFree 3) H →
      ¬ G ⊑ Hᶜ → ∃ Q : ℕ → ℕ, (∀ j < k, STc TN TM j (Q j) (Q (j + 1))) ∧
        ∃ e : Fin k ≃ Fin k, ∀ a b : Fin k, H.Adj a b ↔ edge (Q k) (e a) (e b) = true := by
  classical
  intro k
  induction k with
  | zero =>
    intro H _ _
    exact ⟨fun _ => 0, fun j hj => absurd hj (Nat.not_lt_zero _), Equiv.refl _, fun a => Fin.elim0 a⟩
  | succ k ih =>
    intro H hm hav
    -- a vertex with the least invariant
    obtain ⟨v, -, hv⟩ := Finset.exists_min_image Finset.univ
      (fun v : Fin (k + 1) => invR (edge (gcode H)) (k + 1) v.val) Finset.univ_nonempty
    let σ : Fin (k + 1) ≃ Fin (k + 1) := Equiv.swap v 0
    let H1 := relab H σ
    have hm1 := maxTF_relab σ hm
    have hav1 := avoid_relab σ hav
    obtain ⟨P, S, hP, noP, -, mem, old⟩ := BBHFinite.saturated_parent G H1 hm1 hav1
    obtain ⟨Q, hQ, e, he⟩ := ih P hP noP
    -- move the old vertices of H1 by e
    let τ : Fin (k + 1) ≃ Fin (k + 1) := liftE e
    let H2 := relab H1 τ
    have hm2 := maxTF_relab τ hm1
    have hav2 := avoid_relab τ hav1
    let q := gcode H2
    refine ⟨fun j => if j ≤ k then Q j else q, fun j hj => ?_, σ.trans τ, fun a b => ?_⟩
    · by_cases hjk : j < k
      · simp only [show j ≤ k by omega, show j + 1 ≤ k by omega, if_true]
        exact hQ j hjk
      have hj : j = k := by omega
      subst hj
      simp only [le_refl, if_true, show ¬ j + 1 ≤ j by omega, if_false]
      refine ⟨⟨cn_code hm2, avoid_code hG hav2⟩, fun u hu => ?_, fun a ha b hb => ?_⟩
      · -- canonical: invariants of H2 are those of H moved by σ.trans τ
        let ρ : Fin (j + 1) ≃ Fin (j + 1) := σ.trans τ
        let φ : ℕ → ℕ := fun n => if h : n < j + 1 then (ρ.symm ⟨n, h⟩).val else n
        have hb : ∀ n < j + 1, φ n < j + 1 := by intro n hn; simp only [φ, dif_pos hn]; exact (ρ.symm _).isLt
        have hi : ∀ n < j + 1, ∀ m < j + 1, φ n = φ m → n = m := by
          intro n hn m hm h
          simp only [φ, hn, hm, dif_pos] at h
          have := ρ.symm.injective (Fin.ext h)
          simpa using this
        have hR : ∀ a < j + 1, ∀ b < j + 1, edge q a b = edge (gcode H) (φ a) (φ b) := by
          intro a ha b hb'
          simp only [φ, dif_pos ha, dif_pos hb', q]
          have h1 := gcode_edge H2 ⟨a, ha⟩ ⟨b, hb'⟩
          have h2 := gcode_edge H (ρ.symm ⟨a, ha⟩) (ρ.symm ⟨b, hb'⟩)
          simp only [Fin.val_mk] at h1
          apply Bool.eq_iff_iff.mpr
          rw [h1, h2]
          simp only [H2, H1, relab_adj', ρ, Equiv.symm_trans_apply]
        rw [invR_perm hb hi hR 0, invR_perm hb hi hR u]
        have h0 : φ 0 = v.val := by
          simp only [φ, Nat.zero_lt_succ, dif_pos, ρ, Equiv.symm_trans_apply]
          have : (⟨0, Nat.zero_lt_succ j⟩ : Fin (j + 1)) = 0 := rfl
          rw [this, show τ.symm 0 = 0 from liftE_symm_zero e]
          simp [σ]
        rw [h0]
        have := hv ⟨φ u, hb u (by omega)⟩ (Finset.mem_univ _)
        simpa using this
      · -- the structure relation
        have e1 : ∀ x y : Fin j, H2.Adj x.succ y.succ ↔ P.Adj (e.symm x) (e.symm y) ∧
            ¬(H2.Adj 0 x.succ ∧ H2.Adj 0 y.succ) := by
          intro x y
          simp only [H2, relab_adj', τ, liftE_symm_succ, liftE_symm_zero]
          rw [old, mem, mem]
        have e2 : ∀ x y : Fin j, P.Adj (e.symm x) (e.symm y) ↔ edge (Q j) x y = true := by
          intro x y; rw [he]; simp
        apply Bool.eq_iff_iff.mpr
        have hq : ∀ x y : Fin (j + 1), edge q x y = true ↔ H2.Adj x y := fun x y => gcode_edge H2 x y
        have ha' := hq (⟨a, ha⟩ : Fin j).succ (⟨b, hb⟩ : Fin j).succ
        have h0a := hq 0 (⟨a, ha⟩ : Fin j).succ
        have h0b := hq 0 (⟨b, hb⟩ : Fin j).succ
        simp only [Fin.val_succ, Fin.val_zero] at ha' h0a h0b
        rw [ha', e1, e2, ← h0a, ← h0b]
        cases edge (Q j) a b <;> cases edge q 0 (a + 1) <;> cases edge q 0 (b + 1) <;> simp
    · -- H is isomorphic to the top of the chain
      simp only [le_refl, show ¬ k + 1 ≤ k by omega, if_false, q]
      rw [gcode_edge]
      simp only [H2, H1, relab_adj', Equiv.trans_apply, Equiv.symm_apply_apply]

end E1182BP

namespace E1182BP
open SimpleGraph

abbrev G0 : SimpleGraph (Fin 9) :=
  SimpleGraph.fromRel fun i j => i < j ∧ (2251801971660822 : ℕ).testBit (i.val * 9 + j.val) = false

theorem hG0 : ∀ i j : Fin 9, i < j → (2251801971660822 : ℕ).testBit (i.val * 9 + j.val) = false → G0.Adj i j := by
  intro i j h hb
  simp only [G0, SimpleGraph.fromRel_adj]
  exact ⟨ne_of_lt h, Or.inl ⟨h, hb⟩⟩

end E1182BP

open SimpleGraph in
theorem OMA.solution : OMA.R_Erdos1182_erdos_1182_variants_small_values_R2_H2_R1_H2_R2_H1_R1_H1_R1.H1 := by
  show ∀ P : SimpleGraph (Fin 16), Maximal (fun D : SimpleGraph (Fin 16) => D.CliqueFree 3) P →
    (¬∃ f : Fin 9 ↪ Fin 16, ∀ i j, i<j → (2251801971660822 : ℕ).testBit (i.val*9+j.val)=false → ¬P.Adj (f i) (f j)) →
    ∃ q0 q1 q2 q3 q4 q5 q6 q7 q8 q9 q10 q11 q12 q13 q14 q15 q16 : ℕ, E1182BP.STc 9 2251801971660822 0 q0 q1 ∧ E1182BP.STc 9 2251801971660822 1 q1 q2 ∧ E1182BP.STc 9 2251801971660822 2 q2 q3 ∧ E1182BP.STc 9 2251801971660822 3 q3 q4 ∧ E1182BP.STc 9 2251801971660822 4 q4 q5 ∧ E1182BP.STc 9 2251801971660822 5 q5 q6 ∧ E1182BP.STc 9 2251801971660822 6 q6 q7 ∧ E1182BP.STc 9 2251801971660822 7 q7 q8 ∧ E1182BP.STc 9 2251801971660822 8 q8 q9 ∧ E1182BP.STc 9 2251801971660822 9 q9 q10 ∧ E1182BP.STc 9 2251801971660822 10 q10 q11 ∧ E1182BP.STc 9 2251801971660822 11 q11 q12 ∧ E1182BP.STc 9 2251801971660822 12 q12 q13 ∧ E1182BP.STc 9 2251801971660822 13 q13 q14 ∧ E1182BP.STc 9 2251801971660822 14 q14 q15 ∧ E1182BP.STc 9 2251801971660822 15 q15 q16 ∧
      ∃ e : Fin 16 ≃ Fin 16, ∀ i j, P.Adj i j ↔ E1182BP.edge q16 (e i) (e j) = true
  intro P hm hav
  have hG : ∀ i j : Fin 9, E1182BP.G0.Adj i j → (i < j ∧ (2251801971660822 : ℕ).testBit (i.val * 9 + j.val) = false) ∨
      (j < i ∧ (2251801971660822 : ℕ).testBit (j.val * 9 + i.val) = false) := by
    intro i j h
    simp only [E1182BP.G0, SimpleGraph.fromRel_adj] at h
    exact h.2
  have hav' : ¬ E1182BP.G0 ⊑ Pᶜ := by
    rintro ⟨c⟩
    apply hav
    refine ⟨c.toEmbedding, fun i j hij hb hadj => ?_⟩
    have := c.toHom.map_adj (E1182BP.hG0 i j hij hb)
    rw [SimpleGraph.compl_adj] at this
    exact this.2 hadj
  obtain ⟨Q, hQ, e, he⟩ := E1182BP.chain_exists E1182BP.G0 hG 16 P hm hav'
  exact ⟨Q 0, Q 1, Q 2, Q 3, Q 4, Q 5, Q 6, Q 7, Q 8, Q 9, Q 10, Q 11, Q 12, Q 13, Q 14, Q 15, Q 16, hQ 0 (by norm_num), hQ 1 (by norm_num), hQ 2 (by norm_num), hQ 3 (by norm_num), hQ 4 (by norm_num), hQ 5 (by norm_num), hQ 6 (by norm_num), hQ 7 (by norm_num), hQ 8 (by norm_num), hQ 9 (by norm_num), hQ 10 (by norm_num), hQ 11 (by norm_num), hQ 12 (by norm_num), hQ 13 (by norm_num), hQ 14 (by norm_num), hQ 15 (by norm_num), e, he⟩
