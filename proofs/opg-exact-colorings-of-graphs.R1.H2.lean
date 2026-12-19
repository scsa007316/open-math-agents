import OMAReductions.R_opg_exact_colorings_of_graphs_R1
open Sym2 (eq_swap)
open Set (Ioi mem_insert mem_insert_iff)


open Filter OMA.S_opg_exact_colorings_of_graphs

private lemma monochromatic {c : ℕ} (col : Sym2 ℕ → Fin c) (k : Fin c)
    (A : Set ℕ) (hA : A ∈ hyperfilter ℕ)
    (hrow : ∀ x ∈ A, {y | col s(x, y) = k} ∈ hyperfilter ℕ) :
    ∃ S ⊆ A, S.Infinite ∧ ∀ x ∈ S, ∀ y ∈ S, x ≠ y → col s(x, y) = k := by
  let pick (B : {B : Set ℕ // B ∈ hyperfilter ℕ}) : ℕ :=
    (nonempty_of_mem (f := (hyperfilter ℕ : Filter ℕ)) B.property).choose
  have hpick (B : {B : Set ℕ // B ∈ hyperfilter ℕ}) : pick B ∈ B.val :=
    (nonempty_of_mem (f := (hyperfilter ℕ : Filter ℕ)) B.property).choose_spec
  let next (B : {B : Set ℕ // B ⊆ A ∧ B ∈ hyperfilter ℕ}) :
      {B : Set ℕ // B ⊆ A ∧ B ∈ hyperfilter ℕ} :=
    let x := pick ⟨B.val, B.property.2⟩
    ⟨B.val ∩ {y | col s(x, y) = k} ∩ Ioi x,
      fun _ hy => B.property.1 hy.1.1,
      inter_mem (inter_mem B.property.2 (hrow x (B.property.1 (hpick ⟨B.val, B.property.2⟩))))
        (Nat.hyperfilter_le_atTop (eventually_gt_atTop x))⟩
  let chain (n : ℕ) : {B : Set ℕ // B ⊆ A ∧ B ∈ hyperfilter ℕ} :=
    Nat.rec ⟨A, Set.Subset.rfl, hA⟩ (fun _ B => next B) n
  let a (n : ℕ) := pick ⟨(chain n).val, (chain n).property.2⟩
  have hmem (n : ℕ) : a n ∈ (chain n).val := hpick ⟨(chain n).val, (chain n).property.2⟩
  have hanti : Antitone (fun n => (chain n).val) :=
    antitone_nat_of_succ_le fun n _ hx => hx.1.1
  have hpair {i j : ℕ} (hij : i < j) : col s(a i, a j) = k ∧ a i < a j := by
    have hj : a j ∈ (chain (i + 1)).val := hanti hij (hmem j)
    exact ⟨hj.1.2, hj.2⟩
  have hstrict : StrictMono a := fun _ _ hij => (hpair hij).2
  refine ⟨Set.range a, ?_, Set.infinite_range_of_injective hstrict.injective, ?_⟩
  · rintro _ ⟨i, rfl⟩
    exact (chain i).property.1 (hmem i)
  · rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩ hne
    rcases lt_or_gt_of_ne (fun h => hne (congrArg a h)) with hij | hji
    · exact (hpair hij).1
    · rw [eq_swap]
      exact (hpair hji).1

private lemma dominantColor {c : ℕ} (col : Sym2 ℕ → Fin c) :
    ∃ k : Fin c, {x | {y | col s(x, y) = k} ∈ hyperfilter ℕ} ∈ hyperfilter ℕ := by
  have hr (x : ℕ) : ∃ k : Fin c, ∀ᶠ y in hyperfilter ℕ, col s(x, y) = k :=
    Ultrafilter.eventually_exists_iff.1 (Eventually.of_forall fun y => ⟨col s(x, y), rfl⟩)
  exact Ultrafilter.eventually_exists_iff.1 (Eventually.of_forall hr)

private lemma twoColors {c : ℕ} (col : Sym2 ℕ → Fin c) (T : Set ℕ)
    {k l : Fin c} (hne : k ≠ l) (hk : k ∈ colorsOn col T) (hl : l ∈ colorsOn col T)
    (hb : ∀ x ∈ T, ∀ y ∈ T, x ≠ y → col s(x, y) = k ∨ col s(x, y) = l) :
    (colorsOn col T).ncard = 2 := by
  have heq : colorsOn col T = {k, l} := by
    ext z
    simp only [mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · rintro ⟨x, hx, y, hy, hxy, rfl⟩
      exact hb x hx y hy hxy
    · rintro (rfl | rfl) <;> assumption
  rw [heq, Set.ncard_pair hne]

theorem OMA.solution : OMA.R_opg_exact_colorings_of_graphs_R1.H2 := by
  intro c hc col hexact
  obtain ⟨k, hk⟩ := dominantColor col
  let D : Set ℕ := {x | {y | col s(x, y) = k} ∈ hyperfilter ℕ}
  have mono (B : Set ℕ) (hB : B ∈ hyperfilter ℕ) (hBD : B ⊆ D) :
      ∃ S ⊆ B, S.Infinite ∧ k ∈ colorsOn col S ∧
        ∀ x ∈ S, ∀ y ∈ S, x ≠ y → col s(x, y) = k := by
    obtain ⟨S, hSB, hS, he⟩ := monochromatic col k B hB (fun x hx => hBD hx)
    obtain ⟨x, hx⟩ := hS.nonempty
    obtain ⟨y, hy, hyx⟩ := hS.nontrivial.exists_ne x
    exact ⟨S, hSB, hS, ⟨x, hx, y, hy, hyx.symm, he x hx y hy hyx.symm⟩, he⟩
  have liftColor {S T : Set ℕ} (hST : S ⊆ T) {j : Fin c}
      (hj : j ∈ colorsOn col S) : j ∈ colorsOn col T := by
    obtain ⟨x, hx, y, hy, hxy, he⟩ := hj
    exact ⟨x, hST hx, y, hST hy, hxy, he⟩
  by_cases h : ∃ (x : ℕ) (l : Fin c), l ≠ k ∧ {y | col s(x, y) = l} ∈ hyperfilter ℕ
  · obtain ⟨x, l, hlk, hxl⟩ := h
    let B := D ∩ {y | col s(x, y) = l} ∩ Ioi x
    have hB : B ∈ hyperfilter ℕ :=
      inter_mem (inter_mem hk hxl) (Nat.hyperfilter_le_atTop (eventually_gt_atTop x))
    obtain ⟨S, hSB, hS, hSk, he⟩ := mono B hB (fun _ hy => hy.1.1)
    have hST : S ⊆ insert x S := Set.subset_insert x S
    obtain ⟨y, hy⟩ := hS.nonempty
    refine ⟨insert x S, hS.mono hST, twoColors col _ hlk.symm (liftColor hST hSk) ?_ ?_⟩
    · exact ⟨x, mem_insert x S, y, hST hy, (hSB hy).2.ne, (hSB hy).1.2⟩
    · intro a ha b hb hab
      rcases mem_insert_iff.1 ha with hax | haS <;>
        rcases mem_insert_iff.1 hb with hbx | hbS
      · exact (hab (hax.trans hbx.symm)).elim
      · rw [hax]
        exact Or.inr (hSB hbS).1.2
      · rw [hbx, eq_swap]
        exact Or.inr (hSB haS).1.2
      · exact Or.inl (he a haS b hbS hab)
  · have hrow (x : ℕ) : {y | col s(x, y) = k} ∈ hyperfilter ℕ := by
      obtain ⟨l, hl⟩ : ∃ l : Fin c, ∀ᶠ y in hyperfilter ℕ, col s(x, y) = l :=
        Ultrafilter.eventually_exists_iff.1 (Eventually.of_forall fun y => ⟨col s(x, y), rfl⟩)
      have hlk : l = k := by
        by_contra hne
        exact h ⟨x, l, hne, hl⟩
      subst l
      exact hl
    let l : Fin c := if k.val = 0 then ⟨1, by omega⟩ else ⟨0, by omega⟩
    have hlk : l ≠ k := by
      by_cases hz : k.val = 0 <;> simp [l, hz, Fin.ext_iff] <;> omega
    have hl : l ∈ colorsOn col Set.univ := hexact ▸ Set.mem_univ l
    obtain ⟨x, _, y, _, hxy, hxyl⟩ := hl
    let B := D ∩ {z | col s(x, z) = k} ∩ {z | col s(y, z) = k}
    have hB : B ∈ hyperfilter ℕ := inter_mem (inter_mem hk (hrow x)) (hrow y)
    obtain ⟨S, hSB, hS, hSk, he⟩ := mono B hB (fun _ hz => hz.1.1)
    have hST : S ⊆ insert x (insert y S) :=
      (Set.subset_insert y S).trans (Set.subset_insert x (insert y S))
    refine ⟨_, hS.mono hST, twoColors col _ hlk.symm (liftColor hST hSk) ?_ ?_⟩
    · exact ⟨x, mem_insert _ _, y, Set.mem_insert_of_mem _ (mem_insert _ _), hxy, hxyl⟩
    · intro a ha b hb hab
      simp only [mem_insert_iff] at ha hb
      rcases ha with rfl | rfl | ha <;> rcases hb with rfl | rfl | hb
      · exact (hab rfl).elim
      · exact Or.inr hxyl
      · exact Or.inl (hSB hb).1.2
      · rw [eq_swap]
        exact Or.inr hxyl
      · exact (hab rfl).elim
      · exact Or.inl (hSB hb).2
      · rw [eq_swap]
        exact Or.inl (hSB ha).1.2
      · rw [eq_swap]
        exact Or.inl (hSB ha).2
      · exact Or.inl (he a ha b hb hab)
