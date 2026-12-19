import OMAReductions.R_opg_exact_colorings_of_graphs_R1
open Set


open Filter OMA.S_opg_exact_colorings_of_graphs

private lemma monochromatic {c : ℕ} (col : Sym2 ℕ → Fin c) (k : Fin c)
    (A : Set ℕ) (hA : A ∈ hyperfilter ℕ)
    (hrow : ∀ x ∈ A, {y | col s(x, y) = k} ∈ hyperfilter ℕ) :
    ∃ S ⊆ A, S.Infinite ∧ ∀ x ∈ S, ∀ y ∈ S, x ≠ y → col s(x, y) = k := by
  let pick (B : {B : Set ℕ // B ∈ hyperfilter ℕ}) : ℕ :=
    (Filter.nonempty_of_mem (f := (hyperfilter ℕ : Filter ℕ)) B.property).choose
  have hpick (B : {B : Set ℕ // B ∈ hyperfilter ℕ}) : pick B ∈ B.val :=
    (Filter.nonempty_of_mem (f := (hyperfilter ℕ : Filter ℕ)) B.property).choose_spec
  let next (B : {B : Set ℕ // B ⊆ A ∧ B ∈ hyperfilter ℕ}) :
      {B : Set ℕ // B ⊆ A ∧ B ∈ hyperfilter ℕ} :=
    let x := pick ⟨B.val, B.property.2⟩
    ⟨B.val ∩ {y | col s(x, y) = k} ∩ Set.Ioi x,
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
  refine ⟨range a, ?_, infinite_range_of_injective hstrict.injective, ?_⟩
  · rintro _ ⟨i, rfl⟩
    exact (chain i).property.1 (hmem i)
  · rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩ hne
    rcases lt_or_gt_of_ne (fun h => hne (congrArg a h)) with hij | hji
    · exact (hpair hij).1
    · rw [Sym2.eq_swap]
      exact (hpair hji).1

private lemma dominantColor {c : ℕ} (col : Sym2 ℕ → Fin c) :
    ∃ k : Fin c, {x | {y | col s(x, y) = k} ∈ hyperfilter ℕ} ∈ hyperfilter ℕ := by
  have hr (x : ℕ) : ∃ k : Fin c, ∀ᶠ y in hyperfilter ℕ, col s(x, y) = k :=
    Ultrafilter.eventually_exists_iff.1 (Eventually.of_forall fun y => ⟨col s(x, y), rfl⟩)
  exact Ultrafilter.eventually_exists_iff.1 (Eventually.of_forall hr)

theorem OMA.solution : OMA.R_opg_exact_colorings_of_graphs_R1.H1 := by
  intro c _ col _
  obtain ⟨k, hk⟩ := dominantColor col
  obtain ⟨S, _, hS, hmono⟩ := monochromatic col k _ hk (fun _ hx => hx)
  refine ⟨S, hS, ?_⟩
  have hc : colorsOn col S = {k} := by
    ext l
    constructor
    · exact fun ⟨x, hx, y, hy, hxy, h⟩ => h.symm.trans (hmono x hx y hy hxy)
    · rintro (rfl : l = k)
      obtain ⟨x, hx⟩ := hS.nonempty
      obtain ⟨y, hy, hyx⟩ := hS.nontrivial.exists_ne x
      exact ⟨x, hx, y, hy, hyx.symm, hmono x hx y hy hyx.symm⟩
  simp [hc]
