import OMAStatements.S_mo_440896
import Mathlib

open OMA.S_mo_440896
open scoped Pointwise

/-- All generators of the Vietoris topology on `Set ℝ`. -/
def vGen : Set (Set (Set ℝ)) :=
  {S | ∃ U : Set ℝ, IsOpen U ∧ S = {A | (A ∩ U).Nonempty}} ∪
    {S | ∃ U : Set ℝ, IsOpen U ∧ S = {A | A ⊆ U}}

lemma not_cont (g : Set (Set (Set ℝ))) (hg : g ⊆ vGen)
    (hP : {C : Set ℝ | C ⊆ Set.Ioo (-1) 1} ∈ g) :
    ¬ ContinuousSetMul ℝ (TopologicalSpace.generateFrom g) := by
  let _ : TopologicalSpace (Set ℝ) := TopologicalSpace.generateFrom g
  intro hc
  have hc' : Continuous (fun p : Set ℝ × Set ℝ => p.1 * p.2) := hc
  have hopen : IsOpen ((fun p : Set ℝ × Set ℝ => p.1 * p.2) ⁻¹'
      {C : Set ℝ | C ⊆ Set.Ioo (-1) 1}) :=
    hc'.isOpen_preimage _ (TopologicalSpace.isOpen_generateFrom_of_mem hP)
  have hmem : (({0} : Set ℝ), (Set.univ : Set ℝ)) ∈ ((fun p : Set ℝ × Set ℝ => p.1 * p.2) ⁻¹'
      {C : Set ℝ | C ⊆ Set.Ioo (-1) 1}) := by
    intro z hz
    obtain ⟨a, ha, b, _, rfl⟩ := hz
    have ha0 : a = 0 := ha
    subst ha0
    show (0 : ℝ) * b ∈ Set.Ioo (-1) 1
    norm_num
  obtain ⟨u, v, hu, _, hu0, hvu, huv⟩ := isOpen_prod_iff.1 hopen _ _ hmem
  have hs : Continuous (fun x : ℝ => ({x} : Set ℝ)) := by
    rw [continuous_generateFrom_iff]
    intro W hW
    rcases hg hW with ⟨U, hU, rfl⟩ | ⟨U, hU, rfl⟩ <;>
      simpa [Set.preimage, Set.singleton_inter_nonempty] using hU
  obtain ⟨δ, hδ, H⟩ := Metric.isOpen_iff.mp (hs.isOpen_preimage u hu) 0 hu0
  have hε : δ / 2 ∈ Metric.ball (0 : ℝ) δ := by
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos (by positivity)]
    linarith
  have h2 := huv (Set.mk_mem_prod (H hε) hvu)
  have h3 : (2 : ℝ) ∈ ({δ / 2} : Set ℝ) * Set.univ :=
    ⟨δ / 2, rfl, 4 / δ, trivial, by field_simp; norm_num⟩
  have := (h2 h3).2
  norm_num at this

theorem OMA.solution : type_of% @OMA.S_mo_440896.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro X _ _ _
    let _ : TopologicalSpace (Set X) := lowerVietoris X
    show Continuous (fun p : Set X × Set X => p.1 * p.2)
    rw [continuous_generateFrom_iff]
    rintro s ⟨U, hU, rfl⟩
    rw [isOpen_iff_forall_mem_open]
    rintro ⟨A, B⟩ ⟨c, hcAB, hcU⟩
    obtain ⟨a, ha, b, hb, rfl⟩ := hcAB
    have hn : (fun p : X × X => p.1 * p.2) ⁻¹' U ∈ nhds (a, b) :=
      continuous_mul.continuousAt.preimage_mem_nhds (hU.mem_nhds hcU)
    obtain ⟨V, W, hV, haV, hW, hbW, hVW⟩ := mem_nhds_prod_iff'.1 hn
    refine ⟨{A' : Set X | (A' ∩ V).Nonempty} ×ˢ {B' : Set X | (B' ∩ W).Nonempty}, ?_, ?_, ?_⟩
    · rintro ⟨A', B'⟩ ⟨⟨a', ha'A, ha'V⟩, ⟨b', hb'B, hb'W⟩⟩
      exact ⟨a' * b', Set.mul_mem_mul ha'A hb'B, hVW (Set.mk_mem_prod ha'V hb'W)⟩
    · exact IsOpen.prod (TopologicalSpace.isOpen_generateFrom_of_mem ⟨V, hV, rfl⟩)
        (TopologicalSpace.isOpen_generateFrom_of_mem ⟨W, hW, rfl⟩)
    · exact ⟨⟨a, ha, haV⟩, ⟨b, hb, hbW⟩⟩
  · intro hall
    exact not_cont _ (fun s hs => Or.inr hs) ⟨_, isOpen_Ioo, rfl⟩ (hall ℝ)
  · intro hall
    exact not_cont _ (fun s hs => hs) (Or.inr ⟨_, isOpen_Ioo, rfl⟩) (hall ℝ)
