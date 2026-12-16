import OMAReductions.R_mo_153420_R1
import Mathlib

-- Problem: mo-153420
-- Upstream: https://mathoverflow.net/questions/153420

noncomputable section

namespace OMA.Aux_mo_153420
open OMA.S_mo_153420 MeasureTheory Set Filter
open scoped Interval NNReal ENNReal BigOperators Topology

-- The absolute endpoint handles intervals on either side of the origin.
private def cell (k : ℤ) : Set ℝ := Ico (k : ℝ) (k + 1)

-- The integer cells partition the real line.
private theorem cell_disjoint : Pairwise (fun i j => Disjoint (cell i) (cell j)) := by
  intro i j hij
  have aux (i j : ℤ) (hij : i < j) : Disjoint (cell i) (cell j) := by
    refine Set.disjoint_left.mpr fun x hi hj => ?_
    have h : (i : ℝ) + 1 ≤ (j : ℝ) := by exact_mod_cast (show i + 1 ≤ j by omega)
    exact (hi.2.trans_le (h.trans hj.1)).false
  rcases lt_or_gt_of_ne hij with h | h
  · exact aux i j h
  · exact (aux j i h).symm

private theorem integrable_iff_cell_bound {g : ℝ → ℝ} (hc : Continuous g) (hg : ∀ x, 0 ≤ g x) :
    Integrable g volume ↔ ∃ B : ℝ, ∀ s : Finset ℤ, ∑ k ∈ s, (∫ x in cell k, g x) ≤ B := by
  let c (k : ℤ) := ∫ x in cell k, g x
  have hn (k : ℤ) : 0 ≤ c k := integral_nonneg hg
  have hi (k : ℤ) : IntegrableOn g (cell k) volume :=
    hc.integrableOn_Icc.mono_set Ico_subset_Icc_self
  have he (k : ℤ) : ENNReal.ofReal (c k) = ∫⁻ x in cell k, ENNReal.ofReal (g x) :=
    ofReal_integral_eq_lintegral_ofReal (hi k) (Eventually.of_forall hg)
  have he' : (∫⁻ x : ℝ, ENNReal.ofReal (g x)) = ∑' k, ENNReal.ofReal (c k) := by
    simp_rw [he]
    rw [← lintegral_iUnion (s := cell) (fun _ => measurableSet_Ico) cell_disjoint]
    simp only [cell, iUnion_Ico_intCast, Measure.restrict_univ]
  rw [Integrable, hasFiniteIntegral_iff_ofReal (Eventually.of_forall hg), he']
  let C := ∑' k, ENNReal.ofReal (c k)
  change (_ ∧ C < ∞) ↔ _
  have hs (s : Finset ℤ) : ENNReal.ofReal (∑ k ∈ s, c k) = ∑ k ∈ s, ENNReal.ofReal (c k) :=
    ENNReal.ofReal_sum_of_nonneg (fun k _ => hn k)
  constructor
  · rintro ⟨_, hC⟩
    refine ⟨C.toReal, fun s => ?_⟩
    have hh := ENNReal.sum_le_tsum (f := fun k => ENNReal.ofReal (c k)) s
    change (∑ k ∈ s, ENNReal.ofReal (c k)) ≤ C at hh
    rw [← hs, ← ENNReal.ofReal_toReal hC.ne] at hh
    exact (ENNReal.ofReal_le_ofReal_iff ENNReal.toReal_nonneg).mp hh
  · rintro ⟨B, hB⟩
    refine ⟨hc.aestronglyMeasurable, lt_of_le_of_lt (b := ENNReal.ofReal B) ?_ ENNReal.ofReal_lt_top⟩
    change (∑' k, ENNReal.ofReal (c k)) ≤ ENNReal.ofReal B
    rw [ENNReal.tsum_eq_iSup_sum]
    exact iSup_le fun s => (hs s).symm.le.trans (ENNReal.ofReal_le_ofReal (hB s))

end OMA.Aux_mo_153420

-- Step H3 of mo-153420.R1: the `L^p` criterion by uniform convergence on closed unit cells.
-- Same proof as the accepted `test_iff_memLp`, with `mass_limit` replaced by dominated convergence
-- (the uniform convergence gives an eventual uniform bound on each compact cell).
open OMA.Aux_mo_153420 OMA.S_mo_153420 MeasureTheory Set Filter Topology in
theorem OMA.solution : OMA.R_mo_153420_R1.H3 := by
  intro u f p hp hu hf hconv
  have hmass : ∀ k : ℤ, Tendsto (fun m : ℕ => ∫ x in Ico (k : ℝ) ((k : ℝ) + 1), ‖u m x‖ ^ p)
      atTop (𝓝 (∫ x in cell k, ‖f x‖ ^ p)) := by
    intro k
    show Tendsto (fun m : ℕ => ∫ x in Ico (k : ℝ) ((k : ℝ) + 1), ‖u m x‖ ^ p)
      atTop (𝓝 (∫ x in Ico (k : ℝ) ((k : ℝ) + 1), ‖f x‖ ^ p))
    have hU := hconv k
    obtain ⟨C0, hC0⟩ :=
      ((isCompact_Icc (a := (k : ℝ)) (b := (k : ℝ) + 1)).image hf.norm).bddAbove
    have hev : ∀ᶠ m in atTop, ∀ x ∈ Icc (k : ℝ) ((k : ℝ) + 1), ‖u m x‖ ≤ C0 + 1 := by
      filter_upwards [Metric.tendstoUniformlyOn_iff.mp hU 1 one_pos] with m hm x hx
      have h1 : ‖u m x - f x‖ < 1 := by
        rw [← dist_eq_norm, dist_comm]
        exact hm x hx
      have h2 : ‖f x‖ ≤ C0 := hC0 ⟨x, hx, rfl⟩
      have h3 : ‖u m x‖ ≤ ‖f x‖ + ‖u m x - f x‖ := by
        calc ‖u m x‖ = ‖f x + (u m x - f x)‖ := by congr 1; ring
          _ ≤ ‖f x‖ + ‖u m x - f x‖ := norm_add_le _ _
      linarith
    refine tendsto_integral_filter_of_dominated_convergence (fun _ => (C0 + 1) ^ p)
      (Eventually.of_forall fun m => ?_) ?_ ?_ ?_
    · exact ((hu m).norm.rpow_const (fun _ => Or.inr hp.le)).aestronglyMeasurable
    · filter_upwards [hev] with m hm
      filter_upwards [ae_restrict_mem (μ := volume) (s := Ico (k : ℝ) ((k : ℝ) + 1))
        measurableSet_Ico] with x hx
      rw [Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)]
      exact Real.rpow_le_rpow (norm_nonneg _) (hm x (Ico_subset_Icc_self hx)) hp.le
    · exact (continuous_const.integrableOn_Icc (a := (k : ℝ)) (b := (k : ℝ) + 1)).mono_set
        Ico_subset_Icc_self
    · filter_upwards [ae_restrict_mem (μ := volume) (s := Ico (k : ℝ) ((k : ℝ) + 1))
        measurableSet_Ico] with x hx
      exact (hU.tendsto_at (Ico_subset_Icc_self hx)).norm.rpow_const (Or.inr hp.le)
  have ht (s : Finset ℤ) : Tendsto
      (fun m : ℕ => ∑ k ∈ s, ∫ x in Ico (k : ℝ) ((k : ℝ) + 1), ‖u m x‖ ^ p) atTop
      (𝓝 (∑ k ∈ s, ∫ x in cell k, ‖f x‖ ^ p)) :=
    tendsto_finsetSum _ (fun k _ => hmass k)
  rw [← integrable_norm_rpow_iff hf.aestronglyMeasurable (by simp [hp]) ENNReal.ofReal_ne_top,
    ENNReal.toReal_ofReal hp.le,
    integrable_iff_cell_bound (hf.norm.rpow_const fun _ => Or.inr hp.le)
      (fun _ => Real.rpow_nonneg (norm_nonneg _) _)]
  constructor
  · rintro ⟨B, hB⟩
    refine ⟨B + 1, fun s => ?_⟩
    exact ((ht s).eventually (gt_mem_nhds (by linarith [hB s] : _ < B + 1))).mono
      (fun _ h => h.le)
  · rintro ⟨B, hB⟩
    exact ⟨B, fun s => le_of_tendsto (ht s) (hB s)⟩
