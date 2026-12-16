import OMAReductions.R_mo_429674_R1
import Mathlib

open MeasureTheory Set Metric
open scoped ENNReal Pointwise

namespace OMA.S_mo_429674

instance x8_haar (ι : Type) [Fintype ι] : (coordinateVolume ι).IsAddHaarMeasure := by
  have : ⇑(MeasurableEquiv.toLp 2 (ι → ℂ)) = ⇑(EuclideanSpace.equiv ι ℂ).symm := rfl
  unfold coordinateVolume
  rw [this]
  infer_instance

end OMA.S_mo_429674

namespace OMA.S_mo_429674

theorem x8_sph_univ (ι : Type) [Fintype ι] [Nonempty ι] :
    (coordinateVolume ι).toSphere univ ≠ 0 ∧ (coordinateVolume ι).toSphere univ ≠ ⊤ := by
  refine ⟨?_, measure_ne_top _ _⟩
  rw [Measure.toSphere_apply_univ]
  refine mul_ne_zero ?_ (isOpen_ball.measure_pos _ (by simp)).ne'
  have : 0 < Module.finrank ℝ (EuclideanSpace ℂ ι) := Module.finrank_pos
  exact_mod_cast this.ne'

instance x8_sphP (ι : Type) [Fintype ι] [Nonempty ι] :
    IsProbabilityMeasure (sphereProbability ι) := by
  constructor
  obtain ⟨h0, ht⟩ := x8_sph_univ ι
  simp only [sphereProbability, Measure.smul_apply, smul_eq_mul]
  exact ENNReal.inv_mul_cancel h0 ht

end OMA.S_mo_429674

namespace OMA.S_mo_429674

-- R76 helper (H2): the Gaussian-weighted monomial integral over the Euclidean space factors over coordinates.
theorem r76_H2 : ∀ (ι : Type) [Fintype ι] (a b : ι → ℕ),
    (∫ x : EuclideanSpace ℂ ι, (Real.exp (-‖x‖ ^ 2) : ℂ) *
      ∏ i, x i ^ a i * star (x i) ^ b i ∂coordinateVolume ι) =
    ∏ i, ∫ z : ℂ, (Real.exp (-‖z‖ ^ 2) : ℂ) * (z ^ a i * star z ^ b i) := by
  intro ι _ a b
  unfold coordinateVolume
  rw [(MeasurableEquiv.toLp 2 (ι → ℂ)).measurableEmbedding.integral_map]
  have hf : ∀ y : ι → ℂ,
      (Real.exp (-‖MeasurableEquiv.toLp 2 (ι → ℂ) y‖ ^ 2) : ℂ) *
        ∏ i, (MeasurableEquiv.toLp 2 (ι → ℂ) y) i ^ a i *
          star ((MeasurableEquiv.toLp 2 (ι → ℂ) y) i) ^ b i =
      ∏ i, ((Real.exp (-‖y i‖ ^ 2) : ℂ) * (y i ^ a i * star (y i) ^ b i)) := by
    intro y
    rw [EuclideanSpace.norm_sq_eq, ← Finset.sum_neg_distrib, Real.exp_sum, Complex.ofReal_prod,
      ← Finset.prod_mul_distrib]
    rfl
  simp_rw [hf]
  rw [volume_pi, integral_fintype_prod_eq_prod
    (fun i (z : ℂ) => (Real.exp (-‖z‖ ^ 2) : ℂ) * (z ^ a i * star z ^ b i))]

end OMA.S_mo_429674

-- Step H2 of mo-429674.R1: the Gaussian weight and monomials separate over the coordinates of ι.
theorem OMA.solution : OMA.R_mo_429674_R1.H2 := OMA.S_mo_429674.r76_H2
