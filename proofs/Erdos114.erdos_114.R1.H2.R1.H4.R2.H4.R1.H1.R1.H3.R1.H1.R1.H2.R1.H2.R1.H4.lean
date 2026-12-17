import OMAReductions.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H4_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R1
import Mathlib

noncomputable section
section
open Polynomial
open scoped MeasureTheory ENNReal
namespace EHP
def lemniscate (p : ℂ[X]) : Set ℂ := {z | ‖p.eval z‖ = 1}
@[simp] theorem mem_lemniscate (p : ℂ[X]) (z : ℂ) :
    z ∈ lemniscate p ↔ ‖p.eval z‖ = 1 := Iff.rfl
end EHP
end
section
open Polynomial
open MeasureTheory
namespace EHP
def imaginaryPart (p : ℂ[X]) : ℝ[X] :=
  Polynomial.ofFinsupp ⟨p.toFinsupp.coeff.mapRange Complex.im (by simp)⟩
@[simp] theorem imaginaryPart_coeff (p : ℂ[X]) (j : ℕ) :
    (imaginaryPart p).coeff j = (p.coeff j).im := rfl
end EHP
end
section
open Polynomial
end
section
open Polynomial
end
section
open Polynomial
open scoped MeasureTheory
end
section
open Polynomial MeasureTheory
open scoped ENNReal
end
section
open Polynomial MeasureTheory Filter
open scoped ENNReal Topology
end
section
open Polynomial Topology Filter
open scoped Topology
end
section
open Polynomial
end
section
open Polynomial MeasureTheory Filter
open scoped ENNReal Topology
namespace EHP
theorem hausdorffMeasure_image_lt_top_of_strictDerivAt
    (f : ℂ → ℂ) (S : Set ℂ) (hcompact : IsCompact S)
    (hfinite : μH[1] S < ⊤)
    (hf : ∀ z ∈ S, ∃ d, HasStrictDerivAt f d z) :
    μH[1] (f '' S) < ⊤ := by
  have hlocal : LocallyLipschitzOn S f := by
    intro z hz
    obtain ⟨d, hd⟩ := hf z hz
    obtain ⟨K, V, hV, hLip⟩ := hd.hasStrictFDerivAt.exists_lipschitzOnWith
    exact ⟨K, V, mem_nhdsWithin_of_mem_nhds hV, hLip⟩
  obtain ⟨K, hK⟩ := hlocal.exists_lipschitzOnWith_of_compact hcompact
  apply (hK.hausdorffMeasure_image_le (d := 1) (by norm_num)).trans_lt
  rw [ENNReal.rpow_one]
  exact ENNReal.mul_lt_top (by simp) hfinite
end EHP
end
section
open Polynomial MeasureTheory Filter
open scoped ENNReal Topology
end
section
open Polynomial MeasureTheory Filter
open scoped ENNReal NNReal Topology
namespace EHP
theorem exists_local_hausdorff_upper_bound (f : ℂ → ℂ) (x d : ℂ)
    (hf : HasStrictDerivAt f d x) (K : ℝ≥0) (hK : ‖d‖₊ < K) :
    ∃ U ∈ 𝓝 x, ∀ S ⊆ U, μH[1] (f '' S) ≤ (K : ℝ≥0∞) * μH[1] S := by
  obtain ⟨U, hU, hLip⟩ := hf.hasStrictFDerivAt.exists_lipschitzOnWith_of_nnnorm_lt K
    (by simpa using hK)
  refine ⟨U, hU, fun S hS => ?_⟩
  simpa using (hLip.mono hS).hausdorffMeasure_image_le (d := 1) (by norm_num)
theorem exists_local_hausdorff_lower_bound (f : ℂ → ℂ) (x d : ℂ)
    (hf : HasStrictDerivAt f d x) (hd : d ≠ 0)
    (K : ℝ≥0) (hK : ‖d⁻¹‖₊ < K) :
    ∃ U ∈ 𝓝 x, ∀ S ⊆ U, μH[1] S ≤ (K : ℝ≥0∞) * μH[1] (f '' S) := by
  let g := hf.localInverse f d x hd
  have hg : HasStrictDerivAt g d⁻¹ (f x) := hf.to_localInverse hd
  obtain ⟨V, hV, hLip⟩ := hg.hasStrictFDerivAt.exists_lipschitzOnWith_of_nnnorm_lt K
    (by simpa using hK)
  let U := {z | g (f z) = z} ∩ f ⁻¹' V
  have hU : U ∈ 𝓝 x := inter_mem (hf.eventually_left_inverse hd)
    (hf.hasDerivAt.continuousAt.preimage_mem_nhds hV)
  refine ⟨U, hU, fun S hS => ?_⟩
  have himage : f '' S ⊆ V := by
    rintro w ⟨z, hz, rfl⟩
    exact (hS hz).2
  have hinverse : g '' (f '' S) = S := by
    ext z
    constructor
    · rintro ⟨w, ⟨y, hy, rfl⟩, rfl⟩
      have hyinv : g (f y) = y := (hS hy).1
      rw [hyinv]
      exact hy
    · intro hz
      exact ⟨f z, ⟨z, hz, rfl⟩, (hS hz).1⟩
  have h := (hLip.mono himage).hausdorffMeasure_image_le (d := 1) (by norm_num)
  simpa [hinverse] using h
end EHP
end
section
open MeasureTheory Filter
open scoped ENNReal NNReal Topology
namespace EHP
def imageLengthMeasure (f : ℂ → ℂ) (S : Set ℂ) : Measure ℂ :=
  Measure.map (fun z : S => (z : ℂ))
    ((μH[1] : Measure ℂ).comap (fun z : S => f z))
theorem imageLengthMeasure_apply (f : ℂ → ℂ) (S : Set ℂ)
    (hS : IsCompact S) (hf : ContinuousOn f S) (hinj : Set.InjOn f S)
    (A : Set ℂ) (hA : MeasurableSet A) :
    imageLengthMeasure f S A = μH[1] (f '' (A ∩ S)) := by
  let : CompactSpace S := isCompact_iff_compactSpace.mp hS
  have hemb : MeasurableEmbedding (fun z : S => f z) :=
    (hf.domRestrict.isClosedEmbedding (Set.injOn_iff_injective.mp hinj)).measurableEmbedding
  unfold imageLengthMeasure
  rw [Measure.map_apply measurable_subtype_coe hA, hemb.comap_apply]
  congr 1
  ext z
  constructor
  · rintro ⟨⟨w, hwS⟩, hwA, rfl⟩
    exact ⟨w, ⟨hwA, hwS⟩, rfl⟩
  · rintro ⟨w, ⟨hwA, hwS⟩, rfl⟩
    exact ⟨⟨w, hwS⟩, hwA, rfl⟩
theorem imageLengthMeasure_le (f : ℂ → ℂ) (S : Set ℂ)
    (hS : IsCompact S) (hinj : Set.InjOn f S)
    (K : ℝ≥0) (hLip : LipschitzOnWith K f S) :
    imageLengthMeasure f S ≤ (K : ℝ≥0∞) • (μH[1] : Measure ℂ).restrict S := by
  apply Measure.le_iff.mpr
  intro A hA
  rw [imageLengthMeasure_apply f S hS hLip.continuousOn hinj A hA,
    Measure.smul_apply, Measure.restrict_apply hA, smul_eq_mul]
  simpa using (hLip.mono (show A ∩ S ⊆ S from Set.inter_subset_right)).hausdorffMeasure_image_le
    (d := 1) (by norm_num)
theorem imageLengthMeasure_absolutelyContinuous (f : ℂ → ℂ) (S : Set ℂ)
    (hS : IsCompact S) (hinj : Set.InjOn f S)
    (hf : ∀ z ∈ S, ∃ d, HasStrictDerivAt f d z) :
    imageLengthMeasure f S ≪ (μH[1] : Measure ℂ).restrict S := by
  have hlocal : LocallyLipschitzOn S f := by
    intro z hz
    obtain ⟨d, hd⟩ := hf z hz
    obtain ⟨K, V, hV, hLip⟩ := hd.hasStrictFDerivAt.exists_lipschitzOnWith
    exact ⟨K, V, mem_nhdsWithin_of_mem_nhds hV, hLip⟩
  obtain ⟨K, hK⟩ := hlocal.exists_lipschitzOnWith_of_compact hS
  exact Measure.absolutelyContinuous_of_le_smul (imageLengthMeasure_le f S hS hinj K hK)
end EHP
end
section
open Polynomial MeasureTheory Filter Metric
open scoped ENNReal NNReal Topology
namespace EHP
theorem ennreal_le_coe_of_upper_bounds (a : ℝ≥0∞) (b : ℝ≥0)
    (h : ∀ K : ℝ≥0, b < K → a ≤ K) : a ≤ b := by
  apply le_of_forall_gt_imp_ge_of_dense
  intro c hc
  induction c using ENNReal.recTopCoe with
  | top => exact le_top
  | coe K => exact h K (ENNReal.coe_lt_coe.mp hc)
theorem image_length_ratio_limit (f : ℂ → ℂ) (S : Set ℂ)
    (hS : IsCompact S) (hfinite : μH[1] S < ⊤)
    (hf : ContinuousOn f S) (hinj : Set.InjOn f S)
    (x d : ℂ) (hderiv : HasStrictDerivAt f d x) (hd : d ≠ 0)
    (hx : x ∈ ((μH[1] : Measure ℂ).restrict S).support)
    (L : ℝ≥0∞)
    (hlim : Tendsto (fun r : ℝ => imageLengthMeasure f S (closedBall x r) /
      ((μH[1] : Measure ℂ).restrict S) (closedBall x r)) (𝓝[>] 0) (𝓝 L)) :
    L = (‖d‖₊ : ℝ≥0∞) := by
  let μ := (μH[1] : Measure ℂ).restrict S
  let : IsFiniteMeasure μ := isFiniteMeasure_restrict.mpr hfinite.ne
  have hpos (r : ℝ) (hr : 0 < r) : μ (closedBall x r) ≠ 0 := by
    exact ((Measure.mem_support_iff_forall x).mp hx _ (closedBall_mem_nhds x hr)).ne'
  have hupper : L ≤ (‖d‖₊ : ℝ≥0∞) := by
    apply ennreal_le_coe_of_upper_bounds
    intro K hK
    obtain ⟨U, hU, hbound⟩ := exists_local_hausdorff_upper_bound f x d hderiv K hK
    apply le_of_tendsto hlim
    filter_upwards [(eventually_closedBall_subset hU).filter_mono nhdsWithin_le_nhds,
      self_mem_nhdsWithin] with r hrU hrpos
    rw [ENNReal.div_le_iff (hpos r hrpos) (measure_ne_top μ _)]
    rw [imageLengthMeasure_apply f S hS hf hinj _ isClosed_closedBall.measurableSet,
      Measure.restrict_apply isClosed_closedBall.measurableSet]
    exact hbound _ (Set.inter_subset_left.trans hrU)
  have hlower : L⁻¹ ≤ (‖d⁻¹‖₊ : ℝ≥0∞) := by
    apply ennreal_le_coe_of_upper_bounds
    intro K hK
    have hK0 : K ≠ 0 := (lt_of_le_of_lt zero_le hK).ne'
    obtain ⟨U, hU, hbound⟩ := exists_local_hausdorff_lower_bound f x d hderiv hd K hK
    have hlow : (K : ℝ≥0∞)⁻¹ ≤ L := by
      apply ge_of_tendsto hlim
      filter_upwards [(eventually_closedBall_subset hU).filter_mono nhdsWithin_le_nhds,
        self_mem_nhdsWithin] with r hrU hrpos
      apply (ENNReal.le_div_iff_mul_le (Or.inl (hpos r hrpos))
        (Or.inl (measure_ne_top μ _))).mpr
      apply (ENNReal.inv_mul_le_iff (by exact_mod_cast hK0) (by simp)).mpr
      rw [imageLengthMeasure_apply f S hS hf hinj _ isClosed_closedBall.measurableSet,
        Measure.restrict_apply isClosed_closedBall.measurableSet]
      exact hbound _ (Set.inter_subset_left.trans hrU)
    simpa using ENNReal.inv_le_inv.mpr hlow
  have hnorm : (‖d⁻¹‖₊ : ℝ≥0∞) = (‖d‖₊ : ℝ≥0∞)⁻¹ := by
    rw [nnnorm_inv, ENNReal.coe_inv (by simpa using hd)]
  rw [hnorm] at hlower
  exact le_antisymm hupper (ENNReal.inv_le_inv.mp hlower)
theorem imageLengthMeasure_eq_withDensity
    (f df : ℂ → ℂ) (S : Set ℂ) (hS : IsCompact S) (hfinite : μH[1] S < ⊤)
    (hinj : Set.InjOn f S)
    (hderiv : ∀ z ∈ S, HasStrictDerivAt f (df z) z)
    (hdf : ∀ z ∈ S, df z ≠ 0) :
    imageLengthMeasure f S =
      ((μH[1] : Measure ℂ).restrict S).withDensity (fun z => (‖df z‖₊ : ℝ≥0∞)) := by
  let μ := (μH[1] : Measure ℂ).restrict S
  let ν := imageLengthMeasure f S
  let : IsFiniteMeasure μ := isFiniteMeasure_restrict.mpr hfinite.ne
  have hf : ContinuousOn f S := fun z hz =>
    (hderiv z hz).hasDerivAt.continuousAt.continuousWithinAt
  have hfiniteImage : μH[1] (f '' S) < ⊤ :=
    hausdorffMeasure_image_lt_top_of_strictDerivAt f S hS hfinite
      (fun z hz => ⟨df z, hderiv z hz⟩)
  let : IsFiniteMeasure ν := ⟨by
    change imageLengthMeasure f S Set.univ < ⊤
    rw [imageLengthMeasure_apply f S hS hf hinj _ MeasurableSet.univ, Set.univ_inter]
    exact hfiniteImage⟩
  have hrn : ν.rnDeriv μ =ᵐ[μ] fun z => (‖df z‖₊ : ℝ≥0∞) := by
    filter_upwards [Besicovitch.ae_tendsto_rnDeriv ν μ, μ.support_mem_ae,
      ae_restrict_mem hS.measurableSet] with z hzlim hzsupport hzS
    exact image_length_ratio_limit f S hS hfinite hf hinj z (df z)
      (hderiv z hzS) (hdf z hzS) hzsupport _ hzlim
  have habs : ν ≪ μ := imageLengthMeasure_absolutelyContinuous f S hS hinj
    (fun z hz => ⟨df z, hderiv z hz⟩)
  have hmeasure : μ.withDensity (fun z => (‖df z‖₊ : ℝ≥0∞)) = ν :=
    (withDensity_congr_ae hrn.symm).trans (Measure.withDensity_rnDeriv_eq ν μ habs)
  exact hmeasure.symm
end EHP
end
section
open Polynomial MeasureTheory Topology Filter
open scoped ENNReal NNReal Topology
end
section
open Polynomial MeasureTheory Topology Filter Metric
open scoped ENNReal NNReal Topology
end
section
open MeasureTheory Filter Set
open scoped Topology ENNReal NNReal
end
section
open MeasureTheory
open scoped ENNReal NNReal
namespace EHP
theorem map_imageLengthMeasure (f : ℂ → ℂ) (S : Set ℂ) (hS : IsCompact S)
    (hf : ContinuousOn f S) (hinj : Set.InjOn f S) (hfm : Measurable f) :
    Measure.map f (imageLengthMeasure f S) = (μH[1] : Measure ℂ).restrict (f '' S) := by
  ext A hA
  rw [Measure.map_apply hfm hA,
    imageLengthMeasure_apply f S hS hf hinj (f ⁻¹' A) (hfm hA),
    Measure.restrict_apply hA]
  congr 1
  ext y
  constructor
  · rintro ⟨x, ⟨hxA, hxS⟩, rfl⟩
    exact ⟨hxA, x, hxS, rfl⟩
  · rintro ⟨hyA, x, hxS, rfl⟩
    exact ⟨x, ⟨hyA, hxS⟩, rfl⟩
theorem weighted_hausdorff_image (f df : ℂ → ℂ) (S : Set ℂ)
    (hS : IsCompact S) (hfinite : μH[1] S < ⊤) (hinj : Set.InjOn f S)
    (hfm : Measurable f) (hdfc : ContinuousOn df S)
    (hderiv : ∀ z ∈ S, HasStrictDerivAt f (df z) z)
    (hdf : ∀ z ∈ S, df z ≠ 0) (g : ℂ → ℝ≥0∞) (hg : Measurable g) :
    ∫⁻ w in f '' S, g w ∂(μH[1] : Measure ℂ) =
      ∫⁻ z in S, (‖df z‖₊ : ℝ≥0∞) * g (f z) ∂(μH[1] : Measure ℂ) := by
  have hf : ContinuousOn f S := fun z hz =>
    (hderiv z hz).hasDerivAt.continuousAt.continuousWithinAt
  rw [← map_imageLengthMeasure f S hS hf hinj hfm, lintegral_map hg hfm,
    imageLengthMeasure_eq_withDensity f df S hS hfinite hinj hderiv hdf]
  have hdmeas : AEMeasurable (fun z => (‖df z‖₊ : ℝ≥0∞))
      ((μH[1] : Measure ℂ).restrict S) := hdfc.enorm.aemeasurable hS.measurableSet
  exact lintegral_withDensity_eq_lintegral_mul₀ hdmeas ((hg.comp hfm).aemeasurable)
end EHP
end
section
open Polynomial MeasureTheory Filter Metric
open scoped ENNReal NNReal Topology
namespace EHP
theorem map_ofReal_restrict (S : Set ℝ) :
    Measure.map Complex.ofReal (volume.restrict S) =
      (μH[1] : Measure ℂ).restrict (Complex.ofReal '' S) := by
  ext A hA
  rw [Measure.map_apply Complex.continuous_ofReal.measurable hA,
    Measure.restrict_apply (Complex.continuous_ofReal.measurable hA),
    Measure.restrict_apply hA, ← hausdorffMeasure_real]
  rw [← Complex.isometry_ofReal.hausdorffMeasure_image (Or.inl (by norm_num))]
  congr 1
  ext z
  constructor
  · rintro ⟨r, ⟨hrA, hrS⟩, rfl⟩
    exact ⟨hrA, r, hrS, rfl⟩
  · rintro ⟨hzA, r, hrS, rfl⟩
    exact ⟨r, ⟨hzA, hrS⟩, rfl⟩
theorem lintegral_circleArc (a b : ℝ)
    (g : ℂ → ℝ≥0∞) (hg : Measurable g) (hwidth : b - a < 2 * Real.pi := by linarith [Real.pi_pos]) :
    ∫⁻ w in ((fun t : ℝ => Complex.exp (t * Complex.I)) '' Set.Icc a b),
      g w ∂(μH[1] : Measure ℂ) =
        ∫⁻ t in Set.Icc a b, g (Complex.exp (t * Complex.I)) := by
  let S : Set ℂ := Complex.ofReal '' Set.Icc a b
  let f : ℂ → ℂ := fun z => Complex.exp (z * Complex.I)
  let df : ℂ → ℂ := fun z => Complex.exp (z * Complex.I) * Complex.I
  have hS : IsCompact S := isCompact_Icc.image Complex.continuous_ofReal
  have hfinite : μH[1] S < ⊤ := by
    rw [Complex.isometry_ofReal.hausdorffMeasure_image (Or.inl (by norm_num))]
    simp [hausdorffMeasure_real, Real.volume_Icc]
  have hderiv : ∀ z, HasStrictDerivAt f (df z) z := by
    intro z
    simpa [f, df, mul_comm] using! ((hasStrictDerivAt_id z).mul_const Complex.I).cexp
  have hnorm : ∀ z ∈ S, (‖df z‖₊ : ℝ≥0∞) = 1 := by
    rintro z ⟨t, ht, rfl⟩
    simp [df, nnnorm_mul, Complex.nnnorm_exp_ofReal_mul_I]
  have hinj : Set.InjOn f S := by
    rintro z ⟨s, hs, rfl⟩ w ⟨t, ht, rfl⟩ heq
    have hdist : |s - t| < 2 * Real.pi := by
      rw [abs_lt]
      constructor <;> linarith [hs.1, hs.2, ht.1, ht.2]
    have heq' : circleMap (0 : ℂ) 1 s = circleMap 0 1 t := by
      simpa [circleMap, f] using heq
    exact congrArg Complex.ofReal (eq_of_circleMap_eq one_ne_zero hdist heq')
  have hfm : Measurable f := by fun_prop
  have hdfc : ContinuousOn df S := by fun_prop
  have h := weighted_hausdorff_image f df S hS hfinite hinj hfm hdfc
    (fun z _ => hderiv z) (fun z _ => by simp [df]) g hg
  have hsimp : ∫⁻ z in S, (‖df z‖₊ : ℝ≥0∞) * g (f z) ∂(μH[1] : Measure ℂ) =
      ∫⁻ z in S, g (f z) ∂(μH[1] : Measure ℂ) := by
    apply setLIntegral_congr_fun hS.measurableSet
    intro z hz
    simp [hnorm z hz]
  rw [hsimp, ← map_ofReal_restrict (Set.Icc a b)] at h
  have hmap : (∫⁻ z : ℂ, g (f z) ∂Measure.map Complex.ofReal
      (volume.restrict (Set.Icc a b))) =
      ∫⁻ t in Set.Icc a b, g (f (t : ℂ)) :=
    lintegral_map (show Measurable (fun z => g (f z)) from hg.comp hfm)
      Complex.continuous_ofReal.measurable
  rw [hmap] at h
  have himage : f '' S = (fun t : ℝ => Complex.exp (t * Complex.I)) '' Set.Icc a b := by
    dsimp only [S]
    rw [Set.image_image]
  rwa [himage] at h
theorem semicircles_inter_subset :
    ((fun t : ℝ => Complex.exp (t * Complex.I)) '' Set.Icc (-Real.pi) 0) ∩
      ((fun t : ℝ => Complex.exp (t * Complex.I)) '' Set.Icc 0 Real.pi) ⊆
        ({1, -1} : Set ℂ) := by
  rintro z ⟨⟨s, hs, rfl⟩, t, ht, heq⟩
  by_cases hdist : |s - t| < 2 * Real.pi
  · have hst : s = t := eq_of_circleMap_eq (c := (0 : ℂ)) (by norm_num : (1 : ℝ) ≠ 0) hdist
      (by simpa [circleMap] using heq.symm)
    have hs0 : s = 0 := by linarith [hs.2, ht.1]
    simp [hs0]
  · have hsπ : s = -Real.pi := by
      rw [abs_of_nonpos (by linarith [hs.2, ht.1])] at hdist
      linarith [hs.1, ht.2]
    simp [hsπ, Complex.exp_neg, Complex.exp_pi_mul_I]
theorem lintegral_unitCircle (g : ℂ → ℝ≥0∞) (hg : Measurable g) :
    ∫⁻ w in sphere (0 : ℂ) 1, g w ∂(μH[1] : Measure ℂ) =
      ∫⁻ t in Set.Icc (-Real.pi) Real.pi, g (Complex.exp (t * Complex.I)) := by
  let : NullSingletonClass (μH[1] : Measure ℂ) :=
    Measure.nullSingletonClass_hausdorff ℂ (by norm_num)
  let c : ℝ → ℂ := fun t => Complex.exp (t * Complex.I)
  have hc : Continuous c := by fun_prop
  have hfull : c '' Set.Icc (-Real.pi) Real.pi = sphere 0 1 := by
    apply Set.Subset.antisymm
    · rintro z ⟨t, ht, rfl⟩
      simp [c]
    · rw [← Complex.image_exp_Ioc_eq_sphere]
      exact Set.image_mono Set.Ioc_subset_Icc_self
  have hsplit : c '' Set.Icc (-Real.pi) Real.pi =
      c '' Set.Icc (-Real.pi) 0 ∪ c '' Set.Icc 0 Real.pi := by
    rw [← Set.image_union, Set.Icc_union_Icc_eq_Icc (by linarith [Real.pi_pos])
      Real.pi_pos.le]
  have hdis : AEDisjoint (μH[1] : Measure ℂ)
      (c '' Set.Icc (-Real.pi) 0) (c '' Set.Icc 0 Real.pi) :=
    measure_mono_null semicircles_inter_subset (Set.toFinite ({1, -1} : Set ℂ) |>.measure_zero _)
  rw [← hfull, hsplit, Measure.restrict_union₀ hdis
    (isCompact_Icc.image hc).measurableSet.nullMeasurableSet, lintegral_add_measure]
  rw [lintegral_circleArc _ _ g hg,
    lintegral_circleArc _ _ g hg]
  have hdisR : AEDisjoint (volume : Measure ℝ)
      (Set.Icc (-Real.pi) 0) (Set.Icc 0 Real.pi) := by
    apply measure_mono_null (t := {0})
    · intro x hx
      exact Set.mem_singleton_iff.mpr (le_antisymm hx.1.2 hx.2.1)
    · exact measure_singleton 0
  rw [← lintegral_add_measure, ← Measure.restrict_union₀ hdisR
    measurableSet_Icc.nullMeasurableSet,
    Set.Icc_union_Icc_eq_Icc (by linarith [Real.pi_pos]) Real.pi_pos.le]
end EHP
end

section
open MeasureTheory Metric Set Complex
open scoped ENNReal NNReal
namespace EHP
theorem lintegral_unitCircle_Ioc (g : ℂ → ℝ≥0∞) (hg : Measurable g) :
    ∫⁻ ξ in sphere (0 : ℂ) 1, g ξ ∂(μH[1] : Measure ℂ) =
      ∫⁻ θ in Ioc (0 : ℝ) (2 * Real.pi), g (circleMap 0 1 θ) := by
  letI : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩
  rw [lintegral_unitCircle g hg, ← Measure.restrict_congr_set Ioc_ae_eq_Icc]
  let G : Real.Angle → ℝ≥0∞ := fun θ => g (θ.toCircle : ℂ)
  have H₀ := AddCircle.lintegral_preimage (2 * Real.pi) 0 G
  have Hπ := AddCircle.lintegral_preimage (2 * Real.pi) (-Real.pi) G
  have H := Hπ.trans H₀.symm
  simpa only [G, Real.Angle.toCircle_coe, Circle.coe_exp, circleMap, zero_add,
    Complex.ofReal_one, one_mul, show -Real.pi + 2 * Real.pi = Real.pi by ring] using! H
def unitCircleProbability : Measure ℂ :=
  (ENNReal.ofReal (2 * Real.pi))⁻¹ • (μH[1] : Measure ℂ).restrict (sphere (0 : ℂ) 1)
theorem unitCircle_measure : μH[1] (sphere (0 : ℂ) 1) = ENNReal.ofReal (2 * Real.pi) := by
  have H := lintegral_unitCircle_Ioc (fun _ => (1 : ℝ≥0∞)) measurable_const
  simpa only [setLIntegral_const, one_mul, Real.volume_Ioc, sub_zero] using H
instance unitCircleProbability_isProbabilityMeasure : IsProbabilityMeasure unitCircleProbability := by
  constructor
  rw [unitCircleProbability, Measure.smul_apply, Measure.restrict_apply_univ, smul_eq_mul,
    unitCircle_measure, ENNReal.inv_mul_cancel
      (ne_of_gt (ENNReal.ofReal_pos.mpr Real.two_pi_pos)) ENNReal.ofReal_ne_top]
theorem map_circleMap_angular_volume :
    Measure.map (circleMap (0 : ℂ) 1) (volume.restrict (Ioc (0 : ℝ) (2 * Real.pi))) =
      (μH[1] : Measure ℂ).restrict (sphere (0 : ℂ) 1) := by
  apply Measure.ext_of_lintegral
  intro g hg
  rw [lintegral_map hg (continuous_circleMap 0 1).measurable]
  exact (lintegral_unitCircle_Ioc g hg).symm
end EHP
end

section
open MeasureTheory Complex Metric Set Filter
open scoped ENNReal Topology
namespace EHP
instance unitCircleProbability_nullSingletonClass : NullSingletonClass unitCircleProbability := by
  letI : NullSingletonClass (μH[1] : Measure ℂ) :=
    Measure.nullSingletonClass_hausdorff ℂ (by norm_num)
  unfold unitCircleProbability
  constructor
  intro z
  simp only [Measure.smul_apply, measure_singleton, smul_zero]
theorem integral_unitCircleProbability_eq_circleAverage (g : ℂ → ℝ) (hg : Measurable g) :
    (∫ ξ, g ξ ∂unitCircleProbability) = Real.circleAverage g 0 1 := by
  rw [unitCircleProbability, integral_smul_measure, ← map_circleMap_angular_volume,
    integral_map (continuous_circleMap 0 1).measurable.aemeasurable hg.aestronglyMeasurable]
  simp only [Real.circleAverage, ENNReal.toReal_inv,
    ENNReal.toReal_ofReal Real.two_pi_pos.le, smul_eq_mul,
    intervalIntegral.integral_of_le Real.two_pi_pos.le]
theorem integrable_unitCircleProbability_of_circleIntegrable (g : ℂ → ℝ)
    (hg : Measurable g) (hi : CircleIntegrable g 0 1) :
    Integrable g unitCircleProbability := by
  unfold unitCircleProbability
  apply Integrable.smul_measure
  · rw [← map_circleMap_angular_volume]
    apply (integrable_map_measure hg.aestronglyMeasurable
      (continuous_circleMap 0 1).measurable.aemeasurable).mpr
    exact hi.1
  · exact ENNReal.inv_ne_top.mpr (ne_of_gt (ENNReal.ofReal_pos.mpr Real.two_pi_pos))
theorem unit_mobius_denominator_norm (v ξ : ℂ) (hv : ‖v‖ = 1) :
    ‖1 - ξ * v‖ = ‖ξ - v⁻¹‖ := by
  have hv0 : v ≠ 0 := norm_pos_iff.mp (by rw [hv]; norm_num)
  have he : (ξ - v⁻¹) * v = -(1 - ξ * v) := by
    rw [sub_mul, inv_mul_cancel₀ hv0]
    ring
  calc
    _ = ‖(ξ - v⁻¹) * v‖ := by rw [he, norm_neg]
    _ = _ := by rw [norm_mul, hv, mul_one]
end EHP
end

section
open Complex Metric Set MeasureTheory Filter
open scoped Real Topology BigOperators
namespace EHP
def circleFourierCoeff (f : ℂ → ℂ) (r : ℝ) (k : ℤ) : ℂ :=
  fourierCoeffOn (mul_pos (by norm_num : (0 : ℝ) < 2) Real.pi_pos)
    (fun θ => f (circleMap 0 r θ)) k
theorem circle_parseval (f : ℂ → ℂ) (r : ℝ)
    (hf : ContinuousOn f (sphere (0 : ℂ) |r|)) :
    HasSum (fun k : ℤ => ‖circleFourierCoeff f r k‖ ^ 2)
      (Real.circleAverage (fun z => ‖f z‖ ^ 2) 0 r) := by
  have hc : Continuous (fun θ => f (circleMap 0 r θ)) :=
    hf.comp_continuous (continuous_circleMap 0 r) (circleMap_mem_sphere' 0 r)
  obtain ⟨B, hB⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 2 * Real.pi)).exists_bound_of_continuousOn
    hc.continuousOn
  have hlp : MemLp (fun θ => f (circleMap 0 r θ)) 2
      (volume.restrict (Ioc 0 (2 * Real.pi))) := by
    apply MemLp.of_bound hc.aestronglyMeasurable B
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with θ hθ
    exact hB θ ⟨hθ.1.le, hθ.2⟩
  simpa only [circleFourierCoeff, Real.circleAverage, sub_zero]
    using hasSum_sq_fourierCoeffOn (mul_pos (by norm_num : (0 : ℝ) < 2) Real.pi_pos) hlp
theorem fourier_two_pi_one (θ : ℝ) :
    fourier 1 (θ : AddCircle (2 * Real.pi)) = Complex.exp (θ * I) := by
  rw [fourier_coe_apply]
  congr 1
  push_cast
  field_simp
  <;> ring
theorem fourier_two_pi_nat (k : ℕ) (θ : ℝ) :
    fourier (k : ℤ) (θ : AddCircle (2 * Real.pi)) = Complex.exp (θ * I) ^ k := by
  induction k with
  | zero => simp [fourier_zero]
  | succ k hk =>
      rw [Nat.cast_add, Nat.cast_one, fourier_add, hk, fourier_two_pi_one, pow_succ]
theorem circleFourierCoeff_nonneg_formula (f : ℂ → ℂ) (r : ℝ) (hr : r ≠ 0) (k : ℕ) :
    circleFourierCoeff f r k = (r : ℂ) ^ k *
      Real.circleAverage (fun z => f z / z ^ k) 0 r := by
  have hphase (θ : ℝ) :
      fourier (-(k : ℤ)) (θ : AddCircle (2 * Real.pi)) =
        (r : ℂ) ^ k / (circleMap 0 r θ) ^ k := by
    rw [fourier_neg, fourier_two_pi_nat, map_pow, ← Complex.exp_conj]
    simp only [map_mul, conj_ofReal, conj_I, circleMap, zero_add, smul_eq_mul]
    rw [mul_pow, mul_neg, Complex.exp_neg, inv_pow]
    field_simp [hr]
  calc
    circleFourierCoeff f r k =
        Real.circleAverage (fun z => ((r : ℂ) ^ k / z ^ k) * f z) 0 r := by
      rw [circleFourierCoeff, fourierCoeffOn_eq_integral, Real.circleAverage]
      simp only [sub_zero, one_div, smul_eq_mul]
      congr 1
      apply intervalIntegral.integral_congr
      intro θ _
      simpa only [fourier_coe_apply, sub_zero] using!
        congrArg (fun u : ℂ => u * f (circleMap 0 r θ)) (hphase θ)
    _ = (r : ℂ) ^ k * Real.circleAverage (fun z => f z / z ^ k) 0 r := by
      rw [← smul_eq_mul, ← Real.circleAverage_fun_smul]
      apply Real.circleAverage_congr_sphere
      intro z _
      simp only [smul_eq_mul]
      ring
theorem circle_cauchy_coefficient (f : ℂ → ℂ) (r : ℝ) (hr : 0 < r)
    (hf : AnalyticOnNhd ℂ f (closedBall (0 : ℂ) r)) (k : ℕ) :
    Real.circleAverage (fun z => f z / z ^ k) 0 r =
      iteratedDeriv k f 0 / (k.factorial : ℂ) := by
  rw [Real.circleAverage_eq_circleIntegral hr.ne']
  have he : (∮ z in C(0, r), (z - 0)⁻¹ • (f z / z ^ k)) =
      ∮ z in C(0, r), (1 / (z - 0) ^ (k + 1)) • f z := by
    apply circleIntegral.integral_congr hr.le
    intro z hz
    have hz0 : z ≠ 0 := ne_of_mem_sphere hz hr.ne'
    simp only [sub_zero, smul_eq_mul, pow_succ]
    field_simp
  rw [he, hf.differentiableOn.circleIntegral_one_div_sub_center_pow_smul hr k]
  simp only [smul_eq_mul]
  field_simp
theorem circleFourierCoeff_eq_taylor (f : ℂ → ℂ) (r : ℝ) (hr : 0 < r)
    (hf : AnalyticOnNhd ℂ f (closedBall (0 : ℂ) r)) (k : ℕ) :
    circleFourierCoeff f r k = (r : ℂ) ^ k * (iteratedDeriv k f 0 / (k.factorial : ℂ)) := by
  rw [circleFourierCoeff_nonneg_formula f r hr.ne', circle_cauchy_coefficient f r hr hf]
theorem circleFourierCoeff_negative_formula (f : ℂ → ℂ) (r : ℝ) (hr : r ≠ 0) (k : ℕ) :
    circleFourierCoeff f r (-(k : ℤ)) = ((r : ℂ) ^ k)⁻¹ *
      Real.circleAverage (fun z => z ^ k * f z) 0 r := by
  have hphase (θ : ℝ) :
      fourier (k : ℤ) (θ : AddCircle (2 * Real.pi)) =
        ((r : ℂ) ^ k)⁻¹ * (circleMap 0 r θ) ^ k := by
    rw [fourier_two_pi_nat]
    simp only [circleMap, zero_add, mul_pow]
    field_simp [hr]
  calc
    circleFourierCoeff f r (-(k : ℤ)) =
        Real.circleAverage (fun z => (((r : ℂ) ^ k)⁻¹ * z ^ k) * f z) 0 r := by
      rw [circleFourierCoeff, fourierCoeffOn_eq_integral, Real.circleAverage]
      simp only [sub_zero, one_div, smul_eq_mul, neg_neg]
      congr 1
      apply intervalIntegral.integral_congr
      intro θ _
      simpa only [fourier_coe_apply, sub_zero] using!
        congrArg (fun u : ℂ => u * f (circleMap 0 r θ)) (hphase θ)
    _ = ((r : ℂ) ^ k)⁻¹ * Real.circleAverage (fun z => z ^ k * f z) 0 r := by
      rw [← smul_eq_mul, ← Real.circleAverage_fun_smul]
      apply Real.circleAverage_congr_sphere
      intro z _
      simp only [smul_eq_mul]
      ring
theorem circleFourierCoeff_negative_eq_zero (f : ℂ → ℂ) (r : ℝ) (hr : 0 < r)
    (hf : AnalyticOnNhd ℂ f (closedBall (0 : ℂ) r)) (k : ℕ) (hk : 0 < k) :
    circleFourierCoeff f r (-(k : ℤ)) = 0 := by
  rw [circleFourierCoeff_negative_formula f r hr.ne']
  have hpoly : AnalyticOnNhd ℂ (fun z => z ^ k * f z) (closedBall (0 : ℂ) r) :=
    (analyticOnNhd_id.pow k).mul hf
  have H : Real.circleAverage (fun z => z ^ k * f z) 0 r = 0 := by
    have H := circleAverage_of_differentiable_on_off_countable
      (f := fun z => z ^ k * f z) (c := (0 : ℂ)) (R := r)
      (s := (∅ : Set ℂ)) countable_empty
      (by simpa only [abs_of_pos hr] using hpoly.continuousOn)
      (by intro z hz; exact (hpoly z (ball_subset_closedBall (by simpa only [abs_of_pos hr] using hz.1))).differentiableAt)
    simpa only [zero_pow hk.ne', zero_mul] using H
  rw [H, mul_zero]
theorem analytic_circle_parseval (f : ℂ → ℂ) (r : ℝ) (hr : 0 < r)
    (hf : AnalyticOnNhd ℂ f (closedBall (0 : ℂ) r)) :
    HasSum (fun k : ℕ => ‖iteratedDeriv k f 0 / (k.factorial : ℂ)‖ ^ 2 * r ^ (2 * k))
      (Real.circleAverage (fun z => ‖f z‖ ^ 2) 0 r) := by
  have H := (circle_parseval f r (by
    rw [abs_of_pos hr]
    exact hf.continuousOn.mono sphere_subset_closedBall)).nat_add_neg_add_one
  apply H.congr
  intro S
  apply Finset.sum_congr rfl
  intro k _
  dsimp only
  rw [show -((k : ℤ) + 1) = -((k + 1 : ℕ) : ℤ) by norm_cast,
    circleFourierCoeff_negative_eq_zero f r hr hf (k + 1) (by omega),
    norm_zero, zero_pow (by norm_num : (2 : ℕ) ≠ 0), add_zero,
    circleFourierCoeff_eq_taylor f r hr hf, norm_mul, norm_pow,
    Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr, mul_pow]
  rw [← pow_mul]
  ring
end EHP
end

open Complex Metric Set Filter MeasureTheory
open scoped ENNReal Topology

namespace EHP

/-- Keep the constant and the first Taylor coefficient in the mean square on
the unit circle. -/
theorem first_two_taylor_coefficients_le_circle_mean (f : ℂ → ℂ)
    (hf : AnalyticOnNhd ℂ f (closedBall (0:ℂ) 1)) :
    ‖f 0‖^2 + ‖deriv f 0‖^2 ≤ Real.circleAverage (fun z => ‖f z‖^2) 0 1 := by
  have h := analytic_circle_parseval f 1 zero_lt_one hf
  have hl := h.summable.sum_le_tsum (Finset.range 2) (fun i _ => by positivity)
  rw [h.tsum_eq] at hl
  simpa [Finset.sum_range_succ,iteratedDeriv_one] using hl

/-- The value at z is the factor by which a pair of critical values changes
its separation to the power x under the target Möbius map. -/
def mobiusPairKernel (v₁ v₂ : ℂ) (x : ℝ) (z : ℂ) : ℝ :=
  (‖1-z*v₁‖ * ‖1-z*v₂‖)^(-x)

private theorem radial_pair_first_coefficient (v₁ v₂ : ℂ) (hu₁ : ‖v₁‖=1)
    (hu₂ : ‖v₂‖=1) (x r : ℝ) (hr : 0<r) (hr1 : r<1) :
    ENNReal.ofReal (1+r^2*x^2*(1-(‖v₁-v₂‖/2)^2)) ≤
      ∫⁻ z : ℂ, ENNReal.ofReal (mobiusPairKernel v₁ v₂ x ((r:ℂ)*z)) ∂unitCircleProbability := by
  let g (v z : ℂ) := (1-z*((r:ℂ)*v))^((-x/2:ℝ):ℂ)
  let f : ℂ → ℂ := fun z => g v₁ z * g v₂ z
  have hg (v : ℂ) (hv : ‖v‖=1) : AnalyticOnNhd ℂ (g v) (closedBall 0 1) := by
    apply AnalyticOnNhd.cpow (analyticOnNhd_const.sub (analyticOnNhd_id.mul analyticOnNhd_const))
      analyticOnNhd_const
    intro z hz
    have hz' : ‖z‖ ≤ 1 := by simpa [mem_closedBall] using hz
    apply Complex.mem_slitPlane_iff.mpr
    left
    have h := Complex.re_le_norm (z*((r:ℂ)*v))
    rw [norm_mul,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hr,hv,mul_one] at h
    change 0 < (1-z*((r:ℂ)*v)).re
    simp only [sub_re, one_re]
    linarith only [h,mul_le_mul_of_nonneg_right hz' hr.le,hr1]
  have hfa : AnalyticOnNhd ℂ f (closedBall 0 1) := (hg v₁ hu₁).mul (hg v₂ hu₂)
  have hg0 (v : ℂ) : g v 0 = 1 := by simp [g]
  have hgd (v : ℂ) : HasDerivAt (g v) (((x/2:ℝ):ℂ)*((r:ℂ)*v)) 0 := by
    have hbase := (hasDerivAt_const (0:ℂ) (1:ℂ)).sub ((hasDerivAt_id (0:ℂ)).mul_const ((r:ℂ)*v))
    have h := hbase.cpow_const (c:=((-x/2:ℝ):ℂ)) (by simp)
    convert h using 1 <;> simp [g] <;> push_cast <;> ring
  have hd : deriv f 0=((r*x/2:ℝ):ℂ)*(v₁+v₂) := by
    have h := ((hgd v₁).mul (hgd v₂)).deriv
    change deriv (g v₁ * g v₂) 0 = _
    rw [h,hg0,hg0]; push_cast; ring
  have hp := parallelogram_law_with_norm ℝ v₁ v₂
  rw [hu₁,hu₂] at hp
  have hnorm : ‖deriv f 0‖^2 = r^2*x^2*(1-(‖v₁-v₂‖/2)^2) := by
    rw [hd,norm_mul,Complex.norm_real,Real.norm_eq_abs,mul_pow,sq_abs]
    linear_combination (r*x/2)^2 * hp
  have hf0 : f 0=1 := by simp [f,hg0]
  have hlow := first_two_taylor_coefficients_le_circle_mean f hfa
  rw [hf0,norm_one,one_pow,hnorm] at hlow
  let K := fun z : ℂ => mobiusPairKernel v₁ v₂ x ((r:ℂ)*z)
  have hid (z : ℂ) : ‖f z‖^2 = K z := by
    simp only [f,g,K,mobiusPairKernel,norm_mul,Complex.norm_cpow_real,
      show ∀ v : ℂ, z*((r:ℂ)*v)=(r:ℂ)*z*v from fun v => by ring]
    rw [← Real.mul_rpow (norm_nonneg _) (norm_nonneg _), ←Real.rpow_natCast _ 2,
      ←Real.rpow_mul (mul_nonneg (norm_nonneg _) (norm_nonneg _))]
    congr 1; ring
  have hm : Measurable K := by dsimp [K,mobiusPairKernel]; fun_prop
  have hi : Integrable K unitCircleProbability := by
    apply integrable_unitCircleProbability_of_circleIntegrable K hm
    apply ContinuousOn.circleIntegrable zero_le_one
    have hcont := (hfa.continuousOn.mono sphere_subset_closedBall).norm.pow 2
    exact hcont.congr (fun z _ => (hid z).symm)
  rw [← ofReal_integral_eq_lintegral_ofReal hi (Eventually.of_forall (fun z =>
    Real.rpow_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _)) _)),
    integral_unitCircleProbability_eq_circleAverage K hm]
  apply ENNReal.ofReal_le_ofReal
  simpa only [hid] using hlow

private theorem radial_unit_chord_lower (u : ℂ) (hu : ‖u‖=1) (r : ℝ) (hr : 0 ≤ r) :
    Real.sqrt r * ‖1-u‖ ≤ ‖1-(r:ℂ)*u‖ := by
  apply (sq_le_sq₀ (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _)) (norm_nonneg _)).mp
  rw [mul_pow,Real.sq_sqrt hr,← Complex.real_smul,norm_sub_sq_real,norm_sub_sq_real,
    real_inner_smul_right,norm_smul,Real.norm_eq_abs,abs_of_nonneg hr,hu,norm_one]
  nlinarith only [sq_nonneg (1-r)]

/-- Radial dilation of the analytic kernel controls its boundary integral.
Only the two poles have to be removed, even when the boundary integral is infinite. -/
theorem mobius_pair_radial_lintegral_le (v₁ v₂ : ℂ) (hu₁ : ‖v₁‖=1)
    (hu₂ : ‖v₂‖=1) (x : ℝ) (hx : 0≤x) (r : ℝ) (hr : 0<r) :
    ENNReal.ofReal (r^x) *
        (∫⁻ z : ℂ, ENNReal.ofReal (mobiusPairKernel v₁ v₂ x ((r:ℂ)*z)) ∂unitCircleProbability) ≤
      ∫⁻ z : ℂ, ENNReal.ofReal (mobiusPairKernel v₁ v₂ x z) ∂unitCircleProbability := by
  have hunit : ∀ᵐ z ∂unitCircleProbability, ‖z‖=1 := by
    apply Measure.ae_smul_measure
    filter_upwards [ae_restrict_mem (isClosed_sphere (x:=(0:ℂ)) (ε:=1)).measurableSet] with z hz
    simpa only [mem_sphere,dist_zero_right] using hz
  have hm : Measurable (fun z : ℂ => ENNReal.ofReal (mobiusPairKernel v₁ v₂ x ((r:ℂ)*z))) := by
    dsimp [mobiusPairKernel]; fun_prop
  rw [←lintegral_const_mul _ hm]
  apply lintegral_mono_ae
  filter_upwards [hunit,unitCircleProbability.ae_ne v₁⁻¹,unitCircleProbability.ae_ne v₂⁻¹]
    with z hz hp₁ hp₂
  have hpos (v : ℂ) (hv : ‖v‖=1) (hne : z≠v⁻¹) : 0<‖1-z*v‖ := by
    rw [unit_mobius_denominator_norm v z hv]
    exact norm_pos_iff.mpr (sub_ne_zero.mpr hne)
  have hden := mul_pos (hpos v₁ hu₁ hp₁) (hpos v₂ hu₂ hp₂)
  have hfact (v : ℂ) (h : ‖v‖=1) := radial_unit_chord_lower (z*v) (by rw [norm_mul,hz,h,one_mul]) r hr.le
  have hpair := mul_le_mul (hfact v₁ hu₁) (hfact v₂ hu₂) (by positivity) (norm_nonneg _)
  rw [show Real.sqrt r*‖1-z*v₁‖*(Real.sqrt r*‖1-z*v₂‖) =
        (Real.sqrt r)^2*(‖1-z*v₁‖*‖1-z*v₂‖) by ring, Real.sq_sqrt hr.le] at hpair
  have hpow := Real.rpow_le_rpow_of_nonpos (mul_pos hr hden) hpair (neg_nonpos.mpr hx)
  rw [Real.mul_rpow hr.le hden.le,Real.rpow_neg hr.le] at hpow
  rw [←ENNReal.ofReal_mul (Real.rpow_nonneg hr.le _)]
  apply ENNReal.ofReal_le_ofReal
  unfold mobiusPairKernel
  simp only [mul_assoc]
  calc
    _ ≤ _ := mul_le_mul_of_nonneg_left hpow (Real.rpow_nonneg hr.le _)
    _ = _ := by rw [←mul_assoc,mul_inv_cancel₀ (Real.rpow_pos_of_pos hr x).ne',one_mul]

/-- The mean magnification on the unit circle retains the first coefficient.
Both poles have measure zero. The comparison with interior radii also
applies when the boundary integral is infinite. -/
theorem mobius_pair_mean_first_coefficient (v₁ v₂ : ℂ) (hu₁ : ‖v₁‖=1)
    (hu₂ : ‖v₂‖=1) (x : ℝ) (hx : 0 ≤ x) :
    ENNReal.ofReal (1+x^2*(1-(‖v₁-v₂‖/2)^2)) ≤
      ∫⁻ z : ℂ, ENNReal.ofReal (mobiusPairKernel v₁ v₂ x z) ∂unitCircleProbability := by
  let B := ∫⁻ z : ℂ, ENNReal.ofReal (mobiusPairKernel v₁ v₂ x z) ∂unitCircleProbability
  let c := x^2*(1-(‖v₁-v₂‖/2)^2)
  have hrad (r : ℝ) (hr : 0<r) (hr1 : r<1) :
      ENNReal.ofReal (r^x*(1+r^2*c)) ≤ B := by
    have hlow := radial_pair_first_coefficient v₁ v₂ hu₁ hu₂ x r hr hr1
    rw [ENNReal.ofReal_mul (Real.rpow_nonneg hr.le _)]
    have hc : 1+r^2*c=1+r^2*x^2*(1-(‖v₁-v₂‖/2)^2) := by dsimp [c]; ring
    rw [hc]
    exact (mul_le_mul' (le_refl (ENNReal.ofReal (r^x))) hlow).trans
      (mobius_pair_radial_lintegral_le v₁ v₂ hu₁ hu₂ x hx r hr)
  have hlim : Tendsto (fun r : ℝ => ENNReal.ofReal (r^x*(1+r^2*c))) (𝓝[<] 1)
      (𝓝 (ENNReal.ofReal (1+c))) := by
    have hcont : ContinuousAt (fun r : ℝ => r^x*(1+r^2*c)) 1 :=
      (Real.continuousAt_rpow_const 1 x (Or.inl one_ne_zero)).mul
        (continuousAt_const.add ((continuousAt_id.pow 2).mul continuousAt_const))
    simpa only [Function.comp_def,Real.one_rpow,one_pow,one_mul] using
      ((ENNReal.continuous_ofReal.continuousAt.comp hcont).tendsto.mono_left nhdsWithin_le_nhds)
  apply le_of_tendsto hlim
  filter_upwards [Ioo_mem_nhdsLT (a:=0) (b:=1) zero_lt_one] with r hr
  exact hrad r hr.1 hr.2

end EHP
end

theorem OMA.solution : OMA.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H4_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R1.H4 := by
  intro a b ha hb t ht
  exact EHP.mobius_pair_mean_first_coefficient a b ha hb t ht
