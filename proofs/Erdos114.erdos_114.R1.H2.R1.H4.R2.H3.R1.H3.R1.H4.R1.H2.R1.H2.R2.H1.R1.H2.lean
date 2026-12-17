import OMAReductions.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H3_R1_H3_R1_H4_R1_H2_R1_H2_R2_H1_R1
import Mathlib

/-! Crofton area estimate for disjoint nonsplit angular rectangles. -/
-- ===== EHP.Definitions =====

/-!
# The geometric statement of the EHP conjecture

Length is one-dimensional Hausdorff measure in the ordinary Euclidean
metric on `ℂ`. It is kept in `ℝ≥0∞`, so infinite length is never silently
converted to zero. The finiteness obligation is recorded explicitly.
-/

section

noncomputable section

open Polynomial
open scoped MeasureTheory ENNReal

namespace EHP

/-- The polynomial lemniscate, as a set without traversal multiplicities. -/
def lemniscate (p : ℂ[X]) : Set ℂ := {z | ‖p.eval z‖ = 1}

/-- The model of degree `n` appearing in the manuscript. -/
def model (n : ℕ) : ℂ[X] := X ^ n - 1

/-- The proposed equality family, with its unit constant written explicitly. -/
def extremalPolynomial (n : ℕ) (z₀ v : ℂ) : ℂ[X] := (X - C z₀) ^ n - C v

@[simp] theorem mem_lemniscate (p : ℂ[X]) (z : ℂ) :
    z ∈ lemniscate p ↔ ‖p.eval z‖ = 1 := Iff.rfl

@[simp] theorem model_eval (n : ℕ) (z : ℂ) :
    (model n).eval z = z ^ n - 1 := by simp [model]

@[simp] theorem extremalPolynomial_eval (n : ℕ) (z₀ v z : ℂ) :
    (extremalPolynomial n z₀ v).eval z = (z - z₀) ^ n - v := by
  simp [extremalPolynomial]

end EHP
end
end

-- ===== EHP.RealSlices =====

section

noncomputable section

open Polynomial
open MeasureTheory

namespace EHP

/-- Taking imaginary parts coefficient by coefficient is real linear,
not a ring homomorphism. -/
def imaginaryPart (p : ℂ[X]) : ℝ[X] :=
  Polynomial.ofFinsupp ⟨p.toFinsupp.coeff.mapRange Complex.im (by simp)⟩

@[simp] theorem imaginaryPart_coeff (p : ℂ[X]) (j : ℕ) :
    (imaginaryPart p).coeff j = (p.coeff j).im := rfl

/-- Distinct intersection parameters, with tangencies counted only once. -/
def sliceIntersectionParameters (p : ℂ[X]) (u : ℂ) (h : ℝ) : Set ℝ :=
  {x | (p.eval (u * ((x : ℂ) + (h : ℂ) * Complex.I))).im = 0}

end EHP
end
end

-- ===== EHP.CriticalValues =====

section

noncomputable section

open Polynomial

namespace EHP

end EHP
end
end

-- ===== EHP.RegularFibers =====

section

noncomputable section

open Polynomial

namespace EHP

end EHP
end
end

-- ===== EHP.Symmetries =====

section

noncomputable section

open Polynomial
open scoped MeasureTheory

namespace EHP

end EHP
end
end

-- ===== EHP.BasicGeometry =====

section

noncomputable section

open Polynomial MeasureTheory
open scoped ENNReal

namespace EHP

end EHP
end
end

-- ===== EHP.RegularLength =====

section

noncomputable section

open Polynomial MeasureTheory Filter
open scoped ENNReal Topology

namespace EHP

end EHP
end
end

-- ===== EHP.RegularCovering =====

section

noncomputable section

open Polynomial Topology Filter
open scoped Topology

namespace EHP

end EHP
end
end

-- ===== EHP.LocalPower =====

section

noncomputable section

open Polynomial

namespace EHP

end EHP
end
end

-- ===== EHP.PowerCurves =====

section

noncomputable section

open Polynomial MeasureTheory Filter
open scoped ENNReal Topology

namespace EHP

end EHP
end
end

-- ===== EHP.LengthFiniteness =====

section

noncomputable section

open Polynomial MeasureTheory Filter
open scoped ENNReal Topology

namespace EHP

end EHP
end
end

-- ===== EHP.HausdorffDistortion =====

section

noncomputable section

open Polynomial MeasureTheory Filter
open scoped ENNReal NNReal Topology

namespace EHP

end EHP
end
end

-- ===== EHP.ImageLengthMeasure =====

section

noncomputable section

open MeasureTheory Filter
open scoped ENNReal NNReal Topology

namespace EHP

end EHP
end
end

-- ===== EHP.ConformalLength =====

section

noncomputable section

open Polynomial MeasureTheory Filter Metric
open scoped ENNReal NNReal Topology

namespace EHP

end EHP
end
end

-- ===== EHP.InverseLength =====

section

noncomputable section

open Polynomial MeasureTheory Topology Filter
open scoped ENNReal NNReal Topology

namespace EHP

end EHP
end
end

-- ===== EHP.InverseLengthGlobal =====

section

noncomputable section

open Polynomial MeasureTheory Topology Filter Metric
open scoped ENNReal NNReal Topology

namespace EHP

end EHP
end
end

-- ===== EHP.RealMultiplicity =====

section

noncomputable section

open MeasureTheory Filter Set
open scoped Topology ENNReal NNReal

namespace EHP

end EHP
end
end

-- ===== EHP.CircleLength =====

section

noncomputable section

open MeasureTheory Filter Metric
open scoped ENNReal NNReal Topology

namespace EHP

end EHP
end
end

-- ===== EHP.WeightedConformalLength =====

section

noncomputable section

open MeasureTheory
open scoped ENNReal NNReal

namespace EHP

end EHP
end
end

-- ===== EHP.CircleIntegral =====

section

noncomputable section

open Polynomial MeasureTheory Filter Metric
open scoped ENNReal NNReal Topology

namespace EHP

end EHP
end
end

-- ===== EHP.ProjectionAverage =====

section

noncomputable section

open MeasureTheory Filter
open scoped Topology ENNReal NNReal

namespace EHP

end EHP
end
end

-- ===== EHP.Normalization =====

section

noncomputable section

open Polynomial

namespace EHP

end EHP
end
end

-- ===== EHP.ExteriorCoordinate =====

section

noncomputable section

open Polynomial Filter
open scoped Topology

namespace EHP

end EHP
end
end

-- ===== EHP.ExteriorGerm =====

section

noncomputable section

open Polynomial Filter Metric Asymptotics
open scoped Topology

namespace EHP

end EHP
end
end

-- ===== EHP.PowerLine =====

section

noncomputable section

open Polynomial MeasureTheory Metric
open scoped ENNReal NNReal

namespace EHP

end EHP
end
end

-- ===== EHP.ExteriorSheets =====

section

noncomputable section

open Polynomial Filter Metric
open scoped Topology

namespace EHP

end EHP
end
end

-- ===== EHP.RayLength =====

section

noncomputable section

open Polynomial MeasureTheory Filter Metric Asymptotics
open scoped Topology ENNReal NNReal

namespace EHP

end EHP
end
end

-- ===== EHP.CroftonArc =====

section

noncomputable section

open MeasureTheory Filter
open scoped Topology ENNReal NNReal

namespace EHP

def normalProjection (θ : ℝ) (z : ℂ) : ℝ :=
  (Complex.exp (-(θ : ℂ) * Complex.I) * z).im

def curveIntersectionCount (S : Set ℂ) (θ h : ℝ) : ℝ≥0∞ :=
  ({z : ℂ | z ∈ S ∧ normalProjection θ z = h}.encard : ℝ≥0∞)

end EHP
end
end

-- ===== EHP.CroftonPieces =====

section

noncomputable section

open MeasureTheory Filter
open scoped Topology ENNReal NNReal

namespace EHP

end EHP
end
end

-- ===== EHP.CroftonUnion =====

section

noncomputable section

open MeasureTheory Filter
open scoped Topology ENNReal NNReal

namespace EHP

end EHP
end
end

-- ===== EHP.AnalyticArcCover =====

section

noncomputable section

open MeasureTheory Filter
open scoped Topology ENNReal NNReal

namespace EHP

/-- A compact injective arc given by a holomorphic coordinate. -/
structure AnalyticArc where
  map : ℂ → ℂ
  left : ℝ
  right : ℝ
  injective : Set.InjOn map (Complex.ofReal '' Set.Icc left right)
  analytic : ∀ z ∈ Complex.ofReal '' Set.Icc left right, AnalyticAt ℂ map z
  derivative_ne_zero : ∀ z ∈ Complex.ofReal '' Set.Icc left right, deriv map z ≠ 0

end EHP
end
end

-- ===== EHP.PolynomialLineCharts =====

section

noncomputable section

open Polynomial MeasureTheory Filter Metric Topology
open scoped Topology ENNReal NNReal

namespace EHP

end EHP
end
end

-- ===== EHP.EndIntegrals =====

section

noncomputable section

open MeasureTheory Filter Metric Asymptotics
open scoped Topology ENNReal NNReal

namespace EHP

end EHP
end
end

-- ===== EHP.LineLength =====

section

noncomputable section

open Polynomial MeasureTheory Filter Metric
open scoped ENNReal NNReal Topology

namespace EHP

end EHP
end
end

-- ===== EHP.LineEnds =====

section

noncomputable section

open Polynomial MeasureTheory Filter Metric
open scoped Topology ENNReal NNReal

namespace EHP

end EHP
end
end

-- ===== EHP.EndLengths =====

section

noncomputable section

open Polynomial MeasureTheory Filter Metric
open scoped Topology ENNReal NNReal

namespace EHP

end EHP
end
end

-- ===== EHP.DeficitLimit =====

section

noncomputable section

open Polynomial MeasureTheory Filter Metric Asymptotics
open scoped Topology ENNReal NNReal

namespace EHP

end EHP
end
end

-- ===== EHP.PolynomialCrofton =====

section

noncomputable section

open Polynomial MeasureTheory Filter Metric Topology
open scoped Topology ENNReal NNReal

namespace EHP

end EHP
end
end

-- ===== EHP.ProjectionBounds =====

section

noncomputable section

open Polynomial MeasureTheory Filter Metric Topology
open scoped Topology ENNReal NNReal

namespace EHP

end EHP
end
end

-- ===== EHP.IntersectionBounds =====

section

noncomputable section

open Polynomial MeasureTheory Filter
open scoped Topology ENNReal NNReal

namespace EHP

theorem normalProjection_rotated_line (θ h x : ℝ) :
    normalProjection θ
      (Complex.exp ((θ : ℂ) * Complex.I) * ((x : ℂ) + (h : ℂ) * Complex.I)) = h := by
  unfold normalProjection
  rw [← mul_assoc, ← Complex.exp_add]
  simp

theorem exists_rotated_line_parameter (θ h : ℝ) (z : ℂ)
    (hz : normalProjection θ z = h) :
    ∃ x : ℝ, Complex.exp ((θ : ℂ) * Complex.I) *
      ((x : ℂ) + (h : ℂ) * Complex.I) = z := by
  let w := Complex.exp (-(θ : ℂ) * Complex.I) * z
  have him : w.im = h := hz
  refine ⟨w.re, ?_⟩
  rw [← him, Complex.re_add_im]
  dsimp [w]
  rw [← mul_assoc, ← Complex.exp_add]
  simp

/-- The geometric intersection set is exactly the injective image of
the real zeros of the corresponding real slice. -/
theorem polynomial_intersection_count_eq (p : ℂ[X]) (θ h : ℝ) :
    curveIntersectionCount {z : ℂ | (p.eval z).im = 0} θ h =
      ((sliceIntersectionParameters p (Complex.exp ((θ : ℂ) * Complex.I)) h).encard :
        ℝ≥0∞) := by
  let g : ℝ → ℂ := fun x => Complex.exp ((θ : ℂ) * Complex.I) *
    ((x : ℂ) + (h : ℂ) * Complex.I)
  have hinj : Function.Injective g := by
    intro x y hxy
    exact Complex.ofReal_injective (add_right_cancel
      (mul_left_cancel₀ (Complex.exp_ne_zero _) hxy))
  have heq : {z : ℂ | (p.eval z).im = 0 ∧ normalProjection θ z = h} =
      g '' sliceIntersectionParameters p (Complex.exp ((θ : ℂ) * Complex.I)) h := by
    ext z
    constructor
    · rintro ⟨hpz, hproj⟩
      obtain ⟨x, hx⟩ := exists_rotated_line_parameter θ h z hproj
      exact ⟨x, by simpa only [sliceIntersectionParameters, Set.mem_ofPred_eq, hx] using hpz, hx⟩
    · rintro ⟨x, hx, rfl⟩
      exact ⟨hx, normalProjection_rotated_line θ h x⟩
  unfold curveIntersectionCount
  change (({z : ℂ | (p.eval z).im = 0 ∧ normalProjection θ z = h}).encard : ℝ≥0∞) = _
  rw [heq, hinj.encard_image]

end EHP
end
end

-- ===== EHP.ProjectionMeasurability =====

section

noncomputable section

open Polynomial MeasureTheory Filter
open scoped Topology ENNReal NNReal

namespace EHP

end EHP
end
end

-- ===== EHP.ProjectedEnds =====

section

noncomputable section

open Polynomial MeasureTheory Filter Metric Asymptotics
open scoped Topology ENNReal NNReal

namespace EHP

end EHP
end
end

-- ===== EHP.ProjectionDecomposition =====

section

noncomputable section

open Polynomial MeasureTheory Filter Metric
open scoped Topology ENNReal NNReal

namespace EHP

end EHP
end
end

-- ===== EHP.ProjectedTail =====

section

noncomputable section

open MeasureTheory Filter Metric Asymptotics
open scoped Topology ENNReal NNReal

namespace EHP

end EHP
end
end

-- ===== EHP.ProjectionReal =====

section

noncomputable section

open Polynomial MeasureTheory Filter Metric
open scoped Topology ENNReal NNReal

namespace EHP

end EHP
end
end

-- ===== EHP.ProjectionDeficitLimit =====

section

noncomputable section

open Polynomial MeasureTheory Filter Metric Asymptotics
open scoped Topology ENNReal NNReal

namespace EHP

end EHP
end
end

-- ===== EHP.InfiniteEnds =====

section

noncomputable section

open Polynomial MeasureTheory Filter Metric
open scoped Topology ENNReal NNReal

namespace EHP

end EHP
end
end

-- ===== EHP.RootDirections =====

section

noncomputable section

open Polynomial MeasureTheory Filter
open scoped Topology ENNReal NNReal

namespace EHP

end EHP
end
end

-- ===== EHP.TailIntersections =====

section

noncomputable section

open Polynomial MeasureTheory Filter Metric Asymptotics
open scoped Topology ENNReal NNReal

namespace EHP

end EHP
end
end

-- ===== EHP.HalflineIntegrals =====

section

noncomputable section

open MeasureTheory Filter
open scoped Topology ENNReal NNReal

namespace EHP

end EHP
end
end

-- ===== EHP.MissingIntersections =====

section

noncomputable section

open MeasureTheory Filter
open scoped Topology ENNReal NNReal

namespace EHP

end EHP
end
end

-- ===== EHP.ProjectionDomination =====

section

noncomputable section

open Polynomial MeasureTheory Filter Metric
open scoped Topology ENNReal NNReal

namespace EHP

end EHP
end
end

-- ===== EHP.AngularDeficitLimit =====

section

noncomputable section

open Polynomial MeasureTheory Filter Metric Asymptotics
open scoped Topology ENNReal NNReal

namespace EHP

end EHP
end
end

-- ===== EHP.DeficitNonnegative =====

section

noncomputable section

open Polynomial MeasureTheory Filter Metric Asymptotics
open scoped Topology ENNReal NNReal

namespace EHP

end EHP
end
end

-- ===== EHP.AffineDeficit =====

section

noncomputable section

open Polynomial MeasureTheory Filter Metric
open scoped Topology ENNReal NNReal

namespace EHP

end EHP
end
end

-- ===== EHP.AffineNonnegative =====

section

noncomputable section

open Polynomial MeasureTheory Filter Metric
open scoped Topology ENNReal NNReal

namespace EHP

end EHP
end
end

-- ===== EHP.DeficitCrofton =====

section

noncomputable section

open Polynomial MeasureTheory Filter Metric
open scoped Topology ENNReal NNReal

namespace EHP

end EHP
end
end

-- ===== EHP.ProjectiveArgument =====

section

noncomputable section

open MeasureTheory Filter Set
open scoped Topology ENNReal NNReal

namespace EHP

/-- Distinct parameters where a complex curve meets a target line through zero. -/
def targetAngleCount (f : ℝ → ℂ) (φ : ℝ) : ℝ≥0∞ :=
  ({x : ℝ | (Complex.exp (-(φ : ℂ) * Complex.I) * f x).im = 0}.encard : ℝ≥0∞)

end EHP
end
end

-- ===== EHP.SliceRolle =====

section

noncomputable section

open Polynomial MeasureTheory Filter
open scoped Topology ENNReal NNReal

namespace EHP

end EHP
end
end

-- ===== EHP.SliceCubic =====

section

noncomputable section

open Polynomial MeasureTheory Filter
open scoped Topology ENNReal NNReal

namespace EHP

end EHP
end
end

-- ===== EHP.DeficitLowerBounds =====

section

noncomputable section

open Polynomial MeasureTheory Filter
open scoped Topology ENNReal NNReal

namespace EHP

end EHP
end
end

-- ===== EHP.GeneralSlices =====

section

noncomputable section

open Polynomial MeasureTheory Filter
open scoped Topology ENNReal NNReal

namespace EHP

end EHP
end
end

-- ===== EHP.PolynomialAngleVariation =====

section

noncomputable section

open Polynomial MeasureTheory Filter Set
open scoped Topology ENNReal NNReal

namespace EHP

end EHP
end
end

-- ===== EHP.ZeroCountMeasurability =====

section

noncomputable section

open MeasureTheory Filter Set
open scoped Topology ENNReal NNReal

namespace EHP

theorem le_encard_iff_exists_fin_injective_port {α : Type*} (s : Set α) (n : ℕ) :
    (n : ℕ∞) ≤ s.encard ↔ ∃ f : Fin n → α, (∀ i, f i ∈ s) ∧ Function.Injective f := by
  constructor
  · intro h
    obtain ⟨t, hts, hte⟩ := Set.exists_subset_encard_eq h
    let := (Set.finite_of_encard_eq_coe hte).fintype
    let e := Fintype.equivFinOfCardEq <| ENat.natCast_inj.mp <| (Set.coe_fintypeCard t).trans hte
    exact ⟨Subtype.val ∘ e.symm, fun i ↦ hts (e.symm i).2,
      (Equiv.injective_comp e.symm Subtype.val).mpr Subtype.val_injective⟩
  · rintro ⟨f, hf, hfi⟩
    simpa only [ENat.card_eq_coe_fintype_card, Fintype.card_fin,
      ENat.card_coe_set_eq] using ENat.card_le_card_of_injective
        (f := fun i : Fin n ↦ (⟨f i, hf i⟩ : s)) (fun _ _ hi ↦ hfi (Subtype.ext_iff.mp hi))

/-- A locally closed subset of a sigma-compact perfectly normal space
has Borel image under a continuous map to a Hausdorff space. -/
theorem measurable_image_closed_inter_open
    {X Y : Type*} [TopologicalSpace X] [PerfectlyNormalSpace X]
    [SigmaCompactSpace X] [TopologicalSpace Y] [T2Space Y]
    [MeasurableSpace Y] [OpensMeasurableSpace Y]
    (f : X → Y) (hf : Continuous f) (C U : Set X)
    (hC : IsClosed C) (hU : IsOpen U) : MeasurableSet (f '' (C ∩ U)) := by
  obtain ⟨V, hV, he⟩ := hU.isClosed_compl.isGδ.eq_iInter_nat
  have hu : U = ⋃ n, (V n)ᶜ := by
    rw [← compl_iInter, ← he, compl_compl]
  have hcover : C ∩ U = ⋃ n : ℕ, ⋃ m : ℕ,
      C ∩ (V n)ᶜ ∩ compactCovering X m := by
    rw [hu]
    ext x
    simp only [Set.mem_inter_iff, Set.mem_iUnion, Set.mem_compl_iff]
    constructor
    · rintro ⟨hx, n, hn⟩
      obtain ⟨m, hm⟩ := exists_mem_compactCovering x
      exact ⟨n, m, ⟨hx, hn⟩, hm⟩
    · rintro ⟨n, m, ⟨hx, hn⟩, _⟩
      exact ⟨hx, n, hn⟩
  rw [hcover, image_iUnion]
  apply MeasurableSet.iUnion
  intro n
  rw [image_iUnion]
  apply MeasurableSet.iUnion
  intro m
  exact (((isCompact_compactCovering X m).inter_left
    (hC.inter (hV n).isClosed_compl)).image hf).measurableSet

/-- Geometric zero counts of a continuous real family are measurable
jointly in all parameters. Collisions and identically zero fibers are included. -/
theorem measurable_zero_encard
    {A : Type*} [MetricSpace A] [SecondCountableTopology A]
    [LocallyCompactSpace A] [MeasurableSpace A] [BorelSpace A]
    (F : A → ℝ → ℝ) (hF : Continuous (Function.uncurry F)) :
    Measurable (fun a => ({x : ℝ | F a x = 0}.encard : ℕ∞)) := by
  have hge (k : ℕ) : MeasurableSet {a : A | (k : ℕ∞) ≤ {x : ℝ | F a x = 0}.encard} := by
    let C : Set (A × (Fin k → ℝ)) := {v | ∀ i, F v.1 (v.2 i) = 0}
    let U : Set (A × (Fin k → ℝ)) := {v | Function.Injective v.2}
    have hC : IsClosed C := by
      have he : C = ⋂ i : Fin k, {v : A × (Fin k → ℝ) | F v.1 (v.2 i) = 0} := by
        ext v
        simp [C]
      rw [he]
      apply isClosed_iInter
      intro i
      apply isClosed_eq _ continuous_const
      exact hF.comp (continuous_fst.prodMk ((continuous_apply i).comp continuous_snd))
    have hU : IsOpen U := by
      have he : U = ⋂ i : Fin k, ⋂ j : Fin k,
          {v : A × (Fin k → ℝ) | v.2 i = v.2 j → i = j} := by
        ext v
        simp [U, Function.Injective]
      rw [he]
      apply isOpen_iInter_of_finite
      intro i
      apply isOpen_iInter_of_finite
      intro j
      by_cases hij : i = j
      · simp [hij]
      · have he : {v : A × (Fin k → ℝ) | v.2 i = v.2 j → i = j} =
            {v : A × (Fin k → ℝ) | v.2 i = v.2 j}ᶜ := by
          ext v
          simp [hij]
        rw [he]
        exact (isClosed_eq
          (show Continuous (fun v : A × (Fin k → ℝ) => v.2 i) by fun_prop)
          (show Continuous (fun v : A × (Fin k → ℝ) => v.2 j) by fun_prop)).isOpen_compl
    have he : {a : A | (k : ℕ∞) ≤ {x : ℝ | F a x = 0}.encard} =
        Prod.fst '' (C ∩ U) := by
      ext a
      simp only [Set.mem_ofPred_eq, le_encard_iff_exists_fin_injective_port,
        Set.mem_image, Set.mem_inter_iff, C, U]
      constructor
      · rintro ⟨v, hv, hi⟩
        exact ⟨(a, v), ⟨hv, hi⟩, rfl⟩
      · rintro ⟨⟨a', v⟩, ⟨hv, hi⟩, ha⟩
        cases ha
        exact ⟨v, hv, hi⟩
    rw [he]
    exact measurable_image_closed_inter_open Prod.fst continuous_fst C U hC hU
  apply ENat.measurable_iff.mpr
  intro k
  have he : (fun a => {x : ℝ | F a x = 0}.encard) ⁻¹' {(k : ℕ∞)} =
      {a | (k : ℕ∞) ≤ {x : ℝ | F a x = 0}.encard} \
      {a | ((k + 1 : ℕ) : ℕ∞) ≤ {x : ℝ | F a x = 0}.encard} := by
    ext a
    simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_sdiff, Set.mem_ofPred_eq]
    cases h : {x : ℝ | F a x = 0}.encard with
    | top => simp
    | coe m => simp only [ENat.natCast_inj, Nat.cast_le]; omega
  rw [he]
  exact (hge k).diff (hge (k + 1))

theorem measurable_zero_count
    {A : Type*} [MetricSpace A] [SecondCountableTopology A]
    [LocallyCompactSpace A] [MeasurableSpace A] [BorelSpace A]
    (F : A → ℝ → ℝ) (hF : Continuous (Function.uncurry F)) :
    Measurable (fun a => ({x : ℝ | F a x = 0}.encard : ℝ≥0∞)) :=
  Measurable.of_discrete.comp (measurable_zero_encard F hF)

end EHP
end
end

-- ===== EHP.DeficitTranslation =====

section

noncomputable section

open Polynomial MeasureTheory Filter
open scoped Topology ENNReal NNReal

namespace EHP

end EHP
end
end

-- ===== EHP.AngularInvariance =====

section

noncomputable section

open MeasureTheory Filter
open scoped Topology ENNReal NNReal

namespace EHP

end EHP
end
end

-- ===== EHP.AffineCrofton =====

section

noncomputable section

open Polynomial MeasureTheory Filter
open scoped Topology ENNReal NNReal

namespace EHP

end EHP
end
end

-- ===== EHP.PolynomialAngularCount =====

section

noncomputable section

open Polynomial MeasureTheory Filter Set
open scoped Topology ENNReal NNReal

namespace EHP

def polynomialAngularCount (P : ℂ[X]) (φ θ h : ℝ) : ℝ≥0∞ :=
  targetAngleCount (fun x : ℝ => P.eval (Complex.exp ((θ : ℂ) * Complex.I) *
    ((x : ℂ) + (h : ℂ) * Complex.I))) φ

theorem measurable_polynomialAngularCount (P : ℂ[X]) :
    Measurable (fun v : ℝ × (ℝ × ℝ) => polynomialAngularCount P v.1 v.2.1 v.2.2) := by
  apply measurable_zero_count
  dsimp [Function.uncurry]
  fun_prop

end EHP
end
end

namespace EHP
open Polynomial
end EHP

noncomputable section

open Polynomial MeasureTheory Set

namespace EHP

end EHP

noncomputable section

open MeasureTheory Polynomial
open scoped ENNReal NNReal

namespace EHP

end EHP

namespace EHP
noncomputable section
open Polynomial Complex Finset MeasureTheory
open scoped ENNReal
end
end EHP

open EHP Polynomial MeasureTheory Filter Set
open scoped ENNReal

namespace EHP
noncomputable section
open Polynomial MeasureTheory Filter Set Finset Complex
open scoped ENNReal
theorem lintegral_Icc_translate (f : ℝ → ℝ≥0∞) (a b c : ℝ) :
    (∫⁻ x in Icc a b, f (x+c)) = ∫⁻ x in Icc (a+c) (b+c), f x := by
  have hm (x : ℝ) : x+c ∈ Icc (a+c) (b+c) ↔ x ∈ Icc a b := by
    simp only [Set.mem_Icc, add_le_add_iff_right]
  calc
    _ = ∫⁻ x : ℝ, (Icc (a+c) (b+c)).indicator f (x+c) := by
      rw [← lintegral_indicator measurableSet_Icc]
      apply lintegral_congr
      intro x
      simp only [Set.indicator_apply,hm]
    _ = ∫⁻ x : ℝ, (Icc (a+c) (b+c)).indicator f x :=
      lintegral_add_right_eq_self (μ:=volume) _ c
    _ = _ := lintegral_indicator measurableSet_Icc _

theorem lintegral_Ioi_comp_neg (f : ℝ → ℝ≥0∞) :
    (∫⁻ h in Ioi (0:ℝ), f (-h)) = ∫⁻ h in Iio (0:ℝ), f h := by
  calc
    _ = ∫⁻ h : ℝ, (Iio (0:ℝ)).indicator f (-h) := by
      rw [← lintegral_indicator measurableSet_Ioi]
      apply lintegral_congr
      intro h
      simp only [Set.indicator_apply,Set.mem_Ioi,Set.mem_Iio,neg_lt_zero]
    _ = ∫⁻ h : ℝ, (Iio (0:ℝ)).indicator f h :=
      lintegral_neg_eq_self (μ:=volume) _
    _ = _ := lintegral_indicator measurableSet_Iio _

theorem lintegral_Ioi_add_comp_neg (f : ℝ → ℝ≥0∞) :
    (∫⁻ h in Ioi (0:ℝ), f h) + (∫⁻ h in Ioi (0:ℝ), f (-h)) =
      ∫⁻ h : ℝ, f h := by
  rw [lintegral_Ioi_comp_neg,Measure.restrict_congr_set Iio_ae_eq_Iic]
  simpa only [compl_Ioi] using lintegral_add_compl f (A:=Ioi (0:ℝ)) measurableSet_Ioi

private theorem adjacent_interval_integrals (f : ℝ → ℝ≥0∞) {a b : ℝ} (ha : 0  ≤  a) (hb : a  ≤  b) :
    (∫⁻ x in Icc (0:ℝ) b, f x) =
      (∫⁻ x in Icc (0:ℝ) a, f x) + ∫⁻ x in Icc a b, f x := by
  have h : (∫⁻ x in Ioc (0:ℝ) b, f x) =
      (∫⁻ x in Ioc (0:ℝ) a, f x) + ∫⁻ x in Ioc a b, f x := by
    rw [←Ioc_union_Ioc_eq_Ioc ha hb,lintegral_union measurableSet_Ioc (Ioc_disjoint_Ioc_of_le le_rfl)]
  simpa only [Measure.restrict_congr_set Ioc_ae_eq_Icc] using h

/-- All equally spaced translates of one closed interval partition the
longer interval up to finitely many endpoints. -/
theorem lintegral_Icc_integer_multiple (f : ℝ → ℝ≥0∞) (T : ℝ) (hT : 0  ≤  T) (m : ℕ) :
    (∫⁻ x in Icc (0:ℝ) ((m:ℝ)*T), f x) =
      ∑ i ∈ Finset.range m, ∫⁻ x in Icc (0:ℝ) T, f (x+(i:ℝ)*T) := by
  induction m with
  | zero => simp
  | succ m ih =>
    have hm : (0:ℝ) ≤ m*T := mul_nonneg (Nat.cast_nonneg _) hT
    have e := lintegral_Icc_translate f 0 T ((m:ℝ)*T)
    rw [zero_add,add_comm T _] at e
    rw [Nat.cast_succ,add_mul,one_mul,adjacent_interval_integrals f hm (le_add_of_nonneg_right hT),
      ih,Finset.sum_range_succ,e]

theorem angle_count_zero_eq (P : ℂ[X]) (θ h : ℝ) :
    polynomialAngularCount P 0 θ h = curveIntersectionCount {z : ℂ | (P.eval z).im = 0} θ h := by
  rw [polynomial_intersection_count_eq]
  simp only [polynomialAngularCount,targetAngleCount,sliceIntersectionParameters,
    Complex.ofReal_zero,neg_zero,zero_mul,Complex.exp_zero,one_mul]
end
end EHP

open EHP Polynomial MeasureTheory Set Filter
open scoped ENNReal

namespace EHP
open Polynomial MeasureTheory Set Finset
open scoped ENNReal
private theorem lintegral_grid_floor (F : ℝ → ℝ≥0∞) (a : ℝ)
    (N : ℕ) (v : ℕ → ℝ≥0∞)
    (bound : ∀ i < N, ∀ x ∈ Ioo ((i:ℝ)*a) (((i+1:ℕ):ℝ)*a), v i  ≤  F x) (ha : 0  ≤  a := by positivity) :
    ENNReal.ofReal a * ∑ i ∈ range N, v i  ≤ 
      ∫⁻ x in Icc (0:ℝ) ((N:ℝ)*a), F x := by
  rw [lintegral_Icc_integer_multiple F a ha N, mul_sum]
  refine sum_le_sum fun i hi => ?_
  calc
    ENNReal.ofReal a * v i = ∫⁻ x in Ioo (0:ℝ) a, v i := by
      rw [setLIntegral_const, Real.volume_Ioo, sub_zero, mul_comm]
    _  ≤  ∫⁻ x in Ioo (0:ℝ) a, F (x + (i:ℝ)*a) := by
      apply setLIntegral_mono' measurableSet_Ioo
      intro x hx
      apply bound i (mem_range.mp hi)
      simp only [Set.mem_Ioo, Nat.cast_add, Nat.cast_one, add_mul, one_mul] at hx ⊢
      exact ⟨by linarith only [hx.1], by linarith only [hx.2]⟩
    _ = _ := by rw [Measure.restrict_congr_set Ioo_ae_eq_Icc]

end EHP

open EHP Polynomial MeasureTheory Filter Set Finset
open scoped ENNReal
theorem OMA.solution : OMA.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H3_R1_H3_R1_H4_R1_H2_R1_H2_R2_H1_R1.H2 := by
  intro Q hQ hd hc mass hmass rows
  let B (θ h : ℝ) : ℝ≥0∞ := if curveIntersectionCount {z : ℂ | (Q.eval z).im = 0} θ h ≤ 4 then 1 else 0
  have hrows : ∀ (i : ℕ), i < 256 → ∀ θ ∈ Ioo ((i:ℝ)*(Real.pi/256)) (((i+1:ℕ):ℝ)*(Real.pi/256)),
      ∃ c : ℕ → ℕ, mass i ≤ ∑ j ∈ range 64, c j ∧
      ∀ (j : ℕ), j < 64 → ∀ h ∈ Ioo ((j:ℝ)*(1/128)) (((j+1:ℕ):ℝ)*(1/128)),
      (c j:ℝ≥0∞) ≤ B θ h + B θ (-h) := by
    simpa [B,curveIntersectionCount,normalProjection] using rows
  have meas (θ : ℝ) : Measurable (B θ) := by
    have hm : Measurable (fun h : ℝ => polynomialAngularCount Q 0 θ h) := by
      simpa only [Function.comp_def] using! (measurable_polynomialAngularCount Q).comp
        (show Measurable (fun h : ℝ => ((0:ℝ),θ,h)) by fun_prop)
    unfold B
    simp only [←angle_count_zero_eq]
    exact Measurable.ite (measurableSet_le hm measurable_const) measurable_const measurable_const
  let W (θ : ℝ) := ∫⁻ h in Ioi (0:ℝ), B θ h + B θ (-h)
  have height (i : ℕ) (hi : i < 256) (t : ℝ)
      (ht : t∈Ioo ((i:ℝ)*(Real.pi/256)) (((i+1:ℕ):ℝ)*(Real.pi/256))) :
      ENNReal.ofReal (1/128:ℝ) * (mass i:ℝ≥0∞) ≤ W t := by
    obtain ⟨c,hc',cells⟩ := hrows i hi t ht
    have num : (mass i:ℝ≥0∞) ≤ ∑ j ∈ range 64, (c j:ℝ≥0∞) := by exact_mod_cast hc'
    refine (mul_le_mul_right num _).trans ?_
    apply (lintegral_grid_floor (fun h => B t h + B t (-h)) (1/128:ℝ) 64
      (fun j => (c j:ℝ≥0∞)) cells).trans
    change _ ≤ ∫⁻ h in Ioi (0:ℝ), B t h + B t (-h)
    rw [←Measure.restrict_congr_set Ioc_ae_eq_Icc]
    exact lintegral_mono_set Ioc_subset_Ioi_self
  have ang := lintegral_grid_floor W (Real.pi/256) 256
    (fun i => ENNReal.ofReal (1/128:ℝ) * (mass i:ℝ≥0∞)) height
  have eq : ((256:ℕ):ℝ)*(Real.pi/256) = Real.pi := by ring
  rw [eq] at ang
  have eqW (t : ℝ) : W t = ∫⁻ h : ℝ, B t h := by
    unfold W
    rw [lintegral_add_left (meas t),lintegral_Ioi_add_comp_neg]
  have sum : (7615:ℝ≥0∞) ≤ ∑ i ∈ range 256, (mass i:ℝ≥0∞) := by exact_mod_cast hmass
  have lower : ENNReal.ofReal (Real.pi/256*(7615/128)) ≤
      ENNReal.ofReal (Real.pi/256) * ∑ i ∈ range 256, ENNReal.ofReal (1/128:ℝ)*(mass i:ℝ≥0∞) := by
    rw [ENNReal.ofReal_mul (by positivity),←mul_sum]
    refine mul_le_mul_right ?_ _
    rw [show (7615/128:ℝ) = (1/128:ℝ)*7615 by ring,
      ENNReal.ofReal_mul (by positivity),ENNReal.ofReal_ofNat]
    exact mul_le_mul_right sum _
  have res := lower.trans ang
  simp only [eqW] at res
  simpa [B,curveIntersectionCount,normalProjection] using res
