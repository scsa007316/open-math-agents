import OMAReductions.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H3_R1_H3_R1_H3_R1_H3_R1_H1_R1
import Mathlib
set_option maxHeartbeats 0 in
section
set_option maxRecDepth 24000 in
section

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

def lemniscate (p : ℂ[X]) : Set ℂ := {z | ‖p.eval z‖ = 1}

def model (n : ℕ) : ℂ[X] := X ^ n - 1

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

def imaginaryPart (p : ℂ[X]) : ℝ[X] :=
  Polynomial.ofFinsupp ⟨p.toFinsupp.coeff.mapRange Complex.im (by simp)⟩

@[simp] theorem imaginaryPart_coeff (p : ℂ[X]) (j : ℕ) :
    (imaginaryPart p).coeff j = (p.coeff j).im := rfl

theorem imaginaryPart_natDegree_le (p : ℂ[X]) :
    (imaginaryPart p).natDegree ≤ p.natDegree := by
  apply natDegree_le_iff_coeff_eq_zero.mpr
  intro j hj
  simp [coeff_eq_zero_of_natDegree_lt hj]

theorem imaginaryPart_eval (p : ℂ[X]) (x : ℝ) :
    (imaginaryPart p).eval x = (p.eval (x : ℂ)).im := by
  rw [eval_eq_sum_range' ((imaginaryPart_natDegree_le p).trans_lt (Nat.lt_succ_self _)),
    eval_eq_sum_range]
  simp only [imaginaryPart_coeff, Complex.im_sum, ← Complex.ofReal_pow,
    Complex.mul_im, Complex.ofReal_im, Complex.ofReal_re, mul_zero, zero_add]

def realSlice (p : ℂ[X]) (u : ℂ) (h : ℝ) : ℝ[X] :=
  imaginaryPart (p.comp (C u * X + C (u * (h : ℂ) * Complex.I)))

theorem realSlice_eval (p : ℂ[X]) (u : ℂ) (h x : ℝ) :
    (realSlice p u h).eval x = (p.eval (u * ((x : ℂ) + (h : ℂ) * Complex.I))).im := by
  rw [realSlice, imaginaryPart_eval, eval_comp]
  congr 2
  simp only [eval_add, eval_mul, eval_C, eval_X]
  ring

theorem realSlice_natDegree_le (p : ℂ[X]) (u : ℂ) (h : ℝ) :
    (realSlice p u h).natDegree ≤ p.natDegree := by
  refine (imaginaryPart_natDegree_le _).trans (natDegree_comp_le.trans ?_)
  have hl : (C u * X + C (u * (h : ℂ) * Complex.I)).natDegree ≤ 1 :=
    natDegree_linear_le
  simpa using Nat.mul_le_mul_left p.natDegree hl

def sliceIntersectionParameters (p : ℂ[X]) (u : ℂ) (h : ℝ) : Set ℝ :=
  {x | (p.eval (u * ((x : ℂ) + (h : ℂ) * Complex.I))).im = 0}

theorem sliceIntersectionParameters_eq_roots (p : ℂ[X]) (u : ℂ) (h : ℝ)
    (hs : realSlice p u h ≠ 0) :
    sliceIntersectionParameters p u h = ((realSlice p u h).roots.toFinset : Set ℝ) := by
  ext x
  simp [sliceIntersectionParameters, Multiset.mem_toFinset, Polynomial.mem_roots hs,
    Polynomial.IsRoot, realSlice_eval]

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

end EHP
end
end

-- ===== EHP.SliceRolle =====

section

noncomputable section

open Polynomial MeasureTheory Filter
open scoped Topology ENNReal NNReal

namespace EHP

theorem real_root_count_le_iterated_derivative (S : ℝ[X]) (k : ℕ) :
    S.roots.toFinset.card ≤ (derivative^[k] S).roots.toFinset.card + k := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hh := (derivative^[k] S).card_roots_toFinset_le_derivative
    rw [Function.iterate_succ_apply']
    omega

theorem polynomial_intersection_count_eq_root_card (p : ℂ[X]) (θ h : ℝ)
    (hs : realSlice p (Complex.exp ((θ : ℂ) * Complex.I)) h ≠ 0) :
    curveIntersectionCount {z : ℂ | (p.eval z).im = 0} θ h =
      ((realSlice p (Complex.exp ((θ : ℂ) * Complex.I)) h).roots.toFinset.card : ℝ≥0∞) := by
  rw [polynomial_intersection_count_eq, sliceIntersectionParameters_eq_roots _ _ _ hs]
  simp

end EHP
end
end

-- ===== EHP.SliceCubic =====

section

noncomputable section

open Polynomial MeasureTheory Filter
open scoped Topology ENNReal NNReal

namespace EHP

theorem imaginaryPart_derivative (p : ℂ[X]) :
    (imaginaryPart p).derivative = imaginaryPart p.derivative := by
  ext j
  simp [coeff_derivative, Complex.mul_im]

theorem imaginaryPart_iterated_derivative (p : ℂ[X]) (k : ℕ) :
    derivative^[k] (imaginaryPart p) = imaginaryPart (derivative^[k] p) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [Function.iterate_succ_apply', ih, imaginaryPart_derivative]

theorem iterated_derivative_comp_linear (p : ℂ[X]) (u v : ℂ) (k : ℕ) :
    derivative^[k] (p.comp (C u * X + C v)) =
      C (u ^ k) * (derivative^[k] p).comp (C u * X + C v) := by
  induction k with
  | zero => simp
  | succ k ih =>
    simp only [Function.iterate_succ_apply', ih, derivative_comp,
      derivative_add, derivative_mul, derivative_C, zero_mul, derivative_X, mul_one,
      zero_add, add_zero, pow_succ, C_mul]
    ring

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

end EHP
end
end

namespace EHP
open Polynomial
theorem real_root_count_add_two_le_of_not_splits (q : ℝ[X]) (hs : ¬q.Splits) :
    q.roots.toFinset.card + 2 ≤ q.natDegree := by
  classical
  obtain ⟨g, he, hd, _⟩ := q.exists_prod_multiset_X_sub_C_mul
  have hg : 2 ≤ g.natDegree := by
    by_contra! hh
    apply hs
    rw [← he]
    apply Splits.mul _ (Splits.of_natDegree_le_one (by omega))
    apply Splits.multisetProd
    intro f hf
    obtain ⟨a, _, rfl⟩ := Multiset.mem_map.mp hf
    exact Splits.X_sub_C _
  have := Multiset.toFinset_card_le q.roots
  omega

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
open Polynomial Complex Finset MeasureTheory Set
open scoped ENNReal
theorem imaginaryPart_C_ofReal_mul (L : ℝ) (p : ℂ[X]) :
    imaginaryPart (C (L : ℂ) * p) = C L * imaginaryPart p := by
  ext j
  simp [coeff_C_mul, Complex.mul_im]

end
end EHP

noncomputable section
open Polynomial Complex Finset MeasureTheory Set
open scoped ENNReal

namespace EHP

def rotatedHasseSlice (p : ℂ[X]) (d : ℕ) (u : ℂ) : ℂ[X] :=
  C ((p.natDegree.choose d : ℂ)⁻¹) * hasseDeriv d (p.comp (C u * X))

def realHasseSlice (p : ℂ[X]) (d : ℕ) (u : ℂ) (h : ℝ) : ℝ[X] :=
  imaginaryPart (taylor ((h:ℂ)*I) (rotatedHasseSlice p d u))

theorem iterated_realSlice_eq_hasse (p : ℂ[X]) (d : ℕ) (hd : d ≤ p.natDegree)
    (u : ℂ) (h : ℝ) :
    derivative^[d] (realSlice p u h) =
      C ((d.factorial:ℝ)*(p.natDegree.choose d:ℝ)) * realHasseSlice p d u h := by
  let A := p.comp (C u * X)
  let t : ℂ := (h:ℂ)*I
  have hchoose : (p.natDegree.choose d:ℂ)  ≠  0 := by exact_mod_cast (Nat.choose_pos hd).ne'
  have hreal : realSlice p u h = imaginaryPart (A.comp (X+C t)) := by
    dsimp only [A,t,realSlice]
    rw [comp_assoc,mul_comp,C_comp,X_comp,mul_add,←C_mul]
    simp only [mul_assoc]
  have hlin := iterated_derivative_comp_linear A 1 t d
  simp only [one_pow,C_1,one_mul] at hlin
  have hfac : derivative^[d] A = C (d.factorial:ℂ) * hasseDeriv d A := by
    rw [←factorial_smul_hasseDeriv,nsmul_eq_mul]
    simp
  rw [hreal,imaginaryPart_iterated_derivative,hlin,hfac,mul_comp,C_comp,
    realHasseSlice,taylor_apply,←imaginaryPart_C_ofReal_mul,rotatedHasseSlice,mul_comp,C_comp]
  congr 1
  change C (d.factorial:ℂ) * _ = C (((d.factorial:ℝ)*(p.natDegree.choose d:ℝ):ℝ):ℂ) *
    (C ((p.natDegree.choose d:ℂ)⁻¹) * _)
  push_cast
  rw [←mul_assoc,←C_mul,mul_inv_cancel_right₀ hchoose]

theorem intersection_le_of_nonsplit_hasse (p : ℂ[X]) (d : ℕ) (hd : d+2 ≤ p.natDegree)
    (θ h : ℝ) (hs : realSlice p (Complex.exp ((θ:ℂ)*I)) h  ≠  0)
    (hbad : ¬(realHasseSlice p d (Complex.exp ((θ:ℂ)*I)) h).Splits) :
    curveIntersectionCount {z : ℂ | (p.eval z).im=0} θ h  ≤  (p.natDegree-2:ℕ) := by
  let u := Complex.exp ((θ:ℂ)*I)
  let S := realSlice p u h
  have hr : ¬ (derivative^[d] S).Splits := by
    intro hsplit
    rw [show S=realSlice p u h from rfl,iterated_realSlice_eq_hasse p d (by omega)] at hsplit
    have hpos : 0 < (d.factorial:ℝ)*(p.natDegree.choose d:ℝ) :=
      mul_pos (by exact_mod_cast Nat.factorial_pos d) (by exact_mod_cast Nat.choose_pos (by omega : d ≤ p.natDegree))
    apply hbad
    simpa only [←mul_assoc,←C_mul,inv_mul_cancel₀ hpos.ne',C_1,one_mul] using
      hsplit.C_mul (((d.factorial:ℝ)*(p.natDegree.choose d:ℝ))⁻¹)
  have nonreal := real_root_count_add_two_le_of_not_splits _ hr
  have rolle := real_root_count_le_iterated_derivative S d
  have deg := Polynomial.natDegree_iterate_derivative S d
  have base := realSlice_natDegree_le p u h
  change S.natDegree  ≤  p.natDegree at base
  rw [polynomial_intersection_count_eq_root_card p θ h hs]
  exact_mod_cast (show S.roots.toFinset.card  ≤  p.natDegree-2 by omega)

end EHP

open Polynomial Complex Metric Set MeasureTheory Filter EHP
open scoped ENNReal
theorem OMA.solution : OMA.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H3_R1_H3_R1_H3_R1_H3_R1_H1_R1.H3 := by
  intro F hF hd hc θ h hbad
  have bad : ¬(EHP.realHasseSlice F 1 (Complex.exp ((θ:ℂ)*Complex.I)) h).Splits := by
    simpa [EHP.realHasseSlice,EHP.rotatedHasseSlice,EHP.imaginaryPart,hd] using hbad
  have nonz : EHP.realSlice F (Complex.exp ((θ:ℂ)*Complex.I)) h ≠ 0 := by
    intro H
    have ee := EHP.iterated_realSlice_eq_hasse F 1 (by omega) (Complex.exp ((θ:ℂ)*Complex.I)) h
    rw [H,Function.iterate_one,derivative_zero] at ee
    rw [hd] at ee
    rcases mul_eq_zero.mp ee.symm with hC|hzero
    · simpa using hC
    · exact bad (hzero ▸ Polynomial.Splits.zero)
  have cnt := EHP.intersection_le_of_nonsplit_hasse F 1 (by omega) θ h nonz bad
  simpa [EHP.curveIntersectionCount,EHP.normalProjection,hd] using cnt