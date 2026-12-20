import OMAReductions.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1
import Mathlib
set_option maxHeartbeats 8000000 in
section
set_option maxRecDepth 8000 in
section

noncomputable section

-- ==== EHP.ElementaryCoefficients
section
open Polynomial Finset

end

-- ==== EHP.ElementaryMeanBound
section
open Polynomial Finset

end

-- ==== EHP.ElementaryExpansion
section
open Polynomial Finset

end

-- ==== EHP.RootElementaryCoefficients
section
open Polynomial Finset Set

end

-- ==== EHP.Definitions
section
/-!
# The geometric statement of the EHP conjecture

Length is one-dimensional Hausdorff measure in the ordinary Euclidean
metric on `ℂ`. It is kept in `ℝ≥0∞`, so infinite length is never silently
converted to zero. The finiteness obligation is recorded explicitly.
-/

open Polynomial
open scoped MeasureTheory ENNReal

namespace EHP

/-- The polynomial lemniscate, as a set without traversal multiplicities. -/
def lemniscate (p : ℂ[X]) : Set ℂ := {z | ‖p.eval z‖ = 1}

/-- Geometric length, including the possibility of infinity. -/
def length (p : ℂ[X]) : ℝ≥0∞ := μH[1] (lemniscate p)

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

-- ==== EHP.Symmetries
section
open Polynomial
open scoped MeasureTheory

end

-- ==== EHP.Normalization
section
open Polynomial

end

-- ==== EHP.NewtonRootCoefficientBounds
section
open Finset Polynomial

end

-- ==== EHP.NewtonRootPowerBounds
section
open Polynomial Finset

end

-- ==== EHP.RealSlices
section
open Polynomial
open MeasureTheory

namespace EHP

/-- Taking imaginary parts coefficient by coefficient is real linear,
not a ring homomorphism. -/
def imaginaryPart (p : ℂ[X]) : ℝ[X] :=
  Polynomial.ofFinsupp ⟨p.toFinsupp.coeff.mapRange Complex.im (by simp)⟩

@[simp] theorem imaginaryPart_coeff (p : ℂ[X]) (j : ℕ) :
    (imaginaryPart p).coeff j = (p.coeff j).im := rfl

end EHP
end

-- ==== EHP.CriticalValues
section
open Polynomial

namespace EHP

def IsCriticalPoint (p : ℂ[X]) (ζ : ℂ) : Prop := p.derivative.eval ζ = 0

end EHP
end

-- ==== EHP.RegularFibers
section
open Polynomial

end

-- ==== EHP.BasicGeometry
section
open Polynomial MeasureTheory
open scoped ENNReal

end

-- ==== EHP.RegularLength
section
open Polynomial MeasureTheory Filter
open scoped ENNReal Topology

end

-- ==== EHP.RegularCovering
section
open Polynomial Topology Filter
open scoped Topology

end

-- ==== EHP.LocalPower
section
open Polynomial

end

-- ==== EHP.PowerCurves
section
open Polynomial MeasureTheory Filter
open scoped ENNReal Topology

end

-- ==== EHP.LengthFiniteness
section
open Polynomial MeasureTheory Filter
open scoped ENNReal Topology

end

-- ==== EHP.HausdorffDistortion
section
open Polynomial MeasureTheory Filter
open scoped ENNReal NNReal Topology

end

-- ==== EHP.ImageLengthMeasure
section
open MeasureTheory Filter
open scoped ENNReal NNReal Topology

end

-- ==== EHP.ConformalLength
section
open Polynomial MeasureTheory Filter Metric
open scoped ENNReal NNReal Topology

end

-- ==== EHP.InverseLength
section
open Polynomial MeasureTheory Topology Filter
open scoped ENNReal NNReal Topology

end

-- ==== EHP.InverseLengthGlobal
section
open Polynomial MeasureTheory Topology Filter Metric
open scoped ENNReal NNReal Topology

end

-- ==== EHP.RealMultiplicity
section
open MeasureTheory Filter Set
open scoped Topology ENNReal NNReal

end

-- ==== EHP.CircleLength
section
open MeasureTheory Filter Metric
open scoped ENNReal NNReal Topology

end

-- ==== EHP.WeightedConformalLength
section
open MeasureTheory
open scoped ENNReal NNReal

end

-- ==== EHP.CircleIntegral
section
open Polynomial MeasureTheory Filter Metric
open scoped ENNReal NNReal Topology

end

-- ==== EHP.ProjectionAverage
section
open MeasureTheory Filter
open scoped Topology ENNReal NNReal

end

-- ==== EHP.ExteriorCoordinate
section
open Polynomial Filter
open scoped Topology

end

-- ==== EHP.ExteriorGerm
section
open Polynomial Filter Metric Asymptotics
open scoped Topology

end

-- ==== EHP.PowerLine
section
open Polynomial MeasureTheory Metric
open scoped ENNReal NNReal

end

-- ==== EHP.ExteriorSheets
section
open Polynomial Filter Metric
open scoped Topology

end

-- ==== EHP.RayLength
section
open Polynomial MeasureTheory Filter Metric Asymptotics
open scoped Topology ENNReal NNReal

end

-- ==== EHP.CroftonArc
section
open MeasureTheory Filter
open scoped Topology ENNReal NNReal

end

-- ==== EHP.CroftonPieces
section
open MeasureTheory Filter
open scoped Topology ENNReal NNReal

end

-- ==== EHP.CroftonUnion
section
open MeasureTheory Filter
open scoped Topology ENNReal NNReal

end

-- ==== EHP.AnalyticArcCover
section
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

-- ==== EHP.PolynomialLineCharts
section
open Polynomial MeasureTheory Filter Metric Topology
open scoped Topology ENNReal NNReal

end

-- ==== EHP.EndIntegrals
section
open MeasureTheory Filter Metric Asymptotics
open scoped Topology ENNReal NNReal

end

-- ==== EHP.LineLength
section
open Polynomial MeasureTheory Filter Metric
open scoped ENNReal NNReal Topology

end

-- ==== EHP.LineEnds
section
open Polynomial MeasureTheory Filter Metric
open scoped Topology ENNReal NNReal

end

-- ==== EHP.EndLengths
section
open Polynomial MeasureTheory Filter Metric
open scoped Topology ENNReal NNReal

end

-- ==== EHP.DeficitLimit
section
open Polynomial MeasureTheory Filter Metric Asymptotics
open scoped Topology ENNReal NNReal

end

-- ==== EHP.PolynomialCrofton
section
open Polynomial MeasureTheory Filter Metric Topology
open scoped Topology ENNReal NNReal

end

-- ==== EHP.ProjectionBounds
section
open Polynomial MeasureTheory Filter Metric Topology
open scoped Topology ENNReal NNReal

end

-- ==== EHP.IntersectionBounds
section
open Polynomial MeasureTheory Filter
open scoped Topology ENNReal NNReal

end

-- ==== EHP.SliceRolle
section
open Polynomial MeasureTheory Filter
open scoped Topology ENNReal NNReal

end

-- ==== EHP.ProjectionMeasurability
section
open Polynomial MeasureTheory Filter
open scoped Topology ENNReal NNReal

end

-- ==== EHP.ProjectedEnds
section
open Polynomial MeasureTheory Filter Metric Asymptotics
open scoped Topology ENNReal NNReal

end

-- ==== EHP.ProjectionDecomposition
section
open Polynomial MeasureTheory Filter Metric
open scoped Topology ENNReal NNReal

end

-- ==== EHP.ProjectedTail
section
open MeasureTheory Filter Metric Asymptotics
open scoped Topology ENNReal NNReal

end

-- ==== EHP.ProjectionReal
section
open Polynomial MeasureTheory Filter Metric
open scoped Topology ENNReal NNReal

end

-- ==== EHP.ProjectionDeficitLimit
section
open Polynomial MeasureTheory Filter Metric Asymptotics
open scoped Topology ENNReal NNReal

end

-- ==== EHP.InfiniteEnds
section
open Polynomial MeasureTheory Filter Metric
open scoped Topology ENNReal NNReal

end

-- ==== EHP.RootDirections
section
open Polynomial MeasureTheory Filter
open scoped Topology ENNReal NNReal

end

-- ==== EHP.TailIntersections
section
open Polynomial MeasureTheory Filter Metric Asymptotics
open scoped Topology ENNReal NNReal

end

-- ==== EHP.HalflineIntegrals
section
open MeasureTheory Filter
open scoped Topology ENNReal NNReal

end

-- ==== EHP.MissingIntersections
section
open MeasureTheory Filter
open scoped Topology ENNReal NNReal

end

-- ==== EHP.ProjectionDomination
section
open Polynomial MeasureTheory Filter Metric
open scoped Topology ENNReal NNReal

end

-- ==== EHP.AngularDeficitLimit
section
open Polynomial MeasureTheory Filter Metric Asymptotics
open scoped Topology ENNReal NNReal

end

-- ==== EHP.DeficitNonnegative
section
open Polynomial MeasureTheory Filter Metric Asymptotics
open scoped Topology ENNReal NNReal

end

-- ==== EHP.AffineDeficit
section
open Polynomial MeasureTheory Filter Metric
open scoped Topology ENNReal NNReal

end

-- ==== EHP.AffineNonnegative
section
open Polynomial MeasureTheory Filter Metric
open scoped Topology ENNReal NNReal

end

-- ==== EHP.DeficitCrofton
section
open Polynomial MeasureTheory Filter Metric
open scoped Topology ENNReal NNReal

end

-- ==== EHP.SliceCubic
section
open Polynomial MeasureTheory Filter
open scoped Topology ENNReal NNReal

end

-- ==== EHP.CubicDerivativeCoefficients
section
open Polynomial

end

-- ==== EHP.MonicIteratedDerivative
section
open Polynomial

namespace EHP

def monicIteratedDerivative (F : ℂ[X]) (k : ℕ) : ℂ[X] :=
  C (F.natDegree.descFactorial k : ℂ)⁻¹ * derivative^[k] F

theorem iterated_derivative_top_coeff (F : ℂ[X]) (hF : F.Monic)
    (k : ℕ) (hk : k ≤ F.natDegree) :
    (derivative^[k] F).coeff (F.natDegree-k) = (F.natDegree.descFactorial k : ℂ) := by
  rw [coeff_iterate_derivative, Nat.sub_add_cancel hk, hF.coeff_natDegree,
    nsmul_eq_mul, mul_one]

theorem monicIteratedDerivative_natDegree (F : ℂ[X]) (hF : F.Monic)
    (k : ℕ) (hk : k ≤ F.natDegree := by omega) :
    (monicIteratedDerivative F k).natDegree = F.natDegree-k := by
  have hc : (F.natDegree.descFactorial k : ℂ) ≠ 0 := by
    exact_mod_cast (Nat.descFactorial_pos.mpr hk).ne'
  rw [monicIteratedDerivative, natDegree_C_mul (inv_ne_zero hc)]
  apply natDegree_eq_of_le_of_coeff_ne_zero (natDegree_iterate_derivative F k)
  rw [iterated_derivative_top_coeff F hF k hk]
  exact hc

theorem monicIteratedDerivative_monic (F : ℂ[X]) (hF : F.Monic)
    (k : ℕ) (hk : k ≤ F.natDegree := by omega) : (monicIteratedDerivative F k).Monic := by
  have hc : (F.natDegree.descFactorial k : ℂ) ≠ 0 := by
    exact_mod_cast (Nat.descFactorial_pos.mpr hk).ne'
  change (monicIteratedDerivative F k).leadingCoeff = 1
  rw [← coeff_natDegree, monicIteratedDerivative_natDegree F hF k hk,
    monicIteratedDerivative, coeff_C_mul, iterated_derivative_top_coeff F hF k hk,
    inv_mul_cancel₀ hc]

end EHP
end

-- ==== EHP.SignedRootPowerSums
section
open Finset Polynomial

namespace EHP

/-- Descending coefficients extended by zero beyond the constant term. -/
def descendingCoeff (P : ℂ[X]) (m j : ℕ) : ℂ :=
  if j≤ m then P.coeff (m-j) else 0

private theorem descendingCoeff_eq_esymm (P : ℂ[X]) (hp : P.Monic)
    (m : ℕ) (hd : P.natDegree=m) (j : ℕ) :
    descendingCoeff P m j = (-1:ℂ)^j * P.roots.esymm j := by
  by_cases hj : j ≤ m
  · subst m
    rw [descendingCoeff,if_pos hj,
      Polynomial.coeff_eq_esymm_roots_of_splits (IsAlgClosed.splits P) (Nat.sub_le _ _),
      Nat.sub_sub_self hj,hp.leadingCoeff,one_mul]
  · have hcard := (IsAlgClosed.splits P).natDegree_eq_card_roots
    rw [descendingCoeff,if_neg hj,Multiset.esymm, Multiset.powersetCard_eq_empty j (by omega : P.roots.card< j)]
    simp [descendingCoeff]

/-- Newton's recurrence before taking norms. It includes powers above
the degree and counts every complex root with its multiplicity. -/
theorem signed_root_power_sum (P : ℂ[X]) (hp : P.Monic) (m : ℕ) (hd : P.natDegree=m)
    (ξ : Fin m → ℂ) (hξ : (List.ofFn ξ : Multiset ℂ)=P.roots) (k : ℕ) (hk : 0< k) :
    (∑ i, ξ i^k) = -(k:ℂ)*descendingCoeff P m k -
      ∑ j∈range (k-1), descendingCoeff P m (j+1)*(∑ i, ξ i^(k-(j+1))) := by
  classical
  have h := congrArg (fun q => (MvPolynomial.aeval ξ) q)
    (MvPolynomial.psum_eq_mul_esymm_sub_sum (Fin m) ℂ k hk)
  simp only [MvPolynomial.psum,map_mul,map_sum,map_natCast,map_pow,map_neg,map_one,map_sub,
    MvPolynomial.aeval_esymm_eq_multiset_esymm,Fin.univ_val_map,hξ,MvPolynomial.aeval_X] at h
  rw [h]
  have hlead : (-1:ℂ)^(k+1)*k*P.roots.esymm k= -(k:ℂ)*descendingCoeff P m k := by
    rw [descendingCoeff_eq_esymm P hp m hd k,pow_succ]
    ring
  rw [hlead]
  congr 1
  simp only [sum_filter,Nat.sum_antidiagonal_eq_sum_range_succ_mk,sum_range_succ,
    Set.mem_Ioo,lt_irrefl,and_false,ite_false,add_zero]
  conv_lhs => rw [show k=(k-1)+1 by omega,sum_range_succ']
  simp only [lt_irrefl,false_and,ite_false,add_zero,Nat.sub_add_cancel (by omega : 1≤ k)]
  apply sum_congr rfl
  intro j hj
  have hpos : 0< j+1 := by omega
  have hlt : j+1< k := by have := mem_range.mp hj; omega
  simp only [hpos,hlt,and_self,ite_true,descendingCoeff_eq_esymm P hp m hd]

/-- For critical-point power sums the descending coefficients in Newton's
identities are the coefficients of the monic first derivative. -/
def criticalNewtonCoeff (p : ℂ[X]) (n k : ℕ) : ℂ :=
  ((n-k:ℕ):ℂ)/(n:ℂ)*p.coeff (n-k)

theorem descendingCoeff_monic_derivative (p : ℂ[X]) (n : ℕ) (hn : 0< n)
    (hd : p.natDegree=n) (k : ℕ) :
    descendingCoeff (monicIteratedDerivative p 1) (n-1) k = criticalNewtonCoeff p n k := by
  by_cases hk : k≤ n-1
  · simp only [descendingCoeff,if_pos hk,criticalNewtonCoeff,monicIteratedDerivative,hd,
      Nat.descFactorial_one,Function.iterate_one,coeff_C_mul,coeff_derivative,
      ←Nat.cast_succ,show (n-1-k).succ=n-k by omega,show n-1-k+1=n-k by omega,div_eq_mul_inv]
    ring
  · simp [descendingCoeff,hk,criticalNewtonCoeff,Nat.sub_eq_zero_of_le (by omega : n≤ k)]

end EHP
end

-- ==== EHP.CollinearMixedMoments
section
open Complex Finset
open scoped ComplexConjugate

end

-- ==== EHP.ReflectedRootProduct
section
open Complex Polynomial Finset Metric
open scoped ComplexConjugate

end

-- ==== EHP.RootModuliMixedMoment
section
open Finset Complex Polynomial
open scoped ComplexConjugate

end

-- ==== EHP.CollinearRootGram
section
open Finset Complex Polynomial
open scoped ComplexConjugate

end

-- ==== EHP.CollinearVariance
section
open Finset Complex

namespace EHP

/-- The first two power sums of polynomial samples expressed in the power
sums of their arguments. The coefficients and values may be complex. -/
theorem polynomial_sample_power_sums {m : ℕ} (ξ v : Fin m → ℂ)
    (s : Finset ℕ) (b : ℕ → ℂ) (hv : ∀ i, v i=∑ j∈s, b j*ξ i^j) :
    (∑ i, v i) = (∑ j∈s, b j*(∑ i, ξ i^j)) ∧
    (∑ i, (v i)^2) = ∑ j∈s, ∑ k∈s, (b j*b k)*(∑ i, ξ i^(j+k)) := by
  constructor
  ·
    simp only [hv,mul_sum]
    rw [sum_comm]
  · have he (i : Fin m) : (v i)^2 = ∑ j∈s, ∑ k∈s, (b j*b k)*ξ i^(j+k) := by
      rw [hv,sq,sum_mul]
      apply sum_congr rfl
      intro j _
      rw [mul_sum]
      exact sum_congr rfl fun k _ => by rw [pow_add]; ring
    simp_rw [he]
    rw [sum_comm]
    apply sum_congr rfl
    intro j _
    rw [sum_comm]
    apply sum_congr rfl
    intro k _
    rw [mul_sum]

end EHP
end

-- ==== EHP.DeficitTranslation
section
open Polynomial MeasureTheory Filter
open scoped Topology ENNReal NNReal

end

-- ==== EHP.AngularInvariance
section
open MeasureTheory Filter
open scoped Topology ENNReal NNReal

end

-- ==== EHP.AffineCrofton
section
open Polynomial MeasureTheory Filter
open scoped Topology ENNReal NNReal

end

-- ==== EHP.QuarticCharts
section
end

-- ==== EHP.QuarticPolynomial
section
open Polynomial

end

-- ==== EHP.AffinePolynomial
section
open Polynomial

end

-- ==== EHP.ProjectionScaling
section
open Polynomial MeasureTheory
open scoped ENNReal

end

-- ==== EHP.AffineLineScaling
section
open Polynomial MeasureTheory
open scoped ENNReal

end

-- ==== EHP.CollinearCriticalValues
section
open Polynomial

end

-- ==== EHP.FiniteCriticalCoefficientCriterion
section
open Polynomial Complex Finset Metric Set

namespace EHP

/-- At a critical point, subtracting the normalized derivative times the
variable eliminates the leading term from the value. -/
theorem eval_sub_constant_at_critical_point (F : ℂ[X]) (n : ℕ) (hn : 0< n)
    (hdeg : F.natDegree≤ n) (z : ℂ) (hz : F.derivative.eval z=0) :
    F.eval z-F.coeff 0 =
      ∑ j∈range (n-1), (1-((j+1:ℕ):ℂ)/(n:ℂ))*F.coeff (j+1)*z^(j+1) := by
  let P := F-C (F.coeff 0)-C (n:ℂ)⁻¹*X*F.derivative
  have hPn : P.natDegree≤ n := by
    apply (natDegree_sub_le _ _).trans (max_le ?_ ?_)
    · exact (natDegree_sub_le _ _).trans (max_le hdeg (by simp))
    · apply natDegree_mul_le.trans
      have hX := natDegree_C_mul_le (n:ℂ)⁻¹ (X:ℂ[X])
      have hD := (natDegree_derivative_le F).trans (Nat.sub_le_sub_right hdeg 1)
      rw [natDegree_X] at hX
      omega
  have h₀ : P.coeff 0=0 := by
    simp only [P,coeff_sub,coeff_C_zero,sub_self,mul_assoc,coeff_C_mul,coeff_X_mul_zero,mul_zero]
  have hpos (j : ℕ) : P.coeff (j+1)=(1-((j+1:ℕ):ℂ)/(n:ℂ))*F.coeff (j+1) := by
    simp only [P,coeff_sub,coeff_C_succ,sub_zero,mul_assoc,coeff_C_mul,coeff_X_mul,
      coeff_derivative,Nat.cast_succ,div_eq_mul_inv]
    ring
  have hn₀ : (n:ℂ)≠0 := by exact_mod_cast hn.ne'
  have htop : P.coeff n=0 := by
    obtain ⟨a,ha⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
    change n=a+1 at ha
    rw [ha,hpos,←ha,div_self hn₀,sub_self,zero_mul]
  have he := Polynomial.eval_eq_sum_range' (p:=P) (hPn.trans_lt (Nat.lt_succ_self n)) z
  rw [sum_range_succ,htop,zero_mul,add_zero,show n=n-1+1 by omega,sum_range_succ',h₀,zero_mul,add_zero] at he
  simp only [hpos] at he
  simpa only [P,eval_sub,eval_C,eval_mul,hz,mul_zero,sub_zero] using he

end EHP
end

-- ==== EHP.ProjectiveArgument
section
open MeasureTheory Filter Set
open scoped Topology ENNReal NNReal

end

-- ==== EHP.DeficitLowerBounds
section
open Polynomial MeasureTheory Filter
open scoped Topology ENNReal NNReal

end

-- ==== EHP.GeneralSlices
section
open Polynomial MeasureTheory Filter
open scoped Topology ENNReal NNReal

end

-- ==== EHP.PolynomialAngleVariation
section
open Polynomial MeasureTheory Filter Set
open scoped Topology ENNReal NNReal

end

-- ==== EHP.RootArgumentIntegral
section
open Polynomial MeasureTheory Filter Set ProbabilityTheory
open scoped Topology ENNReal NNReal

end

-- ==== EHP.ZeroCountMeasurability
section
open MeasureTheory Filter Set
open scoped Topology ENNReal NNReal

end

-- ==== EHP.DirectionalRootDefect
section
open Polynomial MeasureTheory Filter Set
open scoped Topology ENNReal NNReal

end

-- ==== EHP.RootEnumeration
section
open Polynomial MeasureTheory Filter Set
open scoped Topology ENNReal NNReal

namespace EHP

theorem exists_root_enumeration (P : ℂ[X]) :
    ∃ ξ : Fin P.natDegree → ℂ, (List.ofFn ξ : Multiset ℂ) = P.roots := by
  let L := P.roots.toList
  have hl : L.length = P.natDegree := by
    simp only [L, Multiset.length_toList, ← (IsAlgClosed.splits P).natDegree_eq_card_roots]
  let ξ : Fin P.natDegree → ℂ := fun i => L.get (Fin.cast hl.symm i)
  refine ⟨ξ, ?_⟩
  have he : List.ofFn ξ = L := by
    apply List.ext_getElem
    · simp [hl]
    · intro i hi hj
      simp [ξ, List.get_eq_getElem]
  rw [he]
  exact Multiset.coe_toList _

theorem root_enumeration_eval_eq_zero (P : ℂ[X]) {m : ℕ} (ξ : Fin m → ℂ)
    (hξ : (List.ofFn ξ : Multiset ℂ) = P.roots) (j : Fin m) : P.eval (ξ j) = 0 := by
  apply Polynomial.isRoot_of_mem_roots
  rw [← hξ]
  simp only [Multiset.mem_coe, List.mem_ofFn]
  exact ⟨j, rfl⟩

end EHP
end

-- ==== EHP.CollinearCriticalMomentTests
section
open Finset Polynomial Complex Metric

namespace EHP

/-- The coefficient left at order j after subtracting z F'(z)/n. -/
def reducedCriticalCoeff (F : ℂ[X]) (n j : ℕ) : ℂ :=
  (1-(j:ℂ)/(n:ℂ))*F.coeff j

theorem critical_value_as_reduced_sum (F : ℂ[X]) {n : ℕ} (hd : F.natDegree=n)
    (ζ : ℂ) (hζ : IsCriticalPoint F ζ) (hn : 0< n := by omega) :
    F.eval ζ-F.coeff 0 = ∑ j∈Ico 1 n, reducedCriticalCoeff F n j * ζ^j := by
  rw [sum_Ico_eq_sum_range]
  simpa only [reducedCriticalCoeff,Nat.add_comm 1] using
    eval_sub_constant_at_critical_point F n hn hd.le ζ hζ

end EHP
end

-- ==== chunk work/crit_part.lean
section
open Polynomial Complex Filter Metric Set Finset
open scoped Topology BigOperators

namespace EHP

theorem exists_critical_value_first_moment (p : ℂ[X]) (n : ℕ) (hn : 2≤ n)
    (hp : p.Monic) (hd : p.natDegree=n) :
    ∃ (ζ : Fin (n-1) → ℂ) (S : ℕ → ℂ), (∀ i, IsCriticalPoint p (ζ i)) ∧
      (∀ k, 0< k → S k= -(k:ℂ)*criticalNewtonCoeff p n k -
        ∑ j∈range (k-1), criticalNewtonCoeff p n (j+1)*S (k-(j+1))) ∧
      (∑ i, p.eval (ζ i)) = ((n-1:ℕ):ℂ)*p.coeff 0+
        ∑ j∈Ico 1 n, reducedCriticalCoeff p n j*S j := by
  classical
  let P := monicIteratedDerivative p 1
  have hP : P.Monic := monicIteratedDerivative_monic p hp 1
  have hdeg : P.natDegree=n-1 := (monicIteratedDerivative_natDegree p hp 1).trans (by rw [hd])
  have hh := exists_root_enumeration P
  rw [hdeg] at hh
  obtain ⟨ζ,hζ⟩ := hh
  let S (k : ℕ) : ℂ := ∑ i, ζ i^k
  have hcrit (i : Fin (n-1)) : IsCriticalPoint p (ζ i) := by
    have h := root_enumeration_eval_eq_zero P ζ hζ i
    have hpos : (n:ℂ)≠0 := by exact_mod_cast (by omega : n≠0)
    simpa [P,monicIteratedDerivative,hd,hpos,IsCriticalPoint] using h
  refine ⟨ζ,S,hcrit,?_,?_⟩
  · intro k hk
    have h := signed_root_power_sum P hP (n-1) hdeg ζ hζ k hk
    simpa only [P,S,descendingCoeff_monic_derivative p n (by omega) hd] using h
  · have h := (polynomial_sample_power_sums ζ (fun i => p.eval (ζ i)-p.coeff 0)
      (Ico 1 n) (reducedCriticalCoeff p n)
      (fun i => critical_value_as_reduced_sum p hd _ (hcrit i))).1
    rw [Finset.sum_sub_distrib] at h
    simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at h
    change _ = _ + ∑ j∈Ico 1 n, reducedCriticalCoeff p n j * ∑ i, ζ i^j
    linear_combination h

end EHP
end

-- ==== chunk work/deg9_part.lean
section
open Polynomial Finset

namespace EHP.Certificates.ExteriorTrace

def remainder9 (h : ℕ → ℂ) : ℂ :=
  (h 2)*(h 7) + (h 3)*(h 6) + (h 4)*(h 5) - (h 2)^2*(h 5) - 2*(h 2)*(h 3)*(h 4) - (h 3)^3/3 + (h 2)^3*(h 3)

/-- Exact first moment identity for the square root of the inverse derivative. -/
theorem identity9 (p : ℂ[X]) (hp : p.Monic) (hd : p.natDegree=9)
    (hc : p.coeff 8=0) (G U : PowerSeries ℂ) (S : ℕ → ℂ)
    (g0 : PowerSeries.coeff 0 G=1) (g1 : PowerSeries.coeff 1 G=0)
    (u0 : PowerSeries.coeff 0 U=1)
    (hsqrt : ∀ k, PowerSeries.coeff k (U^2)=(1-(k:ℂ))*PowerSeries.coeff k G)
    (he : ∀ k, (∑ j∈range (9+1), p.coeff j *
      (if 9-j≤ k then PowerSeries.coeff (k-(9-j)) (G^j) else 0)) =
      PowerSeries.coeff k (1:PowerSeries ℂ))
    (hs : ∀ k, 0< k → S k= -(k:ℂ)*criticalNewtonCoeff p 9 k -
      ∑ j∈range (k-1), criticalNewtonCoeff p 9 (j+1)*S (k-(j+1))) :
    PowerSeries.coeff 9 U =
      (8*p.coeff 0 + ∑ j∈Ico 1 9, reducedCriticalCoeff p 9 j*S j)/18 +
        remainder9 (fun j => PowerSeries.coeff j U) := by
  let g (j : ℕ) := PowerSeries.coeff j G
  let h (j : ℕ) := PowerSeries.coeff j U
  have htop : p.coeff 9=1 := hd ▸ hp.coeff_natDegree
  have pw (m k : ℕ) : PowerSeries.coeff k (G^(m+1)) =
      ∑ j∈range (k+1), PowerSeries.coeff j (G^m)*PowerSeries.coeff (k-j) G := by
    rw [pow_succ,PowerSeries.coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  have q2_0 : PowerSeries.coeff 0 (G^2) = 1 := by
    rw [pw 1 0]
    norm_num [Finset.sum_range_succ,pow_one,g0,g1]
    <;> dsimp only [g]
    <;> ring
  have q2_1 : PowerSeries.coeff 1 (G^2) = 0 := by
    rw [pw 1 1]
    norm_num [Finset.sum_range_succ,pow_one,g0,g1]
    <;> dsimp only [g]
    <;> ring
  have q2_2 : PowerSeries.coeff 2 (G^2) = 2*(g 2) := by
    rw [pw 1 2]
    norm_num [Finset.sum_range_succ,pow_one,g0,g1]
    <;> dsimp only [g]
    <;> ring
  have q2_3 : PowerSeries.coeff 3 (G^2) = 2*(g 3) := by
    rw [pw 1 3]
    norm_num [Finset.sum_range_succ,pow_one,g0,g1]
    <;> dsimp only [g]
    <;> ring
  have q2_4 : PowerSeries.coeff 4 (G^2) = 2*(g 4) + (g 2)^2 := by
    rw [pw 1 4]
    norm_num [Finset.sum_range_succ,pow_one,g0,g1]
    <;> dsimp only [g]
    <;> ring
  have q2_5 : PowerSeries.coeff 5 (G^2) = 2*(g 5) + 2*(g 2)*(g 3) := by
    rw [pw 1 5]
    norm_num [Finset.sum_range_succ,pow_one,g0,g1]
    <;> dsimp only [g]
    <;> ring
  have q2_6 : PowerSeries.coeff 6 (G^2) = 2*(g 6) + 2*(g 2)*(g 4) + (g 3)^2 := by
    rw [pw 1 6]
    norm_num [Finset.sum_range_succ,pow_one,g0,g1]
    <;> dsimp only [g]
    <;> ring
  have q2_7 : PowerSeries.coeff 7 (G^2) = 2*(g 7) + 2*(g 2)*(g 5) + 2*(g 3)*(g 4) := by
    rw [pw 1 7]
    norm_num [Finset.sum_range_succ,pow_one,g0,g1]
    <;> dsimp only [g]
    <;> ring
  have q2_8 : PowerSeries.coeff 8 (G^2) = 2*(g 8) + 2*(g 2)*(g 6) + 2*(g 3)*(g 5) + (g 4)^2 := by
    rw [pw 1 8]
    norm_num [Finset.sum_range_succ,pow_one,g0,g1]
    <;> dsimp only [g]
    <;> ring
  have q2_9 : PowerSeries.coeff 9 (G^2) = 2*(g 9) + 2*(g 2)*(g 7) + 2*(g 3)*(g 6) + 2*(g 4)*(g 5) := by
    rw [pw 1 9]
    norm_num [Finset.sum_range_succ,pow_one,g0,g1]
    <;> dsimp only [g]
    <;> ring
  have q3_0 : PowerSeries.coeff 0 (G^3) = 1 := by
    rw [pw 2 0]
    norm_num [Finset.sum_range_succ,pow_one,g0,g1,q2_0]
    <;> dsimp only [g]
    <;> ring
  have q3_1 : PowerSeries.coeff 1 (G^3) = 0 := by
    rw [pw 2 1]
    norm_num [Finset.sum_range_succ,pow_one,g0,g1,q2_0,q2_1]
    <;> dsimp only [g]
    <;> ring
  have q3_2 : PowerSeries.coeff 2 (G^3) = 3*(g 2) := by
    rw [pw 2 2]
    norm_num [Finset.sum_range_succ,pow_one,g0,g1,q2_0,q2_1,q2_2]
    <;> dsimp only [g]
    <;> ring
  have q3_3 : PowerSeries.coeff 3 (G^3) = 3*(g 3) := by
    rw [pw 2 3]
    norm_num [Finset.sum_range_succ,pow_one,g0,g1,q2_0,q2_1,q2_2,q2_3]
    <;> dsimp only [g]
    <;> ring
  have q3_4 : PowerSeries.coeff 4 (G^3) = 3*(g 4) + 3*(g 2)^2 := by
    rw [pw 2 4]
    norm_num [Finset.sum_range_succ,pow_one,g0,g1,q2_0,q2_1,q2_2,q2_3,q2_4]
    <;> dsimp only [g]
    <;> ring
  have q3_5 : PowerSeries.coeff 5 (G^3) = 3*(g 5) + 6*(g 2)*(g 3) := by
    rw [pw 2 5]
    norm_num [Finset.sum_range_succ,pow_one,g0,g1,q2_0,q2_1,q2_2,q2_3,q2_4,q2_5]
    <;> dsimp only [g]
    <;> ring
  have q3_6 : PowerSeries.coeff 6 (G^3) = 3*(g 6) + 6*(g 2)*(g 4) + 3*(g 3)^2 + (g 2)^3 := by
    rw [pw 2 6]
    norm_num [Finset.sum_range_succ,pow_one,g0,g1,q2_0,q2_1,q2_2,q2_3,q2_4,q2_5,q2_6]
    <;> dsimp only [g]
    <;> ring
  have q3_7 : PowerSeries.coeff 7 (G^3) = 3*(g 7) + 6*(g 2)*(g 5) + 6*(g 3)*(g 4) + 3*(g 2)^2*(g 3) := by
    rw [pw 2 7]
    norm_num [Finset.sum_range_succ,pow_one,g0,g1,q2_0,q2_1,q2_2,q2_3,q2_4,q2_5,q2_6,q2_7]
    <;> dsimp only [g]
    <;> ring
  have q3_8 : PowerSeries.coeff 8 (G^3) = 3*(g 8) + 6*(g 2)*(g 6) + 6*(g 3)*(g 5) + 3*(g 4)^2 + 3*(g 2)^2*(g 4) + 3*(g 2)*(g 3)^2 := by
    rw [pw 2 8]
    norm_num [Finset.sum_range_succ,pow_one,g0,g1,q2_0,q2_1,q2_2,q2_3,q2_4,q2_5,q2_6,q2_7,q2_8]
    <;> dsimp only [g]
    <;> ring
  have q3_9 : PowerSeries.coeff 9 (G^3) = 3*(g 9) + 6*(g 2)*(g 7) + 6*(g 3)*(g 6) + 6*(g 4)*(g 5) + 3*(g 2)^2*(g 5) + 6*(g 2)*(g 3)*(g 4) + (g 3)^3 := by
    rw [pw 2 9]
    norm_num [Finset.sum_range_succ,pow_one,g0,g1,q2_0,q2_1,q2_2,q2_3,q2_4,q2_5,q2_6,q2_7,q2_8,q2_9]
    <;> dsimp only [g]
    <;> ring
  have q4_0 : PowerSeries.coeff 0 (G^4) = 1 := by
    rw [pw 3 0]
    norm_num [Finset.sum_range_succ,pow_one,g0,g1,q3_0]
    <;> dsimp only [g]
    <;> ring
  have q4_1 : PowerSeries.coeff 1 (G^4) = 0 := by
    rw [pw 3 1]
    norm_num [Finset.sum_range_succ,pow_one,g0,g1,q3_0,q3_1]
    <;> dsimp only [g]
    <;> ring
  have q4_2 : PowerSeries.coeff 2 (G^4) = 4*(g 2) := by
    rw [pw 3 2]
    norm_num [Finset.sum_range_succ,pow_one,g0,g1,q3_0,q3_1,q3_2]
    <;> dsimp only [g]
    <;> ring
  have q4_3 : PowerSeries.coeff 3 (G^4) = 4*(g 3) := by
    rw [pw 3 3]
    norm_num [Finset.sum_range_succ,pow_one,g0,g1,q3_0,q3_1,q3_2,q3_3]
    <;> dsimp only [g]
    <;> ring
  have q4_4 : PowerSeries.coeff 4 (G^4) = 4*(g 4) + 6*(g 2)^2 := by
    rw [pw 3 4]
    norm_num [Finset.sum_range_succ,pow_one,g0,g1,q3_0,q3_1,q3_2,q3_3,q3_4]
    <;> dsimp only [g]
    <;> ring
  have q4_5 : PowerSeries.coeff 5 (G^4) = 4*(g 5) + 12*(g 2)*(g 3) := by
    rw [pw 3 5]
    norm_num [Finset.sum_range_succ,pow_one,g0,g1,q3_0,q3_1,q3_2,q3_3,q3_4,q3_5]
    <;> dsimp only [g]
    <;> ring
  have q4_6 : PowerSeries.coeff 6 (G^4) = 4*(g 6) + 12*(g 2)*(g 4) + 6*(g 3)^2 + 4*(g 2)^3 := by
    rw [pw 3 6]
    norm_num [Finset.sum_range_succ,pow_one,g0,g1,q3_0,q3_1,q3_2,q3_3,q3_4,q3_5,q3_6]
    <;> dsimp only [g]
    <;> ring
  have q4_7 : PowerSeries.coeff 7 (G^4) = 4*(g 7) + 12*(g 2)*(g 5) + 12*(g 3)*(g 4) + 12*(g 2)^2*(g 3) := by
    rw [pw 3 7]
    norm_num [Finset.sum_range_succ,pow_one,g0,g1,q3_0,q3_1,q3_2,q3_3,q3_4,q3_5,q3_6,q3_7]
    <;> dsimp only [g]
    <;> ring
  have q4_8 : PowerSeries.coeff 8 (G^4) = 4*(g 8) + 12*(g 2)*(g 6) + 12*(g 3)*(g 5) + 6*(g 4)^2 + 12*(g 2)^2*(g 4) + 12*(g 2)*(g 3)^2 + (g 2)^4 := by
    rw [pw 3 8]
    norm_num [Finset.sum_range_succ,pow_one,g0,g1,q3_0,q3_1,q3_2,q3_3,q3_4,q3_5,q3_6,q3_7,q3_8]
    <;> dsimp only [g]
    <;> ring
  have q4_9 : PowerSeries.coeff 9 (G^4) = 4*(g 9) + 12*(g 2)*(g 7) + 12*(g 3)*(g 6) + 12*(g 4)*(g 5) + 12*(g 2)^2*(g 5) + 24*(g 2)*(g 3)*(g 4) + 4*(g 3)^3 + 4*(g 2)^3*(g 3) := by
    rw [pw 3 9]
    norm_num [Finset.sum_range_succ,pow_one,g0,g1,q3_0,q3_1,q3_2,q3_3,q3_4,q3_5,q3_6,q3_7,q3_8,q3_9]
    <;> dsimp only [g]
    <;> ring
  have q5_0 : PowerSeries.coeff 0 (G^5) = 1 := by
    rw [pw 4 0]
    norm_num [Finset.sum_range_succ,pow_one,g0,g1,q4_0]
    <;> dsimp only [g]
    <;> ring
  have q5_1 : PowerSeries.coeff 1 (G^5) = 0 := by
    rw [pw 4 1]
    norm_num [Finset.sum_range_succ,pow_one,g0,g1,q4_0,q4_1]
    <;> dsimp only [g]
    <;> ring
  have q5_2 : PowerSeries.coeff 2 (G^5) = 5*(g 2) := by
    rw [pw 4 2]
    norm_num [Finset.sum_range_succ,pow_one,g0,g1,q4_0,q4_1,q4_2]
    <;> dsimp only [g]
    <;> ring
  have q5_3 : PowerSeries.coeff 3 (G^5) = 5*(g 3) := by
    rw [pw 4 3]
    norm_num [Finset.sum_range_succ,pow_one,g0,g1,q4_0,q4_1,q4_2,q4_3]
    <;> dsimp only [g]
    <;> ring
  have q5_4 : PowerSeries.coeff 4 (G^5) = 5*(g 4) + 10*(g 2)^2 := by
    rw [pw 4 4]
    norm_num [Finset.sum_range_succ,pow_one,g0,g1,q4_0,q4_1,q4_2,q4_3,q4_4]
    <;> dsimp only [g]
    <;> ring
  have q5_5 : PowerSeries.coeff 5 (G^5) = 5*(g 5) + 20*(g 2)*(g 3) := by
    rw [pw 4 5]
    norm_num [Finset.sum_range_succ,pow_one,g0,g1,q4_0,q4_1,q4_2,q4_3,q4_4,q4_5]
    <;> dsimp only [g]
    <;> ring
  have q5_6 : PowerSeries.coeff 6 (G^5) = 5*(g 6) + 20*(g 2)*(g 4) + 10*(g 3)^2 + 10*(g 2)^3 := by
    rw [pw 4 6]
    norm_num [Finset.sum_range_succ,pow_one,g0,g1,q4_0,q4_1,q4_2,q4_3,q4_4,q4_5,q4_6]
    <;> dsimp only [g]
    <;> ring
  have q5_7 : PowerSeries.coeff 7 (G^5) = 5*(g 7) + 20*(g 2)*(g 5) + 20*(g 3)*(g 4) + 30*(g 2)^2*(g 3) := by
    rw [pw 4 7]
    norm_num [Finset.sum_range_succ,pow_one,g0,g1,q4_0,q4_1,q4_2,q4_3,q4_4,q4_5,q4_6,q4_7]
    <;> dsimp only [g]
    <;> ring
  have q5_8 : PowerSeries.coeff 8 (G^5) = 5*(g 8) + 20*(g 2)*(g 6) + 20*(g 3)*(g 5) + 10*(g 4)^2 + 30*(g 2)^2*(g 4) + 30*(g 2)*(g 3)^2 + 5*(g 2)^4 := by
    rw [pw 4 8]
    norm_num [Finset.sum_range_succ,pow_one,g0,g1,q4_0,q4_1,q4_2,q4_3,q4_4,q4_5,q4_6,q4_7,q4_8]
    <;> dsimp only [g]
    <;> ring
  have q5_9 : PowerSeries.coeff 9 (G^5) = 5*(g 9) + 20*(g 2)*(g 7) + 20*(g 3)*(g 6) + 20*(g 4)*(g 5) + 30*(g 2)^2*(g 5) + 60*(g 2)*(g 3)*(g 4) + 10*(g 3)^3 + 20*(g 2)^3*(g 3) := by
    rw [pw 4 9]
    norm_num [Finset.sum_range_succ,pow_one,g0,g1,q4_0,q4_1,q4_2,q4_3,q4_4,q4_5,q4_6,q4_7,q4_8,q4_9]
    <;> dsimp only [g]
    <;> ring
  have q6_0 : PowerSeries.coeff 0 (G^6) = 1 := by
    rw [pw 5 0]
    norm_num [Finset.sum_range_succ,pow_one,g0,g1,q5_0]
    <;> dsimp only [g]
    <;> ring
  have q6_1 : PowerSeries.coeff 1 (G^6) = 0 := by
    rw [pw 5 1]
    norm_num [Finset.sum_range_succ,pow_one,g0,g1,q5_0,q5_1]
    <;> dsimp only [g]
    <;> ring
  have q6_2 : PowerSeries.coeff 2 (G^6) = 6*(g 2) := by
    rw [pw 5 2]
    norm_num [Finset.sum_range_succ,pow_one,g0,g1,q5_0,q5_1,q5_2]
    <;> dsimp only [g]
    <;> ring
  have q6_3 : PowerSeries.coeff 3 (G^6) = 6*(g 3) := by
    rw [pw 5 3]
    norm_num [Finset.sum_range_succ,pow_one,g0,g1,q5_0,q5_1,q5_2,q5_3]
    <;> dsimp only [g]
    <;> ring
  have q6_4 : PowerSeries.coeff 4 (G^6) = 6*(g 4) + 15*(g 2)^2 := by
    rw [pw 5 4]
    norm_num [Finset.sum_range_succ,pow_one,g0,g1,q5_0,q5_1,q5_2,q5_3,q5_4]
    <;> dsimp only [g]
    <;> ring
  have q6_5 : PowerSeries.coeff 5 (G^6) = 6*(g 5) + 30*(g 2)*(g 3) := by
    rw [pw 5 5]
    norm_num [Finset.sum_range_succ,pow_one,g0,g1,q5_0,q5_1,q5_2,q5_3,q5_4,q5_5]
    <;> dsimp only [g]
    <;> ring
  have q6_6 : PowerSeries.coeff 6 (G^6) = 6*(g 6) + 30*(g 2)*(g 4) + 15*(g 3)^2 + 20*(g 2)^3 := by
    rw [pw 5 6]
    norm_num [Finset.sum_range_succ,pow_one,g0,g1,q5_0,q5_1,q5_2,q5_3,q5_4,q5_5,q5_6]
    <;> dsimp only [g]
    <;> ring
  have q6_7 : PowerSeries.coeff 7 (G^6) = 6*(g 7) + 30*(g 2)*(g 5) + 30*(g 3)*(g 4) + 60*(g 2)^2*(g 3) := by
    rw [pw 5 7]
    norm_num [Finset.sum_range_succ,pow_one,g0,g1,q5_0,q5_1,q5_2,q5_3,q5_4,q5_5,q5_6,q5_7]
    <;> dsimp only [g]
    <;> ring
  have q6_8 : PowerSeries.coeff 8 (G^6) = 6*(g 8) + 30*(g 2)*(g 6) + 30*(g 3)*(g 5) + 15*(g 4)^2 + 60*(g 2)^2*(g 4) + 60*(g 2)*(g 3)^2 + 15*(g 2)^4 := by
    rw [pw 5 8]
    norm_num [Finset.sum_range_succ,pow_one,g0,g1,q5_0,q5_1,q5_2,q5_3,q5_4,q5_5,q5_6,q5_7,q5_8]
    <;> dsimp only [g]
    <;> ring
  have q6_9 : PowerSeries.coeff 9 (G^6) = 6*(g 9) + 30*(g 2)*(g 7) + 30*(g 3)*(g 6) + 30*(g 4)*(g 5) + 60*(g 2)^2*(g 5) + 120*(g 2)*(g 3)*(g 4) + 20*(g 3)^3 + 60*(g 2)^3*(g 3) := by
    rw [pw 5 9]
    norm_num [Finset.sum_range_succ,pow_one,g0,g1,q5_0,q5_1,q5_2,q5_3,q5_4,q5_5,q5_6,q5_7,q5_8,q5_9]
    <;> dsimp only [g]
    <;> ring
  have q7_0 : PowerSeries.coeff 0 (G^7) = 1 := by
    rw [pw 6 0]
    norm_num [Finset.sum_range_succ,pow_one,g0,g1,q6_0]
    <;> dsimp only [g]
    <;> ring
  have q7_1 : PowerSeries.coeff 1 (G^7) = 0 := by
    rw [pw 6 1]
    norm_num [Finset.sum_range_succ,pow_one,g0,g1,q6_0,q6_1]
    <;> dsimp only [g]
    <;> ring
  have q7_2 : PowerSeries.coeff 2 (G^7) = 7*(g 2) := by
    rw [pw 6 2]
    norm_num [Finset.sum_range_succ,pow_one,g0,g1,q6_0,q6_1,q6_2]
    <;> dsimp only [g]
    <;> ring
  have q7_3 : PowerSeries.coeff 3 (G^7) = 7*(g 3) := by
    rw [pw 6 3]
    norm_num [Finset.sum_range_succ,pow_one,g0,g1,q6_0,q6_1,q6_2,q6_3]
    <;> dsimp only [g]
    <;> ring
  have q7_4 : PowerSeries.coeff 4 (G^7) = 7*(g 4) + 21*(g 2)^2 := by
    rw [pw 6 4]
    norm_num [Finset.sum_range_succ,pow_one,g0,g1,q6_0,q6_1,q6_2,q6_3,q6_4]
    <;> dsimp only [g]
    <;> ring
  have q7_5 : PowerSeries.coeff 5 (G^7) = 7*(g 5) + 42*(g 2)*(g 3) := by
    rw [pw 6 5]
    norm_num [Finset.sum_range_succ,pow_one,g0,g1,q6_0,q6_1,q6_2,q6_3,q6_4,q6_5]
    <;> dsimp only [g]
    <;> ring
  have q7_6 : PowerSeries.coeff 6 (G^7) = 7*(g 6) + 42*(g 2)*(g 4) + 21*(g 3)^2 + 35*(g 2)^3 := by
    rw [pw 6 6]
    norm_num [Finset.sum_range_succ,pow_one,g0,g1,q6_0,q6_1,q6_2,q6_3,q6_4,q6_5,q6_6]
    <;> dsimp only [g]
    <;> ring
  have q7_7 : PowerSeries.coeff 7 (G^7) = 7*(g 7) + 42*(g 2)*(g 5) + 42*(g 3)*(g 4) + 105*(g 2)^2*(g 3) := by
    rw [pw 6 7]
    norm_num [Finset.sum_range_succ,pow_one,g0,g1,q6_0,q6_1,q6_2,q6_3,q6_4,q6_5,q6_6,q6_7]
    <;> dsimp only [g]
    <;> ring
  have q7_8 : PowerSeries.coeff 8 (G^7) = 7*(g 8) + 42*(g 2)*(g 6) + 42*(g 3)*(g 5) + 21*(g 4)^2 + 105*(g 2)^2*(g 4) + 105*(g 2)*(g 3)^2 + 35*(g 2)^4 := by
    rw [pw 6 8]
    norm_num [Finset.sum_range_succ,pow_one,g0,g1,q6_0,q6_1,q6_2,q6_3,q6_4,q6_5,q6_6,q6_7,q6_8]
    <;> dsimp only [g]
    <;> ring
  have q7_9 : PowerSeries.coeff 9 (G^7) = 7*(g 9) + 42*(g 2)*(g 7) + 42*(g 3)*(g 6) + 42*(g 4)*(g 5) + 105*(g 2)^2*(g 5) + 210*(g 2)*(g 3)*(g 4) + 35*(g 3)^3 + 140*(g 2)^3*(g 3) := by
    rw [pw 6 9]
    norm_num [Finset.sum_range_succ,pow_one,g0,g1,q6_0,q6_1,q6_2,q6_3,q6_4,q6_5,q6_6,q6_7,q6_8,q6_9]
    <;> dsimp only [g]
    <;> ring
  have q8_0 : PowerSeries.coeff 0 (G^8) = 1 := by
    rw [pw 7 0]
    norm_num [Finset.sum_range_succ,pow_one,g0,g1,q7_0]
    <;> dsimp only [g]
    <;> ring
  have q8_1 : PowerSeries.coeff 1 (G^8) = 0 := by
    rw [pw 7 1]
    norm_num [Finset.sum_range_succ,pow_one,g0,g1,q7_0,q7_1]
    <;> dsimp only [g]
    <;> ring
  have q8_2 : PowerSeries.coeff 2 (G^8) = 8*(g 2) := by
    rw [pw 7 2]
    norm_num [Finset.sum_range_succ,pow_one,g0,g1,q7_0,q7_1,q7_2]
    <;> dsimp only [g]
    <;> ring
  have q8_3 : PowerSeries.coeff 3 (G^8) = 8*(g 3) := by
    rw [pw 7 3]
    norm_num [Finset.sum_range_succ,pow_one,g0,g1,q7_0,q7_1,q7_2,q7_3]
    <;> dsimp only [g]
    <;> ring
  have q8_4 : PowerSeries.coeff 4 (G^8) = 8*(g 4) + 28*(g 2)^2 := by
    rw [pw 7 4]
    norm_num [Finset.sum_range_succ,pow_one,g0,g1,q7_0,q7_1,q7_2,q7_3,q7_4]
    <;> dsimp only [g]
    <;> ring
  have q8_5 : PowerSeries.coeff 5 (G^8) = 8*(g 5) + 56*(g 2)*(g 3) := by
    rw [pw 7 5]
    norm_num [Finset.sum_range_succ,pow_one,g0,g1,q7_0,q7_1,q7_2,q7_3,q7_4,q7_5]
    <;> dsimp only [g]
    <;> ring
  have q8_6 : PowerSeries.coeff 6 (G^8) = 8*(g 6) + 56*(g 2)*(g 4) + 28*(g 3)^2 + 56*(g 2)^3 := by
    rw [pw 7 6]
    norm_num [Finset.sum_range_succ,pow_one,g0,g1,q7_0,q7_1,q7_2,q7_3,q7_4,q7_5,q7_6]
    <;> dsimp only [g]
    <;> ring
  have q8_7 : PowerSeries.coeff 7 (G^8) = 8*(g 7) + 56*(g 2)*(g 5) + 56*(g 3)*(g 4) + 168*(g 2)^2*(g 3) := by
    rw [pw 7 7]
    norm_num [Finset.sum_range_succ,pow_one,g0,g1,q7_0,q7_1,q7_2,q7_3,q7_4,q7_5,q7_6,q7_7]
    <;> dsimp only [g]
    <;> ring
  have q8_8 : PowerSeries.coeff 8 (G^8) = 8*(g 8) + 56*(g 2)*(g 6) + 56*(g 3)*(g 5) + 28*(g 4)^2 + 168*(g 2)^2*(g 4) + 168*(g 2)*(g 3)^2 + 70*(g 2)^4 := by
    rw [pw 7 8]
    norm_num [Finset.sum_range_succ,pow_one,g0,g1,q7_0,q7_1,q7_2,q7_3,q7_4,q7_5,q7_6,q7_7,q7_8]
    <;> dsimp only [g]
    <;> ring
  have q8_9 : PowerSeries.coeff 9 (G^8) = 8*(g 9) + 56*(g 2)*(g 7) + 56*(g 3)*(g 6) + 56*(g 4)*(g 5) + 168*(g 2)^2*(g 5) + 336*(g 2)*(g 3)*(g 4) + 56*(g 3)^3 + 280*(g 2)^3*(g 3) := by
    rw [pw 7 9]
    norm_num [Finset.sum_range_succ,pow_one,g0,g1,q7_0,q7_1,q7_2,q7_3,q7_4,q7_5,q7_6,q7_7,q7_8,q7_9]
    <;> dsimp only [g]
    <;> ring
  have q9_0 : PowerSeries.coeff 0 (G^9) = 1 := by
    rw [pw 8 0]
    norm_num [Finset.sum_range_succ,pow_one,g0,g1,q8_0]
    <;> dsimp only [g]
    <;> ring
  have q9_1 : PowerSeries.coeff 1 (G^9) = 0 := by
    rw [pw 8 1]
    norm_num [Finset.sum_range_succ,pow_one,g0,g1,q8_0,q8_1]
    <;> dsimp only [g]
    <;> ring
  have q9_2 : PowerSeries.coeff 2 (G^9) = 9*(g 2) := by
    rw [pw 8 2]
    norm_num [Finset.sum_range_succ,pow_one,g0,g1,q8_0,q8_1,q8_2]
    <;> dsimp only [g]
    <;> ring
  have q9_3 : PowerSeries.coeff 3 (G^9) = 9*(g 3) := by
    rw [pw 8 3]
    norm_num [Finset.sum_range_succ,pow_one,g0,g1,q8_0,q8_1,q8_2,q8_3]
    <;> dsimp only [g]
    <;> ring
  have q9_4 : PowerSeries.coeff 4 (G^9) = 9*(g 4) + 36*(g 2)^2 := by
    rw [pw 8 4]
    norm_num [Finset.sum_range_succ,pow_one,g0,g1,q8_0,q8_1,q8_2,q8_3,q8_4]
    <;> dsimp only [g]
    <;> ring
  have q9_5 : PowerSeries.coeff 5 (G^9) = 9*(g 5) + 72*(g 2)*(g 3) := by
    rw [pw 8 5]
    norm_num [Finset.sum_range_succ,pow_one,g0,g1,q8_0,q8_1,q8_2,q8_3,q8_4,q8_5]
    <;> dsimp only [g]
    <;> ring
  have q9_6 : PowerSeries.coeff 6 (G^9) = 9*(g 6) + 72*(g 2)*(g 4) + 36*(g 3)^2 + 84*(g 2)^3 := by
    rw [pw 8 6]
    norm_num [Finset.sum_range_succ,pow_one,g0,g1,q8_0,q8_1,q8_2,q8_3,q8_4,q8_5,q8_6]
    <;> dsimp only [g]
    <;> ring
  have q9_7 : PowerSeries.coeff 7 (G^9) = 9*(g 7) + 72*(g 2)*(g 5) + 72*(g 3)*(g 4) + 252*(g 2)^2*(g 3) := by
    rw [pw 8 7]
    norm_num [Finset.sum_range_succ,pow_one,g0,g1,q8_0,q8_1,q8_2,q8_3,q8_4,q8_5,q8_6,q8_7]
    <;> dsimp only [g]
    <;> ring
  have q9_8 : PowerSeries.coeff 8 (G^9) = 9*(g 8) + 72*(g 2)*(g 6) + 72*(g 3)*(g 5) + 36*(g 4)^2 + 252*(g 2)^2*(g 4) + 252*(g 2)*(g 3)^2 + 126*(g 2)^4 := by
    rw [pw 8 8]
    norm_num [Finset.sum_range_succ,pow_one,g0,g1,q8_0,q8_1,q8_2,q8_3,q8_4,q8_5,q8_6,q8_7,q8_8]
    <;> dsimp only [g]
    <;> ring
  have q9_9 : PowerSeries.coeff 9 (G^9) = 9*(g 9) + 72*(g 2)*(g 7) + 72*(g 3)*(g 6) + 72*(g 4)*(g 5) + 252*(g 2)^2*(g 5) + 504*(g 2)*(g 3)*(g 4) + 84*(g 3)^3 + 504*(g 2)^3*(g 3) := by
    rw [pw 8 9]
    norm_num [Finset.sum_range_succ,pow_one,g0,g1,q8_0,q8_1,q8_2,q8_3,q8_4,q8_5,q8_6,q8_7,q8_8,q8_9]
    <;> dsimp only [g]
    <;> ring
  have p2 : p.coeff 7 = -9*(g 2) := by
    have eqn := he 2
    norm_num [Finset.sum_range_succ,htop,hc,g0,g1,PowerSeries.coeff_one,q9_2,q7_0] at eqn
    dsimp only [g] at eqn ⊢
    linear_combination eqn
  have p3 : p.coeff 6 = -9*(g 3) := by
    have eqn := he 3
    norm_num [Finset.sum_range_succ,htop,hc,g0,g1,PowerSeries.coeff_one,q9_3,q7_1,q6_0,p2] at eqn
    dsimp only [g] at eqn ⊢
    linear_combination eqn
  have p4 : p.coeff 5 = -9*(g 4) + 27*(g 2)^2 := by
    have eqn := he 4
    norm_num [Finset.sum_range_succ,htop,hc,g0,g1,PowerSeries.coeff_one,q9_4,q7_2,q6_1,q5_0,p2,p3] at eqn
    dsimp only [g] at eqn ⊢
    linear_combination eqn
  have p5 : p.coeff 4 = -9*(g 5) + 45*(g 2)*(g 3) := by
    have eqn := he 5
    norm_num [Finset.sum_range_succ,htop,hc,g0,g1,PowerSeries.coeff_one,q9_5,q7_3,q6_2,q5_1,q4_0,p2,p3,p4] at eqn
    dsimp only [g] at eqn ⊢
    linear_combination eqn
  have p6 : p.coeff 3 = -9*(g 6) + 36*(g 2)*(g 4) + 18*(g 3)^2 - 30*(g 2)^3 := by
    have eqn := he 6
    norm_num [Finset.sum_range_succ,htop,hc,g0,g1,PowerSeries.coeff_one,q9_6,q7_4,q6_3,q5_2,q4_1,q3_0,p2,p3,p4,p5] at eqn
    dsimp only [g] at eqn ⊢
    linear_combination eqn
  have p7 : p.coeff 2 = -9*(g 7) + 27*(g 2)*(g 5) + 27*(g 3)*(g 4) - 54*(g 2)^2*(g 3) := by
    have eqn := he 7
    norm_num [Finset.sum_range_succ,htop,hc,g0,g1,PowerSeries.coeff_one,q9_7,q7_5,q6_4,q5_3,q4_2,q3_1,q2_0,p2,p3,p4,p5,p6] at eqn
    dsimp only [g] at eqn ⊢
    linear_combination eqn
  have p8 : p.coeff 1 = -9*(g 8) + 18*(g 2)*(g 6) + 18*(g 3)*(g 5) + 9*(g 4)^2 - 27*(g 2)^2*(g 4) - 27*(g 2)*(g 3)^2 + 9*(g 2)^4 := by
    have eqn := he 8
    norm_num [Finset.sum_range_succ,htop,hc,g0,g1,PowerSeries.coeff_one,q9_8,q7_6,q6_5,q5_4,q4_3,q3_2,q2_1,p2,p3,p4,p5,p6,p7] at eqn
    dsimp only [g] at eqn ⊢
    linear_combination eqn
  have p9 : p.coeff 0 = -9*(g 9) + 9*(g 2)*(g 7) + 9*(g 3)*(g 6) + 9*(g 4)*(g 5) - 9*(g 2)^2*(g 5) - 18*(g 2)*(g 3)*(g 4) - 3*(g 3)^3 + 9*(g 2)^3*(g 3) := by
    have eqn := he 9
    norm_num [Finset.sum_range_succ,htop,hc,g0,g1,PowerSeries.coeff_one,q9_9,q7_7,q6_6,q5_5,q4_4,q3_3,q2_2,p2,p3,p4,p5,p6,p7,p8] at eqn
    dsimp only [g] at eqn ⊢
    linear_combination eqn
  have eq1 := hsqrt 1
  norm_num [pow_two,PowerSeries.coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
    Finset.sum_range_succ,u0] at eq1
  have u1 : PowerSeries.coeff 1 U=0 := eq1
  have gh2 : g 2 = -2*(h 2) := by
    have eqn := hsqrt 2
    norm_num [pow_two,PowerSeries.coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
      Finset.sum_range_succ,u0,u1] at eqn
    dsimp only [g,h]
    linear_combination eqn/1
  have gh3 : g 3 = -(h 3) := by
    have eqn := hsqrt 3
    norm_num [pow_two,PowerSeries.coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
      Finset.sum_range_succ,u0,u1] at eqn
    dsimp only [g,h]
    linear_combination eqn/2
  have gh4 : g 4 = -2*(h 4)/3 - (h 2)^2/3 := by
    have eqn := hsqrt 4
    norm_num [pow_two,PowerSeries.coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
      Finset.sum_range_succ,u0,u1] at eqn
    dsimp only [g,h]
    linear_combination eqn/3
  have gh5 : g 5 = -(h 5)/2 - (h 2)*(h 3)/2 := by
    have eqn := hsqrt 5
    norm_num [pow_two,PowerSeries.coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
      Finset.sum_range_succ,u0,u1] at eqn
    dsimp only [g,h]
    linear_combination eqn/4
  have gh6 : g 6 = -2*(h 6)/5 - 2*(h 2)*(h 4)/5 - (h 3)^2/5 := by
    have eqn := hsqrt 6
    norm_num [pow_two,PowerSeries.coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
      Finset.sum_range_succ,u0,u1] at eqn
    dsimp only [g,h]
    linear_combination eqn/5
  have gh7 : g 7 = -(h 7)/3 - (h 2)*(h 5)/3 - (h 3)*(h 4)/3 := by
    have eqn := hsqrt 7
    norm_num [pow_two,PowerSeries.coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
      Finset.sum_range_succ,u0,u1] at eqn
    dsimp only [g,h]
    linear_combination eqn/6
  have gh8 : g 8 = -2*(h 8)/7 - 2*(h 2)*(h 6)/7 - 2*(h 3)*(h 5)/7 - (h 4)^2/7 := by
    have eqn := hsqrt 8
    norm_num [pow_two,PowerSeries.coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
      Finset.sum_range_succ,u0,u1] at eqn
    dsimp only [g,h]
    linear_combination eqn/7
  have gh9 : g 9 = -(h 9)/4 - (h 2)*(h 7)/4 - (h 3)*(h 6)/4 - (h 4)*(h 5)/4 := by
    have eqn := hsqrt 9
    norm_num [pow_two,PowerSeries.coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
      Finset.sum_range_succ,u0,u1] at eqn
    dsimp only [g,h]
    linear_combination eqn/8
  have s1 := hs 1 (by decide)
  have s2 := hs 2 (by decide)
  have s3 := hs 3 (by decide)
  have s4 := hs 4 (by decide)
  have s5 := hs 5 (by decide)
  have s6 := hs 6 (by decide)
  have s7 := hs 7 (by decide)
  norm_num [criticalNewtonCoeff,Finset.sum_range_succ,hc] at s1 s2 s3 s4 s5 s6 s7
  norm_num [reducedCriticalCoeff,Finset.sum_Ico_eq_sum_range,Finset.sum_range_succ,hc,remainder9]
  simp only [s7,s6,s5,s4,s3,s2,s1]
  simp only [p2,p3,p4,p5,p6,p7,p8,p9]
  simp only [gh2,gh3,gh4,gh5,gh6,gh7,gh8,gh9]
  dsimp only [h]
  ring

end EHP.Certificates.ExteriorTrace
end

end

open Polynomial
theorem OMA.solution : OMA.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1.H2 := by
  intro q hq hd hc G U g0 g1 u0 hsqrt he
  obtain ⟨ζ,S,hζ,hs,hmean⟩ := EHP.exists_critical_value_first_moment q 9 (by decide) hq hd
  refine ⟨ζ,hζ,?_⟩
  have hh := EHP.Certificates.ExteriorTrace.identity9 q hq hd hc G U S g0 g1 u0 hsqrt he hs
  simp only [Nat.reduceSub,Nat.cast_ofNat] at hmean
  rw [←hmean] at hh
  exact hh
