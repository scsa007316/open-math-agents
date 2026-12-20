import OMAReductions.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H3_R1_H1_R1_H3_R1_H3_R1_H2_R1
import Mathlib
set_option maxHeartbeats 12000000 in
section
noncomputable section
section CircleIntegralBackport
/- Backport of `hasDerivAt_circleIntegral_of_dominated_loc_of_deriv_le`
(Mathlib.Analysis.Calculus.ParametricCircleIntegral, J. Loreaux, 2026), absent from the pinned Mathlib. -/
open MeasureTheory Metric Set Filter
open scoped Real Topology Interval NNReal
variable {𝕜 E : Type*} [RCLike 𝕜]
  [NormedAddCommGroup E] [NormedSpace 𝕜 E] [NormedSpace ℂ E] [SMulCommClass 𝕜 ℂ E]
  {c : ℂ} {R : ℝ} {bound : ℂ → ℝ}

end CircleIntegralBackport
section
open Polynomial
open scoped MeasureTheory ENNReal
namespace EHPExterior
def lemniscate (p : ℂ[X]) : Set ℂ := {z | ‖p.eval z‖ = 1}
@[simp] theorem mem_lemniscate (p : ℂ[X]) (z : ℂ) :
    z ∈ lemniscate p ↔ ‖p.eval z‖ = 1 := Iff.rfl
end EHPExterior
end
section
open Polynomial
open MeasureTheory
namespace EHPExterior
def imaginaryPart (p : ℂ[X]) : ℝ[X] :=
  Polynomial.ofFinsupp ⟨p.toFinsupp.coeff.mapRange Complex.im (by simp)⟩
@[simp] theorem imaginaryPart_coeff (p : ℂ[X]) (j : ℕ) :
    (imaginaryPart p).coeff j = (p.coeff j).im := rfl
end EHPExterior
end
section
open Polynomial
namespace EHPExterior
def IsCriticalPoint (p : ℂ[X]) (ζ : ℂ) : Prop := p.derivative.eval ζ = 0
theorem roots_derivative_add_dedup (p : ℂ[X]) (hp : p ≠ 0) (hn : 0 < p.natDegree)
    (hcrit : ∀ ζ : ℂ, p.derivative.IsRoot ζ → p.IsRoot ζ) :
    p.derivative.roots + p.roots.dedup = p.roots := by
  classical
  have hp' : p.derivative ≠ 0 := derivative_ne_zero.mpr hn.ne'
  apply Multiset.ext.mpr
  intro ζ
  by_cases hζ : ζ ∈ p.roots
  · have hr : p.IsRoot ζ := (mem_roots hp).mp hζ
    rw [Multiset.count_add, count_roots, Multiset.count_dedup,
      if_pos hζ, count_roots, derivative_rootMultiplicity_of_root hr]
    have hm : 0 < p.rootMultiplicity ζ := by
      rw [← count_roots]
      exact Multiset.count_pos.mpr hζ
    omega
  · have hζ' : ζ ∉ p.derivative.roots := by
      intro h
      exact hζ ((mem_roots hp).mpr (hcrit ζ ((mem_roots hp').mp h)))
    simp [hζ, hζ']
theorem eq_pow_of_critical_points_are_roots (p : ℂ[X]) (hp : p.Monic)
    (hn : 0 < p.natDegree)
    (hcrit : ∀ ζ : ℂ, p.derivative.IsRoot ζ → p.IsRoot ζ) :
    ∃ z₀ : ℂ, p = (X - C z₀) ^ p.natDegree := by
  classical
  have hsum := roots_derivative_add_dedup p hp.ne_zero hn hcrit
  have hcard := congrArg Multiset.card hsum
  rw [Multiset.card_add,
    ← (IsAlgClosed.splits p.derivative).natDegree_eq_card_roots,
    ← (IsAlgClosed.splits p).natDegree_eq_card_roots,
    natDegree_derivative] at hcard
  have hone : p.roots.dedup.card = 1 := by omega
  obtain ⟨z₀, hz₀⟩ := Multiset.card_eq_one.mp hone
  have hroots : p.roots = Multiset.replicate p.roots.card z₀ := by
    apply Multiset.eq_replicate_card.mpr
    intro z hz
    have hd : z ∈ p.roots.dedup := Multiset.mem_dedup.mpr hz
    rw [hz₀] at hd
    exact Multiset.mem_singleton.mp hd
  refine ⟨z₀, ?_⟩
  calc
    p = (p.roots.map fun z => X - C z).prod :=
      (IsAlgClosed.splits p).eq_prod_roots_of_monic hp
    _ = (X - C z₀) ^ p.roots.card := by rw [hroots]; simp
    _ = (X - C z₀) ^ p.natDegree := by
      rw [← (IsAlgClosed.splits p).natDegree_eq_card_roots]
theorem single_critical_value (p : ℂ[X]) (hp : p.Monic) (hn : 0 < p.natDegree)
    (v : ℂ) (hv : ∀ ζ : ℂ, IsCriticalPoint p ζ → p.eval ζ = v) :
    ∃ z₀ : ℂ, p = (X - C z₀) ^ p.natDegree + C v := by
  have hq : (p - C v).Monic := by
    exact hp.sub_of_left ((degree_C_le).trans_lt (natDegree_pos_iff_degree_pos.mp hn))
  have hnq : 0 < (p - C v).natDegree := by simpa using hn
  have hc : ∀ ζ : ℂ, (p - C v).derivative.IsRoot ζ → (p - C v).IsRoot ζ := by
    intro ζ hζ
    have hpc : IsCriticalPoint p ζ := by simpa [IsCriticalPoint, IsRoot.def] using hζ
    simp [IsRoot.def, hv ζ hpc]
  obtain ⟨z₀, hz₀⟩ := eq_pow_of_critical_points_are_roots (p - C v) hq hnq hc
  refine ⟨z₀, ?_⟩
  simpa using (sub_eq_iff_eq_add.mp hz₀)
end EHPExterior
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
end
section
open Polynomial MeasureTheory Filter
open scoped ENNReal Topology
end
section
open Polynomial MeasureTheory Filter
open scoped ENNReal NNReal Topology
end
section
open MeasureTheory Filter
open scoped ENNReal NNReal Topology
end
section
open Polynomial MeasureTheory Filter Metric
open scoped ENNReal NNReal Topology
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
open MeasureTheory Filter Metric
open scoped ENNReal NNReal Topology
end
section
open MeasureTheory
open scoped ENNReal NNReal
end
section
open Polynomial MeasureTheory Filter Metric
open scoped ENNReal NNReal Topology
end
section
open MeasureTheory Filter
open scoped Topology ENNReal NNReal
end
section
open Polynomial
namespace EHPExterior
def IsCentered (p : ℂ[X]) : Prop := p.coeff (p.natDegree - 1) = 0
end EHPExterior
end
section
open Polynomial Filter Metric
open scoped Topology
end
section
open MeasureTheory Filter
open scoped Topology ENNReal NNReal
end
section
open MeasureTheory Filter
open scoped Topology ENNReal NNReal
end
section
open MeasureTheory Filter
open scoped Topology ENNReal NNReal
end
section
open MeasureTheory Filter
open scoped Topology ENNReal NNReal
namespace EHPExterior
structure AnalyticArc where
  map : ℂ → ℂ
  left : ℝ
  right : ℝ
  injective : Set.InjOn map (Complex.ofReal '' Set.Icc left right)
  analytic : ∀ z ∈ Complex.ofReal '' Set.Icc left right, AnalyticAt ℂ map z
  derivative_ne_zero : ∀ z ∈ Complex.ofReal '' Set.Icc left right, deriv map z ≠ 0
end EHPExterior
end
section
open Polynomial MeasureTheory Filter Metric Topology
open scoped Topology ENNReal NNReal
end
section
open Polynomial MeasureTheory Filter
open scoped Topology ENNReal NNReal
end
section
open Polynomial MeasureTheory Filter Metric Asymptotics
open scoped Topology ENNReal NNReal
end
section
open Polynomial MeasureTheory
open scoped ENNReal
namespace EHPExterior
def realPart (p : ℂ[X]) : ℝ[X] :=
  Polynomial.ofFinsupp ⟨p.toFinsupp.coeff.mapRange Complex.re (by simp)⟩
@[simp] theorem realPart_coeff (p : ℂ[X]) (j : ℕ) :
    (realPart p).coeff j = (p.coeff j).re := rfl
end EHPExterior
end
section
open Polynomial Complex
end
section
open Polynomial
namespace EHPExterior
theorem single_critical_value_centered (p : ℂ[X]) (hp : p.Monic)
    (hn : 2 ≤ p.natDegree) (hc : IsCentered p) (v : ℂ)
    (hv : ∀ ζ : ℂ, IsCriticalPoint p ζ → p.eval ζ = v) :
    p = X ^ p.natDegree + C v := by
  have hnpos : 0 < p.natDegree := by omega
  have hn₀ : (p.natDegree : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hnpos.ne'
  obtain ⟨z₀, hz₀⟩ := single_critical_value p hp hnpos v hv
  have hsub : p - C v = (X - C z₀) ^ p.natDegree := sub_eq_iff_eq_add.mpr hz₀
  change p.coeff (p.natDegree - 1) = 0 at hc
  have hnext : (p - C v).nextCoeff = 0 := by
    rw [nextCoeff_of_natDegree_pos (by simpa using hnpos), natDegree_sub_C,
      coeff_sub, coeff_C]
    simp [show p.natDegree - 1 ≠ 0 by omega, hc]
  have hh := congrArg Polynomial.nextCoeff hsub
  rw [hnext, (monic_X_sub_C z₀).nextCoeff_pow, nextCoeff_X_sub_C,
    nsmul_eq_mul] at hh
  have hz : z₀ = 0 := by
    have hmul : (p.natDegree : ℂ) * (-z₀) = 0 := hh.symm
    exact neg_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_left hn₀)
  simpa [hz] using hz₀
end EHPExterior
end
section
open Polynomial Filter
open scoped Topology
namespace EHPExterior
theorem exists_tendsto_roots_of_coeff_tendsto (p : ℂ[X]) (P : ℕ → ℂ[X])
    (hp : p.Monic) (hP : ∀ k, (P k).Monic)
    (hdeg : ∀ k, (P k).natDegree = p.natDegree)
    (hcoeff : ∀ j, Tendsto (fun k => (P k).coeff j) atTop (𝓝 (p.coeff j)))
    {a : ℂ} (ha : p.eval a = 0) :
    ∃ z : ℕ → ℂ, (∀ k, (P k).eval (z k) = 0) ∧ Tendsto z atTop (𝓝 a) := by
  classical
  let e : ℕ → (Fin (p.natDegree + 1) → ℂ) :=
    fun k j => (P k).coeff j - p.coeff j
  let δ : ℕ → ℝ := fun k => ‖e k‖ + 1 / ((k : ℝ) + 1)
  have hδpos : ∀ k, 0 < δ k := by
    intro k
    dsimp [δ]
    positivity
  have he : Tendsto e atTop (𝓝 0) := by
    apply tendsto_pi_nhds.mpr
    intro j
    simpa [e] using (hcoeff j).sub (tendsto_const_nhds (x := p.coeff j))
  have hδ : Tendsto δ atTop (𝓝 0) := by
    simpa [δ] using he.norm.add tendsto_one_div_add_atTop_nhds_zero_nat
  have hclose : ∀ k j, ‖(P k).coeff j - p.coeff j‖ < δ k := by
    intro k j
    by_cases hj : j < p.natDegree + 1
    · have hle : ‖(P k).coeff j - p.coeff j‖ ≤ ‖e k‖ :=
        norm_le_pi_norm (e k) ⟨j, hj⟩
      exact hle.trans_lt (lt_add_of_pos_right _ (by positivity))
    · have hlt : p.natDegree < j := by omega
      rw [coeff_eq_zero_of_natDegree_lt (by rw [hdeg k]; exact hlt),
        coeff_eq_zero_of_natDegree_lt hlt, sub_self, norm_zero]
      exact hδpos k
  have hx : ∀ k, ∃ z ∈ (P k).roots,
      ‖a - z‖ < ((p.natDegree + 1) * δ k) ^ (p.natDegree : ℝ)⁻¹ * max ‖a‖ 1 := by
    intro k
    exact exists_roots_norm_sub_lt_of_norm_coeff_sub_lt (hδpos k) ha hp (hP k)
      (hdeg k) (hclose k) (IsAlgClosed.splits _)
  choose z hz hb using hx
  refine ⟨z, fun k => (mem_roots (hP k).ne_zero).mp (hz k), ?_⟩
  have hn : p.natDegree ≠ 0 := by
    intro h
    have hp1 := (hp.natDegree_eq_zero).mp h
    simp [hp1] at ha
  have hpow : 0 < (p.natDegree : ℝ)⁻¹ := by positivity
  have hbzero : Tendsto
      (fun k => ((p.natDegree + 1) * δ k) ^ (p.natDegree : ℝ)⁻¹ * max ‖a‖ 1)
      atTop (𝓝 0) := by
    have hm : Tendsto (fun k => ((p.natDegree : ℝ) + 1) * δ k) atTop (𝓝 0) := by
      simpa using (tendsto_const_nhds (x := (p.natDegree : ℝ) + 1)).mul hδ
    have h := (Real.continuousAt_rpow_const 0 (p.natDegree : ℝ)⁻¹
      (Or.inr hpow.le)).tendsto.comp hm
    simpa [Real.zero_rpow hpow.ne'] using h.mul_const (max ‖a‖ 1)
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  exact squeeze_zero (fun k => norm_nonneg _) (fun k => by simpa [norm_sub_rev] using (hb k).le)
    hbzero
theorem tendsto_eval_of_coeff_tendsto (P : ℕ → ℂ[X]) (p : ℂ[X]) (n : ℕ)
    (hP : ∀ k, (P k).natDegree ≤ n) (hp : p.natDegree ≤ n)
    (hc : ∀ j, Tendsto (fun k => (P k).coeff j) atTop (𝓝 (p.coeff j)))
    (z : ℕ → ℂ) (a : ℂ) (hz : Tendsto z atTop (𝓝 a)) :
    Tendsto (fun k => (P k).eval (z k)) atTop (𝓝 (p.eval a)) := by
  have he : ∀ k, (P k).eval (z k) =
      ∑ j ∈ Finset.range (n + 1), (P k).coeff j * z k ^ j :=
    fun k => eval_eq_sum_range' ((hP k).trans_lt (Nat.lt_succ_self n)) _
  simp_rw [he, eval_eq_sum_range' (hp.trans_lt (Nat.lt_succ_self n))]
  exact tendsto_finsetSum _ fun j _ => (hc j).mul (hz.pow j)
def normalizedDerivative (p : ℂ[X]) : ℂ[X] :=
  C (p.natDegree : ℂ)⁻¹ * p.derivative
theorem normalizedDerivative_monic (p : ℂ[X]) (hp : p.Monic) (hn : 0 < p.natDegree) :
    (normalizedDerivative p).Monic := by
  have hnz : (p.natDegree : ℂ) ≠ 0 := by exact_mod_cast hn.ne'
  simp [normalizedDerivative, Monic, leadingCoeff_mul, hp.leadingCoeff, hnz]
theorem normalizedDerivative_natDegree (p : ℂ[X]) (hn : 0 < p.natDegree) :
    (normalizedDerivative p).natDegree = p.natDegree - 1 := by
  have hnz : (p.natDegree : ℂ) ≠ 0 := by exact_mod_cast hn.ne'
  rw [normalizedDerivative, natDegree_C_mul (inv_ne_zero hnz), natDegree_derivative]
theorem normalizedDerivative_eval_zero_iff (p : ℂ[X]) (hn : 0 < p.natDegree) (ζ : ℂ) :
    (normalizedDerivative p).eval ζ = 0 ↔ IsCriticalPoint p ζ := by
  have hnz : (p.natDegree : ℂ) ≠ 0 := by exact_mod_cast hn.ne'
  simp [normalizedDerivative, IsCriticalPoint, hnz]
theorem exists_tendsto_criticalPoints_of_coeff_tendsto (p : ℂ[X]) (P : ℕ → ℂ[X])
    (hp : p.Monic) (hn : 0 < p.natDegree) (hP : ∀ k, (P k).Monic)
    (hd : ∀ k, (P k).natDegree = p.natDegree)
    (hc : ∀ j, Tendsto (fun k => (P k).coeff j) atTop (𝓝 (p.coeff j)))
    {ζ : ℂ} (hζ : IsCriticalPoint p ζ) :
    ∃ z : ℕ → ℂ, (∀ k, IsCriticalPoint (P k) (z k)) ∧ Tendsto z atTop (𝓝 ζ) := by
  have hkn : ∀ k, 0 < (P k).natDegree := fun k => by rw [hd k]; exact hn
  obtain ⟨z, hz, hlim⟩ := exists_tendsto_roots_of_coeff_tendsto
    (normalizedDerivative p) (fun k => normalizedDerivative (P k))
    (normalizedDerivative_monic p hp hn)
    (fun k => normalizedDerivative_monic (P k) (hP k) (hkn k))
    (fun k => by rw [normalizedDerivative_natDegree _ (hkn k),
      normalizedDerivative_natDegree _ hn, hd k])
    (fun j => by
      simp only [normalizedDerivative, coeff_C_mul, coeff_derivative, hd]
      exact tendsto_const_nhds.mul ((hc (j + 1)).mul tendsto_const_nhds))
    ((normalizedDerivative_eval_zero_iff p hn ζ).mpr hζ)
  exact ⟨z, fun k => (normalizedDerivative_eval_zero_iff (P k) (hkn k) (z k)).mp (hz k),
    hlim⟩
theorem critical_value_bound_of_coeff_tendsto_variable (p : ℂ[X]) (P : ℕ → ℂ[X])
    (hp : p.Monic) (hn : 0 < p.natDegree) (hP : ∀ k, (P k).Monic)
    (hd : ∀ k, (P k).natDegree = p.natDegree)
    (hc : ∀ j, Tendsto (fun k => (P k).coeff j) atTop (𝓝 (p.coeff j)))
    (M : ℕ → ℝ) (m : ℝ) (hlimM : Tendsto M atTop (𝓝 m))
    (hM : ∀ k ζ, IsCriticalPoint (P k) ζ → ‖(P k).eval ζ‖ ≤ M k)
    {ζ : ℂ} (hζ : IsCriticalPoint p ζ) : ‖p.eval ζ‖ ≤ m := by
  obtain ⟨z, hz, hlim⟩ := exists_tendsto_criticalPoints_of_coeff_tendsto
    p P hp hn hP hd hc hζ
  have he := tendsto_eval_of_coeff_tendsto P p p.natDegree
    (fun k => (hd k).le) le_rfl hc z ζ hlim
  exact le_of_tendsto_of_tendsto he.norm hlimM
    (Filter.Eventually.of_forall (fun k => hM k (z k) (hz k)))
theorem eq_power_of_critical_values_vanish (p : ℂ[X]) (P : ℕ → ℂ[X])
    (hp : p.Monic) (hn : 2 ≤ p.natDegree) (hcenter : IsCentered p)
    (hP : ∀ k, (P k).Monic) (hd : ∀ k, (P k).natDegree = p.natDegree)
    (hc : ∀ j, Tendsto (fun k => (P k).coeff j) atTop (𝓝 (p.coeff j)))
    (M : ℕ → ℝ) (hlimM : Tendsto M atTop (𝓝 0))
    (hM : ∀ k ζ, IsCriticalPoint (P k) ζ → ‖(P k).eval ζ‖ ≤ M k) :
    p = X ^ p.natDegree := by
  have hcrit : ∀ ζ, IsCriticalPoint p ζ → p.eval ζ = 0 := by
    intro ζ hζ
    exact norm_eq_zero.mp (le_antisymm
      (critical_value_bound_of_coeff_tendsto_variable p P hp (by omega) hP hd hc M 0
        hlimM hM hζ) (norm_nonneg _))
  simpa using single_critical_value_centered p hp hn hcenter 0 hcrit
end EHPExterior
end
section
open Polynomial Filter
open scoped Topology
namespace EHPExterior
def monicFromCoefficients (n : ℕ) (a : Fin n → ℂ) : ℂ[X] :=
  X ^ n + Polynomial.ofFn n a
theorem monicFromCoefficients_monic (n : ℕ) (a : Fin n → ℂ) :
    (monicFromCoefficients n a).Monic := by
  apply (monic_X_pow n).add_of_left
  simpa only [degree_X_pow] using Polynomial.ofFn_degree_lt a
theorem monicFromCoefficients_natDegree (n : ℕ) (a : Fin n → ℂ) :
    (monicFromCoefficients n a).natDegree = n := by
  rw [monicFromCoefficients, natDegree_add_eq_left_of_degree_lt]
  · simp
  · simpa only [degree_X_pow] using Polynomial.ofFn_degree_lt a
theorem monicFromCoefficients_coeff_low (n : ℕ) (a : Fin n → ℂ) (j : Fin n) :
    (monicFromCoefficients n a).coeff j = a j := by
  simp [monicFromCoefficients, coeff_X_pow, j.isLt.ne, Polynomial.ofFn_coeff_eq_val_of_lt a j.isLt]
theorem monicFromCoefficients_coeff_high (n : ℕ) (a : Fin n → ℂ) (j : ℕ)
    (hj : n ≤ j) :
    (monicFromCoefficients n a).coeff j = if j = n then 1 else 0 := by
  simp [monicFromCoefficients, Polynomial.ofFn_coeff_eq_zero_of_ge a hj, coeff_X_pow]
theorem continuous_monicFromCoefficients_coeff (n j : ℕ) :
    Continuous (fun a : Fin n → ℂ => (monicFromCoefficients n a).coeff j) := by
  by_cases hj : j < n
  · have he : (fun a : Fin n → ℂ => (monicFromCoefficients n a).coeff j) =
        fun a => a ⟨j, hj⟩ := by
      funext a
      exact monicFromCoefficients_coeff_low n a ⟨j, hj⟩
    rw [he]
    exact continuous_apply _
  · have he : (fun a : Fin n → ℂ => (monicFromCoefficients n a).coeff j) =
        fun _ => if j = n then 1 else 0 := by
      funext a
      exact monicFromCoefficients_coeff_high n a j (by omega)
    rw [he]
    exact continuous_const
theorem monicFromCoefficients_centered (n : ℕ) (hn : 0 < n) (a : Fin n → ℂ) :
    IsCentered (monicFromCoefficients n a) ↔ a ⟨n - 1, by omega⟩ = 0 := by
  rw [IsCentered, monicFromCoefficients_natDegree]
  exact congrArg (fun z : ℂ => z = 0)
    (monicFromCoefficients_coeff_low n a ⟨n - 1, by omega⟩) |>.to_iff
theorem monicFromCoefficients_eq_power_iff (n : ℕ) (a : Fin n → ℂ) :
    monicFromCoefficients n a = X ^ n ↔ a = 0 := by
  constructor
  · intro h
    funext j
    have hc := congrArg (fun p : ℂ[X] => p.coeff j) h
    rw [monicFromCoefficients_coeff_low] at hc
    simpa [coeff_X_pow, j.isLt.ne] using hc
  · rintro rfl
    simp [monicFromCoefficients]
theorem monicFromCoefficients_toFn (p : ℂ[X]) (hp : p.Monic) :
    monicFromCoefficients p.natDegree (Polynomial.toFn p.natDegree p) = p := by
  ext j
  by_cases hj : j < p.natDegree
  · rw [monicFromCoefficients_coeff_low _ _ ⟨j, hj⟩]
    rfl
  · rw [monicFromCoefficients_coeff_high _ _ j (by omega)]
    by_cases h : j = p.natDegree
    · subst j
      simp [hp.coeff_natDegree]
    · rw [coeff_eq_zero_of_natDegree_lt (by omega)]
      simp [h]
def criticalBoundedCoefficients (n : ℕ) (M : ℝ) : Set (Fin n → ℂ) :=
  {a | IsCentered (monicFromCoefficients n a) ∧
    ∀ ζ, IsCriticalPoint (monicFromCoefficients n a) ζ →
      ‖(monicFromCoefficients n a).eval ζ‖ ≤ M}
theorem exists_critical_value_lower_bound (n : ℕ) (hn : 2 ≤ n) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ a : Fin n → ℂ,
      IsCentered (monicFromCoefficients n a) → ‖a‖ = 1 →
      ∃ ζ : ℂ, IsCriticalPoint (monicFromCoefficients n a) ζ ∧
        ε < ‖(monicFromCoefficients n a).eval ζ‖ := by
  classical
  by_contra! h
  have hex : ∀ k : ℕ, ∃ a : Fin n → ℂ,
      IsCentered (monicFromCoefficients n a) ∧ ‖a‖ = 1 ∧
      ∀ ζ, IsCriticalPoint (monicFromCoefficients n a) ζ →
        ‖(monicFromCoefficients n a).eval ζ‖ ≤ 1 / ((k : ℝ) + 1) := by
    intro k
    exact h (1 / ((k : ℝ) + 1)) (by positivity)
  choose a hac han hab using hex
  obtain ⟨v, hv, φ, hφ, hlim⟩ := (isCompact_sphere (0 : Fin n → ℂ) 1).tendsto_subseq
    (fun k => by simpa [Metric.mem_sphere, dist_zero_right] using han k)
  have hcoeff : ∀ j, Tendsto
      (fun k => (monicFromCoefficients n (a (φ k))).coeff j) atTop
      (𝓝 ((monicFromCoefficients n v).coeff j)) :=
    fun j => (continuous_monicFromCoefficients_coeff n j).tendsto v |>.comp hlim
  have hcenter : IsCentered (monicFromCoefficients n v) := by
    change (monicFromCoefficients n v).coeff ((monicFromCoefficients n v).natDegree - 1) = 0
    rw [monicFromCoefficients_natDegree]
    have hz : ∀ k, (monicFromCoefficients n (a (φ k))).coeff (n - 1) = 0 := by
      intro k
      simpa [IsCentered, monicFromCoefficients_natDegree] using hac (φ k)
    exact tendsto_nhds_unique (hcoeff (n - 1))
      (by simpa only [hz] using (tendsto_const_nhds (x := (0 : ℂ))))
  have heq : monicFromCoefficients n v = X ^ n := by
    have hvanish := eq_power_of_critical_values_vanish
      (monicFromCoefficients n v) (fun k => monicFromCoefficients n (a (φ k)))
      (monicFromCoefficients_monic n v) (by simpa only [monicFromCoefficients_natDegree])
      hcenter (fun k => monicFromCoefficients_monic n (a (φ k)))
      (fun k => by simp only [monicFromCoefficients_natDegree]) hcoeff
      (fun k => 1 / ((φ k : ℝ) + 1))
      (tendsto_one_div_add_atTop_nhds_zero_nat.comp hφ.tendsto_atTop)
      (fun k => hab (φ k))
    simpa only [monicFromCoefficients_natDegree] using hvanish
  have hvzero := (monicFromCoefficients_eq_power_iff n v).mp heq
  simp [hvzero] at hv
end EHPExterior
end
section
open Polynomial Filter
open scoped Topology
namespace EHPExterior
def scaledCoefficients (n : ℕ) (s : ℝ) (a : Fin n → ℂ) : Fin n → ℂ :=
  fun j => (s : ℂ) ^ (n - j.val) * a j
@[simp] theorem scaledCoefficients_zero (n : ℕ) (a : Fin n → ℂ) :
    scaledCoefficients n 0 a = 0 := by
  funext j
  simp [scaledCoefficients, show n - j.val ≠ 0 by omega]
@[simp] theorem scaledCoefficients_one (n : ℕ) (a : Fin n → ℂ) :
    scaledCoefficients n 1 a = a := by
  funext j
  simp [scaledCoefficients]
theorem continuous_scaledCoefficients (n : ℕ) (a : Fin n → ℂ) :
    Continuous (fun s : ℝ => scaledCoefficients n s a) := by
  apply continuous_pi
  intro j
  exact (Complex.continuous_ofReal.pow _).mul continuous_const
theorem scaledCoefficients_centered (n : ℕ) (hn : 0 < n) (s : ℝ) (a : Fin n → ℂ)
    (hc : IsCentered (monicFromCoefficients n a)) :
    IsCentered (monicFromCoefficients n (scaledCoefficients n s a)) := by
  rw [monicFromCoefficients_centered n hn] at hc ⊢
  simp [scaledCoefficients, hc]
theorem monicFromCoefficients_scaled (n : ℕ) (s : ℝ) (hs : s ≠ 0)
    (a : Fin n → ℂ) :
    monicFromCoefficients n (scaledCoefficients n s a) =
      C ((s : ℂ) ^ n) * (monicFromCoefficients n a).comp (C (s : ℂ)⁻¹ * X) := by
  have hsc : (s : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hs
  ext j
  rw [coeff_C_mul, comp_C_mul_X_coeff]
  by_cases hj : j < n
  · rw [monicFromCoefficients_coeff_low n (scaledCoefficients n s a) ⟨j, hj⟩,
      monicFromCoefficients_coeff_low n a ⟨j, hj⟩]
    simp only [scaledCoefficients, pow_sub₀ _ hsc hj.le, inv_pow]
    ring
  · rw [monicFromCoefficients_coeff_high n _ j (by omega),
      monicFromCoefficients_coeff_high n _ j (by omega)]
    split_ifs with h
    · subst j
      simp [inv_pow, pow_ne_zero n hsc]
    · simp
theorem scaledCoefficients_critical_bound (n : ℕ) (s : ℝ) (hs : 0 < s)
    (a : Fin n → ℂ) (M : ℝ)
    (hM : ∀ ζ, IsCriticalPoint (monicFromCoefficients n a) ζ →
      ‖(monicFromCoefficients n a).eval ζ‖ ≤ M) :
    ∀ ζ, IsCriticalPoint (monicFromCoefficients n (scaledCoefficients n s a)) ζ →
      ‖(monicFromCoefficients n (scaledCoefficients n s a)).eval ζ‖ ≤ s ^ n * M := by
  intro ζ hζ
  have hsc : (s : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hs.ne'
  rw [IsCriticalPoint, monicFromCoefficients_scaled n s hs.ne',
    derivative_mul, derivative_C, zero_mul, zero_add, derivative_comp] at hζ
  have hcrit : IsCriticalPoint (monicFromCoefficients n a) ((s : ℂ)⁻¹ * ζ) := by
    simpa [IsCriticalPoint, hsc] using hζ
  rw [monicFromCoefficients_scaled n s hs.ne', eval_mul, eval_C, eval_comp,
    eval_mul, eval_C, eval_X, norm_mul, norm_pow,
    Complex.norm_real, Real.norm_eq_abs, abs_of_pos hs]
  exact mul_le_mul_of_nonneg_left (hM _ hcrit) (pow_nonneg hs.le n)
theorem exists_normalized_scaledCoefficients (n : ℕ) (a : Fin n → ℂ) (ha : 1 < ‖a‖) :
    ∃ s : ℝ, 0 < s ∧ s ≤ 1 ∧ ‖scaledCoefficients n s a‖ = 1 := by
  have hcont := (continuous_scaledCoefficients n a).norm
  have hm : (1 : ℝ) ∈ Set.Icc (‖scaledCoefficients n 0 a‖) (‖scaledCoefficients n 1 a‖) := by
    simp only [scaledCoefficients_zero, norm_zero, scaledCoefficients_one, Set.mem_Icc]
    exact ⟨by norm_num, ha.le⟩
  obtain ⟨s, hs, he⟩ := intermediate_value_Icc (show (0 : ℝ) ≤ 1 by norm_num)
    hcont.continuousOn hm
  refine ⟨s, lt_of_le_of_ne hs.1 ?_, hs.2, he⟩
  intro hz
  simp [← hz] at he
theorem norm_le_inv_pow_of_scaled_norm_one (n : ℕ) (s : ℝ) (hs : 0 < s)
    (hs1 : s ≤ 1) (a : Fin n → ℂ) (hnorm : ‖scaledCoefficients n s a‖ = 1) :
    ‖a‖ ≤ (s ^ n)⁻¹ := by
  apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
  intro j
  have hle := norm_le_pi_norm (scaledCoefficients n s a) j
  rw [hnorm] at hle
  have hc : s ^ (n - j.val) * ‖a j‖ ≤ 1 := by
    simpa [scaledCoefficients, norm_mul, norm_pow, Complex.norm_real,
      Real.norm_eq_abs, abs_of_pos hs] using hle
  have hp : s ^ n ≤ s ^ (n - j.val) := pow_le_pow_of_le_one hs.le hs1 (Nat.sub_le _ _)
  rw [inv_eq_one_div]
  apply (le_div_iff₀ (pow_pos hs n)).mpr
  nlinarith [mul_le_mul_of_nonneg_right hp (norm_nonneg (a j))]
theorem exists_norm_bound_of_critical_values (n : ℕ) (hn : 2 ≤ n) (M : ℝ) :
    ∃ B : ℝ, ∀ a ∈ criticalBoundedCoefficients n M, ‖a‖ ≤ B := by
  obtain ⟨ε, hε, hgap⟩ := exists_critical_value_lower_bound n hn
  refine ⟨max 1 (M / ε), ?_⟩
  intro a ha
  by_cases ha1 : ‖a‖ ≤ 1
  · exact ha1.trans (le_max_left _ _)
  · obtain ⟨s, hs, hs1, hnorm⟩ := exists_normalized_scaledCoefficients n a (lt_of_not_ge ha1)
    obtain ⟨ζ, hζ, hζgap⟩ := hgap (scaledCoefficients n s a)
      (scaledCoefficients_centered n (by omega) s a ha.1) hnorm
    have hb := scaledCoefficients_critical_bound n s hs a M ha.2 ζ hζ
    have hεM : ε < s ^ n * M := hζgap.trans_le hb
    have hinv : (s ^ n)⁻¹ ≤ M / ε := by
      apply (le_div_iff₀ hε).mpr
      apply (mul_le_mul_iff_right₀ (pow_pos hs n)).mp
      simpa [mul_assoc, mul_comm, mul_left_comm, pow_ne_zero n hs.ne'] using hεM.le
    exact (norm_le_inv_pow_of_scaled_norm_one n s hs hs1 a hnorm).trans
      (hinv.trans (le_max_right _ _))
end EHPExterior
end
section
open Polynomial
namespace EHPExterior
def deformationQuotient (p : ℂ[X]) : ℂ[X] := p ^ 2 / p.derivative
def deformationRemainder (p : ℂ[X]) : ℂ[X] := p ^ 2 % p.derivative
theorem deformation_division (p : ℂ[X]) :
    p ^ 2 = p.derivative * deformationQuotient p + deformationRemainder p := by
  exact (EuclideanDomain.div_add_mod (p ^ 2) p.derivative).symm
theorem deformationRemainder_natDegree_lt (p : ℂ[X]) (hn : 2 ≤ p.natDegree) :
    (deformationRemainder p).natDegree < p.natDegree - 1 := by
  have hd : p.derivative.natDegree ≠ 0 := by rw [natDegree_derivative]; omega
  simpa [deformationRemainder, natDegree_derivative] using natDegree_mod_lt (p ^ 2) hd
end EHPExterior
end
section
open Polynomial
namespace EHPExterior
def universalMonic (n : ℕ) : (MvPolynomial (Fin n) ℂ)[X] :=
  X ^ n + Polynomial.ofFn n (fun j => MvPolynomial.X j)
theorem universalMonic_monic (n : ℕ) : (universalMonic n).Monic := by
  apply (monic_X_pow n).add_of_left
  simpa only [degree_X_pow] using Polynomial.ofFn_degree_lt (fun j : Fin n =>
    (MvPolynomial.X j : MvPolynomial (Fin n) ℂ))
theorem universalMonic_natDegree (n : ℕ) : (universalMonic n).natDegree = n := by
  rw [universalMonic, natDegree_add_eq_left_of_degree_lt]
  · simp
  · simpa only [degree_X_pow] using Polynomial.ofFn_degree_lt (fun j : Fin n =>
      (MvPolynomial.X j : MvPolynomial (Fin n) ℂ))
theorem universalMonic_specialize (n : ℕ) (a : Fin n → ℂ) :
    (universalMonic n).map (MvPolynomial.eval a) = monicFromCoefficients n a := by
  ext j
  by_cases hj : j < n
  · simp [universalMonic, monicFromCoefficients, coeff_X_pow, hj.ne,
      Polynomial.ofFn_coeff_eq_val_of_lt _ hj]
  · simp [universalMonic, monicFromCoefficients,
      Polynomial.ofFn_coeff_eq_zero_of_ge _ (by omega : n ≤ j)]
def universalNormalizedDerivative (n : ℕ) : (MvPolynomial (Fin n) ℂ)[X] :=
  C (MvPolynomial.C (n : ℂ)⁻¹) * (universalMonic n).derivative
theorem universalNormalizedDerivative_monic (n : ℕ) (hn : 0 < n) :
    (universalNormalizedDerivative n).Monic := by
  apply monic_C_mul_of_mul_leadingCoeff_eq_one
  rw [leadingCoeff_derivative, (universalMonic_monic n).leadingCoeff,
    universalMonic_natDegree, one_mul]
  have hnc : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  simpa only [← map_natCast (MvPolynomial.C : ℂ →+* MvPolynomial (Fin n) ℂ),
    ← map_mul, inv_mul_cancel₀ hnc, map_one]
theorem universalNormalizedDerivative_specialize (n : ℕ) (a : Fin n → ℂ) :
    (universalNormalizedDerivative n).map (MvPolynomial.eval a) =
      C (n : ℂ)⁻¹ * (monicFromCoefficients n a).derivative := by
  simp only [universalNormalizedDerivative, Polynomial.map_mul, Polynomial.map_C,
    MvPolynomial.eval_C, ← derivative_map, universalMonic_specialize]
theorem polynomial_mod_C_mul (p q : ℂ[X]) (a : ℂ) (ha : a ≠ 0) :
    p % (C a * q) = p % q := by
  rw [EuclideanDomain.mod_eq_sub_mul_div, EuclideanDomain.mod_eq_sub_mul_div, div_C_mul]
  congr 1
  rw [mul_assoc, mul_left_comm q, ← mul_assoc, ← C_mul, mul_inv_cancel₀ ha, C_1, one_mul]
def universalTargetRemainder (n : ℕ) (G : ℂ[X]) : (MvPolynomial (Fin n) ℂ)[X] :=
  (G.map MvPolynomial.C).comp (universalMonic n) %ₘ universalNormalizedDerivative n
theorem universalTargetRemainder_specialize (n : ℕ) (hn : 0 < n)
    (G : ℂ[X]) (a : Fin n → ℂ) :
    (universalTargetRemainder n G).map (MvPolynomial.eval a) =
      G.comp (monicFromCoefficients n a) % (monicFromCoefficients n a).derivative := by
  rw [universalTargetRemainder, map_modByMonic _ (universalNormalizedDerivative_monic n hn)]
  have hg : (G.map MvPolynomial.C).map (MvPolynomial.eval a) = G := by
    ext j
    simp
  rw [Polynomial.map_comp, hg, universalMonic_specialize,
    universalNormalizedDerivative_specialize]
  have hmon : (C (n : ℂ)⁻¹ * (monicFromCoefficients n a).derivative).Monic := by
    rw [← universalNormalizedDerivative_specialize n a]
    exact (universalNormalizedDerivative_monic n hn).map (MvPolynomial.eval a)
  rw [modByMonic_eq_mod _ hmon]
  exact polynomial_mod_C_mul _ _ _ (inv_ne_zero (Nat.cast_ne_zero.mpr hn.ne'))
theorem analytic_targetRemainder_coeff (n : ℕ) (hn : 0 < n) (G : ℂ[X]) (j : ℕ) :
    AnalyticOnNhd ℂ
      (fun a : Fin n → ℂ =>
        (G.comp (monicFromCoefficients n a) % (monicFromCoefficients n a).derivative).coeff j)
      Set.univ := by
  have h := AnalyticOnNhd.eval_mvPolynomial ((universalTargetRemainder n G).coeff j)
  convert h using 1
  all_goals try with_reducible_and_instances rfl
  funext a
  have he := congrArg (fun p : ℂ[X] => p.coeff j)
    (universalTargetRemainder_specialize n hn G a)
  simpa only [coeff_map] using he.symm
end EHPExterior
end
section
open Polynomial
namespace EHPExterior
def universalTargetQuotient (n : ℕ) (G : ℂ[X]) : (MvPolynomial (Fin n) ℂ)[X] :=
  C (MvPolynomial.C (n : ℂ)⁻¹) *
    ((G.map MvPolynomial.C).comp (universalMonic n) /ₘ universalNormalizedDerivative n)
theorem universalTargetQuotient_specialize (n : ℕ) (hn : 0 < n)
    (G : ℂ[X]) (a : Fin n → ℂ) :
    (universalTargetQuotient n G).map (MvPolynomial.eval a) =
      G.comp (monicFromCoefficients n a) / (monicFromCoefficients n a).derivative := by
  rw [universalTargetQuotient, Polynomial.map_mul, Polynomial.map_C,
    MvPolynomial.eval_C, map_divByMonic _ (universalNormalizedDerivative_monic n hn)]
  have hg : (G.map MvPolynomial.C).map (MvPolynomial.eval a) = G := by
    ext j
    simp
  rw [Polynomial.map_comp, hg, universalMonic_specialize,
    universalNormalizedDerivative_specialize]
  have hmon : (C (n : ℂ)⁻¹ * (monicFromCoefficients n a).derivative).Monic := by
    rw [← universalNormalizedDerivative_specialize n a]
    exact (universalNormalizedDerivative_monic n hn).map (MvPolynomial.eval a)
  rw [divByMonic_eq_div _ hmon, div_C_mul, inv_inv, ← mul_assoc, ← C_mul,
    inv_mul_cancel₀ (Nat.cast_ne_zero.mpr hn.ne'), C_1, one_mul]
theorem analytic_universal_eval (n : ℕ) (Q : (MvPolynomial (Fin n) ℂ)[X]) :
    AnalyticOnNhd ℂ
      (fun x : (Fin n → ℂ) × ℂ => (Q.map (MvPolynomial.eval x.1)).eval x.2)
      Set.univ := by
  induction Q using Polynomial.induction_on' with
  | add p q hp hq =>
      simpa only [Polynomial.map_add, eval_add, Pi.add_apply] using! hp.add hq
  | monomial j a =>
      have ha := AnalyticOnNhd.eval_continuousLinearMap
        (ContinuousLinearMap.fst ℂ (Fin n → ℂ) ℂ) a
      have hz : AnalyticOnNhd ℂ (fun x : (Fin n → ℂ) × ℂ => x.2) Set.univ :=
        fun x _ => (ContinuousLinearMap.snd ℂ (Fin n → ℂ) ℂ).analyticAt x
      simpa only [map_monomial, eval_monomial, Pi.pow_apply] using! ha.mul (hz.pow j)
theorem analytic_targetQuotient_eval (n : ℕ) (hn : 0 < n) (G : ℂ[X]) :
    AnalyticOnNhd ℂ
      (fun x : (Fin n → ℂ) × ℂ =>
        (G.comp (monicFromCoefficients n x.1) /
          (monicFromCoefficients n x.1).derivative).eval x.2) Set.univ := by
  simpa only [universalTargetQuotient_specialize n hn G] using
    analytic_universal_eval n (universalTargetQuotient n G)
end EHPExterior
end
section
open MvPolynomial
open scoped BigOperators
namespace EHPExterior
theorem mvPolynomial_curve_hasDerivAt {σ : Type*} [Fintype σ]
    (P : MvPolynomial σ ℂ) (f : ℂ → σ → ℂ) (f' : σ → ℂ) (z : ℂ)
    (hf : ∀ i, HasDerivAt (fun t => f t i) (f' i) z) :
    HasDerivAt (fun t => MvPolynomial.eval (f t) P)
      (∑ i, MvPolynomial.eval (f z) (pderiv i P) * f' i) z := by
  classical
  induction P using MvPolynomial.induction_on with
  | C a => simpa only [eval_C, pderiv_C, map_zero, zero_mul, Finset.sum_const_zero]
      using hasDerivAt_const z a
  | add P Q hP hQ =>
    change HasDerivAt (fun t => MvPolynomial.eval (f t) P)
      (∑ i, MvPolynomial.eval (f z) (pderiv i P) * f' i) z at hP
    change HasDerivAt (fun t => MvPolynomial.eval (f t) Q)
      (∑ i, MvPolynomial.eval (f z) (pderiv i Q) * f' i) z at hQ
    simpa only [map_add, add_mul, Finset.sum_add_distrib] using! HasDerivAt.add hP hQ
  | mul_X P j hP =>
    change HasDerivAt (fun t => MvPolynomial.eval (f t) P)
      (∑ i, MvPolynomial.eval (f z) (pderiv i P) * f' i) z at hP
    have hterm (i : σ) : MvPolynomial.eval (f z) (pderiv i (P * X j)) * f' i =
        MvPolynomial.eval (f z) (pderiv i P) * f' i * f z j +
          if i = j then MvPolynomial.eval (f z) P * f' j else 0 := by
      by_cases hij : i = j
      · subst i
        simp only [pderiv_mul, map_add, map_mul, eval_X, pderiv_X_self, map_one,
          mul_one, ite_true, eq_self]
        ring
      · simp only [pderiv_mul, map_add, map_mul, eval_X, pderiv_X_of_ne (Ne.symm hij),
          map_zero, mul_zero, add_zero, if_neg hij]
        ring
    have hsum : (∑ i, MvPolynomial.eval (f z) (pderiv i (P * X j)) * f' i) =
        (∑ i, MvPolynomial.eval (f z) (pderiv i P) * f' i) * f z j +
          MvPolynomial.eval (f z) P * f' j := by
      simp_rw [hterm]
      rw [Finset.sum_add_distrib, ← Finset.sum_mul]
      simp
    simpa only [map_mul, eval_X, hsum] using! HasDerivAt.mul hP (hf j)
def bivariateEval (P : MvPolynomial (Fin 2) ℂ) (t y : ℂ) : ℂ :=
  MvPolynomial.eval ![t, y] P
theorem bivariateEval_hasDerivAt (P : MvPolynomial (Fin 2) ℂ)
    (t y : ℂ → ℂ) (t' y' z : ℂ)
    (ht : HasDerivAt t t' z) (hy : HasDerivAt y y' z) :
    HasDerivAt (fun w => bivariateEval P (t w) (y w))
      (bivariateEval (pderiv 0 P) (t z) (y z) * t' +
        bivariateEval (pderiv 1 P) (t z) (y z) * y') z := by
  have H := mvPolynomial_curve_hasDerivAt P (fun w => ![t w, y w]) ![t', y'] z
    (fun i => by fin_cases i <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one] <;> assumption)
  simpa only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, bivariateEval] using H
theorem bivariateEval_analyticAt {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (P : MvPolynomial (Fin 2) ℂ) (t y : E → ℂ) (z : E)
    (ht : AnalyticAt ℂ t z) (hy : AnalyticAt ℂ y z) :
    AnalyticAt ℂ (fun w => bivariateEval P (t w) (y w)) z := by
  apply AnalyticAt.aeval_mvPolynomial
  intro i
  fin_cases i <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one] <;> assumption
theorem bivariateEval_continuous (P : MvPolynomial (Fin 2) ℂ) :
    Continuous (fun x : ℂ × ℂ => bivariateEval P x.1 x.2) := by
  apply continuous_iff_continuousAt.mpr
  intro x
  exact (bivariateEval_analyticAt P Prod.fst Prod.snd x
    ((ContinuousLinearMap.fst ℂ ℂ ℂ).analyticAt x)
    ((ContinuousLinearMap.snd ℂ ℂ ℂ).analyticAt x)).continuousAt
end EHPExterior
end
section
open Polynomial Filter Set
open scoped Topology NNReal
namespace EHPExterior
theorem monic_sub_C_of_positive_degree (p : ℂ[X]) (hp : p.Monic)
    (hn : 0 < p.natDegree) (w : ℂ) : (p - C w).Monic :=
  hp.sub_of_left (degree_C_le.trans_lt (natDegree_pos_iff_degree_pos.mp hn))
end EHPExterior
end
section
open Polynomial Filter Set
open scoped Topology NNReal
namespace EHPExterior
theorem norm_le_of_monic_eval_le (p : ℂ[X]) (hp : p.Monic)
    (hn : 0 < p.natDegree) (C₀ R : ℝ) (hC : 0 ≤ C₀) (hR : 0 ≤ R)
    (hc : ∀ j < p.natDegree, ‖p.coeff j‖ ≤ C₀) (z : ℂ) (hz : ‖p.eval z‖ ≤ R) :
    ‖z‖ ≤ C₀ + R + 1 := by
  let q := p - C (p.eval z)
  let B : ℝ≥0 := ⟨C₀ + R, by positivity⟩
  have hq : q.Monic := monic_sub_C_of_positive_degree p hp hn _
  have hd : q.natDegree = p.natDegree := natDegree_sub_C
  have hcoeff (j : ℕ) (hj : j < q.natDegree) : ‖q.coeff j‖₊ ≤ B := by
    apply NNReal.coe_le_coe.mp
    change ‖q.coeff j‖ ≤ C₀ + R
    have H := hc j (by simpa only [hd] using hj)
    dsimp [q]
    rw [coeff_sub, coeff_C]
    split_ifs with hj0
    · exact (norm_sub_le _ _).trans (add_le_add H hz)
    · simpa only [sub_zero] using H.trans (by linarith)
  have hcb : q.cauchyBound ≤ B + 1 := by
    simp only [cauchyBound, hq.leadingCoeff, nnnorm_one, div_one]
    exact add_le_add (Finset.sup_le (fun j hj => hcoeff j (Finset.mem_range.mp hj))) le_rfl
  have hzroot : q.IsRoot z := by simp [q, IsRoot]
  have H := (hzroot.norm_lt_cauchyBound hq.ne_zero).le.trans hcb
  exact_mod_cast H
end EHPExterior
end
section
open Polynomial Complex Filter Metric Set
open scoped Topology BigOperators
namespace EHPExterior
def homogenizedPolynomial (p : ℂ[X]) : MvPolynomial (Fin 2) ℂ :=
  ∑ j ∈ p.support, MvPolynomial.C (p.coeff j) *
    MvPolynomial.X 0 ^ (p.natDegree - j) * MvPolynomial.X 1 ^ j
theorem homogenizedPolynomial_eval (p : ℂ[X]) (t y : ℂ) :
    bivariateEval (homogenizedPolynomial p) t y = (p.scaleRoots t).eval y := by
  simp only [homogenizedPolynomial, bivariateEval, map_sum, map_mul, map_pow,
    MvPolynomial.eval_C, MvPolynomial.eval_X, Matrix.cons_val_zero, Matrix.cons_val_one,
    scaleRoots, eval_finsetSum, eval_monomial]
theorem homogenizedPolynomial_eval_zero (p : ℂ[X]) (hp : p.Monic) (y : ℂ) :
    bivariateEval (homogenizedPolynomial p) 0 y = y ^ p.natDegree := by
  rw [homogenizedPolynomial_eval, scaleRoots_zero, hp.leadingCoeff, one_smul, eval_pow, eval_X]
theorem homogenizedPolynomial_partial_y (p : ℂ[X]) (t y : ℂ) :
    bivariateEval (MvPolynomial.pderiv 1 (homogenizedPolynomial p)) t y =
      (p.scaleRoots t).derivative.eval y := by
  have H := bivariateEval_hasDerivAt (homogenizedPolynomial p)
    (fun _ => t) (fun z => z) 0 1 y (hasDerivAt_const y t) (hasDerivAt_id y)
  simp only [homogenizedPolynomial_eval, mul_zero, mul_one, zero_add] at H
  exact H.unique ((p.scaleRoots t).hasDerivAt y)
theorem homogenizedPolynomial_eval_nonzero (p : ℂ[X]) (t y : ℂ) (ht : t ≠ 0) :
    bivariateEval (homogenizedPolynomial p) t y = t ^ p.natDegree * p.eval (y / t) := by
  rw [homogenizedPolynomial_eval]
  have he : t * (y / t) = y := by field_simp
  conv_lhs => rw [← he, scaleRoots_eval_mul]
theorem scaleRoots_derivative_eval_mul (p : ℂ[X]) (t y : ℂ) :
    (p.scaleRoots t).derivative.eval (t * y) * t =
      t ^ p.natDegree * p.derivative.eval y := by
  have H₁ := ((p.scaleRoots t).hasDerivAt (t * y)).comp y ((hasDerivAt_id y).const_mul t)
  have H₂ := (p.hasDerivAt y).const_mul (t ^ p.natDegree)
  simp only [mul_one, Function.comp_def] at H₁
  have he : (fun y => (p.scaleRoots t).eval (t * y)) =
      (fun y => t ^ p.natDegree * p.eval y) := funext (fun y => scaleRoots_eval_mul p y t)
  rw [he] at H₁
  exact H₁.unique H₂
theorem homogenizedPolynomial_partial_ne_zero (p : ℂ[X]) (hp : p.Monic)
    (hn : 0 < p.natDegree)
    (hcv : ∀ ζ, IsCriticalPoint p ζ → ‖p.eval ζ‖ ≤ 1)
    (t y : ℂ) (hy : bivariateEval (homogenizedPolynomial p) t y = 1) (ht : ‖t‖ < 1 := by simpa only [mem_ball, dist_zero_right] using hz) :
    bivariateEval (MvPolynomial.pderiv 1 (homogenizedPolynomial p)) t y ≠ 0 := by
  rw [homogenizedPolynomial_partial_y]
  by_cases ht0 : t = 0
  · subst t
    rw [homogenizedPolynomial_eval_zero p hp] at hy
    have hy0 : y ≠ 0 := by intro he; rw [he, zero_pow hn.ne'] at hy; exact zero_ne_one hy
    rw [scaleRoots_zero, hp.leadingCoeff, one_smul, derivative_X_pow, eval_mul,
      eval_C, eval_pow, eval_X]
    exact mul_ne_zero (Nat.cast_ne_zero.mpr hn.ne') (pow_ne_zero _ hy0)
  · intro hzero
    have he : t * (y / t) = y := by field_simp
    have H := scaleRoots_derivative_eval_mul p t (y / t)
    rw [he, hzero, zero_mul] at H
    have hd : p.derivative.eval (y / t) = 0 :=
      (mul_eq_zero.mp H.symm).resolve_left (pow_ne_zero _ ht0)
    have hv := hcv (y / t) hd
    rw [homogenizedPolynomial_eval_nonzero p t y ht0] at hy
    have hnorm := congrArg norm hy
    rw [norm_mul, norm_pow, norm_one] at hnorm
    have hpow : ‖t‖ ^ p.natDegree < 1 := pow_lt_one₀ (norm_nonneg t) ht hn.ne'
    have Hle := mul_le_mul_of_nonneg_left hv (pow_nonneg (norm_nonneg t) p.natDegree)
    rw [mul_one, hnorm] at Hle
    exact (not_lt_of_ge Hle) hpow
end EHPExterior
end
section
open Polynomial Complex Filter Metric Set
open scoped Topology BigOperators
namespace EHPExterior
theorem homogenized_root_norm_le (p : ℂ[X]) (hp : p.Monic) (hn : 0 < p.natDegree)
    (t y : ℂ) (ht : ‖t‖ ≤ 1) (hy : bivariateEval (homogenizedPolynomial p) t y = 1) :
    ‖y‖ ≤ ‖Polynomial.toFn p.natDegree p‖ + 2 := by
  have H := norm_le_of_monic_eval_le (p.scaleRoots t) ((monic_scaleRoots_iff t).mpr hp)
    (by simpa only [natDegree_scaleRoots] using hn)
    ‖Polynomial.toFn p.natDegree p‖ 1 (norm_nonneg _) zero_le_one
    (fun j hj => ?_) y (by rw [← homogenizedPolynomial_eval, hy, norm_one])
  · linarith
  · rw [coeff_scaleRoots, norm_mul, norm_pow]
    apply (mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ (norm_nonneg t) ht)).trans
    exact norm_le_pi_norm (Polynomial.toFn p.natDegree p)
      ⟨j, by simpa only [natDegree_scaleRoots] using hj⟩
theorem homogenized_implicit_bounds (p : ℂ[X]) (hp : p.Monic) (hn : 0 < p.natDegree)
    (hcv : ∀ ζ, IsCriticalPoint p ζ → ‖p.eval ζ‖ ≤ 1)
    (R : ℝ) (hR : 0 < R) (hR1 : R < 1) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ t y : ℂ, ‖t‖ ≤ R →
      bivariateEval (homogenizedPolynomial p) t y = 1 →
      ‖y‖ ≤ B ∧
      ‖(bivariateEval (MvPolynomial.pderiv 1 (homogenizedPolynomial p)) t y)⁻¹‖ ≤ B := by
  let S : Set (ℂ × ℂ) := {x | ‖x.1‖ ≤ R ∧ bivariateEval (homogenizedPolynomial p) x.1 x.2 = 1}
  let C₀ : ℝ := ‖Polynomial.toFn p.natDegree p‖ + 2
  have hSclosed : IsClosed S :=
    (isClosed_le (continuous_norm.comp continuous_fst) continuous_const).inter
      (isClosed_eq (bivariateEval_continuous (homogenizedPolynomial p)) continuous_const)
  have hS : IsCompact S :=
    ((isCompact_closedBall (0 : ℂ) R).prod (isCompact_closedBall (0 : ℂ) C₀)).of_isClosed_subset
      hSclosed (by
        intro x hx
        exact ⟨by simpa only [mem_closedBall, dist_zero_right] using hx.1,
          by simpa only [mem_closedBall, dist_zero_right, C₀] using
            homogenized_root_norm_le p hp hn x.1 x.2 (hx.1.trans hR1.le) hx.2⟩)
  have hne (x : ℂ × ℂ) (hx : x ∈ S) :
      bivariateEval (MvPolynomial.pderiv 1 (homogenizedPolynomial p)) x.1 x.2 ≠ 0 :=
    homogenizedPolynomial_partial_ne_zero p hp hn hcv x.1 x.2 hx.2 (hx.1.trans_lt hR1)
  have hc : ContinuousOn (fun x : ℂ × ℂ =>
      (bivariateEval (MvPolynomial.pderiv 1 (homogenizedPolynomial p)) x.1 x.2)⁻¹) S :=
    (bivariateEval_continuous _).continuousOn.inv₀ hne
  obtain ⟨B, hB, hbound⟩ := (hS.image_of_continuousOn hc).isBounded.exists_pos_norm_le
  refine ⟨max C₀ B, hB.le.trans (le_max_right _ _), ?_⟩
  intro t y ht hy
  refine ⟨(homogenized_root_norm_le p hp hn t y (ht.trans hR1.le) hy).trans
    (le_max_left _ _), ?_⟩
  exact (hbound _ ⟨(t, y), ⟨ht, hy⟩, rfl⟩).trans (le_max_right _ _)
end EHPExterior
end
section
open Metric Filter
open scoped Topology
namespace EHPExterior
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
theorem exists_entire_picard_iterates (V : E → E) (hV : Differentiable ℂ V) (a : E) :
    ∃ F : ℕ → ℂ → E,
      (∀ z, F 0 z = a) ∧
      (∀ k, F k 0 = a) ∧
      (∀ k, Differentiable ℂ (F k)) ∧
      (∀ k z, HasDerivAt (F (k + 1)) (V (F k z)) z) := by
  let A := {f : ℂ → E // Differentiable ℂ f}
  have hex (f : A) : ∃ g : ℂ → E, g 0 = a ∧ ∀ z, HasDerivAt g (V (f.val z)) z := by
    obtain ⟨g, hg0, hg⟩ := (hV.comp f.property).isExactOn_univ.with_val_at 0 a
    exact ⟨g, hg0, fun z => hg z (Set.mem_univ z)⟩
  choose g hg0 hg using hex
  let next (f : A) : A := ⟨g f, fun z => (hg f z).differentiableAt⟩
  let initial : A := ⟨fun _ => a, differentiable_const a⟩
  let F (k : ℕ) : A := next^[k] initial
  have hnext (k : ℕ) : F (k + 1) = next (F k) := Function.iterate_succ_apply' next k initial
  refine ⟨fun k => (F k).val, (fun z => rfl), ?_, (fun k => (F k).property), ?_⟩
  · intro k
    cases k with
    | zero => rfl
    | succ k =>
      change (F (k + 1)).val 0 = a
      rw [hnext]
      exact hg0 (F k)
  · intro k z
    change HasDerivAt (F (k + 1)).val (V ((F k).val z)) z
    rw [hnext]
    exact hg (F k) z
theorem picard_iterates_range (V : E → E) (a : E) (F : ℕ → ℂ → E)
    (hinit : ∀ z, F 0 z = a) (hzero : ∀ k, F k 0 = a)
    (hderiv : ∀ k z, HasDerivAt (F (k + 1)) (V (F k z)) z)
    (r R M : ℝ) (hr : 0 ≤ r) (hR : 0 ≤ R) (hM : 0 ≤ M) (hsize : M * r ≤ R)
    (hbound : ∀ x, ‖x - a‖ ≤ R → ‖V x‖ ≤ M) :
    ∀ k z, ‖z‖ ≤ r → ‖F k z - a‖ ≤ R := by
  intro k
  induction k with
  | zero => simp [hinit, hR]
  | succ k ih =>
    intro z hz
    have H := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun w (_ : w ∈ closedBall (0 : ℂ) r) => (hderiv k w).hasDerivWithinAt)
      (fun w hw => hbound (F k w) (ih w (by simpa using hw)))
      (convex_closedBall (0 : ℂ) r) (mem_closedBall_self hr)
      (show z ∈ closedBall (0 : ℂ) r by simpa using hz)
    rw [hzero, sub_zero] at H
    exact H.trans ((mul_le_mul_of_nonneg_left hz hM).trans hsize)
theorem picard_iterates_difference (V : E → E) (a : E) (F : ℕ → ℂ → E)
    (hinit : ∀ z, F 0 z = a) (hzero : ∀ k, F k 0 = a)
    (hderiv : ∀ k z, HasDerivAt (F (k + 1)) (V (F k z)) z)
    (r R M L : ℝ) (hr : 0 ≤ r) (hR : 0 ≤ R) (hM : 0 ≤ M) (hL : 0 ≤ L)
    (hsize : M * r ≤ R)
    (hbound : ∀ x, ‖x - a‖ ≤ R → ‖V x‖ ≤ M)
    (hlip : ∀ x y, ‖x - a‖ ≤ R → ‖y - a‖ ≤ R → ‖V x - V y‖ ≤ L * ‖x - y‖) :
    ∀ k z, ‖z‖ ≤ r → ‖F (k + 1) z - F k z‖ ≤ (M * r) * (L * r) ^ k := by
  have hrange := picard_iterates_range V a F hinit hzero hderiv r R M hr hR hM hsize hbound
  intro k
  induction k with
  | zero =>
    intro z hz
    have H := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun w (_ : w ∈ closedBall (0 : ℂ) r) => (hderiv 0 w).hasDerivWithinAt)
      (fun w hw => hbound (F 0 w) (hrange 0 w (by simpa using hw)))
      (convex_closedBall (0 : ℂ) r) (mem_closedBall_self hr)
      (show z ∈ closedBall (0 : ℂ) r by simpa using hz)
    simp only [hzero, sub_zero] at H
    simpa only [hinit, pow_zero, mul_one] using
      H.trans (mul_le_mul_of_nonneg_left hz hM)
  | succ k ih =>
    intro z hz
    have H := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun w (_ : w ∈ closedBall (0 : ℂ) r) =>
        ((hderiv (k + 1) w).sub (hderiv k w)).hasDerivWithinAt)
      (fun w hw => (hlip (F (k + 1) w) (F k w)
        (hrange (k + 1) w (by simpa using hw)) (hrange k w (by simpa using hw))).trans
        (mul_le_mul_of_nonneg_left (ih w (by simpa using hw)) hL))
      (convex_closedBall (0 : ℂ) r) (mem_closedBall_self hr)
      (show z ∈ closedBall (0 : ℂ) r by simpa using hz)
    simp only [Pi.sub_apply, hzero, sub_self, sub_zero] at H
    calc
      _ ≤ (L * ((M * r) * (L * r) ^ k)) * ‖z‖ := H
      _ ≤ (L * ((M * r) * (L * r) ^ k)) * r :=
        mul_le_mul_of_nonneg_left hz (by positivity)
      _ = (M * r) * (L * r) ^ (k + 1) := by ring
end EHPExterior
end
section
open Metric Filter
open scoped Topology
namespace EHPExterior
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
theorem uniform_limit_of_geometric_differences (F : ℕ → ℂ → E) (a : E)
    (hinit : ∀ z, F 0 z = a) (s : Set ℂ) (C q : ℝ)
    (hq0 : 0 ≤ q) (hq1 : q < 1)
    (hbound : ∀ k z, z ∈ s → ‖F (k + 1) z - F k z‖ ≤ C * q ^ k) :
    ∃ f : ℂ → E, TendstoUniformlyOn F f atTop s := by
  have hsum : Summable (fun k : ℕ => C * q ^ k) :=
    (summable_geometric_of_lt_one hq0 hq1).mul_left C
  have HU := tendstoUniformlyOn_tsum_nat hsum hbound
  have HC : TendstoUniformlyOn (fun _ : ℕ => fun _ : ℂ => a) (fun _ => a) atTop s :=
    tendsto_const_nhds.tendstoUniformlyOn_const s
  have H := HC.add HU
  refine ⟨fun z => a + ∑' k, (F (k + 1) z - F k z), ?_⟩
  convert H using 1
  case e'_6 => funext z; rfl
  funext k z
  simp only [Pi.add_apply]
  rw [Finset.sum_range_sub (fun i => F i z), hinit]
  abel
theorem exists_holomorphic_ode_of_bounds (V : E → E) (hV : Differentiable ℂ V) (a : E)
    (r R M L : ℝ) (hr : 0 < r) (hR : 0 ≤ R) (hM : 0 ≤ M) (hL : 0 ≤ L)
    (hsize : M * r ≤ R) (hcontract : L * r < 1)
    (hbound : ∀ x, ‖x - a‖ ≤ R → ‖V x‖ ≤ M)
    (hlip : ∀ x y, ‖x - a‖ ≤ R → ‖y - a‖ ≤ R → ‖V x - V y‖ ≤ L * ‖x - y‖) :
    ∃ f : ℂ → E, f 0 = a ∧
      (∀ z ∈ ball (0 : ℂ) r, HasDerivAt f (V (f z)) z) ∧
      (∀ z ∈ closedBall (0 : ℂ) r, ‖f z - a‖ ≤ R) := by
  obtain ⟨F, hinit, hzero, hhol, hderiv⟩ := exists_entire_picard_iterates V hV a
  have hdiff := picard_iterates_difference V a F hinit hzero hderiv r R M L
    hr.le hR hM hL hsize hbound hlip
  obtain ⟨f, HU⟩ := uniform_limit_of_geometric_differences F a hinit (closedBall (0 : ℂ) r)
    (M * r) (L * r) (mul_nonneg hL hr.le) hcontract
    (fun k z hz => hdiff k z (by simpa using hz))
  have HL := (HU.mono ball_subset_closedBall).tendstoLocallyUniformlyOn
  have hhol' : ∀ᶠ k in atTop, DifferentiableOn ℂ (F k) (ball (0 : ℂ) r) :=
    Eventually.of_forall (fun k => (hhol k).differentiableOn)
  have hfhol := HL.differentiableOn hhol' isOpen_ball
  refine ⟨f, ?_, ?_, ?_⟩
  · have H := HU.tendsto_at (mem_closedBall_self hr.le)
    exact tendsto_nhds_unique H (by simpa only [hzero] using
      (tendsto_const_nhds (x := a) : Tendsto (fun _ : ℕ => a) atTop (𝓝 a)))
  · intro z hz
    have HD := (HL.deriv hhol' isOpen_ball).tendsto_at hz
    have HD' := HD.comp (tendsto_add_atTop_nat 1)
    have HV := (hV.continuous.continuousAt.tendsto.comp (HL.tendsto_at hz))
    have he : (fun k : ℕ => deriv (F (k + 1)) z) = fun k => V (F k z) :=
      funext (fun k => (hderiv k z).deriv)
    change Tendsto (fun k : ℕ => deriv (F (k + 1)) z) atTop (𝓝 (deriv f z)) at HD'
    rw [he] at HD'
    have hvalue : deriv f z = V (f z) := tendsto_nhds_unique HD' HV
    rw [← hvalue]
    exact (hfhol.differentiableAt (isOpen_ball.mem_nhds hz)).hasDerivAt
  · intro z hz
    have H := (HU.tendsto_at hz).sub_const a |>.norm
    apply le_of_tendsto H
    exact Eventually.of_forall (fun k =>
      picard_iterates_range V a F hinit hzero hderiv r R M hr.le hR hM hsize hbound
        k z (by simpa using hz))
theorem exists_holomorphic_ode (V : E → E) (hV : AnalyticOnNhd ℂ V Set.univ) (a : E) :
    ∃ r > (0 : ℝ), ∃ f : ℂ → E, f 0 = a ∧
      ∀ z ∈ ball (0 : ℂ) r, HasDerivAt f (V (f z)) z := by
  obtain ⟨L, s, hs, hLs⟩ := (hV a (Set.mem_univ a)).hasStrictFDerivAt.exists_lipschitzOnWith
  obtain ⟨R₀, hR₀, hRs⟩ := Metric.mem_nhds_iff.mp hs
  let R := R₀ / 2
  have hR : 0 < R := by dsimp [R]; positivity
  have hsubset : closedBall a R ⊆ s := by
    apply Set.Subset.trans _ hRs
    exact closedBall_subset_ball (by dsimp [R]; linarith)
  have hlip : ∀ x y, ‖x - a‖ ≤ R → ‖y - a‖ ≤ R →
      ‖V x - V y‖ ≤ (L : ℝ) * ‖x - y‖ := by
    intro x y hx hy
    simpa only [dist_eq_norm] using hLs.dist_le_mul x
      (hsubset (by simpa [mem_closedBall, dist_eq_norm] using hx)) y
      (hsubset (by simpa [mem_closedBall, dist_eq_norm] using hy))
  let M : ℝ := L * R + ‖V a‖
  have hM : 0 ≤ M := by dsimp [M]; positivity
  have hbound : ∀ x, ‖x - a‖ ≤ R → ‖V x‖ ≤ M := by
    intro x hx
    calc
      ‖V x‖ ≤ ‖V x - V a‖ + ‖V a‖ := norm_le_norm_sub_add _ _
      _ ≤ (L : ℝ) * ‖x - a‖ + ‖V a‖ :=
        add_le_add (hlip x a hx (by simpa using hR.le)) le_rfl
      _ ≤ M := add_le_add (mul_le_mul_of_nonneg_left hx L.coe_nonneg) le_rfl
  let r : ℝ := min (R / (M + 1)) (1 / (2 * ((L : ℝ) + 1)))
  have hr : 0 < r := by dsimp [r]; positivity
  have hsize : M * r ≤ R := by
    have H := (le_div_iff₀ (by positivity : 0 < M + 1)).mp (min_le_left
      (R / (M + 1)) (1 / (2 * ((L : ℝ) + 1))))
    change r * (M + 1) ≤ R at H
    nlinarith
  have hcontract : (L : ℝ) * r < 1 := by
    have H := (le_div_iff₀ (by positivity : 0 < 2 * ((L : ℝ) + 1))).mp (min_le_right
      (R / (M + 1)) (1 / (2 * ((L : ℝ) + 1))))
    change r * (2 * ((L : ℝ) + 1)) ≤ 1 at H
    nlinarith
  have hd : Differentiable ℂ V := differentiableOn_univ.mp hV.differentiableOn
  obtain ⟨f, hf0, hf, _⟩ := exists_holomorphic_ode_of_bounds V hd a r R M L hr hR.le hM
    L.coe_nonneg hsize hcontract hbound hlip
  exact ⟨r, hr, f, hf0, hf⟩
end EHPExterior
end
section
open Metric Filter
open scoped Topology
namespace EHPExterior
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
theorem holomorphic_ode_unique_on_closedBall (V : ℂ → E → E) (f g : ℂ → E)
    (r L : ℝ) (hr : 0 ≤ r) (hL : 0 ≤ L) (hsmall : L * r < 1)
    (hf : ∀ z ∈ closedBall (0 : ℂ) r, HasDerivAt f (V z (f z)) z)
    (hg : ∀ z ∈ closedBall (0 : ℂ) r, HasDerivAt g (V z (g z)) z)
    (hfg : f 0 = g 0)
    (hbound : ∀ z ∈ closedBall (0 : ℂ) r, ‖V z (f z) - V z (g z)‖ ≤ L * ‖f z - g z‖) :
    Set.EqOn f g (closedBall (0 : ℂ) r) := by
  have hcontf : ContinuousOn f (closedBall (0 : ℂ) r) :=
    fun z hz => (hf z hz).continuousAt.continuousWithinAt
  have hcontg : ContinuousOn g (closedBall (0 : ℂ) r) :=
    fun z hz => (hg z hz).continuousAt.continuousWithinAt
  have hcont : ContinuousOn (fun z => ‖f z - g z‖) (closedBall (0 : ℂ) r) :=
    (hcontf.sub hcontg).norm
  obtain ⟨c, hc, hmax⟩ := (isCompact_closedBall (0 : ℂ) r).exists_isMaxOn
    ⟨0, mem_closedBall_self hr⟩ hcont
  have hnormc : ‖c‖ ≤ r := by simpa using hc
  have H := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun z hz => ((hf z hz).sub (hg z hz)).hasDerivWithinAt)
    (fun z hz => (hbound z hz).trans (mul_le_mul_of_nonneg_left (hmax hz) hL))
    (convex_closedBall (0 : ℂ) r) (mem_closedBall_self hr) hc
  simp only [Pi.sub_apply, hfg, sub_self, sub_zero] at H
  have H' : ‖f c - g c‖ ≤ (L * r) * ‖f c - g c‖ := by
    calc
      _ ≤ (L * ‖f c - g c‖) * ‖c‖ := H
      _ ≤ (L * ‖f c - g c‖) * r := mul_le_mul_of_nonneg_left hnormc (by positivity)
      _ = _ := by ring
  have hz : ‖f c - g c‖ = 0 := by nlinarith [norm_nonneg (f c - g c)]
  intro z hzr
  have Hlast := hmax hzr
  change ‖f z - g z‖ ≤ ‖f c - g c‖ at Hlast
  rw [hz] at Hlast
  exact sub_eq_zero.mp (norm_eq_zero.mp (le_antisymm Hlast (norm_nonneg _)))
theorem holomorphic_ode_eventually_unique (V : E → E) (a : E)
    (hV : AnalyticAt ℂ V a) (f g : ℂ → E)
    (hf : ∀ᶠ z in 𝓝 (0 : ℂ), HasDerivAt f (V (f z)) z)
    (hg : ∀ᶠ z in 𝓝 (0 : ℂ), HasDerivAt g (V (g z)) z)
    (hf0 : f 0 = a) (hg0 : g 0 = a) : f =ᶠ[𝓝 (0 : ℂ)] g := by
  obtain ⟨L, U, hU, hLip⟩ := hV.hasStrictFDerivAt.exists_lipschitzOnWith
  have hfr : ∀ᶠ z in 𝓝 (0 : ℂ), f z ∈ U :=
    hf.self_of_nhds.continuousAt.tendsto.eventually (by
      change U ∈ 𝓝 (f 0)
      rw [hf0]
      exact hU)
  have hgr : ∀ᶠ z in 𝓝 (0 : ℂ), g z ∈ U :=
    hg.self_of_nhds.continuousAt.tendsto.eventually (by
      change U ∈ 𝓝 (g 0)
      rw [hg0]
      exact hU)
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff_ball.mp ((hf.and hg).and (hfr.and hgr))
  let r : ℝ := min (ε / 2) (1 / (2 * ((L : ℝ) + 1)))
  have hr : 0 < r := by dsimp [r]; positivity
  have hre : r < ε := (min_le_left _ _).trans_lt (by linarith)
  have hsmall : (L : ℝ) * r < 1 := by
    have H := (le_div_iff₀ (by positivity : 0 < 2 * ((L : ℝ) + 1))).mp
      (min_le_right (ε / 2) (1 / (2 * ((L : ℝ) + 1))))
    change r * (2 * ((L : ℝ) + 1)) ≤ 1 at H
    nlinarith
  have hb (z : ℂ) (hz : z ∈ closedBall (0 : ℂ) r) :=
    hball z (closedBall_subset_ball hre hz)
  have H := holomorphic_ode_unique_on_closedBall (fun _ => V) f g r L hr.le
    L.coe_nonneg hsmall (fun z hz => (hb z hz).1.1) (fun z hz => (hb z hz).1.2)
    (hf0.trans hg0.symm) (fun z hz => by
      simpa only [dist_eq_norm] using hLip.dist_le_mul (f z) (hb z hz).2.1
        (g z) (hb z hz).2.2)
  exact Filter.mem_of_superset (closedBall_mem_nhds (0 : ℂ) hr) H
theorem holomorphic_ode_unique (V : E → E) (a : E) (hV : AnalyticAt ℂ V a)
    (f g : ℂ → E) (U : Set ℂ) (hU : IsOpen U) (hUc : IsPreconnected U) (h0 : 0 ∈ U)
    (hf : ∀ z ∈ U, HasDerivAt f (V (f z)) z)
    (hg : ∀ z ∈ U, HasDerivAt g (V (g z)) z)
    (hf0 : f 0 = a) (hg0 : g 0 = a) : Set.EqOn f g U := by
  have hfhol : AnalyticOnNhd ℂ f U :=
    (show DifferentiableOn ℂ f U from
      fun z hz => (hf z hz).differentiableAt.differentiableWithinAt).analyticOnNhd hU
  have hghol : AnalyticOnNhd ℂ g U :=
    (show DifferentiableOn ℂ g U from
      fun z hz => (hg z hz).differentiableAt.differentiableWithinAt).analyticOnNhd hU
  apply hfhol.eqOn_of_preconnected_of_eventuallyEq hghol hUc h0
  exact holomorphic_ode_eventually_unique V a hV f g
    (Filter.mem_of_superset (hU.mem_nhds h0) hf)
    (Filter.mem_of_superset (hU.mem_nhds h0) hg) hf0 hg0
end EHPExterior
end
section
open Metric
namespace EHPExterior
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [CompleteSpace E] [ProperSpace E]
theorem exists_uniform_holomorphic_ode_radius_with_bounds (V : E → E)
    (hV : AnalyticOnNhd ℂ V Set.univ) (B : ℝ) (hB : 0 ≤ B) :
    ∃ r > (0 : ℝ), ∃ M ≥ (0 : ℝ), ∀ a : E, ‖a‖ ≤ B → ∃ f : ℂ → E, f 0 = a ∧
      (∀ z ∈ ball (0 : ℂ) r, HasDerivAt f (V (f z)) z) ∧
      (∀ z ∈ closedBall (0 : ℂ) r, ‖f z - a‖ ≤ 1) ∧
      (∀ z ∈ ball (0 : ℂ) r, ‖f z - a‖ ≤ M * ‖z‖) := by
  have hK := isCompact_closedBall (0 : E) (B + 1)
  obtain ⟨M₀, hM₀⟩ := hK.exists_bound_of_continuousOn
    (hV.continuousOn.mono (Set.subset_univ _))
  obtain ⟨L₀, hL₀⟩ := hK.exists_bound_of_continuousOn
    (hV.fderiv.continuousOn.mono (Set.subset_univ _))
  let M : ℝ := max M₀ 0
  let L : ℝ := max L₀ 0
  have hM : 0 ≤ M := le_max_right _ _
  have hL : 0 ≤ L := le_max_right _ _
  let r : ℝ := min (1 / (M + 1)) (1 / (2 * (L + 1)))
  have hr : 0 < r := by dsimp [r]; positivity
  have hsize : M * r ≤ 1 := by
    have H := (le_div_iff₀ (by positivity : 0 < M + 1)).mp
      (min_le_left (1 / (M + 1)) (1 / (2 * (L + 1))))
    change r * (M + 1) ≤ 1 at H
    nlinarith
  have hcontract : L * r < 1 := by
    have H := (le_div_iff₀ (by positivity : 0 < 2 * (L + 1))).mp
      (min_le_right (1 / (M + 1)) (1 / (2 * (L + 1))))
    change r * (2 * (L + 1)) ≤ 1 at H
    nlinarith
  refine ⟨r, hr, M, hM, fun a ha => ?_⟩
  have hsub (x : E) (hx : ‖x - a‖ ≤ 1) : x ∈ closedBall (0 : E) (B + 1) := by
    simp only [mem_closedBall, dist_zero_right]
    calc
      ‖x‖ ≤ ‖x - a‖ + ‖a‖ := norm_le_norm_sub_add _ _
      _ ≤ 1 + B := add_le_add hx ha
      _ = B + 1 := by ring
  have hbound (x : E) (hx : ‖x - a‖ ≤ 1) : ‖V x‖ ≤ M :=
    (hM₀ x (hsub x hx)).trans (le_max_left _ _)
  have hlip (x y : E) (hx : ‖x - a‖ ≤ 1) (hy : ‖y - a‖ ≤ 1) :
      ‖V x - V y‖ ≤ L * ‖x - y‖ := by
    exact (convex_closedBall (0 : E) (B + 1)).norm_image_sub_le_of_norm_fderiv_le
      (fun z _ => (hV z (Set.mem_univ _)).differentiableAt)
      (fun z hz => (hL₀ z hz).trans (le_max_left _ _)) (hsub y hy) (hsub x hx)
  obtain ⟨f, hf0, hf, hfb⟩ := exists_holomorphic_ode_of_bounds V
    (differentiableOn_univ.mp hV.differentiableOn) a r 1 M L hr zero_le_one hM hL
    hsize hcontract hbound hlip
  refine ⟨f, hf0, hf, hfb, ?_⟩
  intro z hz
  have H := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun t ht => (hf t ht).hasDerivWithinAt)
    (fun t ht => hbound (f t) (hfb t (ball_subset_closedBall ht)))
    (convex_ball (0 : ℂ) r) (mem_ball_self hr) hz
  simpa only [hf0, sub_zero] using H
theorem exists_uniform_holomorphic_ode_radius (V : E → E)
    (hV : AnalyticOnNhd ℂ V Set.univ) (B : ℝ) (hB : 0 ≤ B) :
    ∃ r > (0 : ℝ), ∀ a : E, ‖a‖ ≤ B → ∃ f : ℂ → E, f 0 = a ∧
      ∀ z ∈ ball (0 : ℂ) r, HasDerivAt f (V (f z)) z := by
  obtain ⟨r, hr, _, _, H⟩ := exists_uniform_holomorphic_ode_radius_with_bounds V hV B hB
  refine ⟨r, hr, fun a ha => ?_⟩
  obtain ⟨f, h0, hf, _, _⟩ := H a ha
  exact ⟨f, h0, hf⟩
end EHPExterior
end
section
open Metric Filter Set
open scoped Topology
namespace EHPExterior
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
theorem holomorphic_ode_unique_at (V : E → E) (hV : AnalyticOnNhd ℂ V univ)
    (f g : ℂ → E) (U : Set ℂ) (hU : IsOpen U) (hUc : IsPreconnected U)
    (c : ℂ) (hc : c ∈ U)
    (hf : ∀ z ∈ U, HasDerivAt f (V (f z)) z)
    (hg : ∀ z ∈ U, HasDerivAt g (V (g z)) z)
    (hfg : f c = g c) : EqOn f g U := by
  have hfhol : AnalyticOnNhd ℂ f U :=
    (show DifferentiableOn ℂ f U from
      fun z hz => (hf z hz).differentiableAt.differentiableWithinAt).analyticOnNhd hU
  have hghol : AnalyticOnNhd ℂ g U :=
    (show DifferentiableOn ℂ g U from
      fun z hz => (hg z hz).differentiableAt.differentiableWithinAt).analyticOnNhd hU
  have hnear : ∀ᶠ z in 𝓝 (0 : ℂ), c + z ∈ U := by
    have ht : Tendsto (fun z : ℂ => c + z) (𝓝 0) (𝓝 c) := by
      have H : Continuous (fun z : ℂ => c + z) := by fun_prop
      simpa only [add_zero] using H.tendsto 0
    exact ht.eventually (hU.mem_nhds hc)
  have hf' : ∀ᶠ z in 𝓝 (0 : ℂ), HasDerivAt (fun t => f (c + t)) (V (f (c + z))) z := by
    filter_upwards [hnear] with z hz
    simpa only [one_smul, Function.comp_apply] using!
      (hf (c + z) hz).scomp z ((hasDerivAt_id z).const_add c)
  have hg' : ∀ᶠ z in 𝓝 (0 : ℂ), HasDerivAt (fun t => g (c + t)) (V (g (c + z))) z := by
    filter_upwards [hnear] with z hz
    simpa only [one_smul, Function.comp_apply] using!
      (hg (c + z) hz).scomp z ((hasDerivAt_id z).const_add c)
  have H := holomorphic_ode_eventually_unique V (f c) (hV (f c) (mem_univ _))
    (fun t => f (c + t)) (fun t => g (c + t)) hf' hg'
    (by simp) (by simpa using hfg.symm)
  have ht : Tendsto (fun z : ℂ => z - c) (𝓝 c) (𝓝 0) := by
    have H : Continuous (fun z : ℂ => z - c) := by fun_prop
    simpa only [sub_self] using H.tendsto c
  have H' : f =ᶠ[𝓝 c] g := by
    filter_upwards [H.comp_tendsto ht] with z hz
    change f (c + (z - c)) = g (c + (z - c)) at hz
    have he : c + (z - c) = z := by ring
    simpa only [he] using hz
  exact hfhol.eqOn_of_preconnected_of_eventuallyEq hghol hUc hc H'
theorem glue_holomorphic_ode {ι : Type*} (V : E → E)
    (U : ι → Set ℂ) (hU : ∀ i, IsOpen (U i)) (f : ι → ℂ → E)
    (hf : ∀ i z, z ∈ U i → HasDerivAt (f i) (V (f i z)) z)
    (hcompat : ∀ i j z, z ∈ U i → z ∈ U j → f i z = f j z) :
    ∃ g : ℂ → E, (∀ i, EqOn g (f i) (U i)) ∧
      ∀ z ∈ ⋃ i, U i, HasDerivAt g (V (g z)) z := by
  classical
  let g : ℂ → E := fun z => if h : ∃ i, z ∈ U i then f h.choose z else 0
  have heq (i : ι) (z : ℂ) (hz : z ∈ U i) : g z = f i z := by
    have H : ∃ j, z ∈ U j := ⟨i, hz⟩
    dsimp [g]
    rw [dif_pos H]
    exact hcompat H.choose i z H.choose_spec hz
  refine ⟨g, heq, ?_⟩
  intro z hz
  obtain ⟨i, hi⟩ := mem_iUnion.mp hz
  have H : g =ᶠ[𝓝 z] f i := Filter.mem_of_superset ((hU i).mem_nhds hi) (heq i)
  rw [heq i z hi]
  exact (hf i z hi).congr_of_eventuallyEq H
theorem extend_holomorphic_ode_ball (V : E → E) (hV : AnalyticOnNhd ℂ V univ)
    (f : ℂ → E) (r δ B : ℝ) (hr : 0 < r) (hδ : 0 < δ)
    (hf : ∀ z ∈ ball (0 : ℂ) r, HasDerivAt f (V (f z)) z)
    (hbound : ∀ z ∈ ball (0 : ℂ) r, ‖f z‖ ≤ B)
    (hex : ∀ a : E, ‖a‖ ≤ B → ∃ g : ℂ → E, g 0 = a ∧
      ∀ z ∈ ball (0 : ℂ) δ, HasDerivAt g (V (g z)) z) :
    ∃ g : ℂ → E, EqOn g f (ball (0 : ℂ) r) ∧
      ∀ z ∈ ball (0 : ℂ) (r + δ), HasDerivAt g (V (g z)) z := by
  classical
  choose G hG0 hG using fun c : ball (0 : ℂ) r => hex (f c) (hbound c c.property)
  let H : ball (0 : ℂ) r → ℂ → E := fun c z => G c (z - c)
  have hH (c : ball (0 : ℂ) r) (z : ℂ) (hz : z ∈ ball (c : ℂ) δ) :
      HasDerivAt (H c) (V (H c z)) z := by
    have hz' : z - c ∈ ball (0 : ℂ) δ := by simpa [dist_eq_norm] using hz
    simpa only [H, one_smul, Function.comp_apply] using!
      (hG c (z - c) hz').scomp z ((hasDerivAt_id z).sub_const (c : ℂ))
  have hcenter (c : ball (0 : ℂ) r) : H c c = f c := by simpa [H] using hG0 c
  have hlocal (c : ball (0 : ℂ) r) : EqOn (H c) f (ball (c : ℂ) δ ∩ ball 0 r) :=
    holomorphic_ode_unique_at V hV (H c) f _ (isOpen_ball.inter isOpen_ball)
      ((convex_ball (c : ℂ) δ).inter (convex_ball 0 r)).isPreconnected c
      ⟨mem_ball_self hδ, c.property⟩
      (fun z hz => hH c z hz.1) (fun z hz => hf z hz.2) (hcenter c)
  have hcompat (c d : ball (0 : ℂ) r) (z : ℂ)
      (hc : z ∈ ball (c : ℂ) δ) (hd : z ∈ ball (d : ℂ) δ) : H c z = H d z := by
    let m : ℂ := midpoint ℝ (c : ℂ) (d : ℂ)
    have hdist : dist (c : ℂ) (d : ℂ) < 2 * δ := by
      have := dist_triangle (c : ℂ) z (d : ℂ)
      rw [dist_comm (c : ℂ) z] at this
      simp only [mem_ball] at hc hd
      linarith
    have hmc : m ∈ ball (c : ℂ) δ := by
      simp only [mem_ball, m, dist_midpoint_left, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
      norm_num
      linarith
    have hmd : m ∈ ball (d : ℂ) δ := by
      simp only [mem_ball, m, dist_midpoint_right, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
      norm_num
      linarith
    have hmr : m ∈ ball (0 : ℂ) r := (convex_ball (0 : ℂ) r).midpoint_mem c.property d.property
    have he := holomorphic_ode_unique_at V hV (H c) (H d) _
      (isOpen_ball.inter isOpen_ball)
      ((convex_ball (c : ℂ) δ).inter (convex_ball (d : ℂ) δ)).isPreconnected m ⟨hmc, hmd⟩
      (fun w hw => hH c w hw.1) (fun w hw => hH d w hw.2)
      ((hlocal c ⟨hmc, hmr⟩).trans (hlocal d ⟨hmd, hmr⟩).symm)
    exact he ⟨hc, hd⟩
  obtain ⟨g, heq, hg⟩ := glue_holomorphic_ode V (fun c : ball (0 : ℂ) r => ball (c : ℂ) δ)
    (fun _ => isOpen_ball) H hH hcompat
  refine ⟨g, ?_, ?_⟩
  · intro z hz
    exact (heq ⟨z, hz⟩ (mem_ball_self hδ)).trans (hcenter ⟨z, hz⟩)
  · intro z hz
    apply hg z
    obtain ⟨c, hc, hcz⟩ := exists_dist_lt_lt (x := (0 : ℂ)) (z := z) hr hδ (by
      simpa only [mem_ball, dist_comm, add_comm] using hz)
    exact mem_iUnion.mpr ⟨⟨c, by simpa only [mem_ball, dist_comm] using hc⟩,
      by simpa only [mem_ball, dist_comm] using hcz⟩
end EHPExterior
end
section
open Metric Set
namespace EHPExterior
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [CompleteSpace E] [ProperSpace E]
theorem exists_holomorphic_ode_on_ball_of_bound (V : E → E)
    (hV : AnalyticOnNhd ℂ V univ) (a : E) (R B : ℝ) (hR : 0 < R)
    (hbound : ∀ r : ℝ, 0 < r → r ≤ R → ∀ f : ℂ → E, f 0 = a →
      (∀ z ∈ ball (0 : ℂ) r, HasDerivAt f (V (f z)) z) →
      ∀ z ∈ ball (0 : ℂ) r, ‖f z‖ ≤ B) :
    ∃ f : ℂ → E, f 0 = a ∧
      ∀ z ∈ ball (0 : ℂ) R, HasDerivAt f (V (f z)) z := by
  obtain ⟨r₀, hr₀, f₀, hf₀0, hf₀⟩ := exists_holomorphic_ode V hV a
  have hab : ‖a‖ ≤ B := by
    have H := hbound (min r₀ R) (lt_min hr₀ hR) (min_le_right _ _) f₀ hf₀0
      (fun z hz => hf₀ z (ball_subset_ball (min_le_left _ _) hz)) 0
      (mem_ball_self (lt_min hr₀ hR))
    simpa only [hf₀0] using H
  obtain ⟨δ, hδ, hex⟩ := exists_uniform_holomorphic_ode_radius V hV B
    ((norm_nonneg a).trans hab)
  have H (k : ℕ) : ∃ f : ℂ → E, f 0 = a ∧
      ∀ z ∈ ball (0 : ℂ) (min (((k : ℝ) + 1) * δ) R), HasDerivAt f (V (f z)) z := by
    induction k with
    | zero =>
      obtain ⟨f, hf0, hf⟩ := hex a hab
      refine ⟨f, hf0, fun z hz => hf z ?_⟩
      apply ball_subset_ball (min_le_left δ R)
      simpa only [Nat.cast_zero, zero_add, one_mul] using hz
    | succ k ih =>
      obtain ⟨f, hf0, hf⟩ := ih
      let r : ℝ := min (((k : ℝ) + 1) * δ) R
      have hr : 0 < r := lt_min (mul_pos (by positivity) hδ) hR
      obtain ⟨g, hgf, hg⟩ := extend_holomorphic_ode_ball V hV f r δ B hr hδ hf
        (hbound r hr (min_le_right _ _) f hf0 hf) hex
      refine ⟨g, (hgf (mem_ball_self hr)).trans hf0, fun z hz => hg z ?_⟩
      apply ball_subset_ball (show min (((((k + 1 : ℕ) : ℝ)) + 1) * δ) R ≤ r + δ from ?_) hz
      dsimp [r]
      by_cases hk : ((k : ℝ) + 1) * δ ≤ R
      · rw [min_eq_left hk]
        have H := min_le_left (((((k + 1 : ℕ) : ℝ)) + 1) * δ) R
        push_cast at H ⊢
        nlinarith
      · rw [min_eq_right (le_of_not_ge hk)]
        exact (min_le_right _ _).trans (le_add_of_nonneg_right hδ.le)
  obtain ⟨k, hk⟩ := exists_nat_gt (R / δ)
  have hkR : R ≤ ((k : ℝ) + 1) * δ := by
    have H := (div_lt_iff₀ hδ).mp hk
    nlinarith
  simpa only [min_eq_right hkR] using H k
theorem exists_holomorphic_ode_on_unitDisk_of_bound (V : E → E)
    (hV : AnalyticOnNhd ℂ V univ) (a : E)
    (hbound : ∀ R : ℝ, 0 < R → R < 1 → ∃ B : ℝ,
      ∀ r : ℝ, 0 < r → r ≤ R → ∀ f : ℂ → E, f 0 = a →
      (∀ z ∈ ball (0 : ℂ) r, HasDerivAt f (V (f z)) z) →
      ∀ z ∈ ball (0 : ℂ) r, ‖f z‖ ≤ B) :
    ∃ f : ℂ → E, f 0 = a ∧
      ∀ z ∈ ball (0 : ℂ) 1, HasDerivAt f (V (f z)) z := by
  classical
  have hex (R : {r : ℝ // 0 < r ∧ r < 1}) :
      ∃ f : ℂ → E, f 0 = a ∧
        ∀ z ∈ ball (0 : ℂ) R.val, HasDerivAt f (V (f z)) z := by
    obtain ⟨B, hB⟩ := hbound R R.property.1 R.property.2
    exact exists_holomorphic_ode_on_ball_of_bound V hV a R B R.property.1 hB
  choose F hF0 hF using hex
  have hcompat (R S : {r : ℝ // 0 < r ∧ r < 1}) (z : ℂ)
      (hRz : z ∈ ball (0 : ℂ) R.val) (hSz : z ∈ ball (0 : ℂ) S.val) : F R z = F S z := by
    have hmin : 0 < min R.val S.val := lt_min R.property.1 S.property.1
    have heq := holomorphic_ode_unique V a (hV a (mem_univ _)) (F R) (F S)
      (ball (0 : ℂ) (min R.val S.val)) isOpen_ball (convex_ball _ _).isPreconnected
      (mem_ball_self hmin)
      (fun w hw => hF R w (ball_subset_ball (min_le_left _ _) hw))
      (fun w hw => hF S w (ball_subset_ball (min_le_right _ _) hw)) (hF0 R) (hF0 S)
    exact heq (by simpa only [mem_ball, lt_min_iff] using And.intro hRz hSz)
  obtain ⟨f, heq, hf⟩ := glue_holomorphic_ode V
    (fun R : {r : ℝ // 0 < r ∧ r < 1} => ball (0 : ℂ) R.val) (fun _ => isOpen_ball)
    F hF hcompat
  refine ⟨f, ?_, ?_⟩
  · let R : {r : ℝ // 0 < r ∧ r < 1} := ⟨1 / 2, by norm_num⟩
    exact (heq R (mem_ball_self R.property.1)).trans (hF0 R)
  · intro z hz
    have hz1 : ‖z‖ < 1 := by simpa using hz
    let R : {r : ℝ // 0 < r ∧ r < 1} :=
      ⟨(‖z‖ + 1) / 2, by constructor <;> linarith [norm_nonneg z]⟩
    exact hf z (mem_iUnion.mpr ⟨R, by simp only [mem_ball, dist_zero_right, R]; linarith⟩)
end EHPExterior
end
section
namespace EHPExterior
theorem holomorphic_linear_ode_zero (A f : ℂ → ℂ) (U : Set ℂ)
    (hU : IsOpen U) (hUc : IsPreconnected U) (h0 : 0 ∈ U)
    (hA : AnalyticAt ℂ A 0)
    (hf : ∀ z ∈ U, HasDerivAt f (A z * f z) z) (hf0 : f 0 = 0) :
    ∀ z ∈ U, f z = 0 := by
  let V : ℂ × ℂ → ℂ × ℂ := fun x => (1, A x.1 * x.2)
  have hV : AnalyticAt ℂ V (0, 0) := by
    have hAfst : AnalyticAt ℂ (fun x : ℂ × ℂ => A x.1) (0, 0) :=
      hA.comp_of_eq ((ContinuousLinearMap.fst ℂ ℂ ℂ).analyticAt (0, 0)) rfl
    exact analyticAt_const.prod (hAfst.mul
      ((ContinuousLinearMap.snd ℂ ℂ ℂ).analyticAt (0, 0)))
  have H := holomorphic_ode_unique V (0, 0) hV
    (fun z : ℂ => (z, f z)) (fun z : ℂ => (z, 0)) U hU hUc h0
    (fun z hz => (hasDerivAt_id z).prodMk (hf z hz))
    (fun z _ => by simpa only [V, mul_zero] using!
      (hasDerivAt_id z).prodMk (hasDerivAt_const z (0 : ℂ)))
    (by simp only [hf0]) rfl
  intro z hz
  exact congrArg Prod.snd (H hz)
end EHPExterior
end
section
open MvPolynomial Metric Set
open scoped Topology
namespace EHPExterior
def implicitPolynomialVectorField (P : MvPolynomial (Fin 2) ℂ) (x : Fin 3 → ℂ) : Fin 3 → ℂ :=
  let A := bivariateEval (pderiv 0 P) (x 0) (x 1)
  let B₀ := bivariateEval (pderiv 0 (pderiv 1 P)) (x 0) (x 1)
  let B₁ := bivariateEval (pderiv 1 (pderiv 1 P)) (x 0) (x 1)
  ![1, -A * x 2, -(x 2)^2 * (B₀ + B₁ * (-A * x 2))]
theorem implicitPolynomialVectorField_analytic (P : MvPolynomial (Fin 2) ℂ) :
    AnalyticOnNhd ℂ (implicitPolynomialVectorField P) univ := by
  intro x hx
  apply AnalyticAt.pi
  intro i
  have ht := (ContinuousLinearMap.proj (0 : Fin 3) : (Fin 3 → ℂ) →L[ℂ] ℂ).analyticAt x
  have hy := (ContinuousLinearMap.proj (1 : Fin 3) : (Fin 3 → ℂ) →L[ℂ] ℂ).analyticAt x
  have hq := (ContinuousLinearMap.proj (2 : Fin 3) : (Fin 3 → ℂ) →L[ℂ] ℂ).analyticAt x
  have hA := bivariateEval_analyticAt (pderiv 0 P) (fun x : Fin 3 → ℂ => x 0)
    (fun x => x 1) x ht hy
  have hB₀ := bivariateEval_analyticAt (pderiv 0 (pderiv 1 P))
    (fun x : Fin 3 → ℂ => x 0) (fun x => x 1) x ht hy
  have hB₁ := bivariateEval_analyticAt (pderiv 1 (pderiv 1 P))
    (fun x : Fin 3 → ℂ => x 0) (fun x => x 1) x ht hy
  fin_cases i
  · exact analyticAt_const
  · exact hA.neg.mul hq
  · exact (hq.pow 2).neg.mul (hB₀.add (hB₁.mul (hA.neg.mul hq)))
theorem implicitPolynomialFlow_invariants (P : MvPolynomial (Fin 2) ℂ) (a : ℂ)
    (hpartial : bivariateEval (pderiv 1 P) 0 a ≠ 0)
    (f : ℂ → Fin 3 → ℂ) (U : Set ℂ) (hU : IsOpen U) (hUc : IsPreconnected U) (h0 : 0 ∈ U)
    (hf0 : f 0 = ![0, a, (bivariateEval (pderiv 1 P) 0 a)⁻¹])
    (hf : ∀ z ∈ U, HasDerivAt f (implicitPolynomialVectorField P (f z)) z) :
    ∀ z ∈ U, f z 0 = z ∧ bivariateEval P z (f z 1) = bivariateEval P 0 a ∧
      f z 2 * bivariateEval (pderiv 1 P) z (f z 1) = 1 := by
  have hcoord (i : Fin 3) (z : ℂ) (hz : z ∈ U) :
      HasDerivAt (fun t => f t i) (implicitPolynomialVectorField P (f z) i) z :=
    (ContinuousLinearMap.proj i : (Fin 3 → ℂ) →L[ℂ] ℂ).hasFDerivAt.comp_hasDerivAt z (hf z hz)
  have ht (z : ℂ) (hz : z ∈ U) : f z 0 = z := by
    have hd (w : ℂ) (hw : w ∈ U) : HasDerivAt (fun t => f t 0 - t) 0 w := by
      simpa only [implicitPolynomialVectorField, Matrix.cons_val_zero, sub_self] using!
        (hcoord 0 w hw).sub (hasDerivAt_id w)
    have H := hU.is_const_of_deriv_eq_zero hUc
      (fun w hw => (hd w hw).differentiableAt.differentiableWithinAt)
      (fun w hw => (hd w hw).deriv) hz h0
    simpa only [hf0, Matrix.cons_val_zero, sub_zero, sub_eq_zero] using H
  let Q := pderiv 1 P
  let W : ℂ → ℂ := fun z => bivariateEval (pderiv 0 Q) (f z 0) (f z 1) +
    bivariateEval (pderiv 1 Q) (f z 0) (f z 1) *
      (-bivariateEval (pderiv 0 P) (f z 0) (f z 1) * f z 2)
  have hQ (z : ℂ) (hz : z ∈ U) :
      HasDerivAt (fun z => bivariateEval Q (f z 0) (f z 1)) (W z) z := by
    simpa only [implicitPolynomialVectorField, Matrix.cons_val_zero, Matrix.cons_val_one,
      mul_one, W, Q] using
      bivariateEval_hasDerivAt Q (fun z => f z 0) (fun z => f z 1) _ _ z
        (hcoord 0 z hz) (hcoord 1 z hz)
  have hprod (z : ℂ) (hz : z ∈ U) :
      HasDerivAt (fun z => f z 2 * bivariateEval Q (f z 0) (f z 1) - 1)
        ((-f z 2 * W z) * (f z 2 * bivariateEval Q (f z 0) (f z 1) - 1)) z := by
    convert! ((hcoord 2 z hz).mul (hQ z hz)).sub_const 1 using 1
    simp [implicitPolynomialVectorField, W, Q]
    ring
  have ha (i : Fin 3) : AnalyticAt ℂ (fun z => f z i) 0 :=
    ((show DifferentiableOn ℂ (fun z => f z i) U from
      fun z hz => (hcoord i z hz).differentiableAt.differentiableWithinAt).analyticOnNhd hU) 0 h0
  have hWa : AnalyticAt ℂ W 0 :=
    (bivariateEval_analyticAt (pderiv 0 Q) _ _ _ (ha 0) (ha 1)).add
      ((bivariateEval_analyticAt (pderiv 1 Q) _ _ _ (ha 0) (ha 1)).mul
        ((bivariateEval_analyticAt (pderiv 0 P) _ _ _ (ha 0) (ha 1)).neg.mul (ha 2)))
  have hzero := holomorphic_linear_ode_zero (fun z => -f z 2 * W z)
    (fun z => f z 2 * bivariateEval Q (f z 0) (f z 1) - 1)
    U hU hUc h0 ((ha 2).neg.mul hWa) hprod
    (by simp [hf0, Q, hpartial])
  have hmul (z : ℂ) (hz : z ∈ U) :
      f z 2 * bivariateEval Q (f z 0) (f z 1) = 1 := sub_eq_zero.mp (hzero z hz)
  have hPder (z : ℂ) (hz : z ∈ U) :
      HasDerivAt (fun z => bivariateEval P (f z 0) (f z 1)) 0 z := by
    convert bivariateEval_hasDerivAt P (fun z => f z 0) (fun z => f z 1) _ _ z
      (hcoord 0 z hz) (hcoord 1 z hz) using 1
    simp only [implicitPolynomialVectorField, Matrix.cons_val_one, Matrix.cons_val_zero, mul_one]
    have H := hmul z hz
    dsimp only [Q] at H
    linear_combination bivariateEval (pderiv 0 P) (f z 0) (f z 1) * H
  intro z hz
  refine ⟨ht z hz, ?_, ?_⟩
  · have H := hU.is_const_of_deriv_eq_zero hUc
      (fun w hw => (hPder w hw).differentiableAt.differentiableWithinAt)
      (fun w hw => (hPder w hw).deriv) hz h0
    simpa only [hf0, Matrix.cons_val_zero, Matrix.cons_val_one, ht z hz] using H
  · simpa only [Q, ht z hz] using hmul z hz
theorem exists_polynomial_implicit_function_on_disk (P : MvPolynomial (Fin 2) ℂ) (a : ℂ)
    (hpartial : bivariateEval (pderiv 1 P) 0 a ≠ 0)
    (hbound : ∀ R : ℝ, 0 < R → R < 1 → ∃ B : ℝ, 0 ≤ B ∧
      ∀ t y : ℂ, ‖t‖ ≤ R → bivariateEval P t y = bivariateEval P 0 a →
        ‖y‖ ≤ B ∧ ‖(bivariateEval (pderiv 1 P) t y)⁻¹‖ ≤ B) :
    ∃ g : ℂ → ℂ, g 0 = a ∧ AnalyticOnNhd ℂ g (ball (0 : ℂ) 1) ∧
      ∀ t ∈ ball (0 : ℂ) 1,
        bivariateEval P t (g t) = bivariateEval P 0 a ∧
        bivariateEval (pderiv 1 P) t (g t) ≠ 0 := by
  let init : Fin 3 → ℂ := ![0, a, (bivariateEval (pderiv 1 P) 0 a)⁻¹]
  obtain ⟨f, hf0, hf⟩ := exists_holomorphic_ode_on_unitDisk_of_bound
    (implicitPolynomialVectorField P) (implicitPolynomialVectorField_analytic P) init (by
      intro R hR hR1
      obtain ⟨B, hB, hBbound⟩ := hbound R hR hR1
      refine ⟨max 1 B, ?_⟩
      intro r hr hrR f hf0 hf z hz
      have hinv := implicitPolynomialFlow_invariants P a hpartial f (ball (0 : ℂ) r)
        isOpen_ball (convex_ball (0 : ℂ) r).isPreconnected (mem_ball_self hr) hf0 hf z hz
      have hzR : ‖z‖ ≤ R := (show ‖z‖ < r by simpa only [mem_ball, dist_zero_right] using hz).le.trans hrR
      obtain ⟨hy, hq⟩ := hBbound z (f z 1) hzR hinv.2.1
      have hqeq : f z 2 = (bivariateEval (pderiv 1 P) z (f z 1))⁻¹ := by
        have hne : bivariateEval (pderiv 1 P) z (f z 1) ≠ 0 := by
          intro he; rw [he, mul_zero] at hinv; exact zero_ne_one hinv.2.2
        apply (mul_eq_one_iff_eq_inv₀ hne).mp
        exact hinv.2.2
      apply (pi_norm_le_iff_of_nonneg (le_max_left 1 B |>.trans' zero_le_one)).mpr
      intro i
      fin_cases i
      · change ‖f z 0‖ ≤ max 1 B
        rw [hinv.1]
        exact (hzR.trans hR1.le).trans (le_max_left _ _)
      · exact hy.trans (le_max_right _ _)
      · change ‖f z 2‖ ≤ max 1 B
        rw [hqeq]
        exact hq.trans (le_max_right _ _))
  have hd (t : ℂ) (ht : t ∈ ball (0 : ℂ) 1) :=
    (ContinuousLinearMap.proj (1 : Fin 3) : (Fin 3 → ℂ) →L[ℂ] ℂ).hasFDerivAt.comp_hasDerivAt t (hf t ht)
  refine ⟨fun t => f t 1, ?_, ?_, ?_⟩
  · simp [hf0, init]
  · exact (show DifferentiableOn ℂ (fun t => f t 1) (ball (0 : ℂ) 1) from
      fun t ht => (hd t ht).differentiableAt.differentiableWithinAt).analyticOnNhd isOpen_ball
  · intro t ht
    have H := implicitPolynomialFlow_invariants P a hpartial f (ball (0 : ℂ) 1)
      isOpen_ball (convex_ball (0 : ℂ) 1).isPreconnected (mem_ball_self zero_lt_one) hf0 hf t ht
    refine ⟨H.2.1, ?_⟩
    intro he
    have heq := H.2.2
    rw [he, mul_zero] at heq
    exact zero_ne_one heq
end EHPExterior
end
section
open MvPolynomial Metric Set Filter
open scoped Topology
end
section
open Polynomial Complex Filter Metric Set
open scoped Topology BigOperators
namespace EHPExterior
theorem exists_exterior_multiplier_on_unitDisk (p : ℂ[X]) (hp : p.Monic)
    (hn : 0 < p.natDegree)
    (hcv : ∀ ζ, IsCriticalPoint p ζ → ‖p.eval ζ‖ ≤ 1) :
    ∃ g : ℂ → ℂ, g 0 = 1 ∧ AnalyticOnNhd ℂ g (ball (0 : ℂ) 1) ∧
      ∀ t ∈ ball (0 : ℂ) 1,
        bivariateEval (homogenizedPolynomial p) t (g t) = 1 ∧
        bivariateEval (MvPolynomial.pderiv 1 (homogenizedPolynomial p)) t (g t) ≠ 0 := by
  have hinit : bivariateEval (homogenizedPolynomial p) 0 1 = 1 := by
    rw [homogenizedPolynomial_eval_zero p hp, one_pow]
  have hpartial := homogenizedPolynomial_partial_ne_zero p hp hn hcv 0 1
    hinit (by norm_num)
  obtain ⟨g, hg0, hga, hg⟩ := exists_polynomial_implicit_function_on_disk
    (homogenizedPolynomial p) 1 hpartial (by
      intro R hR hR1
      simpa only [hinit] using homogenized_implicit_bounds p hp hn hcv R hR hR1)
  exact ⟨g, hg0, hga, by simpa only [hinit] using hg⟩
end EHPExterior
end
section
open Polynomial Complex Filter Metric Set
open scoped Topology BigOperators
namespace EHPExterior
def inverseFromMultiplier (g : ℂ → ℂ) (w : ℂ) : ℂ := w * g w⁻¹
theorem inverseFromMultiplier_power (p : ℂ[X]) (g : ℂ → ℂ)
    (hg : ∀ t ∈ ball (0 : ℂ) 1, bivariateEval (homogenizedPolynomial p) t (g t) = 1)
    (w : ℂ) (hw : 1 < ‖w‖) : p.eval (inverseFromMultiplier g w) = w ^ p.natDegree := by
  have hw0 : w ≠ 0 := norm_pos_iff.mp (zero_lt_one.trans hw)
  have ht : w⁻¹ ∈ ball (0 : ℂ) 1 := by
    simpa only [mem_ball, dist_zero_right, norm_inv] using (inv_lt_one₀ (zero_lt_one.trans hw)).mpr hw
  have H := hg w⁻¹ ht
  rw [homogenizedPolynomial_eval_nonzero p w⁻¹ (g w⁻¹) (inv_ne_zero hw0)] at H
  simp only [div_inv_eq_mul, inv_pow] at H
  have H' := ((inv_mul_eq_one₀ (pow_ne_zero p.natDegree hw0)).mp H).symm
  simpa only [inverseFromMultiplier, mul_comm] using H'
end EHPExterior
end
section
open Polynomial Metric Set Filter
open scoped Topology
namespace EHPExterior
theorem analytic_polynomial_lift_of_regular (P : ℂ[X]) (f g : ℂ → ℂ)
    (U : Set ℂ) (hU : IsOpen U) (hf : ContinuousOn f U)
    (hg : AnalyticOnNhd ℂ g U) (hcomp : ∀ z ∈ U, P.eval (f z) = g z)
    (hregular : ∀ z ∈ U, P.derivative.eval (f z) ≠ 0) : AnalyticOnNhd ℂ f U := by
  apply DifferentiableOn.analyticOnNhd _ hU
  intro z hz
  have hp := P.hasStrictDerivAt (f z)
  let inv := hp.localInverse P.eval (P.derivative.eval (f z)) (f z) (hregular z hz)
  have hinv : DifferentiableAt ℂ inv (g z) := by
    rw [← hcomp z hz]
    exact (hp.to_localInverse (hregular z hz)).hasDerivAt.differentiableAt
  have he : f =ᶠ[𝓝 z] fun w => inv (g w) := by
    have H := (hf.continuousAt (hU.mem_nhds hz)).tendsto.eventually
      (hp.eventually_left_inverse (hregular z hz))
    filter_upwards [H, hU.mem_nhds hz] with w hw hwU
    rw [hcomp w hwU] at hw
    exact hw.symm
  exact ((hinv.comp z (hg z hz).differentiableAt).congr_of_eventuallyEq he).differentiableWithinAt
theorem exists_normalized_analytic_square_root (J : ℂ → ℂ) (R : ℝ) (hR : 0 < R)
    (hJ : AnalyticOnNhd ℂ J (ball (0 : ℂ) R))
    (hne : ∀ β ∈ ball (0 : ℂ) R, J β ≠ 0) (hJ0 : J 0 = 1) :
    ∃ H : ℂ → ℂ, H 0 = 1 ∧ AnalyticOnNhd ℂ H (ball (0 : ℂ) R) ∧
      ∀ β ∈ ball (0 : ℂ) R, H β ^ 2 = J β ∧ H β ≠ 0 ∧ ‖H β‖ ^ 2 = ‖J β‖ := by
  have h0 : (0 : ℂ) ∈ ball 0 R := mem_ball_self hR
  have hsc : IsSimplyConnected (ball (0 : ℂ) R) := by
    have : ContractibleSpace (ball (0 : ℂ) R) := contractibleSpace_ball hR
    change SimplyConnectedSpace (ball (0 : ℂ) R)
    exact inferInstance
  obtain ⟨g, hgc, hgp⟩ := Complex.exists_continuousOn_pow_eq hsc isOpen_ball hJ.continuousOn
    (by rintro ⟨β, hβ, he⟩; exact hne β hβ he) (by norm_num : (2 : ℕ) ≠ 0)
  have hg0p : g 0 ^ 2 = 1 := by rw [hgp, hJ0]
  have hgn (β : ℂ) (hβ : β ∈ ball (0 : ℂ) R) : g β ≠ 0 := by
    intro he
    have H := hgp β
    simp only [he, zero_pow (by norm_num : (2 : ℕ) ≠ 0)] at H
    exact hne β hβ H.symm
  have hga : AnalyticOnNhd ℂ g (ball (0 : ℂ) R) := by
    apply analytic_polynomial_lift_of_regular (X ^ 2) g J _ isOpen_ball hgc hJ
    · intro β _
      simpa only [eval_pow, eval_X] using hgp β
    · intro β hβ
      simpa using mul_ne_zero (by norm_num : (2 : ℂ) ≠ 0) (hgn β hβ)
  refine ⟨fun β => g β / g 0, div_self (hgn 0 h0), hga.div_const (c := g 0), ?_⟩
  intro β hβ
  have hp : (g β / g 0) ^ 2 = J β := by rw [div_pow, hgp, hg0p, div_one]
  refine ⟨hp, div_ne_zero (hgn β hβ) (hgn 0 h0), ?_⟩
  rw [← norm_pow, hp]
end EHPExterior
end
section
open Polynomial Complex Filter Metric Set
open scoped Topology
namespace EHPExterior
def exteriorJacobian (g : ℂ → ℂ) (t : ℂ) : ℂ := g t - t * deriv g t
theorem exteriorJacobian_analytic (g : ℂ → ℂ)
    (hg : AnalyticOnNhd ℂ g (ball (0 : ℂ) 1)) :
    AnalyticOnNhd ℂ (exteriorJacobian g) (ball (0 : ℂ) 1) := by
  intro t ht
  exact (hg t ht).sub (analyticAt_id.mul (hg t ht).deriv)
theorem inverseFromMultiplier_hasDerivAt (g : ℂ → ℂ)
    (hg : AnalyticOnNhd ℂ g (ball (0 : ℂ) 1)) (w : ℂ) (hw : 1 < ‖w‖) :
    HasDerivAt (inverseFromMultiplier g) (exteriorJacobian g w⁻¹) w := by
  have hw0 : w ≠ 0 := norm_pos_iff.mp (zero_lt_one.trans hw)
  have ht : w⁻¹ ∈ ball (0 : ℂ) 1 := by
    simpa only [mem_ball, dist_zero_right, norm_inv] using (inv_lt_one₀ (zero_lt_one.trans hw)).mpr hw
  have hd := (hasDerivAt_id w).mul ((hg _ ht).differentiableAt.hasDerivAt.comp w
    (hasDerivAt_inv hw0))
  convert! hd using 1
  simp only [exteriorJacobian, Function.comp_apply, one_mul, id_eq]
  field_simp
  ring
theorem exteriorJacobian_ne_zero (p : ℂ[X]) (hn : 0 < p.natDegree)
    (g : ℂ → ℂ) (hg0 : g 0 = 1) (hga : AnalyticOnNhd ℂ g (ball (0 : ℂ) 1))
    (hg : ∀ t ∈ ball (0 : ℂ) 1, bivariateEval (homogenizedPolynomial p) t (g t) = 1)
    (t : ℂ) (ht : t ∈ ball (0 : ℂ) 1) : exteriorJacobian g t ≠ 0 := by
  by_cases ht0 : t = 0
  · simp [ht0, exteriorJacobian, hg0]
  have htn : 0 < ‖t‖ := norm_pos_iff.mpr ht0
  have htn1 : ‖t‖ < 1 := by simpa only [mem_ball, dist_zero_right] using ht
  have hw : 1 < ‖t⁻¹‖ := by rw [norm_inv]; exact (one_lt_inv₀ htn).mpr htn1
  have hcomp := (p.hasDerivAt (inverseFromMultiplier g t⁻¹)).comp t⁻¹
    (inverseFromMultiplier_hasDerivAt g hga t⁻¹ hw)
  have he : (fun w => p.eval (inverseFromMultiplier g w)) =ᶠ[𝓝 t⁻¹]
      (fun w : ℂ => w ^ p.natDegree) := by
    filter_upwards [(isOpen_lt continuous_const continuous_norm).mem_nhds hw] with w hw
    exact inverseFromMultiplier_power p g hg w hw
  have hd := hcomp.unique (((hasDerivAt_id t⁻¹).pow p.natDegree).congr_of_eventuallyEq he)
  simp only [Function.comp_def, inv_inv, mul_one] at hd
  intro hzero
  rw [hzero, mul_zero] at hd
  exact (mul_ne_zero (Nat.cast_ne_zero.mpr hn.ne')
    (pow_ne_zero (p.natDegree - 1) (inv_ne_zero ht0))) hd.symm
theorem exteriorJacobian_hasDerivAt_zero (g : ℂ → ℂ)
    (hg : AnalyticAt ℂ g 0) : HasDerivAt (exteriorJacobian g) 0 0 := by
  convert! hg.differentiableAt.hasDerivAt.sub
    ((hasDerivAt_id (0 : ℂ)).mul hg.deriv.differentiableAt.hasDerivAt) using 1
  simp
theorem exists_exterior_jacobian_square_root (p : ℂ[X]) (hn : 0 < p.natDegree)
    (g : ℂ → ℂ) (hg0 : g 0 = 1) (hga : AnalyticOnNhd ℂ g (ball (0 : ℂ) 1))
    (hg : ∀ t ∈ ball (0 : ℂ) 1, bivariateEval (homogenizedPolynomial p) t (g t) = 1) :
    ∃ H : ℂ → ℂ, H 0 = 1 ∧ deriv H 0 = 0 ∧ AnalyticOnNhd ℂ H (ball (0 : ℂ) 1) ∧
      ∀ t ∈ ball (0 : ℂ) 1,
        H t ^ 2 = exteriorJacobian g t ∧ H t ≠ 0 ∧ ‖H t‖ ^ 2 = ‖exteriorJacobian g t‖ := by
  obtain ⟨H, hH0, hHa, hH⟩ := exists_normalized_analytic_square_root (exteriorJacobian g) 1
    zero_lt_one (exteriorJacobian_analytic g hga)
    (exteriorJacobian_ne_zero p hn g hg0 hga hg) (by simp [exteriorJacobian, hg0])
  have h0 : (0 : ℂ) ∈ ball 0 1 := mem_ball_self zero_lt_one
  have he : (fun t => H t ^ 2) =ᶠ[𝓝 0] exteriorJacobian g := by
    filter_upwards [isOpen_ball.mem_nhds h0] with t ht
    exact (hH t ht).1
  have hd := ((hHa 0 h0).differentiableAt.hasDerivAt.pow 2).unique
    ((exteriorJacobian_hasDerivAt_zero g (hga 0 h0)).congr_of_eventuallyEq he)
  have hH1 : deriv H 0 = 0 := by
    simp only [hH0, Nat.cast_ofNat, pow_one, mul_one] at hd
    linear_combination (1 / 2 : ℂ) * hd
  exact ⟨H, hH0, hH1, hHa, hH⟩
end EHPExterior
end
section
open Polynomial Metric Set
namespace EHPExterior

theorem exists_exterior_data_of_radius (n : ℕ) (hn : 0 < n) (q : ℂ[X]) (hq : q.Monic)
    (hd : q.natDegree = n) (r : ℝ) (hr : 0 < r)
    (hcv : ∀ x, q.derivative.IsRoot x → ‖q.eval x‖ * r ^ n ≤ 1) :
    ∃ φ g : ℂ → ℂ, DifferentiableOn ℂ φ (ball 0 r) ∧ φ 0 = 1 ∧
      (∀ u ∈ ball 0 r, u ≠ 0 → u ^ n * q.eval (φ u / u) = 1) ∧
      DifferentiableOn ℂ g (ball 0 r) ∧ g 0 = 1 ∧
      (∀ u ∈ ball 0 r, g u ^ 2 = φ u - u * deriv φ u) := by
  have hr0 : (r : ℂ) ≠ 0 := by exact_mod_cast hr.ne'
  set q' := q.scaleRoots (r : ℂ) with hq'
  have hm' : q'.Monic := (monic_scaleRoots_iff _).mpr hq
  have hd' : q'.natDegree = n := by rw [hq', natDegree_scaleRoots, hd]
  have hev : ∀ y : ℂ, q'.eval ((r : ℂ) * y) = (r : ℂ) ^ n * q.eval y := by
    intro y; rw [hq', scaleRoots_eval_mul, hd]
  have hcv' : ∀ ζ, IsCriticalPoint q' ζ → ‖q'.eval ζ‖ ≤ 1 := by
    intro ζ hζ
    have hζ' : ζ = (r : ℂ) * (ζ / r) := by field_simp
    have h1 := scaleRoots_derivative_eval_mul q (r : ℂ) (ζ / r)
    rw [← hζ', ← hq', show q'.derivative.eval ζ = 0 from hζ, zero_mul, hd] at h1
    have h2 : q.derivative.IsRoot (ζ / r) :=
      (mul_eq_zero.mp h1.symm).resolve_left (pow_ne_zero _ hr0)
    rw [hζ', hev, norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg hr.le, mul_comm]
    exact hcv _ h2
  obtain ⟨ψ, hψ0, hψa, hψ⟩ := exists_exterior_multiplier_on_unitDisk q' hm' (by omega) hcv'
  obtain ⟨H, hH0, -, hHa, hH⟩ := exists_exterior_jacobian_square_root q' (by omega) ψ hψ0 hψa
    (fun t ht => (hψ t ht).1)
  have hmap : ∀ u ∈ ball (0 : ℂ) r, u / r ∈ ball (0 : ℂ) 1 := by
    intro u hu
    rw [mem_ball, dist_zero_right] at hu ⊢
    rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hr.le, div_lt_one hr]
    exact hu
  have hdiv : ∀ u : ℂ, HasDerivAt (fun u : ℂ => u / r) (1 / r) u := fun u => by
    simpa using (hasDerivAt_id u).div_const (r : ℂ)
  refine ⟨fun u => ψ (u / r), fun u => H (u / r), ?_, by simpa using hψ0, ?_, ?_,
    by simpa using hH0, ?_⟩
  · intro u hu
    exact ((hψa _ (hmap u hu)).differentiableAt.comp u (hdiv u).differentiableAt).differentiableWithinAt
  · intro u hu hu0
    have ht0 : u / r ≠ 0 := div_ne_zero hu0 hr0
    have h := (hψ _ (hmap u hu)).1
    rw [homogenizedPolynomial_eval_nonzero q' _ _ ht0, hd'] at h
    have he : ψ (u / r) / (u / r) = (r : ℂ) * (ψ (u / r) / u) := by field_simp
    rw [he, hev] at h
    rw [← h, div_pow]; field_simp
  · intro u hu
    exact ((hHa _ (hmap u hu)).differentiableAt.comp u (hdiv u).differentiableAt).differentiableWithinAt
  · intro u hu
    have hD : deriv (fun u : ℂ => ψ (u / r)) u = deriv ψ (u / r) * (1 / r) :=
      ((hψa _ (hmap u hu)).differentiableAt.hasDerivAt.comp u (hdiv u)).deriv
    simp only
    rw [hD, (hH _ (hmap u hu)).1, exteriorJacobian]
    field_simp

end EHPExterior
end

noncomputable section
section
open Polynomial
namespace EHP
export EHPExterior (IsCriticalPoint roots_derivative_add_dedup eq_pow_of_critical_points_are_roots single_critical_value)
end EHP
end
section
open Polynomial
namespace EHP
export EHPExterior (IsCriticalPoint roots_derivative_add_dedup eq_pow_of_critical_points_are_roots single_critical_value)
def IsCentered (p : ℂ[X]) : Prop := p.coeff (p.natDegree - 1) = 0
end EHP
end
section
open Polynomial
namespace EHP
export EHPExterior (IsCriticalPoint roots_derivative_add_dedup eq_pow_of_critical_points_are_roots single_critical_value)
theorem single_critical_value_centered (p : ℂ[X]) (hp : p.Monic)
    (hn : 2 ≤ p.natDegree) (hc : IsCentered p) (v : ℂ)
    (hv : ∀ ζ : ℂ, IsCriticalPoint p ζ → p.eval ζ = v) :
    p = X ^ p.natDegree + C v := by
  have hnpos : 0 < p.natDegree := by omega
  have hn₀ : (p.natDegree : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hnpos.ne'
  obtain ⟨z₀, hz₀⟩ := single_critical_value p hp hnpos v hv
  have hsub : p - C v = (X - C z₀) ^ p.natDegree := sub_eq_iff_eq_add.mpr hz₀
  change p.coeff (p.natDegree - 1) = 0 at hc
  have hnext : (p - C v).nextCoeff = 0 := by
    rw [nextCoeff_of_natDegree_pos (by simpa using hnpos), natDegree_sub_C,
      coeff_sub, coeff_C]
    simp [show p.natDegree - 1 ≠ 0 by omega, hc]
  have hh := congrArg Polynomial.nextCoeff hsub
  rw [hnext, (monic_X_sub_C z₀).nextCoeff_pow, nextCoeff_X_sub_C,
    nsmul_eq_mul] at hh
  have hz : z₀ = 0 := by
    have hmul : (p.natDegree : ℂ) * (-z₀) = 0 := hh.symm
    exact neg_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_left hn₀)
  simpa [hz] using hz₀
end EHP
end
section
open Polynomial Filter
open scoped Topology
namespace EHP
export EHPExterior (IsCriticalPoint roots_derivative_add_dedup eq_pow_of_critical_points_are_roots single_critical_value exists_tendsto_roots_of_coeff_tendsto tendsto_eval_of_coeff_tendsto normalizedDerivative normalizedDerivative_monic normalizedDerivative_natDegree normalizedDerivative_eval_zero_iff exists_tendsto_criticalPoints_of_coeff_tendsto critical_value_bound_of_coeff_tendsto_variable)
theorem eq_power_of_critical_values_vanish (p : ℂ[X]) (P : ℕ → ℂ[X])
    (hp : p.Monic) (hn : 2 ≤ p.natDegree) (hcenter : IsCentered p)
    (hP : ∀ k, (P k).Monic) (hd : ∀ k, (P k).natDegree = p.natDegree)
    (hc : ∀ j, Tendsto (fun k => (P k).coeff j) atTop (𝓝 (p.coeff j)))
    (M : ℕ → ℝ) (hlimM : Tendsto M atTop (𝓝 0))
    (hM : ∀ k ζ, IsCriticalPoint (P k) ζ → ‖(P k).eval ζ‖ ≤ M k) :
    p = X ^ p.natDegree := by
  have hcrit : ∀ ζ, IsCriticalPoint p ζ → p.eval ζ = 0 := by
    intro ζ hζ
    exact norm_eq_zero.mp (le_antisymm
      (critical_value_bound_of_coeff_tendsto_variable p P hp (by omega) hP hd hc M 0
        hlimM hM hζ) (norm_nonneg _))
  simpa using single_critical_value_centered p hp hn hcenter 0 hcrit
end EHP
end
section
open Polynomial Filter
open scoped Topology
namespace EHP
export EHPExterior (IsCriticalPoint roots_derivative_add_dedup eq_pow_of_critical_points_are_roots single_critical_value exists_tendsto_roots_of_coeff_tendsto tendsto_eval_of_coeff_tendsto normalizedDerivative normalizedDerivative_monic normalizedDerivative_natDegree normalizedDerivative_eval_zero_iff exists_tendsto_criticalPoints_of_coeff_tendsto critical_value_bound_of_coeff_tendsto_variable monicFromCoefficients monicFromCoefficients_monic monicFromCoefficients_natDegree monicFromCoefficients_coeff_low monicFromCoefficients_coeff_high continuous_monicFromCoefficients_coeff monicFromCoefficients_eq_power_iff monicFromCoefficients_toFn)
theorem monicFromCoefficients_centered (n : ℕ) (hn : 0 < n) (a : Fin n → ℂ) :
    IsCentered (monicFromCoefficients n a) ↔ a ⟨n - 1, by omega⟩ = 0 := by
  rw [IsCentered, monicFromCoefficients_natDegree]
  exact congrArg (fun z : ℂ => z = 0)
    (monicFromCoefficients_coeff_low n a ⟨n - 1, by omega⟩) |>.to_iff
def criticalBoundedCoefficients (n : ℕ) (M : ℝ) : Set (Fin n → ℂ) :=
  {a | IsCentered (monicFromCoefficients n a) ∧
    ∀ ζ, IsCriticalPoint (monicFromCoefficients n a) ζ →
      ‖(monicFromCoefficients n a).eval ζ‖ ≤ M}
theorem exists_critical_value_lower_bound (n : ℕ) (hn : 2 ≤ n) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ a : Fin n → ℂ,
      IsCentered (monicFromCoefficients n a) → ‖a‖ = 1 →
      ∃ ζ : ℂ, IsCriticalPoint (monicFromCoefficients n a) ζ ∧
        ε < ‖(monicFromCoefficients n a).eval ζ‖ := by
  classical
  by_contra! h
  have hex : ∀ k : ℕ, ∃ a : Fin n → ℂ,
      IsCentered (monicFromCoefficients n a) ∧ ‖a‖ = 1 ∧
      ∀ ζ, IsCriticalPoint (monicFromCoefficients n a) ζ →
        ‖(monicFromCoefficients n a).eval ζ‖ ≤ 1 / ((k : ℝ) + 1) := by
    intro k
    exact h (1 / ((k : ℝ) + 1)) (by positivity)
  choose a hac han hab using hex
  obtain ⟨v, hv, φ, hφ, hlim⟩ := (isCompact_sphere (0 : Fin n → ℂ) 1).tendsto_subseq
    (fun k => by simpa [Metric.mem_sphere, dist_zero_right] using han k)
  have hcoeff : ∀ j, Tendsto
      (fun k => (monicFromCoefficients n (a (φ k))).coeff j) atTop
      (𝓝 ((monicFromCoefficients n v).coeff j)) :=
    fun j => (continuous_monicFromCoefficients_coeff n j).tendsto v |>.comp hlim
  have hcenter : IsCentered (monicFromCoefficients n v) := by
    change (monicFromCoefficients n v).coeff ((monicFromCoefficients n v).natDegree - 1) = 0
    rw [monicFromCoefficients_natDegree]
    have hz : ∀ k, (monicFromCoefficients n (a (φ k))).coeff (n - 1) = 0 := by
      intro k
      simpa [IsCentered, monicFromCoefficients_natDegree] using hac (φ k)
    exact tendsto_nhds_unique (hcoeff (n - 1))
      (by simpa only [hz] using (tendsto_const_nhds (x := (0 : ℂ))))
  have heq : monicFromCoefficients n v = X ^ n := by
    have hvanish := eq_power_of_critical_values_vanish
      (monicFromCoefficients n v) (fun k => monicFromCoefficients n (a (φ k)))
      (monicFromCoefficients_monic n v) (by simpa only [monicFromCoefficients_natDegree])
      hcenter (fun k => monicFromCoefficients_monic n (a (φ k)))
      (fun k => by simp only [monicFromCoefficients_natDegree]) hcoeff
      (fun k => 1 / ((φ k : ℝ) + 1))
      (tendsto_one_div_add_atTop_nhds_zero_nat.comp hφ.tendsto_atTop)
      (fun k => hab (φ k))
    simpa only [monicFromCoefficients_natDegree] using hvanish
  have hvzero := (monicFromCoefficients_eq_power_iff n v).mp heq
  simp [hvzero] at hv
end EHP
end
section
open Polynomial Filter
open scoped Topology
namespace EHP
export EHPExterior (IsCriticalPoint roots_derivative_add_dedup eq_pow_of_critical_points_are_roots single_critical_value exists_tendsto_roots_of_coeff_tendsto tendsto_eval_of_coeff_tendsto normalizedDerivative normalizedDerivative_monic normalizedDerivative_natDegree normalizedDerivative_eval_zero_iff exists_tendsto_criticalPoints_of_coeff_tendsto critical_value_bound_of_coeff_tendsto_variable monicFromCoefficients monicFromCoefficients_monic monicFromCoefficients_natDegree monicFromCoefficients_coeff_low monicFromCoefficients_coeff_high continuous_monicFromCoefficients_coeff monicFromCoefficients_eq_power_iff monicFromCoefficients_toFn scaledCoefficients monicFromCoefficients_scaled scaledCoefficients_critical_bound norm_le_inv_pow_of_scaled_norm_one)
@[simp] theorem scaledCoefficients_zero (n : ℕ) (a : Fin n → ℂ) :
    scaledCoefficients n 0 a = 0 := by
  funext j
  simp [scaledCoefficients, show n - j.val ≠ 0 by omega]
@[simp] theorem scaledCoefficients_one (n : ℕ) (a : Fin n → ℂ) :
    scaledCoefficients n 1 a = a := by
  funext j
  simp [scaledCoefficients]
theorem continuous_scaledCoefficients (n : ℕ) (a : Fin n → ℂ) :
    Continuous (fun s : ℝ => scaledCoefficients n s a) := by
  apply continuous_pi
  intro j
  exact (Complex.continuous_ofReal.pow _).mul continuous_const
theorem scaledCoefficients_centered (n : ℕ) (hn : 0 < n) (s : ℝ) (a : Fin n → ℂ)
    (hc : IsCentered (monicFromCoefficients n a)) :
    IsCentered (monicFromCoefficients n (scaledCoefficients n s a)) := by
  rw [monicFromCoefficients_centered n hn] at hc ⊢
  simp [scaledCoefficients, hc]
theorem exists_normalized_scaledCoefficients (n : ℕ) (a : Fin n → ℂ) (ha : 1 < ‖a‖) :
    ∃ s : ℝ, 0 < s ∧ s ≤ 1 ∧ ‖scaledCoefficients n s a‖ = 1 := by
  have hcont := (continuous_scaledCoefficients n a).norm
  have hm : (1 : ℝ) ∈ Set.Icc (‖scaledCoefficients n 0 a‖) (‖scaledCoefficients n 1 a‖) := by
    simp only [scaledCoefficients_zero, norm_zero, scaledCoefficients_one, Set.mem_Icc]
    exact ⟨by norm_num, ha.le⟩
  obtain ⟨s, hs, he⟩ := intermediate_value_Icc (show (0 : ℝ) ≤ 1 by norm_num)
    hcont.continuousOn hm
  refine ⟨s, lt_of_le_of_ne hs.1 ?_, hs.2, he⟩
  intro hz
  simp [← hz] at he
theorem exists_norm_bound_of_critical_values (n : ℕ) (hn : 2 ≤ n) (M : ℝ) :
    ∃ B : ℝ, ∀ a ∈ criticalBoundedCoefficients n M, ‖a‖ ≤ B := by
  obtain ⟨ε, hε, hgap⟩ := exists_critical_value_lower_bound n hn
  refine ⟨max 1 (M / ε), ?_⟩
  intro a ha
  by_cases ha1 : ‖a‖ ≤ 1
  · exact ha1.trans (le_max_left _ _)
  · obtain ⟨s, hs, hs1, hnorm⟩ := exists_normalized_scaledCoefficients n a (lt_of_not_ge ha1)
    obtain ⟨ζ, hζ, hζgap⟩ := hgap (scaledCoefficients n s a)
      (scaledCoefficients_centered n (by omega) s a ha.1) hnorm
    have hb := scaledCoefficients_critical_bound n s hs a M ha.2 ζ hζ
    have hεM : ε < s ^ n * M := hζgap.trans_le hb
    have hinv : (s ^ n)⁻¹ ≤ M / ε := by
      apply (le_div_iff₀ hε).mpr
      apply (mul_le_mul_iff_right₀ (pow_pos hs n)).mp
      simpa [mul_assoc, mul_comm, mul_left_comm, pow_ne_zero n hs.ne'] using hεM.le
    exact (norm_le_inv_pow_of_scaled_norm_one n s hs hs1 a hnorm).trans
      (hinv.trans (le_max_right _ _))
end EHP
end
section
open Polynomial
namespace EHP
export EHPExterior (IsCriticalPoint roots_derivative_add_dedup eq_pow_of_critical_points_are_roots single_critical_value exists_tendsto_roots_of_coeff_tendsto tendsto_eval_of_coeff_tendsto normalizedDerivative normalizedDerivative_monic normalizedDerivative_natDegree normalizedDerivative_eval_zero_iff exists_tendsto_criticalPoints_of_coeff_tendsto critical_value_bound_of_coeff_tendsto_variable monicFromCoefficients monicFromCoefficients_monic monicFromCoefficients_natDegree monicFromCoefficients_coeff_low monicFromCoefficients_coeff_high continuous_monicFromCoefficients_coeff monicFromCoefficients_eq_power_iff monicFromCoefficients_toFn scaledCoefficients monicFromCoefficients_scaled scaledCoefficients_critical_bound norm_le_inv_pow_of_scaled_norm_one deformationQuotient deformationRemainder deformation_division deformationRemainder_natDegree_lt)
end EHP
end
section
open Polynomial
namespace EHP
export EHPExterior (IsCriticalPoint roots_derivative_add_dedup eq_pow_of_critical_points_are_roots single_critical_value exists_tendsto_roots_of_coeff_tendsto tendsto_eval_of_coeff_tendsto normalizedDerivative normalizedDerivative_monic normalizedDerivative_natDegree normalizedDerivative_eval_zero_iff exists_tendsto_criticalPoints_of_coeff_tendsto critical_value_bound_of_coeff_tendsto_variable monicFromCoefficients monicFromCoefficients_monic monicFromCoefficients_natDegree monicFromCoefficients_coeff_low monicFromCoefficients_coeff_high continuous_monicFromCoefficients_coeff monicFromCoefficients_eq_power_iff monicFromCoefficients_toFn scaledCoefficients monicFromCoefficients_scaled scaledCoefficients_critical_bound norm_le_inv_pow_of_scaled_norm_one deformationQuotient deformationRemainder deformation_division deformationRemainder_natDegree_lt universalMonic universalMonic_monic universalMonic_natDegree universalMonic_specialize universalNormalizedDerivative universalNormalizedDerivative_monic universalNormalizedDerivative_specialize polynomial_mod_C_mul universalTargetRemainder universalTargetRemainder_specialize analytic_targetRemainder_coeff)
end EHP
end
section
open Metric Filter
open scoped Topology
namespace EHP
export EHPExterior (IsCriticalPoint roots_derivative_add_dedup eq_pow_of_critical_points_are_roots single_critical_value exists_tendsto_roots_of_coeff_tendsto tendsto_eval_of_coeff_tendsto normalizedDerivative normalizedDerivative_monic normalizedDerivative_natDegree normalizedDerivative_eval_zero_iff exists_tendsto_criticalPoints_of_coeff_tendsto critical_value_bound_of_coeff_tendsto_variable monicFromCoefficients monicFromCoefficients_monic monicFromCoefficients_natDegree monicFromCoefficients_coeff_low monicFromCoefficients_coeff_high continuous_monicFromCoefficients_coeff monicFromCoefficients_eq_power_iff monicFromCoefficients_toFn scaledCoefficients monicFromCoefficients_scaled scaledCoefficients_critical_bound norm_le_inv_pow_of_scaled_norm_one deformationQuotient deformationRemainder deformation_division deformationRemainder_natDegree_lt universalMonic universalMonic_monic universalMonic_natDegree universalMonic_specialize universalNormalizedDerivative universalNormalizedDerivative_monic universalNormalizedDerivative_specialize polynomial_mod_C_mul universalTargetRemainder universalTargetRemainder_specialize analytic_targetRemainder_coeff exists_entire_picard_iterates picard_iterates_range picard_iterates_difference)
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
end EHP
end
section
open Metric Filter
open scoped Topology
namespace EHP
export EHPExterior (IsCriticalPoint roots_derivative_add_dedup eq_pow_of_critical_points_are_roots single_critical_value exists_tendsto_roots_of_coeff_tendsto tendsto_eval_of_coeff_tendsto normalizedDerivative normalizedDerivative_monic normalizedDerivative_natDegree normalizedDerivative_eval_zero_iff exists_tendsto_criticalPoints_of_coeff_tendsto critical_value_bound_of_coeff_tendsto_variable monicFromCoefficients monicFromCoefficients_monic monicFromCoefficients_natDegree monicFromCoefficients_coeff_low monicFromCoefficients_coeff_high continuous_monicFromCoefficients_coeff monicFromCoefficients_eq_power_iff monicFromCoefficients_toFn scaledCoefficients monicFromCoefficients_scaled scaledCoefficients_critical_bound norm_le_inv_pow_of_scaled_norm_one deformationQuotient deformationRemainder deformation_division deformationRemainder_natDegree_lt universalMonic universalMonic_monic universalMonic_natDegree universalMonic_specialize universalNormalizedDerivative universalNormalizedDerivative_monic universalNormalizedDerivative_specialize polynomial_mod_C_mul universalTargetRemainder universalTargetRemainder_specialize analytic_targetRemainder_coeff exists_entire_picard_iterates picard_iterates_range picard_iterates_difference uniform_limit_of_geometric_differences exists_holomorphic_ode_of_bounds exists_holomorphic_ode)
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
end EHP
end
section
open Polynomial Metric
namespace EHP
export EHPExterior (IsCriticalPoint roots_derivative_add_dedup eq_pow_of_critical_points_are_roots single_critical_value exists_tendsto_roots_of_coeff_tendsto tendsto_eval_of_coeff_tendsto normalizedDerivative normalizedDerivative_monic normalizedDerivative_natDegree normalizedDerivative_eval_zero_iff exists_tendsto_criticalPoints_of_coeff_tendsto critical_value_bound_of_coeff_tendsto_variable monicFromCoefficients monicFromCoefficients_monic monicFromCoefficients_natDegree monicFromCoefficients_coeff_low monicFromCoefficients_coeff_high continuous_monicFromCoefficients_coeff monicFromCoefficients_eq_power_iff monicFromCoefficients_toFn scaledCoefficients monicFromCoefficients_scaled scaledCoefficients_critical_bound norm_le_inv_pow_of_scaled_norm_one deformationQuotient deformationRemainder deformation_division deformationRemainder_natDegree_lt universalMonic universalMonic_monic universalMonic_natDegree universalMonic_specialize universalNormalizedDerivative universalNormalizedDerivative_monic universalNormalizedDerivative_specialize polynomial_mod_C_mul universalTargetRemainder universalTargetRemainder_specialize analytic_targetRemainder_coeff exists_entire_picard_iterates picard_iterates_range picard_iterates_difference uniform_limit_of_geometric_differences exists_holomorphic_ode_of_bounds exists_holomorphic_ode)
def targetRemainder (G p : ℂ[X]) : ℂ[X] := G.comp p % p.derivative
def targetVectorField (n : ℕ) (G : ℂ[X]) (a : Fin n → ℂ) : Fin n → ℂ :=
  fun j => (targetRemainder G (monicFromCoefficients n a)).coeff j
theorem analytic_targetVectorField (n : ℕ) (hn : 0 < n) (G : ℂ[X]) :
    AnalyticOnNhd ℂ (targetVectorField n G) Set.univ :=
  AnalyticOnNhd.pi (fun j : Fin n => analytic_targetRemainder_coeff n hn G j)
theorem targetRemainder_natDegree_lt (G p : ℂ[X]) (hn : 2 ≤ p.natDegree := by simpa only [monicFromCoefficients_natDegree]) :
    (targetRemainder G p).natDegree < p.natDegree - 1 := by
  have hd : p.derivative.natDegree ≠ 0 := by rw [natDegree_derivative]; omega
  simpa only [targetRemainder, natDegree_derivative] using natDegree_mod_lt (G.comp p) hd
theorem targetVectorField_top (n : ℕ) (hn : 2 ≤ n) (G : ℂ[X]) (a : Fin n → ℂ) :
    targetVectorField n G a ⟨n - 1, by omega⟩ = 0 := by
  apply coeff_eq_zero_of_natDegree_lt
  simpa only [monicFromCoefficients_natDegree] using targetRemainder_natDegree_lt G
    (monicFromCoefficients n a)
theorem exists_local_polynomial_flow (n : ℕ) (hn : 2 ≤ n) (G p : ℂ[X])
    (hp : p.Monic) (hd : p.natDegree = n) (hc : IsCentered p) :
    ∃ r > (0 : ℝ), ∃ F : ℂ → ℂ[X], F 0 = p ∧
      (∀ β ∈ ball (0 : ℂ) r, (F β).Monic ∧ (F β).natDegree = n ∧ IsCentered (F β)) ∧
      (∀ j β, β ∈ ball (0 : ℂ) r →
        HasDerivAt (fun t => (F t).coeff j) ((targetRemainder G (F β)).coeff j) β) := by
  let a₀ : Fin n → ℂ := Polynomial.toFn n p
  have ha₀ : monicFromCoefficients n a₀ = p := by
    subst n
    exact monicFromCoefficients_toFn p hp
  obtain ⟨r, hr, a, ha0, ha⟩ := exists_holomorphic_ode (targetVectorField n G)
    (analytic_targetVectorField n (by omega) G) a₀
  have hcoord (j : Fin n) (β : ℂ) (hβ : β ∈ ball (0 : ℂ) r) :
      HasDerivAt (fun t => a t j) (targetVectorField n G (a β) j) β := by
    exact (ContinuousLinearMap.proj j : (Fin n → ℂ) →L[ℂ] ℂ).hasFDerivAt.comp_hasDerivAt β (ha β hβ)
  have htop (β : ℂ) (hβ : β ∈ ball (0 : ℂ) r) : a β ⟨n - 1, by omega⟩ = 0 := by
    have hd0 (t : ℂ) (ht : t ∈ ball (0 : ℂ) r) :
        HasDerivAt (fun t => a t ⟨n - 1, by omega⟩) 0 t := by
      simpa only [targetVectorField_top n hn G] using hcoord ⟨n - 1, by omega⟩ t ht
    have H := isOpen_ball.is_const_of_deriv_eq_zero (convex_ball (0 : ℂ) r).isPreconnected
      (fun t ht => (hd0 t ht).differentiableAt.differentiableWithinAt)
      (fun t ht => (hd0 t ht).deriv) hβ (mem_ball_self hr)
    rw [ha0] at H
    have hc0 : a₀ ⟨n - 1, by omega⟩ = 0 := by
      change p.coeff (n - 1) = 0
      simpa only [IsCentered, hd] using hc
    exact H.trans hc0
  refine ⟨r, hr, (fun β => monicFromCoefficients n (a β)), ?_, ?_, ?_⟩
  · simpa only [ha0] using ha₀
  · intro β hβ
    exact ⟨monicFromCoefficients_monic n _, monicFromCoefficients_natDegree n _,
      (monicFromCoefficients_centered n (by omega) _).mpr (htop β hβ)⟩
  · intro j β hβ
    by_cases hj : j < n
    · simpa only [monicFromCoefficients_coeff_low n _ ⟨j, hj⟩, targetVectorField] using
        hcoord ⟨j, hj⟩ β hβ
    · have hR : (targetRemainder G (monicFromCoefficients n (a β))).coeff j = 0 := by
        apply coeff_eq_zero_of_natDegree_lt
        have H := targetRemainder_natDegree_lt G (monicFromCoefficients n (a β))
        rw [monicFromCoefficients_natDegree] at H
        omega
      simp only [monicFromCoefficients_coeff_high n _ j (by omega), hR]
      exact hasDerivAt_const β _
end EHP
end
section
open Polynomial Filter
open scoped Topology
namespace EHP
export EHPExterior (IsCriticalPoint roots_derivative_add_dedup eq_pow_of_critical_points_are_roots single_critical_value exists_tendsto_roots_of_coeff_tendsto tendsto_eval_of_coeff_tendsto normalizedDerivative normalizedDerivative_monic normalizedDerivative_natDegree normalizedDerivative_eval_zero_iff exists_tendsto_criticalPoints_of_coeff_tendsto critical_value_bound_of_coeff_tendsto_variable monicFromCoefficients monicFromCoefficients_monic monicFromCoefficients_natDegree monicFromCoefficients_coeff_low monicFromCoefficients_coeff_high continuous_monicFromCoefficients_coeff monicFromCoefficients_eq_power_iff monicFromCoefficients_toFn scaledCoefficients monicFromCoefficients_scaled scaledCoefficients_critical_bound norm_le_inv_pow_of_scaled_norm_one deformationQuotient deformationRemainder deformation_division deformationRemainder_natDegree_lt universalMonic universalMonic_monic universalMonic_natDegree universalMonic_specialize universalNormalizedDerivative universalNormalizedDerivative_monic universalNormalizedDerivative_specialize polynomial_mod_C_mul universalTargetRemainder universalTargetRemainder_specialize analytic_targetRemainder_coeff exists_entire_picard_iterates picard_iterates_range picard_iterates_difference uniform_limit_of_geometric_differences exists_holomorphic_ode_of_bounds exists_holomorphic_ode)
theorem polynomial_family_eval_hasDerivAt (F : ℂ → ℂ[X]) (R : ℂ[X])
    (φ : ℂ → ℂ) (φ' β : ℂ) (N : ℕ)
    (hN : ∀ᶠ t in 𝓝 β, (F t).natDegree < N) (hR : R.natDegree < N)
    (hF : ∀ j < N, HasDerivAt (fun t => (F t).coeff j) (R.coeff j) β)
    (hφ : HasDerivAt φ φ' β) :
    HasDerivAt (fun t => (F t).eval (φ t))
      (R.eval (φ β) + (F β).derivative.eval (φ β) * φ') β := by
  have H := HasDerivAt.fun_sum (u := Finset.range N)
    (fun j hj => (hF j (Finset.mem_range.mp hj)).mul (hφ.pow j))
  simp only [Pi.mul_apply, Pi.pow_apply] at H
  have he : (∑ j ∈ Finset.range N,
      (R.coeff j * φ β ^ j + (F β).coeff j * ((j : ℂ) * φ β ^ (j - 1) * φ'))) =
      R.eval (φ β) + (F β).derivative.eval (φ β) * φ' := by
    rw [Finset.sum_add_distrib, ← eval_eq_sum_range' hR,
      Polynomial.derivative_eval, Polynomial.sum_over_range' _ (by simp) N hN.self_of_nhds,
      Finset.sum_mul]
    congr 1
    apply Finset.sum_congr rfl
    intro j hj
    ring
  rw [he] at H
  apply H.congr_of_eventuallyEq
  filter_upwards [hN] with t ht
  exact eval_eq_sum_range' ht (φ t)
theorem polynomial_source_flow_eval (F : ℂ → ℂ[X]) (φ : ℂ → ℂ) (G : ℂ[X])
    (β : ℂ) (n : ℕ) (hn : 2 ≤ n)
    (hdegree : ∀ᶠ t in 𝓝 β, (F t).natDegree = n)
    (hF : ∀ j, HasDerivAt (fun t => (F t).coeff j)
      ((targetRemainder G (F β)).coeff j) β)
    (hφ : HasDerivAt φ ((G.comp (F β) / (F β).derivative).eval (φ β)) β) :
    HasDerivAt (fun t => (F t).eval (φ t)) (G.eval ((F β).eval (φ β))) β := by
  have hd : (F β).natDegree = n := hdegree.self_of_nhds
  have hR : (targetRemainder G (F β)).natDegree < n + 1 := by
    have H := targetRemainder_natDegree_lt G (F β) (by omega)
    omega
  have H := polynomial_family_eval_hasDerivAt F (targetRemainder G (F β)) φ _ β (n + 1)
    (hdegree.mono (fun t ht => by omega)) hR (fun j _ => hF j) hφ
  convert H using 1
  have he := congrArg (fun p : ℂ[X] => p.eval (φ β))
    (EuclideanDomain.div_add_mod (G.comp (F β)) (F β).derivative)
  simpa only [eval_add, eval_mul, eval_comp, targetRemainder, add_comm] using he.symm
end EHP
end
section
open Polynomial
namespace EHP
export EHPExterior (IsCriticalPoint roots_derivative_add_dedup eq_pow_of_critical_points_are_roots single_critical_value exists_tendsto_roots_of_coeff_tendsto tendsto_eval_of_coeff_tendsto normalizedDerivative normalizedDerivative_monic normalizedDerivative_natDegree normalizedDerivative_eval_zero_iff exists_tendsto_criticalPoints_of_coeff_tendsto critical_value_bound_of_coeff_tendsto_variable monicFromCoefficients monicFromCoefficients_monic monicFromCoefficients_natDegree monicFromCoefficients_coeff_low monicFromCoefficients_coeff_high continuous_monicFromCoefficients_coeff monicFromCoefficients_eq_power_iff monicFromCoefficients_toFn scaledCoefficients monicFromCoefficients_scaled scaledCoefficients_critical_bound norm_le_inv_pow_of_scaled_norm_one deformationQuotient deformationRemainder deformation_division deformationRemainder_natDegree_lt universalMonic universalMonic_monic universalMonic_natDegree universalMonic_specialize universalNormalizedDerivative universalNormalizedDerivative_monic universalNormalizedDerivative_specialize polynomial_mod_C_mul universalTargetRemainder universalTargetRemainder_specialize analytic_targetRemainder_coeff exists_entire_picard_iterates picard_iterates_range picard_iterates_difference uniform_limit_of_geometric_differences exists_holomorphic_ode_of_bounds exists_holomorphic_ode)
def universalCriticalResultant (n : ℕ) (w : ℂ) : MvPolynomial (Fin n) ℂ :=
  Polynomial.resultant (universalNormalizedDerivative n)
    (universalMonic n - C (MvPolynomial.C w)) (n - 1) n
def criticalResultant (n : ℕ) (p : ℂ[X]) (w : ℂ) : ℂ :=
  Polynomial.resultant (C (n : ℂ)⁻¹ * p.derivative) (p - C w) (n - 1) n
theorem universalCriticalResultant_specialize (n : ℕ) (a : Fin n → ℂ) (w : ℂ) :
    MvPolynomial.eval a (universalCriticalResultant n w) =
      criticalResultant n (monicFromCoefficients n a) w := by
  have h₁ := universalNormalizedDerivative_specialize n a
  have h₂ : (universalMonic n - C (MvPolynomial.C w)).map (MvPolynomial.eval a) =
      monicFromCoefficients n a - C w := by
    rw [Polynomial.map_sub, universalMonic_specialize, Polynomial.map_C, MvPolynomial.eval_C]
  exact (resultant_map_map (universalNormalizedDerivative n)
    (universalMonic n - C (MvPolynomial.C w)) (n - 1) n (MvPolynomial.eval a)).symm.trans
      (congrArg₂ (fun f g : ℂ[X] => Polynomial.resultant f g (n - 1) n) h₁ h₂)
theorem analytic_criticalResultant (n : ℕ) (w : ℂ) :
    AnalyticOnNhd ℂ (fun a : Fin n → ℂ => criticalResultant n (monicFromCoefficients n a) w)
      Set.univ := by
  simpa only [universalCriticalResultant_specialize] using
    AnalyticOnNhd.eval_mvPolynomial (universalCriticalResultant n w)
theorem criticalResultant_eq_product (n : ℕ) (hn : 1 ≤ n) (p : ℂ[X])
    (hp : p.Monic) (hd : p.natDegree = n) (w : ℂ) :
    criticalResultant n p w =
      (p.derivative.roots.map (fun z => p.eval z - w)).prod := by
  have hn0 : 0 < p.natDegree := by omega
  have hnc : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hnorm : C (n : ℂ)⁻¹ * p.derivative = normalizedDerivative p := by
    simp only [normalizedDerivative, hd]
  have hdegree : (p - C w).natDegree ≤ n := by
    simpa only [hd, natDegree_C, Nat.max_zero] using natDegree_sub_le p (C w)
  have H := resultant_eq_prod_eval (normalizedDerivative p) (p - C w) n hdegree
    (IsAlgClosed.splits _)
  rw [normalizedDerivative_natDegree p hn0, hd,
    (normalizedDerivative_monic p hp hn0).leadingCoeff, one_pow, one_mul] at H
  change Polynomial.resultant (C (n : ℂ)⁻¹ * p.derivative) (p - C w) (n - 1) n = _
  rw [hnorm, H]
  simp only [normalizedDerivative, hd, roots_C_mul _ (inv_ne_zero hnc),
    eval_sub, eval_C]
theorem criticalResultant_eq_zero_of_critical (n : ℕ) (hn : 2 ≤ n) (p : ℂ[X])
    (hp : p.Monic) (hd : p.natDegree = n) (z : ℂ) (hz : IsCriticalPoint p z) :
    criticalResultant n p (p.eval z) = 0 := by
  rw [criticalResultant_eq_product n (by omega) p hp hd]
  apply Multiset.prod_eq_zero
  apply Multiset.mem_map.mpr
  exact ⟨z, (mem_roots (derivative_ne_zero.mpr (by omega))).mpr hz, sub_self _⟩
end EHP
end
section
open Metric Filter
open scoped Topology
namespace EHP
export EHPExterior (IsCriticalPoint roots_derivative_add_dedup eq_pow_of_critical_points_are_roots single_critical_value exists_tendsto_roots_of_coeff_tendsto tendsto_eval_of_coeff_tendsto normalizedDerivative normalizedDerivative_monic normalizedDerivative_natDegree normalizedDerivative_eval_zero_iff exists_tendsto_criticalPoints_of_coeff_tendsto critical_value_bound_of_coeff_tendsto_variable monicFromCoefficients monicFromCoefficients_monic monicFromCoefficients_natDegree monicFromCoefficients_coeff_low monicFromCoefficients_coeff_high continuous_monicFromCoefficients_coeff monicFromCoefficients_eq_power_iff monicFromCoefficients_toFn scaledCoefficients monicFromCoefficients_scaled scaledCoefficients_critical_bound norm_le_inv_pow_of_scaled_norm_one deformationQuotient deformationRemainder deformation_division deformationRemainder_natDegree_lt universalMonic universalMonic_monic universalMonic_natDegree universalMonic_specialize universalNormalizedDerivative universalNormalizedDerivative_monic universalNormalizedDerivative_specialize polynomial_mod_C_mul universalTargetRemainder universalTargetRemainder_specialize analytic_targetRemainder_coeff exists_entire_picard_iterates picard_iterates_range picard_iterates_difference uniform_limit_of_geometric_differences exists_holomorphic_ode_of_bounds exists_holomorphic_ode holomorphic_ode_unique_on_closedBall holomorphic_ode_eventually_unique holomorphic_ode_unique)
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
end EHP
end
section
open Metric
namespace EHP
export EHPExterior (IsCriticalPoint roots_derivative_add_dedup eq_pow_of_critical_points_are_roots single_critical_value exists_tendsto_roots_of_coeff_tendsto tendsto_eval_of_coeff_tendsto normalizedDerivative normalizedDerivative_monic normalizedDerivative_natDegree normalizedDerivative_eval_zero_iff exists_tendsto_criticalPoints_of_coeff_tendsto critical_value_bound_of_coeff_tendsto_variable monicFromCoefficients monicFromCoefficients_monic monicFromCoefficients_natDegree monicFromCoefficients_coeff_low monicFromCoefficients_coeff_high continuous_monicFromCoefficients_coeff monicFromCoefficients_eq_power_iff monicFromCoefficients_toFn scaledCoefficients monicFromCoefficients_scaled scaledCoefficients_critical_bound norm_le_inv_pow_of_scaled_norm_one deformationQuotient deformationRemainder deformation_division deformationRemainder_natDegree_lt universalMonic universalMonic_monic universalMonic_natDegree universalMonic_specialize universalNormalizedDerivative universalNormalizedDerivative_monic universalNormalizedDerivative_specialize polynomial_mod_C_mul universalTargetRemainder universalTargetRemainder_specialize analytic_targetRemainder_coeff exists_entire_picard_iterates picard_iterates_range picard_iterates_difference uniform_limit_of_geometric_differences exists_holomorphic_ode_of_bounds exists_holomorphic_ode holomorphic_ode_unique_on_closedBall holomorphic_ode_eventually_unique holomorphic_ode_unique exists_uniform_holomorphic_ode_radius_with_bounds exists_uniform_holomorphic_ode_radius)
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [CompleteSpace E] [ProperSpace E]
end EHP
end
section
open Metric Filter Set
open scoped Topology
namespace EHP
export EHPExterior (IsCriticalPoint roots_derivative_add_dedup eq_pow_of_critical_points_are_roots single_critical_value exists_tendsto_roots_of_coeff_tendsto tendsto_eval_of_coeff_tendsto normalizedDerivative normalizedDerivative_monic normalizedDerivative_natDegree normalizedDerivative_eval_zero_iff exists_tendsto_criticalPoints_of_coeff_tendsto critical_value_bound_of_coeff_tendsto_variable monicFromCoefficients monicFromCoefficients_monic monicFromCoefficients_natDegree monicFromCoefficients_coeff_low monicFromCoefficients_coeff_high continuous_monicFromCoefficients_coeff monicFromCoefficients_eq_power_iff monicFromCoefficients_toFn scaledCoefficients monicFromCoefficients_scaled scaledCoefficients_critical_bound norm_le_inv_pow_of_scaled_norm_one deformationQuotient deformationRemainder deformation_division deformationRemainder_natDegree_lt universalMonic universalMonic_monic universalMonic_natDegree universalMonic_specialize universalNormalizedDerivative universalNormalizedDerivative_monic universalNormalizedDerivative_specialize polynomial_mod_C_mul universalTargetRemainder universalTargetRemainder_specialize analytic_targetRemainder_coeff exists_entire_picard_iterates picard_iterates_range picard_iterates_difference uniform_limit_of_geometric_differences exists_holomorphic_ode_of_bounds exists_holomorphic_ode holomorphic_ode_unique_on_closedBall holomorphic_ode_eventually_unique holomorphic_ode_unique exists_uniform_holomorphic_ode_radius_with_bounds exists_uniform_holomorphic_ode_radius holomorphic_ode_unique_at glue_holomorphic_ode extend_holomorphic_ode_ball)
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
end EHP
end
section
open Metric Set
namespace EHP
export EHPExterior (IsCriticalPoint roots_derivative_add_dedup eq_pow_of_critical_points_are_roots single_critical_value exists_tendsto_roots_of_coeff_tendsto tendsto_eval_of_coeff_tendsto normalizedDerivative normalizedDerivative_monic normalizedDerivative_natDegree normalizedDerivative_eval_zero_iff exists_tendsto_criticalPoints_of_coeff_tendsto critical_value_bound_of_coeff_tendsto_variable monicFromCoefficients monicFromCoefficients_monic monicFromCoefficients_natDegree monicFromCoefficients_coeff_low monicFromCoefficients_coeff_high continuous_monicFromCoefficients_coeff monicFromCoefficients_eq_power_iff monicFromCoefficients_toFn scaledCoefficients monicFromCoefficients_scaled scaledCoefficients_critical_bound norm_le_inv_pow_of_scaled_norm_one deformationQuotient deformationRemainder deformation_division deformationRemainder_natDegree_lt universalMonic universalMonic_monic universalMonic_natDegree universalMonic_specialize universalNormalizedDerivative universalNormalizedDerivative_monic universalNormalizedDerivative_specialize polynomial_mod_C_mul universalTargetRemainder universalTargetRemainder_specialize analytic_targetRemainder_coeff exists_entire_picard_iterates picard_iterates_range picard_iterates_difference uniform_limit_of_geometric_differences exists_holomorphic_ode_of_bounds exists_holomorphic_ode holomorphic_ode_unique_on_closedBall holomorphic_ode_eventually_unique holomorphic_ode_unique exists_uniform_holomorphic_ode_radius_with_bounds exists_uniform_holomorphic_ode_radius holomorphic_ode_unique_at glue_holomorphic_ode extend_holomorphic_ode_ball exists_holomorphic_ode_on_ball_of_bound exists_holomorphic_ode_on_unitDisk_of_bound)
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [CompleteSpace E] [ProperSpace E]
end EHP
end
section
open Polynomial
namespace EHP
export EHPExterior (IsCriticalPoint roots_derivative_add_dedup eq_pow_of_critical_points_are_roots single_critical_value exists_tendsto_roots_of_coeff_tendsto tendsto_eval_of_coeff_tendsto normalizedDerivative normalizedDerivative_monic normalizedDerivative_natDegree normalizedDerivative_eval_zero_iff exists_tendsto_criticalPoints_of_coeff_tendsto critical_value_bound_of_coeff_tendsto_variable monicFromCoefficients monicFromCoefficients_monic monicFromCoefficients_natDegree monicFromCoefficients_coeff_low monicFromCoefficients_coeff_high continuous_monicFromCoefficients_coeff monicFromCoefficients_eq_power_iff monicFromCoefficients_toFn scaledCoefficients monicFromCoefficients_scaled scaledCoefficients_critical_bound norm_le_inv_pow_of_scaled_norm_one deformationQuotient deformationRemainder deformation_division deformationRemainder_natDegree_lt universalMonic universalMonic_monic universalMonic_natDegree universalMonic_specialize universalNormalizedDerivative universalNormalizedDerivative_monic universalNormalizedDerivative_specialize polynomial_mod_C_mul universalTargetRemainder universalTargetRemainder_specialize analytic_targetRemainder_coeff exists_entire_picard_iterates picard_iterates_range picard_iterates_difference uniform_limit_of_geometric_differences exists_holomorphic_ode_of_bounds exists_holomorphic_ode holomorphic_ode_unique_on_closedBall holomorphic_ode_eventually_unique holomorphic_ode_unique exists_uniform_holomorphic_ode_radius_with_bounds exists_uniform_holomorphic_ode_radius holomorphic_ode_unique_at glue_holomorphic_ode extend_holomorphic_ode_ball exists_holomorphic_ode_on_ball_of_bound exists_holomorphic_ode_on_unitDisk_of_bound universalTargetQuotient universalTargetQuotient_specialize analytic_universal_eval analytic_targetQuotient_eval)
end EHP
end
section
open Polynomial Metric
namespace EHP
export EHPExterior (IsCriticalPoint roots_derivative_add_dedup eq_pow_of_critical_points_are_roots single_critical_value exists_tendsto_roots_of_coeff_tendsto tendsto_eval_of_coeff_tendsto normalizedDerivative normalizedDerivative_monic normalizedDerivative_natDegree normalizedDerivative_eval_zero_iff exists_tendsto_criticalPoints_of_coeff_tendsto critical_value_bound_of_coeff_tendsto_variable monicFromCoefficients monicFromCoefficients_monic monicFromCoefficients_natDegree monicFromCoefficients_coeff_low monicFromCoefficients_coeff_high continuous_monicFromCoefficients_coeff monicFromCoefficients_eq_power_iff monicFromCoefficients_toFn scaledCoefficients monicFromCoefficients_scaled scaledCoefficients_critical_bound norm_le_inv_pow_of_scaled_norm_one deformationQuotient deformationRemainder deformation_division deformationRemainder_natDegree_lt universalMonic universalMonic_monic universalMonic_natDegree universalMonic_specialize universalNormalizedDerivative universalNormalizedDerivative_monic universalNormalizedDerivative_specialize polynomial_mod_C_mul universalTargetRemainder universalTargetRemainder_specialize analytic_targetRemainder_coeff exists_entire_picard_iterates picard_iterates_range picard_iterates_difference uniform_limit_of_geometric_differences exists_holomorphic_ode_of_bounds exists_holomorphic_ode holomorphic_ode_unique_on_closedBall holomorphic_ode_eventually_unique holomorphic_ode_unique exists_uniform_holomorphic_ode_radius_with_bounds exists_uniform_holomorphic_ode_radius holomorphic_ode_unique_at glue_holomorphic_ode extend_holomorphic_ode_ball exists_holomorphic_ode_on_ball_of_bound exists_holomorphic_ode_on_unitDisk_of_bound universalTargetQuotient universalTargetQuotient_specialize analytic_universal_eval analytic_targetQuotient_eval)
def coupledTargetVectorField (n : ℕ) (G : ℂ[X]) (x : (Fin n → ℂ) × ℂ) :
    (Fin n → ℂ) × ℂ :=
  (targetVectorField n G x.1,
    (G.comp (monicFromCoefficients n x.1) /
      (monicFromCoefficients n x.1).derivative).eval x.2)
theorem analytic_coupledTargetVectorField (n : ℕ) (hn : 0 < n) (G : ℂ[X]) :
    AnalyticOnNhd ℂ (coupledTargetVectorField n G) Set.univ := by
  have ha : AnalyticOnNhd ℂ
      (fun x : (Fin n → ℂ) × ℂ => targetVectorField n G x.1) Set.univ :=
    (analytic_targetVectorField n hn G).comp
      (fun x _ => (ContinuousLinearMap.fst ℂ (Fin n → ℂ) ℂ).analyticAt x)
      (Set.mapsTo_univ _ _)
  exact ha.prod (analytic_targetQuotient_eval n hn G)
theorem monicFromCoefficients_toFn_of_degree (p : ℂ[X]) (n : ℕ)
    (hp : p.Monic) (hd : p.natDegree = n) :
    monicFromCoefficients n (Polynomial.toFn n p) = p := by
  subst n
  exact monicFromCoefficients_toFn p hp
theorem exists_local_source_trajectory (n : ℕ) (hn : 2 ≤ n) (G : ℂ[X])
    (F : ℂ → ℂ[X]) (r : ℝ) (hr : 0 < r)
    (hF : ∀ β ∈ ball (0 : ℂ) r, (F β).Monic ∧ (F β).natDegree = n)
    (hder : ∀ j β, β ∈ ball (0 : ℂ) r →
      HasDerivAt (fun t => (F t).coeff j) ((targetRemainder G (F β)).coeff j) β)
    (z : ℂ) :
    ∃ ρ > (0 : ℝ), ρ ≤ r ∧ ∃ φ : ℂ → ℂ, φ 0 = z ∧
      ∀ β ∈ ball (0 : ℂ) ρ,
        HasDerivAt φ ((G.comp (F β) / (F β).derivative).eval (φ β)) β := by
  let a : ℂ → Fin n → ℂ := fun β => Polynomial.toFn n (F β)
  have haeq (β : ℂ) (hβ : β ∈ ball (0 : ℂ) r) :
      monicFromCoefficients n (a β) = F β :=
    monicFromCoefficients_toFn_of_degree (F β) n (hF β hβ).1 (hF β hβ).2
  have ha (β : ℂ) (hβ : β ∈ ball (0 : ℂ) r) :
      HasDerivAt a (targetVectorField n G (a β)) β := by
    apply hasDerivAt_pi.mpr
    intro j
    simpa only [targetVectorField, haeq β hβ] using! hder j β hβ
  obtain ⟨s, hs, γ, hγ0, hγ⟩ := exists_holomorphic_ode (coupledTargetVectorField n G)
    (analytic_coupledTargetVectorField n (by omega) G) (a 0, z)
  let ρ : ℝ := min r s
  have hρ : 0 < ρ := lt_min hr hs
  have hρr : ρ ≤ r := min_le_left _ _
  have hρs : ρ ≤ s := min_le_right _ _
  have heq : Set.EqOn a (fun β => (γ β).1) (ball (0 : ℂ) ρ) := by
    apply holomorphic_ode_unique (targetVectorField n G) (a 0)
      (analytic_targetVectorField n (by omega) G (a 0) (Set.mem_univ _))
      a (fun β => (γ β).1) (ball (0 : ℂ) ρ) isOpen_ball
      (convex_ball (0 : ℂ) ρ).isPreconnected (mem_ball_self hρ)
    · intro β hβ
      exact ha β (ball_subset_ball hρr hβ)
    · intro β hβ
      exact (hγ β (ball_subset_ball hρs hβ)).fst
    · rfl
    · simpa only [hγ0]
  refine ⟨ρ, hρ, hρr, (fun β => (γ β).2), ?_, ?_⟩
  · simpa only [hγ0]
  · intro β hβ
    have H := (hγ β (ball_subset_ball hρs hβ)).snd
    change HasDerivAt (fun β => (γ β).2)
      ((G.comp (monicFromCoefficients n (γ β).1) /
        (monicFromCoefficients n (γ β).1).derivative).eval (γ β).2) β at H
    have he : a β = (γ β).1 := heq hβ
    rwa [← he, haeq β (ball_subset_ball hρr hβ)] at H
end EHP
end
section
open Polynomial
namespace EHP
export EHPExterior (IsCriticalPoint roots_derivative_add_dedup eq_pow_of_critical_points_are_roots single_critical_value exists_tendsto_roots_of_coeff_tendsto tendsto_eval_of_coeff_tendsto normalizedDerivative normalizedDerivative_monic normalizedDerivative_natDegree normalizedDerivative_eval_zero_iff exists_tendsto_criticalPoints_of_coeff_tendsto critical_value_bound_of_coeff_tendsto_variable monicFromCoefficients monicFromCoefficients_monic monicFromCoefficients_natDegree monicFromCoefficients_coeff_low monicFromCoefficients_coeff_high continuous_monicFromCoefficients_coeff monicFromCoefficients_eq_power_iff monicFromCoefficients_toFn scaledCoefficients monicFromCoefficients_scaled scaledCoefficients_critical_bound norm_le_inv_pow_of_scaled_norm_one deformationQuotient deformationRemainder deformation_division deformationRemainder_natDegree_lt universalMonic universalMonic_monic universalMonic_natDegree universalMonic_specialize universalNormalizedDerivative universalNormalizedDerivative_monic universalNormalizedDerivative_specialize polynomial_mod_C_mul universalTargetRemainder universalTargetRemainder_specialize analytic_targetRemainder_coeff exists_entire_picard_iterates picard_iterates_range picard_iterates_difference uniform_limit_of_geometric_differences exists_holomorphic_ode_of_bounds exists_holomorphic_ode holomorphic_ode_unique_on_closedBall holomorphic_ode_eventually_unique holomorphic_ode_unique exists_uniform_holomorphic_ode_radius_with_bounds exists_uniform_holomorphic_ode_radius holomorphic_ode_unique_at glue_holomorphic_ode extend_holomorphic_ode_ball exists_holomorphic_ode_on_ball_of_bound exists_holomorphic_ode_on_unitDisk_of_bound universalTargetQuotient universalTargetQuotient_specialize analytic_universal_eval analytic_targetQuotient_eval)
theorem polynomial_flows_unique (n : ℕ) (hn : 1 ≤ n) (G : ℂ[X])
    (F H : ℂ → ℂ[X]) (U : Set ℂ) (hU : IsOpen U) (hUc : IsPreconnected U) (h0 : 0 ∈ U)
    (hF : ∀ β ∈ U, (F β).Monic ∧ (F β).natDegree = n)
    (hH : ∀ β ∈ U, (H β).Monic ∧ (H β).natDegree = n)
    (hdF : ∀ j β, β ∈ U → HasDerivAt (fun t => (F t).coeff j)
      ((targetRemainder G (F β)).coeff j) β)
    (hdH : ∀ j β, β ∈ U → HasDerivAt (fun t => (H t).coeff j)
      ((targetRemainder G (H β)).coeff j) β)
    (hinit : F 0 = H 0) : Set.EqOn F H U := by
  let a : ℂ → Fin n → ℂ := fun β => Polynomial.toFn n (F β)
  let b : ℂ → Fin n → ℂ := fun β => Polynomial.toFn n (H β)
  have haeq (β : ℂ) (hβ : β ∈ U) : monicFromCoefficients n (a β) = F β :=
    monicFromCoefficients_toFn_of_degree (F β) n (hF β hβ).1 (hF β hβ).2
  have hbeq (β : ℂ) (hβ : β ∈ U) : monicFromCoefficients n (b β) = H β :=
    monicFromCoefficients_toFn_of_degree (H β) n (hH β hβ).1 (hH β hβ).2
  have ha (β : ℂ) (hβ : β ∈ U) : HasDerivAt a (targetVectorField n G (a β)) β := by
    apply hasDerivAt_pi.mpr
    intro j
    simpa only [targetVectorField, haeq β hβ] using! hdF j β hβ
  have hb (β : ℂ) (hβ : β ∈ U) : HasDerivAt b (targetVectorField n G (b β)) β := by
    apply hasDerivAt_pi.mpr
    intro j
    simpa only [targetVectorField, hbeq β hβ] using! hdH j β hβ
  have hba : b 0 = a 0 := by simp only [a, b, hinit]
  have heq := holomorphic_ode_unique (targetVectorField n G) (a 0)
    (analytic_targetVectorField n (by omega) G (a 0) (Set.mem_univ _))
    a b U hU hUc h0 ha hb rfl hba
  intro β hβ
  rw [← haeq β hβ, ← hbeq β hβ, heq hβ]
end EHP
end
section
open Polynomial
namespace EHP
export EHPExterior (IsCriticalPoint roots_derivative_add_dedup eq_pow_of_critical_points_are_roots single_critical_value exists_tendsto_roots_of_coeff_tendsto tendsto_eval_of_coeff_tendsto normalizedDerivative normalizedDerivative_monic normalizedDerivative_natDegree normalizedDerivative_eval_zero_iff exists_tendsto_criticalPoints_of_coeff_tendsto critical_value_bound_of_coeff_tendsto_variable monicFromCoefficients monicFromCoefficients_monic monicFromCoefficients_natDegree monicFromCoefficients_coeff_low monicFromCoefficients_coeff_high continuous_monicFromCoefficients_coeff monicFromCoefficients_eq_power_iff monicFromCoefficients_toFn scaledCoefficients monicFromCoefficients_scaled scaledCoefficients_critical_bound norm_le_inv_pow_of_scaled_norm_one deformationQuotient deformationRemainder deformation_division deformationRemainder_natDegree_lt universalMonic universalMonic_monic universalMonic_natDegree universalMonic_specialize universalNormalizedDerivative universalNormalizedDerivative_monic universalNormalizedDerivative_specialize polynomial_mod_C_mul universalTargetRemainder universalTargetRemainder_specialize analytic_targetRemainder_coeff exists_entire_picard_iterates picard_iterates_range picard_iterates_difference uniform_limit_of_geometric_differences exists_holomorphic_ode_of_bounds exists_holomorphic_ode holomorphic_ode_unique_on_closedBall holomorphic_ode_eventually_unique holomorphic_ode_unique exists_uniform_holomorphic_ode_radius_with_bounds exists_uniform_holomorphic_ode_radius holomorphic_ode_unique_at glue_holomorphic_ode extend_holomorphic_ode_ball exists_holomorphic_ode_on_ball_of_bound exists_holomorphic_ode_on_unitDisk_of_bound universalTargetQuotient universalTargetQuotient_specialize analytic_universal_eval analytic_targetQuotient_eval)
theorem toFn_monicFromCoefficients (n : ℕ) (a : Fin n → ℂ) :
    Polynomial.toFn n (monicFromCoefficients n a) = a := by
  funext j
  exact monicFromCoefficients_coeff_low n a j
theorem coefficient_trajectory_properties (n : ℕ) (hn : 2 ≤ n) (G : ℂ[X])
    (a : ℂ → Fin n → ℂ) (U : Set ℂ) (hU : IsOpen U) (hUc : IsPreconnected U)
    (h0 : 0 ∈ U) (hcenter : IsCentered (monicFromCoefficients n (a 0)))
    (ha : ∀ β ∈ U, HasDerivAt a (targetVectorField n G (a β)) β) :
    (∀ β ∈ U, IsCentered (monicFromCoefficients n (a β))) ∧
    (∀ j β, β ∈ U → HasDerivAt (fun t => (monicFromCoefficients n (a t)).coeff j)
      ((targetRemainder G (monicFromCoefficients n (a β))).coeff j) β) := by
  have hcoord (j : Fin n) (β : ℂ) (hβ : β ∈ U) :
      HasDerivAt (fun t => a t j) (targetVectorField n G (a β) j) β :=
    (ContinuousLinearMap.proj j : (Fin n → ℂ) →L[ℂ] ℂ).hasFDerivAt.comp_hasDerivAt β (ha β hβ)
  constructor
  · intro β hβ
    apply (monicFromCoefficients_centered n (by omega) _).mpr
    have hd0 (t : ℂ) (ht : t ∈ U) : HasDerivAt (fun t => a t ⟨n - 1, by omega⟩) 0 t := by
      simpa only [targetVectorField_top n hn G] using hcoord ⟨n - 1, by omega⟩ t ht
    have H := hU.is_const_of_deriv_eq_zero hUc
      (fun t ht => (hd0 t ht).differentiableAt.differentiableWithinAt)
      (fun t ht => (hd0 t ht).deriv) hβ h0
    exact H.trans ((monicFromCoefficients_centered n (by omega) _).mp hcenter)
  · intro j β hβ
    by_cases hj : j < n
    · simpa only [monicFromCoefficients_coeff_low n _ ⟨j, hj⟩, targetVectorField] using
        hcoord ⟨j, hj⟩ β hβ
    · have hR : (targetRemainder G (monicFromCoefficients n (a β))).coeff j = 0 := by
        apply coeff_eq_zero_of_natDegree_lt
        have H := targetRemainder_natDegree_lt G (monicFromCoefficients n (a β))
        rw [monicFromCoefficients_natDegree] at H
        omega
      simp only [monicFromCoefficients_coeff_high n _ j (by omega), hR]
      exact hasDerivAt_const β _
end EHP
end
section
namespace EHP
export EHPExterior (IsCriticalPoint roots_derivative_add_dedup eq_pow_of_critical_points_are_roots single_critical_value exists_tendsto_roots_of_coeff_tendsto tendsto_eval_of_coeff_tendsto normalizedDerivative normalizedDerivative_monic normalizedDerivative_natDegree normalizedDerivative_eval_zero_iff exists_tendsto_criticalPoints_of_coeff_tendsto critical_value_bound_of_coeff_tendsto_variable monicFromCoefficients monicFromCoefficients_monic monicFromCoefficients_natDegree monicFromCoefficients_coeff_low monicFromCoefficients_coeff_high continuous_monicFromCoefficients_coeff monicFromCoefficients_eq_power_iff monicFromCoefficients_toFn scaledCoefficients monicFromCoefficients_scaled scaledCoefficients_critical_bound norm_le_inv_pow_of_scaled_norm_one deformationQuotient deformationRemainder deformation_division deformationRemainder_natDegree_lt universalMonic universalMonic_monic universalMonic_natDegree universalMonic_specialize universalNormalizedDerivative universalNormalizedDerivative_monic universalNormalizedDerivative_specialize polynomial_mod_C_mul universalTargetRemainder universalTargetRemainder_specialize analytic_targetRemainder_coeff exists_entire_picard_iterates picard_iterates_range picard_iterates_difference uniform_limit_of_geometric_differences exists_holomorphic_ode_of_bounds exists_holomorphic_ode holomorphic_ode_unique_on_closedBall holomorphic_ode_eventually_unique holomorphic_ode_unique exists_uniform_holomorphic_ode_radius_with_bounds exists_uniform_holomorphic_ode_radius holomorphic_ode_unique_at glue_holomorphic_ode extend_holomorphic_ode_ball exists_holomorphic_ode_on_ball_of_bound exists_holomorphic_ode_on_unitDisk_of_bound universalTargetQuotient universalTargetQuotient_specialize analytic_universal_eval analytic_targetQuotient_eval)
def mobius (β w : ℂ) : ℂ := w / (1 - β * w)
theorem mobius_parameter_hasDerivAt {β w : ℂ} (hw : 1 - β * w ≠ 0) :
    HasDerivAt (fun t : ℂ => mobius t w) (mobius β w ^ 2) β := by
  have h := (hasDerivAt_const β w).div
    ((hasDerivAt_const β (1 : ℂ)).sub ((hasDerivAt_id β).mul_const w)) hw
  convert h using 1
  all_goals try with_reducible_and_instances rfl
  all_goals first | rfl | (simp only [mobius, Pi.sub_apply, Pi.div_apply, id]; field_simp [hw]; ring)
end EHP
end
section
open Polynomial Metric Filter
open scoped Topology
namespace EHP
export EHPExterior (IsCriticalPoint roots_derivative_add_dedup eq_pow_of_critical_points_are_roots single_critical_value exists_tendsto_roots_of_coeff_tendsto tendsto_eval_of_coeff_tendsto normalizedDerivative normalizedDerivative_monic normalizedDerivative_natDegree normalizedDerivative_eval_zero_iff exists_tendsto_criticalPoints_of_coeff_tendsto critical_value_bound_of_coeff_tendsto_variable monicFromCoefficients monicFromCoefficients_monic monicFromCoefficients_natDegree monicFromCoefficients_coeff_low monicFromCoefficients_coeff_high continuous_monicFromCoefficients_coeff monicFromCoefficients_eq_power_iff monicFromCoefficients_toFn scaledCoefficients monicFromCoefficients_scaled scaledCoefficients_critical_bound norm_le_inv_pow_of_scaled_norm_one deformationQuotient deformationRemainder deformation_division deformationRemainder_natDegree_lt universalMonic universalMonic_monic universalMonic_natDegree universalMonic_specialize universalNormalizedDerivative universalNormalizedDerivative_monic universalNormalizedDerivative_specialize polynomial_mod_C_mul universalTargetRemainder universalTargetRemainder_specialize analytic_targetRemainder_coeff exists_entire_picard_iterates picard_iterates_range picard_iterates_difference uniform_limit_of_geometric_differences exists_holomorphic_ode_of_bounds exists_holomorphic_ode holomorphic_ode_unique_on_closedBall holomorphic_ode_eventually_unique holomorphic_ode_unique exists_uniform_holomorphic_ode_radius_with_bounds exists_uniform_holomorphic_ode_radius holomorphic_ode_unique_at glue_holomorphic_ode extend_holomorphic_ode_ball exists_holomorphic_ode_on_ball_of_bound exists_holomorphic_ode_on_unitDisk_of_bound universalTargetQuotient universalTargetQuotient_specialize analytic_universal_eval analytic_targetQuotient_eval)
theorem riccati_solution_eq_mobius (f : ℂ → ℂ) (w : ℂ) (r : ℝ) (hr : 0 < r)
    (hf : ∀ β ∈ ball (0 : ℂ) r, HasDerivAt f (f β ^ 2) β)
    (hf0 : f 0 = w) (hpole : ∀ β ∈ ball (0 : ℂ) r, 1 - β * w ≠ 0) :
    Set.EqOn f (fun β => mobius β w) (ball (0 : ℂ) r) := by
  apply holomorphic_ode_unique (fun u : ℂ => u ^ 2) w (analyticAt_id.pow 2)
    f (fun β => mobius β w) (ball (0 : ℂ) r) isOpen_ball
    (convex_ball (0 : ℂ) r).isPreconnected (mem_ball_self hr) hf
  · intro β hβ
    exact mobius_parameter_hasDerivAt (hpole β hβ)
  · exact hf0
  · simp [mobius]
theorem mobius_denominator_ne_zero_of_norm_lt (β w : ℂ)
    (hβ : ‖β‖ < 1 / (‖w‖ + 1)) : 1 - β * w ≠ 0 := by
  have H := (lt_div_iff₀ (by positivity : 0 < ‖w‖ + 1)).mp hβ
  have hnorm : ‖β * w‖ < 1 := by
    rw [norm_mul]
    nlinarith [norm_nonneg β]
  intro he
  have hm : β * w = 1 := (sub_eq_zero.mp he).symm
  rw [hm, norm_one] at hnorm
  exact lt_irrefl _ hnorm
theorem exists_local_mobius_lift (n : ℕ) (hn : 2 ≤ n) (p : ℂ[X])
    (hp : p.Monic) (hd : p.natDegree = n) (hc : IsCentered p) :
    ∃ r > (0 : ℝ), ∃ F : ℂ → ℂ[X], F 0 = p ∧
      (∀ β ∈ ball (0 : ℂ) r, (F β).Monic ∧ (F β).natDegree = n ∧ IsCentered (F β)) ∧
      (∀ j β, β ∈ ball (0 : ℂ) r → HasDerivAt (fun t => (F t).coeff j)
        ((deformationRemainder (F β)).coeff j) β) ∧
      ∀ z : ℂ, ∃ ρ > (0 : ℝ), ρ ≤ r ∧ ∃ φ : ℂ → ℂ, φ 0 = z ∧
        (∀ β ∈ ball (0 : ℂ) ρ, HasDerivAt φ ((deformationQuotient (F β)).eval (φ β)) β) ∧
        (∀ β ∈ ball (0 : ℂ) ρ, (F β).eval (φ β) = mobius β (p.eval z)) := by
  obtain ⟨r, hr, F, hF0, hF, hder⟩ := exists_local_polynomial_flow n hn (X ^ 2) p hp hd hc
  refine ⟨r, hr, F, hF0, hF, ?_, ?_⟩
  · simpa only [targetRemainder, pow_comp, X_comp, deformationRemainder] using hder
  · intro z
    obtain ⟨s, hs, hsr, φ, hφ0, hφ⟩ := exists_local_source_trajectory n hn (X ^ 2) F r hr
      (fun β hβ => ⟨(hF β hβ).1, (hF β hβ).2.1⟩) hder z
    let ρ : ℝ := min s (1 / (‖p.eval z‖ + 1))
    have hρ : 0 < ρ := by dsimp [ρ]; positivity
    have hρs : ρ ≤ s := min_le_left _ _
    have hρr : ρ ≤ r := hρs.trans hsr
    have heval (β : ℂ) (hβ : β ∈ ball (0 : ℂ) ρ) :
        HasDerivAt (fun t => (F t).eval (φ t)) ((F β).eval (φ β) ^ 2) β := by
      have hb : β ∈ ball (0 : ℂ) r := ball_subset_ball hρr hβ
      have hdeg : ∀ᶠ t in 𝓝 β, (F t).natDegree = n :=
        Filter.mem_of_superset (isOpen_ball.mem_nhds hb) (fun t ht => (hF t ht).2.1)
      simpa only [eval_pow, eval_X] using polynomial_source_flow_eval F φ (X ^ 2) β n hn
        hdeg (fun j => hder j β hb) (hφ β (ball_subset_ball hρs hβ))
    refine ⟨ρ, hρ, hρr, φ, hφ0, ?_, ?_⟩
    · intro β hβ
      simpa only [pow_comp, X_comp, deformationQuotient] using
        hφ β (ball_subset_ball hρs hβ)
    · apply riccati_solution_eq_mobius (fun t => (F t).eval (φ t)) (p.eval z) ρ hρ heval
      · simp only [hF0, hφ0]
      · intro β hβ
        apply mobius_denominator_ne_zero_of_norm_lt
        have H : ‖β‖ < ρ := by simpa using hβ
        exact H.trans_le (min_le_right _ _)
end EHP
end
section
namespace EHP
export EHPExterior (IsCriticalPoint roots_derivative_add_dedup eq_pow_of_critical_points_are_roots single_critical_value exists_tendsto_roots_of_coeff_tendsto tendsto_eval_of_coeff_tendsto normalizedDerivative normalizedDerivative_monic normalizedDerivative_natDegree normalizedDerivative_eval_zero_iff exists_tendsto_criticalPoints_of_coeff_tendsto critical_value_bound_of_coeff_tendsto_variable monicFromCoefficients monicFromCoefficients_monic monicFromCoefficients_natDegree monicFromCoefficients_coeff_low monicFromCoefficients_coeff_high continuous_monicFromCoefficients_coeff monicFromCoefficients_eq_power_iff monicFromCoefficients_toFn scaledCoefficients monicFromCoefficients_scaled scaledCoefficients_critical_bound norm_le_inv_pow_of_scaled_norm_one deformationQuotient deformationRemainder deformation_division deformationRemainder_natDegree_lt universalMonic universalMonic_monic universalMonic_natDegree universalMonic_specialize universalNormalizedDerivative universalNormalizedDerivative_monic universalNormalizedDerivative_specialize polynomial_mod_C_mul universalTargetRemainder universalTargetRemainder_specialize analytic_targetRemainder_coeff exists_entire_picard_iterates picard_iterates_range picard_iterates_difference uniform_limit_of_geometric_differences exists_holomorphic_ode_of_bounds exists_holomorphic_ode holomorphic_ode_unique_on_closedBall holomorphic_ode_eventually_unique holomorphic_ode_unique exists_uniform_holomorphic_ode_radius_with_bounds exists_uniform_holomorphic_ode_radius holomorphic_ode_unique_at glue_holomorphic_ode extend_holomorphic_ode_ball exists_holomorphic_ode_on_ball_of_bound exists_holomorphic_ode_on_unitDisk_of_bound universalTargetQuotient universalTargetQuotient_specialize analytic_universal_eval analytic_targetQuotient_eval holomorphic_linear_ode_zero)
end EHP
end
section
open Polynomial Filter
open scoped Topology
namespace EHP
export EHPExterior (IsCriticalPoint roots_derivative_add_dedup eq_pow_of_critical_points_are_roots single_critical_value exists_tendsto_roots_of_coeff_tendsto tendsto_eval_of_coeff_tendsto normalizedDerivative normalizedDerivative_monic normalizedDerivative_natDegree normalizedDerivative_eval_zero_iff exists_tendsto_criticalPoints_of_coeff_tendsto critical_value_bound_of_coeff_tendsto_variable monicFromCoefficients monicFromCoefficients_monic monicFromCoefficients_natDegree monicFromCoefficients_coeff_low monicFromCoefficients_coeff_high continuous_monicFromCoefficients_coeff monicFromCoefficients_eq_power_iff monicFromCoefficients_toFn scaledCoefficients monicFromCoefficients_scaled scaledCoefficients_critical_bound norm_le_inv_pow_of_scaled_norm_one deformationQuotient deformationRemainder deformation_division deformationRemainder_natDegree_lt universalMonic universalMonic_monic universalMonic_natDegree universalMonic_specialize universalNormalizedDerivative universalNormalizedDerivative_monic universalNormalizedDerivative_specialize polynomial_mod_C_mul universalTargetRemainder universalTargetRemainder_specialize analytic_targetRemainder_coeff exists_entire_picard_iterates picard_iterates_range picard_iterates_difference uniform_limit_of_geometric_differences exists_holomorphic_ode_of_bounds exists_holomorphic_ode holomorphic_ode_unique_on_closedBall holomorphic_ode_eventually_unique holomorphic_ode_unique exists_uniform_holomorphic_ode_radius_with_bounds exists_uniform_holomorphic_ode_radius holomorphic_ode_unique_at glue_holomorphic_ode extend_holomorphic_ode_ball exists_holomorphic_ode_on_ball_of_bound exists_holomorphic_ode_on_unitDisk_of_bound universalTargetQuotient universalTargetQuotient_specialize analytic_universal_eval analytic_targetQuotient_eval holomorphic_linear_ode_zero)
theorem analytic_targetQuotient_derivative_eval (n : ℕ) (hn : 0 < n) (G : ℂ[X]) :
    AnalyticOnNhd ℂ
      (fun x : (Fin n → ℂ) × ℂ =>
        (G.comp (monicFromCoefficients n x.1) /
          (monicFromCoefficients n x.1).derivative).derivative.eval x.2) Set.univ := by
  have H := analytic_universal_eval n (universalTargetQuotient n G).derivative
  simpa only [← derivative_map, universalTargetQuotient_specialize n hn G] using H
end EHP
end
section
open Polynomial
namespace EHP
export EHPExterior (IsCriticalPoint roots_derivative_add_dedup eq_pow_of_critical_points_are_roots single_critical_value exists_tendsto_roots_of_coeff_tendsto tendsto_eval_of_coeff_tendsto normalizedDerivative normalizedDerivative_monic normalizedDerivative_natDegree normalizedDerivative_eval_zero_iff exists_tendsto_criticalPoints_of_coeff_tendsto critical_value_bound_of_coeff_tendsto_variable monicFromCoefficients monicFromCoefficients_monic monicFromCoefficients_natDegree monicFromCoefficients_coeff_low monicFromCoefficients_coeff_high continuous_monicFromCoefficients_coeff monicFromCoefficients_eq_power_iff monicFromCoefficients_toFn scaledCoefficients monicFromCoefficients_scaled scaledCoefficients_critical_bound norm_le_inv_pow_of_scaled_norm_one deformationQuotient deformationRemainder deformation_division deformationRemainder_natDegree_lt universalMonic universalMonic_monic universalMonic_natDegree universalMonic_specialize universalNormalizedDerivative universalNormalizedDerivative_monic universalNormalizedDerivative_specialize polynomial_mod_C_mul universalTargetRemainder universalTargetRemainder_specialize analytic_targetRemainder_coeff exists_entire_picard_iterates picard_iterates_range picard_iterates_difference uniform_limit_of_geometric_differences exists_holomorphic_ode_of_bounds exists_holomorphic_ode holomorphic_ode_unique_on_closedBall holomorphic_ode_eventually_unique holomorphic_ode_unique exists_uniform_holomorphic_ode_radius_with_bounds exists_uniform_holomorphic_ode_radius holomorphic_ode_unique_at glue_holomorphic_ode extend_holomorphic_ode_ball exists_holomorphic_ode_on_ball_of_bound exists_holomorphic_ode_on_unitDisk_of_bound universalTargetQuotient universalTargetQuotient_specialize analytic_universal_eval analytic_targetQuotient_eval holomorphic_linear_ode_zero)
theorem polynomial_iterate_derivative_add (m : ℕ) (p q : ℂ[X]) :
    Polynomial.derivative^[m] (p + q) =
      Polynomial.derivative^[m] p + Polynomial.derivative^[m] q := by
  induction m with
  | zero => rfl
  | succ m ih => simp only [Function.iterate_succ_apply', ih, derivative_add]
theorem iterate_derivative_mul_eval_two (p q : ℂ[X]) (z : ℂ) (m : ℕ) (hm : 1 ≤ m)
    (hp : ∀ j < m - 1, (Polynomial.derivative^[j] p).eval z = 0) :
    (Polynomial.derivative^[m] (p * q)).eval z =
      (Polynomial.derivative^[m] p).eval z * q.eval z +
        (m : ℂ) * (Polynomial.derivative^[m - 1] p).eval z * q.derivative.eval z := by
  classical
  rw [iterate_derivative_mul]
  simp only [eval_finsetSum, eval_smul, eval_mul, nsmul_eq_mul, eval_natCast]
  have hs : ({0, 1} : Finset ℕ) ⊆ Finset.range (m + 1) := by
    intro j hj
    simp only [Finset.mem_insert, Finset.mem_singleton] at hj
    rcases hj with rfl | rfl <;> simp only [Finset.mem_range] <;> omega
  rw [← Finset.sum_subset hs]
  · simp [Function.iterate_zero_apply, Function.iterate_one, mul_assoc]
  · intro j hj hnot
    have hjm : j ≤ m := by simpa using hj
    have hj2 : 2 ≤ j := by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hnot
      omega
    rw [hp (m - j) (by omega)]
    simp
theorem iterate_derivative_sq_eval (p : ℂ[X]) (z : ℂ) (m : ℕ) (hm : 1 ≤ m)
    (hp : ∀ j, 1 ≤ j → j < m → (Polynomial.derivative^[j] p).eval z = 0) :
    (Polynomial.derivative^[m] (p ^ 2)).eval z =
      2 * p.eval z * (Polynomial.derivative^[m] p).eval z := by
  classical
  rw [pow_two, iterate_derivative_mul]
  simp only [eval_finsetSum, eval_smul, eval_mul, nsmul_eq_mul, eval_natCast]
  have hs : ({0, m} : Finset ℕ) ⊆ Finset.range (m + 1) := by
    intro j hj
    simp only [Finset.mem_insert, Finset.mem_singleton] at hj
    rcases hj with rfl | rfl <;> simp
  rw [← Finset.sum_subset hs]
  · simp only [Finset.sum_pair (by omega : (0 : ℕ) ≠ m), Nat.choose_zero_right,
      Nat.sub_zero, Function.iterate_zero_apply, Nat.cast_one, one_mul,
      Nat.choose_self, Nat.sub_self, eval_one]
    ring
  · intro j hj hnot
    have hjm : j ≤ m := by simpa using hj
    have hj0 : j ≠ 0 := by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hnot
      exact hnot.1
    have hjne : j ≠ m := by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hnot
      exact hnot.2
    rw [hp j (by omega) (by omega)]
    simp
theorem deformation_jet_algebra (p : ℂ[X]) (z : ℂ) (m : ℕ) (hm : 1 ≤ m)
    (hp : ∀ j, 1 ≤ j → j < m → (Polynomial.derivative^[j] p).eval z = 0) :
    (Polynomial.derivative^[m] (deformationRemainder p)).eval z +
        (Polynomial.derivative^[m + 1] p).eval z * (deformationQuotient p).eval z =
      (2 * p.eval z - (m : ℂ) * (deformationQuotient p).derivative.eval z) *
        (Polynomial.derivative^[m] p).eval z := by
  have H := congrArg (fun q : ℂ[X] => (Polynomial.derivative^[m] q).eval z)
    (deformation_division p)
  rw [polynomial_iterate_derivative_add, eval_add,
    iterate_derivative_sq_eval p z m hm hp,
    iterate_derivative_mul_eval_two p.derivative (deformationQuotient p) z m hm] at H
  · have he (j : ℕ) : Polynomial.derivative^[j] p.derivative =
        Polynomial.derivative^[j + 1] p := (Function.iterate_succ_apply _ j p).symm
    rw [he m, he (m - 1), Nat.sub_add_cancel hm] at H
    linear_combination -H
  · intro j hj
    have he : Polynomial.derivative^[j] p.derivative =
        Polynomial.derivative^[j + 1] p := (Function.iterate_succ_apply _ j p).symm
    rw [he]
    exact hp (j + 1) (by omega) (by omega)
end EHP
end
section
open Polynomial Filter
open scoped Topology
namespace EHP
export EHPExterior (IsCriticalPoint roots_derivative_add_dedup eq_pow_of_critical_points_are_roots single_critical_value exists_tendsto_roots_of_coeff_tendsto tendsto_eval_of_coeff_tendsto normalizedDerivative normalizedDerivative_monic normalizedDerivative_natDegree normalizedDerivative_eval_zero_iff exists_tendsto_criticalPoints_of_coeff_tendsto critical_value_bound_of_coeff_tendsto_variable monicFromCoefficients monicFromCoefficients_monic monicFromCoefficients_natDegree monicFromCoefficients_coeff_low monicFromCoefficients_coeff_high continuous_monicFromCoefficients_coeff monicFromCoefficients_eq_power_iff monicFromCoefficients_toFn scaledCoefficients monicFromCoefficients_scaled scaledCoefficients_critical_bound norm_le_inv_pow_of_scaled_norm_one deformationQuotient deformationRemainder deformation_division deformationRemainder_natDegree_lt universalMonic universalMonic_monic universalMonic_natDegree universalMonic_specialize universalNormalizedDerivative universalNormalizedDerivative_monic universalNormalizedDerivative_specialize polynomial_mod_C_mul universalTargetRemainder universalTargetRemainder_specialize analytic_targetRemainder_coeff exists_entire_picard_iterates picard_iterates_range picard_iterates_difference uniform_limit_of_geometric_differences exists_holomorphic_ode_of_bounds exists_holomorphic_ode holomorphic_ode_unique_on_closedBall holomorphic_ode_eventually_unique holomorphic_ode_unique exists_uniform_holomorphic_ode_radius_with_bounds exists_uniform_holomorphic_ode_radius holomorphic_ode_unique_at glue_holomorphic_ode extend_holomorphic_ode_ball exists_holomorphic_ode_on_ball_of_bound exists_holomorphic_ode_on_unitDisk_of_bound universalTargetQuotient universalTargetQuotient_specialize analytic_universal_eval analytic_targetQuotient_eval holomorphic_linear_ode_zero)
theorem polynomial_family_jet_hasDerivAt (F : ℂ → ℂ[X]) (R : ℂ[X])
    (φ : ℂ → ℂ) (φ' β : ℂ) (N m : ℕ)
    (hN : ∀ᶠ t in 𝓝 β, (F t).natDegree < N) (hR : R.natDegree < N)
    (hF : ∀ j, HasDerivAt (fun t => (F t).coeff j) (R.coeff j) β)
    (hφ : HasDerivAt φ φ' β) :
    HasDerivAt (fun t => (Polynomial.derivative^[m] (F t)).eval (φ t))
      ((Polynomial.derivative^[m] R).eval (φ β) +
        (Polynomial.derivative^[m + 1] (F β)).eval (φ β) * φ') β := by
  have hN' : ∀ᶠ t in 𝓝 β, (Polynomial.derivative^[m] (F t)).natDegree < N := by
    filter_upwards [hN] with t ht
    exact (natDegree_iterate_derivative (F t) m).trans_lt ((Nat.sub_le _ _).trans_lt ht)
  have hR' : (Polynomial.derivative^[m] R).natDegree < N :=
    (natDegree_iterate_derivative R m).trans_lt ((Nat.sub_le _ _).trans_lt hR)
  have hcoeff (j : ℕ) : HasDerivAt
      (fun t => (Polynomial.derivative^[m] (F t)).coeff j)
      ((Polynomial.derivative^[m] R).coeff j) β := by
    simpa only [coeff_iterate_derivative, nsmul_eq_mul] using!
      (hF (j + m)).const_mul ((j + m).descFactorial m : ℂ)
  have H := polynomial_family_eval_hasDerivAt (fun t => Polynomial.derivative^[m] (F t))
    (Polynomial.derivative^[m] R) φ φ' β N hN' hR' (fun j _ => hcoeff j) hφ
  simpa only [Function.iterate_succ_apply'] using H
theorem deformation_jet_hasDerivAt (n : ℕ) (hn : 2 ≤ n)
    (F : ℂ → ℂ[X]) (φ : ℂ → ℂ) (β : ℂ) (m : ℕ) (hm : 1 ≤ m)
    (hdegree : ∀ᶠ t in 𝓝 β, (F t).natDegree = n)
    (hF : ∀ j, HasDerivAt (fun t => (F t).coeff j)
      ((deformationRemainder (F β)).coeff j) β)
    (hφ : HasDerivAt φ ((deformationQuotient (F β)).eval (φ β)) β)
    (hlower : ∀ j, 1 ≤ j → j < m →
      (Polynomial.derivative^[j] (F β)).eval (φ β) = 0) :
    HasDerivAt (fun t => (Polynomial.derivative^[m] (F t)).eval (φ t))
      ((2 * (F β).eval (φ β) - (m : ℂ) * (deformationQuotient (F β)).derivative.eval (φ β)) *
        (Polynomial.derivative^[m] (F β)).eval (φ β)) β := by
  have hd : (F β).natDegree = n := hdegree.self_of_nhds
  have hR : (deformationRemainder (F β)).natDegree < n + 1 := by
    have H := deformationRemainder_natDegree_lt (F β) (by omega)
    omega
  have H := polynomial_family_jet_hasDerivAt F (deformationRemainder (F β)) φ _ β (n + 1) m
    (hdegree.mono (fun t ht => by omega)) hR hF hφ
  rwa [deformation_jet_algebra (F β) (φ β) m hm hlower] at H
theorem critical_jets_along_source_trajectory (n : ℕ) (hn : 2 ≤ n)
    (F : ℂ → ℂ[X]) (φ : ℂ → ℂ) (U : Set ℂ)
    (hU : IsOpen U) (hUc : IsPreconnected U) (h0 : 0 ∈ U)
    (hF : ∀ β ∈ U, (F β).Monic ∧ (F β).natDegree = n)
    (hder : ∀ j β, β ∈ U → HasDerivAt (fun t => (F t).coeff j)
      ((deformationRemainder (F β)).coeff j) β)
    (hφ : ∀ β ∈ U, HasDerivAt φ ((deformationQuotient (F β)).eval (φ β)) β)
    (M : ℕ) (hinit : ∀ j, 1 ≤ j → j ≤ M →
      (Polynomial.derivative^[j] (F 0)).eval (φ 0) = 0) :
    ∀ m, 1 ≤ m → m ≤ M → ∀ β ∈ U,
      (Polynomial.derivative^[m] (F β)).eval (φ β) = 0 := by
  let a : ℂ → Fin n → ℂ := fun β => Polynomial.toFn n (F β)
  have haeq (β : ℂ) (hβ : β ∈ U) : monicFromCoefficients n (a β) = F β :=
    monicFromCoefficients_toFn_of_degree (F β) n (hF β hβ).1 (hF β hβ).2
  have ha : AnalyticOnNhd ℂ a U := by
    apply AnalyticOnNhd.pi
    intro j
    exact (show DifferentiableOn ℂ (fun t => a t j) U from
      fun β hβ => (hder j β hβ).differentiableAt.differentiableWithinAt).analyticOnNhd hU
  have hφa : AnalyticOnNhd ℂ φ U :=
    (show DifferentiableOn ℂ φ U from
      fun β hβ => (hφ β hβ).differentiableAt.differentiableWithinAt).analyticOnNhd hU
  have heval : AnalyticOnNhd ℂ (fun β => (F β).eval (φ β)) U := by
    have H := (analytic_universal_eval n (universalMonic n)).comp (ha.prod hφa)
      (Set.mapsTo_univ _ _)
    simp only [universalMonic_specialize] at H
    apply AnalyticOnNhd.congr hU H
    intro β hβ
    change (monicFromCoefficients n (a β)).eval (φ β) = (F β).eval (φ β)
    rw [haeq β hβ]
  have hQ : AnalyticOnNhd ℂ
      (fun β => (deformationQuotient (F β)).derivative.eval (φ β)) U := by
    have H := (analytic_targetQuotient_derivative_eval n (by omega) (X ^ 2)).comp
      (ha.prod hφa) (Set.mapsTo_univ _ _)
    apply AnalyticOnNhd.congr hU H
    intro β hβ
    change ((X ^ 2).comp (monicFromCoefficients n (a β)) /
      (monicFromCoefficients n (a β)).derivative).derivative.eval (φ β) = _
    simp only [haeq β hβ, pow_comp, X_comp, deformationQuotient]
  intro m
  induction m using Nat.strong_induction_on with
  | h m ih =>
    intro hm hMm
    have hA : AnalyticAt ℂ
        (fun β => 2 * (F β).eval (φ β) -
          (m : ℂ) * (deformationQuotient (F β)).derivative.eval (φ β)) 0 :=
      ((analyticOnNhd_const.mul heval).sub (analyticOnNhd_const.mul hQ)) 0 h0
    apply holomorphic_linear_ode_zero _ _ U hU hUc h0 hA _ (hinit m hm hMm)
    intro β hβ
    exact deformation_jet_hasDerivAt n hn F φ β m hm
      (Filter.mem_of_superset (hU.mem_nhds hβ) (fun t ht => (hF t ht).2))
      (fun j => hder j β hβ) (hφ β hβ)
      (fun j hj hjm => ih j hjm hj (by omega) β hβ)
end EHP
end
section
open Polynomial
namespace EHP
export EHPExterior (IsCriticalPoint roots_derivative_add_dedup eq_pow_of_critical_points_are_roots single_critical_value exists_tendsto_roots_of_coeff_tendsto tendsto_eval_of_coeff_tendsto normalizedDerivative normalizedDerivative_monic normalizedDerivative_natDegree normalizedDerivative_eval_zero_iff exists_tendsto_criticalPoints_of_coeff_tendsto critical_value_bound_of_coeff_tendsto_variable monicFromCoefficients monicFromCoefficients_monic monicFromCoefficients_natDegree monicFromCoefficients_coeff_low monicFromCoefficients_coeff_high continuous_monicFromCoefficients_coeff monicFromCoefficients_eq_power_iff monicFromCoefficients_toFn scaledCoefficients monicFromCoefficients_scaled scaledCoefficients_critical_bound norm_le_inv_pow_of_scaled_norm_one deformationQuotient deformationRemainder deformation_division deformationRemainder_natDegree_lt universalMonic universalMonic_monic universalMonic_natDegree universalMonic_specialize universalNormalizedDerivative universalNormalizedDerivative_monic universalNormalizedDerivative_specialize polynomial_mod_C_mul universalTargetRemainder universalTargetRemainder_specialize analytic_targetRemainder_coeff exists_entire_picard_iterates picard_iterates_range picard_iterates_difference uniform_limit_of_geometric_differences exists_holomorphic_ode_of_bounds exists_holomorphic_ode holomorphic_ode_unique_on_closedBall holomorphic_ode_eventually_unique holomorphic_ode_unique exists_uniform_holomorphic_ode_radius_with_bounds exists_uniform_holomorphic_ode_radius holomorphic_ode_unique_at glue_holomorphic_ode extend_holomorphic_ode_ball exists_holomorphic_ode_on_ball_of_bound exists_holomorphic_ode_on_unitDisk_of_bound universalTargetQuotient universalTargetQuotient_specialize analytic_universal_eval analytic_targetQuotient_eval holomorphic_linear_ode_zero)
theorem critical_multiplicity_along_source_trajectory (n : ℕ) (hn : 2 ≤ n)
    (F : ℂ → ℂ[X]) (φ : ℂ → ℂ) (U : Set ℂ)
    (hU : IsOpen U) (hUc : IsPreconnected U) (h0 : 0 ∈ U)
    (hF : ∀ β ∈ U, (F β).Monic ∧ (F β).natDegree = n)
    (hder : ∀ j β, β ∈ U → HasDerivAt (fun t => (F t).coeff j)
      ((deformationRemainder (F β)).coeff j) β)
    (hφ : ∀ β ∈ U, HasDerivAt φ ((deformationQuotient (F β)).eval (φ β)) β) :
    ∀ β ∈ U, (F 0).derivative.rootMultiplicity (φ 0) ≤
      (F β).derivative.rootMultiplicity (φ β) := by
  let M := (F 0).derivative.rootMultiplicity (φ 0)
  have hinit (j : ℕ) (hj : 1 ≤ j) (hjM : j ≤ M) :
      (Polynomial.derivative^[j] (F 0)).eval (φ 0) = 0 := by
    have H := isRoot_iterate_derivative_of_lt_rootMultiplicity
      (p := (F 0).derivative) (t := φ 0) (n := j - 1) (by dsimp [M] at hjM; omega)
    change (Polynomial.derivative^[j - 1] (F 0).derivative).eval (φ 0) = 0 at H
    rw [← Function.iterate_succ_apply, Nat.succ_eq_add_one, Nat.sub_add_cancel hj] at H
    exact H
  have H := critical_jets_along_source_trajectory n hn F φ U hU hUc h0 hF hder hφ M hinit
  intro β hβ
  by_cases hM : M = 0
  · change M ≤ _
    simp only [hM, Nat.zero_le]
  · have hneq : (F β).derivative ≠ 0 := derivative_ne_zero.mpr (by
      rw [(hF β hβ).2]
      omega)
    have Hmult := lt_rootMultiplicity_of_isRoot_iterate_derivative
      (p := (F β).derivative) (t := φ β) (n := M - 1) hneq (fun j hj => by
        change (Polynomial.derivative^[j] (F β).derivative).eval (φ β) = 0
        rw [← Function.iterate_succ_apply]
        exact H (j + 1) (by omega) (by omega) β hβ)
    change M ≤ _
    omega
end EHP
end
section
open Polynomial Metric Filter
open scoped Topology
namespace EHP
export EHPExterior (IsCriticalPoint roots_derivative_add_dedup eq_pow_of_critical_points_are_roots single_critical_value exists_tendsto_roots_of_coeff_tendsto tendsto_eval_of_coeff_tendsto normalizedDerivative normalizedDerivative_monic normalizedDerivative_natDegree normalizedDerivative_eval_zero_iff exists_tendsto_criticalPoints_of_coeff_tendsto critical_value_bound_of_coeff_tendsto_variable monicFromCoefficients monicFromCoefficients_monic monicFromCoefficients_natDegree monicFromCoefficients_coeff_low monicFromCoefficients_coeff_high continuous_monicFromCoefficients_coeff monicFromCoefficients_eq_power_iff monicFromCoefficients_toFn scaledCoefficients monicFromCoefficients_scaled scaledCoefficients_critical_bound norm_le_inv_pow_of_scaled_norm_one deformationQuotient deformationRemainder deformation_division deformationRemainder_natDegree_lt universalMonic universalMonic_monic universalMonic_natDegree universalMonic_specialize universalNormalizedDerivative universalNormalizedDerivative_monic universalNormalizedDerivative_specialize polynomial_mod_C_mul universalTargetRemainder universalTargetRemainder_specialize analytic_targetRemainder_coeff exists_entire_picard_iterates picard_iterates_range picard_iterates_difference uniform_limit_of_geometric_differences exists_holomorphic_ode_of_bounds exists_holomorphic_ode holomorphic_ode_unique_on_closedBall holomorphic_ode_eventually_unique holomorphic_ode_unique exists_uniform_holomorphic_ode_radius_with_bounds exists_uniform_holomorphic_ode_radius holomorphic_ode_unique_at glue_holomorphic_ode extend_holomorphic_ode_ball exists_holomorphic_ode_on_ball_of_bound exists_holomorphic_ode_on_unitDisk_of_bound universalTargetQuotient universalTargetQuotient_specialize analytic_universal_eval analytic_targetQuotient_eval holomorphic_linear_ode_zero)
theorem roots_map_of_multiplicity_bounds (p q : ℂ[X]) (f : ℂ → ℂ)
    (hd : p.natDegree = q.natDegree)
    (hinj : Set.InjOn f {z | z ∈ p.roots})
    (hm : ∀ z ∈ p.roots, p.rootMultiplicity z ≤ q.rootMultiplicity (f z)) :
    p.roots.map f = q.roots := by
  classical
  apply Multiset.eq_of_le_of_card_le
  · apply Multiset.le_iff_count.mpr
    intro w
    by_cases hw : w ∈ p.roots.map f
    · obtain ⟨z, hz, rfl⟩ := Multiset.mem_map.mp hw
      rw [Multiset.count_map_eq_count f p.roots hinj z hz, count_roots, count_roots]
      exact hm z hz
    · simp only [Multiset.count_eq_zero_of_notMem hw, Nat.zero_le]
  · rw [Multiset.card_map, ← (IsAlgClosed.splits p).natDegree_eq_card_roots,
      ← (IsAlgClosed.splits q).natDegree_eq_card_roots, hd]
theorem finite_trajectories_eventually_injective (S : Finset ℂ) (φ : ℂ → ℂ → ℂ)
    (hinit : ∀ z ∈ S, φ z 0 = z) (hcont : ∀ z ∈ S, ContinuousAt (φ z) 0) :
    ∀ᶠ β in 𝓝 (0 : ℂ), Set.InjOn (fun z => φ z β) (S : Set ℂ) := by
  classical
  have H : ∀ᶠ β in 𝓝 (0 : ℂ), ∀ z ∈ S, ∀ w ∈ S, φ z β = φ w β → z = w := by
    apply (eventually_all_finset S).mpr
    intro z hz
    apply (eventually_all_finset S).mpr
    intro w hw
    by_cases hzw : z = w
    · exact Eventually.of_forall (fun _ _ => hzw)
    · have Hne := ((hcont z hz).ne_iff_eventually_ne (hcont w hw)).mp
        (by simpa only [hinit z hz, hinit w hw] using hzw)
      filter_upwards [Hne] with β hβ
      exact fun h => False.elim (hβ h)
  exact H
theorem exists_local_mobius_critical_values (n : ℕ) (hn : 2 ≤ n) (p : ℂ[X])
    (hp : p.Monic) (hd : p.natDegree = n) (hc : IsCentered p) :
    ∃ r > (0 : ℝ), ∃ F : ℂ → ℂ[X], F 0 = p ∧
      (∀ β ∈ ball (0 : ℂ) r, (F β).Monic ∧ (F β).natDegree = n ∧ IsCentered (F β)) ∧
      (∀ j β, β ∈ ball (0 : ℂ) r → HasDerivAt (fun t => (F t).coeff j)
        ((deformationRemainder (F β)).coeff j) β) ∧
      ∀ᶠ β in 𝓝 (0 : ℂ),
        (F β).derivative.roots.map (F β).eval =
          p.derivative.roots.map (fun z => mobius β (p.eval z)) := by
  classical
  obtain ⟨r, hr, F, hF0, hF, hder, hsource⟩ := exists_local_mobius_lift n hn p hp hd hc
  choose ρ hρ hρr φ hφ0 hφ hcomp using hsource
  let S := p.derivative.roots.toFinset
  have hcont (z : ℂ) : ContinuousAt (φ z) 0 := (hφ z 0 (mem_ball_self (hρ z))).continuousAt
  have hinj := finite_trajectories_eventually_injective S φ
    (fun z _ => hφ0 z) (fun z _ => hcont z)
  have hballs : ∀ᶠ β in 𝓝 (0 : ℂ), ∀ z ∈ S, β ∈ ball (0 : ℂ) (ρ z) :=
    (eventually_all_finset S).mpr (fun z _ => ball_mem_nhds (0 : ℂ) (hρ z))
  refine ⟨r, hr, F, hF0, hF, hder, ?_⟩
  filter_upwards [hinj, hballs, ball_mem_nhds (0 : ℂ) hr] with β hinjβ hballsβ hβ
  have hm (z : ℂ) (hz : z ∈ p.derivative.roots) :
      p.derivative.rootMultiplicity z ≤ (F β).derivative.rootMultiplicity (φ z β) := by
    have H := critical_multiplicity_along_source_trajectory n hn F (φ z)
      (ball (0 : ℂ) (ρ z)) isOpen_ball (convex_ball (0 : ℂ) (ρ z)).isPreconnected
      (mem_ball_self (hρ z))
      (fun t ht => ⟨(hF t (ball_subset_ball (hρr z) ht)).1,
        (hF t (ball_subset_ball (hρr z) ht)).2.1⟩)
      (fun j t ht => hder j t (ball_subset_ball (hρr z) ht)) (hφ z)
      β (hballsβ z (by simpa [S] using hz))
    simpa only [hF0, hφ0 z] using H
  have hmap := roots_map_of_multiplicity_bounds p.derivative (F β).derivative
    (fun z => φ z β) (by rw [natDegree_derivative, natDegree_derivative, hd, (hF β hβ).2.1])
    (fun x hx y hy hxy => hinjβ (by simpa [S] using hx) (by simpa [S] using hy) hxy) hm
  rw [← hmap, Multiset.map_map]
  apply Multiset.map_congr rfl
  intro z hz
  exact hcomp z β (hballsβ z (by simpa [S] using hz))
end EHP
end
section
open Polynomial Metric Filter
open scoped Topology
namespace EHP
export EHPExterior (IsCriticalPoint roots_derivative_add_dedup eq_pow_of_critical_points_are_roots single_critical_value exists_tendsto_roots_of_coeff_tendsto tendsto_eval_of_coeff_tendsto normalizedDerivative normalizedDerivative_monic normalizedDerivative_natDegree normalizedDerivative_eval_zero_iff exists_tendsto_criticalPoints_of_coeff_tendsto critical_value_bound_of_coeff_tendsto_variable monicFromCoefficients monicFromCoefficients_monic monicFromCoefficients_natDegree monicFromCoefficients_coeff_low monicFromCoefficients_coeff_high continuous_monicFromCoefficients_coeff monicFromCoefficients_eq_power_iff monicFromCoefficients_toFn scaledCoefficients monicFromCoefficients_scaled scaledCoefficients_critical_bound norm_le_inv_pow_of_scaled_norm_one deformationQuotient deformationRemainder deformation_division deformationRemainder_natDegree_lt universalMonic universalMonic_monic universalMonic_natDegree universalMonic_specialize universalNormalizedDerivative universalNormalizedDerivative_monic universalNormalizedDerivative_specialize polynomial_mod_C_mul universalTargetRemainder universalTargetRemainder_specialize analytic_targetRemainder_coeff exists_entire_picard_iterates picard_iterates_range picard_iterates_difference uniform_limit_of_geometric_differences exists_holomorphic_ode_of_bounds exists_holomorphic_ode holomorphic_ode_unique_on_closedBall holomorphic_ode_eventually_unique holomorphic_ode_unique exists_uniform_holomorphic_ode_radius_with_bounds exists_uniform_holomorphic_ode_radius holomorphic_ode_unique_at glue_holomorphic_ode extend_holomorphic_ode_ball exists_holomorphic_ode_on_ball_of_bound exists_holomorphic_ode_on_unitDisk_of_bound universalTargetQuotient universalTargetQuotient_specialize analytic_universal_eval analytic_targetQuotient_eval holomorphic_linear_ode_zero)
theorem analytic_multiset_product (s : Multiset ℂ) (f : ℂ → ℂ → ℂ) (U : Set ℂ)
    (hf : ∀ z ∈ s, AnalyticOnNhd ℂ (f z) U) :
    AnalyticOnNhd ℂ (fun β => (s.map (fun z => f z β)).prod) U := by
  induction s using Multiset.induction_on with
  | empty => simpa only [Multiset.map_zero, Multiset.prod_zero] using
      (analyticOnNhd_const : AnalyticOnNhd ℂ (fun _ : ℂ => (1 : ℂ)) U)
  | @cons z s ih =>
    have hz := hf z (Multiset.mem_cons_self _ _)
    have hs := ih (fun w hw => hf w (Multiset.mem_cons_of_mem hw))
    simpa only [Multiset.map_cons, Multiset.prod_cons] using! hz.mul hs
theorem mobius_flow_local_critical_values (n : ℕ) (hn : 2 ≤ n)
    (F : ℂ → ℂ[X]) (U : Set ℂ) (hU : IsOpen U) (h0 : 0 ∈ U)
    (hF : ∀ β ∈ U, (F β).Monic ∧ (F β).natDegree = n)
    (hcenter : IsCentered (F 0))
    (hder : ∀ j β, β ∈ U → HasDerivAt (fun t => (F t).coeff j)
      ((deformationRemainder (F β)).coeff j) β) :
    ∀ᶠ β in 𝓝 (0 : ℂ), (F β).derivative.roots.map (F β).eval =
      (F 0).derivative.roots.map (fun z => mobius β ((F 0).eval z)) := by
  obtain ⟨r, hr, H, hH0, hH, hdH, hcv⟩ := exists_local_mobius_critical_values n hn
    (F 0) (hF 0 h0).1 (hF 0 h0).2 hcenter
  obtain ⟨ε, hε, hεU⟩ := Metric.mem_nhds_iff.mp (hU.mem_nhds h0)
  let ρ : ℝ := min r ε
  have hρ : 0 < ρ := lt_min hr hε
  have hsubr : ball (0 : ℂ) ρ ⊆ ball 0 r := ball_subset_ball (min_le_left _ _)
  have hsubU : ball (0 : ℂ) ρ ⊆ U := (ball_subset_ball (min_le_right _ _)).trans hεU
  have heq := polynomial_flows_unique n (by omega) (X ^ 2) F H
    (ball (0 : ℂ) ρ) isOpen_ball (convex_ball (0 : ℂ) ρ).isPreconnected (mem_ball_self hρ)
    (fun β hβ => hF β (hsubU hβ))
    (fun β hβ => ⟨(hH β (hsubr hβ)).1, (hH β (hsubr hβ)).2.1⟩)
    (fun j β hβ => by
      simpa only [targetRemainder, pow_comp, X_comp, deformationRemainder]
        using (hder j β (hsubU hβ)))
    (fun j β hβ => by
      simpa only [targetRemainder, pow_comp, X_comp, deformationRemainder]
        using (hdH j β (hsubr hβ))) hH0.symm
  filter_upwards [hcv, ball_mem_nhds (0 : ℂ) hρ] with β hcvβ hβ
  rw [heq hβ]
  exact hcvβ
theorem mobius_flow_critical_resultant (n : ℕ) (hn : 2 ≤ n)
    (F : ℂ → ℂ[X]) (U : Set ℂ) (hU : IsOpen U) (hUc : IsPreconnected U) (h0 : 0 ∈ U)
    (hF : ∀ β ∈ U, (F β).Monic ∧ (F β).natDegree = n)
    (hcenter : IsCentered (F 0))
    (hder : ∀ j β, β ∈ U → HasDerivAt (fun t => (F t).coeff j)
      ((deformationRemainder (F β)).coeff j) β)
    (hpole : ∀ β ∈ U, ∀ z ∈ (F 0).derivative.roots, 1 - β * (F 0).eval z ≠ 0)
    (w : ℂ) :
    ∀ β ∈ U, criticalResultant n (F β) w =
      ((F 0).derivative.roots.map (fun z => mobius β ((F 0).eval z) - w)).prod := by
  let a : ℂ → Fin n → ℂ := fun β => Polynomial.toFn n (F β)
  have haeq (β : ℂ) (hβ : β ∈ U) : monicFromCoefficients n (a β) = F β :=
    monicFromCoefficients_toFn_of_degree (F β) n (hF β hβ).1 (hF β hβ).2
  have ha : AnalyticOnNhd ℂ a U := by
    apply AnalyticOnNhd.pi
    intro j
    exact (show DifferentiableOn ℂ (fun t => a t j) U from
      fun β hβ => (hder j β hβ).differentiableAt.differentiableWithinAt).analyticOnNhd hU
  have hl : AnalyticOnNhd ℂ (fun β => criticalResultant n (F β) w) U := by
    have H := (analytic_criticalResultant n w).comp ha (Set.mapsTo_univ _ _)
    apply AnalyticOnNhd.congr hU H
    intro β hβ
    change criticalResultant n (monicFromCoefficients n (a β)) w = _
    rw [haeq β hβ]
  have hr : AnalyticOnNhd ℂ
      (fun β => ((F 0).derivative.roots.map (fun z => mobius β ((F 0).eval z) - w)).prod) U := by
    apply analytic_multiset_product
    intro z hz
    apply AnalyticOnNhd.sub _ analyticOnNhd_const
    exact (show DifferentiableOn ℂ (fun β => mobius β ((F 0).eval z)) U from
      fun β hβ => (mobius_parameter_hasDerivAt (hpole β hβ z hz)).differentiableAt.differentiableWithinAt
      ).analyticOnNhd hU
  apply hl.eqOn_of_preconnected_of_eventuallyEq hr hUc h0
  have hcv := mobius_flow_local_critical_values n hn F U hU h0 hF hcenter hder
  filter_upwards [hcv, hU.mem_nhds h0] with β hcvβ hβ
  rw [criticalResultant_eq_product n (by omega) (F β) (hF β hβ).1 (hF β hβ).2]
  have H := congrArg (fun s : Multiset ℂ => (s.map (fun v => v - w)).prod) hcvβ
  simpa only [Multiset.map_map, Function.comp_apply] using H
theorem critical_value_of_mobius_flow (n : ℕ) (hn : 2 ≤ n)
    (F : ℂ → ℂ[X]) (U : Set ℂ) (hU : IsOpen U) (hUc : IsPreconnected U) (h0 : 0 ∈ U)
    (hF : ∀ β ∈ U, (F β).Monic ∧ (F β).natDegree = n)
    (hcenter : IsCentered (F 0))
    (hder : ∀ j β, β ∈ U → HasDerivAt (fun t => (F t).coeff j)
      ((deformationRemainder (F β)).coeff j) β)
    (hpole : ∀ β ∈ U, ∀ z ∈ (F 0).derivative.roots, 1 - β * (F 0).eval z ≠ 0)
    (β : ℂ) (hβ : β ∈ U) (ζ : ℂ) (hζ : IsCriticalPoint (F β) ζ) :
    ∃ z, IsCriticalPoint (F 0) z ∧ (F β).eval ζ = mobius β ((F 0).eval z) := by
  have H := mobius_flow_critical_resultant n hn F U hU hUc h0 hF hcenter hder hpole
    ((F β).eval ζ) β hβ
  rw [criticalResultant_eq_zero_of_critical n hn (F β) (hF β hβ).1 (hF β hβ).2 ζ hζ] at H
  obtain ⟨z, hz, he⟩ := Multiset.mem_map.mp (Multiset.prod_eq_zero_iff.mp H.symm)
  refine ⟨z, (mem_roots (derivative_ne_zero.mpr (by rw [(hF 0 h0).2]; omega))).mp hz, ?_⟩
  exact (sub_eq_zero.mp he).symm
end EHP
end
section
open Polynomial Metric
namespace EHP
export EHPExterior (IsCriticalPoint roots_derivative_add_dedup eq_pow_of_critical_points_are_roots single_critical_value exists_tendsto_roots_of_coeff_tendsto tendsto_eval_of_coeff_tendsto normalizedDerivative normalizedDerivative_monic normalizedDerivative_natDegree normalizedDerivative_eval_zero_iff exists_tendsto_criticalPoints_of_coeff_tendsto critical_value_bound_of_coeff_tendsto_variable monicFromCoefficients monicFromCoefficients_monic monicFromCoefficients_natDegree monicFromCoefficients_coeff_low monicFromCoefficients_coeff_high continuous_monicFromCoefficients_coeff monicFromCoefficients_eq_power_iff monicFromCoefficients_toFn scaledCoefficients monicFromCoefficients_scaled scaledCoefficients_critical_bound norm_le_inv_pow_of_scaled_norm_one deformationQuotient deformationRemainder deformation_division deformationRemainder_natDegree_lt universalMonic universalMonic_monic universalMonic_natDegree universalMonic_specialize universalNormalizedDerivative universalNormalizedDerivative_monic universalNormalizedDerivative_specialize polynomial_mod_C_mul universalTargetRemainder universalTargetRemainder_specialize analytic_targetRemainder_coeff exists_entire_picard_iterates picard_iterates_range picard_iterates_difference uniform_limit_of_geometric_differences exists_holomorphic_ode_of_bounds exists_holomorphic_ode holomorphic_ode_unique_on_closedBall holomorphic_ode_eventually_unique holomorphic_ode_unique exists_uniform_holomorphic_ode_radius_with_bounds exists_uniform_holomorphic_ode_radius holomorphic_ode_unique_at glue_holomorphic_ode extend_holomorphic_ode_ball exists_holomorphic_ode_on_ball_of_bound exists_holomorphic_ode_on_unitDisk_of_bound universalTargetQuotient universalTargetQuotient_specialize analytic_universal_eval analytic_targetQuotient_eval holomorphic_linear_ode_zero)
theorem mobius_denominator_norm_lower (β v : ℂ) (r : ℝ)
    (hβ : ‖β‖ ≤ r) (hv : ‖v‖ ≤ 1) :
    1 - r ≤ ‖1 - β * v‖ := by
  have H : ‖β * v‖ ≤ r := by
    rw [norm_mul]
    exact (mul_le_mul_of_nonneg_left hv (norm_nonneg β)).trans (by simpa using hβ)
  have H' := norm_sub_norm_le (1 : ℂ) (β * v)
  simp only [norm_one] at H'
  linarith
theorem mobius_norm_bound (β v : ℂ) (r : ℝ) (hr : r < 1)
    (hβ : ‖β‖ ≤ r) (hv : ‖v‖ ≤ 1) :
    ‖mobius β v‖ ≤ 1 / (1 - r) := by
  have hd := mobius_denominator_norm_lower β v r hβ hv
  have hp : 0 < 1 - r := by linarith
  have hdp : 0 < ‖1 - β * v‖ := hp.trans_le hd
  simp only [mobius, norm_div]
  exact div_le_div₀ zero_le_one hv hp hd
theorem mobius_flow_critical_value_bound (n : ℕ) (hn : 2 ≤ n)
    (F : ℂ → ℂ[X]) (U : Set ℂ) (hU : IsOpen U) (hUc : IsPreconnected U) (h0 : 0 ∈ U)
    (hF : ∀ β ∈ U, (F β).Monic ∧ (F β).natDegree = n)
    (hcenter : IsCentered (F 0))
    (hder : ∀ j β, β ∈ U → HasDerivAt (fun t => (F t).coeff j)
      ((deformationRemainder (F β)).coeff j) β)
    (hinit : ∀ ζ, IsCriticalPoint (F 0) ζ → ‖(F 0).eval ζ‖ ≤ 1)
    (r : ℝ) (hr : r < 1) (hUr : U ⊆ closedBall (0 : ℂ) r) :
    ∀ β ∈ U, ∀ ζ, IsCriticalPoint (F β) ζ → ‖(F β).eval ζ‖ ≤ 1 / (1 - r) := by
  have hpole (β : ℂ) (hβ : β ∈ U) (z : ℂ) (hz : z ∈ (F 0).derivative.roots) :
      1 - β * (F 0).eval z ≠ 0 := by
    have hcv := hinit z ((mem_roots (derivative_ne_zero.mpr
      (by rw [(hF 0 h0).2]; omega))).mp hz)
    have H := mobius_denominator_norm_lower β ((F 0).eval z) r
      (by simpa using hUr hβ) hcv
    exact norm_pos_iff.mp (lt_of_lt_of_le (by linarith : 0 < 1 - r) H)
  intro β hβ ζ hζ
  obtain ⟨z, hz, he⟩ := critical_value_of_mobius_flow n hn F U hU hUc h0 hF
    hcenter hder hpole β hβ ζ hζ
  rw [he]
  exact mobius_norm_bound β ((F 0).eval z) r hr (by simpa using hUr hβ) (hinit z hz)
theorem exists_mobius_flow_coefficient_bound (n : ℕ) (hn : 2 ≤ n)
    (r : ℝ) (hr : r < 1) :
    ∃ B : ℝ, ∀ (F : ℂ → ℂ[X]) (U : Set ℂ),
      IsOpen U → IsPreconnected U → 0 ∈ U →
      (∀ β ∈ U, (F β).Monic ∧ (F β).natDegree = n ∧ IsCentered (F β)) →
      (∀ j β, β ∈ U → HasDerivAt (fun t => (F t).coeff j)
        ((deformationRemainder (F β)).coeff j) β) →
      (∀ ζ, IsCriticalPoint (F 0) ζ → ‖(F 0).eval ζ‖ ≤ 1) →
      U ⊆ closedBall (0 : ℂ) r → ∀ β ∈ U, ‖Polynomial.toFn n (F β)‖ ≤ B := by
  obtain ⟨B, hB⟩ := exists_norm_bound_of_critical_values n hn (1 / (1 - r))
  refine ⟨B, ?_⟩
  intro F U hU hUc h0 hF hder hinit hUr β hβ
  apply hB
  have heq := monicFromCoefficients_toFn_of_degree (F β) n (hF β hβ).1 (hF β hβ).2.1
  change IsCentered (monicFromCoefficients n (Polynomial.toFn n (F β))) ∧ _
  rw [heq]
  exact ⟨(hF β hβ).2.2, mobius_flow_critical_value_bound n hn F U hU hUc h0
    (fun t ht => ⟨(hF t ht).1, (hF t ht).2.1⟩) (hF 0 h0).2.2 hder hinit r hr hUr β hβ⟩
end EHP
end
section
open Polynomial Metric Set
namespace EHP
export EHPExterior (IsCriticalPoint roots_derivative_add_dedup eq_pow_of_critical_points_are_roots single_critical_value exists_tendsto_roots_of_coeff_tendsto tendsto_eval_of_coeff_tendsto normalizedDerivative normalizedDerivative_monic normalizedDerivative_natDegree normalizedDerivative_eval_zero_iff exists_tendsto_criticalPoints_of_coeff_tendsto critical_value_bound_of_coeff_tendsto_variable monicFromCoefficients monicFromCoefficients_monic monicFromCoefficients_natDegree monicFromCoefficients_coeff_low monicFromCoefficients_coeff_high continuous_monicFromCoefficients_coeff monicFromCoefficients_eq_power_iff monicFromCoefficients_toFn scaledCoefficients monicFromCoefficients_scaled scaledCoefficients_critical_bound norm_le_inv_pow_of_scaled_norm_one deformationQuotient deformationRemainder deformation_division deformationRemainder_natDegree_lt universalMonic universalMonic_monic universalMonic_natDegree universalMonic_specialize universalNormalizedDerivative universalNormalizedDerivative_monic universalNormalizedDerivative_specialize polynomial_mod_C_mul universalTargetRemainder universalTargetRemainder_specialize analytic_targetRemainder_coeff exists_entire_picard_iterates picard_iterates_range picard_iterates_difference uniform_limit_of_geometric_differences exists_holomorphic_ode_of_bounds exists_holomorphic_ode holomorphic_ode_unique_on_closedBall holomorphic_ode_eventually_unique holomorphic_ode_unique exists_uniform_holomorphic_ode_radius_with_bounds exists_uniform_holomorphic_ode_radius holomorphic_ode_unique_at glue_holomorphic_ode extend_holomorphic_ode_ball exists_holomorphic_ode_on_ball_of_bound exists_holomorphic_ode_on_unitDisk_of_bound universalTargetQuotient universalTargetQuotient_specialize analytic_universal_eval analytic_targetQuotient_eval holomorphic_linear_ode_zero)
theorem exists_global_mobius_polynomial_flow (n : ℕ) (hn : 2 ≤ n) (p : ℂ[X])
    (hp : p.Monic) (hd : p.natDegree = n) (hc : IsCentered p)
    (hcv : ∀ ζ, IsCriticalPoint p ζ → ‖p.eval ζ‖ ≤ 1) :
    ∃ F : ℂ → ℂ[X], F 0 = p ∧
      (∀ β ∈ ball (0 : ℂ) 1, (F β).Monic ∧ (F β).natDegree = n ∧ IsCentered (F β)) ∧
      (∀ j β, β ∈ ball (0 : ℂ) 1 → HasDerivAt (fun t => (F t).coeff j)
        ((deformationRemainder (F β)).coeff j) β) := by
  let a₀ : Fin n → ℂ := Polynomial.toFn n p
  have ha₀ : monicFromCoefficients n a₀ = p :=
    monicFromCoefficients_toFn_of_degree p n hp hd
  have hex := exists_holomorphic_ode_on_unitDisk_of_bound (targetVectorField n (X ^ 2))
    (analytic_targetVectorField n (by omega) (X ^ 2)) a₀
  obtain ⟨a, ha0, ha⟩ := hex (by
    intro R hR hR1
    obtain ⟨B, hB⟩ := exists_mobius_flow_coefficient_bound n hn R hR1
    refine ⟨B, ?_⟩
    intro r hr hrR f hf0 hf
    let F : ℂ → ℂ[X] := fun β => monicFromCoefficients n (f β)
    have hinit : F 0 = p := by simp only [F, hf0, ha₀]
    obtain ⟨hcen, hder⟩ := coefficient_trajectory_properties n hn (X ^ 2) f
      (ball (0 : ℂ) r) isOpen_ball (convex_ball (0 : ℂ) r).isPreconnected (mem_ball_self hr)
      (by simpa only [hf0, ha₀]) hf
    have hF (β : ℂ) (hβ : β ∈ ball (0 : ℂ) r) :
        (F β).Monic ∧ (F β).natDegree = n ∧ IsCentered (F β) :=
      ⟨monicFromCoefficients_monic n _, monicFromCoefficients_natDegree n _, hcen β hβ⟩
    have hder' : ∀ j β, β ∈ ball (0 : ℂ) r → HasDerivAt (fun t => (F t).coeff j)
        ((deformationRemainder (F β)).coeff j) β := by
      simpa only [F, targetRemainder, pow_comp, X_comp, deformationRemainder] using hder
    have H := hB F (ball (0 : ℂ) r) isOpen_ball (convex_ball (0 : ℂ) r).isPreconnected
      (mem_ball_self hr) hF hder' (by simpa only [hinit])
      ((ball_subset_ball hrR).trans ball_subset_closedBall)
    simpa only [F, toFn_monicFromCoefficients] using H)
  obtain ⟨hcenter, hder⟩ := coefficient_trajectory_properties n hn (X ^ 2) a
    (ball (0 : ℂ) 1) isOpen_ball (convex_ball (0 : ℂ) 1).isPreconnected
    (mem_ball_self zero_lt_one) (by simpa only [ha0, ha₀]) ha
  refine ⟨fun β => monicFromCoefficients n (a β), ?_, ?_, ?_⟩
  · simpa only [ha0] using ha₀
  · intro β hβ
    exact ⟨monicFromCoefficients_monic n _, monicFromCoefficients_natDegree n _, hcenter β hβ⟩
  · simpa only [targetRemainder, pow_comp, X_comp, deformationRemainder] using hder
end EHP
end

end
section
open Polynomial Metric Set
namespace EHP
export EHPExterior (IsCriticalPoint roots_derivative_add_dedup eq_pow_of_critical_points_are_roots single_critical_value exists_tendsto_roots_of_coeff_tendsto tendsto_eval_of_coeff_tendsto normalizedDerivative normalizedDerivative_monic normalizedDerivative_natDegree normalizedDerivative_eval_zero_iff exists_tendsto_criticalPoints_of_coeff_tendsto critical_value_bound_of_coeff_tendsto_variable monicFromCoefficients monicFromCoefficients_monic monicFromCoefficients_natDegree monicFromCoefficients_coeff_low monicFromCoefficients_coeff_high continuous_monicFromCoefficients_coeff monicFromCoefficients_eq_power_iff monicFromCoefficients_toFn scaledCoefficients monicFromCoefficients_scaled scaledCoefficients_critical_bound norm_le_inv_pow_of_scaled_norm_one deformationQuotient deformationRemainder deformation_division deformationRemainder_natDegree_lt universalMonic universalMonic_monic universalMonic_natDegree universalMonic_specialize universalNormalizedDerivative universalNormalizedDerivative_monic universalNormalizedDerivative_specialize polynomial_mod_C_mul universalTargetRemainder universalTargetRemainder_specialize analytic_targetRemainder_coeff exists_entire_picard_iterates picard_iterates_range picard_iterates_difference uniform_limit_of_geometric_differences exists_holomorphic_ode_of_bounds exists_holomorphic_ode holomorphic_ode_unique_on_closedBall holomorphic_ode_eventually_unique holomorphic_ode_unique exists_uniform_holomorphic_ode_radius_with_bounds exists_uniform_holomorphic_ode_radius holomorphic_ode_unique_at glue_holomorphic_ode extend_holomorphic_ode_ball exists_holomorphic_ode_on_ball_of_bound exists_holomorphic_ode_on_unitDisk_of_bound universalTargetQuotient universalTargetQuotient_specialize analytic_universal_eval analytic_targetQuotient_eval holomorphic_linear_ode_zero)

end EHP
end

open Polynomial Complex Filter Metric Set
open scoped Topology BigOperators
noncomputable section
namespace Jet114
theorem continuousAt_eventuallyEq_of_punctured (f g : ℂ → ℂ)
    (hf : ContinuousAt f 0) (hg : ContinuousAt g 0)
    (he : f =ᶠ[𝓝[≠] (0 : ℂ)] g) : f =ᶠ[𝓝 (0 : ℂ)] g := by
  have h0 : f 0 = g 0 := tendsto_nhds_unique
    (hf.tendsto.mono_left nhdsWithin_le_nhds)
    ((hg.tendsto.mono_left nhdsWithin_le_nhds).congr' he.symm)
  change ∀ᶠ t in 𝓝[≠] (0 : ℂ), f t = g t at he
  rw [eventually_nhdsWithin_iff] at he
  filter_upwards [he] with t ht
  by_cases ht0 : t = 0
  · simpa only [ht0] using h0
  · exact ht (by simpa using ht0)

theorem iteratedDeriv_id_mul_deriv_zero (n : ℕ)
    (f : ℂ → ℂ) (hf : AnalyticAt ℂ f 0) :
    iteratedDeriv n (fun t : ℂ => t * deriv f t) 0 =
      (n : ℂ) * iteratedDeriv n f 0 := by
  by_cases hn : n = 0
  · subst n; simp
  rw [iteratedDeriv_fun_mul (by fun_prop) hf.deriv.contDiffAt]
  rw [Finset.sum_eq_single 1]
  · simp only [iteratedDeriv_fun_id_zero, ite_true, mul_one, Nat.choose_one_right]
    rw [← iteratedDeriv_succ', Nat.sub_add_cancel (by omega : 1 ≤ n)]
  · intro i hi hi1
    simp only [iteratedDeriv_fun_id_zero, if_neg hi1, mul_zero, zero_mul]
  · intro hnot
    exact False.elim (hnot (Finset.mem_range.mpr (by omega)))

def analyticTaylorSeries (f : ℂ → ℂ) : PowerSeries ℂ :=
  PowerSeries.mk fun n => iteratedDeriv n f 0 / (n.factorial : ℂ)

@[simp] theorem analyticTaylorSeries_coeff (f : ℂ → ℂ) (n : ℕ) :
    PowerSeries.coeff n (analyticTaylorSeries f) = iteratedDeriv n f 0 / (n.factorial : ℂ) :=
  PowerSeries.coeff_mk n _

@[simp] theorem analyticTaylorSeries_coeff_zero (f : ℂ → ℂ) :
    PowerSeries.coeff 0 (analyticTaylorSeries f) = f 0 := by simp

theorem analyticTaylorSeries_congr (f g : ℂ → ℂ) (he : f =ᶠ[𝓝 (0 : ℂ)] g) :
    analyticTaylorSeries f = analyticTaylorSeries g := by
  ext n
  simp only [analyticTaylorSeries_coeff, he.iteratedDeriv_eq n]

@[simp] theorem analyticTaylorSeries_const (c : ℂ) :
    analyticTaylorSeries (fun _ => c) = PowerSeries.C c := by
  ext n
  by_cases hn : n = 0
  · subst n; simp
  · simp [analyticTaylorSeries_coeff, iteratedDeriv_const, hn, PowerSeries.coeff_C]

@[simp] theorem analyticTaylorSeries_id :
    analyticTaylorSeries (fun t : ℂ => t) = PowerSeries.X := by
  ext n
  simp only [analyticTaylorSeries_coeff, iteratedDeriv_fun_id_zero, PowerSeries.coeff_X]
  by_cases hn : n = 1
  · subst n; norm_num
  · simp [hn]

theorem analyticTaylorSeries_add (f g : ℂ → ℂ) (hf : AnalyticAt ℂ f 0) (hg : AnalyticAt ℂ g 0) :
    analyticTaylorSeries (fun t => f t + g t) = analyticTaylorSeries f + analyticTaylorSeries g := by
  ext n
  simp only [analyticTaylorSeries_coeff, map_add,
    iteratedDeriv_fun_add hf.contDiffAt hg.contDiffAt, add_div]

theorem analyticTaylorSeries_sub (f g : ℂ → ℂ) (hf : AnalyticAt ℂ f 0) (hg : AnalyticAt ℂ g 0) :
    analyticTaylorSeries (fun t => f t - g t) = analyticTaylorSeries f - analyticTaylorSeries g := by
  ext n
  simp only [analyticTaylorSeries_coeff, map_sub,
    iteratedDeriv_fun_sub hf.contDiffAt hg.contDiffAt, sub_div]

theorem analyticTaylorSeries_mul (f g : ℂ → ℂ) (hf : AnalyticAt ℂ f 0) (hg : AnalyticAt ℂ g 0) :
    analyticTaylorSeries (fun t => f t * g t) = analyticTaylorSeries f * analyticTaylorSeries g := by
  ext n
  rw [analyticTaylorSeries_coeff, iteratedDeriv_fun_mul hf.contDiffAt hg.contDiffAt,
    Finset.sum_div, PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  apply Finset.sum_congr rfl
  intro i hi
  simp only [analyticTaylorSeries_coeff]
  rw [Nat.cast_choose ℂ (by have := Finset.mem_range.mp hi; omega)]
  have hn0 : (n.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  field_simp [hn0]

theorem analyticTaylorSeries_pow (f : ℂ → ℂ) (hf : AnalyticAt ℂ f 0) (k : ℕ) :
    analyticTaylorSeries (fun t => f t ^ k) = analyticTaylorSeries f ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    simp only [pow_succ]
    have hk : AnalyticAt ℂ (fun t => f t ^ k) 0 := hf.pow k
    rw [analyticTaylorSeries_mul (fun t => f t ^ k) f hk hf, ih]

theorem analyticTaylorSeries_sum {ι : Type*} (s : Finset ι) (f : ι → ℂ → ℂ)
    (hf : ∀ i ∈ s, AnalyticAt ℂ (f i) 0) :
    analyticTaylorSeries (fun t => ∑ i ∈ s, f i t) = ∑ i ∈ s, analyticTaylorSeries (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    have hsum : AnalyticAt ℂ (fun t => ∑ j ∈ s, f j t) 0 := by
      convert Finset.analyticAt_sum s (fun j hj => hf j (Finset.mem_insert_of_mem hj)) using 1
      ext t; simp
    rw [analyticTaylorSeries_add _ _ (hf i (Finset.mem_insert_self _ _)) hsum]
    rw [ih (fun j hj => hf j (Finset.mem_insert_of_mem hj))]

theorem series_eq (n : ℕ) (q : ℂ[X]) (hd : q.natDegree = n)
  (r : ℝ) (hr : 0 < r) (φ g : ℂ → ℂ)
  (hφ : DifferentiableOn ℂ φ (ball 0 r)) (hφ0 : φ 0 = 1)
  (hrel : ∀ u ∈ ball 0 r, u ≠ 0 → u^n*q.eval (φ u/u) = 1)
  (hg : DifferentiableOn ℂ g (ball 0 r)) (hg0 : g 0 = 1)
  (hsq : ∀ u ∈ ball 0 r, g u^2 = φ u - u*deriv φ u) :
  let S := analyticTaylorSeries φ
  let G := analyticTaylorSeries g
  PowerSeries.coeff 0 S = 1 ∧ PowerSeries.coeff 0 G = 1 ∧
  (∑ j ∈ Finset.range (n+1), PowerSeries.C (q.coeff j) * (PowerSeries.X^(n-j)*S^j)) = 1 ∧
  (∀ k, PowerSeries.coeff k (G^2) = (1-(k:ℂ))*PowerSeries.coeff k S) := by
  dsimp only
  have h0 : (0:ℂ) ∈ ball 0 r := mem_ball_self hr
  have ha := hφ.analyticOnNhd isOpen_ball 0 h0
  have hb := hg.analyticOnNhd isOpen_ball 0 h0
  let f : ℕ → ℂ → ℂ := fun j u => q.coeff j * (u^(n-j)*φ u^j)
  have hf : ∀ j ∈ Finset.range (n+1), AnalyticAt ℂ (f j) 0 := by
    intro j hj
    exact analyticAt_const.mul ((analyticAt_id.pow _).mul (ha.pow _))
  have he : (fun u => ∑ j ∈ Finset.range (n+1), f j u) =ᶠ[𝓝 (0:ℂ)] fun _ => 1 := by
    apply continuousAt_eventuallyEq_of_punctured
    · have hsum : AnalyticAt ℂ (fun u => ∑ j ∈ Finset.range (n+1), f j u) 0 := by
        convert Finset.analyticAt_sum _ hf using 1
        ext t; simp
      exact hsum.continuousAt
    · exact continuousAt_const
    filter_upwards [mem_nhdsWithin_of_mem_nhds (isOpen_ball.mem_nhds h0), self_mem_nhdsWithin] with u hu hu0
    have h := hrel u hu (by simpa using hu0)
    rw [Polynomial.eval_eq_sum_range, hd, Finset.mul_sum] at h
    rw [← h]
    apply Finset.sum_congr rfl
    intro j hj
    have hj' : j ≤ n := by simpa using Finset.mem_range.mp hj
    dsimp [f]
    rw [div_pow]
    have hp : u^n = u^(n-j)*u^j := by rw [← pow_add, Nat.sub_add_cancel hj']
    rw [hp]
    field_simp [show u ≠ 0 by simpa using hu0]
  refine ⟨by simp [hφ0], by simp [hg0], ?_, ?_⟩
  · have hh := analyticTaylorSeries_congr _ _ he
    rw [analyticTaylorSeries_sum _ f hf, analyticTaylorSeries_const] at hh
    rw [map_one] at hh
    convert hh using 1
    apply Finset.sum_congr rfl
    intro j hj
    dsimp [f]
    symm
    have hpow : AnalyticAt ℂ (fun u : ℂ => u^(n-j)*φ u^j) 0 := (analyticAt_id.pow _).mul (ha.pow _)
    rw [analyticTaylorSeries_mul _ _ analyticAt_const hpow,
      analyticTaylorSeries_const, analyticTaylorSeries_mul _ _ (show AnalyticAt ℂ (fun u : ℂ => u^(n-j)) 0 from analyticAt_id.pow _) (show AnalyticAt ℂ (fun u => φ u^j) 0 from ha.pow _),
      analyticTaylorSeries_pow (fun u : ℂ => u) analyticAt_id, analyticTaylorSeries_id, analyticTaylorSeries_pow _ ha]
  · intro k
    have heq : (fun u => g u^2) =ᶠ[𝓝 (0:ℂ)] (fun u => φ u-u*deriv φ u) :=
      Filter.mem_of_superset (isOpen_ball.mem_nhds h0) hsq
    have hc := congrArg (PowerSeries.coeff k) (analyticTaylorSeries_congr _ _ heq)
    rw [analyticTaylorSeries_pow _ hb, analyticTaylorSeries_sub _ _ ha (show AnalyticAt ℂ (fun u : ℂ => u * deriv φ u) 0 from analyticAt_id.mul ha.deriv),
      map_sub, analyticTaylorSeries_coeff, analyticTaylorSeries_coeff, iteratedDeriv_id_mul_deriv_zero k φ ha] at hc
    rw [hc, analyticTaylorSeries_coeff]
    ring
noncomputable def Apoly (n : ℕ) (a : ℕ → ℂ) : ℂ :=
  if n = 5 then 2*(a 0)/5 - (a 2)*(a 3)/10
  else if n = 6 then 5*(a 0)/12 - 13*(a 2)*(a 4)/144 - 7*(a 3)^2/144 + 197*(a 4)^3/10368
  else 3*(a 0)/7 - 4*(a 2)*(a 5)/49 - 9*(a 3)*(a 4)/98 + 3*(a 4)*(a 5)^2/56

/-- Directional derivative of `Apoly n` at `a` in the direction `s`. -/
noncomputable def dApoly (n : ℕ) (a s : ℕ → ℂ) : ℂ :=
  if n = 5 then -(a 2)*(s 3)/10 - (a 3)*(s 2)/10 + 2*(s 0)/5
  else if n = 6 then -13*(a 2)*(s 4)/144 - 7*(a 3)*(s 3)/72 + 197*(a 4)^2*(s 4)/3456 -
    13*(a 4)*(s 2)/144 + 5*(s 0)/12
  else -4*(a 2)*(s 5)/49 - 9*(a 3)*(s 4)/98 + 3*(a 4)*(a 5)*(s 5)/28 - 9*(a 4)*(s 3)/98 +
    3*(a 5)^2*(s 4)/56 - 4*(a 5)*(s 2)/49 + 3*(s 0)/7

theorem jets5 (a : ℕ → ℂ) (S G : PowerSeries ℂ)
    (hS0 : PowerSeries.coeff 0 S = 1) (hG0 : PowerSeries.coeff 0 G = 1)
    (ha : a 4 = 0) (htop : a 5 = 1)
    (he : (∑ j ∈ Finset.range (5+1), PowerSeries.C (a j) * (PowerSeries.X^(5-j)*S^j)) = 1)
    (hg : ∀ k, PowerSeries.coeff k (G^2) = (1-(k:ℂ))*PowerSeries.coeff k S) :
    PowerSeries.coeff 5 G = Apoly 5 a := by
  have hp0 (j : ℕ) : PowerSeries.coeff 0 (S^j) = 1 := by
    induction j with
    | zero => simp
    | succ j ih => rw [pow_succ, PowerSeries.coeff_mul]; simp [ih, hS0]
  have hp2_1 : PowerSeries.coeff 1 (S^2) = 2*(PowerSeries.coeff 1 S) := by
    rw [show S^2 = S^1*S by rw [← pow_succ], PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    norm_num [Finset.sum_range_succ, hp0, hS0, pow_one] <;> ring
  have hp3_1 : PowerSeries.coeff 1 (S^3) = 3*(PowerSeries.coeff 1 S) := by
    rw [show S^3 = S^2*S by rw [← pow_succ], PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    norm_num [Finset.sum_range_succ, hp0, hS0, hp2_1] <;> ring
  have hp4_1 : PowerSeries.coeff 1 (S^4) = 4*(PowerSeries.coeff 1 S) := by
    rw [show S^4 = S^3*S by rw [← pow_succ], PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    norm_num [Finset.sum_range_succ, hp0, hS0, hp3_1] <;> ring
  have hp5_1 : PowerSeries.coeff 1 (S^5) = 5*(PowerSeries.coeff 1 S) := by
    rw [show S^5 = S^4*S by rw [← pow_succ], PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    norm_num [Finset.sum_range_succ, hp0, hS0, hp4_1] <;> ring
  have hs1 : PowerSeries.coeff 1 S = 0 := by
    have h := congrArg (PowerSeries.coeff 1) he
    simp only [map_sum] at h
    simp only [Finset.sum_range_succ] at h
    simp only [map_add, PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow_mul'] at h
    norm_num [hS0, hp0, ha, htop, pow_one, PowerSeries.coeff_one, hp5_1] at h
    first | exact h | linear_combination h / 5
  have hg1 : PowerSeries.coeff 1 G = 0 := by
    have h := hg 1
    rw [pow_two, PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk] at h
    norm_num [Finset.sum_range_succ, hG0, hs1] at h
    first | exact h | linear_combination h / 2
  have hp2_2 : PowerSeries.coeff 2 (S^2) = 2*(PowerSeries.coeff 2 S) := by
    rw [show S^2 = S^1*S by rw [← pow_succ], PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    norm_num [Finset.sum_range_succ, hp0, hS0, hs1, pow_one] <;> ring
  have hp3_2 : PowerSeries.coeff 2 (S^3) = 3*(PowerSeries.coeff 2 S) := by
    rw [show S^3 = S^2*S by rw [← pow_succ], PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    norm_num [Finset.sum_range_succ, hp0, hS0, hs1, hp2_1, hp2_2] <;> ring
  have hp4_2 : PowerSeries.coeff 2 (S^4) = 4*(PowerSeries.coeff 2 S) := by
    rw [show S^4 = S^3*S by rw [← pow_succ], PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    norm_num [Finset.sum_range_succ, hp0, hS0, hs1, hp3_1, hp3_2] <;> ring
  have hp5_2 : PowerSeries.coeff 2 (S^5) = 5*(PowerSeries.coeff 2 S) := by
    rw [show S^5 = S^4*S by rw [← pow_succ], PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    norm_num [Finset.sum_range_succ, hp0, hS0, hs1, hp4_1, hp4_2] <;> ring
  have hs2 : PowerSeries.coeff 2 S = -(a 3)/5 := by
    have h := congrArg (PowerSeries.coeff 2) he
    simp only [map_sum] at h
    simp only [Finset.sum_range_succ] at h
    simp only [map_add, PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow_mul'] at h
    norm_num [hS0, hp0, ha, htop, pow_one, PowerSeries.coeff_one, hs1, hp4_1, hp5_2] at h
    first | exact h | linear_combination h / 5
  have hg2 : PowerSeries.coeff 2 G = (a 3)/10 := by
    have h := hg 2
    rw [pow_two, PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk] at h
    norm_num [Finset.sum_range_succ, hG0, hs2, hg1] at h
    first | exact h | linear_combination h / 2
  have hp2_3 : PowerSeries.coeff 3 (S^2) = 2*(PowerSeries.coeff 3 S) := by
    rw [show S^2 = S^1*S by rw [← pow_succ], PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    norm_num [Finset.sum_range_succ, hp0, hS0, hs1, hs2, pow_one] <;> ring
  have hp3_3 : PowerSeries.coeff 3 (S^3) = 3*(PowerSeries.coeff 3 S) := by
    rw [show S^3 = S^2*S by rw [← pow_succ], PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    norm_num [Finset.sum_range_succ, hp0, hS0, hs1, hs2, hp2_1, hp2_2, hp2_3] <;> ring
  have hp4_3 : PowerSeries.coeff 3 (S^4) = 4*(PowerSeries.coeff 3 S) := by
    rw [show S^4 = S^3*S by rw [← pow_succ], PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    norm_num [Finset.sum_range_succ, hp0, hS0, hs1, hs2, hp3_1, hp3_2, hp3_3] <;> ring
  have hp5_3 : PowerSeries.coeff 3 (S^5) = 5*(PowerSeries.coeff 3 S) := by
    rw [show S^5 = S^4*S by rw [← pow_succ], PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    norm_num [Finset.sum_range_succ, hp0, hS0, hs1, hs2, hp4_1, hp4_2, hp4_3] <;> ring
  have hs3 : PowerSeries.coeff 3 S = -(a 2)/5 := by
    have h := congrArg (PowerSeries.coeff 3) he
    simp only [map_sum] at h
    simp only [Finset.sum_range_succ] at h
    simp only [map_add, PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow_mul'] at h
    norm_num [hS0, hp0, ha, htop, pow_one, PowerSeries.coeff_one, hs1, hs2, hp3_1, hp4_2, hp5_3] at h
    first | exact h | linear_combination h / 5
  have hg3 : PowerSeries.coeff 3 G = (a 2)/5 := by
    have h := hg 3
    rw [pow_two, PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk] at h
    norm_num [Finset.sum_range_succ, hG0, hs3, hg1, hg2] at h
    first | exact h | linear_combination h / 2
  have hp2_4 : PowerSeries.coeff 4 (S^2) = (a 3)^2/25 + 2*(PowerSeries.coeff 4 S) := by
    rw [show S^2 = S^1*S by rw [← pow_succ], PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    norm_num [Finset.sum_range_succ, hp0, hS0, hs1, hs2, hs3, pow_one] <;> ring
  have hp3_4 : PowerSeries.coeff 4 (S^3) = 3*(a 3)^2/25 + 3*(PowerSeries.coeff 4 S) := by
    rw [show S^3 = S^2*S by rw [← pow_succ], PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    norm_num [Finset.sum_range_succ, hp0, hS0, hs1, hs2, hs3, hp2_1, hp2_2, hp2_3, hp2_4] <;> ring
  have hp4_4 : PowerSeries.coeff 4 (S^4) = 6*(a 3)^2/25 + 4*(PowerSeries.coeff 4 S) := by
    rw [show S^4 = S^3*S by rw [← pow_succ], PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    norm_num [Finset.sum_range_succ, hp0, hS0, hs1, hs2, hs3, hp3_1, hp3_2, hp3_3, hp3_4] <;> ring
  have hp5_4 : PowerSeries.coeff 4 (S^5) = 2*(a 3)^2/5 + 5*(PowerSeries.coeff 4 S) := by
    rw [show S^5 = S^4*S by rw [← pow_succ], PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    norm_num [Finset.sum_range_succ, hp0, hS0, hs1, hs2, hs3, hp4_1, hp4_2, hp4_3, hp4_4] <;> ring
  have hs4 : PowerSeries.coeff 4 S = -(a 1)/5 + (a 3)^2/25 := by
    have h := congrArg (PowerSeries.coeff 4) he
    simp only [map_sum] at h
    simp only [Finset.sum_range_succ] at h
    simp only [map_add, PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow_mul'] at h
    norm_num [hS0, hp0, ha, htop, pow_one, PowerSeries.coeff_one, hs1, hs2, hs3, hp2_1, hp3_2, hp4_3, hp5_4] at h
    first | exact h | linear_combination h / 5
  have hg4 : PowerSeries.coeff 4 G = 3*(a 1)/10 - 13*(a 3)^2/200 := by
    have h := hg 4
    rw [pow_two, PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk] at h
    norm_num [Finset.sum_range_succ, hG0, hs4, hg1, hg2, hg3] at h
    first | exact h | linear_combination h / 2
  have hp2_5 : PowerSeries.coeff 5 (S^2) = 2*(a 2)*(a 3)/25 + 2*(PowerSeries.coeff 5 S) := by
    rw [show S^2 = S^1*S by rw [← pow_succ], PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    norm_num [Finset.sum_range_succ, hp0, hS0, hs1, hs2, hs3, hs4, pow_one] <;> ring
  have hp3_5 : PowerSeries.coeff 5 (S^3) = 6*(a 2)*(a 3)/25 + 3*(PowerSeries.coeff 5 S) := by
    rw [show S^3 = S^2*S by rw [← pow_succ], PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    norm_num [Finset.sum_range_succ, hp0, hS0, hs1, hs2, hs3, hs4, hp2_1, hp2_2, hp2_3, hp2_4, hp2_5] <;> ring
  have hp4_5 : PowerSeries.coeff 5 (S^4) = 12*(a 2)*(a 3)/25 + 4*(PowerSeries.coeff 5 S) := by
    rw [show S^4 = S^3*S by rw [← pow_succ], PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    norm_num [Finset.sum_range_succ, hp0, hS0, hs1, hs2, hs3, hs4, hp3_1, hp3_2, hp3_3, hp3_4, hp3_5] <;> ring
  have hp5_5 : PowerSeries.coeff 5 (S^5) = 4*(a 2)*(a 3)/5 + 5*(PowerSeries.coeff 5 S) := by
    rw [show S^5 = S^4*S by rw [← pow_succ], PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    norm_num [Finset.sum_range_succ, hp0, hS0, hs1, hs2, hs3, hs4, hp4_1, hp4_2, hp4_3, hp4_4, hp4_5] <;> ring
  have hs5 : PowerSeries.coeff 5 S = -(a 0)/5 + (a 2)*(a 3)/25 := by
    have h := congrArg (PowerSeries.coeff 5) he
    simp only [map_sum] at h
    simp only [Finset.sum_range_succ] at h
    simp only [map_add, PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow_mul'] at h
    norm_num [hS0, hp0, ha, htop, pow_one, PowerSeries.coeff_one, hs1, hs2, hs3, hs4, hp2_2, hp3_3, hp4_4, hp5_5] at h
    first | exact h | linear_combination h / 5
  have hg5 : PowerSeries.coeff 5 G = 2*(a 0)/5 - (a 2)*(a 3)/10 := by
    have h := hg 5
    rw [pow_two, PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk] at h
    norm_num [Finset.sum_range_succ, hG0, hs5, hg1, hg2, hg3, hg4] at h
    first | exact h | linear_combination h / 2
  rw [hg5]
  simp [Apoly] <;> ring
theorem jets6 (a : ℕ → ℂ) (S G : PowerSeries ℂ)
    (hS0 : PowerSeries.coeff 0 S = 1) (hG0 : PowerSeries.coeff 0 G = 1)
    (ha : a 5 = 0) (htop : a 6 = 1)
    (he : (∑ j ∈ Finset.range (6+1), PowerSeries.C (a j) * (PowerSeries.X^(6-j)*S^j)) = 1)
    (hg : ∀ k, PowerSeries.coeff k (G^2) = (1-(k:ℂ))*PowerSeries.coeff k S) :
    PowerSeries.coeff 6 G = Apoly 6 a := by
  have hp0 (j : ℕ) : PowerSeries.coeff 0 (S^j) = 1 := by
    induction j with
    | zero => simp
    | succ j ih => rw [pow_succ, PowerSeries.coeff_mul]; simp [ih, hS0]
  have hp2_1 : PowerSeries.coeff 1 (S^2) = 2*(PowerSeries.coeff 1 S) := by
    rw [show S^2 = S^1*S by rw [← pow_succ], PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    norm_num [Finset.sum_range_succ, hp0, hS0, pow_one] <;> ring
  have hp3_1 : PowerSeries.coeff 1 (S^3) = 3*(PowerSeries.coeff 1 S) := by
    rw [show S^3 = S^2*S by rw [← pow_succ], PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    norm_num [Finset.sum_range_succ, hp0, hS0, hp2_1] <;> ring
  have hp4_1 : PowerSeries.coeff 1 (S^4) = 4*(PowerSeries.coeff 1 S) := by
    rw [show S^4 = S^3*S by rw [← pow_succ], PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    norm_num [Finset.sum_range_succ, hp0, hS0, hp3_1] <;> ring
  have hp5_1 : PowerSeries.coeff 1 (S^5) = 5*(PowerSeries.coeff 1 S) := by
    rw [show S^5 = S^4*S by rw [← pow_succ], PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    norm_num [Finset.sum_range_succ, hp0, hS0, hp4_1] <;> ring
  have hp6_1 : PowerSeries.coeff 1 (S^6) = 6*(PowerSeries.coeff 1 S) := by
    rw [show S^6 = S^5*S by rw [← pow_succ], PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    norm_num [Finset.sum_range_succ, hp0, hS0, hp5_1] <;> ring
  have hs1 : PowerSeries.coeff 1 S = 0 := by
    have h := congrArg (PowerSeries.coeff 1) he
    simp only [map_sum] at h
    simp only [Finset.sum_range_succ] at h
    simp only [map_add, PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow_mul'] at h
    norm_num [hS0, hp0, ha, htop, pow_one, PowerSeries.coeff_one, hp6_1] at h
    first | exact h | linear_combination h / 6
  have hg1 : PowerSeries.coeff 1 G = 0 := by
    have h := hg 1
    rw [pow_two, PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk] at h
    norm_num [Finset.sum_range_succ, hG0, hs1] at h
    first | exact h | linear_combination h / 2
  have hp2_2 : PowerSeries.coeff 2 (S^2) = 2*(PowerSeries.coeff 2 S) := by
    rw [show S^2 = S^1*S by rw [← pow_succ], PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    norm_num [Finset.sum_range_succ, hp0, hS0, hs1, pow_one] <;> ring
  have hp3_2 : PowerSeries.coeff 2 (S^3) = 3*(PowerSeries.coeff 2 S) := by
    rw [show S^3 = S^2*S by rw [← pow_succ], PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    norm_num [Finset.sum_range_succ, hp0, hS0, hs1, hp2_1, hp2_2] <;> ring
  have hp4_2 : PowerSeries.coeff 2 (S^4) = 4*(PowerSeries.coeff 2 S) := by
    rw [show S^4 = S^3*S by rw [← pow_succ], PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    norm_num [Finset.sum_range_succ, hp0, hS0, hs1, hp3_1, hp3_2] <;> ring
  have hp5_2 : PowerSeries.coeff 2 (S^5) = 5*(PowerSeries.coeff 2 S) := by
    rw [show S^5 = S^4*S by rw [← pow_succ], PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    norm_num [Finset.sum_range_succ, hp0, hS0, hs1, hp4_1, hp4_2] <;> ring
  have hp6_2 : PowerSeries.coeff 2 (S^6) = 6*(PowerSeries.coeff 2 S) := by
    rw [show S^6 = S^5*S by rw [← pow_succ], PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    norm_num [Finset.sum_range_succ, hp0, hS0, hs1, hp5_1, hp5_2] <;> ring
  have hs2 : PowerSeries.coeff 2 S = -(a 4)/6 := by
    have h := congrArg (PowerSeries.coeff 2) he
    simp only [map_sum] at h
    simp only [Finset.sum_range_succ] at h
    simp only [map_add, PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow_mul'] at h
    norm_num [hS0, hp0, ha, htop, pow_one, PowerSeries.coeff_one, hs1, hp5_1, hp6_2] at h
    first | exact h | linear_combination h / 6
  have hg2 : PowerSeries.coeff 2 G = (a 4)/12 := by
    have h := hg 2
    rw [pow_two, PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk] at h
    norm_num [Finset.sum_range_succ, hG0, hs2, hg1] at h
    first | exact h | linear_combination h / 2
  have hp2_3 : PowerSeries.coeff 3 (S^2) = 2*(PowerSeries.coeff 3 S) := by
    rw [show S^2 = S^1*S by rw [← pow_succ], PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    norm_num [Finset.sum_range_succ, hp0, hS0, hs1, hs2, pow_one] <;> ring
  have hp3_3 : PowerSeries.coeff 3 (S^3) = 3*(PowerSeries.coeff 3 S) := by
    rw [show S^3 = S^2*S by rw [← pow_succ], PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    norm_num [Finset.sum_range_succ, hp0, hS0, hs1, hs2, hp2_1, hp2_2, hp2_3] <;> ring
  have hp4_3 : PowerSeries.coeff 3 (S^4) = 4*(PowerSeries.coeff 3 S) := by
    rw [show S^4 = S^3*S by rw [← pow_succ], PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    norm_num [Finset.sum_range_succ, hp0, hS0, hs1, hs2, hp3_1, hp3_2, hp3_3] <;> ring
  have hp5_3 : PowerSeries.coeff 3 (S^5) = 5*(PowerSeries.coeff 3 S) := by
    rw [show S^5 = S^4*S by rw [← pow_succ], PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    norm_num [Finset.sum_range_succ, hp0, hS0, hs1, hs2, hp4_1, hp4_2, hp4_3] <;> ring
  have hp6_3 : PowerSeries.coeff 3 (S^6) = 6*(PowerSeries.coeff 3 S) := by
    rw [show S^6 = S^5*S by rw [← pow_succ], PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    norm_num [Finset.sum_range_succ, hp0, hS0, hs1, hs2, hp5_1, hp5_2, hp5_3] <;> ring
  have hs3 : PowerSeries.coeff 3 S = -(a 3)/6 := by
    have h := congrArg (PowerSeries.coeff 3) he
    simp only [map_sum] at h
    simp only [Finset.sum_range_succ] at h
    simp only [map_add, PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow_mul'] at h
    norm_num [hS0, hp0, ha, htop, pow_one, PowerSeries.coeff_one, hs1, hs2, hp4_1, hp5_2, hp6_3] at h
    first | exact h | linear_combination h / 6
  have hg3 : PowerSeries.coeff 3 G = (a 3)/6 := by
    have h := hg 3
    rw [pow_two, PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk] at h
    norm_num [Finset.sum_range_succ, hG0, hs3, hg1, hg2] at h
    first | exact h | linear_combination h / 2
  have hp2_4 : PowerSeries.coeff 4 (S^2) = (a 4)^2/36 + 2*(PowerSeries.coeff 4 S) := by
    rw [show S^2 = S^1*S by rw [← pow_succ], PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    norm_num [Finset.sum_range_succ, hp0, hS0, hs1, hs2, hs3, pow_one] <;> ring
  have hp3_4 : PowerSeries.coeff 4 (S^3) = (a 4)^2/12 + 3*(PowerSeries.coeff 4 S) := by
    rw [show S^3 = S^2*S by rw [← pow_succ], PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    norm_num [Finset.sum_range_succ, hp0, hS0, hs1, hs2, hs3, hp2_1, hp2_2, hp2_3, hp2_4] <;> ring
  have hp4_4 : PowerSeries.coeff 4 (S^4) = (a 4)^2/6 + 4*(PowerSeries.coeff 4 S) := by
    rw [show S^4 = S^3*S by rw [← pow_succ], PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    norm_num [Finset.sum_range_succ, hp0, hS0, hs1, hs2, hs3, hp3_1, hp3_2, hp3_3, hp3_4] <;> ring
  have hp5_4 : PowerSeries.coeff 4 (S^5) = 5*(a 4)^2/18 + 5*(PowerSeries.coeff 4 S) := by
    rw [show S^5 = S^4*S by rw [← pow_succ], PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    norm_num [Finset.sum_range_succ, hp0, hS0, hs1, hs2, hs3, hp4_1, hp4_2, hp4_3, hp4_4] <;> ring
  have hp6_4 : PowerSeries.coeff 4 (S^6) = 5*(a 4)^2/12 + 6*(PowerSeries.coeff 4 S) := by
    rw [show S^6 = S^5*S by rw [← pow_succ], PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    norm_num [Finset.sum_range_succ, hp0, hS0, hs1, hs2, hs3, hp5_1, hp5_2, hp5_3, hp5_4] <;> ring
  have hs4 : PowerSeries.coeff 4 S = -(a 2)/6 + (a 4)^2/24 := by
    have h := congrArg (PowerSeries.coeff 4) he
    simp only [map_sum] at h
    simp only [Finset.sum_range_succ] at h
    simp only [map_add, PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow_mul'] at h
    norm_num [hS0, hp0, ha, htop, pow_one, PowerSeries.coeff_one, hs1, hs2, hs3, hp3_1, hp4_2, hp5_3, hp6_4] at h
    first | exact h | linear_combination h / 6
  have hg4 : PowerSeries.coeff 4 G = (a 2)/4 - 19*(a 4)^2/288 := by
    have h := hg 4
    rw [pow_two, PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk] at h
    norm_num [Finset.sum_range_succ, hG0, hs4, hg1, hg2, hg3] at h
    first | exact h | linear_combination h / 2
  have hp2_5 : PowerSeries.coeff 5 (S^2) = (a 3)*(a 4)/18 + 2*(PowerSeries.coeff 5 S) := by
    rw [show S^2 = S^1*S by rw [← pow_succ], PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    norm_num [Finset.sum_range_succ, hp0, hS0, hs1, hs2, hs3, hs4, pow_one] <;> ring
  have hp3_5 : PowerSeries.coeff 5 (S^3) = (a 3)*(a 4)/6 + 3*(PowerSeries.coeff 5 S) := by
    rw [show S^3 = S^2*S by rw [← pow_succ], PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    norm_num [Finset.sum_range_succ, hp0, hS0, hs1, hs2, hs3, hs4, hp2_1, hp2_2, hp2_3, hp2_4, hp2_5] <;> ring
  have hp4_5 : PowerSeries.coeff 5 (S^4) = (a 3)*(a 4)/3 + 4*(PowerSeries.coeff 5 S) := by
    rw [show S^4 = S^3*S by rw [← pow_succ], PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    norm_num [Finset.sum_range_succ, hp0, hS0, hs1, hs2, hs3, hs4, hp3_1, hp3_2, hp3_3, hp3_4, hp3_5] <;> ring
  have hp5_5 : PowerSeries.coeff 5 (S^5) = 5*(a 3)*(a 4)/9 + 5*(PowerSeries.coeff 5 S) := by
    rw [show S^5 = S^4*S by rw [← pow_succ], PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    norm_num [Finset.sum_range_succ, hp0, hS0, hs1, hs2, hs3, hs4, hp4_1, hp4_2, hp4_3, hp4_4, hp4_5] <;> ring
  have hp6_5 : PowerSeries.coeff 5 (S^6) = 5*(a 3)*(a 4)/6 + 6*(PowerSeries.coeff 5 S) := by
    rw [show S^6 = S^5*S by rw [← pow_succ], PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    norm_num [Finset.sum_range_succ, hp0, hS0, hs1, hs2, hs3, hs4, hp5_1, hp5_2, hp5_3, hp5_4, hp5_5] <;> ring
  have hs5 : PowerSeries.coeff 5 S = -(a 1)/6 + (a 3)*(a 4)/18 := by
    have h := congrArg (PowerSeries.coeff 5) he
    simp only [map_sum] at h
    simp only [Finset.sum_range_succ] at h
    simp only [map_add, PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow_mul'] at h
    norm_num [hS0, hp0, ha, htop, pow_one, PowerSeries.coeff_one, hs1, hs2, hs3, hs4, hp2_1, hp3_2, hp4_3, hp5_4, hp6_5] at h
    first | exact h | linear_combination h / 6
  have hg5 : PowerSeries.coeff 5 G = (a 1)/3 - (a 3)*(a 4)/8 := by
    have h := hg 5
    rw [pow_two, PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk] at h
    norm_num [Finset.sum_range_succ, hG0, hs5, hg1, hg2, hg3, hg4] at h
    first | exact h | linear_combination h / 2
  have hp2_6 : PowerSeries.coeff 6 (S^2) = (a 2)*(a 4)/18 + (a 3)^2/36 - (a 4)^3/72 + 2*(PowerSeries.coeff 6 S) := by
    rw [show S^2 = S^1*S by rw [← pow_succ], PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    norm_num [Finset.sum_range_succ, hp0, hS0, hs1, hs2, hs3, hs4, hs5, pow_one] <;> ring
  have hp3_6 : PowerSeries.coeff 6 (S^3) = (a 2)*(a 4)/6 + (a 3)^2/12 - 5*(a 4)^3/108 + 3*(PowerSeries.coeff 6 S) := by
    rw [show S^3 = S^2*S by rw [← pow_succ], PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    norm_num [Finset.sum_range_succ, hp0, hS0, hs1, hs2, hs3, hs4, hs5, hp2_1, hp2_2, hp2_3, hp2_4, hp2_5, hp2_6] <;> ring
  have hp4_6 : PowerSeries.coeff 6 (S^4) = (a 2)*(a 4)/3 + (a 3)^2/6 - 11*(a 4)^3/108 + 4*(PowerSeries.coeff 6 S) := by
    rw [show S^4 = S^3*S by rw [← pow_succ], PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    norm_num [Finset.sum_range_succ, hp0, hS0, hs1, hs2, hs3, hs4, hs5, hp3_1, hp3_2, hp3_3, hp3_4, hp3_5, hp3_6] <;> ring
  have hp5_6 : PowerSeries.coeff 6 (S^5) = 5*(a 2)*(a 4)/9 + 5*(a 3)^2/18 - 5*(a 4)^3/27 + 5*(PowerSeries.coeff 6 S) := by
    rw [show S^5 = S^4*S by rw [← pow_succ], PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    norm_num [Finset.sum_range_succ, hp0, hS0, hs1, hs2, hs3, hs4, hs5, hp4_1, hp4_2, hp4_3, hp4_4, hp4_5, hp4_6] <;> ring
  have hp6_6 : PowerSeries.coeff 6 (S^6) = 5*(a 2)*(a 4)/6 + 5*(a 3)^2/12 - 65*(a 4)^3/216 + 6*(PowerSeries.coeff 6 S) := by
    rw [show S^6 = S^5*S by rw [← pow_succ], PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    norm_num [Finset.sum_range_succ, hp0, hS0, hs1, hs2, hs3, hs4, hs5, hp5_1, hp5_2, hp5_3, hp5_4, hp5_5, hp5_6] <;> ring
  have hs6 : PowerSeries.coeff 6 S = -(a 0)/6 + (a 2)*(a 4)/36 + (a 3)^2/72 - 7*(a 4)^3/1296 := by
    have h := congrArg (PowerSeries.coeff 6) he
    simp only [map_sum] at h
    simp only [Finset.sum_range_succ] at h
    simp only [map_add, PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow_mul'] at h
    norm_num [hS0, hp0, ha, htop, pow_one, PowerSeries.coeff_one, hs1, hs2, hs3, hs4, hs5, hp2_2, hp3_3, hp4_4, hp5_5, hp6_6] at h
    first | exact h | linear_combination h / 6
  have hg6 : PowerSeries.coeff 6 G = 5*(a 0)/12 - 13*(a 2)*(a 4)/144 - 7*(a 3)^2/144 + 197*(a 4)^3/10368 := by
    have h := hg 6
    rw [pow_two, PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk] at h
    norm_num [Finset.sum_range_succ, hG0, hs6, hg1, hg2, hg3, hg4, hg5] at h
    first | exact h | linear_combination h / 2
  rw [hg6]
  simp [Apoly] <;> ring
theorem jets7 (a : ℕ → ℂ) (S G : PowerSeries ℂ)
    (hS0 : PowerSeries.coeff 0 S = 1) (hG0 : PowerSeries.coeff 0 G = 1)
    (ha : a 6 = 0) (htop : a 7 = 1)
    (he : (∑ j ∈ Finset.range (7+1), PowerSeries.C (a j) * (PowerSeries.X^(7-j)*S^j)) = 1)
    (hg : ∀ k, PowerSeries.coeff k (G^2) = (1-(k:ℂ))*PowerSeries.coeff k S) :
    PowerSeries.coeff 7 G = Apoly 7 a := by
  have hp0 (j : ℕ) : PowerSeries.coeff 0 (S^j) = 1 := by
    induction j with
    | zero => simp
    | succ j ih => rw [pow_succ, PowerSeries.coeff_mul]; simp [ih, hS0]
  have hp2_1 : PowerSeries.coeff 1 (S^2) = 2*(PowerSeries.coeff 1 S) := by
    rw [show S^2 = S^1*S by rw [← pow_succ], PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    norm_num [Finset.sum_range_succ, hp0, hS0, pow_one] <;> ring
  have hp3_1 : PowerSeries.coeff 1 (S^3) = 3*(PowerSeries.coeff 1 S) := by
    rw [show S^3 = S^2*S by rw [← pow_succ], PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    norm_num [Finset.sum_range_succ, hp0, hS0, hp2_1] <;> ring
  have hp4_1 : PowerSeries.coeff 1 (S^4) = 4*(PowerSeries.coeff 1 S) := by
    rw [show S^4 = S^3*S by rw [← pow_succ], PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    norm_num [Finset.sum_range_succ, hp0, hS0, hp3_1] <;> ring
  have hp5_1 : PowerSeries.coeff 1 (S^5) = 5*(PowerSeries.coeff 1 S) := by
    rw [show S^5 = S^4*S by rw [← pow_succ], PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    norm_num [Finset.sum_range_succ, hp0, hS0, hp4_1] <;> ring
  have hp6_1 : PowerSeries.coeff 1 (S^6) = 6*(PowerSeries.coeff 1 S) := by
    rw [show S^6 = S^5*S by rw [← pow_succ], PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    norm_num [Finset.sum_range_succ, hp0, hS0, hp5_1] <;> ring
  have hp7_1 : PowerSeries.coeff 1 (S^7) = 7*(PowerSeries.coeff 1 S) := by
    rw [show S^7 = S^6*S by rw [← pow_succ], PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    norm_num [Finset.sum_range_succ, hp0, hS0, hp6_1] <;> ring
  have hs1 : PowerSeries.coeff 1 S = 0 := by
    have h := congrArg (PowerSeries.coeff 1) he
    simp only [map_sum] at h
    simp only [Finset.sum_range_succ] at h
    simp only [map_add, PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow_mul'] at h
    norm_num [hS0, hp0, ha, htop, pow_one, PowerSeries.coeff_one, hp7_1] at h
    first | exact h | linear_combination h / 7
  have hg1 : PowerSeries.coeff 1 G = 0 := by
    have h := hg 1
    rw [pow_two, PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk] at h
    norm_num [Finset.sum_range_succ, hG0, hs1] at h
    first | exact h | linear_combination h / 2
  have hp2_2 : PowerSeries.coeff 2 (S^2) = 2*(PowerSeries.coeff 2 S) := by
    rw [show S^2 = S^1*S by rw [← pow_succ], PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    norm_num [Finset.sum_range_succ, hp0, hS0, hs1, pow_one] <;> ring
  have hp3_2 : PowerSeries.coeff 2 (S^3) = 3*(PowerSeries.coeff 2 S) := by
    rw [show S^3 = S^2*S by rw [← pow_succ], PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    norm_num [Finset.sum_range_succ, hp0, hS0, hs1, hp2_1, hp2_2] <;> ring
  have hp4_2 : PowerSeries.coeff 2 (S^4) = 4*(PowerSeries.coeff 2 S) := by
    rw [show S^4 = S^3*S by rw [← pow_succ], PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    norm_num [Finset.sum_range_succ, hp0, hS0, hs1, hp3_1, hp3_2] <;> ring
  have hp5_2 : PowerSeries.coeff 2 (S^5) = 5*(PowerSeries.coeff 2 S) := by
    rw [show S^5 = S^4*S by rw [← pow_succ], PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    norm_num [Finset.sum_range_succ, hp0, hS0, hs1, hp4_1, hp4_2] <;> ring
  have hp6_2 : PowerSeries.coeff 2 (S^6) = 6*(PowerSeries.coeff 2 S) := by
    rw [show S^6 = S^5*S by rw [← pow_succ], PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    norm_num [Finset.sum_range_succ, hp0, hS0, hs1, hp5_1, hp5_2] <;> ring
  have hp7_2 : PowerSeries.coeff 2 (S^7) = 7*(PowerSeries.coeff 2 S) := by
    rw [show S^7 = S^6*S by rw [← pow_succ], PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    norm_num [Finset.sum_range_succ, hp0, hS0, hs1, hp6_1, hp6_2] <;> ring
  have hs2 : PowerSeries.coeff 2 S = -(a 5)/7 := by
    have h := congrArg (PowerSeries.coeff 2) he
    simp only [map_sum] at h
    simp only [Finset.sum_range_succ] at h
    simp only [map_add, PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow_mul'] at h
    norm_num [hS0, hp0, ha, htop, pow_one, PowerSeries.coeff_one, hs1, hp6_1, hp7_2] at h
    first | exact h | linear_combination h / 7
  have hg2 : PowerSeries.coeff 2 G = (a 5)/14 := by
    have h := hg 2
    rw [pow_two, PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk] at h
    norm_num [Finset.sum_range_succ, hG0, hs2, hg1] at h
    first | exact h | linear_combination h / 2
  have hp2_3 : PowerSeries.coeff 3 (S^2) = 2*(PowerSeries.coeff 3 S) := by
    rw [show S^2 = S^1*S by rw [← pow_succ], PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    norm_num [Finset.sum_range_succ, hp0, hS0, hs1, hs2, pow_one] <;> ring
  have hp3_3 : PowerSeries.coeff 3 (S^3) = 3*(PowerSeries.coeff 3 S) := by
    rw [show S^3 = S^2*S by rw [← pow_succ], PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    norm_num [Finset.sum_range_succ, hp0, hS0, hs1, hs2, hp2_1, hp2_2, hp2_3] <;> ring
  have hp4_3 : PowerSeries.coeff 3 (S^4) = 4*(PowerSeries.coeff 3 S) := by
    rw [show S^4 = S^3*S by rw [← pow_succ], PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    norm_num [Finset.sum_range_succ, hp0, hS0, hs1, hs2, hp3_1, hp3_2, hp3_3] <;> ring
  have hp5_3 : PowerSeries.coeff 3 (S^5) = 5*(PowerSeries.coeff 3 S) := by
    rw [show S^5 = S^4*S by rw [← pow_succ], PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    norm_num [Finset.sum_range_succ, hp0, hS0, hs1, hs2, hp4_1, hp4_2, hp4_3] <;> ring
  have hp6_3 : PowerSeries.coeff 3 (S^6) = 6*(PowerSeries.coeff 3 S) := by
    rw [show S^6 = S^5*S by rw [← pow_succ], PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    norm_num [Finset.sum_range_succ, hp0, hS0, hs1, hs2, hp5_1, hp5_2, hp5_3] <;> ring
  have hp7_3 : PowerSeries.coeff 3 (S^7) = 7*(PowerSeries.coeff 3 S) := by
    rw [show S^7 = S^6*S by rw [← pow_succ], PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    norm_num [Finset.sum_range_succ, hp0, hS0, hs1, hs2, hp6_1, hp6_2, hp6_3] <;> ring
  have hs3 : PowerSeries.coeff 3 S = -(a 4)/7 := by
    have h := congrArg (PowerSeries.coeff 3) he
    simp only [map_sum] at h
    simp only [Finset.sum_range_succ] at h
    simp only [map_add, PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow_mul'] at h
    norm_num [hS0, hp0, ha, htop, pow_one, PowerSeries.coeff_one, hs1, hs2, hp5_1, hp6_2, hp7_3] at h
    first | exact h | linear_combination h / 7
  have hg3 : PowerSeries.coeff 3 G = (a 4)/7 := by
    have h := hg 3
    rw [pow_two, PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk] at h
    norm_num [Finset.sum_range_succ, hG0, hs3, hg1, hg2] at h
    first | exact h | linear_combination h / 2
  have hp2_4 : PowerSeries.coeff 4 (S^2) = (a 5)^2/49 + 2*(PowerSeries.coeff 4 S) := by
    rw [show S^2 = S^1*S by rw [← pow_succ], PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    norm_num [Finset.sum_range_succ, hp0, hS0, hs1, hs2, hs3, pow_one] <;> ring
  have hp3_4 : PowerSeries.coeff 4 (S^3) = 3*(a 5)^2/49 + 3*(PowerSeries.coeff 4 S) := by
    rw [show S^3 = S^2*S by rw [← pow_succ], PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    norm_num [Finset.sum_range_succ, hp0, hS0, hs1, hs2, hs3, hp2_1, hp2_2, hp2_3, hp2_4] <;> ring
  have hp4_4 : PowerSeries.coeff 4 (S^4) = 6*(a 5)^2/49 + 4*(PowerSeries.coeff 4 S) := by
    rw [show S^4 = S^3*S by rw [← pow_succ], PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    norm_num [Finset.sum_range_succ, hp0, hS0, hs1, hs2, hs3, hp3_1, hp3_2, hp3_3, hp3_4] <;> ring
  have hp5_4 : PowerSeries.coeff 4 (S^5) = 10*(a 5)^2/49 + 5*(PowerSeries.coeff 4 S) := by
    rw [show S^5 = S^4*S by rw [← pow_succ], PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    norm_num [Finset.sum_range_succ, hp0, hS0, hs1, hs2, hs3, hp4_1, hp4_2, hp4_3, hp4_4] <;> ring
  have hp6_4 : PowerSeries.coeff 4 (S^6) = 15*(a 5)^2/49 + 6*(PowerSeries.coeff 4 S) := by
    rw [show S^6 = S^5*S by rw [← pow_succ], PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    norm_num [Finset.sum_range_succ, hp0, hS0, hs1, hs2, hs3, hp5_1, hp5_2, hp5_3, hp5_4] <;> ring
  have hp7_4 : PowerSeries.coeff 4 (S^7) = 3*(a 5)^2/7 + 7*(PowerSeries.coeff 4 S) := by
    rw [show S^7 = S^6*S by rw [← pow_succ], PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    norm_num [Finset.sum_range_succ, hp0, hS0, hs1, hs2, hs3, hp6_1, hp6_2, hp6_3, hp6_4] <;> ring
  have hs4 : PowerSeries.coeff 4 S = -(a 3)/7 + 2*(a 5)^2/49 := by
    have h := congrArg (PowerSeries.coeff 4) he
    simp only [map_sum] at h
    simp only [Finset.sum_range_succ] at h
    simp only [map_add, PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow_mul'] at h
    norm_num [hS0, hp0, ha, htop, pow_one, PowerSeries.coeff_one, hs1, hs2, hs3, hp4_1, hp5_2, hp6_3, hp7_4] at h
    first | exact h | linear_combination h / 7
  have hg4 : PowerSeries.coeff 4 G = 3*(a 3)/14 - 25*(a 5)^2/392 := by
    have h := hg 4
    rw [pow_two, PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk] at h
    norm_num [Finset.sum_range_succ, hG0, hs4, hg1, hg2, hg3] at h
    first | exact h | linear_combination h / 2
  have hp2_5 : PowerSeries.coeff 5 (S^2) = 2*(a 4)*(a 5)/49 + 2*(PowerSeries.coeff 5 S) := by
    rw [show S^2 = S^1*S by rw [← pow_succ], PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    norm_num [Finset.sum_range_succ, hp0, hS0, hs1, hs2, hs3, hs4, pow_one] <;> ring
  have hp3_5 : PowerSeries.coeff 5 (S^3) = 6*(a 4)*(a 5)/49 + 3*(PowerSeries.coeff 5 S) := by
    rw [show S^3 = S^2*S by rw [← pow_succ], PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    norm_num [Finset.sum_range_succ, hp0, hS0, hs1, hs2, hs3, hs4, hp2_1, hp2_2, hp2_3, hp2_4, hp2_5] <;> ring
  have hp4_5 : PowerSeries.coeff 5 (S^4) = 12*(a 4)*(a 5)/49 + 4*(PowerSeries.coeff 5 S) := by
    rw [show S^4 = S^3*S by rw [← pow_succ], PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    norm_num [Finset.sum_range_succ, hp0, hS0, hs1, hs2, hs3, hs4, hp3_1, hp3_2, hp3_3, hp3_4, hp3_5] <;> ring
  have hp5_5 : PowerSeries.coeff 5 (S^5) = 20*(a 4)*(a 5)/49 + 5*(PowerSeries.coeff 5 S) := by
    rw [show S^5 = S^4*S by rw [← pow_succ], PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    norm_num [Finset.sum_range_succ, hp0, hS0, hs1, hs2, hs3, hs4, hp4_1, hp4_2, hp4_3, hp4_4, hp4_5] <;> ring
  have hp6_5 : PowerSeries.coeff 5 (S^6) = 30*(a 4)*(a 5)/49 + 6*(PowerSeries.coeff 5 S) := by
    rw [show S^6 = S^5*S by rw [← pow_succ], PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    norm_num [Finset.sum_range_succ, hp0, hS0, hs1, hs2, hs3, hs4, hp5_1, hp5_2, hp5_3, hp5_4, hp5_5] <;> ring
  have hp7_5 : PowerSeries.coeff 5 (S^7) = 6*(a 4)*(a 5)/7 + 7*(PowerSeries.coeff 5 S) := by
    rw [show S^7 = S^6*S by rw [← pow_succ], PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    norm_num [Finset.sum_range_succ, hp0, hS0, hs1, hs2, hs3, hs4, hp6_1, hp6_2, hp6_3, hp6_4, hp6_5] <;> ring
  have hs5 : PowerSeries.coeff 5 S = -(a 2)/7 + 3*(a 4)*(a 5)/49 := by
    have h := congrArg (PowerSeries.coeff 5) he
    simp only [map_sum] at h
    simp only [Finset.sum_range_succ] at h
    simp only [map_add, PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow_mul'] at h
    norm_num [hS0, hp0, ha, htop, pow_one, PowerSeries.coeff_one, hs1, hs2, hs3, hs4, hp3_1, hp4_2, hp5_3, hp6_4, hp7_5] at h
    first | exact h | linear_combination h / 7
  have hg5 : PowerSeries.coeff 5 G = 2*(a 2)/7 - 13*(a 4)*(a 5)/98 := by
    have h := hg 5
    rw [pow_two, PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk] at h
    norm_num [Finset.sum_range_succ, hG0, hs5, hg1, hg2, hg3, hg4] at h
    first | exact h | linear_combination h / 2
  have hp2_6 : PowerSeries.coeff 6 (S^2) = 2*(a 3)*(a 5)/49 + (a 4)^2/49 - 4*(a 5)^3/343 + 2*(PowerSeries.coeff 6 S) := by
    rw [show S^2 = S^1*S by rw [← pow_succ], PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    norm_num [Finset.sum_range_succ, hp0, hS0, hs1, hs2, hs3, hs4, hs5, pow_one] <;> ring
  have hp3_6 : PowerSeries.coeff 6 (S^3) = 6*(a 3)*(a 5)/49 + 3*(a 4)^2/49 - 13*(a 5)^3/343 + 3*(PowerSeries.coeff 6 S) := by
    rw [show S^3 = S^2*S by rw [← pow_succ], PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    norm_num [Finset.sum_range_succ, hp0, hS0, hs1, hs2, hs3, hs4, hs5, hp2_1, hp2_2, hp2_3, hp2_4, hp2_5, hp2_6] <;> ring
  have hp4_6 : PowerSeries.coeff 6 (S^4) = 12*(a 3)*(a 5)/49 + 6*(a 4)^2/49 - 4*(a 5)^3/49 + 4*(PowerSeries.coeff 6 S) := by
    rw [show S^4 = S^3*S by rw [← pow_succ], PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    norm_num [Finset.sum_range_succ, hp0, hS0, hs1, hs2, hs3, hs4, hs5, hp3_1, hp3_2, hp3_3, hp3_4, hp3_5, hp3_6] <;> ring
  have hp5_6 : PowerSeries.coeff 6 (S^5) = 20*(a 3)*(a 5)/49 + 10*(a 4)^2/49 - 50*(a 5)^3/343 + 5*(PowerSeries.coeff 6 S) := by
    rw [show S^5 = S^4*S by rw [← pow_succ], PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    norm_num [Finset.sum_range_succ, hp0, hS0, hs1, hs2, hs3, hs4, hs5, hp4_1, hp4_2, hp4_3, hp4_4, hp4_5, hp4_6] <;> ring
  have hp6_6 : PowerSeries.coeff 6 (S^6) = 30*(a 3)*(a 5)/49 + 15*(a 4)^2/49 - 80*(a 5)^3/343 + 6*(PowerSeries.coeff 6 S) := by
    rw [show S^6 = S^5*S by rw [← pow_succ], PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    norm_num [Finset.sum_range_succ, hp0, hS0, hs1, hs2, hs3, hs4, hs5, hp5_1, hp5_2, hp5_3, hp5_4, hp5_5, hp5_6] <;> ring
  have hp7_6 : PowerSeries.coeff 6 (S^7) = 6*(a 3)*(a 5)/7 + 3*(a 4)^2/7 - 17*(a 5)^3/49 + 7*(PowerSeries.coeff 6 S) := by
    rw [show S^7 = S^6*S by rw [← pow_succ], PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    norm_num [Finset.sum_range_succ, hp0, hS0, hs1, hs2, hs3, hs4, hs5, hp6_1, hp6_2, hp6_3, hp6_4, hp6_5, hp6_6] <;> ring
  have hs6 : PowerSeries.coeff 6 S = -(a 1)/7 + 2*(a 3)*(a 5)/49 + (a 4)^2/49 - 3*(a 5)^3/343 := by
    have h := congrArg (PowerSeries.coeff 6) he
    simp only [map_sum] at h
    simp only [Finset.sum_range_succ] at h
    simp only [map_add, PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow_mul'] at h
    norm_num [hS0, hp0, ha, htop, pow_one, PowerSeries.coeff_one, hs1, hs2, hs3, hs4, hs5, hp2_1, hp3_2, hp4_3, hp5_4, hp6_5, hp7_6] at h
    first | exact h | linear_combination h / 7
  have hg6 : PowerSeries.coeff 6 G = 5*(a 1)/14 - 23*(a 3)*(a 5)/196 - 3*(a 4)^2/49 + 145*(a 5)^3/5488 := by
    have h := hg 6
    rw [pow_two, PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk] at h
    norm_num [Finset.sum_range_succ, hG0, hs6, hg1, hg2, hg3, hg4, hg5] at h
    first | exact h | linear_combination h / 2
  have hp2_7 : PowerSeries.coeff 7 (S^2) = 2*(a 2)*(a 5)/49 + 2*(a 3)*(a 4)/49 - 10*(a 4)*(a 5)^2/343 + 2*(PowerSeries.coeff 7 S) := by
    rw [show S^2 = S^1*S by rw [← pow_succ], PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    norm_num [Finset.sum_range_succ, hp0, hS0, hs1, hs2, hs3, hs4, hs5, hs6, pow_one] <;> ring
  have hp3_7 : PowerSeries.coeff 7 (S^3) = 6*(a 2)*(a 5)/49 + 6*(a 3)*(a 4)/49 - 33*(a 4)*(a 5)^2/343 + 3*(PowerSeries.coeff 7 S) := by
    rw [show S^3 = S^2*S by rw [← pow_succ], PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    norm_num [Finset.sum_range_succ, hp0, hS0, hs1, hs2, hs3, hs4, hs5, hs6, hp2_1, hp2_2, hp2_3, hp2_4, hp2_5, hp2_6, hp2_7] <;> ring
  have hp4_7 : PowerSeries.coeff 7 (S^4) = 12*(a 2)*(a 5)/49 + 12*(a 3)*(a 4)/49 - 72*(a 4)*(a 5)^2/343 + 4*(PowerSeries.coeff 7 S) := by
    rw [show S^4 = S^3*S by rw [← pow_succ], PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    norm_num [Finset.sum_range_succ, hp0, hS0, hs1, hs2, hs3, hs4, hs5, hs6, hp3_1, hp3_2, hp3_3, hp3_4, hp3_5, hp3_6, hp3_7] <;> ring
  have hp5_7 : PowerSeries.coeff 7 (S^5) = 20*(a 2)*(a 5)/49 + 20*(a 3)*(a 4)/49 - 130*(a 4)*(a 5)^2/343 + 5*(PowerSeries.coeff 7 S) := by
    rw [show S^5 = S^4*S by rw [← pow_succ], PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    norm_num [Finset.sum_range_succ, hp0, hS0, hs1, hs2, hs3, hs4, hs5, hs6, hp4_1, hp4_2, hp4_3, hp4_4, hp4_5, hp4_6, hp4_7] <;> ring
  have hp6_7 : PowerSeries.coeff 7 (S^6) = 30*(a 2)*(a 5)/49 + 30*(a 3)*(a 4)/49 - 30*(a 4)*(a 5)^2/49 + 6*(PowerSeries.coeff 7 S) := by
    rw [show S^6 = S^5*S by rw [← pow_succ], PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    norm_num [Finset.sum_range_succ, hp0, hS0, hs1, hs2, hs3, hs4, hs5, hs6, hp5_1, hp5_2, hp5_3, hp5_4, hp5_5, hp5_6, hp5_7] <;> ring
  have hp7_7 : PowerSeries.coeff 7 (S^7) = 6*(a 2)*(a 5)/7 + 6*(a 3)*(a 4)/7 - 45*(a 4)*(a 5)^2/49 + 7*(PowerSeries.coeff 7 S) := by
    rw [show S^7 = S^6*S by rw [← pow_succ], PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    norm_num [Finset.sum_range_succ, hp0, hS0, hs1, hs2, hs3, hs4, hs5, hs6, hp6_1, hp6_2, hp6_3, hp6_4, hp6_5, hp6_6, hp6_7] <;> ring
  have hs7 : PowerSeries.coeff 7 S = -(a 0)/7 + (a 2)*(a 5)/49 + (a 3)*(a 4)/49 - 4*(a 4)*(a 5)^2/343 := by
    have h := congrArg (PowerSeries.coeff 7) he
    simp only [map_sum] at h
    simp only [Finset.sum_range_succ] at h
    simp only [map_add, PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow_mul'] at h
    norm_num [hS0, hp0, ha, htop, pow_one, PowerSeries.coeff_one, hs1, hs2, hs3, hs4, hs5, hs6, hp2_2, hp3_3, hp4_4, hp5_5, hp6_6, hp7_7] at h
    first | exact h | linear_combination h / 7
  have hg7 : PowerSeries.coeff 7 G = 3*(a 0)/7 - 4*(a 2)*(a 5)/49 - 9*(a 3)*(a 4)/98 + 3*(a 4)*(a 5)^2/56 := by
    have h := hg 7
    rw [pow_two, PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk] at h
    norm_num [Finset.sum_range_succ, hG0, hs7, hg1, hg2, hg3, hg4, hg5, hg6] at h
    first | exact h | linear_combination h / 2
  rw [hg7]
  simp [Apoly] <;> ring
theorem analytic_jets (n : ℕ) (hn5 : 5 ≤ n) (hn7 : n ≤ 7)
    (q : ℂ[X]) (hqm : q.Monic) (hqd : q.natDegree = n) (hqc : q.coeff (n-1) = 0)
    (r : ℝ) (hr : 0 < r) (φ g : ℂ → ℂ)
    (hφ : DifferentiableOn ℂ φ (ball 0 r)) (hφ0 : φ 0 = 1)
    (hrel : ∀ u ∈ ball 0 r, u ≠ 0 → u^n*q.eval (φ u/u) = 1)
    (hg : DifferentiableOn ℂ g (ball 0 r)) (hg0 : g 0 = 1)
    (hsq : ∀ u ∈ ball 0 r, g u^2 = φ u - u*deriv φ u) :
    iteratedDeriv n g 0 / (n.factorial:ℂ) = Apoly n q.coeff := by
  obtain ⟨hS0,hG0,he,hg'⟩ := series_eq n q hqd r hr φ g hφ hφ0 hrel hg hg0 hsq
  have ht : q.coeff n = 1 := hqd ▸ hqm.coeff_natDegree
  interval_cases n
  · simpa only [analyticTaylorSeries_coeff] using jets5 _ _ _ hS0 hG0 hqc ht he hg'
  · simpa only [analyticTaylorSeries_coeff] using jets6 _ _ _ hS0 hG0 hqc ht he hg'
  · simpa only [analyticTaylorSeries_coeff] using jets7 _ _ _ hS0 hG0 hqc ht he hg'
theorem hasDerivAt_Apoly (n : ℕ) (hn5 : 5 ≤ n) (hn7 : n ≤ 7) (a : ℂ → ℕ → ℂ) (s : ℕ → ℂ)
    (β₀ : ℂ) (h : ∀ j, HasDerivAt (fun β => a β j) (s j) β₀) :
    HasDerivAt (fun β => Apoly n (a β)) (dApoly n (a β₀) s) β₀ := by
  interval_cases n
  · simp only [Apoly, dApoly, reduceIte]
    have := (((h 0).const_mul 2).div_const 5).sub (((h 2).mul (h 3)).div_const 10)
    exact this.congr_deriv (by ring)
  · simp only [Apoly, dApoly, reduceIte, OfNat.ofNat_ne_one, Nat.reduceEqDiff]
    have := ((((h 0).const_mul 5).div_const 12).sub ((((h 2).const_mul 13).mul (h 4)).div_const 144)).sub
      ((((h 3).pow 2).const_mul 7).div_const 144) |>.add ((((h 4).pow 3).const_mul 197).div_const 10368)
    exact this.congr_deriv (by push_cast; ring)
  · simp only [Apoly, dApoly, reduceIte, OfNat.ofNat_ne_one, Nat.reduceEqDiff]
    have := ((((h 0).const_mul 3).div_const 7).sub ((((h 2).const_mul 4).mul (h 5)).div_const 49)).sub
      ((((h 3).const_mul 9).mul (h 4)).div_const 98) |>.add
      ((((h 4).const_mul 3).mul ((h 5).pow 2)).div_const 56)
    exact this.congr_deriv (by simp only [Pi.pow_apply]; push_cast; ring)

end Jet114
open Polynomial Complex Metric Set Filter
open scoped Topology ComplexConjugate BigOperators
namespace Cauchy114
theorem roots_C_sub_X (a : ℂ) : (C a-X).roots = {a} := by
  rw [show C a-X = -(X-C a) by ring,Polynomial.roots_neg,Polynomial.roots_X_sub_C]
theorem roots_prod_C_sub_X (s : Multiset ℂ) : (s.map (fun a => C a-X)).prod.roots = s := by
  rw [Polynomial.roots_multiset_prod,Multiset.bind_map]
  · simp_rw [roots_C_sub_X]
    rw [Multiset.bind_singleton,Multiset.map_id']
  · intro h
    obtain ⟨a,_,ha⟩ := Multiset.mem_map.mp h
    exact Polynomial.X_sub_C_ne_zero a (by rw [←neg_eq_zero,neg_sub,ha])
theorem multiset_prod_sub_inj (s t : Multiset ℂ)
    (h : ∀ w : ℂ, (s.map (fun v => v-w)).prod = (t.map (fun v => v-w)).prod) : s=t := by
  have he : (s.map (fun v => C v-X)).prod = (t.map (fun v => C v-X)).prod := by
    apply Polynomial.funext
    intro w
    simpa only [Polynomial.eval_multiset_prod,Multiset.map_map,Function.comp_apply,eval_sub,eval_C,eval_X] using h w
  simpa only [roots_prod_C_sub_X] using congrArg Polynomial.roots he

theorem mobius_den_ne {β v : ℂ} (hβ : ‖β‖ < 1) (hv : ‖v‖≤1) : 1-β*v ≠ 0 := by
  have h := EHP.mobius_denominator_norm_lower β v ‖β‖ le_rfl hv
  exact norm_pos_iff.mp (lt_of_lt_of_le (by linarith) h)

theorem mobius_half_disk (β v : ℂ) (hβ : ‖β‖ = 1/2) (hv : ‖v‖≤1) :
    ‖EHP.mobius β v - (4/3:ℂ)*conj β‖ ≤ 4/3 := by
  have hden : 1-β*v ≠ 0 := by
    apply mobius_den_ne (by rw [hβ]; norm_num) hv
  have hb : Complex.normSq β = 1/4 := by rw [Complex.normSq_eq_norm_sq,hβ]; norm_num
  have hmul : conj β*β = (1/4:ℂ) := by
    rw [mul_comm,Complex.mul_conj,hb]; norm_num
  have hid : EHP.mobius β v - (4/3:ℂ)*conj β = (4/3:ℂ)*((v-conj β)/(1-β*v)) := by
    unfold EHP.mobius
    rw [←mul_div_assoc, eq_div_iff hden, sub_mul, div_mul_cancel₀ _ hden]
    linear_combination (4/3:ℂ)*v*hmul
  have hn : ‖v-conj β‖ ≤ ‖1-β*v‖ := by
    have hsq : Complex.normSq (v-conj β) ≤ Complex.normSq (1-β*v) := by
      rw [Complex.normSq_sub,Complex.normSq_sub,Complex.normSq_one,Complex.normSq_mul,
        Complex.normSq_conj,hb,Complex.conj_conj]
      have hreal : (v*β).re = (1*conj (β*v)).re := by simp [mul_comm]
      rw [hreal]
      have hV : Complex.normSq v ≤ 1 := by rw [Complex.normSq_eq_norm_sq]; nlinarith [norm_nonneg v]
      linarith
    rw [Complex.normSq_eq_norm_sq,Complex.normSq_eq_norm_sq] at hsq
    nlinarith [norm_nonneg (v-conj β),norm_nonneg (1-β*v)]
  rw [hid,norm_mul,show ‖(4/3:ℂ)‖ = 4/3 by norm_num,norm_div]
  have ht : ‖v-conj β‖/‖1-β*v‖ ≤ 1 := (div_le_one (norm_pos_iff.mpr hden)).2 hn
  nlinarith

theorem multiset_sum_deriv (s : Multiset ℂ) (f : ℂ → ℂ → ℂ) (d : ℂ → ℂ) (β : ℂ)
    (h : ∀ v ∈ s, HasDerivAt (fun t => f t v) (d v) β) :
    HasDerivAt (fun t => (s.map (f t)).sum) (s.map d).sum β := by
  induction s using Multiset.induction_on with
  | empty => simpa only [Multiset.map_zero,Multiset.sum_zero] using hasDerivAt_const β (0:ℂ)
  | @cons v s ih =>
    simp only [Multiset.map_cons,Multiset.sum_cons]
    exact (h v (Multiset.mem_cons_self _ _)).add (ih fun w hw => h w (Multiset.mem_cons_of_mem hw))
end Cauchy114

open Jet114 Cauchy114
theorem OMA.solution : OMA.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H3_R1_H1_R1_H3_R1_H3_R1_H2_R1.H4 := by
  intro n hn5 hn7 κ Cn M E hRem Q hQ hcv FQ φFQ gFQ ρ r hρ hr hFQ0 hFQ
  obtain ⟨hqm,hqd,hqc⟩ := hQ
  have hn : 2 ≤ n := by omega
  have hnR : 0 < (n:ℝ) := by positivity
  have hκ : 0 ≤ κ := by dsimp [κ]; split_ifs <;> norm_num
  obtain ⟨F,hF0,hF,hder⟩ := EHP.exists_global_mobius_polynomial_flow n hn Q hqm hqd
    (by simpa only [EHP.IsCentered,hqd] using hqc) hcv
  have h0 : (0:ℂ) ∈ ball 0 1 := mem_ball_self zero_lt_one
  let s := Q.derivative.roots.map Q.eval
  have hroot : Q.derivative ≠ 0 := derivative_ne_zero.mpr (by omega)
  have hs (v : ℂ) (hv : v ∈ s) : ‖v‖ ≤ 1 := by
    obtain ⟨x,hx,rfl⟩ := Multiset.mem_map.mp hv
    exact hcv x ((mem_roots hroot).mp hx)
  have hpole (β : ℂ) (hβ : β ∈ ball (0:ℂ) 1) (v : ℂ) (hv : v ∈ s) : 1-β*v ≠ 0 :=
    mobius_den_ne (by simpa using hβ) (hs v hv)
  have hvalues (β : ℂ) (hβ : β ∈ ball (0:ℂ) 1) :
      (F β).derivative.roots.map (F β).eval = s.map (EHP.mobius β) := by
    apply multiset_prod_sub_inj
    intro w
    have h := EHP.mobius_flow_critical_resultant n hn F (ball (0:ℂ) 1)
      isOpen_ball (convex_ball _ _).isPreconnected h0 (fun β hβ => ⟨(hF β hβ).1,(hF β hβ).2.1⟩)
      (hF 0 h0).2.2 hder (fun β hβ z hz => hpole β hβ _ (Multiset.mem_map.mpr ⟨z,by rwa [hF0] at hz,hF0 ▸ rfl⟩)) w β hβ
    rw [EHP.criticalResultant_eq_product n (by omega) (F β) (hF β hβ).1 (hF β hβ).2.1,hF0] at h
    simpa only [s,Multiset.map_map,Function.comp_apply] using h
  let A : ℂ → ℂ := fun β => Apoly n (F β).coeff
  let T : ℂ → ℂ := fun β => ((1/(2*(n:ℝ)):ℝ):ℂ)*(s.map (EHP.mobius β)).sum
  have hAd (β : ℂ) (hβ : β ∈ ball (0:ℂ) 1) :
      HasDerivAt A (dApoly n (F β).coeff ((F β)^2%(F β).derivative).coeff) β :=
    hasDerivAt_Apoly n hn5 hn7 _ _ β (fun j => hder j β hβ)
  have hTd (β : ℂ) (hβ : β ∈ ball (0:ℂ) 1) :
      HasDerivAt T (((1/(2*(n:ℝ)):ℝ):ℂ)*(s.map (fun v => EHP.mobius β v ^2)).sum) β :=
    (multiset_sum_deriv s EHP.mobius _ β (fun v hv => EHP.mobius_parameter_hasDerivAt (hpole β hβ v hv))).const_mul _
  have hR (β : ℂ) (hβ : β ∈ sphere (0:ℂ) (1/2)) : ‖A β-T β‖ ≤ κ*(4/3) := by
    have hβn : ‖β‖=1/2 := by simpa using hβ
    have hβ' : β∈ball (0:ℂ) 1 := by rw [mem_ball,dist_zero_right,hβn]; norm_num
    obtain ⟨hpm,hpd,hpc⟩ := hF β hβ'
    have hpc' : (F β).coeff (n-1)=0 := by simpa only [EHP.IsCentered,hpd] using hpc
    have hcrit (x : ℂ) (hx : (F β).derivative.IsRoot x) : ‖(F β).eval x-(4/3:ℂ)*conj β‖ ≤ 4/3 := by
      have hd0 : (F β).derivative ≠ 0 := derivative_ne_zero.mpr (by omega)
      have hmem : (F β).eval x ∈ (F β).derivative.roots.map (F β).eval :=
        Multiset.mem_map.mpr ⟨x,(mem_roots hd0).mpr hx,rfl⟩
      rw [hvalues β hβ'] at hmem
      obtain ⟨v,hv,he⟩ := Multiset.mem_map.mp hmem
      rw [←he]
      exact mobius_half_disk β v hβn (hs v hv)
    have hcritB (x : ℂ) (hx : (F β).derivative.IsRoot x) : ‖(F β).eval x‖ ≤ 2 := by
      have H := norm_sub_le ((F β).eval x - (4/3:ℂ)*conj β) (-(4/3:ℂ)*conj β)
      rw [show (F β).eval x - (4/3:ℂ)*conj β - (-(4/3:ℂ)*conj β) = (F β).eval x by ring,
        norm_mul,norm_neg,norm_conj,hβn,show ‖(4/3:ℂ)‖=4/3 by norm_num] at H
      linarith [hcrit x hx]
    obtain ⟨φ,g,hφ,hφ0,hrel,hg,hg0,hsq⟩ := EHPExterior.exists_exterior_data_of_radius n (by omega)
      (F β) hpm hpd (1/2) (by norm_num) (fun x hx => by
        have hpow : (1/2:ℝ)^n ≤ 1/2 := by
          exact (pow_le_pow_of_le_one (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num : (1/2:ℝ) ≤ 1) (show 1 ≤ n by omega)).trans_eq (pow_one _)
        nlinarith [mul_le_mul (hcritB x hx) hpow (by positivity) (by norm_num : (0:ℝ)≤2)])
    have hj := analytic_jets n hn5 hn7 (F β) hpm hpd hpc' (1/2) (by norm_num) φ g hφ hφ0 hrel hg hg0 hsq
    have h := hRem (F β) ((4/3:ℂ)*conj β) (4/3) (1/2) ⟨hpm,hpd,hpc'⟩
      (by norm_num) (by norm_num) hcrit φ g ⟨hφ,hφ0,hrel,hg,hg0,hsq⟩
    change ‖iteratedDeriv n g 0 / (n.factorial:ℂ) - _‖ ≤ _ at h
    rw [hj,hvalues β hβ',Complex.real_smul] at h
    exact h
  have hd : DiffContOnCl ℂ (fun β => A β-T β) (ball (0:ℂ) (1/2)) := by
    apply DifferentiableOn.diffContOnCl
    intro β hβ
    have hβ' : β ∈ ball (0:ℂ) 1 := by
      rw [closure_ball (0:ℂ) (by norm_num : (1/2:ℝ) ≠ 0)] at hβ
      rw [mem_closedBall,dist_zero_right] at hβ
      rw [mem_ball,dist_zero_right]; linarith
    exact ((hAd β hβ').sub (hTd β hβ')).differentiableAt.differentiableWithinAt
  have hC := Complex.norm_deriv_le_of_forall_mem_sphere_norm_le (by norm_num : (0:ℝ)<1/2) hd hR
  change ‖deriv (A-T) 0‖ ≤ _ at hC
  rw [((hAd 0 h0).sub (hTd 0 h0)).deriv,hF0] at hC
  simp only [EHP.mobius,zero_mul,sub_zero,div_one] at hC
  have hTnorm : ‖((1/(2*(n:ℝ)):ℝ):ℂ)*(s.map (fun v => v^2)).sum‖ ≤ (n-1:ℝ)/(2*n) := by
    have hs' : (s.map (fun v => ‖v^2‖)).sum ≤ s.card := by
      have hh := Multiset.sum_le_card_nsmul (s.map (fun v => ‖v^2‖)) 1 (fun w hw => by
        obtain ⟨v,hv,rfl⟩ := Multiset.mem_map.mp hw
        rw [norm_pow]
        nlinarith [hs v hv,norm_nonneg v])
      simpa using hh
    have hsNorm := (norm_multiset_sum_le (s.map (fun v=>v^2))).trans (by simpa only [Multiset.map_map,Function.comp_apply] using hs')
    have hcard : (s.card:ℝ) ≤ (n-1:ℝ) := by
      have hh := Polynomial.card_roots' Q.derivative
      rw [natDegree_derivative,hqd] at hh
      dsimp [s]; rw [Multiset.card_map,←Nat.cast_one,←Nat.cast_sub (by omega : 1≤n)]
      exact_mod_cast hh
    rw [norm_mul,Complex.norm_real,Real.norm_of_nonneg (by positivity)]
    calc
      _ ≤ (1/(2*(n:ℝ)))*(s.card:ℝ) := mul_le_mul_of_nonneg_left hsNorm (by positivity)
      _ ≤ _ := by simpa only [div_eq_mul_inv, one_mul, mul_comm] using mul_le_mul_of_nonneg_left hcard (show 0≤ 1/(2*(n:ℝ)) by positivity)
  have hlocal : (fun β => Cn (gFQ β)) =ᶠ[nhds 0] (fun β => Apoly n (FQ β).coeff) := by
    filter_upwards [ball_mem_nhds (0:ℂ) hρ] with β hβ
    obtain ⟨⟨hm,hd,hc⟩,_,hφ,hφ0,hrel,hg,hg0,hsq⟩ := hFQ β hβ
    exact analytic_jets n hn5 hn7 (FQ β) hm hd hc r hr _ _ hφ hφ0 hrel hg hg0 hsq
  have hdlocal := hasDerivAt_Apoly n hn5 hn7 (fun β => (FQ β).coeff) _ 0
    (fun j => (hFQ 0 (mem_ball_self hρ)).2.1 j)
  rw [hlocal.deriv_eq,hdlocal.deriv,hFQ0]
  have h1 := Complex.re_le_norm (-(dApoly n Q.coeff (Q^2%Q.derivative).coeff -
    ((1/(2*(n:ℝ)):ℝ):ℂ)*(s.map (fun v=>v^2)).sum))
  have h2 := Complex.re_le_norm (-(((1/(2*(n:ℝ)):ℝ):ℂ)*(s.map (fun v=>v^2)).sum))
  rw [norm_neg,Complex.neg_re,Complex.sub_re] at h1
  rw [norm_neg,Complex.neg_re] at h2
  linarith
