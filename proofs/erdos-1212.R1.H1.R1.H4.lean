import OMAReductions.R_erdos_1212_R1_H1_R1
import Mathlib

/-!
# Step erdos-1212.R1.H1.R1.H4: almost every direction avoids small algebraic points

For a nonzero integer polynomial `F` of degree `≤ d` and height `≤ H`, the slopes `x/y` of its
lattice zeros near the corridor are within `N^{-1/(2d)}` of roots of a one-variable polynomial
(the top homogeneous part, or a low-degree part), so the bad directions at scale `N` lie in at
most `d (2H+1)^{C(d+2,2)}` intervals of length `≤ 4 ρ_N`. Their total measure is summable over
dyadic `N = 2^j`, and Borel-Cantelli gives the statement for almost every `α`. Ported, with
small changes, from Alex Chengyu Li, Infinite paths in the composite-restricted visible
lattice (2026), doi:10.5281/zenodo.22448686, Lean code Apache-2.0.
-/

section AlgebraicCorridorMonomials
namespace E1212DirK
noncomputable section
open scoped BigOperators
def corridorMonomialExponents (d : ℕ) : Finset (Fin 2 →₀ ℕ) :=
  (Finset.range (d + 1)).biUnion fun n => (Finset.univ : Finset (Fin 2)).finsuppAntidiag n
theorem mem_corridorMonomialExponents {d : ℕ} {e : Fin 2 →₀ ℕ} :
    e ∈ corridorMonomialExponents d ↔ e.sum (fun _ n => n) ≤ d := by
  simp only [corridorMonomialExponents, Finset.mem_biUnion, Finset.mem_range,
    Finset.mem_finsuppAntidiag', Finset.subset_univ, and_true]
  constructor
  · rintro ⟨n, hn, he⟩
    omega
  · intro he
    exact ⟨e.sum (fun _ n => n), by omega, rfl⟩
theorem corridorMonomialExponents_card (d : ℕ) :
    (corridorMonomialExponents d).card = (d + 2).choose 2 := by
  have hdisjoint : (Finset.range (d + 1) : Set ℕ).PairwiseDisjoint
      (fun n => (Finset.univ : Finset (Fin 2)).finsuppAntidiag n) := by
    intro a _ b _ hab
    apply Finset.disjoint_left.mpr
    intro e hea heb
    exact hab ((Finset.mem_finsuppAntidiag.mp hea).1.symm.trans
      (Finset.mem_finsuppAntidiag.mp heb).1)
  calc
    (corridorMonomialExponents d).card =
        ∑ n ∈ Finset.range (d + 1), ((Finset.univ : Finset (Fin 2)).finsuppAntidiag n).card :=
      Finset.card_biUnion hdisjoint
    _ = ∑ n ∈ Finset.range (d + 1), (2 : ℕ).multichoose n := by
      apply Finset.sum_congr rfl
      intro n _
      simpa only [Finset.card_univ, Fintype.card_fin] using
        Finset.card_finsuppAntidiag_nat_eq_multichoose (s := (Finset.univ : Finset (Fin 2))) n
    _ = (d + 2).choose 2 := Nat.sum_range_multichoose d 2
def corridorInterpolationRowCount (d : ℕ) : ℕ := (d + 2).choose 2 - 1
theorem corridorInterpolationRowCount_succ (d : ℕ) :
    corridorInterpolationRowCount d + 1 = (d + 2).choose 2 := by
  have hpositive : 0 < (d + 2).choose 2 := Nat.choose_pos (by omega)
  unfold corridorInterpolationRowCount
  omega
theorem corridor_eval_monomial_abs_le {d : ℕ} {R : ℝ}
    (x : Fin 2 → ℤ) (e : Fin 2 →₀ ℕ)
    (hR : 1 ≤ R) (hx : ∀ i, |(x i : ℝ)| ≤ R)
    (he : e.sum (fun _ n => n) ≤ d) :
    |(MvPolynomial.eval x (MvPolynomial.monomial e (1 : ℤ)) : ℝ)| ≤ R ^ d := by
  rw [MvPolynomial.eval_monomial, one_mul]
  simp only [Finsupp.prod, Int.cast_prod, Int.cast_pow, Finset.abs_prod, abs_pow]
  calc
    (∏ i ∈ e.support, |(x i : ℝ)| ^ e i) ≤ ∏ i ∈ e.support, R ^ e i := by
      apply Finset.prod_le_prod
      · intro i _
        exact pow_nonneg (abs_nonneg _) _
      · intro i _
        exact pow_le_pow_left₀ (abs_nonneg _) (hx i) _
    _ = R ^ e.sum (fun _ n => n) := by
      rw [Finset.prod_pow_eq_pow_sum]
      rfl
    _ ≤ R ^ d := pow_le_pow_right₀ hR he
end
end E1212DirK
end AlgebraicCorridorMonomials

section AlgebraicCorridorScales
namespace E1212DirK.CorridorScale
noncomputable section
open Filter
def ell (N : ℝ) : ℝ := Real.log N
def L (N : ℝ) : ℝ := Real.log (ell N)
def u (N : ℝ) : ℝ := 1000 * L N
def degree (N : ℝ) : ℕ := Nat.ceil (4 * u N)
def rows (N : ℝ) : ℕ := corridorInterpolationRowCount (degree N)
def height (N : ℝ) : ℕ := Nat.ceil (Real.exp (L N ^ 6))
def rho (N : ℝ) : ℝ := Real.exp (-ell N / (20000 * L N))
theorem ell_tendsto : Tendsto ell atTop atTop := Real.tendsto_log_atTop
theorem L_tendsto : Tendsto L atTop atTop := Real.tendsto_log_atTop.comp ell_tendsto
theorem eventually_large_domain : ∀ᶠ N : ℝ in atTop, 1 < N ∧ 1 ≤ ell N ∧ 1 ≤ L N := by
  filter_upwards [eventually_gt_atTop (1 : ℝ), ell_tendsto.eventually_ge_atTop 1,
    L_tendsto.eventually_ge_atTop 1] with N hN hell hL
  exact ⟨hN, hell, hL⟩
theorem exp_L {N : ℝ} (hell : 0 < ell N) : Real.exp (L N) = ell N := Real.exp_log hell
theorem degree_upper {N : ℝ} (hu : 0 ≤ u N) : (degree N : ℝ) ≤ 4 * u N + 1 :=
  (Nat.ceil_lt_add_one (mul_nonneg (by norm_num : (0 : ℝ) ≤ 4) hu)).le
theorem degree_bounds {N : ℝ} (hL : 1 ≤ L N) :
    1 ≤ degree N ∧ (degree N : ℝ) ≤ 5000 * L N := by
  have hu : 0 < u N := by unfold u; linarith
  have hpos : 1 ≤ degree N := Nat.one_le_ceil_iff.mpr (mul_pos (by norm_num) hu)
  have hupper := degree_upper hu.le
  unfold u at hupper
  exact ⟨hpos, by linarith⟩
theorem rows_identity (N : ℝ) :
    2 * (rows N : ℝ) = (degree N : ℝ) ^ 2 + 3 * (degree N : ℝ) := by
  have hc := congrArg (fun n : ℕ => (n : ℝ)) (corridorInterpolationRowCount_succ (degree N))
  simp only [Nat.cast_add, Nat.cast_one, Nat.cast_choose_two, Nat.cast_ofNat] at hc
  unfold rows
  nlinarith
theorem rows_bounds {N : ℝ} (hL : 1 ≤ L N) :
    1 ≤ rows N ∧ (rows N : ℝ) ≤ 20000000 * L N ^ 2 := by
  obtain ⟨hd, hdUpper⟩ := degree_bounds hL
  have hdReal : (1 : ℝ) ≤ degree N := by exact_mod_cast hd
  have hidentity := rows_identity N
  have hdsq := pow_le_pow_left₀ (Nat.cast_nonneg (degree N)) hdUpper 2
  have hLsq : L N ≤ L N ^ 2 := by nlinarith
  have hrReal : (1 : ℝ) ≤ rows N := by nlinarith [sq_nonneg ((degree N : ℝ) - 1)]
  refine ⟨by exact_mod_cast hrReal, ?_⟩
  nlinarith
theorem eventually_C_mul_L_pow_lt_ell (C : ℝ) (k : ℕ) :
    ∀ᶠ N : ℝ in atTop, C * L N ^ k < ell N := by
  have ht := (Real.tendsto_exp_div_pow_atTop k).comp L_tendsto
  filter_upwards [ht.eventually_gt_atTop C, eventually_large_domain] with N h hdom
  change C < Real.exp (L N) / L N ^ k at h
  rw [exp_L (zero_lt_one.trans_le hdom.2.1)] at h
  exact (lt_div_iff₀ (pow_pos (zero_lt_one.trans_le hdom.2.2) k)).mp h
end
end E1212DirK.CorridorScale
end AlgebraicCorridorScales

section AlgebraicCorridorAngularScales
namespace E1212DirK.CorridorScale
noncomputable section
open Filter
theorem decay_exponent_tendsto :
    Tendsto (fun N : ℝ => ell N / (20000 * L N)) atTop atTop := by
  apply tendsto_atTop.mpr
  intro C
  filter_upwards [eventually_large_domain,
    eventually_C_mul_L_pow_lt_ell (C * 20000) 1] with N hdom hbound
  have hL : 0 < L N := zero_lt_one.trans_le hdom.2.2
  apply (le_div_iff₀ (mul_pos (by norm_num) hL)).mpr
  simpa only [pow_one, mul_assoc] using hbound.le
theorem rho_tendsto_zero : Tendsto rho atTop (nhds 0) := by
  have h := Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp decay_exponent_tendsto)
  change Tendsto (fun N : ℝ => Real.exp (-ell N / (20000 * L N))) atTop (nhds 0)
  simpa only [Function.comp_def, neg_div] using h
theorem eventually_root_error_le_rho_sq :
    ∀ᶠ N : ℝ in atTop, N ^ ((-1 : ℝ) / (2 * (degree N : ℝ))) ≤ rho N ^ 2 := by
  filter_upwards [eventually_large_domain] with N hdom
  have hN : 0 < N := zero_lt_one.trans hdom.1
  have hL : 0 < L N := zero_lt_one.trans_le hdom.2.2
  have hd : 0 < (degree N : ℝ) := by
    exact_mod_cast (show 0 < degree N from (degree_bounds hdom.2.2).1)
  have hden : 2 * (degree N : ℝ) ≤ 10000 * L N := by
    linarith [(degree_bounds hdom.2.2).2]
  have hcompare : ell N / (10000 * L N) ≤ ell N / (2 * (degree N : ℝ)) :=
    div_le_div_of_nonneg_left (zero_le_one.trans hdom.2.1)
      (mul_pos (by norm_num) hd) hden
  rw [Real.rpow_def_of_pos hN, rho, pow_two, ← Real.exp_add]
  apply Real.exp_le_exp.mpr
  change ell N * ((-1 : ℝ) / (2 * (degree N : ℝ))) ≤
    -ell N / (20000 * L N) + -ell N / (20000 * L N)
  have e1 : ell N * ((-1 : ℝ) / (2 * (degree N : ℝ))) = -(ell N / (2 * (degree N : ℝ))) := by
    ring
  have e2 : -ell N / (20000 * L N) + -ell N / (20000 * L N) = -(ell N / (10000 * L N)) := by
    ring
  rw [e1, e2]
  exact neg_le_neg hcompare
end
end E1212DirK.CorridorScale
end AlgebraicCorridorAngularScales

section AlgebraicCorridorExceptionalSet
namespace E1212DirK.CorridorScale
noncomputable section
open Set MeasureTheory Polynomial Filter
def rootNeighborhood (roots : Finset Real) (δ : Real) : Set Real :=
  ⋃ β : roots, Ioo ((β : Real) - δ) ((β : Real) + δ)
theorem rootNeighborhood_measure_le (roots : Finset Real) {δ : Real} (hδ : 0 ≤ δ) :
    volume (rootNeighborhood roots δ) ≤
      ∑ β : roots, ENNReal.ofReal (2 * δ) := by
  unfold rootNeighborhood
  calc
    volume (⋃ β : roots, Ioo ((β : Real) - δ) ((β : Real) + δ)) ≤
        ∑ β : roots, volume (Ioo ((β : Real) - δ) ((β : Real) + δ)) :=
      measure_iUnion_fintype_le volume _
    _ = ∑ β : roots, ENNReal.ofReal (2 * δ) := by
      apply Finset.sum_congr rfl
      intro β _
      rw [Real.volume_Ioo]
      congr 1
      ring
theorem ae_eventually_outside_exceptional_sets
    (sets : Nat → Set Real)
    (hsum : (∑' n, volume (sets n)) ≠ (⊤ : ENNReal)) :
    (∀ᵐ α ∂ volume, ∀ᶠ n : Nat in atTop, α ∉ sets n) :=
  MeasureTheory.ae_eventually_notMem hsum
end
end E1212DirK.CorridorScale
end AlgebraicCorridorExceptionalSet

section AlgebraicCorridorPolynomialFamily
namespace E1212DirK.CorridorScale
noncomputable section
open Set MeasureTheory Polynomial
abbrev BoundedIntegerCoefficient (H : ℕ) :=
  {a : ℤ // a ∈ Finset.Icc (-H : ℤ) H}
abbrev BoundedIntegerCoefficientVector (d H : ℕ) :=
  Fin (d + 1) → BoundedIntegerCoefficient H
noncomputable def boundedIntegerPolynomial
    (d H : ℕ) (v : BoundedIntegerCoefficientVector d H) : Polynomial ℝ :=
  Polynomial.ofFn (d + 1) (fun i => ((v i).1 : ℝ))
noncomputable def boundedIntegerPolynomialFamily
    (d H : ℕ) : Finset (Polynomial ℝ) :=
  (Finset.univ : Finset (BoundedIntegerCoefficientVector d H)).image
    (boundedIntegerPolynomial d H)
noncomputable def nonzeroBoundedIntegerPolynomialFamily
    (d H : ℕ) : Finset (Polynomial ℝ) :=
  (boundedIntegerPolynomialFamily d H).filter (fun p => p ≠ 0)
theorem boundedIntegerCoefficient_card (H : ℕ) :
    Fintype.card (BoundedIntegerCoefficient H) = 2 * H + 1 := by
  rw [Fintype.card_coe, Int.card_Icc]
  have heq : (H : ℤ) + 1 - -(H : ℤ) = ((2 * H + 1 : ℕ) : ℤ) := by
    norm_num
    omega
  rw [heq]
  rw [Int.toNat_natCast]
theorem boundedIntegerCoefficientVector_card (d H : ℕ) :
    Fintype.card (BoundedIntegerCoefficientVector d H) =
      (2 * H + 1) ^ (d + 1) := by
  rw [Fintype.card_fun, Fintype.card_fin, boundedIntegerCoefficient_card]
theorem boundedIntegerPolynomialFamily_card_le (d H : ℕ) :
    (boundedIntegerPolynomialFamily d H).card ≤ (2 * H + 1) ^ (d + 1) := by
  calc
    (boundedIntegerPolynomialFamily d H).card ≤
        (Finset.univ : Finset (BoundedIntegerCoefficientVector d H)).card :=
      Finset.card_image_le
    _ = Fintype.card (BoundedIntegerCoefficientVector d H) := by simp
    _ = (2 * H + 1) ^ (d + 1) := boundedIntegerCoefficientVector_card d H
theorem nonzeroBoundedIntegerPolynomialFamily_card_le (d H : ℕ) :
    (nonzeroBoundedIntegerPolynomialFamily d H).card ≤ (2 * H + 1) ^ (d + 1) := by
  exact (Finset.card_filter_le _ _).trans (boundedIntegerPolynomialFamily_card_le d H)
theorem boundedIntegerPolynomial_natDegree_le
    {d H : ℕ} {p : Polynomial ℝ}
    (hp : p ∈ boundedIntegerPolynomialFamily d H) :
    p.natDegree ≤ d := by
  obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hp
  have hlt : (boundedIntegerPolynomial d H v).natDegree < d + 1 := by
    exact Polynomial.ofFn_natDegree_lt (n := d + 1) (by omega)
      (fun i => ((v i).1 : ℝ))
  exact Nat.le_of_lt_succ (by simpa [Nat.succ_eq_add_one] using hlt)
theorem nonzeroBoundedIntegerPolynomial_natDegree_le
    {d H : ℕ} {p : Polynomial ℝ}
    (hp : p ∈ nonzeroBoundedIntegerPolynomialFamily d H) :
    p.natDegree ≤ d := by
  exact boundedIntegerPolynomial_natDegree_le
    (Finset.mem_filter.mp hp).1
theorem boundedIntegerPolynomialFamily_mem_of_int
    {d H : ℕ} {p : Polynomial ℤ}
    (hdeg : p.natDegree ≤ d)
    (hcoeff : ∀ i, i ≤ d → |p.coeff i| ≤ (H : ℤ)) :
    Polynomial.map (Int.castRingHom ℝ) p ∈ boundedIntegerPolynomialFamily d H := by
  let v : BoundedIntegerCoefficientVector d H := fun i =>
    ⟨p.coeff i.1, by
      rw [Finset.mem_Icc]
      have hi : i.1 ≤ d := by omega
      have habs := hcoeff i.1 hi
      exact (abs_le.mp habs)⟩
  have hv : v ∈ (Finset.univ : Finset (BoundedIntegerCoefficientVector d H)) :=
    Finset.mem_univ v
  apply Finset.mem_image.mpr
  refine ⟨v, hv, ?_⟩
  apply Polynomial.ext
  intro n
  by_cases hn : n < d + 1
  · simp [boundedIntegerPolynomial, Polynomial.coeff_map, hn, v]
  · have hpn : p.coeff n = 0 := by
      apply Polynomial.coeff_eq_zero_of_natDegree_lt
      omega
    simp [boundedIntegerPolynomial, Polynomial.coeff_map,
      Nat.le_of_not_gt hn, hpn]
theorem nonzeroBoundedIntegerPolynomialFamily_mem_of_int
    {d H : ℕ} {p : Polynomial ℤ}
    (hp : p ≠ 0) (hdeg : p.natDegree ≤ d)
    (hcoeff : ∀ i, i ≤ d → |p.coeff i| ≤ (H : ℤ)) :
    Polynomial.map (Int.castRingHom ℝ) p ∈
      nonzeroBoundedIntegerPolynomialFamily d H := by
  apply Finset.mem_filter.mpr
  refine ⟨boundedIntegerPolynomialFamily_mem_of_int hdeg hcoeff, ?_⟩
  intro hmap
  apply hp
  apply Polynomial.map_injective (Int.castRingHom ℝ) Int.cast_injective
  simpa using hmap
end
end E1212DirK.CorridorScale
end AlgebraicCorridorPolynomialFamily

section AlgebraicCorridorLowDegreeScale
namespace E1212DirK.CorridorScale
noncomputable section
open Filter
def homogeneousNumerator (N : ℝ) : ℝ :=
  2 * ((rows N : ℝ) + 1) * (2 : ℝ) ^ degree N * (height N : ℝ)
theorem log_height_le {N : ℝ} (hL : 1 ≤ L N) :
    Real.log (height N : ℝ) ≤ 2 * L N ^ 6 := by
  have hpow : (1 : ℝ) ≤ L N ^ 6 := one_le_pow₀ hL
  have hexp1 := Real.add_one_le_exp (L N ^ 6)
  have hceil : (height N : ℝ) ≤ Real.exp (L N ^ 6) + 1 :=
    (Nat.ceil_lt_add_one (Real.exp_pos _).le).le
  have hh0 : (0 : ℝ) < height N := (Real.exp_pos _).trans_le (Nat.le_ceil _)
  have hu : (height N : ℝ) ≤ 2 * Real.exp (L N ^ 6) := by linarith
  have hlog := Real.log_le_log hh0 hu
  rw [Real.log_mul (by norm_num : (2 : ℝ) ≠ 0) (Real.exp_ne_zero _), Real.log_exp] at hlog
  have htwo := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
  linarith
theorem homogeneousNumerator_pos (N : ℝ) : 0 < homogeneousNumerator N := by
  have hh0 : (0 : ℝ) < height N := (Real.exp_pos _).trans_le (Nat.le_ceil _)
  unfold homogeneousNumerator
  positivity
theorem log_homogeneousNumerator_le {N : ℝ} (hL : 1 ≤ L N) :
    Real.log (homogeneousNumerator N) ≤ 30000000 * L N ^ 6 := by
  have hrp : (0 : ℝ) < (rows N : ℝ) + 1 := by positivity
  have hhp : (0 : ℝ) < height N := (Real.exp_pos _).trans_le (Nat.le_ceil _)
  have ht : (2 : ℝ) ≠ 0 := by norm_num
  have hpow : (2 : ℝ) ^ degree N ≠ 0 := pow_ne_zero _ ht
  have htwo := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
  have hcard := Real.log_le_sub_one_of_pos hrp
  have hheight := log_height_le hL
  have hrows := (rows_bounds hL).2
  have hdegree := (degree_bounds hL).2
  have hd0 : (0 : ℝ) ≤ degree N := Nat.cast_nonneg _
  have hdlog : (degree N : ℝ) * Real.log 2 ≤ (degree N : ℝ) := by
    have h := mul_le_mul_of_nonneg_left htwo hd0
    nlinarith
  have hL16 : L N ≤ L N ^ 6 := by
    simpa only [pow_one] using (pow_le_pow_right₀ hL (by norm_num : 1 ≤ 6))
  have hL26 : L N ^ 2 ≤ L N ^ 6 := pow_le_pow_right₀ hL (by norm_num)
  have hL06 : (1 : ℝ) ≤ L N ^ 6 := one_le_pow₀ hL
  rw [homogeneousNumerator,
    Real.log_mul (mul_ne_zero (mul_ne_zero ht hrp.ne') hpow) hhp.ne',
    Real.log_mul (mul_ne_zero ht hrp.ne') hpow, Real.log_mul ht hrp.ne', Real.log_pow]
  nlinarith
theorem eventually_low_degree_error_le :
    ∀ᶠ N : ℝ in atTop, homogeneousNumerator N / N ≤ N ^ ((-1 : ℝ) / 2) := by
  filter_upwards [eventually_large_domain,
    eventually_C_mul_L_pow_lt_ell 60000000 6] with N hdom hsmall
  have hN : 0 < N := zero_lt_one.trans hdom.1
  have hlog : Real.log (homogeneousNumerator N) < ell N / 2 := by
    have hbound := log_homogeneousNumerator_le hdom.2.2
    linarith
  have hnum : homogeneousNumerator N < N ^ ((1 : ℝ) / 2) := by
    have h := (Real.log_lt_iff_lt_exp (homogeneousNumerator_pos N)).mp hlog
    convert h using 1
    rw [Real.rpow_def_of_pos hN]
    congr 1
    unfold ell
    ring
  have hpower : N ^ ((-1 : ℝ) / 2) * N = N ^ ((1 : ℝ) / 2) := by
    calc
      _ = N ^ ((-1 : ℝ) / 2) * N ^ (1 : ℝ) := by rw [Real.rpow_one]
      _ = N ^ (((-1 : ℝ) / 2) + 1) := (Real.rpow_add hN _ _).symm
      _ = _ := by congr 1; norm_num
  apply (div_le_iff₀ hN).mpr
  rw [hpower]
  exact hnum.le
end
end E1212DirK.CorridorScale
end AlgebraicCorridorLowDegreeScale

section AlgebraicCorridorComplexExceptionalSet
namespace E1212DirK.CorridorScale
noncomputable section
open Set MeasureTheory Polynomial
def complexRootRealParts (p : Polynomial ℝ) : Finset ℝ :=
  ((p.map (algebraMap ℝ ℂ)).roots.toFinset).image Complex.re
theorem complexRootRealParts_card_le_natDegree (p : Polynomial ℝ) :
    (complexRootRealParts p).card ≤ p.natDegree := by
  unfold complexRootRealParts
  exact Finset.card_image_le.trans
    ((Multiset.toFinset_card_le _).trans
      (Polynomial.card_roots_map_le_natDegree p))
def complexRootRealPartNeighborhood (p : Polynomial ℝ) (δ : ℝ) : Set ℝ :=
  rootNeighborhood (complexRootRealParts p) δ
theorem complexRootRealPartNeighborhood_measure_le_degree
    (p : Polynomial ℝ) {δ : ℝ} (hδ : 0 ≤ δ) :
    volume (complexRootRealPartNeighborhood p δ) ≤
      (p.natDegree : ℕ) • ENNReal.ofReal (2 * δ) := by
  unfold complexRootRealPartNeighborhood
  calc
    volume (rootNeighborhood (complexRootRealParts p) δ) ≤
        ∑ _β : complexRootRealParts p, ENNReal.ofReal (2 * δ) :=
      rootNeighborhood_measure_le _ hδ
    _ = (complexRootRealParts p).card • ENNReal.ofReal (2 * δ) := by simp
    _ ≤ p.natDegree • ENNReal.ofReal (2 * δ) :=
      nsmul_le_nsmul_left (by positivity) (complexRootRealParts_card_le_natDegree p)
def algebraicCorridorExceptionalSet (N : ℝ) : Set ℝ :=
  ⋃ p : nonzeroBoundedIntegerPolynomialFamily (degree N) (height N),
    complexRootRealPartNeighborhood p.val (4 * rho N)
theorem algebraicCorridorExceptionalSet_measure_le_sum (N : ℝ) :
    volume (algebraicCorridorExceptionalSet N) ≤
      ∑ p : nonzeroBoundedIntegerPolynomialFamily (degree N) (height N),
        (p.val.natDegree : ℕ) • ENNReal.ofReal (8 * rho N) := by
  unfold algebraicCorridorExceptionalSet
  calc
    volume (⋃ p : nonzeroBoundedIntegerPolynomialFamily (degree N) (height N),
        complexRootRealPartNeighborhood p.val (4 * rho N)) ≤
      ∑ p : nonzeroBoundedIntegerPolynomialFamily (degree N) (height N),
        volume (complexRootRealPartNeighborhood p.val (4 * rho N)) :=
      measure_iUnion_fintype_le volume _
    _ ≤ ∑ p : nonzeroBoundedIntegerPolynomialFamily (degree N) (height N),
        (p.val.natDegree : ℕ) • ENNReal.ofReal (8 * rho N) := by
      apply Finset.sum_le_sum
      intro p hp
      simpa only [show 2 * (4 * rho N) = 8 * rho N by ring] using
        complexRootRealPartNeighborhood_measure_le_degree p.val
          (show 0 ≤ 4 * rho N by unfold rho; positivity)
theorem algebraicCorridorExceptionalSet_measure_le (N : ℝ) :
    volume (algebraicCorridorExceptionalSet N) ≤
      ((degree N : ℕ) *
        (nonzeroBoundedIntegerPolynomialFamily
          (degree N) (height N)).card : ℕ) •
        ENNReal.ofReal (8 * rho N) := by
  refine (algebraicCorridorExceptionalSet_measure_le_sum N).trans ?_
  calc
    (∑ p : nonzeroBoundedIntegerPolynomialFamily (degree N) (height N),
        (p.val.natDegree : ℕ) • ENNReal.ofReal (8 * rho N)) ≤
      ∑ _p : nonzeroBoundedIntegerPolynomialFamily (degree N) (height N),
        (degree N : ℕ) • ENNReal.ofReal (8 * rho N) := by
      apply Finset.sum_le_sum
      intro p hp
      exact nsmul_le_nsmul_left (by positivity)
        (nonzeroBoundedIntegerPolynomial_natDegree_le p.property)
    _ = ((degree N : ℕ) *
        (nonzeroBoundedIntegerPolynomialFamily
          (degree N) (height N)).card : ℕ) •
        ENNReal.ofReal (8 * rho N) := by
      have hcard : (Finset.univ : Finset
          (nonzeroBoundedIntegerPolynomialFamily
            (degree N) (height N))).card =
          (nonzeroBoundedIntegerPolynomialFamily
            (degree N) (height N)).card := by
        rw [Finset.card_univ, Fintype.card_coe]
      simp only [Finset.sum_const, hcard, nsmul_eq_mul, Nat.cast_mul]
      ac_rfl
def algebraicCorridorExceptionalMajorant (N : ℝ) : ℝ :=
  8 * rho N * (degree N : ℝ) *
    (((2 * height N + 1) ^ (degree N + 1) : ℕ) : ℝ)
theorem algebraicCorridorExceptionalSet_measure_le_ofReal (N : ℝ) :
    volume (algebraicCorridorExceptionalSet N) ≤
      ENNReal.ofReal (algebraicCorridorExceptionalMajorant N) := by
  have hfamily := nonzeroBoundedIntegerPolynomialFamily_card_le
    (degree N) (height N)
  have hcoeff : degree N *
      (nonzeroBoundedIntegerPolynomialFamily
        (degree N) (height N)).card ≤
      degree N * (2 * height N + 1) ^ (degree N + 1) :=
    Nat.mul_le_mul_left (degree N) hfamily
  have hmeasure := algebraicCorridorExceptionalSet_measure_le N
  refine hmeasure.trans ((nsmul_le_nsmul_left
    (by positivity : (0 : ENNReal) ≤ ENNReal.ofReal (8 * rho N)) hcoeff).trans ?_)
  unfold algebraicCorridorExceptionalMajorant
  rw [nsmul_eq_mul]
  apply le_of_eq
  rw [show 8 * rho N * (degree N : ℝ) *
      (((2 * height N + 1) ^ (degree N + 1) : ℕ) : ℝ) =
      ((degree N * (2 * height N + 1) ^ (degree N + 1) : ℕ) : ℝ) *
        (8 * rho N) by push_cast; ring,
    ENNReal.ofReal_mul (by positivity :
      0 ≤ ((degree N * (2 * height N + 1) ^ (degree N + 1) : ℕ) : ℝ)),
    ENNReal.ofReal_natCast]
theorem eventually_algebraicCorridorExceptionalMajorant_le_exp_decay :
    ∀ᶠ N : ℝ in Filter.atTop,
      algebraicCorridorExceptionalMajorant N ≤
        Real.exp (-ell N / (40000 * L N)) := by
  filter_upwards [eventually_large_domain,
    eventually_C_mul_L_pow_lt_ell 1200000000 8] with N hdom hLsmall
  have hellPos : 0 < ell N := zero_lt_one.trans_le hdom.2.1
  have hLPos : 0 < L N := zero_lt_one.trans_le hdom.2.2
  have hdPos : (0 : ℝ) < degree N := by
    exact_mod_cast (degree_bounds hdom.2.2).1
  have hdUpper := (degree_bounds hdom.2.2).2
  have hhPos : (0 : ℝ) < height N := by
    exact_mod_cast (show 0 < height N from
      Nat.ceil_pos.mpr (Real.exp_pos (L N ^ 6)))
  have hhOne : (1 : ℝ) ≤ height N := by
    exact_mod_cast (show 1 ≤ height N from Nat.one_le_iff_ne_zero.mpr
      (by exact_mod_cast hhPos.ne'))
  have hrhoPos : 0 < rho N := by unfold rho; positivity
  have hfamilyBasePos : (0 : ℝ) < 2 * height N + 1 := by positivity
  have hfamilyPowPos : (0 : ℝ) <
      (((2 * height N + 1) ^ (degree N + 1) : ℕ) : ℝ) := by positivity
  have hlogEight : Real.log (8 : ℝ) ≤ 7 := by
    have h := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 8)
    norm_num at h
    exact h
  have hlogDegree : Real.log (degree N : ℝ) ≤ 5000 * L N := by
    have hlog := Real.log_le_sub_one_of_pos hdPos
    linarith
  have hheightLog := log_height_le hdom.2.2
  have hbaseLe : (2 * height N + 1 : ℕ) ≤ (3 : ℝ) * height N := by
    push_cast
    linarith
  push_cast at hbaseLe
  have hlogBase : Real.log (2 * (height N : ℝ) + 1) ≤
      4 * L N ^ 6 := by
    have hlogMono := Real.log_le_log hfamilyBasePos hbaseLe
    rw [Real.log_mul (by norm_num : (3 : ℝ) ≠ 0) hhPos.ne'] at hlogMono
    have hlogThree := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 3)
    norm_num at hlogThree
    have hLsix : (1 : ℝ) ≤ L N ^ 6 := one_le_pow₀ hdom.2.2
    calc
      Real.log (2 * (height N : ℝ) + 1) ≤
          Real.log 3 + Real.log (height N : ℝ) := hlogMono
      _ ≤ 2 + 2 * L N ^ 6 := add_le_add hlogThree hheightLog
      _ ≤ 4 * L N ^ 6 := by nlinarith
  have hlogBaseNonneg : 0 ≤ Real.log (2 * (height N : ℝ) + 1) :=
    Real.log_nonneg (by exact_mod_cast (show 1 ≤ 2 * height N + 1 by omega))
  have hdSucc : ((degree N + 1 : ℕ) : ℝ) ≤ 5000 * L N + 1 := by
    push_cast
    linarith
  have hdegreeHeight : ((degree N + 1 : ℕ) : ℝ) *
      Real.log (2 * (height N : ℝ) + 1) ≤
        (5000 * L N + 1) * (4 * L N ^ 6) :=
    mul_le_mul hdSucc hlogBase hlogBaseNonneg (by positivity)
  have hpositive : Real.log (8 : ℝ) + Real.log (degree N : ℝ) +
      ((degree N + 1 : ℕ) : ℝ) *
        Real.log (2 * (height N : ℝ) + 1) ≤
      30000 * L N ^ 7 := by
    nlinarith [pow_le_pow_right₀ hdom.2.2 (by norm_num : 1 ≤ 7),
      pow_le_pow_right₀ hdom.2.2 (by norm_num : 6 ≤ 7)]
  have habsorb : 30000 * L N ^ 7 ≤ ell N / (40000 * L N) := by
    apply (le_div_iff₀ (by positivity : 0 < 40000 * L N)).mpr
    have hLsmall' : 1200000000 * L N ^ 8 < ell N := by
      simpa using hLsmall
    nlinarith [show 30000 * L N ^ 7 * (40000 * L N) =
      1200000000 * L N ^ 8 by ring]
  have hlogMajorant : Real.log (algebraicCorridorExceptionalMajorant N) ≤
      -ell N / (40000 * L N) := by
    unfold algebraicCorridorExceptionalMajorant rho
    push_cast
    have hrealPowPos : 0 < (2 * (height N : ℝ) + 1) ^ (degree N + 1) :=
      pow_pos hfamilyBasePos _
    rw [Real.log_mul (mul_ne_zero (mul_ne_zero (by norm_num : (8 : ℝ) ≠ 0)
          (Real.exp_ne_zero _)) hdPos.ne') hrealPowPos.ne',
      Real.log_mul (mul_ne_zero (by norm_num : (8 : ℝ) ≠ 0)
          (Real.exp_ne_zero _)) hdPos.ne',
      Real.log_mul (by norm_num : (8 : ℝ) ≠ 0) (Real.exp_ne_zero _),
      Real.log_exp, Real.log_pow]
    calc
      Real.log 8 + -ell N / (20000 * L N) + Real.log (degree N : ℝ) +
          ((degree N + 1 : ℕ) : ℝ) *
            Real.log (2 * (height N : ℝ) + 1) =
        -ell N / (20000 * L N) +
          (Real.log 8 + Real.log (degree N : ℝ) +
            ((degree N + 1 : ℕ) : ℝ) *
              Real.log (2 * (height N : ℝ) + 1)) := by ring
      _ ≤ -ell N / (20000 * L N) + 30000 * L N ^ 7 :=
        by simpa [add_comm, add_left_comm, add_assoc] using
          add_le_add_left hpositive (-ell N / (20000 * L N))
      _ ≤ -ell N / (20000 * L N) + ell N / (40000 * L N) :=
        by simpa [add_comm] using
          add_le_add_left habsorb (-ell N / (20000 * L N))
      _ = -ell N / (40000 * L N) := by
        field_simp [hLPos.ne']
        ring
  have hmajorantPos : 0 < algebraicCorridorExceptionalMajorant N := by
    unfold algebraicCorridorExceptionalMajorant
    positivity
  have hexp := Real.exp_le_exp.mpr hlogMajorant
  rw [Real.exp_log hmajorantPos] at hexp
  exact hexp
theorem complex_root_realPart_mem_exceptional
    {N : ℝ} {p : Polynomial ℝ}
    (hp : p ∈ nonzeroBoundedIntegerPolynomialFamily (degree N) (height N))
    {β : ℂ} (hβ : β ∈ (p.map (algebraMap ℝ ℂ)).roots)
    {α : ℝ} (hnear : |α - β.re| < 4 * rho N) :
    α ∈ algebraicCorridorExceptionalSet N := by
  unfold algebraicCorridorExceptionalSet
  rw [Set.mem_iUnion]
  refine ⟨⟨p, hp⟩, ?_⟩
  unfold complexRootRealPartNeighborhood rootNeighborhood
  rw [Set.mem_iUnion]
  let root : complexRootRealParts p :=
    ⟨β.re, Finset.mem_image.mpr
      ⟨β, Multiset.mem_toFinset.mpr hβ, rfl⟩⟩
  refine ⟨root, ?_⟩
  simp only [Set.mem_Ioo]
  rw [abs_lt] at hnear
  constructor <;> linarith
end
end E1212DirK.CorridorScale
end AlgebraicCorridorComplexExceptionalSet

section AlgebraicCorridorSparsePolynomial
namespace E1212DirK
noncomputable section
open scoped BigOperators
def corridorPolynomialHeight (H : MvPolynomial (Fin 2) ℤ) : ℕ :=
  H.support.sup fun e => (MvPolynomial.coeff e H).natAbs
theorem corridorPolynomialHeight_le_of_coeff_bound
    (H : MvPolynomial (Fin 2) ℤ) {B : ℝ} (hB : 0 ≤ B)
    (hcoeff : ∀ e, |((MvPolynomial.coeff e H : ℤ) : ℝ)| ≤ B) :
    (corridorPolynomialHeight H : ℝ) ≤ B := by
  have hsup (s : Finset (Fin 2 →₀ ℕ)) :
      ((s.sup (fun e => (MvPolynomial.coeff e H).natAbs) : ℕ) : ℝ) ≤ B := by
    induction s using Finset.induction_on with
    | empty => simpa using hB
    | @insert a s ha ih =>
      rw [Finset.sup_insert, Nat.cast_max]
      apply max_le
      · simpa only [Nat.cast_natAbs, Int.cast_abs] using hcoeff a
      · exact ih
  exact hsup H.support
end
end E1212DirK
end AlgebraicCorridorSparsePolynomial

section Target
namespace E1212DirK
structure LatticePoint where
  x : Nat
  y : Nat
deriving DecidableEq, Repr
end E1212DirK
end Target

section AlgebraicCorridorTarget
namespace E1212DirK
open Filter MeasureTheory
def algebraicCorridorSlopeInterval : Set ℝ :=
  Set.Ioo (4 / 3 : ℝ) (5 / 3 : ℝ)
end E1212DirK
end AlgebraicCorridorTarget

section DirectionDefs
namespace E1212DirK.CorridorScale
noncomputable section
def dyadicScale (j : ℕ) : ℝ := (2 : ℝ) ^ j
def directionCorridor (N α : ℝ) (p : LatticePoint) : Prop :=
  N / 2 ≤ (p.x : ℝ) ∧ (p.x : ℝ) ≤ 4 * N ∧
  N / 2 ≤ (p.y : ℝ) ∧ (p.y : ℝ) ≤ 4 * N ∧
  |(p.x : ℝ) / (p.y : ℝ) - α| ≤ rho N
def DirectionAvoidance (N α : ℝ) : Prop :=
  ∀ p : LatticePoint, directionCorridor N α p →
    ∀ F : MvPolynomial (Fin 2) ℤ, F ≠ 0 →
      F.totalDegree ≤ degree N → corridorPolynomialHeight F ≤ height N →
      MvPolynomial.eval ![(p.x : ℤ), (p.y : ℤ)] F ≠ 0
end
end E1212DirK.CorridorScale
end DirectionDefs

section AlgebraicCorridorExceptionalSummable
namespace E1212DirK.CorridorScale
noncomputable section
open Filter MeasureTheory
theorem ell_dyadicScale (j : ℕ) :
    ell (dyadicScale j) = (j : ℝ) * Real.log 2 := by
  unfold ell dyadicScale
  rw [Real.log_pow]
theorem eventually_dyadic_decay_le_cube :
    ∀ᶠ j : ℕ in atTop,
      Real.exp (-ell (dyadicScale j) /
          (40000 * L (dyadicScale j))) ≤
        (1 : ℝ) / (j + 1 : ℕ) ^ 3 := by
  have hlittle := isLittleO_log_rpow_rpow_atTop 2
    (show (0 : ℝ) < 1 by norm_num)
  have heps : (0 : ℝ) < 1 / 480000 := by norm_num
  have hboundReal := hlittle.bound heps
  have hshift : Tendsto (fun j : ℕ => ((j + 1 : ℕ) : ℝ)) atTop atTop := by
    exact tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1)
  have hbound := hshift.eventually hboundReal
  filter_upwards [hbound, eventually_ge_atTop (4 : ℕ)] with j hsmall hj
  have hjPos : (0 : ℝ) < j := by exact_mod_cast (show 0 < j by omega)
  have hjOne : (1 : ℝ) < (j + 1 : ℕ) := by exact_mod_cast (show 1 < j + 1 by omega)
  have hlogJPos : 0 < Real.log ((j + 1 : ℕ) : ℝ) := Real.log_pos hjOne
  have hlogTwoPos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlogTwoHalf : (1 / 2 : ℝ) < Real.log 2 :=
    (by norm_num : (1 / 2 : ℝ) < 0.6931471803).trans Real.log_two_gt_d9
  have hlogTwoOne : Real.log 2 ≤ 1 := by
    have h := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
    norm_num at h
    exact h
  have hell : ell (dyadicScale j) = (j : ℝ) * Real.log 2 := ell_dyadicScale j
  have hellPos : 0 < ell (dyadicScale j) := by rw [hell]; positivity
  have hellOne : 1 < ell (dyadicScale j) := by
    rw [hell]
    have hmul := mul_lt_mul_of_pos_left hlogTwoHalf hjPos
    have hjR : (4 : ℝ) ≤ j := by exact_mod_cast hj
    nlinarith
  have hLPos : 0 < L (dyadicScale j) := by
    unfold L
    exact Real.log_pos hellOne
  have hLUpper : L (dyadicScale j) ≤ Real.log ((j + 1 : ℕ) : ℝ) := by
    unfold L
    apply Real.log_le_log hellPos
    rw [hell]
    have hjLe : (j : ℝ) ≤ (j + 1 : ℕ) := by norm_num
    nlinarith
  rw [Real.rpow_two] at hsmall
  have hleftNorm : ‖Real.log ((j + 1 : ℕ) : ℝ) ^ 2‖ =
      Real.log ((j + 1 : ℕ) : ℝ) ^ 2 :=
    Real.norm_of_nonneg (sq_nonneg _)
  have hrightNorm : ‖(((j + 1 : ℕ) : ℝ) ^ (1 : ℝ))‖ =
      ((j + 1 : ℕ) : ℝ) := by
    rw [Real.rpow_one]
    exact Real.norm_of_nonneg (by positivity)
  rw [hleftNorm, hrightNorm] at hsmall
  have hlogSq : 240000 * Real.log ((j + 1 : ℕ) : ℝ) ^ 2 ≤ (j : ℝ) := by
    have hjShift : ((j + 1 : ℕ) : ℝ) ≤ 2 * (j : ℝ) := by
      push_cast
      nlinarith
    nlinarith
  have hellLower : 120000 * Real.log ((j + 1 : ℕ) : ℝ) ^ 2 ≤
      ell (dyadicScale j) := by
    rw [hell]
    nlinarith
  have hratio : 3 * Real.log ((j + 1 : ℕ) : ℝ) ≤
      ell (dyadicScale j) / (40000 * L (dyadicScale j)) := by
    apply (le_div_iff₀ (by positivity : 0 < 40000 * L (dyadicScale j))).mpr
    have hmul := mul_le_mul_of_nonneg_left hLUpper
      (mul_nonneg (by norm_num : (0 : ℝ) ≤ 120000) hlogJPos.le)
    nlinarith
  have hexp := Real.exp_le_exp.mpr (neg_le_neg hratio)
  calc
    Real.exp (-ell (dyadicScale j) / (40000 * L (dyadicScale j))) ≤
        Real.exp (-3 * Real.log ((j + 1 : ℕ) : ℝ)) := by
      convert hexp using 1 <;> ring
    _ = (1 : ℝ) / (j + 1 : ℕ) ^ 3 := by
      have hpow : Real.exp (3 * Real.log ((j + 1 : ℕ) : ℝ)) =
          (((j + 1 : ℕ) : ℝ) ^ 3) := by
        calc
          Real.exp (3 * Real.log ((j + 1 : ℕ) : ℝ)) =
              Real.exp (Real.log ((j + 1 : ℕ) : ℝ)) ^ 3 :=
            Real.exp_nat_mul _ 3
          _ = _ := by rw [Real.exp_log (by positivity)]
      rw [show -3 * Real.log ((j + 1 : ℕ) : ℝ) =
          -(3 * Real.log ((j + 1 : ℕ) : ℝ)) by ring,
        Real.exp_neg, hpow]
      push_cast
      ring
theorem summable_dyadic_exceptionalMajorant :
    Summable (fun j : ℕ => algebraicCorridorExceptionalMajorant
      (dyadicScale j)) := by
  have hdecay := (show Tendsto dyadicScale atTop atTop by
    unfold dyadicScale
    exact tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1 : ℝ) < 2)).eventually
      eventually_algebraicCorridorExceptionalMajorant_le_exp_decay
  have hcube := eventually_dyadic_decay_le_cube
  have hmajorant : ∀ᶠ j : ℕ in atTop,
      ‖algebraicCorridorExceptionalMajorant (dyadicScale j)‖ ≤
        (1 : ℝ) / (j + 1 : ℕ) ^ 3 := by
    filter_upwards [hdecay, hcube] with j hdecay hcube
    rw [Real.norm_of_nonneg (by
      unfold algebraicCorridorExceptionalMajorant rho
      positivity)]
    exact hdecay.trans hcube
  have hpseries : Summable (fun j : ℕ => (1 : ℝ) / (j + 1 : ℕ) ^ 3) := by
    simpa [one_div] using (summable_nat_add_iff 1).mpr
      (Real.summable_one_div_nat_pow.mpr (by norm_num : 1 < 3))
  exact hpseries.of_norm_bounded_eventually_nat hmajorant
theorem dyadic_exceptional_measure_tsum_ne_top :
    (∑' j : ℕ, volume (algebraicCorridorExceptionalSet (dyadicScale j))) ≠
      (⊤ : ENNReal) := by
  have hmajorantTop :
      (∑' j : ℕ, ENNReal.ofReal
        (algebraicCorridorExceptionalMajorant (dyadicScale j))) ≠
        (⊤ : ENNReal) :=
    summable_dyadic_exceptionalMajorant.tsum_ofReal_ne_top
  apply ne_top_of_le_ne_top hmajorantTop
  apply ENNReal.tsum_le_tsum
  intro j
  exact algebraicCorridorExceptionalSet_measure_le_ofReal _
theorem ae_eventually_outside_dyadic_algebraicCorridorExceptionalSet :
    ∀ᵐ α : ℝ ∂volume, ∀ᶠ j : ℕ in atTop,
      α ∉ algebraicCorridorExceptionalSet (dyadicScale j) :=
  ae_eventually_outside_exceptional_sets
    (fun j => algebraicCorridorExceptionalSet (dyadicScale j))
    dyadic_exceptional_measure_tsum_ne_top
end
end E1212DirK.CorridorScale
end AlgebraicCorridorExceptionalSummable

section AlgebraicCorridorCofactors
namespace E1212DirK
noncomputable section
open scoped BigOperators
def corridorBorderMatrix {t : ℕ} (row : Fin (t + 1) → ℤ)
    (A : Matrix (Fin t) (Fin (t + 1)) ℤ) : Matrix (Fin (t + 1)) (Fin (t + 1)) ℤ :=
  Matrix.of (Fin.cons row (fun i => A i) : Fin (t + 1) → Fin (t + 1) → ℤ)
@[simp] theorem corridorBorderMatrix_zero {t : ℕ} (row : Fin (t + 1) → ℤ)
    (A : Matrix (Fin t) (Fin (t + 1)) ℤ) (k : Fin (t + 1)) :
    corridorBorderMatrix row A 0 k = row k := by
  simp [corridorBorderMatrix]
@[simp] theorem corridorBorderMatrix_succ {t : ℕ} (row : Fin (t + 1) → ℤ)
    (A : Matrix (Fin t) (Fin (t + 1)) ℤ) (i : Fin t) (k : Fin (t + 1)) :
    corridorBorderMatrix row A i.succ k = A i k := by
  simp [corridorBorderMatrix]
end
end E1212DirK
end AlgebraicCorridorCofactors

section AlgebraicCorridorMaximalMinor
namespace E1212DirK
noncomputable section
open scoped BigOperators
end
end E1212DirK
end AlgebraicCorridorMaximalMinor

section AlgebraicCorridorInterpolation
namespace E1212DirK
noncomputable section
open scoped BigOperators
end
end E1212DirK
end AlgebraicCorridorInterpolation

section AlgebraicCorridorNegation
namespace E1212DirK
noncomputable section
open scoped BigOperators
def corridorNegateVariables : MvPolynomial (Fin 2) ℤ →+* MvPolynomial (Fin 2) ℤ :=
  MvPolynomial.eval₂Hom MvPolynomial.C (fun i => -MvPolynomial.X i)
@[simp] theorem corridorNegateVariables_C (a : ℤ) :
    corridorNegateVariables (MvPolynomial.C a) = MvPolynomial.C a := by
  simp [corridorNegateVariables]
@[simp] theorem corridorNegateVariables_X (i : Fin 2) :
    corridorNegateVariables (MvPolynomial.X i) = -MvPolynomial.X i := by
  simp [corridorNegateVariables]
end
end E1212DirK
end AlgebraicCorridorNegation

section AlgebraicCorridorValueBound
namespace E1212DirK
noncomputable section
open scoped BigOperators
theorem corridor_coeff_natAbs_le_height (H : MvPolynomial (Fin 2) ℤ) (e : Fin 2 →₀ ℕ) :
    (MvPolynomial.coeff e H).natAbs ≤ corridorPolynomialHeight H := by
  by_cases hz : MvPolynomial.coeff e H = 0
  · simp only [hz, Int.natAbs_zero]
    exact Nat.zero_le _
  · exact Finset.le_sup (f := fun e => (MvPolynomial.coeff e H).natAbs)
      (MvPolynomial.mem_support_iff.mpr hz)
theorem corridor_coeff_abs_le_height (H : MvPolynomial (Fin 2) ℤ) (e : Fin 2 →₀ ℕ) :
    |((MvPolynomial.coeff e H : ℤ) : ℝ)| ≤ (corridorPolynomialHeight H : ℝ) := by
  have hc : ((MvPolynomial.coeff e H).natAbs : ℝ) ≤ (corridorPolynomialHeight H : ℝ) := by
    exact_mod_cast corridor_coeff_natAbs_le_height H e
  simpa only [Nat.cast_natAbs, Int.cast_abs] using hc
theorem corridor_polynomial_eval_abs_le (H : MvPolynomial (Fin 2) ℤ)
    {d : ℕ} {X : ℝ} (hdegree : H.totalDegree ≤ d) (hX : 1 ≤ X)
    (x : Fin 2 → ℤ) (hx : ∀ k, |(x k : ℝ)| ≤ X) :
    |(MvPolynomial.eval x H : ℝ)| ≤
      ((d + 2).choose 2 : ℝ) * (corridorPolynomialHeight H : ℝ) * X ^ d := by
  classical
  have hsupport : H.support ⊆ corridorMonomialExponents d := by
    intro e he
    exact mem_corridorMonomialExponents.mpr ((MvPolynomial.le_totalDegree he).trans hdegree)
  have hsum : MvPolynomial.eval x H =
      ∑ e ∈ H.support, MvPolynomial.coeff e H *
        MvPolynomial.eval x (MvPolynomial.monomial e 1) := by
    rw [MvPolynomial.eval_eq]
    apply Finset.sum_congr rfl
    intro e _
    simp only [MvPolynomial.eval_monomial, one_mul, Finsupp.prod]
  have hsumR : (MvPolynomial.eval x H : ℝ) =
      ∑ e ∈ H.support, ((MvPolynomial.coeff e H : ℤ) : ℝ) *
        (MvPolynomial.eval x (MvPolynomial.monomial e 1) : ℝ) := by
    exact_mod_cast hsum
  let B : ℝ := (corridorPolynomialHeight H : ℝ) * X ^ d
  have hB : 0 ≤ B := mul_nonneg (Nat.cast_nonneg _) (pow_nonneg (zero_le_one.trans hX) _)
  calc
    |(MvPolynomial.eval x H : ℝ)| =
        |∑ e ∈ H.support, ((MvPolynomial.coeff e H : ℤ) : ℝ) *
          (MvPolynomial.eval x (MvPolynomial.monomial e 1) : ℝ)| := congrArg abs hsumR
    _ ≤ ∑ e ∈ H.support, |((MvPolynomial.coeff e H : ℤ) : ℝ) *
          (MvPolynomial.eval x (MvPolynomial.monomial e 1) : ℝ)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _e ∈ H.support, B := by
      apply Finset.sum_le_sum
      intro e he
      rw [abs_mul]
      exact mul_le_mul (corridor_coeff_abs_le_height H e)
        (corridor_eval_monomial_abs_le x e hX hx ((MvPolynomial.le_totalDegree he).trans hdegree))
        (abs_nonneg _) (Nat.cast_nonneg _)
    _ = (H.support.card : ℝ) * B := by simp
    _ ≤ ((corridorMonomialExponents d).card : ℝ) * B :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast Finset.card_le_card hsupport) hB
    _ = ((d + 2).choose 2 : ℝ) * (corridorPolynomialHeight H : ℝ) * X ^ d := by
      rw [corridorMonomialExponents_card]
      exact (mul_assoc _ _ _).symm
end
end E1212DirK
end AlgebraicCorridorValueBound

section AlgebraicCorridorTopPolynomial
namespace E1212DirK
noncomputable section
open scoped BigOperators
def corridorBinaryExponent (m a : ℕ) : Fin 2 →₀ ℕ :=
  Finsupp.single 0 a + Finsupp.single 1 (m - a)
def corridorTopPolynomial (F : MvPolynomial (Fin 2) ℤ) : Polynomial ℤ :=
  ∑ a ∈ Finset.range (F.totalDegree + 1),
    Polynomial.monomial a (MvPolynomial.coeff
      (corridorBinaryExponent F.totalDegree a) F)
theorem corridorTopPolynomial_coeff (F : MvPolynomial (Fin 2) ℤ) (a : ℕ) :
    (corridorTopPolynomial F).coeff a =
      if a ≤ F.totalDegree then
        MvPolynomial.coeff (corridorBinaryExponent F.totalDegree a) F
      else 0 := by
  classical
  unfold corridorTopPolynomial
  rw [Polynomial.finsetSum_coeff]
  by_cases ha : a ≤ F.totalDegree
  · rw [if_pos ha]
    have haMem : a ∈ Finset.range (F.totalDegree + 1) := by simp; omega
    rw [Finset.sum_eq_single a]
    · simp
    · intro b hb hba
      simp [Polynomial.coeff_monomial, hba]
    · intro hnot
      exact (hnot haMem).elim
  · rw [if_neg ha]
    apply Finset.sum_eq_zero
    intro b hb
    have hba : b ≠ a := by
      intro h
      subst b
      simp at hb
      omega
    simp [Polynomial.coeff_monomial, hba]
theorem corridorTopPolynomial_natDegree_le (F : MvPolynomial (Fin 2) ℤ) :
    (corridorTopPolynomial F).natDegree ≤ F.totalDegree := by
  rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
  intro n hn
  rw [corridorTopPolynomial_coeff, if_neg (by omega)]
theorem exists_topDegree_support
    (F : MvPolynomial (Fin 2) ℤ) (hF : F ≠ 0) :
    ∃ e ∈ F.support, e.degree = F.totalDegree := by
  have hsupp : F.support.Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro hempty
    apply hF
    exact MvPolynomial.support_eq_empty.mp hempty
  obtain ⟨e, he, hsup⟩ := Finset.exists_mem_eq_sup F.support hsupp
    (fun e => e.degree)
  refine ⟨e, he, ?_⟩
  unfold MvPolynomial.totalDegree
  exact hsup.symm
theorem corridorBinaryExponent_eq_of_degree
    {m : ℕ} {e : Fin 2 →₀ ℕ} (he : e.degree = m) :
    corridorBinaryExponent m (e 0) = e := by
  ext i
  fin_cases i
  · simp [corridorBinaryExponent]
  · have hsum : e 0 + e 1 = m := by
      rw [← he, Finsupp.degree_eq_sum, Fin.sum_univ_two]
    simp [corridorBinaryExponent]
    omega
theorem corridorTopPolynomial_ne_zero
    (F : MvPolynomial (Fin 2) ℤ) (hF : F ≠ 0) :
    corridorTopPolynomial F ≠ 0 := by
  obtain ⟨e, heSupport, heDegree⟩ := exists_topDegree_support F hF
  intro hzero
  have hcoeff := congrArg (fun p : Polynomial ℤ => p.coeff (e 0)) hzero
  change (corridorTopPolynomial F).coeff (e 0) = 0 at hcoeff
  have hea : e 0 ≤ F.totalDegree := by
    rw [← heDegree, Finsupp.degree_eq_sum, Fin.sum_univ_two]
    omega
  rw [corridorTopPolynomial_coeff, if_pos hea] at hcoeff
  rw [corridorBinaryExponent_eq_of_degree heDegree] at hcoeff
  exact (MvPolynomial.mem_support_iff.mp heSupport) hcoeff
theorem corridorTopPolynomial_coeff_abs_le_height
    (F : MvPolynomial (Fin 2) ℤ) (a : ℕ) :
    |(corridorTopPolynomial F).coeff a| ≤ (corridorPolynomialHeight F : ℤ) := by
  rw [corridorTopPolynomial_coeff]
  split_ifs
  · have h := corridor_coeff_abs_le_height F
      (corridorBinaryExponent F.totalDegree a)
    exact_mod_cast h
  · simp
theorem corridorTopPolynomial_mem_family
    {F : MvPolynomial (Fin 2) ℤ} {d H : ℕ}
    (hF : F ≠ 0) (hdegree : F.totalDegree ≤ d)
    (hheight : corridorPolynomialHeight F ≤ H) :
    Polynomial.map (Int.castRingHom ℝ) (corridorTopPolynomial F) ∈
      CorridorScale.nonzeroBoundedIntegerPolynomialFamily d H := by
  apply CorridorScale.nonzeroBoundedIntegerPolynomialFamily_mem_of_int
  · exact corridorTopPolynomial_ne_zero F hF
  · exact (corridorTopPolynomial_natDegree_le F).trans hdegree
  · intro i hi
    exact (corridorTopPolynomial_coeff_abs_le_height F i).trans
      (by exact_mod_cast hheight)
theorem corridorTopPolynomial_homogenize_eq
    (F : MvPolynomial (Fin 2) ℤ) :
    (corridorTopPolynomial F).homogenize F.totalDegree =
      MvPolynomial.homogeneousComponent F.totalDegree F := by
  ext e
  rw [Polynomial.coeff_homogenize,
    MvPolynomial.coeff_homogeneousComponent]
  by_cases he : e 0 + e 1 = F.totalDegree
  · rw [if_pos he]
    have heDegree : e.degree = F.totalDegree := by
      rw [Finsupp.degree_eq_sum, Fin.sum_univ_two]
      exact he
    rw [if_pos heDegree, corridorTopPolynomial_coeff,
      if_pos (by omega : e 0 ≤ F.totalDegree),
      corridorBinaryExponent_eq_of_degree heDegree]
  · rw [if_neg he]
    have heDegree : e.degree ≠ F.totalDegree := by
      rw [Finsupp.degree_eq_sum, Fin.sum_univ_two]
      exact he
    rw [if_neg heDegree]
def corridorLowerPolynomial (F : MvPolynomial (Fin 2) ℤ) :
    MvPolynomial (Fin 2) ℤ :=
  F - MvPolynomial.homogeneousComponent F.totalDegree F
theorem corridorLowerPolynomial_totalDegree_le_pred
    (F : MvPolynomial (Fin 2) ℤ) :
    (corridorLowerPolynomial F).totalDegree ≤ F.totalDegree - 1 := by
  unfold MvPolynomial.totalDegree
  apply Finset.sup_le
  intro e he
  rw [MvPolynomial.mem_support_iff] at he
  unfold corridorLowerPolynomial at he
  rw [MvPolynomial.coeff_sub,
    MvPolynomial.coeff_homogeneousComponent] at he
  by_cases heDegree : e.degree = F.totalDegree
  · simp [heDegree] at he
  · have hcoeff : MvPolynomial.coeff e F ≠ 0 := by
      simpa [heDegree] using he
    have hdegree₀ := MvPolynomial.le_totalDegree
      (MvPolynomial.mem_support_iff.mpr hcoeff)
    have htd : F.totalDegree =
        F.support.sup (fun s => s.sum fun _ n => n) := rfl
    have hdegree : e.degree ≤
        F.support.sup (fun s => s.sum fun _ n => n) := by
      exact hdegree₀
    have heDegree' : e.degree ≠
        F.support.sup (fun s => s.sum fun _ n => n) := by
      exact heDegree
    change e.degree ≤ F.support.sup (fun s => s.sum fun _ n => n) - 1
    omega
theorem corridorLowerPolynomial_height_le
    (F : MvPolynomial (Fin 2) ℤ) :
    corridorPolynomialHeight (corridorLowerPolynomial F) ≤
      corridorPolynomialHeight F := by
  have hreal := corridorPolynomialHeight_le_of_coeff_bound
    (corridorLowerPolynomial F)
    (show (0 : ℝ) ≤ corridorPolynomialHeight F by positivity) (by
      intro e
      unfold corridorLowerPolynomial
      rw [MvPolynomial.coeff_sub,
        MvPolynomial.coeff_homogeneousComponent]
      by_cases heDegree : e.degree = F.totalDegree
      · simp [heDegree]
      · simp only [heDegree, if_false, sub_zero]
        exact corridor_coeff_abs_le_height F e)
  exact_mod_cast hreal
end
end E1212DirK
end AlgebraicCorridorTopPolynomial

section AlgebraicCorridorComplexRootProximity
namespace E1212DirK
noncomputable section
theorem multiset_const_pow_lt_prod_of_forall
    {α : Type*} (s : Multiset α) (f : α → ℝ) {r : ℝ}
    (hr : 0 < r) (hs : s ≠ 0) (h : ∀ a ∈ s, r < f a) :
    r ^ s.card < (s.map f).prod := by
  induction s using Multiset.induction_on with
  | empty => exact (hs rfl).elim
  | cons a s ih =>
      by_cases hs0 : s = 0
      · subst s
        simpa using h a (Multiset.mem_cons_self a 0)
      · have ha : r < f a := h a (Multiset.mem_cons_self a s)
        have htail : r ^ s.card < (s.map f).prod :=
          ih hs0 (fun b hb => h b (Multiset.mem_cons_of_mem hb))
        have htailPos : 0 < (s.map f).prod := (pow_pos hr _).trans htail
        have hmul := mul_lt_mul htail ha.le hr htailPos.le
        simpa [pow_succ, mul_comm, mul_left_comm, mul_assoc] using hmul
theorem exists_complex_root_norm_sub_le_rpow
    (p : Polynomial ℂ) (hp : p ≠ 0) (hdegree : 0 < p.natDegree)
    (x : ℂ) {ε : ℝ} (hε : 0 ≤ ε)
    (hlead : 1 ≤ ‖p.leadingCoeff‖) (heval : ‖p.eval x‖ ≤ ε) :
    ∃ β ∈ p.roots,
      ‖x - β‖ ≤ ε ^ ((p.natDegree : ℝ)⁻¹) := by
  let r : ℝ := ε ^ ((p.natDegree : ℝ)⁻¹)
  by_cases hε0 : ε = 0
  · subst ε
    have heval0 : p.eval x = 0 := by
      apply norm_eq_zero.mp
      exact le_antisymm heval (norm_nonneg _)
    refine ⟨x, (Polynomial.mem_roots hp).mpr heval0, ?_⟩
    simp only [sub_self, norm_zero]
    exact Real.rpow_nonneg (by norm_num) _
  by_contra hnot
  push_neg at hnot
  have hsplits : p.Splits := IsAlgClosed.splits p
  have hcard : p.roots.card = p.natDegree := hsplits.natDegree_eq_card_roots.symm
  have hroots : p.roots ≠ 0 := by
    intro hz
    rw [hz] at hcard
    simp at hcard
    omega
  have hr : 0 < r := by
    dsimp [r]
    exact Real.rpow_pos_of_pos (lt_of_le_of_ne hε (Ne.symm hε0)) _
  have hprod := multiset_const_pow_lt_prod_of_forall p.roots
    (fun β : ℂ => ‖x - β‖) hr hroots (fun β hβ => hnot β hβ)
  have hrpow : r ^ p.natDegree = ε := by
    dsimp [r]
    exact Real.rpow_inv_natCast_pow hε hdegree.ne'
  rw [hcard, hrpow] at hprod
  have hright : (p.roots.map fun β : ℂ => ‖x - β‖).prod =
      ‖(p.roots.map fun β : ℂ => x - β).prod‖ := by
    induction p.roots using Multiset.induction_on with
    | empty => simp
    | cons a s ih => simp [ih, norm_mul]
  rw [hright] at hprod
  have hevalEq := hsplits.eval_eq_prod_roots x
  have hevalNorm : ‖p.eval x‖ = ‖p.leadingCoeff‖ *
      ‖(p.roots.map fun β : ℂ => x - β).prod‖ := by
    rw [hevalEq, norm_mul]
  have hstrict : ε < ‖p.eval x‖ := by
    rw [hevalNorm]
    exact hprod.trans_le (le_mul_of_one_le_left (norm_nonneg _) hlead)
  linarith
end
end E1212DirK
end AlgebraicCorridorComplexRootProximity

section AlgebraicCorridorHomogeneousEvaluation
namespace E1212DirK
noncomputable section
theorem corridorTopPolynomial_eval_mul_pow
    (F : MvPolynomial (Fin 2) ℤ) {x y : ℕ} (hy : 0 < y) :
    (Polynomial.map (Int.castRingHom ℝ) (corridorTopPolynomial F)).eval
          ((x : ℝ) / (y : ℝ)) * (y : ℝ) ^ F.totalDegree =
      MvPolynomial.eval ![(x : ℝ), (y : ℝ)]
        (MvPolynomial.map (Int.castRingHom ℝ)
          (MvPolynomial.homogeneousComponent F.totalDegree F)) := by
  let p : Polynomial ℝ :=
    Polynomial.map (Int.castRingHom ℝ) (corridorTopPolynomial F)
  have hpDegree : p.natDegree ≤ F.totalDegree := by
    dsimp [p]
    exact Polynomial.natDegree_map_le.trans
      (corridorTopPolynomial_natDegree_le F)
  have heval := Polynomial.eval_homogenize hpDegree
    ![(x : ℝ), (y : ℝ)] (by
      simp only [Matrix.cons_val_one, Matrix.cons_val_zero]
      exact_mod_cast hy.ne')
  have hhom : p.homogenize F.totalDegree =
      MvPolynomial.map (Int.castRingHom ℝ)
        (MvPolynomial.homogeneousComponent F.totalDegree F) := by
    dsimp [p]
    rw [Polynomial.homogenize_map,
      corridorTopPolynomial_homogenize_eq]
  rw [hhom] at heval
  simpa [p] using heval.symm
theorem corridorMappedLower_add_top
    (F : MvPolynomial (Fin 2) ℤ) :
    MvPolynomial.map (Int.castRingHom ℝ) (corridorLowerPolynomial F) +
        MvPolynomial.map (Int.castRingHom ℝ)
          (MvPolynomial.homogeneousComponent F.totalDegree F) =
      MvPolynomial.map (Int.castRingHom ℝ) F := by
  unfold corridorLowerPolynomial
  simp
theorem corridorTopPolynomial_eval_abs_eq_lower_div
    (F : MvPolynomial (Fin 2) ℤ) {x y : ℕ} (hy : 0 < y)
    (hzero : MvPolynomial.eval ![(x : ℤ), (y : ℤ)] F = 0) :
    |(Polynomial.map (Int.castRingHom ℝ) (corridorTopPolynomial F)).eval
        ((x : ℝ) / (y : ℝ))| =
      |((MvPolynomial.eval ![(x : ℤ), (y : ℤ)]
        (corridorLowerPolynomial F) : ℤ) : ℝ)| /
        (y : ℝ) ^ F.totalDegree := by
  have hscale := corridorTopPolynomial_eval_mul_pow F (x := x) hy
  have hmapZero : MvPolynomial.eval ![(x : ℝ), (y : ℝ)]
      (MvPolynomial.map (Int.castRingHom ℝ) F) = 0 := by
    have hmap := MvPolynomial.map_eval (Int.castRingHom ℝ)
      ![(x : ℤ), (y : ℤ)] F
    have hcoords : (((Int.castRingHom ℝ : ℤ →+* ℝ) : ℤ → ℝ) ∘
        ![(x : ℤ), (y : ℤ)]) = ![(x : ℝ), (y : ℝ)] := by
      funext i
      fin_cases i <;> simp
    rw [hcoords] at hmap
    rw [hzero, map_zero] at hmap
    simpa using hmap.symm
  have hsplit := congrArg
    (MvPolynomial.eval ![(x : ℝ), (y : ℝ)])
    (corridorMappedLower_add_top F)
  simp only [map_add] at hsplit
  have htop : MvPolynomial.eval ![(x : ℝ), (y : ℝ)]
      (MvPolynomial.map (Int.castRingHom ℝ)
        (MvPolynomial.homogeneousComponent F.totalDegree F)) =
      -MvPolynomial.eval ![(x : ℝ), (y : ℝ)]
        (MvPolynomial.map (Int.castRingHom ℝ)
          (corridorLowerPolynomial F)) := by
    linarith
  rw [htop] at hscale
  have hyPow : 0 < (y : ℝ) ^ F.totalDegree := by positivity
  have habs := congrArg abs hscale
  rw [abs_mul, abs_of_pos hyPow, abs_neg] at habs
  have hlowerMap :
      MvPolynomial.eval ![(x : ℝ), (y : ℝ)]
        (MvPolynomial.map (Int.castRingHom ℝ) (corridorLowerPolynomial F)) =
      ((MvPolynomial.eval ![(x : ℤ), (y : ℤ)]
        (corridorLowerPolynomial F) : ℤ) : ℝ) := by
    have hmap := MvPolynomial.map_eval (Int.castRingHom ℝ)
      ![(x : ℤ), (y : ℤ)] (corridorLowerPolynomial F)
    have hcoords : (((Int.castRingHom ℝ : ℤ →+* ℝ) : ℤ → ℝ) ∘
        ![(x : ℤ), (y : ℤ)]) = ![(x : ℝ), (y : ℝ)] := by
      funext i
      fin_cases i <;> simp
    rw [hcoords] at hmap
    simpa using hmap.symm
  rw [hlowerMap] at habs
  apply (eq_div_iff hyPow.ne').mpr
  exact habs
end
end E1212DirK
end AlgebraicCorridorHomogeneousEvaluation

section AlgebraicCorridorTopEvaluationBound
namespace E1212DirK.CorridorScale
noncomputable section
theorem corridorTopPolynomial_eval_abs_le_homogeneousNumerator
    {N : ℝ} (hN : 0 < N) (F : MvPolynomial (Fin 2) ℤ)
    (hm : 0 < F.totalDegree) (hdegree : F.totalDegree ≤ degree N)
    (hheight : corridorPolynomialHeight F ≤ height N)
    {x y : ℕ} (hy : 0 < y) (hxTwo : (x : ℝ) ≤ 2 * (y : ℝ))
    (hyLower : N / 2 ≤ (y : ℝ))
    (hzero : MvPolynomial.eval ![(x : ℤ), (y : ℤ)] F = 0) :
    |(Polynomial.map (Int.castRingHom ℝ) (corridorTopPolynomial F)).eval
        ((x : ℝ) / (y : ℝ))| ≤ homogeneousNumerator N / N := by
  let lowerF := corridorLowerPolynomial F
  let m := F.totalDegree
  have hmPos : 0 < m := hm
  have hmOne : 1 ≤ m := hm
  have hlowerDegree : lowerF.totalDegree ≤ m - 1 := by
    exact corridorLowerPolynomial_totalDegree_le_pred F
  have hX : (1 : ℝ) ≤ 2 * (y : ℝ) := by
    have hyOne : (1 : ℝ) ≤ y := by exact_mod_cast hy
    nlinarith
  have hcoords : ∀ k : Fin 2,
      |(![(x : ℤ), (y : ℤ)] k : ℝ)| ≤ 2 * (y : ℝ) := by
    intro k
    fin_cases k
    · change |(x : ℝ)| ≤ 2 * (y : ℝ)
      rw [abs_of_nonneg (Nat.cast_nonneg x)]
      exact hxTwo
    · change |(y : ℝ)| ≤ 2 * (y : ℝ)
      rw [abs_of_nonneg (Nat.cast_nonneg y)]
      nlinarith
  have heval := corridor_polynomial_eval_abs_le lowerF hlowerDegree hX
    ![(x : ℤ), (y : ℤ)] hcoords
  have hmArith : m - 1 + 2 = m + 1 := by omega
  rw [hmArith] at heval
  have hlowerHeight : corridorPolynomialHeight lowerF ≤ height N :=
    (corridorLowerPolynomial_height_le F).trans hheight
  have hchoose : (m + 1).choose 2 ≤ (degree N + 2).choose 2 :=
    Nat.choose_le_choose 2 (by omega)
  have hchooseScale : ((m + 1).choose 2 : ℝ) ≤ (rows N : ℝ) + 1 := by
    have hchooseR : ((m + 1).choose 2 : ℝ) ≤
        ((degree N + 2).choose 2 : ℝ) := by exact_mod_cast hchoose
    have hrows := congrArg (fun n : ℕ => (n : ℝ))
      (corridorInterpolationRowCount_succ (degree N))
    push_cast at hrows
    calc
      ((m + 1).choose 2 : ℝ) ≤
          ((degree N + 2).choose 2 : ℝ) := hchooseR
      _ = (corridorInterpolationRowCount (degree N) : ℝ) + 1 := hrows.symm
      _ = (rows N : ℝ) + 1 := rfl
  have hpowTwo : (2 : ℝ) ^ (m - 1) ≤ (2 : ℝ) ^ degree N := by
    exact pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (by omega)
  have hheightR : (corridorPolynomialHeight lowerF : ℝ) ≤
      (height N : ℝ) := by exact_mod_cast hlowerHeight
  have hyRPos : (0 : ℝ) < y := by exact_mod_cast hy
  have hpowEq : (2 * (y : ℝ)) ^ (m - 1) / (y : ℝ) ^ m =
      (2 : ℝ) ^ (m - 1) / (y : ℝ) := by
    rw [mul_pow]
    field_simp [pow_ne_zero _ hyRPos.ne']
    rw [pow_sub_one_mul hm.ne']
  have hscaled :
      (((m + 1).choose 2 : ℝ) *
          (corridorPolynomialHeight lowerF : ℝ) *
          (2 * (y : ℝ)) ^ (m - 1)) /
          (y : ℝ) ^ m ≤
        homogeneousNumerator N / N := by
    rw [show (((m + 1).choose 2 : ℝ) *
          (corridorPolynomialHeight lowerF : ℝ) *
          (2 * (y : ℝ)) ^ (m - 1)) /
          (y : ℝ) ^ m =
        ((m + 1).choose 2 : ℝ) *
          (corridorPolynomialHeight lowerF : ℝ) *
          ((2 * (y : ℝ)) ^ (m - 1) / (y : ℝ) ^ m) by ring,
      hpowEq]
    rw [show ((m + 1).choose 2 : ℝ) *
          (corridorPolynomialHeight lowerF : ℝ) *
          ((2 : ℝ) ^ (m - 1) / (y : ℝ)) =
        (((m + 1).choose 2 : ℝ) *
          (corridorPolynomialHeight lowerF : ℝ) *
          (2 : ℝ) ^ (m - 1)) / (y : ℝ) by ring]
    apply (div_le_div_iff₀ hyRPos hN).mpr
    unfold homogeneousNumerator
    have hNtwoY : N ≤ 2 * (y : ℝ) := by linarith
    have hleftNonneg : 0 ≤ ((m + 1).choose 2 : ℝ) *
        (corridorPolynomialHeight lowerF : ℝ) * (2 : ℝ) ^ (m - 1) := by
      positivity
    have hrightNonneg : 0 ≤ 2 * ((rows N : ℝ) + 1) *
        (2 : ℝ) ^ degree N * (height N : ℝ) := by positivity
    calc
      (((m + 1).choose 2 : ℝ) *
          (corridorPolynomialHeight lowerF : ℝ) *
          (2 : ℝ) ^ (m - 1)) * N ≤
        (((m + 1).choose 2 : ℝ) *
          (corridorPolynomialHeight lowerF : ℝ) *
          (2 : ℝ) ^ (m - 1)) * (2 * (y : ℝ)) :=
        mul_le_mul_of_nonneg_left hNtwoY hleftNonneg
      _ ≤ (((rows N : ℝ) + 1) * (height N : ℝ) *
          (2 : ℝ) ^ degree N) * (2 * (y : ℝ)) := by
        gcongr
      _ = (2 * ((rows N : ℝ) + 1) * (2 : ℝ) ^ degree N *
          (height N : ℝ)) * (y : ℝ) := by ring
  rw [corridorTopPolynomial_eval_abs_eq_lower_div F hy hzero]
  dsimp [lowerF, m] at heval hscaled ⊢
  exact (div_le_div_of_nonneg_right heval (pow_nonneg hyRPos.le _)).trans hscaled
end
end E1212DirK.CorridorScale
end AlgebraicCorridorTopEvaluationBound

section AlgebraicCorridorAvoidanceBasics
namespace E1212DirK.CorridorScale
noncomputable section
open Filter
theorem totalDegree_pos_of_nonzero_eval_zero
    (F : MvPolynomial (Fin 2) ℤ) (hF : F ≠ 0)
    {x y : ℕ} (hzero : MvPolynomial.eval ![(x : ℤ), (y : ℤ)] F = 0) :
    0 < F.totalDegree := by
  by_contra hnot
  have hdegree : F.totalDegree = 0 := Nat.eq_zero_of_not_pos hnot
  have hconst := MvPolynomial.totalDegree_eq_zero_iff_eq_C.mp hdegree
  rw [hconst, MvPolynomial.eval_C] at hzero
  apply hF
  rw [hconst, hzero]
  exact MvPolynomial.C_0
theorem eventually_topPolynomial_eval_abs_le_root_error :
    ∀ᶠ N : ℝ in atTop, ∀ (F : MvPolynomial (Fin 2) ℤ), F ≠ 0 →
      F.totalDegree ≤ degree N → corridorPolynomialHeight F ≤ height N →
      ∀ {x y : ℕ}, 0 < y → (x : ℝ) ≤ 2 * (y : ℝ) →
      N / 2 ≤ (y : ℝ) →
      MvPolynomial.eval ![(x : ℤ), (y : ℤ)] F = 0 →
      |(Polynomial.map (Int.castRingHom ℝ) (corridorTopPolynomial F)).eval
          ((x : ℝ) / (y : ℝ))| ≤ N ^ ((-1 : ℝ) / 2) := by
  filter_upwards [eventually_low_degree_error_le, eventually_large_domain] with N hscale hdom
  intro F hF hdegree hheight x y hy hxTwo hyLower hzero
  exact (corridorTopPolynomial_eval_abs_le_homogeneousNumerator
    (zero_lt_one.trans hdom.1)
    F (totalDegree_pos_of_nonzero_eval_zero F hF hzero) hdegree hheight
    hy hxTwo hyLower hzero).trans hscale
theorem eventually_root_error_lt_one :
    ∀ᶠ N : ℝ in atTop, N ^ ((-1 : ℝ) / 2) < 1 := by
  filter_upwards [eventually_gt_atTop (1 : ℝ)] with N hN
  rw [← Real.rpow_zero N]
  exact Real.rpow_lt_rpow_of_exponent_lt hN (by norm_num)
theorem corridorTopPolynomial_natDegree_pos_of_small_eval
    {N : ℝ} (hN : N ^ ((-1 : ℝ) / 2) < 1)
    (F : MvPolynomial (Fin 2) ℤ) (hF : F ≠ 0) {t : ℝ}
    (heval : |(Polynomial.map (Int.castRingHom ℝ)
      (corridorTopPolynomial F)).eval t| ≤ N ^ ((-1 : ℝ) / 2)) :
    0 < (corridorTopPolynomial F).natDegree := by
  by_contra hnot
  have hdegree : (corridorTopPolynomial F).natDegree = 0 :=
    Nat.eq_zero_of_not_pos hnot
  obtain ⟨c, hc⟩ := Polynomial.natDegree_eq_zero.mp hdegree
  have hpz : corridorTopPolynomial F ≠ 0 := corridorTopPolynomial_ne_zero F hF
  have hc0 : c ≠ 0 := by
    intro hz
    apply hpz
    rw [← hc, hz, Polynomial.C_0]
  have hcOne : (1 : ℝ) ≤ |(c : ℤ)| := by exact_mod_cast Int.one_le_abs hc0
  have hevalC : |(Polynomial.map (Int.castRingHom ℝ)
      (corridorTopPolynomial F)).eval t| = |(c : ℤ)| := by
    rw [← hc]
    simp
  rw [hevalC] at heval
  linarith
theorem eventually_exists_topPolynomial_small_value :
    ∀ᶠ N : ℝ in atTop, ∀ (F : MvPolynomial (Fin 2) ℤ), F ≠ 0 →
      F.totalDegree ≤ degree N → corridorPolynomialHeight F ≤ height N →
      ∀ {x y : ℕ}, 0 < y → (x : ℝ) ≤ 2 * (y : ℝ) →
      N / 2 ≤ (y : ℝ) →
      MvPolynomial.eval ![(x : ℤ), (y : ℤ)] F = 0 →
      ∃ p : Polynomial ℤ,
        p = corridorTopPolynomial F ∧ p ≠ 0 ∧ 0 < p.natDegree ∧
        p.natDegree ≤ degree N ∧
        (Polynomial.map (Int.castRingHom ℝ) p ∈
          nonzeroBoundedIntegerPolynomialFamily (degree N) (height N)) ∧
        |(Polynomial.map (Int.castRingHom ℝ) p).eval
          ((x : ℝ) / (y : ℝ))| ≤ N ^ ((-1 : ℝ) / 2) := by
  filter_upwards [eventually_topPolynomial_eval_abs_le_root_error,
    eventually_root_error_lt_one] with N hsmall herror
  intro F hF hd hh x y hy hx hyl hz
  have heval := hsmall F hF hd hh hy hx hyl hz
  exact ⟨corridorTopPolynomial F, rfl, corridorTopPolynomial_ne_zero F hF,
    corridorTopPolynomial_natDegree_pos_of_small_eval herror F hF heval,
    (corridorTopPolynomial_natDegree_le F).trans hd,
    corridorTopPolynomial_mem_family hF hd hh, heval⟩
end
end E1212DirK.CorridorScale
end AlgebraicCorridorAvoidanceBasics

section AlgebraicCorridorIntegerRoot
namespace E1212DirK
noncomputable section
theorem integerPolynomial_complex_leadingCoeff_norm_ge_one
    (p : Polynomial ℤ) (hp : p ≠ 0) :
    1 ≤ ‖(p.map (Int.castRingHom ℂ)).leadingCoeff‖ := by
  rw [Polynomial.leadingCoeff_map_of_injective Int.cast_injective]
  have h := Int.one_le_abs (Polynomial.leadingCoeff_ne_zero.mpr hp)
  have hr : (1 : ℝ) ≤ |(p.leadingCoeff : ℝ)| := by exact_mod_cast h
  simpa using hr
theorem integerPolynomial_exists_close_complex_root
    (p : Polynomial ℤ) (hp : p ≠ 0) (hd : 0 < p.natDegree)
    (t : ℝ) {ε : ℝ} (hε : 0 ≤ ε)
    (heval : |(p.map (Int.castRingHom ℝ)).eval t| ≤ ε) :
    ∃ β ∈ (p.map (Int.castRingHom ℂ)).roots,
      ‖(t : ℂ) - β‖ ≤ ε ^ ((p.natDegree : ℝ)⁻¹) := by
  have hpc : p.map (Int.castRingHom ℂ) ≠ 0 := by
    intro hz
    apply hp
    apply Polynomial.map_injective (Int.castRingHom ℂ) Int.cast_injective
    simpa using hz
  have hdc : (p.map (Int.castRingHom ℂ)).natDegree = p.natDegree :=
    Polynomial.natDegree_map_eq_of_injective Int.cast_injective p
  have heq : (p.map (Int.castRingHom ℂ)).eval (t : ℂ) =
      (((p.map (Int.castRingHom ℝ)).eval t : ℝ) : ℂ) := by
    clear hp hd heval hpc hdc
    induction p using Polynomial.induction_on' with
    | add p q ihp ihq => simp [ihp, ihq]
    | monomial n a => simp
  have hevalC : ‖(p.map (Int.castRingHom ℂ)).eval (t : ℂ)‖ ≤ ε := by
    rw [heq, Complex.norm_real, Real.norm_eq_abs]
    exact heval
  have hroot := exists_complex_root_norm_sub_le_rpow
    (p.map (Int.castRingHom ℂ)) hpc (by rwa [hdc]) (t : ℂ) hε
    (integerPolynomial_complex_leadingCoeff_norm_ge_one p hp) hevalC
  simpa only [hdc] using hroot
namespace CorridorScale
theorem eventually_integerPolynomial_close_root_rho :
    ∀ᶠ N : ℝ in Filter.atTop, ∀ p : Polynomial ℤ,
      p ≠ 0 → 0 < p.natDegree → p.natDegree ≤ degree N →
      ∀ t : ℝ, |(p.map (Int.castRingHom ℝ)).eval t| ≤ N ^ ((-1 : ℝ) / 2) →
      ∃ β ∈ (p.map (Int.castRingHom ℂ)).roots,
        ‖(t : ℂ) - β‖ ≤ rho N ^ 2 := by
  filter_upwards [eventually_large_domain, eventually_root_error_le_rho_sq]
    with N hdom hscale
  intro p hp hpd hdeg t heval
  have hN : 0 < N := zero_lt_one.trans hdom.1
  obtain ⟨β, hβ, hnear⟩ := integerPolynomial_exists_close_complex_root
    p hp hpd t (Real.rpow_nonneg hN.le _) heval
  refine ⟨β, hβ, hnear.trans (le_trans ?_ hscale)⟩
  rw [← Real.rpow_mul hN.le]
  apply Real.rpow_le_rpow_of_exponent_le hdom.1.le
  have hpPos : (0 : ℝ) < p.natDegree := by exact_mod_cast hpd
  have hdPos : (0 : ℝ) < degree N := by exact_mod_cast hpd.trans_le hdeg
  have hdegR : (p.natDegree : ℝ) ≤ degree N := by exact_mod_cast hdeg
  have hdiv := div_le_div_of_nonneg_left (by norm_num : (0 : ℝ) ≤ 1)
    (by positivity : 0 < 2 * (p.natDegree : ℝ))
    (show 2 * (p.natDegree : ℝ) ≤ 2 * (degree N : ℝ) by linarith)
  calc (-1 : ℝ) / 2 * (p.natDegree : ℝ)⁻¹ = -(1 / (2 * (p.natDegree : ℝ))) := by ring
    _ ≤ -(1 / (2 * (degree N : ℝ))) := neg_le_neg hdiv
    _ = (-1 : ℝ) / (2 * (degree N : ℝ)) := by ring
theorem eventually_zero_near_direction_mem_exceptional :
    ∀ᶠ N : ℝ in Filter.atTop, ∀ (F : MvPolynomial (Fin 2) ℤ),
      F ≠ 0 → F.totalDegree ≤ degree N → corridorPolynomialHeight F ≤ height N →
      ∀ (x y : ℕ) (α : ℝ), 0 < y → (x : ℝ) ≤ 2 * (y : ℝ) →
      N / 2 ≤ (y : ℝ) → |(x : ℝ) / (y : ℝ) - α| ≤ rho N →
      MvPolynomial.eval ![(x : ℤ), (y : ℤ)] F = 0 →
      α ∈ algebraicCorridorExceptionalSet N := by
  have hrho := rho_tendsto_zero.eventually
    (Iio_mem_nhds (show (0 : ℝ) < 1 by norm_num))
  filter_upwards [eventually_exists_topPolynomial_small_value,
    eventually_integerPolynomial_close_root_rho, hrho] with N hpoly hroot hrho
  intro F hF hd hh x y α hy hx hyl hα hz
  obtain ⟨p, hpEq, hp, hpd, hdeg, hfamily, heval⟩ :=
    hpoly F hF hd hh hy hx hyl hz
  obtain ⟨β, hβ, hnear⟩ := hroot p hp hpd hdeg ((x : ℝ) / (y : ℝ)) heval
  have hmap : (p.map (Int.castRingHom ℝ)).map (algebraMap ℝ ℂ) =
      p.map (Int.castRingHom ℂ) := by
    rw [Polynomial.map_map]
    congr 1
  have hβ' : β ∈ ((p.map (Int.castRingHom ℝ)).map (algebraMap ℝ ℂ)).roots := by
    rwa [hmap]
  apply complex_root_realPart_mem_exceptional hfamily hβ'
  have hre : |(x : ℝ) / (y : ℝ) - β.re| ≤ rho N ^ 2 := by
    have h := Complex.abs_re_le_norm ((((x : ℝ) / (y : ℝ) : ℝ) : ℂ) - β)
    simpa using h.trans hnear
  have hα' : |α - (x : ℝ) / (y : ℝ)| ≤ rho N := by
    simpa only [abs_sub_comm] using hα
  have htri := abs_add_le (α - (x : ℝ) / (y : ℝ))
    ((x : ℝ) / (y : ℝ) - β.re)
  have hrpos : 0 < rho N := Real.exp_pos _
  have hsum : |α - β.re| ≤ rho N + rho N ^ 2 := by
    rw [sub_add_sub_cancel] at htri
    linarith
  exact hsum.trans_lt (by nlinarith)
end CorridorScale
end
end E1212DirK
end AlgebraicCorridorIntegerRoot

section DirectionH4
namespace E1212DirK.CorridorScale
noncomputable section
open Filter MeasureTheory
theorem eventually_directionAvoidance_of_not_mem :
    ∀ᶠ N : ℝ in atTop, ∀ α ∈ algebraicCorridorSlopeInterval,
      α ∉ algebraicCorridorExceptionalSet N → DirectionAvoidance N α := by
  have hrho := rho_tendsto_zero.eventually
    (Iio_mem_nhds (show (0 : ℝ) < 1 / 3 by norm_num))
  filter_upwards [eventually_large_domain, hrho,
    eventually_zero_near_direction_mem_exceptional] with N hdom hrho hzero
  intro α hα hnot p hp F hF hd hh hz
  have hαUpper : α < 5 / 3 := hα.2
  have hyR : (0 : ℝ) < p.y := lt_of_lt_of_le (by linarith [hdom.1]) hp.2.2.1
  have hy : 0 < p.y := by exact_mod_cast hyR
  have hratio : (p.x : ℝ) / (p.y : ℝ) ≤ 2 := by
    have h := (abs_le.mp hp.2.2.2.2).2
    linarith
  have hx : (p.x : ℝ) ≤ 2 * (p.y : ℝ) := (div_le_iff₀ hyR).mp hratio
  exact hnot (hzero F hF hd hh p.x p.y α hy hx hp.2.2.1 hp.2.2.2.2 hz)
theorem ae_eventually_directionAvoidance :
    ∀ᵐ α : ℝ ∂volume.restrict algebraicCorridorSlopeInterval,
      ∀ᶠ j : ℕ in atTop, DirectionAvoidance (dyadicScale j) α := by
  have hdyadic : Tendsto dyadicScale atTop atTop := by
    exact tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1 : ℝ) < 2)
  have hscale := hdyadic.eventually eventually_directionAvoidance_of_not_mem
  have hae := ae_eventually_outside_dyadic_algebraicCorridorExceptionalSet
  have haeRestricted : ∀ᵐ α : ℝ ∂volume.restrict algebraicCorridorSlopeInterval,
      ∀ᶠ j : ℕ in atTop, α ∉ algebraicCorridorExceptionalSet (dyadicScale j) :=
    ae_restrict_of_ae hae
  filter_upwards [haeRestricted, ae_restrict_mem (by
    exact measurableSet_Ioo : MeasurableSet algebraicCorridorSlopeInterval)]
    with α hα hmem
  filter_upwards [hscale, hα] with j hj hnot
  exact hj α hmem hnot
end
end E1212DirK.CorridorScale
end DirectionH4

section E1212ProofH4
namespace E1212DirK
open Filter MeasureTheory CorridorScale
theorem h4_proof : OMA.R_erdos_1212_R1_H1_R1.H4 := by
  filter_upwards [ae_eventually_directionAvoidance] with α hα
  filter_upwards [hα] with j hj
  intro x y h1 h2 h3 h4 h5 F hF hd hh
  exact hj ⟨x, y⟩ ⟨h1, h2, h3, h4, h5⟩ F hF hd hh
end E1212DirK
end E1212ProofH4

theorem OMA.solution : OMA.R_erdos_1212_R1_H1_R1.H4 := E1212DirK.h4_proof

