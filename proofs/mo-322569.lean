import OMAStatements.S_mo_322569
import Mathlib.Analysis.InnerProductSpace.l2Space
import Mathlib.Analysis.VonNeumannAlgebra.Basic
import Mathlib.GroupTheory.FreeGroup.Reduce
open OMA.S_mo_322569 (IsNormalTracialStateOn IsII1Factor IsConditionalExpectation IsJonesBasicConstruction IsRightPimsnerPopaBasis IsFiniteIndexJonesTower IsDualCommutantBasicConstruction)

noncomputable section

/-!
# Pimsner-Popa Bases in Higher Relative Commutants of Subfactors (MathOverflow #322569)

We resolve both the main question and the bonus question of Sebastien Palcoux
(MathOverflow #322569, 2019) on the existence of finite right Pimsner-Popa bases for the
commutant inclusion `M' <= N'` drawn from the higher relative commutants `N' ∩ M_k` of a
finite-index unital inclusion `N <= M` of type `II_1` factors with Jones tower
`N <= M = M_0 <= M_1 <= M_2 <= ...`.

## Main results

1. `not_mathoverflow_322569` and `exists_irreducible_index_four_counterexample`: The main question
   has a negative answer in general, even for irreducible inclusions (`N' ∩ M_0 = C * 1`) of Jones
   index `4`. We construct a concrete infinite-depth irreducible index-`4` Bisch-Haagerup `D_inf`
   `II_1` subfactor Jones tower on a separable complex Hilbert space `H`, together with its
   downward tunnel and dual commutant basic construction `(M_0' <= N' <= C', eDual)` (which itself
   admits a four-element unitary right Pimsner-Popa basis in `N'`), and prove that no finite family
   in `⋃_k (N' ∩ M_k)` is a right Pimsner-Popa basis for `(M_0' <= N')` (with respect to `eDual`
   or any other dual basic construction realization). Quantitatively, the canonical level-`k`
   relative-commutant projection `P_k` satisfies `tr(P_0) = 1 / 4` and
   `tr(P_k) = 1 - (1 / 2) ^ (k + 1) < 1` for every `k >= 1`.
2. `level_relCommBasis_tfae` and `higherRelCommBasis_iff_exists_dualBasicConstruction`: For every
   finite-index `II_1` subfactor Markov Jones tower with downward tunnel `(N_{-1} <= N <= M_0, e)`
   and every `k : ℕ`, the existence of a finite right Pimsner-Popa basis of `(M_0' <= N')` in
   `N' ∩ M_k` is equivalent to algebraic module generation `N' = span(M_0' * (N' ∩ M_k))`, to
   `P_k = 1` (equivalently `idx⁻¹ • ∑_i star (nu_i) * nu_i = 1`, equivalently `tr(P_k) = 1`), and
   to `N_{-1}' ∩ M_k = span((N' ∩ M_k) * e * (N' ∩ M_k))` (so the finite-dimensional slice is a
   Jones basic construction); moreover these properties are independent of the choice of dual basic
   construction realization.
3. `multiMatrix_central_defect_formula` and `principalGraph_finiteDepth_iff_and_trichotomy`: On
   multi-matrix higher relative commutant slices `A_k <= B_k` with Bratteli matrix `Lambda` and
   minimal-projection trace vectors `w, v`, the dual expectation of `P_k` is the central defect
   operator `∑_b ((∑_a Lambda(a, b) * w_a) / (idx * v_b)) • z_b` of trace
   `idx⁻¹ * ∑_{a, b} n_b * Lambda(a, b) * w_a`. For every standard subfactor principal/dual
   principal graph system `(Gamma, Gamma')` of finite index, a finite right Pimsner-Popa basis in
   `⋃_k (N' ∩ M_k)` exists if and only if the subfactor has finite depth; when `d = depth(Gamma)`
   is finite with dual depth `d' = depth(Gamma')`, the exact minimum level is `k_min = d' - 1`,
   satisfying `k_min + 2 = d ∨ k_min + 1 = d ∨ k_min = d` and in particular `k_min <= d` always
   (answering the bonus question affirmatively, with `k_min <= d - 1` whenever `d` is even or
   `d = 1`).
4. `exists_irreducible_dihedral_sharp_level`: For every `d >= 2`, a concrete irreducible index-`4`
   finite-dihedral `D_d` `II_1` subfactor Jones tower admits an explicit finite right Pimsner-Popa
   basis of `(M_0' <= N')` in `N' ∩ M_{d - 1}` (and hence in `N' ∩ M_d`), while admitting none in
   `N' ∩ M_k` for any `k < d - 1`, realizing `k_min = d - 1` at every finite depth `d >= 2`.
5. `exists_subgroup_A4_C2_sharp_bonus_and_lower_bound`: A concrete index-`6` `A_4 > C_2` subgroup
   `II_1` subfactor Jones tower simultaneously yields a depth-`3` (dual-depth-`4`) irreducible
   index-`6` `II_1` subfactor with `k_min = 3 = d` and level traces `(1 / 6, 2 / 3, 8 / 9, 1)`
   (showing the bonus bound `k <= d` cannot be sharpened to `k <= d - 1` in general) and its dual
   depth-`4` (dual-depth-`3`) irreducible index-`6` `II_1` subfactor with `k_min = 2 = d - 2` and
   level traces `(1 / 6, 2 / 3, 1)` (attaining the universal lower bound `d - 2`).
-/

namespace Mathoverflow322569

/-- The commutant inclusion `(M 0)' ≤ N'` admits a finite right Pimsner-Popa basis (with respect
to `eDual`) each of whose elements lies in some higher relative commutant `N' ∩ M k`. -/
def HasHigherRelCommBasis {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (N : VonNeumannAlgebra H) (M : ℕ → VonNeumannAlgebra H)
    (eDual : H →L[ℂ] H) : Prop :=
  ∃ (m : ℕ) (mu : Fin m → H →L[ℂ] H),
    IsRightPimsnerPopaBasis N.commutant eDual mu ∧
      ∀ j : Fin m, ∃ k : ℕ, mu j ∈ N.commutant ∧ mu j ∈ M k

/-- The commutant inclusion `(M 0)' ≤ N'` admits a finite right Pimsner-Popa basis (with respect
to `eDual`) contained in the fixed higher relative commutant `N' ∩ M k`. -/
def HasLevelRelCommBasis {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (N : VonNeumannAlgebra H) (M : ℕ → VonNeumannAlgebra H)
    (eDual : H →L[ℂ] H) (k : ℕ) : Prop :=
  ∃ (m : ℕ) (mu : Fin m → H →L[ℂ] H),
    IsRightPimsnerPopaBasis N.commutant eDual mu ∧
      ∀ j : Fin m, mu j ∈ N.commutant ∧ mu j ∈ M k

/-- The proposition corresponding to the main question of MathOverflow #322569: every finite-index
unital inclusion `N ≤ M 0` of type `II_1` factors with Markov Jones tower `M` and dual commutant
basic construction `(M 0)' ≤ N' ≤ C'` admits a finite right Pimsner-Popa basis drawn from the
union of the higher relative commutants `⋃ k, (N' ∩ M k)`. -/
def mathoverflow_322569 : Prop :=
  ∀ (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (N : VonNeumannAlgebra H) (M : ℕ → VonNeumannAlgebra H) (tr : (H →L[ℂ] H) → ℂ)
    (E : ℕ → (H →L[ℂ] H) → (H →L[ℂ] H)) (e : ℕ → H →L[ℂ] H) (idx : ℝ)
    (C' : VonNeumannAlgebra H) (EDual : (H →L[ℂ] H) → (H →L[ℂ] H)) (eDual : H →L[ℂ] H),
    IsFiniteIndexJonesTower N M tr E e idx →
    IsDualCommutantBasicConstruction N (M 0) C' (e 0) idx EDual eDual →
    HasHigherRelCommBasis N M eDual

/-- A downward tunnel step `(Nsub ≤ N ≤ M0, eSub)` for a finite-index `II_1` factor inclusion
`N ≤ M0` of index `idx`, with trace-preserving conditional expectation `ESub : N → Nsub`, Markov
trace `tr (x * eSub) = idx⁻¹ * tr x`, a finite right Pimsner-Popa basis of `N` over `Nsub`, and a
finite right Pimsner-Popa basis of `N'` over `M0'` with respect to `eSub`. -/
def IsDownwardTunnel {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (Nsub N M0 : VonNeumannAlgebra H) (tr : (H →L[ℂ] H) → ℂ)
    (ESub : (H →L[ℂ] H) → (H →L[ℂ] H)) (eSub : H →L[ℂ] H) (idx : ℝ) : Prop :=
  IsII1Factor Nsub ∧
    IsNormalTracialStateOn Nsub tr ∧
    IsJonesBasicConstruction Nsub N M0 ESub eSub ∧
    (∀ x ∈ N, tr (ESub x) = tr x) ∧
    (∀ x ∈ N, tr (x * eSub) = ((idx⁻¹ : ℝ) : ℂ) * tr x) ∧
    (∃ (q : ℕ) (gam : Fin q → H →L[ℂ] H), IsRightPimsnerPopaBasis N eSub gam) ∧
    (∃ (r : ℕ) (beta : Fin r → H →L[ℂ] H), IsRightPimsnerPopaBasis N.commutant eSub beta)

/-- A finite family `nu : Fin r → H →L[ℂ] H` in `N' ∩ M_k` is a right Pimsner-Popa basis of the
finite-dimensional commuting-square slice `(M_0' ∩ M_k ≤ N' ∩ M_k)` with respect to `EDual`. -/
def IsSliceRightBasis {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (N Mk : VonNeumannAlgebra H) (EDual : (H →L[ℂ] H) → (H →L[ℂ] H)) {r : ℕ}
    (nu : Fin r → H →L[ℂ] H) : Prop :=
  (∀ i : Fin r, nu i ∈ N.commutant ∧ nu i ∈ Mk) ∧
    ∀ x : H →L[ℂ] H, x ∈ N.commutant → x ∈ Mk →
      x = ∑ i : Fin r, star (nu i) * EDual (nu i * x)

/-- A finite-dimensional multi-matrix inclusion data realizing a commuting-square slice
`A_k = ⨁_{a : Fin p} M_{m a}(ℂ) ⊆ B_k = ⨁_{b : Fin q} M_{n b}(ℂ)` inside `N' ∩ M_k`, with
Bratteli multiplicity matrix `Lambda a b`, minimal-projection traces `w a > 0` and `v b > 0`, and
matrix units `eA` and `eB` compatible with `tr` and `EDual`. -/
structure MultiMatrixSlice {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (N M0 Mk : VonNeumannAlgebra H) (tr : (H →L[ℂ] H) → ℂ)
    (EDual : (H →L[ℂ] H) → (H →L[ℂ] H)) where
  /-- Number of simple matrix summands of `M_0' ∩ M_k`. -/
  p : ℕ
  /-- Number of simple matrix summands of `N' ∩ M_k`. -/
  q : ℕ
  /-- Matrix sizes of the simple summands of `M_0' ∩ M_k` (all positive). -/
  m : Fin p → ℕ
  /-- Matrix sizes of the simple summands of `N' ∩ M_k`. -/
  n : Fin q → ℕ
  /-- Bratteli inclusion multiplicity of summand `a` of `M_0' ∩ M_k` in summand `b` of
  `N' ∩ M_k`. -/
  Lambda : Fin p → Fin q → ℕ
  /-- Minimal-projection trace of summand `a` of `M_0' ∩ M_k`. -/
  w : Fin p → ℝ
  /-- Minimal-projection trace of summand `b` of `N' ∩ M_k`. -/
  v : Fin q → ℝ
  /-- Positivity of matrix sizes `m a`. -/
  hm_pos : ∀ a : Fin p, 0 < m a
  /-- Positivity of matrix sizes `n b`. -/
  hn_pos : ∀ b : Fin q, 0 < n b
  /-- Positivity of minimal-projection traces `w a`. -/
  hw_pos : ∀ a : Fin p, 0 < w a
  /-- Positivity of minimal-projection traces `v b`. -/
  hv_pos : ∀ b : Fin q, 0 < v b
  /-- Bratteli trace compatibility `w a = ∑ b, Lambda a b * v b`. -/
  hw_eq : ∀ a : Fin p, w a = ∑ b : Fin q, (Lambda a b : ℝ) * v b
  /-- Trace normalization `∑ b, n b * v b = 1`. -/
  hv_sum : ∑ b : Fin q, (n b : ℝ) * v b = 1
  /-- Equivalence decomposing each index of `M_{n b}(ℂ)` into `(a, i, s)` with `i : Fin (m a)` and
  `s : Fin (Lambda a b)`. -/
  decomp : ∀ b : Fin q, (Σ a : Fin p, Fin (m a) × Fin (Lambda a b)) ≃ Fin (n b)
  /-- Matrix units of summand `a` of `M_0' ∩ M_k`. -/
  eA : ∀ a : Fin p, Fin (m a) → Fin (m a) → H →L[ℂ] H
  /-- Matrix units of summand `b` of `N' ∩ M_k`. -/
  eB : ∀ b : Fin q, Fin (n b) → Fin (n b) → H →L[ℂ] H
  /-- Membership of `eA` in `M_0' ∩ M_k`. -/
  heA_mem : ∀ (a : Fin p) (i j : Fin (m a)), eA a i j ∈ M0.commutant ∧ eA a i j ∈ Mk
  /-- Membership of `eB` in `N' ∩ M_k`. -/
  heB_mem : ∀ (b : Fin q) (alpha beta : Fin (n b)),
    eB b alpha beta ∈ N.commutant ∧ eB b alpha beta ∈ Mk
  /-- Adjoint law for `eB`. -/
  heB_star : ∀ (b : Fin q) (alpha beta : Fin (n b)), star (eB b alpha beta) = eB b beta alpha
  /-- Multiplication law for `eB` within a summand. -/
  heB_mul_same : ∀ (b : Fin q) (alpha beta gamma delta : Fin (n b)),
    eB b alpha beta * eB b gamma delta = if beta = gamma then eB b alpha delta else 0
  /-- Orthogonality of `eB` across distinct summands. -/
  heB_mul_diff : ∀ (b₁ b₂ : Fin q), b₁ ≠ b₂ → ∀ (alpha beta : Fin (n b₁))
    (gamma delta : Fin (n b₂)), eB b₁ alpha beta * eB b₂ gamma delta = 0
  /-- Partition of unity `∑ b, ∑ beta, eB b beta beta = 1`. -/
  heB_one : ∑ b : Fin q, ∑ beta : Fin (n b), eB b beta beta = 1
  /-- Trace of diagonal matrix units `tr (eB b beta beta) = v b`. -/
  heB_tr : ∀ (b : Fin q) (beta : Fin (n b)), tr (eB b beta beta) = (v b : ℂ)
  /-- Bratteli embedding formula `eA a i j = ∑ b, ∑ s, eB b (decomp (a, i, s)) (decomp (a, j, s))`.
  -/
  heA_embed : ∀ (a : Fin p) (i j : Fin (m a)), eA a i j = ∑ b : Fin q, ∑ s : Fin (Lambda a b),
      eB b (decomp b ⟨a, (i, s)⟩) (decomp b ⟨a, (j, s)⟩)
  /-- Conditional expectation formula on matrix units `eB`. -/
  hEDual_eB : ∀ (b : Fin q) (a₁ a₂ : Fin p) (i : Fin (m a₁)) (j : Fin (m a₂))
    (s₁ : Fin (Lambda a₁ b)) (s₂ : Fin (Lambda a₂ b)),
    ∀ h : a₁ = a₂, EDual (eB b (decomp b ⟨a₁, (i, s₁)⟩) (decomp b ⟨a₂, (j, s₂)⟩)) =
        if (h ▸ s₁ : Fin (Lambda a₂ b)) = s₂ then
          (((v b / w a₂ : ℝ) : ℂ)) • eA a₂ (h ▸ i) j
        else 0
  /-- Vanishing of `EDual` on cross-block matrix units `a₁ ≠ a₂`. -/
  hEDual_eB_ne : ∀ (b : Fin q) (a₁ a₂ : Fin p), a₁ ≠ a₂ →
    ∀ (i : Fin (m a₁)) (j : Fin (m a₂)) (s₁ : Fin (Lambda a₁ b)) (s₂ : Fin (Lambda a₂ b)),
      EDual (eB b (decomp b ⟨a₁, (i, s₁)⟩) (decomp b ⟨a₂, (j, s₂)⟩)) = 0
  /-- Linear spanning of `N' ∩ M_k` by the matrix units `eB`. -/
  heB_span : ∀ x : H →L[ℂ] H, x ∈ N.commutant → x ∈ Mk →
    ∃ c : ∀ b : Fin q, Fin (n b) → Fin (n b) → ℂ,
      x = ∑ b : Fin q, ∑ alpha : Fin (n b), ∑ beta : Fin (n b), c b alpha beta • eB b alpha beta

/-- Standard alternating bimodule / principal-and-dual-principal graph data `(Gamma, Gamma')` of a
finite-index `II_1` subfactor `N ≤ M` of index `idx ≥ 1`, capturing the four irreducible bimodule
sectors (`NN`, `NM`, `MN`, `MM`), quantum dimensions, right/left fusion multiplicities with
Frobenius reciprocity, Perron-Frobenius dimension laws, and odd-level contragredient bijection
`NM ≃ MN`. -/
structure PrincipalGraphSystem where
  /-- Jones index `idx = [M : N]`. -/
  idx : ℝ
  /-- `1 ≤ idx`. -/
  hidx : 1 ≤ idx
  /-- Simple `N`-`N` bimodules (even vertices of the principal graph `Gamma`). -/
  NN : Type
  /-- Simple `N`-`M` bimodules (odd vertices of `Gamma`). -/
  NM : Type
  /-- Simple `M`-`N` bimodules (odd vertices of the dual principal graph `Gamma'`). -/
  MN : Type
  /-- Simple `M`-`M` bimodules (even vertices of `Gamma'`). -/
  MM : Type
  /-- Trivial `N`-`N` bimodule (root `*_N` of `Gamma`). -/
  rootN : NN
  /-- Trivial `M`-`M` bimodule (root `*_M` of `Gamma'`). -/
  rootM : MM
  /-- Positive quantum dimensions on the four sectors (normalized so `dNN rootN = dMM rootM = 1`).
  -/
  dNN : NN → ℝ
  /-- Quantum dimensions of simple `N`-`M` bimodules. -/
  dNM : NM → ℝ
  /-- Quantum dimensions of simple `M`-`N` bimodules. -/
  dMN : MN → ℝ
  /-- Quantum dimensions of simple `M`-`M` bimodules. -/
  dMM : MM → ℝ
  /-- Strict positivity of quantum dimensions. -/
  hd_pos : (∀ x, 0 < dNN x) ∧ (∀ x, 0 < dNM x) ∧ (∀ x, 0 < dMN x) ∧ (∀ x, 0 < dMM x)
  /-- Unit normalization of the root objects. -/
  hd_root : dNN rootN = 1 ∧ dMM rootM = 1
  /-- Principal graph fusion multiplicity `dim Hom(b, a ⊗_N X)` for `a : NN`, `b : NM`. -/
  gRight : NN → NM → ℕ
  /-- Dual principal graph fusion multiplicity `dim Hom(b, a ⊗_M Xbar)` for `a : MM`, `b : MN`. -/
  gpRight : MM → MN → ℕ
  /-- Left fusion multiplicity `dim Hom(b, X ⊗_M a)` for `a : MM`, `b : NM`. -/
  leftEven : MM → NM → ℕ
  /-- Left fusion multiplicity `dim Hom(b, X ⊗_M a)` for `a : MN`, `b : NN`. -/
  leftOdd : MN → NN → ℕ
  /-- Row-finiteness and Perron-Frobenius law on `Gamma` and `Gamma'` for left fusion (Frobenius
  reciprocity): for every `b : NM`, `leftEven · b` has finite support and
  `∑ᶠ a, leftEven a b * dMM a = √idx * dNM b`, and analogously across all four transitions. -/
  hfin_gR : ∀ a : NN, (Function.support (gRight a)).Finite
  /-- Finite support of `gRight · b`. -/
  hfin_gL : ∀ b : NM, (Function.support (fun a => gRight a b)).Finite
  /-- Finite support of `gpRight a`. -/
  hfin_gpR : ∀ a : MM, (Function.support (gpRight a)).Finite
  /-- Finite support of `gpRight · b`. -/
  hfin_gpL : ∀ b : MN, (Function.support (fun a => gpRight a b)).Finite
  /-- Finite support of `leftEven a`. -/
  hfin_leR : ∀ a : MM, (Function.support (leftEven a)).Finite
  /-- Finite support of `leftEven · b`. -/
  hfin_leL : ∀ b : NM, (Function.support (fun a => leftEven a b)).Finite
  /-- Finite support of `leftOdd a`. -/
  hfin_loR : ∀ a : MN, (Function.support (leftOdd a)).Finite
  /-- Finite support of `leftOdd · b`. -/
  hfin_loL : ∀ b : NN, (Function.support (fun a => leftOdd a b)).Finite
  /-- Exact multiplicity `mX k` of simple objects in the alternating tensor power `X_k`:
  even `k = 2r` lives in `NN`, odd `k = 2r + 1` lives in `NM`. -/
  mXEven : ℕ → NN → ℕ
  /-- Multiplicity of simple `NM` objects in `X_{2r + 1}`. -/
  mXOdd : ℕ → NM → ℕ
  /-- Multiplicity of simple `MM` objects in `Y_{2r}`. -/
  mYEven : ℕ → MM → ℕ
  /-- Multiplicity of simple `MN` objects in `Y_{2r + 1}`. -/
  mYOdd : ℕ → MN → ℕ
  /-- Base step `X_0 = rootN` and `Y_0 = rootM`. -/
  hmX0 : mXEven 0 rootN = 1 ∧ ∀ a : NN, a ≠ rootN → mXEven 0 a = 0
  /-- Base step `Y_0 = rootM`. -/
  hmY0 : mYEven 0 rootM = 1 ∧ ∀ a : MM, a ≠ rootM → mYEven 0 a = 0
  /-- Right-tensoring recurrence on `Gamma`: `X_{2r + 1} = X_{2r} ⊗_N X` and
  `X_{2r + 2} = X_{2r + 1} ⊗_M Xbar`. -/
  hmX_odd : ∀ (r : ℕ) (b : NM), mXOdd r b = ∑ᶠ a : NN, mXEven r a * gRight a b
  /-- Even right-tensoring recurrence on `Gamma`. -/
  hmX_even : ∀ (r : ℕ) (a : NN), mXEven (r + 1) a = ∑ᶠ b : NM, mXOdd r b * gRight a b
  /-- Right-tensoring recurrence on `Gamma'`: `Y_{2r + 1} = Y_{2r} ⊗_M Xbar` and
  `Y_{2r + 2} = Y_{2r + 1} ⊗_N X`. -/
  hmY_odd : ∀ (r : ℕ) (b : MN), mYOdd r b = ∑ᶠ a : MM, mYEven r a * gpRight a b
  /-- Even right-tensoring recurrence on `Gamma'`. -/
  hmY_even : ∀ (r : ℕ) (a : MM), mYEven (r + 1) a = ∑ᶠ b : MN, mYOdd r b * gpRight a b
  /-- Bimodule associativity `X_{2r + 1} = X ⊗_M Y_{2r}` and `X_{2r + 2} = X ⊗_M Y_{2r + 1}`. -/
  hassoc_even : ∀ (r : ℕ) (b : NM), mXOdd r b = ∑ᶠ a : MM, mYEven r a * leftEven a b
  /-- Odd bimodule associativity `X_{2r + 2} = X ⊗_M Y_{2r + 1}`. -/
  hassoc_odd : ∀ (r : ℕ) (b : NN), mXEven (r + 1) b = ∑ᶠ a : MN, mYOdd r a * leftOdd a b
  /-- Dual bimodule associativity `Y_{2r + 2} = Xbar ⊗_N X_{2r + 1}` and
  `Y_{2r + 3} = Xbar ⊗_N X_{2r + 2}` (Frobenius reciprocity). -/
  hdual_even : ∀ (r : ℕ) (a : MM), mYEven (r + 1) a = ∑ᶠ b : NM, mXOdd r b * leftEven a b
  /-- Odd dual bimodule associativity `Y_{2r + 3} = Xbar ⊗_N X_{2r + 2}`. -/
  hdual_odd : ∀ (r : ℕ) (a : MN), mYOdd (r + 1) a = ∑ᶠ b : NN, mXEven (r + 1) b * leftOdd a b
  /-- Perron-Frobenius quantum-dimension laws on `Gamma`, `Gamma'`, and left fusion. -/
  hpf_gR : ∀ a : NN, ∑ᶠ b : NM, (gRight a b : ℝ) * dNM b = Real.sqrt idx * dNN a
  /-- Odd-to-even Perron-Frobenius law on `Gamma`. -/
  hpf_gL : ∀ b : NM, ∑ᶠ a : NN, (gRight a b : ℝ) * dNN a = Real.sqrt idx * dNM b
  /-- Even-to-odd Perron-Frobenius law on `Gamma'`. -/
  hpf_gpR : ∀ a : MM, ∑ᶠ b : MN, (gpRight a b : ℝ) * dMN b = Real.sqrt idx * dMM a
  /-- Odd-to-even Perron-Frobenius law on `Gamma'`. -/
  hpf_gpL : ∀ b : MN, ∑ᶠ a : MM, (gpRight a b : ℝ) * dMM a = Real.sqrt idx * dMN b
  /-- Perron-Frobenius quantum-dimension laws for `X` and `Xbar`. -/
  hpf_leR : ∀ a : MM, ∑ᶠ b : NM, (leftEven a b : ℝ) * dNM b = Real.sqrt idx * dMM a
  /-- Dual Perron-Frobenius law on `NM → MM`. -/
  hpf_leL : ∀ b : NM, ∑ᶠ a : MM, (leftEven a b : ℝ) * dMM a = Real.sqrt idx * dNM b
  /-- Perron-Frobenius law on `MN → NN`. -/
  hpf_loR : ∀ a : MN, ∑ᶠ b : NN, (leftOdd a b : ℝ) * dNN b = Real.sqrt idx * dMN a
  /-- Dual Perron-Frobenius law on `NN → MN`. -/
  hpf_loL : ∀ b : NN, ∑ᶠ a : MN, (leftOdd a b : ℝ) * dMN a = Real.sqrt idx * dNN b
  /-- Contragredient bijection `NM ≃ MN` matching `X_{2r + 1}` with `Y_{2r + 1}`. -/
  contra : NM ≃ MN
  /-- `mYOdd r (contra b) = mXOdd r b` for all `r` and `b`. -/
  hcontra : ∀ (r : ℕ) (b : NM), mYOdd r (contra b) = mXOdd r b

/-! ## Part I: General theory, central defect, and depth trichotomy -/

section GeneralTheory
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
open Complex (conj_ofReal ofReal_injective ofReal_inv ofReal_mul ofReal_ne_zero ofReal_one
  re_ofReal_mul re_sum star_def zero_re)
open Finset hiding sum_apply card_fin
open ContinuousLinearMap (star_eq_adjoint adjoint_inner_right adjoint_inner_left)
open Fintype (sum_prod_type sum_sum_type sum_bool card_fin)
open Real (sqrt mul_self_sqrt)
open Finsupp (update update_apply)
open Equiv (prodCongr sumCongr mulLeft addRight)
open Function (support Injective)
private lemma usum_single {α M : Type*} [Fintype α] [AddCommMonoid M] (a : α) {f : α → M}
    (h : ∀ b, b ≠ a → f b = 0) : ∑ b, f b = f a := sum_eq_single a (fun b _ => h b) (by simp)
private lemma usm {α M : Type*} [Fintype α] [AddCommMonoid M] {f g : α → M} (h : ∀ a, f a = g
  a) : ∑ a, f a = ∑ a, g a := sum_congr rfl fun a _ => h a
private lemma sm_vna (A : VonNeumannAlgebra H) {ι : Type*} (s : Finset ι) (f : ι → H →L[ℂ] H)
  (hf : ∀ i ∈ s, f i ∈ A) : (∑ i ∈ s, f i) ∈ A := Subalgebra.sum_mem A.toSubalgebra hf
private lemma mem_commutant_iff {A : VonNeumannAlgebra H} {y : H →L[ℂ] H} : y ∈ A.commutant ↔ ∀ a ∈
  A, y * a = a * y := by
  rw [VonNeumannAlgebra.mem_commutant_iff]
  exact ⟨fun h a ha => (h a ha).symm, fun h a ha => (h a ha).symm⟩
private lemma vna_le_commutant {A B : VonNeumannAlgebra H} (h : A ≤ B) {x : H →L[ℂ] H} (hx : x ∈
  B.commutant) : x ∈ A.commutant := mem_commutant_iff.mpr fun a ha => mem_commutant_iff.mp hx a (h
  ha)
private lemma basicConstruction_gen_of_pull {B C : VonNeumannAlgebra H} {e : H →L[ℂ] H} {m : ℕ} {lam
  : Fin m → H →L[ℂ] H} (hBC : B ≤ C) (heC : e ∈ C) (hbas : IsRightPimsnerPopaBasis B e lam) (hpull :
  ∀ z ∈ C, ∃ b ∈ B, b * e = z * e) : Set.centralizer (Set.centralizer ((B : Set (H →L[ℂ] H)) ∪ {e}))
  = (C : Set (H →L[ℂ] H)) := by
  refine Set.Subset.antisymm (fun x hx => ?_) (fun z hz => ?_)
  · rw [← C.centralizer_centralizer]
    exact fun y hy => hx y fun s hs => hs.elim (fun hsB => hy s (hBC hsB))
      (fun hse => hse.symm ▸ hy e heC)
  · intro y hy; have hcB : ∀ b ∈ B, b * y = y * b := fun b hb => hy b (Or.inl hb)
    have hce : e * y = y * e := hy e (Or.inr rfl)
    have hz1 : z = ∑ i : Fin m, z * star (lam i) * e * lam i := by
      calc z = z * 1 := (mul_one z).symm
        _ = z * ∑ i : Fin m, star (lam i) * e * lam i := by rw [hbas.2]
        _ = _ := by simp only [mul_sum, mul_assoc]
    conv_lhs => rw [hz1]
    conv_rhs => rw [hz1]
    simp only [sum_mul, mul_sum]; refine usm fun i => ?_
    obtain ⟨b, hbB, hbe⟩ := hpull (z * star (lam i)) (C.mul_mem hz (hBC (star_mem (hbas.1 i))))
    rw [← hbe]; calc y * (b * e * lam i) = (y * b) * e * lam i := by simp only [mul_assoc]
      _ = b * (y * e) * lam i := by rw [← hcB b hbB]; simp only [mul_assoc]
      _ = b * e * (y * lam i) := by rw [← hce]; simp only [mul_assoc]
      _ = b * e * lam i * y := by rw [← hcB _ (hbas.1 i)]; simp only [mul_assoc]
private lemma cmul {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] (f g : E →L[ℂ] E)
  (x : E) : (f * g) x = f (g x) := rfl
private lemma vna_star {A : VonNeumannAlgebra H} {x : H →L[ℂ] H} (hx : x ∈ A) : star x ∈ A :=
  StarMemClass.star_mem hx
private lemma condExp_zero {A B : VonNeumannAlgebra H} {E : (H →L[ℂ] H) → (H →L[ℂ] H)} (hE :
  IsConditionalExpectation A B E) : E 0 = 0 := hE.2.2.1 0 A.zero_mem
private lemma condExp_one {A B : VonNeumannAlgebra H} {E : (H →L[ℂ] H) → (H →L[ℂ] H)} (hE :
  IsConditionalExpectation A B E) : E 1 = 1 := hE.2.2.1 1 A.one_mem
private lemma condExp_sub {A B : VonNeumannAlgebra H} {E : (H →L[ℂ] H) → (H →L[ℂ] H)} (hE :
  IsConditionalExpectation A B E) {x y : H →L[ℂ] H} (hx : x ∈ B) (hy : y ∈ B) : E (x - y) = E x - E
  y := by
  have hneg : E (-y) = -E y := by
    have := hE.2.2.2.2.1 (-1 : ℂ) y hy
    simpa using this
  rw [sub_eq_add_neg, hE.2.2.2.1 x hx (-y) (B.neg_mem hy), hneg, ← sub_eq_add_neg]
private lemma condExp_sum {A B : VonNeumannAlgebra H} {E : (H →L[ℂ] H) → (H →L[ℂ] H)} (hE :
  IsConditionalExpectation A B E) {ι : Type*} (s : Finset ι) (f : ι → H →L[ℂ] H) (hf : ∀ i ∈ s, f i
  ∈ B) : E (∑ i ∈ s, f i) = ∑ i ∈ s, E (f i) := by
  let _ := Classical.decEq ι; induction s using Finset.induction_on with
  | empty => simp [condExp_zero hE]
  | @insert i s hi ih =>
    have hfi : f i ∈ B := hf i (mem_insert_self i s)
    have hfs : ∀ j ∈ s, f j ∈ B := fun j hj => hf j (mem_insert_of_mem hj)
    rw [Finset.sum_insert hi, hE.2.2.2.1 _ hfi _ (sm_vna B s f hfs),
      ih hfs, Finset.sum_insert hi]
private lemma condExp_mul_left {A B : VonNeumannAlgebra H} {E : (H →L[ℂ] H) → (H →L[ℂ] H)} (hE :
  IsConditionalExpectation A B E) {a x : H →L[ℂ] H} (ha : a ∈ A) (hx : x ∈ B) : E (a * x) = a * E x
  := by
  simpa using hE.2.2.2.2.2.2.1 a ha x hx 1 A.one_mem
private lemma condExp_mul_right {A B : VonNeumannAlgebra H} {E : (H →L[ℂ] H) → (H →L[ℂ] H)} (hE :
  IsConditionalExpectation A B E) {x a : H →L[ℂ] H} (hx : x ∈ B) (ha : a ∈ A) : E (x * a) = E x * a
  := by
  simpa using hE.2.2.2.2.2.2.1 1 A.one_mem x hx a ha
private lemma tr_zero {A : VonNeumannAlgebra H} {tr : (H →L[ℂ] H) → ℂ} (htr : IsNormalTracialStateOn
  A tr) : tr 0 = 0 := by
  simpa using htr.2.2.1 0 0 A.zero_mem
private lemma tr_sub {A : VonNeumannAlgebra H} {tr : (H →L[ℂ] H) → ℂ} (htr : IsNormalTracialStateOn
  A tr) {x y : H →L[ℂ] H} (hx : x ∈ A) (hy : y ∈ A) : tr (x - y) = tr x - tr y := by
  have hneg : tr (-y) = -tr y := by simpa using htr.2.2.1 (-1 : ℂ) y hy
  rw [sub_eq_add_neg, htr.2.1 x hx (-y) (A.neg_mem hy), hneg, ← sub_eq_add_neg]
private lemma tr_sum {A : VonNeumannAlgebra H} {tr : (H →L[ℂ] H) → ℂ} (htr : IsNormalTracialStateOn
  A tr) {ι : Type*} (s : Finset ι) (f : ι → H →L[ℂ] H) (hf : ∀ i ∈ s, f i ∈ A) : tr (∑ i ∈ s, f i) =
  ∑ i ∈ s, tr (f i) := by
  let _ := Classical.decEq ι; induction s using Finset.induction_on with
  | empty => simp [tr_zero htr]
  | @insert i s hi ih =>
    have hfi : f i ∈ A := hf i (mem_insert_self i s)
    have hfs : ∀ j ∈ s, f j ∈ A := fun j hj => hf j (mem_insert_of_mem hj)
    rw [Finset.sum_insert hi, htr.2.1 _ hfi _ (sm_vna A s f hfs), ih hfs, Finset.sum_insert hi]
private lemma star_mul_self_eq_zero {x : H →L[ℂ] H} (h : star x * x = 0) : x = 0 := by
  ext xi; have h0 : @inner ℂ H _ xi ((star x) (x xi)) = 0 := by
    change @inner ℂ H _ xi ((star x * x) xi) = 0; rw [h]; simp
  rw [star_eq_adjoint, adjoint_inner_right, inner_self_eq_zero] at h0
  simpa using h0
private lemma proj_eq_one_of_tr {A : VonNeumannAlgebra H} {tr : (H →L[ℂ] H) → ℂ} (htr :
  IsNormalTracialStateOn A tr) {p : H →L[ℂ] H} (hp : p ∈ A) (hsa : star p = p) (hidem : p * p = p) :
  p = 1 ↔ tr p = 1 := by
  constructor
  · rintro rfl; exact htr.1
  · intro h1; have hq : 1 - p ∈ A := A.sub_mem A.one_mem hp
    have hq_star : star (1 - p) = 1 - p := by rw [star_sub, star_one, hsa]
    have hq_sq : (1 - p) * (1 - p) = 1 - p := by
      simp only [mul_sub, sub_mul, mul_one, one_mul, hidem, sub_self, sub_zero]
    have htr0 : tr (star (1 - p) * (1 - p)) = 0 := by
      rw [hq_star, hq_sq, tr_sub htr A.one_mem hp, htr.1, h1, sub_self]
    exact (sub_eq_zero.mp (htr.2.2.2.2.1 (1 - p) hq htr0)).symm
private lemma proj_tr_le_one {A : VonNeumannAlgebra H} {tr : (H →L[ℂ] H) → ℂ} (htr :
  IsNormalTracialStateOn A tr) {p : H →L[ℂ] H} (hp : p ∈ A) (hsa : star p = p) (hidem : p * p = p) :
  0 ≤ (tr p).re ∧ (tr p).re ≤ 1 ∧ (tr p).im = 0 := by
  have hp_pos := htr.2.2.2.1 p hp; rw [hsa, hidem] at hp_pos
  have hq : 1 - p ∈ A := A.sub_mem A.one_mem hp
  have hq_star : star (1 - p) = 1 - p := by rw [star_sub, star_one, hsa]
  have hq_sq : (1 - p) * (1 - p) = 1 - p := by
    simp only [mul_sub, sub_mul, mul_one, one_mul, hidem, sub_self, sub_zero]
  have hq_pos := htr.2.2.2.1 (1 - p) hq
  rw [hq_star, hq_sq, tr_sub htr A.one_mem hp, htr.1] at hq_pos; refine ⟨hp_pos.1, ?_, hp_pos.2⟩
  have : 0 ≤ 1 - (tr p).re := by simpa using hq_pos.1
  linarith
private lemma proj_tr_mono {A : VonNeumannAlgebra H} {tr : (H →L[ℂ] H) → ℂ} (htr :
  IsNormalTracialStateOn A tr) {p q : H →L[ℂ] H} (hp : p ∈ A) (hq : q ∈ A) (hpsa : star p = p) (hqsa
  : star q = q) (hpid : p * p = p) (hqid : q * q = q) (hle : q * p = p) : (tr p).re ≤ (tr q).re :=
  by
  have hpq : p * q = p := by
    have := congr_arg star hle
    simpa [star_mul, hpsa, hqsa] using this
  have hd : q - p ∈ A := A.sub_mem hq hp
  have hdsa : star (q - p) = q - p := by rw [star_sub, hqsa, hpsa]
  have hdsq : (q - p) * (q - p) = q - p := by
    rw [mul_sub, sub_mul, sub_mul, hqid, hle, hpq, hpid, sub_self, sub_zero]
  have hpos := htr.2.2.2.1 (q - p) hd; rw [hdsa, hdsq, tr_sub htr hq hp] at hpos
  have : 0 ≤ (tr q).re - (tr p).re := by simpa using hpos.1
  linarith
private lemma basis_expand_of_sep {A B C : VonNeumannAlgebra H} {E : (H →L[ℂ] H) → (H →L[ℂ] H)} {e :
  H →L[ℂ] H} (hJ : IsJonesBasicConstruction A B C E e) (hsep : ∀ d ∈ B, star d * e * d = 0 → d = 0)
  {m : ℕ} {lam : Fin m → H →L[ℂ] H} (hlam : IsRightPimsnerPopaBasis B e lam) : (∀ x ∈ B, x = ∑ i, E
  (x * star (lam i)) * lam i) ∧ (∀ x ∈ B, x = ∑ i, star (lam i) * E (lam i * x)) := by
  have hr : ∀ x ∈ B, x = ∑ i, E (x * star (lam i)) * lam i := fun x hx => by
    set d := x - ∑ i, E (x * star (lam i)) * lam i; have hed : e * d = 0 := by
      rw [mul_sub, sub_eq_zero]; conv_lhs => rw [← mul_one (e * x), ← hlam.2]
      simp only [mul_sum]; refine usm fun i => ?_
      have hb := B.mul_mem hx (vna_star (hlam.1 i))
      rw [← mul_assoc e (E _), hJ.2.2.2.2.2.1 _ (hJ.1.2.1 _ hb), ← hJ.2.2.2.2.2.2.1 _ hb]
      simp only [mul_assoc]
    refine sub_eq_zero.mp (hsep d (B.sub_mem hx (sm_vna _ _ _ fun i _ => B.mul_mem
      (hJ.1.1 (hJ.1.2.1 _ (B.mul_mem hx (vna_star (hlam.1 i))))) (hlam.1 i))) ?_)
    rw [← hJ.2.2.2.2.1, mul_assoc (star d), mul_assoc e, ← mul_assoc (star d), hed, mul_zero]
  refine ⟨hr, fun x hx => ?_⟩
  simpa only [star_star, star_sum, star_mul, fun i => (hJ.1.2.2.2.2.2.1 _ (B.mul_mem (vna_star hx)
    (vna_star (hlam.1 i)))).symm] using congr_arg star (hr (star x) (vna_star hx))
private lemma rightBasis_iff_expansion {A B C : VonNeumannAlgebra H} {E EC : (H →L[ℂ] H) → (H →L[ℂ]
  H)} {e : H →L[ℂ] H} {idx : ℝ} (hidx : 0 < idx) (hJ : IsJonesBasicConstruction A B C E e) (hEC :
  IsConditionalExpectation B C EC) (hECe : EC e = ((idx⁻¹ : ℝ) : ℂ) • 1) (hhas : ∃ (r : ℕ) (beta :
  Fin r → H →L[ℂ] H), IsRightPimsnerPopaBasis B e beta) {m : ℕ} {lam : Fin m → H →L[ℂ] H} (hlam : ∀
  i, lam i ∈ B) : IsRightPimsnerPopaBasis B e lam ↔ ∀ x ∈ B, x = ∑ i, E (x * star (lam i)) * lam i
  := by
  refine ⟨fun hb => (basis_expand_of_sep hJ (fun d hd h0 => star_mul_self_eq_zero ((smul_eq_zero.mp
    (by simpa [hEC.2.2.2.2.2.2.1 _ (vna_star hd) e hJ.2.2.1 d hd, hECe, mul_smul_comm,
    smul_mul_assoc] using (congr_arg EC h0).trans (condExp_zero hEC))).resolve_left
    (ofReal_ne_zero.mpr (inv_ne_zero hidx.ne')))) hb).1, fun hexp => ⟨hlam, ?_⟩⟩
  rcases hhas with ⟨r, beta, hbm, hbs⟩
  conv_lhs => rw [← mul_one (∑ i, _), ← hbs, mul_sum]
  refine (usm fun l => ?_).trans hbs
  have hb := vna_star (hbm l)
  have hl : star (beta l) = ∑ i, star (lam i) * E (lam i * star (beta l)) := by
    simpa only [star_star, star_sum, star_mul, fun i => (hJ.1.2.2.2.2.2.1 _ (B.mul_mem (hbm l)
      (vna_star (hlam i)))).symm] using congr_arg star (hexp (beta l) (hbm l))
  rw [← mul_assoc]; congr 1; (conv_rhs => rw [hl]); simp only [sum_mul, mul_assoc]
  exact usm fun i => by
    rw [← mul_assoc (lam i), ← mul_assoc e, hJ.2.2.2.2.2.2.1 _ (B.mul_mem (hlam i) hb)]
private lemma dualBasis_iff_of_realizations {N M0 C₁' C₂' : VonNeumannAlgebra H} {e0 : H →L[ℂ] H}
  {idx : ℝ} {ED₁ ED₂ : (H →L[ℂ] H) → (H →L[ℂ] H)} {e₁ e₂ : H →L[ℂ] H} (hidx : 0 < idx) (h0 : ∃ (n :
  ℕ) (lam : Fin n → H →L[ℂ] H), IsRightPimsnerPopaBasis M0 e0 lam) (hD₁ :
  IsDualCommutantBasicConstruction N M0 C₁' e0 idx ED₁ e₁) (hD₂ : IsDualCommutantBasicConstruction N
  M0 C₂' e0 idx ED₂ e₂) {m : ℕ} (mu : Fin m → H →L[ℂ] H) : IsRightPimsnerPopaBasis N.commutant e₁ mu
  ↔ IsRightPimsnerPopaBasis N.commutant e₂ mu := by
  rcases h0 with ⟨n, lam, hl⟩; rcases hD₁.2.2.1 with ⟨_, hN₁, he₁⟩
  rcases hD₂.2.2.1 with ⟨_, hN₂, he₂⟩
  by_cases hm : ∀ j, mu j ∈ N.commutant; swap; · exact ⟨fun h => (hm h.1).elim, fun h => (hm
    h.1).elim⟩
  rw [rightBasis_iff_expansion hidx hD₁.1 hN₁ he₁ hD₁.2.2.2 hm,
    rightBasis_iff_expansion hidx hD₂.1 hN₂ he₂ hD₂.2.2.2 hm]
  exact forall₂_congr fun y hy => by
    refine eq_iff_eq_cancel_left.mpr (usm fun j => congr_arg (· * _) ?_)
    have hz := N.commutant.mul_mem hy (vna_star (hm j))
    rw [hD₁.2.1 n lam hl _ hz, hD₂.2.1 n lam hl _ hz]
private lemma tracial_rightBasis_expand {A B C : VonNeumannAlgebra H} {tr : (H →L[ℂ] H) → ℂ} {E : (H
  →L[ℂ] H) → (H →L[ℂ] H)} {e : H →L[ℂ] H} {idx : ℝ} (hidx : 0 < idx) (htrB : IsNormalTracialStateOn
  B tr) (htrC : IsNormalTracialStateOn C tr) (hJ : IsJonesBasicConstruction A B C E e) (hmarkov : ∀
  x ∈ B, tr (x * e) = ((idx⁻¹ : ℝ) : ℂ) * tr x) {m : ℕ} {lam : Fin m → H →L[ℂ] H} (hlam :
  IsRightPimsnerPopaBasis B e lam) : (∀ x ∈ B, x = ∑ i, E (x * star (lam i)) * lam i) ∧ (∀ x ∈ B, x
  = ∑ i, star (lam i) * E (lam i * x)) := basis_expand_of_sep hJ (fun d hd h0 => htrB.2.2.2.2.1 d hd
  (by
    rw [htrB.2.2.2.2.2.1 _ (vna_star hd) d hd]; refine (mul_eq_zero.mp ?_).resolve_left
      (ofReal_ne_zero.mpr (inv_ne_zero hidx.ne')); rw [← hmarkov _ (B.mul_mem hd (vna_star hd)),
  mul_assoc, ← htrC.2.2.2.2.2.1 _ (C.mul_mem (hJ.2.1 (vna_star hd)) hJ.2.2.1) d (hJ.2.1 hd), h0,
  tr_zero htrC])) hlam
private lemma kraus_condExp_of_sep {A B : VonNeumannAlgebra H} {ι : Type*} [Fintype ι] (hAB : A ≤ B)
  (K : ι → H →L[ℂ] H) (c : ℝ) (hc : 0 < c) (hone : ((c : ℝ) : ℂ) • (∑ j : ι, star (K j) * K j) = 1)
  (hmap : ∀ x ∈ B, ((c : ℝ) : ℂ) • (∑ j : ι, star (K j) * x * K j) ∈ A) (hcomm : ∀ a ∈ A, ∀ j : ι, K
  j * a = a * K j) (hsep : ∀ x ∈ B, (∀ j : ι, x * K j = 0) → x = 0) : IsConditionalExpectation A B
  (fun x => ((c : ℝ) : ℂ) • ∑ j : ι, star (K j) * x * K j) := by
  have hcs : ∀ a ∈ A, ∀ j, a * star (K j) = star (K j) * a := fun a ha j => by
    simpa only [star_mul, star_star] using congr_arg star (hcomm (star a) (vna_star ha) j)
  have hsq : ∀ (T : H →L[ℂ] H) (ξ : H), (@inner ℂ H _ ξ ((star T * T) ξ)).re = ‖T ξ‖ ^ 2 := fun T ξ
    => by
    change (@inner ℂ H _ ξ ((star T) (T ξ))).re = _
    rw [star_eq_adjoint, adjoint_inner_right]; exact (norm_sq_eq_re_inner (𝕜 := ℂ) (T ξ)).symm
  refine ⟨hAB, hmap, fun a ha => ?_,
    fun _ _ _ _ => by simp only [mul_add, add_mul, sum_add_distrib, smul_add],
    fun z _ _ => by simp only [mul_smul_comm, smul_mul_assoc, ← smul_sum, smul_comm z],
    fun _ _ => by simp only [star_smul, star_sum, star_mul, star_star, mul_assoc,
      star_def, conj_ofReal],
    fun a ha x _ b hb => ?_, fun x _ ξ => ?_, fun x hx h0 => hsep x hx fun j => ?_⟩
  · dsimp only
    rw [show (∑ j, star (K j) * a * K j) = a * ∑ j, star (K j) * K j by
      rw [mul_sum]; exact usm fun j => by
        rw [← mul_assoc, hcs a ha j, mul_assoc], ← mul_smul_comm, hone, mul_one]
  · simp only [mul_smul_comm, smul_mul_assoc, mul_sum, sum_mul]
    exact congr_arg _ (usm fun j => by
      rw [← mul_assoc (star (K j)), ← mul_assoc (star (K j)), ← hcs a ha j]
      simp only [mul_assoc, hcomm b hb j])
  · simp only [smul_apply, sum_apply, inner_smul_right, inner_sum, re_ofReal_mul, re_sum]
    exact mul_nonneg (hc.le) (sum_nonneg fun j _ => by
      rw [show star (K j) * (star x * x) * K j = star (x * K j) * (x * K j) by
        simp only [star_mul, mul_assoc], hsq]; exact sq_nonneg _)
  · have hs := (smul_eq_zero.mp h0).resolve_left (ofReal_ne_zero.mpr (hc.ne')); ext ξ
    have hr : ∑ l : ι, ‖(x * K l) ξ‖ ^ 2 = 0 := by
      have h1 := congr_arg (fun S : H →L[ℂ] H => (@inner ℂ H _ ξ (S ξ)).re) hs
      simpa only [sum_apply, inner_sum, re_sum, zero_apply, inner_zero_right, zero_re, show ∀ l,
        star (K l) * (star x * x) * K l = star (x * K l) * (x * K l) from fun _ => by simp only
        [star_mul, mul_assoc], hsq] using h1
    simpa using norm_eq_zero.mp (sq_eq_zero_iff.mp
      ((sum_eq_zero_iff_of_nonneg fun _ _ => sq_nonneg _).mp hr j (mem_univ j)))
private lemma pimsnerPopa_dualExpectation {A B C : VonNeumannAlgebra H} {tr : (H →L[ℂ] H) → ℂ} {E :
  (H →L[ℂ] H) → (H →L[ℂ] H)} {e : H →L[ℂ] H} {idx : ℝ} (hidx : 0 < idx) (hfacB : IsII1Factor B)
  (htrB : IsNormalTracialStateOn B tr) (htrC : IsNormalTracialStateOn C tr) (hJ :
  IsJonesBasicConstruction A B C E e) (hmarkov : ∀ x ∈ B, tr (x * e) = ((idx⁻¹ : ℝ) : ℂ) * tr x) {m
  : ℕ} {lam : Fin m → H →L[ℂ] H} (hlam : IsRightPimsnerPopaBasis B e lam) :
    let ED : (H →L[ℂ] H) → H →L[ℂ] H :=
      fun y => ((idx⁻¹ : ℝ) : ℂ) • ∑ i : Fin m, star (lam i) * y * lam i
    (∑ i : Fin m,
  star (lam i) * lam i = (idx : ℂ) • 1) ∧ IsConditionalExpectation B.commutant A.commutant ED ∧ (∀
  (m' : ℕ) (lam' : Fin m' → H →L[ℂ] H), IsRightPimsnerPopaBasis B e lam' → ∀ y ∈ A.commutant, ED y =
  ((idx⁻¹ : ℝ) : ℂ) • ∑ j : Fin m', star (lam' j) * y * lam' j) := by
  have hexp := tracial_rightBasis_expand hidx htrB htrC hJ hmarkov hlam
  have hidx_ne : (idx : ℂ) ≠ 0 := ofReal_ne_zero.mpr (hidx.ne')
  have hswap : ∀ {m' : ℕ} {lam' : Fin m' → H →L[ℂ] H}, IsRightPimsnerPopaBasis B e lam' → ∀ {y : H
    →L[ℂ] H}, y ∈ A.commutant → ∀ {b : H →L[ℂ] H}, b ∈ B → (∑ i, star (lam i) * y * lam i) * b = b *
    ∑ j, star (lam' j) * y * lam' j := by
      intro m' lam' h' y hy b hb
      have hexp' := tracial_rightBasis_expand hidx htrB htrC hJ hmarkov h'
      have hyc := mem_commutant_iff.mp hy; rw [sum_mul, usm fun i => by
        rw [mul_assoc, show lam i * b = _ from hexp'.1 (lam i * b) (B.mul_mem (hlam.1 i) hb),
          mul_sum],
        sum_comm, mul_sum]
      refine usm fun j => ?_
      rw [← mul_assoc b, ← mul_assoc b, hexp.2 (b * star (lam' j))
        (B.mul_mem hb (vna_star (h'.1 j))), sum_mul, sum_mul]
      refine usm fun i => ?_
      have hEij := hJ.1.2.1 _ (B.mul_mem (B.mul_mem (hlam.1 i) hb) (vna_star (h'.1 j)))
      rw [← mul_assoc _ _ (lam' j), mul_assoc (star (lam i)) y, hyc _ hEij]; simp only [mul_assoc]
  have hsum_idx : ∑ i, star (lam i) * lam i = (idx : ℂ) • 1 := by
    set S := ∑ i, star (lam i) * lam i
    have hSB : S ∈ B := sm_vna B _ _ fun i _ => B.mul_mem (vna_star (hlam.1 i)) (hlam.1 i)
    rcases hfacB.1 S hSB (mem_commutant_iff.mpr fun b hb => by
      simpa [S] using hswap hlam A.commutant.one_mem hb) with ⟨c, hc⟩
    have h1 : (1 : ℂ) = ((idx⁻¹ : ℝ) : ℂ) * tr S := by
      rw [← htrC.1, ← hlam.2, tr_sum htrC _ _ fun i _ =>
        C.mul_mem (C.mul_mem (hJ.2.1 (vna_star (hlam.1 i))) hJ.2.2.1) (hJ.2.1 (hlam.1 i)),
        tr_sum htrB _ _ fun i _ => B.mul_mem (vna_star (hlam.1 i)) (hlam.1 i), mul_sum]
      refine usm fun i => ?_
      rw [htrC.2.2.2.2.2.1 _ (C.mul_mem (hJ.2.1 (vna_star (hlam.1 i))) hJ.2.2.1) _ (hJ.2.1 (hlam.1
        i)), ← mul_assoc, hmarkov _ (B.mul_mem (hlam.1 i) (vna_star (hlam.1 i))), htrB.2.2.2.2.2.1 _
        (hlam.1 i) _ (vna_star (hlam.1 i))]
    have htrS : tr S = (idx : ℂ) := by
      simpa [← mul_assoc, ofReal_inv, mul_inv_cancel₀ hidx_ne] using
        (congr_arg ((idx : ℂ) * ·) h1).symm
    rw [hc] at htrS ⊢; rw [htrB.2.2.1 c 1 B.one_mem, htrB.1, mul_one] at htrS; rw [htrS]
  refine ⟨hsum_idx, kraus_condExp_of_sep (fun y hy => mem_commutant_iff.mpr fun a ha =>
    mem_commutant_iff.mp hy a (hJ.1.1 ha)) lam idx⁻¹ (inv_pos.mpr hidx) (by rw [hsum_idx, smul_smul,
    ofReal_inv, inv_mul_cancel₀ hidx_ne, one_smul]) (fun y hy => B.commutant.smul_mem
    (mem_commutant_iff.mpr fun b hb => hswap hlam hy hb) _) (fun a ha i => (mem_commutant_iff.mp ha
    _ (hlam.1 i)).symm) (fun x hx hxi => ?_), fun m' lam' hlam' y hy => congr_arg _ (by
      simpa using hswap hlam' hy B.one_mem)⟩
  rw [← mul_one x, hexp.1 1 B.one_mem, mul_sum]; refine sum_eq_zero fun i _ => ?_
  rw [← mul_assoc, mem_commutant_iff.mp hx _
    (hJ.1.2.1 _ (B.mul_mem B.one_mem (vna_star (hlam.1 i)))), mul_assoc, hxi i, mul_zero]
private lemma tower_mono {N : VonNeumannAlgebra H} {M : ℕ → VonNeumannAlgebra H} {tr : (H →L[ℂ] H) →
  ℂ} {E : ℕ → (H →L[ℂ] H) → (H →L[ℂ] H)} {e : ℕ → H →L[ℂ] H} {idx : ℝ} (hT : IsFiniteIndexJonesTower
  N M tr E e idx) {j k : ℕ} (hjk : j ≤ k) : M j ≤ M k := by
  induction hjk with
  | refl => exact le_rfl
  | @step t _ ih =>
    exact ih.trans (match t with | 0 => hT.2.2.2.2.2.1.2.1 | t + 1 => (hT.2.2.2.2.2.2.1 t).2.1)
private lemma tunnel_induces_dualBasicConstruction {Nsub N : VonNeumannAlgebra H} {M : ℕ →
  VonNeumannAlgebra H} {tr : (H →L[ℂ] H) → ℂ} {E : ℕ → (H →L[ℂ] H) → (H →L[ℂ] H)} {e : ℕ → H →L[ℂ]
  H} {ESub : (H →L[ℂ] H) → (H →L[ℂ] H)} {eSub : H →L[ℂ] H} {idx : ℝ} (hT : IsFiniteIndexJonesTower N
  M tr E e idx) (hTun : IsDownwardTunnel Nsub N (M 0) tr ESub eSub idx) : ∃ (EDual EN : (H →L[ℂ] H)
  → (H →L[ℂ] H)), IsDualCommutantBasicConstruction N (M 0) Nsub.commutant (e 0) idx EDual eSub ∧
  IsConditionalExpectation N.commutant Nsub.commutant EN ∧ EN eSub = ((idx⁻¹ : ℝ) : ℂ) • 1 ∧ (∀ z ∈
  Nsub.commutant, ((idx : ℂ) • EN (z * eSub)) * eSub = z * eSub) ∧ (∀ k : ℕ, ∀ y ∈ N.commutant, y ∈
  M k → EDual y ∈ (M 0).commutant ∧ EDual y ∈ M k) ∧ (∀ k : ℕ, ∀ w ∈ Nsub.commutant, w ∈ M k → EN w
  ∈ N.commutant ∧ EN w ∈ M k) := by
  have hidx_pos : 0 < idx := zero_lt_one.trans_le hT.1
  have hidx_ne : (idx : ℂ) ≠ 0 := ofReal_ne_zero.mpr (hidx_pos.ne')
  have hsq_c : (sqrt idx : ℂ) * (sqrt idx : ℂ) = (idx : ℂ) := by
    rw [← ofReal_mul, mul_self_sqrt (hidx_pos.le)]
  rcases hTun with ⟨_, _, hJSub, _, hmarkSub, ⟨q, gam, hgam⟩, ⟨r, beta, hbeta⟩⟩
  rcases hT.2.2.2.2.2.2.2.2.2 0 with ⟨m0, lam0, hlam0⟩
  have hJ0 := hT.2.2.2.2.2.1; have htrN := hT.2.2.2.1
  have htrM0 := hT.2.2.2.2.1 0; have htrM1 := hT.2.2.2.2.1 1
  have hdualM := pimsnerPopa_dualExpectation hidx_pos (hT.2.2.1 0) htrM0 htrM1 hJ0
    (hT.2.2.2.2.2.2.2.2.1 0) hlam0
  have hdualN := pimsnerPopa_dualExpectation hidx_pos hT.2.1 htrN htrM0 hJSub hmarkSub hgam
  have hgam_exp := tracial_rightBasis_expand hidx_pos htrN htrM0 hJSub hmarkSub hgam
  set EDual := fun y => ((idx⁻¹ : ℝ) : ℂ) • ∑ i : Fin m0, star (lam0 i) * y * lam0 i
  set EN := fun w => ((idx⁻¹ : ℝ) : ℂ) • ∑ i : Fin q, star (gam i) * w * gam i
  have hEN0_eSub : E 0 eSub = ((idx⁻¹ : ℝ) : ℂ) • 1 := by
    set z := E 0 eSub - ((idx⁻¹ : ℝ) : ℂ) • 1
    have hzN : z ∈ N := N.sub_mem (hJ0.1.2.1 eSub hJSub.2.2.1) (N.smul_mem N.one_mem _)
    refine sub_eq_zero.mp (htrN.2.2.2.2.1 z hzN ?_)
    rw [htrN.2.2.2.2.2.1 (star z) (vna_star hzN) z hzN, sub_mul, tr_sub htrN (N.mul_mem (hJ0.1.2.1
      eSub hJSub.2.2.1) (vna_star hzN)) (N.mul_mem (N.smul_mem N.one_mem _) (vna_star hzN)), ←
      condExp_mul_right hJ0.1 hJSub.2.2.1 (vna_star hzN), hT.2.2.2.2.2.2.2.1 0 _ ((M 0).mul_mem
      hJSub.2.2.1 (hJSub.2.1 (vna_star hzN))), htrM0.2.2.2.2.2.1 eSub hJSub.2.2.1 _ (hJSub.2.1
      (vna_star hzN)), hmarkSub _ (vna_star hzN), smul_mul_assoc, one_mul, htrN.2.2.1 _ _ (vna_star
      hzN), sub_self]
  let lamL : Fin q → H →L[ℂ] H := fun i => (sqrt idx : ℂ) • (eSub * gam i)
  have hlm : ∀ i, lamL i ∈ M 0 := fun i =>
    (M 0).smul_mem ((M 0).mul_mem hJSub.2.2.1 (hJSub.2.1 (hgam.1 i))) _
  have hlamL : IsRightPimsnerPopaBasis (M 0) (e 0) lamL := by
    refine ⟨hlm, ?_⟩
    have hcr : ∀ i j, E 0 (lamL i * star (lamL j)) = ESub (gam i * star (gam j)) := fun i j => by
      have ha : ESub (gam i * star (gam j)) ∈ N :=
        hJSub.1.1 (hJSub.1.2.1 _ (N.mul_mem (hgam.1 i) (vna_star (hgam.1 j))))
      have hp : lamL i * star (lamL j) = (idx : ℂ) • (ESub (gam i * star (gam j)) * eSub) := by
        simp only [lamL, star_smul, star_mul, hJSub.2.2.2.1, star_def, conj_ofReal,
          mul_smul_comm, smul_mul_assoc, smul_smul, hsq_c]
        rw [mul_assoc eSub, ← mul_assoc (gam i),
          ← mul_assoc eSub, hJSub.2.2.2.2.2.2.1 _ (N.mul_mem (hgam.1 i) (vna_star (hgam.1 j)))]
      rw [hp, hJ0.1.2.2.2.2.1 _ _ ((M 0).mul_mem (hJSub.2.1 ha) hJSub.2.2.1),
        condExp_mul_left hJ0.1 ha hJSub.2.2.1, hEN0_eSub, mul_smul_comm, mul_one,
        smul_smul, ofReal_inv, mul_inv_cancel₀ hidx_ne, one_smul]
    set Q := ∑ i, star (lamL i) * e 0 * lamL i
    refine (proj_eq_one_of_tr htrM1 (sm_vna _ _ _ fun i _ => (M 1).mul_mem ((M 1).mul_mem
      (hJ0.2.1 (vna_star (hlm i))) hJ0.2.2.1) (hJ0.2.1 (hlm i))) (by simp only [star_sum, star_mul,
      star_star, hJ0.2.2.2.1, mul_assoc]) ?_).mpr ?_
    · rw [sum_mul]; simp_rw [mul_sum]; rw [sum_comm]; refine usm fun j => ?_
      have hs : ∀ i, star (lamL i) * e 0 * lamL i * (star (lamL j) * e 0 * lamL j) = (sqrt idx : ℂ)
        • (star (gam i) * ESub (gam i * star (gam j))) * eSub * e 0 * lamL j := fun i => by
        rw [show star (lamL i) * e 0 * lamL i * (star (lamL j) * e 0 * lamL j) = star (lamL i) * (e
          0 * (lamL i * star (lamL j)) * e 0) * lamL j by simp only [mul_assoc], hJ0.2.2.2.2.2.2.1 _
          ((M 0).mul_mem (hlm i) (vna_star (hlm j))), hcr i j, ← mul_assoc (star (lamL i))]
        congr 2; simp only [lamL, star_smul, star_mul, hJSub.2.2.2.1, star_def, conj_ofReal,
          smul_mul_assoc, mul_assoc,
          hJSub.2.2.2.2.2.1 _ (hJSub.1.2.1 _ (N.mul_mem (hgam.1 i) (vna_star (hgam.1 j))))]
      simp_rw [hs, ← sum_mul, ← smul_sum, ← hgam_exp.2 (star (gam j)) (vna_star (hgam.1 j))]
      simp only [lamL, star_smul, star_mul, hJSub.2.2.2.1, star_def, conj_ofReal, smul_mul_assoc]
    · rw [tr_sum htrM1 _ _ fun i _ => (M 1).mul_mem ((M 1).mul_mem (hJ0.2.1 (vna_star (hlm i)))
        hJ0.2.2.1) (hJ0.2.1 (hlm i)), ← htrM0.1, ← hgam.2, tr_sum htrM0 _ _ fun i _ => (M 0).mul_mem
        ((M 0).mul_mem (hJSub.2.1 (vna_star (hgam.1 i))) hJSub.2.2.1) (hJSub.2.1 (hgam.1 i))]
      refine usm fun i => ?_
      have hgi := hJSub.2.1 (hgam.1 i); have heS := hJSub.2.2.1
      rw [htrM1.2.2.2.2.2.1 _ ((M 1).mul_mem (hJ0.2.1 (vna_star (hlm i))) hJ0.2.2.1) _ (hJ0.2.1 (hlm
        i)), ← mul_assoc, hT.2.2.2.2.2.2.2.2.1 0 _ ((M 0).mul_mem (hlm i) (vna_star (hlm i))), show
        lamL i * star (lamL i) = (idx : ℂ) • ((eSub * gam i) * (star (gam i) * eSub)) by
          simp only [lamL, star_smul, star_mul, hJSub.2.2.2.1, star_def,
            conj_ofReal, mul_smul_comm, smul_mul_assoc, smul_smul, hsq_c, mul_assoc],
        htrM0.2.2.1 _ _ ((M 0).mul_mem ((M 0).mul_mem heS hgi) ((M 0).mul_mem (vna_star hgi) heS)),
        ← mul_assoc, ofReal_inv, inv_mul_cancel₀ hidx_ne, one_mul,
        htrM0.2.2.2.2.2.1 _ ((M 0).mul_mem heS hgi) _ ((M 0).mul_mem (vna_star hgi) heS),
        ← mul_assoc, mul_assoc (star (gam i)), hJSub.2.2.2.2.1]
  have heSub' : eSub ∈ Nsub.commutant := mem_commutant_iff.mpr hJSub.2.2.2.2.2.1
  have hle' : N.commutant ≤ Nsub.commutant := fun _ h => vna_le_commutant hJSub.1.1 h
  have he_comm : ∀ a ∈ (M 0).commutant, eSub * a = a * eSub :=
    fun a ha => (mem_commutant_iff.mp ha eSub hJSub.2.2.1).symm
  have he_cov : ∀ y ∈ N.commutant, eSub * y * eSub = EDual y * eSub := fun y hy => by
    symm; rw [← he_comm _ (hdualM.2.1.2.1 y hy), hdualM.2.2 q lamL hlamL y hy]
    simp only [lamL, star_smul, star_mul, hJSub.2.2.2.1, star_def, conj_ofReal,
      mul_smul_comm, smul_mul_assoc, smul_smul, hsq_c, ← smul_sum,
      ofReal_inv, inv_mul_cancel₀ hidx_ne, one_smul, mul_sum]
    trans (eSub * y * eSub) * ∑ i, ESub (1 * star (gam i)) * gam i
    · rw [mul_sum]; refine usm fun i => ?_; have hEi := hJSub.1.2.1 _ (vna_star (hgam.1 i))
      simp only [← mul_assoc, hJSub.2.2.2.2.2.2.1 _ (vna_star (hgam.1 i)), one_mul]
      rw [← hJSub.2.2.2.2.2.1 _ hEi, mul_assoc eSub _ y,
        ← mem_commutant_iff.mp hy _ (hJSub.1.1 hEi), ← mul_assoc eSub y,
        mul_assoc (eSub * y), ← hJSub.2.2.2.2.2.1 _ hEi]; simp only [mul_assoc]
    · rw [← hgam_exp.1 1 N.one_mem, mul_one]
  have hkey : ∀ z ∈ Nsub.commutant, ((idx : ℂ) • EN (z * eSub)) * eSub = z * eSub := fun z hz => by
    simp only [EN, smul_smul, ofReal_inv, mul_inv_cancel₀ hidx_ne, one_smul, sum_mul]
    trans (∑ i, star (gam i) * ESub (gam i * 1)) * (z * eSub)
    · rw [sum_mul]; refine usm fun i => ?_
      rw [← mul_assoc (star (gam i)) z, mul_assoc (star (gam i) * z), mul_assoc (star (gam i) * z),
        hJSub.2.2.2.2.2.2.1 _ (hgam.1 i), mul_one, ← mul_assoc _ _ eSub, mul_assoc (star (gam i)),
        mem_commutant_iff.mp hz _ (hJSub.1.2.1 _ (hgam.1 i))]; simp only [mul_assoc]
    · rw [← hgam_exp.2 1 N.one_mem, one_mul]
  have hJD : IsJonesBasicConstruction (M 0).commutant N.commutant Nsub.commutant EDual eSub :=
    ⟨hdualM.2.1, hle', heSub', hJSub.2.2.2.1, hJSub.2.2.2.2.1, he_comm, he_cov, fun a ha h0 => by
        rw [← mul_one a, ← hgam.2, mul_sum]; refine sum_eq_zero fun i _ => ?_
        rw [← mul_assoc a, ← mul_assoc a, mem_commutant_iff.mp ha _ (hJSub.2.1 (vna_star (hgam.1
          i))), mul_assoc (star (gam i)), h0, mul_zero, zero_mul],
      basicConstruction_gen_of_pull hle' heSub' hbeta fun z hz => ⟨(idx : ℂ) • EN (z * eSub),
        N.commutant.smul_mem (hdualN.2.1.2.1 _ (Nsub.commutant.mul_mem hz heSub')) _, hkey z hz⟩⟩
  have hENe : EN eSub = ((idx⁻¹ : ℝ) : ℂ) • 1 := by simp only [EN, hgam.2]
  have hmk : ∀ {s} (f : Fin s → H →L[ℂ] H), (∀ i, f i ∈ M 0) → ∀ k x, x ∈ M k → ((idx⁻¹ : ℝ) : ℂ) •
    (∑ i, star (f i) * x * f i) ∈ M k := fun f hf k x hx => (M k).smul_mem (sm_vna _ _ _ fun i
    _ => (M k).mul_mem ((M k).mul_mem (vna_star (tower_mono hT (k.zero_le) (hf i))) hx) (tower_mono
    hT (k.zero_le) (hf i))) _
  exact ⟨EDual, EN, ⟨hJD, hdualM.2.2, ⟨EN, hdualN.2.1, hENe⟩, ⟨r, beta, hbeta⟩⟩, hdualN.2.1,
    hENe, hkey, fun k y hy hyk => ⟨hdualM.2.1.2.1 y hy, hmk lam0 hlam0.1 k y hyk⟩,
    fun k w hw hwk => ⟨hdualN.2.1.2.1 w hw, hmk gam (fun i => hJSub.2.1 (hgam.1 i)) k w hwk⟩⟩
private lemma sliceProjection_props {Nsub N : VonNeumannAlgebra H} {M : ℕ → VonNeumannAlgebra H} {tr
  : (H →L[ℂ] H) → ℂ} {E : ℕ → (H →L[ℂ] H) → (H →L[ℂ] H)} {e : ℕ → H →L[ℂ] H} {ESub EDual : (H →L[ℂ]
  H) → (H →L[ℂ] H)} {eSub : H →L[ℂ] H} {idx : ℝ} (hT : IsFiniteIndexJonesTower N M tr E e idx) (hTun
  : IsDownwardTunnel Nsub N (M 0) tr ESub eSub idx) (hJD : IsJonesBasicConstruction (M 0).commutant
  N.commutant Nsub.commutant EDual eSub) {k r : ℕ} {nu : Fin r → H →L[ℂ] H} (hnu : IsSliceRightBasis
  N (M k) EDual nu) : let Pk : H →L[ℂ] H := ∑ i : Fin r, star (nu i) * eSub * nu i; Pk ∈
  Nsub.commutant ∧ Pk ∈ M k ∧ star Pk = Pk ∧ Pk * Pk = Pk ∧ (∀ x ∈ N.commutant, x ∈ M k → Pk * (x *
  eSub) = x * eSub) ∧ (∀ {m : ℕ} (mu : Fin m → H →L[ℂ] H), (∀ j, mu j ∈ N.commutant ∧ mu j ∈ M k) →
  Pk * (∑ j, star (mu j) * eSub * mu j) = ∑ j, star (mu j) * eSub * mu j) := by
  have heMk : eSub ∈ M k := tower_mono hT (k.zero_le) hTun.2.2.1.2.2.1
  have hact : ∀ x ∈ N.commutant, x ∈ M k → (∑ i, star (nu i) * eSub * nu i) * (x * eSub) = x * eSub
    := fun x hxN hxM => by
    conv_rhs => rw [hnu.2 x hxN hxM]
    rw [sum_mul, sum_mul]; exact usm fun i => by
      simp only [mul_assoc]; rw [← mul_assoc (nu i), ← mul_assoc eSub,
        hJD.2.2.2.2.2.2.1 _ (N.commutant.mul_mem (hnu.1 i).1 hxN)]
  have hdom : ∀ {m : ℕ} (mu : Fin m → H →L[ℂ] H), (∀ j, mu j ∈ N.commutant ∧ mu j ∈ M k) → (∑ i,
    star (nu i) * eSub * nu i) * (∑ j, star (mu j) * eSub * mu j) = ∑ j, star (mu j) * eSub * mu j
    := fun mu hmu => by
    rw [mul_sum]; exact usm fun j => by
      rw [← mul_assoc, hact _ (vna_star (hmu j).1) (vna_star (hmu j).2)]
  exact ⟨sm_vna _ _ _ fun i _ => Nsub.commutant.mul_mem (Nsub.commutant.mul_mem (hJD.2.1
    (vna_star (hnu.1 i).1)) hJD.2.2.1) (hJD.2.1 (hnu.1 i).1), sm_vna _ _ _ fun i _ => (M
    k).mul_mem ((M k).mul_mem (vna_star (hnu.1 i).2) heMk) (hnu.1 i).2,
    by simp only [star_sum, star_mul, star_star, hJD.2.2.2.1, mul_assoc],
    hdom nu hnu.1, hact, hdom⟩

/-- **Theorem 1 (Four-way TFAE, monotonicity, and realization invariance for level-`k`
Pimsner-Popa bases in higher relative commutants).**
For every finite-index `II_1` subfactor Markov Jones tower `N ≤ M 0 ≤ M 1 ≤ ...` of index `idx ≥ 1`
with downward tunnel `(Nsub ≤ N ≤ M 0, eSub)` and any slice basis `nu` of
`(M_0' ∩ M_k ≤ N' ∩ M_k)` defining the canonical orthogonal projection
`Pk = ∑ i, star (nu i) * eSub * nu i ∈ Nsub' ∩ M_k`:
1. `HasLevelRelCommBasis N M eSub k` holds iff `N'` is algebraically generated over `(M 0)'` by
   `N' ∩ M_k`, iff `Pk = 1`, iff `idx⁻¹ • ∑ i, star (nu i) * nu i = 1`, iff `tr Pk = 1`, iff
   `Nsub' ∩ M_k` is algebraically spanned by `(N' ∩ M_k) * eSub * (N' ∩ M_k)`.
2. `0 ≤ (tr Pk).re ≤ 1`, `(tr Pk).im = 0`, and if `nu'` is a slice basis at any `k' ≥ k` with
   projection `Pk'`, then `Pk' * Pk = Pk` and `(tr Pk).re ≤ (tr Pk').re`.
3. For every dual commutant basic construction realization `(C', ED', eDual')` of `N ≤ M 0`,
   `HasLevelRelCommBasis N M eDual' k ↔ HasLevelRelCommBasis N M eSub k` and
   `HasHigherRelCommBasis N M eDual' ↔ HasHigherRelCommBasis N M eSub`. -/
theorem level_relCommBasis_tfae {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] {Nsub N : VonNeumannAlgebra H} {M : ℕ → VonNeumannAlgebra H}
    {tr : (H →L[ℂ] H) → ℂ} {E : ℕ → (H →L[ℂ] H) → (H →L[ℂ] H)} {e : ℕ → H →L[ℂ] H}
    {ESub : (H →L[ℂ] H) → (H →L[ℂ] H)} {eSub : H →L[ℂ] H} {idx : ℝ}
    (hT : IsFiniteIndexJonesTower N M tr E e idx)
    (hTun : IsDownwardTunnel Nsub N (M 0) tr ESub eSub idx)
    {EDual : (H →L[ℂ] H) → (H →L[ℂ] H)}
    (hED : ∀ (m : ℕ) (lam : Fin m → H →L[ℂ] H), IsRightPimsnerPopaBasis (M 0) (e 0) lam →
      ∀ y ∈ N.commutant, EDual y = ((idx⁻¹ : ℝ) : ℂ) • ∑ i : Fin m, star (lam i) * y * lam i)
    {k r : ℕ} {nu : Fin r → H →L[ℂ] H} (hnu : IsSliceRightBasis N (M k) EDual nu) :
    let Pk : H →L[ℂ] H := ∑ i : Fin r, star (nu i) * eSub * nu i
    (HasLevelRelCommBasis N M eSub k ↔
        ∀ y ∈ N.commutant, ∃ (s : ℕ) (a x : Fin s → H →L[ℂ] H),
          (∀ l, a l ∈ (M 0).commutant) ∧ (∀ l, x l ∈ N.commutant ∧ x l ∈ M k) ∧
          y = ∑ l : Fin s, a l * x l) ∧
      (HasLevelRelCommBasis N M eSub k ↔ Pk = 1) ∧
      (Pk = 1 ↔ ((idx⁻¹ : ℝ) : ℂ) • ∑ i : Fin r, star (nu i) * nu i = 1) ∧
      (Pk = 1 ↔ tr Pk = 1) ∧
      (Pk = 1 ↔ ∀ w : H →L[ℂ] H, w ∈ Nsub.commutant → w ∈ M k →
        ∃ (s : ℕ) (u v : Fin s → H →L[ℂ] H),
          (∀ l, u l ∈ N.commutant ∧ u l ∈ M k) ∧ (∀ l, v l ∈ N.commutant ∧ v l ∈ M k) ∧
          w = ∑ l : Fin s, u l * eSub * v l) ∧
      (0 ≤ (tr Pk).re ∧ (tr Pk).re ≤ 1 ∧ (tr Pk).im = 0) ∧
      (∀ {k' r' : ℕ} (_ : k ≤ k') (nu' : Fin r' → H →L[ℂ] H),
        IsSliceRightBasis N (M k') EDual nu' →
          (∑ j : Fin r', star (nu' j) * eSub * nu' j) * Pk = Pk ∧
            (tr Pk).re ≤ (tr (∑ j : Fin r', star (nu' j) * eSub * nu' j)).re) ∧
      (∀ (C' : VonNeumannAlgebra H) (ED' : (H →L[ℂ] H) → (H →L[ℂ] H)) (eDual' : H →L[ℂ] H),
        IsDualCommutantBasicConstruction N (M 0) C' (e 0) idx ED' eDual' →
          (HasLevelRelCommBasis N M eDual' k ↔ HasLevelRelCommBasis N M eSub k) ∧
            (HasHigherRelCommBasis N M eDual' ↔ HasHigherRelCommBasis N M eSub)) := by
  have hidx_pos : 0 < idx := zero_lt_one.trans_le hT.1
  rcases tunnel_induces_dualBasicConstruction hT hTun with
    ⟨ED₀, EN, hD₀, hEN, hENe, hkey, _, hEN_Mk⟩
  rcases hT.2.2.2.2.2.2.2.2.2 0 with ⟨m0, lam0, hlam0⟩
  have hED_eq : ∀ y ∈ N.commutant, EDual y = ED₀ y := fun y hy => by
    rw [hED m0 lam0 hlam0 y hy, hD₀.2.1 m0 lam0 hlam0 y hy]
  have to₀ : ∀ {k' r'} {f : Fin r' → H →L[ℂ] H}, IsSliceRightBasis N (M k') EDual f →
      IsSliceRightBasis N (M k') ED₀ f := fun hf => ⟨hf.1, fun x hN hM =>
    (hf.2 x hN hM).trans (sum_congr rfl fun i _ => by
      rw [hED_eq _ (N.commutant.mul_mem (hf.1 i).1 hN)])⟩
  rcases sliceProjection_props hT hTun hD₀.1 (to₀ hnu) with
    ⟨hPk_sub, hPk_Mk, hPk_star, hPk_sq, hPk_act, hPk_dom⟩
  intro Pk
  have hLP : HasLevelRelCommBasis N M eSub k ↔ Pk = 1 :=
    ⟨fun ⟨_, mu, ⟨_, hs⟩, hm⟩ => by simpa [hs] using hPk_dom mu hm,
      fun h1 => ⟨r, nu, ⟨fun i => (hnu.1 i).1, h1⟩, hnu.1⟩⟩
  have hLM : HasLevelRelCommBasis N M eSub k ↔ ∀ y ∈ N.commutant,
      ∃ (s : ℕ) (a x : Fin s → H →L[ℂ] H), (∀ l, a l ∈ (M 0).commutant) ∧
        (∀ l, x l ∈ N.commutant ∧ x l ∈ M k) ∧ y = ∑ l, a l * x l := by
    refine ⟨fun ⟨m, mu, hb, hm⟩ y hy => ⟨m, fun j => ED₀ (y * star (mu j)), mu,
      fun j => hD₀.1.1.2.1 _ (N.commutant.mul_mem hy (vna_star (hb.1 j))), hm,
      (rightBasis_iff_expansion hidx_pos hD₀.1 hEN hENe hD₀.2.2.2 hb.1).mp hb y hy⟩, fun hmod => ?_⟩
    rw [hLP]; rcases hD₀.2.2.2 with ⟨t, beta, hbm, hbs⟩
    conv_lhs => rw [← mul_one Pk, ← hbs, mul_sum]
    refine (sum_congr rfl fun l _ => ?_).trans hbs
    rcases hmod _ (hbm l) with ⟨s, a, x, ha, hx, he⟩
    rw [← mul_assoc]; congr 1
    rw [he]; simp only [star_sum, star_mul, sum_mul, mul_sum]; refine sum_congr rfl fun j _ => ?_
    have hc := (hD₀.1.2.2.2.2.2.1 _ (vna_star (ha j))).symm
    rw [mul_assoc (star (x j)), hc, ← mul_assoc (star (x j)), ← mul_assoc Pk,
      hPk_act _ (vna_star (hx j).1) (vna_star (hx j).2), mul_assoc, ← hc, ← mul_assoc]
  have hEN_Pk : EN Pk = ((idx⁻¹ : ℝ) : ℂ) • ∑ i, star (nu i) * nu i := by
    rw [condExp_sum hEN _ _ fun i _ => Nsub.commutant.mul_mem
      (Nsub.commutant.mul_mem (hD₀.1.2.1 (vna_star (hnu.1 i).1)) hD₀.1.2.2.1)
      (hD₀.1.2.1 (hnu.1 i).1), smul_sum]
    exact sum_congr rfl fun i _ => by
      rw [hEN.2.2.2.2.2.2.1 _ (vna_star (hnu.1 i).1) eSub hD₀.1.2.2.1 _ (hnu.1 i).1,
        hENe, mul_smul_comm, smul_mul_assoc, mul_one]
  have hPE : Pk = 1 ↔ ((idx⁻¹ : ℝ) : ℂ) • ∑ i, star (nu i) * nu i = 1 := by
    rw [← hEN_Pk]; refine ⟨fun h => h ▸ condExp_one hEN, fun h1 => ?_⟩
    have hq := Nsub.commutant.sub_mem Nsub.commutant.one_mem hPk_sub
    refine (sub_eq_zero.mp (hEN.2.2.2.2.2.2.2.2 (1 - Pk) hq ?_)).symm
    rw [star_sub, star_one, hPk_star, show (1 - Pk) * (1 - Pk) = 1 - Pk by
      rw [mul_sub, mul_one, sub_mul, one_mul, hPk_sq, sub_self, sub_zero],
      condExp_sub hEN Nsub.commutant.one_mem hPk_sub, condExp_one hEN, h1, sub_self]
  have heMk : eSub ∈ M k := tower_mono hT (k.zero_le) hTun.2.2.1.2.2.1
  have hPB : Pk = 1 ↔ ∀ w ∈ Nsub.commutant, w ∈ M k →
      ∃ (s : ℕ) (u v : Fin s → H →L[ℂ] H), (∀ l, u l ∈ N.commutant ∧ u l ∈ M k) ∧
        (∀ l, v l ∈ N.commutant ∧ v l ∈ M k) ∧ w = ∑ l, u l * eSub * v l := by
    refine ⟨fun h1 w hwS hwM => ?_, fun hbc => ?_⟩
    · refine ⟨r, fun i => (idx : ℂ) • EN (w * star (nu i) * eSub), nu, fun i => ?_, hnu.1, ?_⟩
      · rcases hEN_Mk k _ (Nsub.commutant.mul_mem (Nsub.commutant.mul_mem hwS
          (hD₀.1.2.1 (vna_star (hnu.1 i).1))) hD₀.1.2.2.1)
          ((M k).mul_mem ((M k).mul_mem hwM (vna_star (hnu.1 i).2)) heMk) with ⟨h1', h2'⟩
        exact ⟨N.commutant.smul_mem h1' _, (M k).smul_mem h2' _⟩
      · conv_lhs => rw [← mul_one w, ← h1]; simp only [Pk, mul_sum, ← mul_assoc]
        exact sum_congr rfl fun i _ => by
          rw [hkey _ (Nsub.commutant.mul_mem hwS (hD₀.1.2.1 (vna_star (hnu.1 i).1)))]
    · rcases hbc 1 Nsub.commutant.one_mem (M k).one_mem with ⟨s, u, v, hu, _, h1⟩
      conv_lhs => rw [← mul_one Pk, h1, mul_sum]
      exact (sum_congr rfl fun l _ => by
        rw [← mul_assoc, hPk_act _ (hu l).1 (hu l).2]).trans h1.symm
  refine ⟨hLM, hLP, hPE, proj_eq_one_of_tr (hT.2.2.2.2.1 k) hPk_Mk hPk_star hPk_sq, hPB,
    proj_tr_le_one (hT.2.2.2.2.1 k) hPk_Mk hPk_star hPk_sq, fun hk nu' hnu' => ?_,
    fun C' ED' e' hD' => ?_⟩
  · rcases sliceProjection_props hT hTun hD₀.1 (to₀ hnu') with ⟨_, hM', hS', hQ', _, hD'⟩
    have hm := hD' nu fun i => ⟨(hnu.1 i).1, tower_mono hT hk (hnu.1 i).2⟩
    exact ⟨hm, proj_tr_mono (hT.2.2.2.2.1 _) (tower_mono hT hk hPk_Mk) hM' hPk_star hS'
      hPk_sq hQ' hm⟩
  · have hi : ∀ {m} (f : Fin m → H →L[ℂ] H), _ := fun f =>
      dualBasis_iff_of_realizations hidx_pos ⟨m0, lam0, hlam0⟩ hD' hD₀ f
    exact ⟨⟨fun ⟨m, f, b, h⟩ => ⟨m, f, (hi f).mp b, h⟩, fun ⟨m, f, b, h⟩ => ⟨m, f, (hi f).mpr b,
        h⟩⟩,
      ⟨fun ⟨m, f, b, h⟩ => ⟨m, f, (hi f).mp b, h⟩, fun ⟨m, f, b, h⟩ => ⟨m, f, (hi f).mpr b, h⟩⟩⟩

end GeneralTheory

/-! ## Part II: GNS infrastructure and dihedral `II_1` subfactor towers -/

section GNSInfrastructure
open Complex (star_def)
open Finset hiding sum_apply card_fin
open ContinuousLinearMap (star_eq_adjoint adjoint_inner_right adjoint_inner_left)
open Fintype (sum_prod_type sum_sum_type sum_bool card_fin)
open Real (sqrt mul_self_sqrt)
open Finsupp (update update_apply)
open Equiv (prodCongr sumCongr mulLeft addRight)
open Function (support Injective)
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
private abbrev FGrp (α : Type) : Type := FreeGroup α
private def fgen {α : Type} : α → FGrp α := FreeGroup.of
private def fmap {α : Type} (σ : Equiv.Perm α) : FGrp α →* FGrp α := FreeGroup.map σ
private def fmapEquiv {α : Type} (σ : Equiv.Perm α) : Equiv.Perm (FGrp α) :=
  (FreeGroup.freeGroupCongr σ).toEquiv
private def fchi {α : Type} (c : α → Bool) : FGrp α →* ℂ :=
  (Units.coeHom ℂ).comp (FreeGroup.lift fun a => if c a then (-1 : ℂˣ) else 1)
private lemma fchi_pm {α : Type} (c : α → Bool) (w : FGrp α) : fchi c w = 1 ∨ fchi c w = -1 := by
  have h1 : ∀ u : ℂˣ, u = 1 ∨ u = -1 → ∀ v : ℂˣ, v = 1 ∨ v = -1 →
      u * v = 1 ∨ u * v = -1 := by rintro _ (rfl | rfl) _ (rfl | rfl) <;> simp
  set g := FreeGroup.lift fun a : α => if c a then (-1 : ℂˣ) else 1
  have hu : g w = 1 ∨ g w = -1 := by
    let _ := Classical.decEq α; rw [← FreeGroup.mk_toWord (x := w), FreeGroup.lift_mk]
    induction w.toWord with
    | nil => left; rfl
    | cons p l ih =>
      simp only [List.map_cons, List.prod_cons]; refine h1 _ ?_ _ ih
      cases p.2 <;> cases c p.1 <;> simp
  rcases hu with h | h <;> [left; right] <;> simp [fchi, g, h]
private lemma fchi_mul_self {α : Type} (c : α → Bool) (w : FGrp α) : fchi c w * fchi c w = 1 := by
  rcases fchi_pm c w with h | h <;> simp [h]
private lemma fchi_star {α : Type} (c : α → Bool) (w : FGrp α) : star (fchi c w) = fchi c w := by
  rcases fchi_pm c w with h | h <;> simp [h]
private lemma fchi_norm {α : Type} (c : α → Bool) (w : FGrp α) : ‖fchi c w‖ = 1 := by
  rcases fchi_pm c w with h | h <;> simp [h]
private lemma fchi_fmap {α : Type} (c : α → Bool) (σ : Equiv.Perm α) (hc : ∀ a, c (σ a) = c a) (w :
  FGrp α) : fchi c (fmap σ w) = fchi c w := by
  have he : (FreeGroup.lift fun a => if c a then (-1 : ℂˣ) else 1).comp (FreeGroup.map σ) =
    FreeGroup.lift fun a => if c a then (-1 : ℂˣ) else 1 :=
    FreeGroup.ext_hom _ _ fun a => by simp [FreeGroup.map.of, hc]
  exact congr_arg (Units.val : ℂˣ → ℂ) (DFunLike.congr_fun he w)
private abbrev OrbAlpha (G : Type) : Type := Option (ℕ × G)
private def orbPerm {G : Type} [Group G] (g : G) : Equiv.Perm (OrbAlpha G) where
  toFun := Option.map fun p => (p.1, g * p.2)
  invFun := Option.map fun p => (p.1, g⁻¹ * p.2)
  left_inv x := by cases x <;> simp
  right_inv x := by cases x <;> simp
private def orbAct {G : Type} [Group G] (g : G) : FGrp (OrbAlpha G) →* FGrp (OrbAlpha G) :=
  fmap (orbPerm g)
private lemma orbAct_one {G : Type} [Group G] (w : FGrp (OrbAlpha G)) : orbAct 1 w = w := by
  have : orbAct (1 : G) = MonoidHom.id _ :=
    FreeGroup.ext_hom _ _ fun x => by cases x <;> simp [orbAct, fmap, orbPerm, FreeGroup.map.of]
  exact DFunLike.congr_fun this w
private lemma orbAct_mul {G : Type} [Group G] (g₁ g₂ : G) (w : FGrp (OrbAlpha G)) : orbAct (g₁ * g₂)
  w = orbAct g₁ (orbAct g₂ w) := by
  have : orbAct (g₁ * g₂) = (orbAct g₁).comp (orbAct g₂) := FreeGroup.ext_hom _ _ fun x => by
    cases x <;> simp [orbAct, fmap, orbPerm, FreeGroup.map.of, mul_assoc]
  exact DFunLike.congr_fun this w
private def orbGen {G : Type} (n : ℕ) (g : G) : FGrp (OrbAlpha G) := FreeGroup.of (some (n, g))
private lemma orbAct_orbGen {G : Type} [Group G] (g h : G) (n : ℕ) : orbAct g (orbGen n h) = orbGen
  n (g * h) := FreeGroup.map.of
private lemma orbGen_inj {G : Type} {n₁ n₂ : ℕ} {g₁ g₂ : G} (h : orbGen n₁ g₁ = orbGen n₂ g₂) : (n₁,
  g₁) = (n₂, g₂) := Option.some.inj (FreeGroup.of_injective h)
private lemma fg_red_app {α : Type} [DecidableEq α] : ∀ {l r : List (α × Bool)}, FreeGroup.reduce l
  = l → FreeGroup.reduce r = r → (∀ a ∈ l, ∀ b ∈ r, a.1 ≠ b.1) → FreeGroup.reduce (l ++ r) = l ++ r
  | [], _, _, hr, _ => hr
  | [x], [], _, _, _ => rfl
  | [x], b :: t, _, hr, hd => by
    simp only [List.singleton_append, FreeGroup.reduce.cons, hr]
    exact if_neg fun h => hd x (by simp) b (by simp) h.1
  | x :: y :: l, r, hl, hr, hd => by
    have hyl : FreeGroup.reduce (y :: l) = y :: l := by
      have h0 := hl; rw [FreeGroup.reduce.cons] at h0
      rcases e : FreeGroup.reduce (y :: l) with _ | ⟨u, v⟩
      · simp [e] at h0
      · simp only [e] at h0; split_ifs at h0
        · have := congr_arg List.length h0
          have hle := (FreeGroup.reduce.red (L := y :: l)).sublist.length_le
          rw [e] at hle; simp at this hle; omega
        · exact (List.cons.inj h0).2
    have hxy : ¬(x.1 = y.1 ∧ x.2 = !y.2) := fun h => by
      rw [FreeGroup.reduce.cons, hyl] at hl; dsimp only at hl
      rw [if_pos h] at hl; have := congr_arg List.length hl; simp at this; omega
    have ih := fg_red_app hyl hr fun a ha => hd a (List.mem_cons_of_mem _ ha)
    rw [List.cons_append, FreeGroup.reduce.cons,
      show FreeGroup.reduce ((y :: l) ++ r) = y :: (l ++ r) from ih]; exact if_neg hxy
private lemma orb_fresh_inj {G : Type} [Group G] {w : FGrp (OrbAlpha G)} (hw : w ≠ 1) : ∃ N : ℕ, (∀
  g₁ g₂ : G, Injective fun k => (orbGen (N + k) g₁)⁻¹ * w * orbGen (N + k) g₂) ∧ (∀ g₁ g₂ : G, g₁ ≠
  g₂ → Injective fun k => w * orbGen (N + k) g₁ * (orbGen (N + k) g₂)⁻¹) := by
  let _ := Classical.decEq G
  let bd : OrbAlpha G × Bool → ℕ := fun p => match p.1 with | some (n, _) => n + 1 | none => 0
  have hfl : ∀ {x : ℕ} {l : List ℕ}, x ∈ l → x ≤ l.foldr max 0 := by
    intro x l hx; induction l with
    | nil => cases hx
    | cons a t ih =>
      rcases List.mem_cons.mp hx with rfl | h
      · exact le_max_left _ _
      · exact (ih h).trans (le_max_right _ _)
  let N := (w.toWord.map bd).foldr max 0
  have hlt : ∀ p ∈ w.toWord, bd p ≤ N := fun p hp => hfl (List.mem_map_of_mem hp)
  have hne : ∀ k g p, p ∈ w.toWord → p.1 ≠ some (N + k, g) := fun k g p hp he => by
    have := hlt p hp; simp only [bd, he] at this; omega
  have hwn : w.toWord ≠ [] := mt FreeGroup.toWord_eq_nil_iff.mp hw
  refine ⟨N, fun g₁ g₂ k₁ k₂ he => ?_, fun g₁ g₂ hg k₁ k₂ he => ?_⟩
  · have hgl : ∀ k, (((orbGen (N + k) g₁)⁻¹ * w * orbGen (N + k) g₂).toWord).getLast? = some (some
      (N + k, g₂), true) := fun k => by
      have h1 : (w * orbGen (N + k) g₂).toWord = w.toWord ++ [(some (N + k, g₂), true)] := by
        rw [FreeGroup.toWord_mul, orbGen, FreeGroup.toWord_of]
        exact fg_red_app (FreeGroup.reduce_toWord w) rfl fun a ha b hb => by
          rw [List.mem_singleton.mp hb]; exact hne k g₂ a ha
      rcases hw0 : w.toWord with _ | ⟨hd, tl⟩
      · exact (hwn hw0).elim
      · have hhd : (some (N + k, g₁), false).1 ≠ hd.1 :=
          (hne k g₁ hd (hw0 ▸ List.mem_cons_self)).symm
        have hr1 : FreeGroup.reduce (hd :: (tl ++ [(some (N + k, g₂), true)])) = hd :: (tl ++ [(some
          (N + k, g₂), true)]) := by
          have := FreeGroup.reduce_toWord (w * orbGen (N + k) g₂)
          rwa [h1, hw0, List.cons_append] at this
        have h2 : ((orbGen (N + k) g₁)⁻¹ * (w * orbGen (N + k) g₂)).toWord = (some (N + k, g₁),
          false) :: hd :: (tl ++ [(some (N + k, g₂), true)]) := by
          rw [FreeGroup.toWord_mul, h1, hw0, List.cons_append, orbGen, FreeGroup.toWord_inv,
            FreeGroup.toWord_of]
          change FreeGroup.reduce ((some (N + k, g₁), false) :: hd :: _) = _
          rw [FreeGroup.reduce.cons, hr1]; exact if_neg fun h => hhd h.1
        rw [mul_assoc, h2, ← List.cons_append, ← List.cons_append,
          List.getLast?_append_of_ne_nil _ (List.cons_ne_nil _ _)]; rfl
    have hv := (hgl k₁).symm.trans ((congr_arg (fun u => u.toWord.getLast?) he).trans (hgl k₂))
    have : N + k₁ = N + k₂ := (Prod.mk.inj (Option.some.inj (Prod.mk.inj (Option.some.inj hv)).1)).1
    omega
  · have hgl : ∀ k, ((w * orbGen (N + k) g₁ * (orbGen (N + k) g₂)⁻¹).toWord).getLast? = some (some
      (N + k, g₂), false) := fun k => by
      have hp : (orbGen (N + k) g₁ * (orbGen (N + k) g₂)⁻¹).toWord = [(some (N + k, g₁), true),
        (some (N + k, g₂), false)] := by
        rw [FreeGroup.toWord_mul, orbGen, orbGen, FreeGroup.toWord_of, FreeGroup.toWord_inv,
          FreeGroup.toWord_of]
        exact if_neg fun h => hg (Prod.mk.inj (Option.some.inj h.1)).2
      rw [mul_assoc, FreeGroup.toWord_mul, hp, fg_red_app (FreeGroup.reduce_toWord w)
        (hp ▸ FreeGroup.reduce_toWord _) fun a ha b hb => by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
          rcases hb with rfl | rfl <;> exact hne k _ a ha,
        List.getLast?_append_of_ne_nil _ (List.cons_ne_nil _ _)]; rfl
    have hv := (hgl k₁).symm.trans ((congr_arg (fun u => u.toWord.getLast?) he).trans (hgl k₂))
    have : N + k₁ = N + k₂ := (Prod.mk.inj (Option.some.inj (Prod.mk.inj (Option.some.inj hv)).1)).1
    omega
private lemma sq_sum_le_card_sq {ι : Type*} (s : Finset ι) (f : ι → ℝ) : (∑ i ∈ s, f i) ^ 2 ≤
  (s.card : ℝ) * ∑ i ∈ s, f i ^ 2 := by
  have h0 : 0 ≤ ∑ i ∈ s, ∑ j ∈ s, (f i - f j) ^ 2 :=
    sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _
  have hexp : (∑ i ∈ s, ∑ j ∈ s, (f i - f j) ^ 2) = 2 * ((s.card : ℝ) * ∑ i ∈ s, f i ^ 2 - (∑ i ∈ s,
    f i) ^ 2) := by
    have h1 : ∀ i : ι, (∑ j ∈ s, (f i - f j) ^ 2) = (s.card : ℝ) * f i ^ 2 - 2 * f i * (∑ j ∈ s, f
      j) + ∑ j ∈ s, f j ^ 2 := fun i => by
      have : ∀ j : ι, (f i - f j) ^ 2 = f i ^ 2 - 2 * f i * (f j) + f j ^ 2 := fun _ => by ring
      simp_rw [this, sum_add_distrib, sum_sub_distrib, sum_const, nsmul_eq_mul, ← mul_sum]
    simp_rw [h1, sum_add_distrib, sum_sub_distrib, ← mul_sum, ← sum_mul, sum_const, nsmul_eq_mul]
    have h2 : (∑ x ∈ s, 2 * f x) = 2 * ∑ x ∈ s, f x := (mul_sum ..).symm; rw [h2]; ring
  linarith
private lemma sq_summable_zero_of_inj_sum {α : Type} {f : α → ℂ} (hf : Summable fun u => ‖f u‖ ^ 2)
  {w : α} {m : ℕ} (z : Fin m → ℕ → α) (hinj : ∀ i : Fin m, Injective (z i)) (hle : ∀ k : ℕ, ‖f w‖ ≤
  ∑ i : Fin m, ‖f (z i k)‖) : f w = 0 := by
  by_contra hfw
  have hpos : 0 < ‖f w‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hfw)
  have hsum : Summable fun k : ℕ => (m : ℝ) * ∑ i : Fin m, ‖f (z i k)‖ ^ 2 :=
    (summable_sum fun i _ => hf.comp_injective (hinj i)).mul_left (m : ℝ)
  have hmaj : ∀ k : ℕ, ‖f w‖ ^ 2 ≤ (m : ℝ) * ∑ i : Fin m, ‖f (z i k)‖ ^ 2 := fun k => le_trans
    (pow_le_pow_left₀ (norm_nonneg _) (hle k) 2) (by
      simpa using sq_sum_le_card_sq (univ : Finset (Fin m)) fun i => ‖f (z i k)‖)
  exact (not_summable_iff_tendsto_nat_atTop_of_nonneg fun _ => sq_nonneg _).mpr (by
    simp only [sum_const, card_range, nsmul_eq_mul]
    exact Filter.Tendsto.atTop_mul_const hpos tendsto_natCast_atTop_atTop)
    (Summable.of_nonneg_of_le (fun _ => sq_nonneg _) hmaj hsum)
private abbrev L2Raw (I : Type) : Type := lp (fun _ : I => ℂ) 2
private def L2 (I : Type) : Type := L2Raw I
private noncomputable instance instL2NACG (I : Type) : NormedAddCommGroup (L2 I) :=
  lp.normedAddCommGroup (E := fun _ : I => ℂ) (p := 2)
private noncomputable instance instL2IPS (I : Type) : InnerProductSpace ℂ (L2 I) :=
  lp.instInnerProductSpace (𝕜 := ℂ) (G := fun _ : I => ℂ)
private instance instL2Comp (I : Type) : CompleteSpace (L2 I) :=
  lp.completeSpace (E := fun _ : I => ℂ) (p := 2)
private instance instL2Fun (I : Type) : CoeFun (L2 I) (fun _ => I → ℂ) :=
  ⟨fun ξ : L2Raw I => (ξ : I → ℂ)⟩
private lemma l2_adj_r {I : Type} (T : L2 I →L[ℂ] L2 I) (x y : L2 I) :
    @inner ℂ (L2 I) _ x ((star T) y) = @inner ℂ (L2 I) _ (T x) y := by
  rw [star_eq_adjoint]; exact adjoint_inner_right T x y
private lemma l2_adj_l {I : Type} (T : L2 I →L[ℂ] L2 I) (x y : L2 I) :
    @inner ℂ (L2 I) _ ((star T) x) y = @inner ℂ (L2 I) _ x (T y) := by
  rw [star_eq_adjoint]; exact adjoint_inner_left T y x
private lemma l2_ext {I : Type} {ξ η : L2 I} (h : ∀ i, ξ i = η i) : ξ = η :=
  lp.ext (p := 2) (funext h)
private lemma l2_add {I : Type} (ξ η : L2 I) (i : I) : (ξ + η) i = ξ i + η i := rfl
private lemma l2_sub {I : Type} (ξ η : L2 I) (i : I) : (ξ - η) i = ξ i - η i := rfl
private lemma l2_zero {I : Type} (i : I) : (0 : L2 I) i = 0 := rfl
private lemma l2_smul {I : Type} (c : ℂ) (ξ : L2 I) (i : I) : (c • ξ) i = c * ξ i := rfl
private lemma l2_norm_sq {I : Type} (x : L2 I) : ‖x‖ ^ 2 = ∑' i, ‖x i‖ ^ 2 := by
  have h := lp.norm_rpow_eq_tsum (by norm_num : (0 : ℝ) < (2 : ENNReal).toReal) (x : L2Raw I)
  simp only [ENNReal.toReal_ofNat, Real.rpow_ofNat] at h; exact h
private noncomputable def l2e {I : Type} (i : I) : L2 I :=
  @lp.single I (fun _ => ℂ) _ (Classical.decEq I) 2 i 1
private lemma l2e_eq_zero {I : Type} {i j : I} (h : j ≠ i) : l2e i j = 0 := by
  simp [l2e, lp.single_apply, h]
private lemma l2e_self {I : Type} (i : I) : l2e i i = 1 := by simp [l2e, lp.single_apply]
private lemma l2_memℓp_two {I : Type} {f : I → ℂ} (hf : Summable fun i => ‖f i‖ ^ 2) : Memℓp f 2 :=
  (memℓp_gen_iff (by norm_num : (0 : ℝ) < (2 : ENNReal).toReal)).mpr (by simpa using hf)
private lemma l2_summable_sq {I : Type} (ξ : L2 I) : Summable fun i => ‖ξ i‖ ^ 2 := by
  simpa using (lp.memℓp (ξ : L2Raw I)).summable (by norm_num : (0 : ℝ) < (2 : ENNReal).toReal)
private lemma l2_inner_l2e {I : Type} (i : I) (ξ : L2 I) : @inner ℂ (L2 I) _ (l2e i) ξ = ξ i := by
  refine (lp.inner_eq_tsum (l2e i : L2Raw I) (ξ : L2Raw I)).trans ((tsum_eq_single i ?_).trans ?_)
  · intro j hj; simp [l2e_eq_zero hj]
  · simp [l2e_self]
private lemma l2_norm_l2e {I : Type} (i : I) : ‖(l2e i : L2 I)‖ = 1 := by
  let _ := Classical.decEq I; change ‖(lp.single 2 i (1 : ℂ) : L2Raw I)‖ = 1; simp
private lemma l2_ext_inner {I : Type} {ξ η : L2 I} (h : ∀ i : I, @inner ℂ (L2 I) _ (l2e i) ξ =
  @inner ℂ (L2 I) _ (l2e i) η) : ξ = η := l2_ext fun i => by simpa only [l2_inner_l2e] using h i
private lemma l2_op_ext {I : Type} {S T : L2 I →L[ℂ] L2 I} (h : ∀ i : I, S (l2e i) = T (l2e i)) : S
  = T := by
  ext1 ξ; refine l2_ext fun j => ?_; rw [← l2_inner_l2e, ← l2_inner_l2e]
  have hadj : (star S) (l2e j) = (star T) (l2e j) := l2_ext_inner fun i => by
    rw [l2_adj_r, l2_adj_r, h i]
  have h1 : @inner ℂ (L2 I) _ ((star S) (l2e j)) ξ = @inner ℂ (L2 I) _ ((star T) (l2e j)) ξ := by
    rw [hadj]
  rwa [l2_adj_l, l2_adj_l] at h1
private noncomputable def pOp {I : Type} (σ : Equiv.Perm I) (c : I → ℂ) (hc : ∀ i, ‖c i‖ = 1) :
  L2 I →L[ℂ] L2 I := LinearMap.mkContinuous
  { toFun := fun ξ => (⟨fun i => c (σ.symm i) * ξ (σ.symm i), l2_memℓp_two (by
      simpa only [Function.comp_def, norm_mul, hc, one_mul] using
        σ.symm.summable_iff.mpr (l2_summable_sq ξ))⟩ : L2Raw I)
    map_add' := fun _ _ => l2_ext fun _ => mul_add _ _ _
    map_smul' := fun r x => l2_ext fun i => by
      change c _ * (r • x) _ = r * (c _ * x _); rw [l2_smul, mul_left_comm] } 1
  fun ξ => by
      rw [one_mul]
      let η : L2 I := (⟨fun i => c (σ.symm i) * ξ (σ.symm i), l2_memℓp_two (by
        simpa only [Function.comp_def, norm_mul, hc, one_mul] using
          σ.symm.summable_iff.mpr (l2_summable_sq ξ))⟩ : L2Raw I)
      have heq : ‖η‖ ^ 2 = ‖ξ‖ ^ 2 := by
        rw [l2_norm_sq, l2_norm_sq]; change ∑' i, ‖c (σ.symm i) * ξ (σ.symm i)‖ ^ 2 = _
        simp only [norm_mul, hc, one_mul]; exact Equiv.tsum_eq σ.symm fun i => ‖ξ i‖ ^ 2
      exact le_of_eq ((sq_eq_sq₀ (norm_nonneg η) (norm_nonneg ξ)).mp heq)
private lemma permOp_coeff {I : Type} (σ : Equiv.Perm I) (c : I → ℂ) (hc : ∀ i, ‖c i‖ = 1) (ξ : L2
  I) (i : I) : (pOp σ c hc ξ) i = c (σ.symm i) * ξ (σ.symm i) := rfl
private lemma permOp_l2e {I : Type} (σ : Equiv.Perm I) (c : I → ℂ) (hc : ∀ i, ‖c i‖ = 1) (i : I) :
  pOp σ c hc (l2e i) = c i • l2e (σ i) := by
  refine l2_ext fun j => ?_; rw [permOp_coeff, l2_smul]; by_cases h : σ.symm j = i
  · rw [h, l2e_self, show j = σ i by rw [← h, σ.apply_symm_apply], l2e_self]
  · rw [l2e_eq_zero h, l2e_eq_zero fun he => h (by rw [he, σ.symm_apply_apply]), mul_zero,
      mul_zero]
private lemma permOp_star {I : Type} (σ : Equiv.Perm I) (c : I → ℂ) (hc : ∀ i, ‖c i‖ = 1) : star
  (pOp σ c hc) =
      pOp σ.symm (fun i => star (c (σ.symm i))) (fun i => by simp [hc]) := by
  let _ := Classical.decEq I; refine l2_op_ext fun j => l2_ext_inner fun i => ?_
  rw [l2_adj_r,
    permOp_l2e, permOp_l2e, inner_smul_left, inner_smul_right, l2_inner_l2e, l2_inner_l2e]
  have he : ∀ a b : I, l2e a b = if b = a then 1 else 0 := fun a b =>
    if h : b = a then by rw [h, l2e_self, if_pos rfl] else by rw [l2e_eq_zero h, if_neg h]
  simp only [he]; by_cases h : i = σ.symm j
  · rw [if_pos (show σ i = j by rw [h, σ.apply_symm_apply]), if_pos h, mul_one, mul_one, h]; rfl
  · rw [if_neg (show σ i ≠ j from fun he => h (by rw [← he, σ.symm_apply_apply])), if_neg h,
      mul_zero, mul_zero]
private noncomputable def fOp {I A F : Type} [Fintype F] (sp : I ≃ A × F) (K : F → F → ℂ) : L2 I
  →L[ℂ] L2 I := by
  let B : ℝ := ∑ u, ∑ v, ‖K u v‖; let N : ℝ := Fintype.card F
  have hB : 0 ≤ B := sum_nonneg fun _ _ => sum_nonneg fun _ _ => norm_nonneg _
  have hKl : ∀ u v, ‖K u v‖ ≤ B := fun u v => (single_le_sum (fun _ _ => norm_nonneg _) (mem_univ
    v)).trans (single_le_sum (fun _ _ => sum_nonneg fun _ _ => norm_nonneg _) (mem_univ u))
  have hpt : ∀ (ξ : L2 I) i, ‖∑ v, K (sp i).2 v * ξ (sp.symm ((sp i).1, v))‖ ^ 2 ≤ N * B ^ 2 * ∑ v,
    ‖ξ (sp.symm ((sp i).1, v))‖ ^ 2 := fun ξ i => by
    have h1 : ‖∑ v, K (sp i).2 v * ξ (sp.symm ((sp i).1, v))‖ ≤ B * ∑ v, ‖ξ (sp.symm ((sp i).1, v))‖
      := (norm_sum_le _ _).trans ((sum_le_sum fun v _ => by
        rw [norm_mul]; exact mul_le_mul_of_nonneg_right (hKl _ v) (norm_nonneg _)).trans
        (mul_sum ..).symm.le)
    have h2 := pow_le_pow_left₀ (norm_nonneg _) h1 2; rw [mul_pow] at h2
    have hcs : (∑ v, ‖ξ (sp.symm ((sp i).1, v))‖) ^ 2 ≤ N * ∑ v, ‖ξ (sp.symm ((sp i).1, v))‖ ^ 2 :=
      by
      simpa [N] using sq_sum_le_card_sq univ fun v => ‖ξ (sp.symm ((sp i).1, v))‖
    linarith [mul_le_mul_of_nonneg_left hcs (sq_nonneg B)]
  have hmaj : ∀ ξ : L2 I, Summable (fun i => ∑ v, ‖ξ (sp.symm ((sp i).1, v))‖ ^ 2) ∧ (∑' i, ∑ v, ‖ξ
    (sp.symm ((sp i).1, v))‖ ^ 2) = N * ∑' i, ‖ξ i‖ ^ 2 := fun ξ => by
    have hpa := sp.symm.summable_iff.mpr (l2_summable_sq ξ)
    have hsm : Summable fun i => ∑ v, ‖ξ (sp.symm ((sp i).1, v))‖ ^ 2 := summable_sum fun v _ => by
      rw [← sp.symm.summable_iff]; simpa [Function.comp_def] using (summable_prod_of_nonneg (f :=
        fun p : A × F => ‖ξ (sp.symm (p.1, v))‖ ^ 2) fun _ => sq_nonneg _).mpr ⟨fun _ =>
        (hasSum_fintype _).summable, by
          simpa [tsum_fintype, N] using
            (hpa.comp_injective fun _ _ h => congr_arg Prod.fst h).mul_left N⟩
    refine ⟨hsm, ?_⟩
    have hpb : Summable fun p : A × F => ∑ v, ‖ξ (sp.symm (p.1, v))‖ ^ 2 := by
      simpa [Function.comp_def] using sp.symm.summable_iff.mpr hsm
    rw [← sp.symm.tsum_eq]; simp only [Equiv.apply_symm_apply]
    rw [hpb.tsum_prod' fun _ => (hasSum_fintype _).summable]
    simp only [tsum_fintype, sum_const, card_univ, nsmul_eq_mul, tsum_mul_left, N]
    congr 1; simp_rw [← tsum_fintype (L := SummationFilter.unconditional F)]
    exact (hpa.tsum_prod' fun _ => (hasSum_fintype _).summable).symm.trans
      (sp.symm.tsum_eq fun i => ‖ξ i‖ ^ 2)
  have hm : ∀ ξ : L2 I, Memℓp (fun i => ∑ v, K (sp i).2 v * ξ (sp.symm ((sp i).1, v))) 2 :=
    fun ξ => l2_memℓp_two (.of_nonneg_of_le (fun _ => sq_nonneg _) (hpt ξ) ((hmaj ξ).1.mul_left _))
  refine LinearMap.mkContinuous
    { toFun := fun ξ => (⟨_, hm ξ⟩ : L2Raw I)
      map_add' := fun x y => l2_ext fun i => by
        change (∑ v, K _ v * (x + y) _) = (∑ v, _) + ∑ v, _
        simp only [l2_add, mul_add, sum_add_distrib]
      map_smul' := fun c x => l2_ext fun i => by
        change (∑ v, K _ v * (c • x) _) = c * ∑ v, _
        simp only [l2_smul, mul_sum]; exact usm fun _ => mul_left_comm .. }
    (N * B) fun ξ => ?_
  let η : L2 I := (⟨_, hm ξ⟩ : L2Raw I); refine (sq_le_sq₀ (norm_nonneg η) (by positivity)).mp ?_
  calc ‖η‖ ^ 2 ≤ ∑' i, N * B ^ 2 * ∑ v, ‖ξ (sp.symm ((sp i).1, v))‖ ^ 2 :=
        (l2_norm_sq η).trans_le
          (Summable.tsum_le_tsum (hpt ξ) (l2_summable_sq η) ((hmaj ξ).1.mul_left _))
    _ = (N * B * ‖ξ‖) ^ 2 := by rw [tsum_mul_left, (hmaj ξ).2, ← l2_norm_sq ξ]; ring
private lemma fiberOp_coeff {I A F : Type} [Fintype F] (sp : I ≃ A × F) (K : F → F → ℂ) (ξ : L2 I)
  (i : I) : (fOp sp K ξ) i = ∑ v : F, K (sp i).2 v * ξ (sp.symm ((sp i).1, v)) := rfl
private lemma fiberOp_l2e {I A F : Type} [Fintype F] (sp : I ≃ A × F) (K : F → F → ℂ) (a : A) (v :
  F) : fOp sp K (l2e (sp.symm (a, v))) = ∑ u : F, K u v • l2e (sp.symm (a, u)) := by
  let _ := Classical.decEq I; refine l2_ext fun i => ?_
  have hse : ∀ x y : I, (l2e x : L2 I) y = if y = x then 1 else 0 := fun x y =>
    if h : y = x then by rw [h, l2e_self, if_pos rfl] else by rw [l2e_eq_zero h, if_neg h]
  rw [fiberOp_coeff, ← l2_inner_l2e]
  simp only [inner_sum, inner_smul_right]; simp_rw [l2_inner_l2e, hse]; by_cases ha : (sp i).1 = a
  · rw [sum_eq_single v, sum_eq_single (sp i).2]
    · have hi : i = sp.symm (a, (sp i).2) := by rw [← ha, Prod.mk.eta, sp.symm_apply_apply]
      rw [ha, if_pos rfl, if_pos hi]
    · intro u _ hu
      rw [if_neg (show i ≠ sp.symm (a, u) from fun he => hu (by rw [he]; simp)), mul_zero]
    · intro h; exact False.elim (h (mem_univ _))
    · intro v' _ hv'; rw [if_neg (show sp.symm ((sp i).1, v') ≠ sp.symm (a, v) from fun he =>
        hv' (congr_arg Prod.snd (sp.symm.injective he))), mul_zero]
    · intro h; exact False.elim (h (mem_univ _))
  · rw [sum_eq_zero, sum_eq_zero]
    · intro u _
      rw [if_neg (show i ≠ sp.symm (a, u) from fun he => ha (by rw [he]; simp)), mul_zero]
    · intro v' _; rw [if_neg (show sp.symm ((sp i).1, v') ≠ sp.symm (a, v) from fun he =>
        ha (congr_arg Prod.fst (sp.symm.injective he))), mul_zero]
private lemma fiberOp_star {I A F : Type} [Fintype F] (sp : I ≃ A × F) (K : F → F → ℂ) : star
  (fOp sp K) = fOp sp (fun u v => star (K v u)) := by
  let _ := Classical.decEq I; refine l2_op_ext fun i => l2_ext_inner fun j => ?_
  have hi : i = sp.symm ((sp i).1, (sp i).2) := by simp
  have hj : j = sp.symm ((sp j).1, (sp j).2) := by simp
  rw [l2_adj_r]
  conv_lhs => rw [hj, fiberOp_l2e]
  conv_rhs => rw [hi, fiberOp_l2e]
  have hsw : ∀ x y : I, @inner ℂ (L2 I) _ (l2e x) (l2e y) = if y = x then 1 else 0 := fun x y => by
      rw [l2_inner_l2e]; by_cases h : y = x
      · rw [h, l2e_self, if_pos rfl]
      · rw [l2e_eq_zero (Ne.symm h), if_neg h]
  simp only [inner_sum, inner_smul_right, sum_inner, inner_smul_left]; simp_rw [hsw]
  by_cases ha : (sp i).1 = (sp j).1
  · rw [sum_eq_single (sp i).2, sum_eq_single (sp j).2]
    · rw [if_pos (show i = sp.symm ((sp j).1, (sp i).2) by rw [← ha]; simp),
        if_pos (show sp.symm ((sp i).1, (sp j).2) = j by rw [ha]; simp), mul_one, mul_one]; rfl
    · intro u _ hu; rw [if_neg (show sp.symm ((sp i).1, u) ≠ j from fun he =>
        hu (by simpa using congr_arg (fun x => (sp x).2) he)), mul_zero]
    · intro h; exact False.elim (h (mem_univ _))
    · intro u _ hu; rw [if_neg (show i ≠ sp.symm ((sp j).1, u) from fun he =>
        hu (by simpa using (congr_arg (fun x => (sp x).2) he).symm)), mul_zero]
    · intro h; exact False.elim (h (mem_univ _))
  · rw [sum_eq_zero, sum_eq_zero]
    · intro u _; rw [if_neg (show sp.symm ((sp i).1, u) ≠ j from fun he =>
        ha (by simpa using congr_arg (fun x => (sp x).1) he)), mul_zero]
    · intro u _; rw [if_neg (show i ≠ sp.symm ((sp j).1, u) from fun he =>
        ha (by simpa using congr_arg (fun x => (sp x).1) he)), mul_zero]
private lemma fiberOp_mul {I A F : Type} [Fintype F] (sp : I ≃ A × F) (K₁ K₂ : F → F → ℂ) : fOp
  sp K₁ * fOp sp K₂ = fOp sp (fun u w => ∑ v : F, K₁ u v * K₂ v w) := by
  let _ := Classical.decEq I; refine l2_op_ext fun i => ?_
  have hi : i = sp.symm ((sp i).1, (sp i).2) := by simp
  rw [hi]; change fOp sp K₁ (fOp sp K₂ (l2e (sp.symm ((sp i).1, (sp i).2)))) = _
  simp only [fiberOp_l2e, map_sum, map_smul, smul_sum, smul_smul, sum_smul]; rw [sum_comm]
  exact usm fun _ => usm fun _ => by rw [mul_comm]
private lemma fiberOp_add {I A F : Type} [Fintype F] (sp : I ≃ A × F) (K₁ K₂ : F → F → ℂ) : fOp
  sp K₁ + fOp sp K₂ = fOp sp (fun u v => K₁ u v + K₂ u v) := by
  ext1 ξ; refine l2_ext fun i => ?_; simp only [add_apply, l2_add, fiberOp_coeff, add_mul,
    sum_add_distrib]
private lemma fiberOp_one {I A F : Type} [DecidableEq F] [Fintype F] (sp : I ≃ A × F) : fOp sp
  (fun u v : F => if u = v then (1 : ℂ) else 0) = 1 := by
  let _ := Classical.decEq I; refine l2_op_ext fun i => ?_
  have hi : i = sp.symm ((sp i).1, (sp i).2) := by simp
  conv_lhs => rw [hi, fiberOp_l2e]
  simp [← hi]
private lemma fiberOp_zero {I A F : Type} [Fintype F] (sp : I ≃ A × F) : fOp sp (fun _ _ : F =>
  (0 : ℂ)) = 0 := by
  ext1 ξ; refine l2_ext fun i => ?_; simp only [zero_apply, l2_zero, fiberOp_coeff, zero_mul,
    sum_const_zero]
private noncomputable def antiInv {I : Type} (τ : Equiv.Perm I) (ξ : L2 I) : L2 I :=
  (⟨fun i => star (ξ (τ i)), l2_memℓp_two (by
    simpa only [Function.comp_def, norm_star] using τ.summable_iff.mpr (l2_summable_sq ξ))⟩ :
    L2Raw I)
private lemma antiInv_invol {I : Type} (τ : Equiv.Perm I) (hτ : ∀ i, τ (τ i) = i) (ξ : L2 I) :
  antiInv τ (antiInv τ ξ) = ξ :=
  l2_ext (fun i => by change star (star (ξ (τ (τ i)))) = ξ i; rw [star_star, hτ i])
private lemma antiInv_inner {I : Type} (τ : Equiv.Perm I) (ξ η : L2 I) : @inner ℂ (L2 I) _ (antiInv
  τ ξ) (antiInv τ η) = @inner ℂ (L2 I) _ η ξ := by
  refine (lp.inner_eq_tsum (antiInv τ ξ : L2Raw I) (antiInv τ η : L2Raw I)).trans
    (Eq.trans ?_ (lp.inner_eq_tsum (η : L2Raw I) (ξ : L2Raw I)).symm)
  have h : ∀ i : I, @inner ℂ ℂ _ ((antiInv τ ξ) i) ((antiInv τ η) i) = @inner ℂ ℂ _ (η (τ i)) (ξ (τ
    i)) := fun i => by
    simp only [RCLike.inner_apply, antiInv, star_def, RingHomCompTriple.comp_apply,
      RingHom.id_apply, mul_comm]
  simp_rw [h]; exact Equiv.tsum_eq τ fun i => @inner ℂ ℂ _ (η i) (ξ i)
private lemma antiInv_l2e {I : Type} (τ : Equiv.Perm I) (hτ : ∀ i, τ (τ i) = i) (i : I) : antiInv τ
  (l2e i) = l2e (τ i) := l2_ext (fun j => by
    change star ((l2e i : L2 I) (τ j)) = (l2e (τ i) : L2 I) j
    by_cases h : τ j = i
    · rw [h, l2e_self, show j = τ i by rw [← h, hτ j], l2e_self, star_one]
    · rw [l2e_eq_zero h, l2e_eq_zero fun he => h (by rw [he, hτ i]), star_zero])
private def vnaOfComm (S : Set (H →L[ℂ] H)) (hS : ∀ s ∈ S, star s ∈ S) : VonNeumannAlgebra H where
  carrier := S.centralizer
  mul_mem' {a b} ha hb s hs := by rw [← mul_assoc, ha s hs, mul_assoc, hb s hs, ← mul_assoc]
  one_mem' _ _ := by rw [mul_one, one_mul]
  add_mem' {a b} ha hb s hs := by rw [mul_add, add_mul, ha s hs, hb s hs]
  zero_mem' _ _ := by rw [mul_zero, zero_mul]
  algebraMap_mem' _ _ _ := by simp [Algebra.algebraMap_eq_smul_one]
  star_mem' {a} ha s hs := by
    simpa only [star_mul, star_star] using (congr_arg star (ha (star s) (hS s hs))).symm
  centralizer_centralizer' := Set.Subset.antisymm (fun _ hx s hs => hx s fun _ hy => (hy s hs).symm)
    (fun _ hx _ hy => (hy _ hx).symm)
private lemma vnaOfComm_anti {S₁ S₂ : Set (H →L[ℂ] H)} {h₁ : ∀ s ∈ S₁, star s ∈ S₁} {h₂ : ∀ s ∈ S₂,
  star s ∈ S₂} (hsub : S₁ ⊆ S₂) : vnaOfComm S₂ h₂ ≤ vnaOfComm S₁ h₁ := fun _ hT s hs => hT s (hsub
  hs)
private lemma subset_commutant_vnaOfComm {S : Set (H →L[ℂ] H)} {hS : ∀ s ∈ S, star s ∈ S} {s : H
  →L[ℂ] H} (hs : s ∈ S) : s ∈ (vnaOfComm S hS).commutant := mem_commutant_iff.mpr fun _ hT => hT s
  hs
private lemma gns_tracial_and_sep {I : Type} (i₀ : I) (τ : Equiv.Perm I) (hτ : ∀ i, τ (τ i) = i)
  (Rset : Set (L2 I →L[ℂ] L2 I)) (hRs : ∀ r ∈ Rset, star r ∈ Rset) (hreach : ∀ i : I, ∃ R ∈ Rset, R
  (l2e i₀) = l2e (τ i) ∧ (star R) (l2e i₀) = l2e i) :
    let MInf := vnaOfComm Rset hRs; let tr : (L2 I
  →L[ℂ] L2 I) → ℂ := fun T => @inner ℂ (L2 I) _ (l2e i₀) (T (l2e i₀))
    (∀ T ∈ MInf, antiInv τ (T (l2e
  i₀)) = (star T) (l2e i₀)) ∧ (∀ T ∈ MInf, T (l2e i₀) = 0 → T = 0) ∧ (∀ A : VonNeumannAlgebra (L2
  I), A ≤ MInf → IsNormalTracialStateOn A tr) := by
  intro MInf tr; have hJ : ∀ T ∈ MInf, antiInv τ (T (l2e i₀)) = (star T) (l2e i₀) := by
    intro T hT; refine l2_ext_inner fun i => ?_; apply (starRingEnd ℂ).injective
    simp only [inner_conj_symm]; rcases hreach i with ⟨R, hR, hR1, hR2⟩
    have hcomm' : (star R) (T (l2e i₀)) = T ((star R) (l2e i₀)) :=
      congr_arg (· (l2e i₀)) (hT (star R) (hRs R hR))
    calc @inner ℂ (L2 I) _ (antiInv τ (T (l2e i₀))) (l2e i)
        = @inner ℂ (L2 I) _ (antiInv τ (l2e i)) (T (l2e i₀)) := by
          simpa only [antiInv_invol τ hτ] using antiInv_inner τ (T (l2e i₀)) (antiInv τ (l2e i))
      _ = @inner ℂ (L2 I) _ (R (l2e i₀)) (T (l2e i₀)) := by rw [antiInv_l2e τ hτ, hR1]
      _ = @inner ℂ (L2 I) _ (l2e i₀) ((star R) (T (l2e i₀))) := by
          rw [l2_adj_r]
      _ = @inner ℂ (L2 I) _ (l2e i₀) (T (l2e i)) := by rw [hcomm', hR2]
      _ = @inner ℂ (L2 I) _ ((star T) (l2e i₀)) (l2e i) := by
          rw [l2_adj_l]
  have hsep : ∀ T ∈ MInf, T (l2e i₀) = 0 → T = 0 := by
    intro T hT h0; refine l2_op_ext fun i => ?_; rcases hreach i with ⟨R, hR, _, hR2⟩
    have hcomm' : (star R) (T (l2e i₀)) = T ((star R) (l2e i₀)) :=
      congr_arg (· (l2e i₀)) (hT (star R) (hRs R hR))
    rw [← hR2, ← hcomm', h0, map_zero, zero_apply]
  refine ⟨hJ, hsep, fun A hA => ⟨?_, fun _ _ _ _ => inner_add_right _ _ _,
    fun _ _ _ => inner_smul_right _ _ _, ?_, ?_, ?_, ?_⟩⟩
  · dsimp only [tr]; rw [one_apply_eq_self, inner_self_eq_norm_sq_to_K, l2_norm_l2e]; norm_num
  · intro x _; change 0 ≤ (@inner ℂ (L2 I) _ (l2e i₀) ((star x) (x (l2e i₀)))).re ∧
      (@inner ℂ (L2 I) _ (l2e i₀) ((star x) (x (l2e i₀)))).im = 0
    rw [l2_adj_r]; refine ⟨?_, by
      have hc := congr_arg Complex.im (inner_conj_symm (x (l2e i₀)) (x (l2e i₀)))
      simp only [Complex.conj_im] at hc; linarith⟩
    have hsq : ‖x (l2e i₀)‖ ^ 2 = (@inner ℂ (L2 I) _ (x (l2e i₀)) (x (l2e i₀))).re :=
      norm_sq_eq_re_inner (𝕜 := ℂ) (x (l2e i₀))
    linarith [sq_nonneg ‖x (l2e i₀)‖]
  · intro x hx h0; change @inner ℂ (L2 I) _ (l2e i₀) ((star x) (x (l2e i₀))) = 0 at h0
    rw [l2_adj_r, inner_self_eq_zero] at h0; exact hsep x (hA hx) h0
  · intro x hx y hy; dsimp only [tr]
    calc @inner ℂ (L2 I) _ (l2e i₀) ((x * y) (l2e i₀))
        = @inner ℂ (L2 I) _ ((star x) (l2e i₀)) (y (l2e i₀)) := by
          change @inner ℂ (L2 I) _ (l2e i₀) (x (y (l2e i₀))) = _
          rw [l2_adj_l]
      _ = @inner ℂ (L2 I) _ (antiInv τ (x (l2e i₀))) (y (l2e i₀)) := by rw [hJ x (hA hx)]
      _ = @inner ℂ (L2 I) _ (antiInv τ (y (l2e i₀))) (x (l2e i₀)) := by
          simpa only [antiInv_invol τ hτ] using
            antiInv_inner τ (x (l2e i₀)) (antiInv τ (y (l2e i₀)))
      _ = @inner ℂ (L2 I) _ ((star y) (l2e i₀)) (x (l2e i₀)) := by rw [hJ y (hA hy)]
      _ = @inner ℂ (L2 I) _ (l2e i₀) ((y * x) (l2e i₀)) := by
          change _ = @inner ℂ (L2 I) _ (l2e i₀) (y (x (l2e i₀)))
          rw [l2_adj_l]
  · refine ⟨fun n => if n = 0 then l2e i₀ else 0, summable_of_ne_finset_zero (s := {0})
      (fun n hn => by simp [show n ≠ 0 from fun h => hn (Finset.mem_singleton.mpr h)]),
      fun x _ => ?_⟩
    have hf : (fun n : ℕ => @inner ℂ (L2 I) _ (if n = 0 then l2e i₀ else 0) (x (if n = 0 then l2e i₀
      else 0))) = fun n => if n = 0 then tr x else 0 :=
      funext fun n => by by_cases h : n = 0 <;> simp [h, tr]
    rw [hf]; exact hasSum_ite_eq (0 : ℕ) (tr x)
private lemma gns_finsupp_prod {α β : Type*} [Zero β] (M : VonNeumannAlgebra H) (sw : β → β) (hsw0 :
  sw 0 = 0) (hswi : ∀ b, sw (sw b) = b) (R : ℕ → β → H →L[ℂ] H) (hRm : ∀ j s, R j s ∈ M) (hRs : ∀ j
  s, star (R j s) = R j (sw s)) (hRc : ∀ {j₁ j₂}, j₁ ≠ j₂ → ∀ s₁ s₂, R j₁ s₁ * R j₂ s₂ = R j₂ s₂ * R
  j₁ s₁) (e : α → (ℕ →₀ β) → H) (hRa : ∀ j a (p : ℕ →₀ β) s, p j = 0 → R j s (e a p) = e a (update p
  j s)) (p : ℕ →₀ β) : ∃ Q ∈ M, (∀ C : H →L[ℂ] H, (∀ j s, R j s * C = C * R j s) → Q * C = C * Q) ∧
  ∀ a, Q (e a 0) = e a (p.mapRange sw hsw0) ∧ (star Q) (e a 0) = e a p := by
  let _ := Classical.decEq β
  suffices ∀ (S : Finset ℕ) (q : ℕ →₀ β), q.support ⊆ S → ∃ Q ∈ M, (∀ C : H →L[ℂ] H, (∀ j ∈ S, ∀ s,
    R j s * C = C * R j s) → Q * C = C * Q) ∧ ∀ a, Q (e a 0) = e a (q.mapRange sw hsw0) ∧ (star Q)
    (e a 0) = e a q from let ⟨Q, hQ, hc, ha⟩ := this p.support p Subset.rfl; ⟨Q, hQ, fun C hC => hc
      C
    fun j _ s => hC j s, ha⟩
  intro S; induction S using Finset.induction_on with
  | empty =>
    intro q hq; rw [Finsupp.support_eq_empty.mp (subset_empty.mp hq)]
    exact ⟨1, M.one_mem, fun _ _ => by simp, fun _ => by simp⟩
  | @insert j S hj ih =>
    intro q hq; let q' := update q j 0; rcases ih q' (fun m hm => by
      have hmj : m ≠ j := fun e => by subst e; simp [q'] at hm
      exact mem_of_mem_insert_of_ne (hq (by simpa [q', update_apply, hmj] using hm))
        hmj) with ⟨Q', hQ', hc', ha'⟩
    refine ⟨R j (sw (q j)) * Q', M.mul_mem (hRm j _) hQ', fun C hC => by
      rw [mul_assoc, hc' C fun m hm => hC m (mem_insert_of_mem hm), ← mul_assoc,
        hC j (mem_insert_self j S), mul_assoc], fun a => ⟨?_, ?_⟩⟩
    · change R j (sw (q j)) (Q' (e a 0)) = _; rw [(ha' a).1, hRa j a _ _ (by simp [q', hsw0])]
      exact congr_arg (e a) (Finsupp.ext fun m => by by_cases h : m = j <;> simp [q', h])
    · have hsc : star Q' * R j (q j) = R j (q j) * star Q' := by
        simpa [star_mul, hRs, hswi] using (congr_arg star (hc' (R j (sw (q j)))
          fun m hm s => hRc (fun e => hj (by rwa [e] at hm)) s _)).symm
      rw [star_mul, hRs, hswi, hsc]; change R j (q j) ((star Q') (e a 0)) = _
      rw [(ha' a).2, hRa j a q' _ (by simp [q'])]
      exact congr_arg (e a) (Finsupp.ext fun m => by by_cases h : m = j <;> simp [q', h])
private lemma gns_isII1Factor (A : VonNeumannAlgebra H) (Ω : H) (htr : ∃ tr, IsNormalTracialStateOn
  A tr) (hsep : ∀ T ∈ A, T Ω = 0 → T = 0) (hcenter : ∀ T ∈ A, T ∈ A.commutant → ∃ c : ℂ, T Ω = c •
  Ω) (hortho : ∃ b : ℕ → H →L[ℂ] H, (∀ n, b n ∈ A ∧ b n Ω ≠ 0) ∧ ∀ m n, m ≠ n → @inner ℂ H _ (b m Ω)
  (b n Ω) = 0) : IsII1Factor A := by
  refine ⟨fun T hTA hTA' => ?_, fun hfin => ?_, htr⟩
  · rcases hcenter T hTA hTA' with ⟨c, hc⟩; exact ⟨c, sub_eq_zero.mp (hsep (T - c • 1)
      (A.sub_mem hTA (A.smul_mem A.one_mem c)) (by simp [hc]))⟩
  · rcases hortho with ⟨b, hb, hor⟩; let ba : ℕ → A.toSubalgebra := fun n => ⟨b n, (hb n).1⟩
    have hli : LinearIndependent ℂ ba := by
      rw [linearIndependent_iff']; intro s g hsum i hi; have happ : ∑ j ∈ s, g j • (b j Ω) = 0 := by
        have h1 := congr_arg (fun z : A.toSubalgebra => (z : H →L[ℂ] H) Ω) hsum
        simpa only [AddSubmonoidClass.coe_finsetSum, SetLike.val_smul, sum_apply, smul_apply,
          ZeroMemClass.coe_zero, zero_apply] using h1
      have hip : @inner ℂ H _ (b i Ω) (∑ j ∈ s, g j • (b j Ω)) = 0 := by rw [happ, inner_zero_right]
      rw [inner_sum, sum_eq_single i] at hip
      · rw [inner_smul_right] at hip
        exact (mul_eq_zero.mp hip).resolve_right (inner_self_ne_zero.mpr (hb i).2)
      · intro j _ hji; rw [inner_smul_right, hor i j hji.symm, mul_zero]
      · intro hni; exact (hni hi).elim
    have _ : Module.Finite ℂ A.toSubalgebra := hfin
    have _ : Finite ℕ := hli.finite; exact not_finite ℕ
private lemma kraus_isCondExp {A B : VonNeumannAlgebra H} {ι : Type*} [Fintype ι] (hAB : A ≤ B) (K :
  ι → H →L[ℂ] H) (c : ℝ) (hc : 0 < c) (hone : ((c : ℝ) : ℂ) • (∑ j, star (K j) * K j) = 1) (hone' :
  ((c : ℝ) : ℂ) • (∑ j, K j * star (K j)) = 1) (hmap : ∀ x ∈ B, ((c : ℝ) : ℂ) • (∑ j, star (K j) * x
  * K j) ∈ A) (hcomm : ∀ a ∈ A, ∀ j, K j * a = a * K j) : IsConditionalExpectation A B (fun x => ((c
  : ℝ) : ℂ) • ∑ j, star (K j) * x * K j) := kraus_condExp_of_sep hAB K c hc hone hmap hcomm fun x _
  hx => by rw [← mul_one x, ← hone', mul_smul_comm, mul_sum]; simp [← mul_assoc, hx]
private lemma mat_expand {H α : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [Fintype α]
  [DecidableEq α] (E : α → α → H →L[ℂ] H) (hm : ∀ a b c d, E a b * E c d = if b = c then E a d else
  0) (hid : ∑ a, E a a = 1) (x : H →L[ℂ] H) (c : α → α → ℂ) (hc : ∀ p q, (∑ a, ∑ b, E b a * (E q p *
  x) * E a b) = c p q • 1) : x = ∑ p, ∑ q, c p q • E p q := by
  have h1 : ∀ p q, c p q • E p q = E p p * x * E q q := fun p q => by
    have h := congr_arg (· * E p q) (hc p q)
    simp only [smul_mul_assoc, one_mul, sum_mul, mul_assoc, hm, mul_ite, mul_zero,
      sum_ite_eq', mem_univ, ↓reduceIte] at h
    rw [← h, usum_single q (fun a ha => by rw [← mul_assoc, hm, if_neg ha, zero_mul]), ← mul_assoc,
      hm, if_pos rfl, ← mul_assoc]
  simp_rw [h1, ← mul_sum, ← sum_mul, hid, one_mul, mul_one]
private noncomputable def finsuppSplitAt {α : Type} [Zero α] [DecidableEq α] (j : ℕ) : (ℕ →₀ α) ≃ {
  p : ℕ →₀ α // p j = 0 } × α where
  toFun p := (⟨update p j 0, by simp⟩, p j)
  invFun q := update q.1.1 j q.2
  left_inv p := by ext m; by_cases h : m = j <;> simp [h]
  right_inv := fun ⟨⟨p, hp⟩, _⟩ => Prod.ext
    (Subtype.ext (by ext m; by_cases h : m = j <;> simp [update_apply, h, hp])) (by simp)

/-- Canonical level-`k` slice projection predicate: a self-adjoint idempotent `Pk` of the form
`∑ i, star (nu i) * eDual * nu i` with `nu i ∈ N' ∩ M k` that absorbs `x * eDual` on the left for
every `x ∈ N' ∩ M k`. -/
def IsCanonicalLevelProjection {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (N Mk : VonNeumannAlgebra H) (eDual Pk : H →L[ℂ] H) : Prop :=
  star Pk = Pk ∧ Pk * Pk = Pk ∧
    (∃ (r : ℕ) (nu : Fin r → H →L[ℂ] H),
      (∀ i : Fin r, nu i ∈ N.commutant ∧ nu i ∈ Mk) ∧
      Pk = ∑ i : Fin r, star (nu i) * eDual * nu i) ∧
    ∀ x : H →L[ℂ] H, x ∈ N.commutant → x ∈ Mk → Pk * (x * eDual) = x * eDual
private lemma canonical_proj_noBasis {N : VonNeumannAlgebra H} {M : ℕ → VonNeumannAlgebra H} {tr :
  (H →L[ℂ] H) → ℂ} {eSub Pk : H →L[ℂ] H} {k : ℕ} (htr1 : tr 1 = 1) (hPk_act : ∀ x ∈ N.commutant, x ∈
  M k → Pk * (x * eSub) = x * eSub) (htr_ne : tr Pk ≠ 1) : ¬ HasLevelRelCommBasis N M eSub k := by
  rintro ⟨m, mu, ⟨_, hsum⟩, hmu⟩
  have hfix : Pk * (∑ j : Fin m, star (mu j) * eSub * mu j) = ∑ j : Fin m, star (mu j) * eSub * mu j
    := by
    rw [mul_sum]; exact usm fun j => by
      rw [← mul_assoc, hPk_act (star (mu j)) (vna_star (hmu j).1) (vna_star (hmu j).2)]
  rw [hsum, mul_one] at hfix; exact htr_ne (hfix ▸ htr1)

end GNSInfrastructure

section DihedralTower
open Complex (conj_ofReal ofReal_mul ofReal_ne_zero star_def)
open Finset hiding sum_apply card_fin
open Fintype (sum_prod_type sum_sum_type sum_bool card_fin)
open Real (sqrt mul_self_sqrt)
open Finsupp (update update_apply)
open Equiv (prodCongr sumCongr mulLeft addRight)
open Function (support Injective)
variable {Rot : Type} [AddCommGroup Rot]
private abbrev Dih (Rot : Type) : Type := Rot × Bool
private instance dihGroup {Rot : Type} [AddCommGroup Rot] : Group (Dih Rot) where
  one := (0, false)
  mul g₁ g₂ := (if g₁.2 then g₁.1 - g₂.1 else g₁.1 + g₂.1, xor g₁.2 g₂.2)
  inv g := (if g.2 then g.1 else -g.1, g.2)
  one_mul := fun ⟨r, s⟩ => Prod.ext (zero_add r) (Bool.false_xor s)
  mul_one := fun ⟨r, s⟩ => Prod.ext (by cases s; exacts [add_zero r, sub_zero r]) (Bool.xor_false s)
  mul_assoc := fun ⟨r₁, s₁⟩ ⟨r₂, s₂⟩ ⟨r₃, s₃⟩ => Prod.ext (by change (if xor s₁ s₂ then (if s₁ then
    r₁ - r₂ else r₁ + r₂) - r₃ else (if s₁ then r₁ - r₂ else r₁ + r₂) + r₃) = if s₁ then r₁ - (if s₂
    then r₂ - r₃ else r₂ + r₃) else r₁ + (if s₂ then r₂ - r₃ else r₂ + r₃); cases s₁ <;> cases s₂
      <;>
    cases s₃ <;> simp only [↓reduceIte, Bool.false_eq_true, Bool.xor_true, Bool.xor_false,
    Bool.not_true, Bool.not_false] <;> abel) (Bool.xor_assoc s₁ s₂ s₃)
  inv_mul_cancel := fun ⟨r, s⟩ => Prod.ext
    (by cases s; exacts [neg_add_cancel r, sub_self r]) (Bool.xor_self s)
private def dihA {Rot : Type} [AddCommGroup Rot] : Dih Rot := (0, true)
private def dihTh {Rot : Type} (r : Rot) : Dih Rot := (r, false)
private lemma dihA_mul_dihA {Rot : Type} [AddCommGroup Rot] :
    (dihA : Dih Rot) * dihA = 1 := by change ((0 : Rot) - 0, false) = (0, false); simp
private lemma dihTh_zero {Rot : Type} [AddCommGroup Rot] : dihTh (0 : Rot) = 1 := rfl
private lemma dihTh_add {Rot : Type} [AddCommGroup Rot] (r₁ r₂ : Rot) : dihTh (r₁ + r₂) = dihTh r₁ *
  dihTh r₂ := rfl
private lemma dihA_mul_dihTh {Rot : Type} [AddCommGroup Rot] (r : Rot) : (dihA : Dih Rot) * dihTh r
  = dihTh (-r) * dihA := by
  change ((0 : Rot) - r, true) = (-r + 0, true); simp
private abbrev DGamma (Rot : Type) : Type := FGrp (OrbAlpha (Dih Rot))
private def dg0 {Rot : Type} : DGamma Rot := fgen none
private def dchi : DGamma Rot →* ℂ := fchi fun x => match x with | none => true | some _ => false
private lemma dchi_act (g : Dih Rot) (w : DGamma Rot) : dchi (orbAct g w) = dchi w :=
  fchi_fmap _ (orbPerm g) (fun x => by cases x <;> rfl) w
omit [AddCommGroup Rot] in
private lemma dchi_dg0 : dchi (dg0 : DGamma Rot) = -1 := mul_one (-1)
private lemma orbAct_dg0 (g : Dih Rot) : orbAct g (dg0 : DGamma Rot) = dg0 := rfl
private noncomputable def qbMat : Fin 4 → Bool → Bool → ℂ
  | 0, u, v => if u = v then 1 else 0
  | 1, u, v => if u = v then (if u then -1 else 1) else 0
  | 2, u, v => if (!u) && v then (sqrt 2 : ℂ) else 0
  | 3, u, v => if u && (!v) then (sqrt 2 : ℂ) else 0
private noncomputable def qbIP (X Y : Bool → Bool → ℂ) : ℂ :=
  (2⁻¹ : ℂ) * ∑ u : Bool, ∑ v : Bool, star (X u v) * Y u v
private lemma qbMat_conj (r : Fin 4) (u v : Bool) : (starRingEnd ℂ) (qbMat r u v) = qbMat r u v :=
  by
  fin_cases r <;> cases u <;> cases v <;> simp [qbMat]
private lemma qbMat_real (r : Fin 4) (u v : Bool) : star (qbMat r u v) = qbMat r u v := by
  fin_cases r <;> cases u <;> cases v <;> simp [qbMat]
private lemma csqrt2_sq : (sqrt 2 : ℂ) * (sqrt 2 : ℂ) = 2 := by
  rw [← ofReal_mul, mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2)]; norm_num
private lemma csqrt2_ne : (sqrt 2 : ℂ) ≠ 0 :=
  ofReal_ne_zero.mpr (ne_of_gt (Real.sqrt_pos.mpr (by norm_num)))
private lemma qbMat_orthonorm (r s : Fin 4) : qbIP (qbMat r) (qbMat s) = if r = s then 1 else 0 :=
  by
  rw [qbIP]; simp_rw [qbMat_real]
  fin_cases r <;> fin_cases s <;> simp only [sum_bool, qbMat] <;> norm_num [csqrt2_sq]
private lemma qbMat_parseval (X Y : Bool → Bool → ℂ) : ∑ r : Fin 4, star (qbIP (qbMat r) X) * qbIP
  (qbMat r) Y = qbIP X Y := by
  have hre : star (sqrt 2 : ℂ) = (sqrt 2 : ℂ) := by simp
  simp only [Fin.sum_univ_four, qbIP, sum_bool, qbMat, Bool.false_eq_true,
    Bool.true_eq_false, ↓reduceIte, Bool.not_false, Bool.not_true, Bool.and_self, Bool.and_false,
    Bool.false_and, star_mul, star_add, star_one, star_neg, star_zero, star_star, star_inv₀, hre]
  have h2 : star (2 : ℂ) = 2 := by simp
  rw [h2]
  linear_combination ((4⁻¹ : ℂ) * (star (X false true) * Y false true + star (X true false) * Y true
    false)) * csqrt2_sq
private def qbDf : Fin 4 → ℤ | 0 => 0 | 1 => 0 | 2 => 1 | 3 => -1
private def qbSw : Equiv.Perm (Fin 4) where
  toFun | 0 => 0 | 1 => 1 | 2 => 3 | 3 => 2
  invFun | 0 => 0 | 1 => 1 | 2 => 3 | 3 => 2
  left_inv r := by fin_cases r <;> rfl
  right_inv r := by fin_cases r <;> rfl
private lemma qbSw_invol (r : Fin 4) : qbSw (qbSw r) = r := qbSw.left_inv r
private lemma qbDf_sw (r : Fin 4) : qbDf (qbSw r) = -qbDf r := by fin_cases r <;> rfl
private def qbPhiSg : Fin 4 → ℂ | 0 => 1 | 1 => -1 | 2 => 1 | 3 => 1
private lemma qbMat_adj (r : Fin 4) (u v : Bool) : qbMat r v u = qbMat (qbSw r) u v := by
  fin_cases r <;> cases u <;> cases v <;> rfl
private noncomputable def qbLM (u v : Bool) (r s : Fin 4) : ℂ :=
  qbIP (qbMat r) fun a b => if a = u then qbMat s v b else 0
private noncomputable def qbRM (u v : Bool) (r s : Fin 4) : ℂ :=
  qbIP (qbMat r) fun a b => if b = v then qbMat s a u else 0
private def bval (u : Bool) : ℤ := if u then 1 else 0
private lemma qbLM_df {u v : Bool} {r s : Fin 4} (h : qbLM u v r s ≠ 0) : qbDf r = qbDf s + (bval v
  - bval u) := by
  have hm : ∀ (q : Fin 4) a b, qbMat q a b ≠ 0 → qbDf q = bval b - bval a := fun q a b hq => by
    fin_cases q <;> cases a <;> cases b <;> first | rfl | exact (hq rfl).elim
  have ⟨b, hb⟩ : ∃ b, qbMat r u b * qbMat s v b ≠ 0 := by
    by_contra c
    have hz : ∀ b, qbMat r u b * qbMat s v b = 0 := fun b => not_not.mp fun k => c ⟨b, k⟩
    exact h (by cases u <;> simp only [qbLM, qbIP, qbMat_real, sum_bool, ↓reduceIte,
      Bool.false_eq_true, Bool.true_eq_false, mul_zero, add_zero, hz])
  have := hm r u b (left_ne_zero_of_mul hb); have := hm s v b (right_ne_zero_of_mul hb); omega
private lemma qbLM_star (u v : Bool) (r s : Fin 4) : star (qbLM u v s r) = qbLM v u r s := by
  cases u <;> cases v <;> simp [qbLM, qbIP, qbMat_real] <;> ring
private lemma qbRM_star (u v : Bool) (r s : Fin 4) : star (qbRM u v s r) = qbRM v u r s := by
  cases u <;> cases v <;> simp [qbRM, qbIP, qbMat_real] <;> ring
private lemma qbLM_mul (u₁ v₁ u₂ v₂ : Bool) (r t : Fin 4) : ∑ s : Fin 4, qbLM u₁ v₁ r s * qbLM u₂ v₂
  s t = if v₁ = u₂ then qbLM u₁ v₂ r t else 0 := by
  have h1 : ∀ s, qbLM u₁ v₁ r s = star (qbIP (qbMat s) fun a b => if a = v₁ then qbMat r u₁ b else
    0) := fun s => (qbLM_star v₁ u₁ r s).symm
  rw [show (∑ s, qbLM u₁ v₁ r s * qbLM u₂ v₂ s t) = _ by
    simp_rw [h1, qbLM]; exact qbMat_parseval _ _]
  by_cases h : v₁ = u₂
  · subst h; rw [if_pos rfl, qbLM, qbIP, qbIP]; congr 1
    have hL := sum_eq_single v₁ (s := univ) (f := fun a => ∑ b,
      star (if a = v₁ then qbMat r u₁ b else 0) * if a = v₁ then qbMat t v₂ b else 0)
      (fun a _ ha => sum_eq_zero fun _ _ => by rw [if_neg ha, star_zero, zero_mul])
      (fun k => (k (mem_univ _)).elim)
    have hR := sum_eq_single u₁ (s := univ) (f := fun a => ∑ b,
      star (qbMat r a b) * if a = u₁ then qbMat t v₂ b else 0)
      (fun a _ ha => sum_eq_zero fun _ _ => by rw [if_neg ha, mul_zero])
      (fun k => (k (mem_univ _)).elim)
    rw [hL, hR]; exact usm fun _ => by simp only [↓reduceIte]
  · rw [if_neg h, qbIP, sum_eq_zero fun a _ => sum_eq_zero fun b _ => by
      by_cases ha : a = v₁
      · rw [ha, if_neg h, mul_zero]
      · rw [if_neg ha, star_zero, zero_mul], mul_zero]
private lemma qbLM_id (r s : Fin 4) : qbLM false false r s + qbLM true true r s = if r = s then 1
  else 0 := by
  rw [← qbMat_orthonorm r s]
  simp only [qbLM, qbIP, sum_bool, ↓reduceIte, Bool.false_eq_true, Bool.true_eq_false,
    mul_zero, add_zero, zero_add]; ring
private lemma qbLM_RM_comm (u₁ v₁ u₂ v₂ : Bool) (r t : Fin 4) : ∑ s : Fin 4, qbLM u₁ v₁ r s * qbRM
  u₂ v₂ s t = ∑ s : Fin 4, qbRM u₂ v₂ r s * qbLM u₁ v₁ s t := by
  have h1 : ∀ s, qbLM u₁ v₁ r s = star (qbIP (qbMat s) fun a b => if a = v₁ then qbMat r u₁ b else
    0) := fun s => (qbLM_star v₁ u₁ r s).symm
  have h2 : ∀ s, qbRM u₂ v₂ r s = star (qbIP (qbMat s) fun a b => if b = u₂ then qbMat r a v₂ else
    0) := fun s => (qbRM_star v₂ u₂ r s).symm
  rw [show (∑ s, qbLM u₁ v₁ r s * qbRM u₂ v₂ s t) = _ by
      simp_rw [h1, qbRM]; exact qbMat_parseval _ _,
    show (∑ s, qbRM u₂ v₂ r s * qbLM u₁ v₁ s t) = _ by simp_rw [h2, qbLM]; exact qbMat_parseval _ _]
  have hL : (∑ a, ∑ b, star (if a = v₁ then qbMat r u₁ b else 0) *
      if b = v₂ then qbMat t a u₂ else 0) = star (qbMat r u₁ v₂) * qbMat t v₁ u₂ := by
    refine (sum_eq_single v₁ (fun a _ ha => sum_eq_zero fun _ _ => by
      rw [if_neg ha, star_zero, zero_mul]) (fun k => (k (mem_univ _)).elim)).trans ?_
    simp only [↓reduceIte, mul_ite, mul_zero, sum_ite_eq', mem_univ]
  have hR : (∑ a, ∑ b, star (if b = u₂ then qbMat r a v₂ else 0) *
      if a = u₁ then qbMat t v₁ b else 0) = star (qbMat r u₁ v₂) * qbMat t v₁ u₂ := by
    refine (sum_eq_single u₁ (fun a _ ha => sum_eq_zero fun _ _ => by
      rw [if_neg ha, mul_zero]) (fun k => (k (mem_univ _)).elim)).trans ?_
    simp only [↓reduceIte, apply_ite star, star_zero, ite_mul, zero_mul, sum_ite_eq',
      mem_univ]
  rw [qbIP, qbIP, hL, hR]
private lemma qbLM_flip (u v : Bool) (r s : Fin 4) :
    qbPhiSg r * qbPhiSg s * qbLM u v (qbSw r) (qbSw s) = qbLM (!u) (!v) r s := by
  have hsw : ∀ (q : Fin 4) a b, qbMat (qbSw q) a b = qbPhiSg q * qbMat q (!a) (!b) :=
    fun q a b => by fin_cases q <;> cases a <;> cases b <;> simp [qbMat, qbSw, qbPhiSg]
  have hsq : ∀ q : Fin 4, qbPhiSg q * qbPhiSg q = 1 := fun q => by fin_cases q <;> simp [qbPhiSg]
  have hcj : ∀ q : Fin 4, star (qbPhiSg q) = qbPhiSg q := fun q => by fin_cases q <;> simp [qbPhiSg]
  have hpull : qbLM u v (qbSw r) (qbSw s) = qbPhiSg r * qbPhiSg s * qbLM (!u) (!v) r s := by
    cases u <;> cases v <;> simp only [qbLM, qbIP, hsw, star_mul, hcj, sum_bool, ↓reduceIte,
      Bool.false_eq_true, Bool.true_eq_false, Bool.not_false, Bool.not_true, mul_zero, add_zero,
      zero_add] <;> ring
  rw [hpull, show qbPhiSg r * qbPhiSg s * (qbPhiSg r * qbPhiSg s * qbLM (!u) (!v) r s) =
    (qbPhiSg r * qbPhiSg r) * (qbPhiSg s * qbPhiSg s) * qbLM (!u) (!v) r s by ring,
    hsq r, hsq s, one_mul, one_mul]
private lemma qbLM_RM_zero (u v : Bool) (r : Fin 4) : qbLM u v r 0 = qbRM u v r 0 := by
  have h0 : ∀ a b, qbMat 0 a b = if a = b then 1 else 0 := fun _ _ => rfl
  cases u <;> cases v <;> simp only [qbLM, qbRM, qbIP, h0, sum_bool, ↓reduceIte,
    Bool.false_eq_true, Bool.true_eq_false, mul_one, mul_zero, add_zero, zero_add]
private lemma qbRM_gen (s : Fin 4) : ∑ u : Bool, ∑ v : Bool, qbMat s u v * qbRM u v s 0 = 1 ∧ ∀ r :
  Fin 4, r ≠ s → ∑ u : Bool, ∑ v : Bool, qbMat s u v * qbRM u v r 0 = 0 := by
  have h : ∀ r, ∑ u, ∑ v, qbMat s u v * qbRM u v r 0 = qbIP (qbMat r) (qbMat s) := fun r => by
    have h0 : ∀ u v, qbRM u v r 0 = 2⁻¹ * star (qbMat r u v) := fun u v => by
      cases u <;> cases v <;> simp [qbRM, qbIP, qbMat]
    simp only [h0, qbIP, mul_sum]; exact usm fun _ => usm fun _ => by ring
  exact ⟨by rw [h, qbMat_orthonorm, if_pos rfl], fun r hr => by rw [h, qbMat_orthonorm, if_neg hr]⟩
private abbrev DIdx (Rot : Type) : Type := DGamma Rot × (ℕ →₀ Fin 4)
private abbrev DOp (Rot : Type) : Type := L2 (DIdx Rot) →L[ℂ] L2 (DIdx Rot)
private def sgnPow (j : ℕ) : ℤ := if j % 2 = 0 then -1 else 1
private lemma sgnPow_succ_add (j : ℕ) : sgnPow j + sgnPow (j + 1) = 0 := by
  dsimp only [sgnPow]; by_cases h : j % 2 = 0
  · simp [h, show (j + 1) % 2 ≠ 0 by omega]
  · simp [h, show (j + 1) % 2 = 0 by omega]
private def dqOf {Rot : Type} [AddCommGroup Rot] (step : Rot) (p : ℕ →₀ Fin 4) : Rot :=
  p.sum fun j r => (sgnPow j * qbDf r) • step
private lemma dqOf_zero {Rot : Type} [AddCommGroup Rot] (step : Rot) : dqOf step 0 = 0 := by
  simp [dqOf]
private lemma dqOf_update {Rot : Type} [AddCommGroup Rot] (step : Rot) (p : ℕ →₀ Fin 4) (j : ℕ) (r :
  Fin 4) : dqOf step (update p j r) = dqOf step p + (sgnPow j * (qbDf r - qbDf (p j))) • step := by
  let f : ℕ → Fin 4 → Rot := fun m a => (sgnPow m * qbDf a) • step
  have hf0 : ∀ m, f m 0 = 0 := fun _ => by simp [f, qbDf]
  let S : Finset ℕ := insert j p.support; have h1 : dqOf step p = ∑ m ∈ S, f m (p m) :=
    Finsupp.sum_of_support_subset p (Finset.subset_insert j _) f fun m _ => hf0 m
  have h2 : dqOf step (update p j r) = ∑ m ∈ S, f m (update p j r m) :=
    Finsupp.sum_of_support_subset _ (fun m hm => by
      by_cases hmj : m = j
      · exact hmj ▸ mem_insert_self j _
      · exact mem_insert_of_mem (Finsupp.mem_support_iff.mpr
          (by simpa [update_apply, hmj] using Finsupp.mem_support_iff.mp hm)))
      f fun m _ => hf0 m
  rw [h1, h2, ← Finset.sum_erase_add _ _ (mem_insert_self j p.support), ← Finset.sum_erase_add S
    (fun m => f m (p m)) (mem_insert_self j p.support), show ∑ m ∈ S.erase j, f m (update p j r m) =
    ∑ m ∈ S.erase j, f m (p m) from sum_congr rfl fun m hm => by simp [update_apply,
    Finset.ne_of_mem_erase hm], show update p j r j = r by simp, add_assoc]
  congr 1; simp only [f, mul_sub, sub_smul]; abel
private noncomputable def pSw (p : ℕ →₀ Fin 4) : ℕ →₀ Fin 4 := p.mapRange qbSw rfl
private lemma pSw_apply (p : ℕ →₀ Fin 4) (j : ℕ) : pSw p j = qbSw (p j) := rfl
private lemma pSw_invol (p : ℕ →₀ Fin 4) : pSw (pSw p) = p := Finsupp.ext fun j => qbSw_invol (p j)
private lemma pSw_zero : pSw 0 = 0 := Finsupp.ext fun _ => rfl
private lemma pSw_support (p : ℕ →₀ Fin 4) : (pSw p).support ⊆ p.support := fun j hj =>
  Finsupp.mem_support_iff.mpr fun h0 => Finsupp.mem_support_iff.mp hj (by rw [pSw_apply, h0]; rfl)
private lemma dqOf_pSw {Rot : Type} [AddCommGroup Rot] (step : Rot) (p : ℕ →₀ Fin 4) : dqOf step
  (pSw p) = -dqOf step p := by
  rw [dqOf, Finsupp.sum_of_support_subset _ (pSw_support p) _ fun _ _ => by simp [qbDf]]
  simp only [pSw_apply, qbDf_sw, mul_neg, neg_smul, Finset.sum_neg_distrib]; rfl
private def pPhiSg (p : ℕ →₀ Fin 4) : ℂ := p.prod fun _ r => qbPhiSg r
private lemma pPhiSg_vals (p : ℕ →₀ Fin 4) : pPhiSg p = 1 ∨ pPhiSg p = -1 := by
  dsimp only [pPhiSg, Finsupp.prod]; induction p.support using Finset.induction_on with
  | empty => exact Or.inl rfl
  | @insert j s hj ih =>
    rw [Finset.prod_insert hj]; have hq : ∀ r : Fin 4, qbPhiSg r = 1 ∨ qbPhiSg r = -1 := fun r => by
      fin_cases r <;> simp [qbPhiSg]
    replace hq := hq (p j)
    rcases ih with h1 | h1 <;> rcases hq with h2 | h2 <;> rw [h1, h2] <;> norm_num
private lemma pPhiSg_norm (p : ℕ →₀ Fin 4) : ‖pPhiSg p‖ = 1 := by
  rcases pPhiSg_vals p with h | h <;> rw [h] <;> simp
private lemma pPhiSg_star (p : ℕ →₀ Fin 4) : star (pPhiSg p) = pPhiSg p := by
  rcases pPhiSg_vals p with h | h <;> rw [h] <;> simp
private lemma pPhiSg_pSw (p : ℕ →₀ Fin 4) : pPhiSg (pSw p) = pPhiSg p := by
  have hq : ∀ q : Fin 4, qbPhiSg (qbSw q) = qbPhiSg q := fun q => by fin_cases q <;> rfl
  rw [pPhiSg, Finsupp.prod_of_support_subset _ (pSw_support p) _ fun _ _ => rfl]
  simp_rw [pSw_apply, hq]; rfl
private lemma pPhiSg_update (p : ℕ →₀ Fin 4) (j : ℕ) (r : Fin 4) : pPhiSg (update p j r) = pPhiSg p
  * qbPhiSg (p j) * qbPhiSg r := by
  let S : Finset ℕ := insert j p.support; have h1 : pPhiSg p = ∏ m ∈ S, qbPhiSg (p m) :=
    Finsupp.prod_of_support_subset p (Finset.subset_insert j _) _ fun _ _ => rfl
  have h2 : pPhiSg (update p j r) = ∏ m ∈ S, qbPhiSg (update p j r m) :=
    Finsupp.prod_of_support_subset _ (fun m hm => by
      by_cases hmj : m = j
      · exact hmj ▸ mem_insert_self j _
      · exact mem_insert_of_mem (Finsupp.mem_support_iff.mpr
          (by simpa [update_apply, hmj] using Finsupp.mem_support_iff.mp hm)))
      _ fun _ _ => rfl
  rw [h1, h2, ← Finset.prod_erase_mul _ _ (mem_insert_self j p.support), ← Finset.prod_erase_mul S
    (fun m => qbPhiSg (p m)) (mem_insert_self j p.support), show ∏ m ∈ S.erase j, qbPhiSg (update p
    j r m) = ∏ m ∈ S.erase j, qbPhiSg (p m) from prod_congr rfl fun m hm => by simp [update_apply,
    Finset.ne_of_mem_erase hm], show update p j r j = r by simp, mul_assoc (∏ m ∈ S.erase j, _),
    show qbPhiSg (p j) * qbPhiSg (p j) = 1 from (show ∀ q : Fin 4, qbPhiSg q * qbPhiSg q = 1 from
    fun q => by fin_cases q <;> simp [qbPhiSg]) (p j), mul_one]
private noncomputable def dOmega : L2 (DIdx Rot) := l2e (1, 0)
private noncomputable def dTau (step : Rot) : Equiv.Perm (DIdx Rot) where
  toFun x := (orbAct (dihTh (-dqOf step x.2)) x.1⁻¹, pSw x.2)
  invFun x := (orbAct (dihTh (-dqOf step x.2)) x.1⁻¹, pSw x.2)
  left_inv := fun ⟨w, p⟩ => Prod.ext (by dsimp only; rw [dqOf_pSw, neg_neg, map_inv, ← orbAct_mul, ←
    dihTh_add, add_neg_cancel, dihTh_zero, orbAct_one, inv_inv]) (pSw_invol p)
  right_inv := fun ⟨w, p⟩ => Prod.ext (by dsimp only; rw [dqOf_pSw, neg_neg, map_inv, ← orbAct_mul,
    ←
    dihTh_add, add_neg_cancel, dihTh_zero, orbAct_one, inv_inv]) (pSw_invol p)
private noncomputable def dPhiPerm : Equiv.Perm (DIdx Rot) where
  toFun x := (orbAct dihA x.1, pSw x.2)
  invFun x := (orbAct dihA x.1, pSw x.2)
  left_inv := fun ⟨w, p⟩ =>
    Prod.ext (by dsimp only; rw [← orbAct_mul, dihA_mul_dihA, orbAct_one]) (pSw_invol p)
  right_inv := fun ⟨w, p⟩ =>
    Prod.ext (by dsimp only; rw [← orbAct_mul, dihA_mul_dihA, orbAct_one]) (pSw_invol p)
private noncomputable def dPhi : DOp Rot := pOp dPhiPerm (fun x => dchi x.1 * pPhiSg x.2)
    (fun x => by rw [norm_mul, show ‖dchi x.1‖ = 1 from fchi_norm _ x.1, pPhiSg_norm, one_mul])
private lemma dPhi_star : star (dPhi : DOp Rot) = dPhi := by
  dsimp only [dPhi]; rw [permOp_star]; refine l2_op_ext fun x => ?_; simp only [permOp_l2e]; congr 1
  change star (dchi (orbAct dihA x.1) * pPhiSg (pSw x.2)) = dchi x.1 * pPhiSg x.2
  rw [dchi_act, pPhiSg_pSw, star_mul, show star (dchi x.1) = dchi x.1 from fchi_star _ x.1,
    pPhiSg_star, mul_comm]
private lemma dPhi_omega : (dPhi : DOp Rot) dOmega = dOmega := by
  dsimp only [dPhi, dOmega]; rw [permOp_l2e]; simp [dPhiPerm, pSw_zero, pPhiSg]
private noncomputable def dL0 (w : DGamma Rot) : DOp Rot :=
  pOp (prodCongr (mulLeft w) (Equiv.refl _)) (fun _ => 1) (fun _ => norm_one)
private noncomputable def dLTh (r : Rot) : DOp Rot := pOp (prodCongr (fmapEquiv (orbPerm (dihTh
  r))) (Equiv.refl _)) (fun _ => 1) (fun _ => norm_one)
private noncomputable def dR0 (step : Rot) (w : DGamma Rot) : DOp Rot := pOp
  { toFun := fun x => (x.1 * orbAct (dihTh (dqOf step x.2)) w, x.2)
    invFun := fun x => (x.1 * orbAct (dihTh (dqOf step x.2)) w⁻¹, x.2)
    left_inv := fun _ => by simp, right_inv := fun _ => by simp }
    (fun _ => 1) (fun _ => norm_one)
omit [AddCommGroup Rot] in
private lemma dL0_star (w : DGamma Rot) : star (dL0 w) = dL0 w⁻¹ := by
  dsimp only [dL0]; rw [permOp_star]; exact l2_op_ext fun _ => by simp [permOp_l2e]
private lemma dLTh_star (r : Rot) : star (dLTh r) = dLTh (-r) := by
  dsimp only [dLTh]; rw [permOp_star]; refine l2_op_ext fun x => ?_
  simp only [permOp_l2e, star_one, one_smul]; have hinv : (dihTh r)⁻¹ = dihTh (-r) := rfl
  have hp : (orbPerm (dihTh r)).symm = orbPerm (dihTh (-r)) := by
    ext y; cases y with | none => rfl | some _ => simp [orbPerm, hinv]
  exact congr_arg l2e (Prod.ext (by change fmap (orbPerm (dihTh r)).symm x.1 = _; rw [hp]; rfl) rfl)
private lemma dR0_star (step : Rot) (w : DGamma Rot) : star (dR0 step w) = dR0 step w⁻¹ := by
  dsimp only [dR0]; rw [permOp_star]; exact l2_op_ext fun _ => by simp [permOp_l2e]
private noncomputable def dSplit1 {Rot : Type} (j : ℕ) : DIdx Rot ≃ (DGamma Rot × { p : ℕ →₀ Fin 4
  // p j = 0 }) × Fin 4 := (prodCongr (Equiv.refl _) (finsuppSplitAt j)).trans (Equiv.prodAssoc _ _
  _).symm
private noncomputable def dM (j : ℕ) (u v : Bool) : DOp Rot := fOp (dSplit1 j) (qbLM u v)
private noncomputable def dK (step : Rot) (j : ℕ) (u v : Bool) : DOp Rot :=
  dLTh ((sgnPow j * (bval v - bval u)) • step) * dM j u v
private noncomputable def dRQ (j : ℕ) (u v : Bool) : DOp Rot := fOp (dSplit1 j) (qbRM u v)
omit [AddCommGroup Rot] in
private lemma dM_l2e (j : ℕ) (u v : Bool) (w : DGamma Rot) (p : ℕ →₀ Fin 4) : dM j u v (l2e (w, p))
  = ∑ r : Fin 4, qbLM u v r (p j) • l2e (w, update p j r) := by
  let a : DGamma Rot × { q : ℕ →₀ Fin 4 // q j = 0 } := (w, ⟨update p j 0, by simp⟩)
  have hs : ∀ r, (dSplit1 j).symm (a, r) = (w, update p j r) := fun r => Prod.ext rfl (by
    ext m; by_cases h : m = j <;> simp [dSplit1, finsuppSplitAt, a, update_apply, h])
  have h0 : (w, p) = (dSplit1 j).symm (a, p j) := by
    rw [hs]; exact Prod.ext rfl (by ext m; by_cases hm : m = j <;> simp [hm])
  conv_lhs => rw [h0]
  dsimp only [dM]; rw [fiberOp_l2e]; simp_rw [hs]
omit [AddCommGroup Rot] in
private lemma dRQ_l2e (j : ℕ) (u v : Bool) (w : DGamma Rot) (p : ℕ →₀ Fin 4) : dRQ j u v (l2e (w,
  p)) = ∑ r : Fin 4, qbRM u v r (p j) • l2e (w, update p j r) := by
  let a : DGamma Rot × { q : ℕ →₀ Fin 4 // q j = 0 } := (w, ⟨update p j 0, by simp⟩)
  have hs : ∀ r, (dSplit1 j).symm (a, r) = (w, update p j r) := fun r => Prod.ext rfl (by
    ext m; by_cases h : m = j <;> simp [dSplit1, finsuppSplitAt, a, update_apply, h])
  have h0 : (w, p) = (dSplit1 j).symm (a, p j) := by
    rw [hs]; exact Prod.ext rfl (by ext m; by_cases hm : m = j <;> simp [hm])
  conv_lhs => rw [h0]
  dsimp only [dRQ]; rw [fiberOp_l2e]; simp_rw [hs]
omit [AddCommGroup Rot] in
private lemma dM_star (j : ℕ) (u v : Bool) : star (dM (Rot := Rot) j u v) = dM j v u := by
  simp only [dM, fiberOp_star]; apply congr_arg; funext r s; exact qbLM_star u v r s
omit [AddCommGroup Rot] in
private lemma dRQ_star (j : ℕ) (u v : Bool) : star (dRQ (Rot := Rot) j u v) = dRQ j v u := by
  simp only [dRQ, fiberOp_star]; apply congr_arg; funext r s; exact qbRM_star u v r s
omit [AddCommGroup Rot] in
private lemma dM_mul_same (j : ℕ) (u₁ v₁ u₂ v₂ : Bool) : dM (Rot := Rot) j u₁ v₁ * dM j u₂ v₂ = if
  v₁ = u₂ then dM j u₁ v₂ else 0 := by
  simp only [dM, fiberOp_mul]
  split_ifs with h
  · apply congr_arg; funext r t; simp [qbLM_mul, h]
  · rw [← fiberOp_zero (dSplit1 j)]; apply congr_arg; funext r t; simp [qbLM_mul, h]
omit [AddCommGroup Rot] in
private lemma dM_id (j : ℕ) : dM (Rot := Rot) j false false + dM j true true = 1 := by
  simp only [dM, fiberOp_add, ← fiberOp_one (dSplit1 j)]; apply congr_arg; funext r s
  exact qbLM_id r s
omit [AddCommGroup Rot] in
private lemma dM_comm_ne {j₁ j₂ : ℕ} (hne : j₁ ≠ j₂) (u₁ v₁ u₂ v₂ : Bool) : dM (Rot := Rot) j₁ u₁ v₁
  * dM j₂ u₂ v₂ = dM j₂ u₂ v₂ * dM j₁ u₁ v₁ := l2_op_ext fun ⟨w, p⟩ => by
    change dM j₁ u₁ v₁ (dM j₂ u₂ v₂ (l2e (w, p))) = dM j₂ u₂ v₂ (dM j₁ u₁ v₁ (l2e (w, p)))
    simp only [dM_l2e, map_sum, map_smul, update_apply, hne, hne.symm, ↓reduceIte,
      smul_sum, smul_smul]
    rw [sum_comm]; exact usm fun _ => usm fun _ => by
      refine congr_arg₂ (· • ·) (mul_comm _ _)
        (congr_arg l2e (Prod.ext rfl (Finsupp.ext fun m => ?_)))
      by_cases h1 : m = j₁
      · subst h1; simp [Finsupp.coe_update, hne]
      · by_cases h2 : m = j₂
        · subst h2; simp [Finsupp.coe_update, hne.symm]
        · simp [Finsupp.coe_update, h1, h2]
omit [AddCommGroup Rot] in
private lemma dM_dRQ_comm (j₁ j₂ : ℕ) (u₁ v₁ u₂ v₂ : Bool) : dM (Rot := Rot) j₁ u₁ v₁ * dRQ j₂ u₂ v₂
  = dRQ j₂ u₂ v₂ * dM j₁ u₁ v₁ := by
  by_cases h : j₁ = j₂
  · subst h; simp only [dM, dRQ, fiberOp_mul]; apply congr_arg; funext r t
    exact qbLM_RM_comm u₁ v₁ u₂ v₂ r t
  · refine l2_op_ext fun ⟨w, p⟩ => ?_
    change dM j₁ u₁ v₁ (dRQ j₂ u₂ v₂ (l2e (w, p))) = dRQ j₂ u₂ v₂ (dM j₁ u₁ v₁ (l2e (w, p)))
    simp only [dM_l2e, dRQ_l2e, map_sum, map_smul, update_apply, h, Ne.symm h, ↓reduceIte,
      smul_sum, smul_smul]
    rw [sum_comm]; exact usm fun _ => usm fun _ => by
      refine congr_arg₂ (· • ·) (mul_comm _ _)
        (congr_arg l2e (Prod.ext rfl (Finsupp.ext fun m => ?_)))
      by_cases h1 : m = j₁
      · subst h1; simp [Finsupp.coe_update, h]
      · by_cases h2 : m = j₂
        · subst h2; simp [Finsupp.coe_update, Ne.symm h]
        · simp [Finsupp.coe_update, h1, h2]
omit [AddCommGroup Rot] in
private lemma dM_dL0_comm (j : ℕ) (u v : Bool) (w₀ : DGamma Rot) : dM j u v * dL0 w₀ = dL0 w₀ * dM j
  u v := l2_op_ext fun ⟨w, p⟩ => by
    change dM j u v (dL0 w₀ (l2e (w, p))) = dL0 w₀ (dM j u v (l2e (w, p)))
    simp [dL0, permOp_l2e, dM_l2e, map_sum, map_smul]
private lemma dM_dLTh_comm (j : ℕ) (u v : Bool) (r : Rot) : dM j u v * dLTh r = dLTh r * dM j u v :=
  l2_op_ext fun ⟨w, p⟩ => by
    change dM j u v (dLTh r (l2e (w, p))) = dLTh r (dM j u v (l2e (w, p)))
    simp [dLTh, permOp_l2e, dM_l2e, map_sum, map_smul]
private lemma dLTh_dRQ_comm (r : Rot) (j : ℕ) (u v : Bool) : dLTh r * dRQ j u v = dRQ j u v * dLTh r
  := l2_op_ext fun ⟨w, p⟩ => by
    change dLTh r (dRQ j u v (l2e (w, p))) = dRQ j u v (dLTh r (l2e (w, p)))
    simp [dLTh, permOp_l2e, dRQ_l2e, map_sum, map_smul]
omit [AddCommGroup Rot] in
private lemma dL0_dRQ_comm (w₀ : DGamma Rot) (j : ℕ) (u v : Bool) : dL0 w₀ * dRQ j u v = dRQ j u v *
  dL0 w₀ := l2_op_ext fun ⟨w, p⟩ => by
    change dL0 w₀ (dRQ j u v (l2e (w, p))) = dRQ j u v (dL0 w₀ (l2e (w, p)))
    simp [dL0, permOp_l2e, dRQ_l2e, map_sum, map_smul]
private lemma dL0_dR0_comm (step : Rot) (w₀ w₁ : DGamma Rot) : dL0 w₀ * dR0 step w₁ = dR0 step w₁ *
  dL0 w₀ := l2_op_ext fun ⟨w, p⟩ => by
    change dL0 w₀ (dR0 step w₁ (l2e (w, p))) = dR0 step w₁ (dL0 w₀ (l2e (w, p)))
    simp [dL0, dR0, permOp_l2e, mul_assoc]
private lemma dM_dR0_conj (step : Rot) (j : ℕ) (u v : Bool) (w₁ : DGamma Rot) : dM j u v * dR0 step
  w₁ = dR0 step (orbAct (dihTh (-((sgnPow j * (bval v - bval u)) • step))) w₁) * dM j u v :=
  l2_op_ext fun ⟨w, p⟩ => by
    change dM j u v (dR0 step w₁ (l2e (w, p))) = dR0 step _ (dM j u v (l2e (w, p)))
    rw [dR0, permOp_l2e, one_smul, dM_l2e, dM_l2e, map_sum]; refine usm fun r => ?_
    rw [map_smul, dR0]; by_cases h : qbLM u v r (p j) = 0
    · simp [h]
    · rw [permOp_l2e, one_smul]; dsimp only [Equiv.coe_fn_mk]
      rw [dqOf_update, qbLM_df h, add_sub_cancel_left, ← orbAct_mul, ← dihTh_add,
        add_neg_cancel_right]
private lemma dLTh_dR0_conj (step r : Rot) (w₁ : DGamma Rot) : dLTh r * dR0 step w₁ = dR0 step
  (orbAct (dihTh r) w₁) * dLTh r := l2_op_ext fun ⟨w, p⟩ => by
    change dLTh r (dR0 step w₁ (l2e (w, p))) = dR0 step _ (dLTh r (l2e (w, p)))
    simp only [dLTh, dR0, permOp_l2e, one_smul, fmapEquiv]
    exact congr_arg l2e (Prod.ext (by
      change orbAct (dihTh r) (w * _) = orbAct (dihTh r) w * _; dsimp only
      rw [map_mul, ← orbAct_mul, ← orbAct_mul, ← dihTh_add, ← dihTh_add]
      exact congr_arg _ (congr_arg (fun z => orbAct (dihTh z) w₁) (add_comm _ _))) rfl)
private lemma dK_dR0_comm (step : Rot) (j : ℕ) (u v : Bool) (w₁ : DGamma Rot) : dK step j u v * dR0
  step w₁ = dR0 step w₁ * dK step j u v := by
  dsimp only [dK]
  rw [mul_assoc, dM_dR0_conj, ← mul_assoc, dLTh_dR0_conj, ← orbAct_mul, ← dihTh_add,
    add_neg_cancel, dihTh_zero, orbAct_one, mul_assoc]
private lemma dK_star (step : Rot) (j : ℕ) (u v : Bool) : star (dK step j u v) = dK step j v u := by
  dsimp only [dK]; rw [star_mul, dM_star, dLTh_star, dM_dLTh_comm]
  congr 2; rw [← neg_smul]; congr 1; ring
private lemma dPhi_dL0_conj (w₀ : DGamma Rot) : dPhi * dL0 w₀ = (dchi w₀ • dL0 (orbAct dihA w₀)) *
  dPhi := l2_op_ext fun ⟨w, p⟩ => by
    change dPhi (dL0 w₀ (l2e (w, p))) = dchi w₀ • dL0 (orbAct dihA w₀) (dPhi (l2e (w, p)))
    simp only [dPhi, dL0, permOp_l2e, one_smul, map_smul, smul_smul]
    change (dchi (w₀ * w) * pPhiSg p) • l2e (orbAct dihA (w₀ * w), pSw p) = _
    rw [map_mul, map_mul, mul_assoc]; rfl
private lemma dPhi_dLTh_conj (r : Rot) : dPhi * dLTh r = dLTh (-r) * dPhi :=
  l2_op_ext fun ⟨w, p⟩ => by
    change dPhi (dLTh r (l2e (w, p))) = dLTh (-r) (dPhi (l2e (w, p)))
    simp only [dPhi, dLTh, permOp_l2e, one_smul, map_smul, fmapEquiv]
    change (dchi (orbAct (dihTh r) w) * pPhiSg p) • l2e (orbAct dihA (orbAct (dihTh r) w), pSw p) =
      (dchi w * pPhiSg p) • l2e (orbAct (dihTh (-r)) (orbAct dihA w), pSw p)
    rw [dchi_act, ← orbAct_mul, ← orbAct_mul, dihA_mul_dihTh]
private lemma dPhi_dM_conj (j : ℕ) (u v : Bool) : (dPhi : DOp Rot) * dM j u v = dM j (!u) (!v) *
  dPhi := l2_op_ext fun ⟨w, p⟩ => by
    change dPhi (dM j u v (l2e (w, p))) = dM j (!u) (!v) (dPhi (l2e (w, p)))
    simp only [dPhi, dM_l2e, permOp_l2e, map_sum, map_smul, smul_sum, smul_smul, dPhiPerm,
      Equiv.coe_fn_mk]
    rw [← Equiv.sum_comp qbSw]; refine usm fun r => ?_
    have hp : pSw (update p j (qbSw r)) = update (pSw p) j r :=
      Finsupp.ext fun m => by by_cases hm : m = j <;> simp [pSw_apply, hm, qbSw_invol]
    rw [hp, pPhiSg_update, ← qbLM_flip]
    refine congr_arg (· • l2e (orbAct dihA w, update (pSw p) j r)) ?_
    have hsw : ∀ q : Fin 4, qbPhiSg (qbSw q) = qbPhiSg q := fun q => by
      fin_cases q <;> simp [qbSw, qbPhiSg]
    simp only [pSw_apply, qbSw_invol, hsw]
    have hpm : ∀ q : Fin 4, qbPhiSg q = 1 ∨ qbPhiSg q = -1 := fun q => by
      fin_cases q <;> simp [qbPhiSg]
    rcases hpm (p j) with hq | hq <;> rw [hq] <;> ring
private lemma dPhi_dK_conj (step : Rot) (j : ℕ) (u v : Bool) : dPhi * dK step j u v = dK step j (!u)
  (!v) * dPhi := by
  dsimp only [dK]; rw [← mul_assoc, dPhi_dLTh_conj, mul_assoc, dPhi_dM_conj, ← mul_assoc]
  congr 2; rw [← neg_smul]; congr 1; cases u <;> cases v <;> simp [bval]
private def dRightSet (step : Rot) : Set (DOp Rot) :=
  { T | (∃ w : DGamma Rot, T = dR0 step w) ∨ (∃ (j : ℕ) (u v : Bool), T = dRQ j u v) }
private lemma dRightSet_star (step : Rot) : ∀ s ∈ dRightSet step, star s ∈ dRightSet step := by
  rintro s (⟨w, rfl⟩ | ⟨j, u, v, rfl⟩)
  · exact Or.inl ⟨w⁻¹, dR0_star step w⟩
  · exact Or.inr ⟨j, v, u, dRQ_star j u v⟩
private def dCommSet (step : Rot) (t : ℕ) : Set (DOp Rot) :=
  { T | T ∈ dRightSet step ∨ T = dPhi ∨ ∃ (j : ℕ) (u v : Bool), t ≤ j ∧ T = dM j u v }
private lemma dCommSet_star (step : Rot) (t : ℕ) : ∀ s ∈ dCommSet step t, star s ∈ dCommSet step t
  := by
  rintro s (hs | rfl | ⟨j, u, v, hj, rfl⟩)
  · exact Or.inl (dRightSet_star step s hs)
  · exact Or.inr (Or.inl dPhi_star)
  · exact Or.inr (Or.inr ⟨j, v, u, hj, dM_star j u v⟩)
private noncomputable def dQ (step : Rot) (t : ℕ) : VonNeumannAlgebra (L2 (DIdx Rot)) :=
  vnaOfComm (dCommSet step t) (dCommSet_star step t)
private noncomputable def dMInf (step : Rot) : VonNeumannAlgebra (L2 (DIdx Rot)) :=
  vnaOfComm (dRightSet step) (dRightSet_star step)
private lemma dQ_mono (step : Rot) {t₁ t₂ : ℕ} (h : t₁ ≤ t₂) : dQ step t₁ ≤ dQ step t₂ :=
  vnaOfComm_anti fun _ hs => by
    rcases hs with hs | rfl | ⟨j, u, v, hj, rfl⟩
    · exact Or.inl hs
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr ⟨j, u, v, h.trans hj, rfl⟩)
private lemma dQ_le_MInf (step : Rot) (t : ℕ) : dQ step t ≤ dMInf step := vnaOfComm_anti fun _ hs =>
  Or.inl hs
private noncomputable def dTr (T : DOp Rot) : ℂ := @inner ℂ (L2 (DIdx Rot)) _ dOmega (T dOmega)
private lemma dGNS (step : Rot) : (∀ T ∈ dMInf step, T dOmega = 0 → T = 0) ∧ (∀ t : ℕ,
  IsNormalTracialStateOn (dQ step t) dTr) := by
  have hRs : ∀ r ∈ (dMInf step).commutant, star r ∈ (dMInf step).commutant :=
    fun _ hr => vna_star hr
  have hsub : ∀ r ∈ dRightSet step, r ∈ (dMInf step).commutant :=
    fun _ hr => subset_commutant_vnaOfComm hr
  let Rqb : ℕ → Fin 4 → DOp Rot := fun j s => ∑ u : Bool, ∑ v : Bool, qbMat s u v • dRQ j u v
  have hRqb_mem : ∀ j s, Rqb j s ∈ (dMInf step).commutant := fun j s => sm_vna _ _ _ fun u _ =>
    sm_vna _ _ _ fun v _ => (dMInf step).commutant.smul_mem (hsub _ (Or.inr ⟨j, u, v, rfl⟩)) _
  have hRqb_star : ∀ j s, star (Rqb j s) = Rqb j (qbSw s) := fun j s => by
    simp only [Rqb, star_sum, star_smul, qbMat_real, dRQ_star]; rw [sum_comm]
    exact usm fun _ => usm fun _ => by rw [qbMat_adj]
  have hRqb_act : ∀ j s w (p : ℕ →₀ Fin 4), p j = 0 → Rqb j s (l2e (w, p)) = l2e (w, update p j s)
    := fun j s w p hpj => by
    simp only [Rqb, sum_apply, smul_apply, dRQ_l2e, hpj, smul_sum, smul_smul]
    have hsw : (∑ u : Bool, ∑ v : Bool, ∑ r : Fin 4, (qbMat s u v * qbRM u v r 0) • l2e (w, update p
      j r)) = ∑ r : Fin 4, (∑ u : Bool, ∑ v : Bool, qbMat s u v * qbRM u v r 0) • l2e (w, update p j
      r) := by
      simp only [sum_bool, add_smul, sum_add_distrib]
    rw [hsw, sum_eq_single s]
    · rw [(qbRM_gen s).1, one_smul]
    · intro r _ hrs; rw [(qbRM_gen s).2 r hrs, zero_smul]
    · intro h; exact False.elim (h (mem_univ s))
  have hRqb_comm : ∀ j₁ j₂ s₁ s₂, j₁ ≠ j₂ → Rqb j₁ s₁ * Rqb j₂ s₂ = Rqb j₂ s₂ * Rqb j₁ s₁ := fun j₁
    j₂ s₁ s₂ hne => by
    have hd : ∀ u₁ v₁ u₂ v₂ : Bool, (qbMat s₁ u₁ v₁ • dRQ (Rot := Rot) j₁ u₁ v₁) * (qbMat s₂ u₂ v₂ •
      dRQ j₂ u₂ v₂) = (qbMat s₂ u₂ v₂ • dRQ j₂ u₂ v₂) * (qbMat s₁ u₁ v₁ • dRQ j₁ u₁ v₁) := by
      intro u₁ v₁ u₂ v₂; rw [smul_mul_assoc, mul_smul_comm, smul_mul_assoc,
        mul_smul_comm, smul_smul, smul_smul, mul_comm (qbMat s₁ u₁ v₁)]
      refine congr_arg _ (l2_op_ext fun ⟨w₁, p₁⟩ => ?_)
      change dRQ j₁ u₁ v₁ (dRQ j₂ u₂ v₂ (l2e (w₁, p₁))) = dRQ j₂ u₂ v₂ (dRQ j₁ u₁ v₁ (l2e (w₁, p₁)))
      simp only [dRQ_l2e, map_sum, map_smul, update_apply, hne, hne.symm, ↓reduceIte,
        smul_sum, smul_smul]
      rw [sum_comm]; exact usm fun _ => usm fun _ => by
        refine congr_arg₂ (· • ·) (mul_comm _ _)
          (congr_arg l2e (Prod.ext rfl (Finsupp.ext fun m => ?_)))
        by_cases h1 : m = j₁
        · subst h1; simp [Finsupp.coe_update, hne]
        · by_cases h2 : m = j₂
          · subst h2; simp [Finsupp.coe_update, hne.symm]
          · simp [Finsupp.coe_update, h1, h2]
    dsimp only [Rqb]; simp only [sum_bool, add_mul, mul_add, hd]; abel
  have hreach : ∀ x : DIdx Rot, ∃ R ∈ (dMInf step).commutant, R dOmega = l2e (dTau step x) ∧ (star
    R) dOmega = l2e x := fun ⟨w, p⟩ => by
    obtain ⟨Q, hQ, _, hQw⟩ := gns_finsupp_prod (dMInf step).commutant qbSw rfl qbSw_invol Rqb
      hRqb_mem hRqb_star (fun h s₁ s₂ => hRqb_comm _ _ s₁ s₂ h) (fun w q => l2e (w, q))
      (fun j w q s h => hRqb_act j s w q h) p
    refine ⟨dR0 step w⁻¹ * Q, (dMInf step).commutant.mul_mem (hsub _ (Or.inl ⟨w⁻¹, rfl⟩)) hQ,
      ?_, ?_⟩
    · change dR0 step w⁻¹ (Q dOmega) = _; rw [dOmega, (hQw 1).1, dR0, permOp_l2e, one_smul]
      exact congr_arg l2e (Prod.ext (by
        change 1 * orbAct (dihTh (dqOf step (pSw p))) w⁻¹ = _; rw [one_mul, dqOf_pSw]; rfl) rfl)
    · rw [star_mul, dR0_star, inv_inv]; change (star Q) (dR0 step w dOmega) = _
      rw [show dR0 step w dOmega = l2e (w, 0) by
        simp [dOmega, dR0, permOp_l2e, dqOf_zero, dihTh_zero, orbAct_one], (hQw w).2]
  have hMge : dMInf step ≤ vnaOfComm (↑(dMInf step).commutant : Set _) hRs :=
    fun T hT _ hr => (mem_commutant_iff.mp hr) T hT
  have hgns := gns_tracial_and_sep ((1, 0) : DIdx Rot) (dTau step) (dTau step).left_inv
    (↑(dMInf step).commutant) hRs hreach
  exact ⟨fun T hT => hgns.2.1 T (hMge hT),
    fun t => hgns.2.2 (dQ step t) fun T hT => hMge (dQ_le_MInf step t hT)⟩
private noncomputable def dSymL (w : DGamma Rot) : DOp Rot := dL0 w + dchi w • dL0 (orbAct dihA w)
private lemma dSymL_mem (step : Rot) (w : DGamma Rot) : dSymL w ∈ dQ step 0 := by
  rintro s ((⟨w₁, rfl⟩ | ⟨j, u, v, rfl⟩) | rfl | ⟨j, u, v, _, rfl⟩)
  · simp [dSymL, mul_add, add_mul, dL0_dR0_comm]
  · simp [dSymL, mul_add, add_mul, dL0_dRQ_comm]
  · simp only [dSymL, mul_add, add_mul, mul_smul_comm, dPhi_dL0_conj, dchi_act,
      ← orbAct_mul, dihA_mul_dihA, orbAct_one, smul_smul,
      show dchi w * dchi w = 1 from fchi_mul_self _ w, one_smul, smul_mul_assoc]
    exact add_comm _ _
  · simp [dSymL, mul_add, add_mul, dM_dL0_comm]
private noncomputable def dLam (step : Rot) (t : ℕ) : Fin 4 → DOp Rot
  | 0 => 1
  | 1 => dL0 dg0 * (dM t false false - dM t true true)
  | 2 => dK step t false true + dK step t true false
  | 3 => dL0 dg0 * (dK step t false true - dK step t true false)
private lemma dLam_mem (step : Rot) (t : ℕ) (i : Fin 4) : dLam step t i ∈ dQ step (t + 1) := by
  have hdK_R : ∀ u v : Bool, ∀ s ∈ dRightSet step, s * dK step t u v = dK step t u v * s := by
    rintro u v s (⟨w₁, rfl⟩ | ⟨j, u', v', rfl⟩)
    · exact (dK_dR0_comm step t u v w₁).symm
    · dsimp only [dK]; rw [← mul_assoc, ← dLTh_dRQ_comm, mul_assoc, ← dM_dRQ_comm, ← mul_assoc]
  have hdK_M : ∀ u v u' v' : Bool, ∀ j, t + 1 ≤ j → dM j u' v' * dK step t u v = dK step t u v * dM
    j u' v' := fun u v u' v' j hj => by
    dsimp only [dK]; rw [← mul_assoc, dM_dLTh_comm, mul_assoc, dM_comm_ne (by omega), ← mul_assoc]
  have hdM_R0 : ∀ u : Bool, ∀ w₁, dR0 step w₁ * dM t u u = dM t u u * dR0 step w₁ :=
    fun u w₁ => by simpa [dihTh_zero, orbAct_one] using (dM_dR0_conj step t u u w₁).symm
  have hPg0 : dPhi * dL0 (dg0 : DGamma Rot) = -(dL0 dg0 * dPhi) := by
    rw [dPhi_dL0_conj, dchi_dg0, orbAct_dg0, neg_one_smul, neg_mul]
  fin_cases i
  · exact (dQ step (t + 1)).one_mem
  · have hbr : ∀ s : DOp Rot, (s * dL0 dg0 = dL0 dg0 * s) → (∀ u, s * dM t u u = dM t u u * s) → s *
      dLam step t 1 = dLam step t 1 * s := fun s h1 h2 => by
      dsimp only [dLam]; rw [← mul_assoc, h1, mul_assoc, mul_sub, h2, h2, ← sub_mul, ← mul_assoc]
    rintro s ((⟨w₁, rfl⟩ | ⟨j, u', v', rfl⟩) | rfl | ⟨j, u', v', hj, rfl⟩)
    · exact hbr _ (dL0_dR0_comm step dg0 w₁).symm fun u => hdM_R0 u w₁
    · exact hbr _ (dL0_dRQ_comm dg0 j u' v').symm fun u =>
        (dM_dRQ_comm (Rot := Rot) t j u u u' v').symm
    · dsimp only [dLam]
      rw [← mul_assoc, hPg0, neg_mul, mul_assoc, mul_sub, dPhi_dM_conj, dPhi_dM_conj,
        Bool.not_false, Bool.not_true, ← sub_mul, ← mul_assoc, neg_eq_iff_add_eq_zero,
        ← add_mul, ← mul_add, sub_add_sub_cancel', sub_self, mul_zero, zero_mul]
    · have hne : j ≠ t := Nat.ne_of_gt hj
      exact hbr _ (dM_dL0_comm j u' v' dg0) fun u => dM_comm_ne hne u' v' u u
  · rintro s (hs | rfl | ⟨j, u', v', hj, rfl⟩)
    · simp only [dLam, mul_add, add_mul, hdK_R _ _ s hs]
    · simp only [dLam, mul_add, add_mul, dPhi_dK_conj, Bool.not_false, Bool.not_true, add_comm]
    · simp only [dLam, mul_add, add_mul, hdK_M _ _ u' v' j hj]
  · rintro s (hs | rfl | ⟨j, u', v', hj, rfl⟩)
    · have hg0 : s * dL0 dg0 = dL0 dg0 * s := by
        rcases hs with ⟨w₁, rfl⟩ | ⟨j, u', v', rfl⟩
        · exact (dL0_dR0_comm step dg0 w₁).symm
        · exact (dL0_dRQ_comm dg0 j u' v').symm
      dsimp only [dLam]; rw [← mul_assoc, hg0, mul_assoc, mul_sub, hdK_R _ _ s hs, hdK_R _ _ s hs,
        ← sub_mul, ← mul_assoc]
    · dsimp only [dLam]
      rw [← mul_assoc, hPg0, neg_mul, mul_assoc, mul_sub, dPhi_dK_conj, dPhi_dK_conj,
        Bool.not_false, Bool.not_true, ← sub_mul, ← mul_assoc, neg_eq_iff_add_eq_zero,
        ← add_mul, ← mul_add, sub_add_sub_cancel', sub_self, mul_zero, zero_mul]
    · dsimp only [dLam]; rw [← mul_assoc, dM_dL0_comm, mul_assoc, mul_sub, hdK_M _ _ u' v' j hj,
        hdK_M _ _ u' v' j hj, ← sub_mul, ← mul_assoc]
private noncomputable def dE (t : ℕ) (T : DOp Rot) : DOp Rot :=
  ((2⁻¹ : ℝ) : ℂ) • ∑ p : Bool × Bool, star (dM t p.1 p.2) * T * dM t p.1 p.2
private lemma dE_tr (step : Rot) (t : ℕ) {T : DOp Rot} (hT : T ∈ dQ step (t + 1)) : dTr (dE t T) =
  dTr T := by
  have hMR : ∀ u v, dM (Rot := Rot) t u v dOmega = dRQ t u v dOmega := fun u v => by
    simp [dOmega, dM_l2e, dRQ_l2e, qbLM_RM_zero]
  have hRs : ∑ u, ∑ v, dRQ (Rot := Rot) t v u * dRQ t u v = (2 : ℂ) • 1 := by
    have hm : ∀ u v, dRQ (Rot := Rot) t v u * dRQ t u v = dRQ t u u := fun u v => by
      simp only [dRQ, fiberOp_mul]; apply congr_arg; funext r s
      simp_rw [← qbRM_star u v r, qbRM, qbMat_parseval]
      cases u <;> cases v <;> simp [qbIP, qbMat_conj]
    have hid : dRQ (Rot := Rot) t false false + dRQ t true true = 1 := by
      simp only [dRQ, fiberOp_add, ← fiberOp_one (dSplit1 t)]; apply congr_arg; funext r s
      rw [← qbMat_orthonorm r s]; simp only [qbRM, qbIP, sum_bool, ↓reduceIte,
        Bool.false_eq_true, Bool.true_eq_false, mul_zero, add_zero, zero_add]; ring
    simp only [sum_bool, hm, two_smul, ← hid]; abel
  have htm : ∀ u v, @inner ℂ (L2 (DIdx Rot)) _ dOmega (dM t v u (T (dM t u v dOmega))) = @inner ℂ _
    _ dOmega (T (dRQ t v u (dRQ t u v dOmega))) := fun u v => by
    rw [← dM_star, l2_adj_r, hMR, ← l2_adj_r,
      dRQ_star, ← cmul _ T, hT _ (Or.inl (Or.inr ⟨t, v, u, rfl⟩))]
    rfl
  have hd : dTr (dE t T) = ((2⁻¹ : ℝ) : ℂ) * ∑ u, ∑ v, @inner ℂ _ _ dOmega (dM t v u (T (dM t u v
    dOmega))) := by
    simp only [dTr, dE, sum_prod_type, dM_star, smul_apply, sum_apply, cmul,
      inner_smul_right, inner_sum]
  rw [hd]; simp only [htm, ← inner_sum]
  have hts : (∑ u, ∑ v, T (dRQ t v u (dRQ t u v dOmega))) = T (((∑ u, ∑ v, dRQ t v u * dRQ t u v) :
    DOp Rot) dOmega) := by
    simp only [sum_bool, add_apply, map_add, cmul]
  rw [hts, hRs, smul_apply, one_apply_eq_self,
    map_smul, inner_smul_right]; change ((2⁻¹ : ℝ) : ℂ) * ((2 : ℂ) * dTr T) = dTr T
  push_cast; ring
private lemma dE_condExp (step : Rot) (t : ℕ) : IsConditionalExpectation (dQ step t) (dQ step (t +
  1)) (dE t) ∧ ∀ T ∈ dQ step (t + 1), dTr (dE t T) = dTr T := by
  have h1 : ((2⁻¹ : ℝ) : ℂ) • ∑ p : Bool × Bool, star (dM (Rot := Rot) t p.1 p.2) * dM t p.1 p.2 = 1
    := by
    simp only [dM_star, sum_prod_type, sum_bool, dM_mul_same, ↓reduceIte,
      add_comm (dM t true true), dM_id, ← two_smul ℂ, smul_smul]; push_cast; norm_num
  have h1' : ((2⁻¹ : ℝ) : ℂ) • ∑ p : Bool × Bool, dM (Rot := Rot) t p.1 p.2 * star (dM t p.1 p.2) =
    1 := by
    simp only [dM_star, sum_prod_type, sum_bool, dM_mul_same, ↓reduceIte, ← two_smul ℂ, ← smul_add,
      add_comm (dM t true true), dM_id, smul_smul]; push_cast; norm_num
  have hmap : ∀ T ∈ dQ step (t + 1), dE t T ∈ dQ step t := fun T hT s hs => by
    simp only [dE, dM_star, sum_prod_type, mul_smul_comm, smul_mul_assoc,
      mul_sum, sum_mul]; refine congr_arg _ ?_
    rcases hs with (⟨w₁, rfl⟩ | ⟨j, u', v', rfl⟩) | rfl | ⟨j, u', v', hj, rfl⟩
    · refine usm fun u => usm fun v => ?_
      have h1' := dM_dR0_conj step t v u (orbAct (dihTh (-((sgnPow t * (bval v - bval u)) • step)))
        w₁)
      rw [show -((sgnPow t * (bval u - bval v)) • step) = (sgnPow t * (bval v - bval u)) • step by
        rw [← neg_smul]; congr 1; ring, ← orbAct_mul, ← dihTh_add, add_neg_cancel, dihTh_zero,
        orbAct_one] at h1'
      rw [← mul_assoc, ← mul_assoc, ← h1', mul_assoc (dM t v u), hT _ (Or.inl (Or.inl ⟨_, rfl⟩)),
        mul_assoc (dM t v u), mul_assoc T, ← dM_dR0_conj]; simp only [mul_assoc]
    · exact usm fun u => usm fun v => by
        rw [← mul_assoc, ← mul_assoc, ← dM_dRQ_comm, mul_assoc (dM t v u), hT _ (Or.inl (Or.inr ⟨j,
          u', v', rfl⟩)), mul_assoc (dM t v u), mul_assoc T, ← dM_dRQ_comm]; simp only [mul_assoc]
    · have ht : ∀ u v, dPhi * (dM t v u * T * dM t u v) = dM t (!v) (!u) * T * dM t (!u) (!v) * dPhi
        := fun u v => by
        rw [← mul_assoc, ← mul_assoc, dPhi_dM_conj, mul_assoc (dM t (!v) (!u)),
          hT _ (Or.inr (Or.inl rfl)), mul_assoc (dM t (!v) (!u)), mul_assoc T, dPhi_dM_conj]
        simp only [mul_assoc]
      simp only [ht, sum_bool, Bool.not_false, Bool.not_true]; abel
    · by_cases hjt : j = t
      · subst hjt; trans ∑ u, dM j u' u * T * dM j u v'
        · exact usm fun u => by
            rw [usum_single v' (fun v h => by
              rw [← mul_assoc, ← mul_assoc, dM_mul_same, if_neg h.symm, zero_mul, zero_mul]), ←
                mul_assoc, ← mul_assoc, dM_mul_same, if_pos rfl]
        · symm; exact usm fun u => by
            rw [usum_single u' (fun v h => by
              rw [mul_assoc, dM_mul_same, if_neg h, mul_zero]),
              mul_assoc, dM_mul_same, if_pos rfl]
      · exact usm fun u => usm fun v => by
          rw [← mul_assoc, ← mul_assoc, dM_comm_ne hjt, mul_assoc (dM t v u),
            hT _ (Or.inr (Or.inr ⟨j, u', v', by omega, rfl⟩)), mul_assoc (dM t v u), mul_assoc T,
            dM_comm_ne hjt]; simp only [mul_assoc]
  exact ⟨kraus_isCondExp (dQ_mono step t.le_succ) (fun p : Bool × Bool => dM t p.1 p.2) 2⁻¹
    (by norm_num) h1 h1' hmap (fun a ha p => ha _ (Or.inr (Or.inr ⟨t, p.1, p.2, le_rfl, rfl⟩))),
    fun _ hT => dE_tr step t hT⟩
private noncomputable def dEj (t : ℕ) : DOp Rot :=
  ((2⁻¹ : ℝ) : ℂ) • ∑ u : Bool, ∑ v : Bool, dM t u v * dM (t + 1) u v
private lemma dQ_vec_support (step : Rot) {T : DOp Rot} (hR : T ∈ dMInf step) (j : ℕ) (hM : ∀ u v,
  dM j u v * T = T * dM j u v) (w : DGamma Rot) (p : ℕ →₀ Fin 4) (hpj : p j ≠ 0) : (T dOmega) (w, p)
  = 0 := by
  have hcoeff : ∀ (u v : Bool) (r : Fin 4), ∑ s : Fin 4, qbLM u v r s * (T dOmega) (w, update p j s)
    = ∑ s : Fin 4, qbRM u v r s * (T dOmega) (w, update p j s) := fun u v r => by
    have h1 := congr_arg (· dOmega) (hM u v)
    have h2 := congr_arg (· dOmega) (hR _ (Or.inr ⟨j, u, v, rfl⟩))
    have h3 : dM (Rot := Rot) j u v dOmega = dRQ j u v dOmega := by
      simp only [dOmega, dM_l2e, dRQ_l2e, Finsupp.coe_zero, Pi.zero_apply, qbLM_RM_zero]
    have hcm : dM j u v (T dOmega) = dRQ j u v (T dOmega) := by
      change (dM (Rot := Rot) j u v * T) dOmega = (dRQ (Rot := Rot) j u v * T) dOmega
      rw [h1, h2]; exact congr_arg T h3
    have hc := congr_arg (fun ξ : L2 (DIdx Rot) => ξ (w, update p j r)) hcm
    have hsp : (dSplit1 j (w, update p j r)).2 = r := by simp [dSplit1, finsuppSplitAt]
    have hsy : ∀ s, (dSplit1 j).symm ((dSplit1 j (w, update p j r)).1, s) = (w, update p j s) := fun
      s => Prod.ext rfl (by ext m; by_cases hm : m = j <;> simp [dSplit1, finsuppSplitAt,
      update_apply, hm])
    simpa only [dM, dRQ, fiberOp_coeff, hsp, hsy] using hc
  have h1 : (T dOmega) (w, update p j 1) = 0 := by
    have h := hcoeff false true 2
    simp only [Fin.sum_univ_four, qbLM, qbRM, qbIP, sum_bool, qbMat] at h; norm_num at h
    exact (mul_eq_zero.mp (show (sqrt 2 : ℂ) * _ = 0 by
      linear_combination -h)).resolve_left csqrt2_ne
  have h2 : (T dOmega) (w, update p j 2) = 0 := by
    have h := hcoeff false false 2
    simp only [Fin.sum_univ_four, qbLM, qbRM, qbIP, sum_bool, qbMat] at h
    norm_num [← mul_assoc, csqrt2_sq] at h; linear_combination h
  have h3 : (T dOmega) (w, update p j 3) = 0 := by
    have h := hcoeff false false 3
    simp only [Fin.sum_univ_four, qbLM, qbRM, qbIP, sum_bool, qbMat] at h
    norm_num [← mul_assoc, csqrt2_sq] at h; linear_combination -h
  have hself : update p j (p j) = p := by ext m; by_cases hm : m = j <;> simp [hm]
  conv_lhs => rw [← hself]
  rcases h : p j with ⟨_ | _ | _ | _ | _, hn⟩
  · exact (hpj h).elim
  · exact h1
  · exact h2
  · exact h3
  · omega
private lemma dK_dEj_dK (step : Rot) (t : ℕ) (a : Bool) : dK step t (!a) a * dEj t * dK step t a
  (!a) = ((2⁻¹ : ℝ) : ℂ) • (dM (Rot := Rot) t (!a) (!a) * dM (t + 1) a a) := by
  have hne : t ≠ t + 1 := Nat.ne_of_lt (t.lt_succ_self)
  have hLTh_inv : ∀ r : Rot, dLTh (-r) * dLTh r = 1 := fun r => l2_op_ext fun ⟨w, p⟩ => by
    change dLTh (-r) (dLTh r (l2e (w, p))) = l2e (w, p)
    simp only [dLTh, permOp_l2e, one_smul, Equiv.prodCongr_apply]
    exact congr_arg (fun u => l2e (u, p)) ((orbAct_mul (dihTh (-r)) (dihTh r) w).symm.trans
      (by rw [← dihTh_add, neg_add_cancel, dihTh_zero, orbAct_one]))
  set r0 : Rot := (sgnPow t * (bval (!a) - bval a)) • step
  have hr : (sgnPow t * (bval a - bval (!a))) • step = -r0 := by
    dsimp only [r0]; rw [← neg_smul]; congr 1; ring
  have htm : ∀ u v : Bool, dLTh (-r0) * dM t (!a) a * (dM t u v * dM (t + 1) u v) * (dLTh r0 * dM t
    a (!a)) = if u = a ∧ v = a then dM (Rot := Rot) t (!a) (!a) * dM (t + 1) a a else 0 := fun u v
    => by
    have h1 : dM (Rot := Rot) t u v * (dM (t + 1) u v * dLTh r0) = dLTh r0 * (dM t u v * dM (t + 1)
      u v) := by
      rw [dM_dLTh_comm, ← mul_assoc, dM_dLTh_comm, mul_assoc]
    have hp : dM (Rot := Rot) t (!a) a * (dM t u v * dM (t + 1) u v) * dLTh r0 = dLTh r0 * (dM t
      (!a) a * (dM t u v * dM (t + 1) u v)) := by
      rw [mul_assoc (dM t (!a) a), mul_assoc (dM t u v), h1,
        ← mul_assoc (dM t (!a) a), dM_dLTh_comm, mul_assoc]
    have h2 : dLTh (-r0) * dM t (!a) a * (dM t u v * dM (t + 1) u v) * (dLTh r0 * dM t a (!a)) = (dM
      t (!a) a * dM t u v * dM t a (!a)) * dM (t + 1) u v := by
      rw [← mul_assoc _ (dLTh r0), mul_assoc (dLTh (-r0)), mul_assoc (dLTh (-r0)), hp,
        ← mul_assoc (dLTh (-r0)), hLTh_inv, one_mul, mul_assoc (dM t (!a) a),
        mul_assoc (dM t u v), dM_comm_ne hne.symm]
      simp only [mul_assoc]
    rw [h2, dM_mul_same]; cases a <;> cases u <;> cases v <;> simp [dM_mul_same]
  simp only [dK, dEj, hr, mul_smul_comm, smul_mul_assoc]; refine congr_arg (((2⁻¹ : ℝ) : ℂ) • ·) ?_
  simp only [mul_sum, sum_mul]
  have hrw : (∑ u : Bool, ∑ v : Bool, dLTh (-r0) * dM t (!a) a * (dM t u v * dM (t + 1) u v) * (dLTh
    r0 * dM t a (!a))) = ∑ u : Bool, ∑ v : Bool, if u = a ∧ v = a then dM (Rot := Rot) t (!a) (!a) *
    dM (t + 1) a a else 0 := usm fun u => usm fun v => htm u v
  rw [hrw]; cases a <;> simp
omit [AddCommGroup Rot] in
private lemma dStep_pull (t : ℕ) (z : DOp Rot) : ((4 : ℂ) • dE (t + 1) (z * dEj t)) * dEj t = z *
  dEj t := by
  have hc : ∀ p q r s : Bool, dM (Rot := Rot) (t + 1) p q * dM t r s = dM t r s * dM (t + 1) p q :=
    fun p q r s => dM_comm_ne (by omega) p q r s
  have ht : ∀ a b u₁ v₁ u₂ v₂ : Bool, dM (t + 1) b a * (z * (dM t u₁ v₁ * dM (t + 1) u₁ v₁)) * dM (t
    + 1) a b * (dM t u₂ v₂ * dM (t + 1) u₂ v₂) = if a = v₁ ∧ b = v₁ ∧ u₂ = v₁ then dM (t + 1) v₁ v₁
    * z * (dM t u₁ v₂ * dM (t + 1) u₁ v₂) else 0 := fun a b u₁ v₁ u₂ v₂ => by
    have hr : dM (t + 1) b a * (z * (dM t u₁ v₁ * dM (t + 1) u₁ v₁)) * dM (t + 1) a b * (dM t u₂ v₂
      * dM (t + 1) u₂ v₂) = dM (t + 1) b a * z * ((dM t u₁ v₁ * dM t u₂ v₂) * (dM (t + 1) u₁ v₁ * dM
      (t + 1) a b * dM (t + 1) u₂ v₂)) := by
      have h1 : (dM (Rot := Rot) (t + 1) u₁ v₁ * dM (t + 1) a b) * dM t u₂ v₂ = dM t u₂ v₂ * (dM (t
        + 1) u₁ v₁ * dM (t + 1) a b) := by
        rw [mul_assoc, hc, ← mul_assoc, hc, mul_assoc]
      calc dM (Rot := Rot) (t + 1) b a * (z * (dM t u₁ v₁ * dM (t + 1) u₁ v₁)) * dM (t + 1) a b *
            (dM t u₂ v₂ * dM (t + 1) u₂ v₂)
          = dM (t + 1) b a * z * (dM t u₁ v₁ * (((dM (t + 1) u₁ v₁ * dM (t + 1) a b) *
              dM t u₂ v₂) * dM (t + 1) u₂ v₂)) := by simp only [mul_assoc]
        _ = _ := by rw [h1]; simp only [mul_assoc]
    rw [hr]; simp only [dM_mul_same]
    cases a <;> cases b <;> cases v₁ <;> cases u₂ <;> simp [dM_mul_same, mul_assoc]
  simp only [dE, dEj, sum_prod_type, dM_star, smul_mul_assoc, mul_smul_comm, ← smul_sum, smul_smul]
  rw [show ((2⁻¹ : ℝ) : ℂ) * ((4 : ℂ) * (((2⁻¹ : ℝ) : ℂ) * ((2⁻¹ : ℝ) : ℂ))) =
    ((2⁻¹ : ℝ) : ℂ) by push_cast; norm_num]; congr 1
  trans (∑ a : Bool, dM (Rot := Rot) (t + 1) a a) * (z * ∑ u : Bool, ∑ v : Bool, dM t u v * dM (t +
    1) u v)
  · simp only [sum_bool, mul_add, add_mul, ht]
    simp only [↓reduceIte, Bool.false_eq_true, Bool.true_eq_false, and_self, and_false, false_and,
      add_zero, zero_add, mul_assoc]; abel
  · rw [sum_bool, add_comm, dM_id, one_mul]
omit [AddCommGroup Rot] in
private lemma dStep_E1e (t : ℕ) : dE (t + 1) (dEj (Rot := Rot) t) = ((4⁻¹ : ℝ) : ℂ) • 1 := by
  simp only [dE, dEj, sum_prod_type, dM_star, mul_smul_comm, smul_mul_assoc, ← smul_sum, smul_smul]
  have htm : ∀ a b u v : Bool, dM (Rot := Rot) (t + 1) b a * (dM t u v * dM (t + 1) u v) * dM (t +
    1) a b = if a = u ∧ v = a then dM t u v * dM (t + 1) b b else 0 := fun a b u v => by
    rw [← mul_assoc, dM_comm_ne (by omega : t + 1 ≠ t), mul_assoc (dM t u v), dM_mul_same]
    cases a <;> cases b <;> cases u <;> cases v <;> simp [mul_assoc, dM_mul_same]
  have hs : (∑ a : Bool, ∑ b : Bool, (dM (Rot := Rot) (t + 1) b a * ∑ u : Bool, ∑ v : Bool, dM t u v
    * dM (t + 1) u v) * dM (t + 1) a b) = 1 := by
    trans (dM (Rot := Rot) t false false + dM t true true) * (dM (t + 1) false false + dM (t + 1)
      true true)
    · simp only [sum_bool, mul_add, add_mul, htm, ↓reduceIte, Bool.false_eq_true,
        Bool.true_eq_false, and_self, and_false, false_and, add_zero, zero_add]; abel
    · rw [dM_id, dM_id, mul_one]
  rw [hs]; congr 1; push_cast; norm_num
private lemma dLam_isBasis (step : Rot) (t : ℕ) : IsRightPimsnerPopaBasis (dQ step (t + 1)) (dEj t)
  (dLam step t) := by
  have hne : t ≠ t + 1 := by omega
  refine ⟨dLam_mem step t, ?_⟩
  have hg0_inv : dL0 (dg0 : DGamma Rot)⁻¹ * dL0 dg0 = 1 := l2_op_ext fun ⟨w, p⟩ => by
    change dL0 dg0⁻¹ (dL0 dg0 (l2e (w, p))) = l2e (w, p); simp [dL0, permOp_l2e]
  have hg0_e : star (dL0 (dg0 : DGamma Rot)) * dEj t * dL0 dg0 = dEj t := by
    have hc : dEj t * dL0 (dg0 : DGamma Rot) = dL0 dg0 * dEj t := by
      simp only [dEj, smul_mul_assoc, mul_smul_comm, sum_mul, mul_sum]
      exact congr_arg _ (usm fun _ => usm fun _ => by
        rw [mul_assoc, dM_dL0_comm, ← mul_assoc, dM_dL0_comm, mul_assoc])
    rw [dL0_star, mul_assoc, hc, ← mul_assoc, hg0_inv, one_mul]
  have h01 : star (dLam step t 0) * dEj t * dLam step t 0 + star (dLam step t 1) * dEj t * dLam step
    t 1 = dM t false false * dM (t + 1) false false + dM t true true * dM (t + 1) true true := by
    have h1 : star (dLam step t 1) * dEj t * dLam step t 1 = (dM t false false - dM t true true) *
      dEj t * (dM t false false - dM t true true) := by
      dsimp only [dLam]; rw [star_mul, star_sub, dM_star, dM_star]
      simp only [mul_assoc]; rw [← mul_assoc (dEj t), ← mul_assoc (star (dL0 dg0)),
        ← mul_assoc (star (dL0 dg0)), hg0_e]
    rw [show star (dLam step t 0) * dEj t * dLam step t 0 = dEj t by simp [dLam], h1]
    have hmt : ∀ a u v b : Bool, dM (Rot := Rot) t a a * (dM t u v * dM (t + 1) u v) * dM t b b = if
      a = u ∧ v = b then dM t u v * dM (t + 1) u v else 0 := fun a u v b => by
      rw [← mul_assoc, dM_mul_same, mul_assoc, dM_comm_ne hne.symm]; by_cases h1' : a = u
      · subst h1'; simp only [↓reduceIte, ← mul_assoc, dM_mul_same]
        by_cases h2' : v = b <;> simp [h2', dM_comm_ne hne]
      · simp [h1']
    dsimp only [dEj]; simp only [mul_smul_comm, smul_mul_assoc, ← smul_add]
    refine (congr_arg (((2⁻¹ : ℝ) : ℂ) • ·) (show _ = (2 : ℂ) • (dM (Rot := Rot) t false false * dM
      (t + 1) false false + dM t true true * dM (t + 1) true true) by
      simp only [sum_bool, sub_mul, mul_sub, add_mul, mul_add, hmt, ↓reduceIte,
        Bool.false_eq_true, Bool.true_eq_false, and_self, and_false, false_and, two_smul]
      abel)).trans ?_
    rw [smul_smul, show ((2⁻¹ : ℝ) : ℂ) * 2 = 1 by push_cast; norm_num, one_smul]
  have h23 : star (dLam step t 2) * dEj t * dLam step t 2 + star (dLam step t 3) * dEj t * dLam step
    t 3 = dM t false false * dM (t + 1) true true + dM t true true * dM (t + 1) false false := by
    have h3 : star (dLam step t 3) * dEj t * dLam step t 3 = (dK step t true false - dK step t false
      true) * dEj t * (dK step t false true - dK step t true false) := by
      dsimp only [dLam]; rw [star_mul, star_sub, dK_star, dK_star]
      simp only [mul_assoc]; rw [← mul_assoc (dEj t), ← mul_assoc (star (dL0 dg0)),
        ← mul_assoc (star (dL0 dg0)), hg0_e]
    have h2 : star (dLam step t 2) * dEj t * dLam step t 2 = (dK step t true false + dK step t false
      true) * dEj t * (dK step t false true + dK step t true false) := by
      dsimp only [dLam]; rw [star_add, dK_star, dK_star]
    have hKe : ∀ a : Bool, dK step t (!a) a * dEj t * dK step t a (!a) = ((2⁻¹ : ℝ) : ℂ) • (dM (Rot
      := Rot) t (!a) (!a) * dM (t + 1) a a) := dK_dEj_dK step t
    rw [h2, h3, show (dK step t true false + dK step t false true) * dEj t * (dK step t false true +
      dK step t true false) + (dK step t true false - dK step t false true) * dEj t * (dK step t
      false true - dK step t true false) = (2 : ℂ) • (dK step t true false * dEj t * dK step t false
      true + dK step t false true * dEj t * dK step t true false) by
        simp only [add_mul, mul_add, sub_mul, mul_sub, two_smul]; abel,
      show dK step t true false * dEj t * dK step t false true =
        ((2⁻¹ : ℝ) : ℂ) • (dM t true true * dM (t + 1) false false) from hKe false,
      show dK step t false true * dEj t * dK step t true false =
        ((2⁻¹ : ℝ) : ℂ) • (dM t false false * dM (t + 1) true true) from hKe true]
    simp only [← smul_add, smul_smul]
    rw [show (2 : ℂ) * ((2⁻¹ : ℝ) : ℂ) = 1 by push_cast; norm_num, one_smul, add_comm]
  rw [Fin.sum_univ_four, show ∀ a b c d : DOp Rot,
    a + b + c + d = (a + b) + (c + d) by intros; abel, h01, h23]
  trans (dM (Rot := Rot) t false false + dM t true true) * (dM (t + 1) false false + dM (t + 1) true
    true)
  · simp only [add_mul, mul_add]; abel
  · rw [dM_id, dM_id, mul_one]
private lemma dStep_jones (step : Rot) (t : ℕ) : IsJonesBasicConstruction (dQ step t) (dQ step (t +
  1)) (dQ step (t + 2)) (dE t) (dEj t) ∧ (∀ x ∈ dQ step (t + 1), dTr (x * dEj t) = ((4⁻¹ : ℝ) : ℂ) *
  dTr x) ∧ IsRightPimsnerPopaBasis (dQ step (t + 1)) (dEj t) (dLam step t) := by
  have hne : t ≠ t + 1 := by omega
  have he_mem : dEj t ∈ dQ step (t + 2) := by
    rintro s ((⟨w₁, rfl⟩ | ⟨j, u', v', rfl⟩) | rfl | ⟨j, u', v', hj, rfl⟩)
    · simp only [dEj, mul_smul_comm, smul_mul_assoc, mul_sum, sum_mul]
      refine congr_arg _ (usm fun u => usm fun v => ?_)
      symm; rw [mul_assoc, dM_dR0_conj, ← mul_assoc, dM_dR0_conj, ← orbAct_mul, ← dihTh_add,
        ← neg_add, ← add_smul, ← add_mul, sgnPow_succ_add, zero_mul, zero_smul, neg_zero,
        dihTh_zero, orbAct_one, mul_assoc]
    · simp only [dEj, mul_smul_comm, smul_mul_assoc, mul_sum, sum_mul]
      exact congr_arg _ (usm fun _ => usm fun _ => by
        rw [← mul_assoc, ← dM_dRQ_comm, mul_assoc, ← dM_dRQ_comm, ← mul_assoc])
    · simp only [dEj, mul_smul_comm, smul_mul_assoc, mul_sum, sum_mul]
      have ht : ∀ u v : Bool, dPhi * (dM (Rot := Rot) t u v * dM (t + 1) u v) = dM t (!u) (!v) * dM
        (t + 1) (!u) (!v) * dPhi := fun u v => by
        rw [← mul_assoc, dPhi_dM_conj, mul_assoc, dPhi_dM_conj, ← mul_assoc]
      refine congr_arg _ ?_
      simp only [ht, sum_bool, Bool.not_false, Bool.not_true]; abel
    · simp only [dEj, mul_smul_comm, smul_mul_assoc, mul_sum, sum_mul]
      exact congr_arg _ (usm fun _ => usm fun _ => by
        rw [← mul_assoc, dM_comm_ne (by omega), mul_assoc, dM_comm_ne (by omega), ← mul_assoc])
  have hpair_mul : ∀ u₁ v₁ u₂ v₂ : Bool, (dM (Rot := Rot) t u₁ v₁ * dM (t + 1) u₁ v₁) * (dM t u₂ v₂
    * dM (t + 1) u₂ v₂) = if v₁ = u₂ then dM t u₁ v₂ * dM (t + 1) u₁ v₂ else 0 := fun u₁ v₁ u₂ v₂ =>
    by
    calc _ = (dM (Rot := Rot) t u₁ v₁ * dM t u₂ v₂) * (dM (t + 1) u₁ v₁ * dM (t + 1) u₂ v₂) := by
          rw [mul_assoc (dM t u₁ v₁), ← mul_assoc (dM (t + 1) u₁ v₁), dM_comm_ne hne.symm]
          simp only [mul_assoc]
      _ = _ := by simp only [dM_mul_same]; split_ifs <;> simp
  have he_star : star (dEj (Rot := Rot) t) = dEj t := by
    simp only [dEj, star_smul, star_sum, star_mul, dM_star, star_def, conj_ofReal,
      dM_comm_ne hne.symm]
    exact congr_arg _ sum_comm
  have he_sq : dEj (Rot := Rot) t * dEj t = dEj t := by
    dsimp only [dEj]; rw [smul_mul_assoc, mul_smul_comm, smul_smul]
    have hs : (∑ a : Bool, ∑ b : Bool, dM (Rot := Rot) t a b * dM (t + 1) a b) * (∑ c : Bool, ∑ d :
      Bool, dM t c d * dM (t + 1) c d) = (2 : ℂ) • ∑ u : Bool, ∑ v : Bool, dM t u v * dM (t + 1) u v
      := by
      simp only [sum_bool, add_mul, mul_add, hpair_mul, ↓reduceIte, Bool.false_eq_true,
        Bool.true_eq_false, add_zero, zero_add, two_smul]; abel
    rw [hs, smul_smul]; congr 1; push_cast; norm_num
  have he_comm : ∀ a ∈ dQ step t, dEj t * a = a * dEj t := fun a ha => by
    simp only [dEj, smul_mul_assoc, mul_smul_comm, sum_mul, mul_sum]
    exact congr_arg _ (usm fun u => usm fun v => by
      rw [mul_assoc, ha _ (Or.inr (Or.inr ⟨t + 1, u, v, by omega, rfl⟩)), ← mul_assoc,
        ha _ (Or.inr (Or.inr ⟨t, u, v, le_rfl, rfl⟩)), mul_assoc])
  have he_cov : ∀ x ∈ dQ step (t + 1), dEj t * x * dEj t = dE t x * dEj t := fun x hx => by
    have hx1 : ∀ u v, dM (t + 1) u v * x = x * dM (t + 1) u v := fun u v =>
      hx _ (Or.inr (Or.inr ⟨t + 1, u, v, le_rfl, rfl⟩))
    simp only [dEj, dE, sum_prod_type, dM_star, smul_mul_assoc, mul_smul_comm, smul_smul]
    refine congr_arg _ ?_
    have htL : ∀ u₁ v₁ u₂ v₂ : Bool, dM t u₁ v₁ * dM (t + 1) u₁ v₁ * x * (dM t u₂ v₂ * dM (t + 1) u₂
      v₂) = if v₁ = u₂ then (dM t u₁ v₁ * x * dM t v₁ v₂) * dM (t + 1) u₁ v₂ else 0 := fun u₁ v₁ u₂
      v₂ => by
        calc _ = dM t u₁ v₁ * x * dM t u₂ v₂ * (dM (t + 1) u₁ v₁ * dM (t + 1) u₂ v₂) := by
              rw [mul_assoc (dM t u₁ v₁), hx1, ← mul_assoc (dM t u₁ v₁), mul_assoc (dM t u₁ v₁ * x),
                ← mul_assoc (dM (t + 1) u₁ v₁), dM_comm_ne hne.symm]; simp only [mul_assoc]
          _ = _ := by rw [dM_mul_same]; split_ifs with h <;> simp [h]
    have htR : ∀ u v u₁ u₂ : Bool, (dM t v u * x * dM t u v) * (dM t u₁ u₂ * dM (t + 1) u₁ u₂) = if
      v = u₁ then (dM t u₁ u * x * dM t u u₂) * dM (t + 1) u₁ u₂ else 0 := fun u v u₁ u₂ => by
        rw [← mul_assoc, mul_assoc (dM t v u * x), dM_mul_same]; split_ifs with h <;> simp [h]
    simp only [sum_bool, add_mul, mul_add, htL, htR, ↓reduceIte, Bool.false_eq_true,
      Bool.true_eq_false, add_zero, zero_add]; abel
  have hmark : ∀ x ∈ dQ step (t + 1), dTr (x * dEj t) = ((4⁻¹ : ℝ) : ℂ) * dTr x := fun x hx => by
      have hE1 := dE_condExp step (t + 1)
      rw [← hE1.2 _ ((dQ step (t + 2)).mul_mem (dQ_mono step (Nat.le_succ _) hx) he_mem),
        condExp_mul_left hE1.1 hx he_mem, dStep_E1e t, mul_smul_comm, mul_one,
        ((dGNS step).2 (t + 1)).2.2.1 _ _ hx]
  have he_sep : ∀ a ∈ dQ step t, a * dEj t = 0 → a = 0 := fun a ha h0 => by
    have hm := hmark _ (dQ_mono step (t.le_succ) ((dQ step t).mul_mem (vna_star ha) ha))
    rw [mul_assoc, h0, mul_zero, show dTr (Rot := Rot) 0 = 0 by simp [dTr]] at hm
    exact ((dGNS step).2 t).2.2.2.2.1 a ha ((mul_eq_zero.mp hm.symm).resolve_left (by norm_num))
  have hbasis := dLam_isBasis step t
  have hgen := basicConstruction_gen_of_pull (dQ_mono step (Nat.le_succ _)) he_mem hbasis fun z hz
    => ⟨(4 : ℂ) • dE (t + 1) (z * dEj t), (dQ step (t + 1)).smul_mem ((dE_condExp step (t +
    1)).1.2.1 _ ((dQ step (t + 2)).mul_mem hz he_mem)) _, dStep_pull t z⟩
  exact ⟨⟨(dE_condExp step t).1, dQ_mono step (Nat.le_succ _), he_mem, he_star, he_sq, he_comm,
    he_cov, he_sep, hgen⟩, hmark, hbasis⟩
private lemma dQ_comm_vanish (step θ : Rot) {T : DOp Rot} (hR : T ∈ dMInf step) (hL : ∀ n : ℕ, dL0
  (orbGen n (dihTh θ)) (T dOmega) + dL0 (orbGen n (dihTh θ * dihA)) (T dOmega) = dR0 step (orbGen n
  1) (T dOmega) + dR0 step (orbGen n dihA) (T dOmega)) : (∀ (w : DGamma Rot) (p : ℕ →₀ Fin 4), w ≠ 1
  → (T dOmega) (w, p) = 0) ∧ (∀ p : ℕ →₀ Fin 4, dqOf step p ≠ θ → (T dOmega) (1, p) = 0) := by
  have _ := hR
  have hw0 : ∀ (w : DGamma Rot) (p : ℕ →₀ Fin 4), w ≠ 1 → (T dOmega) (w, p) = 0 := fun w p hw => by
    let f : DGamma Rot → ℂ := fun u => (T dOmega) (u, p); set r := dqOf step p
    obtain ⟨N0, hi1, hi2⟩ := orb_fresh_inj hw; let z : Fin 3 → ℕ → DGamma Rot
      | 0, k => (orbGen (N0 + k) (dihTh θ))⁻¹ * w * orbGen (N0 + k) (dihTh r)
      | 1, k => (orbGen (N0 + k) (dihTh θ * dihA))⁻¹ * w * orbGen (N0 + k) (dihTh r)
      | 2, k => w * orbGen (N0 + k) (dihTh r) * (orbGen (N0 + k) (dihTh r * dihA))⁻¹
    have hf : Summable fun u => ‖T dOmega (u, p)‖ ^ 2 :=
      (l2_summable_sq (T dOmega)).comp_injective fun _ _ h => congr_arg Prod.fst h
    refine sq_summable_zero_of_inj_sum hf z (fun i => by
        fin_cases i
        exacts [hi1 _ _, hi1 _ _, hi2 _ _ fun h => Bool.noConfusion
          (congr_arg Prod.snd (mul_left_cancel (a := dihTh r) (by simpa using h)))]) fun k => ?_
    have hc := congr_arg (fun ξ : L2 (DIdx Rot) => ξ (w * orbGen (N0 + k) (dihTh r), p)) (hL (N0 +
      k))
    simp only [l2_add, dL0, dR0, permOp_coeff, one_mul] at hc
    change f ((orbGen (N0 + k) (dihTh θ))⁻¹ * (w * orbGen (N0 + k) (dihTh r))) + f ((orbGen (N0 + k)
      (dihTh θ * dihA))⁻¹ * (w * orbGen (N0 + k) (dihTh r))) = f (w * orbGen (N0 + k) (dihTh r) *
      orbAct (dihTh r) (orbGen (N0 + k) 1)⁻¹) + f (w * orbGen (N0 + k) (dihTh r) * orbAct (dihTh r)
      (orbGen (N0 + k) dihA)⁻¹) at hc
    simp only [← mul_assoc, map_inv, orbAct_orbGen, mul_one, mul_inv_cancel_right] at hc
    rw [Fin.sum_univ_three, show (T dOmega) (w, p) = f (z 0 k) + f (z 1 k) - f (z 2 k) by
      dsimp only [z]; linear_combination -hc]
    exact (norm_sub_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
  refine ⟨hw0, fun p hp => ?_⟩
  have hc := congr_arg (fun ξ : L2 (DIdx Rot) => ξ (orbGen 0 (dihTh θ), p)) (hL 0)
  simp only [l2_add, dL0, dR0, permOp_coeff, one_mul] at hc
  change (T dOmega) ((orbGen 0 (dihTh θ))⁻¹ * orbGen 0 (dihTh θ), p) + (T dOmega) ((orbGen 0 (dihTh
    θ * dihA))⁻¹ * orbGen 0 (dihTh θ), p) = (T dOmega) (orbGen 0 (dihTh θ) * orbAct (dihTh (dqOf
    step p)) (orbGen 0 1)⁻¹, p) + (T dOmega) (orbGen 0 (dihTh θ) * orbAct (dihTh (dqOf step p))
    (orbGen 0 dihA)⁻¹, p) at hc
  simp only [inv_mul_cancel, map_inv, orbAct_orbGen, mul_one] at hc
  have hfalse : ∀ g₁ g₂ : Dih Rot, g₁.2 ≠ g₂.2 → (T dOmega) (orbGen 0 g₁ * (orbGen 0 g₂)⁻¹, p) = 0
    := fun g₁ g₂ h => hw0 _ p fun e => h (congr_arg (fun x : ℕ × Dih Rot => x.2.2) (orbGen_inj
    (mul_inv_eq_one.mp e)))
  have h1 : (T dOmega) ((orbGen 0 (dihTh θ * dihA))⁻¹ * orbGen 0 (dihTh θ), p) = 0 := hw0 _ p fun e
    => Bool.noConfusion (congr_arg (fun x : ℕ × Dih Rot => x.2.2) (orbGen_inj (inv_mul_eq_one.mp
    e)))
  have h2 : (T dOmega) (orbGen 0 (dihTh θ) * (orbGen 0 (dihTh (dqOf step p)))⁻¹, p) = 0 := hw0 _ p
    fun e => hp (congr_arg (fun x : ℕ × Dih Rot => x.2.1) (orbGen_inj (mul_inv_eq_one.mp e))).symm
  rw [h1, h2, hfalse _ _ Bool.false_ne_true, add_zero, add_zero] at hc; exact hc
private lemma dSym_act (step : Rot) {z : DOp Rot} (hz0 : z ∈ (dQ step 0).commutant) (hzR : ∀ w, z *
  dR0 step w = dR0 step w * z) (n : ℕ) : dL0 (orbGen n (dihTh 0)) (z dOmega) + dL0 (orbGen n (dihTh
  0 * dihA)) (z dOmega) = dR0 step (orbGen n 1) (z dOmega) + dR0 step (orbGen n dihA) (z dOmega) :=
  by
  have hm : dL0 (orbGen n 1) + dL0 (orbGen n dihA) ∈ dQ step 0 := by
    simpa only [dSymL, show dchi (orbGen n (1 : Dih Rot)) = 1 from mul_one 1, one_smul,
      orbAct_orbGen, mul_one] using dSymL_mem step (orbGen n (1 : Dih Rot))
  have hc := (congr_arg (· dOmega) (mem_commutant_iff.mp hz0 _ hm)).symm
  have h0 : dL0 (Rot := Rot) (orbGen n 1) dOmega + dL0 (orbGen n dihA) dOmega = dR0 step (orbGen n
    1) dOmega + dR0 step (orbGen n dihA) dOmega := by
    simp [dOmega, dL0, dR0, permOp_l2e, dqOf_zero, dihTh_zero, orbAct_one]
  rw [dihTh_zero, one_mul]
  exact hc.trans (by rw [cmul, add_apply, h0, map_add, ← cmul z, hzR, ← cmul z, hzR]; rfl)
private lemma qbZ_coeff (c : Fin 4 → ℂ) : ((∑ s, (qbLM false false 2 s - qbLM true true 2 s) * c s)
  = (∑ s, (qbRM false false 2 s - qbRM true true 2 s) * c s) → c 2 = 0) ∧ ((∑ s, (qbLM false false 3
  s - qbLM true true 3 s) * c s) = (∑ s, (qbRM false false 3 s - qbRM true true 3 s) * c s) → c 3 =
  0) ∧ ((∑ s, (qbLM false true 2 s + qbLM true false 2 s) * c s) = (∑ s, (qbRM false true 2 s + qbRM
  true false 2 s) * c s) → c 1 = 0) := by
  have ev : ∀ u v r s, qbLM u v r s = 2⁻¹ * ∑ b, qbMat r u b * qbMat s v b := fun u v r s => by
    cases u <;> simp only [qbLM, qbIP, qbMat_real, sum_bool, ↓reduceIte, Bool.false_eq_true,
      Bool.true_eq_false, mul_zero, add_zero, zero_add]
  have er : ∀ u v r s, qbRM u v r s = 2⁻¹ * ∑ a, qbMat r a v * qbMat s a u := fun u v r s => by
    cases v <;> simp only [qbRM, qbIP, qbMat_real, sum_bool, ↓reduceIte, Bool.false_eq_true,
      Bool.true_eq_false, mul_zero, add_zero, zero_add]
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩ <;>
    simp only [Fin.sum_univ_four, Fin.isValue, ev, er, sum_bool, qbMat, Bool.false_eq_true,
      Bool.true_eq_false, Bool.not_false, Bool.not_true, Bool.and_self, Bool.and_false,
      Bool.false_and, ↓reduceIte, mul_zero, zero_mul, mul_one, mul_neg, add_zero,
      zero_add, csqrt2_sq] at h
  · linear_combination h / 2
  · linear_combination -h / 2
  · exact (mul_eq_zero.mp (show (sqrt 2 : ℂ) * c 1 = 0 by
      linear_combination -h)).resolve_left csqrt2_ne
private lemma dQ_comm_qubit_zero (step : Rot) (j : ℕ) {T : DOp Rot} (hT : T ∈ dMInf step) (hcomm : ∀
  i : Fin 4, T * dLam step j i = dLam step j i * T) (p : ℕ →₀ Fin 4) (hpj : p j ≠ 0) : (T dOmega)
  (1, p) = 0 := by
  let MZ : DOp Rot := dM j false false - dM j true true
  let RZ : DOp Rot := dRQ j false false - dRQ j true true
  let MX : DOp Rot := dM j false true + dM j true false
  let RX : DOp Rot := dRQ j false true + dRQ j true false
  have hZ : ∀ r : Fin 4, (MZ (T dOmega)) (1, update p j r) = (RZ (T dOmega)) (1, update p j r) :=
    fun r => by
    have h1 := congr_arg (fun S => (dL0 dg0⁻¹ (S dOmega)) (1, update p j r)) (hcomm 1)
    have hLR : dLam step j 1 dOmega = dR0 step dg0 (RZ dOmega) := by
      change dL0 dg0 (MZ dOmega) = dR0 step dg0 (RZ dOmega); have hmz : MZ dOmega = RZ dOmega := by
        simp only [MZ, RZ, sub_apply, dOmega, dM_l2e, dRQ_l2e, Finsupp.coe_zero,
          Pi.zero_apply, qbLM_RM_zero]
      rw [hmz]; simp only [RZ, sub_apply, dOmega, dRQ_l2e, map_sub, map_sum, map_smul,
        dL0, dR0, permOp_l2e, one_smul, orbAct_dg0]
      have h0 : ∀ (a : Bool) (r : Fin 4), qbRM a a r 0 • l2e ((dg0 : DGamma Rot) * 1, update (0 : ℕ
        →₀ Fin 4) j r) = qbRM a a r 0 • l2e (1 * (dg0 : DGamma Rot), update 0 j r) := fun _ _ => by
        rw [mul_one, one_mul]
      exact congr_arg₂ (· - ·) (usm fun r => h0 _ r) (usm fun r => h0 _ r)
    have hR : T (dR0 step dg0 (RZ dOmega)) = dR0 step dg0 (RZ (T dOmega)) := by
      change (T * (dR0 step dg0 * RZ)) dOmega = _; dsimp only [RZ]
      rw [← mul_assoc, ← hT _ (Or.inl ⟨dg0, rfl⟩), mul_assoc, mul_sub, ← hT _ (Or.inr ⟨j, false,
        false, rfl⟩), ← hT _ (Or.inr ⟨j, true, true, rfl⟩), ← sub_mul]; rfl
    have hl : (dL0 dg0⁻¹ ((T * dLam step j 1) dOmega)) (1, update p j r) = (RZ (T dOmega)) (1,
      update p j r) := by
      change (dL0 dg0⁻¹ (T (dLam step j 1 dOmega))) _ = _
      have hg1 : ∀ (ξ : L2 (DIdx Rot)) (q : ℕ →₀ Fin 4), (dL0 dg0⁻¹ (dR0 step dg0 ξ)) (1, q) = ξ (1,
        q) := fun ξ q => by
        dsimp only [dL0, dR0]; simp only [permOp_coeff, one_mul]
        exact congr_arg (fun g => ξ (g, q)) (by change (dg0 (Rot := Rot))⁻¹⁻¹ * (1 * orbAct (dihTh
          (dqOf step q)) (dg0 (Rot := Rot))⁻¹) = 1; rw [inv_inv, map_inv, orbAct_dg0, one_mul,
          mul_inv_cancel])
      rw [hLR, hR, hg1]
    have hr : (dL0 dg0⁻¹ ((dLam step j 1 * T) dOmega)) (1, update p j r) = (MZ (T dOmega)) (1,
      update p j r) := by
      have hd : dL0 (Rot := Rot) dg0⁻¹ * dL0 dg0 = 1 := by
        rw [← dL0_star]; exact l2_op_ext fun ⟨x, q⟩ => by rw [dL0_star]; simp [dL0, permOp_l2e]
      change ((dL0 dg0⁻¹ * dL0 dg0 : L2 (DIdx Rot) →L[ℂ] L2 (DIdx Rot)) (MZ (T dOmega))) _ = _
      rw [hd]; rfl
    rw [hl, hr] at h1; exact h1.symm
  have hX : (MX (T dOmega)) (1, update p j 2) = (RX (T dOmega)) (1, update p j 2) := by
    have h1 := congr_arg (fun S => (S dOmega) (1, update p j 2)) (hcomm 2)
    have hLR : dLam step j 2 dOmega = RX dOmega := by
      have h1k : ∀ a : Bool, dK step j a (!a) dOmega = dRQ j a (!a) dOmega := fun a => by
        change dLTh _ (dM j a (!a) dOmega) = dRQ j a (!a) dOmega
        rw [dOmega, dM_l2e, dRQ_l2e, map_sum]; refine usm fun r => ?_
        simp only [Finsupp.coe_zero, Pi.zero_apply, qbLM_RM_zero, map_smul, dLTh, permOp_l2e,
          one_smul, fmapEquiv]
        exact congr_arg _ (congr_arg l2e (Prod.ext (by change orbAct _ 1 = 1; exact map_one _) rfl))
      change ((dK step j false true + dK step j true false : L2 (DIdx Rot) →L[ℂ] _) dOmega) =
        ((dRQ j false true + dRQ j true false : L2 (DIdx Rot) →L[ℂ] _) dOmega)
      have hF := h1k false; have hT' := h1k true
      simp only [Bool.not_false, Bool.not_true] at hF hT'
      rw [add_apply, add_apply, hF, hT']
    have hR : T (RX dOmega) = RX (T dOmega) := by
      change (T * RX) dOmega = _; dsimp only [RX]
      rw [mul_add, ← hT _ (Or.inr ⟨j, false, true, rfl⟩),
        ← hT _ (Or.inr ⟨j, true, false, rfl⟩), ← add_mul]; rfl
    have hL1 : ∀ (r0 : Rot) (ξ : L2 (DIdx Rot)) q, (dLTh r0 ξ) (1, q) = ξ (1, q) := fun r0 ξ q => by
        simp only [dLTh, permOp_coeff, one_mul, fmapEquiv]
        change ξ (fmap (orbPerm (dihTh r0)).symm 1, q) = ξ (1, q); rw [map_one]
    change (T (dLam step j 2 dOmega)) _ = (dLam step j 2 (T dOmega)) _ at h1; rw [hLR, hR] at h1
    have hL2 : (dLam step j 2 (T dOmega)) (1, update p j 2) = (MX (T dOmega)) (1, update p j 2) :=
      by
      dsimp only [dLam, dK, MX]; simp only [add_apply, l2_add]
      rw [cmul, cmul, hL1, hL1]
    rw [hL2] at h1; exact h1.symm
  have hsp : ∀ r, (dSplit1 (Rot := Rot) j (1, update p j r)).2 = r :=
    fun _ => by simp [dSplit1, finsuppSplitAt]
  have hsy : ∀ r s, (dSplit1 (Rot := Rot) j).symm ((dSplit1 j (1, update p j r)).1, s) = (1, update
    p j s) := fun _ _ => Prod.ext rfl (by ext m; by_cases hm : m = j <;> simp [dSplit1,
    finsuppSplitAt, update_apply, hm])
  have hzc := qbZ_coeff fun s => (T dOmega) (1, update p j s)
  conv_lhs => rw [← show update p j (p j) = p by ext m; by_cases hm : m = j <;> simp [hm]]
  rcases h : p j with ⟨_ | _ | _ | _ | _, _⟩
  · exact (hpj h).elim
  · exact hzc.2.2 (by simpa only [MX, RX, add_apply, l2_add, dM, dRQ,
      fiberOp_coeff, hsp, hsy, ← sum_add_distrib, add_mul] using hX)
  · exact hzc.1 (by simpa only [MZ, RZ, sub_apply, l2_sub, dM, dRQ,
      fiberOp_coeff, hsp, hsy, ← sum_sub_distrib, sub_mul] using hZ 2)
  · exact hzc.2.1 (by simpa only [MZ, RZ, sub_apply, l2_sub, dM, dRQ,
      fiberOp_coeff, hsp, hsy, ← sum_sub_distrib, sub_mul] using hZ 3)
  · omega
private lemma dQ_isII1Factor (step : Rot) (t : ℕ) : IsII1Factor (dQ step t) := by
  refine gns_isII1Factor (dQ step t) dOmega ⟨dTr, (dGNS step).2 t⟩
    (fun T hT => (dGNS step).1 T (dQ_le_MInf step t hT)) ?_ ?_
  · intro T hT hT'
    have hvan := dQ_comm_vanish step 0 (dQ_le_MInf step t hT) (dSym_act step (vna_le_commutant
      (dQ_mono step (t.zero_le)) hT') fun w => (hT _ (Or.inl (Or.inl ⟨w, rfl⟩))).symm)
    refine ⟨(T dOmega) (1, 0), l2_ext (fun ⟨w, p⟩ => ?_)⟩
    rw [l2_smul]; by_cases hw : w = 1
    · subst hw; by_cases hp : p = 0
      · subst hp; rw [dOmega, l2e_self, mul_one]
      · have ⟨j, hj⟩ : ∃ j, p j ≠ 0 := by
          by_contra hall; exact hp (Finsupp.ext fun j => not_not.mp fun h => hall ⟨j, h⟩)
        have hz : (T dOmega) (1, p) = 0 := if hjt : t ≤ j then dQ_vec_support step (dQ_le_MInf step
          t hT) j (fun u v => hT _ (Or.inr (Or.inr ⟨j, u, v, hjt, rfl⟩))) 1 p hj else
          dQ_comm_qubit_zero step j (dQ_le_MInf step t hT) (fun i => (mem_commutant_iff.mp hT') _
          (dQ_mono step (by omega) (dLam_mem step j i))) p hj
        rw [hz, dOmega, l2e_eq_zero (show ((1, p) : DIdx Rot) ≠ (1, 0) from fun e =>
          hp (congr_arg Prod.snd e)), mul_zero]
    · rw [hvan.1 w p hw, dOmega, l2e_eq_zero (show ((w, p) : DIdx Rot) ≠ (1, 0) from fun e =>
        hw (congr_arg Prod.fst e)), mul_zero]
  · have hbv : ∀ n, dSymL (orbGen n (1 : Dih Rot)) dOmega = l2e (orbGen n 1, 0) + l2e (orbGen n
      dihA, 0) := fun n => by
      have hc : dchi (orbGen n (1 : Dih Rot)) = 1 := by exact mul_one 1
      simp [dSymL, dOmega, hc, dL0, permOp_l2e, orbAct_orbGen, mul_one]
    refine ⟨fun n => dSymL (orbGen n (1 : Dih Rot)),
      fun n => ⟨dQ_mono step (t.zero_le) (dSymL_mem step _), ?_⟩, fun m n hmn => ?_⟩
    · rw [hbv n]; intro h0; have hc := congr_arg (fun ξ : L2 (DIdx Rot) => ξ (orbGen n 1, 0)) h0
      have hne : ((orbGen n (1 : Dih Rot), (0 : ℕ →₀ Fin 4)) : DIdx Rot) ≠ (orbGen n dihA, 0) := fun
        he => by
        exact Bool.noConfusion (congr_arg (fun x : ℕ × Dih Rot => x.2.2)
          (orbGen_inj (congr_arg Prod.fst he)))
      rw [l2_add, l2e_self, l2e_eq_zero hne, l2_zero, add_zero] at hc; exact one_ne_zero hc
    · rw [hbv m, hbv n]
      have hne : ∀ g₁ g₂ : Dih Rot, ((orbGen m g₁, (0 : ℕ →₀ Fin 4)) : DIdx Rot) ≠ (orbGen n g₂, 0)
        := fun g₁ g₂ he => by
        exact hmn (congr_arg Prod.fst (orbGen_inj (congr_arg Prod.fst he)))
      simp only [inner_add_left, inner_add_right]; simp_rw [l2_inner_l2e]
      simp [fun g₁ g₂ => l2e_eq_zero (hne g₁ g₂)]
private def dChg {Rot : Type} [AddCommGroup Rot] (step : Rot) (n : ℕ) (e : Fin n → Bool) : Rot :=
  ∑ m : Fin n, (sgnPow (m.1 + 1) * bval (e m)) • step
private def dChgZ (n : ℕ) (e : Fin n → Bool) : ℤ := ∑ m : Fin n, sgnPow (m.1 + 1) * bval (e m)
private def dSubChgZ (k : ℕ) (g : Fin k → Bool) : ℤ := ∑ j : Fin k, sgnPow (j.1 + 2) * bval (g j)
private lemma dChg_eq_zsmul {Rot : Type} [AddCommGroup Rot] (step : Rot) (n : ℕ) (e : Fin n → Bool)
  : dChg step n e = dChgZ n e • step := by
  simp [dChg, dChgZ, sum_smul]
private def dCons {k : ℕ} (c : Bool) (g : Fin k → Bool) : Fin (k + 1) → Bool := Fin.cases c g
private def dBar {n : ℕ} (e : Fin n → Bool) : Fin n → Bool := fun m => !(e m)
private lemma dChgZ_cons {k : ℕ} (c : Bool) (g : Fin k → Bool) : dChgZ (k + 1) (dCons c g) = bval c
  + dSubChgZ k g := by
  simp only [dChgZ, Fin.sum_univ_succ, dCons, Fin.cases_zero, Fin.cases_succ, Fin.val_zero,
    Fin.val_succ, dSubChgZ]
  change (1 : ℤ) * bval c + _ = _; rw [one_mul]
private lemma dChgZ_bar (n : ℕ) (e : Fin n → Bool) : dChgZ n (dBar e) = (∑ m : Fin n, sgnPow (m.1 +
  1)) - dChgZ n e := by
  have hb : ∀ u : Bool, bval (!u) = 1 - bval u := fun u => by cases u <;> rfl
  simp only [dChgZ, dBar, hb, mul_sub, mul_one, sum_sub_distrib]
private lemma dSubChgZ_bounds (k : ℕ) (g : Fin k → Bool) : -(((k + 1) / 2 : ℕ) : ℤ) ≤ dSubChgZ k g ∧
  dSubChgZ k g ≤ ((k / 2 : ℕ) : ℤ) := by
  induction k with
  | zero => simp [dSubChgZ]
  | succ k ih =>
    rcases ih (fun j => g j.castSucc) with ⟨hlo, hhi⟩
    simp only [dSubChgZ, Fin.sum_univ_castSucc, Fin.val_castSucc, Fin.val_last]
    set sm : ℤ := dSubChgZ k fun j => g j.castSucc
    change -(((k + 2) / 2 : ℕ) : ℤ) ≤ sm + sgnPow (k + 2) * bval (g (Fin.last k)) ∧
      sm + sgnPow (k + 2) * bval (g (Fin.last k)) ≤ (((k + 1) / 2 : ℕ) : ℤ)
    by_cases hk : k % 2 = 0
    · rw [show sgnPow (k + 2) = -1 from if_pos (by omega)]
      cases g (Fin.last k) <;> (dsimp only [bval]; omega)
    · rw [show sgnPow (k + 2) = 1 from if_neg (by omega)]
      cases g (Fin.last k) <;> (dsimp only [bval]; omega)
private lemma dSubChgZ_surj (k : ℕ) (z : ℤ) (hlo : -(((k + 1) / 2 : ℕ) : ℤ) ≤ z) (hhi : z ≤ ((k / 2
  : ℕ) : ℤ)) : ∃ g : Fin k → Bool, dSubChgZ k g = z := by
  induction k generalizing z with
  | zero => exact ⟨Fin.elim0, by simp [dSubChgZ] at hlo hhi ⊢; omega⟩
  | succ k ih =>
    have hsn : ∀ (g' : Fin k → Bool) (b : Bool), dSubChgZ (k + 1) (Fin.snoc g' b) = dSubChgZ k g' +
      sgnPow (k + 2) * bval b :=
      fun g' b => by simp [dSubChgZ, Fin.sum_univ_castSucc]
    by_cases hk : k % 2 = 0
    · have hs : sgnPow (k + 2) = -1 := if_pos (by omega)
      by_cases hm : z = -(((k + 2) / 2 : ℕ) : ℤ)
      · rcases ih (z + 1) (by omega) (by omega) with ⟨g', hg'⟩
        exact ⟨Fin.snoc g' true, by rw [hsn, hg', hs]; simp [bval]⟩
      · rcases ih z (by omega) (by omega) with ⟨g', hg'⟩
        exact ⟨Fin.snoc g' false, by rw [hsn, hg', hs]; simp [bval]⟩
    · have hs : sgnPow (k + 2) = 1 := if_neg (by omega)
      by_cases hm : z = (((k + 1) / 2 : ℕ) : ℤ)
      · rcases ih (z - 1) (by omega) (by omega) with ⟨g', hg'⟩
        exact ⟨Fin.snoc g' true, by rw [hsn, hg', hs]; simp [bval]⟩
      · rcases ih z (by omega) (by omega) with ⟨g', hg'⟩
        exact ⟨Fin.snoc g' false, by rw [hsn, hg', hs]; simp [bval]⟩
private def dGMax (k : ℕ) : Fin k → Bool := fun j => j.1 % 2 == 1
private lemma dSubChgZ_eq_max_iff (k : ℕ) (g : Fin k → Bool) : dSubChgZ k g = ((k / 2 : ℕ) : ℤ) ↔ g
  = dGMax k := by
  have htm : ∀ j : Fin k, sgnPow (j.1 + 2) * bval (g j) ≤ sgnPow (j.1 + 2) * bval (dGMax k j) ∧
    (sgnPow (j.1 + 2) * bval (g j) = sgnPow (j.1 + 2) * bval (dGMax k j) ↔ g j = dGMax k j) := fun j
    => by
      by_cases hj : j.1 % 2 = 0
      · have hs : sgnPow (j.1 + 2) = -1 := by simp [sgnPow, show (j.1 + 2) % 2 = 0 by omega]
        have hd : dGMax k j = false := by simp [dGMax, show j.1 % 2 ≠ 1 by omega]
        rw [hs, hd]; cases g j <;> simp [bval]
      · have hs : sgnPow (j.1 + 2) = 1 := if_neg (by omega)
        have hd : dGMax k j = true := by simp [dGMax, show j.1 % 2 = 1 by omega]
        rw [hs, hd]; cases g j <;> simp [bval]
  have hmax : ∀ n, dSubChgZ n (dGMax n) = ((n / 2 : ℕ) : ℤ) := fun n => by
    induction n with
    | zero => simp [dSubChgZ]
    | succ n ih =>
      simp only [dSubChgZ, Fin.sum_univ_castSucc, Fin.val_castSucc, Fin.val_last]
      change dSubChgZ n (dGMax n) + sgnPow (n + 2) * bval (n % 2 == 1) = _; rw [ih]
      by_cases hn : n % 2 = 0
      · rw [show sgnPow (n + 2) = -1 from if_pos (by omega), show (n % 2 == 1) = false by simp [show
          n % 2 ≠ 1 by omega], show (n + 1) / 2 = n / 2 by omega]; simp [bval]
      · rw [show sgnPow (n + 2) = 1 from if_neg (by omega), show (n % 2 == 1) = true by simp [show n
          % 2 = 1 by omega], show (n + 1) / 2 = n / 2 + 1 by omega]; simp [bval]
  rw [← hmax k]; refine ⟨fun heq => funext fun j => (htm j).2.mp ?_, fun heq => by rw [heq]⟩
  have hsub : ∑ i : Fin k, (sgnPow (i.1 + 2) * bval (dGMax k i) - sgnPow (i.1 + 2) * bval (g i)) = 0
    := by
    rw [sum_sub_distrib]; dsimp only [dSubChgZ] at heq; omega
  have hj0 := (sum_eq_zero_iff_of_nonneg fun i _ => sub_nonneg.mpr (htm i).1).mp hsub j (mem_univ j)
  omega
private noncomputable def dMU : (n : ℕ) → (Fin n → Bool) → (Fin n → Bool) → DOp Rot
  | 0, _, _ => 1
  | n + 1, e, f =>
      dMU n (fun m => e m.castSucc) (fun m => f m.castSucc) *
        dM (n + 1) (e (Fin.last n)) (f (Fin.last n))
omit [AddCommGroup Rot] in
private lemma dMatU_comm_gt (n : ℕ) (e f : Fin n → Bool) {j : ℕ} (hj : n + 1 ≤ j) (u v : Bool) : dM
  (Rot := Rot) j u v * dMU n e f = dMU n e f * dM j u v := by
  induction n with
  | zero => simp [dMU]
  | succ n ih =>
    dsimp only [dMU]
    rw [← mul_assoc, ih _ _ (by omega), mul_assoc, dM_comm_ne (by omega), ← mul_assoc]
omit [AddCommGroup Rot] in
private lemma dMatU_comm_zero (n : ℕ) (e f : Fin n → Bool) (u v : Bool) : dM (Rot := Rot) 0 u v *
  dMU n e f = dMU n e f * dM 0 u v := by
  induction n with
  | zero => simp [dMU]
  | succ n ih =>
    dsimp only [dMU]; rw [← mul_assoc, ih, mul_assoc, dM_comm_ne (by omega), ← mul_assoc]
omit [AddCommGroup Rot] in
private lemma dMatU_star (n : ℕ) (e f : Fin n → Bool) : star (dMU (Rot := Rot) n e f) = dMU n f
  e := by
  induction n with
  | zero => simp [dMU]
  | succ n ih => dsimp only [dMU]; rw [star_mul, dM_star, ih, dMatU_comm_gt n _ _ le_rfl]
omit [AddCommGroup Rot] in
private lemma dMatU_mul (n : ℕ) (e₁ f₁ e₂ f₂ : Fin n → Bool) : dMU (Rot := Rot) n e₁ f₁ * dMU n
  e₂ f₂ = if f₁ = e₂ then dMU n e₁ f₂ else 0 := by
  induction n with
  | zero => simp [dMU, Subsingleton.elim f₁ e₂]
  | succ n ih =>
    dsimp only [dMU]
    calc _ = (dMU (Rot := Rot) n (fun m => e₁ m.castSucc) (fun m => f₁ m.castSucc) *
            dMU n (fun m => e₂ m.castSucc) (fun m => f₂ m.castSucc)) *
          (dM (n + 1) (e₁ (Fin.last n)) (f₁ (Fin.last n)) *
            dM (n + 1) (e₂ (Fin.last n)) (f₂ (Fin.last n))) := by
          rw [mul_assoc (dMU n _ _), ← mul_assoc (dM (n + 1) _ _),
            dMatU_comm_gt n _ _ le_rfl]; simp only [mul_assoc]
      _ = _ := by
          rw [ih, dM_mul_same]
          have hiff : f₁ = e₂ ↔ ((fun m : Fin n => f₁ m.castSucc) = fun m => e₂ m.castSucc) ∧ f₁
            (Fin.last n) = e₂ (Fin.last n) :=
            ⟨fun h => ⟨by rw [h], by rw [h]⟩, fun ⟨h1, h2⟩ => funext fun m =>
              Fin.lastCases h2 (fun i => congr_fun h1 i) m⟩
          by_cases h : f₁ = e₂
          · simp [h]
          · by_cases h1 : (fun m : Fin n => f₁ m.castSucc) = fun m => e₂ m.castSucc
            · simp [h, h1, show f₁ (Fin.last n) ≠ e₂ (Fin.last n) from
                fun h2 => h (hiff.mpr ⟨h1, h2⟩)]
            · simp [h, h1]
omit [AddCommGroup Rot] in
private lemma dMatU_sum_diag (n : ℕ) : ∑ e : Fin n → Bool, dMU (Rot := Rot) n e e = 1 := by
  induction n with
  | zero => simp [dMU]
  | succ n ih =>
    rw [← (Fin.snocEquiv fun _ : Fin (n + 1) => Bool).sum_comp, sum_prod_type]
    have hsn : ∀ (b : Bool) (g : Fin n → Bool), dMU (Rot := Rot) (n + 1) (Fin.snoc g b) (Fin.snoc
      g b) = dMU n g g * dM (n + 1) b b := fun b g => by
      simp only [dMU, Fin.snoc_castSucc, Fin.snoc_last]
    have hstep : ∀ b : Bool, (∑ g : Fin n → Bool, dMU (Rot := Rot) (n + 1) ((Fin.snocEquiv fun _
      => Bool) (b, g)) ((Fin.snocEquiv fun _ => Bool) (b, g))) = dM (Rot := Rot) (n + 1) b b := fun
      b => by
      change (∑ g : Fin n → Bool, dMU (n + 1) (Fin.snoc g b) (Fin.snoc g b)) = _
      simp only [hsn b, ← sum_mul, ih, one_mul]
    rw [sum_bool, hstep true, hstep false, add_comm, dM_id]
omit [AddCommGroup Rot] in
private lemma dMatU_dEj0_dMatU {k : ℕ} (u₁ v₁ u₂ v₂ : Bool) (g₁ h₁ g₂ h₂ : Fin k → Bool) : dMU
  (Rot := Rot) (k + 1) (dCons v₁ h₁) (dCons u₁ g₁) * dEj 0 * dMU (k + 1) (dCons u₂ g₂) (dCons v₂
  h₂) = if g₁ = g₂ then ((2⁻¹ : ℝ) : ℂ) • (dM 0 u₁ u₂ * dMU (k + 1) (dCons v₁ h₁) (dCons v₂ h₂))
  else 0 := by
  induction k with
  | zero =>
    rw [if_pos (Subsingleton.elim g₁ g₂)]
    change dM 1 v₁ u₁ * dEj 0 * dM 1 u₂ v₂ = ((2⁻¹ : ℝ) : ℂ) • (dM 0 u₁ u₂ * dM 1 v₁ v₂)
    simp only [dEj, mul_smul_comm, smul_mul_assoc, mul_sum, sum_mul]; refine congr_arg _ ?_
    have htm : ∀ a b : Bool, dM (Rot := Rot) 1 v₁ u₁ * (dM 0 a b * dM 1 a b) * dM 1 u₂ v₂ = if u₁ =
      a ∧ b = u₂ then dM 0 u₁ u₂ * dM 1 v₁ v₂ else 0 := fun a b => by
      rw [← mul_assoc, dM_comm_ne (by omega), mul_assoc (dM 0 a b), dM_mul_same]
      cases a <;> cases b <;> cases u₁ <;> cases u₂ <;> simp [mul_assoc, dM_mul_same]
    simp only [sum_bool, htm]; cases u₁ <;> cases u₂ <;> simp
  | succ k ih =>
    have hcd : ∀ (c : Bool) (f : Fin (k + 1) → Bool), (fun m : Fin (k + 1) => dCons c f m.castSucc)
      = dCons c (fun j : Fin k => f j.castSucc) ∧ dCons c f (Fin.last (k + 1)) = f (Fin.last k) :=
      fun _ _ =>
      ⟨funext fun m => by cases m using Fin.cases <;> rfl, rfl⟩
    have hec : ∀ a b : Bool, dM (Rot := Rot) (k + 2) a b * dEj 0 = dEj 0 * dM (k + 2) a b :=
      fun a b => by
        simp only [dEj, mul_smul_comm, smul_mul_assoc, mul_sum, sum_mul]
        exact congr_arg _ (usm fun _ => usm fun _ => by
          rw [← mul_assoc, dM_comm_ne (by omega), mul_assoc, dM_comm_ne (by omega), ← mul_assoc])
    change dMU (k + 1) _ _ * dM (k + 2) _ _ * dEj 0 * (dMU (k + 1) _ _ * dM (k + 2) _ _) = _
    simp only [(hcd _ _).1, (hcd _ _).2]
    set A := dMU (Rot := Rot) (k + 1) (dCons v₁ fun j => h₁ j.castSucc)
      (dCons u₁ fun j => g₁ j.castSucc)
    set B := dMU (Rot := Rot) (k + 1) (dCons u₂ fun j => g₂ j.castSucc)
      (dCons v₂ fun j => h₂ j.castSucc)
    rw [show A * dM (k + 2) (h₁ (Fin.last k)) (g₁ (Fin.last k)) * dEj 0 * (B * dM (k + 2) (g₂
      (Fin.last k)) (h₂ (Fin.last k))) = (A * dEj 0 * B) * (dM (k + 2) (h₁ (Fin.last k)) (g₁
      (Fin.last k)) * dM (k + 2) (g₂ (Fin.last k)) (h₂ (Fin.last k))) by
        have hcm : dM (Rot := Rot) (k + 2) (h₁ (Fin.last k)) (g₁ (Fin.last k)) * B = B * dM (k + 2)
          (h₁ (Fin.last k)) (g₁ (Fin.last k)) := dMatU_comm_gt (k + 1) _ _ le_rfl _ _
        rw [mul_assoc A, hec, ← mul_assoc A, mul_assoc (A * dEj 0),
          ← mul_assoc _ B, hcm]; simp only [mul_assoc],
      ih, dM_mul_same]
    have hiff : g₁ = g₂ ↔ ((fun j : Fin k => g₁ j.castSucc) = fun j => g₂ j.castSucc) ∧ g₁ (Fin.last
      k) = g₂ (Fin.last k) :=
      ⟨fun h => ⟨by rw [h], by rw [h]⟩, fun ⟨h1, h2⟩ => funext fun j =>
        Fin.lastCases h2 (fun i => congr_fun h1 i) j⟩
    by_cases hg : g₁ = g₂
    · rw [if_pos (hiff.mp hg).1, if_pos (hiff.mp hg).2, if_pos hg, smul_mul_assoc, mul_assoc]
      exact congr_arg _ (congr_arg _ (by change _ = dMU (k + 1) _ _ * dM (k + 2) _ _; simp only
        [(hcd _ _).1, (hcd _ _).2]))
    · by_cases h1 : (fun j : Fin k => g₁ j.castSucc) = fun j => g₂ j.castSucc
      · simp [hg, h1, show g₁ (Fin.last k) ≠ g₂ (Fin.last k) from fun h2 => hg (hiff.mpr ⟨h1, h2⟩)]
      · simp [hg, h1]
private lemma dMatU_dPhi_conj (n : ℕ) (e f : Fin n → Bool) : (dPhi : DOp Rot) * dMU n e f = dMU
  n (dBar e) (dBar f) * dPhi := by
  induction n with
  | zero => simp [dMU]
  | succ n ih => dsimp only [dMU]; rw [← mul_assoc, ih, mul_assoc, dPhi_dM_conj, ← mul_assoc]; rfl
private lemma dMatU_dR0_conj (step : Rot) (n : ℕ) (e f : Fin n → Bool) (w₁ : DGamma Rot) : dMU n e
  f * dR0 step w₁ = dR0 step (orbAct (dihTh (-(dChg step n f - dChg step n e))) w₁) * dMU n e f :=
  by
  induction n generalizing w₁ with
  | zero => simp [dMU, dChg, dihTh_zero, orbAct_one]
  | succ n ih =>
    dsimp only [dMU]
    rw [mul_assoc, dM_dR0_conj, ← mul_assoc, ih, ← orbAct_mul, ← dihTh_add, mul_assoc]
    refine congr_arg (· * _) (congr_arg (dR0 step) (congr_arg (fun r => orbAct (dihTh r) w₁) ?_))
    simp only [dChg, Fin.sum_univ_castSucc, Fin.val_castSucc, Fin.val_last, mul_sub, sub_smul]; abel
omit [AddCommGroup Rot] in
private lemma dMatU_dRQ_comm (n : ℕ) (e f : Fin n → Bool) (j : ℕ) (u v : Bool) : dRQ (Rot := Rot) j
  u v * dMU n e f = dMU n e f * dRQ j u v := by
  induction n with
  | zero => simp [dMU]
  | succ n ih =>
    dsimp only [dMU]; rw [← mul_assoc, ih, mul_assoc, ← dM_dRQ_comm, ← mul_assoc]
private lemma dMatU_mem_Ncomm (step : Rot) (n : ℕ) (e f : Fin n → Bool) : dMU n e f ∈ (dQ step
  1).commutant := by
  induction n with
  | zero => exact (dQ step 1).commutant.one_mem
  | succ n ih =>
    exact (dQ step 1).commutant.mul_mem (ih _ _)
      (subset_commutant_vnaOfComm (Or.inr (Or.inr ⟨n + 1, _, _, by omega, rfl⟩)))
private lemma dPair_mem_relComm (step : Rot) {n : ℕ} (e f : Fin n → Bool) (hchg : dChg step n e =
  dChg step n f) : dMU n e f + dMU n (dBar e) (dBar f) ∈ (dQ step 1).commutant ∧ dMU n e f +
  dMU n (dBar e) (dBar f) ∈ dQ step (n + 1) := by
  have hcb : dChg step n (dBar e) = dChg step n (dBar f) := by
    simp only [dChg_eq_zsmul, dChgZ_bar, sub_smul] at hchg ⊢; rw [hchg]
  have hdR0 : ∀ a b, dChg step n a = dChg step n b → ∀ w₁, dR0 step w₁ * dMU n a b = dMU n a b *
    dR0 step w₁ := fun a b hc w₁ => by
    simpa [hc, dihTh_zero, orbAct_one] using (dMatU_dR0_conj step n a b w₁).symm
  refine ⟨(dQ step 1).commutant.add_mem (dMatU_mem_Ncomm step n e f)
    (dMatU_mem_Ncomm step n _ _), ?_⟩
  rintro s ((⟨w₁, rfl⟩ | ⟨j, u, v, rfl⟩) | rfl | ⟨j, u, v, hj, rfl⟩)
  · rw [mul_add, add_mul, hdR0 e f hchg, hdR0 _ _ hcb]
  · rw [mul_add, add_mul, dMatU_dRQ_comm, dMatU_dRQ_comm]
  · have hbb : ∀ a : Fin n → Bool, dBar (dBar a) = a := fun _ => funext fun _ => Bool.not_not _
    rw [mul_add, add_mul, dMatU_dPhi_conj, dMatU_dPhi_conj, hbb, hbb, add_comm]
  · rw [mul_add, add_mul, dMatU_comm_gt n e f hj, dMatU_comm_gt n _ _ hj]
omit [AddCommGroup Rot] in
private lemma dTr_diag (a : Bool) : ∀ (n : ℕ) (e : Fin n → Bool), dTr (dM (Rot := Rot) 0 a a * dMU
  n e e) = (2⁻¹ : ℂ) ^ (n + 1) := by
  have htr_M : ∀ (j : ℕ) (X : DOp Rot) (u : Bool), (∀ b c, dM j b c * X = X * dM j b c) → (∀ b c,
    dRQ j b c * X = X * dRQ j b c) → dTr (X * dM j u u) = (2⁻¹ : ℂ) * dTr X := fun j X u hMX hRX =>
    by
    have hMR : ∀ b c : Bool, dM (Rot := Rot) j b c dOmega = dRQ j b c dOmega := fun b c => by
      simp only [dOmega, dM_l2e, dRQ_l2e, Finsupp.coe_zero, Pi.zero_apply, qbLM_RM_zero]
    have hRQ_m : dRQ (Rot := Rot) j (!u) u * dRQ j u (!u) = dRQ j u u := by
      simp only [dRQ, fiberOp_mul]; apply congr_arg; funext r s
      have h2 : ∀ t, qbRM (!u) u r t = star (qbIP (qbMat t) fun x y => if y = !u then qbMat r x u
        else 0) := fun t => (qbRM_star u (!u) r t).symm
      rw [show (∑ t, qbRM (!u) u r t * qbRM u (!u) t s) = _ by
        simp_rw [h2, qbRM]; exact qbMat_parseval _ _]
      cases u <;> simp [qbRM, qbIP, qbMat_conj]
    have hsym : dTr (X * dM j (!u) (!u)) = dTr (X * dM j u u) := by
      dsimp only [dTr]
      calc @inner ℂ (L2 (DIdx Rot)) _ dOmega (X (dM j (!u) (!u) dOmega))
          = @inner ℂ (L2 (DIdx Rot)) _ (dRQ j u (!u) dOmega) (X (dRQ j u (!u) dOmega)) := by
            change @inner ℂ _ _ dOmega ((X * dM (Rot := Rot) j (!u) (!u)) dOmega) = _
            rw [show dM (Rot := Rot) j (!u) (!u) = dM j (!u) u * dM j u (!u) by
              rw [dM_mul_same, if_pos rfl], ← mul_assoc, ← hMX (!u) u, mul_assoc]
            change @inner ℂ (L2 (DIdx Rot)) _ dOmega (dM j (!u) u (X (dM j u (!u) dOmega))) = _
            rw [← dM_star j u (!u), l2_adj_r, hMR u (!u)]
        _ = @inner ℂ (L2 (DIdx Rot)) _ dOmega (dRQ j (!u) u (X (dRQ j u (!u) dOmega))) := by
            rw [← dRQ_star j u (!u), l2_adj_r]
        _ = @inner ℂ (L2 (DIdx Rot)) _ dOmega (X (dM j u u dOmega)) := by
            have hv : (dRQ (Rot := Rot) j (!u) u * X) (dRQ j u (!u) dOmega) = X (dM j u u dOmega) :=
              by
              rw [hRX (!u) u]
              change X ((dRQ j (!u) u * dRQ j u (!u) : L2 (DIdx Rot) →L[ℂ] _) dOmega) = _
              rw [hRQ_m, ← hMR u u]
            exact congr_arg _ hv
    have hsum : dTr (X * dM j u u) + dTr (X * dM j (!u) (!u)) = dTr X := by
      dsimp only [dTr]
      rw [← inner_add_right, ← add_apply, ← mul_add, show dM (Rot := Rot) j u u + dM j (!u) (!u) = 1
        by cases u <;> simp [dM_id, add_comm], mul_one]
    rw [hsym] at hsum; linear_combination hsum / 2
  intro n; induction n with
  | zero =>
    intro _; simp only [dMU, mul_one, zero_add, pow_one]
    have h := htr_M 0 1 a (fun _ _ => by simp) (fun _ _ => by simp)
    have h1 : dTr (Rot := Rot) 1 = 1 := by
      exact (l2_inner_l2e _ _).trans (l2e_self _)
    rwa [one_mul, h1, mul_one] at h
  | succ n ih =>
    intro e; dsimp only [dMU]
    rw [← mul_assoc, htr_M (n + 1) _ (e (Fin.last n)) (fun _ _ => by rw [← mul_assoc, dM_comm_ne (by
      omega), mul_assoc, dMatU_comm_gt n _ _ le_rfl, ← mul_assoc]) (fun _ _ => by rw [← mul_assoc, ←
      dM_dRQ_comm, mul_assoc, dMatU_dRQ_comm, ← mul_assoc]), ih]; ring
private lemma dRelComm_eq_mat (step : Rot) (n : ℕ) {x : DOp Rot} (hxN' : x ∈ (dQ step 1).commutant)
  (hxM : x ∈ dQ step (n + 1)) : ∃ S : (Fin n → Bool) → (Fin n → Bool) → ℂ, (∀ e f, dChg step n e ≠
  dChg step n f → S e f = 0) ∧ (∀ e f, S (dBar e) (dBar f) = S e f) ∧ x = ∑ e : Fin n → Bool, ∑ f :
  Fin n → Bool, S e f • dMU n e f := by
  let Z : (Fin n → Bool) → (Fin n → Bool) → DOp Rot := fun e f =>
    ∑ a, ∑ b, dMU n b a * (dMU n f e * x) * dMU n a b
  have hfe : ∀ (r : Rot) (w : DGamma Rot), fmapEquiv (orbPerm (dihTh r)) w = orbAct (dihTh r) w :=
    fun _ _ => rfl
  have hL0 : dLTh (Rot := Rot) 0 = 1 := l2_op_ext fun ⟨w, p⟩ => by
    rw [dLTh, permOp_l2e, one_smul]; exact congr_arg l2e (Prod.ext
      (by change orbAct (dihTh 0) w = w; rw [dihTh_zero, orbAct_one]) rfl)
  have hLL : ∀ r₁ r₂ : Rot, dLTh (Rot := Rot) r₁ * dLTh r₂ = dLTh (r₁ + r₂) := fun r₁ r₂ =>
    l2_op_ext fun ⟨u, p⟩ => by simp [dLTh, permOp_l2e, hfe, ← orbAct_mul, ← dihTh_add]
  have hLL0 : ∀ (r : Rot) (g : DGamma Rot), dLTh r * dL0 g = dL0 (orbAct (dihTh r) g) * dLTh r :=
    fun r g => l2_op_ext fun ⟨u, p⟩ => by simp [dLTh, dL0, permOp_l2e, hfe]
  have hLR0 : ∀ r w, dLTh r * dR0 step w = dR0 step (orbAct (dihTh r) w) * dLTh r := fun r w =>
    dLTh_dR0_conj step r w
  have hdm : ∀ (k : ℕ) (i : Fin k) (u v : Bool), dM (Rot := Rot) (i.1 + 1) u v = ∑ c : Fin k → Bool,
    if c i = u then dMU k c (Function.update c i v) else 0 := by
    intro k; induction k with
    | zero => intro i; exact Fin.elim0 i
    | succ k ih =>
      intro i u v
      let eS : (Fin k → Bool) × Bool ≃ (Fin (k + 1) → Bool) := ⟨fun p => Fin.snoc p.1 p.2, fun c =>
        (fun l => c l.castSucc, c (Fin.last k)), fun ⟨p, b⟩ => Prod.ext (funext fun l =>
        Fin.snoc_castSucc (α := fun _ => Bool) b p l) (Fin.snoc_last (α := fun _ => Bool) b p), fun
        c => funext fun l => Fin.lastCases (Fin.snoc_last _ _) (fun j => Fin.snoc_castSucc _ _ j) l⟩
      rw [← eS.sum_comp, sum_prod_type]; simp only [eS, Equiv.coe_fn_mk]
      refine Fin.lastCases ?_ (fun i₀ => ?_) i
      · have hu : ∀ p b, (fun l : Fin k => Function.update (Fin.snoc (α := fun _ => Bool) p b)
          (Fin.last k) v l.castSucc) = p := fun p b => funext fun l => by
          rw [Function.update_of_ne (Fin.castSucc_ne_last l), Fin.snoc_castSucc]
        have hs : ∀ p : Fin k → Bool, (∑ b : Bool, if b = u then dMU (Rot := Rot) k p p * dM (k +
          1) b v else 0) = dMU k p p * dM (k + 1) u v := fun p => by
          cases u <;> simp
        simp only [Fin.val_last, Fin.snoc_last, dMU, Fin.snoc_castSucc, Function.update_self, hu,
          hs, ← sum_mul, dMatU_sum_diag, one_mul]
      · have hu : ∀ p b, (fun l : Fin k => Function.update (Fin.snoc (α := fun _ => Bool) p b)
          i₀.castSucc v l.castSucc) = Function.update p i₀ v := fun p b => funext fun l => by
          by_cases h : l = i₀
          · subst h; simp
          · rw [Function.update_of_ne (Fin.castSucc_inj.not.mpr h), Fin.snoc_castSucc,
              Function.update_of_ne h]
        have hl : ∀ p b, Function.update (Fin.snoc (α := fun _ => Bool) p b) i₀.castSucc v (Fin.last
          k) = b := fun p b => by
          rw [Function.update_of_ne (Fin.castSucc_ne_last i₀).symm, Fin.snoc_last]
        have hs : ∀ p : Fin k → Bool, (∑ b : Bool, if p i₀ = u then dMU (Rot := Rot) k p
          (Function.update p i₀ v) * dM (k + 1) b b else 0) = if p i₀ = u then dMU k p
          (Function.update p i₀ v) else 0 := fun p => by
          by_cases hp : p i₀ = u <;> simp [hp, ← mul_add, add_comm (dM _ true true), dM_id]
        simp only [Fin.val_castSucc, Fin.snoc_castSucc, dMU, Fin.snoc_last, hu, hl, ih i₀ u v, hs]
  let _ := Classical.decEq Rot
  have hZ : ∀ e f, Z e f = (if dChg step n e = dChg step n f then dTr (Z e f) else 0) • 1 := by
    intro e f; set θ := dChg step n e - dChg step n f; let z := Z e f
    have hzN : z ∈ (dQ step 1).commutant := sm_vna _ _ _ fun a _ => sm_vna _ _ _ fun b _
      => (dQ step 1).commutant.mul_mem ((dQ step 1).commutant.mul_mem (dMatU_mem_Ncomm step n b a)
      ((dQ step 1).commutant.mul_mem (dMatU_mem_Ncomm step n f e) hxN')) (dMatU_mem_Ncomm step n a
      b)
    have hzR0 : ∀ w, z * dR0 step w = dR0 step (orbAct (dihTh (-θ)) w) * z := fun w => by
      dsimp only [z, Z]; simp only [sum_mul, mul_sum]
      refine usm fun a => usm fun b => ?_
      rw [mul_assoc _ _ (dR0 step w), dMatU_dR0_conj, mul_assoc (dMU n b a),
        ← mul_assoc (dMU n f e * x), mul_assoc (dMU n f e),
        ← hxM _ (Or.inl (Or.inl ⟨_, rfl⟩)), ← mul_assoc (dMU n f e), dMatU_dR0_conj]
      simp only [mul_assoc]; rw [← mul_assoc (dMU n b a), dMatU_dR0_conj]
      simp only [← orbAct_mul, ← dihTh_add, mul_assoc]; exact congr_arg₂ (· * ·)
        (congr_arg (fun t => dR0 step (orbAct (dihTh t) w)) (by dsimp only [θ]; abel)) rfl
    set T := dLTh θ * z; have hTR : T ∈ dMInf step := by
      rintro s (⟨w, rfl⟩ | ⟨j, u, v, rfl⟩)
      · symm; rw [mul_assoc, hzR0, ← mul_assoc, hLR0, ← orbAct_mul, ← dihTh_add, add_neg_cancel,
          dihTh_zero, orbAct_one, mul_assoc]
      · have hRQ_th : dRQ (Rot := Rot) j u v * dLTh θ = dLTh θ * dRQ j u v :=
          l2_op_ext fun ⟨w, p⟩ => by simp [dLTh, permOp_l2e, dRQ_l2e, map_sum, map_smul]
        dsimp only [T]; rw [← mul_assoc, hRQ_th, mul_assoc, mul_assoc]
        refine congr_arg (dLTh θ * ·) ?_
        dsimp only [z, Z]; simp only [mul_sum, sum_mul]; refine usm fun a =>
          usm fun b => by
            simp only [mul_assoc]; rw [← mul_assoc (dRQ j u v), dMatU_dRQ_comm,
              mul_assoc (dMU n b a), ← mul_assoc (dRQ j u v), dMatU_dRQ_comm,
              mul_assoc (dMU n f e), ← mul_assoc (dRQ j u v),
              hxM _ (Or.inl (Or.inr ⟨j, u, v, rfl⟩)), mul_assoc x, dMatU_dRQ_comm]
    have hTM : ∀ j ≥ 1, ∀ u v, dM j u v * T = T * dM j u v := fun j hj u v => by
      dsimp only [T]; rw [← mul_assoc, dM_dLTh_comm, mul_assoc, mul_assoc]
      refine congr_arg (dLTh θ * ·) ?_
      by_cases hjn : j ≤ n
      · have hzc : ∀ c d, dMU n c d * z = z * dMU n c d := fun c d => by
          have hL : ∀ a b, dMU n c d * (dMU n b a * (dMU n f e * x) * dMU n a b) = if b = d
            then dMU n c a * (dMU n f e * x) * dMU n a d else 0 := fun a b => by
            rw [← mul_assoc, ← mul_assoc, dMatU_mul]; by_cases h : d = b
            · subst h; simp only [↓reduceIte, mul_assoc]
            · rw [if_neg h, if_neg (Ne.symm h), zero_mul, zero_mul]
          have hR : ∀ a b, dMU n b a * (dMU n f e * x) * dMU n a b * dMU n c d = if b = c
            then dMU n c a * (dMU n f e * x) * dMU n a d else 0 := fun a b => by
            rw [mul_assoc, dMatU_mul]; by_cases h : b = c <;> simp [h]
          dsimp only [z, Z]; simp only [mul_sum, sum_mul, hL, hR, sum_ite_eq', mem_univ, ↓reduceIte]
        conv_lhs => rw [show j = (⟨j - 1, by omega⟩ : Fin n).1 + 1 by dsimp; omega, hdm]
        conv_rhs => rw [show j = (⟨j - 1, by omega⟩ : Fin n).1 + 1 by dsimp; omega, hdm]
        rw [sum_mul, mul_sum]; exact usm fun c => by split_ifs <;> simp [hzc]
      · have hmc : ∀ c d, dM (Rot := Rot) j u v * dMU n c d = dMU n c d * dM j u v :=
          fun c d => dMatU_comm_gt n c d (by omega) u v
        dsimp only [z, Z]; simp only [mul_sum, sum_mul]; refine usm fun a =>
          usm fun b => by
            simp only [← mul_assoc, hmc]; simp only [mul_assoc, hmc]
            rw [← mul_assoc (dM j u v), hxM _ (Or.inr (Or.inr ⟨j, u, v, by omega, rfl⟩)),
              mul_assoc, hmc]
    have hvan := dQ_comm_vanish step θ hTR fun m => by
      have hm : dL0 (orbGen m 1) + dL0 (orbGen m dihA) ∈ dQ step 0 := by
        simpa only [dSymL, show dchi (orbGen m (1 : Dih Rot)) = 1 from mul_one 1, one_smul,
          orbAct_orbGen, mul_one] using dSymL_mem step (orbGen m (1 : Dih Rot))
      have h1 := congr_arg (fun S => (dLTh θ * S) dOmega)
        ((mem_commutant_iff.mp (vna_le_commutant (dQ_mono step (by omega)) hzN)) _ hm).symm
      have h0 : dL0 (Rot := Rot) (orbGen m 1) dOmega + dL0 (orbGen m dihA) dOmega = dR0 step (orbGen
        m 1) dOmega + dR0 step (orbGen m dihA) dOmega := by
        simp [dOmega, dL0, dR0, permOp_l2e, dqOf_zero, dihTh_zero, orbAct_one]
      have hl : ((dLTh θ * ((dL0 (orbGen m 1) + dL0 (orbGen m dihA)) * z)) : DOp Rot) dOmega = dL0
        (orbGen m (dihTh θ)) (T dOmega) + dL0 (orbGen m (dihTh θ * dihA)) (T dOmega) := by
        dsimp only [T]
        simp only [mul_add, add_mul, ← mul_assoc, hLL0, orbAct_orbGen, mul_one, add_apply,
          cmul]
      rw [← hl, h1, ← mul_assoc, cmul T, add_apply, h0, map_add, ← cmul T,
        ← hTR _ (Or.inl ⟨_, rfl⟩), ← cmul T, ← hTR _ (Or.inl ⟨_, rfl⟩)]
      simp only [cmul]
    have hT0 : ∀ i, T * dLam step 0 i = dLam step 0 i * T := fun i => by
      have hg : dLTh (Rot := Rot) θ * dL0 dg0 = dL0 dg0 * dLTh θ := by rw [hLL0, orbAct_dg0]
      have hk : ∀ a b, dLTh θ * dK step 0 a b = dK step 0 a b * dLTh θ := fun a b => by
        dsimp only [dK]; rw [← mul_assoc, hLL, add_comm θ, ← hLL, mul_assoc, ← dM_dLTh_comm,
          ← mul_assoc]
      rw [mul_assoc, mem_commutant_iff.mp hzN _ (dLam_mem step 0 i), ← mul_assoc,
        show dLTh θ * dLam step 0 i = dLam step 0 i * dLTh θ by
          fin_cases i
          · exact (mul_one _).trans (one_mul _).symm
          · dsimp only [Fin.isValue, dLam]; simp only [mul_sub, sub_mul, ← mul_assoc, hg]
            simp only [mul_assoc, ← dM_dLTh_comm]
          · dsimp only [Fin.isValue, dLam]; simp only [mul_add, add_mul, hk]
          · dsimp only [Fin.isValue, dLam]; simp only [mul_sub, sub_mul, ← mul_assoc, hg]
            simp only [mul_assoc, hk],
        mul_assoc]
    have hTc : T = (T dOmega) (1, 0) • 1 := eq_of_sub_eq_zero ((dGNS step).1 _ ((dMInf step).sub_mem
      hTR ((dMInf step).smul_mem (dMInf step).one_mem _)) (l2_ext (fun ⟨w, p⟩ => by
          simp only [sub_apply, smul_apply, one_apply_eq_self, l2_sub, l2_smul, l2_zero]
          by_cases h : w = 1 ∧ p = 0
          · rcases h with ⟨rfl, rfl⟩; rw [dOmega, l2e_self, mul_one, sub_self]
          · have hz0 : (T dOmega) (w, p) = 0 := if hw : w = 1 then by
              subst hw; have ⟨j, hj⟩ : ∃ j, p j ≠ 0 := by
                by_contra ha; exact h ⟨rfl, Finsupp.ext fun j => not_not.mp fun m => ha ⟨j, m⟩⟩
              exact if hj0 : j = 0 then dQ_comm_qubit_zero step 0 hTR hT0 p (hj0 ▸ hj)
                else dQ_vec_support step hTR j (hTM j (by omega)) 1 p hj
            else hvan.1 w p hw
            rw [hz0, dOmega, l2e_eq_zero (show ((w, p) : DIdx Rot) ≠ (1, 0) from fun e =>
              h ⟨(Prod.mk.inj e).1, (Prod.mk.inj e).2⟩), mul_zero, sub_zero])))
    by_cases hce : dChg step n e = dChg step n f
    · have hTz : T = Z e f := by simp [T, z, θ, sub_eq_zero.mpr hce, hL0]
      rw [if_pos hce, ← hTz]; conv_lhs => rw [hTc]
      congr 1; simp [dTr, dOmega, l2_inner_l2e]
    · rw [if_neg hce, zero_smul, ← show dLTh (-θ) * T = Z e f by
        dsimp only [T, z]; rw [← mul_assoc, hLL, neg_add_cancel, hL0, one_mul], hTc,
        hvan.2 0 (by rw [dqOf_zero]; exact (sub_ne_zero.mpr hce).symm), zero_smul, mul_zero]
  let S : (Fin n → Bool) → (Fin n → Bool) → ℂ := fun e f =>
    if dChg step n e = dChg step n f then dTr (Z e f) else 0
  refine ⟨S, fun e f h => if_neg h, fun e f => ?_,
    mat_expand (dMU n) (dMatU_mul n) (dMatU_sum_diag n) x S hZ⟩
  have hcb : dChg step n (dBar e) = dChg step n (dBar f) ↔ dChg step n e = dChg step n f := by
    simp only [dChg_eq_zsmul, dChgZ_bar, sub_smul, sub_right_inj]
  by_cases hc : dChg step n e = dChg step n f; swap
  · simp [S, hc, hcb.not.mpr hc]
  simp only [S, if_pos hc, if_pos (hcb.mpr hc)]
  have hP : ∀ (k : ℕ) (a b : Fin k → Bool), dPhi * dMU (Rot := Rot) k a b = dMU k (dBar a) (dBar
    b) * dPhi := by
    intro k; induction k with
    | zero => intros; simp [dMU]
    | succ k ih =>
      intros; simp only [dMU, ← mul_assoc, ih]; simp only [mul_assoc, dPhi_dM_conj]; rfl
  let bE : Equiv.Perm (Fin n → Bool) :=
    ⟨dBar, dBar, fun _ => funext fun _ => Bool.not_not _, fun _ => funext fun _ => Bool.not_not _⟩
  have hPZ : dPhi * Z e f = Z (dBar e) (dBar f) * dPhi := by
    simp only [Z, mul_sum, sum_mul, ← mul_assoc, hP]
    simp only [mul_assoc, hP, hxM dPhi (Or.inr (Or.inl rfl))]
    refine (Equiv.sum_comp bE fun a => ∑ b, dMU n (dBar b) a * (dMU n (dBar f) (dBar e) * (x *
      (dMU n a (dBar b) * dPhi)))).trans (usm fun a => Equiv.sum_comp bE fun b => dMU n b
      a * (dMU n (dBar f) (dBar e) * (x * (dMU n a b * dPhi))))
  dsimp only [dTr]; rw [← dPhi_omega, ← cmul _ dPhi, ← hPZ, cmul,
    ← l2_adj_l, dPhi_star, dPhi_omega, dPhi_omega]
omit [AddCommGroup Rot] in
private lemma dM1_mul_dMatU (m : ℕ) (a b : Fin (m + 1) → Bool) : dM (Rot := Rot) 1 (a 0) (a 0) *
  dMU (m + 1) a b = dMU (m + 1) a b := by
  induction m with
  | zero =>
    have ha : a = fun _ => a 0 := funext fun i => by fin_cases i; rfl
    conv_lhs => rw [ha]
    conv_rhs => rw [ha]
    simp [dMU, dM_mul_same]
  | succ m ih =>
    have h1 : dM (Rot := Rot) 1 (a 0) (a 0) * dMU (m + 1) (fun i => a i.castSucc) (fun i => b
      i.castSucc) = dMU (m + 1) (fun i => a i.castSucc) (fun i => b i.castSucc) := ih (fun i => a
      i.castSucc) (fun i => b i.castSucc)
    exact (mul_assoc (dM (Rot := Rot) 1 (a 0) (a 0)) (dMU (m + 1) (fun i => a i.castSucc) (fun i
      => b i.castSucc)) _).symm.trans (congr_arg (· * _) h1)
omit [AddCommGroup Rot] in
private lemma dEj0_dM0_dM1 (a : Bool) : dEj (Rot := Rot) 0 * dM 0 a a * dM 1 a a = dEj 0 * dM 1 a a
  := by
  have ht : ∀ u v : Bool, dM (Rot := Rot) 0 u v * dM 1 u v * dM 0 a a * dM 1 a a = dM 0 u v * dM 1 u
    v * dM 1 a a := fun u v => by
    have hc : dM (Rot := Rot) 1 u v * dM 0 a a = dM 0 a a * dM 1 u v :=
      dM_comm_ne (by omega) u v a a
    rw [mul_assoc (dM 0 u v), hc, ← mul_assoc (dM 0 u v), dM_mul_same,
      mul_assoc (dM 0 u v), dM_mul_same]
    by_cases hv : v = a
    · subst hv; simp [mul_assoc, dM_mul_same]
    · simp [hv]
  simp only [dEj, smul_mul_assoc, sum_mul]
  exact congr_arg _ (usm fun u => usm fun v => ht u v)
private lemma dMonomial_slice (step : Rot) (k : ℕ) (hk : 1 ≤ k) :
    let N := dQ step 1; let Mk := dQ step (k + 2)
    let Reach : Bool × (Fin k → Bool) → Prop := fun cb =>
      ∃ g, dChg step (k + 1) (dCons false g) = dChg step (k + 1) (dCons cb.1 cb.2)
    let _ : DecidablePred Reach := fun _ => Classical.propDecidable _
    let Rset : Finset (Bool × (Fin k → Bool)) := univ.filter Reach
    ∃ (r : ℕ) (nu : Fin r → DOp Rot), (∀ i, nu i ∈ N.commutant ∧ nu i ∈ Mk) ∧
      let Pk := ∑ i, star (nu i) * dEj 0
  * nu i
      IsCanonicalLevelProjection N Mk (dEj 0) Pk ∧ dTr Pk = (Rset.card : ℂ) * (2⁻¹ : ℂ) ^ (k + 1)
  ∧ (Rset = univ → Pk = 1) := by
  intro N Mk Reach _ Rset; have hbn : ∀ g : Fin k → Bool, g ≠ dBar g := fun g e => by
    have := congr_fun e ⟨0, hk⟩; dsimp only [dBar] at this; cases g ⟨0, hk⟩ <;> simp at this
  have hbc : ∀ c (g : Fin k → Bool), dBar (dCons c g) = dCons (!c) (dBar g) :=
    fun _ _ => funext fun m => by cases m using Fin.cases <;> rfl
  have hce : ∀ e : Fin (k + 1) → Bool, dCons (e 0) (fun j => e j.succ) = e :=
    fun _ => funext fun m => by cases m using Fin.cases <;> rfl
  let cE : Bool × (Fin k → Bool) ≃ (Fin (k + 1) → Bool) :=
    ⟨fun cb => dCons cb.1 cb.2, fun e => (e 0, fun j => e j.succ), fun ⟨_, _⟩ => rfl, hce⟩
  let bP : Equiv.Perm (Bool × (Fin k → Bool)) := ⟨fun cb => (!cb.1, dBar cb.2), fun cb => (!cb.1,
    dBar cb.2), fun ⟨c, b⟩ => Prod.ext c.not_not (funext fun j => (b j).not_not), fun ⟨c, b⟩ =>
    Prod.ext c.not_not (funext fun j => (b j).not_not)⟩
  let D : Bool → (Fin (k + 1) → Bool) → DOp Rot := fun a e => dM 0 a a * dMU (k + 1) e e
  have hdm : ∀ a₁ a₂ e₁ e₂, D a₁ e₁ * D a₂ e₂ = if a₁ = a₂ ∧ e₁ = e₂ then D a₁ e₁ else 0 :=
    fun a₁ a₂ e₁ e₂ => by
      dsimp only [D]; rw [mul_assoc, ← mul_assoc (dMU ..), ← dMatU_comm_zero, mul_assoc (dM ..),
        ← mul_assoc, dM_mul_same, dMatU_mul]
      by_cases h1 : a₁ = a₂ <;> by_cases h2 : e₁ = e₂ <;> simp [h1, h2]
  let nuS : { cb // cb ∈ Rset } → DOp Rot := fun ⟨cb, hcb⟩ => let g := (mem_filter.mp hcb).2.choose
    (sqrt 2 : ℂ) • (dMU (k + 1) (dCons false g) (cE cb) + dMU (k + 1) (dBar (dCons false g))
    (dBar (cE cb)))
  have hnm : ∀ z, nuS z ∈ N.commutant ∧ nuS z ∈ Mk := fun ⟨_, h⟩ =>
    let ⟨h1, h2⟩ := dPair_mem_relComm step _ _ (mem_filter.mp h).2.choose_spec
    ⟨N.commutant.smul_mem h1 _, Mk.smul_mem h2 _⟩
  let eqv : Fin (Fintype.card { cb // cb ∈ Rset }) ≃ { cb // cb ∈ Rset } := (Fintype.equivFin
    _).symm
  refine ⟨_, fun i => nuS (eqv i), fun i => hnm (eqv i), ?_⟩
  intro Pk; have hPk : Pk = ∑ cb ∈ Rset, (D false (cE cb) + D true (cE (bP cb))) := by
    refine (eqv.sum_comp fun z => star (nuS z) * dEj 0 * nuS z).trans
      ((sum_congr rfl fun ⟨⟨c, b⟩, h⟩ _ => ?_).trans (sum_coe_sort Rset _))
    have hc1 : (sqrt 2 : ℂ) * ((sqrt 2 : ℂ) * ((2⁻¹ : ℝ) : ℂ)) = 1 := by
      rw [← mul_assoc, csqrt2_sq]; push_cast; norm_num
    simp only [nuS, cE, bP, D, Equiv.coe_fn_mk, hbc, Bool.not_false, star_smul, star_add,
      dMatU_star, star_def, conj_ofReal, add_mul, mul_add, dMatU_dEj0_dMatU,
      ↓reduceIte, if_neg (hbn _), if_neg (hbn _).symm, smul_mul_assoc,
      mul_smul_comm, smul_zero, add_zero, zero_add, smul_add, smul_smul, hc1, one_smul]
  have hst : star Pk = Pk := by
    rw [hPk]; simp [D, star_sum, star_add, star_mul, dM_star, dMatU_star, dMatU_comm_zero]
  refine ⟨⟨hst, ?_, ⟨_, _, fun i => hnm (eqv i), rfl⟩, fun x hxN hxM => ?_⟩, ?_, fun hu => ?_⟩
  · rw [hPk, sum_mul]; refine sum_congr rfl fun cb hcb => ?_
    rw [mul_sum, sum_eq_single cb (fun cb' _ h => by
      simp [add_mul, mul_add, hdm, cE.injective.eq_iff, bP.injective.eq_iff, h.symm])
      fun h => (h hcb).elim]
    simp [add_mul, mul_add, hdm]
  · rcases dRelComm_eq_mat step (k + 1) (vna_star hxN) (vna_star hxM) with ⟨S, hSc, _, hy⟩
    suffices hs : dEj 0 * star x * Pk = dEj 0 * star x by
      simpa only [star_mul, star_star, hst, (dStep_jones step 0).1.2.2.2.1, mul_assoc] using
        congr_arg star hs
    simp only [hy, mul_sum, sum_mul, mul_smul_comm, smul_mul_assoc]
    refine usm fun e => usm fun f => ?_
    by_cases h0 : S e f = 0; · simp [h0]
    have hch : dChg step (k + 1) e = dChg step (k + 1) f := not_not.mp (mt (hSc e f) h0)
    refine congr_arg _ ?_
    have heM : dEj 0 * dMU (k + 1) e f = dEj 0 * dMU (k + 1) e f * D (e 0) f := by
      simp only [D, mul_assoc, ← mul_assoc (dMU _ e f), ← dMatU_comm_zero, dMatU_mul, ↓reduceIte]
      conv_rhs => rw [← dM1_mul_dMatU k e f, ← mul_assoc (dM 0 ..), ← mul_assoc, ← mul_assoc,
        dEj0_dM0_dM1, mul_assoc, dM1_mul_dMatU]
    have hDP : D (e 0) f * Pk = D (e 0) f := by
      rw [hPk, mul_sum]; cases he0 : e 0
      · rw [sum_eq_single (cE.symm f) (fun cb _ h => by
            have hn : f ≠ cE cb := fun q => h (cE.injective (by simpa using q.symm))
            simp [mul_add, hdm, hn])
          fun h => (h (mem_filter.mpr ⟨mem_univ _, ⟨fun j => e j.succ, by
            simpa [cE, hce, ← he0] using hch⟩⟩)).elim]
        simp [mul_add, hdm]
      · rw [sum_eq_single (bP (cE.symm f)) (fun cb _ h => by
            have hn : f ≠ cE (bP cb) := fun q => h (bP.injective ((cE.injective
              (q.symm.trans (cE.apply_symm_apply f).symm)).trans (bP.left_inv _).symm))
            simp [mul_add, hdm, hn])
          fun h => (h (mem_filter.mpr ⟨mem_univ _, ⟨dBar fun j => e j.succ, by
            have hb : dChg step (k + 1) (dBar e) = dChg step (k + 1) (dBar f) := by
              simp only [dChg_eq_zsmul, dChgZ_bar, sub_smul] at hch ⊢; rw [hch]
            conv_lhs at hb => rw [← hce e, hbc, he0]
            simpa [cE, bP, ← hbc, hce] using hb⟩⟩)).elim]
        simp [mul_add, hdm, show bP (bP (cE.symm f)) = cE.symm f from bP.left_inv _]
    conv_lhs => rw [heM]; rw [mul_assoc, hDP, ← heM]
  · have htr1 : ∀ cb, dTr (D false (cE cb)) + dTr (D true (cE (bP cb))) =
        (2⁻¹ : ℂ) ^ (k + 1) := fun _ => by simp only [D, dTr_diag, pow_succ]; ring
    simp only [hPk, dTr, sum_apply, add_apply, inner_sum, inner_add_right]
    simp_rw [show ∀ T, @inner ℂ _ _ dOmega (T dOmega) = dTr T from fun _ => rfl, htr1]
    simp [sum_const, nsmul_eq_mul]
  · rw [hPk, hu, sum_add_distrib]; simp only [D, ← mul_sum]
    rw [cE.sum_comp fun e => dMU (Rot := Rot) (k + 1) e e,
      Equiv.sum_comp bP fun cb => dMU (Rot := Rot) (k + 1) (cE cb) (cE cb),
      cE.sum_comp fun e => dMU (Rot := Rot) (k + 1) e e, dMatU_sum_diag, mul_one, mul_one, dM_id]
private lemma dTower_irr (step : Rot) (hstep : step ≠ 0) : let Nsub := dQ step 0; let N := dQ step 1
  let M : ℕ → VonNeumannAlgebra (L2 (DIdx Rot)) := fun k => dQ step (k + 2)
  let E : ℕ → DOp Rot → DOp Rot := fun k => dE (k + 1); let e : ℕ → DOp Rot := fun k => dEj (k + 1)
  IsFiniteIndexJonesTower
  N M dTr E e 4 ∧ IsDownwardTunnel Nsub N (M 0) dTr (dE 0) (dEj 0) 4 ∧ (∀ x ∈ N.commutant, x ∈ M 0 →
  ∃ c : ℂ, x = c • 1) := by
  intro Nsub N M E e
  have hT : IsFiniteIndexJonesTower N M dTr E e 4 := ⟨by norm_num, dQ_isII1Factor step 1, fun k =>
    dQ_isII1Factor step (k + 2), (dGNS step).2 1, fun k => (dGNS step).2 (k + 2), (dStep_jones step
    1).1, fun k => (dStep_jones step (k + 2)).1, fun k => (dE_condExp step (k + 1)).2, fun k =>
    (dStep_jones step (k + 1)).2.1, fun k => ⟨4, dLam step (k + 1), (dStep_jones step (k + 1)).2.2⟩⟩
  let eqv : Fin 4 ≃ Bool × Bool := finProdFinEquiv.symm.trans (prodCongr finTwoEquiv finTwoEquiv)
  let beta : Fin 4 → DOp Rot := fun i => (sqrt 2 : ℂ) • dM 1 (eqv i).1 (eqv i).2
  have hbeta : IsRightPimsnerPopaBasis N.commutant (dEj 0) beta := by
    refine ⟨fun i => N.commutant.smul_mem
      (subset_commutant_vnaOfComm (Or.inr (Or.inr ⟨1, (eqv i).1, (eqv i).2, le_rfl, rfl⟩))) _, ?_⟩
    have ht : ∀ i : Fin 4, star (beta i) * dEj 0 * beta i = (2 : ℂ) • (dM 1 (eqv i).2 (eqv i).1 *
      dEj 0 * dM 1 (eqv i).1 (eqv i).2) := fun _ => by
      simp only [beta, star_smul, dM_star, star_def, conj_ofReal,
        smul_mul_assoc, mul_smul_comm, smul_smul, csqrt2_sq]
    have htm : ∀ a b : Bool, (2 : ℂ) • (dM (Rot := Rot) 1 b a * dEj 0 * dM 1 a b) = dM 0 a a * dM 1
      b b := fun a b => by
      simp only [dEj, mul_smul_comm, smul_mul_assoc, smul_smul]
      rw [show (2 : ℂ) * ((2⁻¹ : ℝ) : ℂ) = 1 by push_cast; norm_num, one_smul]
      have h1 : ∀ u v : Bool, dM (Rot := Rot) 1 b a * (dM 0 u v * dM 1 u v) * dM 1 a b = if a = u ∧
        v = a then dM 0 u v * dM 1 b b else 0 := fun u v => by
        rw [← mul_assoc, dM_comm_ne (by omega), mul_assoc (dM 0 u v), dM_mul_same]
        cases a <;> cases b <;> cases u <;> cases v <;> simp [mul_assoc, dM_mul_same]
      simp only [sum_bool, mul_add, add_mul, h1]; cases a <;> simp
    simp_rw [ht]
    rw [eqv.sum_comp fun p : Bool × Bool => (2 : ℂ) • (dM 1 p.2 p.1 * dEj 0 * dM 1 p.1 p.2),
      sum_prod_type]
    simp_rw [htm]; simp only [sum_bool]
    calc _ = (dM (Rot := Rot) 0 false false + dM 0 true true) *
          (dM 1 false false + dM 1 true true) := by simp only [add_mul, mul_add]; abel
      _ = 1 := by rw [dM_id, dM_id, mul_one]
  have hTun : IsDownwardTunnel Nsub N (M 0) dTr (dE 0) (dEj 0) 4 := ⟨dQ_isII1Factor step 0, (dGNS
    step).2 0, (dStep_jones step 0).1, (dE_condExp step 0).2, (dStep_jones step 0).2.1, ⟨4, dLam
    step 0, (dStep_jones step 0).2.2⟩, ⟨4, beta, hbeta⟩⟩
  have hirr : ∀ x ∈ N.commutant, x ∈ M 0 → ∃ c : ℂ, x = c • 1 := by
    intro x hxN' hxM0; rcases dRelComm_eq_mat step 1 hxN' hxM0 with ⟨S, hSc, hSb, rfl⟩
    have h01 : S (fun _ => false) (fun _ => true) = 0 :=
      hSc _ _ (by simp [dChg, sgnPow, bval, hstep.symm])
    have h10 : S (fun _ => true) (fun _ => false) = 0 :=
      hSc _ _ (by simp [dChg, sgnPow, bval, hstep])
    have h11 : S (fun _ => true) (fun _ => true) = S (fun _ => false) (fun _ => false) := by
      exact hSb (fun _ => false) (fun _ => false)
    refine ⟨S (fun _ => false) (fun _ => false), ?_⟩
    let heqv : Bool ≃ (Fin 1 → Bool) :=
      ⟨fun u _ => u, fun e => e 0, fun _ => rfl, fun e => funext fun m => by fin_cases m; rfl⟩
    rw [← heqv.sum_comp]; simp_rw [← heqv.sum_comp]
    simp only [heqv, Equiv.coe_fn_mk, sum_bool, h01, h10, h11, zero_smul, add_zero,
      zero_add, ← smul_add, dMU, one_mul]
    rw [add_comm (dM 1 true true), dM_id]
  exact ⟨hT, hTun, hirr⟩
private lemma dTower_P0 {st : Rot} (hT : IsFiniteIndexJonesTower (dQ st 1) (fun k => dQ st (k + 2))
  dTr (fun k => dE (k + 1)) (fun k => dEj (k + 1)) 4) (hTun : IsDownwardTunnel (dQ st 0) (dQ st 1)
  (dQ st 2) dTr (dE 0) (dEj 0) 4) (hirr : ∀ x, x ∈ (dQ st 1).commutant → x ∈ dQ st 2 → ∃ c : ℂ, x =
  c • 1) : IsCanonicalLevelProjection (dQ st 1) (dQ st 2) (dEj 0) (dEj 0) ∧ dTr (dEj (Rot := Rot) 0)
  = (1 : ℂ) / 4 := ⟨⟨hTun.2.2.1.2.2.2.1, hTun.2.2.1.2.2.2.2.1,
    ⟨1, fun _ => 1, fun _ => ⟨(dQ st 1).commutant.one_mem, (dQ st 2).one_mem⟩, by simp⟩,
    fun x hN hM => by rcases hirr x hN hM with ⟨c, rfl⟩; simp [hTun.2.2.1.2.2.2.2.1]⟩,
    by simpa [hT.2.2.2.1.1] using hTun.2.2.2.2.1 1 (dQ st 1).one_mem⟩
private lemma dSlice_lt (st : Rot) {k : ℕ} (hk : 1 ≤ k) (hno : ∀ g : Fin k → Bool, dChgZ (k + 1)
  (dCons false g) • st ≠ dChgZ (k + 1) (dCons true (dGMax k)) • st) : ∃ Pk : DOp Rot,
  IsCanonicalLevelProjection (dQ st 1) (dQ st (k + 2)) (dEj 0) Pk ∧ dTr Pk = 1 - ((1 : ℂ) / 2) ^ (k
  + 1) := by
  rcases dMonomial_slice st k hk with ⟨r, nu, _, hcan, htr, _⟩
  let R : Bool × (Fin k → Bool) → Prop := fun cb =>
    ∃ g, dChg st (k + 1) (dCons false g) = dChg st (k + 1) (dCons cb.1 cb.2)
  let _ : DecidablePred R := fun _ => Classical.propDecidable _
  have hiff : ∀ cb, R cb ↔ cb ≠ (true, dGMax k) := fun ⟨c, b⟩ => by
    cases c
    · exact ⟨fun _ h => Bool.noConfusion (Prod.mk.inj h).1, fun _ => ⟨b, rfl⟩⟩
    · simp only [R, dChg_eq_zsmul, ne_eq, Prod.mk.injEq, true_and]
      refine ⟨fun ⟨g, hg⟩ hb => hno g (hb ▸ hg), fun hb => ?_⟩
      rcases dSubChgZ_bounds k b with ⟨hlo, hhi⟩
      have := lt_of_le_of_ne hhi (mt (dSubChgZ_eq_max_iff k b).mp hb)
      obtain ⟨g, hg⟩ := dSubChgZ_surj k (1 + dSubChgZ k b) (by omega) (by omega)
      exact ⟨g, by simp [dChgZ_cons, bval, hg]⟩
  have hcard : (univ.filter R).card = 2 ^ (k + 1) - 1 := by
    rw [show univ.filter R = univ.erase (true, dGMax k) by ext cb; simp [hiff cb],
      card_erase_of_mem (mem_univ _), card_univ, Fintype.card_prod,
      Fintype.card_bool, Fintype.card_fun, card_fin, Fintype.card_bool, pow_succ']
  refine ⟨∑ i, star (nu i) * dEj 0 * nu i, hcan, ?_⟩
  rw [htr, hcard, Nat.cast_sub (Nat.one_le_pow _ _ (by omega)), Nat.cast_pow, Nat.cast_ofNat,
    Nat.cast_one, one_div, sub_mul, one_mul, ← mul_pow, mul_inv_cancel₀ two_ne_zero, one_pow]

/-- **Theorem 5 (Irreducible index-`4` Bisch-Haagerup `D_infinity` counterexample).**
There exists an irreducible index-`4` inclusion `N ≤ M 0` of type `II_1` factors on a complex
Hilbert space `H` with full Markov Jones tower `M`, downward tunnel `Nsub`, and canonical dual
commutant basic construction `(M 0)' ≤ N' ≤ Nsub'` such that:
1. `(M 0)' ≤ N'` admits no finite right Pimsner-Popa basis from `⋃ k, (N' ∩ M k)` (for `eDual`, and
   likewise for every dual basic construction realization `(C₁', ED₁, e₁)`);
2. for every `K : ℕ`, there is an explicit nonzero element `w ∈ N' ∩ M (K + 1)` strictly
   `EDual`-orthogonal to `N' ∩ M K` (`EDual (w * star mu) = 0` for all `mu ∈ N' ∩ M K`);
3. the canonical level-`k` slice projections `P k` satisfy `tr (P 0) = 1 / 4` and
   `tr (P k) = 1 - (1 / 2) ^ (k + 1)` for every `k ≥ 1`. -/
theorem exists_irreducible_index_four_counterexample :
    ∃ (H : Type) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℂ H) (_ : CompleteSpace H)
      (Nsub N : VonNeumannAlgebra H) (M : ℕ → VonNeumannAlgebra H) (tr : (H →L[ℂ] H) → ℂ)
      (E : ℕ → (H →L[ℂ] H) → (H →L[ℂ] H)) (e : ℕ → H →L[ℂ] H)
      (ESub EDual : (H →L[ℂ] H) → (H →L[ℂ] H)) (eDual : H →L[ℂ] H),
      IsFiniteIndexJonesTower N M tr E e 4 ∧
      IsDownwardTunnel Nsub N (M 0) tr ESub eDual 4 ∧
      IsDualCommutantBasicConstruction N (M 0) Nsub.commutant (e 0) 4 EDual eDual ∧
      (∀ x : H →L[ℂ] H, x ∈ N.commutant → x ∈ M 0 → ∃ c : ℂ, x = c • 1) ∧
      ¬ HasHigherRelCommBasis N M eDual ∧
      (∀ (C₁' : VonNeumannAlgebra H) (ED₁ : (H →L[ℂ] H) → (H →L[ℂ] H)) (e₁ : H →L[ℂ] H),
        IsDualCommutantBasicConstruction N (M 0) C₁' (e 0) 4 ED₁ e₁ →
        ¬ HasHigherRelCommBasis N M e₁) ∧
      (∀ K : ℕ, ∃ w : H →L[ℂ] H, w ∈ N.commutant ∧ w ∈ M (K + 1) ∧ w ≠ 0 ∧
        ∀ mu : H →L[ℂ] H, mu ∈ N.commutant → mu ∈ M K → EDual (w * star mu) = 0) ∧
      (∃ P : ℕ → H →L[ℂ] H, (∀ k : ℕ, IsCanonicalLevelProjection N (M k) eDual (P k)) ∧
        tr (P 0) = (1 : ℂ) / 4 ∧
        ∀ k : ℕ, 1 ≤ k → tr (P k) = 1 - ((1 : ℂ) / 2) ^ (k + 1)) := by
  rcases dTower_irr (1 : ℤ) one_ne_zero with ⟨hT, hTun, hirr⟩
  let Nsub := dQ (1 : ℤ) 0; let N := dQ (1 : ℤ) 1; let M k := dQ (1 : ℤ) (k + 2)
  let E (k : ℕ) : DOp ℤ → DOp ℤ := dE (k + 1); let e (k : ℕ) : DOp ℤ := dEj (k + 1)
  rcases tunnel_induces_dualBasicConstruction hT hTun with ⟨EDual, _, hDual, _, _, _, _, _⟩
  have hP0 := dTower_P0 hT hTun hirr
  have hPk : ∀ k, 1 ≤ k → ∃ Pk, IsCanonicalLevelProjection N (M k) (dEj 0) Pk ∧
      dTr Pk = 1 - ((1 : ℂ) / 2) ^ (k + 1) := fun k hk => dSlice_lt (1 : ℤ) hk fun g hg => by
    rw [zsmul_one, zsmul_one, dChgZ_cons, dChgZ_cons,
      (dSubChgZ_eq_max_iff k (dGMax k)).mpr rfl] at hg
    simp only [bval] at hg; have := (dSubChgZ_bounds k g).2; push_cast at hg this; omega
  let P : ℕ → DOp ℤ := fun k =>
    if hk : 1 ≤ k then Classical.choose (hPk k hk) else dEj 0
  have hPs : (∀ k, IsCanonicalLevelProjection N (M k) (dEj 0) (P k)) ∧
      dTr (P 0) = (1 : ℂ) / 4 ∧ ∀ k, 1 ≤ k → dTr (P k) = 1 - ((1 : ℂ) / 2) ^ (k + 1) :=
    ⟨fun k => if hk : 1 ≤ k then by simpa only [P, dif_pos hk] using (hPk k hk).choose_spec.1
        else by rw [show P k = dEj 0 from dif_neg hk, show k = 0 by omega]; exact hP0.1,
      by simpa only [P, dif_neg (by omega : ¬ 1 ≤ 0)] using hP0.2,
      fun k hk => by simpa only [P, dif_pos hk] using (hPk k hk).choose_spec.2⟩
  have hno_lvl : ∀ k, ¬ HasLevelRelCommBasis N M (dEj 0) k := fun k =>
    canonical_proj_noBasis (hT.2.2.2.2.1 k).1 (hPs.1 k).2.2.2
      (if hk : 1 ≤ k then by
        rw [hPs.2.2 k hk, one_div]; intro he
        exact pow_ne_zero (k + 1) (inv_ne_zero (two_ne_zero' ℂ)) (by linear_combination -he)
      else by
        have htk : dTr (P k) = (1 : ℂ) / 4 := by rw [show k = 0 by omega]; exact hPs.2.1
        rw [htk]; norm_num)
  have hno_high : ¬ HasHigherRelCommBasis N M (dEj 0) := by
    rintro ⟨m, mu, hbas, hmem⟩
    choose kf hkf using hmem
    exact hno_lvl ((univ : Finset (Fin m)).sup kf) ⟨m, mu, hbas, fun j =>
      ⟨(hkf j).1, tower_mono hT (le_sup (f := kf) (mem_univ j)) (hkf j).2⟩⟩
  have hno_any : ∀ C₁' ED₁ e₁, IsDualCommutantBasicConstruction N (M 0) C₁' (e 0) 4 ED₁ e₁ →
      ¬ HasHigherRelCommBasis N M e₁ := fun C₁' ED₁ e₁ hD₁ => mt
    ((level_relCommBasis_tfae hT hTun hDual.2.1 (⟨fun _ => ⟨N.commutant.one_mem, (M 0).one_mem⟩,
      fun x hxN hxM => by
        rcases hirr x hxN hxM with ⟨c, rfl⟩
        simp [hDual.1.1.2.2.1 _ ((M 0).commutant.smul_mem (M 0).commutant.one_mem c)]⟩ :
      IsSliceRightBasis N (M 0) EDual (fun _ : Fin 1 => (1 : DOp ℤ)))).2.2.2.2.2.2.2
      C₁' ED₁ e₁ hD₁).2.mp hno_high
  have hwit : ∀ K : ℕ, ∃ w : DOp ℤ, w ∈ N.commutant ∧ w ∈ M (K + 1) ∧ w ≠ 0 ∧
      ∀ mu, mu ∈ N.commutant → mu ∈ M K → EDual (w * star mu) = 0 := fun K => by
    let g0 : Fin K → Bool := dGMax K
    have hg0_max : dSubChgZ K g0 = ((K / 2 : ℕ) : ℤ) := (dSubChgZ_eq_max_iff K g0).mpr rfl
    have hg0_min : dSubChgZ K (dBar g0) = -(((K + 1) / 2 : ℕ) : ℤ) := by
      have hb : ∀ u : Bool, bval (!u) = 1 - bval u := fun u => by cases u <;> rfl
      have hsm : ∀ n : ℕ, (∑ j : Fin n, sgnPow (j.1 + 2)) = if n % 2 = 0 then 0 else -1 := by
        intro n; induction n with
        | zero => simp
        | succ m ih =>
          rw [Fin.sum_univ_castSucc]; simp only [Fin.val_castSucc, Fin.val_last, ih]
          by_cases hm : m % 2 = 0
          · rw [if_pos hm, show sgnPow (m + 2) = -1 from if_pos (by omega),
              if_neg (show (m + 1) % 2 ≠ 0 by omega)]; omega
          · rw [if_neg hm, show sgnPow (m + 2) = 1 from if_neg (by omega),
              if_pos (show (m + 1) % 2 = 0 by omega)]; omega
      rw [show dSubChgZ K (dBar g0) = (∑ j : Fin K, sgnPow (j.1 + 2)) - dSubChgZ K g0 by
        simp [dSubChgZ, dBar, hb, mul_sub, sum_sub_distrib], hsm K, hg0_max]
      by_cases hK : K % 2 = 0 <;> simp [hK] <;> omega
    let snC u (g : Fin K → Bool) c : Fin (K + 2) → Bool := Fin.snoc (dCons u g) c
    have hcs u g c : dChgZ (K + 2) (snC u g c) = bval u + dSubChgZ K g + sgnPow (K + 2) * bval c :=
      by simp [snC, dChgZ, Fin.sum_univ_castSucc, ← dChgZ_cons]
    have hbs : ∀ u g c, dBar (snC u g c) = snC (!u) (dBar g) (!c) := fun _ _ _ =>
      funext fun m => Fin.lastCases (by simp [dBar, snC])
        (fun i => by simp only [dBar, snC, Fin.snoc_castSucc]; cases i using Fin.cases <;> rfl) m
    have h0s : ∀ u g c, snC u g c 0 = u := fun _ _ _ => by
      change Fin.snoc _ _ (0 : Fin (K + 1)).castSucc = _; simp [dCons]
    let p1 := if K % 2 = 0 then snC false (dBar g0) false else snC true g0 false
    let p2 := if K % 2 = 0 then snC true (dBar g0) true else snC false g0 true
    have hp12 : dChg (1 : ℤ) (K + 2) p2 = dChg (1 : ℤ) (K + 2) p1 := by
      simp only [dChg_eq_zsmul, zsmul_one, p1, p2]
      by_cases hK : K % 2 = 0
      · simp [hK, hcs, sgnPow, show (K + 2) % 2 = 0 by omega, bval]
      · simp [hK, hcs, show sgnPow (K + 2) = 1 from if_neg (by omega), bval]; ring
    have hforce : ∀ (a b : Fin (K + 1) → Bool) (c : Bool), dChgZ (K + 1) a = dChgZ (K + 1) b →
        (Fin.snoc a c = p1 → p2 0 ≠ b 0) ∧ (Fin.snoc a c = dBar p1 → (dBar p2) 0 ≠ b 0) := by
      intro a b c hab
      have hba : dChgZ (K + 1) b = bval (b 0) + dSubChgZ K (fun j => b j.succ) := by
        conv_lhs => rw [show b = dCons (b 0) fun j => b j.succ from
          funext fun i => by cases i using Fin.cases <;> rfl]
        exact dChgZ_cons _ _
      rcases dSubChgZ_bounds K (fun j => b j.succ) with ⟨hblo, hbhi⟩
      have hsi : ∀ (x y : Fin (K + 1) → Bool) (c₁ c₂ : Bool),
          (Fin.snoc x c₁ : Fin (K + 2) → Bool) = Fin.snoc y c₂ → x = y := fun x y c₁ c₂ h =>
        funext fun i => by
          have hi := congr_fun h i.castSucc; simp only [Fin.snoc_castSucc] at hi; exact hi
      have hdb : dBar (dBar g0) = g0 := funext fun _ => Bool.not_not _
      by_cases hK : K % 2 = 0 <;>
        simp only [p1, p2, hK, ↓reduceIte, hbs, Bool.not_false, Bool.not_true, h0s, hdb] <;>
        exact ⟨fun h1 => by rw [hsi _ _ _ _ h1, dChgZ_cons, hba] at hab; cases hb0 : b 0 <;>
            simp [hb0, bval, hg0_min, hg0_max] at hab ⊢; omega,
          fun h2 => by rw [hsi _ _ _ _ h2, dChgZ_cons, hba] at hab; cases hb0 : b 0 <;>
            simp [hb0, bval, hg0_min, hg0_max] at hab ⊢; omega⟩
    have hED_off : ∀ p q : Fin (K + 2) → Bool, p 0 ≠ q 0 →
        EDual (dMU (Rot := ℤ) (K + 2) p q) = 0 := fun p q hpq => by
      have hm := dMatU_mem_Ncomm (1 : ℤ) (K + 2) p q
      refine hDual.1.2.2.2.2.2.2.2.1 _ (hDual.1.1.2.1 _ hm) ?_
      rw [← hDual.1.2.2.2.2.2.2.1 (dMU (K + 2) p q) hm]
      have hspl : ∀ (m : ℕ) (a b : Fin (m + 1) → Bool), ∃ R : DOp ℤ,
          dMU (Rot := ℤ) (m + 1) a b = dM 1 (a 0) (b 0) * R ∧ dEj 0 * R = R * dEj 0 := by
        intro m; induction m with
        | zero => exact fun a b => ⟨1, by simp [dMU, Fin.last], by simp⟩
        | succ m ih =>
          intro a b; rcases ih (fun i => a i.castSucc) (fun i => b i.castSucc) with ⟨R, hR, hcR⟩
          refine ⟨R * dM (m + 2) (a (Fin.last _)) (b (Fin.last _)),
            by change dMU (m + 1) _ _ * _ = _; rw [hR, mul_assoc]; rfl, ?_⟩
          have hcm : dEj (Rot := ℤ) 0 * dM (m + 2) (a (Fin.last _)) (b (Fin.last _)) =
              dM (m + 2) (a (Fin.last _)) (b (Fin.last _)) * dEj 0 := by
            simp only [dEj, smul_mul_assoc, mul_smul_comm, sum_mul, mul_sum]
            exact congr_arg _ (sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by
              rw [mul_assoc, dM_comm_ne (by omega), ← mul_assoc, dM_comm_ne (by omega), mul_assoc])
          rw [← mul_assoc, hcR, mul_assoc, hcm, ← mul_assoc]
      rcases hspl (K + 1) p q with ⟨R, hR, hcR⟩
      have he0 : dEj (Rot := ℤ) 0 * dM 1 (p 0) (q 0) * dEj 0 = 0 := by
        have ht : ∀ a b c d : Bool,
            dM (Rot := ℤ) 0 a b * dM 1 a b * dM 1 (p 0) (q 0) * (dM 0 c d * dM 1 c d) = 0 :=
          fun a b c d => by
            rw [mul_assoc (dM 0 a b), dM_mul_same]; split_ifs with h1
            · rw [← mul_assoc _ (dM 0 c d), mul_assoc (dM 0 a b), dM_comm_ne (by omega),
                ← mul_assoc (dM 0 a b), dM_mul_same]; split_ifs with h2
              · rw [mul_assoc, dM_mul_same, if_neg fun h3 => hpq (h1.symm.trans (h2.trans h3.symm)),
                  mul_zero]
              · simp
            · simp
        simp only [dEj, smul_mul_assoc, mul_smul_comm, sum_mul, mul_sum]
        simp only [mul_assoc, show ∀ a b c d : Bool,
          dM (Rot := ℤ) 0 a b * (dM 1 a b * (dM 1 (p 0) (q 0) * (dM 0 c d * dM 1 c d))) = 0 from
          fun a b c d => by simpa only [mul_assoc] using ht a b c d,
          sum_const_zero, smul_zero]
      rw [hR, ← mul_assoc (dEj 0), mul_assoc (dEj 0 * _), ← hcR, ← mul_assoc, he0, zero_mul]
    let w : DOp ℤ := dMU (K + 2) p2 p1 + dMU (K + 2) (dBar p2) (dBar p1)
    rcases dPair_mem_relComm (1 : ℤ) p2 p1 hp12 with ⟨hwN, hwM⟩
    have hw_ne : w ≠ 0 := fun h0 => by
      have hnf : p1 ≠ dBar p1 := fun he => by
        have := congr_fun he 0; dsimp only [dBar] at this; cases p1 0 <;> simp at this
      have hm : w * star w = dMU (K + 2) p2 p2 + dMU (K + 2) (dBar p2) (dBar p2) := by
        simp [w, star_add, dMatU_star, add_mul, mul_add, dMatU_mul, hnf, hnf.symm]
      have ht0 : dTr (dM (Rot := ℤ) 0 false false * (w * star w)) = 0 := by rw [h0]; simp [dTr]
      rw [hm, mul_add, show ∀ A B : DOp ℤ, dTr (A + B) = dTr A + dTr B
          from fun _ _ => inner_add_right _ _ _, dTr_diag, dTr_diag, ← two_mul] at ht0
      exact mul_ne_zero two_ne_zero (pow_ne_zero _ (inv_ne_zero two_ne_zero)) ht0
    refine ⟨w, hwN, hwM, hw_ne, fun mu hmuN hmuM => ?_⟩
    rcases dRelComm_eq_mat (1 : ℤ) (K + 1) (vna_star hmuN) (vna_star hmuM) with
      ⟨S, hSc, _, hmu_eq⟩
    have hws : ∀ a : Fin (K + 1) → Bool,
        w * ∑ b : Fin (K + 1) → Bool, S a b • dMU (K + 1) a b ∈ N.commutant := fun a =>
      N.commutant.mul_mem hwN (sm_vna _ _ _ fun b _ =>
        N.commutant.smul_mem (dMatU_mem_Ncomm (1 : ℤ) (K + 1) a b) _)
    rw [hmu_eq, mul_sum, condExp_sum hDual.1.1 _ _ fun a _ => hws a]
    refine sum_eq_zero fun a _ => ?_
    rw [mul_sum, condExp_sum hDual.1.1 _ _ fun b _ =>
      N.commutant.mul_mem hwN (N.commutant.smul_mem (dMatU_mem_Ncomm (1 : ℤ) (K + 1) a b) _)]
    refine sum_eq_zero fun b _ => ?_
    rw [mul_smul_comm, hDual.1.1.2.2.2.2.1 _ _
      (N.commutant.mul_mem hwN (dMatU_mem_Ncomm (1 : ℤ) (K + 1) a b))]
    by_cases hS0 : S a b = 0
    · simp [hS0]
    · have hab : dChgZ (K + 1) a = dChgZ (K + 1) b := by
        simpa [dChg_eq_zsmul] using not_not.mp fun h => hS0 (hSc a b h)
      have hemb : dMU (Rot := ℤ) (K + 1) a b =
          ∑ c : Bool, dMU (K + 2) (Fin.snoc (α := fun _ => Bool) a c)
            (Fin.snoc (α := fun _ => Bool) b c) := by
        trans dMU (Rot := ℤ) (K + 1) a b * (dM (K + 2) false false + dM (K + 2) true true)
        · rw [dM_id, mul_one]
        · simp only [sum_bool, dMU, Fin.snoc_castSucc, Fin.snoc_last, mul_add]
          exact add_comm _ _
      rw [hemb, mul_sum, condExp_sum hDual.1.1 _ _ fun c _ =>
        N.commutant.mul_mem hwN (dMatU_mem_Ncomm (1 : ℤ) (K + 2) _ _)]
      suffices hz : ∀ c : Bool, EDual (w * dMU (K + 2)
          (Fin.snoc (α := fun _ => Bool) a c) (Fin.snoc (α := fun _ => Bool) b c)) = 0 by
        rw [sum_eq_zero fun c _ => hz c, smul_zero]
      intro c
      have hb0 : (Fin.snoc (α := fun _ => Bool) b c) 0 = b 0 := by
        exact Fin.snoc_castSucc (α := fun _ => Bool) c b 0
      have hm_sn : dMU (Rot := ℤ) (K + 2) (Fin.snoc (α := fun _ => Bool) a c)
          (Fin.snoc (α := fun _ => Bool) b c) ∈ N.commutant :=
        dMatU_mem_Ncomm (1 : ℤ) (K + 2) _ _
      dsimp only [w]
      rw [add_mul,
        hDual.1.1.2.2.2.1 _ (N.commutant.mul_mem (dMatU_mem_Ncomm (1 : ℤ) (K + 2) p2 p1) hm_sn)
          _ (N.commutant.mul_mem (dMatU_mem_Ncomm (1 : ℤ) (K + 2) (dBar p2) (dBar p1)) hm_sn),
        dMatU_mul, dMatU_mul]
      have hf := hforce a b c hab
      have ht1 : EDual (if p1 = Fin.snoc a c then
          dMU (Rot := ℤ) (K + 2) p2 (Fin.snoc b c) else 0) = 0 := by
        split_ifs with h1
        · exact hED_off _ _ (by rw [hb0]; exact hf.1 h1.symm)
        · exact condExp_zero hDual.1.1
      have ht2 : EDual (if dBar p1 = Fin.snoc a c then
          dMU (Rot := ℤ) (K + 2) (dBar p2) (Fin.snoc b c) else 0) = 0 := by
        split_ifs with h2
        · exact hED_off _ _ (by rw [hb0]; exact hf.2 h2.symm)
        · exact condExp_zero hDual.1.1
      rw [ht1, ht2, add_zero]
  exact ⟨L2 (DIdx ℤ), inferInstance, inferInstance, inferInstance, Nsub, N, M, dTr, E, e,
    dE 0, EDual, dEj 0, hT, hTun, hDual, hirr, hno_high, hno_any, hwit, P, hPs⟩

/-- **Theorem 6 (Disproof of the general MathOverflow #322569 question).**
The proposition `mathoverflow_322569` is false. -/
theorem not_mathoverflow_322569 : ¬ mathoverflow_322569 := fun h => by
  rcases exists_irreducible_index_four_counterexample with
    ⟨H, hN, hI, hC, Nsub, N, M, tr, E, e, _, EDual, eDual, hT, _, hDual, _, hno, _, _, _⟩
  exact hno (@h H hN hI hC N M tr E e 4 Nsub.commutant EDual eDual hT hDual)
end DihedralTower

/-! ## Part III: Index-`6` `A_4 > C_2` subgroup subfactor tower -/

section SubgroupA4C2
open Complex (conj_ofReal ofReal ofReal_add ofReal_mul ofReal_natCast ofReal_ne_zero ofReal_neg
  ofReal_one ofReal_sum ofReal_zero star_def)
open Finset hiding sum_apply card_fin
open Fintype (sum_prod_type sum_sum_type sum_bool card_fin)
open Real (sqrt mul_self_sqrt)
open Finsupp (update update_apply)
open Equiv (prodCongr sumCongr mulLeft addRight)
open Function (support Injective)
private abbrev MBas (N : ℕ) : Type := Fin N × Fin N
private def A4 : Type := Fin 3 × Fin 4
private instance instFintypeA4 : Fintype A4 := (inferInstance : Fintype (Fin 3 × Fin 4))
private instance instDecEqA4 : DecidableEq A4 := (inferInstance : DecidableEq (Fin 3 × Fin 4))
private def kXor (a b : Fin 4) : Fin 4 := if ha : a.1 = 0 then b else if hb : b.1 = 0 then a else if
  hab : a = b then 0
  else ⟨6 - a.1 - b.1, by have : a.1 ≠ b.1 := fun h => hab (Fin.ext h); omega⟩
private def rotK (r : Fin 3) (m : Fin 4) : Fin 4 :=
  if m.1 = 0 then 0 else ⟨1 + (m.1 - 1 + r.1) % 3, by omega⟩
private def a4Mul (g h : A4) : A4 := (g.1 + h.1, kXor (rotK (-h.1) g.2) h.2)
private def a4Inv (g : A4) : A4 := (-g.1, rotK g.1 g.2)
private def a4Pow : ℕ → A4 → A4
  | 0, _ => (0, 0)
  | n + 1, g => a4Mul (a4Pow n g) g
private instance instGroupA4 : Group A4 where
  mul := a4Mul
  one := (0, 0)
  inv := a4Inv
  div g h := a4Mul g (a4Inv h)
  div_eq_mul_inv _ _ := rfl
  npow := a4Pow
  npow_zero _ := rfl
  npow_succ _ _ := rfl
  zpow n g := match n with
    | Int.ofNat k => a4Pow k g
    | Int.negSucc k => a4Inv (a4Pow (k + 1) g)
  zpow_zero' _ := rfl
  zpow_succ' _ _ := rfl
  zpow_neg' _ _ := rfl
  one_mul := by rintro ⟨r, m⟩; fin_cases r <;> fin_cases m <;> rfl
  mul_one := by rintro ⟨r, m⟩; fin_cases r <;> fin_cases m <;> rfl
  mul_assoc := by
    rintro ⟨r₁, m₁⟩ ⟨r₂, m₂⟩ ⟨r₃, m₃⟩
    refine Prod.ext (add_assoc r₁ r₂ r₃) ?_
    change kXor (rotK (-r₃) (kXor (rotK (-r₂) m₁) m₂)) m₃ =
      kXor (rotK (-(r₂ + r₃)) m₁) (kXor (rotK (-r₃) m₂) m₃)
    have hrr : ∀ (a b : Fin 3) (m : Fin 4), rotK a (rotK b m) = rotK (b + a) m := by
      intro a b m; fin_cases a <;> fin_cases b <;> fin_cases m <;> rfl
    have hrk : ∀ (a : Fin 3) (x y : Fin 4), rotK a (kXor x y) = kXor (rotK a x) (rotK a y) := by
      intro a x y; fin_cases a <;> fin_cases x <;> fin_cases y <;> rfl
    have hka : ∀ x y z : Fin 4, kXor (kXor x y) z = kXor x (kXor y z) := by
      intro x y z; fin_cases x <;> fin_cases y <;> fin_cases z <;> rfl
    rw [hrk, hrr, hka, show -r₂ + -r₃ = -(r₂ + r₃) by abel]
  inv_mul_cancel := by rintro ⟨r, m⟩; fin_cases r <;> fin_cases m <;> rfl
private abbrev SGamma : Type := FGrp (OrbAlpha A4)
private abbrev SIdx : Type := SGamma × MBas 12 × (ℕ →₀ MBas 6)
private noncomputable instance instDecEqSIdx : DecidableEq SIdx :=
  show DecidableEq (SGamma × MBas 12 × (ℕ →₀ MBas 6)) from inferInstance
end SubgroupA4C2
end Mathoverflow322569

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_322569.main) :=
  Mathoverflow322569.not_mathoverflow_322569

end
