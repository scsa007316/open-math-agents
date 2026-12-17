import OMAReductions.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H3_R1_H1_R1_H2_R1_H4_R1
import Mathlib

/-!
Proof of OMA.R_Erdos114_erdos_114_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1.H1
(exterior inverse expansion and fibre-average identity eq:curvature-fibre-average for G = P 1
on rho > 1):
1. Forward Moebius ODE uniqueness for the critical-value polynomial C_{P(s)} on [0, 1], showing
   every critical value of G = P 1 lies in closedBall 0 1.
2. Global holomorphic exterior branch phi on ball 0 1 solving u^n G(phi(u) / u) = 1 with phi(0) = 1,
   constructed by maximal-radius continuation, local implicit function theorem, and radial projection.
3. Nonvanishing derivative factor psi(u) = phi(u) - u phi'(u), holomorphic logarithm and square root
   g(u) = 1 + sum_{j >= 2} h_j u^j on ball 0 1, and distinctness of the n fibre roots.
-/

namespace Erdos114H1Proof

namespace Part2Exterior

open Polynomial Metric Set Filter Topology Finset

section InvertedPoly

/-- Homogenized polynomial H(u, v) = u^n G(v / u) = sum_{k=0}^n a_k u^{n-k} v^k. -/
noncomputable def Hpoly (n : ℕ) (G : ℂ[X]) (u v : ℂ) : ℂ :=
  ∑ k ∈ Finset.range (n + 1), G.coeff k * u ^ (n - k) * v ^ k

noncomputable def Hpoly_u (n : ℕ) (G : ℂ[X]) (u v : ℂ) : ℂ :=
  ∑ k ∈ Finset.range (n + 1), G.coeff k * ((n - k : ℕ) : ℂ) * u ^ (n - k - 1) * v ^ k

noncomputable def Hpoly_v (n : ℕ) (G : ℂ[X]) (u v : ℂ) : ℂ :=
  ∑ k ∈ Finset.range (n + 1), G.coeff k * u ^ (n - k) * ((k : ℂ) * v ^ (k - 1))

lemma Hpoly_zero {n : ℕ} {G : ℂ[X]} (hGm : G.Monic) (hGd : G.natDegree = n) (v : ℂ) :
    Hpoly n G 0 v = v ^ n := by
  unfold Hpoly
  rw [Finset.sum_eq_single n]
  · have hc : G.coeff n = 1 := by rw [← hGd]; exact hGm.leadingCoeff
    simp [hc]
  · intro k hk hne
    have hlt : k < n := by
      have := Finset.mem_range.mp hk
      omega
    have hpos : 0 < n - k := by omega
    rw [zero_pow hpos.ne', mul_zero, zero_mul]
  · intro h; exact absurd (Finset.mem_range.mpr (Nat.lt_succ_self n)) h

lemma Hpoly_v_zero {n : ℕ} {G : ℂ[X]} (hGm : G.Monic) (hGd : G.natDegree = n) (v : ℂ) :
    Hpoly_v n G 0 v = (n : ℂ) * v ^ (n - 1) := by
  unfold Hpoly_v
  rw [Finset.sum_eq_single n]
  · have hc : G.coeff n = 1 := by rw [← hGd]; exact hGm.leadingCoeff
    simp [hc]
  · intro k hk hne
    have hlt : k < n := by
      have := Finset.mem_range.mp hk
      omega
    have hpos : 0 < n - k := by omega
    rw [zero_pow hpos.ne', mul_zero, zero_mul]
  · intro h; exact absurd (Finset.mem_range.mpr (Nat.lt_succ_self n)) h

lemma Hpoly_eq_mul_eval {n : ℕ} {G : ℂ[X]} (hGd : G.natDegree = n)
    {u : ℂ} (hu : u ≠ 0) (v : ℂ) :
    Hpoly n G u v = u ^ n * G.eval (v / u) := by
  unfold Hpoly
  rw [Polynomial.eval_eq_sum_range' (by omega : G.natDegree < n + 1), Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k hk
  have hle : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  rw [div_pow]
  have hpow : u ^ n = u ^ (n - k) * u ^ k := by rw [← pow_add, Nat.sub_add_cancel hle]
  have huk : u ^ k ≠ 0 := pow_ne_zero k hu
  rw [hpow]
  field_simp [huk]

lemma eval_derivative_eq_sum {n : ℕ} {G : ℂ[X]} (hGd : G.natDegree = n) (x : ℂ) :
    G.derivative.eval x = ∑ k ∈ Finset.range (n + 1), G.coeff k * ((k : ℂ) * x ^ (k - 1)) := by
  have h1 : HasDerivAt (fun z : ℂ => G.eval z) (G.derivative.eval x) x := G.hasDerivAt x
  have h2 : HasDerivAt (fun z : ℂ => ∑ k ∈ Finset.range (n + 1), G.coeff k * z ^ k)
      (∑ k ∈ Finset.range (n + 1), G.coeff k * ((k : ℂ) * x ^ (k - 1))) x :=
    HasDerivAt.fun_sum (u := Finset.range (n + 1))
      (A := fun k z => G.coeff k * z ^ k)
      (A' := fun k => G.coeff k * ((k : ℂ) * x ^ (k - 1)))
      (fun k _ => (hasDerivAt_pow k x).const_mul (G.coeff k))
  have heq : (fun z : ℂ => G.eval z) = (fun z : ℂ => ∑ k ∈ Finset.range (n + 1), G.coeff k * z ^ k) := by
    ext z
    exact Polynomial.eval_eq_sum_range' (by omega : G.natDegree < n + 1) z
  rw [heq] at h1
  exact h1.unique h2

lemma Hpoly_v_eq_mul_deriv {n : ℕ} (hn : 1 ≤ n) {G : ℂ[X]} (hGd : G.natDegree = n)
    {u : ℂ} (hu : u ≠ 0) (v : ℂ) :
    Hpoly_v n G u v = u ^ (n - 1) * G.derivative.eval (v / u) := by
  unfold Hpoly_v
  rw [eval_derivative_eq_sum hGd, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k hk
  have hle : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  rcases Nat.eq_zero_or_pos k with rfl | hk_pos
  · simp
  · rw [div_pow]
    have hpow : u ^ (n - 1) = u ^ (n - k) * u ^ (k - 1) := by
      rw [← pow_add]
      congr 1
      omega
    have huk : u ^ (k - 1) ≠ 0 := pow_ne_zero (k - 1) hu
    rw [hpow]
    field_simp [huk]

lemma Hpoly_v_ne_zero_of_eq_one {n : ℕ} (hn : 2 ≤ n) {G : ℂ[X]}
    (hGm : G.Monic) (hGd : G.natDegree = n)
    (hGcrit : ∀ x : ℂ, G.derivative.IsRoot x → ‖G.eval x‖ ≤ 1)
    {u v : ℂ} (hu : u ∈ ball (0 : ℂ) 1) (hH : Hpoly n G u v = 1) :
    Hpoly_v n G u v ≠ 0 := by
  by_cases hu0 : u = 0
  · subst hu0
    rw [Hpoly_zero hGm hGd] at hH
    rw [Hpoly_v_zero hGm hGd]
    have hv0 : v ≠ 0 := by
      intro hv
      rw [hv, zero_pow (by omega)] at hH
      exact zero_ne_one hH
    exact mul_ne_zero (Nat.cast_ne_zero.mpr (by omega)) (pow_ne_zero _ hv0)
  · rw [Hpoly_eq_mul_eval hGd hu0] at hH
    rw [Hpoly_v_eq_mul_deriv (by omega) hGd hu0]
    refine mul_ne_zero (pow_ne_zero _ hu0) ?_
    intro hroot
    have hle : ‖G.eval (v / u)‖ ≤ 1 := hGcrit (v / u) hroot
    have hu_lt : ‖u‖ < 1 := by simpa [mem_ball_zero_iff] using hu
    have hu_pos : 0 < ‖u‖ := norm_pos_iff.mpr hu0
    have hnorm := congr_arg norm hH
    rw [norm_mul, norm_pow, norm_one] at hnorm
    have hpow_lt : ‖u‖ ^ n < 1 := pow_lt_one₀ hu_pos.le hu_lt (by omega)
    have hprod_lt : ‖u‖ ^ n * ‖G.eval (v / u)‖ < 1 := by
      calc ‖u‖ ^ n * ‖G.eval (v / u)‖ ≤ ‖u‖ ^ n * 1 :=
            mul_le_mul_of_nonneg_left hle (pow_nonneg hu_pos.le n)
        _ = ‖u‖ ^ n := mul_one _
        _ < 1 := hpow_lt
    linarith

lemma hasStrictFDerivAt_Hpoly (n : ℕ) (G : ℂ[X]) (u₀ v₀ : ℂ) :
    HasStrictFDerivAt (fun p : ℂ × ℂ => Hpoly n G p.1 p.2)
      (Hpoly_u n G u₀ v₀ • ContinuousLinearMap.fst ℂ ℂ ℂ +
        Hpoly_v n G u₀ v₀ • ContinuousLinearMap.snd ℂ ℂ ℂ) (u₀, v₀) := by
  have hterm : ∀ k ∈ Finset.range (n + 1),
      HasStrictFDerivAt (fun p : ℂ × ℂ => G.coeff k * p.1 ^ (n - k) * p.2 ^ k)
        ((G.coeff k * ((n - k : ℕ) : ℂ) * u₀ ^ (n - k - 1) * v₀ ^ k) •
            ContinuousLinearMap.fst ℂ ℂ ℂ +
          (G.coeff k * u₀ ^ (n - k) * ((k : ℂ) * v₀ ^ (k - 1))) •
            ContinuousLinearMap.snd ℂ ℂ ℂ) (u₀, v₀) := by
    intro k _
    have h1 := (hasStrictDerivAt_pow (n - k) u₀).comp_hasStrictFDerivAt (u₀, v₀)
      (hasStrictFDerivAt_fst (𝕜 := ℂ) (E := ℂ) (F := ℂ) (p := (u₀, v₀)))
    have h2 := (hasStrictDerivAt_pow k v₀).comp_hasStrictFDerivAt (u₀, v₀)
      (hasStrictFDerivAt_snd (𝕜 := ℂ) (E := ℂ) (F := ℂ) (p := (u₀, v₀)))
    have h1c := h1.const_mul (G.coeff k)
    have hmul := h1c.mul h2
    refine hmul.congr_fderiv ?_
    apply ContinuousLinearMap.ext
    rintro ⟨du, dv⟩
    simp only [FunLike.coe_add, FunLike.coe_smul, ContinuousLinearMap.coe_fst',
      ContinuousLinearMap.coe_snd', Pi.add_apply, Pi.smul_apply, smul_eq_mul, Function.comp_apply]
    ring
  have hsum := HasStrictFDerivAt.fun_sum hterm
  refine hsum.congr_fderiv ?_
  apply ContinuousLinearMap.ext
  rintro ⟨du, dv⟩
  simp only [FunLike.coe_sum, FunLike.coe_add, FunLike.coe_smul,
    ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd',
    Finset.sum_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Hpoly_u, Hpoly_v,
    Finset.sum_add_distrib, Finset.sum_mul]

/-- Invertible lower-triangular linear map (du, dv) ↦ (du, a * du + b * dv) when b ≠ 0. -/
noncomputable def lowerTriCLE (a b : ℂ) (hb : b ≠ 0) : (ℂ × ℂ) ≃L[ℂ] (ℂ × ℂ) where
  toFun p := (p.1, a * p.1 + b * p.2)
  invFun p := (p.1, b⁻¹ * (p.2 - a * p.1))
  map_add' p q := by
    ext
    · simp
    · simp; ring
  map_smul' c p := by
    ext
    · simp
    · simp; ring
  left_inv p := by
    ext
    · rfl
    · dsimp; field_simp [hb]; ring
  right_inv p := by
    ext
    · rfl
    · dsimp; field_simp [hb]; ring
  continuous_toFun :=
    continuous_fst.prodMk ((continuous_const.mul continuous_fst).add (continuous_const.mul continuous_snd))
  continuous_invFun :=
    continuous_fst.prodMk (continuous_const.mul (continuous_snd.sub (continuous_const.mul continuous_fst)))

/-- Invertible scalar multiplication CLE on ℂ. -/
noncomputable def mulCLE (c : ℂ) (hc : c ≠ 0) : ℂ ≃L[ℂ] ℂ where
  toFun z := c * z
  invFun z := c⁻¹ * z
  map_add' x y := mul_add c x y
  map_smul' a x := by simp [smul_eq_mul]; ring
  left_inv z := by dsimp; field_simp [hc]
  right_inv z := by dsimp; field_simp [hc]
  continuous_toFun := continuous_const.mul continuous_id
  continuous_invFun := continuous_const.mul continuous_id

lemma hasStrictFDerivAt_Phi (n : ℕ) (G : ℂ[X]) (u₀ v₀ : ℂ) (hb : Hpoly_v n G u₀ v₀ ≠ 0) :
    HasStrictFDerivAt (fun p : ℂ × ℂ => (p.1, Hpoly n G p.1 p.2))
      ((lowerTriCLE (Hpoly_u n G u₀ v₀) (Hpoly_v n G u₀ v₀) hb : (ℂ × ℂ) →L[ℂ] (ℂ × ℂ)))
      (u₀, v₀) := by
  have h := (hasStrictFDerivAt_fst (𝕜 := ℂ) (E := ℂ) (F := ℂ) (p := (u₀, v₀))).prodMk
    (hasStrictFDerivAt_Hpoly n G u₀ v₀)
  refine h.congr_fderiv ?_
  apply ContinuousLinearMap.ext
  rintro ⟨du, dv⟩
  ext <;> simp [lowerTriCLE]

/-- Local implicit function theorem for H(u, v) = 1 at any (u₀, v₀) with u₀ ∈ ball 0 1. -/
lemma exists_local_implicit {n : ℕ} (hn : 2 ≤ n) {G : ℂ[X]}
    (hGm : G.Monic) (hGd : G.natDegree = n)
    (hGcrit : ∀ x : ℂ, G.derivative.IsRoot x → ‖G.eval x‖ ≤ 1)
    {u₀ v₀ : ℂ} (hu₀ : u₀ ∈ ball (0 : ℂ) 1) (hH₀ : Hpoly n G u₀ v₀ = 1) :
    ∃ (δ ε : ℝ) (ψ : ℂ → ℂ),
      0 < δ ∧ 0 < ε ∧ ball u₀ δ ⊆ ball (0 : ℂ) 1 ∧
      ψ u₀ = v₀ ∧
      DifferentiableOn ℂ ψ (ball u₀ δ) ∧
      (∀ u ∈ ball u₀ δ, Hpoly n G u (ψ u) = 1) ∧
      (∀ u ∈ ball u₀ δ, ∀ v ∈ ball v₀ ε, Hpoly n G u v = 1 → v = ψ u) := by
  have hb : Hpoly_v n G u₀ v₀ ≠ 0 := Hpoly_v_ne_zero_of_eq_one hn hGm hGd hGcrit hu₀ hH₀
  let Φ : ℂ × ℂ → ℂ × ℂ := fun p => (p.1, Hpoly n G p.1 p.2)
  have hΦ := hasStrictFDerivAt_Phi n G u₀ v₀ hb
  let e := hΦ.toOpenPartialHomeomorph Φ
  have hsrc : (u₀, v₀) ∈ e.source := hΦ.mem_toOpenPartialHomeomorph_source
  have htgt : (u₀, (1 : ℂ)) ∈ e.target := by
    have h1 : Φ (u₀, v₀) = (u₀, 1) := Prod.ext rfl hH₀
    rw [← h1]
    exact e.map_source hsrc
  have hsrc_open : IsOpen e.source := e.open_source
  rw [Metric.isOpen_iff] at hsrc_open
  obtain ⟨r₁, hr₁_pos, hr₁_sub⟩ := hsrc_open (u₀, v₀) hsrc
  have htgt_open : IsOpen e.target := e.open_target
  rw [Metric.isOpen_iff] at htgt_open
  obtain ⟨r₂, hr₂_pos, hr₂_sub⟩ := htgt_open (u₀, (1 : ℂ)) htgt
  obtain ⟨r₃, hr₃_pos, hr₃_sub⟩ := Metric.isOpen_iff.mp isOpen_ball u₀ hu₀
  let δ := min (min r₁ r₂) r₃
  have hδ_pos : 0 < δ := lt_min (lt_min hr₁_pos hr₂_pos) hr₃_pos
  have hδ_sub : ball u₀ δ ⊆ ball (0 : ℂ) 1 :=
    (Metric.ball_subset_ball (min_le_right _ _)).trans hr₃_sub
  let ψ : ℂ → ℂ := fun u => (e.symm (u, (1 : ℂ))).2
  have hmem_tgt : ∀ u ∈ ball u₀ δ, (u, (1 : ℂ)) ∈ e.target := by
    intro u hu
    apply hr₂_sub
    rw [Metric.mem_ball, Prod.dist_eq, dist_self]
    have h1 : dist u u₀ < δ := Metric.mem_ball.mp hu
    exact max_lt (lt_of_lt_of_le h1 (le_trans (min_le_left _ _) (min_le_right _ _))) hr₂_pos
  have hsymm_eq : ∀ u ∈ ball u₀ δ, e.symm (u, (1 : ℂ)) = (u, ψ u) := by
    intro u hu
    have hri : Φ (e.symm (u, (1 : ℂ))) = (u, (1 : ℂ)) := e.right_inv (hmem_tgt u hu)
    have hfst : (e.symm (u, (1 : ℂ))).1 = u := congr_arg Prod.fst hri
    exact Prod.ext hfst rfl
  have hH_eq : ∀ u ∈ ball u₀ δ, Hpoly n G u (ψ u) = 1 := by
    intro u hu
    have hri : Φ (e.symm (u, (1 : ℂ))) = (u, (1 : ℂ)) := e.right_inv (hmem_tgt u hu)
    rw [hsymm_eq u hu] at hri
    exact congr_arg Prod.snd hri
  have hψ₀ : ψ u₀ = v₀ := by
    have h1 : e.symm (u₀, (1 : ℂ)) = (u₀, v₀) := by
      have h2 : Φ (u₀, v₀) = (u₀, 1) := Prod.ext rfl hH₀
      rw [← h2]
      exact e.left_inv hsrc
    exact congr_arg Prod.snd h1
  have hdiff : DifferentiableOn ℂ ψ (ball u₀ δ) := by
    intro u hu
    have hbu : u ∈ ball (0 : ℂ) 1 := hδ_sub hu
    have hbu_H : Hpoly n G u (ψ u) = 1 := hH_eq u hu
    have hbu_v : Hpoly_v n G u (ψ u) ≠ 0 := Hpoly_v_ne_zero_of_eq_one hn hGm hGd hGcrit hbu hbu_H
    have hΦu := hasStrictFDerivAt_Phi n G u (ψ u) hbu_v
    have hinv_fderiv : HasFDerivAt e.symm
        ((lowerTriCLE (Hpoly_u n G u (ψ u)) (Hpoly_v n G u (ψ u)) hbu_v).symm : (ℂ × ℂ) →L[ℂ] (ℂ × ℂ))
        (u, (1 : ℂ)) := by
      have hcont : ContinuousAt e.symm (u, (1 : ℂ)) :=
        e.continuousOn_symm.continuousAt (e.open_target.mem_nhds (hmem_tgt u hu))
      have hleft : ∀ᶠ y in nhds (u, (1 : ℂ)), Φ (e.symm y) = y := by
        filter_upwards [e.open_target.mem_nhds (hmem_tgt u hu)] with y hy
        exact e.right_inv hy
      have hΦu' : HasFDerivAt Φ
          ((lowerTriCLE (Hpoly_u n G u (ψ u)) (Hpoly_v n G u (ψ u)) hbu_v : (ℂ × ℂ) →L[ℂ] (ℂ × ℂ)))
          (e.symm (u, (1 : ℂ))) := by
        rw [hsymm_eq u hu]
        exact hΦu.hasFDerivAt
      exact hΦu'.of_local_left_inverse hcont hleft
    have hcomp : DifferentiableAt ℂ (fun w : ℂ => (e.symm (w, (1 : ℂ))).2) u := by
      have h1 : DifferentiableAt ℂ (fun w : ℂ => (w, (1 : ℂ))) u :=
        differentiableAt_id.prodMk (differentiableAt_const (1 : ℂ))
      have h2 : DifferentiableAt ℂ e.symm (u, (1 : ℂ)) := hinv_fderiv.differentiableAt
      exact (differentiableAt_snd (𝕜 := ℂ)).comp u (h2.comp u h1)
    exact hcomp.differentiableWithinAt
  have huniq : ∀ u ∈ ball u₀ δ, ∀ v ∈ ball v₀ r₁, Hpoly n G u v = 1 → v = ψ u := by
    intro u hu v hv hHuv
    have huv_src : (u, v) ∈ e.source := by
      apply hr₁_sub
      rw [Metric.mem_ball, Prod.dist_eq]
      exact max_lt
        (lt_of_lt_of_le (Metric.mem_ball.mp hu) (le_trans (min_le_left _ _) (min_le_left _ _)))
        (Metric.mem_ball.mp hv)
    have h1 : e.symm (u, (1 : ℂ)) = (u, v) := by
      have h2 : Φ (u, v) = (u, 1) := Prod.ext rfl hHuv
      rw [← h2]
      exact e.left_inv huv_src
    exact (congr_arg Prod.snd h1).symm
  exact ⟨δ, r₁, ψ, hδ_pos, hr₁_pos, hδ_sub, hψ₀, hdiff, hH_eq, huniq⟩

/-- Uniqueness of continuous solutions of H(u, φ u) = 1 on any connected open subset of ball 0 1. -/
lemma eqOn_of_Hpoly_eq_one {n : ℕ} (hn : 2 ≤ n) {G : ℂ[X]}
    (hGm : G.Monic) (hGd : G.natDegree = n)
    (hGcrit : ∀ x : ℂ, G.derivative.IsRoot x → ‖G.eval x‖ ≤ 1)
    {U : Set ℂ} (hU_open : IsOpen U) (hU_conn : IsPreconnected U) (hU_sub : U ⊆ ball (0 : ℂ) 1)
    {φ₁ φ₂ : ℂ → ℂ} (hφ₁_cont : ContinuousOn φ₁ U) (hφ₂_cont : ContinuousOn φ₂ U)
    (hφ₁_H : ∀ u ∈ U, Hpoly n G u (φ₁ u) = 1)
    (hφ₂_H : ∀ u ∈ U, Hpoly n G u (φ₂ u) = 1)
    {u₀ : ℂ} (hu₀ : u₀ ∈ U) (heq₀ : φ₁ u₀ = φ₂ u₀) :
    EqOn φ₁ φ₂ U := by
  let A : Set ℂ := {u ∈ U | φ₁ u = φ₂ u}
  have hA_open : IsOpen A := by
    rw [isOpen_iff_mem_nhds]
    intro u hu
    obtain ⟨huU, hueq⟩ := hu
    obtain ⟨δ, ε, ψ, hδ, hε, _, _, _, _, huniq⟩ :=
      exists_local_implicit hn hGm hGd hGcrit (hU_sub huU) (hφ₁_H u huU)
    have h1 : ContinuousAt φ₁ u := hφ₁_cont.continuousAt (hU_open.mem_nhds huU)
    have h2 : ContinuousAt φ₂ u := hφ₂_cont.continuousAt (hU_open.mem_nhds huU)
    have hmem1 : ∀ᶠ w in nhds u, φ₁ w ∈ ball (φ₁ u) ε :=
      h1.eventually (Metric.ball_mem_nhds _ hε)
    have hmem2 : ∀ᶠ w in nhds u, φ₂ w ∈ ball (φ₁ u) ε := by
      rw [hueq]
      exact h2.eventually (Metric.ball_mem_nhds _ hε)
    filter_upwards [hU_open.mem_nhds huU, Metric.ball_mem_nhds u hδ, hmem1, hmem2] with w hwU hwδ hw1 hw2
    refine ⟨hwU, ?_⟩
    rw [huniq w hwδ (φ₁ w) hw1 (hφ₁_H w hwU), huniq w hwδ (φ₂ w) hw2 (hφ₂_H w hwU)]
  have hB_open : IsOpen (U \ A) := by
    rw [isOpen_iff_mem_nhds]
    intro u hu
    obtain ⟨huU, huA⟩ := hu
    have hne : φ₁ u ≠ φ₂ u := fun h => huA ⟨huU, h⟩
    have h1 : ContinuousAt φ₁ u := hφ₁_cont.continuousAt (hU_open.mem_nhds huU)
    have h2 : ContinuousAt φ₂ u := hφ₂_cont.continuousAt (hU_open.mem_nhds huU)
    have hne_ev : ∀ᶠ w in nhds u, φ₁ w ≠ φ₂ w :=
      ((h1.sub h2).eventually_ne (sub_ne_zero.mpr hne)).mono fun w hw => sub_ne_zero.mp hw
    filter_upwards [hU_open.mem_nhds huU, hne_ev] with w hwU hwne
    exact ⟨hwU, fun h => hwne h.2⟩
  have hsub : U ⊆ A ∪ (U \ A) := fun u hu => by
    by_cases h : u ∈ A
    · exact Or.inl h
    · exact Or.inr ⟨hu, h⟩
  have hdisj : (U ∩ (A ∩ (U \ A))).Nonempty → False := by
    rintro ⟨u, _, huA, _, huNA⟩
    exact huNA huA
  intro u hu
  by_contra hne
  have h1 : (U ∩ A).Nonempty := ⟨u₀, hu₀, hu₀, heq₀⟩
  have h2 : (U ∩ (U \ A)).Nonempty := ⟨u, hu, hu, fun h => hne h.2⟩
  exact hdisj (hU_conn A (U \ A) hA_open hB_open hsub h1 h2)

/-- Uniform Cauchy root bound for H(u, v) = 1 on closedBall 0 1. -/
lemma norm_le_of_Hpoly_eq_one {n : ℕ} (hn : 1 ≤ n) {G : ℂ[X]}
    (hGm : G.Monic) (hGd : G.natDegree = n)
    {u v : ℂ} (hu : ‖u‖ ≤ 1) (hH : Hpoly n G u v = 1) :
    ‖v‖ ≤ 2 + ∑ k ∈ Finset.range n, ‖G.coeff k‖ := by
  set M : ℝ := 2 + ∑ k ∈ Finset.range n, ‖G.coeff k‖
  have hM_ge : 2 ≤ M := by
    have : 0 ≤ ∑ k ∈ Finset.range n, ‖G.coeff k‖ := Finset.sum_nonneg fun _ _ => norm_nonneg _
    linarith
  by_contra hlt
  push Not at hlt
  have hv_gt1 : 1 < ‖v‖ := by linarith
  have hv_pos : 0 < ‖v‖ := by linarith
  have hsplit : Hpoly n G u v = v ^ n + ∑ k ∈ Finset.range n, G.coeff k * u ^ (n - k) * v ^ k := by
    unfold Hpoly
    rw [Finset.sum_range_succ, add_comm]
    congr 1
    have hc : G.coeff n = 1 := by rw [← hGd]; exact hGm.leadingCoeff
    simp [hc]
  have hvn : v ^ n = 1 - ∑ k ∈ Finset.range n, G.coeff k * u ^ (n - k) * v ^ k :=
    eq_sub_of_add_eq (hsplit.symm.trans hH)
  have hnorm_vn : ‖v‖ ^ n ≤ 1 + ∑ k ∈ Finset.range n, ‖G.coeff k‖ * ‖v‖ ^ (n - 1) := by
    calc ‖v‖ ^ n = ‖v ^ n‖ := (norm_pow v n).symm
      _ = ‖1 - ∑ k ∈ Finset.range n, G.coeff k * u ^ (n - k) * v ^ k‖ := by rw [hvn]
      _ ≤ ‖(1 : ℂ)‖ + ‖∑ k ∈ Finset.range n, G.coeff k * u ^ (n - k) * v ^ k‖ := norm_sub_le _ _
      _ ≤ 1 + ∑ k ∈ Finset.range n, ‖G.coeff k * u ^ (n - k) * v ^ k‖ := by
            rw [norm_one]; gcongr; exact norm_sum_le _ _
      _ ≤ 1 + ∑ k ∈ Finset.range n, ‖G.coeff k‖ * ‖v‖ ^ (n - 1) := by
            gcongr with k hk
            rw [norm_mul, norm_mul, norm_pow, norm_pow]
            have hup : ‖u‖ ^ (n - k) ≤ 1 := pow_le_one₀ (norm_nonneg u) hu
            have hvp : ‖v‖ ^ k ≤ ‖v‖ ^ (n - 1) := by
              have hk' : k ≤ n - 1 := by
                have := Finset.mem_range.mp hk
                omega
              exact pow_le_pow_right₀ hv_gt1.le hk'
            calc ‖G.coeff k‖ * ‖u‖ ^ (n - k) * ‖v‖ ^ k
                ≤ ‖G.coeff k‖ * 1 * ‖v‖ ^ (n - 1) := by
                  have h1 : ‖G.coeff k‖ * ‖u‖ ^ (n - k) ≤ ‖G.coeff k‖ * 1 :=
                    mul_le_mul_of_nonneg_left hup (norm_nonneg _)
                  exact mul_le_mul h1 hvp (pow_nonneg hv_pos.le _) (by positivity)
              _ = ‖G.coeff k‖ * ‖v‖ ^ (n - 1) := by rw [mul_one]
  have h1_le : (1 : ℝ) ≤ ‖v‖ ^ (n - 1) := one_le_pow₀ hv_gt1.le
  have hbound : 1 + ∑ k ∈ Finset.range n, ‖G.coeff k‖ * ‖v‖ ^ (n - 1) < ‖v‖ ^ n := by
    rw [← Finset.sum_mul]
    have hpow_eq : ‖v‖ ^ n = ‖v‖ * ‖v‖ ^ (n - 1) := by
      conv_lhs => rw [show n = 1 + (n - 1) by omega, pow_add, pow_one]
    rw [hpow_eq]
    have hcoeff_lt : 1 + ∑ k ∈ Finset.range n, ‖G.coeff k‖ < ‖v‖ := by linarith
    calc 1 + (∑ k ∈ Finset.range n, ‖G.coeff k‖) * ‖v‖ ^ (n - 1)
        ≤ 1 * ‖v‖ ^ (n - 1) + (∑ k ∈ Finset.range n, ‖G.coeff k‖) * ‖v‖ ^ (n - 1) := by
          gcongr; linarith
      _ = (1 + ∑ k ∈ Finset.range n, ‖G.coeff k‖) * ‖v‖ ^ (n - 1) := by ring
      _ < ‖v‖ * ‖v‖ ^ (n - 1) := mul_lt_mul_of_pos_right hcoeff_lt (pow_pos hv_pos _)
  linarith

/-- Radial projection onto sphere 0 R₀ does not increase distance to any point on sphere 0 R₀. -/
lemma norm_radialProj_sub_le {R₀ : ℝ} (hR₀ : 0 < R₀) {u w : ℂ}
    (hu : ‖u‖ = R₀) (hw : R₀ ≤ ‖w‖) :
    ‖((R₀ / ‖w‖ : ℝ) : ℂ) * w - u‖ ≤ ‖w - u‖ := by
  have hw_pos : 0 < ‖w‖ := lt_of_lt_of_le hR₀ hw
  set t : ℝ := R₀ / ‖w‖
  have ht_pos : 0 < t := div_pos hR₀ hw_pos
  have htw_norm : ‖(t : ℂ) * w‖ = R₀ := by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg ht_pos.le]
    exact div_mul_cancel₀ R₀ hw_pos.ne'
  rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)]
  have hsq1 : ‖w - u‖ ^ 2 = ‖w‖ ^ 2 - 2 * (w.re * u.re + w.im * u.im) + ‖u‖ ^ 2 := by
    rw [Complex.sq_norm, Complex.sq_norm, Complex.sq_norm]
    simp only [Complex.normSq_apply, Complex.sub_re, Complex.sub_im]
    ring
  have hsq2 : ‖(t : ℂ) * w - u‖ ^ 2 =
      ‖(t : ℂ) * w‖ ^ 2 - 2 * (((t : ℂ) * w).re * u.re + ((t : ℂ) * w).im * u.im) + ‖u‖ ^ 2 := by
    rw [Complex.sq_norm, Complex.sq_norm, Complex.sq_norm]
    simp only [Complex.normSq_apply, Complex.sub_re, Complex.sub_im]
    ring
  rw [hsq1, hsq2, htw_norm, hu]
  have hre : ((t : ℂ) * w).re = t * w.re := by simp
  have him : ((t : ℂ) * w).im = t * w.im := by simp
  rw [hre, him]
  have hcs : w.re * u.re + w.im * u.im ≤ ‖w‖ * R₀ := by
    have h1 : (w.re * u.re + w.im * u.im) ^ 2 ≤ (w.re ^ 2 + w.im ^ 2) * (u.re ^ 2 + u.im ^ 2) := by
      nlinarith [sq_nonneg (w.re * u.im - w.im * u.re)]
    have h2 : w.re ^ 2 + w.im ^ 2 = ‖w‖ ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply]; ring
    have h3 : u.re ^ 2 + u.im ^ 2 = R₀ ^ 2 := by
      rw [← hu, Complex.sq_norm, Complex.normSq_apply]; ring
    rw [h2, h3, ← mul_pow] at h1
    exact le_of_sq_le_sq h1 (by positivity)
  have h1mt : 1 - t = (‖w‖ - R₀) / ‖w‖ := by
    dsimp only [t]; field_simp [hw_pos.ne']
  have hnonneg : 0 ≤ (‖w‖ - R₀) * (‖w‖ + R₀) - 2 * (1 - t) * (w.re * u.re + w.im * u.im) := by
    rw [h1mt]
    have hle1 : 2 * ((‖w‖ - R₀) / ‖w‖) * (w.re * u.re + w.im * u.im) ≤
        2 * ((‖w‖ - R₀) / ‖w‖) * (‖w‖ * R₀) :=
      mul_le_mul_of_nonneg_left hcs (by positivity)
    have hsimp : 2 * ((‖w‖ - R₀) / ‖w‖) * (‖w‖ * R₀) = (‖w‖ - R₀) * (2 * R₀) := by
      field_simp [hw_pos.ne']
    rw [hsimp] at hle1
    have hle2 : (‖w‖ - R₀) * (2 * R₀) ≤ (‖w‖ - R₀) * (‖w‖ + R₀) :=
      mul_le_mul_of_nonneg_left (by linarith) (by linarith)
    linarith
  linarith

/-- Local extension of a branch φ₀ on ball 0 R₀ across any boundary point u₀ ∈ sphere 0 R₀. -/
lemma exists_boundary_extension {n : ℕ} (hn : 2 ≤ n) {G : ℂ[X]}
    (hGm : G.Monic) (hGd : G.natDegree = n)
    (hGcrit : ∀ x : ℂ, G.derivative.IsRoot x → ‖G.eval x‖ ≤ 1)
    {R₀ : ℝ} (hR₀_pos : 0 < R₀) (hR₀_lt : R₀ < 1)
    {φ₀ : ℂ → ℂ} (hφ₀_diff : DifferentiableOn ℂ φ₀ (ball (0 : ℂ) R₀))
    (hφ₀_H : ∀ u ∈ ball (0 : ℂ) R₀, Hpoly n G u (φ₀ u) = 1)
    {u₀ : ℂ} (hu₀ : u₀ ∈ Metric.sphere (0 : ℂ) R₀) :
    ∃ (δ : ℝ) (ψ : ℂ → ℂ), 0 < δ ∧ ball u₀ δ ⊆ ball (0 : ℂ) 1 ∧
      DifferentiableOn ℂ ψ (ball u₀ δ) ∧
      (∀ u ∈ ball u₀ δ, Hpoly n G u (ψ u) = 1) ∧
      EqOn φ₀ ψ (ball (0 : ℂ) R₀ ∩ ball u₀ δ) := by
  set M : ℝ := 2 + ∑ k ∈ Finset.range n, ‖G.coeff k‖
  have hu₀_norm : ‖u₀‖ = R₀ := by simpa [Metric.mem_sphere] using hu₀
  have hu₀_ball : u₀ ∈ ball (0 : ℂ) 1 := by
    rw [mem_ball_zero_iff, hu₀_norm]; exact hR₀_lt
  let seq : ℕ → ℂ := fun m => (((1 - 1 / ((m + 2 : ℕ) : ℝ)) : ℝ) : ℂ) * u₀
  have hseq_in : ∀ m : ℕ, seq m ∈ ball (0 : ℂ) R₀ := by
    intro m
    rw [mem_ball_zero_iff]
    dsimp only [seq]
    rw [norm_mul, Complex.norm_real, hu₀_norm]
    have hm_pos : (0 : ℝ) < (m + 2 : ℕ) := Nat.cast_pos.mpr (by omega)
    have h1 : 0 < 1 - 1 / ((m + 2 : ℕ) : ℝ) := by
      have : 1 / ((m + 2 : ℕ) : ℝ) < 1 := by
        rw [div_lt_one hm_pos]; exact_mod_cast (by omega : 1 < m + 2)
      linarith
    have h2 : 1 - 1 / ((m + 2 : ℕ) : ℝ) < 1 := by
      have : 0 < 1 / ((m + 2 : ℕ) : ℝ) := div_pos zero_lt_one hm_pos
      linarith
    rw [Real.norm_of_nonneg h1.le]
    nlinarith
  have hseq_tend : Tendsto seq atTop (nhds u₀) := by
    have h1 : Tendsto (fun m : ℕ => (1 : ℝ) - 1 / ((m + 2 : ℕ) : ℝ)) atTop (nhds 1) := by
      have h0 : Tendsto (fun m : ℕ => 1 / ((m + 2 : ℕ) : ℝ)) atTop (nhds 0) := by
        have hbase := tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
        have hshift : Tendsto (fun m : ℕ => (1 : ℝ) / ((m + 1 : ℕ) + 1 : ℝ)) atTop (nhds 0) :=
          hbase.comp (tendsto_add_atTop_nat 1)
        refine hshift.congr fun m => ?_
        push_cast; ring
      simpa using tendsto_const_nhds.sub h0
    have h2 : Tendsto (fun m : ℕ => (((1 - 1 / ((m + 2 : ℕ) : ℝ)) : ℝ) : ℂ)) atTop (nhds (1 : ℂ)) :=
      (Complex.continuous_ofReal.tendsto 1).comp h1
    simpa [seq, one_mul] using h2.mul_const u₀
  have hφ_mem : ∀ m : ℕ, φ₀ (seq m) ∈ closedBall (0 : ℂ) M := by
    intro m
    rw [mem_closedBall_zero_iff]
    have hm_le : ‖seq m‖ ≤ 1 :=
      le_trans (le_of_lt (mem_ball_zero_iff.mp (hseq_in m))) hR₀_lt.le
    exact norm_le_of_Hpoly_eq_one (by omega) hGm hGd hm_le (hφ₀_H _ (hseq_in m))
  obtain ⟨v₀, _, ns, hns_mono, hns_tend⟩ :=
    (isCompact_closedBall (0 : ℂ) M).tendsto_subseq hφ_mem
  have hH₀ : Hpoly n G u₀ v₀ = 1 := by
    have hcont_H : Continuous (fun p : ℂ × ℂ => Hpoly n G p.1 p.2) :=
      continuous_finsetSum _ fun k _ =>
        (continuous_const.mul (continuous_fst.pow _)).mul (continuous_snd.pow _)
    have htend_pair : Tendsto (fun j => (seq (ns j), φ₀ (seq (ns j)))) atTop (nhds (u₀, v₀)) :=
      (hseq_tend.comp hns_mono.tendsto_atTop).prodMk_nhds hns_tend
    have htend_H : Tendsto ((fun p : ℂ × ℂ => Hpoly n G p.1 p.2) ∘
        (fun j => (seq (ns j), φ₀ (seq (ns j))))) atTop (nhds (Hpoly n G u₀ v₀)) :=
      (hcont_H.tendsto (u₀, v₀)).comp htend_pair
    have hconst : ((fun p : ℂ × ℂ => Hpoly n G p.1 p.2) ∘
        (fun j => (seq (ns j), φ₀ (seq (ns j))))) = fun _ => (1 : ℂ) := by
      funext j; exact hφ₀_H _ (hseq_in (ns j))
    rw [hconst] at htend_H
    exact tendsto_nhds_unique htend_H tendsto_const_nhds
  obtain ⟨δ, ε, ψ, hδ, hε, hδ_sub, _, hψ_diff, hψ_H, hψ_uniq⟩ :=
    exists_local_implicit hn hGm hGd hGcrit hu₀_ball hH₀
  have hev1 : ∀ᶠ j in atTop, seq (ns j) ∈ ball u₀ δ :=
    (hseq_tend.comp hns_mono.tendsto_atTop).eventually (Metric.ball_mem_nhds u₀ hδ)
  have hev2 : ∀ᶠ j in atTop, φ₀ (seq (ns j)) ∈ ball v₀ ε :=
    hns_tend.eventually (Metric.ball_mem_nhds v₀ hε)
  obtain ⟨j, hj1, hj2⟩ := (hev1.and hev2).exists
  have heq_j : φ₀ (seq (ns j)) = ψ (seq (ns j)) :=
    hψ_uniq _ hj1 _ hj2 (hφ₀_H _ (hseq_in (ns j)))
  have hagree_int : EqOn φ₀ ψ (ball (0 : ℂ) R₀ ∩ ball u₀ δ) :=
    eqOn_of_Hpoly_eq_one hn hGm hGd hGcrit
      (isOpen_ball.inter isOpen_ball)
      ((convex_ball (0 : ℂ) R₀).inter (convex_ball u₀ δ)).isPreconnected
      (Set.inter_subset_right.trans hδ_sub)
      (hφ₀_diff.continuousOn.mono Set.inter_subset_left)
      (hψ_diff.continuousOn.mono Set.inter_subset_right)
      (fun w hw => hφ₀_H w hw.1)
      (fun w hw => hψ_H w hw.2)
      ⟨hseq_in (ns j), hj1⟩ heq_j
  exact ⟨δ, ψ, hδ, hδ_sub, hψ_diff, hψ_H, hagree_int⟩

/-- Global holomorphic branch φ on ball 0 1 solving H(u, φ u) = 1 with φ 0 = 1. -/
lemma exists_global_branch {n : ℕ} (hn : 2 ≤ n) {G : ℂ[X]}
    (hGm : G.Monic) (hGd : G.natDegree = n)
    (hGcrit : ∀ x : ℂ, G.derivative.IsRoot x → ‖G.eval x‖ ≤ 1) :
    ∃ φ : ℂ → ℂ, DifferentiableOn ℂ φ (ball (0 : ℂ) 1) ∧
      φ 0 = 1 ∧ ∀ u ∈ ball (0 : ℂ) 1, Hpoly n G u (φ u) = 1 := by
  classical
  let S : Set ℝ := {R : ℝ | 0 < R ∧ R ≤ 1 ∧
    ∃ φ : ℂ → ℂ, DifferentiableOn ℂ φ (ball (0 : ℂ) R) ∧
      φ 0 = 1 ∧ ∀ u ∈ ball (0 : ℂ) R, Hpoly n G u (φ u) = 1}
  have hS_ne : S.Nonempty := by
    have hH0 : Hpoly n G 0 1 = 1 := by rw [Hpoly_zero hGm hGd, one_pow]
    obtain ⟨δ, _, ψ, hδ, _, _, hψ0, hdiff, hH, _⟩ :=
      exists_local_implicit hn hGm hGd hGcrit (Metric.mem_ball_self zero_lt_one) hH0
    refine ⟨min δ 1, lt_min hδ zero_lt_one, min_le_right _ _, ψ, ?_, hψ0, ?_⟩
    · exact hdiff.mono (Metric.ball_subset_ball (min_le_left _ _))
    · intro u hu
      exact hH u (Metric.ball_subset_ball (min_le_left _ _) hu)
  have hS_bdd : BddAbove S := ⟨1, fun _ hR => hR.2.1⟩
  let R₀ : ℝ := sSup S
  have hR₀_pos : 0 < R₀ := by
    obtain ⟨R, hR⟩ := hS_ne
    exact lt_of_lt_of_le hR.1 (le_csSup hS_bdd hR)
  have hR₀_le : R₀ ≤ 1 := csSup_le hS_ne fun _ hR => hR.2.1
  have hR₀_mem : ∃ φ : ℂ → ℂ, DifferentiableOn ℂ φ (ball (0 : ℂ) R₀) ∧
      φ 0 = 1 ∧ ∀ u ∈ ball (0 : ℂ) R₀, Hpoly n G u (φ u) = 1 := by
    let φ₀ : ℂ → ℂ := fun u =>
      if h : ∃ R ∈ S, u ∈ ball (0 : ℂ) R then
        (Classical.choose (Classical.choose_spec h).1.2.2) u
      else 0
    have hagree : ∀ R (hR : R ∈ S) (φR : ℂ → ℂ),
        DifferentiableOn ℂ φR (ball (0 : ℂ) R) → φR 0 = 1 →
        (∀ u ∈ ball (0 : ℂ) R, Hpoly n G u (φR u) = 1) →
        EqOn φ₀ φR (ball (0 : ℂ) R) := by
      intro R hR φR hdiffR h0R hHR u hu
      have hex : ∃ R' ∈ S, u ∈ ball (0 : ℂ) R' := ⟨R, hR, hu⟩
      dsimp only [φ₀]
      rw [dif_pos hex]
      let R' := Classical.choose hex
      have hR' : R' ∈ S := (Classical.choose_spec hex).1
      have huR' : u ∈ ball (0 : ℂ) R' := (Classical.choose_spec hex).2
      have hspecR' := Classical.choose_spec hR'.2.2
      have hm_pos : 0 < min R R' := lt_min hR.1 hR'.1
      have hu_min : u ∈ ball (0 : ℂ) (min R R') := by
        rw [mem_ball_zero_iff] at hu huR' ⊢
        exact lt_min hu huR'
      have h0_min : (0 : ℂ) ∈ ball (0 : ℂ) (min R R') := Metric.mem_ball_self hm_pos
      exact eqOn_of_Hpoly_eq_one hn hGm hGd hGcrit isOpen_ball
        (convex_ball (0 : ℂ) (min R R')).isPreconnected
        (Metric.ball_subset_ball (le_trans (min_le_left _ _) hR.2.1))
        (hspecR'.1.continuousOn.mono (Metric.ball_subset_ball (min_le_right _ _)))
        (hdiffR.continuousOn.mono (Metric.ball_subset_ball (min_le_left _ _)))
        (fun w hw => hspecR'.2.2 w (Metric.ball_subset_ball (min_le_right _ _) hw))
        (fun w hw => hHR w (Metric.ball_subset_ball (min_le_left _ _) hw))
        h0_min (hspecR'.2.1.trans h0R.symm) hu_min
    refine ⟨φ₀, ?_, ?_, ?_⟩
    · intro u hu
      have hlt : ‖u‖ < R₀ := mem_ball_zero_iff.mp hu
      obtain ⟨R, hR, hltR⟩ := exists_lt_of_lt_csSup hS_ne hlt
      obtain ⟨φR, hdiffR, h0R, hHR⟩ := hR.2.2
      have huR : u ∈ ball (0 : ℂ) R := mem_ball_zero_iff.mpr hltR
      have hda : DifferentiableAt ℂ φR u :=
        hdiffR.differentiableAt (isOpen_ball.mem_nhds huR)
      have hda₀ : DifferentiableAt ℂ φ₀ u :=
        hda.congr_of_eventuallyEq (Filter.eventually_of_mem (isOpen_ball.mem_nhds huR)
          (fun w hw => hagree R hR φR hdiffR h0R hHR hw))
      exact hda₀.differentiableWithinAt
    · obtain ⟨R, hR⟩ := hS_ne
      obtain ⟨φR, hdiffR, h0R, hHR⟩ := hR.2.2
      rw [hagree R hR φR hdiffR h0R hHR (Metric.mem_ball_self hR.1), h0R]
    · intro u hu
      have hlt : ‖u‖ < R₀ := mem_ball_zero_iff.mp hu
      obtain ⟨R, hR, hltR⟩ := exists_lt_of_lt_csSup hS_ne hlt
      obtain ⟨φR, hdiffR, h0R, hHR⟩ := hR.2.2
      have huR : u ∈ ball (0 : ℂ) R := mem_ball_zero_iff.mpr hltR
      rw [hagree R hR φR hdiffR h0R hHR huR]
      exact hHR u huR
  by_cases hR₀_eq : R₀ = 1
  · rwa [hR₀_eq] at hR₀_mem
  · exfalso
    have hR₀_lt : R₀ < 1 := lt_of_le_of_ne hR₀_le hR₀_eq
    obtain ⟨φ₀, hφ₀_diff, hφ₀_0, hφ₀_H⟩ := hR₀_mem
    have hext : ∀ u₀ ∈ Metric.sphere (0 : ℂ) R₀,
        ∃ (δ : ℝ) (ψ : ℂ → ℂ), 0 < δ ∧ ball u₀ δ ⊆ ball (0 : ℂ) 1 ∧
          DifferentiableOn ℂ ψ (ball u₀ δ) ∧
          (∀ u ∈ ball u₀ δ, Hpoly n G u (ψ u) = 1) ∧
          EqOn φ₀ ψ (ball (0 : ℂ) R₀ ∩ ball u₀ δ) :=
      fun _ hu₀ => exists_boundary_extension hn hGm hGd hGcrit hR₀_pos hR₀_lt hφ₀_diff hφ₀_H hu₀
    choose δf ψf hδf_pos hδf_sub hψf_diff hψf_H hψf_agree using hext
    have hcov : Metric.sphere (0 : ℂ) R₀ ⊆ ⋃ u₀ : Metric.sphere (0 : ℂ) R₀,
        ball (u₀ : ℂ) (δf u₀ u₀.2) := by
      intro u hu
      exact Set.mem_iUnion.mpr ⟨⟨u, hu⟩, Metric.mem_ball_self (hδf_pos u hu)⟩
    obtain ⟨F, hF⟩ := (isCompact_sphere (0 : ℂ) R₀).elim_finite_subcover
      (fun u₀ : Metric.sphere (0 : ℂ) R₀ => ball (u₀ : ℂ) (δf u₀ u₀.2))
      (fun _ => isOpen_ball) hcov
    let U : Set ℂ := ball (0 : ℂ) R₀ ∪ ⋃ u₀ ∈ F, ball (u₀ : ℂ) (δf u₀ u₀.2)
    have hU_open : IsOpen U :=
      isOpen_ball.union (isOpen_biUnion fun _ _ => isOpen_ball)
    have hclosed_sub : closedBall (0 : ℂ) R₀ ⊆ U := by
      intro u hu
      rcases lt_or_eq_of_le (mem_closedBall_zero_iff.mp hu) with hlt | heq
      · exact Or.inl (mem_ball_zero_iff.mpr hlt)
      · exact Or.inr (hF (by simpa [Metric.mem_sphere] using heq))
    have hpair : ∀ u₁ ∈ F, ∀ u₂ ∈ F,
        EqOn (ψf u₁ u₁.2) (ψf u₂ u₂.2)
          (ball (u₁ : ℂ) (δf u₁ u₁.2) ∩ ball (u₂ : ℂ) (δf u₂ u₂.2)) := by
      intro u₁ _ u₂ _ w hw
      have hne_inter : (ball (0 : ℂ) R₀ ∩ (ball (u₁ : ℂ) (δf u₁ u₁.2) ∩ ball (u₂ : ℂ) (δf u₂ u₂.2))).Nonempty := by
        by_cases hw_lt : ‖w‖ < R₀
        · exact ⟨w, mem_ball_zero_iff.mpr hw_lt, hw⟩
        · push Not at hw_lt
          have hw_pos : 0 < ‖w‖ := lt_of_lt_of_le hR₀_pos hw_lt
          let w' : ℂ := ((R₀ / ‖w‖ : ℝ) : ℂ) * w
          have hw'_1 : w' ∈ ball (u₁ : ℂ) (δf u₁ u₁.2) := by
            rw [Metric.mem_ball, dist_eq_norm]
            exact lt_of_le_of_lt
              (norm_radialProj_sub_le hR₀_pos (by rw [← dist_zero_right]; exact Metric.mem_sphere.mp u₁.2) hw_lt)
              (by simpa [Metric.mem_ball, dist_eq_norm] using hw.1)
          have hw'_2 : w' ∈ ball (u₂ : ℂ) (δf u₂ u₂.2) := by
            rw [Metric.mem_ball, dist_eq_norm]
            exact lt_of_le_of_lt
              (norm_radialProj_sub_le hR₀_pos (by rw [← dist_zero_right]; exact Metric.mem_sphere.mp u₂.2) hw_lt)
              (by simpa [Metric.mem_ball, dist_eq_norm] using hw.2)
          have hcont : ContinuousAt (fun t : ℝ => (t : ℂ) * w') 1 :=
            (Complex.continuous_ofReal.mul continuous_const).continuousAt
          have h1 : ((1 : ℝ) : ℂ) * w' = w' := by simp
          have hev1 : ∀ᶠ (t : ℝ) in nhdsWithin (1 : ℝ) (Set.Iio (1 : ℝ)),
              (t : ℂ) * w' ∈ ball (u₁ : ℂ) (δf u₁ u₁.2) :=
            (hcont.tendsto.mono_left nhdsWithin_le_nhds).eventually
              (by rw [h1]; exact isOpen_ball.mem_nhds hw'_1)
          have hev2 : ∀ᶠ (t : ℝ) in nhdsWithin (1 : ℝ) (Set.Iio (1 : ℝ)),
              (t : ℂ) * w' ∈ ball (u₂ : ℂ) (δf u₂ u₂.2) :=
            (hcont.tendsto.mono_left nhdsWithin_le_nhds).eventually
              (by rw [h1]; exact isOpen_ball.mem_nhds hw'_2)
          have hev3 : ∀ᶠ t in nhdsWithin (1 : ℝ) (Set.Iio (1 : ℝ)), t ∈ Set.Ioo (0 : ℝ) 1 :=
            Ioo_mem_nhdsLT (zero_lt_one : (0 : ℝ) < 1)
          have : (nhdsWithin (1 : ℝ) (Set.Iio (1 : ℝ))).NeBot := nhdsWithin_Iio_neBot le_rfl
          obtain ⟨t, ⟨ht1, ht2⟩, ht3⟩ := ((hev1.and hev2).and hev3).exists
          refine ⟨(t : ℂ) * w', ?_, ht1, ht2⟩
          rw [mem_ball_zero_iff, norm_mul, Complex.norm_real, Real.norm_of_nonneg ht3.1.le]
          have hw'_norm : ‖w'‖ = R₀ := by
            dsimp only [w']
            rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (div_nonneg hR₀_pos.le hw_pos.le)]
            exact div_mul_cancel₀ R₀ hw_pos.ne'
          rw [hw'_norm]
          nlinarith [ht3.2]
      obtain ⟨w₀, hw₀_ball, hw₀_1, hw₀_2⟩ := hne_inter
      have heq₀ : ψf u₁ u₁.2 w₀ = ψf u₂ u₂.2 w₀ := by
        rw [← hψf_agree u₁ u₁.2 ⟨hw₀_ball, hw₀_1⟩, hψf_agree u₂ u₂.2 ⟨hw₀_ball, hw₀_2⟩]
      exact eqOn_of_Hpoly_eq_one hn hGm hGd hGcrit
        (isOpen_ball.inter isOpen_ball)
        ((convex_ball (u₁ : ℂ) (δf u₁ u₁.2)).inter (convex_ball (u₂ : ℂ) (δf u₂ u₂.2))).isPreconnected
        (Set.inter_subset_left.trans (hδf_sub u₁ u₁.2))
        ((hψf_diff u₁ u₁.2).continuousOn.mono Set.inter_subset_left)
        ((hψf_diff u₂ u₂.2).continuousOn.mono Set.inter_subset_right)
        (fun z hz => hψf_H u₁ u₁.2 z hz.1)
        (fun z hz => hψf_H u₂ u₂.2 z hz.2)
        ⟨hw₀_1, hw₀_2⟩ heq₀ hw
    let φ₁ : ℂ → ℂ := fun u =>
      if h : u ∈ ball (0 : ℂ) R₀ then φ₀ u
      else if h2 : ∃ u₀ ∈ F, u ∈ ball (u₀ : ℂ) (δf u₀ u₀.2) then
        let v := Classical.choose h2
        ψf (v : ℂ) v.2 u
      else 0
    have hφ₁_ball : EqOn φ₁ φ₀ (ball (0 : ℂ) R₀) := by
      intro u hu; dsimp only [φ₁]; rw [dif_pos hu]
    have hφ₁_patch : ∀ u₀ ∈ F, EqOn φ₁ (ψf u₀ u₀.2) (ball (u₀ : ℂ) (δf u₀ u₀.2)) := by
      intro u₀ hu₀ u hu
      dsimp only [φ₁]
      by_cases h0 : u ∈ ball (0 : ℂ) R₀
      · rw [dif_pos h0]
        exact hψf_agree u₀ u₀.2 ⟨h0, hu⟩
      · rw [dif_neg h0]
        have hex : ∃ v ∈ F, u ∈ ball (v : ℂ) (δf v v.2) := ⟨u₀, hu₀, hu⟩
        rw [dif_pos hex]
        exact hpair (Classical.choose hex) (Classical.choose_spec hex).1 u₀ hu₀
          ⟨(Classical.choose_spec hex).2, hu⟩
    have hφ₁_diff : DifferentiableOn ℂ φ₁ U := by
      intro u hu
      rcases hu with h0 | h1
      · have hda : DifferentiableAt ℂ φ₀ u := hφ₀_diff.differentiableAt (isOpen_ball.mem_nhds h0)
        exact (hda.congr_of_eventuallyEq
          (Filter.eventually_of_mem (isOpen_ball.mem_nhds h0) fun w hw => hφ₁_ball hw)).differentiableWithinAt
      · simp only [Set.mem_iUnion] at h1
        obtain ⟨u₀, hu₀, hu⟩ := h1
        have hda : DifferentiableAt ℂ (ψf u₀ u₀.2) u :=
          (hψf_diff u₀ u₀.2).differentiableAt (isOpen_ball.mem_nhds hu)
        exact (hda.congr_of_eventuallyEq
          (Filter.eventually_of_mem (isOpen_ball.mem_nhds hu)
            fun w hw => hφ₁_patch u₀ hu₀ hw)).differentiableWithinAt
    have hφ₁_H : ∀ u ∈ U, Hpoly n G u (φ₁ u) = 1 := by
      intro u hu
      rcases hu with h0 | h1
      · rw [hφ₁_ball h0]; exact hφ₀_H u h0
      · simp only [Set.mem_iUnion] at h1
        obtain ⟨u₀, hu₀, hu⟩ := h1
        rw [hφ₁_patch u₀ hu₀ hu]; exact hψf_H u₀ u₀.2 u hu
    obtain ⟨η, hη_pos, hη_sub⟩ :=
      (isCompact_closedBall (0 : ℂ) R₀).exists_thickening_subset_open hU_open hclosed_sub
    let R₁ : ℝ := min 1 (R₀ + η / 2)
    have hR₁_gt : R₀ < R₁ := lt_min hR₀_lt (by linarith)
    have hR₁_sub : ball (0 : ℂ) R₁ ⊆ U := by
      intro u hu
      have hu_lt : ‖u‖ < R₁ := mem_ball_zero_iff.mp hu
      by_cases hle : ‖u‖ ≤ R₀
      · exact hclosed_sub (mem_closedBall_zero_iff.mpr hle)
      · push Not at hle
        apply hη_sub
        rw [Metric.mem_thickening_iff]
        have hu_pos : 0 < ‖u‖ := lt_trans hR₀_pos hle
        refine ⟨((R₀ / ‖u‖ : ℝ) : ℂ) * u, ?_, ?_⟩
        · rw [mem_closedBall_zero_iff, norm_mul, Complex.norm_real,
            Real.norm_of_nonneg (div_nonneg hR₀_pos.le hu_pos.le), div_mul_cancel₀ R₀ hu_pos.ne']
        · rw [dist_eq_norm]
          have heq : u - ((R₀ / ‖u‖ : ℝ) : ℂ) * u = (((1 - R₀ / ‖u‖ : ℝ)) : ℂ) * u := by
            push_cast; ring
          rw [heq, norm_mul, Complex.norm_real]
          have hpos1 : 0 < 1 - R₀ / ‖u‖ := by
            have : R₀ / ‖u‖ < 1 := (div_lt_one hu_pos).mpr hle
            linarith
          rw [Real.norm_of_nonneg hpos1.le]
          have hcalc : (1 - R₀ / ‖u‖) * ‖u‖ = ‖u‖ - R₀ := by field_simp [hu_pos.ne']
          rw [hcalc]
          have : R₁ ≤ R₀ + η / 2 := min_le_right _ _
          linarith
    have hR₁_mem : R₁ ∈ S :=
      ⟨lt_trans hR₀_pos hR₁_gt, min_le_left _ _, φ₁,
        hφ₁_diff.mono hR₁_sub,
        by rw [hφ₁_ball (Metric.mem_ball_self hR₀_pos), hφ₀_0],
        fun u hu => hφ₁_H u (hR₁_sub hu)⟩
    exact absurd (le_csSup hS_bdd hR₁_mem) (not_le.mpr hR₁_gt)

end InvertedPoly

section PowerSeriesAndSqrt

/-- Power series expansion on the open unit disk for any holomorphic function on ball 0 1. -/
lemma exists_power_series_on_unit_ball {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f (ball (0 : ℂ) 1)) :
    ∃ c : ℕ → ℂ,
      c 0 = f 0 ∧
      c 1 = deriv f 0 ∧
      (∀ k : ℕ, c k = iteratedDeriv k f 0 / (k.factorial : ℂ)) ∧
      (∀ u ∈ ball (0 : ℂ) 1, Summable (fun k : ℕ => ‖c k‖ * ‖u‖ ^ k)) ∧
      (∀ u ∈ ball (0 : ℂ) 1, HasSum (fun k : ℕ => c k * u ^ k) (f u)) := by
  let R₀ : NNReal := ⟨1 / 2, by norm_num⟩
  have hR₀_pos : (0 : NNReal) < R₀ := by change (0 : ℝ) < 1 / 2; norm_num
  have hR₀_sub : closedBall (0 : ℂ) (R₀ : ℝ) ⊆ ball (0 : ℂ) 1 :=
    Metric.closedBall_subset_ball (by change (1 / 2 : ℝ) < 1; norm_num)
  let p₀ : FormalMultilinearSeries ℂ ℂ ℂ := cauchyPowerSeries f 0 R₀
  have hp₀ : HasFPowerSeriesOnBall f p₀ 0 R₀ :=
    (hf.mono hR₀_sub).hasFPowerSeriesOnBall hR₀_pos
  let c : ℕ → ℂ := fun k => p₀ k (fun _ => 1)
  have hp₀_apply : ∀ k : ℕ, ∀ z : ℂ, p₀ k (fun _ => z) = c k * z ^ k := by
    intro k z
    have h1 : (fun _ : Fin k => z) = (fun _ : Fin k => z • (1 : ℂ)) := by ext; simp
    rw [h1, ContinuousMultilinearMap.map_smul_univ]
    simp [c, Finset.prod_const, mul_comm]
  have hhasSum_all : ∀ u ∈ ball (0 : ℂ) 1, HasSum (fun k : ℕ => c k * u ^ k) (f u) := by
    intro u hu
    have hu_lt : ‖u‖ < 1 := mem_ball_zero_iff.mp hu
    let R : NNReal := ⟨(‖u‖ + 1) / 2, by positivity⟩
    have hR_pos : (0 : NNReal) < R := by
      change (0 : ℝ) < (‖u‖ + 1) / 2
      linarith [norm_nonneg u]
    have hR_lt1 : (R : ℝ) < 1 := by
      change (‖u‖ + 1) / 2 < 1
      linarith
    have hu_ltR : ‖u‖ < (R : ℝ) := by
      change ‖u‖ < (‖u‖ + 1) / 2
      linarith
    have hpR : HasFPowerSeriesOnBall f (cauchyPowerSeries f 0 R) 0 R :=
      (hf.mono (Metric.closedBall_subset_ball hR_lt1)).hasFPowerSeriesOnBall hR_pos
    have hp_eq : cauchyPowerSeries f 0 R = p₀ :=
      hpR.hasFPowerSeriesAt.eq_formalMultilinearSeries hp₀.hasFPowerSeriesAt
    rw [hp_eq] at hpR
    have hu_eball : u ∈ Metric.eball (0 : ℂ) (R : ENNReal) := by
      rw [Metric.mem_eball, edist_zero_right, enorm_eq_nnnorm]
      exact ENNReal.coe_lt_coe.mpr (by exact_mod_cast hu_ltR)
    have hs := hpR.hasSum hu_eball
    rw [zero_add] at hs
    simpa only [hp₀_apply] using hs
  have hc0 : c 0 = f 0 := by
    have hs := hhasSum_all 0 (Metric.mem_ball_self zero_lt_one)
    have h1 : HasSum (fun k : ℕ => c k * (0 : ℂ) ^ k) (c 0) := by
      rw [hasSum_iff_tendsto_nat_of_summable_norm]
      · refine tendsto_const_nhds.congr' ?_
        filter_upwards [Filter.eventually_ge_atTop 1] with N hN
        rw [Finset.sum_eq_single 0]
        · simp
        · intro k _ hk; simp [zero_pow hk]
        · intro h; exact absurd (Finset.mem_range.mpr hN) h
      · refine summable_of_ne_finset_zero (s := {0}) fun k hk => ?_
        simp only [Finset.mem_singleton] at hk
        simp [zero_pow hk]
    exact h1.unique hs
  have hc1 : c 1 = deriv f 0 := by
    have hda : HasDerivAt f (p₀ 1 (fun _ => 1)) 0 := hp₀.hasFPowerSeriesAt.hasDerivAt
    exact hda.deriv.symm
  have hsumm : ∀ u ∈ ball (0 : ℂ) 1, Summable (fun k : ℕ => ‖c k‖ * ‖u‖ ^ k) := by
    intro u hu
    have hu_lt : ‖u‖ < 1 := mem_ball_zero_iff.mp hu
    let r : ℝ := (‖u‖ + 1) / 2
    have hr_pos : 0 < r := by dsimp only [r]; linarith [norm_nonneg u]
    have hr_lt1 : r < 1 := by dsimp only [r]; linarith
    have hu_ltr : ‖u‖ < r := by dsimp only [r]; linarith
    have hr_ball : (r : ℂ) ∈ ball (0 : ℂ) 1 := by
      rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_of_nonneg hr_pos.le]
      exact hr_lt1
    have htend0 : Tendsto (fun k : ℕ => ‖c k * (r : ℂ) ^ k‖) atTop (nhds 0) := by
      simpa using ((hhasSum_all (r : ℂ) hr_ball).summable.tendsto_atTop_zero).norm
    have hbdd : ∃ B : ℝ, 0 ≤ B ∧ ∀ k : ℕ, ‖c k‖ * r ^ k ≤ B := by
      have hev : ∀ᶠ k in atTop, ‖c k * (r : ℂ) ^ k‖ ≤ 1 := by
        have := htend0.eventually (Metric.ball_mem_nhds (0 : ℝ) zero_lt_one)
        filter_upwards [this] with k hk
        rw [dist_zero_right, Real.norm_of_nonneg (norm_nonneg _)] at hk
        exact hk.le
      rw [Filter.eventually_atTop] at hev
      obtain ⟨K, hK⟩ := hev
      let B' := max 1 (∑ k ∈ Finset.range K, ‖c k‖ * r ^ k)
      refine ⟨B', le_trans zero_le_one (le_max_left _ _), fun k => ?_⟩
      by_cases hk : k < K
      · exact le_trans
          (Finset.single_le_sum (f := fun j => ‖c j‖ * r ^ j)
            (fun j _ => mul_nonneg (norm_nonneg (c j)) (pow_nonneg hr_pos.le j))
            (Finset.mem_range.mpr hk))
          (le_max_right _ _)
      · push Not at hk
        have h1 := hK k hk
        rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg hr_pos.le] at h1
        exact le_trans h1 (le_max_left _ _)
    obtain ⟨B, _, hB⟩ := hbdd
    have hgeom : Summable (fun k : ℕ => B * (‖u‖ / r) ^ k) :=
      (summable_geometric_of_lt_one (div_nonneg (norm_nonneg u) hr_pos.le)
        ((div_lt_one hr_pos).mpr hu_ltr)).mul_left B
    refine Summable.of_nonneg_of_le (fun k => mul_nonneg (norm_nonneg _) (pow_nonneg (norm_nonneg _) _))
      (fun k => ?_) hgeom
    calc ‖c k‖ * ‖u‖ ^ k = (‖c k‖ * r ^ k) * (‖u‖ / r) ^ k := by
          rw [mul_assoc, ← mul_pow, mul_div_cancel₀ _ hr_pos.ne']
      _ ≤ B * (‖u‖ / r) ^ k :=
          mul_le_mul_of_nonneg_right (hB k) (pow_nonneg (div_nonneg (norm_nonneg u) hr_pos.le) k)
  have hc_deriv : ∀ k : ℕ, c k = iteratedDeriv k f 0 / (k.factorial : ℂ) := by
    intro k
    have hfat := hp₀.factorial_smul (1 : ℂ) k
    have hfac : (k.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
    rw [eq_div_iff hfac]
    have hmul : (k.factorial : ℂ) • p₀ k (fun _ => 1) = iteratedDeriv k f 0 := by
      simpa [nsmul_eq_mul, iteratedDeriv_eq_iteratedFDeriv] using hfat
    simpa [c, smul_eq_mul, mul_comm] using hmul
  exact ⟨c, hc0, hc1, hc_deriv, hsumm, hhasSum_all⟩

/-- Existence of a holomorphic square root g on ball 0 1 for a nonvanishing holomorphic ψ
with ψ 0 = 1 and deriv ψ 0 = 0. -/
lemma exists_holo_sqrt_on_unit_ball {ψ : ℂ → ℂ}
    (hψ_diff : DifferentiableOn ℂ ψ (ball (0 : ℂ) 1))
    (hψ_ne : ∀ u ∈ ball (0 : ℂ) 1, ψ u ≠ 0)
    (hψ_0 : ψ 0 = 1) (hψ'_0 : deriv ψ 0 = 0) :
    ∃ g : ℂ → ℂ, DifferentiableOn ℂ g (ball (0 : ℂ) 1) ∧
      g 0 = 1 ∧ deriv g 0 = 0 ∧ ∀ u ∈ ball (0 : ℂ) 1, g u ^ 2 = ψ u := by
  let q : ℂ → ℂ := fun u => deriv ψ u / ψ u
  have hq_diff : DifferentiableOn ℂ q (ball (0 : ℂ) 1) :=
    (hψ_diff.deriv isOpen_ball).div hψ_diff hψ_ne
  obtain ⟨c, _, _, _, hc_summ, hc_sum⟩ := exists_power_series_on_unit_ball hq_diff
  let L : ℂ → ℂ := fun u => ∑' k : ℕ, (c k / ((k + 1 : ℕ) : ℂ)) * u ^ (k + 1)
  have hL_0 : L 0 = 0 := by
    simp [L]
  have hL_deriv : ∀ u ∈ ball (0 : ℂ) 1, HasDerivAt L (q u) u := by
    intro u hu
    have hu_lt : ‖u‖ < 1 := mem_ball_zero_iff.mp hu
    let r : ℝ := (‖u‖ + 1) / 2
    have hr_pos : 0 < r := by dsimp only [r]; linarith [norm_nonneg u]
    have hr_lt1 : r < 1 := by dsimp only [r]; linarith
    have hu_ballr : u ∈ ball (0 : ℂ) r := by
      rw [mem_ball_zero_iff]; dsimp only [r]; linarith
    have hr_ball1 : (r : ℂ) ∈ ball (0 : ℂ) 1 := by
      rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_of_nonneg hr_pos.le]
      exact hr_lt1
    have hsumm_r : Summable (fun k : ℕ => ‖c k‖ * r ^ k) := by
      simpa [Complex.norm_real, Real.norm_of_nonneg hr_pos.le] using hc_summ (r : ℂ) hr_ball1
    let SN : ℕ → ℂ → ℂ := fun N z => ∑ k ∈ Finset.range N, (c k / ((k + 1 : ℕ) : ℂ)) * z ^ (k + 1)
    let SN' : ℕ → ℂ → ℂ := fun N z => ∑ k ∈ Finset.range N, c k * z ^ k
    have hSN_deriv : ∀ N : ℕ, ∀ z ∈ ball (0 : ℂ) r, HasDerivAt (SN N) (SN' N z) z := by
      intro N z _
      have h1 := HasDerivAt.fun_sum (u := Finset.range N)
        (A := fun k w => (c k / ((k + 1 : ℕ) : ℂ)) * w ^ (k + 1))
        (A' := fun k => (c k / ((k + 1 : ℕ) : ℂ)) * (((k + 1 : ℕ) : ℂ) * z ^ k))
        (fun k _ => by
          simpa [Nat.add_sub_cancel] using (hasDerivAt_pow (k + 1) z).const_mul (c k / ((k + 1 : ℕ) : ℂ)))
      refine h1.congr_deriv ?_
      apply Finset.sum_congr rfl
      intro k _
      have hne : ((k + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero k)
      field_simp [hne]
    have hSN'_unif : TendstoUniformlyOn SN' q atTop (ball (0 : ℂ) r) := by
      have h1 := tendstoUniformlyOn_tsum_nat hsumm_r (f := fun k z => c k * z ^ k)
        (s := ball (0 : ℂ) r) fun k z hz => by
          rw [norm_mul, norm_pow]
          exact mul_le_mul_of_nonneg_left
            (pow_le_pow_left₀ (norm_nonneg z) (le_of_lt (mem_ball_zero_iff.mp hz)) k)
            (norm_nonneg _)
      refine h1.congr_right fun z hz => ?_
      exact (hc_sum z (Metric.ball_subset_ball hr_lt1.le hz)).tsum_eq
    have hSN_pt : ∀ z ∈ ball (0 : ℂ) r, Tendsto (fun N => SN N z) atTop (nhds (L z)) := by
      intro z hz
      have hsumm_z : Summable (fun k : ℕ => (c k / ((k + 1 : ℕ) : ℂ)) * z ^ (k + 1)) := by
        refine Summable.of_norm_bounded (g := fun k => ‖c k‖ * r ^ k) hsumm_r fun k => ?_
        rw [norm_mul, norm_div, norm_pow]
        have hden : (1 : ℝ) ≤ ‖((k + 1 : ℕ) : ℂ)‖ := by
          rw [Complex.norm_natCast]
          exact_mod_cast Nat.succ_pos k
        have hdiv_le : ‖c k‖ / ‖((k + 1 : ℕ) : ℂ)‖ ≤ ‖c k‖ :=
          div_le_self (norm_nonneg _) hden
        have hzp : ‖z‖ ^ (k + 1) ≤ r ^ k := by
          have hz_lt : ‖z‖ < r := mem_ball_zero_iff.mp hz
          calc ‖z‖ ^ (k + 1) = ‖z‖ ^ k * ‖z‖ := pow_succ _ _
            _ ≤ r ^ k * 1 := mul_le_mul (pow_le_pow_left₀ (norm_nonneg z) hz_lt.le k)
                (le_trans hz_lt.le hr_lt1.le) (norm_nonneg z) (pow_nonneg hr_pos.le k)
            _ = r ^ k := mul_one _
        exact mul_le_mul hdiv_le hzp (pow_nonneg (norm_nonneg z) _) (norm_nonneg _)
      exact hsumm_z.hasSum.tendsto_sum_nat
    exact hasDerivAt_of_tendstoLocallyUniformlyOn isOpen_ball hSN'_unif.tendstoLocallyUniformlyOn
      (Filter.Eventually.of_forall hSN_deriv) hSN_pt hu_ballr
  have hψ_exp : ∀ u ∈ ball (0 : ℂ) 1, ψ u = Complex.exp (L u) := by
    intro u hu
    let F : ℝ → ℂ := fun t => ψ ((t : ℂ) * u) * Complex.exp (-L ((t : ℂ) * u))
    have hF_deriv : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt F 0 t := by
      intro t ht
      have htu : (t : ℂ) * u ∈ ball (0 : ℂ) 1 := by
        rw [mem_ball_zero_iff, norm_mul, Complex.norm_real, Real.norm_of_nonneg ht.1]
        have hu_lt : ‖u‖ < 1 := mem_ball_zero_iff.mp hu
        calc t * ‖u‖ ≤ 1 * ‖u‖ := mul_le_mul_of_nonneg_right ht.2 (norm_nonneg u)
          _ = ‖u‖ := one_mul _
          _ < 1 := hu_lt
      have hlin : HasDerivAt (fun s : ℝ => (s : ℂ) * u) u t := by
        simpa [one_mul] using Complex.ofRealCLM.hasDerivAt.mul_const u
      have hψ_da : HasDerivAt ψ (deriv ψ ((t : ℂ) * u)) ((t : ℂ) * u) :=
        hψ_diff.hasDerivAt (isOpen_ball.mem_nhds htu)
      have h1 : HasDerivAt (fun s : ℝ => ψ ((s : ℂ) * u)) (deriv ψ ((t : ℂ) * u) * u) t :=
        ((hψ_da.hasFDerivAt.restrictScalars ℝ).comp_hasDerivAt t hlin).congr_deriv (by simp [mul_comm])
      have hL_da : HasDerivAt L (q ((t : ℂ) * u)) ((t : ℂ) * u) := hL_deriv ((t : ℂ) * u) htu
      have hL_comp : HasDerivAt (fun s : ℝ => L ((s : ℂ) * u)) (q ((t : ℂ) * u) * u) t := by
        have h := (hL_da.hasFDerivAt.restrictScalars ℝ).comp_hasDerivAt t hlin
        refine h.congr_deriv ?_
        simp
        ring
      have h2 : HasDerivAt (fun s : ℝ => Complex.exp (-L ((s : ℂ) * u)))
          (Complex.exp (-L ((t : ℂ) * u)) * (-(q ((t : ℂ) * u) * u))) t :=
        hL_comp.neg.cexp
      have h3 := h1.mul h2
      refine h3.congr_deriv ?_
      have hne := hψ_ne _ htu
      dsimp only [q]
      field_simp [hne]
      ring
    have hF_const : F 1 = F 0 :=
      (convex_Icc (0 : ℝ) 1).is_const_of_fderivWithin_eq_zero
        (fun t ht => (hF_deriv t ht).differentiableAt.differentiableWithinAt)
        (fun t ht => by
          have hd := (hF_deriv t ht).hasFDerivAt.hasFDerivWithinAt (s := Icc (0 : ℝ) 1)
          rw [hd.fderivWithin (uniqueDiffOn_Icc (zero_lt_one : (0 : ℝ) < 1) t ht)]
          ext; simp)
        ⟨zero_le_one, le_rfl⟩ ⟨le_rfl, zero_le_one⟩
    have hF1 : F 1 = ψ u * Complex.exp (-L u) := by simp [F]
    have hF0 : F 0 = 1 := by simp [F, hψ_0, hL_0]
    rw [hF1, hF0] at hF_const
    calc ψ u = ψ u * Complex.exp (-L u) * Complex.exp (L u) := by
          rw [mul_assoc, ← Complex.exp_add, neg_add_cancel, Complex.exp_zero, mul_one]
      _ = 1 * Complex.exp (L u) := by rw [hF_const]
      _ = Complex.exp (L u) := one_mul _
  let g : ℂ → ℂ := fun u => Complex.exp (L u / 2)
  refine ⟨g, ?_, ?_, ?_, ?_⟩
  · intro u hu
    have hda : HasDerivAt g (Complex.exp (L u / 2) * (q u / 2)) u :=
      ((hL_deriv u hu).div_const 2).cexp
    exact hda.differentiableAt.differentiableWithinAt
  · simp [g, hL_0]
  · have hda : HasDerivAt g (Complex.exp (L 0 / 2) * (q 0 / 2)) 0 :=
      ((hL_deriv 0 (Metric.mem_ball_self zero_lt_one)).div_const 2).cexp
    rw [hda.deriv]
    simp [q, hψ'_0]
  · intro u hu
    dsimp only [g]
    rw [sq, ← Complex.exp_add, add_halves, ← hψ_exp u hu]

end PowerSeriesAndSqrt

section FibreAverage

/-- Main exterior inverse expansion and fibre-average identity for any monic polynomial G of
degree n >= 2 whose critical values all lie in closedBall 0 1. -/
theorem exterior_fibre_average {n : ℕ} (hn : 2 ≤ n) {G : ℂ[X]}
    (hGm : G.Monic) (hGd : G.natDegree = n)
    (hGcrit : ∀ x : ℂ, G.derivative.IsRoot x → ‖G.eval x‖ ≤ 1) :
    let S : ℂ[X] → ℂ → ℝ := fun Q w =>
      ((Q - C w).roots.map (fun z => (‖Q.derivative.eval z‖)⁻¹)).sum
    ∃ (φ g : ℂ → ℂ) (h : ℕ → ℂ),
      DifferentiableOn ℂ φ (ball (0 : ℂ) 1) ∧ φ 0 = 1 ∧
      (∀ u ∈ ball (0 : ℂ) 1, u ≠ 0 → u ^ n * G.eval (φ u / u) = 1) ∧
      DifferentiableOn ℂ g (ball (0 : ℂ) 1) ∧ g 0 = 1 ∧
      (∀ u ∈ ball (0 : ℂ) 1, g u ^ 2 = φ u - u * deriv φ u) ∧
      h n = iteratedDeriv n g 0 / (n.factorial : ℂ) ∧
      (∀ r : ℝ, 1 < r → Summable (fun j : ℕ => ‖h (j + 2)‖ * r ^ (-(((j + 2 : ℕ) : ℝ))))) ∧
      ∀ ρ : ℝ, 1 < ρ → ∀ θ : ℝ,
        S G ((ρ : ℂ) * Complex.exp (Complex.I * (θ : ℂ))) =
          (ρ ^ (1 / (n : ℝ) - 1) / (n : ℝ)) *
            ∑ ν : Fin n,
              ‖(1 : ℂ) + ∑' j : ℕ,
                h (j + 2) *
                  ((ρ ^ (-(((j + 2 : ℕ) : ℝ) / (n : ℝ))) : ℝ) : ℂ) *
                  Complex.exp (-Complex.I *
                    ((((j + 2 : ℕ) : ℝ) * (θ + 2 * Real.pi * ((ν : ℕ) : ℝ)) /
                      (n : ℝ) : ℝ) : ℂ))‖ ^ 2 := by
  intro S
  obtain ⟨φ, hφ_diff, hφ_0, hφ_H⟩ := exists_global_branch hn hGm hGd hGcrit
  let ψ : ℂ → ℂ := fun u => φ u - u * deriv φ u
  have hψ_diff : DifferentiableOn ℂ ψ (ball (0 : ℂ) 1) :=
    hφ_diff.sub (differentiableOn_id.mul (hφ_diff.deriv isOpen_ball))
  have hψ_0 : ψ 0 = 1 := by simp [ψ, hφ_0]
  have hψ'_0 : deriv ψ 0 = 0 := by
    have h1 : HasDerivAt φ (deriv φ 0) 0 := hφ_diff.hasDerivAt (isOpen_ball.mem_nhds (Metric.mem_ball_self zero_lt_one))
    have h2 : HasDerivAt (deriv φ) (deriv (deriv φ) 0) 0 :=
      (hφ_diff.deriv isOpen_ball).hasDerivAt (isOpen_ball.mem_nhds (Metric.mem_ball_self zero_lt_one))
    have h3 : HasDerivAt ψ (deriv φ 0 - (1 * deriv φ 0 + 0 * deriv (deriv φ) 0)) 0 :=
      h1.sub ((hasDerivAt_id (0 : ℂ)).mul h2)
    rw [h3.deriv]
    ring
  have hderiv_id : ∀ u ∈ ball (0 : ℂ) 1, u ≠ 0 →
      u ^ (n - 1) * G.derivative.eval (φ u / u) * ψ u = (n : ℂ) := by
    intro u hu hu0
    have hopen : IsOpen (ball (0 : ℂ) 1 \ {(0 : ℂ)}) := isOpen_ball.sdiff isClosed_singleton
    have hmem : u ∈ ball (0 : ℂ) 1 \ {(0 : ℂ)} := ⟨hu, hu0⟩
    have hφ_da : HasDerivAt φ (deriv φ u) u := hφ_diff.hasDerivAt (isOpen_ball.mem_nhds hu)
    have hquot_da : HasDerivAt (fun w : ℂ => φ w / w) ((deriv φ u * u - φ u * 1) / u ^ 2) u :=
      hφ_da.div (hasDerivAt_id u) hu0
    have hG_da : HasDerivAt (fun w : ℂ => G.eval (φ w / w))
        (G.derivative.eval (φ u / u) * ((deriv φ u * u - φ u * 1) / u ^ 2)) u :=
      HasDerivAt.comp (h₂ := fun z : ℂ => G.eval z) (h := fun w : ℂ => φ w / w) u
        (G.hasDerivAt (φ u / u)) hquot_da
    have hprod_da : HasDerivAt (fun w : ℂ => w ^ n * G.eval (φ w / w))
        (((n : ℂ) * u ^ (n - 1)) * G.eval (φ u / u) +
          u ^ n * (G.derivative.eval (φ u / u) * ((deriv φ u * u - φ u * 1) / u ^ 2))) u :=
      (hasDerivAt_pow n u).mul hG_da
    have hconst_ev : (fun w : ℂ => w ^ n * G.eval (φ w / w)) =ᶠ[nhds u] (fun _ => (1 : ℂ)) := by
      filter_upwards [hopen.mem_nhds hmem] with w hw
      rw [← Hpoly_eq_mul_eval hGd hw.2, hφ_H w hw.1]
    have hzero_da : HasDerivAt (fun w : ℂ => w ^ n * G.eval (φ w / w)) 0 u :=
      (hasDerivAt_const u (1 : ℂ)).congr_of_eventuallyEq hconst_ev
    have heq0 := hprod_da.unique hzero_da
    have hGu : u ^ n * G.eval (φ u / u) = 1 := by
      rw [← Hpoly_eq_mul_eval hGd hu0, hφ_H u hu]
    have hpow_u : u ^ n = u * u ^ (n - 1) := by
      conv_lhs => rw [show n = 1 + (n - 1) by omega, pow_add, pow_one]
    have hmul_u := congr_arg (fun z => u * z) heq0
    simp only [mul_zero, mul_add] at hmul_u
    have hterm1 : u * ((n : ℂ) * u ^ (n - 1) * G.eval (φ u / u)) = (n : ℂ) := by
      calc u * ((n : ℂ) * u ^ (n - 1) * G.eval (φ u / u))
          = (n : ℂ) * ((u * u ^ (n - 1)) * G.eval (φ u / u)) := by ring
        _ = (n : ℂ) * (u ^ n * G.eval (φ u / u)) := by rw [← hpow_u]
        _ = (n : ℂ) * 1 := by rw [hGu]
        _ = (n : ℂ) := mul_one _
    have hterm2 : u * (u ^ n * (G.derivative.eval (φ u / u) * ((deriv φ u * u - φ u * 1) / u ^ 2))) =
        -(u ^ (n - 1) * G.derivative.eval (φ u / u) * ψ u) := by
      dsimp only [ψ]
      rw [hpow_u]
      field_simp [hu0]
      ring
    rw [hterm1, hterm2] at hmul_u
    linear_combination -hmul_u
  have hψ_ne : ∀ u ∈ ball (0 : ℂ) 1, ψ u ≠ 0 := by
    intro u hu
    by_cases hu0 : u = 0
    · subst hu0; rw [hψ_0]; exact one_ne_zero
    · intro h0
      have h1 := hderiv_id u hu hu0
      rw [h0, mul_zero] at h1
      exact Nat.cast_ne_zero.mpr (by omega) h1.symm
  obtain ⟨g, hg_diff, hg_0, hg'_0, hg_sq⟩ :=
    exists_holo_sqrt_on_unit_ball hψ_diff hψ_ne hψ_0 hψ'_0
  obtain ⟨h, hh0, hh1, hh_deriv, hh_summ, hh_sum⟩ := exists_power_series_on_unit_ball hg_diff
  have hh0_eq : h 0 = 1 := hh0.trans hg_0
  have hh1_eq : h 1 = 0 := hh1.trans hg'_0
  have hsumm_r : ∀ r : ℝ, 1 < r →
      Summable (fun j : ℕ => ‖h (j + 2)‖ * r ^ (-(((j + 2 : ℕ) : ℝ)))) := by
    intro r hr
    have hr_pos : 0 < r := by linarith
    have hinv_ball : ((r⁻¹ : ℝ) : ℂ) ∈ ball (0 : ℂ) 1 := by
      rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr hr_pos.le)]
      exact inv_lt_one_of_one_lt₀ hr
    have hs := hh_summ ((r⁻¹ : ℝ) : ℂ) hinv_ball
    have hs_shift : Summable (fun j : ℕ => ‖h (j + 2)‖ * ‖((r⁻¹ : ℝ) : ℂ)‖ ^ (j + 2)) :=
      hs.comp_injective (fun a b hab => by omega)
    refine hs_shift.congr fun j => ?_
    rw [Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr hr_pos.le),
      Real.rpow_neg hr_pos.le, Real.rpow_natCast, inv_pow]
  have hg_expand : ∀ u ∈ ball (0 : ℂ) 1,
      g u = (1 : ℂ) + ∑' j : ℕ, h (j + 2) * u ^ (j + 2) := by
    intro u hu
    have hs := hh_sum u hu
    have hs2 : HasSum (fun j : ℕ => h (j + 2) * u ^ (j + 2))
        (g u - ∑ k ∈ Finset.range 2, h k * u ^ k) :=
      (hasSum_nat_add_iff' 2).mpr hs
    have hsum2 : ∑ k ∈ Finset.range 2, h k * u ^ k = 1 := by
      simp [Finset.sum_range_succ, hh0_eq, hh1_eq]
    rw [hsum2] at hs2
    have heq := hs2.tsum_eq
    linear_combination -heq
  refine ⟨φ, g, h, hφ_diff, hφ_0, fun u hu hu0 => by rw [← Hpoly_eq_mul_eval hGd hu0, hφ_H u hu], hg_diff, hg_0, hg_sq, hh_deriv n, hsumm_r, ?_⟩
  intro ρ hρ θ
  have hρ_pos : 0 < ρ := by linarith
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  let α : Fin n → ℝ := fun ν => (θ + 2 * Real.pi * ((ν : ℕ) : ℝ)) / (n : ℝ)
  let e_neg : Fin n → ℂ := fun ν => Complex.exp (-Complex.I * (α ν : ℂ))
  let u_ray : ℝ → Fin n → ℂ := fun t ν => (t : ℂ) * e_neg ν
  let z_ray : ℝ → Fin n → ℂ := fun t ν => φ (u_ray t ν) / u_ray t ν
  have he_norm : ∀ ν : Fin n, ‖e_neg ν‖ = 1 := by
    intro ν
    dsimp only [e_neg]
    have : -Complex.I * (α ν : ℂ) = ((-(α ν) : ℝ) : ℂ) * Complex.I := by push_cast; ring
    rw [this, Complex.norm_exp_ofReal_mul_I]
  have he_ne : ∀ ν : Fin n, e_neg ν ≠ 0 := fun ν => Complex.exp_ne_zero _
  have hu_in : ∀ t ∈ Ioo (0 : ℝ) 1, ∀ ν : Fin n, u_ray t ν ∈ ball (0 : ℂ) 1 := by
    intro t ht ν
    rw [mem_ball_zero_iff]
    dsimp only [u_ray]
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg ht.1.le, he_norm, mul_one]
    exact ht.2
  have hu_ne : ∀ t ∈ Ioo (0 : ℝ) 1, ∀ ν : Fin n, u_ray t ν ≠ 0 := by
    intro t ht ν
    exact mul_ne_zero (Complex.ofReal_ne_zero.mpr ht.1.ne') (he_ne ν)
  have he_pow : ∀ ν : Fin n, (e_neg ν) ^ n = Complex.exp (-Complex.I * (θ : ℂ)) := by
    intro ν
    dsimp only [e_neg, α]
    rw [← Complex.exp_nat_mul]
    have hexp : (n : ℂ) * (-Complex.I * (((θ + 2 * Real.pi * ((ν : ℕ) : ℝ)) / (n : ℝ) : ℝ) : ℂ)) =
        -Complex.I * (θ : ℂ) + (-(ν : ℕ) : ℤ) * (2 * Real.pi * Complex.I) := by
      have hn_c : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      push_cast
      field_simp [hn_c]
      ring
    rw [hexp, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
  have hG_zray : ∀ t ∈ Ioo (0 : ℝ) 1, ∀ ν : Fin n,
      G.eval (z_ray t ν) = (((t ^ n)⁻¹ : ℝ) : ℂ) * Complex.exp (Complex.I * (θ : ℂ)) := by
    intro t ht ν
    have hH := hφ_H (u_ray t ν) (hu_in t ht ν)
    rw [Hpoly_eq_mul_eval hGd (hu_ne t ht ν)] at hH
    have hpow : (u_ray t ν) ^ n = ((t ^ n : ℝ) : ℂ) * Complex.exp (-Complex.I * (θ : ℂ)) := by
      dsimp only [u_ray]
      rw [mul_pow, he_pow ν]
      push_cast; rfl
    rw [hpow] at hH
    have h1 : G.eval (z_ray t ν) = (((t ^ n : ℝ) : ℂ) * Complex.exp (-Complex.I * (θ : ℂ)))⁻¹ :=
      eq_inv_of_mul_eq_one_right hH
    rw [h1, mul_inv, ← Complex.exp_neg, neg_mul, neg_neg]
    push_cast; rfl
  have hz_inj : ∀ t ∈ Ioo (0 : ℝ) 1, Function.Injective (z_ray t) := by
    intro t₀ ht₀ ν μ h_eq
    by_contra hne_νμ
    let A : Set ℝ := {t ∈ Ioo (0 : ℝ) 1 | z_ray t ν = z_ray t μ}
    have hz_cont : ∀ i : Fin n, ContinuousOn (fun t : ℝ => z_ray t i) (Ioo 0 1) := by
      intro i
      have hu_cont : ContinuousOn (fun t : ℝ => u_ray t i) (Ioo 0 1) :=
        (Complex.continuous_ofReal.mul continuous_const).continuousOn
      have hφ_comp : ContinuousOn (fun t : ℝ => φ (u_ray t i)) (Ioo 0 1) :=
        hφ_diff.continuousOn.comp hu_cont (fun t ht => hu_in t ht i)
      exact hφ_comp.div hu_cont (fun t ht => hu_ne t ht i)
    have hA_open : IsOpen A := by
      rw [isOpen_iff_mem_nhds]
      intro t ht
      obtain ⟨ht_ioo, hzt_eq⟩ := ht
      set z₀ := z_ray t ν
      have hG'_ne : G.derivative.eval z₀ ≠ 0 := by
        intro hroot
        have hle := hGcrit z₀ hroot
        rw [hG_zray t ht_ioo ν] at hle
        have hnorm_rhs : ‖(((t ^ n)⁻¹ : ℝ) : ℂ) * Complex.exp (Complex.I * (θ : ℂ))‖ = (t ^ n)⁻¹ := by
          rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr (pow_nonneg ht_ioo.1.le n))]
          have : Complex.I * (θ : ℂ) = (θ : ℂ) * Complex.I := mul_comm _ _
          rw [this, Complex.norm_exp_ofReal_mul_I, mul_one]
        rw [hnorm_rhs] at hle
        have htn_lt : t ^ n < 1 := pow_lt_one₀ ht_ioo.1.le ht_ioo.2 (by omega)
        have htn_pos : 0 < t ^ n := pow_pos ht_ioo.1 n
        have : 1 < (t ^ n)⁻¹ := one_lt_inv₀ htn_pos |>.mpr htn_lt
        linarith
      have hG_fderiv : HasStrictFDerivAt (fun z : ℂ => G.eval z)
          ((mulCLE (G.derivative.eval z₀) hG'_ne : ℂ →L[ℂ] ℂ)) z₀ := by
        refine (G.hasStrictDerivAt z₀).hasStrictFDerivAt.congr_fderiv ?_
        apply ContinuousLinearMap.ext
        intro w
        simp [mulCLE, mul_comm]
      let eG := hG_fderiv.toOpenPartialHomeomorph (fun z : ℂ => G.eval z)
      have hz₀_src : z₀ ∈ eG.source := hG_fderiv.mem_toOpenPartialHomeomorph_source
      have hcont1 : ContinuousAt (fun s => z_ray s ν) t :=
        (hz_cont ν).continuousAt (isOpen_Ioo.mem_nhds ht_ioo)
      have hcont2 : ContinuousAt (fun s => z_ray s μ) t :=
        (hz_cont μ).continuousAt (isOpen_Ioo.mem_nhds ht_ioo)
      have hev1 : ∀ᶠ s in nhds t, z_ray s ν ∈ eG.source :=
        hcont1.eventually (eG.open_source.mem_nhds hz₀_src)
      have hev2 : ∀ᶠ s in nhds t, z_ray s μ ∈ eG.source := by
        have : z_ray t μ ∈ eG.source := by rwa [← hzt_eq]
        exact hcont2.eventually (eG.open_source.mem_nhds this)
      filter_upwards [isOpen_Ioo.mem_nhds ht_ioo, hev1, hev2] with s hs hs1 hs2
      refine ⟨hs, ?_⟩
      have hGe : eG (z_ray s ν) = eG (z_ray s μ) := by
        change G.eval (z_ray s ν) = G.eval (z_ray s μ)
        rw [hG_zray s hs ν, hG_zray s hs μ]
      exact eG.injOn hs1 hs2 hGe
    have hB_open : IsOpen (Ioo (0 : ℝ) 1 \ A) := by
      rw [isOpen_iff_mem_nhds]
      intro t ht
      obtain ⟨ht_ioo, htA⟩ := ht
      have hne : z_ray t ν ≠ z_ray t μ := fun h => htA ⟨ht_ioo, h⟩
      have hcont1 : ContinuousAt (fun s => z_ray s ν) t :=
        (hz_cont ν).continuousAt (isOpen_Ioo.mem_nhds ht_ioo)
      have hcont2 : ContinuousAt (fun s => z_ray s μ) t :=
        (hz_cont μ).continuousAt (isOpen_Ioo.mem_nhds ht_ioo)
      have hev : ∀ᶠ s in nhds t, z_ray s ν ≠ z_ray s μ :=
        ((hcont1.sub hcont2).eventually_ne (sub_ne_zero.mpr hne)).mono fun s hs => sub_ne_zero.mp hs
      filter_upwards [isOpen_Ioo.mem_nhds ht_ioo, hev] with s hs hsne
      exact ⟨hs, fun h => hsne h.2⟩
    have hA_all : ∀ t ∈ Ioo (0 : ℝ) 1, z_ray t ν = z_ray t μ := by
      intro t ht
      by_contra hne
      have h1 : (Ioo (0 : ℝ) 1 ∩ A).Nonempty := ⟨t₀, ht₀, ht₀, h_eq⟩
      have h2 : (Ioo (0 : ℝ) 1 ∩ (Ioo (0 : ℝ) 1 \ A)).Nonempty := ⟨t, ht, ht, fun h => hne h.2⟩
      have hsub : Ioo (0 : ℝ) 1 ⊆ A ∪ (Ioo (0 : ℝ) 1 \ A) := fun s hs => by
        by_cases h : s ∈ A
        · exact Or.inl h
        · exact Or.inr ⟨hs, h⟩
      obtain ⟨s, _, hsA, _, hsNA⟩ := isPreconnected_Ioo A (Ioo 0 1 \ A) hA_open hB_open hsub h1 h2
      exact hsNA hsA
    have htend : ∀ i : Fin n, Tendsto (fun t : ℝ => (t : ℂ) * z_ray t i)
        (nhdsWithin 0 (Ioi 0)) (nhds ((e_neg i)⁻¹)) := by
      intro i
      have hφ_cont0 : ContinuousAt φ 0 :=
        hφ_diff.continuousOn.continuousAt (isOpen_ball.mem_nhds (Metric.mem_ball_self zero_lt_one))
      have hu_tend0 : Tendsto (fun t : ℝ => u_ray t i) (nhdsWithin 0 (Ioi 0)) (nhds 0) := by
        have h1 : Tendsto (fun t : ℝ => (t : ℂ)) (nhdsWithin 0 (Ioi 0)) (nhds 0) :=
          (Complex.continuous_ofReal.tendsto 0).mono_left nhdsWithin_le_nhds
        simpa [u_ray] using h1.mul_const (e_neg i)
      have hφ_tend : Tendsto (fun t : ℝ => φ (u_ray t i) * (e_neg i)⁻¹)
          (nhdsWithin 0 (Ioi 0)) (nhds (1 * (e_neg i)⁻¹)) := by
        rw [← hφ_0]
        exact (hφ_cont0.tendsto.comp hu_tend0).mul_const (e_neg i)⁻¹
      rw [one_mul] at hφ_tend
      refine hφ_tend.congr' ?_
      filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with t ht
      dsimp only [z_ray, u_ray]
      have ht_c : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht.1.ne'
      field_simp [ht_c, he_ne i]
    have : (nhdsWithin (0 : ℝ) (Ioi 0)).NeBot := nhdsWithin_Ioi_neBot le_rfl
    have heq_ev : (fun t : ℝ => (t : ℂ) * z_ray t ν) =ᶠ[nhdsWithin 0 (Ioi 0)]
        (fun t : ℝ => (t : ℂ) * z_ray t μ) := by
      filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with t ht
      rw [hA_all t ht]
    have hinv_eq : (e_neg ν)⁻¹ = (e_neg μ)⁻¹ :=
      tendsto_nhds_unique (htend ν) ((htend μ).congr' heq_ev.symm)
    have he_eq : e_neg ν = e_neg μ := inv_injective hinv_eq
    have hexp_eq : Complex.exp (-Complex.I * (α ν : ℂ) - (-Complex.I * (α μ : ℂ))) = 1 := by
      rw [Complex.exp_sub, div_eq_one_iff_eq (Complex.exp_ne_zero _)]
      exact he_eq
    rw [Complex.exp_eq_one_iff] at hexp_eq
    obtain ⟨k, hk⟩ := hexp_eq
    have him := congr_arg Complex.im hk
    simp only [Complex.sub_im, Complex.mul_im, Complex.mul_re, Complex.neg_re, Complex.neg_im,
      Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.intCast_re, Complex.intCast_im, Complex.re_ofNat, Complex.im_ofNat,
      mul_zero, zero_mul, sub_zero, add_zero, neg_zero, mul_one] at him
    have hdiff : ((μ : ℕ) : ℝ) - ((ν : ℕ) : ℝ) = (k : ℝ) * (n : ℝ) := by
      dsimp only [α] at him
      have hn_ne : (n : ℝ) ≠ 0 := hn_pos.ne'
      have h2pi_ne : 2 * Real.pi ≠ 0 := mul_ne_zero two_ne_zero Real.pi_ne_zero
      have h1 : 2 * Real.pi * (((μ : ℕ) : ℝ) - ((ν : ℕ) : ℝ)) = 2 * Real.pi * ((k : ℝ) * (n : ℝ)) := by
        field_simp [hn_ne] at him
        linarith
      exact mul_left_cancel₀ h2pi_ne h1
    have hdiff_int : ((μ : ℕ) : ℤ) - ((ν : ℕ) : ℤ) = k * (n : ℤ) := by
      exact_mod_cast hdiff
    have hlt_n : |((μ : ℕ) : ℤ) - ((ν : ℕ) : ℤ)| < (n : ℤ) := by
      rw [abs_lt]
      omega
    rw [hdiff_int, abs_mul, abs_of_pos (by exact_mod_cast (by omega : 0 < n) : (0 : ℤ) < n)] at hlt_n
    have hk0 : k = 0 := by
      by_contra hk_ne
      have : 1 ≤ |k| := Int.one_le_abs hk_ne
      nlinarith
    rw [hk0, zero_mul] at hdiff_int
    have hval : (μ : ℕ) = (ν : ℕ) := by omega
    exact hne_νμ (Fin.ext hval.symm)
  let t : ℝ := ρ ^ (-(1 / (n : ℝ)))
  have ht_pos : 0 < t := Real.rpow_pos_of_pos hρ_pos _
  have ht_lt1 : t < 1 := by
    dsimp only [t]
    rw [Real.rpow_neg hρ_pos.le]
    exact inv_lt_one_of_one_lt₀ (Real.one_lt_rpow hρ (by positivity))
  have ht_ioo : t ∈ Ioo (0 : ℝ) 1 := ⟨ht_pos, ht_lt1⟩
  have ht_pow_n : t ^ n = ρ⁻¹ := by
    dsimp only [t]
    rw [← Real.rpow_natCast, ← Real.rpow_mul hρ_pos.le]
    have hexp : -(1 / (n : ℝ)) * (n : ℝ) = -1 := by field_simp [hn_pos.ne']
    rw [hexp, Real.rpow_neg_one]
  set w : ℂ := (ρ : ℂ) * Complex.exp (Complex.I * (θ : ℂ))
  have hz_eval : ∀ ν : Fin n, G.eval (z_ray t ν) = w := by
    intro ν
    rw [hG_zray t ht_ioo ν, ht_pow_n, inv_inv]
  let Q : ℂ[X] := G - C w
  have hQ_monic : Q.Monic := by
    have hlt : (C w).natDegree < G.natDegree := by rw [natDegree_C, hGd]; omega
    exact hGm.sub_of_left (Polynomial.degree_lt_degree hlt)
  have hQ_deg : Q.natDegree = n := by
    have hlt : (C w).natDegree < G.natDegree := by rw [natDegree_C, hGd]; omega
    rw [natDegree_sub_eq_left_of_natDegree_lt hlt, hGd]
  have hQ_ne : Q ≠ 0 := hQ_monic.ne_zero
  have hQ_card : Q.roots.card = n := by
    rw [IsAlgClosed.card_roots_eq_natDegree, hQ_deg]
  have hroots_eq : Q.roots = (Finset.univ.image (z_ray t)).val := by
    symm
    apply Multiset.eq_of_le_of_card_le
    · rw [Multiset.le_iff_subset (Finset.nodup _)]
      intro z hz
      rw [Finset.mem_val, Finset.mem_image] at hz
      obtain ⟨ν, _, rfl⟩ := hz
      rw [Polynomial.mem_roots hQ_ne, Polynomial.IsRoot, Polynomial.eval_sub, Polynomial.eval_C,
        hz_eval ν, sub_self]
    · rw [hQ_card, Finset.card_val, Finset.card_image_of_injective _ (hz_inj t ht_ioo),
        Finset.card_univ, Fintype.card_fin]
  dsimp only [S]
  change (Q.roots.map (fun z => (‖G.derivative.eval z‖)⁻¹)).sum = _
  rw [hroots_eq]
  have hsum_img : ((Finset.univ.image (z_ray t)).val.map (fun z => (‖G.derivative.eval z‖)⁻¹)).sum =
      ∑ ν : Fin n, (‖G.derivative.eval (z_ray t ν)‖)⁻¹ := by
    change ∑ z ∈ Finset.univ.image (z_ray t), (‖G.derivative.eval z‖)⁻¹ = _
    rw [Finset.sum_image (fun a _ b _ h => hz_inj t ht_ioo h)]
  rw [hsum_img, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro ν _
  have hid := hderiv_id (u_ray t ν) (hu_in t ht_ioo ν) (hu_ne t ht_ioo ν)
  have hnorm_id := congr_arg norm hid
  rw [norm_mul, norm_mul, norm_pow, Complex.norm_natCast] at hnorm_id
  have hu_norm : ‖u_ray t ν‖ = t := by
    dsimp only [u_ray]
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg ht_pos.le, he_norm ν, mul_one]
  rw [hu_norm] at hnorm_id
  have hψ_norm : ‖ψ (u_ray t ν)‖ = ‖g (u_ray t ν)‖ ^ 2 := by
    rw [← hg_sq (u_ray t ν) (hu_in t ht_ioo ν), norm_pow]
  rw [hψ_norm] at hnorm_id
  have hinv_eq : (‖G.derivative.eval (z_ray t ν)‖)⁻¹ = (t ^ (n - 1) / (n : ℝ)) * ‖g (u_ray t ν)‖ ^ 2 := by
    have hmul : ‖G.derivative.eval (z_ray t ν)‖ * ((t ^ (n - 1) / (n : ℝ)) * ‖g (u_ray t ν)‖ ^ 2) = 1 := by
      have : ‖G.derivative.eval (z_ray t ν)‖ * ((t ^ (n - 1) / (n : ℝ)) * ‖g (u_ray t ν)‖ ^ 2) =
          (t ^ (n - 1) * ‖G.derivative.eval (z_ray t ν)‖ * ‖g (u_ray t ν)‖ ^ 2) / (n : ℝ) := by ring
      rw [this, hnorm_id, div_self hn_pos.ne']
    exact (eq_inv_of_mul_eq_one_right hmul).symm
  rw [hinv_eq]
  have ht_pow_nm1 : t ^ (n - 1) = ρ ^ (1 / (n : ℝ) - 1) := by
    dsimp only [t]
    rw [← Real.rpow_natCast, ← Real.rpow_mul hρ_pos.le]
    congr 1
    rw [Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one]
    field_simp [hn_pos.ne']
    ring
  rw [ht_pow_nm1]
  congr 1
  congr 1
  rw [hg_expand (u_ray t ν) (hu_in t ht_ioo ν)]
  congr 1
  congr 1
  apply tsum_congr
  intro j
  dsimp only [u_ray, e_neg, α]
  rw [mul_pow, ← Complex.exp_nat_mul]
  have ht_pow_j : ((t : ℂ) ^ (j + 2)) = ((ρ ^ (-(((j + 2 : ℕ) : ℝ) / (n : ℝ))) : ℝ) : ℂ) := by
    norm_cast
    dsimp only [t]
    rw [← Real.rpow_natCast, ← Real.rpow_mul hρ_pos.le]
    congr 1
    ring
  rw [ht_pow_j, ← mul_assoc]
  congr 1
  congr 1
  push_cast
  ring

end FibreAverage

end Part2Exterior

end Erdos114H1Proof

theorem OMA.solution :
    OMA.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H3_R1_H1_R1_H2_R1_H4_R1.H2 := by
  intro n hn5 hn7 G hGm hGd hGcrit
  exact Erdos114H1Proof.Part2Exterior.exterior_fibre_average (by omega) hGm hGd hGcrit
