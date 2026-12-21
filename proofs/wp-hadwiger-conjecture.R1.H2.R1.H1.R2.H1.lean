import OMAReductions.R_wp_hadwiger_conjecture_R1_H2_R1_H1_R2

-- Proof of wp-hadwiger-conjecture.R1.H2.R1.H1.R2.H1
-- Proof: https://doi.org/10.5281/zenodo.24734429; builds on the Lean formalization of arXiv:2611.32334
-- John position and strict spherical mean-width bound (< 3/2) for symmetric non-parallelepipeds.

section
open Set Metric MeasureTheory
open scoped ENNReal Topology

namespace Hadwiger3D

noncomputable section

/-- Standard 3-dimensional Euclidean space `ℝ³`. -/
abbrev R3 := EuclideanSpace ℝ (Fin 3)

/-- The unit sphere `S² ⊂ ℝ³`. -/
abbrev S2 := Metric.sphere (0 : R3) 1

/-- Definition 2.1: A convex body in `ℝ³` is a compact convex set with nonempty interior. -/
def IsConvexBody (K : Set R3) : Prop :=
  IsCompact K ∧ Convex ℝ K ∧ (interior K).Nonempty

/-- Definition 2.3 (standard cube): `[-1, 1]³ ⊂ ℝ³`. -/
def unitCube : Set R3 :=
  {x : R3 | ∀ i : Fin 3, |x i| ≤ 1}

/-- Definition 2.3: A parallelepiped is an invertible affine image of `[-1, 1]³`. -/
def IsParallelepiped (K : Set R3) : Prop :=
  ∃ (A : R3 ≃L[ℝ] R3) (b : R3), K = (fun x => A x + b) '' unitCube

/-- Definition 2.5: Support function `h_C(u) = sup_{x ∈ C} ⟨x, u⟩`. -/
noncomputable def supportFn (C : Set R3) (u : R3) : ℝ :=
  sSup ((fun x : R3 => inner ℝ x u) '' C)

/-- Normalized spherical probability measure `σ̃` on `S²`. -/
noncomputable def σSphere : Measure S2 :=
  ((volume : Measure R3).toSphere Set.univ)⁻¹ • (volume : Measure R3).toSphere

instance instIsProbabilityMeasure_σSphere : IsProbabilityMeasure σSphere := by
  refine ⟨?_⟩
  unfold σSphere
  rw [Measure.smul_apply, smul_eq_mul]
  have hne0 : (volume : Measure R3).toSphere Set.univ ≠ 0 := by
    rw [Measure.toSphere_apply_univ]
    have hfin : Module.finrank ℝ R3 = 3 := finrank_euclideanSpace_fin
    rw [hfin]
    have hball : (volume : Measure R3) (Metric.ball (0 : R3) 1) ≠ 0 :=
      (isOpen_ball.measure_ne_zero volume (Metric.nonempty_ball.mpr zero_lt_one))
    exact mul_ne_zero (by norm_num) hball
  have hneTop : (volume : Measure R3).toSphere Set.univ ≠ ⊤ :=
    measure_ne_top _ _
  exact ENNReal.inv_mul_cancel hne0 hneTop

instance instIsOpenPosMeasure_σSphere : σSphere.IsOpenPosMeasure := by
  unfold σSphere
  have hne0 : ((volume : Measure R3).toSphere Set.univ)⁻¹ ≠ 0 :=
    ENNReal.inv_ne_zero.mpr (measure_ne_top _ _)
  exact {
    open_pos := fun U hUo hUne => by
      rw [Measure.smul_apply, smul_eq_mul]
      exact mul_ne_zero hne0 (Measure.IsOpenPosMeasure.open_pos U hUo hUne)
  }

/-- Orthogonal complement `w⊥` of `w ∈ ℝ³` as a closed submodule of `ℝ³`. -/
abbrev Perp (w : R3) : Submodule ℝ R3 :=
  (Submodule.span ℝ ({w} : Set R3))ᗮ

/-- Predicate that `(e1, e2)` is an orthonormal pair in `w⊥`. -/
def IsOrthonormalPair {w : R3} (e1 e2 : Perp w) : Prop :=
  ‖e1‖ = 1 ∧ ‖e2‖ = 1 ∧ inner ℝ e1 e2 = 0

/-- Definition 6.1: Irredundant 3D polytope containing `0` in its interior. -/
structure IrredundantPolytope where
  M : ℕ
  hM : 4 ≤ M
  n : Fin M → R3
  hn : ∀ i, ‖n i‖ = 1
  b : Fin M → ℝ
  hb : ∀ i, 0 < b i
  compact : IsCompact {x : R3 | ∀ i, inner ℝ (n i) x ≤ b i}
  irredundant : ∀ i : Fin M,
    ∃ x : R3, (∀ j, j ≠ i → inner ℝ (n j) x ≤ b j) ∧ b i < inner ℝ (n i) x

end

end Hadwiger3D
end

section
open Set Metric MeasureTheory
open scoped ENNReal Topology Pointwise

namespace Hadwiger3D

noncomputable section

/-- Standard basis vector `eᵢ` in `R3 = EuclideanSpace ℝ (Fin 3)`. -/
def stdBasisVec (i : Fin 3) : R3 :=
  EuclideanSpace.single i (1 : ℝ)

lemma inner_stdBasisVec (i : Fin 3) (x : R3) : inner ℝ (stdBasisVec i) x = x i := by
  simp [stdBasisVec, EuclideanSpace.inner_single_left]

/-- Induced map on the unit sphere `S²` from an orthogonal transformation `Q : R3 ≃ₗᵢ[ℝ] R3`. -/
def sphereMap (Q : R3 ≃ₗᵢ[ℝ] R3) : S2 → S2 :=
  fun u => ⟨Q u.1, by simp [mem_sphere_zero_iff_norm.mp u.2]⟩

@[simp]
lemma sphereMap_coe (Q : R3 ≃ₗᵢ[ℝ] R3) (u : S2) : (sphereMap Q u : R3) = Q u.1 := rfl

lemma continuous_sphereMap (Q : R3 ≃ₗᵢ[ℝ] R3) : Continuous (sphereMap Q) :=
  Continuous.subtype_mk (Q.continuous.comp continuous_subtype_val) _

/-- `sphereMap Q` as a homeomorphism `S2 ≃ₜ S2`. -/
def sphereHomeomorph (Q : R3 ≃ₗᵢ[ℝ] R3) : S2 ≃ₜ S2 where
  toFun := sphereMap Q
  invFun := sphereMap Q.symm
  left_inv u := Subtype.ext (Q.symm_apply_apply u.1)
  right_inv u := Subtype.ext (Q.apply_symm_apply u.1)
  continuous_toFun := continuous_sphereMap Q
  continuous_invFun := continuous_sphereMap Q.symm

/-- `sphereMap Q` as a measurable equivalence `S2 ≃ᵐ S2`. -/
def sphereMeasurableEquiv (Q : R3 ≃ₗᵢ[ℝ] R3) : S2 ≃ᵐ S2 :=
  (sphereHomeomorph Q).toMeasurableEquiv

@[simp]
lemma coe_sphereMeasurableEquiv (Q : R3 ≃ₗᵢ[ℝ] R3) :
    ⇑(sphereMeasurableEquiv Q) = sphereMap Q := rfl

lemma toSphere_univ_R3 :
    (volume : Measure R3).toSphere Set.univ = ENNReal.ofReal (4 * Real.pi) := by
  rw [Measure.toSphere_apply_univ, finrank_euclideanSpace_fin, EuclideanSpace.volume_ball_fin_three]
  simp only [ENNReal.ofReal_one, one_pow, one_mul]
  rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity)]
  congr 1
  push_cast
  ring

lemma toSphere_preimage_sphereMap (Q : R3 ≃ₗᵢ[ℝ] R3) {s : Set S2} (hs : MeasurableSet s) :
    (volume : Measure R3).toSphere (sphereMap Q ⁻¹' s) = (volume : Measure R3).toSphere s := by
  have hs' : MeasurableSet (sphereMap Q ⁻¹' s) := (continuous_sphereMap Q).measurable hs
  rw [Measure.toSphere_apply' _ hs', Measure.toSphere_apply' _ hs]
  congr 1
  have hpre :
      Set.Ioo (0 : ℝ) 1 • ((Subtype.val : S2 → R3) '' (sphereMap Q ⁻¹' s)) =
        Q ⁻¹' (Set.Ioo (0 : ℝ) 1 • ((Subtype.val : S2 → R3) '' s)) := by
    ext x
    constructor
    · rintro ⟨r, hr, _, ⟨u, hu, rfl⟩, rfl⟩
      refine ⟨r, hr, (sphereMap Q u).1, ⟨sphereMap Q u, hu, rfl⟩, ?_⟩
      simp [sphereMap, map_smul]
    · rintro ⟨r, hr, _, ⟨v, hv, rfl⟩, hEq⟩
      refine ⟨r, hr, (sphereMap Q.symm v).1, ⟨sphereMap Q.symm v, ?_, rfl⟩, ?_⟩
      · simpa [sphereMap] using hv
      · apply Q.injective
        simpa [sphereMap, map_smul] using hEq
  rw [hpre]
  exact Q.measurePreserving.measure_preimage_emb Q.toMeasurableEquiv.measurableEmbedding _

/-- `O(3)`-invariance of `σSphere`: every linear isometry equivalence of `ℝ³` preserves `σSphere`. -/
theorem sphereMap_measurePreserving (Q : R3 ≃ₗᵢ[ℝ] R3) :
    MeasurePreserving (sphereMap Q) σSphere σSphere := by
  refine ⟨(continuous_sphereMap Q).measurable, ?_⟩
  ext s hs
  rw [Measure.map_apply (continuous_sphereMap Q).measurable hs]
  simp only [σSphere, Measure.smul_apply, smul_eq_mul]
  rw [toSphere_preimage_sphereMap Q hs]

theorem integral_comp_sphereMap (Q : R3 ≃ₗᵢ[ℝ] R3) (g : S2 → ℝ) :
    ∫ u : S2, g (sphereMap Q u) ∂σSphere = ∫ u : S2, g u ∂σSphere :=
  (sphereMap_measurePreserving Q).integral_comp
    (sphereMeasurableEquiv Q).measurableEmbedding g

/-- Given an orthonormal triple `f : Fin 3 → R3`, construct `Q : R3 ≃ₗᵢ[ℝ] R3` mapping `eᵢ ↦ f i`. -/
def linearIsometryEquivOfOrthonormal {f : Fin 3 → R3} (hf : Orthonormal ℝ f) :
    R3 ≃ₗᵢ[ℝ] R3 :=
  let b : OrthonormalBasis (Fin 3) ℝ R3 :=
    (basisOfLinearIndependentOfCardEqFinrank hf.linearIndependent
      (by simp)).toOrthonormalBasis
      (by simpa [coe_basisOfLinearIndependentOfCardEqFinrank] using hf)
  b.repr.symm

lemma linearIsometryEquivOfOrthonormal_apply {f : Fin 3 → R3} (hf : Orthonormal ℝ f) (i : Fin 3) :
    linearIsometryEquivOfOrthonormal hf (stdBasisVec i) = f i := by
  unfold linearIsometryEquivOfOrthonormal stdBasisVec
  dsimp only
  set b : OrthonormalBasis (Fin 3) ℝ R3 :=
    (basisOfLinearIndependentOfCardEqFinrank hf.linearIndependent
      (by simp)).toOrthonormalBasis
      (by simpa [coe_basisOfLinearIndependentOfCardEqFinrank] using hf)
  have hbi : b i = f i := by
    simp [b, coe_basisOfLinearIndependentOfCardEqFinrank]
  rw [← hbi]
  apply b.repr.injective
  rw [b.repr.apply_symm_apply]
  ext j
  simp

/-- Every unit vector `w ∈ ℝ³` admits an orthonormal pair `(e1, e2)` in `Perp w`. -/
lemma exists_orthonormalPair_in_perp {w : R3} (hw : ‖w‖ = 1) :
    ∃ e1 e2 : Perp w, IsOrthonormalPair e1 e2 := by
  have hw0 : w ≠ 0 := by
    intro h
    rw [h, norm_zero] at hw
    norm_num at hw
  have hdim : Module.finrank ℝ (Perp w) = 2 := by
    have h1 : Module.finrank ℝ (Submodule.span ℝ ({w} : Set R3)) +
        Module.finrank ℝ (Perp w) = Module.finrank ℝ R3 :=
      Submodule.finrank_add_finrank_orthogonal (Submodule.span ℝ ({w} : Set R3))
    have h2 : Module.finrank ℝ (Submodule.span ℝ ({w} : Set R3)) = 1 :=
      finrank_span_singleton hw0
    have h3 : Module.finrank ℝ R3 = 3 := finrank_euclideanSpace_fin
    omega
  let b : OrthonormalBasis (Fin 2) ℝ (Perp w) :=
    (stdOrthonormalBasis ℝ (Perp w)).reindex (finCongr hdim)
  refine ⟨b 0, b 1, ?_, ?_, ?_⟩
  · exact b.orthonormal.1 0
  · exact b.orthonormal.1 1
  · exact b.orthonormal.2 (by decide : (0 : Fin 2) ≠ 1)

/-- Orthonormality of `![e1.1, e2.1, w]` given `‖w‖ = 1` and an orthonormal pair `(e1, e2)` in `Perp w`. -/
lemma orthonormal_triple_of_perp {w : R3} (hw : ‖w‖ = 1) {e1 e2 : Perp w}
    (h : IsOrthonormalPair e1 e2) :
    Orthonormal ℝ ![e1.1, e2.1, w] := by
  rcases h with ⟨h1, h2, h12⟩
  have h1w : inner ℝ e1.1 w = 0 := by
    have := (Submodule.mem_orthogonal_singleton_iff_inner_left).mp e1.2
    exact this
  have h2w : inner ℝ e2.1 w = 0 := by
    have := (Submodule.mem_orthogonal_singleton_iff_inner_left).mp e2.2
    exact this
  have hw1 : inner ℝ w e1.1 = 0 := by rw [real_inner_comm, h1w]
  have hw2 : inner ℝ w e2.1 = 0 := by rw [real_inner_comm, h2w]
  have h12' : inner ℝ e1.1 e2.1 = 0 := h12
  have h21' : inner ℝ e2.1 e1.1 = 0 := by rw [real_inner_comm, h12']
  refine ⟨?_, ?_⟩
  · intro i
    fin_cases i
    · simpa using h1
    · simpa using h2
    · simpa using hw
  · intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all

/-- Construct `Q : R3 ≃ₗᵢ[ℝ] R3` mapping `(e₁, e₂, e₃) ↦ (e1.1, e2.1, w)`. -/
def linearIsometryEquivOfPerpPair {w : R3} (hw : ‖w‖ = 1) {e1 e2 : Perp w}
    (h : IsOrthonormalPair e1 e2) : R3 ≃ₗᵢ[ℝ] R3 :=
  linearIsometryEquivOfOrthonormal (orthonormal_triple_of_perp hw h)

lemma linearIsometryEquivOfPerpPair_e2 {w : R3} (hw : ‖w‖ = 1) {e1 e2 : Perp w}
    (h : IsOrthonormalPair e1 e2) :
    linearIsometryEquivOfPerpPair hw h (stdBasisVec 2) = w := by
  simpa [linearIsometryEquivOfPerpPair] using
    linearIsometryEquivOfOrthonormal_apply (orthonormal_triple_of_perp hw h) 2

/-- For any unit vector `u₀`, there exists `Q : R3 ≃ₗᵢ[ℝ] R3` sending `e₃ ↦ u₀`. -/
lemma exists_linearIsometryEquiv_e2 {u₀ : R3} (hu : ‖u₀‖ = 1) :
    ∃ Q : R3 ≃ₗᵢ[ℝ] R3, Q (stdBasisVec 2) = u₀ := by
  obtain ⟨e1, e2, h⟩ := exists_orthonormalPair_in_perp hu
  exact ⟨linearIsometryEquivOfPerpPair hu h, linearIsometryEquivOfPerpPair_e2 hu h⟩

end

end Hadwiger3D
end

section
open Set Metric MeasureTheory
open scoped ENNReal Topology Pointwise

namespace Hadwiger3D

noncomputable section

/-- Spherical coordinates parameterization of the unit sphere `S² ⊂ ℝ³`. -/
def sphericalPt (ψ ϕ : ℝ) : R3 :=
  (WithLp.equiv 2 (Fin 3 → ℝ)).symm
    ![Real.sin ψ * Real.cos ϕ, Real.sin ψ * Real.sin ϕ, Real.cos ψ]

@[simp]
lemma sphericalPt_zero (ψ ϕ : ℝ) : sphericalPt ψ ϕ 0 = Real.sin ψ * Real.cos ϕ := rfl

@[simp]
lemma sphericalPt_one (ψ ϕ : ℝ) : sphericalPt ψ ϕ 1 = Real.sin ψ * Real.sin ϕ := rfl

@[simp]
lemma sphericalPt_two (ψ ϕ : ℝ) : sphericalPt ψ ϕ 2 = Real.cos ψ := rfl

lemma norm_sphericalPt (ψ ϕ : ℝ) : ‖sphericalPt ψ ϕ‖ = 1 := by
  have hsq : ‖sphericalPt ψ ϕ‖ ^ 2 = 1 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
    simp only [sphericalPt_zero, sphericalPt_one, sphericalPt_two, Real.norm_eq_abs, sq_abs]
    have h1 := Real.sin_sq_add_cos_sq ϕ
    have h2 := Real.sin_sq_add_cos_sq ψ
    nlinarith
  have hnonneg : 0 ≤ ‖sphericalPt ψ ϕ‖ := norm_nonneg _
  nlinarith

/-- `sphericalPt ψ ϕ` as a point on `S2`. -/
def sphericalPtS2 (ψ ϕ : ℝ) : S2 :=
  ⟨sphericalPt ψ ϕ, mem_sphere_zero_iff_norm.mpr (norm_sphericalPt ψ ϕ)⟩

@[simp]
lemma sphericalPtS2_coe (ψ ϕ : ℝ) : (sphericalPtS2 ψ ϕ : R3) = sphericalPt ψ ϕ := rfl

lemma continuous_sphericalPt : Continuous (fun p : ℝ × ℝ => sphericalPt p.1 p.2) := by
  unfold sphericalPt
  refine (PiLp.continuous_toLp 2 (fun _ : Fin 3 => ℝ)).comp ?_
  rw [continuous_pi_iff]
  intro i
  fin_cases i
  · exact (Real.continuous_sin.comp continuous_fst).mul (Real.continuous_cos.comp continuous_snd)
  · exact (Real.continuous_sin.comp continuous_fst).mul (Real.continuous_sin.comp continuous_snd)
  · exact Real.continuous_cos.comp continuous_fst

lemma continuous_sphericalPtS2 : Continuous (fun p : ℝ × ℝ => sphericalPtS2 p.1 p.2) :=
  Continuous.subtype_mk continuous_sphericalPt _

/-- The 3D spherical coordinate map `(r, ψ, ϕ) ↦ (r sin ψ cos ϕ, r sin ψ sin ϕ, r cos ψ)`. -/
private def sph3D (x : Fin 3 → ℝ) : Fin 3 → ℝ :=
  ![x 0 * Real.sin (x 1) * Real.cos (x 2),
    x 0 * Real.sin (x 1) * Real.sin (x 2),
    x 0 * Real.cos (x 1)]

/-- The open parameter box `(0, 1) × (0, π) × (0, 2π)`. -/
private def sphBox : Set (Fin 3 → ℝ) :=
  {x | x 0 ∈ Set.Ioo (0 : ℝ) 1 ∧ x 1 ∈ Set.Ioo (0 : ℝ) Real.pi ∧
       x 2 ∈ Set.Ioo (0 : ℝ) (2 * Real.pi)}

/-- Jacobian matrix of `sph3D` at `x = ![r, ψ, ϕ]`. -/
private def sphJacMat (x : Fin 3 → ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  !![Real.sin (x 1) * Real.cos (x 2),
     x 0 * Real.cos (x 1) * Real.cos (x 2),
     -(x 0 * Real.sin (x 1) * Real.sin (x 2));
     Real.sin (x 1) * Real.sin (x 2),
     x 0 * Real.cos (x 1) * Real.sin (x 2),
     x 0 * Real.sin (x 1) * Real.cos (x 2);
     Real.cos (x 1),
     -(x 0 * Real.sin (x 1)),
     0]

private def sphJac (x : Fin 3 → ℝ) : (Fin 3 → ℝ) →L[ℝ] (Fin 3 → ℝ) :=
  (Matrix.toLin' (sphJacMat x)).toContinuousLinearMap

private lemma det_sphJac (x : Fin 3 → ℝ) : (sphJac x).det = x 0 ^ 2 * Real.sin (x 1) := by
  change LinearMap.det (Matrix.toLin' (sphJacMat x)) = x 0 ^ 2 * Real.sin (x 1)
  rw [LinearMap.det_toLin', sphJacMat, Matrix.det_fin_three]
  simp only [Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one, Matrix.cons_val]
  have hfac :
      Real.sin (x 1) * Real.cos (x 2) * (x 0 * Real.cos (x 1) * Real.sin (x 2)) * 0 -
        Real.sin (x 1) * Real.cos (x 2) * (x 0 * Real.sin (x 1) * Real.cos (x 2)) *
          -(x 0 * Real.sin (x 1)) -
        x 0 * Real.cos (x 1) * Real.cos (x 2) * (Real.sin (x 1) * Real.sin (x 2)) * 0 +
        x 0 * Real.cos (x 1) * Real.cos (x 2) * (x 0 * Real.sin (x 1) * Real.cos (x 2)) *
          Real.cos (x 1) +
        -(x 0 * Real.sin (x 1) * Real.sin (x 2)) * (Real.sin (x 1) * Real.sin (x 2)) *
          -(x 0 * Real.sin (x 1)) -
        -(x 0 * Real.sin (x 1) * Real.sin (x 2)) * (x 0 * Real.cos (x 1) * Real.sin (x 2)) *
          Real.cos (x 1) =
      x 0 ^ 2 * Real.sin (x 1) *
        ((Real.sin (x 2) ^ 2 + Real.cos (x 2) ^ 2) *
          (Real.sin (x 1) ^ 2 + Real.cos (x 1) ^ 2)) := by
    ring
  rw [hfac, Real.sin_sq_add_cos_sq, Real.sin_sq_add_cos_sq]
  ring

private lemma hasFDerivAt_sph3D (x : Fin 3 → ℝ) : HasFDerivAt sph3D (sphJac x) x := by
  have hpi : sphJac x = ContinuousLinearMap.pi
      (fun i : Fin 3 => (ContinuousLinearMap.proj (R := ℝ) i).comp (sphJac x)) := by
    ext v i
    rfl
  rw [hpi, hasFDerivAt_pi]
  intro i
  let p0 : (Fin 3 → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj (R := ℝ) (0 : Fin 3)
  let p1 : (Fin 3 → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj (R := ℝ) (1 : Fin 3)
  let p2 : (Fin 3 → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj (R := ℝ) (2 : Fin 3)
  have hp0 : HasFDerivAt (fun y : Fin 3 → ℝ => y 0) p0 x := p0.hasFDerivAt
  have hsin1 : HasFDerivAt (fun y : Fin 3 → ℝ => Real.sin (y 1)) (Real.cos (x 1) • p1) x := by
    simpa [p1, Function.comp_def] using (Real.hasDerivAt_sin (x 1)).comp_hasFDerivAt x p1.hasFDerivAt
  have hcos1 : HasFDerivAt (fun y : Fin 3 → ℝ => Real.cos (y 1)) (-(Real.sin (x 1) • p1)) x := by
    simpa [p1, Function.comp_def] using
      (Real.hasDerivAt_cos (x 1)).comp_hasFDerivAt x p1.hasFDerivAt
  have hsin2 : HasFDerivAt (fun y : Fin 3 → ℝ => Real.sin (y 2)) (Real.cos (x 2) • p2) x := by
    simpa [p2, Function.comp_def] using (Real.hasDerivAt_sin (x 2)).comp_hasFDerivAt x p2.hasFDerivAt
  have hcos2 : HasFDerivAt (fun y : Fin 3 → ℝ => Real.cos (y 2)) (-(Real.sin (x 2) • p2)) x := by
    simpa [p2, Function.comp_def] using
      (Real.hasDerivAt_cos (x 2)).comp_hasFDerivAt x p2.hasFDerivAt
  fin_cases i
  · show HasFDerivAt (fun y => sph3D y 0)
      ((ContinuousLinearMap.proj (R := ℝ) (0 : Fin 3)).comp (sphJac x)) x
    have h := (hp0.mul hsin1).mul hcos2
    have heq_f : (fun y : Fin 3 → ℝ => sph3D y 0) =
        ((fun y : Fin 3 → ℝ => y 0) * (fun y : Fin 3 → ℝ => Real.sin (y 1))) *
          (fun y : Fin 3 → ℝ => Real.cos (y 2)) := by
      ext y; simp [sph3D]
    have hf : (ContinuousLinearMap.proj (R := ℝ) (0 : Fin 3)).comp (sphJac x) =
        (((fun y : Fin 3 → ℝ => y 0) * (fun y : Fin 3 → ℝ => Real.sin (y 1))) x) •
            -(Real.sin (x 2) • p2) +
          Real.cos (x 2) • (x 0 • Real.cos (x 1) • p1 + Real.sin (x 1) • p0) := by
      ext v
      simp [sphJac, sphJacMat, Matrix.toLin'_apply, dotProduct, Fin.sum_univ_three, p0, p1, p2]
      ring
    rw [heq_f, hf]
    exact h
  · show HasFDerivAt (fun y => sph3D y 1)
      ((ContinuousLinearMap.proj (R := ℝ) (1 : Fin 3)).comp (sphJac x)) x
    have h := (hp0.mul hsin1).mul hsin2
    have heq_f : (fun y : Fin 3 → ℝ => sph3D y 1) =
        ((fun y : Fin 3 → ℝ => y 0) * (fun y : Fin 3 → ℝ => Real.sin (y 1))) *
          (fun y : Fin 3 → ℝ => Real.sin (y 2)) := by
      ext y; simp [sph3D]
    have hf : (ContinuousLinearMap.proj (R := ℝ) (1 : Fin 3)).comp (sphJac x) =
        (((fun y : Fin 3 → ℝ => y 0) * (fun y : Fin 3 → ℝ => Real.sin (y 1))) x) •
            (Real.cos (x 2) • p2) +
          Real.sin (x 2) • (x 0 • Real.cos (x 1) • p1 + Real.sin (x 1) • p0) := by
      ext v
      simp [sphJac, sphJacMat, Matrix.toLin'_apply, dotProduct, Fin.sum_univ_three, p0, p1, p2]
      ring
    rw [heq_f, hf]
    exact h
  · show HasFDerivAt (fun y => sph3D y 2)
      ((ContinuousLinearMap.proj (R := ℝ) (2 : Fin 3)).comp (sphJac x)) x
    have h := hp0.mul hcos1
    have heq_f : (fun y : Fin 3 → ℝ => sph3D y 2) =
        (fun y : Fin 3 → ℝ => y 0) * (fun y : Fin 3 → ℝ => Real.cos (y 1)) := by
      ext y; simp [sph3D]
    have hf : (ContinuousLinearMap.proj (R := ℝ) (2 : Fin 3)).comp (sphJac x) =
        x 0 • -(Real.sin (x 1) • p1) + Real.cos (x 1) • p0 := by
      ext v
      simp [sphJac, sphJacMat, Matrix.toLin'_apply, dotProduct, Fin.sum_univ_three, p0, p1]
      ring
    rw [heq_f, hf]
    exact h

private lemma injOn_sph3D : Set.InjOn sph3D sphBox := by
  intro x hx y hy hxy
  rcases hx with ⟨hx0, hx1, hx2⟩
  rcases hy with ⟨hy0, hy1, hy2⟩
  have h0 : x 0 * Real.sin (x 1) * Real.cos (x 2) = y 0 * Real.sin (y 1) * Real.cos (y 2) :=
    congr_fun hxy 0
  have h1 : x 0 * Real.sin (x 1) * Real.sin (x 2) = y 0 * Real.sin (y 1) * Real.sin (y 2) :=
    congr_fun hxy 1
  have h2 : x 0 * Real.cos (x 1) = y 0 * Real.cos (y 1) :=
    congr_fun hxy 2
  have hr_sq : x 0 ^ 2 = y 0 ^ 2 := by
    have hsum : ∀ z : Fin 3 → ℝ,
        (z 0 * Real.sin (z 1) * Real.cos (z 2)) ^ 2 +
        (z 0 * Real.sin (z 1) * Real.sin (z 2)) ^ 2 +
        (z 0 * Real.cos (z 1)) ^ 2 = z 0 ^ 2 := fun z => by
      have h1 :
          (z 0 * Real.sin (z 1) * Real.cos (z 2)) ^ 2 +
          (z 0 * Real.sin (z 1) * Real.sin (z 2)) ^ 2 +
          (z 0 * Real.cos (z 1)) ^ 2 =
          z 0 ^ 2 * (Real.sin (z 1) ^ 2 * (Real.sin (z 2) ^ 2 + Real.cos (z 2) ^ 2) +
            Real.cos (z 1) ^ 2) := by ring
      rw [h1, Real.sin_sq_add_cos_sq, mul_one, Real.sin_sq_add_cos_sq, mul_one]
    rw [← hsum x, ← hsum y, h0, h1, h2]
  have hr : x 0 = y 0 := by nlinarith [hx0.1, hy0.1]
  have hcos1 : Real.cos (x 1) = Real.cos (y 1) := by
    rw [hr] at h2
    exact mul_left_cancel₀ hy0.1.ne' h2
  have hψ : x 1 = y 1 :=
    Real.injOn_cos ⟨hx1.1.le, hx1.2.le⟩ ⟨hy1.1.le, hy1.2.le⟩ hcos1
  have hsin1_pos : 0 < Real.sin (y 1) := Real.sin_pos_of_pos_of_lt_pi hy1.1 hy1.2
  have hfac_ne : y 0 * Real.sin (y 1) ≠ 0 := mul_ne_zero hy0.1.ne' hsin1_pos.ne'
  rw [hr, hψ] at h0 h1
  have hcos2 : Real.cos (x 2) = Real.cos (y 2) := mul_left_cancel₀ hfac_ne h0
  have hsin2 : Real.sin (x 2) = Real.sin (y 2) := mul_left_cancel₀ hfac_ne h1
  have hϕ : x 2 = y 2 := by
    by_cases hxle : x 2 ≤ Real.pi
    · have hsx : 0 ≤ Real.sin (x 2) := Real.sin_nonneg_of_nonneg_of_le_pi hx2.1.le hxle
      have hyle : y 2 ≤ Real.pi := by
        by_contra hgt
        push Not at hgt
        have hsy : Real.sin (y 2) < 0 := by
          have : 0 < Real.sin (y 2 - Real.pi) :=
            Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith [hy2.2])
          rw [Real.sin_sub_pi] at this
          linarith
        linarith
      exact Real.injOn_cos ⟨hx2.1.le, hxle⟩ ⟨hy2.1.le, hyle⟩ hcos2
    · push Not at hxle
      have hsx : Real.sin (x 2) < 0 := by
        have : 0 < Real.sin (x 2 - Real.pi) :=
          Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith [hx2.2])
        rw [Real.sin_sub_pi] at this
        linarith
      have hygt : Real.pi < y 2 := by
        by_contra hle
        push Not at hle
        have hsy : 0 ≤ Real.sin (y 2) := Real.sin_nonneg_of_nonneg_of_le_pi hy2.1.le hle
        linarith
      have hcos' : Real.cos (2 * Real.pi - x 2) = Real.cos (2 * Real.pi - y 2) := by
        rw [Real.cos_two_pi_sub, Real.cos_two_pi_sub, hcos2]
      have heq := Real.injOn_cos
        ⟨by linarith [hx2.2], by linarith⟩ ⟨by linarith [hy2.2], by linarith⟩ hcos'
      linarith
  ext i
  fin_cases i
  · exact hr
  · exact hψ
  · exact hϕ

private lemma arccos_lt_pi_of_neg_one_lt {t : ℝ} (ht : -1 < t) : Real.arccos t < Real.pi :=
  lt_of_le_of_ne (Real.arccos_le_pi t) (mt Real.arccos_eq_pi.mp (not_le.mpr ht))

/-- Every unit vector away from the closed half-plane `{v 1 = 0 ∧ 0 ≤ v 0}` lies in the open
spherical coordinates patch `(0, π) × (0, 2π)`. -/
private lemma exists_sphericalPt_of_not_cut {u : S2} (hcut : ¬ (u.1 1 = 0 ∧ 0 ≤ u.1 0)) :
    ∃ ψ ∈ Set.Ioo (0 : ℝ) Real.pi, ∃ ϕ ∈ Set.Ioo (0 : ℝ) (2 * Real.pi),
      sphericalPt ψ ϕ = u.1 := by
  have hnorm : u.1 0 ^ 2 + u.1 1 ^ 2 + u.1 2 ^ 2 = 1 := by
    have h1 : ‖u.1‖ = 1 := mem_sphere_zero_iff_norm.mp u.2
    have h2 : ‖u.1‖ ^ 2 = 1 := by rw [h1, one_pow]
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three] at h2
    simpa [Real.norm_eq_abs, sq_abs] using h2
  have hxy_pos : 0 < u.1 0 ^ 2 + u.1 1 ^ 2 := by
    by_contra hle
    push Not at hle
    have h0 : u.1 0 = 0 := by nlinarith [sq_nonneg (u.1 0), sq_nonneg (u.1 1)]
    have h1 : u.1 1 = 0 := by nlinarith [sq_nonneg (u.1 0), sq_nonneg (u.1 1)]
    exact hcut ⟨h1, by linarith⟩
  have hz_lt : u.1 2 ^ 2 < 1 := by linarith
  have hz1 : -1 < u.1 2 := by nlinarith
  have hz2 : u.1 2 < 1 := by nlinarith
  set ψ : ℝ := Real.arccos (u.1 2)
  have hψ_mem : ψ ∈ Set.Ioo (0 : ℝ) Real.pi :=
    ⟨Real.arccos_pos.mpr hz2, arccos_lt_pi_of_neg_one_lt hz1⟩
  have hcosψ : Real.cos ψ = u.1 2 := Real.cos_arccos hz1.le hz2.le
  have hsinψ_pos : 0 < Real.sin ψ := Real.sin_pos_of_pos_of_lt_pi hψ_mem.1 hψ_mem.2
  have hsinψ_sq : Real.sin ψ ^ 2 = u.1 0 ^ 2 + u.1 1 ^ 2 := by
    have := Real.sin_sq_add_cos_sq ψ
    rw [hcosψ] at this
    linarith
  set a : ℝ := u.1 0 / Real.sin ψ
  set b : ℝ := u.1 1 / Real.sin ψ
  have hab : a ^ 2 + b ^ 2 = 1 := by
    dsimp [a, b]
    field_simp [hsinψ_pos.ne']
    linarith
  have hab_cut : ¬ (b = 0 ∧ 0 ≤ a) := by
    rintro ⟨hb, ha⟩
    have hu1 : u.1 1 = 0 := by
      have : u.1 1 = b * Real.sin ψ := by dsimp [b]; field_simp [hsinψ_pos.ne']
      rw [hb, zero_mul] at this
      exact this
    have hu0 : 0 ≤ u.1 0 := by
      have : u.1 0 = a * Real.sin ψ := by dsimp [a]; field_simp [hsinψ_pos.ne']
      rw [this]
      exact mul_nonneg ha hsinψ_pos.le
    exact hcut ⟨hu1, hu0⟩
  have hϕ_ex : ∃ ϕ ∈ Set.Ioo (0 : ℝ) (2 * Real.pi), Real.cos ϕ = a ∧ Real.sin ϕ = b := by
    rcases lt_trichotomy b 0 with hb_neg | hb_zero | hb_pos
    · have ha_lt : a ^ 2 < 1 := by nlinarith [sq_pos_of_neg hb_neg]
      have ha1 : -1 < a := by nlinarith
      have ha2 : a < 1 := by nlinarith
      refine ⟨2 * Real.pi - Real.arccos a, ?_, ?_, ?_⟩
      · have h1 : 0 < Real.arccos a := Real.arccos_pos.mpr ha2
        have h2 : Real.arccos a < Real.pi := arccos_lt_pi_of_neg_one_lt ha1
        exact ⟨by linarith, by linarith⟩
      · rw [Real.cos_two_pi_sub, Real.cos_arccos ha1.le ha2.le]
      · rw [Real.sin_two_pi_sub, Real.sin_arccos]
        have hsq : 1 - a ^ 2 = b ^ 2 := by linarith
        rw [hsq, Real.sqrt_sq_eq_abs, abs_of_neg hb_neg, neg_neg]
    · have ha_sq : a ^ 2 = 1 := by rw [hb_zero] at hab; linarith
      have ha_neg : a < 0 := by
        by_contra hge
        push Not at hge
        exact hab_cut ⟨hb_zero, hge⟩
      have ha_eq : a = -1 := by nlinarith
      refine ⟨Real.pi, ⟨Real.pi_pos, by linarith [Real.pi_pos]⟩, ?_, ?_⟩
      · rw [Real.cos_pi, ha_eq]
      · rw [Real.sin_pi, hb_zero]
    · have ha_lt : a ^ 2 < 1 := by nlinarith [sq_pos_of_pos hb_pos]
      have ha1 : -1 < a := by nlinarith
      have ha2 : a < 1 := by nlinarith
      refine ⟨Real.arccos a, ?_, ?_, ?_⟩
      · have h1 : 0 < Real.arccos a := Real.arccos_pos.mpr ha2
        have h2 : Real.arccos a < Real.pi := arccos_lt_pi_of_neg_one_lt ha1
        exact ⟨h1, by linarith [Real.pi_pos]⟩
      · exact Real.cos_arccos ha1.le ha2.le
      · rw [Real.sin_arccos]
        have hsq : 1 - a ^ 2 = b ^ 2 := by linarith
        rw [hsq, Real.sqrt_sq hb_pos.le]
  rcases hϕ_ex with ⟨ϕ, hϕ_mem, hcosϕ, hsinϕ⟩
  refine ⟨ψ, hψ_mem, ϕ, hϕ_mem, ?_⟩
  ext i
  fin_cases i
  · simp [sphericalPt, hcosϕ, a, mul_div_cancel₀ _ hsinψ_pos.ne']
  · simp [sphericalPt, hsinϕ, b, mul_div_cancel₀ _ hsinψ_pos.ne']
  · simp [sphericalPt, hcosψ]

/-- The spherical-coordinate measure on `ℝ × ℝ` (variables `(ϕ, ψ)`) with density
`(sin ψ) / (4π)` on `(0, 2π) × (0, π)`. -/
def sphMeasure : Measure (ℝ × ℝ) :=
  ((volume.restrict (Set.Ioo (0 : ℝ) (2 * Real.pi))).prod
    (volume.restrict (Set.Ioo (0 : ℝ) Real.pi))).withDensity
      (fun p => ENNReal.ofReal (Real.sin p.2 / (4 * Real.pi)))

/-- Map `(ϕ, ψ) ↦ sphericalPtS2 ψ ϕ` from `ℝ × ℝ` to `S2`. -/
def sphMap : ℝ × ℝ → S2 := fun p => sphericalPtS2 p.2 p.1

lemma continuous_sphMap : Continuous sphMap :=
  Continuous.subtype_mk (continuous_sphericalPt.comp continuous_swap) _

/-- Volume-preserving equivalence `(Fin 3 → ℝ) ≃ᵐ ℝ × (ℝ × ℝ)` sending `x ↦ (x 0, (x 2, x 1))`. -/
private def fin3ToProd : (Fin 3 → ℝ) ≃ᵐ ℝ × (ℝ × ℝ) :=
  (MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3 => ℝ) 0).trans
    ((MeasurableEquiv.refl ℝ).prodCongr
      ((@MeasurableEquiv.finTwoArrow ℝ _).trans MeasurableEquiv.prodComm))

private lemma fin3ToProd_apply (x : Fin 3 → ℝ) :
    fin3ToProd x = (x 0, (x 2, x 1)) := by
  simp [fin3ToProd, MeasurableEquiv.piFinSuccAbove, MeasurableEquiv.finTwoArrow]
  rfl

private lemma volume_preserving_fin3ToProd :
    MeasurePreserving fin3ToProd (volume : Measure (Fin 3 → ℝ))
      ((volume : Measure ℝ).prod ((volume : Measure ℝ).prod (volume : Measure ℝ))) := by
  unfold fin3ToProd
  have h1 : MeasurePreserving (MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3 => ℝ) 0) :=
    volume_preserving_piFinSuccAbove (fun _ : Fin 3 => ℝ) 0
  have h2 : MeasurePreserving
      ((MeasurableEquiv.refl ℝ).prodCongr
        ((@MeasurableEquiv.finTwoArrow ℝ _).trans MeasurableEquiv.prodComm))
      ((volume : Measure ℝ).prod (volume : Measure (Fin 2 → ℝ)))
      ((volume : Measure ℝ).prod ((volume : Measure ℝ).prod (volume : Measure ℝ))) :=
    (MeasurePreserving.id volume).prod
      ((Measure.measurePreserving_swap (μ := volume) (ν := volume)).comp
        (volume_preserving_finTwoArrow ℝ))
  exact h2.comp h1

private lemma lintegral_sq_Ioo_zero_one :
    ∫⁻ r in Set.Ioo (0 : ℝ) 1, ENNReal.ofReal (r ^ 2) = ENNReal.ofReal (1 / 3) := by
  rw [Measure.restrict_congr_set Ioo_ae_eq_Ioc]
  rw [← ofReal_integral_eq_lintegral_ofReal ((continuous_pow 2).intervalIntegrable 0 1).1]
  · rw [← intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1)]
    norm_num
  · exact Filter.Eventually.of_forall (fun _ => sq_nonneg _)

/-- `sphMap` pushes `sphMeasure` forward to `σSphere`. -/
theorem measurePreserving_sphMap : MeasurePreserving sphMap sphMeasure σSphere := by
  refine ⟨continuous_sphMap.measurable, ?_⟩
  ext A hA
  rw [Measure.map_apply continuous_sphMap.measurable hA]
  unfold σSphere
  rw [Measure.smul_apply, smul_eq_mul, toSphere_univ_R3, Measure.toSphere_apply' _ hA,
    finrank_euclideanSpace_fin]
  -- Define the null cut set `N = {v : R3 | v 1 = 0 ∧ 0 ≤ v 0}`
  let N : Set R3 := {v : R3 | v 1 = 0 ∧ 0 ≤ v 0}
  have hN0 : (volume : Measure R3) N = 0 := by
    have hsub : N ⊆ (Perp (stdBasisVec 1) : Set R3) := by
      intro v hv
      rw [SetLike.mem_coe, Submodule.mem_orthogonal_singleton_iff_inner_right,
        inner_stdBasisVec]
      exact hv.1
    have hneTop : Perp (stdBasisVec 1) ≠ ⊤ := by
      intro htop
      have hmem : stdBasisVec 1 ∈ Perp (stdBasisVec 1) := htop ▸ Submodule.mem_top
      rw [Submodule.mem_orthogonal_singleton_iff_inner_right, inner_stdBasisVec] at hmem
      simp [stdBasisVec] at hmem
    exact measure_mono_null hsub (Measure.addHaar_submodule volume _ hneTop)
  -- Define `sA ⊆ sphBox` corresponding to `A`
  let sA : Set (Fin 3 → ℝ) := {x | x ∈ sphBox ∧ sphericalPtS2 (x 1) (x 2) ∈ A}
  have hsA_meas : MeasurableSet sA := by
    have hbox : MeasurableSet sphBox := by
      refine (measurableSet_Ioo.preimage (measurable_pi_apply (0 : Fin 3))).inter ?_
      exact (measurableSet_Ioo.preimage (measurable_pi_apply (1 : Fin 3))).inter
        (measurableSet_Ioo.preimage (measurable_pi_apply (2 : Fin 3)))
    have hproj12 : Measurable (fun x : Fin 3 → ℝ => (x 1, x 2)) :=
      (measurable_pi_apply (1 : Fin 3)).prodMk (measurable_pi_apply (2 : Fin 3))
    have hmeas_pt : Measurable (fun x : Fin 3 → ℝ => sphericalPtS2 (x 1) (x 2)) := by
      have heq : (fun x : Fin 3 → ℝ => sphericalPtS2 (x 1) (x 2)) =
          (fun p : ℝ × ℝ => sphericalPtS2 p.1 p.2) ∘ (fun x : Fin 3 → ℝ => (x 1, x 2)) := rfl
      rw [heq]
      exact continuous_sphericalPtS2.measurable.comp hproj12
    exact hbox.inter (hmeas_pt hA)
  -- Identify the radial sector minus `N` with `toLp 2 '' (sph3D '' sA)`
  have hImg :
      (Set.Ioo (0 : ℝ) 1 • ((Subtype.val : S2 → R3) '' A)) \ N =
        WithLp.toLp 2 '' (sph3D '' sA) := by
    ext v
    constructor
    · rintro ⟨⟨r, hr, _, ⟨u, hu, rfl⟩, rfl⟩, hvN⟩
      have hcut : ¬ (u.1 1 = 0 ∧ 0 ≤ u.1 0) := by
        rintro ⟨h1, h0⟩
        apply hvN
        refine ⟨?_, ?_⟩
        · simp [h1]
        · exact mul_nonneg hr.1.le h0
      obtain ⟨ψ, hψ, ϕ, hϕ, hpt⟩ := exists_sphericalPt_of_not_cut hcut
      refine ⟨sph3D ![r, ψ, ϕ], ⟨![r, ψ, ϕ], ⟨⟨hr, hψ, hϕ⟩, ?_⟩, rfl⟩, ?_⟩
      · have hS2 : sphericalPtS2 ψ ϕ = u := Subtype.ext hpt
        simpa [hS2] using hu
      · rw [← hpt]
        ext i
        fin_cases i <;> simp [sph3D, sphericalPt, mul_assoc]
    · rintro ⟨_, ⟨x, ⟨⟨hx0, hx1, hx2⟩, hxA⟩, rfl⟩, rfl⟩
      have hvec : WithLp.toLp 2 (sph3D x) = x 0 • (sphericalPtS2 (x 1) (x 2) : R3) := by
        ext i
        fin_cases i <;> simp [sph3D, sphericalPtS2, sphericalPt, mul_assoc]
      refine ⟨⟨x 0, hx0, (sphericalPtS2 (x 1) (x 2) : R3),
        ⟨sphericalPtS2 (x 1) (x 2), hxA, rfl⟩, hvec.symm⟩, ?_⟩
      rintro ⟨h1, h0⟩
      simp only [sph3D, Matrix.cons_val_one, Matrix.cons_val_zero] at h1 h0
      have hsin1 : 0 < Real.sin (x 1) := Real.sin_pos_of_pos_of_lt_pi hx1.1 hx1.2
      have hsin2 : Real.sin (x 2) = 0 := by
        have hfac : x 0 * Real.sin (x 1) ≠ 0 := mul_ne_zero hx0.1.ne' hsin1.ne'
        exact (mul_eq_zero.mp h1).resolve_left hfac
      have hx2_eq : x 2 = Real.pi := by
        by_contra hne
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · exact (Real.sin_pos_of_pos_of_lt_pi hx2.1 hlt).ne' hsin2
        · have : 0 < Real.sin (x 2 - Real.pi) :=
            Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith [hx2.2])
          rw [Real.sin_sub_pi] at this
          linarith
      rw [hx2_eq, Real.cos_pi] at h0
      nlinarith [mul_pos hx0.1 hsin1]
  have hvol_eq :
      (volume : Measure R3) (Set.Ioo (0 : ℝ) 1 • ((Subtype.val : S2 → R3) '' A)) =
        (volume : Measure (Fin 3 → ℝ)) (sph3D '' sA) := by
    rw [← measure_sdiff_null hN0, hImg]
    have hmp := (PiLp.volume_preserving_toLp (Fin 3))
    rw [← hmp.measure_preimage_emb (MeasurableEquiv.toLp 2 (Fin 3 → ℝ)).measurableEmbedding]
    congr 1
    exact Set.preimage_image_eq _ (WithLp.equiv 2 (Fin 3 → ℝ)).symm.injective
  rw [hvol_eq]
  -- Apply 3D change of variables `lintegral_abs_det_fderiv_eq_addHaar_image`
  rw [← lintegral_abs_det_fderiv_eq_addHaar_image volume hsA_meas
    (fun x _ => (hasFDerivAt_sph3D x).hasFDerivWithinAt)
    (injOn_sph3D.mono (fun _ hx => hx.1))]
  -- Simplify Jacobian determinant on `sA`
  have hJac_eq :
      ∫⁻ x in sA, ENNReal.ofReal |(sphJac x).det| ∂volume =
        ∫⁻ x in sA, ENNReal.ofReal (x 0 ^ 2) * ENNReal.ofReal (Real.sin (x 1)) ∂volume := by
    refine setLIntegral_congr_fun hsA_meas (fun x hx => ?_)
    rw [det_sphJac]
    have hsin : 0 ≤ Real.sin (x 1) :=
      (Real.sin_pos_of_pos_of_lt_pi hx.1.2.1.1 hx.1.2.1.2).le
    rw [abs_of_nonneg (mul_nonneg (sq_nonneg _) hsin), ENNReal.ofReal_mul (sq_nonneg _)]
  rw [hJac_eq]
  -- Push forward from `Fin 3 → ℝ` to `ℝ × (ℝ × ℝ)` via `fin3ToProd`
  let B : Set (ℝ × ℝ) :=
    (Set.Ioo (0 : ℝ) (2 * Real.pi) ×ˢ Set.Ioo (0 : ℝ) Real.pi) ∩ sphMap ⁻¹' A
  have hB_meas : MeasurableSet B :=
    (measurableSet_Ioo.prod measurableSet_Ioo).inter (continuous_sphMap.measurable hA)
  have hsA_pre : sA = fin3ToProd ⁻¹' (Set.Ioo (0 : ℝ) 1 ×ˢ B) := by
    ext x
    simp only [sA, sphBox, B, sphMap, fin3ToProd_apply, Set.mem_preimage, Set.mem_prod,
      Set.mem_inter_iff, Set.mem_ofPred_eq]
    tauto
  rw [hsA_pre]
  have hlint_prod :
      ∫⁻ x in fin3ToProd ⁻¹' (Set.Ioo (0 : ℝ) 1 ×ˢ B),
        ENNReal.ofReal (x 0 ^ 2) * ENNReal.ofReal (Real.sin (x 1)) ∂volume =
      ∫⁻ q in Set.Ioo (0 : ℝ) 1 ×ˢ B,
        ENNReal.ofReal (q.1 ^ 2) * ENNReal.ofReal (Real.sin q.2.2)
          ∂((volume : Measure ℝ).prod ((volume : Measure ℝ).prod (volume : Measure ℝ))) := by
    have := volume_preserving_fin3ToProd.setLIntegral_comp_preimage_emb
      fin3ToProd.measurableEmbedding
      (fun q : ℝ × (ℝ × ℝ) => ENNReal.ofReal (q.1 ^ 2) * ENNReal.ofReal (Real.sin q.2.2))
      (Set.Ioo (0 : ℝ) 1 ×ˢ B)
    simpa [fin3ToProd_apply] using this
  rw [hlint_prod, ← Measure.prod_restrict]
  have hprod_mul := lintegral_prod_mul
    (μ := (volume : Measure ℝ).restrict (Set.Ioo (0 : ℝ) 1))
    (ν := ((volume : Measure ℝ).prod (volume : Measure ℝ)).restrict B)
    (f := fun r : ℝ => ENNReal.ofReal (r ^ 2))
    (g := fun p : ℝ × ℝ => ENNReal.ofReal (Real.sin p.2))
    ((measurable_id.pow_const 2).ennreal_ofReal.aemeasurable)
    ((Real.continuous_sin.comp continuous_snd).measurable.ennreal_ofReal.aemeasurable)
  rw [hprod_mul, lintegral_sq_Ioo_zero_one]
  -- Combine constants `(4π)⁻¹ * (3 * (1/3)) = (4π)⁻¹`
  have h3 : ((3 : ℕ) : ℝ≥0∞) * ENNReal.ofReal (1 / 3) = 1 := by
    rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity)]
    norm_num
  rw [← mul_assoc ((3 : ℕ) : ℝ≥0∞), h3, one_mul]
  -- Rewrite RHS as `sphMeasure (sphMap ⁻¹' A)`
  unfold sphMeasure
  rw [withDensity_apply _ (continuous_sphMap.measurable hA)]
  rw [Measure.prod_restrict, Measure.restrict_restrict (continuous_sphMap.measurable hA)]
  have hB_eq : sphMap ⁻¹' A ∩ Set.Ioo (0 : ℝ) (2 * Real.pi) ×ˢ Set.Ioo (0 : ℝ) Real.pi = B :=
    Set.inter_comm _ _
  rw [hB_eq, ← lintegral_const_mul]
  · refine setLIntegral_congr_fun hB_meas (fun p hp => ?_)
    have h4pi : 0 < 4 * Real.pi := by positivity
    have hsin : 0 ≤ Real.sin p.2 := (Real.sin_pos_of_pos_of_lt_pi hp.1.2.1 hp.1.2.2).le
    rw [div_eq_inv_mul, ENNReal.ofReal_mul (inv_nonneg.mpr h4pi.le),
      ENNReal.ofReal_inv_of_pos h4pi]
  · exact (Real.continuous_sin.comp continuous_snd).measurable.ennreal_ofReal

/-- Spherical coordinates Bochner integral formula on `S²` for integrable functions. -/
theorem integral_σSphere_eq_spherical {g : S2 → ℝ} (hg : Integrable g σSphere) :
    ∫ u : S2, g u ∂σSphere =
      (1 / (4 * Real.pi)) *
        ∫ ϕ in (0 : ℝ)..(2 * Real.pi),
          ∫ ψ in (0 : ℝ)..Real.pi,
            g (sphericalPtS2 ψ ϕ) * Real.sin ψ := by
  have hmap := measurePreserving_sphMap.map_eq
  rw [← hmap,
    integral_map continuous_sphMap.measurable.aemeasurable (hmap.symm ▸ hg.aestronglyMeasurable)]
  have hint_sph : Integrable (fun p : ℝ × ℝ => g (sphMap p)) sphMeasure := by
    change Integrable (g ∘ sphMap) sphMeasure
    exact (integrable_map_measure (hmap.symm ▸ hg.aestronglyMeasurable)
      continuous_sphMap.measurable.aemeasurable).mp (hmap.symm ▸ hg)
  have hdens_meas : Measurable (fun p : ℝ × ℝ => ENNReal.ofReal (Real.sin p.2 / (4 * Real.pi))) :=
    ((Real.continuous_sin.comp continuous_snd).div_const (4 * Real.pi)).measurable.ennreal_ofReal
  have hdens_lt : ∀ᵐ p ∂((volume.restrict (Set.Ioo (0 : ℝ) (2 * Real.pi))).prod
      (volume.restrict (Set.Ioo (0 : ℝ) Real.pi))),
      ENNReal.ofReal (Real.sin p.2 / (4 * Real.pi)) < ⊤ :=
    Filter.Eventually.of_forall (fun _ => ENNReal.ofReal_lt_top)
  rw [sphMeasure, integral_withDensity_eq_integral_toReal_smul hdens_meas hdens_lt]
  have hint_prod :
      Integrable (fun p : ℝ × ℝ =>
        (ENNReal.ofReal (Real.sin p.2 / (4 * Real.pi))).toReal • g (sphMap p))
        ((volume.restrict (Set.Ioo (0 : ℝ) (2 * Real.pi))).prod
          (volume.restrict (Set.Ioo (0 : ℝ) Real.pi))) :=
    (integrable_withDensity_iff_integrable_smul' hdens_meas hdens_lt).mp hint_sph
  rw [integral_prod _ hint_prod]
  rw [intervalIntegral.integral_of_le (by positivity : (0 : ℝ) ≤ 2 * Real.pi),
    MeasureTheory.integral_Ioc_eq_integral_Ioo, ← integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Ioo (fun ϕ _ => ?_)
  rw [intervalIntegral.integral_of_le Real.pi_pos.le,
    MeasureTheory.integral_Ioc_eq_integral_Ioo, ← integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Ioo (fun ψ hψ => ?_)
  have h4pi : 0 ≤ 4 * Real.pi := by positivity
  have hsin : 0 ≤ Real.sin ψ := (Real.sin_pos_of_pos_of_lt_pi hψ.1 hψ.2).le
  rw [smul_eq_mul, ENNReal.toReal_ofReal (div_nonneg hsin h4pi), sphMap]
  ring

/-- Spherical coordinates Bochner integral formula on `S²` for continuous functions. -/
theorem integral_σSphere_eq_spherical_of_continuous {g : S2 → ℝ} (hg : Continuous g) :
    ∫ u : S2, g u ∂σSphere =
      (1 / (4 * Real.pi)) *
        ∫ ϕ in (0 : ℝ)..(2 * Real.pi),
          ∫ ψ in (0 : ℝ)..Real.pi,
            g (sphericalPtS2 ψ ϕ) * Real.sin ψ :=
  integral_σSphere_eq_spherical (hg.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace g))

end

end Hadwiger3D
end

section
open Set Metric MeasureTheory
open scoped ENNReal Topology

namespace Hadwiger3D

noncomputable section

/-- Mean absolute inner product on `S²`: for unit `v`, `∫ u : S2, |inner ℝ v u.1| ∂σSphere = 1 / 2`. -/
theorem integral_abs_inner_σSphere {v : R3} (hv : ‖v‖ = 1) :
    ∫ u : S2, |inner ℝ v u.1| ∂σSphere = 1 / 2 := by
  obtain ⟨Q, hQ⟩ := exists_linearIsometryEquiv_e2 hv
  rw [← integral_comp_sphereMap Q]
  have hsimp : (fun u : S2 => |inner ℝ v (sphereMap Q u).1|) = fun u : S2 => |u.1 2| := by
    ext u
    simp only [sphereMap_coe]
    rw [← hQ, Q.inner_map_map, inner_stdBasisVec]
  rw [hsimp]
  have hcont : Continuous (fun u : S2 => |u.1 2|) :=
    continuous_abs.comp ((PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) 2).comp continuous_subtype_val)
  rw [integral_σSphere_eq_spherical_of_continuous hcont]
  have hinner : ∫ ψ in (0 : ℝ)..Real.pi, |Real.cos ψ| * Real.sin ψ = 1 := by
    have hcont_int : Continuous (fun ψ : ℝ => |Real.cos ψ| * Real.sin ψ) :=
      (continuous_abs.comp Real.continuous_cos).mul Real.continuous_sin
    rw [← intervalIntegral.integral_add_adjacent_intervals
      (hcont_int.intervalIntegrable 0 (Real.pi / 2))
      (hcont_int.intervalIntegrable (Real.pi / 2) Real.pi)]
    have h1 : ∫ ψ in (0 : ℝ)..(Real.pi / 2), |Real.cos ψ| * Real.sin ψ = 1 / 2 := by
      have hcongr : Set.EqOn (fun ψ : ℝ => |Real.cos ψ| * Real.sin ψ)
          (fun ψ : ℝ => Real.cos ψ * Real.sin ψ) (Set.uIcc 0 (Real.pi / 2)) := by
        intro ψ hψ
        rw [Set.uIcc_of_le (by positivity : (0 : ℝ) ≤ Real.pi / 2)] at hψ
        dsimp only
        rw [abs_of_nonneg (Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos, hψ.1], hψ.2⟩)]
      rw [intervalIntegral.integral_congr hcongr]
      have hderiv : ∀ ψ ∈ Set.uIcc (0 : ℝ) (Real.pi / 2),
          HasDerivAt (fun t : ℝ => -(1 / 2 : ℝ) * Real.cos t ^ 2)
            (Real.cos ψ * Real.sin ψ) ψ := by
        intro ψ _
        have h := ((Real.hasDerivAt_cos ψ).mul (Real.hasDerivAt_cos ψ)).const_mul (-(1 / 2 : ℝ))
        have hf : (fun t : ℝ => -(1 / 2 : ℝ) * ((Real.cos * Real.cos) t)) =
            (fun t : ℝ => -(1 / 2 : ℝ) * Real.cos t ^ 2) := by
          ext t; simp only [Pi.mul_apply]; ring
        have hdf : -(1 / 2 : ℝ) * (-Real.sin ψ * Real.cos ψ + Real.cos ψ * -Real.sin ψ) =
            Real.cos ψ * Real.sin ψ := by ring
        rwa [hf, hdf] at h
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
        ((Real.continuous_cos.mul Real.continuous_sin).intervalIntegrable _ _)]
      simp [Real.cos_pi_div_two, Real.cos_zero]
    have h2 : ∫ ψ in (Real.pi / 2)..Real.pi, |Real.cos ψ| * Real.sin ψ = 1 / 2 := by
      have hcongr : Set.EqOn (fun ψ : ℝ => |Real.cos ψ| * Real.sin ψ)
          (fun ψ : ℝ => -(Real.cos ψ * Real.sin ψ)) (Set.uIcc (Real.pi / 2) Real.pi) := by
        intro ψ hψ
        rw [Set.uIcc_of_le (by linarith [Real.pi_pos] : Real.pi / 2 ≤ Real.pi)] at hψ
        have hcos_le : Real.cos ψ ≤ 0 := by
          have := Real.cos_nonneg_of_mem_Icc (x := Real.pi - ψ)
            ⟨by linarith [Real.pi_pos, hψ.2], by linarith [Real.pi_pos, hψ.1]⟩
          rw [Real.cos_pi_sub] at this
          linarith
        dsimp only
        rw [abs_of_nonpos hcos_le]
        ring
      rw [intervalIntegral.integral_congr hcongr]
      have hderiv : ∀ ψ ∈ Set.uIcc (Real.pi / 2) Real.pi,
          HasDerivAt (fun t : ℝ => (1 / 2 : ℝ) * Real.cos t ^ 2)
            (-(Real.cos ψ * Real.sin ψ)) ψ := by
        intro ψ _
        have h := ((Real.hasDerivAt_cos ψ).mul (Real.hasDerivAt_cos ψ)).const_mul (1 / 2 : ℝ)
        have hf : (fun t : ℝ => (1 / 2 : ℝ) * ((Real.cos * Real.cos) t)) =
            (fun t : ℝ => (1 / 2 : ℝ) * Real.cos t ^ 2) := by
          ext t; simp only [Pi.mul_apply]; ring
        have hdf : (1 / 2 : ℝ) * (-Real.sin ψ * Real.cos ψ + Real.cos ψ * -Real.sin ψ) =
            -(Real.cos ψ * Real.sin ψ) := by ring
        rwa [hf, hdf] at h
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
        ((Real.continuous_cos.mul Real.continuous_sin).neg.intervalIntegrable _ _)]
      simp [Real.cos_pi_div_two, Real.cos_pi]
    linarith
  simp only [sphericalPtS2_coe, sphericalPt_two, hinner]
  rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero, mul_one]
  have hpi : Real.pi ≠ 0 := Real.pi_pos.ne'
  field_simp [hpi]
  norm_num

end

end Hadwiger3D
end

section
open Set Metric Finset
open scoped Topology

namespace Hadwiger3D

namespace John

noncomputable section

/-! ### Euclidean 3×3 matrix helpers for John's ellipsoid theorem -/

/-- `3 × 3` real matrices equipped with the Frobenius Euclidean norm and inner product. -/
abbrev Mat3 := EuclideanSpace ℝ (Fin 3 × Fin 3)

/-- Convert `M : Mat3` to `Matrix (Fin 3) (Fin 3) ℝ`. -/
def toMat (M : Mat3) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun i j => M (i, j)

/-- Convert `Matrix (Fin 3) (Fin 3) ℝ` to `Mat3`. -/
def ofMat (M : Matrix (Fin 3) (Fin 3) ℝ) : Mat3 :=
  WithLp.toLp 2 (fun p : Fin 3 × Fin 3 => M p.1 p.2)

/-- Identity matrix in `Mat3`. -/
def matOne : Mat3 := ofMat 1

/-- Matrix determinant on `Mat3`. -/
def matDet (M : Mat3) : ℝ := (toMat M).det

/-- Matrix trace on `Mat3`. -/
def matTrace (M : Mat3) : ℝ := (toMat M).trace

/-- Action of `M : Mat3` on `R3` as a continuous linear map. -/
def matApply (M : Mat3) : R3 →L[ℝ] R3 :=
  (Matrix.toEuclideanLin (toMat M)).toContinuousLinearMap

/-- Rank-1 matrix `v vᵀ` in `Mat3`. -/
def rankOne (v : R3) : Mat3 :=
  WithLp.toLp 2 (fun p : Fin 3 × Fin 3 => v p.1 * v p.2)

@[simp] lemma toMat_ofMat (M : Matrix (Fin 3) (Fin 3) ℝ) : toMat (ofMat M) = M := by
  ext i j
  rfl

@[simp] lemma ofMat_toMat (M : Mat3) : ofMat (toMat M) = M := by
  ext ⟨i, j⟩
  rfl

lemma toMat_add (M N : Mat3) : toMat (M + N) = toMat M + toMat N := by
  ext i j
  rfl

lemma toMat_sub (M N : Mat3) : toMat (M - N) = toMat M - toMat N := by
  ext i j
  rfl

lemma toMat_smul (c : ℝ) (M : Mat3) : toMat (c • M) = c • toMat M := by
  ext i j
  rfl

lemma toMat_matOne : toMat matOne = 1 := toMat_ofMat 1

lemma matApply_apply_coord (M : Mat3) (x : R3) (i : Fin 3) :
    (matApply M x) i = ∑ j : Fin 3, M (i, j) * x j := by
  simp [matApply, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, toMat]

lemma matApply_matOne (x : R3) : matApply matOne x = x := by
  ext i
  rw [matApply_apply_coord]
  simp [matOne, ofMat, Matrix.one_apply]

lemma matApply_add (M N : Mat3) (x : R3) :
    matApply (M + N) x = matApply M x + matApply N x := by
  ext i
  simp only [matApply_apply_coord, PiLp.add_apply, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  ring

lemma matApply_smul (c : ℝ) (M : Mat3) (x : R3) :
    matApply (c • M) x = c • matApply M x := by
  ext i
  simp only [matApply_apply_coord, PiLp.smul_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  ring

lemma matApply_mul (M N : Mat3) (x : R3) :
    matApply (ofMat (toMat M * toMat N)) x = matApply M (matApply N x) := by
  ext i
  simp only [matApply_apply_coord, ofMat, toMat, Matrix.mul_apply, Matrix.of_apply]
  change ∑ j : Fin 3, (∑ k : Fin 3, M (i, k) * N (k, j)) * x j =
    ∑ k : Fin 3, M (i, k) * ∑ j : Fin 3, N (k, j) * x j
  simp_rw [Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun j _ => by ring

lemma matDet_matOne : matDet matOne = 1 := by
  simp [matDet, toMat_matOne]

lemma matDet_smul (c : ℝ) (M : Mat3) : matDet (c • M) = c ^ 3 * matDet M := by
  simp [matDet, toMat_smul, Fintype.card_fin]

lemma matDet_mul (M N : Mat3) :
    matDet (ofMat (toMat M * toMat N)) = matDet M * matDet N := by
  simp [matDet, Matrix.det_mul]

lemma continuous_matDet : Continuous matDet := by
  have hcoord : ∀ i j : Fin 3, Continuous (fun M : Mat3 => toMat M i j) := fun i j =>
    (EuclideanSpace.proj (i, j) : Mat3 →L[ℝ] ℝ).continuous
  have heq : matDet = fun M =>
      toMat M 0 0 * toMat M 1 1 * toMat M 2 2 -
      toMat M 0 0 * toMat M 1 2 * toMat M 2 1 -
      toMat M 0 1 * toMat M 1 0 * toMat M 2 2 +
      toMat M 0 1 * toMat M 1 2 * toMat M 2 0 +
      toMat M 0 2 * toMat M 1 0 * toMat M 2 1 -
      toMat M 0 2 * toMat M 1 1 * toMat M 2 0 := by
    funext M
    exact Matrix.det_fin_three (toMat M)
  rw [heq]
  fun_prop

lemma continuous_matApply_fst (x : R3) : Continuous (fun M : Mat3 => matApply M x) := by
  have hpi : Continuous (fun M : Mat3 => fun i : Fin 3 => ∑ j : Fin 3, M (i, j) * x j) :=
    continuous_pi fun i => continuous_finsetSum _ fun j _ =>
      ((EuclideanSpace.proj (i, j) : Mat3 →L[ℝ] ℝ).continuous).mul continuous_const
  have heq : (fun M : Mat3 => matApply M x) =
      (EuclideanSpace.equiv (Fin 3) ℝ).symm ∘ (fun M : Mat3 => fun i : Fin 3 => ∑ j : Fin 3, M (i, j) * x j) := by
    funext M
    ext i
    exact matApply_apply_coord M x i
  rw [heq]
  exact (EuclideanSpace.equiv (Fin 3) ℝ).symm.continuous.comp hpi

lemma continuous_rankOne : Continuous rankOne := by
  have hpi : Continuous (fun v : R3 => fun p : Fin 3 × Fin 3 => v p.1 * v p.2) :=
    continuous_pi fun p =>
      ((EuclideanSpace.proj p.1 : R3 →L[ℝ] ℝ).continuous).mul
        ((EuclideanSpace.proj p.2 : R3 →L[ℝ] ℝ).continuous)
  exact (EuclideanSpace.equiv (Fin 3 × Fin 3) ℝ).symm.continuous.comp hpi

lemma inner_mat3_eq (A B : Mat3) :
    inner ℝ A B = ∑ i : Fin 3, ∑ j : Fin 3, A (i, j) * B (i, j) := by
  rw [PiLp.inner_apply, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  simp [mul_comm]

lemma inner_mat3_matOne (A : Mat3) : inner ℝ A matOne = matTrace A := by
  rw [inner_mat3_eq]
  unfold matTrace Matrix.trace Matrix.diag
  refine Finset.sum_congr rfl fun i _ => ?_
  simp [matOne, ofMat, toMat, Matrix.one_apply]

lemma inner_mat3_rankOne (A : Mat3) (v : R3) :
    inner ℝ A (rankOne v) = inner ℝ v (matApply A v) := by
  rw [inner_mat3_eq, PiLp.inner_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [matApply_apply_coord]
  change ∑ j : Fin 3, A (i, j) * (v i * v j) = (∑ j : Fin 3, A (i, j) * v j) * v i
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ => by ring

lemma matTrace_matOne : matTrace matOne = 3 := by
  unfold matTrace Matrix.trace Matrix.diag
  simp [toMat_matOne]

lemma matTrace_sub (A B : Mat3) : matTrace (A - B) = matTrace A - matTrace B := by
  unfold matTrace
  rw [toMat_sub, Matrix.trace_sub]

lemma matTrace_smul (c : ℝ) (A : Mat3) : matTrace (c • A) = c * matTrace A := by
  unfold matTrace
  rw [toMat_smul, Matrix.trace_smul, smul_eq_mul]

lemma matDet_one_add_smul_expansion (A : Mat3) :
    ∃ c₂ c₃ : ℝ, ∀ ε : ℝ,
      matDet (matOne + ε • A) = 1 + ε * matTrace A + ε ^ 2 * c₂ + ε ^ 3 * c₃ := by
  let a := toMat A
  refine ⟨a 0 0 * a 1 1 + a 0 0 * a 2 2 + a 1 1 * a 2 2 -
            a 0 1 * a 1 0 - a 0 2 * a 2 0 - a 1 2 * a 2 1,
          a 0 0 * a 1 1 * a 2 2 - a 0 0 * a 1 2 * a 2 1 -
            a 0 1 * a 1 0 * a 2 2 + a 0 1 * a 1 2 * a 2 0 +
            a 0 2 * a 1 0 * a 2 1 - a 0 2 * a 1 1 * a 2 0, fun ε => ?_⟩
  unfold matDet matTrace Matrix.trace Matrix.diag
  rw [Matrix.det_fin_three, toMat_add, toMat_matOne, toMat_smul, Fin.sum_univ_three]
  simp only [Matrix.add_apply, Matrix.one_apply, Matrix.smul_apply, smul_eq_mul, a]
  simp only [Fin.reduceEq, ↓reduceIte]
  ring

/-- Invertible `Mat3` yields a continuous linear equivalence `R3 ≃L[ℝ] R3`. -/
def matEquiv (M : Mat3) (hdet : matDet M ≠ 0) : R3 ≃L[ℝ] R3 :=
  let hunit : IsUnit (toMat M).det := isUnit_iff_ne_zero.mpr hdet
  let e : R3 ≃ₗ[ℝ] R3 :=
    { toFun := matApply M
      map_add' := map_add (matApply M)
      map_smul' := map_smul (matApply M)
      invFun := matApply (ofMat (toMat M)⁻¹)
      left_inv := fun x => by
        rw [← matApply_mul, toMat_ofMat, Matrix.nonsing_inv_mul _ hunit, ← matOne, matApply_matOne]
      right_inv := fun x => by
        rw [← matApply_mul, toMat_ofMat, Matrix.mul_nonsing_inv _ hunit, ← matOne, matApply_matOne] }
  e.toContinuousLinearEquiv

@[simp] lemma matEquiv_apply (M : Mat3) (hdet : matDet M ≠ 0) (x : R3) :
    matEquiv M hdet x = matApply M x := rfl

@[simp] lemma matEquiv_symm_apply (M : Mat3) (hdet : matDet M ≠ 0) (x : R3) :
    (matEquiv M hdet).symm x = matApply (ofMat (toMat M)⁻¹) x := rfl

lemma rankOne_eq_iff {u v : R3} (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) :
    rankOne u = rankOne v ↔ u = v ∨ u = -v := by
  constructor
  · intro h
    have hcoord : ∀ i j : Fin 3, u i * u j = v i * v j := fun i j =>
      congr_arg (fun M : Mat3 => M (i, j)) h
    have hu_sq : ∑ j : Fin 3, u j * u j = 1 := by
      have h1 : inner ℝ u u = (1 : ℝ) := by
        rw [real_inner_self_eq_norm_sq, hu]; norm_num
      rw [PiLp.inner_apply] at h1
      simpa only [RCLike.inner_apply, conj_trivial] using h1
    have hlin : u = (inner ℝ v u) • v := by
      ext i
      change u i = (∑ j : Fin 3, u j * v j) * v i
      calc u i = u i * ∑ j : Fin 3, u j * u j := by rw [hu_sq, mul_one]
        _ = ∑ j : Fin 3, (u i * u j) * u j := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun j _ => by ring
        _ = ∑ j : Fin 3, (v i * v j) * u j := by
            refine Finset.sum_congr rfl fun j _ => by rw [hcoord i j]
        _ = (∑ j : Fin 3, u j * v j) * v i := by
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun j _ => by ring
    have hnorm : |inner ℝ v u| = 1 := by
      have h1 := congr_arg norm hlin
      rw [hu, norm_smul, hv, mul_one, Real.norm_eq_abs] at h1
      exact h1.symm
    rcases abs_eq (by norm_num : (0 : ℝ) ≤ 1) |>.mp hnorm with h1 | h1
    · left; simpa [h1] using hlin
    · right; simpa [h1] using hlin
  · rintro (rfl | rfl)
    · rfl
    · ext ⟨i, j⟩
      change (-v i) * (-v j) = v i * v j
      ring

/-- Carathéodory compactness: the convex hull of a compact subset of `Mat3` is compact. -/
lemma isCompact_convexHull_mat3 {s : Set Mat3} (hs : IsCompact s) :
    IsCompact (convexHull ℝ s) := by
  by_cases hne : s.Nonempty
  · rcases hne with ⟨x₀, hx₀⟩
    let d := Module.finrank ℝ Mat3
    let K : Set ((Fin (d + 1) → ℝ) × (Fin (d + 1) → Mat3)) :=
      stdSimplex ℝ (Fin (d + 1)) ×ˢ Set.pi Set.univ (fun _ => s)
    let Φ : (Fin (d + 1) → ℝ) × (Fin (d + 1) → Mat3) → Mat3 :=
      fun p => ∑ i : Fin (d + 1), p.1 i • p.2 i
    have hK_comp : IsCompact K :=
      IsCompact.prod (isCompact_stdSimplex ℝ (Fin (d + 1)))
        (isCompact_univ_pi fun _ => hs)
    have hΦ_cont : Continuous Φ :=
      continuous_finsetSum _ fun i _ =>
        ((continuous_apply i).comp continuous_fst).smul ((continuous_apply i).comp continuous_snd)
    have hEq : convexHull ℝ s = Φ '' K := by
      apply Set.Subset.antisymm
      · intro x hx
        obtain ⟨ι, hfin, z, w, hz, hind, hwpos, hwsum, hcomb⟩ :=
          eq_pos_convex_span_of_mem_convexHull hx
        have hcard : Fintype.card ι ≤ d + 1 :=
          (AffineIndependent.card_le_finrank_succ hind).trans
            (Nat.add_le_add_right (Submodule.finrank_le _) 1)
        let e := Fintype.equivFin ι
        let w' : Fin (d + 1) → ℝ := fun k =>
          if hk : k.1 < Fintype.card ι then w (e.symm ⟨k.1, hk⟩) else 0
        let z' : Fin (d + 1) → Mat3 := fun k =>
          if hk : k.1 < Fintype.card ι then z (e.symm ⟨k.1, hk⟩) else x₀
        refine ⟨(w', z'), ⟨?_, ?_⟩, ?_⟩
        · refine ⟨fun k => ?_, ?_⟩
          · dsimp only [w']
            split_ifs with hk
            · exact le_of_lt (hwpos _)
            · exact le_refl 0
          · have hsum_eq : ∑ k : Fin (d + 1), w' k = ∑ j : Fin (Fintype.card ι), w (e.symm j) := by
              rw [← Finset.sum_filter_add_sum_filter_not (s := Finset.univ)
                (p := fun k : Fin (d + 1) => k.1 < Fintype.card ι)]
              have hzero : ∑ k ∈ Finset.univ.filter (fun k : Fin (d + 1) => ¬ k.1 < Fintype.card ι), w' k = 0 := by
                refine Finset.sum_eq_zero fun k hk => ?_
                have hnk : ¬ k.1 < Fintype.card ι := (Finset.mem_filter.mp hk).2
                simp [w', hnk]
              rw [hzero, add_zero]
              refine Finset.sum_bij (fun k hk => (⟨k.1, (Finset.mem_filter.mp hk).2⟩ : Fin (Fintype.card ι)))
                (fun _ _ => Finset.mem_univ _)
                (fun k₁ _ k₂ _ h => Fin.ext (congr_arg (Fin.val : Fin (Fintype.card ι) → ℕ) h))
                (fun j _ => ⟨⟨j.1, lt_of_lt_of_le j.2 hcard⟩,
                  Finset.mem_filter.mpr ⟨Finset.mem_univ _, j.2⟩, rfl⟩)
                (fun k hk => by
                  have hk' : k.1 < Fintype.card ι := (Finset.mem_filter.mp hk).2
                  simp [w', hk'])
            rw [hsum_eq, Equiv.sum_comp e.symm w, hwsum]
        · intro k _
          dsimp only [z']
          split_ifs with hk
          · exact hz (Set.mem_range_self _)
          · exact hx₀
        · dsimp only [Φ]
          have hsum_eq : ∑ k : Fin (d + 1), w' k • z' k =
              ∑ j : Fin (Fintype.card ι), w (e.symm j) • z (e.symm j) := by
            rw [← Finset.sum_filter_add_sum_filter_not (s := Finset.univ)
              (p := fun k : Fin (d + 1) => k.1 < Fintype.card ι)]
            have hzero : ∑ k ∈ Finset.univ.filter (fun k : Fin (d + 1) => ¬ k.1 < Fintype.card ι),
                w' k • z' k = 0 := by
              refine Finset.sum_eq_zero fun k hk => ?_
              have hnk : ¬ k.1 < Fintype.card ι := (Finset.mem_filter.mp hk).2
              simp [w', hnk]
            rw [hzero, add_zero]
            refine Finset.sum_bij (fun k hk => (⟨k.1, (Finset.mem_filter.mp hk).2⟩ : Fin (Fintype.card ι)))
              (fun _ _ => Finset.mem_univ _)
              (fun k₁ _ k₂ _ h => Fin.ext (congr_arg (Fin.val : Fin (Fintype.card ι) → ℕ) h))
              (fun j _ => ⟨⟨j.1, lt_of_lt_of_le j.2 hcard⟩,
                Finset.mem_filter.mpr ⟨Finset.mem_univ _, j.2⟩, rfl⟩)
              (fun k hk => by
                have hk' : k.1 < Fintype.card ι := (Finset.mem_filter.mp hk).2
                simp [w', z', hk'])
          rw [hsum_eq, Equiv.sum_comp e.symm (fun i => w i • z i), hcomb]
      · rintro _ ⟨⟨w, z⟩, ⟨hw, hz⟩, rfl⟩
        exact (convex_convexHull ℝ s).sum_mem (fun i _ => hw.1 i) hw.2
          (fun i _ => subset_convexHull ℝ s (hz i (mem_univ i)))
    rw [hEq]
    exact hK_comp.image hΦ_cont
  · rw [Set.not_nonempty_iff_eq_empty.mp hne, convexHull_empty]
    exact isCompact_empty

end

end John

end Hadwiger3D
end

section
open Set Metric
open scoped Topology

namespace Hadwiger3D

namespace John

noncomputable section

/-! ### Basic properties of `unitCube`, `halvedDiff`, and affine images -/

lemma unitCube_eq_pi :
    unitCube = (WithLp.equiv 2 (Fin 3 → ℝ)) ⁻¹' Set.pi Set.univ (fun _ => Set.Icc (-1 : ℝ) 1) := by
  ext x
  simp only [unitCube, mem_ofPred_eq, mem_preimage, mem_univ_pi, mem_Icc, abs_le]
  rfl

lemma isCompact_unitCube : IsCompact unitCube := by
  rw [unitCube_eq_pi]
  have hpi : IsCompact (Set.pi Set.univ (fun _ : Fin 3 => Set.Icc (-1 : ℝ) 1)) :=
    isCompact_univ_pi (fun _ => isCompact_Icc)
  exact (EuclideanSpace.equiv (Fin 3) ℝ).toHomeomorph.isCompact_preimage.mpr hpi

lemma convex_unitCube : Convex ℝ unitCube := by
  intro x hx y hy a b ha hb hab i
  have hx' : |x i| ≤ 1 := hx i
  have hy' : |y i| ≤ 1 := hy i
  have h1 : |(a • x + b • y) i| ≤ a * |x i| + b * |y i| := by
    calc |(a • x + b • y) i|
        = |a * x i + b * y i| := rfl
      _ ≤ |a * x i| + |b * y i| := abs_add_le _ _
      _ = a * |x i| + b * |y i| := by
          rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb]
  calc |(a • x + b • y) i|
      ≤ a * |x i| + b * |y i| := h1
    _ ≤ a * 1 + b * 1 := by gcongr
    _ = 1 := by linarith

lemma isConvexBody_image_affine {K : Set R3} (hK : IsConvexBody K)
    (A : R3 ≃L[ℝ] R3) (b : R3) :
    IsConvexBody ((fun x => A x + b) '' K) := by
  rcases hK with ⟨hcomp, hconv, hint⟩
  let e : R3 ≃ₜ R3 := A.toHomeomorph.trans (Homeomorph.addRight b)
  have he : (fun x => A x + b) = e := rfl
  refine ⟨?_, ?_, ?_⟩
  · exact hcomp.image e.continuous
  · intro x hx y hy c d hc hd hcd
    rcases hx with ⟨x', hx', rfl⟩
    rcases hy with ⟨y', hy', rfl⟩
    refine ⟨c • x' + d • y', hconv hx' hy' hc hd hcd, ?_⟩
    dsimp only
    rw [map_add, map_smul, map_smul, smul_add, smul_add]
    have hb : c • b + d • b = b := by rw [← add_smul, hcd, one_smul]
    calc c • A x' + d • A y' + b
        = c • A x' + d • A y' + (c • b + d • b) := by rw [hb]
      _ = c • A x' + c • b + (d • A y' + d • b) := by abel
  · rw [he, ← e.image_interior]
    exact hint.image e

lemma isConvexBody_image_linearEquiv {K : Set R3} (hK : IsConvexBody K)
    (A : R3 ≃L[ℝ] R3) :
    IsConvexBody (A '' K) := by
  simpa using isConvexBody_image_affine hK A 0

lemma isParallelepiped_image_affine_iff (K : Set R3) (A : R3 ≃L[ℝ] R3) (b : R3) :
    IsParallelepiped ((fun x => A x + b) '' K) ↔ IsParallelepiped K := by
  constructor
  · rintro ⟨B, c, h⟩
    refine ⟨B.trans A.symm, A.symm (c - b), ?_⟩
    ext x
    constructor
    · intro hx
      have hAx : A x + b ∈ (fun y => B y + c) '' unitCube := by
        rw [← h]
        exact ⟨x, hx, rfl⟩
      rcases hAx with ⟨u, hu, huEq⟩
      refine ⟨u, hu, ?_⟩
      change A.symm (B u) + A.symm (c - b) = x
      rw [← map_add]
      have h1 : B u + (c - b) = A x := by
        have : B u + c = A x + b := huEq
        calc B u + (c - b) = (B u + c) - b := by abel
          _ = (A x + b) - b := by rw [this]
          _ = A x := by abel
      rw [h1, A.symm_apply_apply]
    · rintro ⟨u, hu, rfl⟩
      have hmem : B u + c ∈ (fun y => A y + b) '' K := by
        rw [h]
        exact ⟨u, hu, rfl⟩
      rcases hmem with ⟨y, hy, hyEq⟩
      have hxy : y = A.symm (B u) + A.symm (c - b) := by
        have h1 : A y = B u + (c - b) := by
          have : A y + b = B u + c := hyEq
          calc A y = (A y + b) - b := by abel
            _ = (B u + c) - b := by rw [this]
            _ = B u + (c - b) := by abel
        calc y = A.symm (A y) := (A.symm_apply_apply y).symm
          _ = A.symm (B u + (c - b)) := by rw [h1]
          _ = A.symm (B u) + A.symm (c - b) := map_add _ _ _
      change A.symm (B u) + A.symm (c - b) ∈ K
      rwa [← hxy]
  · rintro ⟨B, c, rfl⟩
    refine ⟨B.trans A, A c + b, ?_⟩
    ext x
    simp only [mem_image, ContinuousLinearEquiv.trans_apply]
    constructor
    · rintro ⟨_, ⟨u, hu, rfl⟩, rfl⟩
      exact ⟨u, hu, by rw [map_add]; abel⟩
    · rintro ⟨u, hu, rfl⟩
      exact ⟨B u + c, ⟨u, hu, rfl⟩, by rw [map_add]; abel⟩

lemma isParallelepiped_image_linearEquiv_iff (K : Set R3) (A : R3 ≃L[ℝ] R3) :
    IsParallelepiped (A '' K) ↔ IsParallelepiped K := by
  simpa using isParallelepiped_image_affine_iff K A 0

/-! ### Lemma 5.1: Parallelepipeds and the halved difference body -/

/-! ### Support function properties for compact convex sets -/

lemma supportFn_bddAbove {C : Set R3} (hC : IsCompact C) (u : R3) :
    BddAbove ((fun x : R3 => inner ℝ x u) '' C) := by
  have hcomp : IsCompact ((fun x : R3 => inner ℝ x u) '' C) :=
    hC.image (continuous_id.inner continuous_const)
  exact hcomp.bddAbove

lemma inner_le_supportFn {C : Set R3} (hC : IsCompact C) {x : R3} (hx : x ∈ C) (u : R3) :
    inner ℝ x u ≤ supportFn C u :=
  le_csSup (supportFn_bddAbove hC u) ⟨x, hx, rfl⟩

lemma supportFn_le_iff {C : Set R3} (hC : IsCompact C) (hCne : C.Nonempty) (u : R3) (M : ℝ) :
    supportFn C u ≤ M ↔ ∀ x ∈ C, inner ℝ x u ≤ M := by
  unfold supportFn
  rw [csSup_le_iff (supportFn_bddAbove hC u) (hCne.image _)]
  simp

lemma supportFn_continuous {C : Set R3} (hC : IsCompact C) (hCne : C.Nonempty) :
    Continuous (supportFn C) := by
  rcases hC.isBounded.subset_closedBall (0 : R3) with ⟨R, hR⟩
  have hR_nonneg : 0 ≤ R := by
    rcases hCne with ⟨x₀, hx₀⟩
    have h0 := hR hx₀
    rw [Metric.mem_closedBall, dist_zero_right] at h0
    exact (norm_nonneg x₀).trans h0
  refine Metric.continuous_iff.mpr fun u ε hε => ?_
  refine ⟨ε / (R + 1), div_pos hε (by linarith), fun w hw => ?_⟩
  have hstep : ∀ a b : R3, supportFn C a - supportFn C b ≤ R * ‖a - b‖ := by
    intro a b
    have hle : supportFn C a ≤ supportFn C b + R * ‖a - b‖ := by
      rw [supportFn_le_iff hC hCne]
      intro x hx
      have hxR : ‖x‖ ≤ R := by
        have := hR hx
        rwa [Metric.mem_closedBall, dist_zero_right] at this
      have hcs : inner ℝ x (a - b) ≤ R * ‖a - b‖ := by
        calc inner ℝ x (a - b)
            ≤ |inner ℝ x (a - b)| := le_abs_self _
          _ ≤ ‖x‖ * ‖a - b‖ := abs_real_inner_le_norm x (a - b)
          _ ≤ R * ‖a - b‖ := by gcongr
      have hxb : inner ℝ x b ≤ supportFn C b := inner_le_supportFn hC hx b
      have hsplit : inner ℝ x a = inner ℝ x b + inner ℝ x (a - b) := by
        rw [inner_sub_right]
        ring
      linarith
    linarith
  rw [Real.dist_eq]
  have h1 := hstep w u
  have h2 := hstep u w
  rw [norm_sub_rev] at h2
  have hdist : ‖w - u‖ < ε / (R + 1) := by simpa [dist_eq_norm] using hw
  have hbound : R * ‖w - u‖ < ε := by
    calc R * ‖w - u‖ ≤ R * (ε / (R + 1)) := by gcongr
      _ < (R + 1) * (ε / (R + 1)) := by
          have : 0 < ε / (R + 1) := div_pos hε (by linarith)
          linarith
      _ = ε := mul_div_cancel₀ ε (by linarith)
  rw [abs_lt]
  constructor <;> linarith

lemma supportFn_smul_nonneg {C : Set R3} (hC : IsCompact C) (hCne : C.Nonempty)
    {t : ℝ} (ht : 0 ≤ t) (u : R3) :
    supportFn C (t • u) = t * supportFn C u := by
  apply le_antisymm
  · rw [supportFn_le_iff hC hCne]
    intro x hx
    rw [inner_smul_right]
    exact mul_le_mul_of_nonneg_left (inner_le_supportFn hC hx u) ht
  · rcases hC.exists_isMaxOn hCne
      (continuous_id.inner (𝕜 := ℝ) (continuous_const (y := u))).continuousOn with
      ⟨x₀, hx₀, hx₀max⟩
    have hsup : supportFn C u ≤ inner ℝ x₀ u := by
      rw [supportFn_le_iff hC hCne]
      exact fun x hx => hx₀max hx
    calc t * supportFn C u
        ≤ t * inner ℝ x₀ u := mul_le_mul_of_nonneg_left hsup ht
      _ = inner ℝ x₀ (t • u) := (inner_smul_right x₀ u t).symm
      _ ≤ supportFn C (t • u) := inner_le_supportFn hC hx₀ (t • u)

lemma eq_of_supportFn_eq {C₁ C₂ : Set R3}
    (hC₁ : IsCompact C₁) (hC₁_conv : Convex ℝ C₁) (hC₁_ne : C₁.Nonempty)
    (hC₂ : IsCompact C₂) (hC₂_conv : Convex ℝ C₂) (hC₂_ne : C₂.Nonempty)
    (heq : ∀ u : R3, supportFn C₁ u = supportFn C₂ u) :
    C₁ = C₂ := by
  have hsub : ∀ {A B : Set R3}, IsCompact A → Convex ℝ A → A.Nonempty →
      IsCompact B → B.Nonempty → (∀ u : R3, supportFn B u ≤ supportFn A u) → B ⊆ A := by
    intro A B hA hAconv hAne hB hBne hle x hxB
    by_contra hxA
    obtain ⟨f, u, hfu, hux⟩ :=
      geometric_hahn_banach_closed_point hAconv hA.isClosed hxA
    let n : R3 := (InnerProductSpace.toDual ℝ R3).symm f
    have hfn : ∀ y : R3, f y = inner ℝ y n := fun y => by
      have h1 : (InnerProductSpace.toDual ℝ R3 n) y = inner ℝ n y :=
        InnerProductSpace.toDual_apply_apply (𝕜 := ℝ) (E := R3) (x := n) (y := y)
      have h2 : InnerProductSpace.toDual ℝ R3 n = f :=
        (InnerProductSpace.toDual ℝ R3).apply_symm_apply f
      rw [h2] at h1
      rw [h1, real_inner_comm]
    have hA_le : supportFn A n ≤ u := by
      rw [supportFn_le_iff hA hAne]
      intro y hy
      rw [← hfn y]
      exact le_of_lt (hfu y hy)
    have hx_le : inner ℝ x n ≤ supportFn B n := inner_le_supportFn hB hxB n
    have hBn : supportFn B n ≤ supportFn A n := hle n
    rw [hfn x] at hux
    linarith
  exact Subset.antisymm
    (hsub hC₂ hC₂_conv hC₂_ne hC₁ hC₁_ne (fun u => (heq u).le))
    (hsub hC₁ hC₁_conv hC₁_ne hC₂ hC₂_ne (fun u => (heq u).ge))

end

end John

end Hadwiger3D
end

section
open Set Metric Finset Filter
open scoped Topology

namespace Hadwiger3D

open John

noncomputable section

/-! ### Theorem 5.2: John's decomposition for centrally symmetric convex bodies -/

/-- Supporting normal at a unit-sphere contact point of a convex body containing the unit ball
must coincide with the contact point itself. -/
private lemma contact_abs_inner_le_one {S' : Set R3}
    (hS' : IsConvexBody S')
    (hS'_symm : ∀ x : R3, x ∈ S' ↔ -x ∈ S')
    (hS'_zero : (0 : R3) ∈ interior S')
    (hB : Metric.closedBall (0 : R3) 1 ⊆ S')
    {v : R3} (hv_norm : ‖v‖ = 1) (hv_fr : v ∈ frontier S') :
    ∀ x ∈ S', |inner ℝ v x| ≤ 1 := by
  have hv_not_int : v ∉ interior S' := hv_fr.2
  obtain ⟨f, hf⟩ :=
    geometric_hahn_banach_open_point hS'.2.1.interior isOpen_interior hv_not_int
  let n : R3 := (InnerProductSpace.toDual ℝ R3).symm f
  have hfn : ∀ y : R3, f y = inner ℝ n y := fun y => by
    have h1 := InnerProductSpace.toDual_apply_apply (𝕜 := ℝ) (E := R3) (x := n) (y := y)
    have h2 : InnerProductSpace.toDual ℝ R3 n = f :=
      (InnerProductSpace.toDual ℝ R3).apply_symm_apply f
    rw [h2] at h1
    exact h1
  have hf0 : 0 < inner ℝ n v := by
    have h := hf 0 hS'_zero
    rw [hfn 0, hfn v, inner_zero_right] at h
    exact h
  have hn_ne : n ≠ 0 := by
    intro h0
    rw [h0, inner_zero_left] at hf0
    exact lt_irrefl 0 hf0
  have hn_pos : 0 < ‖n‖ := norm_pos_iff.mpr hn_ne
  let u : R3 := ‖n‖⁻¹ • n
  have hu_norm : ‖u‖ = 1 := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hn_pos), inv_mul_cancel₀ hn_pos.ne']
  have hu_int : ∀ y ∈ interior S', inner ℝ u y < inner ℝ u v := by
    intro y hy
    have h := hf y hy
    rw [hfn y, hfn v] at h
    simp only [u, inner_smul_left, RCLike.conj_to_real]
    exact mul_lt_mul_of_pos_left h (inv_pos.mpr hn_pos)
  have hu_le : ∀ x ∈ S', inner ℝ u x ≤ inner ℝ u v := by
    intro x hx
    have ht : ∀ k : ℕ, inner ℝ u (((1 : ℝ) - 1 / ((k : ℝ) + 2)) • x) < inner ℝ u v := by
      intro k
      have hk_pos : (0 : ℝ) < 1 / ((k : ℝ) + 2) := by positivity
      have hk_le : 1 / ((k : ℝ) + 2) ≤ 1 := by
        rw [div_le_one (by positivity : (0 : ℝ) < (k : ℝ) + 2)]
        linarith
      have hmem : (1 / ((k : ℝ) + 2)) • (0 : R3) + (1 - 1 / ((k : ℝ) + 2)) • x ∈ interior S' :=
        hS'.2.1.combo_interior_self_mem_interior hS'_zero hx hk_pos (by linarith) (by ring)
      rw [smul_zero, zero_add] at hmem
      exact hu_int _ hmem
    have htend : Tendsto (fun k : ℕ => inner ℝ u (((1 : ℝ) - 1 / ((k : ℝ) + 2)) • x))
        atTop (𝓝 (inner ℝ u x)) := by
      have h1 : Tendsto (fun k : ℕ => (1 : ℝ) - 1 / ((k : ℝ) + 2)) atTop (𝓝 1) := by
        have h0_raw : Tendsto (fun k : ℕ => (1 : ℝ) / (((k + 1 : ℕ) : ℝ) + 1)) atTop (𝓝 0) :=
          (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp (tendsto_add_atTop_nat 1)
        have h0_eq : (fun k : ℕ => (1 : ℝ) / ((k : ℝ) + 2)) =
            fun k : ℕ => (1 : ℝ) / (((k + 1 : ℕ) : ℝ) + 1) := by
          funext k
          push_cast
          ring
        have h0 : Tendsto (fun k : ℕ => (1 : ℝ) / ((k : ℝ) + 2)) atTop (𝓝 0) := by
          rw [h0_eq]
          exact h0_raw
        simpa using tendsto_const_nhds.sub h0
      have h2 : Tendsto (fun k : ℕ => ((1 : ℝ) - 1 / ((k : ℝ) + 2)) • x) atTop (𝓝 ((1 : ℝ) • x)) :=
        h1.smul_const x
      rw [one_smul] at h2
      exact (continuous_const.inner (𝕜 := ℝ) continuous_id).continuousAt.tendsto.comp h2
    exact le_of_tendsto htend (Eventually.of_forall fun k => le_of_lt (ht k))
  have hu_mem : u ∈ S' := hB (by rw [Metric.mem_closedBall, dist_zero_right, hu_norm])
  have h1 : (1 : ℝ) ≤ inner ℝ u v := by
    have h := hu_le u hu_mem
    rwa [real_inner_self_eq_norm_sq, hu_norm, one_pow] at h
  have h2 : inner ℝ u v ≤ 1 := by
    calc inner ℝ u v ≤ |inner ℝ u v| := le_abs_self _
      _ ≤ ‖u‖ * ‖v‖ := abs_real_inner_le_norm u v
      _ = 1 := by rw [hu_norm, hv_norm, mul_one]
  have huv_eq : inner ℝ u v = 1 := le_antisymm h2 h1
  have huv : u = v := by
    have hsq : ‖u - v‖ ^ 2 = 0 := by
      rw [norm_sub_sq_real, hu_norm, hv_norm, huv_eq]
      ring
    have hzero : ‖u - v‖ = 0 := sq_eq_zero_iff.mp hsq
    exact sub_eq_zero.mp (norm_eq_zero.mp hzero)
  rw [huv] at hu_le
  intro x hx
  have hpos : inner ℝ v x ≤ 1 := by
    have h := hu_le x hx
    rwa [real_inner_self_eq_norm_sq, hv_norm, one_pow] at h
  have hneg : -inner ℝ v x ≤ 1 := by
    have h := hu_le (-x) ((hS'_symm x).mp hx)
    rwa [inner_neg_right, real_inner_self_eq_norm_sq, hv_norm, one_pow] at h
  exact abs_le.mpr ⟨by linarith, hpos⟩

/-- Separation step of John's theorem: `(1/3) • I₃` lies in the convex hull of `{v vᵀ | v ∈ S² ∩ ∂S'}`. -/
private lemma one_third_matOne_mem_convexHull_contact {S' : Set R3}
    (hS' : IsConvexBody S')
    (hS'_zero : (0 : R3) ∈ interior S')
    (hB : Metric.closedBall (0 : R3) 1 ⊆ S')
    (hmax : ∀ T : Mat3, matApply T '' Metric.closedBall (0 : R3) 1 ⊆ S' → |matDet T| ≤ 1) :
    (1 / 3 : ℝ) • matOne ∈
      convexHull ℝ (rankOne '' (Metric.sphere (0 : R3) 1 ∩ frontier S')) := by
  let C : Set R3 := Metric.sphere (0 : R3) 1 ∩ frontier S'
  have hC_comp : IsCompact C :=
    (isCompact_sphere (0 : R3) 1).inter_right isClosed_frontier
  let Q : Set Mat3 := convexHull ℝ (rankOne '' C)
  have hQ_comp : IsCompact Q :=
    isCompact_convexHull_mat3 (hC_comp.image continuous_rankOne)
  by_contra hnotmem
  obtain ⟨f, u, hfu, huI⟩ :=
    geometric_hahn_banach_closed_point (convex_convexHull ℝ _) hQ_comp.isClosed hnotmem
  let A : Mat3 := (InnerProductSpace.toDual ℝ Mat3).symm f
  have hfA : ∀ X : Mat3, f X = inner ℝ A X := fun X => by
    have h1 := InnerProductSpace.toDual_apply_apply (𝕜 := ℝ) (E := Mat3) (x := A) (y := X)
    have h2 : InnerProductSpace.toDual ℝ Mat3 A = f :=
      (InnerProductSpace.toDual ℝ Mat3).apply_symm_apply f
    rw [h2] at h1
    exact h1
  let δ : ℝ := f ((1 / 3 : ℝ) • matOne) - u
  have hδ : 0 < δ := sub_pos.mpr huI
  have hfI : f ((1 / 3 : ℝ) • matOne) = (1 / 3 : ℝ) * matTrace A := by
    rw [hfA, inner_smul_right, inner_mat3_matOne]
  let A₀ : Mat3 := A - ((1 / 3 : ℝ) * matTrace A - δ / 2) • matOne
  have htrA₀ : matTrace A₀ = (3 / 2 : ℝ) * δ := by
    dsimp only [A₀]
    rw [matTrace_sub, matTrace_smul, matTrace_matOne]
    ring
  have hneg_C : ∀ v ∈ C, inner ℝ v (matApply A₀ v) < -δ / 2 := by
    intro v hv
    have hv_norm : ‖v‖ = 1 := by
      have := hv.1
      rwa [Metric.mem_sphere, dist_zero_right] at this
    have hvQ : rankOne v ∈ Q := subset_convexHull ℝ _ ⟨v, hv, rfl⟩
    have hfv : inner ℝ A (rankOne v) < u := by
      rw [← hfA]
      exact hfu _ hvQ
    have h1 : inner ℝ matOne (rankOne v) = 1 := by
      rw [inner_mat3_rankOne, matApply_matOne, real_inner_self_eq_norm_sq, hv_norm, one_pow]
    rw [← inner_mat3_rankOne]
    dsimp only [A₀]
    rw [inner_sub_left, inner_smul_left, RCLike.conj_to_real, h1, mul_one]
    have hu_eq : u = (1 / 3 : ℝ) * matTrace A - δ := by linarith [hfI]
    linarith
  -- Perturbation claim: `(I + ε A₀)(B³) ⊆ S'` for all sufficiently small `ε > 0`.
  have hperturb : ∃ ε₀ > 0, ∀ ε : ℝ, 0 < ε → ε ≤ ε₀ →
      matApply (matOne + ε • A₀) '' Metric.closedBall (0 : R3) 1 ⊆ S' := by
    by_contra hfail
    push Not at hfail
    have hex : ∀ k : ℕ, ∃ ε : ℝ, 0 < ε ∧ ε ≤ 1 / ((k : ℝ) + 1) ∧
        ∃ u : R3, u ∈ Metric.sphere (0 : R3) 1 ∧ matApply (matOne + ε • A₀) u ∉ S' := by
      intro k
      obtain ⟨ε, hεpos, hεle, hnsub⟩ := hfail (1 / ((k : ℝ) + 1)) (by positivity)
      rw [Set.not_subset] at hnsub
      rcases hnsub with ⟨_, ⟨x, hx, rfl⟩, hx_nmem⟩
      have hx_ne : x ≠ 0 := by
        intro h0
        rw [h0, map_zero] at hx_nmem
        exact hx_nmem (interior_subset hS'_zero)
      have hx_pos : 0 < ‖x‖ := norm_pos_iff.mpr hx_ne
      have hx_le : ‖x‖ ≤ 1 := by rwa [Metric.mem_closedBall, dist_zero_right] at hx
      let w : R3 := ‖x‖⁻¹ • x
      have hw_sph : w ∈ Metric.sphere (0 : R3) 1 := by
        rw [Metric.mem_sphere, dist_zero_right, norm_smul, Real.norm_eq_abs,
            abs_of_pos (inv_pos.mpr hx_pos), inv_mul_cancel₀ hx_pos.ne']
      have hw_nmem : matApply (matOne + ε • A₀) w ∉ S' := by
        intro hw_mem
        have hcombo : (1 - ‖x‖) • (0 : R3) + ‖x‖ • matApply (matOne + ε • A₀) w ∈ S' :=
          hS'.2.1 (interior_subset hS'_zero) hw_mem (by linarith) (le_of_lt hx_pos) (by ring)
        rw [smul_zero, zero_add, ← map_smul] at hcombo
        have hxw : ‖x‖ • w = x := by simp [w, smul_smul, mul_inv_cancel₀ hx_pos.ne']
        rw [hxw] at hcombo
        exact hx_nmem hcombo
      exact ⟨ε, hεpos, hεle, w, hw_sph, hw_nmem⟩
    choose ε hεpos hεle u hu_sph hu_nmem using hex
    obtain ⟨u_star, hu_star_sph, φ, hφ_mono, hu_tend⟩ :=
      (isCompact_sphere (0 : R3) 1).tendsto_subseq hu_sph
    have hε_tend : Tendsto (fun k => ε (φ k)) atTop (𝓝 0) := by
      refine squeeze_zero (fun k => le_of_lt (hεpos (φ k))) (fun k => ?_)
        tendsto_one_div_add_atTop_nhds_zero_nat
      calc ε (φ k) ≤ 1 / ((φ k : ℝ) + 1) := hεle (φ k)
        _ ≤ 1 / ((k : ℝ) + 1) := by
            gcongr
            exact_mod_cast hφ_mono.id_le k
    let y : ℕ → R3 := fun k => matApply (matOne + ε (φ k) • A₀) (u (φ k))
    have hy_eq : ∀ k, y k = u (φ k) + ε (φ k) • matApply A₀ (u (φ k)) := fun k => by
      simp only [y, matApply_add, matApply_matOne, matApply_smul]
    have hy_tend : Tendsto y atTop (𝓝 u_star) := by
      have hA_tend : Tendsto (fun k => matApply A₀ (u (φ k))) atTop (𝓝 (matApply A₀ u_star)) :=
        (matApply A₀).continuous.continuousAt.tendsto.comp hu_tend
      have hterm : Tendsto (fun k => ε (φ k) • matApply A₀ (u (φ k))) atTop (𝓝 (0 : R3)) := by
        simpa using hε_tend.smul hA_tend
      have hy_fn : y = fun k => u (φ k) + ε (φ k) • matApply A₀ (u (φ k)) := funext hy_eq
      rw [hy_fn]
      simpa using hu_tend.add hterm
    have hu_star_C : u_star ∈ C := by
      refine ⟨hu_star_sph, ?_⟩
      rw [frontier, hS'.1.isClosed.closure_eq]
      refine ⟨hB (Metric.sphere_subset_closedBall hu_star_sph), ?_⟩
      intro hint
      have hev : ∀ᶠ k in atTop, y k ∈ interior S' :=
        hy_tend.eventually (isOpen_interior.mem_nhds hint)
      rcases hev.exists with ⟨k, hk⟩
      exact hu_nmem (φ k) (interior_subset hk)
    have hneg_star : inner ℝ u_star (matApply A₀ u_star) < -δ / 2 := hneg_C u_star hu_star_C
    let q : ℕ → ℝ := fun k =>
      2 * inner ℝ (u (φ k)) (matApply A₀ (u (φ k))) + ε (φ k) * ‖matApply A₀ (u (φ k))‖ ^ 2
    have hq_tend : Tendsto q atTop (𝓝 (2 * inner ℝ u_star (matApply A₀ u_star))) := by
      have hA_tend : Tendsto (fun k => matApply A₀ (u (φ k))) atTop (𝓝 (matApply A₀ u_star)) :=
        (matApply A₀).continuous.continuousAt.tendsto.comp hu_tend
      have h1 : Tendsto (fun k => 2 * inner ℝ (u (φ k)) (matApply A₀ (u (φ k)))) atTop
          (𝓝 (2 * inner ℝ u_star (matApply A₀ u_star))) :=
        tendsto_const_nhds.mul (hu_tend.inner hA_tend)
      have h2 : Tendsto (fun k => ε (φ k) * ‖matApply A₀ (u (φ k))‖ ^ 2) atTop (𝓝 0) := by
        simpa using hε_tend.mul ((hA_tend.norm).pow 2)
      simpa [q] using h1.add h2
    have hq_neg : ∀ᶠ k in atTop, q k < 0 :=
      hq_tend.eventually (Iio_mem_nhds (by linarith))
    rcases hq_neg.exists with ⟨k, hk⟩
    have hy_norm_sq : ‖y k‖ ^ 2 < 1 := by
      rw [hy_eq k, norm_add_sq_real, inner_smul_right, norm_smul, Real.norm_eq_abs,
          abs_of_pos (hεpos (φ k))]
      have hun : ‖u (φ k)‖ = 1 := by
        have := hu_sph (φ k)
        rwa [Metric.mem_sphere, dist_zero_right] at this
      rw [hun, one_pow]
      have hcalc : 1 + 2 * (ε (φ k) * inner ℝ (u (φ k)) (matApply A₀ (u (φ k)))) +
          (ε (φ k) * ‖matApply A₀ (u (φ k))‖) ^ 2 = 1 + ε (φ k) * q k := by
        dsimp only [q]; ring
      rw [hcalc]
      nlinarith [hεpos (φ k)]
    have hy_norm : ‖y k‖ ≤ 1 := by
      nlinarith [norm_nonneg (y k)]
    have hy_mem : y k ∈ S' := hB (by rw [Metric.mem_closedBall, dist_zero_right]; exact hy_norm)
    exact hu_nmem (φ k) hy_mem
  -- Choose small `ε ∈ (0, ε₀]` where `det (I + ε A₀) > 1`, contradicting maximality.
  rcases hperturb with ⟨ε₀, hε₀, hpert⟩
  rcases matDet_one_add_smul_expansion A₀ with ⟨c₂, c₃, hdet_exp⟩
  let M : ℝ := |c₂| + |c₃| + 1
  have hM_pos : 0 < M := by positivity
  have htr_pos : 0 < matTrace A₀ := by linarith
  let ε : ℝ := min ε₀ (min 1 (matTrace A₀ / (2 * M)))
  have hε_pos : 0 < ε := lt_min hε₀ (lt_min one_pos (by positivity))
  have hε_le₀ : ε ≤ ε₀ := min_le_left _ _
  have hε_le1 : ε ≤ 1 := (min_le_right _ _).trans (min_le_left _ _)
  have hε_leM : ε ≤ matTrace A₀ / (2 * M) := (min_le_right _ _).trans (min_le_right _ _)
  have hdet_gt : 1 < matDet (matOne + ε • A₀) := by
    rw [hdet_exp ε]
    have hrem : |ε ^ 2 * c₂ + ε ^ 3 * c₃| ≤ ε ^ 2 * M := by
      calc |ε ^ 2 * c₂ + ε ^ 3 * c₃|
          ≤ |ε ^ 2 * c₂| + |ε ^ 3 * c₃| := abs_add_le _ _
        _ = ε ^ 2 * |c₂| + ε ^ 3 * |c₃| := by
            rw [abs_mul, abs_mul, abs_of_pos (pow_pos hε_pos 2), abs_of_pos (pow_pos hε_pos 3)]
        _ ≤ ε ^ 2 * |c₂| + ε ^ 2 * |c₃| := by
            have : ε ^ 3 ≤ ε ^ 2 := by nlinarith
            gcongr
        _ ≤ ε ^ 2 * M := by
            dsimp only [M]
            nlinarith
    have hrem_lt : ε ^ 2 * M ≤ ε * (matTrace A₀ / 2) := by
      have h1 : ε * M ≤ matTrace A₀ / 2 := by
        have := mul_le_mul_of_nonneg_right hε_leM (le_of_lt hM_pos)
        calc ε * M ≤ matTrace A₀ / (2 * M) * M := this
          _ = matTrace A₀ / 2 := by field_simp
      nlinarith
    have hlo : -(ε ^ 2 * M) ≤ ε ^ 2 * c₂ + ε ^ 3 * c₃ := (abs_le.mp hrem).1
    nlinarith
  have hdet_le := hmax (matOne + ε • A₀) (hpert ε hε_pos hε_le₀)
  have hgt_abs : 1 < |matDet (matOne + ε • A₀)| :=
    lt_of_lt_of_le hdet_gt (le_abs_self _)
  linarith

/-- **Theorem 5.2 (John's decomposition for centrally symmetric bodies)**:
Every centrally symmetric convex body `S ⊂ ℝ³` (`0 ∈ int S`) admits an invertible linear
normalization `S̃ = M⁻¹(S)` containing `B³` together with `r ≥ 3` pairwise noncollinear
unit contact vectors `v_s ∈ S² ∩ ∂S̃` and positive weights `c_s > 0` summing to `3`
giving a resolution of the identity `⟨x, y⟩ = ∑ c_s ⟨v_s, x⟩ ⟨v_s, y⟩` and `|⟨v_s, x⟩| ≤ 1`
on `S̃`. -/
theorem john_decomposition_symm {S : Set R3}
    (hS : IsConvexBody S)
    (hS_symm : ∀ x : R3, x ∈ S ↔ -x ∈ S)
    (hS_zero : (0 : R3) ∈ interior S) :
    ∃ (M : R3 ≃L[ℝ] R3),
      let S' := M.symm '' S
      Metric.closedBall (0 : R3) 1 ⊆ S' ∧
      IsConvexBody S' ∧
      (∀ x : R3, x ∈ S' ↔ -x ∈ S') ∧
      (0 : R3) ∈ interior S' ∧
      ∃ (r : ℕ) (v : Fin r → R3) (c : Fin r → ℝ),
        3 ≤ r ∧
        (∀ s : Fin r, ‖v s‖ = 1 ∧ v s ∈ frontier S') ∧
        (∀ s t : Fin r, s ≠ t → v s ≠ v t ∧ v s ≠ -(v t)) ∧
        (∀ s : Fin r, 0 < c s) ∧
        (∑ s : Fin r, c s = 3) ∧
        (∀ x y : R3, inner ℝ x y = ∑ s : Fin r, c s * inner ℝ (v s) x * inner ℝ (v s) y) ∧
        (∀ s : Fin r, ∀ x ∈ S', |inner ℝ (v s) x| ≤ 1) := by
  -- Step 1: Compactness of `ℳ = {M : Mat3 | M(B³) ⊆ S}` and maximization of `|det M|`.
  let ℳ : Set Mat3 := {M : Mat3 | matApply M '' Metric.closedBall (0 : R3) 1 ⊆ S}
  have hℳ_closed : IsClosed ℳ := by
    have hEq : ℳ = ⋂ x ∈ Metric.closedBall (0 : R3) 1, (fun M : Mat3 => matApply M x) ⁻¹' S := by
      ext M
      simp [ℳ, Set.subset_def]
    rw [hEq]
    exact isClosed_biInter fun x _ => hS.1.isClosed.preimage (continuous_matApply_fst x)
  have hℳ_bdd : Bornology.IsBounded ℳ := by
    rcases hS.1.isBounded.subset_closedBall (0 : R3) with ⟨R₀, hR₀⟩
    have hR₀_nonneg : 0 ≤ R₀ := by
      have := hR₀ (interior_subset hS_zero)
      rw [Metric.mem_closedBall, dist_zero_right, norm_zero] at this
      exact this
    refine (Metric.isBounded_closedBall (x := (0 : Mat3)) (r := 3 * R₀)).subset fun M hM => ?_
    rw [Metric.mem_closedBall, dist_zero_right]
    have hcoord : ∀ i j : Fin 3, |M (i, j)| ≤ R₀ := by
      intro i j
      let ej : R3 := WithLp.toLp 2 (Pi.single j (1 : ℝ))
      have hej_norm : ‖ej‖ = 1 := by
        rw [EuclideanSpace.norm_eq]
        have hsum : ∑ k : Fin 3, ‖(Pi.single j (1 : ℝ) : Fin 3 → ℝ) k‖ ^ 2 = 1 := by
          rw [Finset.sum_eq_single j]
          · simp
          · intro k _ hkj; simp [Pi.single_eq_of_ne hkj]
          · intro hj; exact absurd (Finset.mem_univ j) hj
        change Real.sqrt (∑ k : Fin 3, ‖(Pi.single j (1 : ℝ) : Fin 3 → ℝ) k‖ ^ 2) = 1
        rw [hsum, Real.sqrt_one]
      have hej_mem : ej ∈ Metric.closedBall (0 : R3) 1 := by
        rw [Metric.mem_closedBall, dist_zero_right, hej_norm]
      have hMej_S : matApply M ej ∈ S := hM ⟨ej, hej_mem, rfl⟩
      have hMej_norm : ‖matApply M ej‖ ≤ R₀ := by
        have := hR₀ hMej_S
        rwa [Metric.mem_closedBall, dist_zero_right] at this
      have hval : (matApply M ej) i = M (i, j) := by
        rw [matApply_apply_coord]
        rw [Finset.sum_eq_single j]
        · change M (i, j) * (Pi.single j (1 : ℝ) : Fin 3 → ℝ) j = M (i, j)
          simp
        · intro k _ hkj
          change M (i, k) * (Pi.single j (1 : ℝ) : Fin 3 → ℝ) k = 0
          simp [Pi.single_eq_of_ne hkj]
        · intro hj; exact absurd (Finset.mem_univ j) hj
      calc |M (i, j)| = |(matApply M ej) i| := by rw [hval]
        _ ≤ ‖matApply M ej‖ := PiLp.norm_apply_le (matApply M ej) i
        _ ≤ R₀ := hMej_norm
    rw [EuclideanSpace.norm_eq]
    have hsq : ∑ p : Fin 3 × Fin 3, ‖M p‖ ^ 2 ≤ (3 * R₀) ^ 2 := by
      have hterm : ∀ p : Fin 3 × Fin 3, ‖M p‖ ^ 2 ≤ R₀ ^ 2 := fun p => by
        rw [Real.norm_eq_abs]
        have := hcoord p.1 p.2
        nlinarith [abs_nonneg (M p)]
      calc ∑ p : Fin 3 × Fin 3, ‖M p‖ ^ 2
          ≤ ∑ _p : Fin 3 × Fin 3, R₀ ^ 2 := Finset.sum_le_sum fun p _ => hterm p
        _ = 9 * R₀ ^ 2 := by simp
        _ = (3 * R₀) ^ 2 := by ring
    calc Real.sqrt (∑ p : Fin 3 × Fin 3, ‖M p‖ ^ 2)
        ≤ Real.sqrt ((3 * R₀) ^ 2) := Real.sqrt_le_sqrt hsq
      _ = 3 * R₀ := Real.sqrt_sq (by linarith)
  have hℳ_comp : IsCompact ℳ := Metric.isCompact_of_isClosed_isBounded hℳ_closed hℳ_bdd
  -- Exhibit a positive-determinant matrix in `ℳ`.
  rw [mem_interior_iff_mem_nhds, Metric.mem_nhds_iff] at hS_zero
  rcases hS_zero with ⟨r₀, hr₀, hr₀_ball⟩
  let r₁ : ℝ := r₀ / 2
  have hr₁_pos : 0 < r₁ := by positivity
  have hr₁_mem : r₁ • matOne ∈ ℳ := by
    rintro _ ⟨x, hx, rfl⟩
    rw [matApply_smul, matApply_matOne]
    apply hr₀_ball
    rw [Metric.mem_ball, dist_zero_right, norm_smul, Real.norm_eq_abs, abs_of_pos hr₁_pos]
    rw [Metric.mem_closedBall, dist_zero_right] at hx
    dsimp only [r₁]
    nlinarith [norm_nonneg x]
  obtain ⟨Mstar, hMstar_mem, hMstar_max⟩ :=
    hℳ_comp.exists_isMaxOn ⟨r₁ • matOne, hr₁_mem⟩ (continuous_abs.comp continuous_matDet).continuousOn
  have hdet_pos : 0 < |matDet Mstar| := by
    have h1 : |matDet (r₁ • matOne)| ≤ |matDet Mstar| := hMstar_max hr₁_mem
    rw [matDet_smul, matDet_matOne, mul_one, abs_of_pos (by positivity : 0 < r₁ ^ 3)] at h1
    exact lt_of_lt_of_le (by positivity) h1
  have hdet_ne : matDet Mstar ≠ 0 := abs_pos.mp hdet_pos
  -- Step 2: Normalize `S' := M.symm '' S`.
  let M : R3 ≃L[ℝ] R3 := matEquiv Mstar hdet_ne
  let S' : Set R3 := M.symm '' S
  have hB : Metric.closedBall (0 : R3) 1 ⊆ S' := by
    intro x hx
    exact ⟨M x, hMstar_mem ⟨x, hx, rfl⟩, M.symm_apply_apply x⟩
  have hS' : IsConvexBody S' := isConvexBody_image_linearEquiv hS M.symm
  have hS'_symm : ∀ x : R3, x ∈ S' ↔ -x ∈ S' := by
    intro x
    constructor
    · rintro ⟨y, hy, rfl⟩
      exact ⟨-y, (hS_symm y).mp hy, map_neg M.symm y⟩
    · rintro ⟨y, hy, hyx⟩
      refine ⟨-y, (hS_symm y).mp hy, ?_⟩
      rw [map_neg, hyx, neg_neg]
  have hS'_zero : (0 : R3) ∈ interior S' := by
    have hsub : Metric.ball (0 : R3) 1 ⊆ S' := Metric.ball_subset_closedBall.trans hB
    exact mem_interior.mpr ⟨Metric.ball (0 : R3) 1, hsub, isOpen_ball, Metric.mem_ball_self zero_lt_one⟩
  have hmax_S' : ∀ T : Mat3, matApply T '' Metric.closedBall (0 : R3) 1 ⊆ S' → |matDet T| ≤ 1 := by
    intro T hT
    have hMT_mem : ofMat (toMat Mstar * toMat T) ∈ ℳ := by
      rintro _ ⟨x, hx, rfl⟩
      rw [matApply_mul]
      have hTx : matApply T x ∈ S' := hT ⟨x, hx, rfl⟩
      rcases hTx with ⟨y, hy, hyEq⟩
      have : matApply Mstar (matApply T x) = y := by
        change M (matApply T x) = y
        rw [← hyEq, M.apply_symm_apply]
      rwa [this]
    have hle : |matDet (ofMat (toMat Mstar * toMat T))| ≤ |matDet Mstar| := hMstar_max hMT_mem
    rw [matDet_mul, abs_mul] at hle
    nlinarith
  -- Step 3: Apply separation to obtain `(1/3) • matOne ∈ convexHull (rankOne '' C)`.
  have hmem_hull := one_third_matOne_mem_convexHull_contact hS' hS'_zero hB hmax_S'
  obtain ⟨ι, hfin, z, w, hz_range, hz_ind, hw_pos, hw_sum, hz_comb⟩ :=
    eq_pos_convex_span_of_mem_convexHull hmem_hull
  let r : ℕ := Fintype.card ι
  let e : Fin r ≃ ι := (Fintype.equivFin ι).symm
  have hex_v : ∀ s : Fin r, ∃ u : R3, u ∈ Metric.sphere (0 : R3) 1 ∩ frontier S' ∧
      rankOne u = z (e s) := fun s => hz_range ⟨e s, rfl⟩
  choose v hv_mem hv_eq using hex_v
  let c : Fin r → ℝ := fun s => 3 * w (e s)
  have hc_pos : ∀ s : Fin r, 0 < c s := fun s => by
    dsimp only [c]; linarith [hw_pos (e s)]
  have hc_sum : ∑ s : Fin r, c s = 3 := by
    dsimp only [c]
    rw [← Finset.mul_sum, Equiv.sum_comp e w, hw_sum, mul_one]
  have hmat_sum : ∑ s : Fin r, c s • rankOne (v s) = matOne := by
    have h1 : ∑ s : Fin r, c s • rankOne (v s) = (3 : ℝ) • ∑ s : Fin r, w (e s) • z (e s) := by
      rw [Finset.smul_sum]
      refine Finset.sum_congr rfl fun s _ => ?_
      dsimp only [c]
      rw [hv_eq s, mul_smul]
    rw [h1, Equiv.sum_comp e (fun i => w i • z i), hz_comb, smul_smul]
    norm_num
  have hv_spec : ∀ s : Fin r, ‖v s‖ = 1 ∧ v s ∈ frontier S' := fun s =>
    ⟨by have := (hv_mem s).1; rwa [Metric.mem_sphere, dist_zero_right] at this, (hv_mem s).2⟩
  have hv_noncol : ∀ s t : Fin r, s ≠ t → v s ≠ v t ∧ v s ≠ -(v t) := by
    intro s t hst
    have hneq : rankOne (v s) ≠ rankOne (v t) := by
      rw [hv_eq s, hv_eq t]
      exact fun h => hst (e.injective (hz_ind.injective h))
    rw [ne_eq, rankOne_eq_iff (hv_spec s).1 (hv_spec t).1, not_or] at hneq
    exact hneq
  have hdecomp : ∀ x y : R3,
      inner ℝ x y = ∑ s : Fin r, c s * inner ℝ (v s) x * inner ℝ (v s) y := by
    intro x y
    have hcoord : ∀ i j : Fin 3,
        ∑ s : Fin r, c s * (v s i * v s j) = if i = j then (1 : ℝ) else 0 := by
      intro i j
      have h := congr_arg (fun X : Mat3 => X (i, j)) hmat_sum
      have hlhs : (∑ s : Fin r, c s • rankOne (v s)) (i, j) =
          ∑ s : Fin r, c s * (v s i * v s j) := by
        simp [rankOne]
      have hrhs : matOne (i, j) = if i = j then (1 : ℝ) else 0 := by
        simp [matOne, ofMat, Matrix.one_apply]
      dsimp only at h
      rw [hlhs, hrhs] at h
      exact h
    calc inner ℝ x y
        = ∑ i : Fin 3, x i * y i := by
            rw [PiLp.inner_apply]
            refine Finset.sum_congr rfl fun i _ => by simp [mul_comm]
      _ = ∑ i : Fin 3, ∑ j : Fin 3, (if i = j then (1 : ℝ) else 0) * (x i * y j) := by
            refine Finset.sum_congr rfl fun i _ => ?_
            simp
      _ = ∑ i : Fin 3, ∑ j : Fin 3, (∑ s : Fin r, c s * (v s i * v s j)) * (x i * y j) := by
            refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
            rw [hcoord i j]
      _ = ∑ s : Fin r, c s * (∑ i : Fin 3, v s i * x i) * (∑ j : Fin 3, v s j * y j) := by
            simp_rw [Finset.sum_mul]
            trans (∑ i : Fin 3, ∑ s : Fin r, ∑ j : Fin 3, c s * (v s i * v s j) * (x i * y j))
            · refine Finset.sum_congr rfl fun i _ => Finset.sum_comm
            · rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun s _ => ?_
              simp only [Fin.sum_univ_three]
              ring
      _ = ∑ s : Fin r, c s * inner ℝ (v s) x * inner ℝ (v s) y := by
            refine Finset.sum_congr rfl fun s _ => ?_
            have hx : inner ℝ (v s) x = ∑ i : Fin 3, v s i * x i := by
              rw [PiLp.inner_apply]
              refine Finset.sum_congr rfl fun i _ => by simp [mul_comm]
            have hy : inner ℝ (v s) y = ∑ j : Fin 3, v s j * y j := by
              rw [PiLp.inner_apply]
              refine Finset.sum_congr rfl fun j _ => by simp [mul_comm]
            rw [hx, hy]
  have hr_ge : 3 ≤ r := by
    by_contra hlt
    push Not at hlt
    let L : R3 →ₗ[ℝ] (Fin r → ℝ) :=
      { toFun := fun x s => inner ℝ (v s) x
        map_add' := fun x y => by ext s; exact inner_add_right (v s) x y
        map_smul' := fun a x => by ext s; simp [inner_smul_right] }
    have hker : LinearMap.ker L ≠ ⊥ := by
      intro hbot
      have hinj : Function.Injective L := LinearMap.ker_eq_bot.mp hbot
      have hle : Module.finrank ℝ R3 ≤ Module.finrank ℝ (Fin r → ℝ) :=
        LinearMap.finrank_le_finrank_of_injective hinj
      rw [finrank_euclideanSpace_fin, Module.finrank_fin_fun] at hle
      omega
    obtain ⟨x, hxker, hxne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hker
    have hzero : ∀ s : Fin r, inner ℝ (v s) x = 0 := fun s =>
      congr_fun (LinearMap.mem_ker.mp hxker) s
    have hxx : inner ℝ x x = 0 := by
      rw [hdecomp x x]
      exact Finset.sum_eq_zero fun s _ => by simp [hzero s]
    exact hxne (inner_self_eq_zero.mp hxx)
  have hsupport : ∀ s : Fin r, ∀ x ∈ S', |inner ℝ (v s) x| ≤ 1 := fun s =>
    contact_abs_inner_le_one hS' hS'_symm hS'_zero hB (hv_spec s).1 (hv_spec s).2
  exact ⟨M, hB, hS', hS'_symm, hS'_zero, r, v, c, hr_ge, hv_spec, hv_noncol, hc_pos, hc_sum,
    hdecomp, hsupport⟩

end

end Hadwiger3D
end

section
open Set Metric Finset MeasureTheory
open scoped Topology

namespace Hadwiger3D

open John

noncomputable section

/-! ### Theorem 5.3: Mean width in John's position -/

private lemma supportFn_zero {C : Set R3} (hCne : C.Nonempty) :
    supportFn C 0 = 0 := by
  unfold supportFn
  have hImg : (fun x : R3 => inner ℝ x (0 : R3)) '' C = {0} := by
    ext r
    simp only [mem_image, inner_zero_right, mem_singleton_iff]
    constructor
    · rintro ⟨_, _, rfl⟩; rfl
    · rintro rfl; rcases hCne with ⟨x, hx⟩; exact ⟨x, hx, rfl⟩
  rw [hImg, csSup_singleton]

/-- Upper bound and rigidity for the mean width of a convex body `S'` in John's position:
`∫ u : S², supportFn S' u ∂σSphere ≤ 3 / 2`, and equality forces `IsParallelepiped S'`. -/
theorem meanWidth_john_le_and_rigidity {S' : Set R3}
    (hS' : IsConvexBody S')
    (hB : Metric.closedBall (0 : R3) 1 ⊆ S')
    {r : ℕ} {v : Fin r → R3} {c : Fin r → ℝ}
    (hr : 3 ≤ r)
    (hv_norm : ∀ s : Fin r, ‖v s‖ = 1)
    (hv_noncol : ∀ s t : Fin r, s ≠ t → v s ≠ v t ∧ v s ≠ -(v t))
    (hc_pos : ∀ s : Fin r, 0 < c s)
    (hc_sum : ∑ s : Fin r, c s = 3)
    (hdecomp : ∀ x y : R3, inner ℝ x y = ∑ s : Fin r, c s * inner ℝ (v s) x * inner ℝ (v s) y)
    (hsupport : ∀ s : Fin r, ∀ x ∈ S', |inner ℝ (v s) x| ≤ 1)
    (h_half : ∀ w : R3, ‖w‖ = 1 → ∫ u : S2, |inner ℝ w u.1| ∂σSphere = 1 / 2) :
    Continuous (fun u : S2 => supportFn S' u.1) ∧
    (∫ u : S2, supportFn S' u.1 ∂σSphere ≤ 3 / 2) ∧
    (∫ u : S2, supportFn S' u.1 ∂σSphere = 3 / 2 → IsParallelepiped S') := by
  have : CompactSpace S2 := isCompact_iff_compactSpace.mp (isCompact_sphere (0 : R3) 1)
  have hS'_ne : S'.Nonempty := ⟨0, hB (Metric.mem_closedBall_self zero_le_one)⟩
  have hcont_h : Continuous (fun u : S2 => supportFn S' u.1) :=
    (supportFn_continuous hS'.1 hS'_ne).comp continuous_subtype_val
  let F : R3 → ℝ := fun u => ∑ s : Fin r, c s * |inner ℝ (v s) u|
  have hcont_F : Continuous (fun u : S2 => F u.1) :=
    continuous_finsetSum _ fun s _ =>
      continuous_const.mul
        (continuous_abs.comp (continuous_const.inner (𝕜 := ℝ) continuous_subtype_val))
  have hpt : ∀ u : R3, supportFn S' u ≤ F u := by
    intro u
    rw [supportFn_le_iff hS'.1 hS'_ne]
    intro x hx
    rw [hdecomp x u]
    refine Finset.sum_le_sum fun s _ => ?_
    have hcs := le_abs_self (inner ℝ (v s) x * inner ℝ (v s) u)
    rw [abs_mul] at hcs
    have hx_le : |inner ℝ (v s) x| ≤ 1 := hsupport s x hx
    have hc_le : 0 ≤ c s := le_of_lt (hc_pos s)
    calc c s * inner ℝ (v s) x * inner ℝ (v s) u
        = c s * (inner ℝ (v s) x * inner ℝ (v s) u) := by ring
      _ ≤ c s * (|inner ℝ (v s) x| * |inner ℝ (v s) u|) :=
          mul_le_mul_of_nonneg_left hcs hc_le
      _ ≤ c s * (1 * |inner ℝ (v s) u|) := by
          gcongr
      _ = c s * |inner ℝ (v s) u| := by ring
  have hint_h : Integrable (fun u : S2 => supportFn S' u.1) σSphere :=
    hcont_h.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hint_term : ∀ s : Fin r, Integrable (fun u : S2 => c s * |inner ℝ (v s) u.1|) σSphere :=
    fun s =>
      (continuous_const.mul
        (continuous_abs.comp (continuous_const.inner (𝕜 := ℝ) continuous_subtype_val))).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
  have hint_F : Integrable (fun u : S2 => F u.1) σSphere :=
    hcont_F.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hInt_F : ∫ u : S2, F u.1 ∂σSphere = 3 / 2 := by
    dsimp only [F]
    rw [integral_finsetSum _ fun s _ => hint_term s]
    have hterm : ∀ s : Fin r, ∫ u : S2, c s * |inner ℝ (v s) u.1| ∂σSphere = c s * (1 / 2) := by
      intro s
      rw [integral_const_mul, h_half (v s) (hv_norm s)]
    simp_rw [hterm, ← Finset.sum_mul, hc_sum]
    norm_num
  have hle : ∫ u : S2, supportFn S' u.1 ∂σSphere ≤ 3 / 2 := by
    calc ∫ u : S2, supportFn S' u.1 ∂σSphere
        ≤ ∫ u : S2, F u.1 ∂σSphere := integral_mono hint_h hint_F fun u => hpt u.1
      _ = 3 / 2 := hInt_F
  refine ⟨hcont_h, hle, fun heq_int => ?_⟩
  -- Equality case: `F u = supportFn S' u` everywhere on `S²`, hence on all of `ℝ³`.
  let g : S2 → ℝ := fun u => F u.1 - supportFn S' u.1
  have hg_cont : Continuous g := hcont_F.sub hcont_h
  have hg_nonneg : 0 ≤ g := fun u => sub_nonneg.mpr (hpt u.1)
  have hg_int : Integrable g σSphere := hint_F.sub hint_h
  have hg_int_zero : ∫ u : S2, g u ∂σSphere = 0 := by
    dsimp only [g]
    rw [integral_sub hint_F hint_h, hInt_F, heq_int, sub_self]
  have hg_ae : g =ᵐ[σSphere] 0 :=
    (integral_eq_zero_iff_of_nonneg hg_nonneg hg_int).mp hg_int_zero
  have hg_zero : g = 0 :=
    (Continuous.ae_eq_iff_eq σSphere hg_cont continuous_const).mp hg_ae
  have hEq_S2 : ∀ u : S2, supportFn S' u.1 = F u.1 := fun u => by
    have h0 : g u = 0 := congr_fun hg_zero u
    dsimp only [g] at h0
    linarith
  have hEq_R3 : ∀ u : R3, supportFn S' u = F u := by
    intro u
    by_cases hu : u = 0
    · subst hu
      rw [supportFn_zero hS'_ne]
      simp [F]
    · have hpos : 0 < ‖u‖ := norm_pos_iff.mpr hu
      let u0 : S2 := ⟨‖u‖⁻¹ • u, by
        rw [Metric.mem_sphere, dist_zero_right, norm_smul, Real.norm_eq_abs,
            abs_of_pos (inv_pos.mpr hpos), inv_mul_cancel₀ hpos.ne']⟩
      have hu_eq : u = ‖u‖ • u0.1 := by
        simp [u0, smul_smul, mul_inv_cancel₀ hpos.ne']
      rw [hu_eq, supportFn_smul_nonneg hS'.1 hS'_ne (le_of_lt hpos), hEq_S2 u0]
      dsimp only [F]
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun s _ => ?_
      conv_rhs => rw [inner_smul_right, abs_mul, abs_of_pos hpos]
      ring
  -- Step 2: Orthonormality of `v`, hence `r = 3` and `c s = 1`.
  have hv_ortho : Orthonormal ℝ v := by
    refine ⟨hv_norm, fun {t s} hts => ?_⟩
    have hvt_supp : supportFn S' (v t) = 1 := by
      apply le_antisymm
      · rw [supportFn_le_iff hS'.1 hS'_ne]
        intro x hx
        rw [real_inner_comm]
        exact (le_abs_self _).trans (hsupport t x hx)
      · have hvt_mem : v t ∈ S' :=
          hB (by rw [Metric.mem_closedBall, dist_zero_right, hv_norm t])
        calc (1 : ℝ) = inner ℝ (v t) (v t) := by
                rw [real_inner_self_eq_norm_sq, hv_norm t, one_pow]
          _ ≤ supportFn S' (v t) := inner_le_supportFn hS'.1 hvt_mem (v t)
    have hF_vt : F (v t) = 1 := by rw [← hEq_R3 (v t), hvt_supp]
    have hsq_vt : ∑ i : Fin r, c i * |inner ℝ (v i) (v t)| ^ 2 = 1 := by
      have h1 := hdecomp (v t) (v t)
      rw [real_inner_self_eq_norm_sq, hv_norm t, one_pow] at h1
      calc ∑ i : Fin r, c i * |inner ℝ (v i) (v t)| ^ 2
          = ∑ i : Fin r, c i * inner ℝ (v i) (v t) * inner ℝ (v i) (v t) := by
              refine Finset.sum_congr rfl fun i _ => by rw [sq_abs]; ring
        _ = 1 := h1.symm
    have hsum_zero : ∑ i : Fin r, c i * |inner ℝ (v i) (v t)| * (1 - |inner ℝ (v i) (v t)|) = 0 := by
      have hsub : ∑ i : Fin r, c i * |inner ℝ (v i) (v t)| * (1 - |inner ℝ (v i) (v t)|) =
          F (v t) - ∑ i : Fin r, c i * |inner ℝ (v i) (v t)| ^ 2 := by
        dsimp only [F]
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun i _ => by ring
      rw [hsub, hF_vt, hsq_vt, sub_self]
    have hnonneg : ∀ i ∈ (Finset.univ : Finset (Fin r)),
        0 ≤ c i * |inner ℝ (v i) (v t)| * (1 - |inner ℝ (v i) (v t)|) := by
      intro i _
      have habs_le : |inner ℝ (v i) (v t)| ≤ 1 := by
        calc |inner ℝ (v i) (v t)| ≤ ‖v i‖ * ‖v t‖ := abs_real_inner_le_norm (v i) (v t)
          _ = 1 := by rw [hv_norm i, hv_norm t, mul_one]
      have h1 : 0 ≤ 1 - |inner ℝ (v i) (v t)| := sub_nonneg.mpr habs_le
      exact mul_nonneg (mul_nonneg (le_of_lt (hc_pos i)) (abs_nonneg _)) h1
    have hterm_s : c s * |inner ℝ (v s) (v t)| * (1 - |inner ℝ (v s) (v t)|) = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg hnonneg).mp hsum_zero s (Finset.mem_univ s)
    have hcs_ne : c s ≠ 0 := (hc_pos s).ne'
    have hne1 : 1 - |inner ℝ (v s) (v t)| ≠ 0 := by
      intro h0
      have habs1 : |inner ℝ (v s) (v t)| = 1 := by linarith
      rcases abs_eq (by norm_num : (0 : ℝ) ≤ 1) |>.mp habs1 with hpos1 | hneg1
      · have hsq : ‖v s - v t‖ ^ 2 = 0 := by
          rw [norm_sub_sq_real, hv_norm s, hv_norm t, hpos1]; ring
        have heq : v s = v t := sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hsq))
        exact (hv_noncol s t hts.symm).1 heq
      · have hsq : ‖v s + v t‖ ^ 2 = 0 := by
          rw [norm_add_sq_real, hv_norm s, hv_norm t, hneg1]; ring
        have heq : v s = -(v t) := eq_neg_of_add_eq_zero_left (norm_eq_zero.mp (sq_eq_zero_iff.mp hsq))
        exact (hv_noncol s t hts.symm).2 heq
    have habs0 : |inner ℝ (v s) (v t)| = 0 := by
      rcases mul_eq_zero.mp hterm_s with h1 | h2
      · rcases mul_eq_zero.mp h1 with h1a | h1b
        · exact absurd h1a hcs_ne
        · exact h1b
      · exact absurd h2 hne1
    dsimp only
    rw [real_inner_comm]
    exact abs_eq_zero.mp habs0
  have hr_le : r ≤ 3 := by
    have hli := hv_ortho.linearIndependent
    have hcard := hli.fintype_card_le_finrank
    rwa [Fintype.card_fin, finrank_euclideanSpace_fin] at hcard
  have hr_eq : r = 3 := le_antisymm hr_le hr
  have hc_one : ∀ t : Fin r, c t = 1 := by
    intro t
    have h1 := hdecomp (v t) (v t)
    rw [real_inner_self_eq_norm_sq, hv_norm t, one_pow] at h1
    rw [Finset.sum_eq_single t] at h1
    · rw [real_inner_self_eq_norm_sq, hv_norm t, one_pow, mul_one, mul_one] at h1
      exact h1.symm
    · intro s _ hst
      simp [hv_ortho.2 hst]
    · intro ht; exact absurd (Finset.mem_univ t) ht
  -- Step 3: Build `Q : R3 ≃L[ℝ] R3` mapping `unitCube` to `S'`.
  let e : Fin 3 ≃ Fin r := finCongr hr_eq.symm
  let w : Fin 3 → R3 := fun i => v (e i)
  have hw_ortho : Orthonormal ℝ w := hv_ortho.comp e e.injective
  have hdecomp_w : ∀ x y : R3, inner ℝ x y = ∑ i : Fin 3, inner ℝ (w i) x * inner ℝ (w i) y := by
    intro x y
    rw [hdecomp x y, ← Equiv.sum_comp e]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp [w, hc_one (e i)]
  let Qlin : R3 ≃ₗ[ℝ] R3 :=
    { toFun := fun x => ∑ i : Fin 3, x i • w i
      map_add' := fun x y => by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ => by simp [add_smul]
      map_smul' := fun a x => by
        simp only [RingHom.id_apply, Finset.smul_sum]
        refine Finset.sum_congr rfl fun i _ => by simp [smul_smul]
      invFun := fun y => WithLp.toLp 2 (fun i : Fin 3 => inner ℝ (w i) y)
      left_inv := fun x => by
        ext j
        change inner ℝ (w j) (∑ i : Fin 3, x i • w i) = x j
        rw [inner_sum]
        rw [Finset.sum_eq_single j]
        · rw [inner_smul_right, real_inner_self_eq_norm_sq, hw_ortho.1 j, one_pow, mul_one]
        · intro i _ hij
          rw [inner_smul_right, hw_ortho.2 hij.symm, mul_zero]
        · intro hj; exact absurd (Finset.mem_univ j) hj
      right_inv := fun y => by
        have hinner : ∀ z : R3, inner ℝ (∑ i : Fin 3, inner ℝ (w i) y • w i) z = inner ℝ y z := by
          intro z
          rw [sum_inner, hdecomp_w y z]
          refine Finset.sum_congr rfl fun i _ => by
            rw [inner_smul_left, RCLike.conj_to_real]
        have hzero : inner ℝ ((∑ i : Fin 3, inner ℝ (w i) y • w i) - y)
            ((∑ i : Fin 3, inner ℝ (w i) y • w i) - y) = 0 := by
          rw [inner_sub_left, hinner, sub_self]
        exact sub_eq_zero.mp (inner_self_eq_zero.mp hzero) }
  let Q : R3 ≃L[ℝ] R3 := Qlin.toContinuousLinearEquiv
  have hQ_apply : ∀ x : R3, Q x = ∑ i : Fin 3, x i • w i := fun _ => rfl
  have hQ_supp : ∀ u : R3, supportFn (Q '' unitCube) u = ∑ i : Fin 3, |inner ℝ (w i) u| := by
    intro u
    have hcompQ : IsCompact (Q '' unitCube) := isCompact_unitCube.image Q.continuous
    have hneQ : (Q '' unitCube).Nonempty := ⟨Q 0, ⟨0, fun i => by simp, rfl⟩⟩
    apply le_antisymm
    · rw [supportFn_le_iff hcompQ hneQ]
      rintro _ ⟨x, hx, rfl⟩
      rw [hQ_apply, sum_inner]
      refine Finset.sum_le_sum fun i _ => ?_
      rw [inner_smul_left, RCLike.conj_to_real]
      calc x i * inner ℝ (w i) u
          ≤ |x i * inner ℝ (w i) u| := le_abs_self _
        _ = |x i| * |inner ℝ (w i) u| := abs_mul _ _
        _ ≤ 1 * |inner ℝ (w i) u| := by gcongr; exact hx i
        _ = |inner ℝ (w i) u| := one_mul _
    · let x₀ : R3 := WithLp.toLp 2 (fun i : Fin 3 => if 0 ≤ inner ℝ (w i) u then (1 : ℝ) else -1)
      have hx₀ : x₀ ∈ unitCube := fun i => by
        change |if 0 ≤ inner ℝ (w i) u then (1 : ℝ) else -1| ≤ 1
        split_ifs <;> norm_num
      have hval : inner ℝ (Q x₀) u = ∑ i : Fin 3, |inner ℝ (w i) u| := by
        rw [hQ_apply, sum_inner]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [inner_smul_left, RCLike.conj_to_real]
        change (if 0 ≤ inner ℝ (w i) u then (1 : ℝ) else -1) * inner ℝ (w i) u = |inner ℝ (w i) u|
        split_ifs with hge
        · rw [one_mul, abs_of_nonneg hge]
        · push Not at hge
          rw [neg_one_mul, abs_of_neg hge]
      rw [← hval]
      exact inner_le_supportFn hcompQ ⟨x₀, hx₀, rfl⟩ u
  have hSupp_eq : ∀ u : R3, supportFn S' u = supportFn (Q '' unitCube) u := by
    intro u
    rw [hEq_R3 u, hQ_supp u]
    dsimp only [F]
    rw [← Equiv.sum_comp e]
    refine Finset.sum_congr rfl fun i _ => by simp [w, hc_one (e i)]
  have hS'_eq : S' = Q '' unitCube := by
    have hcompQ : IsCompact (Q '' unitCube) := isCompact_unitCube.image Q.continuous
    have hconvQ : Convex ℝ (Q '' unitCube) := convex_unitCube.linear_image Q.toLinearMap
    have hneQ : (Q '' unitCube).Nonempty := ⟨Q 0, ⟨0, fun i => by simp, rfl⟩⟩
    exact eq_of_supportFn_eq hS'.1 hS'.2.1 hS'_ne hcompQ hconvQ hneQ hSupp_eq
  refine ⟨Q, 0, ?_⟩
  simpa using hS'_eq

end

end Hadwiger3D
end

theorem OMA.solution : OMA.R_wp_hadwiger_conjecture_R1_H2_R1_H1_R2.H1 := by
  intro K hc hv hi hsymm hNotP
  have hK : Hadwiger3D.IsConvexBody K := ⟨hc, hv, hi⟩
  have h0 : (0 : Hadwiger3D.R3) ∈ interior K := by
    obtain ⟨p, hp⟩ := hi
    have hneg : -p ∈ interior K := by
      have heq : (Homeomorph.neg Hadwiger3D.R3) '' K = K := by
        ext y; simp only [Set.mem_image]
        exact ⟨fun ⟨x, hx, hxy⟩ => by change -x = y at hxy; exact hxy ▸ (hsymm x).mp hx,
          fun hy => ⟨-y, (hsymm y).mp hy, neg_neg y⟩⟩
      have h1 := (Homeomorph.neg Hadwiger3D.R3).image_interior K
      rw [heq] at h1; rw [← h1]; exact ⟨p, hp, rfl⟩
    have h0eq : (0 : Hadwiger3D.R3) = (1 / 2 : ℝ) • p + (1 / 2 : ℝ) • (-p) := by
      rw [smul_neg, add_neg_cancel]
    rw [h0eq]
    exact hv.interior hp hneg (by norm_num) (by norm_num) (by norm_num)
  obtain ⟨M, hB, hK', _, _, r, v, c, hr, hv_spec, hv_noncol, hc_pos, hc_sum,
      hdecomp, hsupport⟩ := Hadwiger3D.john_decomposition_symm hK hsymm h0
  obtain ⟨_, hle, hrig⟩ := Hadwiger3D.meanWidth_john_le_and_rigidity hK' hB hr
    (fun s => (hv_spec s).1) hv_noncol hc_pos hc_sum hdecomp hsupport
    (fun _ hw => Hadwiger3D.integral_abs_inner_σSphere hw)
  refine ⟨M, hB, lt_of_le_of_ne hle ?_⟩
  intro heq
  exact hNotP ((Hadwiger3D.John.isParallelepiped_image_linearEquiv_iff K M.symm).mp (hrig heq))
