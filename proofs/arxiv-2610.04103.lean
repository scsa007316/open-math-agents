import OMAStatements.S_arxiv_2610_04103
open Complex

/-!
# Affine parametrization of lifted gluing solutions

Subtract the affine base point from the first and negative third
coordinates to recover the kernel vector. The logarithmic sum recovers
the middle coordinate. The remaining equations are pointwise identities
for two nonzero exponentials.
-/

open OMA.S_arxiv_2610_04103

namespace FaceCoordinates

private lemma shapes (z s : ℂ) (h : exp z * (1 - exp (-s)) = 1) :
    exp z ≠ 0 ∧ exp z ≠ 1 ∧
    exp (ipi - z + s) = 1 / (1 - exp z) ∧
    exp (-s) = 1 - 1 / exp z := by
  have hz := exp_ne_zero z
  have hs := exp_ne_zero s
  rw [exp_neg] at h
  field_simp [hs] at h
  have hn : exp z ≠ 1 := by intro he; rw [he] at h; apply one_ne_zero (α := ℂ); linear_combination -h
  refine ⟨hz,hn,?_,?_⟩
  · rw [exp_add,exp_sub,ipi,exp_pi_mul_I]
    field_simp [hz,sub_ne_zero.mpr hn.symm]
    linear_combination h
  · rw [exp_neg]
    field_simp [hs,hz]
    linear_combination -h

private lemma linear_eq {n : ℕ} (G H J : Vec n →ₗ[ℂ] Vec n) (z s : Vec n) :
    G z + H ((fun _ => ipi) - z + s) + J (-s) =
      (G-H) z - (J-H) s + ipi • H (fun _ => 1) := by
  have hc : (fun _ : Fin (n+1) => ipi) = ipi • (fun _ => 1 : Vec n) := by ext; simp
  rw [hc]
  simp only [map_add,map_sub,map_neg,map_smul,LinearMap.sub_apply]
  abel

end FaceCoordinates

theorem OMA.solution : type_of% @OMA.S_arxiv_2610_04103.main := by
  intro n F _ _ G H J Φ κ u p₀ r₀ q r A B e η a b h₀ h₁
  let target : Vec n := ipi • (fun i => (κ i : ℂ)) + u • e
  have origin : A a - B b + ipi • H (fun _ => 1) = target := by
    dsimp only [a,b,target]
    simp only [map_add,map_smul]
    rw [show (fun i => (κ i : ℂ)) = η + H (fun _ => 1) by dsimp [η]; abel,
      ← h₀,← h₁,smul_add,smul_sub,smul_sub]
    abel
  have kernel (x : F) : A (Φ x).val.1 - B (Φ x).val.2 = 0 := by
    simpa [homogeneous,LinearMap.mem_ker,A,B,sub_eq_add_neg] using (Φ x).property
  refine ⟨?_,?_,?_⟩
  · intro x hx
    let z := a + (Φ x).val.1
    let s := b + (Φ x).val.2
    change z + ((fun _ => ipi) - z + s) + -s = _ ∧ _ = _ ∧ _
    refine ⟨by abel,?_,fun i => FaceCoordinates.shapes (z i) (s i) (hx i)⟩
    change G z + H ((fun _ => ipi) - z + s) + J (-s) = target
    rw [FaceCoordinates.linear_eq]
    change A (a + _) - B (b + _) + _ = target
    rw [A.map_add a _,B.map_add b _,← origin,← sub_eq_zero.mp (kernel x)]
    abel
  · intro x hx y hy hxy
    have h₁ := congrArg (fun v : Vec n × Vec n × Vec n => v.1) hxy
    have h₂ := congrArg (fun v : Vec n × Vec n × Vec n => v.2.2) hxy
    apply Φ.injective
    apply Subtype.ext
    apply Prod.ext
    · exact add_left_cancel h₁
    · exact add_left_cancel (neg_injective h₂)
  · rintro ⟨Z,T,U⟩ ⟨hsum,hlin,hshape⟩
    change Z + T + U = _ at hsum
    change G Z + H T + J U = target at hlin
    have hT : T = (fun _ => ipi) - Z + (-U) := by rw [← hsum]; abel
    rw [hT] at hlin
    have hbase := FaceCoordinates.linear_eq G H J Z (-U)
    simp only [neg_neg] at hbase
    rw [hbase] at hlin
    let v : homogeneous G H J := ⟨(Z-a, -U-b), by
      change A (Z-a) + (-B) (-U-b) = 0
      simp only [map_sub,LinearMap.neg_apply]
      change A Z - B (-U) + _ = target at hlin
      rw [← origin] at hlin
      linear_combination (norm := abel) hlin⟩
    refine ⟨Φ.symm v,?_,?_⟩
    · change ∀ i, _; intro i
      rw [Φ.apply_symm_apply]
      change exp ((a + (Z-a)) i) * (1 - exp (-((b + (-U-b)) i))) = 1
      rw [show a + (Z-a) = Z by abel,show b + (-U-b) = -U by abel]
      simp only [Pi.neg_apply,neg_neg]
      have h := (hshape i).2.2.2
      change exp (U i) = 1 - 1 / exp (Z i) at h
      rw [h]
      field_simp [exp_ne_zero]
      ring
    · dsimp only
      rw [Φ.apply_symm_apply]
      change liftTriple (a + (Z-a)) (b + (-U-b)) = (Z,T,U)
      rw [show a + (Z-a) = Z by abel,show b + (-U-b) = -U by abel,hT]
      simp [liftTriple]
