import OMAStatements.S_mo_461948
import Mathlib
open Matrix OMA.S_mo_461948
 theorem OMA.solution : type_of% @OMA.S_mo_461948.main := by
  intro a b c F G h A B C ha hb hc P Q hp hq r hr
  have hpq : P * Q = 0 := by
    have e : A * (P * Q) = 0 := calc
      _ = F.transpose * (B * Q) := by rw [← Matrix.mul_assoc, hp, Matrix.mul_assoc]
      _ = (G * F).transpose * C := by rw [hq, transpose_mul, Matrix.mul_assoc]
      _ = 0 := by simp [h]
    have inv := congrArg (fun T : M a c => A⁻¹ * T) e
    simpa [← Matrix.mul_assoc, nonsing_inv_mul A ((isUnit_iff_isUnit_det A).mp ha.isUnit)] using inv
  have vanish {n : ℕ} (v : Fin n → ℝ) (hv : v ≠ 0) : (0 : Fin n → ℝ) ≠ r • v := by
    intro e
    exact hv ((smul_eq_zero.mp e.symm).resolve_left hr)
  constructor
  · rintro ⟨v,hv,ev⟩
    by_cases ep : P *ᵥ v = 0
    · right
      have ne : G *ᵥ v ≠ 0 := by
        intro eg
        exact vanish v hv (by simpa [add_mulVec, ← mulVec_mulVec, ep, eg] using ev)
      refine ⟨_,ne, ?_⟩
      have eq := congrArg (fun w => G *ᵥ w) ev
      simpa [add_mulVec, ← mulVec_mulVec, ep, mulVec_smul] using eq
    · left
      refine ⟨_,ep, ?_⟩
      have eq := congrArg (fun w => P *ᵥ w) ev
      simp only [add_mulVec, ← mulVec_mulVec, mulVec_add, mulVec_smul] at eq ⊢
      rw [mulVec_mulVec _ P Q, hpq, zero_mulVec, add_zero] at eq
      exact eq
  · rintro (⟨v,hv,ev⟩ | ⟨v,hv,ev⟩)
    · rw [← mulVec_mulVec] at ev
      refine ⟨F *ᵥ v, ?_, ?_⟩
      · intro e
        exact vanish v hv (by simpa [e] using ev)
      · simp only [add_mulVec, ← mulVec_mulVec, ev, mulVec_smul]
        rw [mulVec_mulVec _ G F, h]; simp
    · rw [← mulVec_mulVec] at ev
      refine ⟨Q *ᵥ v, ?_, ?_⟩
      · intro e
        exact vanish v hv (by simpa [e] using ev)
      · simp only [add_mulVec, ← mulVec_mulVec, ev, mulVec_smul]
        rw [mulVec_mulVec _ P Q, hpq]; simp
