import OMAStatements.S_mo_419729
import Mathlib

/-!
Proof of mo-419729. A velocity is determined by its value on the universal derivation
(`eval Ω id`), by naturality: `v.eval M D = D (v.eval Ω id)`. So `J ↦ (D ↦ D (J i a b))` is a
bijection between jet coefficients and lift coefficients, and under it `pullVelocity` becomes
`pull`, so the two overlap equations agree. The Leibniz rule for the covariant derivative is the
Leibniz rule of the universal derivation.
-/

open OMA.S_mo_419729

universe u

namespace OMA.P_mo_419729

noncomputable section

variable {k : Type u} [CommRing k] (F : Frames k)

def toVel {i : F.I} (w : Forms F i) : Velocity (k := k) (R F i) where
  eval := fun _ _ _ D => D w
  naturality := fun _ _ _ _ _ _ _ _ => rfl

theorem vel_eq {i : F.I} (v : Velocity (k := k) (R F i)) :
    v = toVel F (v.eval _ LinearMap.id) := by
  cases v with
  | mk eval nat =>
    simp only [toVel, Velocity.mk.injEq]
    funext M _ _ D
    simpa only [LinearMap.comp_id] using nat _ M LinearMap.id D

theorem pullVelocity_eq {i j : F.I} (h : F.U j ≤ F.U i) (w : Velocity (k := k) (R F i)) :
    pullVelocity F h w = pull F h (w.eval _ LinearMap.id) := by
  conv_lhs => rw [vel_eq F w]
  rfl

def equiv : JetSplitting F ≃ Ehresmann F where
  toFun J := ⟨fun i a b => toVel F (J.val i a b), J.property⟩
  invFun H := ⟨fun i a b => (H.val i a b).eval _ LinearMap.id, by
    intro i j h a b
    simpa only [pullVelocity_eq] using H.property i j h a b⟩
  left_inv J := rfl
  right_inv H := by
    apply Subtype.ext
    funext i a b
    exact (vel_eq F (H.val i a b)).symm

end

end OMA.P_mo_419729

open OMA.P_mo_419729 in
theorem OMA.solution : type_of% @OMA.S_mo_419729.main := by
  intro k _ F
  refine ⟨equiv F, fun _ _ _ _ _ _ _ _ => rfl, ?_⟩
  · intro J i f s a
    simp only [covariant, Pi.smul_apply, smul_eq_mul, Derivation.leibniz, smul_sub,
      Finset.smul_sum, mul_smul]
    abel
