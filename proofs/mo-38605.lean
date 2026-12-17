import OMAStatements.S_mo_38605
import Mathlib
open Submodule
open LinearMap

open OMA.S_mo_38605

-- φ : invariants → invariants of A/J has kernel the J-invariants, and is onto: for an invariant
-- class of j + c (j ∈ J, c ∈ C) the element c is itself invariant, as ρ g c - c ∈ J ⊓ C = ⊥.
theorem OMA.solution : type_of% @OMA.S_mo_38605.main := by
  intro k _ G _ A _ _ ρ J C hJ hC hsup hinf
  let φ : Invariants ρ →ₗ[k] InvariantsQuotient ρ J hJ :=
    (J.mkQ ∘ₗ (Invariants ρ).subtype).codRestrict _ fun x g => by
      show mapQ J J (ρ g) (fun a ha => hJ g a ha) (J.mkQ (x : A)) = J.mkQ (x : A)
      rw [mkQ_apply, mapQ_apply, x.2 g]
  have hker : JInvariants ρ J = ker φ := by
    ext x
    rw [mem_ker, ← Subtype.coe_inj]
    exact (Submodule.Quotient.mk_eq_zero J).symm
  refine ⟨(quotEquivOfEq _ _ hker).trans (φ.quotKerEquivOfSurjective ?_)⟩
  rintro ⟨y, hy⟩
  obtain ⟨a, rfl⟩ := J.mkQ_surjective y
  obtain ⟨j, hj, c, hc, rfl⟩ := mem_sup.1 (hsup ▸ trivial : a ∈ J ⊔ C)
  have hca : J.mkQ c = J.mkQ (j + c) := (Submodule.Quotient.eq J).2 (by simpa using J.neg_mem hj)
  refine ⟨⟨c, fun g => sub_eq_zero.1 ((mem_bot k).1 (hinf ▸ ⟨?_, C.sub_mem (hC g c hc) hc⟩))⟩,
    Subtype.ext hca⟩
  have := hy g
  rw [← hca, mkQ_apply, mapQ_apply] at this
  exact (Submodule.Quotient.eq J).1 this
