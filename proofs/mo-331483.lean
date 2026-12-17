import OMAStatements.S_mo_331483
import Mathlib
open Set
open Ideal
open Ideal.Quotient
open scoped TensorProduct
open AlgebraicGeometry

theorem OMA.solution : type_of% @OMA.S_mo_331483.main := by
  intro k A _ _ _ _ I hdim
  dsimp only
  constructor
  · let g := mk I
    have hc := PrimeSpectrum.isClosed_range_comap_of_surjective _ g mk_surjective
    have hr := PrimeSpectrum.closure_range_comap g
    have hk : RingHom.ker g = I := mk_ker
    rw [hc.closure_eq, hk] at hr
    exact ⟨hr, hc⟩
  let J := I.map (Algebra.TensorProduct.includeRight (R := k) (A := AlgebraicClosure k)).toRingHom
  change IrreducibleSpace (PrimeSpectrum (_ ⧸ J)) ↔ J.radical.IsPrime
  rw [← PrimeSpectrum.isIrreducible_zeroLocus_iff]
  let f := mk J
  have hi := PrimeSpectrum.comap_isInducing_of_surjective _ f mk_surjective
  have hc := PrimeSpectrum.isClosed_range_comap_of_surjective _ f mk_surjective
  have hr := PrimeSpectrum.closure_range_comap f
  rw [hc.closure_eq] at hr
  have he : Topology.IsEmbedding (PrimeSpectrum.comap f) := ⟨hi, PrimeSpectrum.comap_injective_of_surjective f mk_surjective⟩
  have e := he.toHomeomorph
  have hk : RingHom.ker f = J := mk_ker
  rw [hk] at hr
  rw [← hr]
  have h₁ : IrreducibleSpace (PrimeSpectrum (_ ⧸ J)) ↔ IrreducibleSpace (range (PrimeSpectrum.comap f)) := by exact e.irreducibleSpace_iff
  apply h₁.trans
  constructor <;> intro h <;> solve_by_elim (maxDepth := 4) [isIrreducible_iff_irreducibleSpace.mp, isIrreducible_iff_irreducibleSpace.mpr]
