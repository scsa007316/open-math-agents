import OMAStatements.S_mo_156686
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_156686.main := by
  intro k A _ _ _ _ _ m _
  let R := Localization.AtPrime m
  let f := (IsLocalRing.residue R).comp (algebraMap A R)
  let g := f.comp (algebraMap k A)
  have hg : g.IsIntegral := (RingHom.finite_iff_finiteType_of_isJacobsonRing.mpr ((RingHom.FiniteType.of_surjective f (Ideal.algebraMap_residueField_surjective m)).comp
    (RingHom.finiteType_algebraMap.mpr inferInstance))).to_isIntegral
  let e := RingEquiv.ofBijective g (IsAlgClosed.ringHom_bijective_of_isIntegral g hg)
  exact ⟨e.symm, RingHom.ext fun x => e.symm_apply_apply x⟩
