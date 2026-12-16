import OMAStatements.S_mo_136347
import Mathlib

open CategoryTheory CategoryTheory.Limits in
theorem OMA.solution : type_of% @OMA.S_mo_136347.main := by
  intro C _ _ D _ _ i hext A B hiso
  obtain ⟨φ⟩ := hiso
  let G : C ⥤q Type := { obj := fun _ => Bool, map := fun _ => 𝟙 Bool }
  obtain ⟨F, hF, he⟩ := hext G
  have e2 : F.obj (i.obj (A ⨯ B)) ≅ F.obj (i.obj A ⨯ i.obj B) := F.mapIso φ
  have e3 : F.obj (i.obj A ⨯ i.obj B) ≅ F.obj (i.obj A) ⨯ F.obj (i.obj B) :=
    PreservesLimitPair.iso F _ _
  have e4 : F.obj (i.obj A) ⨯ F.obj (i.obj B) ≅ (F.obj (i.obj A) × F.obj (i.obj B)) :=
    Types.binaryProductIso _ _
  have e : Bool ≃ Bool × Bool :=
    (he (A ⨯ B)).some.symm.trans ((e2 ≪≫ e3 ≪≫ e4).toEquiv.trans (Equiv.prodCongr (he A).some (he B).some))
  have := Fintype.card_congr e
  simp at this
