import OMAStatements.S_mo_110048

open CategoryTheory

-- Shortening of @pankajarm's proof. Keep only the objects of each slice.
theorem OMA.solution : type_of% @OMA.S_mo_110048.main := by
  intro C _
  let F : C ⥤ Type :=
    { obj := fun t => Σ s : C, s ⟶ t
      map := fun f => TypeCat.ofHom fun x => ⟨x.1, x.2 ≫ f⟩
      map_id := fun t => by
        apply ConcreteCategory.hom_ext
        rintro ⟨s, g⟩
        exact congrArg (Sigma.mk s : (s ⟶ t) → Σ r : C, r ⟶ t) (Category.comp_id g)
      map_comp := fun {r s t} f g => by
        apply ConcreteCategory.hom_ext
        rintro ⟨a, h⟩
        exact congrArg (Sigma.mk a : (a ⟶ t) → Σ b : C, b ⟶ t) (Category.assoc h f g).symm }
  haveI : F.Faithful := by
    constructor
    intro s t f g h
    have e : (⟨s, 𝟙 s ≫ f⟩ : Σ a : C, a ⟶ t) = ⟨s, 𝟙 s ≫ g⟩ :=
      ConcreteCategory.congr_hom h ⟨s, 𝟙 s⟩
    simpa using eq_of_heq (Sigma.mk.inj e).2
  exact ⟨F ⋙ typeToCat, inferInstance⟩
