import OMAStatements.S_mo_390611
import Mathlib
open CategoryTheory OMA.S_mo_390611
universe u
theorem OMA.solution : type_of% @OMA.S_mo_390611.main := by
  intro F I S s h
  let ev (α : F ⟶ forget CommRingCat) := fun i => α.app (S i) (s i)
  apply small_of_injective (f := ev)
  intro α β he
  ext R x
  by_contra hn
  obtain ⟨T, f, hf, i, g, hg⟩ := h R x _ _ hn
  apply hf
  have nat (γ : F ⟶ forget CommRingCat) {A B : CommRingCat} (k : A ⟶ B) (z : F.obj A) :
      γ.app B (F.map k z) = k (γ.app A z) := ConcreteCategory.congr_hom (γ.naturality k) z
  have eqi : α.app (S i) (s i) = β.app (S i) (s i) := congrFun he i
  change f (α.app R x) = f (β.app R x)
  rw [← nat α f x, ← nat β f x, hg, nat α g, nat β g, eqi]
