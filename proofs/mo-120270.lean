import OMAStatements.S_mo_120270
import Mathlib
open Function

theorem OMA.solution : type_of% @OMA.S_mo_120270.main := by
  intro Z W A B p q f hp hq
  constructor
  · rintro ⟨g, hg⟩ z z'
    rw [← hg, ← hg, g.injective.eq_iff]
  · intro h
    have key : ∀ z, q (f (surjInv hp (p z))) = q (f z) := fun z =>
      (h _ _).1 (surjInv_eq hp (p z))
    refine ⟨⟨fun a => q (f (surjInv hp a)),
      fun b => p (f.symm (surjInv hq b)), ?_, ?_⟩, ?_⟩
    · intro a
      have h1 : q (f (f.symm (surjInv hq (q (f (surjInv hp a)))))) =
          q (f (surjInv hp a)) := by
        rw [Equiv.apply_symm_apply, surjInv_eq hq]
      have h2 := (h _ _).2 h1
      simp only
      rw [h2, surjInv_eq hp]
    · intro b
      simp only
      rw [key, Equiv.apply_symm_apply, surjInv_eq hq]
    · intro z
      exact key z
