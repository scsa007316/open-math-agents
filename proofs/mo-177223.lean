import OMAStatements.S_mo_177223
import Mathlib

open OMA.S_mo_177223

theorem OMA.solution : type_of% @OMA.S_mo_177223.main := by
  intro K 𝕜 _ _ _ _ F _ ε _
  letI : MeasurableSpace (Ball K 𝕜) := borel _
  haveI : BorelSpace (Ball K 𝕜) := ⟨rfl⟩
  have meas (U : Set K) : Measurable (fun L : Ball K 𝕜 => openVariation L U) := by
    apply LowerSemicontinuous.measurable
    unfold openVariation
    apply lowerSemicontinuous_ciSup
    · intro L
      refine ⟨1, ?_⟩
      rintro _ ⟨g, rfl⟩
      exact (RCLike.re_le_norm _).trans ((L.property g.val).trans g.property.1)
    · intro g
      have h : Continuous (fun L : Ball K 𝕜 => RCLike.re (L.val g.val)) :=
        RCLike.continuous_re.comp ((WeakDual.eval_continuous g.val).comp continuous_subtype_val)
      exact h.lowerSemicontinuous
  exact measurableSet_lt ((meas Set.univ).sub (meas Fᶜ)) measurable_const
