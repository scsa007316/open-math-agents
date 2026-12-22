import OMAStatements.S_mo_285498

open OMA.S_mo_285498

open MeasureTheory
open scoped ENNReal

theorem OMA.solution : type_of% @OMA.S_mo_285498.main := by
  intro d k _ p₀ p₁ _ _ _ _ f _ rule _
  unfold errorProb
  simp only [div_eq_mul_inv]
  gcongr
  simp only [decide_eq_true_eq]
  split_ifs <;> order
