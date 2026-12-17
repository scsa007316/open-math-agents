import OMAStatements.S_mo_151399
open Nat
open Finset
open MvPolynomial

open OMA.S_mo_151399

theorem OMA.solution : type_of% @OMA.S_mo_151399.main := by
  classical
  intro n r
  rw [prod_add_one]
  simp_rw [← monomial_sum_one]
  rw [coeff_sum]
  simp_rw [coeff_monomial]
  rw [sum_boole, cast_id]
  congr 1
  apply filter_congr
  intro H _
  rw [Finsupp.ext_iff]
  simp only [Finsupp.coe_finsetSum, Finset.sum_apply, incidence,
    Finsupp.coe_equivFunOnFinite_symm, card_filter]
