import OMAStatements.S_mo_373157
open Finset

open OMA.S_mo_373157

theorem OMA.solution : type_of% @OMA.S_mo_373157.main := by
  classical
  intro n R C g
  simp only [rowSum, columnSum, signedCount, rowCount, sum_mul, mul_sum,
    MonoidAlgebra.single_mul_single, MonoidAlgebra.coeff_sum, MonoidAlgebra.coeff_single,
    Finsupp.coe_finsetSum, Finset.sum_apply, Finsupp.single_apply, one_mul, mul_one]
  rw [sum_comm]
  refine sum_congr rfl fun q _ => ?_
  rw [sum_comm]
  have key : ∀ r r' : Equiv.Perm (Fin n), (r * q * r' = g ↔ (r * q)⁻¹ * g = r') := by
    intro r r'
    constructor
    · rintro rfl; group
    · rintro rfl; group
  simp_rw [key, sum_ite_eq, card_filter, sum_filter, mem_filter,
    mem_univ, true_and]
  push_cast
  rw [mul_sum]
  refine sum_congr rfl fun r _ => ?_
  split_ifs <;> simp_all
