import OMAStatements.S_mo_36260
import Mathlib
open Finset
theorem OMA.solution : type_of% @OMA.S_mo_36260.main := by
  intro p n m _ Q
  classical
  have hp : (p : ℂ) ≠ 0 := mod_cast (Fact.out : p.Prime).ne_zero
  rw [sum_comm]
  simp_rw [AddChar.sum_mulShift _ (ZMod.isPrimitive_stdAddChar p)]
  push_cast
  rw [sum_ite, sum_const_zero, add_zero, sum_const, ZMod.card,
    nsmul_eq_mul, Fintype.card_subtype]
  field_simp
