import OMAStatements.S_mo_91925
import Mathlib
open Finset

open Matrix Kronecker

theorem OMA.solution : type_of% @OMA.S_mo_91925.main := by
  intro K P I _ _ _ _ _ h R τ hR H A B hB
  constructor
  · rw [← Matrix.mul_assoc, trace_mul_comm, ← Matrix.mul_assoc, hB, Matrix.mul_assoc]
  · have key : ∀ p i j q k l, (((A ⊗ₖ (1 : Matrix I I K)) * OMA.S_mo_91925.last R : Matrix ((P × I) × I) ((P × I) × I) K)) ((p,i),j) ((q,k),l)
        = ∑ i', A (p,i) (q,i') * R (i',j) (k,l) := by
      intro p i j q k l
      simp only [Matrix.mul_apply, kroneckerMap_apply, Matrix.one_apply, OMA.S_mo_91925.last,
        Fintype.sum_prod_type]
      simp [sum_ite_eq', sum_ite_eq, ite_mul, mul_ite]
    simp only [trace, Matrix.diag, Matrix.mul_apply, Fintype.sum_prod_type,
      kroneckerMap_apply, key]
    have step : ∀ q k p i, (∑ l, ∑ j, h l j * ∑ i', A (p,i) (q,i') * R (i',j) (k,l))
        = τ * A (p,i) (q,k) := by
      intro q k p i
      have e : (∑ l, ∑ j, h l j * ∑ i', A (p,i) (q,i') * R (i',j) (k,l))
          = ∑ i', A (p,i) (q,i') * (∑ l, ∑ j, h l j * R (i',j) (k,l)) := by
        simp only [Finset.mul_sum]
        conv_lhs => arg 2; ext l; rw [sum_comm]
        rw [sum_comm]
        refine sum_congr rfl fun i' _ => sum_congr rfl fun l _ =>
          sum_congr rfl fun j _ => ?_
        ring
      rw [e]
      simp only [hR k, mul_ite, mul_zero, sum_ite_eq, mem_univ, if_true]
      ring
    calc _ = ∑ q, ∑ k, ∑ p, ∑ i, H (q,k) (p,i) *
          (∑ l, ∑ j, h l j * ∑ i', A (p,i) (q,i') * R (i',j) (k,l)) := by
          refine sum_congr rfl fun q _ => sum_congr rfl fun k _ => ?_
          rw [sum_comm]
          refine sum_congr rfl fun p _ => ?_
          rw [sum_comm]
          refine sum_congr rfl fun i _ => ?_
          rw [Finset.mul_sum]
          refine sum_congr rfl fun l _ => ?_
          rw [Finset.mul_sum]
          refine sum_congr rfl fun j _ => ?_
          ring
      _ = _ := by
          simp only [step]
          simp only [Finset.mul_sum]
          refine sum_congr rfl fun q _ => sum_congr rfl fun k _ =>
            sum_congr rfl fun p _ => sum_congr rfl fun i _ => ?_
          ring
