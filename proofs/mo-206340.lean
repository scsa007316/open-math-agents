import OMAStatements.S_mo_206340
open Polynomial
open Module
open LinearMap

open OMA.S_mo_206340


theorem OMA.solution : type_of% @OMA.S_mo_206340.main := by
  intro K _ d S T
  classical
  let b := degreeLT.basis K (d+1)
  let e := Pi.basisFun K (↥S ⊕ ↥T)
  let L := conditions K d S T
  have mat : toMatrix b e L = rows K d S T := by
    ext i j
    cases i <;> simp [toMatrix_apply, b, e, L, conditions, rows, leval, derivative_X_pow]
  have rk : (rows K d S T).rank = finrank K (range L) := by
    rw [← mat, Matrix.rank_eq_finrank_range_toLin _ e b, Matrix.toLin_toMatrix]
  have dim := L.finrank_range_add_finrank_ker
  have hd : finrank K (degreeLT K (d+1)) = d+1 := by
    simpa using Module.finrank_eq_card_basis b
  have bound := (range L).finrank_le
  simp at bound
  change finrank K (ker L) = _ ∧ _ ≤ finrank K (ker L)
  omega
