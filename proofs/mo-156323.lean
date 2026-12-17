import OMAStatements.S_mo_156323
open Finset

open Matrix OMA.S_mo_156323

theorem OMA.solution : type_of% @OMA.S_mo_156323.main := by
  intro n r D B C A hA x hx
  let z : ℂ := (1 - x)⁻¹
  let S : Matrix (Fin r) (Fin r) ℂ := ∑ j ∈ range r, (z • A) ^ j
  let K : Matrix (Fin r) (Fin r) ℂ := scalar _ (x - 1) + A
  have hz : (x - 1) * z = -1 := by
    dsimp [z]
    have hn : (1 : ℂ) - x ≠ 0 := sub_ne_zero.mpr (Ne.symm hx)
    rw [show x - 1 = -(1 - x) by ring, neg_mul, mul_inv_cancel₀ hn]
  have hK : K = (x - 1) • (1 - z • A) := by
    rw [smul_sub, smul_smul, hz, neg_one_smul, sub_neg_eq_add]
    rw [smul_one_eq_diagonal]
    rfl
  have hp : (z • A)^r = 0 := by rw [smul_pow, hA, smul_zero]
  have hKS : K * -(z • S) = 1 := by
    rw [hK, mul_neg, smul_mul_assoc, mul_smul_comm, smul_smul, hz, neg_one_smul, neg_neg]
    dsimp [S]
    rw [mul_neg_geom_sum, hp, sub_zero]
  have hinv : K⁻¹ = -(z • S) := inv_eq_right_inv hKS
  have hnil : IsNilpotent (-A) := ⟨r, by rw [neg_pow, hA, mul_zero]⟩
  have hchar : (-A).charpoly = Polynomial.X ^ r := by
    have hh := isNilpotent_charpoly_sub_pow_of_isNilpotent hnil
    rw [Fintype.card_fin] at hh
    exact sub_eq_zero.mp hh.eq_zero
  have hdet : K.det = (x - 1)^r := by
    have he := eval_charpoly (-A) (x - 1)
    rw [hchar, Polynomial.eval_pow, Polynomial.eval_X, sub_neg_eq_add] at he
    exact he.symm
  let : Invertible K := invertibleOfIsUnitDet K (by rw [hdet]; exact isUnit_iff_ne_zero.mpr (pow_ne_zero r (sub_ne_zero.mpr hx)))
  have hb : scalar _ x - splitMatrix D B C A =
      fromBlocks (scalar _ x - D) (-B) C K := by
    ext i j
    cases i <;> cases j <;> simp [splitMatrix, K, scalar_apply, diagonal_apply]
    split <;> simp_all [Matrix.one_apply]
    ring
  rw [eval_charpoly, hb, det_fromBlocks₂₂, hdet, invOf_eq_nonsing_inv, hinv,
    eval_charpoly]
  unfold pathMatrix
  change _ = _ * (scalar _ x - (D + B * (z • S) * C)).det
  rw [Matrix.neg_mul, Matrix.mul_neg, neg_neg, sub_add_eq_sub_sub]
