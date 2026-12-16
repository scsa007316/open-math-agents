import OMAStatements.S_mo_473105
import Mathlib

-- Problem mo-473105: the inequality (1/N) sum_i A_ii (A^3)_ii >= ((1/N) tr A) ((1/N) tr A^3) does not hold for
-- all real symmetric matrices A.
-- Upstream: statements/mo-473105.lean (declaration OMA.S_mo_473105.main)
--
-- Counterexample: N = 3 and A = [[-2, 0, 0], [0, -1, -2], [0, -2, -1]]. Then A^3 has diagonal (-8, -13, -13),
-- so the left side is (16 + 13 + 13) / 3 = 14, while the right side is (-4/3) (-34/3) = 136/9 > 14.

def A0 : Matrix (Fin 3) (Fin 3) ℝ := !![-2, 0, 0; 0, -1, -2; 0, -2, -1]

theorem A0_symm : A0.transpose = A0 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [A0]

def C0 : Matrix (Fin 3) (Fin 3) ℝ := !![-8, 0, 0; 0, -13, -14; 0, -14, -13]

theorem A0_cube : A0 ^ 3 = C0 := by
  rw [pow_succ, pow_two]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [A0, C0, Matrix.mul_apply, Fin.sum_univ_three] <;> norm_num

theorem OMA.solution : type_of% @OMA.S_mo_473105.main := by
  intro h
  have h1 := h 3 A0 A0_symm
  simp only [A0_cube, pow_one, Fin.sum_univ_three] at h1
  norm_num [A0, C0, Matrix.cons_val_two] at h1
