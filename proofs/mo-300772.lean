import OMAStatements.S_mo_300772
import Mathlib

/-! Evaluate the distinguished entry of the iterated matrix integrals. -/
open OMA.S_mo_300772 in
open Real in
open scoped Matrix.Norms.L2Operator in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_300772.main) := by
  let B₁ : Matrix (Fin 4) (Fin 4) ℝ := !![0, 1, 0, 0; 0, 0, 0, 0; 0, 0, 0, 1; 0, 0, 0, 0]
  let B₂ : Matrix (Fin 4) (Fin 4) ℝ := !![0, 0, 0, 0; 0, 0, 1, 0; 0, 0, 0, 0; 0, 0, 0, 0]
  have l (n : ℕ) (t : ℝ) (i j : Fin 4) : I B₁ B₂ 1 2 (n + 1) t i j =
      ∫ s in (0 : ℝ)..t, (f B₁ B₂ 1 2 s * I B₁ B₂ 1 2 n s) i j := rfl
  have m (s : ℝ) (i j : Fin 4) (h : j.val ≠ i.val + 1) : f B₁ B₂ 1 2 s i j = 0 := by
    fin_cases i <;> fin_cases j <;> simp_all [f, B₁, B₂]
  have o : ∀ (n : ℕ) (s : ℝ) (i j : Fin 4), j.val ≠ i.val + n → I B₁ B₂ 1 2 n s i j = 0 := by
    intro n
    induction n with
    | zero =>
      intro s i j h
      have hij : i ≠ j := by omega
      simp [I, Matrix.one_apply_ne hij]
    | succ n ih =>
      intro s i j h
      have hz : (fun x : ℝ => (f B₁ B₂ 1 2 x * I B₁ B₂ 1 2 n x) i j) = fun _ => 0 := by
        funext x
        rw [Matrix.mul_apply]
        refine Finset.sum_eq_zero fun k _ => ?_
        by_cases hk : k.val = i.val + 1
        · rw [ih x k j (by omega), mul_zero]
        · simp [m x i k hk]
      rw [l, hz, intervalIntegral.integral_zero]
  have J1 (s : ℝ) : I B₁ B₂ 1 2 1 s 2 3 = sin s := by
    rw [l]
    simp [I, f, B₁, B₂, integral_cos]
  let g (u : ℝ) : ℝ := cos u / 2 - cos (3 * u) / 6 - 1 / 3
  have p (x : ℝ) : HasDerivAt g (cos (2 * x) * sin x) x := by
    refine (((hasDerivAt_cos x).div_const 2).sub
      (((hasDerivAt_cos (3 * x)).comp x ((hasDerivAt_id x).const_mul 3)).div_const 6)
      |>.sub_const (1 / 3)).congr_deriv ?_
    · simp only [mul_one]
      rw [sin_three_mul, cos_two_mul]
      have := sin_sq_add_cos_sq x
      linear_combination (-2 * sin x) * this
  have J2 (s : ℝ) : I B₁ B₂ 1 2 2 s 1 3 = g s := by
    rw [l]
    have : (fun x : ℝ => (f B₁ B₂ 1 2 x * I B₁ B₂ 1 2 1 x) 1 3) = fun x => cos (2 * x) * sin x := by
      funext x
      rw [Matrix.mul_apply, Fin.sum_univ_four, J1 x]
      simp [f, B₁, B₂]
    rw [this, intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => p x)
      (by apply Continuous.intervalIntegrable; fun_prop)]
    simp [g]; norm_num
  let H (t : ℝ) : ℝ :=
    t / 4 + sin (2 * t) / 8 - (sin (4 * t) / 8 + sin (2 * t) / 4) / 6 - sin t / 3
  have q (x : ℝ) : HasDerivAt H (cos x * g x) x := by
    have d (k : ℝ) := (hasDerivAt_sin (k * x)).comp x ((hasDerivAt_id x).const_mul k)
    refine ((((hasDerivAt_id x).div_const 4).add ((d 2).div_const 8)).sub
      ((((d 4).div_const 8).add ((d 2).div_const 4)).div_const 6)
      |>.sub ((hasDerivAt_sin x).div_const 3)).congr_deriv ?_
    · simp only [mul_one, g]
      have h4 : cos (4 * x) = 2 * cos (2 * x) ^ 2 - 1 := by
        rw [show 4 * x = 2 * (2 * x) by ring, cos_two_mul]
      rw [h4, cos_three_mul, cos_two_mul]
      ring
  have J3 (t : ℝ) : I B₁ B₂ 1 2 3 t 0 3 = H t := by
    rw [l]
    have : (fun x : ℝ => (f B₁ B₂ 1 2 x * I B₁ B₂ 1 2 2 x) 0 3) = fun x => cos x * g x := by
      funext x
      rw [Matrix.mul_apply, Fin.sum_univ_four, J2 x]
      simp [f, B₁, B₂]
    rw [this, intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => q x)
      (by apply Continuous.intervalIntegrable; unfold g; fun_prop)]
    simp [H]
  have S03 (t : ℝ) : S B₁ B₂ 1 2 t 0 3 = H t := by
    simp only [S, Matrix.of_apply]
    rw [tsum_eq_single 2]
    · exact J3 t
    · intro n hn
      exact o (n + 1) t 0 3 (by simp; omega)
  have r : H (20 * π) = 5 * π := by
    norm_num [H, ← mul_assoc, show sin (20 * π) = 0 by norm_cast; exact sin_nat_mul_pi 20,
      show sin (40 * π) = 0 by norm_cast; exact sin_nat_mul_pi 40,
      show sin (80 * π) = 0 by norm_cast; exact sin_nat_mul_pi 80]; ring
  have w (A : Matrix (Fin 4) (Fin 4) ℝ) : |A 0 3| ≤ ‖A‖ := by
    have h := A.l2_opNorm_mulVec (EuclideanSpace.single 3 1)
    simp only [PiLp.norm_single, norm_one, mul_one] at h
    refine le_trans ?_ h
    have := PiLp.norm_apply_le ((EuclideanSpace.equiv (Fin 4) ℝ).symm
      (Matrix.mulVec A (EuclideanSpace.single (3 : Fin 4) (1 : ℝ)))) 0
    refine le_trans (le_of_eq ?_) this
    simp
  have y (A : Matrix (Fin 4) (Fin 4) ℝ) (v : Fin 4 → ℝ) (hv : ∀ i, |v i| ≤ 1)
      (hA : A.conjTranspose * A = Matrix.diagonal v) : ‖A‖ ≤ 1 := by
    have h := Matrix.l2_opNorm_conjTranspose_mul_self A
    rw [hA, Matrix.l2_opNorm_diagonal] at h
    have hv' : ‖v‖ ≤ 1 := (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun i => by
      simpa [Real.norm_eq_abs] using hv i
    have := norm_nonneg A
    nlinarith
  have z : ‖B₁‖ ≤ 1 := by
    refine y B₁ ![0, 1, 0, 1] (fun i => by fin_cases i <;> simp) ?_
    ext i j
    fin_cases i <;> fin_cases j <;> simp [B₁, Matrix.mul_apply, Fin.sum_univ_four]
  have B : ‖B₂‖ ≤ 1 := by
    refine y B₂ ![0, 0, 1, 0] (fun i => by fin_cases i <;> simp) ?_
    ext i j
    fin_cases i <;> fin_cases j <;> simp [B₂, Matrix.mul_apply, Fin.sum_univ_four]

  intro hmain
  have h := hmain 4 B₁ B₂ 1 2 one_pos two_pos (by norm_num) (20 * Real.pi)
    (by positivity)
  have hS : 5 * Real.pi ≤ ‖S B₁ B₂ 1 2 (20 * Real.pi)‖ := by
    simpa only [S03, r, abs_of_pos (show 0 < 5 * π by positivity)] using w (S B₁ B₂ 1 2 (20 * π))
  have hmax : max ‖B₁‖ ‖B₂‖ ≤ 1 := max_le z B
  have he : Real.exp (2 * max ‖B₁‖ ‖B₂‖ / min 1 2) ≤ Real.exp 1 ^ 2 := by
    rw [min_eq_left (by norm_num : (1 : ℝ) ≤ 2), div_one, ← Real.exp_nat_mul]
    exact Real.exp_le_exp.mpr (by push_cast; linarith)
  have e3 := Real.exp_one_lt_d9
  have e0 := Real.exp_pos 1
  have hpi := Real.pi_gt_three
  nlinarith
