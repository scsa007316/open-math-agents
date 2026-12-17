import OMAStatements.S_mo_382993
open Complex
open Finset

private lemma sum_sub_succ (f : ℕ → ℝ) (n : ℕ) :
    ∑ k ∈ range n, (f k - f (k + 1)) = f 0 - f n := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, ih]
    ring

private lemma sum_succ_sub (f : ℕ → ℝ) (n : ℕ) :
    ∑ k ∈ range n, (f (k + 1) - f k) = f n - f 0 := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, ih]
    ring

private lemma surfaceCurvature_eq_boundaryIntegral (A : OMA.S_mo_382993.U1Connection) (m n : ℕ) :
    OMA.S_mo_382993.surfaceCurvature A m n = OMA.S_mo_382993.boundaryIntegral A m n := by
  unfold OMA.S_mo_382993.surfaceCurvature OMA.S_mo_382993.boundaryIntegral OMA.S_mo_382993.curvature
  have hsplit :
      ∑ i ∈ range m, ∑ j ∈ range n,
        (A.ωx i j + A.ωy (i + 1) j - A.ωx i (j + 1) - A.ωy i j) =
      (∑ i ∈ range m, ∑ j ∈ range n, (A.ωx i j - A.ωx i (j + 1))) +
      (∑ i ∈ range m, ∑ j ∈ range n, (A.ωy (i + 1) j - A.ωy i j)) := by
    rw [← sum_add_distrib]
    refine sum_congr rfl fun i _ => ?_
    rw [← sum_add_distrib]
    refine sum_congr rfl fun j _ => ?_
    ring
  rw [hsplit]
  have hx :
      ∑ i ∈ range m, ∑ j ∈ range n, (A.ωx i j - A.ωx i (j + 1)) =
      (∑ i ∈ range m, A.ωx i 0) - (∑ i ∈ range m, A.ωx i n) := by
    have h1 : ∀ i, ∑ j ∈ range n, (A.ωx i j - A.ωx i (j + 1)) = A.ωx i 0 - A.ωx i n :=
      fun i => sum_sub_succ (fun j => A.ωx i j) n
    simp_rw [h1]
    rw [sum_sub_distrib]
  have hy :
      ∑ i ∈ range m, ∑ j ∈ range n, (A.ωy (i + 1) j - A.ωy i j) =
      (∑ j ∈ range n, A.ωy m j) - (∑ j ∈ range n, A.ωy 0 j) := by
    rw [sum_comm]
    have h2 : ∀ j, ∑ i ∈ range m, (A.ωy (i + 1) j - A.ωy i j) = A.ωy m j - A.ωy 0 j :=
      fun j => sum_succ_sub (fun i => A.ωy i j) m
    simp_rw [h2]
    rw [sum_sub_distrib]
  rw [hx, hy]
  ring

theorem OMA.solution : type_of% @OMA.S_mo_382993.main := by
  intro A m n
  constructor
  · unfold OMA.S_mo_382993.holonomy
    rw [surfaceCurvature_eq_boundaryIntegral A m n]
  · unfold OMA.S_mo_382993.holonomy
    rw [mul_comm]
    exact norm_exp_ofReal_mul_I (OMA.S_mo_382993.boundaryIntegral A m n)
