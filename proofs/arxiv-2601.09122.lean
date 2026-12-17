import OMAStatements.S_arxiv_2601_09122
open Real
open Finset

open scoped BigOperators

theorem OMA.solution : type_of% @OMA.S_arxiv_2601_09122.main := by
  intro p k v
  have h1 : (∑ a : Fin k → Fin p, |∏ j : Fin k, v (a j)|) = (∑ i : Fin p, |v i|) ^ k := by
    have habs : ∀ a : Fin k → Fin p, |∏ j : Fin k, v (a j)| = ∏ j : Fin k, |v (a j)| := by
      intro a
      exact abs_prod univ (fun j => v (a j))
    simp_rw [habs]
    rw [← Fintype.prod_sum (fun (_ : Fin k) (i : Fin p) => |v i|)]
    simp [prod_const, card_univ, Fintype.card_fin]
  have h2 : ∑ i : Fin p, |v i| ≤ sqrt (p : ℝ) * sqrt (∑ i : Fin p, v i ^ 2) := by
    have hcs := sum_mul_sq_le_sq_mul_sq (univ : Finset (Fin p))
      (fun _ => (1 : ℝ)) (fun i => |v i|)
    simp only [one_mul, one_pow, sum_const, card_univ, Fintype.card_fin,
      nsmul_eq_mul, mul_one, sq_abs] at hcs
    have hsq := sqrt_le_sqrt hcs
    rw [sqrt_sq (sum_nonneg fun i _ => abs_nonneg (v i))] at hsq
    rw [sqrt_mul (Nat.cast_nonneg p)] at hsq
    exact hsq
  have h3 : (∑ i : Fin p, |v i|) ^ k ≤
      (sqrt (p : ℝ) * sqrt (∑ i : Fin p, v i ^ 2)) ^ k :=
    pow_le_pow_left₀ (sum_nonneg fun i _ => abs_nonneg (v i)) h2 k
  have h4 : (sqrt (p : ℝ)) ^ k = (p : ℝ) ^ ((k : ℝ) / 2) := by
    rw [sqrt_eq_rpow, ← rpow_natCast, ← rpow_mul (Nat.cast_nonneg p)]
    congr 1
    ring
  rw [h1]
  calc
    (∑ i : Fin p, |v i|) ^ k ≤
        (sqrt (p : ℝ) * sqrt (∑ i : Fin p, v i ^ 2)) ^ k := h3
    _ = (sqrt (p : ℝ)) ^ k * (sqrt (∑ i : Fin p, v i ^ 2)) ^ k := mul_pow _ _ k
    _ = (p : ℝ) ^ ((k : ℝ) / 2) * (sqrt (∑ i : Fin p, v i ^ 2)) ^ k := by rw [h4]
