import OMAStatements.S_mo_364174
import Mathlib
open Real
open Finset

open OMA.S_mo_364174

theorem OMA.solution : type_of% @OMA.S_mo_364174.main := by
  classical
  intro n k p ⟨hp, hu⟩ hsep
  obtain ⟨m, -, hm⟩ := univ.exists_min_image (fun z : Fin (k + 3) × Fin (n + 3) => (p z.1 z.2) ^ 2) univ_nonempty
  let t := (p m.1 m.2) ^ 2 / 2
  have ht : 0 < t := half_pos (sq_pos_of_pos (hp ..))
  have htj (i j) : t < (p i j) ^ 2 := lt_of_lt_of_le (by linarith [show 2 * t = (p m.1 m.2) ^ 2 by dsimp [t]; ring]) (hm (i, j) (mem_univ _))
  let A (i) (j) := √((p i j) ^ 2 - t)
  have hA (i j) : (A i j) ^ 2 = (p i j) ^ 2 - t := sq_sqrt (by linarith [htj i j])
  let D := 1 - (n + 3 : ℕ) * t
  have hsum (i) : ∑ j, (A i j) ^ 2 = D := by simp [hA, sum_sub_distrib, hu, D]
  have hD : 0 < D := hsum 0 ▸ sum_pos (fun j _ => sq_pos_of_pos (sqrt_pos.2 (sub_pos.2 (htj 0 j)))) univ_nonempty
  have hD1 : D < 1 := by dsimp [D]; linarith [mul_pos (show (0 : ℝ) < (n + 3 : ℕ) by positivity) ht]
  have hr := sq_sqrt hD.le
  refine ⟨fun i j => A i j / √D, ⟨fun i j => div_pos (sqrt_pos.2 (sub_pos.2 (htj i j))) (sqrt_pos.2 hD),
      fun i => by simp [div_pow, hr, ← sum_div, hsum, div_self hD.ne']⟩,
    (lt_inf'_iff ..).2 fun z hz => ?_⟩
  have hle : sqDist (p z.1) (p z.2) ≤ ∑ j, (A z.1 j - A z.2 j) ^ 2 := sum_le_sum fun j _ => by
    have u0 := hp z.1 j; have v0 := hp z.2 j; have u2 := hA z.1 j; have v2 := hA z.2 j
    have hn : 0 ≤ p z.1 j * p z.2 j - t := by
      rcases le_total (p z.1 j) (p z.2 j) with h | h
      · nlinarith
      · nlinarith
    have hh : (A z.1 j * A z.2 j) ^ 2 ≤ (p z.1 j * p z.2 j - t) ^ 2 := by
      rw [mul_pow, u2, v2]; nlinarith [mul_nonneg ht.le (sq_nonneg (p z.1 j - p z.2 j))]
    nlinarith
  change separation p < sqDist _ _
  simp only [sqDist, ← sub_div, div_pow, hr, ← sum_div]
  exact (lt_div_iff₀ hD).2 ((mul_lt_of_lt_one_right hsep hD1).trans_le ((inf'_le _ hz).trans hle))
