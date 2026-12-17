import OMAStatements.S_mo_312297
import Mathlib
open Fin
open EuclideanSpace

open OMA.S_mo_312297

theorem OMA.solution : type_of% @OMA.S_mo_312297.main := by
  let y : EuclideanSpace ℝ (Fin 2) := single 0 1
  let z : EuclideanSpace ℝ (Fin 2) := single 1 1
  have hsq : ∀ (j : Fin 2), (single j (1 : ℝ) : EuclideanSpace ℝ (Fin 2)) ∈ square := by
    intro j i
    rw [single_apply]
    split_ifs <;> simp
  refine ⟨0, fun i => by simp, y, hsq 0, z, hsq 1, ?_⟩
  rintro m ⟨h1, h2, h3⟩
  rw [dist_add_dist_eq_iff] at h1 h2
  obtain ⟨t, -, ht⟩ := h1
  obtain ⟨s, -, hs⟩ := h2
  have m1 : m 1 = 0 := by
    rw [← ht]; simp [AffineMap.lineMap_apply, y, single_apply]
  have m0 : m 0 = 0 := by
    rw [← hs]; simp [AffineMap.lineMap_apply, z, single_apply]
  have hm : m = 0 := by
    ext i; fin_cases i
    · simpa using m0
    · simpa using m1
  subst hm
  simp only [y, z, dist_eq, sum_univ_two, single_apply] at h3
  norm_num at h3
  have h2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  rw [← h3] at h2
  norm_num at h2
