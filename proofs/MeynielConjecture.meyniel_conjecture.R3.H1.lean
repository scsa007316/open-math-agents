import OMAReductions.R_MeynielConjecture_meyniel_conjecture_R3
import Mathlib
open Fintype (card)
open Real

theorem OMA.solution : OMA.R_MeynielConjecture_meyniel_conjecture_R3.H1 := by
  rintro ⟨C, hC⟩
  refine ⟨sqrt C + 1, by positivity, fun V _ G hG => ?_⟩
  have hb' : (MeynielConjecture.copNumber G : ℝ) ^ 2 ≤ (C : ℝ) * (card V : ℝ) := by
    exact_mod_cast hC V G hG
  have h1 : (MeynielConjecture.copNumber G : ℝ) ≤ sqrt ((C : ℝ) * (card V : ℝ)) :=
    le_sqrt_of_sq_le hb'
  rw [sqrt_mul (Nat.cast_nonneg _)] at h1
  have h2 : 0 ≤ sqrt (card V : ℝ) := sqrt_nonneg _
  nlinarith
