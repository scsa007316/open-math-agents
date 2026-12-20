import OMAReductions.R_oeis_a356380_R1
import Mathlib

-- The seven positive values at most 7 occur on the LIRO diagonal.
-- Witnesses: d 0 = 1, d 7 = 2, d 1 = 3, d 4 = 4, d 2 = 5, d 3 = 6, d 8 = 7.

theorem OMA.solution : OMA.R_oeis_a356380_R1.H1 := by
  intro m hm h7
  interval_cases m
  exacts [⟨0, by decide⟩, ⟨7, by decide⟩, ⟨1, by decide⟩, ⟨4, by decide⟩, ⟨2, by decide⟩, ⟨3, by decide⟩, ⟨8, by decide⟩]
