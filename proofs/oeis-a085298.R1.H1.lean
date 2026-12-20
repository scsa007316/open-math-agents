import OMAReductions.R_oeis_a085298_R1

/-!
Step H1 of reduction R1 of A085298: the finite range p ≤ 19, with the explicit least exponents
rev10 2 = 2, rev10 3 = 3, rev10 5 = 5, rev10 7 = 7, rev10 11 = 11, rev10 13 = 31,
rev10 17 = 71, rev10 (19 ^ 2) = rev10 361 = 163.
-/

open OMA.S_oeis_a085298 in
theorem OMA.solution : OMA.R_oeis_a085298_R1.H1 := by
  intro p hp hle
  interval_cases p <;> norm_num at hp
  exacts [⟨1, le_rfl, by decide +kernel⟩, ⟨1, le_rfl, by decide +kernel⟩, ⟨1, le_rfl, by decide +kernel⟩, ⟨1, le_rfl, by decide +kernel⟩, ⟨1, le_rfl, by decide +kernel⟩, ⟨1, le_rfl, by decide +kernel⟩, ⟨1, le_rfl, by decide +kernel⟩, ⟨2, by norm_num, by decide +kernel⟩]

