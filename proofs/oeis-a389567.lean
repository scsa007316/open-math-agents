import OMAStatements.S_oeis_a389567

open OMA.S_oeis_a389567

set_option maxRecDepth 65536 in
set_option maxHeartbeats 12000000 in
private theorem fifth_power : coefficient 5 1560 = 0 := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 5000000 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a389567.main) := by
  rintro ⟨observed, hcard, hmem⟩
  let witnesses : Finset ℤ := {0,1,2,3,4,5,6,8,10,14,15,26}
  have hsub : witnesses ⊆ observed := by
    intro x hx
    simp [witnesses] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    exacts [hmem 0 1 (by decide) (by decide +kernel),
      hmem 1 3 (by decide) (by decide +kernel),
      hmem 2 7 (by decide) (by decide +kernel),
      hmem 3 2 (by decide) (by decide +kernel),
      hmem 4 9 (by decide) (by decide +kernel),
      hmem 5 1560 (by decide) fifth_power,
      hmem 6 5 (by decide) (by decide +kernel),
      hmem 8 3 (by decide) (by decide +kernel),
      hmem 10 6 (by decide) (by decide +kernel),
      hmem 14 4 (by decide) (by decide +kernel),
      hmem 15 53 (by decide) (by decide +kernel),
      hmem 26 9 (by decide) (by decide +kernel)]
  have hw : witnesses.card = 12 := by decide
  have hle := Finset.card_le_card hsub
  omega
