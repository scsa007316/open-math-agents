import OMAStatements.S_oeis_a382518

/-!
Shortening of @marcusbuffett's disproof. The two legs of a 3–4–5 triangle
already occupy the bin required for its hypotenuse.
-/
open OMA.S_oeis_a382518

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a382518.main) := by
  rintro ⟨b, g, h, _⟩
  have a : admissible b 25 (b 25) := ((g 25 (by decide)).1 ⟨5, 0, by decide⟩).1
  have e : b 25 = 1 := (h 5 (by decide)).1
  rw [e] at a
  exact a.2 ⟨9, 16, by decide, by decide, by decide, (h 3 (by decide)).1,
    (h 4 (by decide)).1, 3, 0, 0, 4, by decide, by decide, by decide, by decide⟩
