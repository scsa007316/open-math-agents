import OMAReductions.R_SolitaryNumber_infinite_club_exists_R1
open Nat
open ArithmeticFunction


theorem OMA.solution : OMA.R_SolitaryNumber_infinite_club_exists_R1.H1 := by
  intro a b hb hinf
  obtain ⟨n, hn, hnEq⟩ := hinf.nonempty
  refine ⟨n, hn, hinf.mono ?_⟩
  intro m hm
  obtain ⟨hmPos, hmEq⟩ := hm
  refine ⟨hmPos, hn, eq_of_mul_eq_mul_right hb ?_⟩
  calc
    (sigma 1 m * n) * b =
        (sigma 1 m * b) * n := by ac_rfl
    _ = (a * m) * n := by rw [hmEq]
    _ = (a * n) * m := by ac_rfl
    _ = (sigma 1 n * b) * m := by rw [hnEq]
    _ = (sigma 1 n * m) * b := by ac_rfl
