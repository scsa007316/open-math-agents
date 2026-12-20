import OMAReductions.R_oeis_a214625_R1

namespace OMA.Sol_oeis_a214625_R1_H1

open OMA.S_oeis_a214625

theorem fd_eq (n : ℕ) : fdCount n =
    ∑ p ∈ n.primeFactorsList.toFinset, (Nat.digits 2 (n.primeFactorsList.count p)).sum := by
  unfold fdCount Nat.primeFactors
  simp_rw [Nat.primeFactorsList_count_eq]

def Ok (x : ℕ) : Prop := ∃ i : ℕ, fdCount (g^[i] x) = 1

theorem fd {n c : ℕ} (h : (∑ p ∈ n.primeFactorsList.toFinset, (Nat.digits 2 (n.primeFactorsList.count p)).sum) = c := by
    simp only [Nat.primeFactorsList_ofNat]; decide) : fdCount n = c := (fd_eq n).trans h

theorem base {x : ℕ} (h : fdCount x = 1 := by exact fd) : Ok x := ⟨0, h⟩

theorem step {x y : ℕ} (hy : Ok y) (c : ℕ) (hc : fdCount x = c := by exact fd) (h : x + c - 1 = y := by norm_num) :
    Ok x := by
  obtain ⟨i, hi⟩ := hy
  exact ⟨i + 1, by rw [Function.iterate_succ_apply, g, hc, h]; exact hi⟩


theorem E2 : Ok 2 := base
theorem E3 : Ok 3 := base
theorem E4 : Ok 4 := base
theorem E5 : Ok 5 := base
theorem E7 : Ok 7 := base
theorem E6 : Ok 6 := step E7 2
theorem E9 : Ok 9 := base
theorem E8 : Ok 8 := step E9 2
theorem E11 : Ok 11 := base
theorem E10 : Ok 10 := step E11 2
theorem E13 : Ok 13 := base
theorem E12 : Ok 12 := step E13 2
theorem E16 : Ok 16 := base
theorem E15 : Ok 15 := step E16 2
theorem E14 : Ok 14 := step E15 2
theorem E17 : Ok 17 := base
theorem E19 : Ok 19 := base
theorem E18 : Ok 18 := step E19 2
theorem E23 : Ok 23 := base
theorem E22 : Ok 22 := step E23 2
theorem E21 : Ok 21 := step E22 2
theorem E20 : Ok 20 := step E21 2
theorem E29 : Ok 29 := base
theorem E28 : Ok 28 := step E29 2
theorem E27 : Ok 27 := step E28 2
theorem E26 : Ok 26 := step E27 2
theorem E24 : Ok 24 := step E26 3
theorem E25 : Ok 25 := base
theorem E37 : Ok 37 := base
theorem E36 : Ok 36 := step E37 2
theorem E35 : Ok 35 := step E36 2
theorem E34 : Ok 34 := step E35 2
theorem E33 : Ok 33 := step E34 2
theorem E32 : Ok 32 := step E33 2
theorem E30 : Ok 30 := step E32 3
theorem E31 : Ok 31 := base
theorem E47 : Ok 47 := base
theorem E46 : Ok 46 := step E47 2
theorem E45 : Ok 45 := step E46 2
theorem E44 : Ok 44 := step E45 2
theorem E42 : Ok 42 := step E44 3
theorem E40 : Ok 40 := step E42 3
theorem E39 : Ok 39 := step E40 2
theorem E38 : Ok 38 := step E39 2
theorem E41 : Ok 41 := base
theorem E43 : Ok 43 := base
theorem E49 : Ok 49 := base
theorem E48 : Ok 48 := step E49 2
theorem E53 : Ok 53 := base
theorem E52 : Ok 52 := step E53 2
theorem E51 : Ok 51 := step E52 2
theorem E50 : Ok 50 := step E51 2
theorem E59 : Ok 59 := base
theorem E58 : Ok 58 := step E59 2
theorem E56 : Ok 56 := step E58 3
theorem E54 : Ok 54 := step E56 3
theorem E55 : Ok 55 := step E56 2
theorem E57 : Ok 57 := step E58 2
theorem E81 : Ok 81 := base
theorem E80 : Ok 80 := step E81 2
theorem E78 : Ok 78 := step E80 3
theorem E77 : Ok 77 := step E78 2
theorem E76 : Ok 76 := step E77 2
theorem E75 : Ok 75 := step E76 2
theorem E74 : Ok 74 := step E75 2
theorem E72 : Ok 72 := step E74 3
theorem E70 : Ok 70 := step E72 3
theorem E69 : Ok 69 := step E70 2
theorem E68 : Ok 68 := step E69 2
theorem E66 : Ok 66 := step E68 3
theorem E65 : Ok 65 := step E66 2
theorem E64 : Ok 64 := step E65 2
theorem E63 : Ok 63 := step E64 2
theorem E62 : Ok 62 := step E63 2
theorem E60 : Ok 60 := step E62 3
theorem E61 : Ok 61 := base
theorem E67 : Ok 67 := base
theorem E71 : Ok 71 := base
theorem E73 : Ok 73 := base
theorem E79 : Ok 79 := base
theorem E83 : Ok 83 := base
theorem E82 : Ok 82 := step E83 2
theorem E101 : Ok 101 := base
theorem E100 : Ok 100 := step E101 2
theorem E99 : Ok 99 := step E100 2
theorem E98 : Ok 98 := step E99 2
theorem E96 : Ok 96 := step E98 3
theorem E95 : Ok 95 := step E96 2
theorem E94 : Ok 94 := step E95 2
theorem E93 : Ok 93 := step E94 2
theorem E92 : Ok 92 := step E93 2
theorem E90 : Ok 90 := step E92 3
theorem E88 : Ok 88 := step E90 3
theorem E87 : Ok 87 := step E88 2
theorem E86 : Ok 86 := step E87 2
theorem E84 : Ok 84 := step E86 3
theorem E85 : Ok 85 := step E86 2
theorem E89 : Ok 89 := base
theorem E91 : Ok 91 := step E92 2
theorem E97 : Ok 97 := base

end OMA.Sol_oeis_a214625_R1_H1

open OMA.Sol_oeis_a214625_R1_H1 in
set_option maxHeartbeats 4000000 in
theorem OMA.solution : OMA.R_oeis_a214625_R1.H1 := by
  intro n h1 h2
  interval_cases n
  exacts [E2, E3, E4, E5, E6, E7, E8, E9, E10, E11, E12, E13, E14, E15, E16, E17, E18, E19, E20, E21, E22, E23, E24, E25, E26, E27, E28, E29, E30, E31, E32, E33, E34, E35, E36, E37, E38, E39, E40, E41, E42, E43, E44, E45, E46, E47, E48, E49, E50, E51, E52, E53, E54, E55, E56, E57, E58, E59, E60, E61, E62, E63, E64, E65, E66, E67, E68, E69, E70, E71, E72, E73, E74, E75, E76, E77, E78, E79, E80, E81, E82, E83, E84, E85, E86, E87, E88, E89, E90, E91, E92, E93, E94, E95, E96, E97, E98, E99, E100]
