import OMAReductions.R_oeis_a020483_R1_H2_R1

namespace OMA.Sol_oeis_a020483_R1_H2_R1_H2

theorem wt {n : ℕ} (p : ℕ) (h : p.Prime ∧ (p + 2 * n).Prime := by norm_num) : ∃ p : ℕ, p.Prime ∧ (p + 2 * n).Prime := ⟨p, h⟩

set_option maxRecDepth 100000 in
section
set_option maxHeartbeats 8000000 in
section
theorem C2501 : ∀ n : ℕ, 2501 ≤ n → n ≤ 3000 → ∃ p : ℕ, p.Prime ∧ (p + 2 * n).Prime := by
  intro n h1 h2
  interval_cases n
  exacts [wt 7, wt 5, wt 3, wt 3, wt 11, wt 11, wt 7, wt 5, wt 3, wt 3, wt 17, wt 53, wt 13, wt 11, wt 29, wt 7, wt 5, wt 3, wt 13, wt 11,
    wt 17, wt 7, wt 5, wt 3, wt 31, wt 7, wt 5, wt 3, wt 19, wt 17, wt 19, wt 13, wt 11, wt 13, wt 7, wt 5, wt 3, wt 5, wt 3, wt 7,
    wt 5, wt 3, wt 13, wt 11, wt 11, wt 7, wt 5, wt 3, wt 3, wt 7, wt 5, wt 3, wt 7, wt 5, wt 3, wt 7, wt 5, wt 3, wt 29, wt 47,
    wt 31, wt 23, wt 41, wt 19, wt 17, wt 47, wt 13, wt 11, wt 29, wt 7, wt 5, wt 3, wt 7, wt 5, wt 3, wt 19, wt 13, wt 11, wt 13, wt 7,
    wt 5, wt 3, wt 5, wt 3, wt 19, wt 7, wt 5, wt 3, wt 11, wt 17, wt 7, wt 5, wt 3, wt 43, wt 7, wt 5, wt 3, wt 13, wt 11, wt 31,
    wt 7, wt 5, wt 3, wt 19, wt 17, wt 19, wt 13, wt 11, wt 13, wt 7, wt 5, wt 3, wt 5, wt 3, wt 3, wt 5, wt 3, wt 37, wt 23, wt 41,
    wt 19, wt 17, wt 101, wt 13, wt 11, wt 29, wt 7, wt 5, wt 3, wt 13, wt 11, wt 17, wt 7, wt 5, wt 3, wt 7, wt 5, wt 3, wt 3, wt 17,
    wt 41, wt 13, wt 11, wt 59, wt 7, wt 5, wt 3, wt 7, wt 5, wt 3, wt 7, wt 5, wt 3, wt 43, wt 13, wt 11, wt 19, wt 7, wt 5, wt 3,
    wt 11, wt 23, wt 7, wt 5, wt 3, wt 19, wt 13, wt 11, wt 13, wt 7, wt 5, wt 3, wt 5, wt 3, wt 31, wt 29, wt 53, wt 31, wt 23, wt 47,
    wt 19, wt 17, wt 41, wt 13, wt 11, wt 41, wt 7, wt 5, wt 3, wt 7, wt 5, wt 3, wt 7, wt 5, wt 3, wt 7, wt 5, wt 3, wt 19, wt 7,
    wt 5, wt 3, wt 7, wt 5, wt 3, wt 5, wt 3, wt 3, wt 13, wt 11, wt 19, wt 7, wt 5, wt 3, wt 7, wt 5, wt 3, wt 5, wt 3, wt 3,
    wt 7, wt 5, wt 3, wt 23, wt 29, wt 19, wt 17, wt 23, wt 13, wt 11, wt 17, wt 7, wt 5, wt 3, wt 7, wt 5, wt 3, wt 3, wt 5, wt 3,
    wt 19, wt 17, wt 17, wt 13, wt 11, wt 11, wt 7, wt 5, wt 3, wt 3, wt 5, wt 3, wt 13, wt 11, wt 11, wt 7, wt 5, wt 3, wt 3, wt 7,
    wt 5, wt 3, wt 5, wt 3, wt 43, wt 31, wt 23, wt 37, wt 19, wt 17, wt 31, wt 13, wt 11, wt 43, wt 7, wt 5, wt 3, wt 7, wt 5, wt 3,
    wt 7, wt 5, wt 3, wt 5, wt 3, wt 19, wt 7, wt 5, wt 3, wt 11, wt 41, wt 7, wt 5, wt 3, wt 61, wt 31, wt 29, wt 43, wt 41, wt 23,
    wt 37, wt 19, wt 17, wt 31, wt 13, wt 11, wt 37, wt 7, wt 5, wt 3, wt 17, wt 17, wt 13, wt 11, wt 11, wt 7, wt 5, wt 3, wt 3, wt 7,
    wt 5, wt 3, wt 5, wt 3, wt 3, wt 5, wt 3, wt 3, wt 11, wt 23, wt 7, wt 5, wt 3, wt 43, wt 13, wt 11, wt 19, wt 7, wt 5, wt 3,
    wt 7, wt 5, wt 3, wt 5, wt 3, wt 19, wt 7, wt 5, wt 3, wt 11, wt 41, wt 7, wt 5, wt 3, wt 7, wt 5, wt 3, wt 67, wt 19, wt 17,
    wt 19, wt 13, wt 11, wt 13, wt 7, wt 5, wt 3, wt 5, wt 3, wt 3, wt 7, wt 5, wt 3, wt 31, wt 29, wt 31, wt 29, wt 23, wt 43, wt 19,
    wt 17, wt 19, wt 13, wt 11, wt 13, wt 7, wt 5, wt 3, wt 5, wt 3, wt 19, wt 7, wt 5, wt 3, wt 11, wt 29, wt 7, wt 5, wt 3, wt 7,
    wt 5, wt 3, wt 7, wt 5, wt 3, wt 31, wt 7, wt 5, wt 3, wt 7, wt 5, wt 3, wt 13, wt 11, wt 13, wt 7, wt 5, wt 3, wt 5, wt 3,
    wt 7, wt 5, wt 3, wt 3, wt 7, wt 5, wt 3, wt 5, wt 3, wt 7, wt 5, wt 3, wt 3, wt 11, wt 11, wt 7, wt 5, wt 3, wt 3, wt 17,
    wt 41, wt 13, wt 11, wt 149, wt 7, wt 5, wt 3, wt 7, wt 5, wt 3, wt 37, wt 19, wt 17, wt 19, wt 13, wt 11, wt 13, wt 7, wt 5, wt 3,
    wt 5, wt 3, wt 13, wt 11, wt 23, wt 7, wt 5, wt 3, wt 43, wt 13, wt 11, wt 37, wt 7, wt 5, wt 3, wt 29, wt 53, wt 31, wt 23, wt 47,
    wt 19, wt 17, wt 41, wt 13, wt 11, wt 71, wt 7, wt 5, wt 3, wt 7, wt 5, wt 3, wt 43, wt 19, wt 17, wt 19, wt 13, wt 11, wt 13, wt 7]
theorem C3001 : ∀ n : ℕ, 3001 ≤ n → n ≤ 3500 → ∃ p : ℕ, p.Prime ∧ (p + 2 * n).Prime := by
  intro n h1 h2
  interval_cases n
  exacts [wt 5, wt 3, wt 5, wt 3, wt 19, wt 17, wt 23, wt 13, wt 11, wt 17, wt 7, wt 5, wt 3, wt 19, wt 7, wt 5, wt 3, wt 7, wt 5, wt 3,
    wt 5, wt 3, wt 7, wt 5, wt 3, wt 37, wt 13, wt 11, wt 31, wt 7, wt 5, wt 3, wt 7, wt 5, wt 3, wt 7, wt 5, wt 3, wt 11, wt 11,
    wt 7, wt 5, wt 3, wt 3, wt 11, wt 29, wt 7, wt 5, wt 3, wt 13, wt 11, wt 17, wt 7, wt 5, wt 3, wt 19, wt 7, wt 5, wt 3, wt 11,
    wt 11, wt 7, wt 5, wt 3, wt 3, wt 11, wt 17, wt 7, wt 5, wt 3, wt 31, wt 7, wt 5, wt 3, wt 13, wt 11, wt 19, wt 7, wt 5, wt 3,
    wt 11, wt 47, wt 7, wt 5, wt 3, wt 31, wt 23, wt 23, wt 19, wt 17, wt 17, wt 13, wt 11, wt 11, wt 7, wt 5, wt 3, wt 3, wt 5, wt 3,
    wt 19, wt 7, wt 5, wt 3, wt 7, wt 5, wt 3, wt 5, wt 3, wt 37, wt 7, wt 5, wt 3, wt 19, wt 17, wt 31, wt 13, wt 11, wt 19, wt 7,
    wt 5, wt 3, wt 11, wt 23, wt 7, wt 5, wt 3, wt 7, wt 5, wt 3, wt 7, wt 5, wt 3, wt 3, wt 7, wt 5, wt 3, wt 11, wt 23, wt 7,
    wt 5, wt 3, wt 13, wt 11, wt 11, wt 7, wt 5, wt 3, wt 3, wt 11, wt 41, wt 7, wt 5, wt 3, wt 7, wt 5, wt 3, wt 7, wt 5, wt 3,
    wt 7, wt 5, wt 3, wt 31, wt 7, wt 5, wt 3, wt 7, wt 5, wt 3, wt 11, wt 17, wt 7, wt 5, wt 3, wt 7, wt 5, wt 3, wt 3, wt 7,
    wt 5, wt 3, wt 7, wt 5, wt 3, wt 7, wt 5, wt 3, wt 11, wt 17, wt 7, wt 5, wt 3, wt 61, wt 7, wt 5, wt 3, wt 31, wt 23, wt 73,
    wt 19, wt 17, wt 43, wt 13, wt 11, wt 37, wt 7, wt 5, wt 3, wt 7, wt 5, wt 3, wt 23, wt 23, wt 19, wt 17, wt 17, wt 13, wt 11, wt 11,
    wt 7, wt 5, wt 3, wt 3, wt 19, wt 17, wt 19, wt 13, wt 11, wt 13, wt 7, wt 5, wt 3, wt 5, wt 3, wt 19, wt 7, wt 5, wt 3, wt 11,
    wt 47, wt 7, wt 5, wt 3, wt 31, wt 29, wt 53, wt 67, wt 23, wt 29, wt 19, wt 17, wt 23, wt 13, wt 11, wt 17, wt 7, wt 5, wt 3, wt 31,
    wt 7, wt 5, wt 3, wt 19, wt 17, wt 19, wt 13, wt 11, wt 13, wt 7, wt 5, wt 3, wt 5, wt 3, wt 3, wt 11, wt 17, wt 7, wt 5, wt 3,
    wt 7, wt 5, wt 3, wt 3, wt 7, wt 5, wt 3, wt 5, wt 3, wt 19, wt 17, wt 23, wt 13, wt 11, wt 17, wt 7, wt 5, wt 3, wt 61, wt 7,
    wt 5, wt 3, wt 13, wt 11, wt 43, wt 7, wt 5, wt 3, wt 19, wt 17, wt 31, wt 13, wt 11, wt 31, wt 7, wt 5, wt 3, wt 17, wt 23, wt 13,
    wt 11, wt 17, wt 7, wt 5, wt 3, wt 7, wt 5, wt 3, wt 3, wt 13, wt 11, wt 37, wt 7, wt 5, wt 3, wt 7, wt 5, wt 3, wt 11, wt 11,
    wt 7, wt 5, wt 3, wt 3, wt 11, wt 11, wt 7, wt 5, wt 3, wt 3, wt 7, wt 5, wt 3, wt 11, wt 23, wt 7, wt 5, wt 3, wt 19, wt 13,
    wt 11, wt 13, wt 7, wt 5, wt 3, wt 5, wt 3, wt 43, wt 23, wt 23, wt 19, wt 17, wt 17, wt 13, wt 11, wt 11, wt 7, wt 5, wt 3, wt 3,
    wt 17, wt 17, wt 13, wt 11, wt 11, wt 7, wt 5, wt 3, wt 3, wt 11, wt 11, wt 7, wt 5, wt 3, wt 3, wt 11, wt 29, wt 7, wt 5, wt 3,
    wt 31, wt 19, wt 17, wt 19, wt 13, wt 11, wt 13, wt 7, wt 5, wt 3, wt 5, wt 3, wt 3, wt 5, wt 3, wt 31, wt 7, wt 5, wt 3, wt 17,
    wt 29, wt 13, wt 11, wt 23, wt 7, wt 5, wt 3, wt 7, wt 5, wt 3, wt 7, wt 5, wt 3, wt 3, wt 13, wt 11, wt 37, wt 7, wt 5, wt 3,
    wt 17, wt 23, wt 13, wt 11, wt 17, wt 7, wt 5, wt 3, wt 13, wt 7, wt 5, wt 3, wt 5, wt 3, wt 7, wt 5, wt 3, wt 31, wt 29, wt 29,
    wt 37, wt 23, wt 23, wt 19, wt 17, wt 17, wt 13, wt 11, wt 11, wt 7, wt 5, wt 3, wt 3, wt 11, wt 11, wt 7, wt 5, wt 3, wt 3, wt 7,
    wt 5, wt 3, wt 5, wt 3, wt 7, wt 5, wt 3, wt 7, wt 5, wt 3, wt 19, wt 7, wt 5, wt 3, wt 7, wt 5, wt 3, wt 5, wt 3, wt 13]
theorem C3501 : ∀ n : ℕ, 3501 ≤ n → n ≤ 4000 → ∃ p : ℕ, p.Prime ∧ (p + 2 * n).Prime := by
  intro n h1 h2
  interval_cases n
  exacts [wt 11, wt 23, wt 7, wt 5, wt 3, wt 7, wt 5, wt 3, wt 61, wt 7, wt 5, wt 3, wt 13, wt 11, wt 13, wt 7, wt 5, wt 3, wt 5, wt 3,
    wt 37, wt 13, wt 11, wt 31, wt 7, wt 5, wt 3, wt 13, wt 11, wt 19, wt 7, wt 5, wt 3, wt 11, wt 59, wt 7, wt 5, wt 3, wt 31, wt 23,
    wt 47, wt 19, wt 17, wt 41, wt 13, wt 11, wt 83, wt 7, wt 5, wt 3, wt 7, wt 5, wt 3, wt 13, wt 11, wt 17, wt 7, wt 5, wt 3, wt 7,
    wt 5, wt 3, wt 3, wt 23, wt 29, wt 19, wt 17, wt 23, wt 13, wt 11, wt 17, wt 7, wt 5, wt 3, wt 37, wt 7, wt 5, wt 3, wt 19, wt 17,
    wt 31, wt 13, wt 11, wt 19, wt 7, wt 5, wt 3, wt 11, wt 29, wt 7, wt 5, wt 3, wt 7, wt 5, wt 3, wt 19, wt 13, wt 11, wt 13, wt 7,
    wt 5, wt 3, wt 5, wt 3, wt 3, wt 7, wt 5, wt 3, wt 11, wt 17, wt 7, wt 5, wt 3, wt 19, wt 7, wt 5, wt 3, wt 7, wt 5, wt 3,
    wt 5, wt 3, wt 7, wt 5, wt 3, wt 31, wt 29, wt 41, wt 73, wt 23, wt 47, wt 19, wt 17, wt 29, wt 13, wt 11, wt 23, wt 7, wt 5, wt 3,
    wt 67, wt 13, wt 11, wt 19, wt 7, wt 5, wt 3, wt 11, wt 11, wt 7, wt 5, wt 3, wt 3, wt 13, wt 11, wt 19, wt 7, wt 5, wt 3, wt 11,
    wt 11, wt 7, wt 5, wt 3, wt 3, wt 17, wt 17, wt 13, wt 11, wt 11, wt 7, wt 5, wt 3, wt 3, wt 19, wt 17, wt 79, wt 13, wt 11, wt 73,
    wt 7, wt 5, wt 3, wt 43, wt 23, wt 61, wt 19, wt 17, wt 73, wt 13, wt 11, wt 67, wt 7, wt 5, wt 3, wt 19, wt 17, wt 37, wt 13, wt 11,
    wt 31, wt 7, wt 5, wt 3, wt 7, wt 5, wt 3, wt 17, wt 41, wt 13, wt 11, wt 53, wt 7, wt 5, wt 3, wt 19, wt 17, wt 23, wt 13, wt 11,
    wt 17, wt 7, wt 5, wt 3, wt 7, wt 5, wt 3, wt 3, wt 19, wt 17, wt 19, wt 13, wt 11, wt 13, wt 7, wt 5, wt 3, wt 5, wt 3, wt 7,
    wt 5, wt 3, wt 3, wt 11, wt 17, wt 7, wt 5, wt 3, wt 19, wt 7, wt 5, wt 3, wt 11, wt 29, wt 7, wt 5, wt 3, wt 7, wt 5, wt 3,
    wt 7, wt 5, wt 3, wt 13, wt 7, wt 5, wt 3, wt 5, wt 3, wt 7, wt 5, wt 3, wt 3, wt 11, wt 11, wt 7, wt 5, wt 3, wt 3, wt 13,
    wt 11, wt 13, wt 7, wt 5, wt 3, wt 5, wt 3, wt 7, wt 5, wt 3, wt 7, wt 5, wt 3, wt 3, wt 13, wt 11, wt 13, wt 7, wt 5, wt 3,
    wt 5, wt 3, wt 37, wt 13, wt 11, wt 31, wt 7, wt 5, wt 3, wt 19, wt 17, wt 19, wt 13, wt 11, wt 13, wt 7, wt 5, wt 3, wt 5, wt 3,
    wt 7, wt 5, wt 3, wt 43, wt 19, wt 17, wt 19, wt 13, wt 11, wt 13, wt 7, wt 5, wt 3, wt 5, wt 3, wt 19, wt 7, wt 5, wt 3, wt 7,
    wt 5, wt 3, wt 5, wt 3, wt 13, wt 7, wt 5, wt 3, wt 5, wt 3, wt 127, wt 13, wt 11, wt 19, wt 7, wt 5, wt 3, wt 7, wt 5, wt 3,
    wt 5, wt 3, wt 31, wt 13, wt 11, wt 61, wt 7, wt 5, wt 3, wt 13, wt 11, wt 13, wt 7, wt 5, wt 3, wt 5, wt 3, wt 3, wt 31, wt 29,
    wt 31, wt 29, wt 23, wt 61, wt 19, wt 17, wt 19, wt 13, wt 11, wt 13, wt 7, wt 5, wt 3, wt 5, wt 3, wt 31, wt 23, wt 71, wt 19, wt 17,
    wt 71, wt 13, wt 11, wt 59, wt 7, wt 5, wt 3, wt 7, wt 5, wt 3, wt 7, wt 5, wt 3, wt 13, wt 11, wt 41, wt 7, wt 5, wt 3, wt 13,
    wt 11, wt 23, wt 7, wt 5, wt 3, wt 31, wt 13, wt 11, wt 19, wt 7, wt 5, wt 3, wt 7, wt 5, wt 3, wt 5, wt 3, wt 3, wt 5, wt 3,
    wt 19, wt 17, wt 41, wt 13, wt 11, wt 41, wt 7, wt 5, wt 3, wt 7, wt 5, wt 3, wt 13, wt 11, wt 17, wt 7, wt 5, wt 3, wt 19, wt 7,
    wt 5, wt 3, wt 7, wt 5, wt 3, wt 5, wt 3, wt 13, wt 11, wt 11, wt 7, wt 5, wt 3, wt 3, wt 13, wt 11, wt 127, wt 7, wt 5, wt 3,
    wt 31, wt 29, wt 43, wt 41, wt 23, wt 37, wt 19, wt 17, wt 31, wt 13, wt 11, wt 97, wt 7, wt 5, wt 3, wt 17, wt 17, wt 13, wt 11, wt 11]
end
end

end OMA.Sol_oeis_a020483_R1_H2_R1_H2

open OMA.Sol_oeis_a020483_R1_H2_R1_H2 in
theorem OMA.solution : OMA.R_oeis_a020483_R1_H2_R1.H2 := by
  intro n h1 h2
  by_cases c2501 : n ≤ 3000
  · exact C2501 n (by omega) c2501
  by_cases c3001 : n ≤ 3500
  · exact C3001 n (by omega) c3001
  exact C3501 n (by omega) h2
