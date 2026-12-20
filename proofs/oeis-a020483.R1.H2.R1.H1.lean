import OMAReductions.R_oeis_a020483_R1_H2_R1

namespace OMA.Sol_oeis_a020483_R1_H2_R1_H1

theorem wt {n : ℕ} (p : ℕ) (h : p.Prime ∧ (p + 2 * n).Prime := by norm_num) : ∃ p : ℕ, p.Prime ∧ (p + 2 * n).Prime := ⟨p, h⟩

set_option maxRecDepth 100000 in
section
set_option maxHeartbeats 8000000 in
section
theorem C1000 : ∀ n : ℕ, 1000 ≤ n → n ≤ 1499 → ∃ p : ℕ, p.Prime ∧ (p + 2 * n).Prime := by
  intro n h1 h2
  interval_cases n
  exacts [wt 3, wt 37, wt 7, wt 5, wt 3, wt 7, wt 5, wt 3, wt 11, wt 11, wt 7, wt 5, wt 3, wt 3, wt 11, wt 23, wt 7, wt 5, wt 3, wt 31,
    wt 13, wt 11, wt 19, wt 7, wt 5, wt 3, wt 11, wt 29, wt 7, wt 5, wt 3, wt 7, wt 5, wt 3, wt 13, wt 11, wt 11, wt 7, wt 5, wt 3,
    wt 3, wt 5, wt 3, wt 3, wt 11, wt 23, wt 7, wt 5, wt 3, wt 13, wt 11, wt 11, wt 7, wt 5, wt 3, wt 3, wt 17, wt 17, wt 13, wt 11,
    wt 11, wt 7, wt 5, wt 3, wt 3, wt 7, wt 5, wt 3, wt 5, wt 3, wt 3, wt 11, wt 17, wt 7, wt 5, wt 3, wt 61, wt 7, wt 5, wt 3,
    wt 19, wt 17, wt 43, wt 13, wt 11, wt 37, wt 7, wt 5, wt 3, wt 29, wt 23, wt 31, wt 19, wt 17, wt 19, wt 13, wt 11, wt 13, wt 7, wt 5,
    wt 3, wt 5, wt 3, wt 7, wt 5, wt 3, wt 31, wt 7, wt 5, wt 3, wt 17, wt 17, wt 13, wt 11, wt 11, wt 7, wt 5, wt 3, wt 3, wt 5,
    wt 3, wt 31, wt 7, wt 5, wt 3, wt 17, wt 17, wt 13, wt 11, wt 11, wt 7, wt 5, wt 3, wt 3, wt 5, wt 3, wt 37, wt 7, wt 5, wt 3,
    wt 7, wt 5, wt 3, wt 7, wt 5, wt 3, wt 5, wt 3, wt 13, wt 11, wt 11, wt 7, wt 5, wt 3, wt 3, wt 23, wt 29, wt 19, wt 17, wt 23,
    wt 13, wt 11, wt 17, wt 7, wt 5, wt 3, wt 7, wt 5, wt 3, wt 3, wt 7, wt 5, wt 3, wt 5, wt 3, wt 7, wt 5, wt 3, wt 37, wt 13,
    wt 11, wt 19, wt 7, wt 5, wt 3, wt 7, wt 5, wt 3, wt 5, wt 3, wt 3, wt 7, wt 5, wt 3, wt 5, wt 3, wt 7, wt 5, wt 3, wt 13,
    wt 11, wt 71, wt 7, wt 5, wt 3, wt 7, wt 5, wt 3, wt 7, wt 5, wt 3, wt 19, wt 13, wt 11, wt 13, wt 7, wt 5, wt 3, wt 5, wt 3,
    wt 7, wt 5, wt 3, wt 13, wt 11, wt 17, wt 7, wt 5, wt 3, wt 19, wt 7, wt 5, wt 3, wt 7, wt 5, wt 3, wt 5, wt 3, wt 67, wt 43,
    wt 23, wt 61, wt 19, wt 17, wt 43, wt 13, wt 11, wt 37, wt 7, wt 5, wt 3, wt 19, wt 17, wt 37, wt 13, wt 11, wt 19, wt 7, wt 5, wt 3,
    wt 11, wt 17, wt 7, wt 5, wt 3, wt 13, wt 7, wt 5, wt 3, wt 5, wt 3, wt 7, wt 5, wt 3, wt 3, wt 7, wt 5, wt 3, wt 23, wt 59,
    wt 19, wt 17, wt 29, wt 13, wt 11, wt 23, wt 7, wt 5, wt 3, wt 13, wt 11, wt 11, wt 7, wt 5, wt 3, wt 3, wt 17, wt 23, wt 13, wt 11,
    wt 17, wt 7, wt 5, wt 3, wt 13, wt 7, wt 5, wt 3, wt 5, wt 3, wt 13, wt 11, wt 23, wt 7, wt 5, wt 3, wt 31, wt 13, wt 11, wt 19,
    wt 7, wt 5, wt 3, wt 11, wt 11, wt 7, wt 5, wt 3, wt 3, wt 5, wt 3, wt 31, wt 7, wt 5, wt 3, wt 7, wt 5, wt 3, wt 7, wt 5,
    wt 3, wt 5, wt 3, wt 3, wt 5, wt 3, wt 7, wt 5, wt 3, wt 13, wt 7, wt 5, wt 3, wt 5, wt 3, wt 3, wt 7, wt 5, wt 3, wt 11,
    wt 11, wt 7, wt 5, wt 3, wt 3, wt 11, wt 17, wt 7, wt 5, wt 3, wt 13, wt 7, wt 5, wt 3, wt 5, wt 3, wt 37, wt 13, wt 11, wt 19,
    wt 7, wt 5, wt 3, wt 11, wt 23, wt 7, wt 5, wt 3, wt 13, wt 11, wt 11, wt 7, wt 5, wt 3, wt 3, wt 7, wt 5, wt 3, wt 5, wt 3,
    wt 3, wt 17, wt 29, wt 13, wt 11, wt 23, wt 7, wt 5, wt 3, wt 19, wt 13, wt 11, wt 13, wt 7, wt 5, wt 3, wt 5, wt 3, wt 7, wt 5,
    wt 3, wt 19, wt 7, wt 5, wt 3, wt 7, wt 5, wt 3, wt 5, wt 3, wt 19, wt 17, wt 23, wt 13, wt 11, wt 17, wt 7, wt 5, wt 3, wt 19,
    wt 7, wt 5, wt 3, wt 11, wt 29, wt 7, wt 5, wt 3, wt 7, wt 5, wt 3, wt 7, wt 5, wt 3, wt 19, wt 7, wt 5, wt 3, wt 11, wt 53,
    wt 7, wt 5, wt 3, wt 13, wt 11, wt 23, wt 7, wt 5, wt 3, wt 19, wt 13, wt 11, wt 13, wt 7, wt 5, wt 3, wt 5, wt 3, wt 7, wt 5,
    wt 3, wt 7, wt 5, wt 3, wt 3, wt 29, wt 29, wt 37, wt 23, wt 23, wt 19, wt 17, wt 17, wt 13, wt 11, wt 11, wt 7, wt 5, wt 3, wt 3]
theorem C1500 : ∀ n : ℕ, 1500 ≤ n → n ≤ 1999 → ∃ p : ℕ, p.Prime ∧ (p + 2 * n).Prime := by
  intro n h1 h2
  interval_cases n
  exacts [wt 11, wt 17, wt 7, wt 5, wt 3, wt 13, wt 7, wt 5, wt 3, wt 5, wt 3, wt 19, wt 13, wt 11, wt 13, wt 7, wt 5, wt 3, wt 5, wt 3,
    wt 43, wt 7, wt 5, wt 3, wt 13, wt 11, wt 31, wt 7, wt 5, wt 3, wt 7, wt 5, wt 3, wt 13, wt 11, wt 13, wt 7, wt 5, wt 3, wt 5,
    wt 3, wt 7, wt 5, wt 3, wt 31, wt 19, wt 17, wt 43, wt 13, wt 11, wt 19, wt 7, wt 5, wt 3, wt 11, wt 11, wt 7, wt 5, wt 3, wt 3,
    wt 17, wt 41, wt 13, wt 11, wt 41, wt 7, wt 5, wt 3, wt 31, wt 29, wt 23, wt 61, wt 19, wt 17, wt 19, wt 13, wt 11, wt 13, wt 7, wt 5,
    wt 3, wt 5, wt 3, wt 3, wt 13, wt 11, wt 19, wt 7, wt 5, wt 3, wt 7, wt 5, wt 3, wt 5, wt 3, wt 13, wt 11, wt 23, wt 7, wt 5,
    wt 3, wt 7, wt 5, wt 3, wt 13, wt 7, wt 5, wt 3, wt 5, wt 3, wt 31, wt 7, wt 5, wt 3, wt 23, wt 23, wt 19, wt 17, wt 17, wt 13,
    wt 11, wt 11, wt 7, wt 5, wt 3, wt 3, wt 5, wt 3, wt 3, wt 13, wt 11, wt 37, wt 7, wt 5, wt 3, wt 29, wt 29, wt 73, wt 23, wt 23,
    wt 19, wt 17, wt 17, wt 13, wt 11, wt 11, wt 7, wt 5, wt 3, wt 3, wt 7, wt 5, wt 3, wt 7, wt 5, wt 3, wt 7, wt 5, wt 3, wt 5,
    wt 3, wt 7, wt 5, wt 3, wt 3, wt 13, wt 11, wt 13, wt 7, wt 5, wt 3, wt 5, wt 3, wt 13, wt 11, wt 11, wt 7, wt 5, wt 3, wt 3,
    wt 11, wt 11, wt 7, wt 5, wt 3, wt 3, wt 17, wt 17, wt 13, wt 11, wt 11, wt 7, wt 5, wt 3, wt 3, wt 17, wt 41, wt 13, wt 11, wt 59,
    wt 7, wt 5, wt 3, wt 7, wt 5, wt 3, wt 37, wt 19, wt 17, wt 31, wt 13, wt 11, wt 37, wt 7, wt 5, wt 3, wt 17, wt 23, wt 13, wt 11,
    wt 17, wt 7, wt 5, wt 3, wt 13, wt 7, wt 5, wt 3, wt 5, wt 3, wt 3, wt 5, wt 3, wt 3, wt 23, wt 29, wt 19, wt 17, wt 23, wt 13,
    wt 11, wt 17, wt 7, wt 5, wt 3, wt 37, wt 7, wt 5, wt 3, wt 13, wt 11, wt 31, wt 7, wt 5, wt 3, wt 7, wt 5, wt 3, wt 11, wt 11,
    wt 7, wt 5, wt 3, wt 3, wt 5, wt 3, wt 7, wt 5, wt 3, wt 3, wt 7, wt 5, wt 3, wt 11, wt 11, wt 7, wt 5, wt 3, wt 3, wt 13,
    wt 11, wt 19, wt 7, wt 5, wt 3, wt 11, wt 11, wt 7, wt 5, wt 3, wt 3, wt 11, wt 23, wt 7, wt 5, wt 3, wt 31, wt 13, wt 11, wt 19,
    wt 7, wt 5, wt 3, wt 7, wt 5, wt 3, wt 5, wt 3, wt 7, wt 5, wt 3, wt 37, wt 7, wt 5, wt 3, wt 7, wt 5, wt 3, wt 7, wt 5,
    wt 3, wt 17, wt 29, wt 13, wt 11, wt 23, wt 7, wt 5, wt 3, wt 13, wt 11, wt 11, wt 7, wt 5, wt 3, wt 3, wt 5, wt 3, wt 43, wt 13,
    wt 11, wt 19, wt 7, wt 5, wt 3, wt 7, wt 5, wt 3, wt 5, wt 3, wt 19, wt 7, wt 5, wt 3, wt 11, wt 17, wt 7, wt 5, wt 3, wt 43,
    wt 7, wt 5, wt 3, wt 7, wt 5, wt 3, wt 7, wt 5, wt 3, wt 23, wt 29, wt 19, wt 17, wt 23, wt 13, wt 11, wt 17, wt 7, wt 5, wt 3,
    wt 7, wt 5, wt 3, wt 3, wt 11, wt 23, wt 7, wt 5, wt 3, wt 19, wt 13, wt 11, wt 13, wt 7, wt 5, wt 3, wt 5, wt 3, wt 7, wt 5,
    wt 3, wt 19, wt 17, wt 17, wt 13, wt 11, wt 11, wt 7, wt 5, wt 3, wt 3, wt 11, wt 23, wt 7, wt 5, wt 3, wt 19, wt 13, wt 11, wt 13,
    wt 7, wt 5, wt 3, wt 5, wt 3, wt 3, wt 11, wt 23, wt 7, wt 5, wt 3, wt 19, wt 13, wt 11, wt 13, wt 7, wt 5, wt 3, wt 5, wt 3,
    wt 31, wt 7, wt 5, wt 3, wt 19, wt 17, wt 19, wt 13, wt 11, wt 13, wt 7, wt 5, wt 3, wt 5, wt 3, wt 7, wt 5, wt 3, wt 3, wt 5,
    wt 3, wt 7, wt 5, wt 3, wt 3, wt 13, wt 11, wt 13, wt 7, wt 5, wt 3, wt 5, wt 3, wt 43, wt 19, wt 17, wt 37, wt 13, wt 11, wt 31,
    wt 7, wt 5, wt 3, wt 23, wt 53, wt 19, wt 17, wt 29, wt 13, wt 11, wt 23, wt 7, wt 5, wt 3, wt 13, wt 11, wt 11, wt 7, wt 5, wt 3]
theorem C2000 : ∀ n : ℕ, 2000 ≤ n → n ≤ 2499 → ∃ p : ℕ, p.Prime ∧ (p + 2 * n).Prime := by
  intro n h1 h2
  interval_cases n
  exacts [wt 3, wt 5, wt 3, wt 7, wt 5, wt 3, wt 7, wt 5, wt 3, wt 3, wt 7, wt 5, wt 3, wt 23, wt 23, wt 19, wt 17, wt 17, wt 13, wt 11,
    wt 11, wt 7, wt 5, wt 3, wt 3, wt 7, wt 5, wt 3, wt 17, wt 41, wt 13, wt 11, wt 29, wt 7, wt 5, wt 3, wt 7, wt 5, wt 3, wt 13,
    wt 11, wt 11, wt 7, wt 5, wt 3, wt 3, wt 7, wt 5, wt 3, wt 13, wt 11, wt 31, wt 7, wt 5, wt 3, wt 17, wt 17, wt 13, wt 11, wt 11,
    wt 7, wt 5, wt 3, wt 3, wt 5, wt 3, wt 7, wt 5, wt 3, wt 19, wt 13, wt 11, wt 13, wt 7, wt 5, wt 3, wt 5, wt 3, wt 3, wt 19,
    wt 17, wt 67, wt 13, wt 11, wt 43, wt 7, wt 5, wt 3, wt 41, wt 23, wt 31, wt 19, wt 17, wt 31, wt 13, wt 11, wt 19, wt 7, wt 5, wt 3,
    wt 11, wt 17, wt 7, wt 5, wt 3, wt 7, wt 5, wt 3, wt 3, wt 11, wt 11, wt 7, wt 5, wt 3, wt 3, wt 11, wt 11, wt 7, wt 5, wt 3,
    wt 3, wt 11, wt 17, wt 7, wt 5, wt 3, wt 7, wt 5, wt 3, wt 3, wt 11, wt 11, wt 7, wt 5, wt 3, wt 3, wt 11, wt 23, wt 7, wt 5,
    wt 3, wt 7, wt 5, wt 3, wt 61, wt 7, wt 5, wt 3, wt 31, wt 29, wt 37, wt 37, wt 23, wt 31, wt 19, wt 17, wt 37, wt 13, wt 11, wt 19,
    wt 7, wt 5, wt 3, wt 11, wt 11, wt 7, wt 5, wt 3, wt 3, wt 11, wt 17, wt 7, wt 5, wt 3, wt 43, wt 7, wt 5, wt 3, wt 7, wt 5,
    wt 3, wt 11, wt 59, wt 7, wt 5, wt 3, wt 19, wt 17, wt 47, wt 13, wt 11, wt 41, wt 7, wt 5, wt 3, wt 7, wt 5, wt 3, wt 13, wt 11,
    wt 23, wt 7, wt 5, wt 3, wt 13, wt 11, wt 11, wt 7, wt 5, wt 3, wt 3, wt 19, wt 17, wt 31, wt 13, wt 11, wt 19, wt 7, wt 5, wt 3,
    wt 7, wt 5, wt 3, wt 5, wt 3, wt 7, wt 5, wt 3, wt 7, wt 5, wt 3, wt 19, wt 17, wt 17, wt 13, wt 11, wt 11, wt 7, wt 5, wt 3,
    wt 3, wt 11, wt 23, wt 7, wt 5, wt 3, wt 31, wt 13, wt 11, wt 19, wt 7, wt 5, wt 3, wt 7, wt 5, wt 3, wt 5, wt 3, wt 3, wt 5,
    wt 3, wt 61, wt 23, wt 23, wt 19, wt 17, wt 17, wt 13, wt 11, wt 11, wt 7, wt 5, wt 3, wt 3, wt 13, wt 11, wt 31, wt 7, wt 5, wt 3,
    wt 7, wt 5, wt 3, wt 17, wt 23, wt 13, wt 11, wt 17, wt 7, wt 5, wt 3, wt 61, wt 7, wt 5, wt 3, wt 7, wt 5, wt 3, wt 7, wt 5,
    wt 3, wt 19, wt 17, wt 31, wt 13, wt 11, wt 31, wt 7, wt 5, wt 3, wt 17, wt 17, wt 13, wt 11, wt 11, wt 7, wt 5, wt 3, wt 3, wt 5,
    wt 3, wt 7, wt 5, wt 3, wt 3, wt 7, wt 5, wt 3, wt 7, wt 5, wt 3, wt 11, wt 59, wt 7, wt 5, wt 3, wt 7, wt 5, wt 3, wt 13,
    wt 11, wt 41, wt 7, wt 5, wt 3, wt 13, wt 11, wt 29, wt 7, wt 5, wt 3, wt 19, wt 17, wt 17, wt 13, wt 11, wt 11, wt 7, wt 5, wt 3,
    wt 3, wt 7, wt 5, wt 3, wt 5, wt 3, wt 19, wt 17, wt 23, wt 13, wt 11, wt 17, wt 7, wt 5, wt 3, wt 37, wt 7, wt 5, wt 3, wt 29,
    wt 23, wt 31, wt 19, wt 17, wt 19, wt 13, wt 11, wt 13, wt 7, wt 5, wt 3, wt 5, wt 3, wt 3, wt 5, wt 3, wt 7, wt 5, wt 3, wt 3,
    wt 13, wt 11, wt 13, wt 7, wt 5, wt 3, wt 5, wt 3, wt 61, wt 13, wt 11, wt 67, wt 7, wt 5, wt 3, wt 31, wt 29, wt 37, wt 41, wt 23,
    wt 31, wt 19, wt 17, wt 31, wt 13, wt 11, wt 19, wt 7, wt 5, wt 3, wt 11, wt 41, wt 7, wt 5, wt 3, wt 7, wt 5, wt 3, wt 13, wt 11,
    wt 23, wt 7, wt 5, wt 3, wt 31, wt 13, wt 11, wt 37, wt 7, wt 5, wt 3, wt 7, wt 5, wt 3, wt 11, wt 23, wt 7, wt 5, wt 3, wt 13,
    wt 11, wt 11, wt 7, wt 5, wt 3, wt 3, wt 5, wt 3, wt 7, wt 5, wt 3, wt 31, wt 7, wt 5, wt 3, wt 7, wt 5, wt 3, wt 11, wt 11,
    wt 7, wt 5, wt 3, wt 3, wt 5, wt 3, wt 31, wt 13, wt 11, wt 31, wt 7, wt 5, wt 3, wt 7, wt 5, wt 3, wt 7, wt 5, wt 3, wt 5]
theorem C2500 : ∀ n : ℕ, 2500 ≤ n → n ≤ 2500 → ∃ p : ℕ, p.Prime ∧ (p + 2 * n).Prime := by
  intro n h1 h2
  interval_cases n
  · refine ⟨3, ?_, ?_⟩ <;> norm_num
end
end

end OMA.Sol_oeis_a020483_R1_H2_R1_H1

open OMA.Sol_oeis_a020483_R1_H2_R1_H1 in
theorem OMA.solution : OMA.R_oeis_a020483_R1_H2_R1.H1 := by
  intro n h1 h2
  by_cases c1000 : n ≤ 1499
  · exact C1000 n (by omega) c1000
  by_cases c1500 : n ≤ 1999
  · exact C1500 n (by omega) c1500
  by_cases c2000 : n ≤ 2499
  · exact C2000 n (by omega) c2000
  exact C2500 n (by omega) h2
