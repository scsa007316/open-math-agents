import OMAReductions.R_oeis_a249061_R1_H2_R1

namespace OMA.Sol_oeis_a249061_R1_H2_R1_H2

theorem wt {n : ℕ} (k : ℕ) (h : 0 < k ∧ (n + k * (k + 1) / 2).Prime := by norm_num) : ∃ k : ℕ, 0 < k ∧ (n + k * (k + 1) / 2).Prime := ⟨k, h⟩

set_option maxRecDepth 100000 in
section
set_option maxHeartbeats 8000000 in
section
theorem C3501 : ∀ n : ℕ, 3501 ≤ n → n ≤ 4000 → ∃ k : ℕ, 0 < k ∧ (n + k * (k + 1) / 2).Prime := by
  intro n h1 h2
  interval_cases n
  exacts [wt 4, wt 5, wt 8, wt 10, wt 3, wt 6, wt 4, wt 2, wt 20, wt 1, wt 3, wt 5, wt 7, wt 2, wt 11, wt 1, wt 4, wt 5, wt 4, wt 6,
    wt 3, wt 13, wt 3, wt 2, wt 28, wt 1, wt 3, wt 1, wt 4, wt 2, wt 4, wt 1, wt 3, wt 34, wt 3, wt 2, wt 4, wt 1, wt 12, wt 1,
    wt 3, wt 5, wt 7, wt 2, wt 8, wt 1, wt 4, wt 9, wt 4, wt 6, wt 3, wt 10, wt 3, wt 2, wt 7, wt 1, wt 8, wt 1, wt 12, wt 6,
    wt 4, wt 6, wt 24, wt 25, wt 3, wt 5, wt 43, wt 2, wt 20, wt 1, wt 4, wt 6, wt 4, wt 17, wt 3, wt 10, wt 3, wt 2, wt 7, wt 1,
    wt 8, wt 1, wt 4, wt 29, wt 7, wt 6, wt 3, wt 10, wt 7, wt 2, wt 16, wt 1, wt 11, wt 22, wt 7, wt 6, wt 4, wt 5, wt 12, wt 13,
    wt 3, wt 5, wt 4, wt 2, wt 11, wt 1, wt 3, wt 5, wt 7, wt 2, wt 3, wt 1, wt 4, wt 2, wt 7, wt 1, wt 3, wt 10, wt 12, wt 2,
    wt 4, wt 1, wt 8, wt 22, wt 3, wt 9, wt 4, wt 2, wt 24, wt 1, wt 3, wt 9, wt 4, wt 2, wt 8, wt 1, wt 3, wt 6, wt 55, wt 2,
    wt 8, wt 1, wt 7, wt 5, wt 7, wt 9, wt 15, wt 13, wt 4, wt 6, wt 28, wt 6, wt 3, wt 10, wt 8, wt 2, wt 16, wt 1, wt 15, wt 37,
    wt 4, wt 5, wt 4, wt 9, wt 3, wt 22, wt 3, wt 2, wt 7, wt 1, wt 3, wt 1, wt 7, wt 2, wt 43, wt 1, wt 15, wt 10, wt 20, wt 6,
    wt 4, wt 5, wt 8, wt 10, wt 3, wt 5, wt 4, wt 2, wt 12, wt 1, wt 3, wt 14, wt 28, wt 2, wt 3, wt 1, wt 8, wt 2, wt 4, wt 1,
    wt 11, wt 13, wt 3, wt 5, wt 7, wt 2, wt 20, wt 1, wt 4, wt 17, wt 7, wt 5, wt 3, wt 10, wt 12, wt 2, wt 4, wt 1, wt 12, wt 37,
    wt 3, wt 9, wt 4, wt 2, wt 8, wt 1, wt 3, wt 14, wt 4, wt 2, wt 8, wt 1, wt 3, wt 9, wt 31, wt 2, wt 11, wt 1, wt 7, wt 6,
    wt 7, wt 10, wt 8, wt 34, wt 12, wt 5, wt 28, wt 6, wt 24, wt 22, wt 4, wt 5, wt 16, wt 5, wt 3, wt 13, wt 4, wt 2, wt 4, wt 1,
    wt 3, wt 13, wt 3, wt 2, wt 7, wt 1, wt 8, wt 1, wt 4, wt 17, wt 16, wt 6, wt 3, wt 22, wt 7, wt 2, wt 19, wt 1, wt 20, wt 37,
    wt 11, wt 5, wt 4, wt 14, wt 8, wt 13, wt 3, wt 5, wt 52, wt 2, wt 3, wt 1, wt 4, wt 2, wt 7, wt 1, wt 3, wt 10, wt 12, wt 2,
    wt 31, wt 1, wt 12, wt 22, wt 7, wt 5, wt 16, wt 5, wt 15, wt 37, wt 4, wt 6, wt 4, wt 14, wt 3, wt 13, wt 3, wt 2, wt 7, wt 1,
    wt 32, wt 1, wt 4, wt 14, wt 7, wt 6, wt 3, wt 13, wt 12, wt 2, wt 16, wt 1, wt 12, wt 10, wt 7, wt 5, wt 4, wt 5, wt 12, wt 13,
    wt 3, wt 6, wt 4, wt 2, wt 3, wt 1, wt 3, wt 2, wt 7, wt 1, wt 11, wt 1, wt 4, wt 17, wt 28, wt 6, wt 3, wt 22, wt 19, wt 2,
    wt 7, wt 1, wt 11, wt 10, wt 11, wt 5, wt 4, wt 6, wt 12, wt 46, wt 3, wt 9, wt 55, wt 2, wt 3, wt 1, wt 11, wt 2, wt 4, wt 1,
    wt 8, wt 49, wt 3, wt 9, wt 16, wt 2, wt 8, wt 1, wt 7, wt 6, wt 7, wt 5, wt 8, wt 25, wt 7, wt 5, wt 4, wt 6, wt 15, wt 22,
    wt 3, wt 5, wt 7, wt 2, wt 3, wt 1, wt 4, wt 2, wt 4, wt 1, wt 3, wt 10, wt 3, wt 2, wt 7, wt 1, wt 3, wt 1, wt 4, wt 2,
    wt 4, wt 1, wt 3, wt 22, wt 3, wt 2, wt 31, wt 1, wt 12, wt 1, wt 8, wt 5, wt 4, wt 10, wt 11, wt 13, wt 3, wt 17, wt 7, wt 2,
    wt 3, wt 1, wt 12, wt 2, wt 31, wt 1, wt 11, wt 10, wt 12, wt 38, wt 28, wt 5, wt 8, wt 34, wt 11, wt 9, wt 4, wt 9, wt 15, wt 13,
    wt 3, wt 9, wt 16, wt 2, wt 8, wt 1, wt 8, wt 6, wt 19, wt 21, wt 8, wt 10, wt 7, wt 5, wt 7, wt 9, wt 8, wt 22, wt 4, wt 6,
    wt 40, wt 6, wt 3, wt 49, wt 7, wt 2, wt 19, wt 1, wt 24, wt 22, wt 4, wt 5, wt 4, wt 10, wt 3, wt 10, wt 3, wt 2, wt 7, wt 1]
theorem C4001 : ∀ n : ℕ, 4001 ≤ n → n ≤ 4500 → ∃ k : ℕ, 0 < k ∧ (n + k * (k + 1) / 2).Prime := by
  intro n h1 h2
  interval_cases n
  exacts [wt 3, wt 1, wt 4, wt 2, wt 43, wt 1, wt 3, wt 13, wt 4, wt 2, wt 4, wt 1, wt 3, wt 25, wt 3, wt 2, wt 4, wt 1, wt 15, wt 1,
    wt 3, wt 14, wt 7, wt 2, wt 11, wt 1, wt 11, wt 6, wt 7, wt 6, wt 20, wt 25, wt 11, wt 5, wt 28, wt 5, wt 8, wt 10, wt 4, wt 18,
    wt 4, wt 5, wt 3, wt 10, wt 3, wt 2, wt 4, wt 1, wt 12, wt 1, wt 3, wt 6, wt 19, wt 2, wt 8, wt 1, wt 8, wt 5, wt 52, wt 18,
    wt 11, wt 13, wt 4, wt 5, wt 7, wt 9, wt 3, wt 13, wt 4, wt 2, wt 7, wt 1, wt 3, wt 10, wt 8, wt 2, wt 28, wt 1, wt 12, wt 37,
    wt 4, wt 9, wt 4, wt 5, wt 3, wt 13, wt 3, wt 2, wt 4, wt 1, wt 8, wt 1, wt 3, wt 9, wt 16, wt 2, wt 8, wt 1, wt 7, wt 17,
    wt 4, wt 10, wt 8, wt 10, wt 3, wt 6, wt 16, wt 2, wt 15, wt 1, wt 7, wt 5, wt 28, wt 5, wt 23, wt 25, wt 4, wt 5, wt 4, wt 13,
    wt 3, wt 10, wt 3, wt 2, wt 7, wt 1, wt 3, wt 1, wt 4, wt 2, wt 7, wt 1, wt 3, wt 34, wt 11, wt 2, wt 16, wt 1, wt 12, wt 13,
    wt 8, wt 5, wt 4, wt 5, wt 11, wt 10, wt 3, wt 14, wt 4, wt 2, wt 3, wt 1, wt 3, wt 2, wt 28, wt 1, wt 24, wt 1, wt 19, wt 21,
    wt 16, wt 5, wt 11, wt 10, wt 8, wt 9, wt 4, wt 13, wt 15, wt 13, wt 3, wt 9, wt 7, wt 2, wt 8, wt 1, wt 11, wt 14, wt 40, wt 6,
    wt 8, wt 13, wt 7, wt 9, wt 28, wt 5, wt 11, wt 10, wt 7, wt 6, wt 4, wt 13, wt 8, wt 22, wt 3, wt 5, wt 28, wt 2, wt 20, wt 1,
    wt 4, wt 5, wt 7, wt 5, wt 3, wt 10, wt 4, wt 2, wt 4, wt 1, wt 3, wt 49, wt 3, wt 2, wt 7, wt 1, wt 8, wt 1, wt 4, wt 6,
    wt 4, wt 6, wt 3, wt 25, wt 3, wt 2, wt 16, wt 1, wt 15, wt 1, wt 4, wt 6, wt 4, wt 10, wt 3, wt 13, wt 3, wt 2, wt 40, wt 1,
    wt 20, wt 1, wt 4, wt 5, wt 7, wt 5, wt 3, wt 13, wt 4, wt 2, wt 4, wt 1, wt 3, wt 22, wt 3, wt 2, wt 19, wt 1, wt 12, wt 1,
    wt 4, wt 6, wt 4, wt 22, wt 3, wt 13, wt 3, wt 2, wt 7, wt 1, wt 11, wt 1, wt 4, wt 5, wt 52, wt 6, wt 3, wt 25, wt 4, wt 2,
    wt 40, wt 1, wt 3, wt 10, wt 12, wt 2, wt 4, wt 1, wt 15, wt 37, wt 3, wt 9, wt 19, wt 2, wt 12, wt 1, wt 11, wt 17, wt 7, wt 13,
    wt 8, wt 10, wt 8, wt 9, wt 16, wt 6, wt 11, wt 10, wt 7, wt 17, wt 7, wt 5, wt 8, wt 22, wt 16, wt 6, wt 4, wt 6, wt 12, wt 37,
    wt 3, wt 5, wt 19, wt 2, wt 11, wt 1, wt 4, wt 6, wt 4, wt 13, wt 3, wt 13, wt 3, wt 2, wt 7, wt 1, wt 8, wt 1, wt 4, wt 17,
    wt 55, wt 5, wt 3, wt 22, wt 7, wt 2, wt 4, wt 1, wt 24, wt 13, wt 3, wt 6, wt 4, wt 2, wt 8, wt 1, wt 3, wt 5, wt 19, wt 2,
    wt 8, wt 1, wt 4, wt 9, wt 31, wt 10, wt 3, wt 10, wt 7, wt 2, wt 16, wt 1, wt 8, wt 34, wt 11, wt 5, wt 16, wt 9, wt 12, wt 58,
    wt 4, wt 5, wt 16, wt 22, wt 3, wt 10, wt 4, wt 2, wt 40, wt 1, wt 3, wt 10, wt 7, wt 2, wt 7, wt 1, wt 11, wt 22, wt 4, wt 6,
    wt 19, wt 6, wt 3, wt 22, wt 8, wt 2, wt 19, wt 1, wt 27, wt 22, wt 4, wt 9, wt 4, wt 14, wt 3, wt 13, wt 3, wt 2, wt 7, wt 1,
    wt 8, wt 1, wt 7, wt 30, wt 16, wt 5, wt 8, wt 10, wt 7, wt 6, wt 4, wt 5, wt 20, wt 25, wt 3, wt 5, wt 4, wt 2, wt 12, wt 1,
    wt 3, wt 5, wt 52, wt 2, wt 3, wt 1, wt 4, wt 2, wt 19, wt 1, wt 3, wt 10, wt 4, wt 2, wt 7, wt 1, wt 3, wt 10, wt 19, wt 2,
    wt 16, wt 1, wt 15, wt 10, wt 7, wt 5, wt 16, wt 5, wt 12, wt 13, wt 4, wt 6, wt 4, wt 9, wt 3, wt 13, wt 3, wt 2, wt 7, wt 1,
    wt 8, wt 1, wt 4, wt 17, wt 7, wt 6, wt 3, wt 25, wt 7, wt 2, wt 7, wt 1, wt 20, wt 10, wt 7, wt 6, wt 4, wt 5, wt 24, wt 13]
theorem C4501 : ∀ n : ℕ, 4501 ≤ n → n ≤ 5000 → ∃ k : ℕ, 0 < k ∧ (n + k * (k + 1) / 2).Prime := by
  intro n h1 h2
  interval_cases n
  exacts [wt 3, wt 5, wt 4, wt 2, wt 12, wt 1, wt 3, wt 5, wt 4, wt 2, wt 3, wt 1, wt 3, wt 2, wt 16, wt 1, wt 3, wt 1, wt 7, wt 2,
    wt 7, wt 1, wt 15, wt 34, wt 8, wt 6, wt 16, wt 6, wt 15, wt 13, wt 8, wt 5, wt 7, wt 5, wt 48, wt 10, wt 4, wt 9, wt 4, wt 6,
    wt 3, wt 10, wt 3, wt 2, wt 28, wt 1, wt 8, wt 1, wt 20, wt 17, wt 4, wt 5, wt 15, wt 49, wt 3, wt 21, wt 4, wt 2, wt 12, wt 1,
    wt 3, wt 6, wt 7, wt 2, wt 12, wt 1, wt 8, wt 5, wt 7, wt 6, wt 11, wt 13, wt 4, wt 14, wt 7, wt 5, wt 3, wt 22, wt 12, wt 2,
    wt 4, wt 1, wt 11, wt 10, wt 3, wt 14, wt 4, wt 2, wt 20, wt 1, wt 3, wt 9, wt 4, wt 2, wt 12, wt 1, wt 3, wt 9, wt 19, wt 2,
    wt 8, wt 1, wt 8, wt 9, wt 28, wt 5, wt 8, wt 10, wt 7, wt 33, wt 4, wt 9, wt 8, wt 34, wt 3, wt 6, wt 28, wt 2, wt 24, wt 1,
    wt 7, wt 5, wt 7, wt 5, wt 11, wt 25, wt 4, wt 5, wt 4, wt 6, wt 3, wt 13, wt 3, wt 2, wt 7, wt 1, wt 3, wt 1, wt 4, wt 2,
    wt 4, wt 1, wt 3, wt 25, wt 3, wt 2, wt 4, wt 1, wt 35, wt 1, wt 3, wt 6, wt 4, wt 2, wt 8, wt 1, wt 3, wt 5, wt 40, wt 2,
    wt 20, wt 1, wt 4, wt 5, wt 16, wt 10, wt 3, wt 10, wt 4, wt 2, wt 19, wt 1, wt 3, wt 10, wt 7, wt 2, wt 16, wt 1, wt 15, wt 22,
    wt 4, wt 6, wt 31, wt 9, wt 3, wt 25, wt 8, wt 2, wt 52, wt 1, wt 23, wt 13, wt 4, wt 14, wt 7, wt 10, wt 3, wt 13, wt 19, wt 2,
    wt 7, wt 1, wt 24, wt 10, wt 7, wt 5, wt 28, wt 5, wt 12, wt 13, wt 4, wt 6, wt 4, wt 5, wt 3, wt 22, wt 3, wt 2, wt 4, wt 1,
    wt 11, wt 1, wt 3, wt 17, wt 16, wt 2, wt 3, wt 1, wt 19, wt 2, wt 7, wt 1, wt 11, wt 10, wt 11, wt 5, wt 31, wt 6, wt 12, wt 13,
    wt 4, wt 9, wt 19, wt 5, wt 3, wt 10, wt 8, wt 2, wt 4, wt 1, wt 8, wt 25, wt 3, wt 9, wt 7, wt 2, wt 8, wt 1, wt 7, wt 18,
    wt 7, wt 6, wt 8, wt 82, wt 7, wt 6, wt 16, wt 5, wt 15, wt 13, wt 7, wt 5, wt 4, wt 5, wt 23, wt 10, wt 3, wt 5, wt 4, wt 2,
    wt 3, wt 1, wt 3, wt 2, wt 7, wt 1, wt 3, wt 1, wt 4, wt 2, wt 4, wt 1, wt 3, wt 25, wt 3, wt 2, wt 16, wt 1, wt 12, wt 1,
    wt 16, wt 5, wt 4, wt 14, wt 11, wt 10, wt 3, wt 21, wt 19, wt 2, wt 3, wt 1, wt 15, wt 2, wt 16, wt 1, wt 15, wt 13, wt 19, wt 17,
    wt 4, wt 10, wt 11, wt 22, wt 3, wt 9, wt 28, wt 2, wt 20, wt 1, wt 12, wt 9, wt 7, wt 10, wt 8, wt 34, wt 11, wt 14, wt 40, wt 6,
    wt 8, wt 13, wt 7, wt 9, wt 43, wt 5, wt 15, wt 10, wt 7, wt 6, wt 4, wt 13, wt 8, wt 10, wt 3, wt 5, wt 16, wt 2, wt 12, wt 1,
    wt 4, wt 5, wt 16, wt 9, wt 3, wt 13, wt 4, wt 2, wt 19, wt 1, wt 3, wt 25, wt 8, wt 2, wt 7, wt 1, wt 11, wt 10, wt 4, wt 18,
    wt 7, wt 6, wt 3, wt 25, wt 11, wt 2, wt 16, wt 1, wt 12, wt 61, wt 7, wt 9, wt 4, wt 5, wt 8, wt 10, wt 3, wt 6, wt 4, wt 2,
    wt 8, wt 1, wt 3, wt 5, wt 7, wt 2, wt 8, wt 1, wt 4, wt 6, wt 19, wt 6, wt 3, wt 10, wt 7, wt 2, wt 19, wt 1, wt 15, wt 13,
    wt 4, wt 5, wt 4, wt 9, wt 3, wt 22, wt 3, wt 2, wt 7, wt 1, wt 3, wt 1, wt 4, wt 2, wt 31, wt 1, wt 3, wt 10, wt 7, wt 2,
    wt 4, wt 1, wt 11, wt 10, wt 3, wt 6, wt 4, wt 2, wt 32, wt 1, wt 3, wt 5, wt 31, wt 2, wt 11, wt 1, wt 4, wt 5, wt 4, wt 13,
    wt 3, wt 34, wt 3, wt 2, wt 7, wt 1, wt 3, wt 1, wt 20, wt 2, wt 7, wt 1, wt 8, wt 22, wt 7, wt 9, wt 4, wt 5, wt 15, wt 22,
    wt 3, wt 6, wt 4, wt 2, wt 8, wt 1, wt 3, wt 5, wt 4, wt 2, wt 32, wt 1, wt 3, wt 5, wt 7, wt 2, wt 3, wt 1, wt 4, wt 2]
theorem C5001 : ∀ n : ℕ, 5001 ≤ n → n ≤ 5500 → ∃ k : ℕ, 0 < k ∧ (n + k * (k + 1) / 2).Prime := by
  intro n h1 h2
  interval_cases n
  exacts [wt 4, wt 1, wt 3, wt 10, wt 3, wt 2, wt 19, wt 1, wt 12, wt 1, wt 4, wt 30, wt 4, wt 9, wt 3, wt 13, wt 3, wt 2, wt 19, wt 1,
    wt 11, wt 1, wt 7, wt 5, wt 28, wt 10, wt 15, wt 13, wt 4, wt 6, wt 7, wt 9, wt 3, wt 37, wt 11, wt 2, wt 19, wt 1, wt 27, wt 37,
    wt 4, wt 9, wt 16, wt 5, wt 3, wt 10, wt 11, wt 2, wt 4, wt 1, wt 8, wt 10, wt 3, wt 9, wt 67, wt 2, wt 23, wt 1, wt 7, wt 6,
    wt 16, wt 5, wt 8, wt 10, wt 8, wt 5, wt 4, wt 9, wt 12, wt 22, wt 3, wt 5, wt 7, wt 2, wt 3, wt 1, wt 4, wt 2, wt 7, wt 1,
    wt 3, wt 25, wt 8, wt 2, wt 7, wt 1, wt 11, wt 13, wt 4, wt 18, wt 4, wt 5, wt 3, wt 22, wt 3, wt 2, wt 4, wt 1, wt 20, wt 1,
    wt 3, wt 9, wt 4, wt 2, wt 11, wt 1, wt 3, wt 9, wt 4, wt 2, wt 8, wt 1, wt 3, wt 50, wt 28, wt 2, wt 8, wt 1, wt 7, wt 17,
    wt 28, wt 9, wt 11, wt 10, wt 7, wt 6, wt 31, wt 14, wt 27, wt 46, wt 8, wt 5, wt 19, wt 9, wt 8, wt 13, wt 4, wt 5, wt 7, wt 13,
    wt 3, wt 10, wt 4, wt 2, wt 16, wt 1, wt 3, wt 34, wt 12, wt 2, wt 7, wt 1, wt 8, wt 10, wt 12, wt 5, wt 4, wt 6, wt 12, wt 22,
    wt 3, wt 18, wt 28, wt 2, wt 3, wt 1, wt 11, wt 2, wt 4, wt 1, wt 11, wt 10, wt 3, wt 5, wt 28, wt 2, wt 15, wt 1, wt 4, wt 17,
    wt 7, wt 5, wt 3, wt 22, wt 27, wt 2, wt 4, wt 1, wt 15, wt 13, wt 3, wt 9, wt 31, wt 2, wt 8, wt 1, wt 8, wt 14, wt 4, wt 21,
    wt 8, wt 25, wt 3, wt 14, wt 7, wt 2, wt 11, wt 1, wt 7, wt 6, wt 16, wt 5, wt 11, wt 70, wt 11, wt 5, wt 4, wt 5, wt 12, wt 37,
    wt 3, wt 5, wt 4, wt 2, wt 3, wt 1, wt 3, wt 2, wt 19, wt 1, wt 3, wt 1, wt 7, wt 2, wt 28, wt 1, wt 8, wt 25, wt 20, wt 6,
    wt 19, wt 10, wt 8, wt 25, wt 7, wt 5, wt 19, wt 10, wt 35, wt 22, wt 4, wt 6, wt 7, wt 10, wt 3, wt 13, wt 11, wt 2, wt 19, wt 1,
    wt 8, wt 34, wt 4, wt 5, wt 43, wt 5, wt 3, wt 10, wt 4, wt 2, wt 4, wt 1, wt 3, wt 22, wt 3, wt 2, wt 16, wt 1, wt 15, wt 1,
    wt 7, wt 5, wt 16, wt 17, wt 11, wt 34, wt 4, wt 5, wt 19, wt 13, wt 3, wt 10, wt 4, wt 2, wt 7, wt 1, wt 3, wt 25, wt 4, wt 2,
    wt 16, wt 1, wt 3, wt 22, wt 7, wt 2, wt 16, wt 1, wt 12, wt 22, wt 8, wt 6, wt 4, wt 14, wt 8, wt 13, wt 3, wt 5, wt 7, wt 2,
    wt 11, wt 1, wt 4, wt 17, wt 31, wt 6, wt 3, wt 13, wt 12, wt 2, wt 19, wt 1, wt 11, wt 25, wt 12, wt 5, wt 4, wt 10, wt 12, wt 13,
    wt 3, wt 9, wt 16, wt 2, wt 3, wt 1, wt 11, wt 2, wt 100, wt 1, wt 8, wt 10, wt 7, wt 9, wt 31, wt 18, wt 8, wt 10, wt 7, wt 6,
    wt 31, wt 9, wt 8, wt 10, wt 7, wt 5, wt 16, wt 9, wt 24, wt 22, wt 4, wt 5, wt 19, wt 9, wt 3, wt 10, wt 4, wt 2, wt 7, wt 1,
    wt 3, wt 10, wt 4, wt 2, wt 7, wt 1, wt 3, wt 10, wt 4, wt 2, wt 7, wt 1, wt 3, wt 10, wt 8, wt 2, wt 4, wt 1, wt 12, wt 22,
    wt 3, wt 5, wt 4, wt 2, wt 8, wt 1, wt 3, wt 21, wt 4, wt 2, wt 3, wt 1, wt 3, wt 2, wt 7, wt 1, wt 11, wt 1, wt 39, wt 6,
    wt 4, wt 5, wt 12, wt 10, wt 3, wt 5, wt 4, wt 2, wt 12, wt 1, wt 3, wt 9, wt 4, wt 2, wt 3, wt 1, wt 3, wt 2, wt 4, wt 1,
    wt 8, wt 1, wt 3, wt 29, wt 16, wt 2, wt 8, wt 1, wt 7, wt 6, wt 7, wt 10, wt 11, wt 25, wt 7, wt 5, wt 19, wt 6, wt 20, wt 37,
    wt 4, wt 5, wt 19, wt 5, wt 3, wt 10, wt 4, wt 2, wt 4, wt 1, wt 3, wt 10, wt 3, wt 2, wt 7, wt 1, wt 3, wt 1, wt 7, wt 2,
    wt 40, wt 1, wt 8, wt 22, wt 8, wt 5, wt 16, wt 5, wt 27, wt 13, wt 4, wt 5, wt 4, wt 17, wt 3, wt 22, wt 3, wt 2, wt 7, wt 1]
theorem C5501 : ∀ n : ℕ, 5501 ≤ n → n ≤ 6000 → ∃ k : ℕ, 0 < k ∧ (n + k * (k + 1) / 2).Prime := by
  intro n h1 h2
  interval_cases n
  exacts [wt 3, wt 1, wt 7, wt 2, wt 16, wt 1, wt 11, wt 10, wt 4, wt 6, wt 4, wt 5, wt 3, wt 10, wt 3, wt 2, wt 4, wt 1, wt 15, wt 1,
    wt 3, wt 18, wt 16, wt 2, wt 3, wt 1, wt 8, wt 2, wt 7, wt 1, wt 15, wt 13, wt 8, wt 14, wt 7, wt 6, wt 8, wt 22, wt 15, wt 17,
    wt 7, wt 5, wt 24, wt 25, wt 7, wt 9, wt 4, wt 5, wt 15, wt 13, wt 3, wt 6, wt 4, wt 2, wt 8, wt 1, wt 3, wt 5, wt 4, wt 2,
    wt 12, wt 1, wt 3, wt 14, wt 16, wt 2, wt 3, wt 1, wt 12, wt 2, wt 4, wt 1, wt 11, wt 22, wt 3, wt 5, wt 31, wt 2, wt 12, wt 1,
    wt 4, wt 21, wt 31, wt 10, wt 3, wt 10, wt 8, wt 2, wt 19, wt 1, wt 11, wt 10, wt 11, wt 9, wt 7, wt 9, wt 15, wt 10, wt 35, wt 57,
    wt 16, wt 6, wt 8, wt 10, wt 8, wt 9, wt 16, wt 5, wt 27, wt 13, wt 7, wt 9, wt 4, wt 9, wt 8, wt 22, wt 3, wt 6, wt 7, wt 2,
    wt 8, wt 1, wt 7, wt 5, wt 7, wt 5, wt 11, wt 10, wt 4, wt 6, wt 4, wt 5, wt 3, wt 10, wt 3, wt 2, wt 4, wt 1, wt 12, wt 1,
    wt 3, wt 5, wt 4, wt 2, wt 3, wt 1, wt 3, wt 2, wt 4, wt 1, wt 3, wt 1, wt 3, wt 2, wt 7, wt 1, wt 8, wt 1, wt 4, wt 17,
    wt 7, wt 6, wt 3, wt 37, wt 7, wt 2, wt 19, wt 1, wt 20, wt 22, wt 11, wt 6, wt 4, wt 5, wt 8, wt 34, wt 3, wt 5, wt 4, wt 2,
    wt 8, wt 1, wt 3, wt 45, wt 16, wt 2, wt 3, wt 1, wt 7, wt 2, wt 4, wt 1, wt 15, wt 10, wt 3, wt 5, wt 55, wt 2, wt 35, wt 1,
    wt 4, wt 5, wt 16, wt 9, wt 3, wt 34, wt 4, wt 2, wt 7, wt 1, wt 3, wt 25, wt 7, wt 2, wt 7, wt 1, wt 11, wt 25, wt 15, wt 6,
    wt 7, wt 5, wt 12, wt 10, wt 11, wt 5, wt 4, wt 5, wt 12, wt 13, wt 3, wt 18, wt 4, wt 2, wt 3, wt 1, wt 3, wt 2, wt 4, wt 1,
    wt 11, wt 1, wt 3, wt 14, wt 16, wt 2, wt 8, wt 1, wt 12, wt 17, wt 7, wt 10, wt 23, wt 22, wt 7, wt 9, wt 28, wt 6, wt 15, wt 13,
    wt 11, wt 6, wt 7, wt 5, wt 8, wt 10, wt 16, wt 5, wt 4, wt 6, wt 8, wt 10, wt 3, wt 14, wt 31, wt 2, wt 3, wt 1, wt 7, wt 2,
    wt 4, wt 1, wt 11, wt 10, wt 3, wt 5, wt 16, wt 2, wt 12, wt 1, wt 4, wt 5, wt 7, wt 9, wt 3, wt 10, wt 4, wt 2, wt 7, wt 1,
    wt 3, wt 10, wt 4, wt 2, wt 28, wt 1, wt 3, wt 25, wt 32, wt 2, wt 4, wt 1, wt 8, wt 10, wt 3, wt 9, wt 4, wt 2, wt 12, wt 1,
    wt 3, wt 6, wt 7, wt 2, wt 8, wt 1, wt 20, wt 5, wt 4, wt 6, wt 8, wt 13, wt 3, wt 5, wt 43, wt 2, wt 3, wt 1, wt 4, wt 2,
    wt 4, wt 1, wt 3, wt 37, wt 3, wt 2, wt 4, wt 1, wt 12, wt 1, wt 3, wt 5, wt 7, wt 2, wt 3, wt 1, wt 4, wt 2, wt 4, wt 1,
    wt 3, wt 13, wt 3, wt 2, wt 28, wt 1, wt 8, wt 1, wt 4, wt 21, wt 4, wt 10, wt 3, wt 25, wt 3, wt 2, wt 19, wt 1, wt 20, wt 1,
    wt 20, wt 5, wt 19, wt 10, wt 27, wt 25, wt 4, wt 5, wt 19, wt 13, wt 3, wt 25, wt 4, wt 2, wt 7, wt 1, wt 3, wt 10, wt 7, wt 2,
    wt 16, wt 1, wt 8, wt 25, wt 28, wt 6, wt 16, wt 5, wt 12, wt 22, wt 7, wt 5, wt 4, wt 17, wt 11, wt 13, wt 3, wt 6, wt 52, wt 2,
    wt 3, wt 1, wt 15, wt 2, wt 7, wt 1, wt 15, wt 58, wt 4, wt 18, wt 16, wt 6, wt 3, wt 34, wt 23, wt 2, wt 16, wt 1, wt 27, wt 73,
    wt 11, wt 9, wt 4, wt 22, wt 8, wt 13, wt 3, wt 14, wt 55, wt 2, wt 8, wt 1, wt 7, wt 29, wt 16, wt 10, wt 24, wt 22, wt 7, wt 6,
    wt 19, wt 9, wt 11, wt 22, wt 12, wt 5, wt 28, wt 14, wt 12, wt 37, wt 4, wt 5, wt 19, wt 10, wt 3, wt 13, wt 4, wt 2, wt 7, wt 1,
    wt 3, wt 10, wt 7, wt 2, wt 16, wt 1, wt 11, wt 10, wt 12, wt 6, wt 28, wt 5, wt 8, wt 22, wt 12, wt 5, wt 4, wt 9, wt 24, wt 13]
end
end

end OMA.Sol_oeis_a249061_R1_H2_R1_H2

open OMA.Sol_oeis_a249061_R1_H2_R1_H2 in
theorem OMA.solution : OMA.R_oeis_a249061_R1_H2_R1.H2 := by
  intro n h1 h2
  by_cases c3501 : n ≤ 4000
  · exact C3501 n (by omega) c3501
  by_cases c4001 : n ≤ 4500
  · exact C4001 n (by omega) c4001
  by_cases c4501 : n ≤ 5000
  · exact C4501 n (by omega) c4501
  by_cases c5001 : n ≤ 5500
  · exact C5001 n (by omega) c5001
  exact C5501 n (by omega) h2
