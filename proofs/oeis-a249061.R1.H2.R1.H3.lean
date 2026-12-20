import OMAReductions.R_oeis_a249061_R1_H2_R1

namespace OMA.Sol_oeis_a249061_R1_H2_R1_H3

theorem wt {n : ℕ} (k : ℕ) (h : 0 < k ∧ (n + k * (k + 1) / 2).Prime := by norm_num) : ∃ k : ℕ, 0 < k ∧ (n + k * (k + 1) / 2).Prime := ⟨k, h⟩

set_option maxRecDepth 100000 in
section
set_option maxHeartbeats 8000000 in
section
theorem C6001 : ∀ n : ℕ, 6001 ≤ n → n ≤ 6500 → ∃ k : ℕ, 0 < k ∧ (n + k * (k + 1) / 2).Prime := by
  intro n h1 h2
  interval_cases n
  exacts [wt 3, wt 9, wt 40, wt 2, wt 3, wt 1, wt 8, wt 2, wt 7, wt 1, wt 8, wt 10, wt 11, wt 5, wt 7, wt 6, wt 8, wt 10, wt 4, wt 17,
    wt 19, wt 5, wt 3, wt 10, wt 7, wt 2, wt 4, wt 1, wt 24, wt 13, wt 3, wt 5, wt 4, wt 2, wt 11, wt 1, wt 3, wt 5, wt 7, wt 2,
    wt 3, wt 1, wt 4, wt 2, wt 7, wt 1, wt 3, wt 22, wt 27, wt 2, wt 7, wt 1, wt 8, wt 25, wt 8, wt 9, wt 4, wt 5, wt 20, wt 13,
    wt 3, wt 38, wt 4, wt 2, wt 8, wt 1, wt 3, wt 6, wt 4, wt 2, wt 27, wt 1, wt 3, wt 5, wt 16, wt 2, wt 8, wt 1, wt 4, wt 6,
    wt 4, wt 13, wt 3, wt 22, wt 3, wt 2, wt 19, wt 1, wt 20, wt 1, wt 4, wt 6, wt 7, wt 14, wt 3, wt 10, wt 8, wt 2, wt 52, wt 1,
    wt 15, wt 25, wt 4, wt 17, wt 7, wt 5, wt 3, wt 10, wt 15, wt 2, wt 4, wt 1, wt 20, wt 22, wt 3, wt 5, wt 76, wt 2, wt 12, wt 1,
    wt 4, wt 6, wt 4, wt 14, wt 3, wt 13, wt 3, wt 2, wt 40, wt 1, wt 11, wt 1, wt 4, wt 17, wt 7, wt 5, wt 3, wt 13, wt 12, wt 2,
    wt 4, wt 1, wt 12, wt 10, wt 3, wt 17, wt 19, wt 2, wt 15, wt 1, wt 11, wt 6, wt 4, wt 9, wt 11, wt 10, wt 3, wt 5, wt 52, wt 2,
    wt 8, wt 1, wt 4, wt 14, wt 16, wt 9, wt 3, wt 22, wt 7, wt 2, wt 7, wt 1, wt 23, wt 10, wt 7, wt 6, wt 19, wt 6, wt 12, wt 13,
    wt 8, wt 5, wt 7, wt 5, wt 8, wt 13, wt 4, wt 5, wt 4, wt 6, wt 3, wt 10, wt 3, wt 2, wt 31, wt 1, wt 3, wt 1, wt 12, wt 2,
    wt 4, wt 1, wt 11, wt 25, wt 3, wt 5, wt 4, wt 2, wt 12, wt 1, wt 3, wt 9, wt 28, wt 2, wt 3, wt 1, wt 15, wt 2, wt 4, wt 1,
    wt 8, wt 10, wt 3, wt 9, wt 16, wt 2, wt 8, wt 1, wt 7, wt 26, wt 16, wt 5, wt 8, wt 34, wt 7, wt 6, wt 4, wt 13, wt 12, wt 46,
    wt 3, wt 5, wt 7, wt 2, wt 11, wt 1, wt 4, wt 5, wt 7, wt 6, wt 3, wt 13, wt 4, wt 2, wt 28, wt 1, wt 3, wt 37, wt 4, wt 2,
    wt 4, wt 1, wt 3, wt 37, wt 3, wt 2, wt 4, wt 1, wt 15, wt 1, wt 3, wt 5, wt 7, wt 2, wt 8, wt 1, wt 4, wt 6, wt 19, wt 6,
    wt 3, wt 10, wt 7, wt 2, wt 16, wt 1, wt 8, wt 10, wt 4, wt 6, wt 4, wt 9, wt 3, wt 22, wt 3, wt 2, wt 28, wt 1, wt 24, wt 1,
    wt 4, wt 5, wt 28, wt 10, wt 3, wt 10, wt 4, wt 2, wt 7, wt 1, wt 3, wt 10, wt 4, wt 2, wt 7, wt 1, wt 3, wt 10, wt 4, wt 2,
    wt 52, wt 1, wt 3, wt 10, wt 7, wt 2, wt 4, wt 1, wt 15, wt 13, wt 3, wt 6, wt 4, wt 2, wt 32, wt 1, wt 3, wt 5, wt 7, wt 2,
    wt 20, wt 1, wt 4, wt 5, wt 7, wt 5, wt 3, wt 25, wt 4, wt 2, wt 4, wt 1, wt 3, wt 22, wt 3, wt 2, wt 4, wt 1, wt 20, wt 1,
    wt 3, wt 30, wt 4, wt 2, wt 48, wt 1, wt 3, wt 6, wt 4, wt 2, wt 12, wt 1, wt 3, wt 5, wt 28, wt 2, wt 23, wt 1, wt 4, wt 18,
    wt 19, wt 5, wt 3, wt 22, wt 8, wt 2, wt 4, wt 1, wt 20, wt 13, wt 3, wt 18, wt 7, wt 2, wt 12, wt 1, wt 20, wt 17, wt 7, wt 6,
    wt 15, wt 34, wt 11, wt 9, wt 43, wt 5, wt 11, wt 22, wt 15, wt 17, wt 4, wt 5, wt 8, wt 10, wt 3, wt 14, wt 4, wt 2, wt 24, wt 1,
    wt 3, wt 21, wt 7, wt 2, wt 11, wt 1, wt 15, wt 6, wt 19, wt 6, wt 15, wt 34, wt 8, wt 5, wt 16, wt 5, wt 8, wt 13, wt 4, wt 26,
    wt 4, wt 14, wt 3, wt 34, wt 3, wt 2, wt 19, wt 1, wt 15, wt 1, wt 12, wt 6, wt 7, wt 5, wt 8, wt 13, wt 15, wt 5, wt 4, wt 6,
    wt 15, wt 13, wt 3, wt 14, wt 28, wt 2, wt 3, wt 1, wt 12, wt 2, wt 4, wt 1, wt 12, wt 10, wt 3, wt 5, wt 28, wt 2, wt 15, wt 1,
    wt 4, wt 18, wt 16, wt 9, wt 3, wt 13, wt 11, wt 2, wt 19, wt 1, wt 12, wt 10, wt 7, wt 14, wt 31, wt 10, wt 11, wt 10, wt 12, wt 6]
theorem C6501 : ∀ n : ℕ, 6501 ≤ n → n ≤ 7000 → ∃ k : ℕ, 0 < k ∧ (n + k * (k + 1) / 2).Prime := by
  intro n h1 h2
  interval_cases n
  exacts [wt 7, wt 9, wt 11, wt 25, wt 11, wt 5, wt 76, wt 6, wt 20, wt 22, wt 4, wt 26, wt 19, wt 5, wt 3, wt 10, wt 8, wt 2, wt 4, wt 1,
    wt 12, wt 10, wt 3, wt 9, wt 7, wt 2, wt 8, wt 1, wt 12, wt 6, wt 31, wt 5, wt 8, wt 34, wt 7, wt 5, wt 4, wt 5, wt 15, wt 22,
    wt 3, wt 6, wt 4, wt 2, wt 3, wt 1, wt 3, wt 2, wt 7, wt 1, wt 20, wt 1, wt 4, wt 5, wt 16, wt 5, wt 3, wt 25, wt 4, wt 2,
    wt 4, wt 1, wt 3, wt 10, wt 3, wt 2, wt 4, wt 1, wt 15, wt 1, wt 3, wt 21, wt 16, wt 2, wt 3, wt 1, wt 28, wt 2, wt 7, wt 1,
    wt 12, wt 10, wt 8, wt 5, wt 28, wt 6, wt 11, wt 13, wt 4, wt 18, wt 7, wt 5, wt 3, wt 37, wt 11, wt 2, wt 4, wt 1, wt 15, wt 13,
    wt 3, wt 21, wt 19, wt 2, wt 27, wt 1, wt 11, wt 9, wt 4, wt 13, wt 12, wt 13, wt 3, wt 9, wt 43, wt 2, wt 8, wt 1, wt 20, wt 18,
    wt 28, wt 5, wt 8, wt 10, wt 7, wt 17, wt 4, wt 9, wt 47, wt 22, wt 3, wt 6, wt 7, wt 2, wt 11, wt 1, wt 8, wt 5, wt 19, wt 6,
    wt 12, wt 13, wt 4, wt 5, wt 7, wt 5, wt 3, wt 10, wt 4, wt 2, wt 4, wt 1, wt 3, wt 10, wt 3, wt 2, wt 16, wt 1, wt 12, wt 1,
    wt 7, wt 18, wt 4, wt 5, wt 8, wt 25, wt 3, wt 6, wt 4, wt 2, wt 11, wt 1, wt 3, wt 5, wt 7, wt 2, wt 24, wt 1, wt 4, wt 6,
    wt 4, wt 6, wt 3, wt 94, wt 3, wt 2, wt 16, wt 1, wt 20, wt 1, wt 4, wt 9, wt 4, wt 5, wt 3, wt 22, wt 3, wt 2, wt 4, wt 1,
    wt 8, wt 1, wt 3, wt 5, wt 7, wt 2, wt 15, wt 1, wt 4, wt 17, wt 31, wt 6, wt 3, wt 22, wt 11, wt 2, wt 19, wt 1, wt 24, wt 58,
    wt 15, wt 5, wt 4, wt 10, wt 8, wt 10, wt 3, wt 14, wt 40, wt 2, wt 3, wt 1, wt 7, wt 2, wt 7, wt 1, wt 11, wt 10, wt 20, wt 6,
    wt 31, wt 6, wt 8, wt 22, wt 8, wt 5, wt 16, wt 5, wt 12, wt 13, wt 4, wt 14, wt 4, wt 17, wt 3, wt 34, wt 3, wt 2, wt 19, wt 1,
    wt 11, wt 1, wt 7, wt 5, wt 7, wt 5, wt 8, wt 10, wt 4, wt 6, wt 4, wt 6, wt 3, wt 10, wt 3, wt 2, wt 19, wt 1, wt 12, wt 1,
    wt 4, wt 6, wt 4, wt 9, wt 3, wt 10, wt 3, wt 2, wt 52, wt 1, wt 8, wt 1, wt 4, wt 14, wt 7, wt 9, wt 3, wt 34, wt 7, wt 2,
    wt 7, wt 1, wt 11, wt 22, wt 7, wt 6, wt 19, wt 5, wt 20, wt 58, wt 16, wt 5, wt 4, wt 5, wt 27, wt 10, wt 3, wt 5, wt 4, wt 2,
    wt 3, wt 1, wt 3, wt 2, wt 16, wt 1, wt 3, wt 1, wt 7, wt 2, wt 4, wt 1, wt 8, wt 25, wt 3, wt 6, wt 19, wt 2, wt 12, wt 1,
    wt 7, wt 5, wt 7, wt 10, wt 11, wt 37, wt 4, wt 5, wt 19, wt 6, wt 3, wt 10, wt 4, wt 2, wt 7, wt 1, wt 3, wt 13, wt 4, wt 2,
    wt 4, wt 1, wt 3, wt 34, wt 3, wt 2, wt 19, wt 1, wt 12, wt 1, wt 7, wt 9, wt 4, wt 17, wt 8, wt 13, wt 3, wt 6, wt 7, wt 2,
    wt 8, wt 1, wt 7, wt 5, wt 52, wt 6, wt 24, wt 25, wt 4, wt 6, wt 16, wt 5, wt 3, wt 10, wt 11, wt 2, wt 4, wt 1, wt 12, wt 13,
    wt 3, wt 5, wt 16, wt 2, wt 3, wt 1, wt 4, wt 2, wt 52, wt 1, wt 3, wt 10, wt 8, wt 2, wt 28, wt 1, wt 11, wt 25, wt 7, wt 21,
    wt 7, wt 9, wt 8, wt 22, wt 8, wt 6, wt 28, wt 6, wt 24, wt 46, wt 7, wt 5, wt 7, wt 5, wt 8, wt 10, wt 4, wt 6, wt 4, wt 6,
    wt 3, wt 10, wt 3, wt 2, wt 28, wt 1, wt 8, wt 1, wt 4, wt 6, wt 4, wt 5, wt 3, wt 22, wt 3, wt 2, wt 4, wt 1, wt 15, wt 1,
    wt 3, wt 5, wt 7, wt 2, wt 3, wt 1, wt 4, wt 2, wt 7, wt 1, wt 3, wt 10, wt 4, wt 2, wt 52, wt 1, wt 3, wt 13, wt 12, wt 2,
    wt 4, wt 1, wt 8, wt 10, wt 3, wt 5, wt 4, wt 2, wt 15, wt 1, wt 3, wt 6, wt 16, wt 2, wt 3, wt 1, wt 19, wt 2, wt 7, wt 1]
theorem C7001 : ∀ n : ℕ, 7001 ≤ n → n ≤ 7500 → ∃ k : ℕ, 0 < k ∧ (n + k * (k + 1) / 2).Prime := by
  intro n h1 h2
  interval_cases n
  exacts [wt 12, wt 10, wt 4, wt 5, wt 28, wt 6, wt 3, wt 25, wt 4, wt 2, wt 7, wt 1, wt 3, wt 10, wt 7, wt 2, wt 4, wt 1, wt 20, wt 37,
    wt 3, wt 6, wt 16, wt 2, wt 12, wt 1, wt 20, wt 5, wt 4, wt 13, wt 12, wt 61, wt 3, wt 9, wt 103, wt 2, wt 3, wt 1, wt 15, wt 2,
    wt 7, wt 1, wt 8, wt 22, wt 23, wt 14, wt 4, wt 6, wt 12, wt 37, wt 3, wt 21, wt 19, wt 2, wt 11, wt 1, wt 15, wt 6, wt 4, wt 13,
    wt 11, wt 49, wt 3, wt 5, wt 31, wt 2, wt 8, wt 1, wt 4, wt 53, wt 16, wt 10, wt 3, wt 10, wt 7, wt 2, wt 16, wt 1, wt 27, wt 22,
    wt 7, wt 6, wt 16, wt 9, wt 8, wt 13, wt 15, wt 5, wt 52, wt 17, wt 8, wt 25, wt 4, wt 5, wt 31, wt 10, wt 3, wt 22, wt 4, wt 2,
    wt 7, wt 1, wt 3, wt 10, wt 47, wt 2, wt 16, wt 1, wt 12, wt 46, wt 4, wt 5, wt 40, wt 5, wt 3, wt 13, wt 4, wt 2, wt 4, wt 1,
    wt 3, wt 10, wt 3, wt 2, wt 31, wt 1, wt 11, wt 1, wt 12, wt 6, wt 7, wt 9, wt 12, wt 25, wt 12, wt 5, wt 55, wt 6, wt 20, wt 22,
    wt 4, wt 9, wt 19, wt 5, wt 3, wt 13, wt 11, wt 2, wt 4, wt 1, wt 8, wt 10, wt 3, wt 17, wt 28, wt 2, wt 8, wt 1, wt 7, wt 18,
    wt 16, wt 5, wt 11, wt 10, wt 7, wt 6, wt 4, wt 9, wt 12, wt 37, wt 3, wt 5, wt 16, wt 2, wt 8, wt 1, wt 4, wt 5, wt 7, wt 17,
    wt 3, wt 10, wt 4, wt 2, wt 7, wt 1, wt 3, wt 10, wt 15, wt 2, wt 7, wt 1, wt 8, wt 34, wt 16, wt 5, wt 4, wt 5, wt 24, wt 61,
    wt 3, wt 9, wt 4, wt 2, wt 3, wt 1, wt 3, wt 2, wt 4, wt 1, wt 8, wt 1, wt 3, wt 5, wt 7, wt 2, wt 8, wt 1, wt 4, wt 21,
    wt 19, wt 5, wt 3, wt 22, wt 7, wt 2, wt 4, wt 1, wt 12, wt 13, wt 3, wt 5, wt 4, wt 2, wt 36, wt 1, wt 3, wt 5, wt 40, wt 2,
    wt 3, wt 1, wt 4, wt 2, wt 31, wt 1, wt 3, wt 25, wt 15, wt 2, wt 52, wt 1, wt 12, wt 10, wt 7, wt 21, wt 16, wt 13, wt 24, wt 13,
    wt 8, wt 6, wt 28, wt 9, wt 11, wt 10, wt 11, wt 5, wt 7, wt 22, wt 8, wt 34, wt 4, wt 62, wt 16, wt 6, wt 3, wt 10, wt 7, wt 2,
    wt 7, wt 1, wt 11, wt 22, wt 8, wt 6, wt 4, wt 6, wt 20, wt 37, wt 3, wt 5, wt 7, wt 2, wt 8, wt 1, wt 4, wt 17, wt 4, wt 6,
    wt 3, wt 13, wt 3, wt 2, wt 7, wt 1, wt 20, wt 1, wt 19, wt 6, wt 4, wt 6, wt 8, wt 10, wt 3, wt 5, wt 19, wt 2, wt 20, wt 1,
    wt 4, wt 26, wt 4, wt 9, wt 3, wt 13, wt 3, wt 2, wt 52, wt 1, wt 15, wt 1, wt 8, wt 5, wt 28, wt 5, wt 15, wt 10, wt 4, wt 26,
    wt 4, wt 13, wt 3, wt 25, wt 3, wt 2, wt 19, wt 1, wt 20, wt 1, wt 11, wt 14, wt 16, wt 5, wt 12, wt 10, wt 8, wt 18, wt 4, wt 13,
    wt 15, wt 10, wt 3, wt 17, wt 7, wt 2, wt 11, wt 1, wt 15, wt 17, wt 16, wt 6, wt 12, wt 25, wt 8, wt 14, wt 31, wt 5, wt 12, wt 46,
    wt 8, wt 14, wt 4, wt 14, wt 11, wt 13, wt 3, wt 9, wt 7, wt 2, wt 11, wt 1, wt 11, wt 14, wt 76, wt 5, wt 8, wt 13, wt 12, wt 53,
    wt 4, wt 5, wt 12, wt 10, wt 3, wt 9, wt 4, wt 2, wt 12, wt 1, wt 3, wt 6, wt 16, wt 2, wt 8, wt 1, wt 15, wt 5, wt 67, wt 17,
    wt 8, wt 10, wt 4, wt 14, wt 16, wt 10, wt 3, wt 22, wt 7, wt 2, wt 7, wt 1, wt 11, wt 10, wt 28, wt 5, wt 16, wt 6, wt 12, wt 46,
    wt 4, wt 5, wt 40, wt 5, wt 3, wt 13, wt 4, wt 2, wt 4, wt 1, wt 3, wt 10, wt 3, wt 2, wt 16, wt 1, wt 11, wt 1, wt 7, wt 6,
    wt 7, wt 5, wt 8, wt 22, wt 23, wt 5, wt 4, wt 6, wt 12, wt 13, wt 3, wt 5, wt 28, wt 2, wt 3, wt 1, wt 4, wt 2, wt 4, wt 1,
    wt 3, wt 10, wt 3, wt 2, wt 16, wt 1, wt 8, wt 1, wt 4, wt 17, wt 19, wt 5, wt 3, wt 10, wt 7, wt 2, wt 4, wt 1, wt 12, wt 13]
theorem C7501 : ∀ n : ℕ, 7501 ≤ n → n ≤ 8000 → ∃ k : ℕ, 0 < k ∧ (n + k * (k + 1) / 2).Prime := by
  intro n h1 h2
  interval_cases n
  exacts [wt 3, wt 5, wt 16, wt 2, wt 8, wt 1, wt 4, wt 5, wt 7, wt 18, wt 3, wt 13, wt 4, wt 2, wt 31, wt 1, wt 3, wt 10, wt 4, wt 2,
    wt 7, wt 1, wt 3, wt 70, wt 8, wt 2, wt 4, wt 1, wt 12, wt 13, wt 3, wt 5, wt 7, wt 2, wt 3, wt 1, wt 4, wt 2, wt 4, wt 1,
    wt 3, wt 25, wt 3, wt 2, wt 7, wt 1, wt 8, wt 1, wt 4, wt 17, wt 4, wt 6, wt 3, wt 25, wt 3, wt 2, wt 28, wt 1, wt 27, wt 1,
    wt 7, wt 5, wt 4, wt 14, wt 12, wt 10, wt 3, wt 5, wt 19, wt 2, wt 3, wt 1, wt 4, wt 2, wt 7, wt 1, wt 3, wt 13, wt 4, wt 2,
    wt 4, wt 1, wt 3, wt 10, wt 3, wt 2, wt 16, wt 1, wt 32, wt 1, wt 12, wt 5, wt 4, wt 9, wt 12, wt 13, wt 3, wt 9, wt 19, wt 2,
    wt 3, wt 1, wt 8, wt 2, wt 16, wt 1, wt 8, wt 13, wt 12, wt 21, wt 4, wt 13, wt 8, wt 10, wt 3, wt 30, wt 16, wt 2, wt 20, wt 1,
    wt 7, wt 6, wt 16, wt 5, wt 11, wt 10, wt 19, wt 5, wt 4, wt 22, wt 20, wt 10, wt 3, wt 5, wt 43, wt 2, wt 3, wt 1, wt 4, wt 2,
    wt 7, wt 1, wt 3, wt 10, wt 7, wt 2, wt 28, wt 1, wt 12, wt 13, wt 8, wt 6, wt 7, wt 5, wt 8, wt 46, wt 11, wt 5, wt 4, wt 6,
    wt 11, wt 10, wt 3, wt 17, wt 31, wt 2, wt 3, wt 1, wt 15, wt 2, wt 4, wt 1, wt 15, wt 22, wt 3, wt 5, wt 4, wt 2, wt 12, wt 1,
    wt 3, wt 6, wt 19, wt 2, wt 3, wt 1, wt 8, wt 2, wt 4, wt 1, wt 8, wt 25, wt 3, wt 42, wt 7, wt 2, wt 3, wt 1, wt 7, wt 2,
    wt 40, wt 1, wt 15, wt 10, wt 8, wt 6, wt 4, wt 5, wt 15, wt 22, wt 3, wt 5, wt 4, wt 2, wt 12, wt 1, wt 3, wt 14, wt 40, wt 2,
    wt 3, wt 1, wt 8, wt 2, wt 7, wt 1, wt 11, wt 25, wt 7, wt 17, wt 4, wt 6, wt 15, wt 10, wt 3, wt 6, wt 16, wt 2, wt 12, wt 1,
    wt 16, wt 5, wt 4, wt 5, wt 12, wt 49, wt 3, wt 9, wt 4, wt 2, wt 3, wt 1, wt 3, wt 2, wt 28, wt 1, wt 8, wt 1, wt 15, wt 26,
    wt 7, wt 10, wt 11, wt 22, wt 7, wt 17, wt 31, wt 6, wt 24, wt 61, wt 16, wt 6, wt 19, wt 5, wt 11, wt 13, wt 23, wt 5, wt 4, wt 17,
    wt 8, wt 13, wt 3, wt 9, wt 28, wt 2, wt 3, wt 1, wt 7, wt 2, wt 16, wt 1, wt 8, wt 34, wt 7, wt 6, wt 16, wt 10, wt 12, wt 22,
    wt 7, wt 5, wt 19, wt 30, wt 8, wt 22, wt 4, wt 5, wt 40, wt 13, wt 3, wt 10, wt 4, wt 2, wt 16, wt 1, wt 3, wt 10, wt 4, wt 2,
    wt 19, wt 1, wt 3, wt 10, wt 7, wt 2, wt 16, wt 1, wt 12, wt 61, wt 4, wt 6, wt 31, wt 9, wt 3, wt 13, wt 8, wt 2, wt 7, wt 1,
    wt 8, wt 13, wt 4, wt 14, wt 7, wt 6, wt 3, wt 22, wt 7, wt 2, wt 7, wt 1, wt 11, wt 25, wt 7, wt 6, wt 4, wt 5, wt 12, wt 13,
    wt 3, wt 5, wt 4, wt 2, wt 8, wt 1, wt 3, wt 5, wt 4, wt 2, wt 3, wt 1, wt 3, wt 2, wt 16, wt 1, wt 3, wt 1, wt 7, wt 2,
    wt 16, wt 1, wt 8, wt 25, wt 11, wt 5, wt 28, wt 9, wt 15, wt 46, wt 4, wt 5, wt 31, wt 10, wt 3, wt 10, wt 4, wt 2, wt 7, wt 1,
    wt 3, wt 13, wt 16, wt 2, wt 7, wt 1, wt 20, wt 10, wt 4, wt 18, wt 19, wt 5, wt 3, wt 22, wt 8, wt 2, wt 4, wt 1, wt 15, wt 13,
    wt 3, wt 5, wt 4, wt 2, wt 56, wt 1, wt 3, wt 6, wt 64, wt 2, wt 3, wt 1, wt 12, wt 2, wt 7, wt 1, wt 20, wt 10, wt 4, wt 17,
    wt 4, wt 6, wt 3, wt 25, wt 3, wt 2, wt 28, wt 1, wt 15, wt 1, wt 11, wt 18, wt 4, wt 10, wt 23, wt 10, wt 3, wt 17, wt 40, wt 2,
    wt 12, wt 1, wt 24, wt 9, wt 7, wt 9, wt 15, wt 13, wt 15, wt 17, wt 19, wt 6, wt 8, wt 37, wt 8, wt 14, wt 19, wt 5, wt 35, wt 22,
    wt 7, wt 14, wt 4, wt 10, wt 27, wt 25, wt 3, wt 6, wt 7, wt 2, wt 12, wt 1, wt 11, wt 5, wt 43, wt 5, wt 15, wt 10, wt 4, wt 18]
theorem C8001 : ∀ n : ℕ, 8001 ≤ n → n ≤ 8500 → ∃ k : ℕ, 0 < k ∧ (n + k * (k + 1) / 2).Prime := by
  intro n h1 h2
  interval_cases n
  exacts [wt 4, wt 5, wt 3, wt 10, wt 3, wt 2, wt 4, wt 1, wt 12, wt 1, wt 3, wt 14, wt 28, wt 2, wt 11, wt 1, wt 8, wt 6, wt 19, wt 13,
    wt 11, wt 46, wt 8, wt 5, wt 7, wt 10, wt 11, wt 25, wt 4, wt 42, wt 7, wt 6, wt 3, wt 10, wt 11, wt 2, wt 28, wt 1, wt 12, wt 22,
    wt 7, wt 9, wt 4, wt 5, wt 8, wt 10, wt 3, wt 6, wt 4, wt 2, wt 8, wt 1, wt 3, wt 5, wt 16, wt 2, wt 8, wt 1, wt 4, wt 6,
    wt 7, wt 10, wt 3, wt 22, wt 7, wt 2, wt 31, wt 1, wt 12, wt 13, wt 4, wt 5, wt 7, wt 5, wt 3, wt 13, wt 4, wt 2, wt 4, wt 1,
    wt 3, wt 34, wt 3, wt 2, wt 16, wt 1, wt 3, wt 1, wt 7, wt 2, wt 4, wt 1, wt 12, wt 25, wt 3, wt 5, wt 16, wt 2, wt 15, wt 1,
    wt 4, wt 5, wt 19, wt 14, wt 3, wt 10, wt 4, wt 2, wt 40, wt 1, wt 3, wt 10, wt 4, wt 2, wt 28, wt 1, wt 3, wt 13, wt 7, wt 2,
    wt 19, wt 1, wt 15, wt 10, wt 8, wt 6, wt 16, wt 13, wt 24, wt 13, wt 8, wt 5, wt 7, wt 9, wt 8, wt 10, wt 4, wt 14, wt 7, wt 6,
    wt 3, wt 13, wt 7, wt 2, wt 31, wt 1, wt 23, wt 58, wt 15, wt 6, wt 4, wt 5, wt 11, wt 10, wt 3, wt 5, wt 4, wt 2, wt 12, wt 1,
    wt 3, wt 26, wt 7, wt 2, wt 3, wt 1, wt 11, wt 2, wt 4, wt 1, wt 11, wt 13, wt 3, wt 9, wt 16, wt 2, wt 11, wt 1, wt 19, wt 33,
    wt 4, wt 10, wt 8, wt 34, wt 3, wt 9, wt 19, wt 2, wt 35, wt 1, wt 7, wt 9, wt 7, wt 5, wt 8, wt 13, wt 8, wt 6, wt 4, wt 6,
    wt 8, wt 13, wt 3, wt 5, wt 7, wt 2, wt 8, wt 1, wt 4, wt 6, wt 4, wt 6, wt 3, wt 10, wt 3, wt 2, wt 16, wt 1, wt 12, wt 1,
    wt 4, wt 5, wt 4, wt 9, wt 3, wt 13, wt 3, wt 2, wt 19, wt 1, wt 3, wt 1, wt 4, wt 2, wt 7, wt 1, wt 3, wt 10, wt 12, wt 2,
    wt 7, wt 1, wt 15, wt 34, wt 7, wt 9, wt 40, wt 5, wt 15, wt 61, wt 8, wt 6, wt 4, wt 5, wt 8, wt 10, wt 3, wt 5, wt 4, wt 2,
    wt 8, wt 1, wt 3, wt 14, wt 7, wt 2, wt 3, wt 1, wt 7, wt 2, wt 19, wt 1, wt 24, wt 10, wt 8, wt 5, wt 4, wt 5, wt 32, wt 97,
    wt 3, wt 5, wt 4, wt 2, wt 3, wt 1, wt 3, wt 2, wt 7, wt 1, wt 3, wt 1, wt 8, wt 2, wt 16, wt 1, wt 11, wt 10, wt 12, wt 33,
    wt 4, wt 5, wt 11, wt 25, wt 3, wt 21, wt 4, wt 2, wt 12, wt 1, wt 3, wt 21, wt 28, wt 2, wt 27, wt 1, wt 8, wt 9, wt 4, wt 22,
    wt 11, wt 10, wt 3, wt 9, wt 7, wt 2, wt 8, wt 1, wt 20, wt 18, wt 16, wt 6, wt 8, wt 10, wt 7, wt 42, wt 19, wt 5, wt 32, wt 13,
    wt 7, wt 6, wt 4, wt 9, wt 12, wt 22, wt 3, wt 5, wt 7, wt 2, wt 8, wt 1, wt 4, wt 5, wt 28, wt 6, wt 3, wt 46, wt 4, wt 2,
    wt 7, wt 1, wt 3, wt 10, wt 11, wt 2, wt 4, wt 1, wt 12, wt 13, wt 3, wt 5, wt 19, wt 2, wt 27, wt 1, wt 4, wt 9, wt 4, wt 26,
    wt 3, wt 25, wt 3, wt 2, wt 16, wt 1, wt 8, wt 1, wt 12, wt 17, wt 7, wt 10, wt 8, wt 22, wt 7, wt 14, wt 28, wt 6, wt 20, wt 37,
    wt 7, wt 6, wt 7, wt 5, wt 23, wt 10, wt 8, wt 5, wt 4, wt 6, wt 8, wt 10, wt 3, wt 5, wt 7, wt 2, wt 3, wt 1, wt 4, wt 2,
    wt 4, wt 1, wt 3, wt 22, wt 3, wt 2, wt 16, wt 1, wt 27, wt 1, wt 8, wt 5, wt 4, wt 14, wt 11, wt 13, wt 3, wt 14, wt 7, wt 2,
    wt 3, wt 1, wt 12, wt 2, wt 16, wt 1, wt 11, wt 13, wt 12, wt 21, wt 4, wt 5, wt 15, wt 22, wt 3, wt 9, wt 4, wt 2, wt 12, wt 1,
    wt 3, wt 21, wt 16, wt 2, wt 8, wt 1, wt 20, wt 9, wt 55, wt 17, wt 11, wt 10, wt 7, wt 17, wt 31, wt 9, wt 8, wt 22, wt 15, wt 6,
    wt 28, wt 9, wt 20, wt 10, wt 7, wt 5, wt 16, wt 10, wt 15, wt 13, wt 4, wt 6, wt 7, wt 9, wt 3, wt 25, wt 11, wt 2, wt 7, wt 1]
end
end

end OMA.Sol_oeis_a249061_R1_H2_R1_H3

open OMA.Sol_oeis_a249061_R1_H2_R1_H3 in
theorem OMA.solution : OMA.R_oeis_a249061_R1_H2_R1.H3 := by
  intro n h1 h2
  by_cases c6001 : n ≤ 6500
  · exact C6001 n (by omega) c6001
  by_cases c6501 : n ≤ 7000
  · exact C6501 n (by omega) c6501
  by_cases c7001 : n ≤ 7500
  · exact C7001 n (by omega) c7001
  by_cases c7501 : n ≤ 8000
  · exact C7501 n (by omega) c7501
  exact C8001 n (by omega) h2
