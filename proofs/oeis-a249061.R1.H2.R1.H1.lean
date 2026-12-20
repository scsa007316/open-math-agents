import OMAReductions.R_oeis_a249061_R1_H2_R1

namespace OMA.Sol_oeis_a249061_R1_H2_R1_H1

theorem wt {n : ℕ} (k : ℕ) (h : 0 < k ∧ (n + k * (k + 1) / 2).Prime := by norm_num) : ∃ k : ℕ, 0 < k ∧ (n + k * (k + 1) / 2).Prime := ⟨k, h⟩

set_option maxRecDepth 100000 in
section
set_option maxHeartbeats 8000000 in
section
theorem C1000 : ∀ n : ℕ, 1000 ≤ n → n ≤ 1499 → ∃ k : ℕ, 0 < k ∧ (n + k * (k + 1) / 2).Prime := by
  intro n h1 h2
  interval_cases n
  exacts [wt 6, wt 23, wt 13, wt 3, wt 5, wt 7, wt 2, wt 3, wt 1, wt 4, wt 2, wt 4, wt 1, wt 3, wt 10, wt 3, wt 2, wt 16, wt 1, wt 12,
    wt 1, wt 4, wt 18, wt 4, wt 5, wt 3, wt 13, wt 3, wt 2, wt 4, wt 1, wt 11, wt 1, wt 3, wt 5, wt 7, wt 2, wt 11, wt 1, wt 4,
    wt 6, wt 4, wt 6, wt 3, wt 22, wt 3, wt 2, wt 19, wt 1, wt 20, wt 1, wt 4, wt 9, wt 4, wt 5, wt 3, wt 25, wt 3, wt 2, wt 4,
    wt 1, wt 8, wt 1, wt 3, wt 9, wt 7, wt 2, wt 8, wt 1, wt 7, wt 6, wt 31, wt 5, wt 8, wt 10, wt 7, wt 5, wt 4, wt 5, wt 20,
    wt 13, wt 3, wt 5, wt 4, wt 2, wt 3, wt 1, wt 3, wt 2, wt 7, wt 1, wt 3, wt 1, wt 4, wt 2, wt 7, wt 1, wt 3, wt 10, wt 4,
    wt 2, wt 7, wt 1, wt 3, wt 25, wt 11, wt 2, wt 4, wt 1, wt 12, wt 13, wt 3, wt 14, wt 4, wt 2, wt 8, wt 1, wt 3, wt 9, wt 4,
    wt 2, wt 11, wt 1, wt 3, wt 14, wt 7, wt 2, wt 8, wt 1, wt 15, wt 6, wt 19, wt 6, wt 23, wt 25, wt 7, wt 5, wt 19, wt 5, wt 12,
    wt 13, wt 4, wt 6, wt 4, wt 14, wt 3, wt 10, wt 3, wt 2, wt 55, wt 1, wt 8, wt 1, wt 4, wt 14, wt 16, wt 5, wt 3, wt 10, wt 7,
    wt 2, wt 4, wt 1, wt 11, wt 25, wt 3, wt 5, wt 16, wt 2, wt 15, wt 1, wt 4, wt 5, wt 7, wt 10, wt 3, wt 10, wt 4, wt 2, wt 40,
    wt 1, wt 3, wt 10, wt 4, wt 2, wt 7, wt 1, wt 3, wt 13, wt 7, wt 2, wt 4, wt 1, wt 8, wt 10, wt 3, wt 6, wt 31, wt 2, wt 12,
    wt 1, wt 7, wt 5, wt 4, wt 9, wt 12, wt 13, wt 3, wt 5, wt 7, wt 2, wt 3, wt 1, wt 4, wt 2, wt 28, wt 1, wt 3, wt 22, wt 4,
    wt 2, wt 4, wt 1, wt 3, wt 10, wt 3, wt 2, wt 4, wt 1, wt 12, wt 1, wt 3, wt 9, wt 19, wt 2, wt 11, wt 1, wt 11, wt 6, wt 4,
    wt 21, wt 8, wt 10, wt 3, wt 5, wt 16, wt 2, wt 8, wt 1, wt 4, wt 21, wt 7, wt 9, wt 3, wt 25, wt 7, wt 2, wt 19, wt 1, wt 24,
    wt 46, wt 7, wt 5, wt 7, wt 5, wt 8, wt 10, wt 4, wt 5, wt 4, wt 6, wt 3, wt 10, wt 3, wt 2, wt 7, wt 1, wt 3, wt 1, wt 4,
    wt 2, wt 4, wt 1, wt 3, wt 25, wt 3, wt 2, wt 4, wt 1, wt 12, wt 1, wt 3, wt 5, wt 4, wt 2, wt 3, wt 1, wt 3, wt 2, wt 7,
    wt 1, wt 3, wt 1, wt 12, wt 2, wt 31, wt 1, wt 11, wt 13, wt 4, wt 18, wt 4, wt 5, wt 3, wt 22, wt 3, wt 2, wt 4, wt 1, wt 15,
    wt 1, wt 3, wt 9, wt 16, wt 2, wt 8, wt 1, wt 15, wt 9, wt 52, wt 17, wt 8, wt 13, wt 7, wt 14, wt 16, wt 9, wt 8, wt 13, wt 7,
    wt 6, wt 19, wt 13, wt 11, wt 10, wt 7, wt 5, wt 16, wt 13, wt 12, wt 37, wt 4, wt 5, wt 7, wt 9, wt 3, wt 13, wt 4, wt 2, wt 19,
    wt 1, wt 3, wt 13, wt 4, wt 2, wt 31, wt 1, wt 3, wt 10, wt 12, wt 2, wt 4, wt 1, wt 8, wt 10, wt 3, wt 14, wt 19, wt 2, wt 15,
    wt 1, wt 7, wt 9, wt 28, wt 5, wt 11, wt 37, wt 8, wt 6, wt 4, wt 13, wt 8, wt 10, wt 3, wt 5, wt 7, wt 2, wt 8, wt 1, wt 4,
    wt 17, wt 7, wt 6, wt 3, wt 10, wt 7, wt 2, wt 16, wt 1, wt 12, wt 22, wt 7, wt 5, wt 4, wt 5, wt 8, wt 10, wt 3, wt 5, wt 4,
    wt 2, wt 3, wt 1, wt 3, wt 2, wt 7, wt 1, wt 3, wt 1, wt 4, wt 2, wt 7, wt 1, wt 3, wt 10, wt 8, wt 2, wt 4, wt 1, wt 15,
    wt 13, wt 3, wt 9, wt 4, wt 2, wt 3, wt 1, wt 3, wt 2, wt 4, wt 1, wt 8, wt 1, wt 3, wt 9, wt 7, wt 2, wt 8, wt 1, wt 7,
    wt 6, wt 4, wt 6, wt 8, wt 25, wt 3, wt 5, wt 19, wt 2, wt 27, wt 1, wt 4, wt 5, wt 4, wt 5, wt 3, wt 10, wt 3, wt 2, wt 4,
    wt 1, wt 3, wt 1, wt 3, wt 2, wt 16, wt 1, wt 3, wt 1, wt 4, wt 2, wt 16, wt 1, wt 3, wt 10, wt 7, wt 2, wt 31, wt 1, wt 15]
theorem C1500 : ∀ n : ℕ, 1500 ≤ n → n ≤ 1999 → ∃ k : ℕ, 0 < k ∧ (n + k * (k + 1) / 2).Prime := by
  intro n h1 h2
  interval_cases n
  exacts [wt 22, wt 4, wt 6, wt 7, wt 9, wt 3, wt 13, wt 8, wt 2, wt 19, wt 1, wt 20, wt 10, wt 4, wt 9, wt 7, wt 5, wt 3, wt 13, wt 12,
    wt 2, wt 4, wt 1, wt 8, wt 10, wt 3, wt 9, wt 16, wt 2, wt 12, wt 1, wt 7, wt 6, wt 4, wt 5, wt 8, wt 13, wt 3, wt 5, wt 4,
    wt 2, wt 11, wt 1, wt 3, wt 5, wt 28, wt 2, wt 3, wt 1, wt 4, wt 2, wt 7, wt 1, wt 3, wt 10, wt 7, wt 2, wt 4, wt 1, wt 12,
    wt 58, wt 3, wt 6, wt 16, wt 2, wt 3, wt 1, wt 20, wt 2, wt 4, wt 1, wt 8, wt 10, wt 3, wt 9, wt 43, wt 2, wt 3, wt 1, wt 7,
    wt 2, wt 7, wt 1, wt 8, wt 34, wt 7, wt 5, wt 4, wt 6, wt 12, wt 37, wt 3, wt 5, wt 7, wt 2, wt 3, wt 1, wt 4, wt 2, wt 4,
    wt 1, wt 3, wt 10, wt 3, wt 2, wt 16, wt 1, wt 3, wt 1, wt 4, wt 2, wt 4, wt 1, wt 3, wt 10, wt 3, wt 2, wt 4, wt 1, wt 12,
    wt 1, wt 3, wt 5, wt 16, wt 2, wt 23, wt 1, wt 4, wt 14, wt 7, wt 13, wt 3, wt 13, wt 8, wt 2, wt 7, wt 1, wt 20, wt 10, wt 7,
    wt 18, wt 7, wt 5, wt 11, wt 10, wt 12, wt 6, wt 4, wt 5, wt 24, wt 13, wt 3, wt 5, wt 4, wt 2, wt 11, wt 1, wt 3, wt 17, wt 4,
    wt 2, wt 3, wt 1, wt 3, wt 2, wt 7, wt 1, wt 11, wt 1, wt 7, wt 17, wt 7, wt 6, wt 8, wt 25, wt 11, wt 6, wt 19, wt 5, wt 20,
    wt 22, wt 7, wt 5, wt 4, wt 5, wt 8, wt 10, wt 3, wt 6, wt 4, wt 2, wt 3, wt 1, wt 3, wt 2, wt 7, wt 1, wt 8, wt 1, wt 4,
    wt 6, wt 40, wt 6, wt 3, wt 10, wt 7, wt 2, wt 28, wt 1, wt 12, wt 13, wt 4, wt 6, wt 4, wt 9, wt 3, wt 34, wt 3, wt 2, wt 7,
    wt 1, wt 11, wt 1, wt 4, wt 17, wt 7, wt 5, wt 3, wt 10, wt 24, wt 2, wt 4, wt 1, wt 12, wt 10, wt 3, wt 17, wt 4, wt 2, wt 20,
    wt 1, wt 3, wt 9, wt 4, wt 2, wt 11, wt 1, wt 3, wt 17, wt 4, wt 2, wt 8, wt 1, wt 3, wt 17, wt 7, wt 2, wt 11, wt 1, wt 7,
    wt 17, wt 7, wt 5, wt 20, wt 22, wt 8, wt 6, wt 4, wt 5, wt 12, wt 13, wt 3, wt 5, wt 4, wt 2, wt 8, wt 1, wt 3, wt 9, wt 4,
    wt 2, wt 3, wt 1, wt 3, wt 2, wt 31, wt 1, wt 8, wt 1, wt 12, wt 6, wt 4, wt 10, wt 12, wt 34, wt 3, wt 5, wt 16, wt 2, wt 12,
    wt 1, wt 4, wt 6, wt 7, wt 25, wt 3, wt 10, wt 11, wt 2, wt 19, wt 1, wt 8, wt 10, wt 4, wt 50, wt 16, wt 5, wt 3, wt 10, wt 7,
    wt 2, wt 4, wt 1, wt 11, wt 10, wt 3, wt 6, wt 19, wt 2, wt 12, wt 1, wt 8, wt 5, wt 7, wt 9, wt 8, wt 22, wt 4, wt 21, wt 7,
    wt 6, wt 3, wt 13, wt 7, wt 2, wt 7, wt 1, wt 11, wt 37, wt 7, wt 6, wt 4, wt 5, wt 8, wt 25, wt 3, wt 5, wt 4, wt 2, wt 15,
    wt 1, wt 3, wt 5, wt 4, wt 2, wt 3, wt 1, wt 3, wt 2, wt 4, wt 1, wt 3, wt 1, wt 3, wt 2, wt 16, wt 1, wt 8, wt 1, wt 4,
    wt 6, wt 16, wt 13, wt 3, wt 22, wt 7, wt 2, wt 28, wt 1, wt 20, wt 22, wt 4, wt 5, wt 16, wt 10, wt 3, wt 10, wt 4, wt 2, wt 19,
    wt 1, wt 3, wt 13, wt 4, wt 2, wt 7, wt 1, wt 3, wt 13, wt 12, wt 2, wt 40, wt 1, wt 8, wt 25, wt 8, wt 5, wt 16, wt 5, wt 12,
    wt 13, wt 4, wt 14, wt 4, wt 10, wt 3, wt 13, wt 3, wt 2, wt 40, wt 1, wt 11, wt 1, wt 11, wt 5, wt 28, wt 5, wt 8, wt 10, wt 4,
    wt 18, wt 4, wt 9, wt 3, wt 10, wt 3, wt 2, wt 16, wt 1, wt 12, wt 1, wt 7, wt 6, wt 16, wt 9, wt 27, wt 10, wt 8, wt 5, wt 7,
    wt 17, wt 8, wt 10, wt 4, wt 5, wt 7, wt 6, wt 3, wt 22, wt 4, wt 2, wt 7, wt 1, wt 3, wt 10, wt 7, wt 2, wt 4, wt 1, wt 15,
    wt 37, wt 3, wt 5, wt 4, wt 2, wt 12, wt 1, wt 3, wt 5, wt 4, wt 2, wt 3, wt 1, wt 3, wt 2, wt 16, wt 1, wt 3, wt 1, wt 7]
theorem C2000 : ∀ n : ℕ, 2000 ≤ n → n ≤ 2499 → ∃ k : ℕ, 0 < k ∧ (n + k * (k + 1) / 2).Prime := by
  intro n h1 h2
  interval_cases n
  exacts [wt 2, wt 4, wt 1, wt 8, wt 37, wt 3, wt 6, wt 4, wt 2, wt 12, wt 1, wt 3, wt 5, wt 19, wt 2, wt 11, wt 1, wt 4, wt 6, wt 4,
    wt 13, wt 3, wt 13, wt 3, wt 2, wt 7, wt 1, wt 8, wt 1, wt 4, wt 26, wt 19, wt 6, wt 3, wt 10, wt 7, wt 2, wt 40, wt 1, wt 24,
    wt 13, wt 7, wt 6, wt 4, wt 9, wt 8, wt 13, wt 3, wt 5, wt 19, wt 2, wt 8, wt 1, wt 4, wt 5, wt 7, wt 10, wt 3, wt 10, wt 4,
    wt 2, wt 7, wt 1, wt 3, wt 25, wt 11, wt 2, wt 16, wt 1, wt 27, wt 13, wt 4, wt 5, wt 4, wt 5, wt 3, wt 10, wt 3, wt 2, wt 4,
    wt 1, wt 3, wt 1, wt 3, wt 2, wt 7, wt 1, wt 11, wt 1, wt 4, wt 6, wt 19, wt 6, wt 3, wt 22, wt 8, wt 2, wt 19, wt 1, wt 20,
    wt 37, wt 4, wt 14, wt 4, wt 22, wt 3, wt 10, wt 3, wt 2, wt 7, wt 1, wt 24, wt 1, wt 7, wt 5, wt 7, wt 5, wt 8, wt 22, wt 4,
    wt 6, wt 4, wt 5, wt 3, wt 10, wt 3, wt 2, wt 4, wt 1, wt 12, wt 1, wt 3, wt 6, wt 4, wt 2, wt 3, wt 1, wt 3, wt 2, wt 52,
    wt 1, wt 11, wt 1, wt 4, wt 17, wt 16, wt 5, wt 3, wt 10, wt 15, wt 2, wt 4, wt 1, wt 15, wt 34, wt 3, wt 17, wt 16, wt 2, wt 12,
    wt 1, wt 12, wt 9, wt 31, wt 5, wt 12, wt 10, wt 8, wt 9, wt 4, wt 18, wt 8, wt 34, wt 3, wt 29, wt 7, wt 2, wt 8, wt 1, wt 7,
    wt 17, wt 19, wt 6, wt 20, wt 10, wt 7, wt 6, wt 19, wt 5, wt 12, wt 13, wt 12, wt 5, wt 4, wt 9, wt 12, wt 10, wt 3, wt 5, wt 19,
    wt 2, wt 3, wt 1, wt 4, wt 2, wt 16, wt 1, wt 3, wt 34, wt 7, wt 2, wt 4, wt 1, wt 15, wt 10, wt 3, wt 6, wt 31, wt 2, wt 12,
    wt 1, wt 11, wt 5, wt 7, wt 5, wt 32, wt 10, wt 4, wt 5, wt 4, wt 6, wt 3, wt 10, wt 3, wt 2, wt 16, wt 1, wt 3, wt 1, wt 7,
    wt 2, wt 4, wt 1, wt 11, wt 49, wt 3, wt 6, wt 16, wt 2, wt 20, wt 1, wt 8, wt 5, wt 7, wt 5, wt 12, wt 10, wt 4, wt 5, wt 4,
    wt 6, wt 3, wt 34, wt 3, wt 2, wt 7, wt 1, wt 3, wt 1, wt 7, wt 2, wt 4, wt 1, wt 8, wt 49, wt 3, wt 6, wt 4, wt 2, wt 12,
    wt 1, wt 3, wt 5, wt 4, wt 2, wt 11, wt 1, wt 3, wt 6, wt 40, wt 2, wt 3, wt 1, wt 12, wt 2, wt 31, wt 1, wt 8, wt 13, wt 4,
    wt 21, wt 4, wt 9, wt 3, wt 22, wt 3, wt 2, wt 28, wt 1, wt 24, wt 1, wt 7, wt 6, wt 7, wt 17, wt 8, wt 10, wt 11, wt 5, wt 7,
    wt 6, wt 8, wt 10, wt 4, wt 5, wt 28, wt 5, wt 3, wt 10, wt 4, wt 2, wt 4, wt 1, wt 3, wt 10, wt 3, wt 2, wt 4, wt 1, wt 12,
    wt 1, wt 3, wt 5, wt 7, wt 2, wt 3, wt 1, wt 4, wt 2, wt 7, wt 1, wt 3, wt 25, wt 7, wt 2, wt 7, wt 1, wt 8, wt 25, wt 12,
    wt 6, wt 4, wt 5, wt 8, wt 22, wt 3, wt 5, wt 4, wt 2, wt 12, wt 1, wt 3, wt 6, wt 4, wt 2, wt 3, wt 1, wt 3, wt 2, wt 4,
    wt 1, wt 8, wt 1, wt 3, wt 5, wt 16, wt 2, wt 3, wt 1, wt 4, wt 2, wt 28, wt 1, wt 3, wt 22, wt 7, wt 2, wt 28, wt 1, wt 12,
    wt 58, wt 4, wt 5, wt 16, wt 10, wt 3, wt 22, wt 4, wt 2, wt 7, wt 1, wt 3, wt 10, wt 4, wt 2, wt 16, wt 1, wt 3, wt 10, wt 7,
    wt 2, wt 16, wt 1, wt 8, wt 22, wt 12, wt 5, wt 4, wt 9, wt 15, wt 13, wt 3, wt 5, wt 40, wt 2, wt 3, wt 1, wt 4, wt 2, wt 7,
    wt 1, wt 3, wt 25, wt 12, wt 2, wt 7, wt 1, wt 20, wt 10, wt 4, wt 18, wt 28, wt 5, wt 3, wt 22, wt 11, wt 2, wt 4, wt 1, wt 15,
    wt 13, wt 3, wt 5, wt 4, wt 2, wt 11, wt 1, wt 3, wt 17, wt 19, wt 2, wt 3, wt 1, wt 11, wt 2, wt 7, wt 1, wt 11, wt 22, wt 12,
    wt 17, wt 16, wt 6, wt 11, wt 10, wt 8, wt 9, wt 19, wt 5, wt 15, wt 46, wt 11, wt 18, wt 4, wt 9, wt 8, wt 10, wt 3, wt 9, wt 19]
theorem C2500 : ∀ n : ℕ, 2500 ≤ n → n ≤ 2999 → ∃ k : ℕ, 0 < k ∧ (n + k * (k + 1) / 2).Prime := by
  intro n h1 h2
  interval_cases n
  exacts [wt 2, wt 12, wt 1, wt 7, wt 9, wt 31, wt 5, wt 8, wt 25, wt 19, wt 6, wt 4, wt 9, wt 8, wt 22, wt 3, wt 5, wt 19, wt 2, wt 20,
    wt 1, wt 4, wt 6, wt 7, wt 5, wt 3, wt 13, wt 11, wt 2, wt 4, wt 1, wt 12, wt 25, wt 3, wt 5, wt 16, wt 2, wt 3, wt 1, wt 4,
    wt 2, wt 4, wt 1, wt 3, wt 22, wt 3, wt 2, wt 4, wt 1, wt 27, wt 1, wt 3, wt 14, wt 16, wt 2, wt 8, wt 1, wt 8, wt 6, wt 19,
    wt 17, wt 23, wt 10, wt 7, wt 5, wt 7, wt 10, wt 11, wt 13, wt 4, wt 6, wt 16, wt 6, wt 3, wt 34, wt 16, wt 2, wt 16, wt 1, wt 12,
    wt 13, wt 4, wt 14, wt 4, wt 14, wt 3, wt 13, wt 3, wt 2, wt 7, wt 1, wt 11, wt 1, wt 7, wt 5, wt 16, wt 6, wt 8, wt 13, wt 4,
    wt 6, wt 19, wt 5, wt 3, wt 10, wt 7, wt 2, wt 4, wt 1, wt 12, wt 37, wt 3, wt 6, wt 16, wt 2, wt 3, wt 1, wt 11, wt 2, wt 7,
    wt 1, wt 8, wt 10, wt 4, wt 14, wt 31, wt 6, wt 3, wt 10, wt 7, wt 2, wt 7, wt 1, wt 11, wt 10, wt 7, wt 6, wt 4, wt 6, wt 24,
    wt 13, wt 3, wt 5, wt 7, wt 2, wt 11, wt 1, wt 4, wt 5, wt 4, wt 6, wt 3, wt 10, wt 3, wt 2, wt 7, wt 1, wt 3, wt 1, wt 7,
    wt 2, wt 4, wt 1, wt 8, wt 10, wt 3, wt 6, wt 4, wt 2, wt 15, wt 1, wt 3, wt 5, wt 4, wt 2, wt 8, wt 1, wt 3, wt 5, wt 4,
    wt 2, wt 3, wt 1, wt 3, wt 2, wt 7, wt 1, wt 3, wt 1, wt 4, wt 2, wt 7, wt 1, wt 3, wt 10, wt 8, wt 2, wt 4, wt 1, wt 12,
    wt 13, wt 3, wt 29, wt 4, wt 2, wt 3, wt 1, wt 3, wt 2, wt 4, wt 1, wt 11, wt 1, wt 3, wt 5, wt 16, wt 2, wt 8, wt 1, wt 4,
    wt 6, wt 4, wt 9, wt 3, wt 25, wt 3, wt 2, wt 19, wt 1, wt 20, wt 1, wt 4, wt 6, wt 31, wt 5, wt 3, wt 10, wt 11, wt 2, wt 4,
    wt 1, wt 8, wt 10, wt 3, wt 9, wt 43, wt 2, wt 3, wt 1, wt 7, wt 2, wt 16, wt 1, wt 8, wt 25, wt 8, wt 6, wt 4, wt 9, wt 12,
    wt 13, wt 3, wt 5, wt 7, wt 2, wt 8, wt 1, wt 4, wt 6, wt 7, wt 6, wt 3, wt 46, wt 7, wt 2, wt 7, wt 1, wt 11, wt 10, wt 4,
    wt 6, wt 4, wt 5, wt 3, wt 22, wt 3, wt 2, wt 4, wt 1, wt 15, wt 1, wt 3, wt 9, wt 4, wt 2, wt 3, wt 1, wt 3, wt 2, wt 52,
    wt 1, wt 8, wt 1, wt 16, wt 5, wt 7, wt 9, wt 8, wt 22, wt 4, wt 17, wt 19, wt 6, wt 3, wt 22, wt 7, wt 2, wt 16, wt 1, wt 12,
    wt 73, wt 8, wt 5, wt 4, wt 10, wt 8, wt 13, wt 3, wt 5, wt 7, wt 2, wt 3, wt 1, wt 4, wt 2, wt 16, wt 1, wt 3, wt 25, wt 12,
    wt 2, wt 4, wt 1, wt 8, wt 25, wt 3, wt 5, wt 4, wt 2, wt 12, wt 1, wt 3, wt 9, wt 28, wt 2, wt 3, wt 1, wt 20, wt 2, wt 7,
    wt 1, wt 8, wt 10, wt 16, wt 5, wt 16, wt 6, wt 8, wt 22, wt 4, wt 17, wt 19, wt 5, wt 3, wt 34, wt 7, wt 2, wt 4, wt 1, wt 12,
    wt 13, wt 3, wt 5, wt 16, wt 2, wt 12, wt 1, wt 4, wt 5, wt 7, wt 18, wt 3, wt 25, wt 4, wt 2, wt 28, wt 1, wt 3, wt 10, wt 4,
    wt 2, wt 16, wt 1, wt 3, wt 25, wt 11, wt 2, wt 4, wt 1, wt 20, wt 13, wt 3, wt 5, wt 16, wt 2, wt 23, wt 1, wt 4, wt 6, wt 19,
    wt 13, wt 3, wt 34, wt 12, wt 2, wt 7, wt 1, wt 8, wt 13, wt 4, wt 17, wt 16, wt 6, wt 3, wt 22, wt 7, wt 2, wt 28, wt 1, wt 32,
    wt 37, wt 7, wt 5, wt 4, wt 10, wt 11, wt 10, wt 3, wt 5, wt 40, wt 2, wt 3, wt 1, wt 4, wt 2, wt 28, wt 1, wt 3, wt 13, wt 4,
    wt 2, wt 4, wt 1, wt 3, wt 10, wt 3, wt 2, wt 28, wt 1, wt 15, wt 1, wt 7, wt 21, wt 7, wt 9, wt 8, wt 13, wt 19, wt 6, wt 19,
    wt 6, wt 20, wt 10, wt 7, wt 5, wt 16, wt 5, wt 8, wt 13, wt 4, wt 6, wt 4, wt 9, wt 3, wt 10, wt 3, wt 2, wt 19, wt 1, wt 15]
theorem C3000 : ∀ n : ℕ, 3000 ≤ n → n ≤ 3499 → ∃ k : ℕ, 0 < k ∧ (n + k * (k + 1) / 2).Prime := by
  intro n h1 h2
  interval_cases n
  exacts [wt 1, wt 4, wt 6, wt 31, wt 5, wt 3, wt 10, wt 20, wt 2, wt 4, wt 1, wt 12, wt 10, wt 3, wt 14, wt 31, wt 2, wt 3, wt 1, wt 19,
    wt 2, wt 7, wt 1, wt 11, wt 10, wt 8, wt 5, wt 4, wt 6, wt 24, wt 13, wt 3, wt 14, wt 7, wt 2, wt 3, wt 1, wt 23, wt 2, wt 4,
    wt 1, wt 12, wt 34, wt 3, wt 9, wt 16, wt 2, wt 8, wt 1, wt 15, wt 17, wt 4, wt 5, wt 8, wt 10, wt 3, wt 17, wt 4, wt 2, wt 12,
    wt 1, wt 3, wt 6, wt 19, wt 2, wt 32, wt 1, wt 15, wt 5, wt 4, wt 21, wt 11, wt 13, wt 3, wt 5, wt 31, wt 2, wt 3, wt 1, wt 4,
    wt 2, wt 7, wt 1, wt 3, wt 70, wt 8, wt 2, wt 31, wt 1, wt 12, wt 13, wt 7, wt 9, wt 7, wt 5, wt 23, wt 13, wt 11, wt 6, wt 4,
    wt 6, wt 8, wt 34, wt 3, wt 5, wt 28, wt 2, wt 24, wt 1, wt 4, wt 26, wt 4, wt 10, wt 3, wt 10, wt 3, wt 2, wt 16, wt 1, wt 20,
    wt 1, wt 11, wt 5, wt 16, wt 9, wt 11, wt 10, wt 4, wt 18, wt 19, wt 13, wt 3, wt 10, wt 8, wt 2, wt 7, wt 1, wt 11, wt 13, wt 7,
    wt 21, wt 7, wt 6, wt 11, wt 25, wt 8, wt 6, wt 31, wt 5, wt 20, wt 37, wt 8, wt 5, wt 4, wt 5, wt 8, wt 70, wt 3, wt 9, wt 4,
    wt 2, wt 3, wt 1, wt 3, wt 2, wt 16, wt 1, wt 8, wt 1, wt 19, wt 6, wt 4, wt 5, wt 8, wt 10, wt 3, wt 5, wt 4, wt 2, wt 12,
    wt 1, wt 3, wt 6, wt 16, wt 2, wt 3, wt 1, wt 11, wt 2, wt 7, wt 1, wt 11, wt 25, wt 4, wt 5, wt 16, wt 6, wt 3, wt 10, wt 4,
    wt 2, wt 7, wt 1, wt 3, wt 10, wt 11, wt 2, wt 4, wt 1, wt 15, wt 13, wt 3, wt 9, wt 31, wt 2, wt 3, wt 1, wt 8, wt 2, wt 4,
    wt 1, wt 8, wt 13, wt 3, wt 14, wt 7, wt 2, wt 15, wt 1, wt 7, wt 6, wt 7, wt 6, wt 11, wt 25, wt 8, wt 5, wt 16, wt 5, wt 15,
    wt 13, wt 4, wt 5, wt 4, wt 5, wt 3, wt 10, wt 3, wt 2, wt 4, wt 1, wt 3, wt 1, wt 3, wt 2, wt 16, wt 1, wt 11, wt 1, wt 19,
    wt 17, wt 4, wt 9, wt 8, wt 10, wt 3, wt 14, wt 19, wt 2, wt 12, wt 1, wt 7, wt 26, wt 7, wt 9, wt 32, wt 10, wt 8, wt 6, wt 7,
    wt 6, wt 11, wt 13, wt 8, wt 5, wt 7, wt 5, wt 8, wt 10, wt 4, wt 18, wt 4, wt 5, wt 3, wt 22, wt 3, wt 2, wt 4, wt 1, wt 27,
    wt 1, wt 3, wt 6, wt 4, wt 2, wt 11, wt 1, wt 3, wt 5, wt 4, wt 2, wt 8, wt 1, wt 3, wt 5, wt 7, wt 2, wt 3, wt 1, wt 4,
    wt 2, wt 4, wt 1, wt 3, wt 34, wt 3, wt 2, wt 16, wt 1, wt 12, wt 1, wt 7, wt 5, wt 4, wt 10, wt 8, wt 10, wt 3, wt 6, wt 19,
    wt 2, wt 3, wt 1, wt 7, wt 2, wt 7, wt 1, wt 11, wt 25, wt 4, wt 6, wt 4, wt 6, wt 3, wt 22, wt 3, wt 2, wt 19, wt 1, wt 24,
    wt 1, wt 4, wt 9, wt 4, wt 14, wt 3, wt 13, wt 3, wt 2, wt 19, wt 1, wt 8, wt 1, wt 20, wt 5, wt 16, wt 5, wt 8, wt 10, wt 4,
    wt 17, wt 4, wt 21, wt 3, wt 22, wt 3, wt 2, wt 28, wt 1, wt 12, wt 1, wt 11, wt 5, wt 16, wt 10, wt 11, wt 37, wt 4, wt 5, wt 40,
    wt 13, wt 3, wt 10, wt 4, wt 2, wt 7, wt 1, wt 3, wt 10, wt 15, wt 2, wt 16, wt 1, wt 8, wt 10, wt 23, wt 9, wt 19, wt 5, wt 15,
    wt 13, wt 7, wt 9, wt 4, wt 9, wt 8, wt 13, wt 3, wt 6, wt 7, wt 2, wt 8, wt 1, wt 7, wt 5, wt 7, wt 6, wt 15, wt 13, wt 4,
    wt 6, wt 7, wt 5, wt 3, wt 10, wt 11, wt 2, wt 4, wt 1, wt 12, wt 13, wt 3, wt 5, wt 4, wt 2, wt 3, wt 1, wt 3, wt 2, wt 4,
    wt 1, wt 3, wt 1, wt 3, wt 2, wt 67, wt 1, wt 11, wt 1, wt 12, wt 6, wt 7, wt 9, wt 11, wt 10, wt 8, wt 5, wt 16, wt 6, wt 12,
    wt 13, wt 4, wt 9, wt 7, wt 5, wt 3, wt 10, wt 15, wt 2, wt 4, wt 1, wt 8, wt 10, wt 3, wt 9, wt 16, wt 2, wt 8, wt 1, wt 7]
theorem C3500 : ∀ n : ℕ, 3500 ≤ n → n ≤ 3500 → ∃ k : ℕ, 0 < k ∧ (n + k * (k + 1) / 2).Prime := by
  intro n h1 h2
  interval_cases n
  · refine ⟨18, ?_, ?_⟩ <;> norm_num
end
end

end OMA.Sol_oeis_a249061_R1_H2_R1_H1

open OMA.Sol_oeis_a249061_R1_H2_R1_H1 in
theorem OMA.solution : OMA.R_oeis_a249061_R1_H2_R1.H1 := by
  intro n h1 h2
  by_cases c1000 : n ≤ 1499
  · exact C1000 n (by omega) c1000
  by_cases c1500 : n ≤ 1999
  · exact C1500 n (by omega) c1500
  by_cases c2000 : n ≤ 2499
  · exact C2000 n (by omega) c2000
  by_cases c2500 : n ≤ 2999
  · exact C2500 n (by omega) c2500
  by_cases c3000 : n ≤ 3499
  · exact C3000 n (by omega) c3000
  exact C3500 n (by omega) h2
