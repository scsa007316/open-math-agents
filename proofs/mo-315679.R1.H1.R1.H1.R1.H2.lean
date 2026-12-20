import OMAReductions.R_mo_315679_R1_H1_R1_H1_R1
import Mathlib

namespace OMA.Sol_mo_315679_R1_H1_R1_H1_R1_H2

theorem wt {p : ℕ} (q : ℕ) (h : q ≤ p ∧ 7 < q ∧ q.Prime ∧ q % 3 = 1 ∧ (p * q - 2).Prime := by norm_num) : ∃ q : ℕ, q ≤ p ∧ 7 < q ∧ q.Prime ∧ q % 3 = 1 ∧ (p * q - 2).Prime := ⟨q, h⟩

set_option maxRecDepth 100000 in
section
set_option maxHeartbeats 8000000 in
section
theorem C8001 : ∀ p : ℕ, 8001 ≤ p → p ≤ 8500 → p.Prime → p % 3 = 1 → 
    ∃ q : ℕ, q ≤ p ∧ 7 < q ∧ q.Prime ∧ q % 3 = 1 ∧ (p * q - 2).Prime := by
  intro p h1 h2 x0 x1
  interval_cases p <;> try first | (norm_num at x0; done) | (norm_num at x1; done)
  exacts [wt 103, wt 37, wt 43, wt 31, wt 19, wt 181, wt 79, wt 19, wt 19, wt 19, wt 37, wt 13, wt 43, wt 43, wt 19, wt 73, wt 61, wt 13, wt 103, wt 31,
    wt 13, wt 19, wt 19, wt 31, wt 61, wt 43, wt 19, wt 13]
theorem C8501 : ∀ p : ℕ, 8501 ≤ p → p ≤ 9000 → p.Prime → p % 3 = 1 → 
    ∃ q : ℕ, q ≤ p ∧ 7 < q ∧ q.Prime ∧ q % 3 = 1 ∧ (p * q - 2).Prime := by
  intro p h1 h2 x0 x1
  interval_cases p <;> try first | (norm_num at x1; done) | (norm_num at x0; done)
  exacts [wt 13, wt 13, wt 109, wt 13, wt 31, wt 37, wt 13, wt 31, wt 13, wt 19, wt 13, wt 19, wt 13, wt 67, wt 31, wt 13, wt 139, wt 13, wt 19, wt 37,
    wt 13, wt 31, wt 31, wt 19, wt 127, wt 37, wt 19, wt 31, wt 19]
theorem C9001 : ∀ p : ℕ, 9001 ≤ p → p ≤ 9500 → p.Prime → p % 3 = 1 → 
    ∃ q : ℕ, q ≤ p ∧ 7 < q ∧ q.Prime ∧ q % 3 = 1 ∧ (p * q - 2).Prime := by
  intro p h1 h2 x0 x1
  interval_cases p <;> try first | (norm_num at x0; done) | (norm_num at x1; done)
  exacts [wt 31, wt 19, wt 13, wt 67, wt 19, wt 37, wt 79, wt 127, wt 31, wt 37, wt 31, wt 19, wt 13, wt 61, wt 13, wt 139, wt 31, wt 19, wt 13, wt 37,
    wt 13, wt 37, wt 127, wt 13, wt 97, wt 31, wt 13, wt 181, wt 37, wt 13]
theorem C9501 : ∀ p : ℕ, 9501 ≤ p → p ≤ 10000 → p.Prime → p % 3 = 1 → 
    ∃ q : ℕ, q ≤ p ∧ 7 < q ∧ q.Prime ∧ q % 3 = 1 ∧ (p * q - 2).Prime := by
  intro p h1 h2 x0 x1
  interval_cases p <;> try first | (norm_num at x0; done) | (norm_num at x1; done)
  exacts [wt 43, wt 37, wt 19, wt 37, wt 31, wt 13, wt 157, wt 19, wt 13, wt 331, wt 19, wt 31, wt 61, wt 31, wt 31, wt 79, wt 19, wt 13, wt 43, wt 109,
    wt 61, wt 13, wt 13, wt 103, wt 73, wt 19, wt 37, wt 43, wt 73]
theorem C10001 : ∀ p : ℕ, 10001 ≤ p → p ≤ 10500 → p.Prime → p % 3 = 1 → 
    ∃ q : ℕ, q ≤ p ∧ 7 < q ∧ q.Prime ∧ q % 3 = 1 ∧ (p * q - 2).Prime := by
  intro p h1 h2 x0 x1
  interval_cases p <;> try first | (norm_num at x0; done) | (norm_num at x1; done)
  exacts [wt 79, wt 61, wt 79, wt 73, wt 37, wt 13, wt 19, wt 31, wt 13, wt 13, wt 19, wt 43, wt 31, wt 13, wt 13, wt 13, wt 19, wt 79, wt 127, wt 13,
    wt 19, wt 67]
theorem C10501 : ∀ p : ℕ, 10501 ≤ p → p ≤ 11000 → p.Prime → p % 3 = 1 → 
    ∃ q : ℕ, q ≤ p ∧ 7 < q ∧ q.Prime ∧ q % 3 = 1 ∧ (p * q - 2).Prime := by
  intro p h1 h2 x0 x1
  interval_cases p <;> try first | (norm_num at x0; done) | (norm_num at x1; done)
  exacts [wt 13, wt 31, wt 19, wt 13, wt 37, wt 19, wt 79, wt 13, wt 19, wt 13, wt 19, wt 13, wt 13, wt 37, wt 13, wt 61, wt 61, wt 109, wt 43, wt 31,
    wt 13, wt 109, wt 73, wt 19, wt 31, wt 37, wt 37, wt 13]
theorem C11001 : ∀ p : ℕ, 11001 ≤ p → p ≤ 11500 → p.Prime → p % 3 = 1 → 
    ∃ q : ℕ, q ≤ p ∧ 7 < q ∧ q.Prime ∧ q % 3 = 1 ∧ (p * q - 2).Prime := by
  intro p h1 h2 x0 x1
  interval_cases p <;> try first | (norm_num at x0; done) | (norm_num at x1; done)
  exacts [wt 13, wt 67, wt 19, wt 61, wt 43, wt 139, wt 13, wt 67, wt 13, wt 31, wt 43, wt 19, wt 31, wt 19, wt 19, wt 61, wt 73, wt 67, wt 19, wt 67,
    wt 13, wt 43, wt 37, wt 13, wt 13, wt 13]
theorem C11501 : ∀ p : ℕ, 11501 ≤ p → p ≤ 12000 → p.Prime → p % 3 = 1 → 
    ∃ q : ℕ, q ≤ p ∧ 7 < q ∧ q.Prime ∧ q % 3 = 1 ∧ (p * q - 2).Prime := by
  intro p h1 h2 x0 x1
  interval_cases p <;> try first | (norm_num at x0; done) | (norm_num at x1; done)
  exacts [wt 31, wt 79, wt 19, wt 19, wt 13, wt 19, wt 13, wt 31, wt 13, wt 19, wt 13, wt 13, wt 31, wt 43, wt 13, wt 37, wt 31, wt 31, wt 109, wt 181,
    wt 13, wt 13, wt 19, wt 13]
end
end

end OMA.Sol_mo_315679_R1_H1_R1_H1_R1_H2

open OMA.Sol_mo_315679_R1_H1_R1_H1_R1_H2 in
theorem OMA.solution : OMA.R_mo_315679_R1_H1_R1_H1_R1.H2 := by
  intro p h1 h2 x0 x1
  by_cases c8001 : p ≤ 8500
  · exact C8001 p (by omega) c8001 x0 x1
  by_cases c8501 : p ≤ 9000
  · exact C8501 p (by omega) c8501 x0 x1
  by_cases c9001 : p ≤ 9500
  · exact C9001 p (by omega) c9001 x0 x1
  by_cases c9501 : p ≤ 10000
  · exact C9501 p (by omega) c9501 x0 x1
  by_cases c10001 : p ≤ 10500
  · exact C10001 p (by omega) c10001 x0 x1
  by_cases c10501 : p ≤ 11000
  · exact C10501 p (by omega) c10501 x0 x1
  by_cases c11001 : p ≤ 11500
  · exact C11001 p (by omega) c11001 x0 x1
  exact C11501 p (by omega) h2 x0 x1
