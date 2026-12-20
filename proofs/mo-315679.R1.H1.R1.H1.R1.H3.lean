import OMAReductions.R_mo_315679_R1_H1_R1_H1_R1
import Mathlib

namespace OMA.Sol_mo_315679_R1_H1_R1_H1_R1_H3

theorem wt {p : ℕ} (q : ℕ) (h : q ≤ p ∧ 7 < q ∧ q.Prime ∧ q % 3 = 1 ∧ (p * q - 2).Prime := by norm_num) : ∃ q : ℕ, q ≤ p ∧ 7 < q ∧ q.Prime ∧ q % 3 = 1 ∧ (p * q - 2).Prime := ⟨q, h⟩

set_option maxRecDepth 100000 in
section
set_option maxHeartbeats 8000000 in
section
theorem C12001 : ∀ p : ℕ, 12001 ≤ p → p ≤ 12500 → p.Prime → p % 3 = 1 → 
    ∃ q : ℕ, q ≤ p ∧ 7 < q ∧ q.Prime ∧ q % 3 = 1 ∧ (p * q - 2).Prime := by
  intro p h1 h2 x0 x1
  interval_cases p <;> try first | (norm_num at x0; done) | (norm_num at x1; done)
  exacts [wt 13, wt 43, wt 37, wt 19, wt 73, wt 13, wt 37, wt 37, wt 31, wt 19, wt 73, wt 13, wt 37, wt 19, wt 13, wt 31, wt 37, wt 19, wt 43, wt 397,
    wt 13, wt 13, wt 43, wt 19, wt 73]
theorem C12501 : ∀ p : ℕ, 12501 ≤ p → p ≤ 13000 → p.Prime → p % 3 = 1 → 
    ∃ q : ℕ, q ≤ p ∧ 7 < q ∧ q.Prime ∧ q % 3 = 1 ∧ (p * q - 2).Prime := by
  intro p h1 h2 x0 x1
  interval_cases p <;> try first | (norm_num at x0; done) | (norm_num at x1; done)
  exacts [wt 13, wt 19, wt 43, wt 13, wt 31, wt 43, wt 127, wt 67, wt 13, wt 67, wt 79, wt 13, wt 13, wt 73, wt 103, wt 139, wt 79, wt 61, wt 13, wt 127,
    wt 43, wt 31, wt 13, wt 13, wt 19, wt 37, wt 37, wt 19, wt 73, wt 19]
theorem C13001 : ∀ p : ℕ, 13001 ≤ p → p ≤ 13500 → p.Prime → p % 3 = 1 → 
    ∃ q : ℕ, q ≤ p ∧ 7 < q ∧ q.Prime ∧ q % 3 = 1 ∧ (p * q - 2).Prime := by
  intro p h1 h2 x0 x1
  interval_cases p <;> try first | (norm_num at x1; done) | (norm_num at x0; done)
  exacts [wt 37, wt 61, wt 13, wt 13, wt 13, wt 19, wt 43, wt 127, wt 103, wt 13, wt 37, wt 19, wt 31, wt 37, wt 31, wt 13, wt 19, wt 13, wt 19, wt 31,
    wt 61, wt 43, wt 37, wt 61, wt 37]
theorem C13501 : ∀ p : ℕ, 13501 ≤ p → p ≤ 14000 → p.Prime → p % 3 = 1 → 
    ∃ q : ℕ, q ≤ p ∧ 7 < q ∧ q.Prime ∧ q % 3 = 1 ∧ (p * q - 2).Prime := by
  intro p h1 h2 x0 x1
  interval_cases p <;> try first | (norm_num at x0; done) | (norm_num at x1; done)
  exacts [wt 37, wt 13, wt 13, wt 43, wt 103, wt 37, wt 31, wt 79, wt 19, wt 13, wt 31, wt 31, wt 13, wt 19, wt 31, wt 31, wt 19, wt 13, wt 13, wt 67,
    wt 43, wt 61, wt 37, wt 43, wt 31]
theorem C14001 : ∀ p : ℕ, 14001 ≤ p → p ≤ 14500 → p.Prime → p % 3 = 1 → 
    ∃ q : ℕ, q ≤ p ∧ 7 < q ∧ q.Prime ∧ q % 3 = 1 ∧ (p * q - 2).Prime := by
  intro p h1 h2 x0 x1
  interval_cases p <;> try first | (norm_num at x0; done) | (norm_num at x1; done)
  exacts [wt 13, wt 19, wt 13, wt 31, wt 13, wt 43, wt 37, wt 43, wt 13, wt 31, wt 43, wt 13, wt 97, wt 43, wt 19, wt 37, wt 37, wt 13, wt 67, wt 127,
    wt 19, wt 19, wt 19, wt 43, wt 61]
theorem C14501 : ∀ p : ℕ, 14501 ≤ p → p ≤ 15000 → p.Prime → p % 3 = 1 → 
    ∃ q : ℕ, q ≤ p ∧ 7 < q ∧ q.Prime ∧ q % 3 = 1 ∧ (p * q - 2).Prime := by
  intro p h1 h2 x0 x1
  interval_cases p <;> try first | (norm_num at x0; done) | (norm_num at x1; done)
  exacts [wt 31, wt 13, wt 19, wt 13, wt 37, wt 127, wt 37, wt 73, wt 31, wt 127, wt 109, wt 13, wt 13, wt 61, wt 37, wt 79, wt 13, wt 19, wt 31, wt 19,
    wt 97, wt 79, wt 13, wt 127]
theorem C15001 : ∀ p : ℕ, 15001 ≤ p → p ≤ 15500 → p.Prime → p % 3 = 1 → 
    ∃ q : ℕ, q ≤ p ∧ 7 < q ∧ q.Prime ∧ q % 3 = 1 ∧ (p * q - 2).Prime := by
  intro p h1 h2 x0 x1
  interval_cases p <;> try first | (norm_num at x0; done) | (norm_num at x1; done)
  exacts [wt 73, wt 13, wt 13, wt 31, wt 13, wt 19, wt 79, wt 19, wt 13, wt 37, wt 67, wt 19, wt 31, wt 43, wt 13, wt 19, wt 43, wt 157, wt 67, wt 19,
    wt 79, wt 19, wt 61, wt 19, wt 43, wt 19, wt 13, wt 67]
theorem C15501 : ∀ p : ℕ, 15501 ≤ p → p ≤ 16000 → p.Prime → p % 3 = 1 → 
    ∃ q : ℕ, q ≤ p ∧ 7 < q ∧ q.Prime ∧ q % 3 = 1 ∧ (p * q - 2).Prime := by
  intro p h1 h2 x0 x1
  interval_cases p <;> try first | (norm_num at x0; done) | (norm_num at x1; done)
  exacts [wt 31, wt 13, wt 67, wt 13, wt 31, wt 13, wt 37, wt 37, wt 37, wt 13, wt 13, wt 109, wt 43, wt 37, wt 61, wt 19, wt 13, wt 43, wt 19, wt 13,
    wt 37, wt 73, wt 193, wt 31, wt 19, wt 19, wt 31, wt 19]
end
end

end OMA.Sol_mo_315679_R1_H1_R1_H1_R1_H3

open OMA.Sol_mo_315679_R1_H1_R1_H1_R1_H3 in
theorem OMA.solution : OMA.R_mo_315679_R1_H1_R1_H1_R1.H3 := by
  intro p h1 h2 x0 x1
  by_cases c12001 : p ≤ 12500
  · exact C12001 p (by omega) c12001 x0 x1
  by_cases c12501 : p ≤ 13000
  · exact C12501 p (by omega) c12501 x0 x1
  by_cases c13001 : p ≤ 13500
  · exact C13001 p (by omega) c13001 x0 x1
  by_cases c13501 : p ≤ 14000
  · exact C13501 p (by omega) c13501 x0 x1
  by_cases c14001 : p ≤ 14500
  · exact C14001 p (by omega) c14001 x0 x1
  by_cases c14501 : p ≤ 15000
  · exact C14501 p (by omega) c14501 x0 x1
  by_cases c15001 : p ≤ 15500
  · exact C15001 p (by omega) c15001 x0 x1
  exact C15501 p (by omega) h2 x0 x1
