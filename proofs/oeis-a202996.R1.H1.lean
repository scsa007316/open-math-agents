import OMAReductions.R_oeis_a202996_R1
open Nat
set_option maxHeartbeats 1600000 in
section
set_option maxRecDepth 8000 in
section


private def witnesses : List ℕ :=
  [7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 73, 83, 89, 113, 149, 151, 173]

section

local instance (n : ℕ) : Decidable n.Prime := decidablePrime' n

private theorem witnesses_cover : ∀ p : Fin 542, 17 ≤ p.val → p.val.Prime →
    ∃ q ∈ witnesses, q.Prime ∧ (p.val ^ 2 - q ^ 2 - 1).Prime ∧
      (p.val ^ 2 - q ^ 2 + 1).Prime := by
  decide +kernel

end

theorem OMA.solution : OMA.R_oeis_a202996_R1.H1 := by
  intro n hn hn'
  have h₇ : nth Nat.Prime 6 = 17 :=
    nth_count (by decide : Nat.Prime 17)
  have h₁₀₀ : nth Nat.Prime 99 = 541 :=
    nth_count (by decide : Nat.Prime 541)
  let p := nth Nat.Prime (n - 1)
  have hm := nth_monotone infinite_setOfPred_prime
  have hlo : 17 ≤ p := h₇ ▸ hm (show 6 ≤ n - 1 by omega)
  have hhi : p ≤ 541 := h₁₀₀ ▸ hm (show n - 1 ≤ 99 by omega)
  obtain ⟨q, _, hq⟩ := witnesses_cover ⟨p, by omega⟩ hlo
    (nth_mem_of_infinite infinite_setOfPred_prime _)
  exact ⟨q, hq⟩
