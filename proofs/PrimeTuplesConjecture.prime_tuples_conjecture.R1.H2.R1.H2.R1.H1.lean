import OMAReductions.R_PrimeTuplesConjecture_prime_tuples_conjecture_R1_H2_R1_H2_R1
open Nat
open Finset

/-!
Chinese remainder theorem: the primes up to `k` are pairwise coprime, so one number `t` meets
all the congruences `t ≡ r p (mod p)` at once (`Nat.chineseRemainderOfFinset`).
-/

theorem OMA.solution : OMA.R_PrimeTuplesConjecture_prime_tuples_conjecture_R1_H2_R1_H2_R1.H1 := by
  intro k r
  obtain ⟨t, ht⟩ := chineseRemainderOfFinset r id ((range (k + 1)).filter Nat.Prime)
    (fun i hi => (mem_filter.mp hi).2.ne_zero)
    (fun i hi j hj hij =>
      (coprime_primes (mem_filter.mp (mem_coe.mp hi)).2
        (mem_filter.mp (mem_coe.mp hj)).2).mpr hij)
  exact ⟨t, fun p hp hpk => ht p (mem_filter.mpr ⟨mem_range.mpr (by omega), hp⟩)⟩
