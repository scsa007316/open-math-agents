import OMAReductions.R_oeis_a179256_R1
open Nat

-- Step oeis-a179256.R1.H1
-- Central primes from V. Shevelev's OEIS A179256, https://oeis.org/A179256.
-- The two short counts exclude every prime strictly between successive endpoints.

private theorem gapCount {p q : ℕ} (hp : p.Prime) (hlt : p < q)
    (hempty : count (fun t => Nat.Prime (p + 1 + t)) (q - (p + 1)) = 0) :
    count Nat.Prime q = count Nat.Prime p + 1 := by
  calc
    count Nat.Prime q =
        count Nat.Prime (p + 1 + (q - (p + 1))) := by
          rw [add_sub_of_le hlt]
    _ = count Nat.Prime p + 1 := by
          rw [count_add, hempty, Nat.add_zero, count_succ, if_pos hp]

private theorem ratioAt (n p q r : ℕ)
    (cert : p.Prime ∧ q.Prime ∧ r.Prime ∧ p < q ∧ q < r ∧
      count (fun t => Nat.Prime (p + 1 + t)) (q - (p + 1)) = 0 ∧
      count (fun t => Nat.Prime (q + 1 + t)) (r - (q + 1)) = 0 ∧
      q - p = n * (r - q) := by
        refine ⟨by norm_num, by norm_num, by norm_num, by decide, by decide, ?_, ?_, by decide⟩ <;>
        (apply count_of_forall_not; intro t ht; norm_num at ht
         first | (subst t; norm_num) | (interval_cases t <;> norm_num))) :
    ∃ i : ℕ, 1 ≤ i ∧ nth Nat.Prime i - nth Nat.Prime (i - 1) =
      n * (nth Nat.Prime (i + 1) - nth Nat.Prime i) := by
  obtain ⟨hp, hq, hr, hpq, hqr, h₁, h₂, he⟩ := cert
  have e₁ := gapCount hp hpq h₁
  have e₂ := gapCount hq hqr h₂
  have ep : count Nat.Prime q - 1 = count Nat.Prime p := by omega
  refine ⟨count Nat.Prime q, by omega, ?_⟩
  rw [ep, ← e₂, nth_count hp, nth_count hq, nth_count hr]
  exact he

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
theorem OMA.solution : OMA.R_oeis_a179256_R1.H1 := by
  intro n hn hle
  interval_cases n
  exacts [ratioAt 1 3 5 7, ratioAt 2 7 11 13, ratioAt 3 23 29 31, ratioAt 4 6397 6421 6427, ratioAt 5 139 149 151, ratioAt 6 509 521 523, ratioAt 7 84871 84913 84919, ratioAt 8 1933 1949 1951, ratioAt 9 1259 1277 1279, ratioAt 10 43331 43391 43397, ratioAt 11 1129 1151 1153, ratioAt 12 4523 4547 4549, ratioAt 13 933073 933151 933157, ratioAt 14 2971 2999 3001, ratioAt 15 6917 6947 6949]
