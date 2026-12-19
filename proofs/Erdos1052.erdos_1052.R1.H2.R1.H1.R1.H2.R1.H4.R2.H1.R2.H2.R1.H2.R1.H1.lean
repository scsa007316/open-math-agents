import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R2_H1_R2_H2_R1_H2_R1
import Mathlib.NumberTheory.LucasPrimality
import Mathlib.Tactic.ReduceModChar
import Mathlib.Tactic.NormNum.Prime
open Finset

-- Step Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H4.R2.H1.R2.H2.R1.H2.R1.H1: hypothesis H1 of reduction Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H4.R2.H1.R2.H2.R1.H2.R1

/-!
The class `a ≡ 104 (mod 208)` of `a = v₂(n)` is empty. Then `2 ^ 104 + 1 ∣ 2 ^ a + 1`, and
`2 ^ 104 + 1 = 257 * c₁` with `c₁ = 78919881726271091143763623681` prime. The successors form a
Cunningham chain: `c₁ + 1 = 2 c₂`, `c₂ + 1 = 2 c₃`, `c₃ + 1 = 2 c₄`, all four prime (Lucas
certificates; `cᵢ - 1` factors over primes up to `22253377`). So `c₁, …, c₄` are simple primes of
`n`. Finally `c₄ + 1 = 2 * 11 * 18457 * 24294761819324243556203`, so `18457` is a simple prime of `n`
as well, and `11` divides both `c₄ + 1` and `18457 + 1`: two different members share the factor
`11` of their successors, which unitary perfection forbids.
-/

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1 (facts)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (kernel_balance_one one_add_pow_dvd_of_odd_mul)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1 (simple_of_unique_repeated)

theorem luc (p : ℕ) (a : ZMod p) (k : ℕ)
    (e : p - 1 = [2 ^ k, 3 ^ 2, 5 ^ 1, 7 ^ 1, 13 ^ 1, 17 ^ 1, 97 ^ 1, 193 ^ 1, 241 ^ 1, 673 ^ 1, 65537 ^ 1, 22253377 ^ 1].prod)
    (h1 : a ^ (p - 1) = 1) (h : ∀ q ∈ [2, 3, 5, 7, 13, 17, 97, 193, 241, 673, 65537, 22253377], a ^ ((p - 1) / q) ≠ 1) : p.Prime := by
  refine lucas_primality p a h1 (fun q hq hd => ?_)
  rw [e] at hd
  obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff hq.prime).1 hd
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals
    have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).1 (hq.dvd_of_dvd_pow hqx)
    subst h1
    exact h _ (by simp)

theorem primes : Nat.Prime 78919881726271091143763623681 ∧ Nat.Prime 39459940863135545571881811841 ∧
    Nat.Prime 19729970431567772785940905921 ∧ Nat.Prime 9864985215783886392970452961 := by
  refine ⟨luc _ 47 8 (by norm_num) ?_ ?_, luc _ 23 7 (by norm_num) ?_ ?_, luc _ 22 6 (by norm_num) ?_ ?_,
    luc _ 22 5 (by norm_num) ?_ ?_⟩ <;>
  first
  | (intro q hq
     simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
     rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> reduce_mod_char <;> decide)
  | (simp only [Nat.reduceSub]; reduce_mod_char)

set_option maxHeartbeats 4000000 in
theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R2_H1_R2_H2_R1_H2_R1.H1 := by
  refine ⟨0, ?_⟩
  intro n hn hs _ _ _ _ _ _ _ _ _ _ h13
  exfalso
  obtain ⟨hzn, hsimple⟩ := simple_of_unique_repeated hn.2.ne' hs
  have hz : (257 : ℕ).Prime := by norm_num
  have hzmem : 257 ∈ n.primeFactors := Nat.mem_primeFactors.2 ⟨hz, hzn, hn.2.ne'⟩
  obtain ⟨hP, balance⟩ := kernel_balance_one hn hzmem (by decide) hsimple
  rw [Nat.factorization_def n Nat.prime_two] at balance
  have hK : ∀ c : ℕ, c.Prime → c ∣ 257 ^ n.factorization 257 → c ∈ ({257} : Finset ℕ) :=
    fun c hc hd => mem_singleton.2
      ((Nat.prime_dvd_prime_iff_eq hc hz).1 (hc.dvd_of_dvd_pow hd))
  obtain ⟨successor, root, collide, _, _, _, _, _⟩ := facts hP hK balance
  have hmod : padicValNat 2 n % (2 * 104) = 104 := by omega
  have hpow := one_add_pow_dvd_of_odd_mul (z := 2) hmod
  have h1 := root 78919881726271091143763623681 primes.1 (by decide) (by decide)
    (by rw [add_comm (2 ^ padicValNat 2 n) 1]; exact (by decide : 78919881726271091143763623681 ∣ 1 + 2 ^ 104).trans hpow)
  have h2 := successor 39459940863135545571881811841 primes.2.1 (by decide) (by decide) _ h1 (by decide)
  have h3 := successor 19729970431567772785940905921 primes.2.2.1 (by decide) (by decide) _ h2 (by decide)
  have h4 := successor 9864985215783886392970452961 primes.2.2.2 (by decide) (by decide) _ h3 (by decide)
  have h5 := successor 18457 (by norm_num) (by decide) (by decide) _ h4 (by decide)
  exact absurd (collide 11 (by norm_num) (by decide) (by decide) _ h4 _ h5 (by decide) (by decide))
    (by decide)
