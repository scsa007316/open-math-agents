import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H4_R1_H4_R1_H2_R1
import Mathlib
open Finset
-- Same statement as proofs/Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H2.R1.H1.R1.H3.R1.H1.R1.H2.R1.H2.R2.H4.R3.H3.R1.H2.lean (proved by ReSparkOS); proof adapted to this step.


-- Step Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H2.R1.H1.R1.H3.R1.H1.R1.H2.R1.H2.R2.H4.R3.H3.R1.H2: hypothesis H2 of reduction Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H2.R1.H1.R1.H3.R1.H1.R1.H2.R1.H2.R2.H4.R3.H3.R1
-- The class is empty, so A = 0 works: a is an odd multiple of 2248, so 2^2248 + 1 divides 2^a + 1.
-- Forced simple primes of n: 46643 <- 3649242312614474433351969822813739057633 (prime factor of 2^2248 + 1).
-- Contradiction: 13 ^ 2 divides 46643 + 1, while every odd prime other than 3 occurs
-- exactly once on the left of the balance equation.

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (kernel_balance_one facts prime_dvd_prime_pow zmod_ne_one)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1 (two_pow_add_one_dvd_of_odd_mul)

namespace OMA.Helpers

/-- Modular exponentiation in base-256 chunks with fuel. -/
def powMod (v : ℕ) : ℕ → ℕ → ℕ → ℕ
  | 0, _, _ => 1 % v
  | f + 1, b, e => powMod v f b (e / 256) ^ 256 * b ^ (e % 256) % v

theorem powMod_eq (v b f e : ℕ) (h : e < 256 ^ f) : powMod v f b e = b ^ e % v := by
  induction f generalizing e with
  | zero =>
    rw [pow_zero] at h
    obtain rfl : e = 0 := by omega
    simp [powMod]
  | succ f ih =>
    rw [pow_succ] at h
    rw [powMod, ih _ (by omega), ← Nat.mod_mul_mod, ← Nat.pow_mod, Nat.mod_mul_mod, ← pow_mul, ← pow_add,
      Nat.div_add_mod']

theorem castPow (p a e : ℕ) (hp : 1 < p) (he : e < 256 ^ 18) :
    (a : ZMod p) ^ e = 1 ↔ powMod p 18 a e = 1 := by
  rw [powMod_eq p a 18 e he, ← Nat.cast_pow, ← Nat.cast_one (R := ZMod p), ZMod.natCast_eq_natCast_iff]
  change a ^ e % p = 1 % p ↔ _
  rw [Nat.mod_eq_of_lt hp]

/-- A Lucas certificate checked by the kernel; `l` lists the prime powers of `p - 1`. -/
theorem lucasN (p a : ℕ) (l : List (ℕ × ℕ)) (hfac : ∀ q ∈ l, q.1.Prime := by
      simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true]
      norm_num)
    (hp : 1 < p := by norm_num) (hb : p < 256 ^ 18 := by norm_num)
    (hprod : p - 1 = (l.map fun q => q.1 ^ q.2).prod := by decide +kernel)
    (hmain : powMod p 18 a (p - 1) = 1 := by decide +kernel)
    (hsub : l.all (fun q => powMod p 18 a ((p - 1) / q.1) != 1) = true := by decide +kernel) :
    p.Prime := by
  refine lucas_primality p a ((castPow p a _ hp (by omega)).2 hmain) fun q hq hd => ?_
  rw [hprod] at hd
  obtain ⟨_, hy, hqx⟩ := (Prime.dvd_prod_iff hq.prime).1 hd
  obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hy
  obtain rfl := (Nat.prime_dvd_prime_iff_eq hq (hfac x hx)).1 (hq.dvd_of_dvd_pow hqx)
  have := Nat.div_le_self (p - 1) x.1
  rw [ne_eq, castPow p a _ hp (by omega)]
  simpa using (List.all_eq_true.1 hsub) x hx

theorem prime_54660981897803 : Nat.Prime 54660981897803 :=
  lucasN 54660981897803 2 [(2, 1), (7, 1), (140167, 1), (27855029, 1)]

theorem prime_589793557 : Nat.Prime 589793557 :=
  lucasN 589793557 5 [(2, 2), (3, 1), (11, 1), (113, 1), (39541, 1)]

theorem prime_1958346987901459 : Nat.Prime 1958346987901459 :=
  lucasN 1958346987901459 3 [(2, 1), (3, 1), (7, 1), (11, 1), (7187, 1), (589793557, 1)]
    fun q hq => by simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact prime_589793557 | norm_num

theorem prime_3649242312614474433351969822813739057633 : Nat.Prime 3649242312614474433351969822813739057633 :=
  lucasN 3649242312614474433351969822813739057633 5 [(2, 5), (3, 2), (223, 1), (281, 1), (1889, 1), (54660981897803, 1), (1958346987901459, 1)]
    fun q hq => by simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact prime_54660981897803 | exact prime_1958346987901459 | norm_num

/-- `a` is not an odd multiple of `2248` when a power of `3` is the only repeated odd prime power. -/
theorem k_d2248 {m e : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 3 ^ e) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ e * ∏ p ∈ P, p)
    (hd : 2 ^ 2248 + 1 ∣ 2 ^ m + 1) : False := by
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ e → c ∈ ({3} : Finset ℕ) :=
    prime_dvd_prime_pow (by norm_num)
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (mem_singleton.1 h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  rw [show (2 : ℕ) ^ 2248 = (2 ^ 200) ^ 11 * 2 ^ 48 by rw [← pow_mul, ← pow_add]] at hd
  have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 11 * 2 ^ 48 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g3649242312614474433351969822813739057633 : 3649242312614474433351969822813739057633 ∈ P :=
    S2 3649242312614474433351969822813739057633 prime_3649242312614474433351969822813739057633 (by norm_num) (hnz (by norm_num)) (R 3649242312614474433351969822813739057633 (by norm_num))
  have g46643 : 46643 ∈ P :=
    S1 46643 (by norm_num) (by norm_num) (hnz (by norm_num)) 3649242312614474433351969822813739057633 g3649242312614474433351969822813739057633 (by norm_num)
  exact S6 13 (by norm_num) (by norm_num) (hnz (by norm_num)) 46643 g46643 (by norm_num)

end OMA.Helpers

theorem OMA.solution :
    OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H4_R1_H4_R1_H2_R1.H1 := by
  refine ⟨0, fun n h hiff hcls => ?_⟩
  exfalso
  have hn0 : n ≠ 0 := h.2.ne'
  have hsimple : ∀ r ∈ n.primeFactors, r ≠ 2 → r ≠ 3 → n.factorization r = 1 := by
    intro r hr hr2 hr3
    have hrp := Nat.prime_of_mem_primeFactors hr
    have hpos := hrp.factorization_pos_of_dvd hn0 (Nat.dvd_of_mem_primeFactors hr)
    have : ¬ 2 ≤ n.factorization r := fun he' =>
      hr3 ((hiff r).1 ⟨hrp, hr2, (hrp.pow_dvd_iff_le_factorization hn0).2 he'⟩)
    omega
  have h3n : 3 ∣ n := (dvd_pow_self 3 (by norm_num : 2 ≠ 0)).trans ((hiff 3).2 rfl).2.2
  have h3pf : 3 ∈ n.primeFactors := Nat.mem_primeFactors.2 ⟨Nat.prime_three, h3n, hn0⟩
  have ha : n.factorization 2 = padicValNat 2 n := Nat.factorization_def n Nat.prime_two
  obtain ⟨hP, E⟩ := kernel_balance_one h h3pf (by norm_num) hsimple
  have hD : n.factorization 2 % (2 * 2248) = 2248 := by
    rw [ha]
    exact hcls
  exact OMA.Helpers.k_d2248 hP E (two_pow_add_one_dvd_of_odd_mul (d := 2248) hD)
