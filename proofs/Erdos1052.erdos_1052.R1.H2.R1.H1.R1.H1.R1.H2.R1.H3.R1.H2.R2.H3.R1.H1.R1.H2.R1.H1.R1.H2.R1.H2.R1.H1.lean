import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1
import Mathlib
open Finset

-- Step Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H2.R1.H3.R1.H2.R2.H3.R1.H1.R1.H2.R1.H1.R1.H2.R1.H2.R1.H1: hypothesis H1 of reduction Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H2.R1.H3.R1.H2.R2.H3.R1.H1.R1.H2.R1.H1.R1.H2.R1.H2.R1
-- The class is empty, so A = 0 works: from a mod 808 = 404 and a mod 1112 = 556 and a mod 1384 = 692, a is an odd multiple of 9714988 (all these classes have the same 2-adic part), so 2^9714988 + 1 divides 2^a + 1.
-- Forced simple primes of n: 116579857 (prime factor of 2^9714988 + 1); 3067891 <- 116579857 (3067891 divides 116579857 + 1).
-- Contradiction: 19 divides both 116579857 + 1 and 3067891 + 1, while every odd prime other than 3 occurs
-- exactly once on the left of the balance equation.
-- Primes of at least 4.3 * 10^7 are certified by Lucas certificates (lucas_primality), smaller ones by norm_num.

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (kernel_balance_one facts prime_dvd_prime_pow zmod_ne_one)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1 (two_pow_add_one_dvd_of_odd_mul)

namespace OMA.Helpers

theorem cls_9714988 {a : ℕ} (h0 : a % 808 = 404) (h1 : a % 1112 = 556) (h2 : a % 1384 = 692) : a % (2 * 9714988) = 9714988 := by
  omega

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

theorem castPow (p a e : ℕ) (hp : 1 < p) (he : e < 256 ^ 5) :
    (a : ZMod p) ^ e = 1 ↔ powMod p 5 a e = 1 := by
  rw [powMod_eq p a 5 e he, ← Nat.cast_pow, ← Nat.cast_one (R := ZMod p), ZMod.natCast_eq_natCast_iff]
  change a ^ e % p = 1 % p ↔ _
  rw [Nat.mod_eq_of_lt hp]

/-- A Lucas certificate checked by the kernel; `l` lists the prime powers of `p - 1`. -/
theorem lucasN (p a : ℕ) (l : List (ℕ × ℕ)) (hfac : ∀ q ∈ l, q.1.Prime := by
      simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true]
      norm_num)
    (hp : 1 < p := by norm_num) (hb : p < 256 ^ 5 := by norm_num)
    (hprod : p - 1 = (l.map fun q => q.1 ^ q.2).prod := by decide +kernel)
    (hmain : powMod p 5 a (p - 1) = 1 := by decide +kernel)
    (hsub : l.all (fun q => powMod p 5 a ((p - 1) / q.1) != 1) = true := by decide +kernel) :
    p.Prime := by
  refine lucas_primality p a ((castPow p a _ hp (by omega)).2 hmain) fun q hq hd => ?_
  rw [hprod] at hd
  obtain ⟨_, hy, hqx⟩ := (Prime.dvd_prod_iff hq.prime).1 hd
  obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hy
  obtain rfl := (Nat.prime_dvd_prime_iff_eq hq (hfac x hx)).1 (hq.dvd_of_dvd_pow hqx)
  have := Nat.div_le_self (p - 1) x.1
  rw [ne_eq, castPow p a _ hp (by omega)]
  simpa using (List.all_eq_true.1 hsub) x hx

theorem prime_116579857 : Nat.Prime 116579857 :=
  lucasN 116579857 5 [(2, 4), (3, 1), (101, 1), (139, 1), (173, 1)]

/-- `a` is not an odd multiple of `9714988` when a power of `3` is the only repeated odd prime power. -/
theorem k_d9714988 {m e : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 3 ^ e) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ e * ∏ p ∈ P, p)
    (hd : 2 ^ 9714988 + 1 ∣ 2 ^ m + 1) : False := by
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ e → c ∈ ({3} : Finset ℕ) :=
    prime_dvd_prime_pow (by norm_num)
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (mem_singleton.1 h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  rw [show (2 : ℕ) ^ 9714988 = ((2 ^ 200) ^ 256) ^ 189 * (2 ^ 200) ^ 190 * 2 ^ 188 by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
  have R : ∀ x : ℕ, x ∣ ((2 ^ 200) ^ 256) ^ 189 * (2 ^ 200) ^ 190 * 2 ^ 188 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g116579857 : 116579857 ∈ P :=
    S2 116579857 prime_116579857 (by norm_num) (hnz (by norm_num)) (R 116579857 (by norm_num))
  have g3067891 : 3067891 ∈ P :=
    S1 3067891 (by norm_num) (by norm_num) (hnz (by norm_num)) 116579857 g116579857 (by norm_num)
  exact absurd (S3 19 (by norm_num) (by norm_num) (hnz (by norm_num)) 116579857 g116579857 3067891 g3067891 (by norm_num)
    (by norm_num)) (by norm_num)

end OMA.Helpers

theorem OMA.solution :
    OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.H1 := by
  refine ⟨0, fun n h hiff x2 hc3 x4 x5 hc6 x7 x8 x9 hc10 x11 hc12 x13 x14 x15 x16 x17 x18 x19 => ?_⟩
  exfalso
  have hn0 : n ≠ 0 := h.2.ne'
  have hsimple : ∀ r ∈ n.primeFactors, r ≠ 2 → r ≠ 3 → n.factorization r = 1 := by
    intro r hr hr2 hr3
    have hrp := Nat.prime_of_mem_primeFactors hr
    have hpos := hrp.factorization_pos_of_dvd hn0 (Nat.dvd_of_mem_primeFactors hr)
    have : ¬ 2 ≤ n.factorization r := fun he' =>
      hr3 ((hiff r).1 ⟨hrp, hr2, (hrp.pow_dvd_iff_le_factorization hn0).2 he'⟩)
    exact Nat.le_antisymm (Nat.le_of_lt_succ (Nat.not_le.1 this)) hpos
  have h3n : 3 ∣ n := (dvd_pow_self 3 (by norm_num : 2 ≠ 0)).trans ((hiff 3).2 rfl).2.2
  have h3pf : 3 ∈ n.primeFactors := Nat.mem_primeFactors.2 ⟨Nat.prime_three, h3n, hn0⟩
  have ha : n.factorization 2 = padicValNat 2 n := Nat.factorization_def n Nat.prime_two
  obtain ⟨hP, E⟩ := kernel_balance_one h h3pf (by norm_num) hsimple
  have hD : n.factorization 2 % (2 * 9714988) = 9714988 := by
    rw [ha]
    exact OMA.Helpers.cls_9714988 hc12 hc10 hc6
  exact OMA.Helpers.k_d9714988 hP E (two_pow_add_one_dvd_of_odd_mul (d := 9714988) hD)
