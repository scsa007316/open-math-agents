import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R2_H1_R1
import Mathlib
open Finset

-- Step Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H1.R1.H2.R1.H2.R1.H3.R1.H2.R1.H4.R1.H4.R2.H1.R1.H3: hypothesis H3 of reduction Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H1.R1.H2.R1.H2.R1.H3.R1.H2.R1.H4.R1.H4.R2.H1.R1
-- The class is empty, so A = 0 works: a is an odd multiple of 5288, so 2^5288 + 1 divides 2^a + 1.
-- Forced simple primes of n: 97 <- 193 <- 1426322779259222165921 (prime factor of 2^5288 + 1).
-- Contradiction: 7 ^ 2 divides 97 + 1, while every odd prime other than 3 occurs
-- exactly once on the left of the balance equation.

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (kernel_balance_one facts prime_dvd_prime_pow zmod_ne_one)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1 (two_pow_add_one_dvd_of_odd_mul)

namespace OMA.HelpersH3k661

theorem pne {p q e x : ℕ} {a : ZMod p} (he : (p - 1) / q = e := by norm_num)
    (h2 : a ^ e = ((x : ℕ) : ZMod p) := by (push_cast; reduce_mod_char)) (hx : x % p ≠ 1 % p := by norm_num) :
    a ^ ((p - 1) / q) ≠ 1 := by
  rw [he, h2]; exact zmod_ne_one hx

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

theorem castPow (p a e : ℕ) (hp : 1 < p) (he : e < 256 ^ 10) :
    (a : ZMod p) ^ e = 1 ↔ powMod p 10 a e = 1 := by
  rw [powMod_eq p a 10 e he, ← Nat.cast_pow, ← Nat.cast_one (R := ZMod p), ZMod.natCast_eq_natCast_iff]
  change a ^ e % p = 1 % p ↔ _
  rw [Nat.mod_eq_of_lt hp]

/-- A Lucas certificate checked by the kernel; `l` lists the prime powers of `p - 1`. -/
theorem lucasN (p a : ℕ) (l : List (ℕ × ℕ)) (hfac : ∀ q ∈ l, q.1.Prime := by
      simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true]
      norm_num)
    (hp : 1 < p := by norm_num) (hb : p < 256 ^ 10 := by norm_num)
    (hprod : p - 1 = (l.map fun q => q.1 ^ q.2).prod := by decide +kernel)
    (hmain : powMod p 10 a (p - 1) = 1 := by decide +kernel)
    (hsub : l.all (fun q => powMod p 10 a ((p - 1) / q.1) != 1) = true := by decide +kernel) :
    p.Prime := by
  refine lucas_primality p a ((castPow p a _ hp (by omega)).2 hmain) fun q hq hd => ?_
  rw [hprod] at hd
  obtain ⟨_, hy, hqx⟩ := (Prime.dvd_prod_iff hq.prime).1 hd
  obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hy
  obtain rfl := (Nat.prime_dvd_prime_iff_eq hq (hfac x hx)).1 (hq.dvd_of_dvd_pow hqx)
  have := Nat.div_le_self (p - 1) x.1
  rw [ne_eq, castPow p a _ hp (by omega)]
  simpa using (List.all_eq_true.1 hsub) x hx

theorem prime_666192972989 : Nat.Prime 666192972989 :=
  lucasN 666192972989 2 [(2, 2), (19, 1), (307, 1), (1039, 1), (27481, 1)]

theorem prime_13486410545189317 : Nat.Prime 13486410545189317 :=
  lucasN 13486410545189317 6 [(2, 2), (3, 1), (7, 1), (241, 1), (666192972989, 1)]
    fun q hq => by simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl | rfl <;> first | exact prime_666192972989 | norm_num

theorem prime_1426322779259222165921 : Nat.Prime 1426322779259222165921 :=
  lucasN 1426322779259222165921 3 [(2, 5), (5, 1), (661, 1), (13486410545189317, 1)]
    fun q hq => by simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl <;> first | exact prime_13486410545189317 | norm_num

/-- `a` is not an odd multiple of `5288` when a power of `3` is the only repeated odd prime power. -/
theorem no_class_5288 {m e : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 3 ^ e) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ e * ∏ p ∈ P, p)
    (hd : 2 ^ 5288 + 1 ∣ 2 ^ m + 1) : False := by
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ e → c ∈ ({3} : Finset ℕ) :=
    prime_dvd_prime_pow (by norm_num)
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (mem_singleton.1 h')
  obtain ⟨S1, S2, -, -, -, S6, -, -⟩ := facts hP hK E
  rw [show (2 : ℕ) ^ 5288 = (2 ^ 200) ^ 26 * 2 ^ 88 by rw [← pow_mul, ← pow_add]] at hd
  have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 26 * 2 ^ 88 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have gq : 1426322779259222165921 ∈ P :=
    S2 1426322779259222165921 prime_1426322779259222165921 (by norm_num) (hnz (by norm_num))
      (R 1426322779259222165921 (by norm_num))
  have g193 : 193 ∈ P :=
    S1 193 (by norm_num) (by norm_num) (hnz (by norm_num)) 1426322779259222165921 gq (by norm_num)
  have g97 : 97 ∈ P :=
    S1 97 (by norm_num) (by norm_num) (hnz (by norm_num)) 193 g193 (by norm_num)
  exact S6 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 97 g97 (by norm_num)

end OMA.HelpersH3k661

theorem OMA.solution :
    OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R2_H1_R1.H3 := by
  refine ⟨0, fun n h hiff hcls => ?_⟩
  exfalso
  have hn0 : n ≠ 0 := h.2.ne'
  have hsimple : ∀ r ∈ n.primeFactors, r ≠ 2 → r ≠ 3 → n.factorization r = 1 := by
    intro r hr hr2 hr3
    have hrp := Nat.prime_of_mem_primeFactors hr
    have hpos := hrp.factorization_pos_of_dvd hn0 (Nat.dvd_of_mem_primeFactors hr)
    have hlt : ¬ 2 ≤ n.factorization r := fun he' =>
      hr3 ((hiff r).1 ⟨hrp, hr2, (hrp.pow_dvd_iff_le_factorization hn0).2 he'⟩)
    omega
  have h3n : 3 ∣ n := (dvd_pow_self 3 (by norm_num : 2 ≠ 0)).trans ((hiff 3).2 rfl).2.2
  have h3pf : 3 ∈ n.primeFactors := Nat.mem_primeFactors.2 ⟨Nat.prime_three, h3n, hn0⟩
  have ha : n.factorization 2 = padicValNat 2 n := Nat.factorization_def n Nat.prime_two
  obtain ⟨hP, E⟩ := kernel_balance_one h h3pf (by norm_num) hsimple
  have hD : n.factorization 2 % (2 * 5288) = 5288 := by
    rw [ha]
    exact hcls
  exact OMA.HelpersH3k661.no_class_5288 hP E (two_pow_add_one_dvd_of_odd_mul (d := 5288) hD)
