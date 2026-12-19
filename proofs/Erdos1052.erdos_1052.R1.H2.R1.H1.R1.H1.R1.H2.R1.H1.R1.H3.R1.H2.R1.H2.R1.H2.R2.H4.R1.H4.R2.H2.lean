import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H2_R1_H2_R1_H2_R2_H4_R1_H4_R2
import Mathlib
open List (mem_nil_iff)
open Finset

-- Step Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H2.R1.H1.R1.H3.R1.H2.R1.H2.R1.H2.R2.H4.R1.H4.R2.H2: hypothesis H2 of reduction Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H2.R1.H1.R1.H3.R1.H2.R1.H2.R1.H2.R2.H4.R1.H4.R2
-- The class is empty, so A = 0 works: a is an odd multiple of 1192, so 2^1192 + 1 divides 2^a + 1.
-- Forced simple primes of n: 4911038083507045127173 <- 127686990171183173306497 <- 255373980342366346612993 (prime factor of 2^1192 + 1).
-- Contradiction: 29 ^ 2 divides 4911038083507045127173 + 1, while every odd prime other than 3 occurs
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

theorem castPow (p a e : ℕ) (hp : 1 < p) (he : e < 256 ^ 11) :
    (a : ZMod p) ^ e = 1 ↔ powMod p 11 a e = 1 := by
  rw [powMod_eq p a 11 e he, ← Nat.cast_pow, ← Nat.cast_one (R := ZMod p), ZMod.natCast_eq_natCast_iff]
  change a ^ e % p = 1 % p ↔ _
  rw [Nat.mod_eq_of_lt hp]

/-- A Lucas certificate checked by the kernel; `l` lists the prime powers of `p - 1`. -/
theorem lucasN (p a : ℕ) (l : List (ℕ × ℕ)) (hfac : ∀ q ∈ l, q.1.Prime := by
      simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true]
      norm_num)
    (hp : 1 < p := by norm_num) (hb : p < 256 ^ 11 := by norm_num)
    (hprod : p - 1 = (l.map fun q => q.1 ^ q.2).prod := by decide +kernel)
    (hmain : powMod p 11 a (p - 1) = 1 := by decide +kernel)
    (hsub : l.all (fun q => powMod p 11 a ((p - 1) / q.1) != 1) = true := by decide +kernel) :
    p.Prime := by
  refine lucas_primality p a ((castPow p a _ hp (by omega)).2 hmain) fun q hq hd => ?_
  rw [hprod] at hd
  obtain ⟨_, hy, hqx⟩ := (Prime.dvd_prod_iff hq.prime).1 hd
  obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hy
  obtain rfl := (Nat.prime_dvd_prime_iff_eq hq (hfac x hx)).1 (hq.dvd_of_dvd_pow hqx)
  have := Nat.div_le_self (p - 1) x.1
  rw [ne_eq, castPow p a _ hp (by omega)]
  simpa using (List.all_eq_true.1 hsub) x hx

theorem prime_286314449 : Nat.Prime 286314449 :=
  lucasN 286314449 3 [(2, 4), (7, 4), (29, 1), (257, 1)]

theorem prime_17599749180031 : Nat.Prime 17599749180031 :=
  lucasN 17599749180031 3 [(2, 1), (3, 2), (5, 1), (683, 1), (286314449, 1)]
    fun q hq => by simp only [List.mem_cons, mem_nil_iff, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl | rfl <;> first | exact prime_286314449 | norm_num

theorem prime_255373980342366346612993 : Nat.Prime 255373980342366346612993 :=
  lucasN 255373980342366346612993 5 [(2, 8), (3, 3), (73, 1), (149, 1), (193, 1), (17599749180031, 1)]
    fun q hq => by simp only [List.mem_cons, mem_nil_iff, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact prime_17599749180031 | norm_num

theorem prime_127686990171183173306497 : Nat.Prime 127686990171183173306497 :=
  lucasN 127686990171183173306497 5 [(2, 7), (3, 3), (73, 1), (149, 1), (193, 1), (17599749180031, 1)]
    fun q hq => by simp only [List.mem_cons, mem_nil_iff, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact prime_17599749180031 | norm_num

theorem prime_222830857 : Nat.Prime 222830857 :=
  lucasN 222830857 5 [(2, 3), (3, 2), (3094873, 1)]

theorem prime_13369851421 : Nat.Prime 13369851421 :=
  lucasN 13369851421 6 [(2, 2), (3, 1), (5, 1), (222830857, 1)]
    fun q hq => by simp only [List.mem_cons, mem_nil_iff, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl <;> first | exact prime_222830857 | norm_num

theorem prime_1443943953469 : Nat.Prime 1443943953469 :=
  lucasN 1443943953469 2 [(2, 2), (3, 3), (13369851421, 1)]
    fun q hq => by simp only [List.mem_cons, mem_nil_iff, or_false] at hq; rcases hq with rfl | rfl | rfl <;> first | exact prime_13369851421 | norm_num

theorem prime_11060896584475326863 : Nat.Prime 11060896584475326863 :=
  lucasN 11060896584475326863 5 [(2, 1), (7, 1), (13, 1), (42089, 1), (1443943953469, 1)]
    fun q hq => by simp only [List.mem_cons, mem_nil_iff, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl | rfl <;> first | exact prime_1443943953469 | norm_num

theorem prime_4911038083507045127173 : Nat.Prime 4911038083507045127173 :=
  lucasN 4911038083507045127173 2 [(2, 2), (3, 1), (37, 1), (11060896584475326863, 1)]
    fun q hq => by simp only [List.mem_cons, mem_nil_iff, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl <;> first | exact prime_11060896584475326863 | norm_num

/-- `a` is not an odd multiple of `1192` when a power of `3` is the only repeated odd prime power. -/
theorem k_d1192 {m e : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 3 ^ e) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ e * ∏ p ∈ P, p)
    (hd : 2 ^ 1192 + 1 ∣ 2 ^ m + 1) : False := by
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ e → c ∈ ({3} : Finset ℕ) :=
    prime_dvd_prime_pow (by norm_num)
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (mem_singleton.1 h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  rw [show (2 : ℕ) ^ 1192 = (2 ^ 200) ^ 5 * 2 ^ 192 by rw [← pow_mul, ← pow_add]] at hd
  have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 5 * 2 ^ 192 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g255373980342366346612993 : 255373980342366346612993 ∈ P :=
    S2 255373980342366346612993 prime_255373980342366346612993 (by norm_num) (hnz (by norm_num)) (R 255373980342366346612993 (by norm_num))
  have g127686990171183173306497 : 127686990171183173306497 ∈ P :=
    S1 127686990171183173306497 prime_127686990171183173306497 (by norm_num) (hnz (by norm_num)) 255373980342366346612993 g255373980342366346612993 (by norm_num)
  have g4911038083507045127173 : 4911038083507045127173 ∈ P :=
    S1 4911038083507045127173 prime_4911038083507045127173 (by norm_num) (hnz (by norm_num)) 127686990171183173306497 g127686990171183173306497 (by norm_num)
  exact S6 29 (by norm_num) (by norm_num) (hnz (by norm_num)) 4911038083507045127173 g4911038083507045127173 (by norm_num)

end OMA.Helpers

theorem OMA.solution :
    OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H2_R1_H2_R1_H2_R2_H4_R1_H4_R2.H2 := by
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
  have hD : n.factorization 2 % (2 * 1192) = 1192 := by
    rw [ha]
    exact hcls
  exact OMA.Helpers.k_d1192 hP E (two_pow_add_one_dvd_of_odd_mul (d := 1192) hD)
