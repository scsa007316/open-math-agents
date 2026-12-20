import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R2_H2_R2_H2_R1_H1_R1
import Mathlib.NumberTheory.LucasPrimality
import Mathlib.Tactic
open List
open Finset

-- An odd multiple of 128 in the exponent of 23 forces 53 into the excluded range.
-- The ambient reduction and its small-prime exclusion are due to 7fff-zip.
-- FactorDB records the factor of 23^128+1 (https://factordb.com/index.php?id=1100000000008439480).
-- Both divisibility and primality are checked in Lean below.
namespace Whalen23Exponent128

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1

set_option maxHeartbeats 2000000 in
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

theorem castPow (p a e : ℕ) (hp : 1 < p) (he : e < 256 ^ 7) :
    (a : ZMod p) ^ e = 1 ↔ powMod p 7 a e = 1 := by
  rw [powMod_eq p a 7 e he, ← Nat.cast_pow, ← Nat.cast_one (R := ZMod p), ZMod.natCast_eq_natCast_iff]
  change a ^ e % p = 1 % p ↔ _
  rw [Nat.mod_eq_of_lt hp]

/-- A Lucas certificate checked by the kernel; `l` lists the prime powers of `p - 1`. -/
theorem lucasN (p a : ℕ) (l : List (ℕ × ℕ)) (hfac : ∀ q ∈ l, q.1.Prime := by
      simp only [List.forall_mem_cons, not_mem_nil, IsEmpty.forall_iff, implies_true, and_true]
      norm_num)
    (hp : 1 < p := by norm_num) (hb : p < 256 ^ 7 := by norm_num)
    (hprod : p - 1 = (l.map fun q => q.1 ^ q.2).prod := by decide +kernel)
    (hmain : powMod p 7 a (p - 1) = 1 := by decide +kernel)
    (hsub : l.all (fun q => powMod p 7 a ((p - 1) / q.1) != 1) = true := by decide +kernel) :
    p.Prime := by
  refine lucas_primality p a ((castPow p a _ hp (by omega)).2 hmain) fun q hq hd => ?_
  rw [hprod] at hd
  obtain ⟨_, hy, hqx⟩ := (Prime.dvd_prod_iff hq.prime).1 hd
  obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hy
  obtain rfl := (Nat.prime_dvd_prime_iff_eq hq (hfac x hx)).1 (hq.dvd_of_dvd_pow hqx)
  have := Nat.div_le_self (p - 1) x.1
  rw [ne_eq, castPow p a _ hp (by omega)]
  simpa using (all_eq_true.1 hsub) x hx

private theorem certificate_prime : Nat.Prime 179130288069377 :=
  lucasN 179130288069377 3 [(2, 8), (7, 1), (3313, 1), (3919, 1), (7699, 1)]

private theorem close_factor {n r q : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hr : r.Prime) (hrn : r ∣ n) (hq : q.Prime) (hq2 : ¬q ∣ 2)
    (hd : q ∣ 1 + r ^ n.factorization r) : q ∣ n := by
  have hrmem := Nat.mem_primeFactors.2 ⟨hr, hrn, h.2.ne'⟩
  have hprod := hd.trans (dvd_prod_of_mem (fun t => 1 + t ^ n.factorization t) hrmem)
  rw [prod_eq_two_mul h] at hprod
  exact (hq.dvd_mul.1 hprod).resolve_left hq2

theorem no_candidate {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hu : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 23)
    (he : n.factorization 23 % 256 = 128) : 53 ∣ n := by
  have hsquare := ((hu 23).2 rfl).2.2
  have h23n : 23 ∣ n := (show 23 ∣ 23^2 by decide).trans hsquare
  have hforce : 179130288069377 ∣ 1 + 23 ^ n.factorization 23 :=
    (show 179130288069377 ∣ 1 + 23 ^ 128 by decide +kernel).trans
      (one_add_pow_dvd_of_odd_mul (e0 := 128) he)
  have hqn := close_factor h (by decide : Nat.Prime 23) h23n certificate_prime (by decide) hforce
  have hlo := certificate_prime.factorization_pos_of_dvd h.2.ne' hqn
  have hhi : ¬2 ≤ n.factorization 179130288069377 := by
    intro hh
    have eq := (hu 179130288069377).1
      ⟨certificate_prime, by decide, (certificate_prime.pow_dvd_iff_le_factorization h.2.ne').2 hh⟩
    omega
  have heq : n.factorization 179130288069377 = 1 := by omega
  apply close_factor h certificate_prime hqn (by decide : Nat.Prime 53) (by decide)
  rw [heq, pow_one]
  decide

end Whalen23Exponent128

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R2_H2_R2_H2_R1_H1_R1.H1 := by
  refine ⟨0, ?_⟩
  intro n h hu _ _ _ _ he _ _ _ _ _ _ hex
  exact False.elim (hex 53 (by decide) (by decide) (by decide)
    (Whalen23Exponent128.no_candidate h hu he))
