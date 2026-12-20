import OMAReductions.R_oeis_a066881_R1
import Mathlib
open Nat (totient_prime)
open Finset (range)

namespace OMA.A066881aux

open ArithmeticFunction

theorem sm {a b : ℕ} (h : Nat.Coprime a b) : sigma 1 (a * b) = sigma 1 a * sigma 1 b :=
  isMultiplicative_sigma.map_mul_of_coprime h

theorem spp {p : ℕ} (i : ℕ) (hp : p.Prime) :
    sigma 1 (p ^ i) = ∑ k ∈ range (i + 1), p ^ k :=
  sigma_one_apply_prime_pow hp

theorem ckd1 (ν0 : _) (h : Nat.Prime ν0 := by norm_num) :
    Nat.Prime ν0 := h

def p271 := ckd1 271
def p449 := ckd1 449
def p191 := ckd1 191
def p1301 := ckd1 1301
def p4159 := ckd1 4159
def p5 := ckd1 5
def p7 := ckd1 7
def p11 := ckd1 11
def p13 := ckd1 13
def p19 := ckd1 19

/-! ### m = 4, k = 121679 = 271 * 449 -/

theorem t4 : Nat.totient 121679 = 120960 := by
  rw [show (121679 : ℕ) = 271 * 449 by norm_num, Nat.totient_mul,
    totient_prime p271, totient_prime p449]
  decide +kernel

theorem s4a : sigma 1 120960 = 489600 := by
  rw [show (120960 : ℕ) = 2 ^ 7 * (3 ^ 3 * (5 ^ 1 * 7 ^ 1)) by norm_num, sm, sm, sm,
    spp 7 Nat.prime_two, spp 3 Nat.prime_three, spp 1 p5, spp 1 p7]
  · decide +kernel
  all_goals decide +kernel

theorem s4b : sigma 1 121679 = 122400 := by
  rw [show (121679 : ℕ) = 271 ^ 1 * 449 ^ 1 by norm_num, sm, spp 1 p271, spp 1 p449]
  · decide +kernel
  all_goals decide +kernel

/-! ### m = 5, k = 1033474069 = 191 * 1301 * 4159 -/

theorem t5 : Nat.totient 1033474069 = 1027026000 := by
  rw [show (1033474069 : ℕ) = 191 * (1301 * 4159) by norm_num, Nat.totient_mul,
    Nat.totient_mul, totient_prime p191, totient_prime p1301, totient_prime p4159]
  all_goals decide +kernel

theorem s5a : sigma 1 1027026000 = 5199667200 := by
  rw [show (1027026000 : ℕ)
      = 2 ^ 4 * (3 ^ 3 * (5 ^ 3 * (7 ^ 1 * (11 ^ 1 * (13 ^ 1 * 19 ^ 1))))) by norm_num,
    sm, sm, sm, sm, sm, sm,
    spp 4 Nat.prime_two, spp 3 Nat.prime_three, spp 3 p5, spp 1 p7, spp 1 p11, spp 1 p13,
    spp 1 p19]
  · decide +kernel
  all_goals decide +kernel

theorem s5b : sigma 1 1033474069 = 1039933440 := by
  rw [show (1033474069 : ℕ) = 191 ^ 1 * (1301 ^ 1 * 4159 ^ 1) by norm_num, sm, sm,
    spp 1 p191, spp 1 p1301, spp 1 p4159]
  · decide +kernel
  all_goals decide +kernel

end OMA.A066881aux

open ArithmeticFunction OMA.A066881aux in
theorem OMA.solution : OMA.R_oeis_a066881_R1.H1 := by
  intro m hm h1
  interval_cases m
  · exact ⟨1, le_refl 1, by decide +kernel⟩
  · exact ⟨13, by norm_num, by decide +kernel⟩
  · exact ⟨181, by norm_num, by decide +kernel⟩
  · exact ⟨121679, by norm_num, by rw [t4, s4a, s4b]⟩
  · exact ⟨1033474069, by norm_num, by rw [t5, s5a, s5b]⟩
