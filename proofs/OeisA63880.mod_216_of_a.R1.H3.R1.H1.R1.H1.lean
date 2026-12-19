import OMAReductions.R_OeisA63880_mod_216_of_a_R1_H3_R1_H1_R1
open ArithmeticFunction (sigma_one_apply)
open Finset

-- Step OeisA63880.mod_216_of_a.R1.H3.R1.H1.R1.H1
-- Parity: an odd square has an odd number of divisors, all odd, so its divisor sum is odd;
-- hence 7 * sigma is odd while 10 * usigma is even.

namespace OMA.OddSquareSigmaH1

theorem odd_sigma_of_odd_square {t : ℕ} (ho : Odd t) (hs : IsSquare t) :
    Odd (ArithmeticFunction.sigma 1 t) := by
  obtain ⟨r, rfl⟩ := hs
  have hr : r ≠ 0 := by grind
  have hfil : (r * r).divisors.filter Odd = (r * r).divisors := by grind [filter_true_of_mem, Odd.of_dvd_nat]
  rw [sigma_one_apply, odd_sum_iff_odd_card_odd, hfil, Nat.card_divisors (mul_ne_zero hr hr)]
  refine prod_induction _ Odd (fun _ _ => Odd.mul) odd_one fun p _ => ⟨r.factorization p, ?_⟩
  simp [Nat.factorization_mul hr hr]
  ring

end OMA.OddSquareSigmaH1

theorem OMA.solution : OMA.R_OeisA63880_mod_216_of_a_R1_H3_R1_H1_R1.H1 := by
  intro t ho _ _ _ hs heq
  obtain ⟨k, hk⟩ := OddSquareSigmaH1.odd_sigma_of_odd_square ho hs
  omega
