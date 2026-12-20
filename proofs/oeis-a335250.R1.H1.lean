import OMAReductions.R_oeis_a335250_R1
open Nat

-- Step oeis-a335250.R1.H1: 2 * G (2 * 11749) = G (4 * 11749), i.e. 2 * 174 = 348.
-- A trial-division primality test, proved equivalent to Nat.Prime, lets the kernel count both sides.

namespace OMA_a335250_H1

open Finset

/-- `noDiv n k d`: no `m` with `d ≤ m`, `m * m ≤ n` divides `n` (with fuel `k`). -/
def noDiv (n : ℕ) : ℕ → ℕ → Bool
  | 0, _ => true
  | k + 1, d => if n < d * d then true else if n % d = 0 then false else noDiv n k (d + 1)

lemma noDiv_iff (n : ℕ) : ∀ k d : ℕ, n < (d + k) * (d + k) →
    (noDiv n k d = true ↔ ∀ m, d ≤ m → m * m ≤ n → ¬ m ∣ n) := by
  intro k
  induction k with
  | zero =>
    intro d hd
    simp only [noDiv, true_iff]
    intro m hm hmn
    have : d * d ≤ m * m := Nat.mul_le_mul hm hm
    simp at hd
    omega
  | succ k ih =>
    intro d hd
    simp only [noDiv]
    by_cases h1 : n < d * d
    · simp only [h1, if_true, true_iff]
      intro m hm hmn
      have : d * d ≤ m * m := Nat.mul_le_mul hm hm
      omega
    · simp only [h1, if_false]
      by_cases h2 : n % d = 0
      · simp only [h2, if_true, Bool.false_eq_true, false_iff, not_forall, not_not]
        exact ⟨d, le_rfl, by omega, dvd_of_mod_eq_zero h2⟩
      · simp only [h2, if_false]
        rw [ih (d + 1) (by rw [show d + 1 + k = d + (k + 1) by omega]; exact hd)]
        constructor
        · intro h m hm hmn hdvd
          rcases Nat.eq_or_lt_of_le hm with rfl | hlt
          · exact h2 (mod_eq_zero_of_dvd hdvd)
          · exact h m hlt hmn hdvd
        · intro h m hm hmn
          exact h m (by omega) hmn

/-- Fast primality test. -/
def isPrimeB (n : ℕ) : Bool := decide (2 ≤ n) && noDiv n n 2

lemma isPrimeB_iff (n : ℕ) : isPrimeB n = true ↔ n.Prime := by
  rw [prime_def_le_sqrt]
  simp only [isPrimeB, Bool.and_eq_true, decide_eq_true_eq]
  constructor
  · rintro ⟨h2, h⟩
    refine ⟨h2, fun m hm hms => ?_⟩
    exact (noDiv_iff n n 2 (by nlinarith)).1 h m hm (le_sqrt.1 hms)
  · rintro ⟨h2, h⟩
    refine ⟨h2, (noDiv_iff n n 2 (by nlinarith)).2 fun m hm hmn => h m hm (le_sqrt.2 hmn)⟩

/-- Bool indicator of a Goldbach pair (p, n - p) with p ≤ n - p, both odd primes. -/
def g (n p : ℕ) : ℕ :=
  if (decide (p ≤ n - p) && p != 2 && (n - p) != 2 && isPrimeB p && isPrimeB (n - p)) then 1 else 0

lemma G_eq_sum (n : ℕ) : OMA.S_oeis_a335250.G n = ∑ p ∈ Ico 0 (n + 1), g n p := by
  unfold OMA.S_oeis_a335250.G
  rw [← range_eq_Ico, card_filter]
  apply sum_congr rfl
  intro p _
  unfold g
  simp only [Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne, ne_eq, isPrimeB_iff]
  split_ifs with h1 h2 h2 <;> first | rfl | (exfalso; tauto)

theorem ckd1 (ν0 : _) (ν1 : _) (ν2 : _) (ν3 : _) (h : ∑ p ∈ Ico ν0 ν1, g ν2 p = ν3 := by decide +kernel) :
    ∑ p ∈ Ico ν0 ν1, g ν2 p = ν3 := h

def cA_0 := ckd1 0 2000 23498 31
def cA_1 := ckd1 2000 4000 23498 33
def cA_2 := ckd1 4000 6000 23498 30
def cA_3 := ckd1 6000 8000 23498 25
def cA_4 := ckd1 8000 10000 23498 36
def cA_5 := ckd1 10000 12000 23498 19
def cA_6 := ckd1 12000 14000 23498 0
def cA_7 := ckd1 14000 16000 23498 0
def cA_8 := ckd1 16000 18000 23498 0
def cA_9 := ckd1 18000 20000 23498 0
def cA_10 := ckd1 20000 22000 23498 0
def cA_11 := ckd1 22000 23499 23498 0
lemma totalA : ∑ p ∈ Ico 0 23499, g 23498 p = 174 := by
  rw [← sum_Ico_consecutive _ (show 0 ≤ 2000 by norm_num) (show 2000 ≤ 23499 by norm_num), cA_0, ← sum_Ico_consecutive _ (show 2000 ≤ 4000 by norm_num) (show 4000 ≤ 23499 by norm_num), cA_1, ← sum_Ico_consecutive _ (show 4000 ≤ 6000 by norm_num) (show 6000 ≤ 23499 by norm_num), cA_2, ← sum_Ico_consecutive _ (show 6000 ≤ 8000 by norm_num) (show 8000 ≤ 23499 by norm_num), cA_3, ← sum_Ico_consecutive _ (show 8000 ≤ 10000 by norm_num) (show 10000 ≤ 23499 by norm_num), cA_4, ← sum_Ico_consecutive _ (show 10000 ≤ 12000 by norm_num) (show 12000 ≤ 23499 by norm_num), cA_5, ← sum_Ico_consecutive _ (show 12000 ≤ 14000 by norm_num) (show 14000 ≤ 23499 by norm_num), cA_6, ← sum_Ico_consecutive _ (show 14000 ≤ 16000 by norm_num) (show 16000 ≤ 23499 by norm_num), cA_7, ← sum_Ico_consecutive _ (show 16000 ≤ 18000 by norm_num) (show 18000 ≤ 23499 by norm_num), cA_8, ← sum_Ico_consecutive _ (show 18000 ≤ 20000 by norm_num) (show 20000 ≤ 23499 by norm_num), cA_9, ← sum_Ico_consecutive _ (show 20000 ≤ 22000 by norm_num) (show 22000 ≤ 23499 by norm_num), cA_10, cA_11]
  norm_num

def cB_0 := ckd1 0 2000 46996 38
def cB_1 := ckd1 2000 4000 46996 34
def cB_2 := ckd1 4000 6000 46996 34
def cB_3 := ckd1 6000 8000 46996 33
def cB_4 := ckd1 8000 10000 46996 24
def cB_5 := ckd1 10000 12000 46996 32
def cB_6 := ckd1 12000 14000 46996 29
def cB_7 := ckd1 14000 16000 46996 31
def cB_8 := ckd1 16000 18000 46996 28
def cB_9 := ckd1 18000 20000 46996 21
def cB_10 := ckd1 20000 22000 46996 25
def cB_11 := ckd1 22000 24000 46996 19
def cB_12 := ckd1 24000 26000 46996 0
def cB_13 := ckd1 26000 28000 46996 0
def cB_14 := ckd1 28000 30000 46996 0
def cB_15 := ckd1 30000 32000 46996 0
def cB_16 := ckd1 32000 34000 46996 0
def cB_17 := ckd1 34000 36000 46996 0
def cB_18 := ckd1 36000 38000 46996 0
def cB_19 := ckd1 38000 40000 46996 0
def cB_20 := ckd1 40000 42000 46996 0
def cB_21 := ckd1 42000 44000 46996 0
def cB_22 := ckd1 44000 46000 46996 0
def cB_23 := ckd1 46000 46997 46996 0
lemma totalB : ∑ p ∈ Ico 0 46997, g 46996 p = 348 := by
  rw [← sum_Ico_consecutive _ (show 0 ≤ 2000 by norm_num) (show 2000 ≤ 46997 by norm_num), cB_0, ← sum_Ico_consecutive _ (show 2000 ≤ 4000 by norm_num) (show 4000 ≤ 46997 by norm_num), cB_1, ← sum_Ico_consecutive _ (show 4000 ≤ 6000 by norm_num) (show 6000 ≤ 46997 by norm_num), cB_2, ← sum_Ico_consecutive _ (show 6000 ≤ 8000 by norm_num) (show 8000 ≤ 46997 by norm_num), cB_3, ← sum_Ico_consecutive _ (show 8000 ≤ 10000 by norm_num) (show 10000 ≤ 46997 by norm_num), cB_4, ← sum_Ico_consecutive _ (show 10000 ≤ 12000 by norm_num) (show 12000 ≤ 46997 by norm_num), cB_5, ← sum_Ico_consecutive _ (show 12000 ≤ 14000 by norm_num) (show 14000 ≤ 46997 by norm_num), cB_6, ← sum_Ico_consecutive _ (show 14000 ≤ 16000 by norm_num) (show 16000 ≤ 46997 by norm_num), cB_7, ← sum_Ico_consecutive _ (show 16000 ≤ 18000 by norm_num) (show 18000 ≤ 46997 by norm_num), cB_8, ← sum_Ico_consecutive _ (show 18000 ≤ 20000 by norm_num) (show 20000 ≤ 46997 by norm_num), cB_9, ← sum_Ico_consecutive _ (show 20000 ≤ 22000 by norm_num) (show 22000 ≤ 46997 by norm_num), cB_10, ← sum_Ico_consecutive _ (show 22000 ≤ 24000 by norm_num) (show 24000 ≤ 46997 by norm_num), cB_11, ← sum_Ico_consecutive _ (show 24000 ≤ 26000 by norm_num) (show 26000 ≤ 46997 by norm_num), cB_12, ← sum_Ico_consecutive _ (show 26000 ≤ 28000 by norm_num) (show 28000 ≤ 46997 by norm_num), cB_13, ← sum_Ico_consecutive _ (show 28000 ≤ 30000 by norm_num) (show 30000 ≤ 46997 by norm_num), cB_14, ← sum_Ico_consecutive _ (show 30000 ≤ 32000 by norm_num) (show 32000 ≤ 46997 by norm_num), cB_15, ← sum_Ico_consecutive _ (show 32000 ≤ 34000 by norm_num) (show 34000 ≤ 46997 by norm_num), cB_16, ← sum_Ico_consecutive _ (show 34000 ≤ 36000 by norm_num) (show 36000 ≤ 46997 by norm_num), cB_17, ← sum_Ico_consecutive _ (show 36000 ≤ 38000 by norm_num) (show 38000 ≤ 46997 by norm_num), cB_18, ← sum_Ico_consecutive _ (show 38000 ≤ 40000 by norm_num) (show 40000 ≤ 46997 by norm_num), cB_19, ← sum_Ico_consecutive _ (show 40000 ≤ 42000 by norm_num) (show 42000 ≤ 46997 by norm_num), cB_20, ← sum_Ico_consecutive _ (show 42000 ≤ 44000 by norm_num) (show 44000 ≤ 46997 by norm_num), cB_21, ← sum_Ico_consecutive _ (show 44000 ≤ 46000 by norm_num) (show 46000 ≤ 46997 by norm_num), cB_22, cB_23]
  norm_num

end OMA_a335250_H1

theorem OMA.solution : OMA.R_oeis_a335250_R1.H1 := by
  refine ⟨by norm_num, ?_⟩
  show 2 * OMA.S_oeis_a335250.G (2 * 11749) = OMA.S_oeis_a335250.G (4 * 11749)
  rw [show 2 * 11749 = 23498 by norm_num, show 4 * 11749 = 46996 by norm_num,
    OMA_a335250_H1.G_eq_sum, OMA_a335250_H1.G_eq_sum, OMA_a335250_H1.totalA, OMA_a335250_H1.totalB]
