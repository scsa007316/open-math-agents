import OMAReductions.R_oeis_a078611_R2_H1_R1
import Mathlib
open Bool (and_eq_true)
open List (range)

namespace N3A078611H3

def nd (k : ℕ) : ℕ → ℕ → Bool
  | d, 0 => decide (k < d * d)
  | d, f + 1 => if k < d * d then true else (decide (k % d ≠ 0) && nd k (d + 1) f)

theorem nd_true (k : ℕ) : ∀ f d, nd k d f = true →
    ∀ e, d ≤ e → e * e ≤ k → k % e ≠ 0 := by
  intro f
  induction f with
  | zero =>
    intro d h e hde hek
    rw [nd, decide_eq_true_eq] at h
    have : d * d ≤ e * e := Nat.mul_le_mul hde hde
    omega
  | succ f ih =>
    intro d h e hde hek
    rw [nd] at h
    by_cases hc : k < d * d
    · exfalso
      have : d * d ≤ e * e := Nat.mul_le_mul hde hde
      omega
    · rw [if_neg hc, and_eq_true, decide_eq_true_eq] at h
      rcases Nat.lt_or_ge d e with hlt | hge
      · exact ih (d + 1) h.2 e hlt hek
      · have hd : e = d := by omega
        rw [hd]
        exact h.1

def isP (k : ℕ) : Bool := decide (2 ≤ k) && nd k 2 2000

theorem isP_prime {k : ℕ} (h : isP k = true) : k.Prime := by
  rw [isP, and_eq_true, decide_eq_true_eq] at h
  obtain ⟨h1, h2⟩ := h
  by_contra hp
  have hm := Nat.minFac_prime (show k ≠ 1 by omega)
  have hsq := Nat.minFac_sq_le_self (show 0 < k by omega) hp
  have hsq' : k.minFac * k.minFac ≤ k := by rw [← pow_two]; exact hsq
  exact nd_true k 2000 2 h2 k.minFac hm.two_le hsq'
    (Nat.mod_eq_zero_of_dvd (Nat.minFac_dvd k))

def hasF (k : ℕ) : Bool :=
  (range 4000).any (fun d => decide (2 ≤ d) && decide (d < k) && decide (k % d = 0))

theorem hasF_spec {k : ℕ} (h : hasF k = true) : ¬ k.Prime := by
  intro hk
  rw [hasF, List.any_eq_true] at h
  obtain ⟨d, -, hd⟩ := h
  simp only [and_eq_true, decide_eq_true_eq] at hd
  obtain ⟨⟨h2, hlt⟩, hmod⟩ := hd
  rcases hk.eq_one_or_self_of_dvd d (Nat.dvd_of_mod_eq_zero hmod) with h | h <;> omega

def good (p : ℕ) : Bool :=
  decide (p % 4 ≠ 1) || hasF p ||
    (range 280).any (fun k => decide (0 < k) && decide (k < p) && isP (p - k) && isP (p + k))

theorem good_spec {p : ℕ} (h : good p = true) : p % 4 ≠ 1 ∨ ¬ p.Prime ∨
    ∃ k : ℕ, 0 < k ∧ k < p ∧ (p - k).Prime ∧ (p + k).Prime := by
  rw [good, Bool.or_eq_true, Bool.or_eq_true, List.any_eq_true] at h
  rcases h with (h | h) | ⟨k, -, hk⟩
  · exact Or.inl (of_decide_eq_true h)
  · exact Or.inr (Or.inl (hasF_spec h))
  · simp only [and_eq_true, decide_eq_true_eq] at hk
    obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := hk
    exact Or.inr (Or.inr ⟨k, h1, h2, isP_prime h3, isP_prime h4⟩)

def allGood (a : ℕ) : ℕ → Bool
  | 0 => true
  | l + 1 => good a && allGood (a + 1) l

theorem allGood_spec : ∀ l a, allGood a l = true → ∀ n, a ≤ n → n < a + l → good n = true := by
  intro l
  induction l with
  | zero => intro a _ n h1 h2; omega
  | succ l ih =>
    intro a h n h1 h2
    rw [allGood, and_eq_true] at h
    rcases Nat.eq_or_lt_of_le h1 with he | hlt
    · rw [← he]; exact h.1
    · exact ih (a + 1) h.2 n hlt (by omega)

theorem ckd1 (ν0 : _) (h : allGood ν0 300 = true := by decide +kernel) :
    allGood ν0 300 = true := h

def c0 := ckd1 6001

def c1 := ckd1 6301

def c2 := ckd1 6601

def c3 := ckd1 6901

def c4 := ckd1 7201

def c5 := ckd1 7501

def c6 := ckd1 7801

def c7 := ckd1 8101

def c8 := ckd1 8401

def c9 := ckd1 8701

theorem all : ∀ n, 6001 ≤ n → n ≤ 9000 → good n = true := by
  intro n h1 h2
  by_cases h0 : n < 6301
  · exact allGood_spec 300 6001 c0 n (by omega) (by omega)
  by_cases h1 : n < 6601
  · exact allGood_spec 300 6301 c1 n (by omega) (by omega)
  by_cases h2 : n < 6901
  · exact allGood_spec 300 6601 c2 n (by omega) (by omega)
  by_cases h3 : n < 7201
  · exact allGood_spec 300 6901 c3 n (by omega) (by omega)
  by_cases h4 : n < 7501
  · exact allGood_spec 300 7201 c4 n (by omega) (by omega)
  by_cases h5 : n < 7801
  · exact allGood_spec 300 7501 c5 n (by omega) (by omega)
  by_cases h6 : n < 8101
  · exact allGood_spec 300 7801 c6 n (by omega) (by omega)
  by_cases h7 : n < 8401
  · exact allGood_spec 300 8101 c7 n (by omega) (by omega)
  by_cases h8 : n < 8701
  · exact allGood_spec 300 8401 c8 n (by omega) (by omega)
  exact allGood_spec 300 8701 c9 n (by omega) (by omega)

end N3A078611H3

theorem OMA.solution : OMA.R_oeis_a078611_R2_H1_R1.H3 := by
  intro p h1 h2 h4 hp h3
  rcases N3A078611H3.good_spec (N3A078611H3.all p (by omega) h2) with h | h | h
  · exact absurd h4 h
  · exact absurd hp h
  · exact h
