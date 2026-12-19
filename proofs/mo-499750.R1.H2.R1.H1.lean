import OMAReductions.R_mo_499750_R1_H2_R1
open Nat

/-!
Finite verification of hypothesis H1 of reduction mo-499750.R1.H2.R1.

For every k with 78 < k < 438244 some odd prime p <= 73 satisfies p <= k % p + k / p % p
(the two lowest base-p digits of k sum to at least p). The local Giuga premise of H1 is not
needed. The check runs in the kernel (decide +kernel) over 44 chunks of at most 10000 values.
-/

namespace OMA.MO499750H1

/-- `w p k` holds when `p ≤ k % p + k / p % p`. -/
def w (p k : ℕ) : Bool := ble p (k % p + k / p % p)

/-- Some odd prime up to 73 is a witness for `k`. -/
def test (k : ℕ) : Bool :=
  w 3 k || (w 5 k || (w 7 k || (w 11 k || (w 13 k || (w 17 k || (
    w 19 k || (w 23 k || (w 29 k || (w 31 k || (w 37 k || (w 41 k || (
    w 43 k || (w 47 k || (w 53 k || (w 59 k || (w 61 k || (w 67 k || (
    w 71 k || (w 73 k)))))))))))))))))))

/-- `chk n k` tests `k, k + 1, ..., k + n - 1`. -/
def chk (n : ℕ) : ℕ → Bool :=
  rec (motive := fun _ => ℕ → Bool) (fun _ => true) (fun _ ih k => test k && ih (k + 1)) n

theorem chk_spec : ∀ n k, chk n k = true → ∀ j, k ≤ j → j < k + n → test j = true := by
  intro n
  induction n with
  | zero => intro k _ j h1 h2; omega
  | succ n ih =>
    intro k h j h1 h2
    have h' : (test k && chk n (k + 1)) = true := h
    rw [Bool.and_eq_true] at h'
    rcases Nat.eq_or_lt_of_le h1 with h3 | h3
    · subst h3; exact h'.1
    · exact ih (k + 1) h'.2 j h3 (by omega)

theorem chunk0 : chk 10000 79 = true := by decide +kernel
theorem chunk1 : chk 10000 10079 = true := by decide +kernel
theorem chunk2 : chk 10000 20079 = true := by decide +kernel
theorem chunk3 : chk 10000 30079 = true := by decide +kernel
theorem chunk4 : chk 10000 40079 = true := by decide +kernel
theorem chunk5 : chk 10000 50079 = true := by decide +kernel
theorem chunk6 : chk 10000 60079 = true := by decide +kernel
theorem chunk7 : chk 10000 70079 = true := by decide +kernel
theorem chunk8 : chk 10000 80079 = true := by decide +kernel
theorem chunk9 : chk 10000 90079 = true := by decide +kernel
theorem chunk10 : chk 10000 100079 = true := by decide +kernel
theorem chunk11 : chk 10000 110079 = true := by decide +kernel
theorem chunk12 : chk 10000 120079 = true := by decide +kernel
theorem chunk13 : chk 10000 130079 = true := by decide +kernel
theorem chunk14 : chk 10000 140079 = true := by decide +kernel
theorem chunk15 : chk 10000 150079 = true := by decide +kernel
theorem chunk16 : chk 10000 160079 = true := by decide +kernel
theorem chunk17 : chk 10000 170079 = true := by decide +kernel
theorem chunk18 : chk 10000 180079 = true := by decide +kernel
theorem chunk19 : chk 10000 190079 = true := by decide +kernel
theorem chunk20 : chk 10000 200079 = true := by decide +kernel
theorem chunk21 : chk 10000 210079 = true := by decide +kernel
theorem chunk22 : chk 10000 220079 = true := by decide +kernel
theorem chunk23 : chk 10000 230079 = true := by decide +kernel
theorem chunk24 : chk 10000 240079 = true := by decide +kernel
theorem chunk25 : chk 10000 250079 = true := by decide +kernel
theorem chunk26 : chk 10000 260079 = true := by decide +kernel
theorem chunk27 : chk 10000 270079 = true := by decide +kernel
theorem chunk28 : chk 10000 280079 = true := by decide +kernel
theorem chunk29 : chk 10000 290079 = true := by decide +kernel
theorem chunk30 : chk 10000 300079 = true := by decide +kernel
theorem chunk31 : chk 10000 310079 = true := by decide +kernel
theorem chunk32 : chk 10000 320079 = true := by decide +kernel
theorem chunk33 : chk 10000 330079 = true := by decide +kernel
theorem chunk34 : chk 10000 340079 = true := by decide +kernel
theorem chunk35 : chk 10000 350079 = true := by decide +kernel
theorem chunk36 : chk 10000 360079 = true := by decide +kernel
theorem chunk37 : chk 10000 370079 = true := by decide +kernel
theorem chunk38 : chk 10000 380079 = true := by decide +kernel
theorem chunk39 : chk 10000 390079 = true := by decide +kernel
theorem chunk40 : chk 10000 400079 = true := by decide +kernel
theorem chunk41 : chk 10000 410079 = true := by decide +kernel
theorem chunk42 : chk 10000 420079 = true := by decide +kernel
theorem chunk43 : chk 8165 430079 = true := by decide +kernel

theorem witness (k : ℕ) (h : test k = true) :
    ∃ p : ℕ, p.Prime ∧ p ≠ 2 ∧ p ≤ k % p + k / p % p := by
  simp only [test, Bool.or_eq_true] at h
  rcases h with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
  all_goals exact ⟨_, by norm_num, by norm_num, ble_eq.mp h⟩

end OMA.MO499750H1

theorem OMA.solution : OMA.R_mo_499750_R1_H2_R1.H1 := by
  intro k hk1 hk2 _
  refine OMA.MO499750H1.witness k ?_
  obtain ⟨q, r, hr, rfl⟩ : ∃ q r, r < 10000 ∧ k = 79 + 10000 * q + r := ⟨(k - 79) / 10000, (k - 79) % 10000, by omega, by omega⟩
  have : q < 44 := by omega
  interval_cases q
  open OMA.MO499750H1 in exacts [chk_spec _ _ chunk0 _ (by omega) (by omega), chk_spec _ _ chunk1 _ (by omega) (by omega), chk_spec _ _ chunk2 _ (by omega) (by omega), chk_spec _ _ chunk3 _ (by omega) (by omega), chk_spec _ _ chunk4 _ (by omega) (by omega), chk_spec _ _ chunk5 _ (by omega) (by omega), chk_spec _ _ chunk6 _ (by omega) (by omega), chk_spec _ _ chunk7 _ (by omega) (by omega), chk_spec _ _ chunk8 _ (by omega) (by omega), chk_spec _ _ chunk9 _ (by omega) (by omega), chk_spec _ _ chunk10 _ (by omega) (by omega), chk_spec _ _ chunk11 _ (by omega) (by omega), chk_spec _ _ chunk12 _ (by omega) (by omega), chk_spec _ _ chunk13 _ (by omega) (by omega), chk_spec _ _ chunk14 _ (by omega) (by omega), chk_spec _ _ chunk15 _ (by omega) (by omega), chk_spec _ _ chunk16 _ (by omega) (by omega), chk_spec _ _ chunk17 _ (by omega) (by omega), chk_spec _ _ chunk18 _ (by omega) (by omega), chk_spec _ _ chunk19 _ (by omega) (by omega), chk_spec _ _ chunk20 _ (by omega) (by omega), chk_spec _ _ chunk21 _ (by omega) (by omega), chk_spec _ _ chunk22 _ (by omega) (by omega), chk_spec _ _ chunk23 _ (by omega) (by omega), chk_spec _ _ chunk24 _ (by omega) (by omega), chk_spec _ _ chunk25 _ (by omega) (by omega), chk_spec _ _ chunk26 _ (by omega) (by omega), chk_spec _ _ chunk27 _ (by omega) (by omega), chk_spec _ _ chunk28 _ (by omega) (by omega), chk_spec _ _ chunk29 _ (by omega) (by omega), chk_spec _ _ chunk30 _ (by omega) (by omega), chk_spec _ _ chunk31 _ (by omega) (by omega), chk_spec _ _ chunk32 _ (by omega) (by omega), chk_spec _ _ chunk33 _ (by omega) (by omega), chk_spec _ _ chunk34 _ (by omega) (by omega), chk_spec _ _ chunk35 _ (by omega) (by omega), chk_spec _ _ chunk36 _ (by omega) (by omega), chk_spec _ _ chunk37 _ (by omega) (by omega), chk_spec _ _ chunk38 _ (by omega) (by omega), chk_spec _ _ chunk39 _ (by omega) (by omega), chk_spec _ _ chunk40 _ (by omega) (by omega), chk_spec _ _ chunk41 _ (by omega) (by omega), chk_spec _ _ chunk42 _ (by omega) (by omega), chk_spec _ _ chunk43 _ (by omega) (by omega)]
