import OMAReductions.R_oeis_a212211_R1
import Mathlib

lemma a212211_step (n m : ℕ) (h : m = n + 1) :
    Nat.primeCounting m = Nat.primeCounting n + if Nat.Prime m then 1 else 0 := by
  subst h
  first
  | exact Nat.count_succ _ _
  | simp only [Nat.primeCounting, Nat.primeCounting', Nat.count_succ]


def a212211_T : List ℕ := [0, 0, 1, 2, 2, 3, 3, 4, 4, 4, 4, 5, 5, 6, 6, 6, 6, 7, 7, 8, 8, 8, 8, 9, 9, 9, 9, 9, 9, 10, 10, 11, 11, 11, 11, 11, 11, 12, 12, 12, 12, 13, 13, 14, 14, 14, 14, 15, 15, 15, 15, 15, 15, 16, 16, 16, 16, 16, 16, 17, 17]

lemma a212211_key (n : ℕ) (hn : n ≤ 60) : Nat.primeCounting n = a212211_T.getD n 0 := by
  induction n with
  | zero => simp [a212211_T]
  | succ n ih =>
    rw [a212211_step n (n + 1) rfl, ih (by omega)]
    have : n < 60 := by omega
    interval_cases n <;> norm_num [a212211_T]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
lemma a212211_tab : ∀ a < 31, ∀ b < 31, 1 < b → b ≤ a →
    a212211_T.getD (a + b) 0 ≤ a212211_T.getD a 0 + a212211_T.getD b 0 := by
  decide

theorem OMA.solution : OMA.R_oeis_a212211_R1.H1 := by
  unfold OMA.R_oeis_a212211_R1.H1
  intro x y hy hyx hx
  rw [a212211_key (x + y) (by omega), a212211_key x (by omega), a212211_key y (by omega)]
  exact a212211_tab x (by omega) y (by omega) hy hyx
