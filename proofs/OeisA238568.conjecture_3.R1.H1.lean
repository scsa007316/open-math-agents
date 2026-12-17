import OMAReductions.R_OeisA238568_conjecture_3_R1

-- Shorter proof: ported from the twin step OeisA238568.conjecture_3.R2.H1 (identical hypothesis statement).
import Mathlib

namespace OMA.A238568P

def go (n : ℕ) : ℕ → ℕ → Bool
  | _, 0 => true
  | d, f+1 => if n < d*d then true else if n % d = 0 then false else go n (d+1) f

lemma go_spec (n : ℕ) : ∀ f d, 1 ≤ d → n < (d+f)*(d+f) →
    (go n d f = true ↔ ∀ m, d ≤ m → m*m ≤ n → ¬ m ∣ n) := by
  intro f
  induction f with
  | zero =>
    intro d hd h
    simp only [go, true_iff]
    intro m hm hmm
    nlinarith [Nat.mul_le_mul hm hm]
  | succ f ih =>
    intro d hd h
    simp only [go]
    split_ifs with h1 h2
    · simp only [true_iff]
      intro m hm hmm
      nlinarith [Nat.mul_le_mul hm hm]
    · simp only [Bool.false_eq_true, false_iff, not_forall, not_not]
      exact ⟨d, le_rfl, by omega, Nat.dvd_of_mod_eq_zero h2⟩
    · rw [ih (d+1) (by omega) (by rw [show d+1+f = d+(f+1) by omega]; exact h)]
      constructor
      · intro H m hm hmm
        obtain rfl | e := hm.eq_or_lt
        · intro hd'; exact h2 (Nat.mod_eq_zero_of_dvd hd')
        · exact H m e hmm
      · intro H m hm hmm
        exact H m (by omega) hmm

def ptest (n : ℕ) : Bool := 2 ≤ n && go n 2 n

lemma ptest_iff (n : ℕ) : ptest n = true ↔ n.Prime := by
  rw [Nat.prime_def_le_sqrt, ptest, Bool.and_eq_true, decide_eq_true_iff,
    go_spec n n 2 (by norm_num) (by nlinarith)]
  exact ⟨fun ⟨h1, h2⟩ => ⟨h1, fun m hm hs => h2 m hm (Nat.le_sqrt.mp hs)⟩,
    fun ⟨h1, h2⟩ => ⟨h1, fun m hm hs => h2 m hm (Nat.le_sqrt.mpr hs)⟩⟩



lemma pc_eq (x : ℕ) : Nat.primeCounting x = Nat.count (fun m => ptest m = true) (x + 1) := by
  rw [Nat.primeCounting, Nat.primeCounting', Nat.count_eq_card_filter_range,
    Nat.count_eq_card_filter_range]
  congr 1
  ext m
  simp [ptest_iff]

def wt : List ℕ := [5, 1, 3, 1, 3, 6, 10, 4, 4, 5, 4, 5, 12, 4, 4, 1, 3, 4, 6, 12, 16, 7, 3, 4, 1, 11, 16, 3, 7, 9, 7, 7, 6, 2, 1, 15, 2, 1, 6, 1, 12, 13, 8, 13, 7, 4, 14, 11, 8, 8, 24, 4, 8, 6, 9, 15, 11, 24, 17, 1, 1, 5, 2, 2, 3, 7, 17, 16, 2, 23, 9, 8, 2, 1, 9, 2, 1, 3, 1, 5, 1, 18, 9, 1, 18, 3, 3, 14, 11, 1, 1, 19, 20, 3]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma table : ∀ i < 94, ptest ((i + 7) ^ 2 + Nat.count (fun m => ptest m = true)
    (wt.getD i 0 * (i + 7) + 1) - 1) = true ∧ 0 < wt.getD i 0 ∧ wt.getD i 0 < i + 7 := by
  decide +kernel

end OMA.A238568P

open OMA.A238568P in
theorem OMA.solution : OMA.R_OeisA238568_conjecture_3_R1.H1 := by
  intro n h1 h2
  obtain ⟨hp, hk0, hkn⟩ := table (n - 7) (by omega)
  rw [show n - 7 + 7 = n by omega] at hp hkn
  refine ⟨wt.getD (n - 7) 0, hk0, hkn, ?_⟩
  rw [← ptest_iff, pc_eq]
  exact hp
