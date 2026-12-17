import OMAReductions.R_arxiv_2512_22413_R1
import Mathlib

/-!
# arxiv-2512.22413.R1.H1: the finite range n ≤ 60

For every 2 ≤ n ≤ 60 and 1 ≤ i ≤ n some 1 ≤ j ≤ n makes n (n - i) + j prime: a Boolean search with a
trial-division primality test proved equal to Nat.Prime, checked by the kernel.
-/

namespace Arxiv251222413F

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


set_option maxRecDepth 100000 in
lemma tab : ∀ n, n < 61 → 2 ≤ n → ∀ i, i < n + 1 → 1 ≤ i →
    ∃ j, j < n + 1 ∧ 1 ≤ j ∧ ptest (n * (n - i) + j) = true := by decide +kernel

end Arxiv251222413F

theorem OMA.solution : OMA.R_arxiv_2512_22413_R1.H1 := by
  intro n h2 h60 i hi1 hin
  obtain ⟨j, hj, hj1, hp⟩ := Arxiv251222413F.tab n (by omega) h2 i (by omega) hi1
  exact ⟨j, hj1, by omega, (Arxiv251222413F.ptest_iff _).mp hp⟩
