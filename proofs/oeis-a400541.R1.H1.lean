import OMAReductions.R_oeis_a400541_R1
import Mathlib

/-!
# oeis-a400541.R1.H1: the finite range n ≤ 300

For every 2 ≤ n ≤ 300, 2n is a sum of two primes p + q (Goldbach, checked by a Boolean search with a
trial-division primality test proved equal to Nat.Prime). A prime has exactly one prime factor
counted with multiplicity, an odd number.
-/

namespace A400541F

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


def good (n : ℕ) : Bool := (List.range (2 * n)).any fun p => ptest p && ptest (2 * n - p)

def allok : Bool := (List.range 301).all fun n => decide (n < 2) || good n

set_option maxRecDepth 100000 in
lemma allok_true : allok = true := by decide +kernel

end A400541F

theorem OMA.solution : OMA.R_oeis_a400541_R1.H1 := by
  intro n hn h2
  have h := A400541F.allok_true
  simp only [A400541F.allok, List.all_eq_true, List.mem_range, Bool.or_eq_true,
    decide_eq_true_eq] at h
  rcases h n (by omega) with h | h
  · omega
  · simp only [A400541F.good, List.any_eq_true, List.mem_range, Bool.and_eq_true] at h
    obtain ⟨p, hp2, hp, hq⟩ := h
    have hp' := (A400541F.ptest_iff _).mp hp
    have hq' := (A400541F.ptest_iff _).mp hq
    refine ⟨p, 2 * n - p, hp'.pos, hq'.pos, by omega, ?_, ?_⟩
    · rw [ArithmeticFunction.cardFactors_apply_prime hp']
      exact odd_one
    · rw [ArithmeticFunction.cardFactors_apply_prime hq']
      exact odd_one
