import OMAReductions.R_oeis_a124129_R2
import Mathlib

namespace A124129W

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


def ok (p : ℕ) : Bool :=
  !ptest p || (List.range' (p + 1) 100).any (fun q => ptest q && decide ((q - p) ^ 2 < p))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma all_ok : (List.range' 114 9887).all ok = true := by decide +kernel

end A124129W

theorem OMA.solution : OMA.R_oeis_a124129_R2.H1 := by
  intro p hp h1 h2
  have := A124129W.all_ok
  rw [List.all_eq_true] at this
  have h := this p (by rw [List.mem_range'_1]; omega)
  simp only [A124129W.ok, Bool.or_eq_true, Bool.not_eq_true', List.any_eq_true,
    Bool.and_eq_true, decide_eq_true_eq] at h
  rcases h with h | ⟨q, hq, hqp, hlt⟩
  · rw [(A124129W.ptest_iff p).mpr hp] at h
    exact absurd h (by decide)
  · rw [List.mem_range'_1] at hq
    exact ⟨q, (A124129W.ptest_iff q).mp hqp, by omega, hlt⟩
