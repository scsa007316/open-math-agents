import OMAReductions.R_oeis_a002145_R4
import Mathlib

/-!
# Step `oeis-a002145.R4.H1`: the finite range 66 ≤ e ≤ 2400

Every `e ≡ 2 (mod 4)` in the range is a sum of two primes `≡ 1 (mod 4)`, one of them below
`200`, found by a kernel search with a trial-division primality test proved equal to
`Nat.Prime`.
-/

namespace A002145R4H1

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

def ok (e : ℕ) : Bool :=
  (List.range 200).any fun r => decide (r ≤ e) && ptest r && ptest (e - r) &&
    r % 4 == 1 && (e - r) % 4 == 1

def allok : Bool := (List.range 2401).all fun e => decide (e < 66) || e % 4 != 2 || ok e

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma allok_true : allok = true := by decide +kernel

lemma ok_sound (e : ℕ) (h : ok e = true) :
    ∃ r ∈ Finset.range (e + 1), ∃ s ∈ Finset.range (e + 1),
      r.Prime ∧ s.Prime ∧ r % 4 = 1 ∧ s % 4 = 1 ∧ e = r + s := by
  simp only [ok, List.any_eq_true, List.mem_range, Bool.and_eq_true, decide_eq_true_eq,
    beq_iff_eq] at h
  obtain ⟨r, -, ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩⟩ := h
  exact ⟨r, Finset.mem_range.mpr (by omega), e - r, Finset.mem_range.mpr (by omega),
    (ptest_iff _).mp h2, (ptest_iff _).mp h3, h4, h5, by omega⟩

end A002145R4H1

theorem OMA.solution : OMA.R_oeis_a002145_R4.H1 := by
  intro e h1 h2 h3
  have h := A002145R4H1.allok_true
  simp only [A002145R4H1.allok, List.all_eq_true, List.mem_range, Bool.or_eq_true,
    decide_eq_true_eq, bne_iff_ne, ne_eq] at h
  rcases h e (by omega) with (h4 | h4) | h4
  · omega
  · omega
  · exact A002145R4H1.ok_sound e h4
