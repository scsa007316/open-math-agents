import OMAReductions.R_oeis_a350523_R1

-- Step oeis-a350523.R1.H1: hypothesis H1 of reduction oeis-a350523.R1
-- H1 := ∀ p : ℕ, p.Prime → p ≠ 2 → p ≤ 50000 → ¬ p ∣ OMA.S_oeis_a350523.leftFactorial p

/-! The range `3 ≤ n < 50003` is cut into 25 chunks of 2000. For a chunk `[a, a + 2000)`, let
`M = lcm(a, …, a + 1999)`; a first pass computes `a! % M` and `!a % M`, then a second pass carries
`f = i! % M` and `s = !i % M` across the chunk and tests `s % i ≠ 0`; since `i ∣ M`,
`s % i = !i % i`. The numbers stay below `M` (a few KB), and the kernel uses its GMP-accelerated
arithmetic on them. The single-pass loop and its correctness lemma are adapted from
separate `def … : PLift … := ⟨by decide +kernel⟩`, so the chunks are checked one at a time and
memory stays flat; that trick is from proofs/OeisA111291.colton_conjecture.R1.H1.lean (credit
). -/

namespace OMA.OeisA350523H1

open OMA.S_oeis_a350523

/-- `lcmR a k = lcm(a, …, a + k - 1)`. -/
def lcmR (a : ℕ) : ℕ → ℕ
  | 0 => 1
  | k + 1 => Nat.lcm (a + k) (lcmR a k)

lemma dvd_lcmR (a k : ℕ) : ∀ n, a ≤ n → n < a + k → n ∣ lcmR a k := by
  induction k with
  | zero => omega
  | succ k ih =>
    intro n h1 h2
    rcases (show n = a + k ∨ n < a + k by omega) with rfl | h3
    · exact Nat.dvd_lcm_left _ _
    · exact (ih n h1 h3).trans (Nat.dvd_lcm_right _ _)

lemma step_f (M i : ℕ) : i.factorial % M * (i + 1) % M = (i + 1).factorial % M := by
  rw [Nat.mod_mul_mod, Nat.factorial_succ, mul_comm]

lemma step_s (M i : ℕ) :
    (leftFactorial i % M + i.factorial % M) % M = leftFactorial (i + 1) % M := by
  rw [← Nat.add_mod, leftFactorial, leftFactorial, Finset.sum_range_succ]

/-- `pre M k i f s` runs `k` steps of `(i, f, s) ↦ (i + 1, f * (i + 1) % M, (s + f) % M)`. -/
def pre (M : ℕ) : ℕ → ℕ → ℕ → ℕ → ℕ × ℕ
  | 0, _, f, s => (f, s)
  | k + 1, i, f, s => pre M k (i + 1) (f * (i + 1) % M) ((s + f) % M)

lemma pre_spec (M k : ℕ) : ∀ i, pre M k i (i.factorial % M) (leftFactorial i % M) =
    ((i + k).factorial % M, leftFactorial (i + k) % M) := by
  induction k with
  | zero => intro i; rfl
  | succ k ih =>
    intro i
    rw [pre, step_f, step_s, ih, show i + 1 + k = i + (k + 1) by omega]

/-- `loop M k i f s`: with `f = i! % M` and `s = !i % M`, checks `!j % j ≠ 0` for `i ≤ j < i + k`. -/
def loop (M : ℕ) : ℕ → ℕ → ℕ → ℕ → Bool
  | 0, _, _, _ => true
  | k + 1, i, f, s => !(s % i).beq 0 && loop M k (i + 1) (f * (i + 1) % M) ((s + f) % M)

lemma loop_spec (M k : ℕ) : ∀ i, loop M k i (i.factorial % M) (leftFactorial i % M) →
    ∀ n, i ≤ n → n < i + k → n ∣ M → leftFactorial n % n ≠ 0 := by
  induction k with
  | zero => omega
  | succ k ih =>
    intro i h n h1 h2 hM
    simp only [loop, Bool.and_eq_true, Bool.not_eq_true'] at h
    rcases h1.eq_or_lt with rfl | h3
    · rw [← Nat.mod_mod_of_dvd _ hM]
      exact Nat.ne_of_beq_eq_false h.1
    · refine ih _ ?_ n h3 (by omega) hM
      rw [← step_f, ← step_s]
      exact h.2

/-- The check of the chunk `[a, a + k)`. -/
def chunk (a k : ℕ) : Bool :=
  let M := lcmR a k
  let fs := pre M a 0 (1 % M) (0 % M)
  loop M k a fs.1 fs.2

lemma chunk_spec (a k : ℕ) (h : chunk a k = true) :
    ∀ n, a ≤ n → n < a + k → leftFactorial n % n ≠ 0 := by
  intro n h1 h2
  have e := pre_spec (lcmR a k) a 0
  rw [Nat.factorial_zero, show leftFactorial 0 = 0 by simp [leftFactorial], Nat.zero_add] at e
  dsimp only [chunk] at h
  rw [e] at h
  exact loop_spec _ k a h n h1 h2 (dvd_lcmR a k n h1 h2)

private def ckp1 (ν0 : _) (h : chunk ν0 2000 = true := by decide +kernel) :
    PLift (chunk ν0 2000 = true) := ⟨h⟩

def c0 := ckp1 3
def c1 := ckp1 2003
def c2 := ckp1 4003
def c3 := ckp1 6003
def c4 := ckp1 8003
def c5 := ckp1 10003
def c6 := ckp1 12003
def c7 := ckp1 14003
def c8 := ckp1 16003
def c9 := ckp1 18003
def c10 := ckp1 20003
def c11 := ckp1 22003
def c12 := ckp1 24003
def c13 := ckp1 26003
def c14 := ckp1 28003
def c15 := ckp1 30003
def c16 := ckp1 32003
def c17 := ckp1 34003
def c18 := ckp1 36003
def c19 := ckp1 38003
def c20 := ckp1 40003
def c21 := ckp1 42003
def c22 := ckp1 44003
def c23 := ckp1 46003
def c24 := ckp1 48003

lemma all (j : ℕ) (hj : j < 25) : chunk (3 + 2000 * j) 2000 = true := by
  interval_cases j
  exacts [c0.down, c1.down, c2.down, c3.down, c4.down, c5.down, c6.down, c7.down, c8.down, c9.down, c10.down, c11.down, c12.down, c13.down, c14.down, c15.down, c16.down, c17.down, c18.down, c19.down, c20.down, c21.down, c22.down, c23.down, c24.down]

end OMA.OeisA350523H1

theorem OMA.solution : OMA.R_oeis_a350523_R1.H1 := by
  intro p hp _ hle hdvd
  have h3 : 3 ≤ p := by have := hp.two_le; omega
  exact OMA.OeisA350523H1.chunk_spec _ 2000 (OMA.OeisA350523H1.all ((p - 3) / 2000) (by omega))
    p (by omega) (by omega) (Nat.mod_eq_zero_of_dvd hdvd)
