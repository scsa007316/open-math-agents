import OMAReductions.R_oeis_a287217_R1
import Mathlib
open List

-- Step oeis-a287217.R1.H1: hypothesis H1 of reduction oeis-a287217.R1

/-!
Finite range `p ≤ 100000`. The kernel checks, in 26 chunks of 4000, that `p ^ 2` divides
`2 ^ (p - 1) - 1` for no `p` in the range other than `0`, `1`, `1093` and `3511`.
-/

namespace OMAa287217H1
set_option maxHeartbeats 0 in
section
set_option maxRecDepth 100000 in
section

def okw (p : ℕ) : Bool :=
  decide (p < 2) || (2 ^ (p - 1) - 1) % (p ^ 2) != 0 || p == 1093 || p == 3511

theorem c0 : (range' 0 4000).all okw = true := by
  decide +kernel

theorem c1 : (range' 4000 4000).all okw = true := by
  decide +kernel

theorem c2 : (range' 8000 4000).all okw = true := by
  decide +kernel

theorem c3 : (range' 12000 4000).all okw = true := by
  decide +kernel

theorem c4 : (range' 16000 4000).all okw = true := by
  decide +kernel

theorem c5 : (range' 20000 4000).all okw = true := by
  decide +kernel

theorem c6 : (range' 24000 4000).all okw = true := by
  decide +kernel

theorem c7 : (range' 28000 4000).all okw = true := by
  decide +kernel

theorem c8 : (range' 32000 4000).all okw = true := by
  decide +kernel

theorem c9 : (range' 36000 4000).all okw = true := by
  decide +kernel

theorem c10 : (range' 40000 4000).all okw = true := by
  decide +kernel

theorem c11 : (range' 44000 4000).all okw = true := by
  decide +kernel

theorem c12 : (range' 48000 4000).all okw = true := by
  decide +kernel

theorem c13 : (range' 52000 4000).all okw = true := by
  decide +kernel

theorem c14 : (range' 56000 4000).all okw = true := by
  decide +kernel

theorem c15 : (range' 60000 4000).all okw = true := by
  decide +kernel

theorem c16 : (range' 64000 4000).all okw = true := by
  decide +kernel

theorem c17 : (range' 68000 4000).all okw = true := by
  decide +kernel

theorem c18 : (range' 72000 4000).all okw = true := by
  decide +kernel

theorem c19 : (range' 76000 4000).all okw = true := by
  decide +kernel

theorem c20 : (range' 80000 4000).all okw = true := by
  decide +kernel

theorem c21 : (range' 84000 4000).all okw = true := by
  decide +kernel

theorem c22 : (range' 88000 4000).all okw = true := by
  decide +kernel

theorem c23 : (range' 92000 4000).all okw = true := by
  decide +kernel

theorem c24 : (range' 96000 4000).all okw = true := by
  decide +kernel

theorem c25 : (range' 100000 4000).all okw = true := by
  decide +kernel

lemma chunks : ∀ i < 26, (range' (4000 * i) 4000).all okw = true := by
  intro i hi
  interval_cases i
  exacts [c0, c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11, c12, c13, c14, c15, c16, c17, c18, c19, c20, c21, c22, c23, c24, c25]

lemma all_okw (p : ℕ) (hp : p ≤ 100000) : okw p = true := by
  have h := chunks (p / 4000) (by omega)
  exact all_eq_true.mp h p (mem_range'_1.mpr ⟨by omega, by omega⟩)

end
end

end OMAa287217H1

open OMAa287217H1 OMA.S_oeis_a287217 in
theorem OMA.solution : OMA.R_oeis_a287217_R1.H1 := by
  unfold OMA.R_oeis_a287217_R1.H1
  rintro p hp ⟨hpr, hdvd⟩
  have h := all_okw p hp
  have h2 := hpr.two_le
  have hmod : (2 ^ (p - 1) - 1) % (p ^ 2) = 0 := Nat.mod_eq_zero_of_dvd hdvd
  simp only [okw, hmod, show decide (p < 2) = false by simp; omega, bne_self_eq_false,
    Bool.false_or, Bool.or_eq_true, beq_iff_eq] at h
  exact h
