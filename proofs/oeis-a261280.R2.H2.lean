import OMAReductions.R_oeis_a261280_R2
import Mathlib
set_option maxHeartbeats 60000000 in
section
set_option maxRecDepth 200000 in
section

-- Step oeis-a261280.R2.H2 of reduction oeis-a261280.R2.
-- The body below is the ACCEPTED root proof proofs/oeis-a261280.lean vendored verbatim, except: line 1 is the
-- reduction import (the root imported OMAStatements.S_oeis_a261280, which the reduction imports), its Mathlib
-- imports follow it; the root
-- inlines its OWN copies of OMA.R_oeis_a261280_R2, which the imported reduction also declares, so they are
-- renamed here with the suffix _rootcopy; and its final theorem is renamed (OMA.solution -> oma_root_main_oeis_a261280).
-- The step is derived from the root proof in the tail after it. All credit for the proof goes

/-!
# OEIS A261280. The diagonal asymptotic for iterated set partitions

Source: https://oeis.org/A261280
Original problem formalized by Sudharsan Rajendiran.

This file incorporates two contributions to Left to Solve (Apache-2.0).
Copyright 2026 Guillaume Baud and the Left to Solve contributors.

  https://github.com/lefttosolve2/open-math-agents/pull/167842 .
  https://github.com/lefttosolve2/open-math-agents/pull/256662 .

The reduction and the H1 proof are inlined below, without their original
imports and without H1's separate solution declaration. The real renewal
limit, finite enclosure, and local limit are proved in namespace A261280.

The key normalization is a translation by one half before taking a cube root.
It makes both of the first two error terms in the renewal row cancel. Summable
variation and a finite integer enclosure give the real limit and its bounds.
A finite triangular resolvent gives the exact coefficient by a circle average.
The diagonal local limit follows by centering each row at its current real
value and using a uniform Gaussian bound on the whole integration interval.
-/

/-!
# A Stirling-matrix and renewal reduction for A261280


The first hypothesis identifies the combinatorial count with a matrix power.
The second asks for the limit and enclosure of a real sequence that sums over
all heights. The third recovers the fixed-height diagonal by a local limit
for the normalized matrix kernel. See desk research notes #889193 and #889589.
-/

namespace OMA.R_oeis_a261280_R2_rootcopy

open Filter Topology Finset
open scoped BigOperators

/-- The real renewal recurrence admits a limit with the required enclosure. -/
def H2 : Prop :=
  ∃ w : ℕ → ℝ, w 0 = 0 ∧ w 1 = 1 ∧
    (∀ n : ℕ, 2 ≤ n →
      w n = (∑ k : Fin n, (Nat.stirlingSecond n k.val : ℝ) *
          ((k.val.factorial : ℝ) * ((k.val-1).factorial : ℝ) / 2^(k.val-1)) * w k.val) /
        ((Real.exp 1 - 1) * ((n.factorial : ℝ) * ((n-1).factorial : ℝ) / 2^(n-1)))) ∧
    ∃ L : ℝ, Tendsto (fun n : ℕ => ((n : ℝ)-1/2)^(1/3 : ℝ) * w n) atTop (𝓝 L) ∧
      7.7889 ≤ Real.exp 1 * Real.sqrt (2*Real.pi) / (1-Real.exp (-1)) * L ∧
      Real.exp 1 * Real.sqrt (2*Real.pi) / (1-Real.exp (-1)) * L < 7.789

end OMA.R_oeis_a261280_R2_rootcopy

/-! # Finite partition count-/

/-!
# Explicit Stirling renewal bounds for OEIS A261280

The normalization here is that of the R2 reduction by anywheredoor.
The comparisons use exact barriers built out of falling factorials.
-/

namespace A261280

noncomputable section

def B (n : ℕ) : ℝ :=
  (n.factorial : ℝ) * ((n - 1).factorial : ℝ) / 2 ^ (n - 1)

def V (n d : ℕ) : ℝ :=
  (d.factorial : ℝ) * Nat.stirlingSecond n (n - d) * B (n - d) / B n

theorem B_pos (n : ℕ) : 0 < B n := by
  unfold B
  positivity

theorem B_succ (n : ℕ) (hn : 0 < n) :
    2 * B (n + 1) = (n + 1 : ℝ) * n * B n := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  unfold B
  simp only [Nat.add_sub_cancel, Nat.factorial_succ, Nat.cast_mul, Nat.cast_add,
    Nat.cast_one, pow_succ]
  field_simp

theorem V_zero (n : ℕ) : V n 0 = 1 := by
  simp [V, Nat.stirlingSecond_self, (B_pos n).ne']

theorem V_nonneg (n d : ℕ) : 0 ≤ V n d := by
  have := B_pos n
  have := B_pos (n - d)
  unfold V
  positivity

theorem V_step (t d : ℕ) (ht : 0 < t) (hd : 0 < d) (hle : d ≤ t) :
    ((t : ℝ) + 1) * t * V (t + 1) d =
      (t + 1 - d : ℝ) * (t - d : ℝ) * V t d +
      2 * (t + 1 - d : ℝ) * d * V t (d - 1) := by
  let k := t + 1 - d
  have hk : 0 < k := by unfold k; omega
  have hkr : (k : ℝ) = (t + 1 - d : ℝ) := by
    unfold k
    rw [Nat.cast_sub (by omega : d ≤ t + 1)]
    push_cast
    rfl
  have hb : 2 * Nat.stirlingSecond t (k - 1) * B k =
      (k : ℝ) * (k - 1 : ℝ) * Nat.stirlingSecond t (k - 1) * B (k - 1) := by
    by_cases hk1 : k = 1
    · obtain ⟨r, hr⟩ : ∃ r, t = r + 1 := ⟨t - 1, by omega⟩
      simp [hk1, hr]
    · have h := B_succ (k - 1) (by omega)
      rw [Nat.sub_add_cancel hk, Nat.cast_sub hk, Nat.cast_one, sub_add_cancel] at h
      linear_combination (Nat.stirlingSecond t (k - 1) : ℝ) * h
  have hdf : (d.factorial : ℝ) = d * ((d - 1).factorial : ℝ) := by
    exact_mod_cast (show d.factorial = d * (d - 1).factorial by
      simpa [Nat.sub_add_cancel hd] using Nat.factorial_succ (d - 1))
  unfold V
  rw [show t - d = k - 1 by unfold k; omega, show t - (d - 1) = k by unfold k; omega,
    show t + 1 - d = k by rfl, Nat.stirlingSecond_succ_left t k hk.ne', Nat.cast_add,
    Nat.cast_mul, hdf, ← hkr, show (t : ℝ) - d = (k : ℝ) - 1 by rw [hkr]; ring]
  have hbt : B (t + 1) = ((t : ℝ) + 1) * t * B t / 2 := by
    linarith [B_succ t ht]
  rw [hbt]
  have htp : (0 : ℝ) < t := by exact_mod_cast ht
  have hbp := B_pos t
  field_simp
  linear_combination hb

def X2 (d : ℝ) : ℝ := d * (d - 1)
def X4 (d : ℝ) : ℝ := X2 d * X2 (d - 2)
def X6 (d : ℝ) : ℝ := X4 d * X2 (d - 4)
def X8 (d : ℝ) : ℝ := X6 d * X2 (d - 6)

def lower₁ (t d : ℝ) : ℝ := 1 - X2 d / (3 * t)

def P (t d : ℝ) : ℝ := lower₁ t d + X4 d / (18 * t * (t - 1))

def lower (t d : ℝ) : ℝ := P t d - X6 d / (108 * t * (t - 1) * (t - 2))

def upper (t d : ℝ) : ℝ := P t d + X4 d / (45 * t * (t - 1) * (t - 2))

def step (f : ℝ → ℝ → ℝ) (t d : ℝ) : ℝ :=
  (t + 1) * t * f t d -
    ((t + 1 - d) * (t - d) * f (t - 1) d + 2 * (t + 1 - d) * d * f (t - 1) (d - 1))

theorem step_lower₁ (t d : ℝ) (ht : 4 ≤ t) :
    step lower₁ t d = -X4 d / (3 * (t - 1)) := by
  have ht0 : 0 < t := by linarith
  have ht1 : 0 < t - 1 := by linarith
  unfold step lower₁ X4 X2
  field_simp
  ring

theorem step_upper (t d : ℝ) (ht : 4 ≤ t) :
    step upper t d = (5 * (t - 3) + 2) * X6 d / (90 * (t - 1) * (t - 2) * (t - 3)) := by
  have ht0 : 0 < t := by linarith
  have ht1 : 0 < t - 1 := by linarith
  have ht2 : 0 < t - 2 := by linarith
  have ht3 : 0 < t - 3 := by linarith
  unfold step upper P lower₁ X6 X4 X2
  rw [show t - 1 - 1 = t - 2 by ring, show t - 1 - 2 = t - 3 by ring]
  field_simp
  ring

theorem step_lower (t d : ℝ) (ht : 4 ≤ t) :
    step lower t d =
      -(3 * (t - 5) * X6 d + 12 * (t - 3) * X4 d + X8 d) /
        (108 * (t - 1) * (t - 2) * (t - 3)) := by
  have ht0 : 0 < t := by linarith
  have ht1 : 0 < t - 1 := by linarith
  have ht2 : 0 < t - 2 := by linarith
  have ht3 : 0 < t - 3 := by linarith
  unfold step lower P lower₁ X8 X6 X4 X2
  rw [show t - 1 - 1 = t - 2 by ring, show t - 1 - 2 = t - 3 by ring]
  field_simp
  ring
theorem X_nonneg (d : ℕ) : 0 ≤ X2 d ∧ 0 ≤ X4 d ∧ 0 ≤ X6 d ∧ 0 ≤ X8 d := by
  by_cases h : d ≤ 7
  · interval_cases d <;> norm_num [X8, X6, X4, X2]
  have hr : (8 : ℝ) ≤ d := by exact_mod_cast (show 8 ≤ d by omega)
  have h₂ : 0 ≤ X2 d := mul_nonneg (by linarith) (by linarith)
  have h₄ : 0 ≤ X4 d := mul_nonneg h₂ (mul_nonneg (by linarith) (by linarith))
  have h₆ : 0 ≤ X6 d := mul_nonneg h₄ (mul_nonneg (by linarith) (by linarith))
  exact ⟨h₂, h₄, h₆, mul_nonneg h₆ (mul_nonneg (by linarith) (by linarith))⟩

theorem sandwich (lo hi : ℝ → ℝ → ℝ)
    (hzero : ∀ t : ℕ, 3 ≤ t → lo t 0 ≤ 1 ∧ 1 ≤ hi t 0)
    (hbase : ∀ d : ℕ, d ≤ 3 → lo 3 d ≤ V 4 d ∧ V 4 d ≤ hi 3 d)
    (hstep : ∀ t d : ℕ, 4 ≤ t → d ≤ t → step lo t d ≤ 0 ∧ 0 ≤ step hi t d)
    (t d : ℕ) (ht : 3 ≤ t) (hd : d ≤ t) :
    lo t d ≤ V (t + 1) d ∧ V (t + 1) d ≤ hi t d := by
  induction t, ht using Nat.le_induction generalizing d with
  | base => simpa using hbase d hd
  | succ t ht ih =>
    obtain _ | d := d
    · simpa only [Nat.cast_zero, V_zero] using hzero (t + 1) (by omega)
    have hs := hstep (t + 1) (d + 1) (by omega) hd
    have hv := V_step (t + 1) (d + 1) (by omega) (by omega) hd
    rw [Nat.add_sub_cancel] at hv
    let a : ℝ := ((↑(t + 1 : ℕ) : ℝ) + 1 - ↑(d + 1 : ℕ)) *
      ((↑(t + 1 : ℕ) : ℝ) - ↑(d + 1 : ℕ))
    let b : ℝ := 2 * ((↑(t + 1 : ℕ) : ℝ) + 1 - ↑(d + 1 : ℕ)) * ↑(d + 1 : ℕ)
    have hd' : (↑(d + 1 : ℕ) : ℝ) ≤ ↑(t + 1 : ℕ) := by exact_mod_cast hd
    have hk : 0 ≤ (↑(t + 1 : ℕ) : ℝ) + 1 - ↑(d + 1 : ℕ) := by linarith
    have ha : 0 ≤ a := mul_nonneg hk (sub_nonneg.mpr hd')
    have hb : 0 ≤ b := mul_nonneg (mul_nonneg (by norm_num) hk) (by positivity)
    have hc : 0 < ((↑(t + 1 : ℕ) : ℝ) + 1) * ↑(t + 1 : ℕ) := by positivity
    have hw : a * lo t (d + 1 : ℕ) ≤ a * V (t + 1) (d + 1) ∧
        a * V (t + 1) (d + 1) ≤ a * hi t (d + 1 : ℕ) := by
      by_cases he : d + 1 ≤ t
      · have f := ih (d + 1) he
        exact ⟨mul_le_mul_of_nonneg_left f.1 ha, mul_le_mul_of_nonneg_left f.2 ha⟩
      · have heq : d = t := by omega
        simp [a, heq]
    have hx := ih d (by omega)
    unfold step at hs
    rw [show (↑(t + 1 : ℕ) : ℝ) - 1 = t by push_cast; ring,
        show (↑(d + 1 : ℕ) : ℝ) - 1 = d by push_cast; ring] at hs
    constructor
    · apply le_of_mul_le_mul_left _ hc
      rw [hv]
      exact le_trans (sub_nonpos.mp hs.1) (add_le_add hw.1 (mul_le_mul_of_nonneg_left hx.1 hb))
    · apply le_of_mul_le_mul_left _ hc
      rw [hv]
      exact le_trans (add_le_add hw.2 (mul_le_mul_of_nonneg_left hx.2 hb)) (sub_nonneg.mp hs.2)

theorem bounds (t d : ℕ) (ht : 3 ≤ t) (hd : d ≤ t) :
    max (lower₁ t d) (lower t d) ≤ V (t + 1) d ∧
    V (t + 1) d ≤ min 1 (upper t d) := by
  have g : lower₁ t d ≤ V (t + 1) d ∧ V (t + 1) d ≤ 1 := by
    apply sandwich lower₁ (fun _ _ ↦ 1) _ _ _ t d ht hd
    · intro u _
      simp [lower₁, X2]
    · intro r hr
      interval_cases r <;>
        norm_num [lower₁, X2, V, B, Nat.stirlingSecond, Nat.factorial]
    · intro u r hu _
      have hu' : (4 : ℝ) ≤ u := by exact_mod_cast hu
      obtain ⟨h₂, h₄, _⟩ := X_nonneg r
      rw [step_lower₁ _ _ hu']
      refine ⟨div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith), ?_⟩
      unfold step
      unfold X2 at h₂
      linarith
  have h : lower t d ≤ V (t + 1) d ∧ V (t + 1) d ≤ upper t d := by
    apply sandwich lower upper _ _ _ t d ht hd
    · intro u _
      simp [lower, upper, P, lower₁, X6, X4, X2]
    · intro r hr
      interval_cases r <;>
        norm_num [lower, upper, P, lower₁, X6, X4, X2, V, B, Nat.stirlingSecond, Nat.factorial]
    · intro u r hu hr
      have hu' : (4 : ℝ) ≤ u := by exact_mod_cast hu
      obtain ⟨_, h₄, h₆, h₈⟩ := X_nonneg r
      rw [step_lower _ _ hu', step_upper _ _ hu']
      have h₁ : 0 ≤ (u : ℝ) - 1 := by linarith
      have h₂ : 0 ≤ (u : ℝ) - 2 := by linarith
      have h₃ : 0 ≤ (u : ℝ) - 3 := by linarith
      have hc : 0 ≤ 3 * ((u : ℝ) - 5) * X6 r := by
        by_cases h : u = 4
        · subst u
          interval_cases r <;> norm_num [X6, X4, X2]
        · have hu5 : (5 : ℝ) ≤ u := by exact_mod_cast (show 5 ≤ u by omega)
          exact mul_nonneg (by linarith) h₆
      constructor
      · apply div_nonpos_of_nonpos_of_nonneg _ (by positivity)
        exact neg_nonpos.mpr (add_nonneg (add_nonneg hc (by positivity)) h₈)
      · exact div_nonneg (mul_nonneg (by linarith) h₆) (by positivity)
  exact ⟨max_le g.1 h.1, le_min g.2 h.2⟩

end
end A261280

/-!
# The translated one-third power in the renewal estimate

The real bound uses a polynomial comparison. No power series remainder is required.
-/

namespace A261280
noncomputable section

def tilt (t d : ℝ) : ℝ := ((t + 1/2) / (t + 1/2 - d)) ^ (1/3 : ℝ)
def F₁ (d : ℝ) : ℝ := d / 3
def F₂ (d : ℝ) : ℝ := 2*d^2/9 - d/6
def remF (d : ℝ) : ℝ := d/12 + 2*d^2/9 + 14*d^3*(2*d+1)/81

private theorem cubic (u y : ℝ) (hu : 0 ≤ u) (hy : 0 < y)
    (hc : (1-u)*y^3 = 1) :
    0 ≤ y - (1+u/3+2*u^2/9) ∧
    (1-u) * (y - (1+u/3+2*u^2/9)) ≤ 14*u^3/81 := by
  let p := 1+u/3+2*u^2/9
  have hp : 0 < p := by unfold p; positivity
  have hv : 0 < 1 - u := pos_of_mul_pos_left (by rw [hc]; norm_num : 0 < (1-u)*y^3)
    (by positivity)
  have hN : 0 ≤ 1 - (1-u)*p^3 := by
    unfold p
    ring_nf
    positivity
  have hdiff : 1 - (1-u)*p^3 = (1-u)*(y-p)*(y^2+y*p+p^2) := by
    linear_combination -hc
  rw [hdiff] at hN
  have hs : 0 < y^2+y*p+p^2 := by positivity
  have h : 0 ≤ (1-u)*(y-p) := nonneg_of_mul_nonneg_left hN hs
  have hy' : 0 ≤ y-p := nonneg_of_mul_nonneg_right h hv
  refine ⟨hy', ?_⟩
  have hM : 0 ≤ 14*u^3/81*(3*p^2) - (1-(1-u)*p^3) := by
    unfold p
    ring_nf
    positivity
  have hp' : 3*p^2 ≤ y^2+y*p+p^2 := by
    nlinarith only [mul_nonneg hy' hp.le, mul_nonneg hy' hy.le]
  change (1-u)*(y-p) ≤ _
  apply le_of_mul_le_mul_right _ (show 0 < 3*p^2 by positivity)
  calc
    _ ≤ (1-u)*(y-p)*(y^2+y*p+p^2) := mul_le_mul_of_nonneg_left hp' h
    _ = _ := hdiff.symm
    _ ≤ _ := sub_nonneg.mp hM

theorem tilt_approx (t d : ℝ) (ht : 0 < t) (hd : 0 ≤ d) (hle : d ≤ t) :
    |tilt t d - 1 - F₁ d/t - F₂ d/t^2| ≤ remF d/t^3 := by
  let u := d/(t+1/2)
  have hu : 0 ≤ u := by unfold u; positivity
  have htd : 0 < t + 1/2 - d := by linarith
  have hy : 0 < tilt t d := by unfold tilt; positivity
  have hv : 0 < 1-u := by
    unfold u
    exact sub_pos.mpr ((div_lt_one (by positivity)).mpr (by linarith))
  have hc : (1-u) * (tilt t d)^3 = 1 := by
    unfold tilt u
    rw [← Real.rpow_mul_natCast (by positivity)]
    rw [show (1/3 : ℝ) * ((3 : ℕ) : ℝ) = 1 by norm_num, Real.rpow_one]
    have hpos : 0 < t + 1/2 := by positivity
    rw [show 1-d/(t+1/2) = (t+1/2-d)/(t+1/2) by rw [sub_div, div_self hpos.ne'],
      div_mul_div_cancel₀ hpos.ne', div_self htd.ne']
  obtain ⟨ha,hb⟩ := cubic u _ hu hy hc
  have hu' : u ≤ d/t := div_le_div_of_nonneg_left hd ht (by linarith)
  have hx : 1 ≤ (1-u)*(2*d+1) := by
    unfold u
    field_simp
    nlinarith only [mul_le_mul_of_nonneg_left hle hd]
  have hr : tilt t d - (1+u/3+2*u^2/9) ≤ (14*d^3*(2*d+1)/81)/t^3 := by
    calc
      _ ≤ (1-u)*(2*d+1)*(tilt t d - (1+u/3+2*u^2/9)) := le_mul_of_one_le_left ha hx
      _ = (1-u)*(tilt t d - (1+u/3+2*u^2/9))*(2*d+1) := by ring
      _ ≤ 14*u^3/81*(2*d+1) := mul_le_mul_of_nonneg_right hb (by positivity)
      _ ≤ 14*(d/t)^3/81*(2*d+1) := by gcongr
      _ = _ := by ring
  have hn₁ : 0 ≤ u/3 - d/(3*t) + d/(6*t^2) := by
    unfold u
    field_simp
    ring_nf
    positivity
  have hn₂ : u/3 - d/(3*t) + d/(6*t^2) ≤ d/12/t^3 := by
    unfold u
    field_simp
    nlinarith
  have hn₃ : 0 ≤ 2*d^2/(9*t^2) - 2*u^2/9 := by
    rw [show 2*d^2/(9*t^2) = 2*(d/t)^2/9 by ring]
    apply sub_nonneg.mpr
    gcongr
  have hn₄ : 2*d^2/(9*t^2) - 2*u^2/9 ≤ 2*d^2/9/t^3 := by
    unfold u
    field_simp
    nlinarith only [sq_nonneg d, mul_nonneg (sq_nonneg d) ht.le]
  have h₁ : 0 ≤ d/12/t^3 := by positivity
  have h₂ : 0 ≤ 2*d^2/9/t^3 := by positivity
  have h₃ : 0 ≤ (14*d^3*(2*d+1)/81)/t^3 := by positivity
  unfold F₁ F₂ remF
  apply abs_le.mpr
  constructor
  · linear_combination ha + hn₁ + hn₄ + h₁ + h₃
  · linear_combination hr + hn₂ + hn₃ + h₂

end
end A261280

/-!
# A uniform approximation of every coefficient including its zero extension

For jumps greater than the current rank the same polynomial barriers continue to
hold. This removes the need for a separately truncated exponential series.
-/

namespace A261280
noncomputable section

theorem V_vanish (t d : ℕ) (hd : t < d := by omega) : V (t+1) d = 0 := by
  simp [V, Nat.sub_eq_zero_of_le hd]

theorem extended (t d : ℕ) (ht : 16 ≤ t) :
    max (lower₁ t d) (lower t d) ≤ V (t+1) d ∧
      V (t+1) d ≤ min 1 (upper t d) := by
  by_cases h : d ≤ t
  · exact bounds _ _ (by omega) h
  rw [V_vanish _ _]
  have h₀ : (16 : ℝ) ≤ t := by exact_mod_cast ht
  have h₁ : (t : ℝ)+1 ≤ d := by exact_mod_cast (show t+1 ≤ d by omega)
  have h₂ : 0 < (t : ℝ) := by linarith
  have h₃ : 0 < (t : ℝ)-1 := by linarith
  have h₄ : 0 < (t : ℝ)-2 := by linarith
  obtain ⟨hx,hy,_,_⟩ := X_nonneg d
  have hA : lower₁ t d ≤ 0 := by
    unfold lower₁ X2
    apply sub_nonpos.mpr
    rw [le_div_iff₀ (by positivity)]
    nlinarith
  have hB : 0 ≤ P t d := by
    unfold P lower₁
    have hi : X2 d / (3*t) ≤ X4 d / (18*t*(t-1:ℝ)) := by
      unfold X4
      field_simp
      have h : 6*((t:ℝ)-1) ≤ X2 ((d:ℝ)-2) := by unfold X2; nlinarith
      nlinarith only [mul_le_mul_of_nonneg_left h hx]
    linarith
  have hC : X4 d / (18*t*(t-1:ℝ)) ≤ X6 d / (108*t*(t-1:ℝ)*(t-2:ℝ)) := by
    unfold X6
    field_simp
    have h : 6*((t:ℝ)-2) ≤ X2 ((d:ℝ)-4) := by unfold X2; nlinarith
    nlinarith only [mul_le_mul_of_nonneg_left h hy]
  refine ⟨max_le hA ?_, le_min zero_le_one ?_⟩
  · unfold lower P
    linarith only [hA,hC]
  · unfold upper
    positivity

def A (d : ℝ) : ℝ := X2 d/3
def B₄ (d : ℝ) : ℝ := X4 d/18

theorem V_approx (t d : ℕ) (ht : 16 ≤ t) :
    |V (t+1) d - 1 + A d / t - B₄ d / (t:ℝ)^2| ≤ (X4 d + X6 d) / (t:ℝ)^3 ∧
    |V (t+1) d - 1 + A d / t| ≤ X4 d / (t:ℝ)^2 ∧
    |V (t+1) d - 1| ≤ A d / t := by
  have h₀ : (16 : ℝ) ≤ t := by exact_mod_cast ht
  have hp : 0 < (t : ℝ) := by linarith
  have h₁ : 0 < (t : ℝ)-1 := by linarith
  have h₂ : 0 < (t : ℝ)-2 := by linarith
  obtain ⟨hx,hy,hz,_⟩ := X_nonneg d
  obtain ⟨hL,hU⟩ := extended t d ht
  obtain ⟨hL₁,hL₂⟩ := max_le_iff.mp hL
  obtain ⟨hU₁,hU₂⟩ := le_min_iff.mp hU
  unfold lower P lower₁ at hL₂
  unfold lower₁ at hL₁
  unfold upper P lower₁ at hU₂
  let x : ℝ := t
  have f₁ : 0 ≤ X4 d/(18*x*(x-1)) - X4 d/18/x^2 := by
    unfold x
    field_simp
    nlinarith
  have f₂ : X4 d/(18*x*(x-1)) - X4 d/18/x^2 ≤ X4 d/2/x^3 := by
    unfold x
    field_simp
    nlinarith only [mul_le_mul_of_nonneg_right h₀ hy,hy]
  have g₁ : X4 d/(45*x*(x-1)*(x-2)) ≤ X4 d/2/x^3 := by
    unfold x
    field_simp
    have h : 2*(t:ℝ)^2 ≤ 45*(t-1:ℝ)*(t-2:ℝ) := by nlinarith
    nlinarith only [mul_le_mul_of_nonneg_right h hy]
  have g₂ : X6 d/(108*x*(x-1)*(x-2)) ≤ X6 d/x^3 := by
    unfold x
    field_simp
    have h : (t:ℝ)^2 ≤ 108*(t-1:ℝ)*(t-2:ℝ) := by nlinarith
    nlinarith only [mul_le_mul_of_nonneg_right h hz]
  have g₃ : X4 d/18/x^2 + X4 d/x^3 ≤ X4 d/x^2 := by
    unfold x
    field_simp
    nlinarith only [mul_le_mul_of_nonneg_right h₀ hy,hy]
  have n₁ : 0 ≤ X4 d/x^3 := by unfold x; positivity
  have n₂ : 0 ≤ X6 d/x^3 := by unfold x; positivity
  have n₃ : 0 ≤ X4 d/x^2 := by unfold x; positivity
  unfold A B₄
  refine ⟨abs_le.mpr ⟨?_,?_⟩,abs_le.mpr ⟨?_,?_⟩,?_⟩
  · linear_combination hL₂ + f₁ + g₂ + n₁
  · linear_combination hU₂ + f₂ + g₁ + n₂
  · linear_combination hL₁ + n₃
  · linear_combination hU₂ + f₂ + g₁ + g₃
  · rw [abs_of_nonpos (sub_nonpos.mpr hU₁)]
    linear_combination hL₁

end
end A261280

/-!
# A cubic row-mass estimate for the shifted renewal kernel

All sums are taken over the natural numbers before removing the zero jump.
The common moment argument computes the two cancellations and the absolute remainder.
-/

namespace A261280
noncomputable section

open Finset

def model (t d : ℝ) :=
  1 + (F₁ d - A d) / t + (F₂ d + B₄ d - A d * F₁ d) / t^2

def err (d : ℝ) :=
  (X4 d + X6 d) + d * X4 d / 3 + 2*d^2*X2 d/27 + remF d

def shifted (t d : ℕ) := V (t+1) d * tilt t d

theorem shifted_uniform (t d : ℕ) (ht : 16 ≤ t) :
    |shifted t d - model t d| ≤ err d / (t:ℝ)^3 := by
  have hp : (0 : ℝ) < t := by exact_mod_cast (show 0 < t by omega)
  have hd : (0 : ℝ) ≤ d := by positivity
  have hV := V_nonneg (t+1) d
  obtain ⟨h₁,h₂,h₃⟩ := V_approx t d ht
  obtain ⟨hx,hy,hz,_⟩ := X_nonneg d
  have h₄ : |V (t+1) d * (tilt t d - 1 - F₁ d/t - F₂ d/(t:ℝ)^2)| ≤ remF d/(t:ℝ)^3 := by
    by_cases h : d ≤ t
    · have hv := (le_min_iff.mp (extended t d ht).2).1
      rw [abs_mul, abs_of_nonneg hV]
      exact le_trans (mul_le_of_le_one_left (abs_nonneg _) hv)
        (tilt_approx _ _ hp hd (by exact_mod_cast h))
    · rw [V_vanish t d, zero_mul, abs_zero]
      unfold remF
      positivity
  have f₁ : 0 ≤ F₁ d/t := by unfold F₁; positivity
  have f₂ : 0 ≤ F₂ d/(t:ℝ)^2 := by
    apply div_nonneg _ (sq_nonneg _)
    cases d <;> unfold F₂ <;> push_cast <;> ring_nf <;> positivity
  have hf : F₂ d/(t:ℝ)^2 ≤ 2*(d:ℝ)^2/9/(t:ℝ)^2 := by
    unfold F₂
    exact div_le_div_of_nonneg_right (by linarith) (sq_nonneg _)
  have h₂' := mul_le_mul_of_nonneg_left h₂ f₁
  have h₃' := mul_le_mul hf h₃ (abs_nonneg _) (by positivity)
  rw [← abs_of_nonneg f₁, ← abs_mul, abs_of_nonneg f₁] at h₂'
  rw [← abs_of_nonneg f₂, ← abs_mul] at h₃'
  obtain ⟨a,b⟩ := abs_le.mp h₁
  obtain ⟨c,e⟩ := abs_le.mp h₂'
  obtain ⟨f,g⟩ := abs_le.mp h₃'
  obtain ⟨i,j⟩ := abs_le.mp h₄
  unfold shifted model err
  unfold F₁ A at *
  exact abs_le.mpr ⟨by linear_combination a+c+f+i, by linear_combination b+e+g+j⟩

theorem mass₀ :
    HasSum (fun n : ℕ ↦ 1/(n.factorial : ℝ)) (Real.exp 1) := by
  rw [Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum_div]
  simpa using (Real.summable_pow_div_factorial 1).hasSum

theorem shift_mass (p : ℝ → ℝ) (s : ℝ)
    (h : HasSum (fun n : ℕ ↦ p n / n.factorial) s) :
    HasSum (fun n : ℕ ↦ (n:ℝ) * p ((n:ℝ)-1) / n.factorial) s := by
  rw [← hasSum_nat_add_iff' 1]
  simp only [sum_range_one, Nat.cast_zero, zero_mul, zero_div, sub_zero]
  apply h.congr_fun
  intro n
  rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one, add_sub_cancel_right]
  field_simp

def fall : ℕ → ℝ → ℝ
  | 0, _ => 1
  | k+1, d => d * fall k (d-1)

theorem fall_mass (k : ℕ) :
    HasSum (fun n : ℕ ↦ fall k n / n.factorial) (Real.exp 1) := by
  induction k with
  | zero => exact mass₀
  | succ k ih => exact shift_mass _ _ ih

theorem model_mass (t : ℝ) :
    HasSum (fun n : ℕ ↦ model t n / n.factorial) (Real.exp 1) := by
  have h₁ := (((fall_mass 1).sub (fall_mass 2)).div_const 3).div_const t
  have h₂ := ((((fall_mass 1).div_const 18).sub ((fall_mass 3).div_const 9)).add
    ((fall_mass 4).div_const 18)).div_const (t^2)
  have h := (mass₀.add h₁).add h₂
  convert h using 1
  · funext n
    norm_num [model, F₁, A, F₂, B₄, X4, X2, fall]
    ring
  · ring

theorem err_mass :
    HasSum (fun n : ℕ ↦ err n / n.factorial) (3559 / 324 * Real.exp 1) := by
  have h₁ := ((fall_mass 1).mul_left (89/108)).add ((fall_mass 2).mul_left (280/81))
  have h₂ := ((fall_mass 3).mul_left (212/81)).add ((fall_mass 4).mul_left (223/81))
  have h₃ := ((fall_mass 5).div_const 3).add (fall_mass 6)
  convert (h₁.add h₂).add h₃ using 1 <;> try rfl
  · funext n
    norm_num [err, remF, X6, X4, X2, fall]
    ring
  · ring

def K (t d : ℕ) : ℝ := shifted t (d+1) / (d+1).factorial / (Real.exp 1 - 1)

theorem shifted_vanish (t d : ℕ) (hd : t < d) : shifted t d = 0 := by
  simp [shifted, V_vanish t d hd]

theorem row_error (t : ℕ) (ht : 16 ≤ t := by omega) :
    |(∑ d ∈ range t, K t d) - 1| ≤ 21 / (t:ℝ)^3 := by
  have hp : (0 : ℝ) < t := by exact_mod_cast (show 0 < t by omega)
  have he : 0 < Real.exp 1 - 1 := by linarith [Real.exp_one_gt_d9]
  have hs : HasSum (fun n : ℕ ↦ shifted t n / n.factorial)
      (∑ n ∈ range (t+1), shifted t n / n.factorial) := by
    apply hasSum_sum_of_ne_finset_zero
    intro n hn
    simp only [mem_range] at hn
    rw [shifted_vanish _ _ (by omega), zero_div]
  have h := (hs.sub (model_mass t)).norm_le_of_bounded
    (err_mass.div_const ((t:ℝ)^3)) (by
      intro d
      rw [Real.norm_eq_abs, ← sub_div, abs_div, abs_of_nonneg (by positivity : 0 ≤
        (d.factorial:ℝ)), div_right_comm (err d)]
      exact div_le_div_of_nonneg_right (shifted_uniform t d ht) (by positivity))
  have h₀ : shifted t 0 = 1 := by
    have hx : (t:ℝ) + 1/2 ≠ 0 := by positivity
    simp only [shifted, V_zero, tilt, Nat.cast_zero, sub_zero, div_self hx, Real.one_rpow, one_mul]
  rw [Real.norm_eq_abs, sum_range_succ', h₀, Nat.factorial_zero, Nat.cast_one, div_one] at h
  unfold K
  rw [← sum_div, div_sub_one he.ne', abs_div, abs_of_pos he]
  apply (div_le_iff₀ he).mpr
  rw [show (∑ i ∈ range t, shifted t (i+1)/(i+1).factorial) - (Real.exp 1-1) =
    (∑ i ∈ range t, shifted t (i+1)/(i+1).factorial) + 1 - Real.exp 1 by ring]
  apply le_trans h
  calc
    _ ≤ 21 * (Real.exp 1 - 1) / (t:ℝ)^3 :=
      div_le_div_of_nonneg_right (by linarith [Real.exp_one_gt_d9]) (by positivity)
    _ = _ := by ring

end
end A261280

/-!
# Explicit envelope with excess jump moment less than one
-/

namespace A261280
noncomputable section

open Finset

def env (d : ℕ) : ℝ :=
  (1+((d:ℝ)+1)/4) / (d+1).factorial / (Real.exp 1 - 1)

def excess : ℝ := (1 + Real.exp 1 / 4) / (Real.exp 1 - 1)

theorem exp_pos : 0 < Real.exp 1 - 1 := by linarith [Real.exp_one_gt_d9]

theorem env_nonneg (d : ℕ) : 0 ≤ env d := by
  unfold env
  exact div_nonneg (by positivity) exp_pos.le

theorem excess_lt_one : excess < 1 := by
  unfold excess
  rw [div_lt_one exp_pos]
  linarith [Real.exp_one_gt_d9]

theorem env_mass : HasSum (fun d : ℕ ↦ env d * d) excess := by
  have h := (((fall_mass 1).sub mass₀).add ((fall_mass 2).div_const 4))
  have h' := (hasSum_nat_add_iff' 1).mpr h
  simp only [sum_range_one, fall, Nat.cast_zero, zero_mul, zero_div, Nat.factorial_zero,
    Nat.cast_one, mul_one, div_one] at h'
  convert h'.div_const (Real.exp 1 - 1) using 1 <;> try rfl
  · funext n
    unfold env
    push_cast
    ring
  · unfold excess
    ring

theorem bound_tilt (t d : ℝ) (ht : 16 ≤ t) (hd : 0 ≤ d) (hle : d ≤ t) :
    tilt t d ≤ 1 + d/4 := by
  have hp : 0 < t+1/2-d := by linarith
  have ho : 1 ≤ (3/4+3*d/16+d^2/64)*(t+1/2-d) := by
    by_cases h : 6 ≤ d
    · have h₁ : 2 ≤ 3/4 + 3*d/16 + d^2/64 := by nlinarith
      have h₂ : 1/2 ≤ t+1/2-d := by linarith
      nlinarith only [mul_le_mul h₁ h₂ (by norm_num) (by linarith)]
    · have h₁ : 3/4 ≤ 3/4 + 3*d/16 + d^2/64 := by nlinarith
      have h₂ : 2 ≤ t+1/2-d := by linarith
      nlinarith only [mul_le_mul h₁ h₂ (by norm_num) (by linarith)]
  have hcube : (t+1/2)/(t+1/2-d) ≤ (1+d/4)^3 := by
    rw [div_le_iff₀ hp]
    linear_combination d * ho
  have htpos : 0 < t := by linarith
  apply le_of_pow_le_pow_left₀ (by decide : 3 ≠ (0:ℕ)) (by positivity)
  unfold tilt
  rw [← Real.rpow_mul_natCast (by positivity),
    show (1/3 : ℝ)*((3:ℕ):ℝ) = 1 by norm_num, Real.rpow_one]
  exact hcube

theorem K_ge (t d : ℕ) (hd : d < t) : 0 ≤ K t d := by
  have h : (d:ℝ)+1 ≤ t := by exact_mod_cast hd
  have ht : 0 < (t:ℝ)+1/2-((d+1:ℕ):ℝ) := by push_cast; linarith
  have := V_nonneg (t+1) (d+1)
  unfold K shifted tilt
  exact div_nonneg (by positivity) exp_pos.le

theorem K_le (t d : ℕ) (hd : d < t) (ht : 16 ≤ t := by omega) : K t d ≤ env d := by
  have hv := (le_min_iff.mp (extended t (d+1) ht).2).1
  have hd' : ((d+1:ℕ):ℝ) ≤ t := by exact_mod_cast hd
  have htd : 0 < (t:ℝ)+1/2-((d+1:ℕ):ℝ) := by linarith
  have hp : 0 ≤ tilt t (d+1:ℕ) := by unfold tilt; positivity
  unfold K shifted env
  apply div_le_div_of_nonneg_right _ exp_pos.le
  apply div_le_div_of_nonneg_right _ (by positivity)
  apply le_trans (mul_le_of_le_one_left hp hv)
  push_cast at hd' ⊢
  exact bound_tilt _ _ (by exact_mod_cast ht) (by positivity) hd'

theorem env_sum (n : ℕ) : (∑ d ∈ range n, env d * d) ≤ excess := by
  rw [← env_mass.tsum_eq]
  exact env_mass.summable.sum_le_tsum _ (fun d _ ↦ mul_nonneg (env_nonneg _) (by positivity))

end
end A261280

/-!
# Absolute variation for the real shifted Stirling renewal

A finite-sum convolution estimate permits the proof without any interchange of
conditionally convergent sums.
-/

namespace A261280
noncomputable section
open Finset Filter Topology

def Renewal (y : ℕ → ℝ) : Prop :=
  ∀ t : ℕ, 16 ≤ t → y t = ∑ d ∈ range t, K t d * y (t-1-d)

private theorem step_cap (t : ℝ) (ht : 100 ≤ t) :
    (1 + 21/t^3) * (2-1/t) ≤ 2 - 1/(t+1) := by
  have hp : 0 < t := by linarith
  field_simp
  nlinarith only [mul_le_mul_of_nonneg_left ht (by positivity : 0 ≤ t^2),
    mul_le_mul_of_nonneg_left ht hp.le, ht]

theorem renewal_bounded {y : ℕ → ℝ} (h : Renewal y) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ j, |y j| ≤ C := by
  let H := ∑ i ∈ range 100, |y i|
  have hH : 0 ≤ H := sum_nonneg fun i _ ↦ abs_nonneg _
  have hb (j : ℕ) : |y j| ≤ H*(2-1/((j:ℝ)+1)) := by
    induction j using Nat.strong_induction_on with
    | h j ih =>
      by_cases hj : j < 100
      · have hle : |y j| ≤ H := single_le_sum (f := fun i ↦ |y i|)
          (fun _ _ ↦ abs_nonneg _) (mem_range.mpr hj)
        apply le_trans hle
        exact le_mul_of_one_le_right hH (by
          have hx : 1/((j:ℝ)+1) ≤ 1 := (div_le_one (by positivity)).mpr (by simp)
          linarith)
      have hj' : 100 ≤ (j:ℝ) := by exact_mod_cast (Nat.le_of_not_gt hj)
      have hp : (0:ℝ) < j := by linarith
      have hc : 0 ≤ 2-1/(j:ℝ) := sub_nonneg.mpr ((div_le_iff₀ hp).mpr (by linarith))
      have hm := (abs_le.mp (row_error j)).2
      rw [h j (by omega)]
      calc
        _ ≤ ∑ d ∈ range j, |K j d * y (j-1-d)| := abs_sum_le_sum_abs _ _
        _ ≤ ∑ d ∈ range j, K j d * (H*(2-1/(j:ℝ))) := by
          apply sum_le_sum
          intro d hd
          have hd' := mem_range.mp hd
          have hk := K_ge j d hd'
          rw [abs_mul, abs_of_nonneg hk]
          apply mul_le_mul_of_nonneg_left _ hk
          apply le_trans (ih _ (show j-1-d < j by omega))
          apply mul_le_mul_of_nonneg_left _ hH
          apply sub_le_sub_left
          apply one_div_le_one_div_of_le (by positivity)
          exact_mod_cast (show j-1-d+1 ≤ j by omega)
        _ = (∑ d ∈ range j, K j d) * (H*(2-1/(j:ℝ))) := (sum_mul _ _ _).symm
        _ ≤ (1 + 21/(j:ℝ)^3) * (H*(2-1/(j:ℝ))) :=
          mul_le_mul_of_nonneg_right (by linarith only [hm]) (mul_nonneg hH hc)
        _ = H*((1+21/(j:ℝ)^3)*(2-1/(j:ℝ))) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left (step_cap _ hj') hH
  refine ⟨H*2,by positivity,fun j ↦ ?_⟩
  exact le_trans (hb j) (mul_le_mul_of_nonneg_left (sub_le_self _ (by positivity)) hH)

def jump (y : ℕ → ℝ) (j : ℕ) := |y (j+1) - y j|
def tv (y : ℕ → ℝ) (n : ℕ) := ∑ j ∈ range n, jump y j

theorem tv_nonneg (y : ℕ → ℝ) (j : ℕ) : 0 ≤ tv y j :=
  sum_nonneg fun _ _ ↦ abs_nonneg _

theorem tv_mono (y : ℕ → ℝ) : Monotone (tv y) := by
  intro j k h
  exact sum_le_sum_of_subset_of_nonneg (range_mono h) (fun _ _ _ ↦ abs_nonneg _)

theorem tv_distance (y : ℕ → ℝ) (j d : ℕ) :
    |y (j-d)-y j| ≤ tv y j - tv y (j-d) := by
  have hh : ∑ i ∈ Ico (j-d) j, (y (i+1)-y i) = y j - y (j-d) := by
    rw [sum_Ico_eq_sub _ (Nat.sub_le j d),sum_range_sub,sum_range_sub]
    ring
  unfold tv jump
  rw [abs_sub_comm, ← hh, ← sum_Ico_eq_sub _ (Nat.sub_le j d)]
  exact abs_sum_le_sum_abs _ _

theorem window_estimate (y : ℕ → ℝ) (n d : ℕ) (hd : d ≤ n) :
    ∑ j ∈ range n, (tv y j - tv y (j-d)) ≤ (d:ℝ)*tv y n := by
  have h₁ : ∑ j ∈ range (n-d), tv y j ≤ ∑ j ∈ range n, tv y (j-d) := by
    conv_rhs => rw [← Nat.add_sub_of_le hd, sum_range_add]
    simp only [Nat.add_sub_cancel_left]
    exact le_add_of_nonneg_left (sum_nonneg fun _ _ ↦ tv_nonneg _ _)
  have h₂ : ∑ j ∈ range n, tv y j =
      (∑ j ∈ range (n-d), tv y j) + ∑ j ∈ range d, tv y (n-d+j) := by
    rw [← sum_range_add, Nat.sub_add_cancel hd]
  have h₃ : ∑ j ∈ range d, tv y (n-d+j) ≤ (d:ℝ) * tv y n := by
    simpa only [card_range,nsmul_eq_mul] using sum_le_card_nsmul (range d)
      (fun j ↦ tv y (n-d+j)) (tv y n) (by
        intro j hj
        have := mem_range.mp hj
        exact tv_mono _ (by omega))
  rw [sum_sub_distrib,h₂]
  linarith

theorem sum_memory (y : ℕ → ℝ) (n : ℕ) :
    (∑ j ∈ range n, ∑ d ∈ range n, env d * (tv y j - tv y (j-d))) ≤
      excess * tv y n := by
  rw [sum_comm]
  calc
    _ ≤ ∑ d ∈ range n, env d * d * tv y n := by
      apply sum_le_sum
      intro d hd
      rw [← mul_sum,mul_assoc]
      exact mul_le_mul_of_nonneg_left (window_estimate _ _ _ (mem_range.mp hd).le) (env_nonneg _)
    _ = (∑ d ∈ range n, env d * d) * tv y n := (sum_mul _ _ _).symm
    _ ≤ _ := mul_le_mul_of_nonneg_right (env_sum n) (tv_nonneg _ _)

end
end A261280

namespace A261280
noncomputable section
open Finset Filter Topology

def forcing (y : ℕ → ℝ) (C : ℝ) (j : ℕ) : ℝ :=
  (if j < 16 then jump y j else 0) + (21/((j+1:ℕ):ℝ)^3)*C

theorem summable_forcing (y : ℕ → ℝ) (C : ℝ) : Summable (forcing y C) := by
  have h₁ : Summable (fun j ↦ if j < 16 then jump y j else 0) := by
    apply (hasSum_sum_of_ne_finset_zero (s := range 16) _).summable
    intro j hj
    simp only [mem_range] at hj
    exact if_neg hj
  have h₂ : Summable (fun n : ℕ ↦ 1/(n:ℝ)^3) :=
    Real.summable_one_div_nat_pow.mpr (by decide)
  have h₃ := (((summable_nat_add_iff 1).mpr h₂).mul_left 21).mul_right C
  exact h₁.add (by simpa [div_eq_mul_inv] using h₃)

theorem forcing_nonneg (y : ℕ → ℝ) (C : ℝ) (hc : 0 ≤ C) (j : ℕ) :
    0 ≤ forcing y C j := by
  unfold forcing jump
  split <;> positivity

theorem jump_estimate {y : ℕ → ℝ} (h : Renewal y) (C : ℝ) (hc : 0 ≤ C)
    (hb : ∀ j, |y j| ≤ C) (n j : ℕ) (hj : j < n) :
    jump y j ≤ forcing y C j + ∑ d ∈ range n, env d * (tv y j - tv y (j-d)) := by
  have hpos (d : ℕ) : 0 ≤ env d * (tv y j - tv y (j-d)) :=
    mul_nonneg (env_nonneg _) (sub_nonneg.mpr (tv_mono _ (Nat.sub_le _ _)))
  by_cases hu : j < 16
  · apply le_add_of_le_of_nonneg _ (sum_nonneg fun d _ ↦ hpos d)
    unfold forcing
    rw [if_pos hu]
    exact le_add_of_nonneg_right (by positivity)
  have h₁ : y (j+1) - y j =
      ((∑ d ∈ range (j+1), K (j+1) d) - 1) * y j +
      ∑ d ∈ range (j+1), K (j+1) d * (y (j-d) - y j) := by
    rw [h _ (by omega), sub_mul, one_mul, sum_mul]
    simp only [Nat.add_sub_cancel,mul_sub,sum_sub_distrib]
    ring
  unfold jump
  rw [h₁]
  apply le_trans (abs_add_le _ _)
  apply add_le_add
  · unfold forcing
    rw [if_neg hu,zero_add,abs_mul]
    exact mul_le_mul (row_error _) (hb _) (abs_nonneg _) (by positivity)
  · apply le_trans (abs_sum_le_sum_abs _ _)
    apply le_trans _ (sum_le_sum_of_subset_of_nonneg (range_mono hj) (fun i _ _ ↦ hpos i))
    apply sum_le_sum
    intro d hd
    have hd' := mem_range.mp hd
    rw [abs_mul,abs_of_nonneg (K_ge _ _ hd')]
    exact mul_le_mul (K_le _ _ hd') (tv_distance y _ _) (abs_nonneg _)
      (env_nonneg _)

theorem renewal_variation {y : ℕ → ℝ} (h : Renewal y) : Summable (jump y) := by
  obtain ⟨C,hc,hb⟩ := renewal_bounded h
  have hs := summable_forcing y C
  have hp : 0 < 1 - excess := sub_pos.mpr excess_lt_one
  apply summable_of_sum_range_le (c := (∑' j, forcing y C j) / (1 - excess))
    (fun n ↦ abs_nonneg _)
  intro n
  change tv y n ≤ _
  have hu : tv y n ≤ (∑' j, forcing y C j) + excess * tv y n := by
    apply le_trans (sum_le_sum fun j hj ↦ jump_estimate h C hc hb n j (mem_range.mp hj))
    rw [sum_add_distrib]
    exact add_le_add (hs.sum_le_tsum _ (fun j _ ↦ forcing_nonneg y C hc j)) (sum_memory y n)
  rw [le_div_iff₀ hp]
  linarith

theorem renewal_limit {y : ℕ → ℝ} (h : Renewal y) :
    ∃ L : ℝ, Tendsto y atTop (𝓝 L) := by
  apply cauchySeq_tendsto_of_complete
  apply cauchySeq_of_summable_dist
  have hv := renewal_variation h
  unfold jump at hv
  simpa only [Real.dist_eq, abs_sub_comm, Nat.succ_eq_add_one] using hv

end
end A261280

/-!
# The real sequence of the R2 reduction

The weight normalization and recurrence are from the R2 reduction by anywheredoor.
-/

namespace A261280
noncomputable section

open Finset Filter Topology

def Recurrence (w : ℕ → ℝ) : Prop :=
  w 0 = 0 ∧ w 1 = 1 ∧ ∀ n : ℕ, 2 ≤ n →
      w n = (∑ k : Fin n, (Nat.stirlingSecond n k.val : ℝ) * B k.val * w k.val) /
        ((Real.exp 1 - 1) * B n)

def realW : ℕ → ℝ
  | 0 => 0
  | 1 => 1
  | j+2 => (∑ k : Fin (j+2), (Nat.stirlingSecond (j+2) k.val : ℝ) * B k.val * realW k.val) /
        ((Real.exp 1 - 1) * B (j+2))
termination_by n => n
decreasing_by exact k.isLt

theorem realW_spec : Recurrence realW := by
  refine ⟨by rw [realW], by rw [realW], ?_⟩
  intro n hn
  obtain ⟨j,rfl⟩ : ∃ j, n = j+2 := ⟨n-2,by omega⟩
  rw [realW]

def scale (t : ℕ) : ℝ := ((t:ℝ) + 1/2) ^ (1/3:ℝ)
def Y (w : ℕ → ℝ) (t : ℕ) := scale t * w (t+1)

theorem scale_pos (t : ℕ) : 0 < scale t := by unfold scale; positivity

theorem scale_ratio (t d : ℕ) (hd : d < t) :
    tilt t (d+1:ℕ) = scale t / scale (t-1-d) := by
  have h : (t:ℝ)+1/2-((d+1:ℕ):ℝ) = ((t-1-d:ℕ):ℝ)+1/2 := by
    rw [Nat.cast_sub (by omega : d ≤ t-1),Nat.cast_sub (by omega : 1 ≤ t)]
    push_cast
    ring
  unfold tilt scale
  rw [h,Real.div_rpow (by positivity) (by positivity)]

theorem scale_step (w : ℕ → ℝ) (t d : ℕ) (hd : d < t) :
    scale t * ((Nat.stirlingSecond (t+1) (t-1-d+1) : ℝ) * B (t-1-d+1) * w (t-1-d+1) /
      ((Real.exp 1 - 1) * B (t+1))) =
      K t d * Y w (t-1-d) := by
  have hh := scale_pos (t-1-d)
  have hx := B_pos (t+1)
  have he := exp_pos
  unfold K shifted V Y
  rw [scale_ratio _ _ hd,show t+1-(d+1) = t-1-d+1 by omega]
  field_simp

theorem Y_recurrence {w : ℕ → ℝ} (h : Recurrence w) (t : ℕ) (ht : 1 ≤ t := by omega) :
    Y w t = ∑ d ∈ range t, K t d * Y w (t-1-d) := by
  unfold Y
  rw [h.2.2 (t+1) (by omega)]
  rw [Fin.sum_univ_eq_sum_range (fun i : ℕ ↦
    (Nat.stirlingSecond (t+1) i : ℝ) * B i * w i) (t+1)]
  rw [sum_range_succ',h.1,mul_zero,add_zero,← sum_range_reflect, sum_div,mul_sum]
  apply sum_congr rfl
  intro d hd
  exact scale_step w t d (mem_range.mp hd)

theorem Y_renewal {w : ℕ → ℝ} (h : Recurrence w) : Renewal (Y w) :=
  fun t ht ↦ Y_recurrence h t

theorem shifted_limit_iff (w : ℕ → ℝ) (L : ℝ) :
    Tendsto (fun n : ℕ ↦ ((n:ℝ)-1/2)^(1/3:ℝ) * w n) atTop (𝓝 L) ↔
    Tendsto (Y w) atTop (𝓝 L) := by
  rw [← tendsto_add_atTop_iff_nat 1]
  simp only [Nat.cast_add, Nat.cast_one, show ∀ n : ℝ, n+1-1/2 = n+1/2 by
    intro n; ring]
  exact Iff.rfl

theorem R2_limit {w : ℕ → ℝ} (h : Recurrence w) :
    ∃ L : ℝ, Tendsto (fun n : ℕ ↦ ((n:ℝ)-1/2)^(1/3:ℝ) * w n) atTop (𝓝 L) := by
  obtain ⟨L,hL⟩ := renewal_limit (Y_renewal h)
  exact ⟨L,(shifted_limit_iff _ _).mpr hL⟩

end
end A261280

/-!
# Uniform bound on the real sequence and control of long jumps

The twelfth factorial moment dominates every term excluded by a window
of 32 ranks starting at 2968.
-/

namespace A261280
noncomputable section
open Finset Filter Topology

theorem V_upper (t d : ℕ) (hd : d ≤ t) : V (t+1) d ≤ 1 := by
  by_cases ht : 3 ≤ t
  · exact (le_min_iff.mp (bounds _ _ ht hd).2).1
  have ht' : t ≤ 2 := by omega
  interval_cases t <;> interval_cases d <;>
    norm_num [V,B,Nat.factorial,Nat.stirlingSecond]

theorem fact_mass :
    HasSum (fun d : ℕ ↦ 1/((d+1).factorial:ℝ)/(Real.exp 1-1)) 1 := by
  have h := (hasSum_nat_add_iff' 1).mpr mass₀
  simp only [sum_range_one,Nat.factorial_zero,Nat.cast_one,div_one] at h
  simpa only [div_self exp_pos.ne'] using h.div_const (Real.exp 1-1)

theorem K_scale (w : ℕ → ℝ) (t d : ℕ) (hd : d < t) :
    K t d * Y w (t-1-d) =
      scale t * (V (t+1) (d+1) / (d+1).factorial / (Real.exp 1 - 1) * w (t-d)) := by
  have hh := scale_pos (t-1-d)
  have he := exp_pos
  unfold K shifted Y
  rw [scale_ratio _ _ hd,show t-1-d+1 = t-d by omega]
  field_simp

theorem real_bound {w : ℕ → ℝ} (h : Recurrence w) (n : ℕ) : |w n| ≤ 1 := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    match n with
    | 0 => simp [h.1]
    | 1 => simp [h.2.1]
    | t+2 =>
      have hs := scale_pos (t+1)
      apply le_of_mul_le_mul_left _ hs
      rw [mul_one,← abs_of_pos hs, ← abs_mul, ← Y, Y_recurrence h _, abs_of_pos hs]
      apply le_trans (abs_sum_le_sum_abs _ _)
      calc
        _ ≤ ∑ d ∈ range (t+1), scale (t+1) *
            (1/((d+1).factorial:ℝ)/(Real.exp 1-1)) := by
          apply sum_le_sum
          intro d hd
          have hd' := mem_range.mp hd
          have hv := V_nonneg (t+1+1) (d+1)
          have he := exp_pos
          rw [K_scale w _ _ hd',abs_mul,abs_of_pos hs,abs_mul,
            abs_of_nonneg (by positivity : 0 ≤ V (t+1+1) (d+1)/(d+1).factorial/(Real.exp 1-1))]
          apply mul_le_mul_of_nonneg_left _ hs.le
          apply le_trans (mul_le_of_le_one_right (by positivity) (ih _ (by omega :
            t+1-d < t+2)))
          exact div_le_div_of_nonneg_right
            (div_le_div_of_nonneg_right (V_upper _ _ hd') (by positivity)) he.le
        _ ≤ _ := by
          rw [← mul_sum]
          apply mul_le_of_le_one_right hs.le
          conv_rhs => rw [← fact_mass.tsum_eq]
          exact fact_mass.summable.sum_le_tsum _ (fun i _ ↦
            div_nonneg (by positivity) exp_pos.le)

theorem Y_short {w : ℕ → ℝ} (h : Recurrence w) (t : ℕ) (ht : t < 2968) : |Y w t| ≤ 15 := by
  unfold Y
  rw [abs_mul,abs_of_pos (scale_pos _)]
  apply le_trans (mul_le_of_le_one_right (scale_pos _).le (real_bound h _))
  apply le_of_pow_le_pow_left₀ (by decide : 3 ≠ (0:ℕ)) (by norm_num)
  unfold scale
  rw [← Real.rpow_mul_natCast (by positivity),
    show (1/3:ℝ)*((3:ℕ):ℝ) = 1 by norm_num, Real.rpow_one]
  have hh : (t:ℝ) ≤ 2968 := by exact_mod_cast ht.le
  linarith

theorem fall_bound (n : ℕ) (x z : ℝ) (hx : 0 ≤ x) (hz : x+n ≤ z) : x^n ≤ fall n z := by
  induction n generalizing z with
  | zero => simp [fall]
  | succ n ih =>
    rw [fall,pow_succ']
    push_cast at hz
    exact mul_le_mul (by linarith) (ih _ (by linarith)) (by positivity) (by linarith)

theorem fall_nn (n d : ℕ) : 0 ≤ fall n d := by
  induction n generalizing d with
  | zero => simp [fall]
  | succ n ih =>
    cases d with
    | zero => simp [fall]
    | succ d =>
      rw [fall,Nat.cast_succ,add_sub_cancel_right]
      exact mul_nonneg (by positivity) (ih _)

def budget (d : ℕ) : ℝ := fall 12 (d+1:ℕ) / (d+1).factorial / 4

theorem budget_nonneg (d : ℕ) : 0 ≤ budget d := by
  have hh := fall_nn 12 (d+1)
  unfold budget
  positivity

theorem budget_bound (t : ℕ) : ∑ d ∈ range t, budget d ≤ 1 := by
  have h := (hasSum_nat_add_iff' 1).mpr (fall_mass 12)
  have hz : fall 12 0 = 0 := by rw [fall]; ring
  simp only [sum_range_one,Nat.cast_zero,hz,zero_div,sub_zero] at h
  have hh : HasSum budget (Real.exp 1 / 4) := h.div_const 4
  apply le_trans (hh.summable.sum_le_tsum (range t) (fun d _ ↦ budget_nonneg d))
  rw [hh.tsum_eq]
  linarith [Real.exp_one_lt_d9]

theorem long_jump (t d : ℕ) (ht : 3000 ≤ t) (hd : d < t) (ho : t-1-d < 2968) :
    K t d * 16 ≤ budget d / (t:ℝ)^3 := by
  have hp : 0 < (t:ℝ) := by exact_mod_cast (show 0 < t by omega)
  let z : ℝ := (d:ℝ)+1
  have hz : 32 ≤ z := by unfold z; exact_mod_cast (show 32 ≤ d+1 by omega)
  have htz : (t:ℝ) ≤ 100*z := by
    unfold z
    exact_mod_cast (show t ≤ 100*(d+1) by omega)
  have hz' : 0 ≤ z := by linarith
  have hu : (1+z/4)*16*(t:ℝ)^3 ≤ fall 12 z/4 := by
    calc
      _ ≤ z*16*(100*z)^3 := by gcongr; linarith
      _ ≤ (z/2)^12/4 := by
        have hw : (32:ℝ)^8 ≤ z^8 := by gcongr
        nlinarith only [mul_le_mul_of_nonneg_left hw (show 0 ≤ z^4 by positivity),
          show 0 ≤ z^4 by positivity]
      _ ≤ _ := div_le_div_of_nonneg_right
        (fall_bound _ _ _ (by positivity) (by push_cast; linarith)) (by norm_num)
  apply le_trans (mul_le_mul_of_nonneg_right (K_le _ _ hd) (by norm_num))
  unfold env budget
  have he : 1 ≤ Real.exp 1 - 1 := by linarith [Real.exp_one_gt_d9]
  apply le_trans (mul_le_mul_of_nonneg_right (div_le_self (by positivity) he) (by norm_num))
  push_cast
  change (1+z/4) / (d+1).factorial * 16 ≤ fall 12 z / (d+1).factorial / 4 / (t:ℝ)^3
  rw [le_div_iff₀ (by positivity)]
  convert div_le_div_of_nonneg_right hu (by positivity : 0 ≤ ((d+1).factorial:ℝ)) using 1 <;> ring

end
end A261280

/-!
# Propagation from a finite window to the limiting constant

The numerical hypothesis is only about 32 explicit ranks. A monotone radius
with an inverse-square correction replaces products of row errors.
-/

namespace A261280
noncomputable section
open Finset Filter Topology

def center : ℝ := 0.7225975
def tolerance : ℝ := 0.0000011
def radius (t : ℕ) := tolerance - 9/((t:ℝ)+1)^2

def Window (w : ℕ → ℝ) : Prop :=
  ∀ t : ℕ, 2968 ≤ t → t < 3000 → |Y w t - center| ≤ 0.00000005

theorem center_pos : 0 < center := by norm_num [center]

theorem radius_mono : Monotone radius := by
  intro t u h
  unfold radius
  gcongr

theorem radius_start (t : ℕ) (ht : 2968 ≤ t) : 0.00000005 ≤ radius t := by
  exact le_trans (by norm_num [radius,tolerance]) (radius_mono ht)

theorem radius_step (t : ℕ) (ht : 3000 ≤ t) :
    (1+21/(t:ℝ)^3) * radius (t-1) + 1/(t:ℝ)^3 + 21/(t:ℝ)^3*center ≤ radius t := by
  have hr : (3000:ℝ) ≤ t := by exact_mod_cast ht
  have hp : (0:ℝ) < t := by linarith
  have h₁ : radius (t-1) ≤ tolerance := sub_le_self _ (by positivity)
  have h₂ : 21 * (tolerance+center) + 1 ≤ 17 := by norm_num [tolerance,center]
  have h₃ : radius (t-1) + 17/(t:ℝ)^3 ≤ radius t := by
    unfold radius
    rw [Nat.cast_sub (by omega : 1 ≤ t),Nat.cast_one,sub_add_cancel]
    field_simp
    nlinarith only [mul_le_mul_of_nonneg_left hr hp.le,hr]
  calc
    _ = radius (t-1) + (21 * (radius (t-1) + center) + 1)/(t:ℝ)^3 := by ring
    _ ≤ radius (t-1) + 17/(t:ℝ)^3 := by
      apply add_le_add le_rfl
      exact div_le_div_of_nonneg_right (by linarith) (by positivity)
    _ ≤ _ := h₃

theorem window_transfer {w : ℕ → ℝ} (h : Recurrence w) (hw : Window w)
    (t : ℕ) (ht : 2968 ≤ t) : |Y w t - center| ≤ radius t := by
  induction t using Nat.strong_induction_on with
  | h t ih =>
    by_cases hsmall : t < 3000
    · exact le_trans (hw t ht hsmall) (radius_start t ht)
    have ht' := Nat.le_of_not_gt hsmall
    have hp : (0:ℝ) < t := by exact_mod_cast (show 0 < t by omega)
    have hr : 0 ≤ radius (t-1) := by
      linarith [radius_start (t-1) (by omega)]
    have hk (d : ℕ) (hd : d ∈ range t) :
        |K t d * (Y w (t-1-d) - center)| ≤
          K t d * radius (t-1) + budget d / (t:ℝ)^3 := by
      have hdt := mem_range.mp hd
      have hK := K_ge _ _ hdt
      rw [abs_mul,abs_of_nonneg hK]
      by_cases hs : t-1-d < 2968
      · have hb : |Y w (t-1-d) - center| ≤ 16 := by
          apply le_trans (abs_sub _ _)
          rw [abs_of_pos center_pos]
          have := Y_short h _ hs
          unfold center
          linarith
        exact le_trans (mul_le_mul_of_nonneg_left hb hK)
          (le_add_of_nonneg_of_le (mul_nonneg hK hr) (long_jump _ _ ht' hdt hs))
      · have hy := ih (t-1-d) (by omega) (by omega)
        apply le_add_of_le_of_nonneg _ (div_nonneg (budget_nonneg d) (by positivity))
        exact mul_le_mul_of_nonneg_left (le_trans hy (radius_mono (Nat.sub_le _ _))) hK
    have hm := row_error t
    have hsum : Y w t - center =
        (∑ d ∈ range t, K t d * (Y w (t-1-d) - center)) +
        ((∑ d ∈ range t, K t d) - 1) * center := by
      rw [Y_recurrence h t, sub_mul,one_mul,sum_mul]
      simp only [mul_sub,sum_sub_distrib]
      ring
    rw [hsum]
    apply le_trans (abs_add_le _ _) (le_trans _ (radius_step _ ht'))
    apply add_le_add
    · apply le_trans (abs_sum_le_sum_abs _ _) (le_trans (sum_le_sum hk) _)
      rw [sum_add_distrib,← sum_mul,← sum_div]
      exact add_le_add (mul_le_mul_of_nonneg_right (by linarith [(abs_le.mp hm).2]) hr)
        (div_le_div_of_nonneg_right (budget_bound _) (by positivity))
    · rw [abs_mul,abs_of_pos center_pos]
      exact mul_le_mul_of_nonneg_right hm center_pos.le

theorem factor_bounds :
    10.779149 ≤ Real.exp 1 * Real.sqrt (2*Real.pi) / (1-Real.exp (-1)) ∧
    Real.exp 1 * Real.sqrt (2*Real.pi) / (1-Real.exp (-1)) ≤ 10.779150 := by
  have hp := Real.exp_pos 1
  have hm := exp_pos
  have hs := Real.sqrt_nonneg (2*Real.pi)
  have hs₂ := Real.sq_sqrt (by positivity : 0 ≤ 2*Real.pi)
  have hlo : 2.50662827 ≤ Real.sqrt (2*Real.pi) := by
    nlinarith only [hs, hs₂,Real.pi_gt_d20]
  have hhi : Real.sqrt (2*Real.pi) ≤ 2.50662828 := by
    nlinarith only [hs, hs₂,Real.pi_lt_d20]
  have h₁ := Real.exp_one_gt_d9
  have h₂ := Real.exp_one_lt_d9
  rw [Real.exp_neg,← one_div,show 1 - 1/Real.exp 1 = (Real.exp 1 - 1)/Real.exp 1 by rw [sub_div,div_self hp.ne'],div_div_eq_mul_div]
  constructor
  · rw [le_div_iff₀ hm]
    calc
      _ ≤ (10.779149 : ℝ)*(2.7182818286-1) := by gcongr
      _ ≤ (2.7182818283 : ℝ) * 2.50662827 * 2.7182818283 := by norm_num
      _ ≤ _ := by gcongr
  · rw [div_le_iff₀ hm]
    calc
      _ ≤ (2.7182818286 : ℝ) * 2.50662828 * 2.7182818286 := by gcongr
      _ ≤ (10.779150 : ℝ)*(2.7182818283-1) := by norm_num
      _ ≤ _ := by gcongr

theorem enclosure {w : ℕ → ℝ} (h : Recurrence w) (hw : Window w) {L : ℝ}
    (hl : Tendsto (Y w) atTop (𝓝 L)) :
    7.7889 ≤ Real.exp 1 * Real.sqrt (2*Real.pi) / (1-Real.exp (-1)) * L ∧
    Real.exp 1 * Real.sqrt (2*Real.pi) / (1-Real.exp (-1)) * L < 7.789 := by
  have hL : |L-center| ≤ tolerance := by
    apply le_of_tendsto (hl.sub_const center).abs
    filter_upwards [eventually_ge_atTop 2968] with t ht
    exact le_trans (window_transfer h hw t ht) (sub_le_self _ (by positivity))
  obtain ⟨a,b⟩ := abs_le.mp hL
  unfold center tolerance at a b
  obtain ⟨f,g⟩ := factor_bounds
  have hl₁ : 0.7225964 ≤ L := by linarith
  have hl₂ : L ≤ 0.7225986 := by linarith
  constructor
  · exact le_trans (by norm_num : (7.7889:ℝ) ≤ (10.779149 : ℝ)*0.7225964)
      (mul_le_mul f hl₁ (by norm_num) (by linarith))
  · exact lt_of_le_of_lt (mul_le_mul g hl₂ (by linarith) (by norm_num))
      (by norm_num : (10.779150:ℝ)*0.7225986 < 7.789)

end
end A261280

/-!
# From the finite enclosure and the local limit to the original target

The two intermediate results are proved below.
-/

namespace A261280
open Filter Topology
open OMA.R_oeis_a261280_R2_rootcopy

theorem real_renewal (h : Window realW) : H2 := by
  obtain ⟨L,hL⟩ := R2_limit realW_spec
  exact ⟨realW,realW_spec.1,realW_spec.2.1,realW_spec.2.2,
    L,hL,enclosure realW_spec h ((shifted_limit_iff _ _).mp hL)⟩

end A261280

namespace A261280
def units : ℕ := 100000000000000000000
def wholeE : ℕ := 171828182845904523540

def entry : ℕ → ℕ → ℕ
  | _, 0 => units
  | 0, _+1 => 0
  | t+1, d+1 =>
    (t+1-d) * ((t-d) * entry t (d+1) + 2 * entry t d) / ((t+2)*(t+1))

def total (f : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | n+1 => total f n + f n

def history : ℕ → ℕ → ℕ
  | 0, 0 => units
  | 0, _+1 => 0
  | t+1, d+1 => history t d
  | t+1, 0 => total (fun d ↦ entry (t+1) (d+1) * history t d) 15 / wholeE

end A261280

namespace A261280

def passes (t : ℕ) : Bool :=
  let z := (2*t+1)*(history t 0 * 100000000)^3
  decide (2*(72259747*units)^3 ≤ z ∧ z ≤ 2*(72259753*units)^3)

def batch : ℕ → Bool
  | 0 => true
  | t+1 => batch t && passes (2968+t)

end A261280

namespace A261280

theorem computed : batch 32 = true := by decide +kernel

theorem interval_checked (t : ℕ) (ht : 2968 ≤ t) (hu : t < 3000) :
    2*(72259747*units)^3 ≤ (2*t+1)*(history t 0 * 100000000)^3 ∧
    (2*t+1)*(history t 0 * 100000000)^3 ≤ 2*(72259753*units)^3 := by
  have check (n : ℕ) (h : batch n = true) (t : ℕ) (ht : 2968 ≤ t) (hu : t < 2968+n) :
      passes t = true := by
    induction n with
    | zero => omega
    | succ n ih =>
      rw [batch,Bool.and_eq_true] at h
      by_cases he : t = 2968+n
      · rw [he]; exact h.2
      · exact ih h.1 (by omega)
  have h := check 32 computed t ht (by omega)
  simpa [passes] using h

end A261280

/-!
# Soundness of the integer recurrence for normalized Stirling weights
-/

namespace A261280
noncomputable section
open Finset

def U (t d : ℕ) : ℝ := V (t+1) d / d.factorial

theorem U_ge (t d : ℕ) : 0 ≤ U t d := div_nonneg (V_nonneg _ _) (by positivity)

theorem U_zero (t d : ℕ) (h : t < d) : U t d = 0 := by simp [U,V_vanish _ _ h]

theorem U_le (t d : ℕ) : U t d ≤ 1 / (d.factorial:ℝ) := by
  by_cases h : t < d
  · rw [U_zero _ _ h]; positivity
  exact div_le_div_of_nonneg_right (V_upper _ _ (by omega)) (by positivity)

theorem U_step (t d : ℕ) :
    U (t+1) (d+1) =
      ((t+1-d:ℕ):ℝ) * (((t-d:ℕ):ℝ)*U t (d+1) + 2*U t d) /
        (((t+2:ℕ):ℝ)*((t+1:ℕ):ℝ)) := by
  by_cases hd : d ≤ t
  · have h := V_step (t+1) (d+1) (by omega) (by omega) (by omega)
    rw [Nat.add_sub_cancel] at h
    unfold U
    rw [Nat.factorial_succ, Nat.cast_sub (by omega : d ≤ t+1),Nat.cast_sub hd]
    push_cast at h ⊢
    field_simp
    linear_combination h
  · rw [U_zero _ _ (by omega),Nat.sub_eq_zero_of_le (by omega : t+1 ≤ d)]
    simp

theorem floor_est (m n : ℕ) (hn : 0 < n) :
    ((m/n:ℕ):ℝ) ≤ (m:ℝ)/n ∧ (m:ℝ)/n ≤ ((m/n:ℕ):ℝ)+1 := by
  have hpos : (0:ℝ) < n := by exact_mod_cast hn
  constructor
  · rw [le_div_iff₀ hpos]
    exact_mod_cast Nat.div_mul_le_self m n
  · rw [div_le_iff₀ hpos]
    exact_mod_cast (Nat.div_lt_iff_lt_mul hn).mp (Nat.lt_succ_self (m/n)) |>.le

theorem row_coeff (t d : ℕ) :
    ((t+1-d:ℕ):ℝ) * (((t-d:ℕ):ℝ)+2) ≤ ((t+2:ℕ):ℝ)*((t+1:ℕ):ℝ) := by
  exact_mod_cast (show (t+1-d)*(t-d+2) ≤ (t+2)*(t+1) by
    rw [mul_comm (t+2)]
    exact Nat.mul_le_mul (by omega) (by omega))

theorem units_pos : 0 < (units:ℝ) := by norm_num [units]

theorem entry_bounds (t d : ℕ) :
    (entry t d:ℝ) ≤ units*U t d ∧ units*U t d ≤ (entry t d:ℝ) + t := by
  induction t generalizing d with
  | zero =>
    cases d with
    | zero => simp [entry, U,V_zero]
    | succ d => simp [entry,U_zero]
  | succ t ih =>
    cases d with
    | zero => simp [entry,U,V_zero]; positivity
    | succ d =>
      have hf := floor_est ((t+1-d)*((t-d)*entry t (d+1)+2*entry t d))
        ((t+2)*(t+1)) (by positivity)
      rw [Nat.cast_mul (t+1-d), Nat.cast_add ((t-d)*_), Nat.cast_mul (t-d),
        Nat.cast_mul 2, Nat.cast_ofNat, Nat.cast_mul (t+2)] at hf
      let k : ℝ := (t+1-d:ℕ)
      let r : ℝ := (t-d:ℕ)
      let den : ℝ := ((t+2:ℕ):ℝ)*((t+1:ℕ):ℝ)
      have hk : 0 ≤ k := by unfold k; positivity
      have hr : 0 ≤ r := by unfold r; positivity
      have hd : 0 < den := by unfold den; positivity
      have hh : (units:ℝ) * U (t+1) (d+1) =
          k*(r*((units:ℝ)*U t (d+1)) + 2*((units:ℝ)*U t d)) / den := by
        rw [U_step]
        unfold k r den
        ring
      rw [entry,hh,Nat.cast_succ t]
      obtain ⟨hl,hu⟩ := ih (d+1)
      obtain ⟨hl',hu'⟩ := ih d
      constructor
      · apply le_trans hf.1
        exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
          (add_le_add (mul_le_mul_of_nonneg_left hl hr)
            (mul_le_mul_of_nonneg_left hl' (by norm_num))) hk) hd.le
      · calc
          _ ≤ k*(r*((entry t (d+1):ℝ)+t) + 2*((entry t d:ℝ)+t))/den :=
            div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
              (add_le_add (mul_le_mul_of_nonneg_left hu hr)
                (mul_le_mul_of_nonneg_left hu' (by norm_num))) hk) hd.le
          _ = k*(r*(entry t (d+1):ℝ) + 2*(entry t d:ℝ))/den + k*(r+2)/den*t := by ring
          _ ≤ k*(r*(entry t (d+1):ℝ) + 2*(entry t d:ℝ))/den + 1*t :=
            add_le_add le_rfl (mul_le_mul_of_nonneg_right
              ((div_le_one hd).mpr (row_coeff t d)) (by positivity))
          _ ≤ _ := by
            have hu₀ := hf.2
            simp only [one_mul]
            rw [add_comm (t:ℝ) 1,← add_assoc]
            exact add_le_add hu₀ le_rfl

end
end A261280

namespace A261280
noncomputable section
open Finset

def eQ : ℝ := (wholeE:ℝ)/units
def approxU (t d : ℕ) : ℝ := (entry t d:ℝ)/units
def approxW (t : ℕ) : ℝ := (history t 0:ℝ)/units
def eps : ℝ := 0.0000000000002

theorem eps_pos : 0 < eps := by norm_num [eps]

theorem eQ_interval : 0 ≤ eQ - (Real.exp 1 - 1) ∧
    eQ - (Real.exp 1 - 1) ≤ 1/10^18 := by
  have h := abs_le.mp Real.exp_one_near_20
  unfold eQ wholeE units
  norm_num at *
  constructor <;> linarith

theorem eQ_bounds : 1 ≤ eQ ∧ eQ ≤ 2 := by norm_num [eQ,wholeE,units]

theorem approxU_bounds (t d : ℕ) : 0 ≤ approxU t d ∧ approxU t d ≤ U t d ∧
    U t d - approxU t d ≤ t/(units:ℝ) := by
  unfold approxU
  have hu := units_pos
  obtain ⟨hl,hr⟩ := entry_bounds t d
  refine ⟨by positivity, (div_le_iff₀ hu).mpr (by linarith), ?_⟩
  rw [sub_le_iff_le_add, ← add_div, le_div_iff₀ hu]
  linarith

theorem history_eq (t d : ℕ) (hd : d ≤ t) : history t d = history (t-d) 0 := by
  induction d generalizing t with
  | zero => simp
  | succ d ih =>
    cases t with
    | zero => omega
    | succ t => rw [history, Nat.succ_sub_succ_eq_sub, ih t (by omega)]

theorem total_eq (f : ℕ → ℕ) (n : ℕ) :
    (total f n:ℝ) = ∑ d ∈ range n, (f d:ℝ) := by
  induction n with
  | zero => simp [total]
  | succ n ih => rw [total, Nat.cast_add, ih, sum_range_succ]

def exactTerm (w : ℕ → ℝ) (t d : ℕ) := U (t+1) (d+1) * w (t+1-d)
def approxTerm (t d : ℕ) :=
  approxU (t+1) (d+1) * ((history t d:ℝ)/units)

theorem real_eq {w : ℕ → ℝ} (h : Recurrence w) (t : ℕ) :
    (Real.exp 1-1)*w (t+2) = ∑ d ∈ range (t+1), exactTerm w t d := by
  have hY := Y_recurrence h (t+1)
  have hh : scale (t+1)*w (t+2) =
      scale (t+1)*((∑ d ∈ range (t+1),exactTerm w t d)/(Real.exp 1-1)) := by
    rw [← show Y w (t+1) = scale (t+1) * w (t+2) by rfl,hY,sum_div,mul_sum]
    apply sum_congr rfl
    intro d hd
    rw [K_scale _ _ _ (mem_range.mp hd)]
    unfold exactTerm U
    ring
  have he := (eq_div_iff exp_pos.ne').mp (mul_left_cancel₀ (scale_pos _).ne' hh)
  exact (mul_comm _ _).trans he

theorem approx_eq (t : ℕ) :
    |(∑ d ∈ range 15, approxTerm t d) - eQ*approxW (t+1)| ≤ eQ/units := by
  let f := fun d ↦ entry (t+1) (d+1) * history t d
  have hu := units_pos
  have he : 0 < (wholeE:ℝ) := by norm_num [wholeE]
  have ha : (∑ d ∈ range 15, approxTerm t d) = (total f 15:ℝ)/(units:ℝ)^2 := by
    rw [total_eq,sum_div]
    apply sum_congr rfl
    intro d _
    unfold approxTerm approxU f
    rw [Nat.cast_mul]
    ring
  have hq : history (t+1) 0 = total f 15 / wholeE := by rw [history]
  have hf := floor_est (total f 15) wholeE (by decide)
  have hs : |(total f 15:ℝ)/(wholeE:ℝ) - ((total f 15 / wholeE : ℕ):ℝ)| ≤ 1 := by
    exact abs_le.mpr ⟨by linarith [hf.1],by linarith [hf.2]⟩
  rw [ha]
  unfold eQ approxW
  rw [hq,show (total f 15:ℝ)/(units:ℝ)^2 -
      (wholeE:ℝ)/units * (((total f 15 / wholeE : ℕ):ℝ)/units) =
      (wholeE:ℝ)/units/units *
      ((total f 15:ℝ)/(wholeE:ℝ) - ((total f 15 / wholeE : ℕ):ℝ)) by
    field_simp
    ,abs_mul,abs_of_pos (by positivity : 0 < (wholeE:ℝ)/units/units)]
  exact mul_le_of_le_one_right (by positivity) hs

theorem entry_tail (t m : ℕ) :
    (∑ d ∈ range m, U t (15+d+1)) ≤ 3/((16:ℕ).factorial:ℝ) := by
  calc
    _ ≤ ∑ d ∈ range m, (1 / (d.factorial:ℝ))/((16:ℕ).factorial:ℝ) := by
      apply sum_le_sum
      intro d _
      apply le_trans (U_le _ _)
      rw [div_div]
      have hh := Nat.le_of_dvd (Nat.factorial_pos _) (Nat.factorial_mul_factorial_dvd_factorial_add d 16)
      rw [show 15+d+1 = d+16 by omega]
      apply one_div_le_one_div_of_le (by positivity)
      exact_mod_cast hh
    _ ≤ _ := by
      rw [← sum_div]
      apply div_le_div_of_nonneg_right _ (by positivity)
      have hs := mass₀.summable.sum_le_tsum (range m) (fun _ _ ↦ by positivity)
      rw [mass₀.tsum_eq] at hs
      exact hs.trans Real.exp_one_lt_three.le

theorem exact_cut {w : ℕ → ℝ} (h : Recurrence w) (t : ℕ) :
    |(Real.exp 1-1)*w (t+2) - ∑ d ∈ range 15, exactTerm w t d| ≤
      3/((16:ℕ).factorial:ℝ) := by
  have hs : (Real.exp 1-1)*w (t+2) = ∑ d ∈ range (15+(t+1)), exactTerm w t d := by
    rw [real_eq h t]
    apply sum_subset (range_mono (by omega))
    intro d _ hd
    simp only [mem_range] at hd
    rw [exactTerm,U_zero (t+1) _ (by omega),zero_mul]
  rw [hs,sum_range_add,add_sub_cancel_left]
  apply le_trans (abs_sum_le_sum_abs _ _) (le_trans _ (entry_tail (t+1) (t+1)))
  apply sum_le_sum
  intro d _
  rw [exactTerm,abs_mul,abs_of_nonneg (U_ge _ _)]
  exact mul_le_of_le_one_right (U_ge _ _) (real_bound h _)

end
end A261280

namespace A261280
noncomputable section
open Finset

theorem approxU_sum (t : ℕ) :
    (∑ d ∈ range 15, approxU t (d+1)) ≤ eQ := by
  have hm := (hasSum_nat_add_iff' 1).mpr mass₀
  simp only [sum_range_one,Nat.factorial_zero,Nat.cast_one,div_one] at hm
  have hs := hm.summable.sum_le_tsum (range 15) (fun _ _ ↦ by positivity)
  rw [hm.tsum_eq] at hs
  apply le_trans _ (le_trans hs (sub_nonneg.mp eQ_interval.1))
  apply sum_le_sum
  intro d _
  exact (approxU_bounds _ _).2.1.trans (U_le _ _)

theorem term_estimate {w : ℕ → ℝ} (h : Recurrence w) (t d : ℕ)
    (ih : ∀ j ≤ t, |w (j+1) - approxW j| ≤ j * eps) :
    |exactTerm w t d - approxTerm t d| ≤
      ((t+1:ℕ):ℝ)/units + approxU (t+1) (d+1) * (t*eps) := by
  obtain ⟨hl,hu,hb⟩ := approxU_bounds (t+1) (d+1)
  have hp := units_pos
  have hε := eps_pos
  by_cases hd : d ≤ t
  · have he : exactTerm w t d - approxTerm t d =
        (U (t+1) (d+1) - approxU (t+1) (d+1)) * w (t+1-d) +
        approxU (t+1) (d+1) * (w (t-d+1) - approxW (t-d)) := by
      unfold exactTerm approxTerm approxW
      rw [history_eq t d hd,show t+1-d = t-d+1 by omega]
      ring
    rw [he]
    apply le_trans (abs_add_le _ _)
    apply add_le_add
    · rw [abs_mul,abs_of_nonneg (sub_nonneg.mpr hu)]
      exact le_trans (mul_le_of_le_one_right (sub_nonneg.mpr hu) (real_bound h _)) hb
    · rw [abs_mul,abs_of_nonneg hl]
      apply mul_le_mul_of_nonneg_left _ hl
      apply le_trans (ih (t-d) (Nat.sub_le _ _))
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.sub_le t d) hε.le
  · have hv := U_zero (t+1) (d+1) (by omega)
    have hz : approxU (t+1) (d+1) = 0 := le_antisymm (hu.trans hv.le) hl
    rw [exactTerm,approxTerm,hv,hz,zero_mul,zero_mul,zero_mul,sub_zero,abs_zero,add_zero]
    positivity

theorem step_estimate {w : ℕ → ℝ} (h : Recurrence w) (t : ℕ) (ht : t < 3000)
    (ih : ∀ j ≤ t, |w (j+1) - approxW j| ≤ j*eps) :
    |w (t+2)-approxW (t+1)| ≤ ((t+1:ℕ):ℝ)*eps := by
  have hε := eps_pos
  have he : 0 < eQ := by linarith [eQ_bounds.1]
  have hm : |(∑ d ∈ range 15,exactTerm w t d) - (∑ d ∈ range 15, approxTerm t d)| ≤
      15*(((t+1:ℕ):ℝ)/units) + eQ*(t*eps) := by
    rw [← sum_sub_distrib]
    apply le_trans (abs_sum_le_sum_abs _ _) (le_trans
      (sum_le_sum fun d _ ↦ term_estimate h t d ih) _)
    rw [sum_add_distrib,sum_const,card_range,nsmul_eq_mul, Nat.cast_ofNat, ← sum_mul]
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_right (approxU_sum _) (by positivity))
  have ht' : ((t+1:ℕ):ℝ) ≤ 3000 := by exact_mod_cast ht
  have hs : 15*(((t+1:ℕ):ℝ)/units) ≤ 15*(3000/(units:ℝ)) := by
    have := units_pos
    gcongr
  have hb : |(eQ-(Real.exp 1-1))*w (t+2)| ≤ 1/10^18 := by
    rw [abs_mul,abs_of_nonneg eQ_interval.1]
    exact le_trans (mul_le_of_le_one_right eQ_interval.1 (real_bound h _)) eQ_interval.2
  have hc : 1/10^18 + 3/((16:ℕ).factorial:ℝ) + 15*(3000/(units:ℝ)) + eQ/units ≤ eQ*eps := by
    norm_num [eQ,wholeE,units,eps,Nat.factorial]
  have hh := exact_cut h t
  have hh' := approx_eq t
  apply le_of_mul_le_mul_left _ he
  rw [← abs_of_pos he,← abs_mul,abs_of_pos he]
  obtain ⟨a,b⟩ := abs_le.mp hm
  obtain ⟨c,d⟩ := abs_le.mp hh
  obtain ⟨f,g⟩ := abs_le.mp hh'
  obtain ⟨i,j⟩ := abs_le.mp hb
  push_cast at a b hs ⊢
  exact abs_le.mpr ⟨by linear_combination a+c+f+i+hs+hc,by linear_combination b+d+g+j+hs+hc⟩

theorem approximation {w : ℕ → ℝ} (h : Recurrence w) (t : ℕ) (ht : t ≤ 3000) :
    |w (t+1)-approxW t| ≤ t*eps := by
  induction t using Nat.strong_induction_on with
  | h t ih =>
    cases t with
    | zero =>
      rw [h.2.1,approxW,history,div_self units_pos.ne']
      simp
    | succ t =>
      exact step_estimate h t ht (fun j hj ↦ ih j (by omega) (by omega))

end
end A261280

/-!
# Full verification of the R2 real-limit hypothesis for A261280
-/

namespace A261280
noncomputable section
open Filter Topology

theorem scale_cube (t : ℕ) : scale t ^ 3 = (t:ℝ) + 1/2 := by
  unfold scale
  rw [← Real.rpow_mul_natCast (by positivity),
    show (1/3:ℝ)*((3:ℕ):ℝ) = 1 by norm_num, Real.rpow_one]

theorem approx_window (t : ℕ) (ht : 2968 ≤ t) (hu : t < 3000) :
    |scale t * approxW t - center| ≤ 0.00000003 := by
  obtain ⟨l,u⟩ := interval_checked t ht hu
  have l' : 2*(72259747*(units:ℝ))^3 ≤
      (2*(t:ℝ)+1)*((history t 0:ℝ)*100000000)^3 := by exact_mod_cast l
  have u' : (2*(t:ℝ)+1)*((history t 0:ℝ)*100000000)^3 ≤
      2*(72259753*(units:ℝ))^3 := by exact_mod_cast u
  have hp := units_pos
  have hs := scale_pos t
  have h₁ : 0.72259747 ≤ scale t * approxW t := by
    apply le_of_pow_le_pow_left₀ (by decide : 3 ≠ (0:ℕ))
      (by unfold approxW; positivity)
    rw [mul_pow,scale_cube,approxW]
    field_simp
    linarith only [l']
  have h₂ : scale t * approxW t ≤ 0.72259753 := by
    apply le_of_pow_le_pow_left₀ (by decide : 3 ≠ (0:ℕ)) (by norm_num)
    rw [mul_pow,scale_cube,approxW]
    field_simp
    linarith only [u']
  unfold center
  exact abs_le.mpr ⟨by linarith,by linarith⟩

theorem window {w : ℕ → ℝ} (h : Recurrence w) : Window w := by
  intro t ht hu
  have hu' : (t:ℝ) ≤ 3000 := by exact_mod_cast hu.le
  have hscale : scale t ≤ 15 := by
    apply le_of_pow_le_pow_left₀ (by decide : 3 ≠ (0:ℕ)) (by norm_num)
    rw [scale_cube]
    linarith
  have hdiff : |Y w t - scale t * approxW t| ≤ 0.00000002 := by
    rw [Y,← mul_sub,abs_mul,abs_of_pos (scale_pos t)]
    calc
      _ ≤ 15*(3000*eps) :=
        mul_le_mul hscale ((approximation h t hu.le).trans
          (mul_le_mul_of_nonneg_right hu' eps_pos.le)) (abs_nonneg _) (by norm_num)
      _ ≤ _ := by norm_num [eps]
  exact le_trans (abs_sub_le _ (scale t * approxW t) _)
    (by linarith only [hdiff,approx_window t ht hu])

theorem H2_complete : OMA.R_oeis_a261280_R2_rootcopy.H2 := real_renewal (window realW_spec)

end
end A261280

/-!
# A finite recursion for the characteristic function

Instead of interchanging a height series with an integral, take the circle mean
of the exact finite triangular resolvent. The zeroth coefficient follows from
the holomorphic mean value property.
-/

namespace A261280
noncomputable section
open Finset Metric

end
end A261280

/-! # The normalized triangular recurrence on the unit circle -/
namespace A261280
noncomputable section
open Finset

def w (t : ℕ) := realW (t+1)
end
end A261280

/-!
# Summable oscillation of the unshifted real renewal sequence

Center at the current row rather than the previous row. This leaves no
translated indices in the weighted p-series, even past the triangular cutoff.
-/
namespace A261280
noncomputable section
open Finset

end
end A261280

/-! # Cancellation in the complex renewal error -/

namespace A261280
noncomputable section
open Finset Filter Topology

end
end A261280

/-! # Uniform control of partial sums of residual norms -/
namespace A261280
noncomputable section
open Finset Filter Topology

end
end A261280

/-! # Finite Gronwall estimate for the rescaled characteristic function -/
namespace A261280
noncomputable section
open Finset Filter Topology

end
end A261280

/-!
# A bound on the entire integration arc

The coefficient of a unit jump is one. Hence we can control previous real
values by a geometric sequence, without dividing by any of the real values.
-/
namespace A261280
noncomputable section
open Finset

end
end A261280

/-! # Gaussian decay uniformly in the number of rows -/

namespace A261280
noncomputable section
open Finset

end
end A261280

/-! # The phase limit at the central scale -/
namespace A261280
noncomputable section
open Finset Filter Topology

end
end A261280

/-! # Passage to the central limit along the diagonal -/
namespace A261280
noncomputable section
open Filter Topology

end
end A261280

/-! # The exact rescaled Fourier integrand and its pointwise limit -/
namespace A261280
noncomputable section
open Filter Topology

end
end A261280

/-! # Gaussian domination on the expanding Fourier window -/
namespace A261280
noncomputable section
open Filter Topology MeasureTheory Set Real

end
end A261280

/-! # Exact extraction of the required diagonal coefficient -/
namespace A261280
noncomputable section
open Filter Topology MeasureTheory Real

end
end A261280

theorem OMA.solution : OMA.R_oeis_a261280_R2.H2 := by
  first
    | exact A261280.H2_complete
    | exact A261280.real_renewal (A261280.window A261280.realW_spec)
