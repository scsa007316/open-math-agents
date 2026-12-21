import OMAReductions.R_Erdos504_erdos_504_variants_sendov_R1_H1_R1_H2_R2_H3_R1
import Mathlib
set_option maxHeartbeats 0 in
section
set_option maxRecDepth 10000 in
section
open OMA.SendovH2R2Support (endpoint_triangle_orientation endpoint_one_vertex_split endpoint_one_left_labels_mono endpoint_one_right_labels_antitone endpoint_one_cross_label)

/-!
An abstract verification of the transition-window identity used in the
Sendov H2 slot-counting argument.  This file deliberately contains only the
Boolean word hypotheses; it does not prove the global H2 bound.
-/

namespace SendovTransitionSlotIdentity

def flip (b : ℕ → Bool) (t : ℕ) : ℕ :=
  if b t = b (t + 1) then 0 else 1

def sampledChanges (b : ℕ → Bool) (c q : ℕ) : ℕ :=
  ∑ k ∈ Finset.range q,
    if b (c + 2 + 2 * k) = b (c + 4 + 2 * k) then 0 else 1

private lemma two_step_flip (b : ℕ → Bool)
    (hNo : ∀ t, b t ≠ b (t + 1) → b (t + 1) = b (t + 2)) (t : ℕ) :
    (if b t = b (t + 2) then 0 else 1) = flip b t + flip b (t + 1) := by
  by_cases h01 : b t = b (t + 1)
  · by_cases h12 : b (t + 1) = b (t + 2)
    · simp [flip, h01, h12]
    · have h02 : b t ≠ b (t + 2) := by
        intro h
        apply h12
        rw [← h01]
        exact h
      simp [flip, h01, h12]
  · have h12 := hNo t h01
    have h02 : b t ≠ b (t + 2) := by
      intro h
      apply h01
      rw [h12]
      exact h
    simp [flip, h12, h02]

private lemma sum_pairs (f : ℕ → ℕ) (x q : ℕ) :
    (∑ k ∈ Finset.range q, (f (x + 2 * k) + f (x + 2 * k + 1))) =
      ∑ r ∈ Finset.range (2 * q), f (x + r) := by
  induction q with
  | zero => simp
  | succ q ih =>
      have hmul : 2 * (q + 1) = 2 * q + 2 := by omega
      rw [Finset.sum_range_succ, ih, hmul,
        show 2 * q + 2 = (2 * q + 1) + 1 by omega,
        Finset.sum_range_succ,
        show 2 * q + 1 = (2 * q) + 1 by omega,
        Finset.sum_range_succ]
      have hidx : x + 2 * q + 1 = x + (2 * q + 1) := by omega
      rw [hidx]
      omega

private lemma sum_range_split_three (f : ℕ → ℕ) (x len : ℕ) :
    (∑ i ∈ Finset.range (len + 3), f (x + i)) =
      f x + f (x + 1) + f (x + 2) +
        ∑ r ∈ Finset.range len, f (x + 3 + r) := by
  induction len with
  | zero => simp [Finset.sum_range_succ]
  | succ len ih =>
      rw [show len + 1 + 3 = (len + 3) + 1 by omega,
        Finset.sum_range_succ, ih, Finset.sum_range_succ]
      have hidx : x + (len + 3) = x + 3 + len := by omega
      rw [hidx]
      omega

private lemma flip_period (M : ℕ) (b : ℕ → Bool)
    (hAnti : ∀ t, b (t + M) = !(b t)) (t : ℕ) :
    flip b (t + M) = flip b t := by
  have hidx : t + M + 1 = (t + 1) + M := by omega
  rw [flip, flip, hidx, hAnti t, hAnti (t + 1)]
  simp

private lemma sum_window_shift (f : ℕ → ℕ) (M s : ℕ) :
    (∑ i ∈ Finset.range M, f (s + 1 + i)) + f s =
      (∑ i ∈ Finset.range M, f (s + i)) + f (s + M) := by
  induction M with
  | zero => simp
  | succ M ih =>
      simp only [Finset.sum_range_succ]
      have hidx : s + 1 + M = s + M + 1 := by omega
      have hidxR : s + (M + 1) = s + M + 1 := by omega
      rw [hidx, hidxR]
      omega

private lemma sum_window_eq_base (f : ℕ → ℕ) (M s : ℕ)
    (hPeriod : ∀ t, f (t + M) = f t) :
    (∑ i ∈ Finset.range M, f (s + i)) =
      ∑ i ∈ Finset.range M, f i := by
  induction s with
  | zero => simp
  | succ s ih =>
      have hs := sum_window_shift f M s
      rw [hPeriod s] at hs
      have hshift := Nat.add_right_cancel hs
      rw [hshift, ih]

/-- A cyclic transition pattern with no adjacent transitions uses at most
half of its slots. This elementary budget is useful when the word is an
antipodal period of a `bstar` sequence. -/
theorem transition_count_le_half_period {M : ℕ} (b : ℕ → Bool)
    (hPeriod : ∀ t, flip b (t + M) = flip b t)
    (hNoAdjacent : ∀ t, flip b t + flip b (t + 1) ≤ 1) :
    2 * (∑ i ∈ Finset.range M, flip b i) ≤ M := by
  have hshift := sum_window_shift (flip b) M 0
  simp only [Nat.zero_add] at hshift
  have hshiftIndex :
      (∑ i ∈ Finset.range M, flip b (1 + i)) =
        ∑ i ∈ Finset.range M, flip b (i + 1) := by
    apply Finset.sum_congr rfl
    intro i hi
    congr 1
    omega
  rw [hshiftIndex] at hshift
  have hper0 : flip b M = flip b 0 := by simpa using hPeriod 0
  rw [hper0] at hshift
  have hsumshift :
      (∑ i ∈ Finset.range M, flip b (i + 1)) =
        ∑ i ∈ Finset.range M, flip b i := by omega
  have hsum :
      (∑ i ∈ Finset.range M, (flip b i + flip b (i + 1))) ≤ M := by
    calc
      (∑ i ∈ Finset.range M, (flip b i + flip b (i + 1))) ≤
          ∑ _i ∈ Finset.range M, 1 := by
            apply Finset.sum_le_sum
            intro i hi
            exact hNoAdjacent i
      _ = M := by simp
  calc
    2 * (∑ i ∈ Finset.range M, flip b i) =
        ∑ i ∈ Finset.range M, (flip b i + flip b (i + 1)) := by
      rw [Finset.sum_add_distrib, hsumshift]
      omega
    _ ≤ M := hsum

/-- The no-island rule implies that transition slots are never adjacent. -/
theorem no_adjacent_of_no_island (b : ℕ → Bool)
    (hNo : ∀ t, b t ≠ b (t + 1) → b (t + 1) = b (t + 2)) :
    ∀ t, flip b t + flip b (t + 1) ≤ 1 := by
  intro t
  by_cases hEq : b t = b (t + 1)
  · have h₀ : flip b t = 0 := by simp [flip, hEq]
    have h₁ : flip b (t + 1) ≤ 1 := by
      unfold flip
      split_ifs <;> omega
    omega
  · have hNext := hNo t hEq
    have h₀ : flip b t = 1 := by simp [flip, hEq]
    have h₁ : flip b (t + 1) = 0 := by simp [flip, hNext]
    omega

private theorem sampled_change_sum (b : ℕ → Bool)
    (hNo : ∀ t, b t ≠ b (t + 1) → b (t + 1) = b (t + 2))
    (c q : ℕ) :
    sampledChanges b c q =
      ∑ r ∈ Finset.range (2 * q), flip b (c + 2 + r) := by
  unfold sampledChanges
  calc
    (∑ k ∈ Finset.range q,
        if b (c + 2 + 2 * k) = b (c + 4 + 2 * k) then 0 else 1) =
      ∑ k ∈ Finset.range q,
        (flip b (c + 2 + 2 * k) + flip b (c + 2 + 2 * k + 1)) := by
          apply Finset.sum_congr rfl
          intro k hk
          have h := two_step_flip b hNo (c + 2 + 2 * k)
          have hidx2 : c + 2 + 2 * k + 2 = c + 4 + 2 * k := by omega
          rw [← hidx2]
          exact h
    _ = ∑ r ∈ Finset.range (2 * q), flip b (c + 2 + r) := by
          simpa only [Nat.add_assoc] using sum_pairs (flip b) (c + 2) q

/-- For an M=2n−1 antipodal word with no consecutive transitions, the
number of changes in the sampled signature at color `c`, plus the three
omitted transition slots, equals the transition count on a full M-window.
The first omitted slot is written as `c+M-1`, i.e. the cyclic predecessor
of `c`; the other two are `c` and `c+1` after using antipodality. -/
theorem sampled_transition_window_identity
    {n : ℕ} (hn : 4 ≤ n) (b : ℕ → Bool)
    (hAnti : ∀ t, b (t + (2 * n - 1)) = !(b t))
    (hNo : ∀ t, b t ≠ b (t + 1) → b (t + 1) = b (t + 2))
    (c : ℕ) :
    sampledChanges b c (n - 2) +
        flip b (c + (2 * n - 1) - 1) + flip b c + flip b (c + 1) =
      ∑ i ∈ Finset.range (2 * n - 1),
        flip b (c + (2 * n - 1) - 1 + i) := by
  let M := 2 * n - 1
  let q := n - 2
  have hq : 2 * q + 3 = M := by dsimp [q, M]; omega
  have hsample := sampled_change_sum b hNo c q
  let x := c + M - 1
  have hfull :
      (∑ i ∈ Finset.range M, flip b (x + i)) =
        flip b x + flip b (x + 1) + flip b (x + 2) +
          ∑ r ∈ Finset.range (2 * q), flip b (x + 3 + r) := by
    rw [← hq]
    exact sum_range_split_three (flip b) x (2 * q)
  have htail :
      (∑ r ∈ Finset.range (2 * q), flip b (x + 3 + r)) =
        ∑ r ∈ Finset.range (2 * q), flip b (c + 2 + r) := by
    apply Finset.sum_congr rfl
    intro r hr
    have hp := flip_period M b hAnti (c + 2 + r)
    have hidx : x + 3 + r = c + 2 + r + M := by dsimp [x]; omega
    rw [hidx]
    exact hp
  have hfirst : flip b (x + 1) = flip b c := by
    have hidx : x + 1 = c + M := by dsimp [x]; omega
    rw [hidx]
    exact flip_period M b hAnti c
  have hsecond : flip b (x + 2) = flip b (c + 1) := by
    have hidx : x + 2 = c + 1 + M := by dsimp [x]; omega
    rw [hidx]
    exact flip_period M b hAnti (c + 1)
  rw [htail, hfirst, hsecond, ← hsample] at hfull
  change sampledChanges b c q + flip b x + flip b c + flip b (c + 1) =
    ∑ i ∈ Finset.range M, flip b (x + i)
  rw [hfull]
  omega

/-- The transition window in `sampled_transition_window_identity` is one
full antipodal period, so its count is independent of the starting color. -/
theorem sampled_transition_period_identity
    {n : ℕ} (hn : 4 ≤ n) (b : ℕ → Bool)
    (hAnti : ∀ t, b (t + (2 * n - 1)) = !(b t))
    (hNo : ∀ t, b t ≠ b (t + 1) → b (t + 1) = b (t + 2))
    (c : ℕ) :
    sampledChanges b c (n - 2) +
        flip b (c + (2 * n - 1) - 1) + flip b c + flip b (c + 1) =
      ∑ i ∈ Finset.range (2 * n - 1), flip b i := by
  let M := 2 * n - 1
  let x := c + M - 1
  have hwindow := sampled_transition_window_identity hn b hAnti hNo c
  have hperiod : ∀ t, flip b (t + M) = flip b t := by
    intro t
    exact flip_period M b hAnti t
  have hsum := sum_window_eq_base (flip b) M x hperiod
  simpa [M, x] using hwindow.trans hsum

end SendovTransitionSlotIdentity

/-!
Lossless reduction of Sendov's conjecture (`Erdos504.erdos_504.variants.sendov.R1.H1`)
to discrete Triangle Betweenness with No-Zigzag and Wrap-Around `(TB)+(NZ)+(WA)`:
- `H1`: 2D Euclidean angle bound `< (1 - 1 / n) * pi` produces a `(TB)+(NZ)+(WA)` labeling
  on `Fin S.card` with `M = 2 * n - 1` steps.
- `H2`: Pure discrete bound `N <= 2 ^ (n - 1) + 2 ^ (n - 3)` for `n >= 4`.
- Proved directly in this file:
  1. `tb_bound_n3`: exact base case `n = 3` (`N <= 5` for `M = 5`).
  2. `tb_six_eighths_bound`: general `B^*` Half-Flip Theorem (`N <= 6 * 2 ^ (n - 3)` for `n >= 3`).
  3. `main : H1 -> H2 -> OMA.R_Erdos504_erdos_504_variants_sendov_R1.H1`.

-/

namespace SendovH3Local.Parent

def H1 : Prop :=
  ∀ {n : ℕ}, 3 ≤ n → ∀ (S : Finset ℂ),
    (∀ x ∈ S, ∀ z ∈ S, ∀ y ∈ S, x ≠ z → y ≠ z → x ≠ y →
      EuclideanGeometry.angle x z y < (1 - 1 / (n : ℝ)) * Real.pi) →
    ∃ a : Fin S.card → Fin S.card → Fin (2 * n - 1),
      (∀ i j k : Fin S.card, i < j → j < k →
        (a i j ≤ a i k ∧ a i k ≤ a j k) ∨ (a j k ≤ a i k ∧ a i k ≤ a i j)) ∧
      (∀ i j k : Fin S.card, i < j → j < k →
        (a i j : ℕ) + 2 ≤ a j k ∨ (a j k : ℕ) + 2 ≤ a i j) ∧
      (∀ j k₁ k₂ : Fin S.card, j < k₁ → j < k₂ →
        ¬((a j k₁ : ℕ) = 0 ∧ (a j k₂ : ℕ) = 2 * n - 2)) ∧
      (∀ i₁ i₂ j : Fin S.card, i₁ < j → i₂ < j →
        ¬((a i₁ j : ℕ) = 0 ∧ (a i₂ j : ℕ) = 2 * n - 2))

section Helpers

private def inPair (M x t : ℕ) : Bool :=
  decide (t ≡ x [MOD 2 * M] ∨ t ≡ x + 1 [MOD 2 * M])

private lemma inPair_iff (M x t : ℕ) :
    inPair M x t = true ↔ t ≡ x [MOD 2 * M] ∨ t ≡ x + 1 [MOD 2 * M] := by
  simp [inPair]

private lemma inPair_add_period (M x t : ℕ) : inPair M x (t + 2 * M) = inPair M x t := by
  simp only [inPair]
  have h : t + 2 * M ≡ t [MOD 2 * M] := by simp [Nat.ModEq]
  exact decide_eq_decide.mpr ⟨fun ht => ht.imp h.symm.trans h.symm.trans,
    fun ht => ht.imp h.trans h.trans⟩

private lemma inPair_mod (M x t₁ t₂ : ℕ) (h : t₁ % (2 * M) = t₂ % (2 * M)) :
    inPair M x t₁ = inPair M x t₂ := by
  simp only [inPair]
  apply decide_eq_decide.mpr
  simp only [Nat.ModEq, h]

private lemma inPair_shift (M x t : ℕ) : inPair M (x + M) (t + M) = inPair M x t := by
  simp only [inPair]
  refine decide_eq_decide.mpr ⟨fun h => ?_, fun h => ?_⟩
  · rcases h with h | h
    · exact Or.inl (Nat.ModEq.add_right_cancel' M h)
    · rw [show x + M + 1 = x + 1 + M by omega] at h
      exact Or.inr (Nat.ModEq.add_right_cancel' M h)
  · rcases h with h | h
    · exact Or.inl (h.add_right M)
    · rw [show x + M + 1 = x + 1 + M by omega]
      exact Or.inr (h.add_right M)

private lemma inPair_shift_left (M x t : ℕ) : inPair M (x + M) t = inPair M x (t + M) := by
  rw [← inPair_add_period M (x + M) t, show t + 2 * M = t + M + M by omega, inPair_shift]

private lemma inPair_self (M x : ℕ) : inPair M x x = true ∧ inPair M x (x + 1) = true :=
  ⟨(inPair_iff M x x).mpr (Or.inl rfl), (inPair_iff M x (x + 1)).mpr (Or.inr rfl)⟩

private lemma inPair_step (M x s : ℕ) (hs : 1 ≤ s) (hin : inPair M x s = true) :
    inPair M x (s - 1) = true ∨ inPair M x (s + 1) = true := by
  simp only [inPair_iff] at hin ⊢
  rcases hin with h | h
  · right; right; exact h.add_right 1
  · left; left
    have h' : s - 1 + 1 ≡ x + 1 [MOD 2 * M] := by simpa [Nat.sub_add_cancel hs] using h
    exact Nat.ModEq.add_right_cancel' 1 h'

private lemma inPair_disjoint_same (M x y t : ℕ) (hx : x < M) (hy : y < M)
    (h1 : inPair M x t = true) (h2 : inPair M y t = true) :
    x = y ∨ x + 1 = y ∨ y + 1 = x := by
  rw [inPair_iff] at h1 h2
  have hm1 : x % (2 * M) = x := Nat.mod_eq_of_lt (by omega)
  have hm2 : (x + 1) % (2 * M) = x + 1 := Nat.mod_eq_of_lt (by omega)
  have hn1 : y % (2 * M) = y := Nat.mod_eq_of_lt (by omega)
  have hn2 : (y + 1) % (2 * M) = y + 1 := Nat.mod_eq_of_lt (by omega)
  rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2 <;>
    have := h1.symm.trans h2 <;> simp only [Nat.ModEq, hm1, hm2, hn1, hn2] at this <;> omega

private lemma inPair_disjoint_opp (M x y t : ℕ) (hx : x < M) (hy : y < M)
    (h1 : inPair M x t = true) (h2 : inPair M (y + M) t = true) :
    (x = 0 ∧ y = M - 1) ∨ (x = M - 1 ∧ y = 0) := by
  rw [inPair_iff] at h1 h2
  have hm1 : x % (2 * M) = x := Nat.mod_eq_of_lt (by omega)
  have hm2 : (x + 1) % (2 * M) = x + 1 := Nat.mod_eq_of_lt (by omega)
  have hn1 : (y + M) % (2 * M) = y + M := Nat.mod_eq_of_lt (by omega)
  have hn2 : (y + M + 1) % (2 * M) = if y + 1 = M then 0 else y + M + 1 := by
    by_cases hy1 : y + 1 = M
    · rw [if_pos hy1, show y + M + 1 = 2 * M by omega, Nat.mod_self]
    · rw [if_neg hy1, Nat.mod_eq_of_lt (by omega)]
  rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2 <;>
    (have := h1.symm.trans h2
     simp only [Nat.ModEq, hm1, hm2, hn1, hn2] at this
     try split_ifs at this) <;>
    omega

open Classical in
private noncomputable def forced (M N : ℕ) (a : Fin N → Fin N → Fin M) (j : Fin N) (t : ℕ) :
    Option Bool :=
  if ∃ i : Fin N, i < j ∧ inPair M (a i j).val t = true then some false
  else if ∃ k : Fin N, j < k ∧ inPair M (a j k).val t = true then some true
  else if ∃ i : Fin N, i < j ∧ inPair M ((a i j).val + M) t = true then some true
  else if ∃ k : Fin N, j < k ∧ inPair M ((a j k).val + M) t = true then some false
  else none

private lemma forced_period (M N : ℕ) (a : Fin N → Fin N → Fin M) (j : Fin N) (t : ℕ) :
    forced M N a j (t + 2 * M) = forced M N a j t := by
  simp [forced, inPair_add_period]

private lemma no_p1_p2 {M N : ℕ} {a : Fin N → Fin N → Fin M}
    (hNZ : ∀ i j k : Fin N, i < j → j < k → (a i j : ℕ) + 2 ≤ a j k ∨ (a j k : ℕ) + 2 ≤ a i j)
    {j : Fin N} {t : ℕ}
    (h1 : ∃ i : Fin N, i < j ∧ inPair M (a i j).val t = true)
    (h2 : ∃ k : Fin N, j < k ∧ inPair M (a j k).val t = true) : False := by
  rcases h1 with ⟨i, hij, hi⟩
  rcases h2 with ⟨k, hjk, hk⟩
  have hd := inPair_disjoint_same M (a i j).val (a j k).val t (a i j).isLt (a j k).isLt hi hk
  have hn := hNZ i j k hij hjk
  omega

private lemma no_p1_p3 {M N : ℕ} {a : Fin N → Fin N → Fin M}
    (hWAL : ∀ i₁ i₂ j : Fin N, i₁ < j → i₂ < j → ¬((a i₁ j : ℕ) = 0 ∧ (a i₂ j : ℕ) = M - 1))
    {j : Fin N} {t : ℕ}
    (h1 : ∃ i : Fin N, i < j ∧ inPair M (a i j).val t = true)
    (h3 : ∃ i : Fin N, i < j ∧ inPair M ((a i j).val + M) t = true) : False := by
  rcases h1 with ⟨i1, hi1, h1'⟩
  rcases h3 with ⟨i2, hi2, h3'⟩
  rcases inPair_disjoint_opp M (a i1 j).val (a i2 j).val t (a i1 j).isLt (a i2 j).isLt h1' h3' with
    ⟨ha, hb⟩ | ⟨ha, hb⟩
  · exact hWAL i1 i2 j hi1 hi2 ⟨ha, hb⟩
  · exact hWAL i2 i1 j hi2 hi1 ⟨hb, ha⟩

private lemma no_p2_p4 {M N : ℕ} {a : Fin N → Fin N → Fin M}
    (hWAR : ∀ j k₁ k₂ : Fin N, j < k₁ → j < k₂ → ¬((a j k₁ : ℕ) = 0 ∧ (a j k₂ : ℕ) = M - 1))
    {j : Fin N} {t : ℕ}
    (h2 : ∃ k : Fin N, j < k ∧ inPair M (a j k).val t = true)
    (h4 : ∃ k : Fin N, j < k ∧ inPair M ((a j k).val + M) t = true) : False := by
  rcases h2 with ⟨k1, hk1, h2'⟩
  rcases h4 with ⟨k2, hk2, h4'⟩
  rcases inPair_disjoint_opp M (a j k1).val (a j k2).val t (a j k1).isLt (a j k2).isLt h2' h4' with
    ⟨ha, hb⟩ | ⟨ha, hb⟩
  · exact hWAR j k1 k2 hk1 hk2 ⟨ha, hb⟩
  · exact hWAR j k2 k1 hk2 hk1 ⟨hb, ha⟩

private lemma forced_false_iff (M N : ℕ) (a : Fin N → Fin N → Fin M)
    (hNZ : ∀ i j k : Fin N, i < j → j < k → (a i j : ℕ) + 2 ≤ a j k ∨ (a j k : ℕ) + 2 ≤ a i j)
    (hWAR : ∀ j k₁ k₂ : Fin N, j < k₁ → j < k₂ → ¬((a j k₁ : ℕ) = 0 ∧ (a j k₂ : ℕ) = M - 1))
    (j : Fin N) (t : ℕ) :
    forced M N a j t = some false ↔
      (∃ i : Fin N, i < j ∧ inPair M (a i j).val t = true) ∨
      (∃ k : Fin N, j < k ∧ inPair M ((a j k).val + M) t = true) := by
  classical
  unfold forced
  split_ifs with h1 h2 h3 h4
  · simp [h1]
  · simp only [Option.some.injEq, Bool.true_eq_false, false_iff, not_or]
    exact ⟨fun hc => no_p1_p2 hNZ hc h2, fun hc => no_p2_p4 hWAR h2 hc⟩
  · simp only [Option.some.injEq, Bool.true_eq_false, false_iff, not_or]
    refine ⟨fun hc => absurd hc h1, ?_⟩
    rintro ⟨k, hjk, hk⟩
    rcases h3 with ⟨i, hij, hi⟩
    rw [inPair_shift_left] at hi hk
    exact no_p1_p2 hNZ ⟨i, hij, hi⟩ ⟨k, hjk, hk⟩
  · simp [h4]
  · simp [h1, h4]

private lemma forced_true_iff (M N : ℕ) (a : Fin N → Fin N → Fin M)
    (hNZ : ∀ i j k : Fin N, i < j → j < k → (a i j : ℕ) + 2 ≤ a j k ∨ (a j k : ℕ) + 2 ≤ a i j)
    (hWAL : ∀ i₁ i₂ j : Fin N, i₁ < j → i₂ < j → ¬((a i₁ j : ℕ) = 0 ∧ (a i₂ j : ℕ) = M - 1))
    (j : Fin N) (t : ℕ) :
    forced M N a j t = some true ↔
      (∃ k : Fin N, j < k ∧ inPair M (a j k).val t = true) ∨
      (∃ i : Fin N, i < j ∧ inPair M ((a i j).val + M) t = true) := by
  classical
  unfold forced
  split_ifs with h1 h2 h3 h4
  · simp only [Option.some.injEq, Bool.false_eq_true, false_iff, not_or]
    exact ⟨fun hc => no_p1_p2 hNZ h1 hc, fun hc => no_p1_p3 hWAL h1 hc⟩
  · simp [h2]
  · simp [h3]
  · simp [h2, h3]
  · simp [h2, h3]

private lemma forced_antipodal (M N : ℕ) (a : Fin N → Fin N → Fin M)
    (hNZ : ∀ i j k : Fin N, i < j → j < k → (a i j : ℕ) + 2 ≤ a j k ∨ (a j k : ℕ) + 2 ≤ a i j)
    (hWAR : ∀ j k₁ k₂ : Fin N, j < k₁ → j < k₂ → ¬((a j k₁ : ℕ) = 0 ∧ (a j k₂ : ℕ) = M - 1))
    (hWAL : ∀ i₁ i₂ j : Fin N, i₁ < j → i₂ < j → ¬((a i₁ j : ℕ) = 0 ∧ (a i₂ j : ℕ) = M - 1))
    (j : Fin N) (t : ℕ) :
    forced M N a j (t + M) = (forced M N a j t).map not := by
  cases h : forced M N a j t with
  | none =>
    by_contra hne
    cases h' : forced M N a j (t + M) with
    | none => simp [h'] at hne
    | some b =>
      cases b
      · rw [forced_false_iff M N a hNZ hWAR] at h'
        have ht : forced M N a j t = some true := by
          rw [forced_true_iff M N a hNZ hWAL]
          rcases h' with ⟨i, hij, hi⟩ | ⟨k, hjk, hk⟩
          · right; exact ⟨i, hij, by rwa [inPair_shift_left]⟩
          · left; exact ⟨k, hjk, by rwa [← inPair_shift]⟩
        simp [h] at ht
      · rw [forced_true_iff M N a hNZ hWAL] at h'
        have ht : forced M N a j t = some false := by
          rw [forced_false_iff M N a hNZ hWAR]
          rcases h' with ⟨k, hjk, hk⟩ | ⟨i, hij, hi⟩
          · right; exact ⟨k, hjk, by rwa [inPair_shift_left]⟩
          · left; exact ⟨i, hij, by rwa [← inPair_shift]⟩
        simp [h] at ht
  | some b =>
    cases b
    · rw [forced_false_iff M N a hNZ hWAR] at h
      simp only [Option.map_some, Bool.not_false]
      rw [forced_true_iff M N a hNZ hWAL]
      rcases h with ⟨i, hij, hi⟩ | ⟨k, hjk, hk⟩
      · right; exact ⟨i, hij, by rwa [inPair_shift]⟩
      · left; exact ⟨k, hjk, by rwa [← inPair_shift_left]⟩
    · rw [forced_true_iff M N a hNZ hWAL] at h
      simp only [Option.map_some, Bool.not_true]
      rw [forced_false_iff M N a hNZ hWAR]
      rcases h with ⟨k, hjk, hk⟩ | ⟨i, hij, hi⟩
      · right; exact ⟨k, hjk, by rwa [inPair_shift]⟩
      · left; exact ⟨i, hij, by rwa [← inPair_shift_left]⟩

private lemma forced_pair (M N : ℕ) (a : Fin N → Fin N → Fin M)
    (hNZ : ∀ i j k : Fin N, i < j → j < k → (a i j : ℕ) + 2 ≤ a j k ∨ (a j k : ℕ) + 2 ≤ a i j)
    (hWAR : ∀ j k₁ k₂ : Fin N, j < k₁ → j < k₂ → ¬((a j k₁ : ℕ) = 0 ∧ (a j k₂ : ℕ) = M - 1))
    (hWAL : ∀ i₁ i₂ j : Fin N, i₁ < j → i₂ < j → ¬((a i₁ j : ℕ) = 0 ∧ (a i₂ j : ℕ) = M - 1))
    (j : Fin N) (s : ℕ) (hs : 1 ≤ s) (b : Bool) (h : forced M N a j s = some b) :
    forced M N a j (s - 1) = some b ∨ forced M N a j (s + 1) = some b := by
  cases b
  · simp only [forced_false_iff M N a hNZ hWAR] at h ⊢
    rcases h with ⟨i, hij, hi⟩ | ⟨k, hjk, hk⟩
    · rcases inPair_step M (a i j).val s hs hi with hpre | hsuc
      · left; left; exact ⟨i, hij, hpre⟩
      · right; left; exact ⟨i, hij, hsuc⟩
    · rcases inPair_step M ((a j k).val + M) s hs hk with hpre | hsuc
      · left; right; exact ⟨k, hjk, hpre⟩
      · right; right; exact ⟨k, hjk, hsuc⟩
  · simp only [forced_true_iff M N a hNZ hWAL] at h ⊢
    rcases h with ⟨k, hjk, hk⟩ | ⟨i, hij, hi⟩
    · rcases inPair_step M (a j k).val s hs hk with hpre | hsuc
      · left; left; exact ⟨k, hjk, hpre⟩
      · right; left; exact ⟨k, hjk, hsuc⟩
    · rcases inPair_step M ((a i j).val + M) s hs hi with hpre | hsuc
      · left; right; exact ⟨i, hij, hpre⟩
      · right; right; exact ⟨i, hij, hsuc⟩

private def walk (f : ℕ → Option Bool) : ℕ → ℕ → Option Bool
  | _, 0 => none
  | s, k + 1 => match f s with
    | some b => some b
    | none => walk f (s - 1) k

private lemma walk_mono (f : ℕ → Option Bool) (k s : ℕ) (b : Bool)
    (h : walk f s k = some b) : walk f s (k + 1) = some b := by
  induction k generalizing s with
  | zero => simp [walk] at h
  | succ k ih =>
    unfold walk at h ⊢
    cases hs : f s with
    | some b' => simp [hs] at h ⊢; exact h
    | none => simp [hs] at h ⊢; exact ih (s - 1) h

private lemma walk_eq_pred (f : ℕ → Option Bool) (k s : ℕ) (hk : 0 < k) (b : Bool)
    (hnone : f s = none) (hw : walk f s k = some b) : walk f (s - 1) k = some b := by
  cases k with
  | zero => omega
  | succ k' =>
    unfold walk at hw
    rw [hnone] at hw
    exact walk_mono f k' (s - 1) b hw

private lemma walk_antipodal (f : ℕ → Option Bool) (M : ℕ)
    (hf : ∀ x, f (x + M) = (f x).map not) (k s : ℕ) (hs : k ≤ s) :
    walk f (s + M) k = (walk f s k).map not := by
  induction k generalizing s with
  | zero => rfl
  | succ k ih =>
    unfold walk
    rw [hf s]
    cases hs' : f s with
    | some b => rfl
    | none =>
      have hsub : s + M - 1 = (s - 1) + M := by omega
      rw [hsub]
      exact ih (s - 1) (by omega)

private lemma walk_of_self (f : ℕ → Option Bool) (k s : ℕ) (b : Bool)
    (h : f s = some b) (hk : 0 < k := by omega) : walk f s k = some b := by
  cases k with
  | zero => omega
  | succ k' => simp [walk, h]

private noncomputable def bstar (M N : ℕ) (a : Fin N → Fin N → Fin M) (j : Fin N) (t : ℕ) : Bool :=
  match walk (forced M N a j) (t + 2 * M) (2 * M) with
  | some b => b
  | none => decide (t % (2 * M) < M)

private lemma bstar_antipodal (M N : ℕ) (a : Fin N → Fin N → Fin M)
    (hNZ : ∀ i j k : Fin N, i < j → j < k → (a i j : ℕ) + 2 ≤ a j k ∨ (a j k : ℕ) + 2 ≤ a i j)
    (hWAR : ∀ j k₁ k₂ : Fin N, j < k₁ → j < k₂ → ¬((a j k₁ : ℕ) = 0 ∧ (a j k₂ : ℕ) = M - 1))
    (hWAL : ∀ i₁ i₂ j : Fin N, i₁ < j → i₂ < j → ¬((a i₁ j : ℕ) = 0 ∧ (a i₂ j : ℕ) = M - 1))
    (hM : 0 < M) (j : Fin N) (t : ℕ) :
    bstar M N a j (t + M) = !(bstar M N a j t) := by
  unfold bstar
  rw [show t + M + 2 * M = (t + 2 * M) + M by omega]
  rw [walk_antipodal (forced M N a j) M (forced_antipodal M N a hNZ hWAR hWAL j) (2 * M) (t + 2 * M) (by omega)]
  cases hw : walk (forced M N a j) (t + 2 * M) (2 * M) with
  | some b => rfl
  | none =>
    simp only [Option.map_none]
    have hlt := Nat.mod_lt t (by omega : 0 < 2 * M)
    have hm : (t + M) % (2 * M) = if t % (2 * M) < M then t % (2 * M) + M else t % (2 * M) - M := by
      rw [Nat.add_mod]
      have hMmod : M % (2 * M) = M := Nat.mod_eq_of_lt (by omega)
      rw [hMmod]
      split_ifs with hc
      · exact Nat.mod_eq_of_lt (by omega)
      · have h1 : t % (2 * M) + M = (t % (2 * M) - M) + 2 * M := by omega
        rw [h1, Nat.add_mod_right]
        exact Nat.mod_eq_of_lt (by omega)
    rw [hm]
    by_cases h1 : t % (2 * M) < M
    · simp [h1, show ¬ (t % (2 * M) + M < M) by omega]
    · simp [h1, show t % (2 * M) - M < M by omega]

private lemma bstar_of_forced (M N : ℕ) (a : Fin N → Fin N → Fin M) (hM : 0 < M)
    (j : Fin N) (t : ℕ) (b : Bool) (hf : forced M N a j t = some b) :
    bstar M N a j t = b := by
  unfold bstar
  have hf2 : forced M N a j (t + 2 * M) = some b := by rw [forced_period]; exact hf
  rw [walk_of_self (forced M N a j) (2 * M) (t + 2 * M) b hf2]

private lemma bstar_left (M N : ℕ) (a : Fin N → Fin N → Fin M)
    (hNZ : ∀ i j k : Fin N, i < j → j < k → (a i j : ℕ) + 2 ≤ a j k ∨ (a j k : ℕ) + 2 ≤ a i j)
    (hWAL : ∀ i₁ i₂ j : Fin N, i₁ < j → i₂ < j → ¬((a i₁ j : ℕ) = 0 ∧ (a i₂ j : ℕ) = M - 1))
    (hM : 0 < M) {i j : Fin N} (hij : i < j) :
    bstar M N a i (a i j).val = true ∧ bstar M N a i ((a i j).val + 1) = true := by
  have hs := inPair_self M (a i j).val
  constructor
  · apply bstar_of_forced M N a hM
    rw [forced_true_iff M N a hNZ hWAL]
    exact Or.inl ⟨j, hij, hs.1⟩
  · apply bstar_of_forced M N a hM
    rw [forced_true_iff M N a hNZ hWAL]
    exact Or.inl ⟨j, hij, hs.2⟩

private lemma bstar_right (M N : ℕ) (a : Fin N → Fin N → Fin M)
    (hNZ : ∀ i j k : Fin N, i < j → j < k → (a i j : ℕ) + 2 ≤ a j k ∨ (a j k : ℕ) + 2 ≤ a i j)
    (hWAR : ∀ j k₁ k₂ : Fin N, j < k₁ → j < k₂ → ¬((a j k₁ : ℕ) = 0 ∧ (a j k₂ : ℕ) = M - 1))
    (hM : 0 < M) {i j : Fin N} (hij : i < j) :
    bstar M N a j (a i j).val = false ∧ bstar M N a j ((a i j).val + 1) = false := by
  have hs := inPair_self M (a i j).val
  constructor
  · apply bstar_of_forced M N a hM
    rw [forced_false_iff M N a hNZ hWAR]
    exact Or.inl ⟨i, hij, hs.1⟩
  · apply bstar_of_forced M N a hM
    rw [forced_false_iff M N a hNZ hWAR]
    exact Or.inl ⟨i, hij, hs.2⟩

private lemma bstar_no_island (M N : ℕ) (a : Fin N → Fin N → Fin M)
    (hNZ : ∀ i j k : Fin N, i < j → j < k → (a i j : ℕ) + 2 ≤ a j k ∨ (a j k : ℕ) + 2 ≤ a i j)
    (hWAR : ∀ j k₁ k₂ : Fin N, j < k₁ → j < k₂ → ¬((a j k₁ : ℕ) = 0 ∧ (a j k₂ : ℕ) = M - 1))
    (hWAL : ∀ i₁ i₂ j : Fin N, i₁ < j → i₂ < j → ¬((a i₁ j : ℕ) = 0 ∧ (a i₂ j : ℕ) = M - 1))
    (hM : 2 ≤ M) (j : Fin N) (t : ℕ)
    (hflip : bstar M N a j t ≠ bstar M N a j (t + 1)) :
    bstar M N a j (t + 1) = bstar M N a j (t + 2) := by
  have h1 : bstar M N a j (t + 1) = bstar M N a j (t + 1) := rfl
  -- Check walk at (t + 1 + 2*M)
  unfold bstar at hflip ⊢
  cases hw : walk (forced M N a j) (t + 1 + 2 * M) (2 * M) with
  | none =>
    -- If walk is none at t+1+2M, could it be some at t+2M?
    -- Actually walk=none at s means forced(s)=none, forced(s-1)=none, ..., forced(s-2M+1)=none => forced is identically none!
    have hnone_all : ∀ d < 2 * M, forced M N a j (t + 1 + 2 * M - d) = none := by
      intro d hd
      by_contra hne
      cases hfd : forced M N a j (t + 1 + 2 * M - d) with
      | none => exact hne hfd
      | some b =>
        have hstep : ∀ m ≤ d, ∃ bm, walk (forced M N a j) (t + 1 + 2 * M - (d - m)) (m + 1) = some bm := by
          intro m hm
          induction m with
          | zero =>
            simp only [Nat.sub_zero]
            exact ⟨b, by simp [walk, hfd]⟩
          | succ m ih =>
            rcases ih (by omega) with ⟨bm, hbm⟩
            have hlt : t + 1 + 2 * M - (d - m) = (t + 1 + 2 * M - (d - (m + 1))) - 1 := by omega
            cases hfcur : forced M N a j (t + 1 + 2 * M - (d - (m + 1))) with
            | some b' => exact ⟨b', by simp [walk, hfcur]⟩
            | none =>
              refine ⟨bm, ?_⟩
              unfold walk
              rw [hfcur, ← hlt]
              exact hbm
        rcases hstep d (le_refl d) with ⟨bm, hbm⟩
        simp only [Nat.sub_self, Nat.sub_zero] at hbm
        have hle : d + 1 ≤ 2 * M := by omega
        have hreach : ∀ k, d + 1 ≤ k → walk (forced M N a j) (t + 1 + 2 * M) k = some bm := by
          intro k hk
          induction k with
          | zero => omega
          | succ k ihk =>
            by_cases heq : d + 1 = k + 1
            · have hkd : k = d := by omega
              subst hkd
              exact hbm
            · exact walk_mono _ k _ bm (ihk (by omega))
        rw [hreach (2 * M) hle] at hw
        simp at hw
    -- Since forced is 2M-periodic and none on 2M consecutive integers, forced is none everywhere!
    have hnone_t : walk (forced M N a j) (t + 2 * M) (2 * M) = none := by
      by_contra hne
      cases hwt : walk (forced M N a j) (t + 2 * M) (2 * M) with
      | none => exact hne hwt
      | some b =>
        have hex : ∃ d < 2 * M, (forced M N a j (t + 2 * M - d)).isSome := by
          have : ∀ k s, (walk (forced M N a j) s k).isSome → ∃ d < k, (forced M N a j (s - d)).isSome := by
            intro k
            induction k with
            | zero => intro s hs; simp [walk] at hs
            | succ k ih =>
              intro s hs
              unfold walk at hs
              cases hfs : forced M N a j s with
              | some b' => exact ⟨0, by omega, by simp [hfs]⟩
              | none =>
                rw [hfs] at hs
                rcases ih (s - 1) hs with ⟨d, hd, hfd⟩
                exact ⟨d + 1, by omega, by rwa [show s - (d + 1) = s - 1 - d by omega]⟩
          exact this (2 * M) (t + 2 * M) (by simp [hwt])
        rcases hex with ⟨d, hd, hfd⟩
        cases hval : forced M N a j (t + 2 * M - d) with
        | none => simp [hval] at hfd
        | some b' =>
          have h0 := hnone_all (d + 1)
          by_cases hd1 : d + 1 < 2 * M
          · have heq : t + 1 + 2 * M - (d + 1) = t + 2 * M - d := by omega
            rw [heq, hval] at h0
            specialize h0 hd1
            simp at h0
          · have hdM : d = 2 * M - 1 := by omega
            have hper : forced M N a j (t + 1 + 2 * M - 0) = forced M N a j (t + 2 * M - d) := by
              rw [hdM, show t + 1 + 2 * M - 0 = (t + 2 * M - (2 * M - 1)) + 2 * M by omega, forced_period]
            have h00 := hnone_all 0 (by omega)
            rw [hper, hval] at h00
            simp at h00
    have hnone_t2 : walk (forced M N a j) (t + 2 + 2 * M) (2 * M) = none := by
      by_contra hne
      cases hwt2 : walk (forced M N a j) (t + 2 + 2 * M) (2 * M) with
      | none => exact hne hwt2
      | some b =>
        have hf_all_none : ∀ s, forced M N a j s = none := by
          intro s
          have hmod : s % (2 * M) < 2 * M := Nat.mod_lt s (by omega)
          have hrange : ∃ d < 2 * M, (t + 1 + 2 * M - d) % (2 * M) = s % (2 * M) := by
            let r1 := (t + 1) % (2 * M)
            let r2 := s % (2 * M)
            have hr1_lt : r1 < 2 * M := Nat.mod_lt (t + 1) (by omega)
            have hr2_lt : r2 < 2 * M := Nat.mod_lt s (by omega)
            have hr1_le : r1 ≤ t + 1 := Nat.mod_le (t + 1) (2 * M)
            have hdiv : t + 1 = (t + 1) / (2 * M) * (2 * M) + r1 := by
              rw [mul_comm]
              exact (Nat.div_add_mod (t + 1) (2 * M)).symm
            by_cases hle : r2 ≤ r1
            · refine ⟨r1 - r2, by omega, ?_⟩
              have hmul_eq : ((t + 1) / (2 * M) + 1) * (2 * M) = (t + 1) / (2 * M) * (2 * M) + 2 * M := by ring
              have hfull : t + 1 + 2 * M - (r1 - r2) = ((t + 1) / (2 * M) + 1) * (2 * M) + r2 := by
                rw [hmul_eq]; omega
              rw [hfull, Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hmod]
            · refine ⟨2 * M + r1 - r2, by omega, ?_⟩
              have hfull : t + 1 + 2 * M - (2 * M + r1 - r2) = ((t + 1) / (2 * M)) * (2 * M) + r2 := by omega
              rw [hfull, Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hmod]
          rcases hrange with ⟨d, hd, hmod_eq⟩
          have hmod_fn : ∀ x y, x % (2 * M) = y % (2 * M) → forced M N a j x = forced M N a j y := by
            intro x y hxy
            unfold forced
            simp only [inPair_mod M _ x y hxy]
          rw [← hmod_fn _ _ hmod_eq]
          exact hnone_all d hd
        have : ∀ k s, walk (forced M N a j) s k = none := by
          intro k
          induction k with
          | zero => intro s; rfl
          | succ k ih => intro s; simp [walk, hf_all_none s, ih]
        rw [this] at hwt2
        simp at hwt2
    rw [hw, hnone_t] at hflip
    rw [hnone_t2]
    set r := t % (2 * M)
    have hr_lt : r < 2 * M := Nat.mod_lt t (by omega)
    have hmod1 : (t + 1) % (2 * M) = (r + 1) % (2 * M) := by
      rw [Nat.add_mod, Nat.mod_eq_of_lt (by omega : 1 < 2 * M)]
    have hmod2 : (t + 2) % (2 * M) = (r + 2) % (2 * M) := by
      rw [Nat.add_mod, Nat.mod_eq_of_lt (by omega : 2 < 2 * M)]
    dsimp only at hflip ⊢
    simp only [ne_eq, decide_eq_decide] at hflip ⊢
    rw [hmod1] at hflip ⊢
    rw [hmod2]
    rcases lt_trichotomy (r + 1) M with hlt | heq | hgt
    · have hm1 : (r + 1) % (2 * M) = r + 1 := Nat.mod_eq_of_lt (by omega)
      rw [hm1] at hflip
      exact absurd (iff_of_true (by omega) (by omega)) hflip
    · have hm1 : (r + 1) % (2 * M) = M := by rw [heq, Nat.mod_eq_of_lt (by omega)]
      have hm2 : (r + 2) % (2 * M) = M + 1 := by
        rw [show r + 2 = M + 1 by omega, Nat.mod_eq_of_lt (by omega)]
      rw [hm1, hm2]
      exact ⟨fun h => absurd h (by omega), fun h => absurd h (by omega)⟩
    · by_cases htop : r + 1 = 2 * M
      · have hm1 : (r + 1) % (2 * M) = 0 := by rw [htop, Nat.mod_self]
        have hm2 : (r + 2) % (2 * M) = 1 := by
          rw [show r + 2 = 1 + 2 * M by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
        rw [hm1, hm2]
        exact ⟨fun _ => by omega, fun _ => by omega⟩
      · have hm1 : (r + 1) % (2 * M) = r + 1 := Nat.mod_eq_of_lt (by omega)
        rw [hm1] at hflip
        exact absurd (iff_of_false (by omega) (by omega)) hflip
  | some b =>
    have hft1 : forced M N a j (t + 1 + 2 * M) = some b := by
      by_contra hne
      cases hfc : forced M N a j (t + 1 + 2 * M) with
      | some b' =>
        have hws : walk (forced M N a j) (t + 1 + 2 * M) (2 * M) = some b' :=
          walk_of_self _ (2 * M) _ b' hfc
        rw [hws] at hw
        injection hw with hbb
        rw [hbb] at hfc
        exact hne hfc
      | none =>
        have hpred := walk_eq_pred (forced M N a j) (2 * M) (t + 1 + 2 * M) (by omega) b hfc hw
        rw [show t + 1 + 2 * M - 1 = t + 2 * M by omega] at hpred
        rw [hpred, hw] at hflip
        exact hflip rfl
    have hpair := forced_pair M N a hNZ hWAR hWAL j (t + 1 + 2 * M) (by omega) b hft1
    rcases hpair with hpre | hsuc
    · rw [show t + 1 + 2 * M - 1 = t + 2 * M by omega] at hpre
      have hwt := walk_of_self (forced M N a j) (2 * M) (t + 2 * M) b hpre
      rw [hwt, hw] at hflip
      exact False.elim (hflip rfl)
    · rw [show t + 1 + 2 * M + 1 = t + 2 + 2 * M by omega] at hsuc
      have hwt2 := walk_of_self (forced M N a j) (2 * M) (t + 2 + 2 * M) b hsuc
      rw [hwt2]

/-! ### Radial-sector capacity

Fix an apex and one outgoing label.  NZ excludes the three neighboring
chord labels; WAL removes the wraparound extreme at the two boundary sectors.
The remaining chord labels form a path with `2*n-4` edges.  Its alternating
vertex cover gives `n-2` sampled `bstar` coordinates, so a radial sector has
at most `2^(n-2)` vertices. -/

end Helpers

/-! ## n = 5 finite code tables -/

private lemma sampled_position {n : ℕ} (hn : 2 ≤ n) (c d : Fin (2 * n - 1))
    (hcd : d ≠ c) :
    ∃ k : Fin (n - 1), ∃ e : ℕ, e ≤ 1 ∧
      c.val + 2 + 2 * k.val =
        d.val + e + (if d.val < c.val then 2 * n - 1 else 0) := by
  have hval : d.val ≠ c.val := by
    intro h
    exact hcd (Fin.ext h)
  let M := 2 * n - 1
  let q := if c.val < d.val then d.val - c.val - 1 else d.val + M - c.val - 1
  have hq : q < 2 * (n - 1) := by
    dsimp [q, M]
    split_ifs <;> omega
  have hdiv : q % 2 + 2 * (q / 2) = q := by
    have h := Nat.mod_add_div q 2
    omega
  have hrem : q % 2 ≤ 1 := by omega
  let k : Fin (n - 1) := ⟨q / 2, by omega⟩
  let e : ℕ := 1 - q % 2
  have he : e ≤ 1 := by dsimp [e]; omega
  by_cases hlt : c.val < d.val
  · have hqeq : q = d.val - c.val - 1 := by simp [q, hlt]
    have hres : c.val + 2 + 2 * k.val = d.val + e := by
      dsimp [k, e]
      rw [hqeq]
      omega
    exact ⟨k, e, he, by simpa [not_lt_of_gt hlt] using hres⟩
  · have hgt : d.val < c.val := by omega
    have hqeq : q = d.val + M - c.val - 1 := by simp [q, hlt]
    have hres : c.val + 2 + 2 * k.val = d.val + e + M := by
      dsimp [k, e]
      rw [hqeq]
      omega
    exact ⟨k, e, he, by simpa [hgt, M] using hres⟩

private noncomputable def sampledSig {n N : ℕ} (a : Fin N → Fin N → Fin (2 * n - 1))
    (c : Fin (2 * n - 1)) (j : Fin N) : Fin (n - 1) → Bool :=
  fun k => bstar (2 * n - 1) N a j (c.val + 2 + 2 * k.val)

private theorem sampled_signature_forces_label {n N : ℕ} (hn : 4 ≤ n)
    (a : Fin N → Fin N → Fin (2 * n - 1))
    (hNZ : ∀ i j k : Fin N, i < j → j < k →
      (a i j : ℕ) + 2 ≤ a j k ∨ (a j k : ℕ) + 2 ≤ a i j)
    (hWAR : ∀ j k₁ k₂ : Fin N, j < k₁ → j < k₂ →
      ¬((a j k₁ : ℕ) = 0 ∧ (a j k₂ : ℕ) = 2 * n - 2))
    (hWAL : ∀ i₁ i₂ j : Fin N, i₁ < j → i₂ < j →
      ¬((a i₁ j : ℕ) = 0 ∧ (a i₂ j : ℕ) = 2 * n - 2))
    (c : Fin (2 * n - 1)) {i j : Fin N} (hij : i < j)
    (hsig : sampledSig a c i = sampledSig a c j) : a i j = c := by
  by_contra hne
  let M := 2 * n - 1
  have hM : 0 < M := by dsimp [M]; omega
  have hMsub : M - 1 = 2 * n - 2 := by dsimp [M]; omega
  have hWAR' : ∀ j k₁ k₂ : Fin N, j < k₁ → j < k₂ →
      ¬((a j k₁ : ℕ) = 0 ∧ (a j k₂ : ℕ) = M - 1) := by
    intro j k₁ k₂ hj₁ hj₂ h
    have hmax : (a j k₂ : ℕ) = 2 * n - 2 := h.2.trans hMsub
    exact hWAR j k₁ k₂ hj₁ hj₂ ⟨h.1, hmax⟩
  have hWAL' : ∀ i₁ i₂ j : Fin N, i₁ < j → i₂ < j →
      ¬((a i₁ j : ℕ) = 0 ∧ (a i₂ j : ℕ) = M - 1) := by
    intro i₁ i₂ j hi₁ hi₂ h
    have hmax : (a i₂ j : ℕ) = 2 * n - 2 := h.2.trans hMsub
    exact hWAL i₁ i₂ j hi₁ hi₂ ⟨h.1, hmax⟩
  obtain ⟨k, e, he, hs⟩ := sampled_position (by omega) c (a i j) hne
  have hecases : e = 0 ∨ e = 1 := by omega
  have hsame : bstar M N a i (c.val + 2 + 2 * k.val) =
      bstar M N a j (c.val + 2 + 2 * k.val) := by
    exact congrFun hsig k
  have hL := bstar_left M N a hNZ hWAL' hM hij
  have hR := bstar_right M N a hNZ hWAR' hM hij
  let t := (a i j).val + e
  have hleft : bstar M N a i t = true := by
    cases hecases with
    | inl he0 => simpa [t, he0] using hL.1
    | inr he1 => simpa [t, he1] using hL.2
  have hright : bstar M N a j t = false := by
    cases hecases with
    | inl he0 => simpa [t, he0] using hR.1
    | inr he1 => simpa [t, he1] using hR.2
  by_cases hwrap : (a i j).val < c.val
  · have hsample : c.val + 2 + 2 * k.val = t + M := by
      simpa [t, M, hwrap] using hs
    rw [hsample, bstar_antipodal M N a hNZ hWAR' hWAL' hM i t,
      bstar_antipodal M N a hNZ hWAR' hWAL' hM j t, hleft, hright] at hsame
    simp at hsame
  · have hsample : c.val + 2 + 2 * k.val = t := by
      simpa [t, M, hwrap] using hs
    rw [hsample, hleft, hright] at hsame
    simp at hsame

end SendovH3Local.Parent

/-!
A standalone proof draft for the ordered-label combinatorics of Sendov H2.
This source was transcribed from the linked ChatGPT thread and is being checked
in the pinned Lean environment. The only assumptions about the upper triangle
are the indicated TB and NZ hypotheses.
-/

namespace SendovH3LocalThreshold

variable {N M : ℕ}

abbrev Lab (N M : ℕ) := Fin N → Fin N → Fin M

def TB (a : Lab N M) : Prop :=
  ∀ i j k, i < j → j < k →
    ((a i j).val ≤ (a i k).val ∧ (a i k).val ≤ (a j k).val) ∨
    ((a j k).val ≤ (a i k).val ∧ (a i k).val ≤ (a i j).val)

def NZ (a : Lab N M) : Prop :=
  ∀ i j k, i < j → j < k →
    (a i j).val + 2 ≤ (a j k).val ∨ (a j k).val + 2 ≤ (a i j).val

def Before (a : Lab N M) (t : ℕ) (x y : Fin N) : Prop :=
  (x < y ∧ t ≤ (a x y).val) ∨
  (y < x ∧ (a y x).val < t)

/-- A wrapper lets us sort vertices by `Before` without replacing the usual
numeric order on the index type `Fin N`. -/
structure ThresholdVertex (N : ℕ) where
  val : Fin N
  deriving DecidableEq, Fintype

def EdgeAt (a : Lab N M) (c : Fin M) (x y : Fin N) : Prop :=
  x < y ∧ a x y = c

/- An inversion of (p,h) and (q,k) has p before q and k before h. -/
noncomputable def colorPairs (a : Lab N M) (c : Fin M) :
    Finset (Fin N × Fin N) := by
  classical
  exact Finset.univ.filter fun e => EdgeAt a c e.1 e.2

noncomputable def inversionPairs {ι : Type*} [Fintype ι]
    (a : Lab N M) (c : Fin M) (tail head : ι → Fin N) :
    Finset (ι × ι) := by
  classical
  exact Finset.univ.filter fun p =>
    Before a c.val (tail p.1) (tail p.2) ∧ Before a c.val (head p.2) (head p.1)

@[simp] theorem mem_colorPairs {a : Lab N M} {c : Fin M} {x y : Fin N} :
    (x, y) ∈ colorPairs a c ↔ EdgeAt a c x y := by
  classical
  simp [colorPairs]

@[simp] theorem mem_inversionPairs {ι : Type*} [Fintype ι]
    {a : Lab N M} {c : Fin M} {tail head : ι → Fin N} {i j : ι} :
    (i, j) ∈ inversionPairs a c tail head ↔
      Before a c.val (tail i) (tail j) ∧ Before a c.val (head j) (head i) := by
  classical
  simp [inversionPairs]

end SendovH3LocalThreshold

namespace SendovH3Local.Parent

/-! ### A local weighted-charge fact for equal sampled signatures

For a matched pair at color `c`, `bstar_left/right` give opposite equal
bits at `c` and `c+1`; equality of sampled signatures gives a common bit at
`c+2`. If the two vertices have the same total transition count, then the
three-transition windows around `c` have equal totals once the common
signature transitions are canceled. The following Boolean calculation is
the resulting charge identity: the pair's charges add to exactly two.
This is only the local pair calculation; the transition-count decomposition
and the global H2 bound are separate obligations.
-/

private def sendovFlip (x y : Bool) : ℕ := if x = y then 0 else 1

private noncomputable def bstarSampledChangeCount {n N : ℕ}
    (a : Fin N → Fin N → Fin (2 * n - 1)) (c : Fin (2 * n - 1))
    (j : Fin N) : ℕ :=
  ∑ k ∈ Finset.range (n - 2),
    sendovFlip (bstar (2 * n - 1) N a j (c.val + 2 + 2 * k))
      (bstar (2 * n - 1) N a j (c.val + 4 + 2 * k))

private noncomputable def bstarFullTransitionCount {n N : ℕ}
    (a : Fin N → Fin N → Fin (2 * n - 1)) (j : Fin N) : ℕ :=
  ∑ i ∈ Finset.range (2 * n - 1),
    sendovFlip (bstar (2 * n - 1) N a j i)
      (bstar (2 * n - 1) N a j (i + 1))

/-- The compiled abstract transition-window identity instantiated on the
actual `bstar` words and `sampledSig` indexing used by the H2 construction. -/
theorem bstar_sampled_transition_period_identity {n N : ℕ}
    (hn : 4 ≤ n) (a : Fin N → Fin N → Fin (2 * n - 1))
    (hNZ : ∀ i j k : Fin N, i < j → j < k →
      (a i j : ℕ) + 2 ≤ a j k ∨ (a j k : ℕ) + 2 ≤ a i j)
    (hWAR : ∀ j k₁ k₂ : Fin N, j < k₁ → j < k₂ →
      ¬((a j k₁ : ℕ) = 0 ∧ (a j k₂ : ℕ) = 2 * n - 2))
    (hWAL : ∀ i₁ i₂ j : Fin N, i₁ < j → i₂ < j →
      ¬((a i₁ j : ℕ) = 0 ∧ (a i₂ j : ℕ) = 2 * n - 2))
    (j : Fin N) (c : Fin (2 * n - 1)) :
    bstarSampledChangeCount a c j +
        sendovFlip (bstar (2 * n - 1) N a j (c.val + (2 * n - 1) - 1))
          (bstar (2 * n - 1) N a j (c.val + (2 * n - 1))) +
        sendovFlip (bstar (2 * n - 1) N a j c.val)
          (bstar (2 * n - 1) N a j (c.val + 1)) +
        sendovFlip (bstar (2 * n - 1) N a j (c.val + 1))
          (bstar (2 * n - 1) N a j (c.val + 2)) =
      bstarFullTransitionCount a j := by
  let M : ℕ := 2 * n - 1
  have hM : 0 < M := by dsimp [M]; omega
  have hMsub : M - 1 = 2 * n - 2 := by dsimp [M]; omega
  have hWAR' : ∀ j k₁ k₂ : Fin N, j < k₁ → j < k₂ →
      ¬((a j k₁ : ℕ) = 0 ∧ (a j k₂ : ℕ) = M - 1) := by
    intro j k₁ k₂ hj₁ hj₂ h
    apply hWAR j k₁ k₂ hj₁ hj₂
    exact ⟨h.1, by simpa [hMsub] using h.2⟩
  have hWAL' : ∀ i₁ i₂ j : Fin N, i₁ < j → i₂ < j →
      ¬((a i₁ j : ℕ) = 0 ∧ (a i₂ j : ℕ) = M - 1) := by
    intro i₁ i₂ j hi₁ hi₂ h
    apply hWAL i₁ i₂ j hi₁ hi₂
    exact ⟨h.1, by simpa [hMsub] using h.2⟩
  have hAnti := bstar_antipodal M N a hNZ hWAR' hWAL' hM j
  have hNo : ∀ t, bstar M N a j t ≠ bstar M N a j (t + 1) →
      bstar M N a j (t + 1) = bstar M N a j (t + 2) := by
    intro t ht
    exact bstar_no_island M N a hNZ hWAR' hWAL' (by omega) j t ht
  have h := SendovTransitionSlotIdentity.sampled_transition_period_identity
    hn (bstar M N a j) hAnti hNo c.val
  have hidx₁ : c.val + (2 * n - 1) - 1 + 1 = c.val + (2 * n - 1) := by omega
  have hidx₂ : c.val + 1 + 1 = c.val + 2 := by omega
  simpa [M, bstarSampledChangeCount, bstarFullTransitionCount, sendovFlip,
    SendovTransitionSlotIdentity.sampledChanges, SendovTransitionSlotIdentity.flip,
    hidx₁, hidx₂] using h

/-- Each actual `bstar` word has at most `n - 1` transitions in one
antipodal period: its transitions are cyclically nonadjacent in a period of
length `2*n-1`. -/
theorem bstar_full_transition_count_bound {n N : ℕ}
    (hn : 4 ≤ n) (a : Fin N → Fin N → Fin (2 * n - 1))
    (hNZ : ∀ i j k : Fin N, i < j → j < k →
      (a i j : ℕ) + 2 ≤ a j k ∨ (a j k : ℕ) + 2 ≤ a i j)
    (hWAR : ∀ j k₁ k₂ : Fin N, j < k₁ → j < k₂ →
      ¬((a j k₁ : ℕ) = 0 ∧ (a j k₂ : ℕ) = 2 * n - 2))
    (hWAL : ∀ i₁ i₂ j : Fin N, i₁ < j → i₂ < j →
      ¬((a i₁ j : ℕ) = 0 ∧ (a i₂ j : ℕ) = 2 * n - 2))
    (j : Fin N) : bstarFullTransitionCount a j ≤ n - 1 := by
  let M := 2 * n - 1
  have hM : 0 < M := by dsimp [M]; omega
  have hMsub : M - 1 = 2 * n - 2 := by dsimp [M]; omega
  have hWAR' : ∀ j k₁ k₂ : Fin N, j < k₁ → j < k₂ →
      ¬((a j k₁ : ℕ) = 0 ∧ (a j k₂ : ℕ) = M - 1) := by
    intro j k₁ k₂ hj₁ hj₂ h
    apply hWAR j k₁ k₂ hj₁ hj₂
    exact ⟨h.1, by simpa [hMsub] using h.2⟩
  have hWAL' : ∀ i₁ i₂ j : Fin N, i₁ < j → i₂ < j →
      ¬((a i₁ j : ℕ) = 0 ∧ (a i₂ j : ℕ) = M - 1) := by
    intro i₁ i₂ j hi₁ hi₂ h
    apply hWAL i₁ i₂ j hi₁ hi₂
    exact ⟨h.1, by simpa [hMsub] using h.2⟩
  have hAnti := bstar_antipodal M N a hNZ hWAR' hWAL' hM j
  have hNo : ∀ t, bstar M N a j t ≠ bstar M N a j (t + 1) →
      bstar M N a j (t + 1) = bstar M N a j (t + 2) := by
    intro t ht
    exact bstar_no_island M N a hNZ hWAR' hWAL' (by omega) j t ht
  have hPeriod : ∀ t,
      SendovTransitionSlotIdentity.flip (bstar M N a j) (t + M) =
        SendovTransitionSlotIdentity.flip (bstar M N a j) t := by
    intro t
    have hidx : t + M + 1 = (t + 1) + M := by omega
    rw [SendovTransitionSlotIdentity.flip,
      SendovTransitionSlotIdentity.flip, hidx, hAnti t, hAnti (t + 1)]
    simp
  have hNoAdjacent :=
    SendovTransitionSlotIdentity.no_adjacent_of_no_island (bstar M N a j) hNo
  have hbudget :=
    SendovTransitionSlotIdentity.transition_count_le_half_period
      (M := M) (bstar M N a j) hPeriod hNoAdjacent
  have hcount : 2 * bstarFullTransitionCount a j ≤ 2 * n - 1 := by
    simpa [M, bstarFullTransitionCount, sendovFlip,
      SendovTransitionSlotIdentity.flip] using hbudget
  omega

/-! ### Forced event directions respect the vertex order

An event `11` versus `00` at some label is a necessary endpoint pattern
for the actual edge label. If that event occurs only in one orientation
across all labels, the total vertex order must use that orientation. This
turns a forced directed cycle in a proposed word family into a contradiction.
-/

private def bstarEvent {M N : ℕ} (a : Fin N → Fin N → Fin M)
    (i j : Fin N) (c : Fin M) : Prop :=
  bstar M N a i c.val = true ∧ bstar M N a i (c.val + 1) = true ∧
  bstar M N a j c.val = false ∧ bstar M N a j (c.val + 1) = false

private def bstarOnlyForward {M N : ℕ} (a : Fin N → Fin N → Fin M)
    (i j : Fin N) : Prop :=
  (∃ c, bstarEvent a i j c) ∧ ∀ c, ¬ bstarEvent a j i c

private theorem bstar_only_forward_respects_order {M N : ℕ}
    (a : Fin N → Fin N → Fin M)
    (hNZ : ∀ i j k : Fin N, i < j → j < k →
      (a i j : ℕ) + 2 ≤ a j k ∨ (a j k : ℕ) + 2 ≤ a i j)
    (hWAR : ∀ j k₁ k₂ : Fin N, j < k₁ → j < k₂ →
      ¬((a j k₁ : ℕ) = 0 ∧ (a j k₂ : ℕ) = M - 1))
    (hWAL : ∀ i₁ i₂ j : Fin N, i₁ < j → i₂ < j →
      ¬((a i₁ j : ℕ) = 0 ∧ (a i₂ j : ℕ) = M - 1))
    (hM : 0 < M) {i j : Fin N} (h : bstarOnlyForward a i j) : i < j := by
  have hne : i ≠ j := by
    intro hij
    subst j
    rcases h.1 with ⟨c, h₁, h₂, h₃, h₄⟩
    have hfalse : true = false := h₁.symm.trans h₃
    cases hfalse
  rcases lt_or_gt_of_ne hne with hij | hji
  · exact hij
  · have hL := bstar_left M N a hNZ hWAL hM hji
    have hR := bstar_right M N a hNZ hWAR hM hji
    have hrev : bstarEvent a j i (a j i) := ⟨hL.1, hL.2, hR.1, hR.2⟩
    exact False.elim (h.2 (a j i) hrev)

/-! ### The n=6 one-transition layer for actual `bstar` words

The finite half-word classification in `n6_h1_phase_compatibility.lean`
uses cyclic starts of an 11-one block.  The lemmas below connect that
classification to the actual `bstar` words and their edge events. -/

private def n6ExtendHalf (b : Fin 11 → Bool) (t : Fin 22) : Bool :=
  if h : t.val < 11 then b ⟨t.val, h⟩ else !b ⟨t.val - 11, by omega⟩

private def n6OneBlock (u t : Fin 22) : Bool :=
  decide ((t.val + 22 - u.val) % 22 < 11)

private def n6ExtendHalfAt (b : Fin 11 → Bool) (t : ℕ) : Bool :=
  n6ExtendHalf b ⟨t % 22, Nat.mod_lt _ (by decide)⟩

private def n6TransitionCount (b : Fin 11 → Bool) : ℕ :=
  ∑ i ∈ Finset.range 11,
    if n6ExtendHalfAt b i = n6ExtendHalfAt b (i + 1)
    then 0 else 1

/-- The antipodal extension of an 11-bit half-word with one transition is a
cyclic block of eleven ones. This is the same finite classification used in
the isolated n=6 audit, now stated beside the actual `bstar` definitions. -/
private theorem n6_one_transition_classify :
    ∀ b : Fin 11 → Bool, n6TransitionCount b = 1 →
      ∃ u : Fin 22, ∀ t : Fin 22, n6ExtendHalf b t = n6OneBlock u t := by
  set_option maxRecDepth 10000 in decide

private theorem n6_bstar_extend_half {N : ℕ} (a : Fin N → Fin N → Fin 11)
    (hNZ : ∀ i j k : Fin N, i < j → j < k →
      (a i j : ℕ) + 2 ≤ a j k ∨ (a j k : ℕ) + 2 ≤ a i j)
    (hWAR : ∀ j k₁ k₂ : Fin N, j < k₁ → j < k₂ →
      ¬((a j k₁ : ℕ) = 0 ∧ (a j k₂ : ℕ) = 10))
    (hWAL : ∀ i₁ i₂ j : Fin N, i₁ < j → i₂ < j →
      ¬((a i₁ j : ℕ) = 0 ∧ (a i₂ j : ℕ) = 10))
    (j : Fin N) (t : Fin 22) :
    n6ExtendHalf (fun r => bstar 11 N a j r.val) t = bstar 11 N a j t.val := by
  by_cases ht : t.val < 11
  · simp [n6ExtendHalf, ht]
  · simp only [n6ExtendHalf, dif_neg ht]
    have hanti := bstar_antipodal 11 N a hNZ hWAR hWAL (by omega) j (t.val - 11)
    have hidx : t.val - 11 + 11 = t.val := by omega
    rw [hidx] at hanti
    exact hanti.symm

private theorem n6_bstar_extend_half_at {N : ℕ} (a : Fin N → Fin N → Fin 11)
    (hNZ : ∀ i j k : Fin N, i < j → j < k →
      (a i j : ℕ) + 2 ≤ a j k ∨ (a j k : ℕ) + 2 ≤ a i j)
    (hWAR : ∀ j k₁ k₂ : Fin N, j < k₁ → j < k₂ →
      ¬((a j k₁ : ℕ) = 0 ∧ (a j k₂ : ℕ) = 10))
    (hWAL : ∀ i₁ i₂ j : Fin N, i₁ < j → i₂ < j →
      ¬((a i₁ j : ℕ) = 0 ∧ (a i₂ j : ℕ) = 10))
    (j : Fin N) {t : ℕ} (ht : t < 22 := by omega) :
    n6ExtendHalfAt (fun r => bstar 11 N a j r.val) t = bstar 11 N a j t := by
  unfold n6ExtendHalfAt
  have hfin : (⟨t % 22, Nat.mod_lt _ (by decide)⟩ : Fin 22) = ⟨t, ht⟩ := by
    apply Fin.ext
    exact Nat.mod_eq_of_lt ht
  rw [hfin]
  exact n6_bstar_extend_half a hNZ hWAR hWAL j ⟨t, ht⟩

/-- For an actual H2 `bstar` vertex with exactly one transition in its
11-label period, the full antipodal word is one cyclic 11-one block. -/
private theorem n6_actual_one_transition_classify {N : ℕ}
    (a : Fin N → Fin N → Fin 11)
    (hNZ : ∀ i j k : Fin N, i < j → j < k →
      (a i j : ℕ) + 2 ≤ a j k ∨ (a j k : ℕ) + 2 ≤ a i j)
    (hWAR : ∀ j k₁ k₂ : Fin N, j < k₁ → j < k₂ →
      ¬((a j k₁ : ℕ) = 0 ∧ (a j k₂ : ℕ) = 10))
    (hWAL : ∀ i₁ i₂ j : Fin N, i₁ < j → i₂ < j →
      ¬((a i₁ j : ℕ) = 0 ∧ (a i₂ j : ℕ) = 10))
    (j : Fin N) (hcount : bstarFullTransitionCount (n := 6) a j = 1) :
    ∃ u : Fin 22, ∀ t : Fin 22,
      bstar 11 N a j t.val = n6OneBlock u t := by
  let b : Fin 11 → Bool := fun r => bstar 11 N a j r.val
  have hcounts : n6TransitionCount b = bstarFullTransitionCount (n := 6) a j := by
    unfold n6TransitionCount bstarFullTransitionCount
    apply Finset.sum_congr rfl
    intro i hi
    have hi' := Finset.mem_range.mp hi
    change (if n6ExtendHalfAt b i = n6ExtendHalfAt b (i + 1) then 0 else 1) = _
    dsimp [b]
    rw [← n6_bstar_extend_half_at a hNZ hWAR hWAL j,
      ← n6_bstar_extend_half_at a hNZ hWAR hWAL j]
    rfl
  have hcount' : n6TransitionCount b = 1 := hcounts.trans hcount
  obtain ⟨u, hu⟩ := n6_one_transition_classify b hcount'
  refine ⟨u, ?_⟩
  intro t
  calc
    bstar 11 N a j t.val = n6ExtendHalf b t :=
      (n6_bstar_extend_half a hNZ hWAR hWAL j t).symm
    _ = n6OneBlock u t := hu t

private theorem n6_pair_one_gap :
    ∀ u v : Fin 22, ∀ c : Fin 11,
      u.val / 2 = v.val / 2 →
      n6OneBlock u ⟨c.val, by omega⟩ = true →
      n6OneBlock u ⟨c.val + 1, by omega⟩ = true →
      n6OneBlock v ⟨c.val, by omega⟩ = false →
      n6OneBlock v ⟨c.val + 1, by omega⟩ = false → False := by
  set_option maxRecDepth 10000 in decide

private abbrev n6Phase := Fin 11

private def n6PhaseList : List n6Phase := [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10]

private theorem n6PhaseList_complete (c : n6Phase) : c ∈ n6PhaseList := by
  fin_cases c <;> simp [n6PhaseList]

private def n6NextPhase (p : n6Phase) : n6Phase :=
  ⟨(p.val + 1) % 11, Nat.mod_lt _ (by decide)⟩

private theorem n6NextPhase_ne (p : n6Phase) : n6NextPhase p ≠ p := by
  fin_cases p <;> decide

private def n6StartInBin (k : n6Phase) (odd : Bool) : Fin 22 :=
  if odd then ⟨2 * k.val + 1, by omega⟩ else ⟨2 * k.val, by omega⟩

private def n6BlockEvent (u v : Fin 22) : Bool :=
  n6PhaseList.any fun c =>
    n6OneBlock u ⟨c.val, by omega⟩ &&
    n6OneBlock u ⟨c.val + 1, by omega⟩ &&
    !(n6OneBlock v ⟨c.val, by omega⟩) &&
    !(n6OneBlock v ⟨c.val + 1, by omega⟩)

private theorem n6_odd_even_adjacent_no_event (k : n6Phase) :
    n6BlockEvent (n6StartInBin k true) (n6StartInBin (n6NextPhase k) false) = false ∧
    n6BlockEvent (n6StartInBin (n6NextPhase k) false) (n6StartInBin k true) = false := by
  fin_cases k <;> decide

private def n6PhaseAt (p : n6Phase) (t : ℕ) : n6Phase :=
  ⟨(p.val + t) % 11, Nat.mod_lt _ (by decide)⟩

private theorem n6PhaseAt_succ (p : n6Phase) (t : ℕ) :
    n6PhaseAt p (t + 1) = n6NextPhase (n6PhaseAt p t) := by
  apply Fin.ext
  simp [n6PhaseAt, n6NextPhase]
  omega

private theorem n6PhaseAt_iter_true (choice : n6Phase → Bool)
    (hstep : ∀ k, choice k = true → choice (n6NextPhase k) = true)
    (p : n6Phase) : ∀ t, choice p = true → choice (n6PhaseAt p t) = true := by
  intro t
  induction t with
  | zero =>
    intro hp
    have hphase : n6PhaseAt p 0 = p := by
      apply Fin.ext
      simp [n6PhaseAt]
    simpa [hphase] using hp
  | succ t ih =>
    intro hp
    rw [n6PhaseAt_succ]
    exact hstep _ (ih hp)

private theorem n6_compatible_bin_choices_constant (choice : n6Phase → Bool)
    (hcompat : ∀ k,
      n6BlockEvent (n6StartInBin k (choice k))
        (n6StartInBin (n6NextPhase k) (choice (n6NextPhase k))) = true ∨
      n6BlockEvent (n6StartInBin (n6NextPhase k) (choice (n6NextPhase k)))
        (n6StartInBin k (choice k)) = true) :
    ∀ k, choice k = choice 0 := by
  have hstep : ∀ k, choice k = true → choice (n6NextPhase k) = true := by
    intro k hk
    by_cases hn : choice (n6NextPhase k) = true
    · exact hn
    · have hn0 : choice (n6NextPhase k) = false := by
        cases h : choice (n6NextPhase k) <;> simp_all
      have hno := n6_odd_even_adjacent_no_event k
      rcases hcompat k with h | h
      · have h' : n6BlockEvent (n6StartInBin k true)
            (n6StartInBin (n6NextPhase k) false) = true := by
          simpa [hk, hn0] using h
        rw [h'] at hno
        cases hno.1
      · have h' : n6BlockEvent (n6StartInBin (n6NextPhase k) false)
            (n6StartInBin k true) = true := by
          simpa [hk, hn0] using h
        rw [h'] at hno
        cases hno.2
  have hstart : ∀ k, choice 0 = true → choice k = true := by
    intro k h0
    have h := n6PhaseAt_iter_true choice hstep 0 k.val h0
    have hphase : n6PhaseAt 0 k.val = k := by
      apply Fin.ext
      simp [n6PhaseAt]
    simpa [hphase] using h
  have hreturn : ∀ k, choice k = true → choice 0 = true := by
    intro k hk
    have h := n6PhaseAt_iter_true choice hstep k (11 - k.val) hk
    have hphase : n6PhaseAt k (11 - k.val) = 0 := by
      apply Fin.ext
      simp [n6PhaseAt]
    simpa [hphase] using h
  intro k
  cases h0 : choice 0 <;> cases hk : choice k
  · rfl
  · have ht := hreturn k hk
    rw [h0] at ht
    cases ht
  · have ht := hstart k h0
    rw [hk] at ht
    cases ht
  · rfl

/-- Saturating all eleven one-transition code bins forces a constant parity
of block starts, provided each consecutive pair has an actual endpoint event
in one orientation. -/
private theorem n6_saturated_starts_have_constant_parity
    {V : Type} [Fintype V]
    (f : V → n6Phase) (start : V → Fin 22)
    (hbin : ∀ v, (⟨(start v).val / 2, by omega⟩ : n6Phase) = f v)
    (hinj : Function.Injective f)
    (hcard : Fintype.card V = 11)
    (hadj : ∀ v w, f w = n6NextPhase (f v) →
      n6BlockEvent (start v) (start w) = true ∨
      n6BlockEvent (start w) (start v) = true) :
    ∃ e : Bool, ∀ v, (if (start v).val % 2 = 1 then true else false) = e := by
  classical
  have hbij : Function.Bijective f :=
    (Fintype.bijective_iff_injective_and_card f).2 ⟨hinj, by
      simpa only [Fintype.card_fin] using hcard⟩
  let owner : n6Phase → V := fun k => Classical.choose (hbij.2 k)
  have howner (k : n6Phase) : f (owner k) = k := Classical.choose_spec (hbij.2 k)
  let choice : n6Phase → Bool := fun k =>
    if (start (owner k)).val % 2 = 1 then true else false
  have hstart (k : n6Phase) : start (owner k) = n6StartInBin k (choice k) := by
    apply Fin.ext
    have hquot : (start (owner k)).val / 2 = k.val := by
      have h := congrArg Fin.val (hbin (owner k))
      simpa [howner] using h
    by_cases hp : (start (owner k)).val % 2 = 1
    · simp [choice, hp, n6StartInBin]
      omega
    · have hp0 : (start (owner k)).val % 2 = 0 := by omega
      simp [choice, hp, n6StartInBin]
      omega
  have hcompat : ∀ k,
      n6BlockEvent (n6StartInBin k (choice k))
        (n6StartInBin (n6NextPhase k) (choice (n6NextPhase k))) = true ∨
      n6BlockEvent (n6StartInBin (n6NextPhase k) (choice (n6NextPhase k)))
        (n6StartInBin k (choice k)) = true := by
    intro k
    have h := hadj (owner k) (owner (n6NextPhase k)) (by rw [howner, howner])
    simpa [hstart] using h
  have hconstant := n6_compatible_bin_choices_constant choice hcompat
  refine ⟨choice 0, ?_⟩
  intro v
  have hownerV : owner (f v) = v := by
    apply hinj
    rw [howner]
  have hv := hconstant (f v)
  have hp : (if (start v).val % 2 = 1 then true else false) = choice (f v) := by
    simp [choice, hownerV]
  exact hp.trans hv

private theorem n6_actual_pair_block_event {N : ℕ}
    (a : Fin N → Fin N → Fin 11)
    (hNZ : ∀ i j k : Fin N, i < j → j < k →
      (a i j : ℕ) + 2 ≤ a j k ∨ (a j k : ℕ) + 2 ≤ a i j)
    (hWAR : ∀ j k₁ k₂ : Fin N, j < k₁ → j < k₂ →
      ¬((a j k₁ : ℕ) = 0 ∧ (a j k₂ : ℕ) = 10))
    (hWAL : ∀ i₁ i₂ j : Fin N, i₁ < j → i₂ < j →
      ¬((a i₁ j : ℕ) = 0 ∧ (a i₂ j : ℕ) = 10))
    {i j : Fin N} (hij : i < j) (u v : Fin 22)
    (hi : ∀ t : Fin 22, bstar 11 N a i t.val = n6OneBlock u t)
    (hj : ∀ t : Fin 22, bstar 11 N a j t.val = n6OneBlock v t) :
    n6BlockEvent u v = true := by
  have hL := bstar_left 11 N a hNZ hWAL (by omega) hij
  have hR := bstar_right 11 N a hNZ hWAR (by omega) hij
  have hL₀ : n6OneBlock u ⟨(a i j).val, by omega⟩ = true := by
    rw [← hi]
    exact hL.1
  have hL₁ : n6OneBlock u ⟨(a i j).val + 1, by omega⟩ = true := by
    rw [← hi]
    exact hL.2
  have hR₀ : n6OneBlock v ⟨(a i j).val, by omega⟩ = false := by
    rw [← hj]
    exact hR.1
  have hR₁ : n6OneBlock v ⟨(a i j).val + 1, by omega⟩ = false := by
    rw [← hj]
    exact hR.2
  unfold n6BlockEvent
  rw [List.any_eq_true]
  refine ⟨a i j, n6PhaseList_complete (a i j), ?_⟩
  simp [hL₀, hL₁, hR₀, hR₁]

/-- If the actual n=6 one-transition layer reaches its 11-bin upper bound,
its block starts all have a common parity. The premise is exact saturation;
this does not show that a putative 41-vertex labeling saturates that layer. -/
private theorem n6_actual_saturated_one_transition_parity {N : ℕ}
    (a : Fin N → Fin N → Fin 11)
    (hNZ : ∀ i j k : Fin N, i < j → j < k →
      (a i j : ℕ) + 2 ≤ a j k ∨ (a j k : ℕ) + 2 ≤ a i j)
    (hWAR : ∀ j k₁ k₂ : Fin N, j < k₁ → j < k₂ →
      ¬((a j k₁ : ℕ) = 0 ∧ (a j k₂ : ℕ) = 10))
    (hWAL : ∀ i₁ i₂ j : Fin N, i₁ < j → i₂ < j →
      ¬((a i₁ j : ℕ) = 0 ∧ (a i₂ j : ℕ) = 10))
    (hVcard : (Finset.univ.filter fun j : Fin N =>
      bstarFullTransitionCount (n := 6) a j = 1).card = 11) :
    ∃ e : Bool,
      (∀ j : Fin N, bstarFullTransitionCount (n := 6) a j = 1 →
        ∃ u : Fin 22,
          (∀ t : Fin 22, bstar 11 N a j t.val = n6OneBlock u t) ∧
          (if u.val % 2 = 1 then true else false) = e) ∧
      (∀ k : n6Phase, ∃ j : Fin N,
        bstarFullTransitionCount (n := 6) a j = 1 ∧
        ∃ u : Fin 22,
          (∀ t : Fin 22, bstar 11 N a j t.val = n6OneBlock u t) ∧
          u.val / 2 = k.val) := by
  classical
  let V := Finset.univ.filter fun j : Fin N =>
    bstarFullTransitionCount (n := 6) a j = 1
  have hVmem (j : {j : Fin N // j ∈ V}) :
      bstarFullTransitionCount (n := 6) a j.val = 1 := by
    have hmem := j.property
    change j.val ∈ Finset.univ.filter
      (fun j : Fin N => bstarFullTransitionCount (n := 6) a j = 1) at hmem
    exact (Finset.mem_filter.mp hmem).2
  have hVcard' : Fintype.card {j : Fin N // j ∈ V} = 11 := by
    calc
      Fintype.card {j : Fin N // j ∈ V} = V.card := Fintype.card_coe V
      _ = 11 := by simpa [V] using hVcard
  let start : {j : Fin N // j ∈ V} → Fin 22 := fun j =>
    Classical.choose (n6_actual_one_transition_classify a hNZ hWAR hWAL
      j.val (hVmem j))
  have hstart (j : {j : Fin N // j ∈ V}) :
      ∀ t : Fin 22, bstar 11 N a j.val t.val = n6OneBlock (start j) t :=
    Classical.choose_spec (n6_actual_one_transition_classify a hNZ hWAR hWAL
      j.val (hVmem j))
  let f : {j : Fin N // j ∈ V} → n6Phase := fun j =>
    ⟨(start j).val / 2, by omega⟩
  have hbin (j : {j : Fin N // j ∈ V}) :
      (⟨(start j).val / 2, by omega⟩ : n6Phase) = f j := rfl
  have hinj : Function.Injective f := by
    intro i j hf
    have hbinEq : (start i).val / 2 = (start j).val / 2 := by
      exact congrArg Fin.val hf
    by_contra hne
    rcases lt_or_gt_of_ne hne with hij | hji
    · have hL := bstar_left 11 N a hNZ hWAL (by omega) hij
      have hR := bstar_right 11 N a hNZ hWAR (by omega) hij
      have hgap := n6_pair_one_gap (start i) (start j) (a i.val j.val) hbinEq
        (by rw [← hstart i]; exact hL.1)
        (by rw [← hstart i]; exact hL.2)
        (by rw [← hstart j]; exact hR.1)
        (by rw [← hstart j]; exact hR.2)
      exact hgap
    · have hL := bstar_left 11 N a hNZ hWAL (by omega) hji
      have hR := bstar_right 11 N a hNZ hWAR (by omega) hji
      have hgap := n6_pair_one_gap (start j) (start i) (a j.val i.val) hbinEq.symm
        (by rw [← hstart j]; exact hL.1)
        (by rw [← hstart j]; exact hL.2)
        (by rw [← hstart i]; exact hR.1)
        (by rw [← hstart i]; exact hR.2)
      exact hgap
  have hadj : ∀ i j : {j : Fin N // j ∈ V},
      f j = n6NextPhase (f i) →
        n6BlockEvent (start i) (start j) = true ∨
        n6BlockEvent (start j) (start i) = true := by
    intro i j hnext
    have hne : i.val ≠ j.val := by
      intro heq
      have hij : i = j := Subtype.ext heq
      rw [hij] at hnext
      exact n6NextPhase_ne (f j) hnext.symm
    rcases lt_or_gt_of_ne hne with hij | hji
    · exact Or.inl (n6_actual_pair_block_event a hNZ hWAR hWAL hij
        (start i) (start j) (hstart i) (hstart j))
    · exact Or.inr (n6_actual_pair_block_event a hNZ hWAR hWAL hji
        (start j) (start i) (hstart j) (hstart i))
  have hpar := n6_saturated_starts_have_constant_parity f start hbin hinj
    hVcard' hadj
  have hbij : Function.Bijective f :=
    (Fintype.bijective_iff_injective_and_card f).2 ⟨hinj, by
      simpa only [Fintype.card_fin] using hVcard'⟩
  rcases hpar with ⟨e, he⟩
  refine ⟨e, ?_, ?_⟩
  · intro j hj
    have hjmem : j ∈ V := by
      change j ∈ Finset.univ.filter
        (fun j : Fin N => bstarFullTransitionCount (n := 6) a j = 1)
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj⟩
    let j' : {j : Fin N // j ∈ V} := ⟨j, hjmem⟩
    exact ⟨start j', hstart j', he j'⟩
  · intro k
    obtain ⟨j', hj'⟩ := hbij.2 k
    have hj'bin : (start j').val / 2 = k.val := by
      have hval := congrArg Fin.val hj'
      simpa [f] using hval
    exact ⟨j'.val, hVmem j', start j', hstart j', hj'bin⟩

/-! ### A general forbidden cross-layer event pattern

The following is the local TB obstruction suggested by comparing one-
transition anchors with two specific three-transition words.  It is stated
first in terms of exact `bstar` endpoint-event sets; deriving the occurrence
of these event sets from a saturated transition layer is a separate open
problem.
-/

/-! ### Five explicit word profiles ruled out by the general TB fork

This instantiates the abstract endpoint-event obstruction above with the
sector words suggested by Sendov's Boolean encoding.  The result is still a
conditional local exclusion: it rules out simultaneous occurrence of these
five profiles, but does not assert that a layer contains the required anchors.
-/

/-! Five explicit antipodal word profiles cannot co-occur in any H2
labeling.  The premise says the actual `bstar` words have these profiles;
the theorem does not claim that an oversized labeling must contain them. -/
/-! ### Odd-start counterpart to the five-word fork

The previous fork uses an even-start saturated one-transition layer.  This
is a second, different profile: it is also forbidden by shared actual edge
labels and TB.  It handles an odd-start triple of one-transition anchors,
but still does not prove that a saturated layer must contain these anchors.
-/

/-! ### One-sided transition charge for a fixed sampled signature

Instead of charging both omitted boundary transitions, charge only the
transition immediately before the sampled word.  Equal sampled signatures
agree at the final sample bit; an actual edge of the sampled color has
opposite bits at the antipodal copy of that color.  Hence two distinct
vertices in one signature fiber have complementary one-sided charges.  This
gives an injective map from positively charged vertices to sampled words.
-/

private noncomputable def bstarLeftSlotFlip {n N : ℕ}
    (a : Fin N → Fin N → Fin (2 * n - 1)) (c : Fin (2 * n - 1))
    (j : Fin N) : ℕ :=
  sendovFlip (bstar (2 * n - 1) N a j (c.val + (2 * n - 1) - 1))
    (bstar (2 * n - 1) N a j (c.val + (2 * n - 1)))

private noncomputable def bstarLeftSlotCharge {n N : ℕ}
    (a : Fin N → Fin N → Fin (2 * n - 1)) (c : Fin (2 * n - 1))
    (j : Fin N) : ℕ := 1 - bstarLeftSlotFlip a c j

/-- For a fixed color and a fixed sampled signature, there is at most one
vertex with any prescribed binary left-slot charge.  Equal sampled signatures
force opposite left-slot charges at the shared edge. -/
private theorem bstar_left_charge_signature_injective
    {n N : ℕ}
    (a : Fin N → Fin N → Fin (2 * n - 1))
    (hNZ : ∀ i j k : Fin N, i < j → j < k →
      (a i j : ℕ) + 2 ≤ a j k ∨ (a j k : ℕ) + 2 ≤ a i j)
    (hWAR : ∀ j k₁ k₂ : Fin N, j < k₁ → j < k₂ →
      ¬((a j k₁ : ℕ) = 0 ∧ (a j k₂ : ℕ) = 2 * n - 2))
    (hWAL : ∀ i₁ i₂ j : Fin N, i₁ < j → i₂ < j →
      ¬((a i₁ j : ℕ) = 0 ∧ (a i₂ j : ℕ) = 2 * n - 2))
    (c : Fin (2 * n - 1)) (q : ℕ) (hq : q = 0 ∨ q = 1) (hn : 4 ≤ n := by omega) :
    Function.Injective (fun j : {j : Fin N // bstarLeftSlotCharge a c j = q} =>
      sampledSig a c j.1) := by
  intro v w hsig
  by_contra hne
  rcases lt_or_gt_of_ne hne with hvw | hwv
  · have hlabel := sampled_signature_forces_label hn a hNZ hWAR hWAL c hvw hsig
    let M : ℕ := 2 * n - 1
    have hM : 0 < M := by dsimp [M]; omega
    have hMsub : M - 1 = 2 * n - 2 := by dsimp [M]; omega
    have hWAR' : ∀ j k₁ k₂ : Fin N, j < k₁ → j < k₂ →
        ¬((a j k₁ : ℕ) = 0 ∧ (a j k₂ : ℕ) = M - 1) := by
      intro j k₁ k₂ hj₁ hj₂ h
      apply hWAR j k₁ k₂ hj₁ hj₂
      exact ⟨h.1, by simpa [hMsub] using h.2⟩
    have hWAL' : ∀ i₁ i₂ j : Fin N, i₁ < j → i₂ < j →
        ¬((a i₁ j : ℕ) = 0 ∧ (a i₂ j : ℕ) = M - 1) := by
      intro i₁ i₂ j hi₁ hi₂ h
      apply hWAL i₁ i₂ j hi₁ hi₂
      exact ⟨h.1, by simpa [hMsub] using h.2⟩
    have hL := bstar_left M N a hNZ hWAL' hM hvw
    have hR := bstar_right M N a hNZ hWAR' hM hvw
    have hlabelVal : (a v.1 w.1).val = c.val := congrArg Fin.val hlabel
    have hbitV : bstar M N a v.1 c.val = true := by
      simpa [M, hlabelVal] using hL.1
    have hbitW : bstar M N a w.1 c.val = false := by
      simpa [M, hlabelVal] using hR.1
    have hAntiV := bstar_antipodal M N a hNZ hWAR' hWAL' hM v.1 c.val
    have hAntiW := bstar_antipodal M N a hNZ hWAR' hWAL' hM w.1 c.val
    have htailV : bstar M N a v.1 (c.val + M) = false := by
      rw [hAntiV, hbitV]
      rfl
    have htailW : bstar M N a w.1 (c.val + M) = true := by
      rw [hAntiW, hbitW]
      rfl
    have hlast : bstar M N a v.1 (c.val + M - 1) =
        bstar M N a w.1 (c.val + M - 1) := by
      have h := congrFun hsig ⟨n - 2, by omega⟩
      have hidx : c.val + 2 + 2 * (n - 2) = c.val + M - 1 := by
        dsimp [M]
        omega
      simpa [sampledSig, M, hidx] using h
    have hlast' : bstar (2 * n - 1) N a v.1
          (c.val + (2 * n - 1) - 1) =
        bstar (2 * n - 1) N a w.1 (c.val + (2 * n - 1) - 1) := by
      simpa [M] using hlast
    have htailV' : bstar (2 * n - 1) N a v.1
        (c.val + (2 * n - 1)) = false := by simpa [M] using htailV
    have htailW' : bstar (2 * n - 1) N a w.1
        (c.val + (2 * n - 1)) = true := by simpa [M] using htailW
    have hflip : bstarLeftSlotFlip a c v.1 + bstarLeftSlotFlip a c w.1 = 1 := by
      dsimp [bstarLeftSlotFlip]
      rw [hlast']
      cases hp : bstar (2 * n - 1) N a w.1
          (c.val + (2 * n - 1) - 1) <;>
        simp [sendovFlip, hp, htailV', htailW']
    have hvcharge := v.2
    have hwcharge := w.2
    have hvflip : bstarLeftSlotFlip a c v.1 = 1 - q := by
      dsimp [bstarLeftSlotCharge] at hvcharge
      omega
    have hwflip : bstarLeftSlotFlip a c w.1 = 1 - q := by
      dsimp [bstarLeftSlotCharge] at hwcharge
      omega
    rw [hvflip, hwflip] at hflip
    rcases hq with hq | hq <;> simp [hq] at hflip <;> omega
  · have hlabel := sampled_signature_forces_label hn a hNZ hWAR hWAL c hwv hsig.symm
    let M : ℕ := 2 * n - 1
    have hM : 0 < M := by dsimp [M]; omega
    have hMsub : M - 1 = 2 * n - 2 := by dsimp [M]; omega
    have hWAR' : ∀ j k₁ k₂ : Fin N, j < k₁ → j < k₂ →
        ¬((a j k₁ : ℕ) = 0 ∧ (a j k₂ : ℕ) = M - 1) := by
      intro j k₁ k₂ hj₁ hj₂ h
      apply hWAR j k₁ k₂ hj₁ hj₂
      exact ⟨h.1, by simpa [hMsub] using h.2⟩
    have hWAL' : ∀ i₁ i₂ j : Fin N, i₁ < j → i₂ < j →
        ¬((a i₁ j : ℕ) = 0 ∧ (a i₂ j : ℕ) = M - 1) := by
      intro i₁ i₂ j hi₁ hi₂ h
      apply hWAL i₁ i₂ j hi₁ hi₂
      exact ⟨h.1, by simpa [hMsub] using h.2⟩
    have hL := bstar_left M N a hNZ hWAL' hM hwv
    have hR := bstar_right M N a hNZ hWAR' hM hwv
    have hlabelVal : (a w.1 v.1).val = c.val := congrArg Fin.val hlabel
    have hbitW : bstar M N a w.1 c.val = true := by
      simpa [M, hlabelVal] using hL.1
    have hbitV : bstar M N a v.1 c.val = false := by
      simpa [M, hlabelVal] using hR.1
    have hAntiV := bstar_antipodal M N a hNZ hWAR' hWAL' hM v.1 c.val
    have hAntiW := bstar_antipodal M N a hNZ hWAR' hWAL' hM w.1 c.val
    have htailV : bstar M N a v.1 (c.val + M) = true := by
      rw [hAntiV, hbitV]
      rfl
    have htailW : bstar M N a w.1 (c.val + M) = false := by
      rw [hAntiW, hbitW]
      rfl
    have hlast : bstar M N a v.1 (c.val + M - 1) =
        bstar M N a w.1 (c.val + M - 1) := by
      have h := congrFun hsig ⟨n - 2, by omega⟩
      have hidx : c.val + 2 + 2 * (n - 2) = c.val + M - 1 := by
        dsimp [M]
        omega
      simpa [sampledSig, M, hidx] using h
    have hlast' : bstar (2 * n - 1) N a v.1
          (c.val + (2 * n - 1) - 1) =
        bstar (2 * n - 1) N a w.1 (c.val + (2 * n - 1) - 1) := by
      simpa [M] using hlast
    have htailV' : bstar (2 * n - 1) N a v.1
        (c.val + (2 * n - 1)) = true := by simpa [M] using htailV
    have htailW' : bstar (2 * n - 1) N a w.1
        (c.val + (2 * n - 1)) = false := by simpa [M] using htailW
    have hflip : bstarLeftSlotFlip a c v.1 + bstarLeftSlotFlip a c w.1 = 1 := by
      dsimp [bstarLeftSlotFlip]
      rw [hlast']
      cases hp : bstar (2 * n - 1) N a w.1
          (c.val + (2 * n - 1) - 1) <;>
        simp [sendovFlip, hp, htailV', htailW']
    have hvcharge := v.2
    have hwcharge := w.2
    have hvflip : bstarLeftSlotFlip a c v.1 = 1 - q := by
      dsimp [bstarLeftSlotCharge] at hvcharge
      omega
    have hwflip : bstarLeftSlotFlip a c w.1 = 1 - q := by
      dsimp [bstarLeftSlotCharge] at hwcharge
      omega
    rw [hvflip, hwflip] at hflip
    rcases hq with hq | hq <;> simp [hq] at hflip <;> omega

/-- A positive one-sided charge in transition layer `h` forces the sampled
signature to have either `h` or `h-1` internal changes. -/
private theorem bstar_positive_left_charge_sampled_changes
    {n N : ℕ}
    (a : Fin N → Fin N → Fin (2 * n - 1))
    (hNZ : ∀ i j k : Fin N, i < j → j < k →
      (a i j : ℕ) + 2 ≤ a j k ∨ (a j k : ℕ) + 2 ≤ a i j)
    (hWAR : ∀ j k₁ k₂ : Fin N, j < k₁ → j < k₂ →
      ¬((a j k₁ : ℕ) = 0 ∧ (a j k₂ : ℕ) = 2 * n - 2))
    (hWAL : ∀ i₁ i₂ j : Fin N, i₁ < j → i₂ < j →
      ¬((a i₁ j : ℕ) = 0 ∧ (a i₂ j : ℕ) = 2 * n - 2))
    (j : Fin N) (c : Fin (2 * n - 1)) {h : ℕ}
    (hlevel : bstarFullTransitionCount a j = h)
    (hcharge : bstarLeftSlotCharge a c j = 1) (hn : 4 ≤ n := by omega) :
    bstarSampledChangeCount a c j = h ∨
      bstarSampledChangeCount a c j + 1 = h := by
  let M : ℕ := 2 * n - 1
  have hM : 0 < M := by dsimp [M]; omega
  have hMtwo : 2 ≤ M := by dsimp [M]; omega
  have hMsub : M - 1 = 2 * n - 2 := by dsimp [M]; omega
  have hWAR' : ∀ j k₁ k₂ : Fin N, j < k₁ → j < k₂ →
      ¬((a j k₁ : ℕ) = 0 ∧ (a j k₂ : ℕ) = M - 1) := by
    intro j k₁ k₂ hj₁ hj₂ h
    apply hWAR j k₁ k₂ hj₁ hj₂
    exact ⟨h.1, by simpa [hMsub] using h.2⟩
  have hWAL' : ∀ i₁ i₂ j : Fin N, i₁ < j → i₂ < j →
      ¬((a i₁ j : ℕ) = 0 ∧ (a i₂ j : ℕ) = M - 1) := by
    intro i₁ i₂ j hi₁ hi₂ h
    apply hWAL i₁ i₂ j hi₁ hi₂
    exact ⟨h.1, by simpa [hMsub] using h.2⟩
  let e₀ := sendovFlip (bstar M N a j c.val)
    (bstar M N a j (c.val + 1))
  let e₁ := sendovFlip (bstar M N a j (c.val + 1))
    (bstar M N a j (c.val + 2))
  have hcharge0 : bstarLeftSlotFlip a c j = 0 := by
    dsimp [bstarLeftSlotCharge] at hcharge
    omega
  have hnoAdjacent : ¬(e₀ = 1 ∧ e₁ = 1) := by
    intro he
    have hdiff : bstar M N a j c.val ≠
        bstar M N a j (c.val + 1) := by
      simpa [e₀, sendovFlip] using he.1
    have hNo := bstar_no_island M N a hNZ hWAR' hWAL' hMtwo j c.val hdiff
    have hsame : bstar M N a j (c.val + 1) =
        bstar M N a j (c.val + 2) := hNo
    have hnotdiff : ¬ bstar M N a j (c.val + 1) ≠
        bstar M N a j (c.val + 2) := by
      intro hdiff'
      exact hdiff' hsame
    have : e₁ ≠ 1 := by
      intro he1
      have hdiff' : bstar M N a j (c.val + 1) ≠
          bstar M N a j (c.val + 2) := by
        simpa [e₁, sendovFlip] using he1
      exact hnotdiff hdiff'
    exact this he.2
  have hidentity := bstar_sampled_transition_period_identity hn a hNZ hWAR hWAL j c
  have hleftZero : sendovFlip (bstar (2 * n - 1) N a j
        (c.val + (2 * n - 1) - 1))
      (bstar (2 * n - 1) N a j (c.val + (2 * n - 1))) = 0 := by
    simpa [bstarLeftSlotFlip, M] using hcharge0
  rw [hleftZero, hlevel] at hidentity
  have hid : bstarSampledChangeCount a c j + e₀ + e₁ = h := by
    dsimp [e₀, e₁] at hidentity
    omega
  have he₀ : e₀ ≤ 1 := by
    dsimp [e₀, sendovFlip]
    split <;> omega
  have he₁ : e₁ ≤ 1 := by
    dsimp [e₁, sendovFlip]
    split <;> omega
  omega

/-! ### Parity and global sum of the one-sided charges

The per-cut charge injection is useful only together with an exact global
accounting identity.  The next lemmas make that bookkeeping explicit: an
antipodal word has an odd number of transitions in one half-period, and the
left-slot charges over all cuts sum to `M - h`, where `h` is that transition
count.  These identities do not by themselves improve the H2 cardinality
bound.
-/

private lemma sendov_flip_sum_mod_two (b : ℕ → Bool) :
    ∀ m, (∑ i ∈ Finset.range m,
      sendovFlip (b i) (b (i + 1))) % 2 =
        if b 0 = b m then 0 else 1 := by
  intro m
  induction m with
  | zero => simp
  | succ m ih =>
      rw [Finset.sum_range_succ]
      cases h0 : b 0 <;> cases hm : b m <;> cases hn : b (m + 1) <;>
        simp [sendovFlip, h0, hm, hn] at ih ⊢ <;> omega

private lemma sendov_sum_window_shift (f : ℕ → ℕ) (M s : ℕ) :
    (∑ i ∈ Finset.range M, f (s + 1 + i)) + f s =
      (∑ i ∈ Finset.range M, f (s + i)) + f (s + M) := by
  induction M with
  | zero => simp
  | succ M ih =>
      simp only [Finset.sum_range_succ]
      have hidx : s + 1 + M = s + M + 1 := by omega
      have hidxR : s + (M + 1) = s + M + 1 := by omega
      rw [hidx, hidxR]
      omega

private lemma sendov_sum_window_eq_base (f : ℕ → ℕ) (M s : ℕ)
    (hPeriod : ∀ t, f (t + M) = f t) :
    (∑ i ∈ Finset.range M, f (s + i)) =
      ∑ i ∈ Finset.range M, f i := by
  induction s with
  | zero => simp
  | succ s ih =>
      have hs := sendov_sum_window_shift f M s
      rw [hPeriod s] at hs
      have hshift :
          (∑ i ∈ Finset.range M, f (s + 1 + i)) =
            ∑ i ∈ Finset.range M, f (s + i) := by omega
      rw [hshift, ih]

private lemma sendov_periodic_left_charge_sum (M : ℕ) (f : ℕ → ℕ)
    (hPeriod : ∀ t, f (t + M) = f t) (hBound : ∀ t, f t ≤ 1) :
    (∑ c ∈ Finset.range M, (1 - f (c + M - 1))) +
        (∑ c ∈ Finset.range M, f c) = M := by
  have hpoint : ∀ c ∈ Finset.range M,
      (1 - f (c + M - 1)) + f (c + M - 1) = 1 := by
    intro c hc
    have h := hBound (c + M - 1)
    omega
  have hsum :
      (∑ c ∈ Finset.range M,
        ((1 - f (c + M - 1)) + f (c + M - 1))) = M := by
    calc
      _ = ∑ _c ∈ Finset.range M, 1 := by
        apply Finset.sum_congr rfl
        intro c hc
        exact hpoint c hc
      _ = M := by simp
  rw [Finset.sum_add_distrib] at hsum
  have hindex :
      (∑ c ∈ Finset.range M, f (c + M - 1)) =
        ∑ c ∈ Finset.range M, f ((M - 1) + c) := by
    apply Finset.sum_congr rfl
    intro c hc
    have hc' : c < M := Finset.mem_range.mp hc
    congr 1
    omega
  have hwindow := sendov_sum_window_eq_base f M (M - 1) hPeriod
  rw [hindex, hwindow] at hsum
  exact hsum

private noncomputable def bstarLeftSlotChargeNat {n N : ℕ}
    (a : Fin N → Fin N → Fin (2 * n - 1)) (j : Fin N) (c : ℕ) : ℕ :=
  1 - sendovFlip (bstar (2 * n - 1) N a j (c + (2 * n - 1) - 1))
    (bstar (2 * n - 1) N a j (c + (2 * n - 1) - 1 + 1))

/-- Over all `M` cuts, the one-sided charges of one actual `bstar` word
sum to `M - h`, where `h` is its full-period transition count.  This is the
aggregate identity needed before applying the per-cut signature injection. -/
private theorem bstar_left_charge_total {n N : ℕ}
    (hn : 4 ≤ n) (a : Fin N → Fin N → Fin (2 * n - 1))
    (hNZ : ∀ i j k : Fin N, i < j → j < k →
      (a i j : ℕ) + 2 ≤ a j k ∨ (a j k : ℕ) + 2 ≤ a i j)
    (hWAR : ∀ j k₁ k₂ : Fin N, j < k₁ → j < k₂ →
      ¬((a j k₁ : ℕ) = 0 ∧ (a j k₂ : ℕ) = 2 * n - 2))
    (hWAL : ∀ i₁ i₂ j : Fin N, i₁ < j → i₂ < j →
      ¬((a i₁ j : ℕ) = 0 ∧ (a i₂ j : ℕ) = 2 * n - 2))
    (j : Fin N) :
    (∑ c ∈ Finset.range (2 * n - 1), bstarLeftSlotChargeNat a j c) +
        bstarFullTransitionCount a j = 2 * n - 1 := by
  let M : ℕ := 2 * n - 1
  have hM : 0 < M := by dsimp [M]; omega
  have hMsub : M - 1 = 2 * n - 2 := by dsimp [M]; omega
  have hWAR' : ∀ j k₁ k₂ : Fin N, j < k₁ → j < k₂ →
      ¬((a j k₁ : ℕ) = 0 ∧ (a j k₂ : ℕ) = M - 1) := by
    intro j k₁ k₂ hj₁ hj₂ h
    apply hWAR j k₁ k₂ hj₁ hj₂
    exact ⟨h.1, by simpa [hMsub] using h.2⟩
  have hWAL' : ∀ i₁ i₂ j : Fin N, i₁ < j → i₂ < j →
      ¬((a i₁ j : ℕ) = 0 ∧ (a i₂ j : ℕ) = M - 1) := by
    intro i₁ i₂ j hi₁ hi₂ h
    apply hWAL i₁ i₂ j hi₁ hi₂
    exact ⟨h.1, by simpa [hMsub] using h.2⟩
  have hAnti := bstar_antipodal M N a hNZ hWAR' hWAL' hM j
  let f : ℕ → ℕ := fun t =>
    sendovFlip (bstar M N a j t) (bstar M N a j (t + 1))
  have hPeriod : ∀ t, f (t + M) = f t := by
    intro t
    have ht := hAnti t
    have ht1 := hAnti (t + 1)
    have hidx : t + M + 1 = t + 1 + M := by omega
    dsimp [f]
    rw [hidx, ht, ht1]
    simp [sendovFlip]
  have hBound : ∀ t, f t ≤ 1 := by
    intro t
    dsimp [f, sendovFlip]
    split <;> omega
  have hsum := sendov_periodic_left_charge_sum M f hPeriod hBound
  simpa [M, f, bstarLeftSlotChargeNat, bstarFullTransitionCount,
    sendovFlip] using hsum

private theorem bstar_left_charge_nat_eq_fin {n N : ℕ}
    (hn : 4 ≤ n) (a : Fin N → Fin N → Fin (2 * n - 1))
    (c : Fin (2 * n - 1)) (j : Fin N) :
    bstarLeftSlotChargeNat a j c.val = bstarLeftSlotCharge a c j := by
  have hidx : c.val + (2 * n - 1) - 1 + 1 = c.val + (2 * n - 1) := by omega
  simp [bstarLeftSlotChargeNat, bstarLeftSlotCharge, bstarLeftSlotFlip, hidx]

/-- Antipodality forces the number of transitions in one half-period to be
odd.  This parity fact is independent of the detailed H2 constraints. -/
private theorem bstar_full_transition_count_odd {n N : ℕ}
    (hn : 4 ≤ n) (a : Fin N → Fin N → Fin (2 * n - 1))
    (hNZ : ∀ i j k : Fin N, i < j → j < k →
      (a i j : ℕ) + 2 ≤ a j k ∨ (a j k : ℕ) + 2 ≤ a i j)
    (hWAR : ∀ j k₁ k₂ : Fin N, j < k₁ → j < k₂ →
      ¬((a j k₁ : ℕ) = 0 ∧ (a j k₂ : ℕ) = 2 * n - 2))
    (hWAL : ∀ i₁ i₂ j : Fin N, i₁ < j → i₂ < j →
      ¬((a i₁ j : ℕ) = 0 ∧ (a i₂ j : ℕ) = 2 * n - 2))
    (j : Fin N) : bstarFullTransitionCount a j % 2 = 1 := by
  let M : ℕ := 2 * n - 1
  have hM : 0 < M := by dsimp [M]; omega
  have hMsub : M - 1 = 2 * n - 2 := by dsimp [M]; omega
  have hWAR' : ∀ j k₁ k₂ : Fin N, j < k₁ → j < k₂ →
      ¬((a j k₁ : ℕ) = 0 ∧ (a j k₂ : ℕ) = M - 1) := by
    intro j k₁ k₂ hj₁ hj₂ h
    apply hWAR j k₁ k₂ hj₁ hj₂
    exact ⟨h.1, by simpa [hMsub] using h.2⟩
  have hWAL' : ∀ i₁ i₂ j : Fin N, i₁ < j → i₂ < j →
      ¬((a i₁ j : ℕ) = 0 ∧ (a i₂ j : ℕ) = M - 1) := by
    intro i₁ i₂ j hi₁ hi₂ h
    apply hWAL i₁ i₂ j hi₁ hi₂
    exact ⟨h.1, by simpa [hMsub] using h.2⟩
  have hAnti := bstar_antipodal M N a hNZ hWAR' hWAL' hM j
  have hEnds : bstar M N a j 0 ≠ bstar M N a j M := by
    have h := hAnti 0
    simp only [Nat.zero_add] at h
    rw [h]
    cases bstar M N a j 0 <;> decide
  have hpar := sendov_flip_sum_mod_two (bstar M N a j) M
  rw [if_neg hEnds] at hpar
  simpa [M, bstarFullTransitionCount, sendovFlip] using hpar

/-! ### The exact n=6 three-transition signature capacity

For `n=6`, a positive charge at transition level `3` can only land on a
five-bit sampled signature with two or three changes.  Encode a signature by
its first bit and the subset of its four adjacent positions where it changes.
This is a genuinely finite code space: there are `2 * (choose 4 2 + choose 4 3) = 20`
possible codes.  The per-cut injection below uses the checked uniqueness of
positive charges at a fixed sampled signature.
-/

private def n6SigChanges (s : Fin 5 → Bool) : ℕ :=
  ∑ k ∈ Finset.range 4,
    sendovFlip (s ⟨k % 5, Nat.mod_lt _ (by decide)⟩)
      (s ⟨(k + 1) % 5, Nat.mod_lt _ (by decide)⟩)

private def n6SigTransitions (s : Fin 5 → Bool) : Finset (Fin 4) :=
  Finset.univ.filter (fun k =>
    sendovFlip (s k.castSucc) (s k.succ) = 1)

private def n6SigCode (s : Fin 5 → Bool) : Bool × Finset (Fin 4) :=
  (s 0, n6SigTransitions s)

private theorem n6SigCode_injective : Function.Injective n6SigCode := by
  intro s t hcode
  have hfirst : s 0 = t 0 := congrArg Prod.fst hcode
  have htrans : n6SigTransitions s = n6SigTransitions t := congrArg Prod.snd hcode
  have hstep : ∀ k : Fin 4,
      sendovFlip (s k.castSucc) (s k.succ) =
        sendovFlip (t k.castSucc) (t k.succ) := by
    intro k
    have hm : k ∈ n6SigTransitions s ↔ k ∈ n6SigTransitions t := by
      rw [htrans]
    have hflip : sendovFlip (s k.castSucc) (s k.succ) = 1 ↔
        sendovFlip (t k.castSucc) (t k.succ) = 1 := by
      simpa [n6SigTransitions] using hm
    have hb1 : sendovFlip (s k.castSucc) (s k.succ) ≤ 1 := by
      cases s k.castSucc <;> cases s k.succ <;> simp [sendovFlip]
    have hb2 : sendovFlip (t k.castSucc) (t k.succ) ≤ 1 := by
      cases t k.castSucc <;> cases t k.succ <;> simp [sendovFlip]
    omega
  have hval : ∀ (i : ℕ) (hi : i < 5),
      s ⟨i, hi⟩ = t ⟨i, hi⟩ := by
    intro i hi
    induction i with
    | zero => simpa using hfirst
    | succ i ih =>
      have hi4 : i < 4 := by omega
      have hprev := ih (by omega)
      have htr := hstep ⟨i, hi4⟩
      have hnext : s ⟨i + 1, by omega⟩ = t ⟨i + 1, by omega⟩ := by
        cases hs0 : s ⟨i, by omega⟩ <;> cases ht0 : t ⟨i, by omega⟩ <;>
        cases hs1 : s ⟨i + 1, by omega⟩ <;> cases ht1 : t ⟨i + 1, by omega⟩ <;>
        simp_all [sendovFlip]
      simpa using hnext
  funext k
  exact hval k.val k.isLt

private theorem n6SigTransitions_card_eq_changes (s : Fin 5 → Bool) :
    (n6SigTransitions s).card = n6SigChanges s := by
  classical
  have hcard : (n6SigTransitions s).card =
      ∑ k ∈ (Finset.univ : Finset (Fin 4)),
        if sendovFlip (s k.castSucc) (s k.succ) = 1 then 1 else 0 := by
    calc
      (n6SigTransitions s).card =
          ∑ k ∈ n6SigTransitions s, 1 := by rw [Finset.card_eq_sum_ones]
      _ = ∑ k ∈ (Finset.univ : Finset (Fin 4)) with
            sendovFlip (s k.castSucc) (s k.succ) = 1, 1 := by rfl
      _ = _ := by rw [Finset.sum_filter]
  have hsum : (n6SigTransitions s).card =
      ∑ k ∈ (Finset.univ : Finset (Fin 4)),
        sendovFlip (s k.castSucc) (s k.succ) := by
    rw [hcard]
    apply Finset.sum_congr rfl
    intro k hk
    have hcases : sendovFlip (s k.castSucc) (s k.succ) = 0 ∨
        sendovFlip (s k.castSucc) (s k.succ) = 1 := by
      dsimp [sendovFlip]
      split <;> simp
    rcases hcases with h | h <;> simp [h]
  let f : ℕ → ℕ := fun k =>
    sendovFlip (s ⟨k % 5, Nat.mod_lt _ (by decide)⟩)
      (s ⟨(k + 1) % 5, Nat.mod_lt _ (by decide)⟩)
  have hfin : (∑ k : Fin 4, f k.val) =
      ∑ k : Fin 4, sendovFlip (s k.castSucc) (s k.succ) := by
    apply Finset.sum_congr rfl
    intro k hk
    have hk0 : k.val % 5 = k.val := Nat.mod_eq_of_lt (by omega)
    have hk1 : (k.val + 1) % 5 = k.val + 1 := Nat.mod_eq_of_lt (by omega)
    have hidx0 : (⟨k.val, by omega⟩ : Fin 5) = k.castSucc := Fin.ext rfl
    have hidx1 : (⟨k.val + 1, by omega⟩ : Fin 5) = k.succ := Fin.ext (by simp)
    dsimp [f]
    simpa [hk0, hk1, hidx0, hidx1]
  have hfrange := Fin.sum_univ_eq_sum_range f 4
  calc
    (n6SigTransitions s).card =
        ∑ k : Fin 4, sendovFlip (s k.castSucc) (s k.succ) := by
      simpa using hsum
    _ = ∑ k : Fin 4, f k.val := hfin.symm
    _ = ∑ k ∈ Finset.range 4, f k := hfrange
    _ = n6SigChanges s := by rfl

private theorem n6_sig_three_transition_code_card :
    Fintype.card (Bool × {T : Finset (Fin 4) // T.card = 2 ∨ T.card = 3}) = 20 := by
  classical
  decide +kernel

private theorem n6_sampled_change_count_eq
    {N : ℕ} (a : Fin N → Fin N → Fin 11) (c : Fin 11) (j : Fin N) :
    n6SigChanges (sampledSig (n := 6) a c j) =
      bstarSampledChangeCount (n := 6) a c j := by
  unfold n6SigChanges bstarSampledChangeCount sampledSig
  apply Finset.sum_congr rfl
  intro k hk
  have hk' : k < 4 := Finset.mem_range.mp hk
  have hmod0 : k % 5 = k := Nat.mod_eq_of_lt (by omega)
  have hmod1 : (k + 1) % 5 = k + 1 := Nat.mod_eq_of_lt (by omega)
  have hidx : c.val + 2 + 2 * (k + 1) = c.val + 4 + 2 * k := by omega
  simp [hmod0, hmod1, hidx]

/-- At a fixed cut, at most 20 three-transition vertices can carry a
positive left-slot charge.  The proof maps each such vertex to its actual
sampled transition code and uses the checked uniqueness of positive charges. -/
private theorem n6_three_layer_charge_cut_card_bound {N : ℕ}
    (a : Fin N → Fin N → Fin 11)
    (hNZ : ∀ i j k : Fin N, i < j → j < k →
      (a i j : ℕ) + 2 ≤ a j k ∨ (a j k : ℕ) + 2 ≤ a i j)
    (hWAR : ∀ j k₁ k₂ : Fin N, j < k₁ → j < k₂ →
      ¬((a j k₁ : ℕ) = 0 ∧ (a j k₂ : ℕ) = 10))
    (hWAL : ∀ i₁ i₂ j : Fin N, i₁ < j → i₂ < j →
      ¬((a i₁ j : ℕ) = 0 ∧ (a i₂ j : ℕ) = 10))
    (c : Fin 11) :
    Fintype.card {j : Fin N //
      bstarFullTransitionCount (n := 6) a j = 3 ∧
        bstarLeftSlotCharge (n := 6) a c j = 1} ≤ 20 := by
  classical
  let X : Type := {j : Fin N //
    bstarFullTransitionCount (n := 6) a j = 3 ∧
      bstarLeftSlotCharge (n := 6) a c j = 1}
  let Y : Type := {q : Bool × Finset (Fin 4) // q.2.card = 2 ∨ q.2.card = 3}
  let f : X → Y := fun x => ⟨n6SigCode (sampledSig (n := 6) a c x.1), by
    have hchanges := bstar_positive_left_charge_sampled_changes
      (n := 6) (N := N) a hNZ hWAR hWAL x.1 c x.2.1 x.2.2
    have hsample := n6_sampled_change_count_eq a c x.1
    rw [← hsample] at hchanges
    have hcardchanges := n6SigTransitions_card_eq_changes
      (sampledSig (n := 6) a c x.1)
    change (n6SigTransitions (sampledSig (n := 6) a c x.1)).card = 2 ∨
      (n6SigTransitions (sampledSig (n := 6) a c x.1)).card = 3
    rcases hchanges with hthree | htwo
    · exact Or.inr (by rw [hcardchanges]; exact hthree)
    · exact Or.inl (by rw [hcardchanges]; omega)
  ⟩
  have hf : Function.Injective f := by
    intro x y hxy
    have hcode : n6SigCode (sampledSig (n := 6) a c x.1) =
        n6SigCode (sampledSig (n := 6) a c y.1) := congrArg Subtype.val hxy
    have hsig : sampledSig (n := 6) a c x.1 =
        sampledSig (n := 6) a c y.1 := n6SigCode_injective hcode
    let Pos : Type := {j : Fin N // bstarLeftSlotCharge (n := 6) a c j = 1}
    have hinjective : Function.Injective
        (fun j : Pos => sampledSig (n := 6) a c j.1) :=
      bstar_left_charge_signature_injective
        (n := 6) (N := N) a hNZ hWAR hWAL c 1 (Or.inr rfl)
    have heq : (⟨x.1, x.2.2⟩ : Pos) = ⟨y.1, y.2.2⟩ := hinjective hsig
    have hval : x.1 = y.1 := by
      have hp := congrArg (fun z : Pos => z.1) heq
      change x.1 = y.1 at hp
      exact hp
    exact Subtype.ext hval
  have hY : Fintype.card Y = 20 := by
    dsimp [Y]
    exact n6_sig_three_transition_code_card
  have hcard := Fintype.card_le_of_injective f hf
  calc
    Fintype.card X ≤ Fintype.card Y := hcard
    _ = 20 := hY

private theorem n6_sig_one_transition_code_card :
    Fintype.card (Bool × {T : Finset (Fin 4) // T.card = 0 ∨ T.card = 1}) = 10 := by
  classical
  decide +kernel

private theorem n6_sig_five_transition_code_card :
    Fintype.card (Bool × {T : Finset (Fin 4) // T.card = 4}) = 2 := by
  classical
  decide +kernel

private theorem n6_one_layer_charge_cut_card_bound {N : ℕ}
    (a : Fin N → Fin N → Fin 11)
    (hNZ : ∀ i j k : Fin N, i < j → j < k →
      (a i j : ℕ) + 2 ≤ a j k ∨ (a j k : ℕ) + 2 ≤ a i j)
    (hWAR : ∀ j k₁ k₂ : Fin N, j < k₁ → j < k₂ →
      ¬((a j k₁ : ℕ) = 0 ∧ (a j k₂ : ℕ) = 10))
    (hWAL : ∀ i₁ i₂ j : Fin N, i₁ < j → i₂ < j →
      ¬((a i₁ j : ℕ) = 0 ∧ (a i₂ j : ℕ) = 10))
    (c : Fin 11) :
    Fintype.card {j : Fin N //
      bstarFullTransitionCount (n := 6) a j = 1 ∧
        bstarLeftSlotCharge (n := 6) a c j = 1} ≤ 10 := by
  classical
  let X : Type := {j : Fin N //
    bstarFullTransitionCount (n := 6) a j = 1 ∧
      bstarLeftSlotCharge (n := 6) a c j = 1}
  let Y : Type := {q : Bool × Finset (Fin 4) // q.2.card = 0 ∨ q.2.card = 1}
  let f : X → Y := fun x => ⟨n6SigCode (sampledSig (n := 6) a c x.1), by
    have hchanges := bstar_positive_left_charge_sampled_changes
      (n := 6) (N := N) a hNZ hWAR hWAL x.1 c x.2.1 x.2.2
    have hsample := n6_sampled_change_count_eq a c x.1
    rw [← hsample] at hchanges
    have hcardchanges := n6SigTransitions_card_eq_changes
      (sampledSig (n := 6) a c x.1)
    change (n6SigTransitions (sampledSig (n := 6) a c x.1)).card = 0 ∨
      (n6SigTransitions (sampledSig (n := 6) a c x.1)).card = 1
    rcases hchanges with hone | hzero
    · exact Or.inr (by rw [hcardchanges]; exact hone)
    · exact Or.inl (by rw [hcardchanges]; omega)
  ⟩
  have hf : Function.Injective f := by
    intro x y hxy
    have hcode : n6SigCode (sampledSig (n := 6) a c x.1) =
        n6SigCode (sampledSig (n := 6) a c y.1) := congrArg Subtype.val hxy
    have hsig : sampledSig (n := 6) a c x.1 =
        sampledSig (n := 6) a c y.1 := n6SigCode_injective hcode
    let Pos : Type := {j : Fin N // bstarLeftSlotCharge (n := 6) a c j = 1}
    have hinjective : Function.Injective
        (fun j : Pos => sampledSig (n := 6) a c j.1) :=
      bstar_left_charge_signature_injective
        (n := 6) (N := N) a hNZ hWAR hWAL c 1 (Or.inr rfl)
    have heq : (⟨x.1, x.2.2⟩ : Pos) = ⟨y.1, y.2.2⟩ := hinjective hsig
    have hval : x.1 = y.1 := by
      have hp := congrArg (fun z : Pos => z.1) heq
      change x.1 = y.1 at hp
      exact hp
    exact Subtype.ext hval
  have hY : Fintype.card Y = 10 := by
    dsimp [Y]
    exact n6_sig_one_transition_code_card
  have hcard := Fintype.card_le_of_injective f hf
  calc
    Fintype.card X ≤ Fintype.card Y := hcard
    _ = 10 := hY

private theorem n6_five_layer_charge_cut_card_bound {N : ℕ}
    (a : Fin N → Fin N → Fin 11)
    (hNZ : ∀ i j k : Fin N, i < j → j < k →
      (a i j : ℕ) + 2 ≤ a j k ∨ (a j k : ℕ) + 2 ≤ a i j)
    (hWAR : ∀ j k₁ k₂ : Fin N, j < k₁ → j < k₂ →
      ¬((a j k₁ : ℕ) = 0 ∧ (a j k₂ : ℕ) = 10))
    (hWAL : ∀ i₁ i₂ j : Fin N, i₁ < j → i₂ < j →
      ¬((a i₁ j : ℕ) = 0 ∧ (a i₂ j : ℕ) = 10))
    (c : Fin 11) :
    Fintype.card {j : Fin N //
      bstarFullTransitionCount (n := 6) a j = 5 ∧
        bstarLeftSlotCharge (n := 6) a c j = 1} ≤ 2 := by
  classical
  let X : Type := {j : Fin N //
    bstarFullTransitionCount (n := 6) a j = 5 ∧
      bstarLeftSlotCharge (n := 6) a c j = 1}
  let Y : Type := {q : Bool × Finset (Fin 4) // q.2.card = 4}
  let f : X → Y := fun x => ⟨n6SigCode (sampledSig (n := 6) a c x.1), by
    have hchanges := bstar_positive_left_charge_sampled_changes
      (n := 6) (N := N) a hNZ hWAR hWAL x.1 c x.2.1 x.2.2
    have hsample := n6_sampled_change_count_eq a c x.1
    rw [← hsample] at hchanges
    have hcardchanges := n6SigTransitions_card_eq_changes
      (sampledSig (n := 6) a c x.1)
    have hmax : (n6SigTransitions (sampledSig (n := 6) a c x.1)).card ≤ 4 := by
      calc
        _ ≤ (Finset.univ : Finset (Fin 4)).card := Finset.card_le_univ _
        _ = 4 := by simp
    change (n6SigTransitions (sampledSig (n := 6) a c x.1)).card = 4
    rcases hchanges with hfive | hfour
    · have hc5 : (n6SigTransitions (sampledSig (n := 6) a c x.1)).card = 5 :=
        hcardchanges.trans hfive
      omega
    · rw [hcardchanges]
      omega
  ⟩
  have hf : Function.Injective f := by
    intro x y hxy
    have hcode : n6SigCode (sampledSig (n := 6) a c x.1) =
        n6SigCode (sampledSig (n := 6) a c y.1) := congrArg Subtype.val hxy
    have hsig : sampledSig (n := 6) a c x.1 =
        sampledSig (n := 6) a c y.1 := n6SigCode_injective hcode
    let Pos : Type := {j : Fin N // bstarLeftSlotCharge (n := 6) a c j = 1}
    have hinjective : Function.Injective
        (fun j : Pos => sampledSig (n := 6) a c j.1) :=
      bstar_left_charge_signature_injective
        (n := 6) (N := N) a hNZ hWAR hWAL c 1 (Or.inr rfl)
    have heq : (⟨x.1, x.2.2⟩ : Pos) = ⟨y.1, y.2.2⟩ := hinjective hsig
    have hval : x.1 = y.1 := by
      have hp := congrArg (fun z : Pos => z.1) heq
      change x.1 = y.1 at hp
      exact hp
    exact Subtype.ext hval
  have hY : Fintype.card Y = 2 := by
    dsimp [Y]
    exact n6_sig_five_transition_code_card
  have hcard := Fintype.card_le_of_injective f hf
  calc
    Fintype.card X ≤ Fintype.card Y := hcard
    _ = 2 := hY
private lemma sum_card_filter_swap {α β : Type*} [DecidableEq α] [DecidableEq β]
    (s : Finset α) (t : Finset β) (P : α → β → Prop) [DecidableRel P] :
    (∑ a ∈ s, (t.filter fun b => P a b).card) =
      ∑ b ∈ t, (s.filter fun a => P a b).card := by
  classical
  calc
    (∑ a ∈ s, (t.filter fun b => P a b).card) =
        ∑ a ∈ s, ∑ b ∈ t, if P a b then 1 else 0 := by
      apply Finset.sum_congr rfl
      intro a ha
      rw [Finset.card_eq_sum_ones]
      simp only [Finset.sum_filter]
    _ = ∑ b ∈ t, ∑ a ∈ s, if P a b then 1 else 0 := by
      rw [Finset.sum_comm]
    _ = ∑ b ∈ t, (s.filter fun a => P a b).card := by
      apply Finset.sum_congr rfl
      intro b hb
      rw [Finset.card_eq_sum_ones]
      simp only [Finset.sum_filter]

private theorem n6_vertex_left_charge_count {N : ℕ}
    (a : Fin N → Fin N → Fin 11)
    (hNZ : ∀ i j k : Fin N, i < j → j < k →
      (a i j : ℕ) + 2 ≤ a j k ∨ (a j k : ℕ) + 2 ≤ a i j)
    (hWAR : ∀ j k₁ k₂ : Fin N, j < k₁ → j < k₂ →
      ¬((a j k₁ : ℕ) = 0 ∧ (a j k₂ : ℕ) = 10))
    (hWAL : ∀ i₁ i₂ j : Fin N, i₁ < j → i₂ < j →
      ¬((a i₁ j : ℕ) = 0 ∧ (a i₂ j : ℕ) = 10))
    (h : ℕ) (j : Fin N)
    (hlevel : bstarFullTransitionCount (n := 6) a j = h) :
    ((Finset.univ : Finset (Fin 11)).filter fun c =>
      bstarLeftSlotCharge (n := 6) a c j = 1).card = 11 - h := by
  classical
  have hchargeBit (c : Fin 11) :
      bstarLeftSlotCharge (n := 6) a c j = 0 ∨
        bstarLeftSlotCharge (n := 6) a c j = 1 := by
    dsimp [bstarLeftSlotCharge, bstarLeftSlotFlip]
    cases hp : bstar 11 N a j (c.val + 10) <;>
      cases hq : bstar 11 N a j (c.val + 11)
    · simp [sendovFlip, hp, hq]
    · simp [sendovFlip, hp, hq]
    · simp [sendovFlip, hp, hq]
    · simp [sendovFlip, hp, hq]
  have hcardSum :
      ((Finset.univ : Finset (Fin 11)).filter fun c =>
        bstarLeftSlotCharge (n := 6) a c j = 1).card =
          ∑ c : Fin 11, bstarLeftSlotCharge (n := 6) a c j := by
    calc
      _ = ∑ c ∈ (Finset.univ : Finset (Fin 11)),
          if bstarLeftSlotCharge (n := 6) a c j = 1 then 1 else 0 := by
        rw [Finset.card_eq_sum_ones]
        simp only [Finset.sum_filter]
      _ = ∑ c : Fin 11, bstarLeftSlotCharge (n := 6) a c j := by
        apply Finset.sum_congr rfl
        intro c hc
        rcases hchargeBit c with hzero | hone
        · simp [hzero]
        · simp [hone]
  have hnatSum :
      (∑ c : Fin 11, bstarLeftSlotCharge (n := 6) a c j) =
        ∑ c ∈ Finset.range 11, bstarLeftSlotChargeNat (n := 6) a j c := by
    calc
      _ = ∑ c : Fin 11, bstarLeftSlotChargeNat (n := 6) a j c.val := by
        apply Finset.sum_congr rfl
        intro c hc
        exact (bstar_left_charge_nat_eq_fin (n := 6) (N := N)
          (by omega) a c j).symm
      _ = ∑ c ∈ Finset.range 11, bstarLeftSlotChargeNat (n := 6) a j c :=
        Fin.sum_univ_eq_sum_range _ 11
  have htotal := bstar_left_charge_total (n := 6) (N := N)
    (by omega) a hNZ hWAR hWAL j
  have htotal' :
      (∑ c ∈ Finset.range 11, bstarLeftSlotChargeNat (n := 6) a j c) + h = 11 := by
    simpa [hlevel] using htotal
  rw [hcardSum, hnatSum]
  omega

private theorem n6_layer_charge_count_bound {N : ℕ}
    (a : Fin N → Fin N → Fin 11)
    (hNZ : ∀ i j k : Fin N, i < j → j < k →
      (a i j : ℕ) + 2 ≤ a j k ∨ (a j k : ℕ) + 2 ≤ a i j)
    (hWAR : ∀ j k₁ k₂ : Fin N, j < k₁ → j < k₂ →
      ¬((a j k₁ : ℕ) = 0 ∧ (a j k₂ : ℕ) = 10))
    (hWAL : ∀ i₁ i₂ j : Fin N, i₁ < j → i₂ < j →
      ¬((a i₁ j : ℕ) = 0 ∧ (a i₂ j : ℕ) = 10))
    (h cap : ℕ)
    (hcap : ∀ c : Fin 11,
      Fintype.card {j : Fin N //
        bstarFullTransitionCount (n := 6) a j = h ∧
          bstarLeftSlotCharge (n := 6) a c j = 1} ≤ cap) :
    (11 - h) *
      (Finset.univ.filter fun j : Fin N =>
        bstarFullTransitionCount (n := 6) a j = h).card ≤ 11 * cap := by
  classical
  let V : Finset (Fin N) := Finset.univ.filter fun j =>
    bstarFullTransitionCount (n := 6) a j = h
  let Q (c : Fin 11) : Finset (Fin N) :=
    V.filter fun j => bstarLeftSlotCharge (n := 6) a c j = 1
  have hQ (c : Fin 11) : (Q c).card ≤ cap := by
    classical
    let s := V.filter fun j => bstarLeftSlotCharge (n := 6) a c j = 1
    let e : {j : Fin N //
        bstarFullTransitionCount (n := 6) a j = h ∧
          bstarLeftSlotCharge (n := 6) a c j = 1} ≃ s := {
      toFun := fun j => ⟨j.1, Finset.mem_filter.mpr
        ⟨by simpa [V] using j.2.1, j.2.2⟩⟩
      invFun := fun j => ⟨j.1, by
        rcases Finset.mem_filter.mp j.2 with ⟨hv, hcharge⟩
        exact ⟨by simpa [V] using hv, hcharge⟩⟩
      left_inv := by intro j; rfl
      right_inv := by intro j; cases j; rfl
    }
    have hcard :
        Fintype.card {j : Fin N //
          bstarFullTransitionCount (n := 6) a j = h ∧
            bstarLeftSlotCharge (n := 6) a c j = 1} = (Q c).card := by
      calc
        _ = Fintype.card s := Fintype.card_congr e
        _ = s.card := Fintype.card_coe s
        _ = (Q c).card := by rfl
    have hh := hcap c
    rw [hcard] at hh
    exact hh
  have hupper :
      (∑ c ∈ (Finset.univ : Finset (Fin 11)), (Q c).card) ≤ 11 * cap := by
    calc
      (∑ c ∈ (Finset.univ : Finset (Fin 11)), (Q c).card) ≤
          ∑ _c ∈ (Finset.univ : Finset (Fin 11)), cap := by
        apply Finset.sum_le_sum
        intro c hc
        exact hQ c
      _ = 11 * cap := by simp
  have hswap :
      (∑ c ∈ (Finset.univ : Finset (Fin 11)), (Q c).card) =
        ∑ j ∈ V,
          ((Finset.univ : Finset (Fin 11)).filter fun c =>
            bstarLeftSlotCharge (n := 6) a c j = 1).card := by
    simpa [Q] using
      (sum_card_filter_swap (Finset.univ : Finset (Fin 11)) V
        (fun c j => bstarLeftSlotCharge (n := 6) a c j = 1))
  have hinner (j : Fin N) (hj : j ∈ V) :
      ((Finset.univ : Finset (Fin 11)).filter fun c =>
        bstarLeftSlotCharge (n := 6) a c j = 1).card = 11 - h :=
    n6_vertex_left_charge_count a hNZ hWAR hWAL h j
      (by simpa [V] using (Finset.mem_filter.mp hj).2)
  have hsum :
      (∑ c ∈ (Finset.univ : Finset (Fin 11)), (Q c).card) =
        V.card * (11 - h) := by
    rw [hswap]
    calc
      _ = ∑ j ∈ V, (11 - h) := by
        apply Finset.sum_congr rfl
        intro j hj
        exact hinner j hj
      _ = V.card * (11 - h) := by simp
  have hmain : V.card * (11 - h) ≤ 11 * cap := by
    rw [← hsum]
    exact hupper
  simpa [V, Nat.mul_comm] using hmain

/-- The charge method narrows the n=6 case to N≤40 or the unique possible
boundary profile (N₁,N₃,N₅)=(11,27,3) at N=41.  Ruling out that profile is
still necessary for the exact n=6 H2 bound. -/
theorem n6_h2_reduces_to_41_profile {N : ℕ}
    (a : Fin N → Fin N → Fin 11)
    (hTB : ∀ i j k : Fin N, i < j → j < k →
      (a i j ≤ a i k ∧ a i k ≤ a j k) ∨
        (a j k ≤ a i k ∧ a i k ≤ a i j))
    (hNZ : ∀ i j k : Fin N, i < j → j < k →
      (a i j : ℕ) + 2 ≤ a j k ∨ (a j k : ℕ) + 2 ≤ a i j)
    (hWAR : ∀ j k₁ k₂ : Fin N, j < k₁ → j < k₂ →
      ¬((a j k₁ : ℕ) = 0 ∧ (a j k₂ : ℕ) = 10))
    (hWAL : ∀ i₁ i₂ j : Fin N, i₁ < j → i₂ < j →
      ¬((a i₁ j : ℕ) = 0 ∧ (a i₂ j : ℕ) = 10)) :
    N ≤ 40 ∨ (N = 41 ∧
      (Finset.univ.filter fun j : Fin N =>
        bstarFullTransitionCount (n := 6) a j = 1).card = 11 ∧
      (Finset.univ.filter fun j : Fin N =>
        bstarFullTransitionCount (n := 6) a j = 3).card = 27 ∧
      (Finset.univ.filter fun j : Fin N =>
        bstarFullTransitionCount (n := 6) a j = 5).card = 3) := by
  classical
  let V1 := Finset.univ.filter fun j : Fin N =>
    bstarFullTransitionCount (n := 6) a j = 1
  let V3 := Finset.univ.filter fun j : Fin N =>
    bstarFullTransitionCount (n := 6) a j = 3
  let V5 := Finset.univ.filter fun j : Fin N =>
    bstarFullTransitionCount (n := 6) a j = 5
  have hcap1 : ∀ c : Fin 11,
      Fintype.card {j : Fin N //
        bstarFullTransitionCount (n := 6) a j = 1 ∧
          bstarLeftSlotCharge (n := 6) a c j = 1} ≤ 10 :=
    fun c => n6_one_layer_charge_cut_card_bound a hNZ hWAR hWAL c
  have hcap3 : ∀ c : Fin 11,
      Fintype.card {j : Fin N //
        bstarFullTransitionCount (n := 6) a j = 3 ∧
          bstarLeftSlotCharge (n := 6) a c j = 1} ≤ 20 :=
    fun c => n6_three_layer_charge_cut_card_bound a hNZ hWAR hWAL c
  have hcap5 : ∀ c : Fin 11,
      Fintype.card {j : Fin N //
        bstarFullTransitionCount (n := 6) a j = 5 ∧
          bstarLeftSlotCharge (n := 6) a c j = 1} ≤ 2 :=
    fun c => n6_five_layer_charge_cut_card_bound a hNZ hWAR hWAL c
  have hN1charge := n6_layer_charge_count_bound a hNZ hWAR hWAL 1 10 hcap1
  have hN3charge := n6_layer_charge_count_bound a hNZ hWAR hWAL 3 20 hcap3
  have hN5charge := n6_layer_charge_count_bound a hNZ hWAR hWAL 5 2 hcap5
  have hN1 : V1.card ≤ 11 := by
    have hh : (11 - 1) * V1.card ≤ 11 * 10 := by simpa [V1] using hN1charge
    omega
  have hN3 : V3.card ≤ 27 := by
    have hh : (11 - 3) * V3.card ≤ 11 * 20 := by simpa [V3] using hN3charge
    omega
  have hN5 : V5.card ≤ 3 := by
    have hh : (11 - 5) * V5.card ≤ 11 * 2 := by simpa [V5] using hN5charge
    omega
  have hlevels : ∀ j : Fin N, j ∈ V1 ∪ (V3 ∪ V5) := by
    intro j
    have hbound := bstar_full_transition_count_bound
      (n := 6) (N := N) (by omega) a hNZ hWAR hWAL j
    have hodd := bstar_full_transition_count_odd
      (n := 6) (N := N) (by omega) a hNZ hWAR hWAL j
    have hcases : bstarFullTransitionCount (n := 6) a j = 1 ∨
        bstarFullTransitionCount (n := 6) a j = 3 ∨
        bstarFullTransitionCount (n := 6) a j = 5 := by omega
    simpa [V1, V3, V5] using hcases
  have hNsum : N ≤ V1.card + V3.card + V5.card := by
    have hcover : (Finset.univ : Finset (Fin N)) ⊆ V1 ∪ (V3 ∪ V5) := by
      intro j hj
      exact hlevels j
    calc
      N = (Finset.univ : Finset (Fin N)).card := by simp
      _ ≤ (V1 ∪ (V3 ∪ V5)).card := Finset.card_le_card hcover
      _ ≤ V1.card + V3.card + V5.card := by
        calc
          _ ≤ V1.card + (V3 ∪ V5).card := Finset.card_union_le _ _
          _ ≤ V1.card + (V3.card + V5.card) :=
            Nat.add_le_add_left (Finset.card_union_le _ _) _
          _ = V1.card + V3.card + V5.card := by omega
  have hsumBound : V1.card + V3.card + V5.card ≤ 41 := by omega
  by_cases hN : N ≤ 40
  · exact Or.inl hN
  · have hN41 : N = 41 := by omega
    have hprof1 : V1.card = 11 := by omega
    have hprof3 : V3.card = 27 := by omega
    have hprof5 : V5.card = 3 := by omega
    right
    refine ⟨hN41, ?_, ?_, ?_⟩
    · simpa [V1] using hprof1
    · simpa [V3] using hprof3
    · simpa [V5] using hprof5

/-! ### TB fan closure at an extreme label

At a label-zero edge `x--y`, triangle betweenness forces one of the two
spokes through an intermediate vertex to have label zero.  The actual
`bstar_left`/`bstar_right` endpoint rules then force the intermediate word's
first two bits to be `00` or `11`.  This is the local fan step needed before
using the event pattern at a general threshold cut.
-/

/-! ### Fan closure at an arbitrary threshold cut

If an edge of label `c` is bracketed by a vertex in the strict total
order `Before a c`, then triangle betweenness forces one of the two
incident edges to have that same label.  The endpoint rules for `bstar`
then force the bracketed vertex to have equal bits at `c` and `c+1`.
This is the cut-invariant form of `fan_closure_at_zero`; it does not claim
that every vertex between the endpoints is an endpoint of a `c`-edge.
-/

/-! ### Quantitative forced-fan bound

Every vertex strictly between the endpoints of a label-`c` edge in the
threshold order must be a label-`c` neighbor of at least one endpoint.
Counting those distinct intermediate vertices together with the two
endpoints gives a lower bound on the sum of the endpoint degrees in the
label-`c` graph.
-/

/-! ### Shared-edge obstruction for a four-word n=6 profile

These four antipodal words have endpoint-event domains that force two
opposing pairs of spoke labels. Triangle betweenness then traps the shared
edge between incompatible bounds. The words occur in some relaxed
maximum-clique families, so this is a local obstruction, not yet a proof
that all extremal relaxed families are impossible.
-/

private def n6QuartetWordEvent (p q : Fin 22 → Bool) (c : Fin 11) : Prop :=
  p ⟨c.val, by omega⟩ = true ∧ p ⟨c.val + 1, by omega⟩ = true ∧
  q ⟨c.val, by omega⟩ = false ∧ q ⟨c.val + 1, by omega⟩ = false

private theorem n6_bstar_event_iff_word_event {N : ℕ}
    (a : Fin N → Fin N → Fin 11) {i j : Fin N}
    (p q : Fin 22 → Bool)
    (hp : ∀ t : Fin 22, bstar 11 N a i t.val = p t)
    (hq : ∀ t : Fin 22, bstar 11 N a j t.val = q t)
    (c : Fin 11) :
    bstarEvent a i j c ↔ n6QuartetWordEvent p q c := by
  have hp0 := hp ⟨c.val, by omega⟩
  have hp1 := hp ⟨c.val + 1, by omega⟩
  have hq0 := hq ⟨c.val, by omega⟩
  have hq1 := hq ⟨c.val + 1, by omega⟩
  simpa [bstarEvent, n6QuartetWordEvent, hp0, hp1, hq0, hq1]

end SendovH3Local.Parent

namespace SendovH3Local.Parent

/-! ### Cross-layer vacancy count in the critical `n=6` profile

The 27 three-transition vertices contribute 8 positive one-sided charges
each, hence 216 occupied `(cut, sampled-code)` slots.  At each of 11 cuts
there are only 20 possible codes with two or three changes, for 220 slots
total.  A five-transition vertex has four three-change slots, all of charge
zero.  Since the charge-specific signature maps are injective, at most four
of the 12 low slots from three five-transition vertices can miss the
three-transition layer.  This forces at least eight cross-layer matches.
This is a counting consequence, not yet an order contradiction.
-/

private def n6H3PositiveIncidence {N : ℕ}
    (a : Fin N → Fin N → Fin 11) : Type :=
  Σ j : (Finset.univ.filter fun j : Fin N =>
      bstarFullTransitionCount (n := 6) a j = 3),
    {c : Fin 11 // bstarLeftSlotCharge (n := 6) a c j.1 = 1}

private def n6H5LowIncidence {N : ℕ}
    (a : Fin N → Fin N → Fin 11) : Type :=
  Σ j : (Finset.univ.filter fun j : Fin N =>
      bstarFullTransitionCount (n := 6) a j = 5),
    {c : Fin 11 // n6SigChanges (sampledSig (n := 6) a c j.1) = 3 ∧
      bstarLeftSlotCharge (n := 6) a c j.1 = 0}

private noncomputable instance n6H3PositiveIncidenceFintype {N : ℕ}
    (a : Fin N → Fin N → Fin 11) : Fintype (n6H3PositiveIncidence a) := by
  classical
  dsimp [n6H3PositiveIncidence]
  infer_instance

private noncomputable instance n6H5LowIncidenceFintype {N : ℕ}
    (a : Fin N → Fin N → Fin 11) : Fintype (n6H5LowIncidence a) := by
  classical
  dsimp [n6H5LowIncidence]
  infer_instance

/-! ### A matched pair determines its cut

The preceding cardinality counts `(h=5 vertex, cut)` incidences.  In the
actual H2 labeling, a fixed pair of distinct vertices cannot match at two
different cuts: the sampled-signature theorem identifies the edge label
with the cut.  This is stronger than merely pairing a collision at `c` with
its antipodal copy at `c + 11`, which is outside the canonical `Fin 11` cut
range.
-/

/-! ### Labels forced on the saturated one-transition anchor cycle

For cyclic 11-one-block words, moving the block start forward by two
positions preserves the five samples beginning two positions after the
corresponding edge label.  Thus two actual vertices with these consecutive
block words have equal sampled signatures, and `sampled_signature_forces_label`
recovers the label of their edge. -/

private theorem n6_one_block_ext : ∀ u v : Fin 22,
    (∀ t : Fin 22, n6OneBlock u t = n6OneBlock v t) → u = v := by
  intro u v h
  have hu : n6OneBlock u u = true := by
    simp [n6OneBlock]
  have hv : n6OneBlock v v = true := by
    simp [n6OneBlock]
  have hvu : n6OneBlock v u = true := by
    calc
      n6OneBlock v u = n6OneBlock u u := (h u).symm
      _ = true := hu
  have huv : n6OneBlock u v = true := by
    calc
      n6OneBlock u v = n6OneBlock v v := h v
      _ = true := hv
  have h1 : (u.val + 22 - v.val) % 22 < 11 := by
    exact of_decide_eq_true hvu
  have h2 : (v.val + 22 - u.val) % 22 < 11 := by
    exact of_decide_eq_true huv
  apply Fin.ext
  omega

private theorem n6_one_block_start_eq_of_bin_parity {u v : Fin 22}
    (hbin : u.val / 2 = v.val / 2)
    (hpar : u.val % 2 = v.val % 2) : u = v := by
  apply Fin.ext
  omega

private theorem n6_parity_bool_injective {x y : ℕ} (hx : x < 2) (hy : y < 2)
    (h : (if x = 1 then true else false) = (if y = 1 then true else false)) :
    x = y := by
  by_cases h1 : x = 1 <;> by_cases h2 : y = 1
  · omega
  · simp [h1, h2] at h
  · simp [h1, h2] at h
  · omega

end SendovH3Local.Parent

namespace SendovH3Local.Parent

/-! ### A seven-word obstruction in the n=6 critical profile

These seven words occur in one computed relaxed profile. The theorem below
checks that they cannot all be realized by actual `bstar` words of a labeling
satisfying TB, NZ, WAR, and WAL. It is a local exclusion only: no theorem yet
forces an arbitrary 41-vertex labeling to contain this particular pattern.
-/

/-! ### Two-chain order on the saturated one-transition anchors

The one-transition words are cyclic blocks of eleven ones.  For either
parity of their starts, the forced endpoint events orient the eleven
successor comparisons into two chains with common endpoints.  The odd
parity case is not obtained by blindly shifting the even case across the
cut: its second chain ends at start 11, and the edge from starts 13 and 11
is oriented toward 11 because its event is at cut 0.
-/

private def n6ParityBlockStart (p : Fin 2) (i : Fin 11) : Fin 22 :=
  ⟨(2 * i.val + p.val) % 22, Nat.mod_lt _ (by decide)⟩

private def n6AnchorNextIndex (i : Fin 11) : Fin 11 :=
  ⟨(i.val + 1) % 11, Nat.mod_lt _ (by decide)⟩

private theorem n6_anchor_forward_word_event_facts :
    ∀ p : Fin 2, ∀ i : Fin 11, (hi : i.val < 6 - p.val) →
      n6QuartetWordEvent
          (n6OneBlock (n6ParityBlockStart p i))
          (n6OneBlock (n6ParityBlockStart p (n6AnchorNextIndex i)))
          ⟨(2 * i.val + p.val) % 11, Nat.mod_lt _ (by decide)⟩ ∧
        (∀ c : Fin 11, ¬ n6QuartetWordEvent
          (n6OneBlock (n6ParityBlockStart p (n6AnchorNextIndex i)))
          (n6OneBlock (n6ParityBlockStart p i)) c) := by
  intro p i hi
  fin_cases p <;> fin_cases i <;>
    simp_all [n6QuartetWordEvent, n6OneBlock, n6ParityBlockStart,
      n6AnchorNextIndex]
  all_goals intro c
  all_goals fin_cases c <;>
    norm_num [n6QuartetWordEvent, n6OneBlock, n6ParityBlockStart,
      n6AnchorNextIndex]

private theorem n6_anchor_backward_word_event_facts :
    ∀ p : Fin 2, ∀ i : Fin 11, (hlo : 6 - p.val ≤ i.val) →
      (hhi : i.val < 10) →
      n6QuartetWordEvent
          (n6OneBlock (n6ParityBlockStart p (n6AnchorNextIndex i)))
          (n6OneBlock (n6ParityBlockStart p i))
          ⟨(2 * i.val + p.val - 11) % 11, Nat.mod_lt _ (by decide)⟩ ∧
        (∀ c : Fin 11, ¬ n6QuartetWordEvent
          (n6OneBlock (n6ParityBlockStart p i))
          (n6OneBlock (n6ParityBlockStart p (n6AnchorNextIndex i))) c) := by
  intro p i hlo hhi
  fin_cases p <;> fin_cases i <;>
    simp_all [n6QuartetWordEvent, n6OneBlock, n6ParityBlockStart,
      n6AnchorNextIndex]
  all_goals intro c
  all_goals fin_cases c <;>
    norm_num [n6QuartetWordEvent, n6OneBlock, n6ParityBlockStart,
      n6AnchorNextIndex]

private theorem n6_anchor_base_word_event_facts :
    ∀ p : Fin 2,
    n6QuartetWordEvent
        (n6OneBlock (n6ParityBlockStart p 0))
        (n6OneBlock (n6ParityBlockStart p 10))
        ⟨(9 + p.val) % 11, Nat.mod_lt _ (by decide)⟩ ∧
      (∀ c : Fin 11, ¬ n6QuartetWordEvent
        (n6OneBlock (n6ParityBlockStart p 10))
        (n6OneBlock (n6ParityBlockStart p 0)) c) := by
  intro p
  fin_cases p <;> simp_all [n6QuartetWordEvent, n6OneBlock,
    n6ParityBlockStart]
  all_goals intro c
  all_goals fin_cases c <;>
    norm_num [n6QuartetWordEvent, n6OneBlock, n6ParityBlockStart]

private theorem n6_anchor_order_of_word_event {N : ℕ}
    (a : Fin N → Fin N → Fin 11)
    (hNZ : ∀ i j k : Fin N, i < j → j < k →
      (a i j : ℕ) + 2 ≤ a j k ∨ (a j k : ℕ) + 2 ≤ a i j)
    (hWAR : ∀ j k₁ k₂ : Fin N, j < k₁ → j < k₂ →
      ¬((a j k₁ : ℕ) = 0 ∧ (a j k₂ : ℕ) = 10))
    (hWAL : ∀ i₁ i₂ j : Fin N, i₁ < j → i₂ < j →
      ¬((a i₁ j : ℕ) = 0 ∧ (a i₂ j : ℕ) = 10))
    {x y : Fin N} {u v : Fin 22}
    (hx : ∀ t : Fin 22, bstar 11 N a x t.val = n6OneBlock u t)
    (hy : ∀ t : Fin 22, bstar 11 N a y t.val = n6OneBlock v t)
    {c : Fin 11}
    (he : n6QuartetWordEvent (n6OneBlock u) (n6OneBlock v) c)
    (hrev : ∀ d : Fin 11,
      ¬ n6QuartetWordEvent (n6OneBlock v) (n6OneBlock u) d) : x < y := by
  apply bstar_only_forward_respects_order a hNZ hWAR hWAL (by omega)
  refine ⟨⟨c, ?_⟩, ?_⟩
  · exact (n6_bstar_event_iff_word_event a (n6OneBlock u) (n6OneBlock v)
      hx hy c).2 he
  · intro d hd
    exact hrev d ((n6_bstar_event_iff_word_event a
      (n6OneBlock v) (n6OneBlock u) hy hx d).1 hd)

/-- If eleven actual vertices realize all one-transition block words of a
fixed start parity, their vertex order is constrained to two increasing
chains with common minimum and maximum.  The long first chain ends at index
`6 - p`; the other rises from index 0 to index 10 and then descends to that
same endpoint.  This is a structural order restriction, not yet a global
bound on the number of non-anchor vertices. -/
private theorem n6_actual_anchors_two_chains {N : ℕ}
    (a : Fin N → Fin N → Fin 11)
    (hNZ : ∀ i j k : Fin N, i < j → j < k →
      (a i j : ℕ) + 2 ≤ a j k ∨ (a j k : ℕ) + 2 ≤ a i j)
    (hWAR : ∀ j k₁ k₂ : Fin N, j < k₁ → j < k₂ →
      ¬((a j k₁ : ℕ) = 0 ∧ (a j k₂ : ℕ) = 10))
    (hWAL : ∀ i₁ i₂ j : Fin N, i₁ < j → i₂ < j →
      ¬((a i₁ j : ℕ) = 0 ∧ (a i₂ j : ℕ) = 10))
    (p : Fin 2) (v : Fin 11 → Fin N)
    (hword : ∀ i : Fin 11, ∀ t : Fin 22,
      bstar 11 N a (v i) t.val =
        n6OneBlock (n6ParityBlockStart p i) t) :
    (∀ i : Fin 11, i.val < 6 - p.val →
      v i < v (n6AnchorNextIndex i)) ∧
    v 0 < v 10 ∧
    (∀ i : Fin 11, 6 - p.val ≤ i.val → i.val < 10 →
      v (n6AnchorNextIndex i) < v i) := by
  refine ⟨?_, ?_, ?_⟩
  · intro i hi
    obtain ⟨he, hrev⟩ := n6_anchor_forward_word_event_facts p i hi
    exact n6_anchor_order_of_word_event a hNZ hWAR hWAL
      (hword i) (hword (n6AnchorNextIndex i)) he hrev
  · obtain ⟨he, hrev⟩ := n6_anchor_base_word_event_facts p
    exact n6_anchor_order_of_word_event a hNZ hWAR hWAL
      (hword 0) (hword 10) he hrev
  · intro i hi₀ hi₁
    obtain ⟨he, hrev⟩ := n6_anchor_backward_word_event_facts p i hi₀ hi₁
    exact n6_anchor_order_of_word_event a hNZ hWAR hWAL
      (hword (n6AnchorNextIndex i)) (hword i) he hrev

/-- The last anchor index is the common top endpoint of the two chains. -/
private def n6AnchorLastIndex (p : Fin 2) : Fin 11 :=
  ⟨6 - p.val, by have hp := p.isLt; omega⟩

/-- The first anchor word has no `00` event in the endpoint-label window. -/
private theorem n6_anchor_min_no_00_pair (p : Fin 2) (c : Fin 11) :
    ¬ (n6OneBlock (n6ParityBlockStart p 0)
          ⟨c.val, by omega⟩ = false ∧
        n6OneBlock (n6ParityBlockStart p 0)
          ⟨c.val + 1, by omega⟩ = false) := by
  fin_cases p <;> fin_cases c <;>
    norm_num [n6OneBlock, n6ParityBlockStart]

/-- The last anchor word has no `11` event in the endpoint-label window. -/
private theorem n6_anchor_max_no_11_pair (p : Fin 2) (c : Fin 11) :
    ¬ (n6OneBlock (n6ParityBlockStart p (n6AnchorLastIndex p))
          ⟨c.val, by omega⟩ = true ∧
        n6OneBlock (n6ParityBlockStart p (n6AnchorLastIndex p))
          ⟨c.val + 1, by omega⟩ = true) := by
  fin_cases p <;> fin_cases c <;>
    norm_num [n6OneBlock, n6ParityBlockStart, n6AnchorLastIndex]

/-- Under the saturated one-transition word hypothesis, its first anchor is
the least actual vertex and its common chain endpoint is the greatest.  The
proof uses the endpoint-event necessity for every ordered pair: a vertex
before the first anchor would require a `00` pair in the anchor word, and a
vertex after the last anchor would require a `11` pair there. -/
private theorem n6_saturated_anchors_are_global_extremes {N : ℕ}
    (a : Fin N → Fin N → Fin 11)
    (hNZ : ∀ i j k : Fin N, i < j → j < k →
      (a i j : ℕ) + 2 ≤ a j k ∨ (a j k : ℕ) + 2 ≤ a i j)
    (hWAR : ∀ j k₁ k₂ : Fin N, j < k₁ → j < k₂ →
      ¬((a j k₁ : ℕ) = 0 ∧ (a j k₂ : ℕ) = 10))
    (hWAL : ∀ i₁ i₂ j : Fin N, i₁ < j → i₂ < j →
      ¬((a i₁ j : ℕ) = 0 ∧ (a i₂ j : ℕ) = 10))
    (p : Fin 2) (v : Fin 11 → Fin N)
    (hword : ∀ i : Fin 11, ∀ t : Fin 22,
      bstar 11 N a (v i) t.val =
        n6OneBlock (n6ParityBlockStart p i) t) :
    ∀ x : Fin N, v 0 ≤ x ∧ x ≤ v (n6AnchorLastIndex p) := by
  intro x
  constructor
  · by_contra h
    have hx : x < v 0 := by omega
    have hL := bstar_left 11 N a hNZ hWAL (by decide) hx
    have hR := bstar_right 11 N a hNZ hWAR (by decide) hx
    let c : Fin 11 := a x (v 0)
    have he : bstarEvent a x (v 0) c := ⟨hL.1, hL.2, hR.1, hR.2⟩
    rcases he with ⟨_, _, hzero₀, hzero₁⟩
    apply n6_anchor_min_no_00_pair p c
    constructor
    · have hzero := hzero₀
      rw [hword 0 ⟨c.val, by omega⟩] at hzero
      exact hzero
    · have hzero := hzero₁
      rw [hword 0 ⟨c.val + 1, by omega⟩] at hzero
      exact hzero
  · by_contra h
    have hx : v (n6AnchorLastIndex p) < x := by omega
    have hL := bstar_left 11 N a hNZ hWAL (by decide) hx
    have hR := bstar_right 11 N a hNZ hWAR (by decide) hx
    let c : Fin 11 := a (v (n6AnchorLastIndex p)) x
    have he : bstarEvent a (v (n6AnchorLastIndex p)) x c :=
      ⟨hL.1, hL.2, hR.1, hR.2⟩
    rcases he with ⟨hone₀, hone₁, _, _⟩
    apply n6_anchor_max_no_11_pair p c
    constructor
    · have hone := hone₀
      rw [hword (n6AnchorLastIndex p) ⟨c.val, by omega⟩] at hone
      exact hone
    · have hone := hone₁
      rw [hword (n6AnchorLastIndex p) ⟨c.val + 1, by omega⟩] at hone
      exact hone

end SendovH3Local.Parent

namespace SendovH3Local.Parent

/-- Exact canonicalization of the saturated n=6 one-transition anchors.
The saturation theorem first gives a common start parity and a representative
in every quotient bin. This packages those representatives as an injective
`Fin 11` family with canonical block words, then records the two-chain order
forced by their actual endpoint events. -/
private theorem n6_saturated_anchors_canonical_two_chains {N : ℕ}
    (a : Fin N → Fin N → Fin 11)
    (hNZ : ∀ i j k : Fin N, i < j → j < k →
      (a i j : ℕ) + 2 ≤ a j k ∨ (a j k : ℕ) + 2 ≤ a i j)
    (hWAR : ∀ j k₁ k₂ : Fin N, j < k₁ → j < k₂ →
      ¬((a j k₁ : ℕ) = 0 ∧ (a j k₂ : ℕ) = 10))
    (hWAL : ∀ i₁ i₂ j : Fin N, i₁ < j → i₂ < j →
      ¬((a i₁ j : ℕ) = 0 ∧ (a i₂ j : ℕ) = 10))
    (hVcard : (Finset.univ.filter fun j : Fin N =>
      bstarFullTransitionCount (n := 6) a j = 1).card = 11) :
    ∃ p : Fin 2, ∃ v : Fin 11 → Fin N,
      Function.Injective v ∧
      (∀ i : Fin 11, bstarFullTransitionCount (n := 6) a (v i) = 1) ∧
      (∀ i : Fin 11, ∀ t : Fin 22,
        bstar 11 N a (v i) t.val =
          n6OneBlock (n6ParityBlockStart p i) t) ∧
      (∀ i : Fin 11, i.val < 6 - p.val →
        v i < v (n6AnchorNextIndex i)) ∧
      v 0 < v 10 ∧
      (∀ i : Fin 11, 6 - p.val ≤ i.val → i.val < 10 →
        v (n6AnchorNextIndex i) < v i) := by
  classical
  obtain ⟨e, hrepr, hcover⟩ :=
    n6_actual_saturated_one_transition_parity a hNZ hWAR hWAL hVcard
  let p : Fin 2 := if e then 1 else 0
  have hparity_bool : (if p.val = 1 then true else false) = e := by
    cases e <;> simp [p]
  let anchor : Fin 11 → Fin N := fun i => Classical.choose (hcover i)
  have hanchor (i : Fin 11) :
      bstarFullTransitionCount (n := 6) a (anchor i) = 1 ∧
        ∃ u : Fin 22,
          (∀ t : Fin 22, bstar 11 N a (anchor i) t.val = n6OneBlock u t) ∧
          u.val / 2 = i.val := Classical.choose_spec (hcover i)
  let start : Fin 11 → Fin 22 := fun i => Classical.choose (hanchor i).2
  have hstart (i : Fin 11) :
      (∀ t : Fin 22, bstar 11 N a (anchor i) t.val = n6OneBlock (start i) t) ∧
        (start i).val / 2 = i.val := Classical.choose_spec (hanchor i).2
  have hparity (i : Fin 11) : (start i).val % 2 = p.val := by
    obtain ⟨u, huword, huparity⟩ := hrepr (anchor i) (hanchor i).1
    have huEq : start i = u := n6_one_block_ext (start i) u
      (fun t => ((hstart i).1 t).symm.trans (huword t))
    have hbool : (if (start i).val % 2 = 1 then true else false) = e := by
      simpa [huEq] using huparity
    exact n6_parity_bool_injective (Nat.mod_lt _ (by decide)) p.isLt
      (hbool.trans hparity_bool.symm)
  have hcanonical_parity (i : Fin 11) :
      (n6ParityBlockStart p i).val % 2 = p.val := by
    simp only [n6ParityBlockStart]
    have hi := i.isLt
    have hp := p.isLt
    omega
  have hcanonical_bin (i : Fin 11) :
      (n6ParityBlockStart p i).val / 2 = i.val := by
    simp only [n6ParityBlockStart]
    have hi := i.isLt
    have hp := p.isLt
    omega
  have hstartEq (i : Fin 11) : start i = n6ParityBlockStart p i :=
    n6_one_block_start_eq_of_bin_parity
      ((hstart i).2.trans (hcanonical_bin i).symm)
      ((hparity i).trans (hcanonical_parity i).symm)
  let v : Fin 11 → Fin N := anchor
  have hword (i : Fin 11) (t : Fin 22) :
      bstar 11 N a (v i) t.val = n6OneBlock (n6ParityBlockStart p i) t := by
    simpa [v, hstartEq i] using (hstart i).1 t
  have hinj : Function.Injective v := by
    intro i j hij
    have hwords : ∀ t : Fin 22,
        n6OneBlock (n6ParityBlockStart p i) t =
          n6OneBlock (n6ParityBlockStart p j) t := by
      intro t
      calc
        n6OneBlock (n6ParityBlockStart p i) t = bstar 11 N a (v i) t.val :=
          (hword i t).symm
        _ = bstar 11 N a (v j) t.val := by rw [hij]
        _ = n6OneBlock (n6ParityBlockStart p j) t := hword j t
    have hstarts := n6_one_block_ext _ _ hwords
    apply Fin.ext
    have hval := congrArg Fin.val hstarts
    have hi : 2 * i.val + p.val < 22 := by
      have hi' := i.isLt
      have hp' := p.isLt
      omega
    have hj : 2 * j.val + p.val < 22 := by
      have hj' := j.isLt
      have hp' := p.isLt
      omega
    change (2 * i.val + p.val) % 22 = (2 * j.val + p.val) % 22 at hval
    rw [Nat.mod_eq_of_lt hi, Nat.mod_eq_of_lt hj] at hval
    omega
  obtain ⟨hfirst, hmiddle, hlast⟩ :=
    n6_actual_anchors_two_chains a hNZ hWAR hWAL p v hword
  exact ⟨p, v, hinj, (fun i => (hanchor i).1), hword,
    hfirst, hmiddle, hlast⟩

/-- At exact saturation, the eleven canonical anchors exhaust the entire
one-transition layer.  Every vertex outside this layer is therefore a
different transition type; the anchor endpoints also bound the whole vertex
order.  This packages saturation with the independently proved endpoint
extremality, without asserting a bound on the higher-transition vertices. -/
private theorem n6_saturated_one_transition_layer_is_anchors_and_extremes
    {N : ℕ} (a : Fin N → Fin N → Fin 11)
    (hNZ : ∀ i j k : Fin N, i < j → j < k →
      (a i j : ℕ) + 2 ≤ a j k ∨ (a j k : ℕ) + 2 ≤ a i j)
    (hWAR : ∀ j k₁ k₂ : Fin N, j < k₁ → j < k₂ →
      ¬((a j k₁ : ℕ) = 0 ∧ (a j k₂ : ℕ) = 10))
    (hWAL : ∀ i₁ i₂ j : Fin N, i₁ < j → i₂ < j →
      ¬((a i₁ j : ℕ) = 0 ∧ (a i₂ j : ℕ) = 10))
    (hVcard : (Finset.univ.filter fun j : Fin N =>
      bstarFullTransitionCount (n := 6) a j = 1).card = 11) :
    ∃ p : Fin 2, ∃ v : Fin 11 → Fin N,
      Function.Injective v ∧
      (∀ i : Fin 11, bstarFullTransitionCount (n := 6) a (v i) = 1) ∧
      (∀ i : Fin 11, ∀ t : Fin 22,
        bstar 11 N a (v i) t.val =
          n6OneBlock (n6ParityBlockStart p i) t) ∧
      (∀ x : Fin N, bstarFullTransitionCount (n := 6) a x = 1 →
        ∃ i : Fin 11, v i = x) ∧
      (∀ x : Fin N, v 0 ≤ x ∧ x ≤ v (n6AnchorLastIndex p)) := by
  classical
  obtain ⟨p, v, hinj, hvcount, hword, _, _, _⟩ :=
    n6_saturated_anchors_canonical_two_chains a hNZ hWAR hWAL hVcard
  have hglobal := n6_saturated_anchors_are_global_extremes
    a hNZ hWAR hWAL p v hword
  let V : Finset (Fin N) := Finset.univ.filter fun j =>
    bstarFullTransitionCount (n := 6) a j = 1
  have hVcard' : Fintype.card {j : Fin N // j ∈ V} = 11 := by
    calc
      Fintype.card {j : Fin N // j ∈ V} = V.card := Fintype.card_coe V
      _ = 11 := by simpa [V] using hVcard
  let g : Fin 11 → {j : Fin N // j ∈ V} := fun i =>
    ⟨v i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hvcount i⟩⟩
  have hginj : Function.Injective g := by
    intro i j hij
    apply hinj
    exact congrArg Subtype.val hij
  have hgbij : Function.Bijective g :=
    (Fintype.bijective_iff_injective_and_card g).2
      ⟨hginj, by simpa only [Fintype.card_fin] using hVcard'.symm⟩
  refine ⟨p, v, hinj, hvcount, hword, ?_, hglobal⟩
  intro x hx
  have hxmem : x ∈ V := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx⟩
  obtain ⟨i, hi⟩ := hgbij.2 ⟨x, hxmem⟩
  exact ⟨i, congrArg Subtype.val hi⟩

/-- The global endpoint anchors impose a concrete two-sided constraint on
every non-anchor.  The endpoint labels bracket the fixed end-to-end label
with the NZ separation, while the first and last anchor words force the two
adjacent bits at the corresponding incident labels.  This is intended as a
local input to the remaining n=6 non-anchor analysis; it does not bound their
number. -/
private theorem n6_nonanchor_endpoint_pair_constraints {N : ℕ}
    (a : Fin N → Fin N → Fin 11)
    (hTB : SendovH3LocalThreshold.TB a)
    (hNZ : SendovH3LocalThreshold.NZ a)
    (hWAR : ∀ j k₁ k₂ : Fin N, j < k₁ → j < k₂ →
      ¬((a j k₁ : ℕ) = 0 ∧ (a j k₂ : ℕ) = 10))
    (hWAL : ∀ i₁ i₂ j : Fin N, i₁ < j → i₂ < j →
      ¬((a i₁ j : ℕ) = 0 ∧ (a i₂ j : ℕ) = 10))
    (p : Fin 2) (v : Fin 11 → Fin N)
    (hvcount : ∀ i : Fin 11, bstarFullTransitionCount (n := 6) a (v i) = 1)
    (hword : ∀ i : Fin 11, ∀ t : Fin 22,
      bstar 11 N a (v i) t.val =
        n6OneBlock (n6ParityBlockStart p i) t)
    (hglobal : ∀ x : Fin N,
      v 0 ≤ x ∧ x ≤ v (n6AnchorLastIndex p)) :
    ∀ x : Fin N, bstarFullTransitionCount (n := 6) a x ≠ 1 →
      v 0 < x ∧ x < v (n6AnchorLastIndex p) ∧
      ((a (v 0) x).val + 2 ≤ (a x (v (n6AnchorLastIndex p))).val ∨
        (a x (v (n6AnchorLastIndex p))).val + 2 ≤ (a (v 0) x).val) ∧
      (((a (v 0) x).val ≤ (a (v 0) (v (n6AnchorLastIndex p))).val ∧
          (a (v 0) (v (n6AnchorLastIndex p))).val ≤
            (a x (v (n6AnchorLastIndex p))).val) ∨
        ((a x (v (n6AnchorLastIndex p))).val ≤
            (a (v 0) (v (n6AnchorLastIndex p))).val ∧
          (a (v 0) (v (n6AnchorLastIndex p))).val ≤ (a (v 0) x).val)) ∧
      n6OneBlock (n6ParityBlockStart p 0)
        ⟨(a (v 0) x).val, by have h := (a (v 0) x).isLt; omega⟩ = true ∧
      n6OneBlock (n6ParityBlockStart p 0)
        ⟨(a (v 0) x).val + 1, by have h := (a (v 0) x).isLt; omega⟩ = true ∧
      n6OneBlock (n6ParityBlockStart p (n6AnchorLastIndex p))
        ⟨(a x (v (n6AnchorLastIndex p))).val,
          by have h := (a x (v (n6AnchorLastIndex p))).isLt; omega⟩ = false ∧
      n6OneBlock (n6ParityBlockStart p (n6AnchorLastIndex p))
        ⟨(a x (v (n6AnchorLastIndex p))).val + 1,
          by have h := (a x (v (n6AnchorLastIndex p))).isLt; omega⟩ = false := by
  intro x hx
  have hfirst_ne : v 0 ≠ x := by
    intro heq
    subst x
    exact hx (hvcount 0)
  have hlast_ne : x ≠ v (n6AnchorLastIndex p) := by
    intro heq
    subst x
    exact hx (hvcount (n6AnchorLastIndex p))
  have hfirst_lt : v 0 < x := lt_of_le_of_ne (hglobal x).1 hfirst_ne
  have hlast_lt : x < v (n6AnchorLastIndex p) :=
    lt_of_le_of_ne (hglobal x).2 hlast_ne
  have hsep := hNZ (v 0) x (v (n6AnchorLastIndex p)) hfirst_lt hlast_lt
  have hbetween := hTB (v 0) x (v (n6AnchorLastIndex p)) hfirst_lt hlast_lt
  have hleft := bstar_left 11 N a hNZ hWAL (by decide) hfirst_lt
  have hright := bstar_right 11 N a hNZ hWAR (by decide) hlast_lt
  let leftBit : Fin 22 :=
    ⟨(a (v 0) x).val, by have h := (a (v 0) x).isLt; omega⟩
  let leftNext : Fin 22 :=
    ⟨(a (v 0) x).val + 1, by have h := (a (v 0) x).isLt; omega⟩
  let rightBit : Fin 22 :=
    ⟨(a x (v (n6AnchorLastIndex p))).val,
      by have h := (a x (v (n6AnchorLastIndex p))).isLt; omega⟩
  let rightNext : Fin 22 :=
    ⟨(a x (v (n6AnchorLastIndex p))).val + 1,
      by have h := (a x (v (n6AnchorLastIndex p))).isLt; omega⟩
  have hleft0 : n6OneBlock (n6ParityBlockStart p 0) leftBit = true := by
    rw [← hword 0 leftBit]
    exact hleft.1
  have hleft1 : n6OneBlock (n6ParityBlockStart p 0) leftNext = true := by
    rw [← hword 0 leftNext]
    exact hleft.2
  have hright0 :
      n6OneBlock (n6ParityBlockStart p (n6AnchorLastIndex p)) rightBit = false := by
    rw [← hword (n6AnchorLastIndex p) rightBit]
    exact hright.1
  have hright1 :
      n6OneBlock (n6ParityBlockStart p (n6AnchorLastIndex p)) rightNext = false := by
    rw [← hword (n6AnchorLastIndex p) rightNext]
    exact hright.2
  exact ⟨hfirst_lt, hlast_lt, hsep, hbetween,
    hleft0, hleft1, hright0, hright1⟩

/-- The endpoint event windows and the TB/NZ bracket exclude one transition
direction at an extreme interior endpoint label.  This small arithmetic
lemma records the four parity/cut cases independently of `bstar`. -/
private theorem n6_local_endpoint_transition_direction_forbidden
    (p e L R : ℕ) (b : ℕ → Bool)
    (he : e = 1 ∨ e = 9)
    (hLrange0 : p = 0 → L ≤ 9) (hLrange1 : p = 1 → 1 ≤ L)
    (hRrange0 : p = 0 → 1 ≤ R) (hRrange1 : p = 1 → R ≤ 9)
    (hLlt : L < 11) (hRlt : R < 11)
    (hsep : L + 2 ≤ R ∨ R + 2 ≤ L)
    (hbetween : (L ≤ e ∧ e ≤ R) ∨ (R ≤ e ∧ e ≤ L))
    (hL0 : b L = false) (hL1 : b (L + 1) = false)
    (hR0 : b R = true) (hR1 : b (R + 1) = true) :
    (p = 0 → ¬(b e = true ∧ b (e + 1) = false)) ∧
    (p = 1 → ¬(b e = false ∧ b (e + 1) = true)) := by
  constructor
  · intro hp hevent
    rcases he with he | he
    · subst e
      rcases hbetween with ⟨hL, _⟩ | ⟨hR, _⟩
      · have hcases : L = 0 ∨ L = 1 := by omega
        rcases hcases with hzero | hone
        · have hbit : b 1 = false := by simpa [hzero] using hL1
          cases hbit.symm.trans hevent.1
        · have hbit : b 1 = false := by simpa [hone] using hL0
          cases hbit.symm.trans hevent.1
      · have hRone : R = 1 := by omega
        have hbit : b 2 = true := by simpa [hRone] using hR1
        cases hbit.symm.trans hevent.2
    · subst e
      rcases hbetween with ⟨_, hR⟩ | ⟨hR, _⟩
      · have hcases : R = 9 ∨ R = 10 := by omega
        rcases hcases with hnine | hten
        · have hbit : b 10 = true := by simpa [hnine] using hR1
          cases hbit.symm.trans hevent.2
        · have hbit : b 10 = true := by simpa [hten] using hR0
          cases hbit.symm.trans hevent.2
      · have hLnine : L = 9 := by omega
        have hbit : b 9 = false := by simpa [hLnine] using hL0
        cases hbit.symm.trans hevent.1
  · intro hp hevent
    rcases he with he | he
    · subst e
      rcases hbetween with ⟨hL, _⟩ | ⟨hR, _⟩
      · have hLone : L = 1 := by omega
        have hbit : b 2 = false := by simpa [hLone] using hL1
        cases hbit.symm.trans hevent.2
      · have hcases : R = 0 ∨ R = 1 := by omega
        rcases hcases with hzero | hone
        · have hbit : b 1 = true := by simpa [hzero] using hR1
          cases hbit.symm.trans hevent.1
        · have hbit : b 1 = true := by simpa [hone] using hR0
          cases hbit.symm.trans hevent.1
    · subst e
      rcases hbetween with ⟨_, hR⟩ | ⟨hR, _⟩
      · have hRnine : R = 9 := by omega
        have hbit : b 9 = true := by simpa [hRnine] using hR0
        cases hbit.symm.trans hevent.1
      · have hcases : L = 9 ∨ L = 10 := by omega
        rcases hcases with hnine | hten
        · have hbit : b 10 = false := by simpa [hnine] using hL1
          cases hbit.symm.trans hevent.2
        · have hbit : b 10 = false := by simpa [hten] using hL0
          cases hbit.symm.trans hevent.2

/-- For the two canonical endpoint anchors, simultaneous `11` and `00`
windows confine the left and right incident edge labels to these intervals. -/
private theorem n6_anchor_endpoint_window_ranges
    (p : Fin 2) (L R : Fin 11)
    (hL0 : n6OneBlock (n6ParityBlockStart p 0)
      ⟨L.val, by have h := L.isLt; omega⟩ = true)
    (hL1 : n6OneBlock (n6ParityBlockStart p 0)
      ⟨L.val + 1, by have h := L.isLt; omega⟩ = true)
    (hR0 : n6OneBlock (n6ParityBlockStart p (n6AnchorLastIndex p))
      ⟨R.val, by have h := R.isLt; omega⟩ = false)
    (hR1 : n6OneBlock (n6ParityBlockStart p (n6AnchorLastIndex p))
      ⟨R.val + 1, by have h := R.isLt; omega⟩ = false) :
    (p.val = 0 → L.val ≤ 9) ∧ (p.val = 1 → 1 ≤ L.val) ∧
    (p.val = 0 → 1 ≤ R.val) ∧ (p.val = 1 → R.val ≤ 9) := by
  have hp : p.val = 0 ∨ p.val = 1 := by omega
  rcases hp with hp | hp
  · have hpf : p = 0 := Fin.ext hp
    subst p
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro _
      by_contra h
      have hval : L.val = 10 := by omega
      have hfin : L = 10 := Fin.ext hval
      subst L
      norm_num [n6OneBlock, n6ParityBlockStart] at hL1
    · intro h
      norm_num at h
    · intro _
      by_contra h
      have hval : R.val = 0 := by omega
      have hfin : R = 0 := Fin.ext hval
      subst R
      norm_num [n6OneBlock, n6ParityBlockStart, n6AnchorLastIndex] at hR0
    · intro h
      norm_num at h
  · have hpf : p = 1 := Fin.ext hp
    subst p
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro h
      norm_num at h
    · intro _
      by_contra h
      have hval : L.val = 0 := by omega
      have hfin : L = 0 := Fin.ext hval
      subst L
      norm_num [n6OneBlock, n6ParityBlockStart] at hL0
    · intro h
      norm_num at h
    · intro _
      by_contra h
      have hval : R.val = 10 := by omega
      have hfin : R = 10 := Fin.ext hval
      subst R
      norm_num [n6OneBlock, n6ParityBlockStart, n6AnchorLastIndex] at hR1

/-- Canonical one-transition anchor words already have the required
direction at endpoint cuts 1 and 9: even starts avoid `10`, odd starts avoid
`01`. -/
private theorem n6_one_block_extreme_transition_direction_forbidden
    (p : Fin 2) (i : Fin 11) (e : Fin 11)
    (he : e.val = 1 ∨ e.val = 9) :
    (p.val = 0 → ¬(
      n6OneBlock (n6ParityBlockStart p i)
        ⟨e.val, by have h := e.isLt; omega⟩ = true ∧
      n6OneBlock (n6ParityBlockStart p i)
        ⟨e.val + 1, by have h := e.isLt; omega⟩ = false)) ∧
    (p.val = 1 → ¬(
      n6OneBlock (n6ParityBlockStart p i)
        ⟨e.val, by have h := e.isLt; omega⟩ = false ∧
      n6OneBlock (n6ParityBlockStart p i)
        ⟨e.val + 1, by have h := e.isLt; omega⟩ = true)) := by
  have he' : e = 1 ∨ e = 9 := by
    rcases he with he | he
    · left
      exact Fin.ext he
    · right
      exact Fin.ext he
  rcases he' with he | he <;> subst e
  all_goals fin_cases p
  all_goals fin_cases i
  all_goals norm_num [n6OneBlock, n6ParityBlockStart]

/-- In the saturated-anchor n=6 case, an endpoint edge of label 1 or 9
forces a single transition direction at that cut for every vertex.  For
non-anchors this is the TB/NZ endpoint bracket plus the two anchor event
windows; one-transition vertices are handled by their canonical block words. -/
private theorem n6_saturated_extreme_endpoint_transition_direction
    {N : ℕ} (a : Fin N → Fin N → Fin 11)
    (hTB : SendovH3LocalThreshold.TB a)
    (hNZ : SendovH3LocalThreshold.NZ a)
    (hWAR : ∀ j k₁ k₂ : Fin N, j < k₁ → j < k₂ →
      ¬((a j k₁ : ℕ) = 0 ∧ (a j k₂ : ℕ) = 10))
    (hWAL : ∀ i₁ i₂ j : Fin N, i₁ < j → i₂ < j →
      ¬((a i₁ j : ℕ) = 0 ∧ (a i₂ j : ℕ) = 10))
    (hVcard : (Finset.univ.filter fun j : Fin N =>
      bstarFullTransitionCount (n := 6) a j = 1).card = 11)
    (hN : 2 ≤ N)
    (e : Fin 11)
    (hend : (a (⟨0, by omega⟩ : Fin N)
      (⟨N - 1, by omega⟩ : Fin N)).val = e.val)
    (hext : e.val = 1 ∨ e.val = 9) :
    ∃ p : Fin 2, ∃ v : Fin 11 → Fin N,
      (∀ i : Fin 11, bstarFullTransitionCount (n := 6) a (v i) = 1) ∧
      (∀ i : Fin 11, ∀ t : Fin 22,
        bstar 11 N a (v i) t.val =
          n6OneBlock (n6ParityBlockStart p i) t) ∧
      (∀ x : Fin N,
        (p.val = 0 → ¬(bstar 11 N a x e.val = true ∧
          bstar 11 N a x (e.val + 1) = false)) ∧
        (p.val = 1 → ¬(bstar 11 N a x e.val = false ∧
          bstar 11 N a x (e.val + 1) = true))) := by
  obtain ⟨p, v, _, hvcount, hword, hcover, hglobal⟩ :=
    n6_saturated_one_transition_layer_is_anchors_and_extremes
      a hNZ hWAR hWAL hVcard
  let first : Fin N := ⟨0, by omega⟩
  let last : Fin N := ⟨N - 1, by omega⟩
  have hvfirstVal : (v 0).val = 0 := by
    have h := (hglobal first).1
    change (v 0).val ≤ 0 at h
    omega
  have hvlastVal : (v (n6AnchorLastIndex p)).val = N - 1 := by
    have h := (hglobal last).2
    change last.val ≤ (v (n6AnchorLastIndex p)).val at h
    have hv := (v (n6AnchorLastIndex p)).isLt
    simp [last] at h
    omega
  have hvfirst : v 0 = first := Fin.ext hvfirstVal
  have hvlast : v (n6AnchorLastIndex p) = last := Fin.ext hvlastVal
  have hend' : (a (v 0) (v (n6AnchorLastIndex p))).val = e.val := by
    rw [hvfirst, hvlast]
    exact hend
  refine ⟨p, v, hvcount, hword, ?_⟩
  intro x
  by_cases hx : bstarFullTransitionCount (n := 6) a x = 1
  · obtain ⟨i, hi⟩ := hcover x hx
    subst x
    have hblock := n6_one_block_extreme_transition_direction_forbidden p i e hext
    constructor
    · intro hp hbad
      apply hblock.1 hp
      constructor
      · simpa only [hword i ⟨e.val, by have hh := e.isLt; omega⟩] using hbad.1
      · simpa only [hword i ⟨e.val + 1, by have hh := e.isLt; omega⟩] using hbad.2
    · intro hp hbad
      apply hblock.2 hp
      constructor
      · simpa only [hword i ⟨e.val, by have hh := e.isLt; omega⟩] using hbad.1
      · simpa only [hword i ⟨e.val + 1, by have hh := e.isLt; omega⟩] using hbad.2
  · have hpairs := n6_nonanchor_endpoint_pair_constraints
      a hTB hNZ hWAR hWAL p v hvcount hword hglobal x hx
    rcases hpairs with
      ⟨hfirst, hlast, hsep, hbetween, hL0, hL1, hR0, hR1⟩
    let L : Fin 11 := a (v 0) x
    let R : Fin 11 := a x (v (n6AnchorLastIndex p))
    have hranges := n6_anchor_endpoint_window_ranges p L R
      (by simpa [L] using hL0) (by simpa [L] using hL1)
      (by simpa [R] using hR0) (by simpa [R] using hR1)
    have hleft := bstar_right 11 N a hNZ hWAR (by decide) hfirst
    have hright := bstar_left 11 N a hNZ hWAL (by decide) hlast
    have hbetween' :
        (L.val ≤ e.val ∧ e.val ≤ R.val) ∨
        (R.val ≤ e.val ∧ e.val ≤ L.val) := by
      have hbetweenVal := hbetween
      rw [hend'] at hbetweenVal
      rcases hbetweenVal with h | h
      · left
        constructor <;> omega
      · right
        constructor <;> omega
    have hlocal := n6_local_endpoint_transition_direction_forbidden
      p.val e.val L.val R.val (fun t => bstar 11 N a x t) hext
      (fun hp => hranges.1 hp) (fun hp => hranges.2.1 hp)
      (fun hp => hranges.2.2.1 hp) (fun hp => hranges.2.2.2 hp)
      L.isLt R.isLt hsep hbetween'
      (by simpa [L] using hleft.1) (by simpa [L] using hleft.2)
      (by simpa [R] using hright.1) (by simpa [R] using hright.2)
    constructor
    · intro hp hbad
      exact hlocal.1 hp hbad
    · intro hp hbad
      exact hlocal.2 hp hbad

/-- For a saturated n=6 anchor set with extreme endpoint label, a zero
left-slot charge at the next cut fixes the endpoints of the preceding
five-bit signature.  The fixed value is determined by the common transition
direction forced by the anchors. -/
private theorem n6_extreme_endpoint_zero_charge_signature_ends
    {N : ℕ} (a : Fin N → Fin N → Fin 11)
    (hNZ : ∀ i j k : Fin N, i < j → j < k →
      (a i j : ℕ) + 2 ≤ a j k ∨ (a j k : ℕ) + 2 ≤ a i j)
    (hWAR : ∀ j k₁ k₂ : Fin N, j < k₁ → j < k₂ →
      ¬((a j k₁ : ℕ) = 0 ∧ (a j k₂ : ℕ) = 10))
    (hWAL : ∀ i₁ i₂ j : Fin N, i₁ < j → i₂ < j →
      ¬((a i₁ j : ℕ) = 0 ∧ (a i₂ j : ℕ) = 10))
    (e : Fin 11) (hext : e.val = 1 ∨ e.val = 9)
    (p : Fin 2)
    (hdir : ∀ x : Fin N,
      (p.val = 0 → ¬(bstar 11 N a x e.val = true ∧
        bstar 11 N a x (e.val + 1) = false)) ∧
      (p.val = 1 → ¬(bstar 11 N a x e.val = false ∧
        bstar 11 N a x (e.val + 1) = true)))
    (x : Fin N)
    (hzero : bstarLeftSlotCharge (n := 6) a
      ⟨e.val + 1, by rcases hext with h | h <;> omega⟩ x = 0) :
    bstarLeftSlotCharge (n := 6) a e x = 1 ∧
      sampledSig (n := 6) a e x ⟨0, by omega⟩ =
        (if p.val = 0 then true else false) ∧
      sampledSig (n := 6) a e x ⟨4, by omega⟩ =
        (if p.val = 0 then true else false) := by
  let b : ℕ → Bool := fun t => bstar 11 N a x t
  let c : Fin 11 := ⟨e.val + 1, by rcases hext with h | h <;> omega⟩
  have hidx0 : c.val + 11 - 1 = e.val + 11 := by dsimp [c]
  have hidx1 : c.val + 11 = e.val + 12 := by dsimp [c]
  have hcharge : 1 - sendovFlip (b (e.val + 11)) (b (e.val + 12)) = 0 := by
    simpa [bstarLeftSlotCharge, bstarLeftSlotFlip, b, c, hidx0, hidx1] using hzero
  have hanti0 : b (e.val + 11) = !b e.val := by
    simpa [b] using bstar_antipodal 11 N a hNZ hWAR hWAL (by decide) x e.val
  have hanti1 : b (e.val + 12) = !b (e.val + 1) := by
    have h := bstar_antipodal 11 N a hNZ hWAR hWAL (by decide) x (e.val + 1)
    have hidx : e.val + 1 + 11 = e.val + 12 := by omega
    simpa [b, hidx] using h
  have hcharge' : 1 - sendovFlip (!b e.val) (!b (e.val + 1)) = 0 := by
    rw [← hanti0, ← hanti1]
    exact hcharge
  have hflip : sendovFlip (b e.val) (b (e.val + 1)) = 1 := by
    cases h0 : b (e.val) <;> cases h1 : b (e.val + 1) <;>
      simp [sendovFlip, h0, h1] at hcharge' ⊢
  have htransition : b (e.val) ≠ b (e.val + 1) := by
    intro heq
    have hzero : sendovFlip (b e.val) (b (e.val + 1)) = 0 := by
      simp [sendovFlip, heq]
    omega
  have hbits : b (e.val) = (if p.val = 0 then false else true) ∧
      b (e.val + 1) = (if p.val = 0 then true else false) := by
    by_cases hp : p.val = 0
    · have hp' : p = 0 := Fin.ext hp
      subst p
      have hnot := (hdir x).1 rfl
      change ¬ (b (e.val) = true ∧ b (e.val + 1) = false) at hnot
      cases h0 : b (e.val) <;> cases h1 : b (e.val + 1) <;>
        simp_all [sendovFlip]
    · have hpval : p.val = 1 := by have := p.isLt; omega
      have hp' : p = 1 := Fin.ext hpval
      subst p
      have hnot := (hdir x).2 rfl
      change ¬ (b (e.val) = false ∧ b (e.val + 1) = true) at hnot
      cases h0 : b (e.val) <;> cases h1 : b (e.val + 1) <;>
        simp_all [sendovFlip]
  have hprev : b (e.val - 1) = b e.val := by
    by_contra hne
    have hege : 1 ≤ e.val := by rcases hext with h | h <;> omega
    have hidx : e.val - 1 + 1 = e.val := by omega
    have hidx' : e.val - 1 + 2 = e.val + 1 := by omega
    have hne' : bstar 11 N a x (e.val - 1) ≠
        bstar 11 N a x (e.val - 1 + 1) := by simpa [hidx] using hne
    have hni := bstar_no_island 11 N a hNZ hWAR hWAL (by decide) x (e.val - 1) hne'
    apply htransition
    simpa [b, hidx, hidx'] using hni
  have hnext : b (e.val + 1) = b (e.val + 2) := by
    have htransition' : bstar 11 N a x e.val ≠ bstar 11 N a x (e.val + 1) := by
      simpa [b] using htransition
    have hni := bstar_no_island 11 N a hNZ hWAR hWAL (by decide) x e.val htransition'
    simpa [b] using hni
  have hantiPrev : b (e.val + 10) = !b (e.val - 1) := by
    have h := bstar_antipodal 11 N a hNZ hWAR hWAL (by decide) x (e.val - 1)
    have hidx : e.val - 1 + 11 = e.val + 10 := by omega
    simpa [b, hidx] using h
  have hchargeE : bstarLeftSlotCharge (n := 6) a e x = 1 := by
    unfold bstarLeftSlotCharge bstarLeftSlotFlip
    change 1 - sendovFlip (b (e.val + 10)) (b (e.val + 11)) = 1
    rw [hantiPrev, hprev, hanti0]
    simp [sendovFlip]
  have hfirst : sampledSig (n := 6) a e x ⟨0, by omega⟩ =
      (if p.val = 0 then true else false) := by
    simpa [sampledSig, b, hnext] using hbits.2
  have hlast : sampledSig (n := 6) a e x ⟨4, by omega⟩ =
      (if p.val = 0 then true else false) := by
    have hvalue : b (e.val + 10) = (if p.val = 0 then true else false) := by
      rw [hantiPrev, hprev]
      cases p <;> simp [hbits.1]
    simpa [sampledSig, b] using hvalue
  exact ⟨hchargeE, hfirst, hlast⟩

/-- In the saturated-anchor n=6 case with an extreme endpoint edge, the two
charge classes at the next cut inject into 8 and 32 sampled signatures.  This
closes this local N≤40 subcase; it does not cover interior endpoint labels. -/
private theorem n6_saturated_extreme_endpoint_le_40
    {N : ℕ} (a : Fin N → Fin N → Fin 11)
    (hTB : SendovH3LocalThreshold.TB a)
    (hNZ : ∀ i j k : Fin N, i < j → j < k →
      (a i j : ℕ) + 2 ≤ a j k ∨ (a j k : ℕ) + 2 ≤ a i j)
    (hWAR : ∀ j k₁ k₂ : Fin N, j < k₁ → j < k₂ →
      ¬((a j k₁ : ℕ) = 0 ∧ (a j k₂ : ℕ) = 10))
    (hWAL : ∀ i₁ i₂ j : Fin N, i₁ < j → i₂ < j →
      ¬((a i₁ j : ℕ) = 0 ∧ (a i₂ j : ℕ) = 10))
    (hVcard : (Finset.univ.filter fun j : Fin N =>
      bstarFullTransitionCount (n := 6) a j = 1).card = 11)
    (hN : 2 ≤ N) (e : Fin 11)
    (hend : (a (⟨0, by omega⟩ : Fin N)
      (⟨N - 1, by omega⟩ : Fin N)).val = e.val)
    (hext : e.val = 1 ∨ e.val = 9) : N ≤ 40 := by
  classical
  obtain ⟨p, _v, _hvcount, _hword, hdir⟩ :=
    n6_saturated_extreme_endpoint_transition_direction
      a hTB hNZ hWAR hWAL hVcard hN e hend hext
  let c : Fin 11 := ⟨e.val + 1, by rcases hext with h | h <;> omega⟩
  let u : Bool := if p.val = 0 then true else false
  let Z : Type := {x : Fin N // bstarLeftSlotCharge (n := 6) a c x = 0}
  let P : Type := {x : Fin N // bstarLeftSlotCharge (n := 6) a c x = 1}
  let Y : Type := {s : Fin 5 → Bool //
    s ⟨0, by omega⟩ = u ∧ s ⟨4, by omega⟩ = u}
  let fZ : Z → Y := fun x =>
    ⟨sampledSig (n := 6) a e x.1, by
      have hends := n6_extreme_endpoint_zero_charge_signature_ends
        a hNZ hWAR hWAL e hext p hdir x.1 x.2
      simpa [u] using hends.2⟩
  have hfZ : Function.Injective fZ := by
    intro x y hxy
    have hsig : sampledSig (n := 6) a e x.1 =
        sampledSig (n := 6) a e y.1 := congrArg Subtype.val hxy
    let E : Type := {z : Fin N // bstarLeftSlotCharge (n := 6) a e z = 1}
    have hinj : Function.Injective (fun z : E => sampledSig (n := 6) a e z.1) :=
      bstar_left_charge_signature_injective
        (n := 6) (N := N) a hNZ hWAR hWAL e 1 (Or.inr rfl)
    have hxends := n6_extreme_endpoint_zero_charge_signature_ends
      a hNZ hWAR hWAL e hext p hdir x.1 x.2
    have hyends := n6_extreme_endpoint_zero_charge_signature_ends
      a hNZ hWAR hWAL e hext p hdir y.1 y.2
    let x' : E := ⟨x.1, hxends.1⟩
    let y' : E := ⟨y.1, hyends.1⟩
    have hxy' : x' = y' := hinj hsig
    have hval : x.1 = y.1 := congrArg (fun z : E => z.1) hxy'
    exact Subtype.ext hval
  have hYcard : Fintype.card Y = 8 := by
    let fwd : Y → (Fin 3 → Bool) := fun s i =>
      s.1 ⟨i.val + 1, by have hi := i.isLt; omega⟩
    let back : (Fin 3 → Bool) → Y := fun t =>
      ⟨(fun i : Fin 5 =>
        if i.val = 0 ∨ i.val = 4 then u
        else t ⟨(i.val + 2) % 3, Nat.mod_lt _ (by decide)⟩), by
        constructor <;> simp⟩
    let eY : Y ≃ (Fin 3 → Bool) := {
      toFun := fwd
      invFun := back
      left_inv := by
        intro s
        apply Subtype.ext
        funext i
        fin_cases i
        · exact s.2.1.symm
        · simp [fwd, back]
        · simp [fwd, back]
        · simp [fwd, back]
        · exact s.2.2.symm
      right_inv := by
        intro t
        funext i
        fin_cases i <;> simp [fwd, back]
    }
    calc
      Fintype.card Y = Fintype.card (Fin 3 → Bool) := Fintype.card_congr eY
      _ = 8 := by norm_num [Fintype.card_fun]
  let Zset : Finset (Fin N) := Finset.univ.filter fun x =>
    bstarLeftSlotCharge (n := 6) a c x = 0
  let Pset : Finset (Fin N) := Finset.univ.filter fun x =>
    bstarLeftSlotCharge (n := 6) a c x = 1
  have hZequiv : Z ≃ Zset := {
    toFun := fun x => ⟨x.1, by simp [Zset, x.2]⟩
    invFun := fun x => ⟨x.1, (Finset.mem_filter.mp x.2).2⟩
    left_inv := by intro x; apply Subtype.ext; rfl
    right_inv := by intro x; apply Subtype.ext; rfl
  }
  have hZcard : Fintype.card Z = Zset.card := by
    calc
      _ = Fintype.card Zset := Fintype.card_congr hZequiv
      _ = Zset.card := Fintype.card_coe Zset
  have hZbound : Zset.card ≤ 8 := by
    have hcard := Fintype.card_le_of_injective fZ hfZ
    calc
      Zset.card = Fintype.card Z := hZcard.symm
      _ ≤ Fintype.card Y := hcard
      _ = 8 := hYcard
  let fP : P → (Fin 5 → Bool) := fun x => sampledSig (n := 6) a c x.1
  have hfP : Function.Injective fP :=
    bstar_left_charge_signature_injective
      (n := 6) (N := N) a hNZ hWAR hWAL c 1 (Or.inr rfl)
  have hPtype : Fintype.card P ≤ 32 := by
    have hcard := Fintype.card_le_of_injective fP hfP
    have hword : Fintype.card (Fin 5 → Bool) = 32 := by
      norm_num [Fintype.card_fun]
    rw [hword] at hcard
    exact hcard
  have hPequiv : P ≃ Pset := {
    toFun := fun x => ⟨x.1, by simp [Pset, x.2]⟩
    invFun := fun x => ⟨x.1, (Finset.mem_filter.mp x.2).2⟩
    left_inv := by intro x; apply Subtype.ext; rfl
    right_inv := by intro x; apply Subtype.ext; rfl
  }
  have hPcard : Fintype.card P = Pset.card := by
    calc
      _ = Fintype.card Pset := Fintype.card_congr hPequiv
      _ = Pset.card := Fintype.card_coe Pset
  have hPbound : Pset.card ≤ 32 := by rw [← hPcard]; exact hPtype
  have hcharge01 (x : Fin N) :
      bstarLeftSlotCharge (n := 6) a c x = 0 ∨
        bstarLeftSlotCharge (n := 6) a c x = 1 := by
    have hflip : bstarLeftSlotFlip (n := 6) a c x = 0 ∨
        bstarLeftSlotFlip (n := 6) a c x = 1 := by
      unfold bstarLeftSlotFlip
      change sendovFlip (bstar 11 N a x (c.val + 10))
        (bstar 11 N a x (c.val + 11)) = 0 ∨
        sendovFlip (bstar 11 N a x (c.val + 10))
          (bstar 11 N a x (c.val + 11)) = 1
      unfold sendovFlip
      split <;> simp
    unfold bstarLeftSlotCharge
    rcases hflip with h | h <;> simp [h]
  have hUnion : Zset ∪ Pset = Finset.univ := by
    ext x
    simp [Zset, Pset, hcharge01 x]
  have hDisjoint : Disjoint Zset Pset := by
    apply Finset.disjoint_left.mpr
    intro x hx hy
    have hx' := (Finset.mem_filter.mp hx).2
    have hy' := (Finset.mem_filter.mp hy).2
    omega
  have hNcalc : N = Zset.card + Pset.card := by
    have hcard := Finset.card_union_of_disjoint hDisjoint
    rw [hUnion] at hcard
    simpa using hcard
  omega

end SendovH3Local.Parent

namespace OMA.SendovH3EndpointSplit

open SendovH3Local.Parent

theorem near_proved : OMA.R_Erdos504_erdos_504_variants_sendov_R1_H1_R1_H2_R2_H3_R1.H1 := by
  intro N hN a hTB hNZ hWAR hWAL hend
  rcases n6_h2_reduces_to_41_profile a hTB hNZ hWAR hWAL with h | h
  · exact h
  · obtain ⟨_, hV, _, _⟩ := h
    let e : Fin 11 := a ⟨0, by omega⟩ ⟨N-1, by omega⟩
    exact n6_saturated_extreme_endpoint_le_40 a hTB hNZ hWAR hWAL hV hN e rfl hend

end OMA.SendovH3EndpointSplit

theorem OMA.solution : OMA.R_Erdos504_erdos_504_variants_sendov_R1_H1_R1_H2_R2_H3_R1.H1 := by
  exact OMA.SendovH3EndpointSplit.near_proved
