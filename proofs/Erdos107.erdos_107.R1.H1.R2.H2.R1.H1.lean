import OMAReductions.R_Erdos107_erdos_107_R1_H1_R2_H2_R1
import Mathlib

/-!
# Proof of `Erdos107.erdos_107.R1.H1.R2.H2.R1.H1`

Any 8-point general-position configuration in `ℝ × ℝ` with distinct first coordinates and no 4-cap
contains a 5-point `MixedFree` subset. We extract the x-sorted orientation signotope on `Fin 8`
and discharge the finite combinatorial core by a compact unit-propagation case split.
-/

namespace OMA.P_Erdos107_R1_H1_R2_H2_R1_H1

open Finset
open scoped Classical

private def orient (a b c : ℝ × ℝ) : ℝ :=
  (b.1 - a.1) * (c.2 - b.2) - (b.2 - a.2) * (c.1 - b.1)

private lemma of_nf {b : Bool} (h : b = false → False) : b = true := by
  cases b with
  | false => exact (h rfl).elim
  | true => rfl

private lemma of_nt {b : Bool} (h : b = true → False) : b = false := by
  cases b with
  | false => rfl
  | true => exact (h rfl).elim

private lemma id_abd (a b c d : ℝ × ℝ) :
    (c.1 - b.1) * orient a b d =
      (d.1 - b.1) * orient a b c + (b.1 - a.1) * orient b c d := by
  unfold orient; ring

private lemma id_acd (a b c d : ℝ × ℝ) :
    (c.1 - b.1) * orient a c d =
      (c.1 - a.1) * orient b c d + (d.1 - c.1) * orient a b c := by
  unfold orient; ring

private lemma id_abd_from_abc_acd (a b c d : ℝ × ℝ) :
    (c.1 - a.1) * orient a b d =
      (d.1 - a.1) * orient a b c + (b.1 - a.1) * orient a c d := by
  unfold orient; ring

private lemma id_acd_from_abd_bcd (a b c d : ℝ × ℝ) :
    (d.1 - b.1) * orient a c d =
      (d.1 - c.1) * orient a b d + (d.1 - a.1) * orient b c d := by
  unfold orient; ring

private lemma pos_of_pos_pos {x y z u v w : ℝ} (hx : 0 < x) (hy : 0 < y) (hz : 0 < z)
    (heq : x * u = y * v + z * w) (hv : 0 < v) (hw : 0 < w) : 0 < u := by
  have h : 0 < x * u := by rw [heq]; positivity
  exact pos_of_mul_pos_right h hx.le

private lemma neg_of_neg_neg {x y z u v w : ℝ} (hx : 0 < x) (hy : 0 < y) (hz : 0 < z)
    (heq : x * u = y * v + z * w) (hv : v < 0) (hw : w < 0) : u < 0 := by
  have h : x * u < 0 := by
    rw [heq]
    have h1 : y * v < 0 := mul_neg_of_pos_of_neg hy hv
    have h2 : z * w < 0 := mul_neg_of_pos_of_neg hz hw
    linarith
  exact neg_of_mul_neg_right h hx.le

private lemma signotope_core (o : Fin 8 → Fin 8 → Fin 8 → Bool)
    (sig_010 : ∀ a b c d : Fin 8, a < b ∧ b < c ∧ c < d →
      o a b c = false → o a b d = true → o a c d = false → False)
    (sig_101 : ∀ a b c d : Fin 8, a < b ∧ b < c ∧ c < d →
      o a b c = true → o a b d = false → o a c d = true → False)
    (sig_101r : ∀ a b c d : Fin 8, a < b ∧ b < c ∧ c < d →
      o a b d = true → o a c d = false → o b c d = true → False)
    (sig_11_abd : ∀ a b c d : Fin 8, a < b ∧ b < c ∧ c < d →
      o a b c = true → o a b d = false → o b c d = true → False)
    (sig_11_acd : ∀ a b c d : Fin 8, a < b ∧ b < c ∧ c < d →
      o a b c = true → o a c d = false → o b c d = true → False)
    (cap4 : ∀ a b c d : Fin 8, a < b ∧ b < c ∧ c < d →
      o a b c = false → o b c d = false → False)
    (cup5 : ∀ a b c d e : Fin 8, a < b ∧ b < c ∧ c < d ∧ d < e →
      o a b c = true → o b c d = true → o c d e = true → False)
    (no_mf5 : ∀ a b c d e : Fin 8, a < b ∧ b < c ∧ c < d ∧ d < e →
      ∀ s1 s2 s3 : Bool,
      o a b c = s1 → o a b d = s1 → o a b e = s1 →
      o a c d = s2 → o a c e = s2 → o b c d = s2 → o b c e = s2 →
      o a d e = s3 → o b d e = s3 → o c d e = s3 → False) : False := by
  have cap4_0 (a b c d : Fin 8) (h1 : o b c d = false := by assumption)
      (ho : a < b ∧ b < c ∧ c < d := by decide) : o a b c = true :=
    of_nf fun h => cap4 a b c d ho h h1
  have cap4_1 (a b c d : Fin 8) (h0 : o a b c = false := by assumption)
      (ho : a < b ∧ b < c ∧ c < d := by decide) : o b c d = true :=
    of_nf fun h => cap4 a b c d ho h0 h
  have cup5_0 (a b c d e : Fin 8) (h1 : o b c d = true := by assumption) (h2 : o c d e = true := by assumption)
      (ho : a < b ∧ b < c ∧ c < d ∧ d < e := by decide) : o a b c = false :=
    of_nt fun h => cup5 a b c d e ho h h1 h2
  have cup5_1 (a b c d e : Fin 8) (h0 : o a b c = true := by assumption) (h2 : o c d e = true := by assumption)
      (ho : a < b ∧ b < c ∧ c < d ∧ d < e := by decide) : o b c d = false :=
    of_nt fun h => cup5 a b c d e ho h0 h h2
  have cup5_2 (a b c d e : Fin 8) (h0 : o a b c = true := by assumption) (h1 : o b c d = true := by assumption)
      (ho : a < b ∧ b < c ∧ c < d ∧ d < e := by decide) : o c d e = false :=
    of_nt fun h => cup5 a b c d e ho h0 h1 h
  have sig_010_1 (a b c d : Fin 8) (h0 : o a b c = false := by assumption) (h2 : o a c d = false := by assumption)
      (ho : a < b ∧ b < c ∧ c < d := by decide) : o a b d = false :=
    of_nt fun h => sig_010 a b c d ho h0 h h2
  have sig_010_2 (a b c d : Fin 8) (h0 : o a b c = false := by assumption) (h1 : o a b d = true := by assumption)
      (ho : a < b ∧ b < c ∧ c < d := by decide) : o a c d = true :=
    of_nf fun h => sig_010 a b c d ho h0 h1 h
  have sig_101_0 (a b c d : Fin 8) (h1 : o a b d = false := by assumption) (h2 : o a c d = true := by assumption)
      (ho : a < b ∧ b < c ∧ c < d := by decide) : o a b c = false :=
    of_nt fun h => sig_101 a b c d ho h h1 h2
  have sig_101_1 (a b c d : Fin 8) (h0 : o a b c = true := by assumption) (h2 : o a c d = true := by assumption)
      (ho : a < b ∧ b < c ∧ c < d := by decide) : o a b d = true :=
    of_nf fun h => sig_101 a b c d ho h0 h h2
  have sig_101_2 (a b c d : Fin 8) (h0 : o a b c = true := by assumption) (h1 : o a b d = false := by assumption)
      (ho : a < b ∧ b < c ∧ c < d := by decide) : o a c d = false :=
    of_nt fun h => sig_101 a b c d ho h0 h1 h
  have sig_101r_0 (a b c d : Fin 8) (h1 : o a c d = false := by assumption) (h2 : o b c d = true := by assumption)
      (ho : a < b ∧ b < c ∧ c < d := by decide) : o a b d = false :=
    of_nt fun h => sig_101r a b c d ho h h1 h2
  have sig_101r_1 (a b c d : Fin 8) (h0 : o a b d = true := by assumption) (h2 : o b c d = true := by assumption)
      (ho : a < b ∧ b < c ∧ c < d := by decide) : o a c d = true :=
    of_nf fun h => sig_101r a b c d ho h0 h h2
  have sig_101r_2 (a b c d : Fin 8) (h0 : o a b d = true := by assumption) (h1 : o a c d = false := by assumption)
      (ho : a < b ∧ b < c ∧ c < d := by decide) : o b c d = false :=
    of_nt fun h => sig_101r a b c d ho h0 h1 h
  have sig_11_abd_0 (a b c d : Fin 8) (h1 : o a b d = false := by assumption) (h2 : o b c d = true := by assumption)
      (ho : a < b ∧ b < c ∧ c < d := by decide) : o a b c = false :=
    of_nt fun h => sig_11_abd a b c d ho h h1 h2
  have sig_11_abd_1 (a b c d : Fin 8) (h0 : o a b c = true := by assumption) (h2 : o b c d = true := by assumption)
      (ho : a < b ∧ b < c ∧ c < d := by decide) : o a b d = true :=
    of_nf fun h => sig_11_abd a b c d ho h0 h h2
  have sig_11_abd_2 (a b c d : Fin 8) (h0 : o a b c = true := by assumption) (h1 : o a b d = false := by assumption)
      (ho : a < b ∧ b < c ∧ c < d := by decide) : o b c d = false :=
    of_nt fun h => sig_11_abd a b c d ho h0 h1 h
  have sig_11_acd_1 (a b c d : Fin 8) (h0 : o a b c = true := by assumption) (h2 : o b c d = true := by assumption)
      (ho : a < b ∧ b < c ∧ c < d := by decide) : o a c d = true :=
    of_nf fun h => sig_11_acd a b c d ho h0 h h2
  have M (a b c d e : Fin 8) (s1 s2 s3 : Bool) (h0 : o a b c = s1 := by assumption) (h1 : o a b d = s1 := by assumption) (h2 : o a b e = s1 := by assumption) (h3 : o a c d = s2 := by assumption) (h4 : o a c e = s2 := by assumption) (h5 : o b c d = s2 := by assumption) (h6 : o b c e = s2 := by assumption) (h7 : o a d e = s3 := by assumption) (h8 : o b d e = s3 := by assumption) (h9 : o c d e = s3 := by assumption)
      (ho : a < b ∧ b < c ∧ c < d ∧ d < e := by decide) : False :=
    no_mf5 a b c d e ho s1 s2 s3 h0 h1 h2 h3 h4 h5 h6 h7 h8 h9
  cases h012 : o 0 1 2
  ·
    have h123 := cap4_1 0 1 2 3
    have h124 := cap4_1 0 1 2 4
    have h125 := cap4_1 0 1 2 5
    have h126 := cap4_1 0 1 2 6
    have h127 := cap4_1 0 1 2 7
    cases h234 : o 2 3 4
    ·
      have h023 := cap4_0 0 2 3 4
      have h345 := cap4_1 2 3 4 5
      have h346 := cap4_1 2 3 4 6
      have h347 := cap4_1 2 3 4 7
      cases h134 : o 1 3 4
      ·
        have h013 := cap4_0 0 1 3 4
        cases h235 : o 2 3 5
        ·
          have h356 := cap4_1 2 3 5 6
          have h357 := cap4_1 2 3 5 7
          have h135 := cup5_1 0 1 3 5 6
          cases h245 : o 2 4 5
          ·
            have h024 := cap4_0 0 2 4 5
            have h456 := cap4_1 2 4 5 6
            have h457 := cap4_1 2 4 5 7
            have h034 := cup5_0 0 3 4 5 6
            have h567 := cup5_2 3 4 5 6 7
            have h056 := cap4_0 0 5 6 7
            have h156 := cap4_0 1 5 6 7
            have h256 := cap4_0 2 5 6 7
            cases h136 : o 1 3 6
            ·
              have h236 := sig_101r_2 1 2 3 6
              have h367 := cap4_1 1 3 6 7
              exact M 1 2 3 5 6 true false true
            ·
              have h016 := sig_11_abd_1 0 1 3 6
              have h036 := sig_11_acd_1 0 1 3 6
              have h026 := sig_101_1 0 2 3 6
              have h046 := sig_010_2 0 3 4 6
              have h146 := sig_010_2 1 3 4 6
              have h367 := cup5_2 0 1 3 6 7
              have h236 := cap4_0 2 3 6 7
              have h467 := sig_101r_2 3 4 6 7
              exact M 3 4 5 6 7 true true false
          ·
            have h145 := sig_101r_1 1 2 4 5
            have h456 := cup5_2 1 2 4 5 6
            have h457 := cup5_2 1 2 4 5 7
            exact M 1 2 3 4 5 true false true
        ·
          have h025 := sig_11_abd_1 0 2 3 5
          have h035 := sig_11_acd_1 0 2 3 5
          have h045 := sig_101r_1 0 3 4 5
          have h135 := sig_101r_1 1 2 3 5
          have h145 := sig_010_2 1 3 4 5
          have h245 := sig_010_2 2 3 4 5
          have h356 := cup5_2 0 1 3 5 6
          have h357 := cup5_2 0 1 3 5 7
          have h456 := cup5_2 1 2 4 5 6
          have h457 := cup5_2 1 2 4 5 7
          have h015 := sig_101_1 0 1 3 5
          have h567 := cap4_1 3 5 6 7
          have h156 := cup5_1 0 1 5 6 7
          have h256 := cup5_1 0 2 5 6 7
          cases h236 : o 2 3 6
          ·
            have h367 := cap4_1 2 3 6 7
            have h136 := cup5_1 0 1 3 6 7
            cases h467 : o 4 6 7
            ·
              have h046 := cap4_0 0 4 6 7
              have h146 := cap4_0 1 4 6 7
              have h246 := cap4_0 2 4 6 7
              exact M 1 2 3 4 6 true false true
            ·
              have h034 := cup5_0 0 3 4 6 7
              have h246 := cup5_1 1 2 4 6 7
              exact M 3 4 5 6 7 true false true
          ·
            have h026 := sig_11_abd_1 0 2 3 6
            have h036 := sig_11_acd_1 0 2 3 6
            have h046 := sig_101r_1 0 3 4 6
            have h136 := sig_101r_1 1 2 3 6
            have h146 := sig_010_2 1 3 4 6
            have h246 := sig_010_2 2 3 4 6
            have h367 := cup5_2 0 1 3 6 7
            have h467 := cup5_2 1 2 4 6 7
            exact M 1 2 3 5 6 true true false
      ·
        have h135 := sig_11_abd_1 1 3 4 5
        have h145 := sig_11_acd_1 1 3 4 5
        have h136 := sig_11_abd_1 1 3 4 6
        have h146 := sig_11_acd_1 1 3 4 6
        have h137 := sig_11_abd_1 1 3 4 7
        have h147 := sig_11_acd_1 1 3 4 7
        have h013 := cup5_0 0 1 3 4 5
        have h456 := cup5_2 1 3 4 5 6
        have h457 := cup5_2 1 3 4 5 7
        have h467 := cup5_2 1 3 4 6 7
        have h045 := cap4_0 0 4 5 6
        have h046 := cap4_0 0 4 6 7
        have h245 := cap4_0 2 4 5 6
        have h246 := cap4_0 2 4 6 7
        have h567 := cap4_1 4 5 6 7
        have h256 := cup5_1 1 2 5 6 7
        have h356 := cup5_1 1 3 5 6 7
        have h025 := cap4_0 0 2 5 6
        have h035 := cap4_0 0 3 5 6
        have h235 := cap4_0 2 3 5 6
        have h357 := cup5_2 0 2 3 5 7
        cases h156 : o 1 5 6
        ·
          have h015 := cap4_0 0 1 5 6
          exact M 1 2 4 5 6 true true false
        ·
          have h157 := sig_11_abd_1 1 5 6 7
          have h167 := sig_11_acd_1 1 5 6 7
          have h015 := cup5_0 0 1 5 6 7
          exact M 0 1 2 3 5 false true true
    ·
      have h134 := sig_101r_1 1 2 3 4
      have h345 := cup5_2 1 2 3 4 5
      have h346 := cup5_2 1 2 3 4 6
      have h347 := cup5_2 1 2 3 4 7
      have h034 := cap4_0 0 3 4 5
      have h456 := cap4_1 3 4 5 6
      have h457 := cap4_1 3 4 5 7
      have h467 := cap4_1 3 4 6 7
      have h245 := cup5_1 1 2 4 5 6
      have h246 := cup5_1 1 2 4 6 7
      have h024 := cap4_0 0 2 4 5
      cases h145 : o 1 4 5
      ·
        have h014 := cap4_0 0 1 4 5
        have h146 := cup5_1 0 1 4 6 7
        cases h235 : o 2 3 5
        ·
          have h023 := cap4_0 0 2 3 5
          have h356 := cap4_1 2 3 5 6
          have h357 := cap4_1 2 3 5 7
          cases h136 : o 1 3 6
          ·
            have h013 := cap4_0 0 1 3 6
            have h236 := sig_101r_2 1 2 3 6
            have h135 := sig_11_abd_0 1 3 5 6
            have h367 := cap4_1 1 3 6 7
            cases h567 : o 5 6 7
            ·
              have h056 := cap4_0 0 5 6 7
              have h156 := cap4_0 1 5 6 7
              have h256 := cap4_0 2 5 6 7
              exact M 1 2 3 5 6 true false true
            ·
              have h035 := cup5_0 0 3 5 6 7
              have h045 := cup5_0 0 4 5 6 7
              have h256 := cup5_1 1 2 5 6 7
              exact M 3 4 5 6 7 false true true
          ·
            have h156 := sig_101r_1 1 3 5 6
            cases h135 : o 1 3 5
            ·
              have h013 := cap4_0 0 1 3 5
              have h016 := sig_11_abd_1 0 1 3 6
              have h036 := sig_11_acd_1 0 1 3 6
              have h056 := sig_101r_1 0 1 5 6
              have h026 := sig_101_1 0 2 3 6
              have h367 := cup5_2 0 1 3 6 7
              have h236 := cap4_0 2 3 6 7
              have h567 := sig_101r_2 3 5 6 7
              exact M 1 2 3 4 6 true true false
            ·
              have h137 := sig_11_abd_1 1 3 5 7
              have h157 := sig_11_acd_1 1 3 5 7
              have h013 := cup5_0 0 1 3 5 6
              have h567 := cup5_2 1 3 5 6 7
              exact M 1 3 4 5 6 true false true
        ·
          have h135 := sig_101r_1 1 2 3 5
          have h356 := cup5_2 1 2 3 5 6
          have h357 := cup5_2 1 2 3 5 7
          exact M 1 2 3 4 5 true true false
      ·
        have h135 := sig_101_1 1 3 4 5
        have h146 := sig_11_abd_1 1 4 5 6
        have h156 := sig_11_acd_1 1 4 5 6
        have h147 := sig_11_abd_1 1 4 5 7
        have h157 := sig_11_acd_1 1 4 5 7
        have h167 := sig_101r_1 1 4 6 7
        have h014 := cup5_0 0 1 4 5 6
        have h567 := cup5_2 1 4 5 6 7
        have h013 := sig_101_0 0 1 3 4
        have h136 := cap4_1 0 1 3 6
        have h137 := cap4_1 0 1 3 7
        have h056 := cap4_0 0 5 6 7
        have h256 := cap4_0 2 5 6 7
        have h356 := cap4_0 3 5 6 7
        have h235 := cup5_1 1 2 3 5 6
        have h023 := cap4_0 0 2 3 5
        have h357 := cap4_1 2 3 5 7
        exact M 0 1 2 3 4 false true true
  ·
    cases h123 : o 1 2 3
    ·
      have h234 := cap4_1 1 2 3 4
      have h235 := cap4_1 1 2 3 5
      have h236 := cap4_1 1 2 3 6
      have h237 := cap4_1 1 2 3 7
      cases h023 : o 0 2 3
      ·
        cases h124 : o 1 2 4
        ·
          have h245 := cap4_1 1 2 4 5
          have h246 := cap4_1 1 2 4 6
          have h247 := cap4_1 1 2 4 7
          cases h024 : o 0 2 4
          ·
            cases h134 : o 1 3 4
            ·
              have h013 := cap4_0 0 1 3 4
              have h345 := cap4_1 1 3 4 5
              have h346 := cap4_1 1 3 4 6
              have h347 := cap4_1 1 3 4 7
              have h456 := cup5_2 2 3 4 5 6
              have h457 := cup5_2 2 3 4 5 7
              have h467 := cup5_2 2 3 4 6 7
              have h045 := cap4_0 0 4 5 6
              have h046 := cap4_0 0 4 6 7
              have h145 := cap4_0 1 4 5 6
              have h146 := cap4_0 1 4 6 7
              have h567 := cap4_1 4 5 6 7
              have h356 := cup5_1 2 3 5 6 7
              have h035 := cap4_0 0 3 5 6
              have h135 := cap4_0 1 3 5 6
              have h357 := cup5_2 0 1 3 5 7
              have h015 := sig_101_1 0 1 3 5
              have h156 := cup5_1 0 1 5 6 7
              cases h256 : o 2 5 6
              ·
                have h025 := cap4_0 0 2 5 6
                have h125 := cap4_0 1 2 5 6
                have h257 := cup5_2 0 1 2 5 7
                exact M 2 3 4 5 6 true true false
              ·
                have h126 := sig_101r_0 1 2 5 6
                have h125 := sig_11_abd_0 1 2 5 6
                have h257 := cap4_1 1 2 5 7
                have h267 := cap4_1 1 2 6 7
                have h025 := cup5_0 0 2 5 6 7
                exact M 0 1 2 3 5 true false true
            ·
              cases h034 : o 0 3 4
              ·
                have h014 := sig_101r_0 0 1 3 4
                have h013 := sig_11_abd_0 0 1 3 4
                have h135 := cap4_1 0 1 3 5
                have h136 := cap4_1 0 1 3 6
                have h137 := cap4_1 0 1 3 7
                have h145 := cap4_1 0 1 4 5
                have h146 := cap4_1 0 1 4 6
                have h147 := cap4_1 0 1 4 7
                have h345 := cap4_1 0 3 4 5
                have h346 := cap4_1 0 3 4 6
                have h347 := cap4_1 0 3 4 7
                have h456 := cup5_2 1 3 4 5 6
                have h457 := cup5_2 1 3 4 5 7
                have h467 := cup5_2 1 3 4 6 7
                have h045 := cap4_0 0 4 5 6
                have h046 := cap4_0 0 4 6 7
                have h567 := cap4_1 4 5 6 7
                have h356 := cup5_1 1 3 5 6 7
                have h035 := cap4_0 0 3 5 6
                cases h256 : o 2 5 6
                ·
                  have h025 := cap4_0 0 2 5 6
                  have h125 := cap4_0 1 2 5 6
                  have h257 := cup5_2 0 1 2 5 7
                  exact M 2 3 4 5 6 true true false
                ·
                  have h257 := sig_11_abd_1 2 5 6 7
                  have h267 := sig_11_acd_1 2 5 6 7
                  have h125 := cup5_1 0 1 2 5 6
                  have h126 := cup5_1 0 1 2 6 7
                  have h025 := cup5_0 0 2 5 6 7
                  exact M 1 2 3 4 5 false true true
              ·
                cases h013 : o 0 1 3
                ·
                  have h135 := cap4_1 0 1 3 5
                  have h136 := cap4_1 0 1 3 6
                  have h137 := cap4_1 0 1 3 7
                  cases h345 : o 3 4 5
                  ·
                    have h456 := cap4_1 3 4 5 6
                    have h457 := cap4_1 3 4 5 7
                    have h567 := cup5_2 2 4 5 6 7
                    have h056 := cap4_0 0 5 6 7
                    have h156 := cap4_0 1 5 6 7
                    have h256 := sig_101r_1 2 4 5 6
                    have h257 := sig_101r_1 2 4 5 7
                    have h356 := cap4_0 3 5 6 7
                    have h125 := cup5_1 0 1 2 5 6
                    cases h126 : o 1 2 6
                    ·
                      have h267 := cap4_1 1 2 6 7
                      exact M 1 2 3 5 6 false true true
                    ·
                      have h016 := sig_11_abd_1 0 1 2 6
                      have h026 := sig_11_acd_1 0 1 2 6
                      have h036 := sig_010_2 0 1 3 6
                      have h046 := sig_010_2 0 2 4 6
                      have h146 := sig_010_2 1 2 4 6
                      have h267 := cup5_2 0 1 2 6 7
                      have h367 := sig_101r_2 2 3 6 7
                      have h467 := sig_101r_2 2 4 6 7
                      have h346 := cap4_0 3 4 6 7
                      exact M 2 4 5 6 7 true true false
                  ·
                    have h035 := sig_11_abd_1 0 3 4 5
                    have h045 := sig_11_acd_1 0 3 4 5
                    have h145 := sig_101r_1 1 3 4 5
                    have h456 := cup5_2 0 3 4 5 6
                    have h457 := cup5_2 0 3 4 5 7
                    have h567 := cap4_1 4 5 6 7
                    have h356 := cup5_1 0 3 5 6 7
                    cases h125 : o 1 2 5
                    ·
                      have h256 := cap4_1 1 2 5 6
                      have h257 := cap4_1 1 2 5 7
                      have h267 := sig_101r_1 2 5 6 7
                      have h126 := cup5_1 0 1 2 6 7
                      have h025 := cup5_0 0 2 5 6 7
                      exact M 0 2 3 4 5 false true true
                    ·
                      have h015 := sig_11_abd_1 0 1 2 5
                      have h025 := sig_11_acd_1 0 1 2 5
                      have h256 := cup5_2 0 1 2 5 6
                      have h257 := cup5_2 0 1 2 5 7
                      have h156 := cup5_1 0 1 5 6 7
                      have h357 := sig_101r_2 2 3 5 7
                      cases h346 : o 3 4 6
                      ·
                        have h467 := cap4_1 3 4 6 7
                        have h267 := sig_101r_1 2 4 6 7
                        have h126 := cup5_1 0 1 2 6 7
                        exact M 2 4 5 6 7 true false true
                      ·
                        have h036 := sig_11_abd_1 0 3 4 6
                        have h046 := sig_11_acd_1 0 3 4 6
                        have h146 := sig_101r_1 1 3 4 6
                        have h467 := cup5_2 0 3 4 6 7
                        exact M 1 3 4 5 6 true true false
                ·
                  have h014 := sig_101_1 0 1 3 4
                  have h345 := cup5_2 0 1 3 4 5
                  have h346 := cup5_2 0 1 3 4 6
                  have h347 := cup5_2 0 1 3 4 7
                  exact M 0 1 2 3 4 true false true
          ·
            have h014 := sig_101_1 0 1 2 4
            have h034 := sig_010_2 0 2 3 4
            have h025 := sig_11_abd_1 0 2 4 5
            have h045 := sig_11_acd_1 0 2 4 5
            have h026 := sig_11_abd_1 0 2 4 6
            have h046 := sig_11_acd_1 0 2 4 6
            have h027 := sig_11_abd_1 0 2 4 7
            have h047 := sig_11_acd_1 0 2 4 7
            have h035 := sig_101_1 0 3 4 5
            have h036 := sig_101_1 0 3 4 6
            have h037 := sig_101_1 0 3 4 7
            have h456 := cup5_2 0 2 4 5 6
            have h457 := cup5_2 0 2 4 5 7
            have h467 := cup5_2 0 2 4 6 7
            have h015 := sig_101_1 0 1 2 5
            have h016 := sig_101_1 0 1 2 6
            have h017 := sig_101_1 0 1 2 7
            have h145 := cap4_0 1 4 5 6
            have h146 := cap4_0 1 4 6 7
            have h345 := cap4_0 3 4 5 6
            have h346 := cap4_0 3 4 6 7
            have h567 := cap4_1 4 5 6 7
            have h156 := cup5_1 0 1 5 6 7
            have h256 := cup5_1 0 2 5 6 7
            have h356 := cup5_1 0 3 5 6 7
            exact M 2 3 4 5 6 true true false
        ·
          have h014 := sig_11_abd_1 0 1 2 4
          have h024 := sig_11_acd_1 0 1 2 4
          have h034 := sig_010_2 0 2 3 4
          have h134 := sig_010_2 1 2 3 4
          have h245 := cup5_2 0 1 2 4 5
          have h246 := cup5_2 0 1 2 4 6
          have h247 := cup5_2 0 1 2 4 7
          have h345 := sig_101r_2 2 3 4 5
          have h346 := sig_101r_2 2 3 4 6
          have h347 := sig_101r_2 2 3 4 7
          have h456 := cap4_1 2 4 5 6
          have h457 := cap4_1 2 4 5 7
          have h467 := cap4_1 2 4 6 7
          have h145 := cup5_1 0 1 4 5 6
          have h146 := cup5_1 0 1 4 6 7
          cases h356 : o 3 5 6
          ·
            have h035 := cap4_0 0 3 5 6
            have h135 := cap4_0 1 3 5 6
            have h567 := cap4_1 3 5 6 7
            have h045 := cup5_0 0 4 5 6 7
            cases h257 : o 2 5 7
            ·
              have h025 := cap4_0 0 2 5 7
              have h125 := cap4_0 1 2 5 7
              have h357 := sig_101r_2 2 3 5 7
              have h256 := sig_11_abd_0 2 5 6 7
              have h015 := sig_101_1 0 1 2 5
              have h156 := cup5_1 0 1 5 6 7
              exact M 0 1 2 4 5 true true false
            ·
              have h267 := sig_101r_1 2 5 6 7
              have h125 := cup5_1 0 1 2 5 7
              have h126 := cup5_1 0 1 2 6 7
              have h256 := cap4_1 1 2 5 6
              have h025 := cup5_0 0 2 5 6 7
              exact M 2 4 5 6 7 false true true
          ·
            have h256 := sig_101r_1 2 3 5 6
            have h125 := cup5_1 0 1 2 5 6
            have h567 := cup5_2 2 3 5 6 7
            exact M 2 3 4 5 6 true false true
      ·
        have h013 := sig_101_1 0 1 2 3
        have h024 := sig_11_abd_1 0 2 3 4
        have h034 := sig_11_acd_1 0 2 3 4
        have h025 := sig_11_abd_1 0 2 3 5
        have h035 := sig_11_acd_1 0 2 3 5
        have h026 := sig_11_abd_1 0 2 3 6
        have h036 := sig_11_acd_1 0 2 3 6
        have h027 := sig_11_abd_1 0 2 3 7
        have h037 := sig_11_acd_1 0 2 3 7
        have h345 := cup5_2 0 2 3 4 5
        have h346 := cup5_2 0 2 3 4 6
        have h347 := cup5_2 0 2 3 4 7
        have h356 := cup5_2 0 2 3 5 6
        have h357 := cup5_2 0 2 3 5 7
        have h367 := cup5_2 0 2 3 6 7
        have h014 := sig_101_1 0 1 2 4
        have h015 := sig_101_1 0 1 2 5
        have h016 := sig_101_1 0 1 2 6
        have h017 := sig_101_1 0 1 2 7
        have h134 := cap4_0 1 3 4 5
        have h135 := cap4_0 1 3 5 6
        have h136 := cap4_0 1 3 6 7
        have h456 := cap4_1 3 4 5 6
        have h457 := cap4_1 3 4 5 7
        have h467 := cap4_1 3 4 6 7
        have h567 := cap4_1 3 5 6 7
        have h145 := cup5_1 0 1 4 5 6
        have h146 := cup5_1 0 1 4 6 7
        have h156 := cup5_1 0 1 5 6 7
        have h245 := cup5_1 0 2 4 5 6
        have h246 := cup5_1 0 2 4 6 7
        have h256 := cup5_1 0 2 5 6 7
        have h045 := cup5_0 0 4 5 6 7
        exact M 0 1 3 4 5 true true false
    ·
      have h013 := sig_11_abd_1 0 1 2 3
      have h023 := sig_11_acd_1 0 1 2 3
      have h234 := cup5_2 0 1 2 3 4
      have h235 := cup5_2 0 1 2 3 5
      have h236 := cup5_2 0 1 2 3 6
      have h237 := cup5_2 0 1 2 3 7
      have h345 := cap4_1 2 3 4 5
      have h346 := cap4_1 2 3 4 6
      have h347 := cap4_1 2 3 4 7
      have h356 := cap4_1 2 3 5 6
      have h357 := cap4_1 2 3 5 7
      have h367 := cap4_1 2 3 6 7
      have h134 := cup5_1 0 1 3 4 5
      have h135 := cup5_1 0 1 3 5 6
      have h136 := cup5_1 0 1 3 6 7
      cases h137 : o 1 3 7
      ·
        cases h124 : o 1 2 4
        ·
          have h245 := cap4_1 1 2 4 5
          have h246 := cap4_1 1 2 4 6
          have h247 := cap4_1 1 2 4 7
          cases h456 : o 4 5 6
          ·
            have h045 := cap4_0 0 4 5 6
            have h145 := cap4_0 1 4 5 6
            have h567 := cap4_1 4 5 6 7
            have h035 := cup5_0 0 3 5 6 7
            have h034 := sig_101_0 0 3 4 5
            cases h257 : o 2 5 7
            ·
              have h025 := cap4_0 0 2 5 7
              have h125 := cap4_0 1 2 5 7
              have h457 := sig_101r_2 2 4 5 7
              have h256 := sig_11_abd_0 2 5 6 7
              have h015 := sig_101_1 0 1 2 5
              have h156 := cup5_1 0 1 5 6 7
              exact M 0 1 2 3 5 true true false
            ·
              have h267 := sig_101r_1 2 5 6 7
              have h125 := cup5_1 0 1 2 5 7
              have h126 := cup5_1 0 1 2 6 7
              have h256 := cap4_1 1 2 5 6
              have h025 := cup5_0 0 2 5 6 7
              exact M 2 3 5 6 7 false true true
          ·
            have h256 := sig_101r_1 2 4 5 6
            have h125 := cup5_1 0 1 2 5 6
            have h024 := cup5_0 0 2 4 5 6
            have h034 := cup5_0 0 3 4 5 6
            have h567 := cup5_2 2 4 5 6 7
            exact M 2 3 4 5 6 false true true
        ·
          have h014 := sig_11_abd_1 0 1 2 4
          have h024 := sig_11_acd_1 0 1 2 4
          have h245 := cup5_2 0 1 2 4 5
          have h246 := cup5_2 0 1 2 4 6
          have h247 := cup5_2 0 1 2 4 7
          have h456 := cap4_1 2 4 5 6
          have h457 := cap4_1 2 4 5 7
          have h467 := cap4_1 2 4 6 7
          have h145 := cup5_1 0 1 4 5 6
          have h146 := cup5_1 0 1 4 6 7
          have h034 := cup5_0 0 3 4 5 6
          have h567 := cup5_2 3 4 5 6 7
          exact M 0 1 2 3 4 true true false
      ·
        have h017 := sig_11_abd_1 0 1 3 7
        have h037 := sig_11_acd_1 0 1 3 7
        have h027 := sig_101_1 0 2 3 7
        have h047 := sig_101r_1 0 3 4 7
        have h057 := sig_101r_1 0 3 5 7
        have h067 := sig_101r_1 0 3 6 7
        have h127 := sig_101_1 1 2 3 7
        have h147 := sig_010_2 1 3 4 7
        have h157 := sig_010_2 1 3 5 7
        have h167 := sig_010_2 1 3 6 7
        cases h124 : o 1 2 4
        ·
          have h245 := cap4_1 1 2 4 5
          have h246 := cap4_1 1 2 4 6
          have h247 := cap4_1 1 2 4 7
          cases h457 : o 4 5 7
          ·
            have h045 := cap4_0 0 4 5 7
            have h145 := cap4_0 1 4 5 7
            cases h456 : o 4 5 6
            ·
              have h567 := cap4_1 4 5 6 7
              have h035 := cup5_0 0 3 5 6 7
              have h034 := sig_101_0 0 3 4 5
              cases h015 : o 0 1 5
              ·
                have h025 := sig_101_2 0 1 2 5
                have h125 := sig_11_abd_2 0 1 2 5
                have h014 := sig_101_0 0 1 4 5
                have h146 := cap4_1 0 1 4 6
                have h156 := cap4_1 0 1 5 6
                have h024 := sig_101_0 0 2 4 5
                have h256 := cap4_1 0 2 5 6
                have h257 := cap4_1 0 2 5 7
                have h267 := sig_101r_1 2 5 6 7
                have h126 := cup5_1 0 1 2 6 7
                exact M 2 3 5 6 7 false true true
              ·
                have h156 := cup5_1 0 1 5 6 7
                cases h025 : o 0 2 5
                ·
                  have h125 := sig_101r_2 0 1 2 5
                  have h024 := sig_101_0 0 2 4 5
                  have h256 := cap4_1 0 2 5 6
                  have h257 := cap4_1 0 2 5 7
                  have h126 := sig_010_1 1 2 5 6
                  have h267 := cap4_1 1 2 6 7
                  exact M 2 3 5 6 7 false true true
                ·
                  have h256 := cup5_1 0 2 5 6 7
                  have h125 := cap4_0 1 2 5 6
                  have h257 := cup5_2 0 1 2 5 7
                  exact M 0 1 2 3 5 true true false
            ·
              have h046 := sig_11_abd_1 0 4 5 6
              have h056 := sig_11_acd_1 0 4 5 6
              have h146 := sig_11_abd_1 1 4 5 6
              have h156 := sig_11_acd_1 1 4 5 6
              have h256 := sig_101r_1 2 4 5 6
              have h467 := sig_101_2 4 5 6 7
              have h567 := sig_11_abd_2 4 5 6 7
              have h125 := cup5_1 0 1 2 5 6
              have h014 := cup5_0 0 1 4 5 6
              have h024 := cup5_0 0 2 4 5 6
              have h034 := cup5_0 0 3 4 5 6
              exact M 1 3 4 5 6 false true true
          ·
            have h257 := sig_101r_1 2 4 5 7
            have h125 := cup5_1 0 1 2 5 7
            have h024 := cup5_0 0 2 4 5 7
            have h034 := cup5_0 0 3 4 5 7
            exact M 2 3 4 5 7 false true true
        ·
          have h014 := sig_11_abd_1 0 1 2 4
          have h024 := sig_11_acd_1 0 1 2 4
          have h245 := cup5_2 0 1 2 4 5
          have h246 := cup5_2 0 1 2 4 6
          have h247 := cup5_2 0 1 2 4 7
          have h456 := cap4_1 2 4 5 6
          have h457 := cap4_1 2 4 5 7
          have h467 := cap4_1 2 4 6 7
          have h145 := cup5_1 0 1 4 5 6
          have h146 := cup5_1 0 1 4 6 7
          have h034 := cup5_0 0 3 4 5 6
          have h567 := cup5_2 3 4 5 6 7
          exact M 0 1 2 3 4 true true false

private lemma exists_sorted_fin8 (Q : Finset (ℝ × ℝ)) (hcard : Q.card = 8)
    (hinj : Set.InjOn Prod.fst (Q : Set (ℝ × ℝ))) :
    ∃ p : Fin 8 → ℝ × ℝ, (∀ i, p i ∈ Q) ∧ StrictMono (fun i => (p i).1) := by
  let Xs : Finset ℝ := Q.image Prod.fst
  have hXcard : Xs.card = 8 := by
    rw [card_image_of_injOn hinj, hcard]
  let e : Fin 8 ≃o Xs := Xs.orderIsoOfFin hXcard
  have hmem : ∀ i : Fin 8, (e i : ℝ) ∈ Q.image Prod.fst := fun i => (e i).2
  choose p hpQ hpfst using fun i => mem_image.1 (hmem i)
  refine ⟨p, hpQ, ?_⟩
  intro i j hij
  dsimp only
  rw [hpfst i, hpfst j]
  exact e.strictMono hij

private theorem prove_h1 : OMA.R_Erdos107_erdos_107_R1_H1_R2_H2_R1.H1 := by
  intro Q hcard hinj hgp hnocap
  obtain ⟨p, hpQ, hmono⟩ := exists_sorted_fin8 Q hcard hinj
  have hp_inj : Function.Injective p := fun i j hij =>
    hmono.injective (congrArg Prod.fst hij)
  let o : Fin 8 → Fin 8 → Fin 8 → Bool :=
    fun i j k => decide (0 < orient (p i) (p j) (p k))
  have ho_pos : ∀ {i j k : Fin 8}, i < j → j < k →
      o i j k = true → 0 < orient (p i) (p j) (p k) := by
    intro i j k _ _ h
    exact of_decide_eq_true h
  have ho_neg : ∀ {i j k : Fin 8}, i < j → j < k →
      o i j k = false → orient (p i) (p j) (p k) < 0 := by
    intro i j k hij hjk h
    have hle : ¬ 0 < orient (p i) (p j) (p k) := of_decide_eq_false h
    have hne : orient (p i) (p j) (p k) ≠ 0 :=
      hgp (p i) (hpQ i) (p j) (hpQ j) (p k) (hpQ k) (hmono hij) (hmono hjk)
    exact lt_of_le_of_ne (not_lt.1 hle) hne
  by_contra hno5
  apply signotope_core o
  · intro a b c d ⟨hab, hbc, hcd⟩ h1 h2 h3
    have hlt := neg_of_neg_neg
      (sub_pos.2 (hmono (hab.trans hbc)))
      (sub_pos.2 (hmono (hab.trans (hbc.trans hcd))))
      (sub_pos.2 (hmono hab))
      (id_abd_from_abc_acd (p a) (p b) (p c) (p d))
      (ho_neg hab hbc h1) (ho_neg (hab.trans hbc) hcd h3)
    linarith [ho_pos hab (hbc.trans hcd) h2]
  · intro a b c d ⟨hab, hbc, hcd⟩ h1 h2 h3
    have hgt := pos_of_pos_pos
      (sub_pos.2 (hmono (hab.trans hbc)))
      (sub_pos.2 (hmono (hab.trans (hbc.trans hcd))))
      (sub_pos.2 (hmono hab))
      (id_abd_from_abc_acd (p a) (p b) (p c) (p d))
      (ho_pos hab hbc h1) (ho_pos (hab.trans hbc) hcd h3)
    linarith [ho_neg hab (hbc.trans hcd) h2]
  · intro a b c d ⟨hab, hbc, hcd⟩ h1 h2 h3
    have hgt := pos_of_pos_pos
      (sub_pos.2 (hmono (hbc.trans hcd)))
      (sub_pos.2 (hmono hcd))
      (sub_pos.2 (hmono (hab.trans (hbc.trans hcd))))
      (id_acd_from_abd_bcd (p a) (p b) (p c) (p d))
      (ho_pos hab (hbc.trans hcd) h1) (ho_pos hbc hcd h3)
    linarith [ho_neg (hab.trans hbc) hcd h2]
  · intro a b c d ⟨hab, hbc, hcd⟩ h1 h2 h3
    have hgt := pos_of_pos_pos
      (sub_pos.2 (hmono hbc))
      (sub_pos.2 (hmono (hbc.trans hcd)))
      (sub_pos.2 (hmono hab))
      (id_abd (p a) (p b) (p c) (p d))
      (ho_pos hab hbc h1) (ho_pos hbc hcd h3)
    linarith [ho_neg hab (hbc.trans hcd) h2]
  · intro a b c d ⟨hab, hbc, hcd⟩ h1 h2 h3
    have hgt := pos_of_pos_pos
      (sub_pos.2 (hmono hbc))
      (sub_pos.2 (hmono (hab.trans hbc)))
      (sub_pos.2 (hmono hcd))
      (id_acd (p a) (p b) (p c) (p d))
      (ho_pos hbc hcd h3) (ho_pos hab hbc h1)
    linarith [ho_neg (hab.trans hbc) hcd h2]
  · intro a b c d ⟨hab, hbc, hcd⟩ h1 h2
    have h_abc : orient (p a) (p b) (p c) < 0 := ho_neg hab hbc h1
    have h_bcd : orient (p b) (p c) (p d) < 0 := ho_neg hbc hcd h2
    have h_abd : orient (p a) (p b) (p d) < 0 :=
      neg_of_neg_neg (sub_pos.2 (hmono hbc)) (sub_pos.2 (hmono (hbc.trans hcd)))
        (sub_pos.2 (hmono hab)) (id_abd (p a) (p b) (p c) (p d)) h_abc h_bcd
    have h_acd : orient (p a) (p c) (p d) < 0 :=
      neg_of_neg_neg (sub_pos.2 (hmono hbc)) (sub_pos.2 (hmono (hab.trans hbc)))
        (sub_pos.2 (hmono hcd)) (id_acd (p a) (p b) (p c) (p d)) h_bcd h_abc
    apply hnocap
    let idx : Finset (Fin 8) := {a, b, c, d}
    refine ⟨idx.image p, ?_, ?_, ?_⟩
    · intro x hx
      rcases mem_image.1 hx with ⟨i, _, rfl⟩
      exact hpQ i
    · rw [card_image_of_injective _ hp_inj]
      have hne_ab : a ≠ b := hab.ne
      have hne_ac : a ≠ c := (hab.trans hbc).ne
      have hne_ad : a ≠ d := (hab.trans (hbc.trans hcd)).ne
      have hne_bc : b ≠ c := hbc.ne
      have hne_bd : b ≠ d := (hbc.trans hcd).ne
      have hne_cd : c ≠ d := hcd.ne
      simp [idx, hne_ab, hne_ac, hne_ad, hne_bc, hne_bd, hne_cd]
    · intro x hx y hy z hz hxy hyz
      rcases mem_image.1 hx with ⟨i, hi, rfl⟩
      rcases mem_image.1 hy with ⟨j, hj, rfl⟩
      rcases mem_image.1 hz with ⟨k, hk, rfl⟩
      have hij : i < j := hmono.lt_iff_lt.1 hxy
      have hjk : j < k := hmono.lt_iff_lt.1 hyz
      simp only [idx, mem_insert, mem_singleton] at hi hj hk
      rcases hi with rfl | rfl | rfl | rfl <;>
        rcases hj with rfl | rfl | rfl | rfl <;>
        rcases hk with rfl | rfl | rfl | rfl <;>
        first | exact h_abc | exact h_abd | exact h_acd | exact h_bcd | omega
  · intro a b c d e ⟨hab, hbc, hcd, hde⟩ h1 h2 h3
    have h_abc : 0 < orient (p a) (p b) (p c) := ho_pos hab hbc h1
    have h_bcd : 0 < orient (p b) (p c) (p d) := ho_pos hbc hcd h2
    have h_cde : 0 < orient (p c) (p d) (p e) := ho_pos hcd hde h3
    have h_abd : 0 < orient (p a) (p b) (p d) :=
      pos_of_pos_pos (sub_pos.2 (hmono hbc)) (sub_pos.2 (hmono (hbc.trans hcd)))
        (sub_pos.2 (hmono hab)) (id_abd (p a) (p b) (p c) (p d)) h_abc h_bcd
    have h_acd : 0 < orient (p a) (p c) (p d) :=
      pos_of_pos_pos (sub_pos.2 (hmono hbc)) (sub_pos.2 (hmono (hab.trans hbc)))
        (sub_pos.2 (hmono hcd)) (id_acd (p a) (p b) (p c) (p d)) h_bcd h_abc
    have h_bce : 0 < orient (p b) (p c) (p e) :=
      pos_of_pos_pos (sub_pos.2 (hmono hcd)) (sub_pos.2 (hmono (hcd.trans hde)))
        (sub_pos.2 (hmono hbc)) (id_abd (p b) (p c) (p d) (p e)) h_bcd h_cde
    have h_bde : 0 < orient (p b) (p d) (p e) :=
      pos_of_pos_pos (sub_pos.2 (hmono hcd)) (sub_pos.2 (hmono (hbc.trans hcd)))
        (sub_pos.2 (hmono hde)) (id_acd (p b) (p c) (p d) (p e)) h_cde h_bcd
    have h_abe : 0 < orient (p a) (p b) (p e) :=
      pos_of_pos_pos (sub_pos.2 (hmono hbc)) (sub_pos.2 (hmono (hbc.trans (hcd.trans hde))))
        (sub_pos.2 (hmono hab)) (id_abd (p a) (p b) (p c) (p e)) h_abc h_bce
    have h_ace : 0 < orient (p a) (p c) (p e) :=
      pos_of_pos_pos (sub_pos.2 (hmono hbc)) (sub_pos.2 (hmono (hab.trans hbc)))
        (sub_pos.2 (hmono (hcd.trans hde))) (id_acd (p a) (p b) (p c) (p e)) h_bce h_abc
    have h_ade : 0 < orient (p a) (p d) (p e) :=
      pos_of_pos_pos (sub_pos.2 (hmono hcd)) (sub_pos.2 (hmono (hab.trans (hbc.trans hcd))))
        (sub_pos.2 (hmono hde)) (id_acd (p a) (p c) (p d) (p e)) h_cde h_acd
    apply hno5
    let idx : Finset (Fin 8) := {a, b, c, d, e}
    refine ⟨idx.image p, ?_, ?_, ?_⟩
    · intro x hx
      rcases mem_image.1 hx with ⟨i, _, rfl⟩
      exact hpQ i
    · rw [card_image_of_injective _ hp_inj]
      have h12 : a ≠ b := hab.ne
      have h13 : a ≠ c := (hab.trans hbc).ne
      have h14 : a ≠ d := (hab.trans (hbc.trans hcd)).ne
      have h15 : a ≠ e := (hab.trans (hbc.trans (hcd.trans hde))).ne
      have h23 : b ≠ c := hbc.ne
      have h24 : b ≠ d := (hbc.trans hcd).ne
      have h25 : b ≠ e := (hbc.trans (hcd.trans hde)).ne
      have h34 : c ≠ d := hcd.ne
      have h35 : c ≠ e := (hcd.trans hde).ne
      have h45 : d ≠ e := hde.ne
      simp [idx, h12, h13, h14, h15, h23, h24, h25, h34, h35, h45]
    · intro y hy ⟨⟨x, hx, z, hz, hxy, hyz, hneg⟩, _⟩
      rcases mem_image.1 hx with ⟨i, hi, rfl⟩
      rcases mem_image.1 hy with ⟨j, hj, rfl⟩
      rcases mem_image.1 hz with ⟨k, hk, rfl⟩
      have hij : i < j := hmono.lt_iff_lt.1 hxy
      have hjk : j < k := hmono.lt_iff_lt.1 hyz
      simp only [idx, mem_insert, mem_singleton] at hi hj hk
      have hpos : 0 < orient (p i) (p j) (p k) := by
        rcases hi with rfl | rfl | rfl | rfl | rfl <;>
          rcases hj with rfl | rfl | rfl | rfl | rfl <;>
          rcases hk with rfl | rfl | rfl | rfl | rfl <;>
          first | exact h_abc | exact h_abd | exact h_abe | exact h_acd | exact h_ace |
                  exact h_ade | exact h_bcd | exact h_bce | exact h_bde | exact h_cde | omega
      exact not_lt_of_ge hpos.le hneg
  · intro a b c d e ⟨hab, hbc, hcd, hde⟩ s1 s2 s3
      h_abc h_abd h_abe h_acd h_ace h_bcd h_bce h_ade h_bde h_cde
    apply hno5
    let idx : Finset (Fin 8) := {a, b, c, d, e}
    refine ⟨idx.image p, ?_, ?_, ?_⟩
    · intro x hx
      rcases mem_image.1 hx with ⟨i, _, rfl⟩
      exact hpQ i
    · rw [card_image_of_injective _ hp_inj]
      have h12 : a ≠ b := hab.ne
      have h13 : a ≠ c := (hab.trans hbc).ne
      have h14 : a ≠ d := (hab.trans (hbc.trans hcd)).ne
      have h15 : a ≠ e := (hab.trans (hbc.trans (hcd.trans hde))).ne
      have h23 : b ≠ c := hbc.ne
      have h24 : b ≠ d := (hbc.trans hcd).ne
      have h25 : b ≠ e := (hbc.trans (hcd.trans hde)).ne
      have h34 : c ≠ d := hcd.ne
      have h35 : c ≠ e := (hcd.trans hde).ne
      have h45 : d ≠ e := hde.ne
      simp [idx, h12, h13, h14, h15, h23, h24, h25, h34, h35, h45]
    · intro y hy ⟨⟨x1, hx1, z1, hz1, hx1y, hyz1, hneg⟩, ⟨x2, hx2, z2, hz2, hx2y, hyz2, hpos⟩⟩
      rcases mem_image.1 hy with ⟨j, hj, rfl⟩
      rcases mem_image.1 hx1 with ⟨i1, hi1, rfl⟩
      rcases mem_image.1 hz1 with ⟨k1, hk1, rfl⟩
      rcases mem_image.1 hx2 with ⟨i2, hi2, rfl⟩
      rcases mem_image.1 hz2 with ⟨k2, hk2, rfl⟩
      have hi1j : i1 < j := hmono.lt_iff_lt.1 hx1y
      have hjk1 : j < k1 := hmono.lt_iff_lt.1 hyz1
      have hi2j : i2 < j := hmono.lt_iff_lt.1 hx2y
      have hjk2 : j < k2 := hmono.lt_iff_lt.1 hyz2
      have ho1 : o i1 j k1 = false := decide_eq_false (not_lt.2 hneg.le)
      have ho2 : o i2 j k2 = true := decide_eq_true hpos
      simp only [idx, mem_insert, mem_singleton] at hj hi1 hk1 hi2 hk2
      rcases hj with rfl | rfl | rfl | rfl | rfl
      · rcases hi1 with rfl | rfl | rfl | rfl | rfl <;> omega
      · have hs1_1 : o i1 j k1 = s1 := by
          rcases hi1 with rfl | rfl | rfl | rfl | rfl <;>
            rcases hk1 with rfl | rfl | rfl | rfl | rfl <;>
            first | exact h_abc | exact h_abd | exact h_abe | omega
        have hs1_2 : o i2 j k2 = s1 := by
          rcases hi2 with rfl | rfl | rfl | rfl | rfl <;>
            rcases hk2 with rfl | rfl | rfl | rfl | rfl <;>
            first | exact h_abc | exact h_abd | exact h_abe | omega
        rw [ho1] at hs1_1; rw [ho2] at hs1_2; exact Bool.false_ne_true (hs1_1.trans hs1_2.symm)
      · have hs2_1 : o i1 j k1 = s2 := by
          rcases hi1 with rfl | rfl | rfl | rfl | rfl <;>
            rcases hk1 with rfl | rfl | rfl | rfl | rfl <;>
            first | exact h_acd | exact h_ace | exact h_bcd | exact h_bce | omega
        have hs2_2 : o i2 j k2 = s2 := by
          rcases hi2 with rfl | rfl | rfl | rfl | rfl <;>
            rcases hk2 with rfl | rfl | rfl | rfl | rfl <;>
            first | exact h_acd | exact h_ace | exact h_bcd | exact h_bce | omega
        rw [ho1] at hs2_1; rw [ho2] at hs2_2; exact Bool.false_ne_true (hs2_1.trans hs2_2.symm)
      · have hs3_1 : o i1 j k1 = s3 := by
          rcases hi1 with rfl | rfl | rfl | rfl | rfl <;>
            rcases hk1 with rfl | rfl | rfl | rfl | rfl <;>
            first | exact h_ade | exact h_bde | exact h_cde | omega
        have hs3_2 : o i2 j k2 = s3 := by
          rcases hi2 with rfl | rfl | rfl | rfl | rfl <;>
            rcases hk2 with rfl | rfl | rfl | rfl | rfl <;>
            first | exact h_ade | exact h_bde | exact h_cde | omega
        rw [ho1] at hs3_1; rw [ho2] at hs3_2; exact Bool.false_ne_true (hs3_1.trans hs3_2.symm)
      · rcases hk1 with rfl | rfl | rfl | rfl | rfl <;> omega

end OMA.P_Erdos107_R1_H1_R2_H2_R1_H1

theorem OMA.solution : OMA.R_Erdos107_erdos_107_R1_H1_R2_H2_R1.H1 :=
  OMA.P_Erdos107_R1_H1_R2_H2_R1_H1.prove_h1
