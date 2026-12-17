import OMAStatements.S_mo_272771
import Mathlib
open Function
open Filter
open Finset

namespace OMA.MO272771

open Real

/-- `t ↦ t * exp (-t)` is convex on `[2, ∞)`. -/
theorem phi_convex : ConvexOn ℝ (Set.Ici (2 : ℝ)) (fun t : ℝ => t * exp (-t)) := by
  have h1 : ∀ t : ℝ, HasDerivAt (fun t : ℝ => t * exp (-t)) ((1 - t) * exp (-t)) t := by
    intro t
    have := (hasDerivAt_id' t).fun_mul (hasDerivAt_neg' t).exp
    exact this.congr_deriv (by ring)
  have h2 : ∀ t : ℝ,
      HasDerivAt (fun t : ℝ => (1 - t) * exp (-t)) ((t - 2) * exp (-t)) t := by
    intro t
    have := ((hasDerivAt_id' t).const_sub 1).fun_mul (hasDerivAt_neg' t).exp
    exact this.congr_deriv (by ring)
  have hd : deriv (fun t : ℝ => t * exp (-t)) = fun t => (1 - t) * exp (-t) :=
    funext fun t => (h1 t).deriv
  apply convexOn_of_deriv2_nonneg (convex_Ici 2)
  · exact fun t _ => (h1 t).continuousAt.continuousWithinAt
  · exact fun t _ => (h1 t).differentiableAt.differentiableWithinAt
  · rw [hd]; exact fun t _ => (h2 t).differentiableAt.differentiableWithinAt
  · intro t ht
    rw [interior_Ici] at ht
    simp only [iterate_succ, iterate_zero, comp, id]
    rw [hd, (h2 t).deriv]
    exact mul_nonneg (by linarith [ht.out]) (exp_pos _).le

/-- The convex function used for `k ≥ 1`, before taking the `k`-th power. -/
noncomputable def psi (k : ℕ) (x : ℝ) : ℝ :=
  (exp (3 * log 2) / (6 * log 2)) *
    ((log 2 / k * x + 3 * log 2) * exp (-(log 2 / k * x + 3 * log 2)))

theorem log2_ge : (2 : ℝ) / 3 ≤ log 2 := by
  have := log_two_gt_d9
  linarith

theorem psi_convex (k : ℕ) : ConvexOn ℝ (Set.Ici (0 : ℝ)) (psi k) := by
  have ha := log2_ge
  have hb : (0 : ℝ) ≤ log 2 / k := by positivity
  have hmem : ∀ x : ℝ, 0 ≤ x → log 2 / k * x + 3 * log 2 ∈ Set.Ici (2 : ℝ) := by
    intro x hx
    have : 0 ≤ log 2 / k * x := mul_nonneg hb hx
    show (2 : ℝ) ≤ _
    linarith
  have hconv1 : ConvexOn ℝ (Set.Ici (0 : ℝ)) (fun x : ℝ =>
      (log 2 / k * x + 3 * log 2) *
        exp (-(log 2 / k * x + 3 * log 2))) := by
    refine ⟨convex_Ici 0, ?_⟩
    intro x hx y hy α β hα hβ hαβ
    have := phi_convex.2 (hmem x hx) (hmem y hy) hα hβ hαβ
    simp only [smul_eq_mul] at this ⊢
    have e : α * (log 2 / k * x + 3 * log 2) + β * (log 2 / k * y + 3 * log 2)
        = log 2 / k * (α * x + β * y) + 3 * log 2 := by
      linear_combination (3 * log 2) * hαβ
    rw [e] at this
    exact this
  have hc : (0 : ℝ) ≤ exp (3 * log 2) / (6 * log 2) := by positivity
  exact hconv1.smul hc

theorem psi_eq (k : ℕ) (hk : 0 < k) (x : ℝ) :
    psi k x = exp (-(log 2 / k * x)) * ((x + 3 * k) / (6 * k)) := by
  have ha : (0 : ℝ) < log 2 := by have := log2_ge; linarith
  have hk' : (0 : ℝ) < k := mod_cast hk
  unfold psi
  have e1 : exp (-(log 2 / k * x + 3 * log 2))
      = exp (-(log 2 / k * x)) * (exp (3 * log 2))⁻¹ := by
    rw [← exp_neg, ← exp_add]; ring_nf
  rw [e1]
  have he : exp (3 * log 2) ≠ 0 := (exp_pos _).ne'
  field_simp

theorem psi_pow (k : ℕ) (hk : 0 < k) (x : ℝ) :
    (psi k x) ^ k = (2 : ℝ) ^ (-x) * ((x + 3 * k) / (6 * k)) ^ k := by
  have hk' : (k : ℝ) ≠ 0 := by exact_mod_cast hk.ne'
  rw [psi_eq k hk, mul_pow, ← exp_nat_mul, rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]
  congr 2
  field_simp

theorem base_le (k n : ℕ) (hk : 0 < k) :
    (((n : ℝ) + 3 * k) / (6 * k)) ^ k ≤ ∑ i ∈ range (k + 1), (n.choose i : ℝ) := by
  have hk' : (0 : ℝ) < k := mod_cast hk
  by_cases h : n ≤ 3 * k
  · have h' : (n : ℝ) ≤ 3 * k := mod_cast h
    have h1 : ((n : ℝ) + 3 * k) / (6 * k) ≤ 1 := by
      rw [div_le_one (by positivity)]; linarith
    have h0 : (0 : ℝ) ≤ ((n : ℝ) + 3 * k) / (6 * k) := by positivity
    calc (((n : ℝ) + 3 * k) / (6 * k)) ^ k ≤ 1 := pow_le_one₀ h0 h1
      _ = (n.choose 0 : ℝ) := by simp
      _ ≤ _ := single_le_sum (f := fun i => (n.choose i : ℝ))
          (fun i _ => by positivity) (by simp)
  · have h := not_le.mp h
    have h' : (3 : ℝ) * k < n := mod_cast h
    have hkn : k ≤ n + 1 := by omega
    have hcast : ((n + 1 - k : ℕ) : ℝ) = (n : ℝ) + 1 - k := by
      rw [Nat.cast_sub hkn]; push_cast; ring
    have hfac : ((k.factorial : ℕ) : ℝ) ≤ (k : ℝ) ^ k := by
      exact_mod_cast Nat.factorial_le_pow k
    have hfpos : (0 : ℝ) < (k.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos k
    have hnum : (0 : ℝ) ≤ (n : ℝ) + 1 - k := by linarith
    calc (((n : ℝ) + 3 * k) / (6 * k)) ^ k ≤ (((n : ℝ) + 1 - k) / k) ^ k := by
          apply pow_le_pow_left₀ (by positivity)
          rw [div_le_div_iff₀ (by positivity) hk']
          nlinarith
      _ = ((n : ℝ) + 1 - k) ^ k / (k : ℝ) ^ k := by rw [div_pow]
      _ ≤ ((n : ℝ) + 1 - k) ^ k / (k.factorial : ℝ) :=
          div_le_div_of_nonneg_left (pow_nonneg hnum k) hfpos hfac
      _ = ((n + 1 - k : ℕ) : ℝ) ^ k / (k.factorial : ℝ) := by rw [hcast]
      _ ≤ (n.choose k : ℝ) := Nat.pow_le_choose k n
      _ ≤ _ := single_le_sum (f := fun i => (n.choose i : ℝ))
          (fun i _ => by positivity) (by simp)

theorem exp_convex : ConvexOn ℝ (Set.Ici (0 : ℝ)) (fun x : ℝ => (2 : ℝ) ^ (-x)) := by
  refine ⟨convex_Ici 0, ?_⟩
  intro x _ y _ α β hα hβ hαβ
  have := convexOn_exp.2 (Set.mem_univ (log 2 * (-x))) (Set.mem_univ (log 2 * (-y)))
    hα hβ hαβ
  simp only [smul_eq_mul] at this ⊢
  rw [rpow_def_of_pos (by norm_num : (0 : ℝ) < 2),
    rpow_def_of_pos (by norm_num : (0 : ℝ) < 2),
    rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]
  have e : log 2 * -(α * x + β * y) = α * (log 2 * -x) + β * (log 2 * -y) := by
    ring
  rw [e]
  exact this

end OMA.MO272771

theorem OMA.solution : type_of% @OMA.S_mo_272771.main := by
  intro k
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · refine ⟨fun x => (2 : ℝ) ^ (-x), OMA.MO272771.exp_convex, ?_, 1, one_pos, ?_⟩
    · intro n; simp
    · exact Filter.Eventually.of_forall (fun x => by simp)
  · have hk' : (0 : ℝ) < k := mod_cast hk
    refine ⟨fun x => (OMA.MO272771.psi k x) ^ k, ?_, ?_, ((6 * (k : ℝ)) ^ k)⁻¹, by positivity, ?_⟩
    · have h := (OMA.MO272771.psi_convex k).pow (fun x hx => ?_) k
      · exact h
      · rw [OMA.MO272771.psi_eq k hk]
        have hx' : (0 : ℝ) ≤ x := hx
        positivity
    · intro n
      show (OMA.MO272771.psi k n) ^ k ≤ _
      rw [OMA.MO272771.psi_pow k hk]
      exact mul_le_mul_of_nonneg_left (OMA.MO272771.base_le k n hk) (by positivity)
    · filter_upwards [eventually_ge_atTop (0 : ℝ)] with x hx
      show _ ≤ (OMA.MO272771.psi k x) ^ k
      rw [OMA.MO272771.psi_pow k hk]
      have h2 : (0 : ℝ) < (2 : ℝ) ^ (-x) := Real.rpow_pos_of_pos (by norm_num) _
      have e : ((6 * (k : ℝ)) ^ k)⁻¹ * ((2 : ℝ) ^ (-x) * x ^ k)
          = (2 : ℝ) ^ (-x) * (x / (6 * k)) ^ k := by
        rw [div_pow]; field_simp
      rw [e]
      apply mul_le_mul_of_nonneg_left _ h2.le
      apply pow_le_pow_left₀ (by positivity)
      apply div_le_div_of_nonneg_right _ (by positivity)
      linarith
