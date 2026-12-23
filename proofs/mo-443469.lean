import OMAStatements.S_mo_443469
import Mathlib

-- Problem: Higher-order convexity (MathOverflow 443469)
-- Proof: the iterated derivative commutes with the forward difference. Forward direction by
-- induction (f^(n+1) ≥ 0 makes f^(n) nondecreasing, so (Δ_h f)^(n) = Δ_h f^(n) ≥ 0). Converse:
-- if f^(n) (x) < 0, then f^(n) < 0 near x, and a localized strict version of the forward
-- induction gives Δ_h^n f (x) < 0 for small h > 0.

namespace OMA.P443469

theorem smooth_fwd {g : ℝ → ℝ} (hg : ContDiff ℝ (⊤ : ℕ∞) g) (h : ℝ) :
    ContDiff ℝ (⊤ : ℕ∞) (fwdDiff h g) := by
  rw [show fwdDiff h g = (fun z => g (z + h)) - g from rfl]
  exact (hg.comp (contDiff_id.add contDiff_const)).sub hg

theorem iter_fwd {g : ℝ → ℝ} (hg : ContDiff ℝ (⊤ : ℕ∞) g) (h : ℝ) (k : ℕ) :
    iteratedDeriv k (fwdDiff h g) = fwdDiff h (iteratedDeriv k g) := by
  rw [show fwdDiff h g = (fun z => g (z + h)) - g from rfl]
  funext x
  have hk : (k : WithTop ℕ∞) ≤ (⊤ : ℕ∞) := by exact_mod_cast le_top
  rw [iteratedDeriv_sub (f := fun z => g (z + h)) ((hg.comp (contDiff_id.add (contDiff_const (c := h)))).of_le hk).contDiffAt
    (hg.of_le hk).contDiffAt, iteratedDeriv_comp_add_const]
  rfl

theorem forward (h : ℝ) (hh : 0 ≤ h) : ∀ (n : ℕ) (g : ℝ → ℝ), ContDiff ℝ (⊤ : ℕ∞) g →
    (∀ x, 0 ≤ iteratedDeriv n g x) → ∀ x, 0 ≤ (fwdDiff h)^[n] g x := by
  intro n
  induction n with
  | zero => intro g _ hpos x; simpa using hpos x
  | succ n ih =>
    intro g hg hpos x
    rw [Function.iterate_succ_apply]
    apply ih (fwdDiff h g) (smooth_fwd hg h) _ x
    intro y
    rw [iter_fwd hg]
    have hmono : Monotone (iteratedDeriv n g) := by
      apply monotone_of_deriv_nonneg
      · exact hg.differentiable_iteratedDeriv n (by exact_mod_cast WithTop.coe_lt_top _)
      · intro z
        have := hpos z
        rwa [iteratedDeriv_succ] at this
    exact sub_nonneg.mpr (hmono (le_add_of_nonneg_right hh))

theorem strict_local (h : ℝ) (hh : 0 < h) : ∀ (n : ℕ) (g : ℝ → ℝ), ContDiff ℝ (⊤ : ℕ∞) g →
    ∀ x, (∀ y ∈ Set.Icc x (x + n * h), iteratedDeriv n g y < 0) →
      (fwdDiff h)^[n] g x < 0 := by
  intro n
  induction n with
  | zero =>
    intro g _ x hneg
    simpa using hneg x (by simp)
  | succ n ih =>
    intro g hg x hneg
    rw [Function.iterate_succ_apply]
    apply ih (fwdDiff h g) (smooth_fwd hg h) x
    intro y hy
    rw [iter_fwd hg]
    simp only [fwdDiff]
    have hanti : StrictAntiOn (iteratedDeriv n g) (Set.Icc y (y + h)) := by
      apply strictAntiOn_of_deriv_neg (convex_Icc _ _)
      · exact (hg.continuous_iteratedDeriv n
          (by exact_mod_cast le_top)).continuousOn
      · intro z hz
        rw [interior_Icc] at hz
        have := hneg z ⟨by linarith [hy.1, hz.1], by
          have := hy.2; have := hz.2; push_cast at *; nlinarith⟩
        rwa [iteratedDeriv_succ] at this
    have hyh := lt_add_of_pos_right y hh
    exact sub_neg.mpr (hanti (Set.left_mem_Icc.2 hyh.le) (Set.right_mem_Icc.2 hyh.le) hyh)

end OMA.P443469

open OMA.P443469 in
theorem OMA.solution : type_of% @OMA.S_mo_443469.main := by
  intro n f hf
  constructor
  · intro hpos h hh x
    exact forward h hh.le n f hf hpos x
  · intro hdiff x
    by_contra! hx
    have hcont : Continuous (iteratedDeriv n f) :=
      hf.continuous_iteratedDeriv n (by exact_mod_cast le_top)
    obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.mp
      (hcont.continuousAt.eventually (gt_mem_nhds hx))
    set h : ℝ := δ / (n + 1) with hdef
    have hh : 0 < h := by positivity
    have hnh : (n : ℝ) * h < δ := by
      rw [hdef, mul_div_assoc', div_lt_iff₀ (by positivity)]
      nlinarith
    apply (hdiff h hh x).not_gt
    apply strict_local h hh n f hf x
    intro y hy
    apply hball
    rw [Real.dist_eq, abs_lt]
    constructor <;> linarith [hy.1, hy.2]
