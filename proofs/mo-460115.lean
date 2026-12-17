import OMAStatements.S_mo_460115
import Mathlib
open Real

open Filter Topology in
theorem OMA.solution : type_of% @OMA.S_mo_460115.main := by
  refine ⟨fun b c x₀ hb hc hc0 => ⟨fun h => ?_, fun ⟨y, _, _, hy⟩ => ?_⟩, ?_⟩
  · refine ⟨fun x => b x + sqrt (c x), hb.add (continuous_sqrt.continuousAt.comp hc),
      by simp [hc0], ?_⟩
    filter_upwards [h] with x hx
    simp [sq_sqrt hx]
  · filter_upwards [hy] with x hx
    nlinarith [sq_nonneg (y x - b x)]
  · refine ⟨sin, fun x => -sin x, contDiff_sin, contDiff_sin.neg,
      by simp, by simp, fun x => ⟨by ring, by ring⟩, ?_⟩
    have h1 : ∀ᶠ x in 𝓝[≠] (0 : ℝ), x ∈ Set.Ioo (-Real.pi) Real.pi :=
      nhdsWithin_le_nhds (Ioo_mem_nhds (by linarith [pi_pos]) pi_pos)
    filter_upwards [h1, self_mem_nhdsWithin] with x hx hx0
    intro h
    have : sin x = 0 := by linarith
    rw [sin_eq_zero_iff_of_lt_of_lt hx.1 hx.2] at this
    exact hx0 this

