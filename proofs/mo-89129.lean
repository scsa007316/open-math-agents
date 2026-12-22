import OMAStatements.S_mo_89129
import Mathlib

open OMA.S_mo_89129

theorem OMA.solution : type_of% @OMA.S_mo_89129.main := by
  intro n f _ hn
  have forward (h : ∀ i j, QuasiconvexOn ℝ disk (fun x => f i x - f j x)) :
      ∀ a i, Convex ℝ (region f a i) := by
    intro a i x hx y hy s t hs ht hst
    refine ⟨convex_closedBall _ _ hx.1 hy.1 hs ht hst, fun j => ?_⟩
    have q := h i j (a j - a i) ⟨hx.1, by linarith [hx.2 j]⟩ ⟨hy.1, by linarith [hy.2 j]⟩ hs ht hst
    linarith [q.2]
  refine ⟨⟨forward, ?_⟩, fun h a i ne => ⟨ne, (forward h a i).isPreconnected⟩⟩
  intro allConv i j r x hx y hy s t hs ht hst
  refine ⟨convex_closedBall _ _ hx.1 hy.1 hs ht hst, ?_⟩
  -- These offsets are the least ones placing both endpoints in region i with a i = 0.
  let a := fun k => max (f i x - f k x) (f i y - f k y)
  have ai : a i = 0 := by simp [a]
  have ax : x ∈ region f a i := by
    refine ⟨hx.1, fun k => ?_⟩
    rw [ai, add_zero]
    exact sub_le_iff_le_add'.mp (le_max_left _ _)
  have ay : y ∈ region f a i := by
    refine ⟨hy.1, fun k => ?_⟩
    rw [ai, add_zero]
    exact sub_le_iff_le_add'.mp (le_max_right _ _)
  have aj : a j ≤ r := max_le hx.2 hy.2
  linarith [(allConv a i ax ay hs ht hst).2 j, ai, aj]
