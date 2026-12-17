import OMAStatements.S_mo_366209
open Real
open Metric

private lemma ball_subset_of_infDist_frontier {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {M : Set E} {x : E} (hx : x ∈ M) :
    ball x (infDist x (frontier M)) ⊆ M := by
  set r := infDist x (frontier M)
  by_cases hr : r ≤ 0
  · rw [ball_eq_empty.mpr hr]
    exact Set.empty_subset _
  · push_neg at hr
    have hdisj : Disjoint (ball x r) (frontier M) := by
      rw [Set.disjoint_left]
      intro y hy hyf
      have hle : r ≤ dist x y := infDist_le_dist_of_mem hyf
      have hlt : dist y x < r := mem_ball.mp hy
      rw [dist_comm] at hlt
      linarith
    have hconn : IsConnected (ball x r) :=
      (convex_ball x r).isConnected ⟨x, mem_ball_self hr⟩
    have hsub : ball x r ⊆ interior M ∪ (closure M)ᶜ := by
      intro y hy
      by_cases hcl : y ∈ closure M
      · left
        by_contra hint
        exact Set.disjoint_left.mp hdisj hy ⟨hcl, hint⟩
      · right
        exact hcl
    have hxint : x ∈ interior M := by
      by_contra hint
      exact Set.disjoint_left.mp hdisj (mem_ball_self hr) ⟨subset_closure hx, hint⟩
    have hball_int : ball x r ⊆ interior M := by
      refine hconn.isPreconnected.subset_left_of_subset_union isOpen_interior
        isClosed_closure.isOpen_compl ?_ hsub ⟨x, mem_ball_self hr, hxint⟩
      rw [Set.disjoint_left]
      intro y hy1 hy2
      exact hy2 (subset_closure (interior_subset hy1))
    exact hball_int.trans interior_subset

theorem OMA.solution : type_of% @OMA.S_mo_366209.main := by
  intro n M hconv _hcomp hbd
  refine ⟨hconv, ?_⟩
  intro x hx y hy a b ha hb hab
  set r := infDist x (frontier M)
  set s := infDist y (frontier M)
  have hr : 0 ≤ r := infDist_nonneg
  have hs : 0 ≤ s := infDist_nonneg
  have hbx : ball x r ⊆ M := ball_subset_of_infDist_frontier hx
  have hby : ball y s ⊆ M := ball_subset_of_infDist_frontier hy
  set z := a • x + b • y
  set t := a * r + b * s
  change t ≤ infDist z (frontier M)
  by_cases ht : t ≤ 0
  · exact ht.trans infDist_nonneg
  · push_neg at ht
    have hbz : ball z t ⊆ M := by
      intro w hw
      have hdist : ‖w - z‖ < t := by
        simpa [mem_ball, dist_eq_norm] using hw
      set u := t⁻¹ • (w - z)
      have hu : ‖u‖ < 1 := by
        rw [norm_smul, norm_eq_abs, abs_of_pos (inv_pos.mpr ht)]
        exact (inv_mul_lt_iff₀ ht).mpr (by simpa using hdist)
      have hxu : x + r • u ∈ M := by
        rcases eq_or_lt_of_le hr with hr0 | hrpos
        · simpa [← hr0] using hx
        · apply hbx
          rw [mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul,
            norm_eq_abs, abs_of_pos hrpos]
          exact mul_lt_of_lt_one_right hrpos hu
      have hyu : y + s • u ∈ M := by
        rcases eq_or_lt_of_le hs with hs0 | hspos
        · simpa [← hs0] using hy
        · apply hby
          rw [mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul,
            norm_eq_abs, abs_of_pos hspos]
          exact mul_lt_of_lt_one_right hspos hu
      have hcomb : a • (x + r • u) + b • (y + s • u) = w := by
        calc a • (x + r • u) + b • (y + s • u)
            = (a • x + b • y) + (a * r + b * s) • u := by
              rw [smul_add, smul_add, smul_smul a r u, smul_smul b s u, add_smul]
              abel
          _ = z + t • (t⁻¹ • (w - z)) := rfl
          _ = z + (w - z) := by rw [smul_smul, mul_inv_cancel₀ (ne_of_gt ht), one_smul]
          _ = w := add_sub_cancel z w
      rw [← hcomb]
      exact hconv hxu hyu ha hb hab
    have hbz_int : ball z t ⊆ interior M :=
      interior_maximal hbz isOpen_ball
    rw [le_infDist hbd]
    intro p hp
    by_contra hlt
    push_neg at hlt
    have hpball : p ∈ ball z t := by
      rw [mem_ball, dist_comm]
      exact hlt
    exact hp.2 (hbz_int hpball)
