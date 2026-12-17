import OMAReductions.R_Erdos142_erdos_142_variants_lower_R42
open Asymptotics Erdos142 Filter Real
open scoped Topology
private lemma card_two_le_one : ∀ N : ℕ, r 2 N ≤ 1 := by
  intro N
  apply csSup_le'
  rintro _ ⟨S, _, hf, rfl⟩
  apply Finset.card_le_one.mpr
  intro a ha b hb
  have no {x y : ℕ} (hx : x ∈ S) (hy : y ∈ S) (h : x < y) : False :=
    (by decide : ¬(2 : ℕ∞) ≤ 1) (hf _ (Set.pair_subset hx hy) (Nat.isAPOfLength_pair h))
  exact le_antisymm (le_of_not_gt (no hb ha)) (le_of_not_gt (no ha hb))
-- shorter proof of `one_isLittleO` adapted from merged proofs/Erdos142.erdos_142.variants.lower.R48.H3.lean
theorem one_isLittleO :
    (fun _ : ℕ => (1 : ℝ)) =o[atTop] (fun N : ℕ => (N : ℝ) / Real.log (N : ℝ)) := by
  rw [isLittleO_const_left]
  right
  have h2 : Tendsto (fun x : ℝ => Real.log x / x) atTop (nhdsWithin 0 (Set.Ioi 0)) :=
    tendsto_nhdsWithin_iff.mpr ⟨Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero, by
      filter_upwards [eventually_gt_atTop (1 : ℝ)] with x hx
      exact div_pos (Real.log_pos hx) (by linarith)⟩
  have h3 : Tendsto (fun x : ℝ => x / Real.log x) atTop atTop := by
    refine (h2.inv_tendsto_nhdsGT_zero).congr fun x => ?_
    simp [inv_div]
  exact tendsto_norm_atTop_atTop.comp (h3.comp tendsto_natCast_atTop_atTop)

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R42.H3 := by
  have hBigO : (fun N : ℕ => (r 2 N : ℝ)) =O[atTop] (fun _ : ℕ => (1 : ℝ)) := by
    apply IsBigO.of_bound 1
    filter_upwards with N
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_one,
      abs_of_nonneg (by positivity : (0 : ℝ) ≤ (r 2 N : ℝ))]
    simpa using (by exact_mod_cast card_two_le_one N : (r 2 N : ℝ) ≤ 1)
  exact hBigO.trans_isLittleO one_isLittleO
