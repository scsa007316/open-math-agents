import OMAReductions.R_Erdos59_erdos_59_variants_big_o_R3

/-!
Shortening of @bigdegenenergy's non-bipartite case. Count adjacency
relations directly and compare the two sides of the balanced bipartition
with one third and one half of the vertex count.
-/

open Filter SimpleGraph

theorem OMA.solution : OMA.R_Erdos59_erdos_59_variants_big_o_R3.H1 := by
  classical
  intro k H hH
  refine ⟨6, by norm_num, ?_⟩
  filter_upwards [eventually_ge_atTop 2] with n hn
  have free : H.Free (completeBipartiteGraph (Fin (n / 2)) (Fin (n - n / 2))) := by
    rintro ⟨f⟩
    apply hH
    have c : (completeBipartiteGraph (Fin (n / 2)) (Fin (n - n / 2))).Colorable 2 := by
      simpa using (CompleteBipartiteGraph.bicoloring (Fin (n / 2)) (Fin (n - n / 2))).colorable
    exact c.of_hom f.toHom
  have ex : n / 2 * (n - n / 2) ≤ extremalNumber n H := by
    have e := ENat.natCast_le_natCast.mpr (card_edgeFinset_le_extremalNumber free)
    rw [← Set.encard_coe_eq_coe_finsetCard, coe_edgeFinset,
      encard_edgeSet_completeBipartiteGraph] at e
    simp [Nat.add_sub_of_le (Nat.div_le_self n 2)] at e
    exact_mod_cast e
  have bound : n * n ≤ 6 * extremalNumber n H := by
    have := Nat.mul_le_mul (show n ≤ 3 * (n / 2) by omega)
      (show n ≤ 2 * (n - n / 2) by omega)
    nlinarith
  have count : Erdos59.numFree H n ≤ 2 ^ (n * n) := by
    unfold Erdos59.numFree
    refine (Set.ncard_le_card _).trans ?_
    rw [Nat.card_eq_fintype_card]
    simpa [Fintype.card_fun, pow_mul] using
      Fintype.card_le_of_injective _ (adj_injective (V := Fin n))
  have b := count.trans (Nat.pow_le_pow_right (by decide : 0 < 2) bound)
  rw [show (6 : ℝ) * extremalNumber n H = ↑(6 * extremalNumber n H : ℕ) by norm_cast,
    Real.rpow_natCast]
  exact_mod_cast b
