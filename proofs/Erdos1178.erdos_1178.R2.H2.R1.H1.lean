import OMAReductions.R_Erdos1178_erdos_1178_R2_H2_R1
import Mathlib.Algebra.Order.BigOperators.Group.Finset

open Finset

/- The vertex supports of the small blocks are disjoint: an intersecting outside edge would create the forbidden configuration. -/

theorem OMA.solution : OMA.R_Erdos1178_erdos_1178_R2_H2_R1.H1 := by
  classical
  intro r e n hr he
  dsimp only
  intro hn G hu hf B hd hBG hb
  let v := (r-2)*e+3
  have isolate (t : Finset (Finset (Fin n))) (ht : t ∈ B)
      (a : Finset (Fin n)) (ha : a ∈ G) (hat : a ∉ t) :
      Disjoint a (t.biUnion id) := by
    apply disjoint_left.mpr
    intro x hxa hxt
    have hi : 0 < (a ∩ t.biUnion id).card := card_pos.mpr ⟨x, mem_inter.mpr ⟨hxa,hxt⟩⟩
    have hU : (a ∪ t.biUnion id).card ≤ v + (r-2) := by
      have h := card_union_add_card_inter a (t.biUnion id)
      have hc := hu a ha
      have hs := (hb t ht).2
      change (t.biUnion id).card < v at hs
      omega
    obtain ⟨S, hS, _, hSc⟩ := exists_subsuperset_card_eq
      (subset_univ (a ∪ t.biUnion id)) hU (by simpa using hn)
    apply hf
    refine ⟨S, hSc, ?_⟩
    have hInsert : insert a t ⊆ G.filter (· ⊆ S) := by
      intro b hb'
      rcases mem_insert.mp hb' with rfl | hb'
      · exact mem_filter.mpr ⟨ha, subset_union_left.trans hS⟩
      · refine mem_filter.mpr ⟨hBG (mem_biUnion.mpr ⟨t, ht, hb'⟩), ?_⟩
        intro y hy
        exact hS (mem_union_right _ (mem_biUnion.mpr ⟨b, hb', hy⟩))
    have := card_le_card hInsert
    rw [card_insert_of_notMem hat, (hb t ht).1] at this
    exact this
  have hdis : (B : Set (Finset (Finset (Fin n)))).Pairwise
      (fun t u => Disjoint (t.biUnion id) (u.biUnion id)) := by
    intro t ht u hu' htu
    apply disjoint_left.mpr
    intro x hxt hxu
    obtain ⟨a, ha, hxa⟩ := mem_biUnion.mp hxu
    have hat : a ∉ t := fun hat => disjoint_left.mp (hd ht hu' htu) hat ha
    have haG : a ∈ G := hBG (mem_biUnion.mpr ⟨u, hu', ha⟩)
    exact disjoint_left.mp (isolate t ht a haG hat) hxa hxt
  have hpos (t : Finset (Finset (Fin n))) (ht : t ∈ B) : 0 < (t.biUnion id).card := by
    have htpos : 0 < t.card := by rw [(hb t ht).1]; omega
    obtain ⟨a, ha⟩ := card_pos.mp htpos
    have hapos : 0 < a.card := by
      rw [hu a (hBG (mem_biUnion.mpr ⟨t, ht, ha⟩))]
      omega
    obtain ⟨x, hx⟩ := card_pos.mp hapos
    exact card_pos.mpr ⟨x, mem_biUnion.mpr ⟨a, ha, hx⟩⟩
  have hBn : B.card ≤ n := by
    have hle : B.card ≤ (B.biUnion (fun t => t.biUnion id)).card := by
      rw [card_biUnion hdis]
      simpa using (sum_le_sum (s := B) (f := fun _ => 1)
        (g := fun t => (t.biUnion id).card) (fun t ht => hpos t ht))
    exact hle.trans (by simpa using Finset.card_le_card (subset_univ (B.biUnion (fun t => t.biUnion id))))
  have hcard : (B.biUnion id).card = e*B.card := by
    calc
      _ = ∑ t ∈ B, t.card := card_biUnion hd
      _ = _ := by simpa [mul_comm] using (sum_congr rfl (fun t ht => (hb t ht).1))
  rw [hcard]
  exact Nat.mul_le_mul_left e hBn
