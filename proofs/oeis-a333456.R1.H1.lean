import OMAReductions.R_oeis_a333456_R1
import Mathlib
open List

private def L : List (ℕ × ℕ) := [(1,1),(2,2),(3,4),(4,6),(5,45),(6,12),(7,30),(8,24),(9,36),(10,84),(11,60),(12,72),(13,400),(14,144),(15,120),(16,216),(17,180),(18,240),(19,420),(20,504),(21,600),(22,960),(23,360),(24,900),(25,840),(26,1200),(27,1512),(28,720),(29,1620),(30,4500)]

open OMA.S_oeis_a333456 in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem OMA.solution : OMA.R_oeis_a333456_R1.H1 := by
  have hk : ∀ t ∈ L, 1 ≤ t.2 ∧ nivenDivisorCount t.2 = t.1 := by decide +kernel
  have hc : L.map Prod.fst = range' 1 30 := by decide
  intro n h1 h2
  have hn : n ∈ L.map Prod.fst := hc ▸ mem_range'_1.2 ⟨h1, by omega⟩
  obtain ⟨t, ht, rfl⟩ := mem_map.1 hn
  exact ⟨t.2, hk t ht⟩
