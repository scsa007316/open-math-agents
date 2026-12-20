import OMAReductions.R_LinearArboricityConjecture_linear_arboricity_conjecture_R3_H2_R1

/-! A light edge can be reinserted even when the rest of the graph contains cycles. -/

namespace LinearArboricityPeeling

open SimpleGraph LinearArboricityConjecture
open OMA.R_LinearArboricityConjecture_linear_arboricity_conjecture_R3_H2_R1

private theorem positive_ends {V : Type} [Finite V] {F : SimpleGraph V} {u v : V}
    (ne : u ≠ v) (path : F.Reachable u v) :
    0 < (F.neighborSet u).ncard ∧ 0 < (F.neighborSet v).ncard :=
  ⟨(Set.ncard_pos (s := F.neighborSet u)).mpr (path.nonempty_neighborSet_left ne),
    (Set.ncard_pos (s := F.neighborSet v)).mpr (path.nonempty_neighborSet_right ne)⟩

theorem extend_light : H1 := by
  intro V _ G k u v adj light dec
  classical
  obtain ⟨D, good, cover⟩ := dec
  have sizes (x : V) := sum_at D (fun i => (good i).2) cover x
  obtain ⟨uCount, vCount⟩ := deleted_endpoints adj
  have total : ∑ i, (((D i).neighborSet u).ncard + ((D i).neighborSet v).ncard) < 2 * k := by
    rw [Finset.sum_add_distrib, sizes, sizes]
    omega
  obtain ⟨i, small⟩ := scarce _ total
  have apart : ¬ (D i).Reachable u v := by
    intro path
    obtain ⟨_, _⟩ := positive_ends adj.ne path
    omega
  rw [← restore adj]
  exact insert_color D good cover i adj.ne (by simp) apart (by omega) (by omega)

end LinearArboricityPeeling

theorem OMA.solution :
    OMA.R_LinearArboricityConjecture_linear_arboricity_conjecture_R3_H2_R1.H1 :=
  LinearArboricityPeeling.extend_light
