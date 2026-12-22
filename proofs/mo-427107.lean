import OMAStatements.S_mo_427107
import Mathlib

open OMA.S_mo_427107

theorem OMA.solution : type_of% @OMA.S_mo_427107.main := by
  intro V _ _ G
  unfold cliqueH1
  rw [Submodule.Quotient.subsingleton_iff, Submodule.comap_subtype_eq_top]
  refine ⟨fun h => h.ge, fun h => le_antisymm ?_ h⟩
  rw [triangleSpan, Submodule.span_le]
  rintro z ⟨a, b, c, hab, hbc, hca, rfl⟩
  have h1 := hab.ne; have h2 := hbc.ne; have h3 := hca.ne
  refine ⟨?_, ?_, ?_⟩
  · intro i j hij
    simp only [triangleBoundary, signedEdge, vertexDelta]
    split_ifs <;> subst_vars <;> simp_all [G.adj_comm]
  · intro i j
    simp only [triangleBoundary, signedEdge, vertexDelta]; ring
  · intro i
    simp only [triangleBoundary, signedEdge, vertexDelta, Finset.sum_add_distrib, Finset.sum_sub_distrib, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true]
    split_ifs <;> simp_all
