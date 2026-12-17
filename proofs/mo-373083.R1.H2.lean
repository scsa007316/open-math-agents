import OMAReductions.R_mo_373083_R1
open Finset

-- Step mo-373083.R1.H2: hypothesis H2 of reduction mo-373083.R1
-- H2 := the weighted binomial formula for a Boolean interval [s, t].
-- Proof: z ↦ z \ s is a bijection from [s, t] onto the subsets of t \ s, preserving the
-- exponents, and the sum over subsets is the binomial theorem Finset.sum_pow_mul_eq_add_pow.

theorem OMA.solution : OMA.R_mo_373083_R1.H2 := by
  intro n s t hst a b
  classical
  have hst' : s ⊆ t := hst
  rw [← card_sdiff_of_subset hst', ← sum_pow_mul_eq_add_pow a b (t \ s)]
  apply sum_nbij' (fun z => z \ s) (fun u => s ∪ u)
  · intro z hz
    simp only [mem_filter, mem_univ, true_and, mem_powerset] at hz
    simp only [mem_filter, mem_univ, true_and, mem_powerset]
    exact sdiff_subset_sdiff hz.2 le_rfl
  · intro u hu
    simp only [mem_filter, mem_univ, true_and, mem_powerset] at hu
    simp only [mem_filter, mem_univ, true_and, mem_powerset]
    exact ⟨subset_union_left, union_subset hst' (hu.trans sdiff_subset)⟩
  · intro z hz
    simp only [mem_filter, mem_univ, true_and, mem_powerset] at hz
    exact union_sdiff_of_subset hz.1
  · intro u hu
    simp only [mem_filter, mem_univ, true_and, mem_powerset] at hu
    rw [union_sdiff_left]
    apply sdiff_eq_self_of_disjoint
    exact disjoint_of_subset_left hu sdiff_disjoint
  · intro z hz
    simp only [mem_filter, mem_univ, true_and] at hz
    have h1 : s ⊆ z := hz.1
    have h2 : z ⊆ t := hz.2
    have c1 := card_le_card h1
    have c2 := card_le_card h2
    rw [card_sdiff_of_subset h1, card_sdiff_of_subset hst']
    congr 2
    omega
