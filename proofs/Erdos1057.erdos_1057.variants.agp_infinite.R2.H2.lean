import OMAReductions.R_Erdos1057_erdos_1057_variants_agp_infinite_R2

-- Shorter proof: ported from the twin step Erdos1057.erdos_1057.variants.agp_lower_bound.R1.H2 (identical hypothesis statement).

open Finset
/-!
# Counting bounded product-one subsets

Given a t-element subset A, take a product-one subset I of A with maximum
cardinality. Its complement has size at most n. Otherwise it contains a
nonempty product-one subset that could be added to I. Extend the complement
to an n-element subset D of A. The two sets recover A by union. This bounds
the number of t-subsets by the number of admissible I times the number of
n-subsets of the original reservoir. This is the counting bound of Alford,
Granville and Pomerance, Proposition 1.2. Credit: .
-/

namespace OMA.CarmichaelSubsets

open Finset
open scoped Classical

private lemma decompose {A P : Finset ℕ} {M n t : ℕ} (sub : A ⊆ P)
    (size : A.card = t) (hnt : n ≤ t)
    (extract : ∀ S ⊆ P, n < S.card → ∃ I ⊆ S, I.Nonempty ∧ (∏ p ∈ I, p) ≡ 1 [MOD M]) :
    ∃ I D : Finset ℕ, I ⊆ P ∧ t-n ≤ I.card ∧ I.card ≤ t ∧
      (∏ p ∈ I, p) ≡ 1 [MOD M] ∧ D ⊆ P ∧ D.card = n ∧ I ∪ D = A := by
  classical
  let F := A.powerset.filter (fun I => (∏ p ∈ I, p) ≡ 1 [MOD M])
  obtain ⟨I, hi, hmax⟩ := exists_max_image F card ⟨∅, mem_filter.2 ⟨empty_mem_powerset A, by simp [Nat.ModEq]⟩⟩
  obtain ⟨subA, one⟩ := mem_filter.1 hi
  have ia := mem_powerset.1 subA
  have small : (A \ I).card ≤ n := by
    by_contra! large
    obtain ⟨J,hj,hjpos,oneJ⟩ := extract (A \ I) (sdiff_subset.trans sub) large
    have dis : Disjoint I J := disjoint_left.2 (fun x hx hxj =>
      (mem_sdiff.1 (hj hxj)).2 hx)
    have together : I ∪ J ∈ F := by
      refine mem_filter.2 ⟨mem_powerset.2
        (union_subset ia (hj.trans sdiff_subset)), ?_⟩
      rw [prod_union dis]
      simpa only [one_mul] using one.mul oneJ
    have := card_union_of_disjoint dis ▸ hmax _ together
    have := card_pos.2 hjpos
    omega
  obtain ⟨D,rest,da,dsize⟩ := exists_subsuperset_card_eq
    (show A \ I ⊆ A from sdiff_subset) small (by omega)
  have ilo := card_sdiff_of_subset ia
  have ihi := card_le_card ia
  refine ⟨I,D,ia.trans sub,by omega,by omega,one,da.trans sub,dsize,?_⟩
  exact Subset.antisymm (union_subset ia da) fun a ha =>
    if h : a ∈ I then mem_union.2 (.inl h) else mem_union.2 (.inr (rest (mem_sdiff.2 ⟨ha, h⟩)))

theorem counted : OMA.R_Erdos1057_erdos_1057_variants_agp_infinite_R2.H2 := by
  classical
  intro P M n t hnt _ extract
  let G := P.powerset.filter (fun I => t-n ≤ I.card ∧ I.card ≤ t ∧
    (∏ p ∈ I, p) ≡ 1 [MOD M])
  let pairs := G ×ˢ P.powersetCard n
  let join (z : Finset ℕ × Finset ℕ) := z.1 ∪ z.2
  have cover : P.powersetCard t ⊆ pairs.image join := by
    intro A ha
    obtain ⟨sub, size⟩ := mem_powersetCard.1 ha
    obtain ⟨I,D,ip,lo,hi,one,dp,dsize,un⟩ := decompose sub size hnt extract
    refine mem_image.2 ⟨(I,D), mem_product.2 ⟨?_, ?_⟩, un⟩
    · exact mem_filter.2 ⟨mem_powerset.2 ip,lo,hi,one⟩
    · exact mem_powersetCard.2 ⟨dp,dsize⟩
  have bound := (card_le_card cover).trans (card_image_le (s := pairs) (f := join))
  simpa only [pairs, card_product, card_powersetCard, G] using bound

end OMA.CarmichaelSubsets

theorem OMA.solution : OMA.R_Erdos1057_erdos_1057_variants_agp_infinite_R2.H2 :=
  OMA.CarmichaelSubsets.counted
