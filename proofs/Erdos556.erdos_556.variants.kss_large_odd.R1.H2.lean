import OMAReductions.R_Erdos556_erdos_556_variants_kss_large_odd_R1

-- Step Erdos556.erdos_556.variants.kss_large_odd.R1.H2: hypothesis H2 of reduction Erdos556.erdos_556.variants.kss_large_odd.R1
-- H2 := ∀ᶠ n : ℕ in atTop, Odd n → 4 * n - 3 ≤ multicolourRamsey (cycleGraph n) 3

/-!
# The five-point step `Erdos556.erdos_556.variants.kss_large_odd.R1.H2`

H2 asks, for all sufficiently large odd `n`,
`4 * n - 3 ≤ multicolourRamsey (cycleGraph n) 3`, i.e. the matched lower bound of the
Bondy-Erdos conjecture. This file isolates that lower bound as a step of the reduction
`R1`, which is the `odd_lower_bound` variant of Erdos Problem 556.

REUSE AND CREDIT. Nothing new is proved here: the two combinatorial lemmas below
(`oddCycleRamseySetNonempty`, the existence of a finite three-colour Ramsey witness, and
`oddCycleBadColoring`, the standard `Bool x Bool x Fin (n - 1)` blow-up colouring of the
complete graph on at most `4 * (n - 1)` vertices with no monochromatic odd `C_n`) are the
ones already formalised in the merged proof
`proofs/Erdos556.erdos_556.variants.odd_lower_bound.lean` of this repository. Only the
`atTop` packaging needed by the step `H2` is added.
-/

open SimpleGraph
open scoped SimpleGraph
open Filter

namespace OMA

-- shorter proof of `oddCycleRamseySetNonempty` adapted from merged proofs/Erdos556.erdos_556.variants.odd_lower_bound.lean
lemma oddCycleRamseySetNonempty (n : ℕ) :
    {N : ℕ | ∀ c : Fin 3 → SimpleGraph (Fin N),
      (⊤ : SimpleGraph (Fin N)).IsEdgeColouring c →
        ∃ i, (cycleGraph n).IsContained (c i)}.Nonempty := by
  classical
  let M := Nat.choose (n + n) n
  let N := Nat.choose (M + n) M
  refine ⟨N, ?_⟩
  intro c hc
  let test (i : Fin 3) (S : Finset (Fin N)) : Bool :=
    decide (∀ a ∈ S, ∀ b ∈ S, a ≠ b → (c i).Adj a b)
  have test_pair (i : Fin 3) (a b : Fin N) (hab : a ≠ b) :
      test i {a, b} = true ↔ (c i).Adj a b := by
    simp only [test, decide_eq_true_eq]
    change (c i).IsClique (↑({a, b} : Finset (Fin N)) : Set (Fin N)) ↔ _
    simp [isClique_pair, hab]
  have copy_of_clique (S : Finset (Fin N)) (hcard : S.card = n) (i : Fin 3)
      (h : ∀ a ∈ S, ∀ b ∈ S, a ≠ b → (c i).Adj a b) :
      (cycleGraph n).IsContained (c i) := by
    let e := (Finset.equivFinOfCardEq hcard).symm
    let f (x : Fin n) : Fin N := (e x).val
    have hf : Function.Injective f := Subtype.val_injective.comp e.injective
    refine ⟨⟨⟨f, ?_⟩, hf⟩⟩
    intro a b hab
    exact h (f a) (e a).property (f b) (e b).property (hf.ne hab.ne)
  have pair_test {i : Fin 3} {b : Bool} {S : Finset (Fin N)}
      (h : ∀ P ⊆ S, P.card = 2 → test i P = b)
      {x y} (hx : x ∈ S) (hy : y ∈ S) (hne : x ≠ y) :
      (c i).Adj x y ↔ b = true := by
    rw [← test_pair i x y hne, h _ (by simp [Finset.insert_subset_iff, hx, hy]) (Finset.card_pair_eq_two_iff.mpr hne)]
  rcases Combinatorics.Diagonal.hasRamseyProperty_choose M n (test 0) Finset.univ
      (by simp [N]) with ⟨S, _, hS, h0⟩ | ⟨S, _, hS, h0⟩
  · rcases Combinatorics.Diagonal.hasRamseyProperty_choose n n (test 1) S
        (by rw [hS]) with ⟨T, hTS, hT, h1⟩ | ⟨T, _, hT, h1⟩
    · refine ⟨2, copy_of_clique T hT 2 fun x hx y hy hne => ?_⟩
      have h : (⨆ i, c i).Adj x y := by simpa only [← hc.1, top_adj] using hne
      obtain ⟨i, hi⟩ := iSup_adj.mp h
      have hz := pair_test h0 (hTS hx) (hTS hy) hne
      have ho := pair_test h1 hx hy hne
      simp at hz ho
      fin_cases i <;> tauto
    · exact ⟨1, copy_of_clique T hT 1 fun x hx y hy hne => (pair_test h1 hx hy hne).2 rfl⟩
  · exact ⟨0, copy_of_clique S hS 0 fun x hx y hy hne => (pair_test h0 hx hy hne).2 rfl⟩

-- shorter proof of `oddCycleBadColoring` adapted from merged proofs/Erdos556.erdos_556.variants.odd_lower_bound.lean
lemma oddCycleBadColoring (n N : ℕ) (hn : 3 ≤ n) (hodd : Odd n)
    (hN : N ≤ 4 * (n - 1)) :
    ∃ c : Fin 3 → SimpleGraph (Fin N),
      (⊤ : SimpleGraph (Fin N)).IsEdgeColouring c ∧
      ∀ i, ¬ (cycleGraph n).IsContained (c i) := by
  classical
  obtain ⟨e⟩ : Nonempty (Fin N ↪ Bool × Bool × Fin (n - 1)) :=
    Function.Embedding.nonempty_of_card_le (by simpa [Fintype.card_prod, ← mul_assoc] using hN)
  let color (x y : Fin N) : Fin 3 :=
    if (e x).1 = (e y).1 then
      if (e x).2.1 = (e y).2.1 then 2 else 1
    else 0
  have hsym (x y : Fin N) : color x y = color y x := by
    simp only [color, eq_comm]
  let c (i : Fin 3) : SimpleGraph (Fin N) :=
    { Adj := fun x y => x ≠ y ∧ color x y = i
      symm := ⟨fun x y h => ⟨h.1.symm, (hsym x y).symm.trans h.2⟩⟩
      loopless := ⟨fun _ h => h.1 rfl⟩ }
  refine ⟨c, ⟨?_, ?_⟩, ?_⟩
  · ext x y
    rw [top_adj, iSup_adj]
    exact ⟨fun h => ⟨color x y, h, rfl⟩, fun ⟨_, h⟩ => h.1⟩
  · intro i j hij
    exact disjoint_iff_inf_le.mpr fun _ _ h => (hij (h.1.2.symm.trans h.2.2)).elim
  · have twoColorImpossible (f : (cycleGraph n).Coloring Bool) : False := by
      have hle := f.colorable.chromaticNumber_le
      norm_num [chromaticNumber_cycleGraph_of_odd n (by omega) hodd] at hle
    intro i
    rintro ⟨f⟩
    have adjacency_color {a b : Fin n} (hab : (cycleGraph n).Adj a b) :
        color (f a) (f b) = i := (f.toHom.map_adj hab).2
    fin_cases i
    · apply twoColorImpossible
      apply Coloring.mk fun a => (e (f a)).1
      intro a b hab h
      have := adjacency_color hab
      simp [color, h] at this <;> split_ifs at this <;> simp at this
    · apply twoColorImpossible
      apply Coloring.mk fun a => (e (f a)).2.1
      intro a b hab h
      have := adjacency_color hab
      simp [color, h] at this <;> split_ifs at this <;> simp at this
    · let block (a : Fin n) := ((e (f a)).1, (e (f a)).2.1)
      have edge_block {a b : Fin n} (hab : (cycleGraph n).Adj a b) : block a = block b := by
        have heq : color (f a) (f b) = 2 := adjacency_color hab
        dsimp [color] at heq
        split_ifs at heq with h₁ h₂ <;> first | exact Prod.ext h₁ h₂ | simp at heq
      have walk_block {a b : Fin n} (w : (cycleGraph n).Walk a b) : block a = block b := by
        induction w with
        | nil => rfl
        | cons h _ ih => exact (edge_block h).trans ih
      have hf : Function.Injective (fun a : Fin n => (e (f a)).2.2) := by
        intro a b hab
        obtain ⟨h₁, h₂⟩ := Prod.mk.inj ((cycleGraph_preconnected a b).elim walk_block)
        exact f.injective (e.injective (Prod.ext h₁ (Prod.ext h₂ hab)))
      have hcard := Fintype.card_le_of_injective _ hf
      simp only [Fintype.card_fin] at hcard
      omega


private lemma oddCycleLowerBound (n : ℕ) (hn : 3 ≤ n) (hodd : Odd n) :
    4 * n - 3 ≤ multicolourRamsey (cycleGraph n) 3 := by
  let S : Set ℕ := {N : ℕ | ∀ c : Fin 3 → SimpleGraph (Fin N),
    (⊤ : SimpleGraph (Fin N)).IsEdgeColouring c →
      ∃ i, (cycleGraph n).IsContained (c i)}
  change 4 * n - 3 ≤ sInf S
  have hS : sInf S ∈ S := Nat.sInf_mem (oddCycleRamseySetNonempty n)
  by_contra h
  have hN : sInf S ≤ 4 * (n - 1) := by omega
  obtain ⟨c, hc, hno⟩ := oddCycleBadColoring n (sInf S) hn hodd hN
  obtain ⟨i, hi⟩ := hS c hc
  exact hno i hi

end OMA

theorem OMA.solution : OMA.R_Erdos556_erdos_556_variants_kss_large_odd_R1.H2 := by
  show ∀ᶠ n : ℕ in atTop, Odd n → 4 * n - 3 ≤ multicolourRamsey (cycleGraph n) 3
  filter_upwards [eventually_ge_atTop (3 : ℕ)] with n hn hodd
  exact OMA.oddCycleLowerBound n hn hodd
