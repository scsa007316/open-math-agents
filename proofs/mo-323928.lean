import OMAStatements.S_mo_323928
import Mathlib

open OMA.S_mo_323928 Module

-- Yes, always: `K`-linearly independent solutions are `L`-linearly independent, so there are at
-- most `n` of them. Induct on the family. If `v a = ∑ cᵢ vᵢ` over `L` with the `vᵢ` independent
-- over `L`, applying `A` and `σ` gives `∑ (σ cᵢ - cᵢ) σ(vᵢ) = 0`. The vectors `σ(vᵢ)` are again
-- independent over L. A left inverse of the synthesis map supplies coordinate
-- functionals, and mapping their entries by σ preserves the duality relations.
-- Hence σ cᵢ = cᵢ, contradicting independence over the fixed field.

namespace OMA.P_mo_323928

variable {L : Type} [Field L] (σ : L →+* L) {n : ℕ}

/-- `σ` applied in each coordinate. -/
def sv (x : Fin n → L) : Fin n → L := fun k => σ (x k)

theorem star {ι : Type} (v : ι → Fin n → L) (s : Set ι) (hv : LinearIndepOn L v s) :
    LinearIndepOn L (fun i => sv σ (v i)) s := by
  classical
  let w : s → Fin n → L := fun i => v i
  have hw : LinearIndependent L w := hv
  obtain ⟨g, hg⟩ := LinearMap.exists_leftInverse_of_injective _
    (linearIndependent_iff_ker.mp hw)
  let φ (i : s) : Dual L (Fin n → L) := (Finsupp.lapply i).comp g
  let ψ (i : s) : Dual L (Fin n → L) :=
    ∑ k : Fin n, σ (φ i (fun j => if k = j then 1 else 0)) • LinearMap.proj k
  have key (i j : s) : ψ i (sv σ (w j)) = σ (Finsupp.single j (1 : L) i) := by
    have h := LinearMap.congr_fun hg (Finsupp.single j 1)
    simp only [LinearMap.comp_apply, Finsupp.linearCombination_single, one_smul,
      LinearMap.id_apply] at h
    change g (w j) = _ at h
    have e : φ i (w j) = Finsupp.single j (1 : L) i := by simp [φ, h]
    rw [← e, LinearMap.pi_apply_eq_sum_univ (φ i)]
    simp [ψ, sv, LinearMap.sum_apply, map_sum, mul_comm]
  change LinearIndependent L (fun i : s => sv σ (w i))
  refine LinearIndependent.of_pairwise_dual_eq_zero_one _ ψ ?_ ?_
  · intro i j hij
    simp [key, hij.symm]
  · intro i
    simp [key]

theorem descent {ι : Type} (A : Matrix (Fin n) (Fin n) L) (v : ι → Fin n → L)
    (hsol : ∀ i, A.mulVec (v i) = sv σ (v i)) (s : Finset ι) :
    LinearIndepOn (fixedField σ) v ↑s → LinearIndepOn L v ↑s := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    intro _
    rw [Finset.coe_empty]
    exact linearIndepOn_empty L v
  | insert a t ha ih =>
    intro hK
    rw [Finset.coe_insert] at hK ⊢
    have ha' : a ∉ (↑t : Set ι) := by simpa using ha
    rw [linearIndepOn_insert ha'] at hK ⊢
    obtain ⟨hKt, hKa⟩ := hK
    have hLt := ih hKt
    refine ⟨hLt, fun hmem => hKa ?_⟩
    obtain ⟨l, hl, hla⟩ := (Finsupp.mem_span_image_iff_linearCombination L).1 hmem
    rw [Finsupp.linearCombination_apply, Finsupp.sum] at hla
    have hsupp : ∀ i ∈ l.support, i ∈ (↑t : Set ι) := fun i hi => (Finsupp.mem_supported L l).1 hl hi
    have e1 : ∀ k, ∑ i ∈ l.support, σ (l i) * σ (v i k) = σ (v a k) := by
      intro k
      rw [← hla]
      simp [Finset.sum_apply, map_sum, map_mul]
    have hA : A.mulVec (v a) = ∑ i ∈ l.support, l i • sv σ (v i) := by
      rw [← hla, Matrix.mulVec_sum]
      apply Finset.sum_congr rfl
      intro i _
      rw [Matrix.mulVec_smul, hsol]
    have e2 : ∀ k, ∑ i ∈ l.support, l i * σ (v i k) = σ (v a k) := by
      intro k
      have h1 := congrFun (hsol a) k
      rw [hA] at h1
      simpa [sv, Finset.sum_apply] using h1
    have hfix : ∀ i ∈ l.support, σ (l i) = l i := by
      have hstar := star σ v _ hLt
      rw [linearIndepOn_iff] at hstar
      let l' : ι →₀ L := Finsupp.mapRange (fun x => σ x - x) (by simp) l
      have hl' : l' ∈ Finsupp.supported L L (↑t : Set ι) := by
        rw [Finsupp.mem_supported] at hl ⊢
        exact (Finsupp.support_mapRange).trans hl
      have hcomb : Finsupp.linearCombination L (fun i => sv σ (v i)) l' = 0 := by
        rw [Finsupp.linearCombination_apply, Finsupp.sum_mapRange_index (by intro i; simp)]
        rw [Finsupp.sum]
        funext k
        simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, sv, Pi.zero_apply, sub_mul,
          Finset.sum_sub_distrib, e1, e2, sub_self]
      have h0 := hstar l' hl' hcomb
      intro i _
      have := congrArg (fun f : ι →₀ L => f i) h0
      simp only [l', Finsupp.mapRange_apply, Finsupp.coe_zero, Pi.zero_apply] at this
      exact sub_eq_zero.1 this
    rw [← hla]
    refine Submodule.sum_mem _ (fun i hi => ?_)
    have hiK : l i ∈ fixedField σ := by
      simp [fixedField, hfix i hi]
    have hvi : v i ∈ Submodule.span (fixedField σ) (v '' ↑t) :=
      Submodule.subset_span ⟨i, hsupp i hi, rfl⟩
    have := Submodule.smul_mem (Submodule.span (fixedField σ) (v '' ↑t))
      (⟨l i, hiK⟩ : fixedField σ) hvi
    exact this

end OMA.P_mo_323928

open OMA.P_mo_323928

theorem OMA.solution : type_of% @OMA.S_mo_323928.main := by
  intro L _ σ n m A v hsol hK
  have hK' : LinearIndepOn (fixedField σ) v ↑(Finset.univ : Finset (Fin m)) := by
    rw [Finset.coe_univ]
    exact linearIndepOn_univ_iff.2 hK
  have hL := descent σ A v hsol Finset.univ hK'
  rw [Finset.coe_univ, linearIndepOn_univ_iff] at hL
  have := hL.fintype_card_le_finrank
  simpa using this
