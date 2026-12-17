import OMAStatements.S_arxiv_2608_29400
open Finset
open Module

open OMA.S_arxiv_2608_29400

theorem OMA.solution : type_of% @OMA.S_arxiv_2608_29400.main := by
  intro ι E _ _ s t U V W _ _ _ _ _ _ _ _ _ B₁ B₂ B₃ I J₂ J₃ α
  constructor
  · intro h S hS hI
    have key := h S true hS (fun _ => hI) (fun hf => absurd hf (by simp))
    simp only [if_true, one_mul] at key
    have hle : ∀ i ∈ (univ : Finset ι), finrank ℂ (S i) ≤ finrank ℂ (U i) :=
      fun i _ => Submodule.finrank_le (S i)
    have hsum : (∑ i, finrank ℂ (S i)) = ∑ i, finrank ℂ (U i) :=
      le_antisymm (sum_le_sum hle) (by omega)
    have heq := (sum_eq_sum_iff_of_le hle).1 hsum
    intro i
    exact Submodule.eq_top_of_finrank_eq (heq i (mem_univ i))
  · intro h S framed hS hI _
    cases framed with
    | false => simp
    | true =>
      have htop := h S hS (hI rfl)
      have hs : (∑ i, finrank ℂ (S i)) = ∑ i, finrank ℂ (U i) := by
        refine sum_congr rfl (fun i _ => ?_)
        rw [htop i]
        exact finrank_top ℂ (U i)
      simp only [if_true, one_mul]
      omega
