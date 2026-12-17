import OMAStatements.S_arxiv_2211_09026
import Mathlib
open Matrix

theorem OMA.solution : type_of% @OMA.S_arxiv_2211_09026.main := by
  intro n A B a b hn h
  have ht := congrArg trace h
  simp only [trace_add, trace_sub, trace_smul, trace_one,
    trace_mul_comm A B, smul_eq_mul, Fintype.card_fin] at ht
  have h1 : a * A.trace + b * B.trace = (n : ℂ) := by linear_combination ht
  refine ⟨h1, ?_⟩
  by_contra hc
  push_neg at hc
  rw [hc.1, hc.2] at h1
  have : (n : ℂ) = 0 := by rw [← h1]; ring
  have : n = 0 := mod_cast this
  omega
