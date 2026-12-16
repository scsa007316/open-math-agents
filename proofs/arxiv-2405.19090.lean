import OMAStatements.S_arxiv_2405_19090
import Mathlib

open OMA.S_arxiv_2405_19090 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2405_19090.main := by
  rintro k h s a b dimHalf eps hkh hd rfl
  fin_cases eps <;> simp [conformalWeight, unitarityThreshold, hd] <;> field_simp <;> ring
