import OMAStatements.S_mo_337462
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_337462.main := by
  intro h
  obtain ⟨s, hs⟩ := h (fun n => Finsupp.single n (1 : ℚ))
  obtain ⟨n, hn⟩ := Finset.exists_notMem s.support
  simpa [OMA.S_mo_337462.comparison, Finsupp.notMem_support_iff.mp hn] using
    DFunLike.congr_fun (congrFun hs n) n
