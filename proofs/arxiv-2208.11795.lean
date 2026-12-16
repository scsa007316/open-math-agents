import OMAStatements.S_arxiv_2208_11795
import Mathlib

open MeasureTheory

private theorem sub {X : Type*} [TopologicalSpace X] [MeasurableSpace X]
    (μ : Measure X) [μ.IsOpenPosMeasure] (U V : Set X)
    (hU : interior (closure U) = U) (hV : interior (closure V) = V)
    (h : μ (U \ V) = 0) : U ⊆ V := by
  have hUo : IsOpen U := hU ▸ isOpen_interior
  have he : U \ closure V = ∅ :=
    (hUo.sdiff isClosed_closure).measure_eq_zero_iff μ |>.mp (measure_mono_null (Set.diff_subset_diff_right subset_closure) h)
  rw [← hV]
  exact interior_maximal (Set.diff_eq_empty.mp he) hUo

theorem OMA.solution : type_of% @OMA.S_arxiv_2208_11795.main := by
  intro X _ _ μ _ U V hU hV h1 h2
  exact Set.Subset.antisymm (sub μ U V hU hV h1) (sub μ V U hV hU h2)
