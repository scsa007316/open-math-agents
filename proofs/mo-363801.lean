import OMAStatements.S_mo_363801
import Mathlib
open OMA.S_mo_363801
open Filter Topology

theorem OMA.solution : type_of% @OMA.S_mo_363801.main := by
  intro n k hk hkn M T F V hreg hV hz hsplit p hp hne
  rintro ⟨U,W,X,hU,hpU,hW,hX,hfac,hrest⟩
  obtain ⟨hzero,hker,hran⟩ := hrest p ⟨hp,hpU⟩
  obtain ⟨S,g,hS,hpS,hg,hlevel,hsur,hgker⟩ := hreg p hp
  have hn : U ∈ 𝓝 p := IsOpen.mem_nhds hU hpU
  have hd := ((hW.differentiableOn (by simp) p hpU).differentiableAt hn).hasFDerivAt.clm_apply ((hX.differentiableOn (by simp) p hpU).differentiableAt hn).hasFDerivAt
  rw [hzero, map_zero, add_zero] at hd
  have he : V =ᶠ[𝓝 p] (fun q => W q (X q)) := Filter.mem_of_superset hn (fun q hq => (hfac q hq).1)
  have hgdim := (fderiv ℝ g p).toLinearMap.finrank_range_add_finrank_ker
  have hxdim := (fderiv ℝ X p).toLinearMap.finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr hsur, finrank_top, hgker] at hgdim
  rw [hker] at hxdim
  have hxsur : (fderiv ℝ X p).range = ⊤ := Submodule.eq_top_of_finrank_eq (by omega)
  apply hne
  rw [← hran, he.fderiv_eq.trans hd.fderiv]
  exact (LinearMap.range_comp_of_range_eq_top _ hxsur).symm
