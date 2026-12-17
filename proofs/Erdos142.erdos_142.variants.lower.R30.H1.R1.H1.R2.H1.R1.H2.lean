import OMAReductions.R_Erdos142_erdos_142_variants_lower_R30_H1_R1_H1_R2_H1_R1
open Finset

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R30_H1_R1_H1_R2_H1_R1.H2 := by
  intro S U g hS hg
  have hU : U.Nonempty := by
    obtain ⟨x, hx⟩ := hS
    exact ⟨g x, hg x hx⟩
  obtain ⟨c, hc, hmax⟩ :=
    exists_max_image U (fun c => (S.filter (fun x => g x = c)).card) hU
  refine ⟨S.filter (fun x => g x = c), filter_subset _ _, c, hc,
    fun x hx => (mem_filter.mp hx).2, ?_⟩
  have hmaps : (S : Set ℕ).MapsTo g U := fun x hx => hg x (mem_coe.mp hx)
  rw [card_eq_sum_card_fiberwise hmaps]
  calc (∑ b ∈ U, (S.filter (fun x => g x = b)).card)
      ≤ ∑ _b ∈ U, (S.filter (fun x => g x = c)).card := sum_le_sum hmax
    _ = (S.filter (fun x => g x = c)).card * U.card := by
      rw [sum_const, smul_eq_mul, mul_comm]
