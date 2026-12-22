import OMAStatements.S_mo_451689
import Mathlib

-- MathOverflow 451689, the two comments. (A) A continuous closed surjection is a quotient map;
-- with connected fibers the preimage of the connected component of f x is the connected
-- component of x (Mathlib's IsCoinducing.preimage_connectedComponent), and Y connected makes it
-- everything. (B) Surjectivity transports transitivity; conversely moving 1 to h in the left regular H-action
-- gives a preimage of h.

namespace OMA.Proof_mo_451689

theorem partA (X Y : Type) [TopologicalSpace X] [TopologicalSpace Y] (f : X → Y)
    (hc : Continuous f) (hs : Function.Surjective f) (hcl : IsClosedMap f)
    (hY : ConnectedSpace Y) (hfib : ∀ y : Y, IsConnected (f ⁻¹' {y})) : ConnectedSpace X := by
  obtain ⟨y⟩ := hY.toNonempty
  obtain ⟨x, -⟩ := hs y
  have hq := hcl.isQuotientMap hc hs
  rw [connectedSpace_iff_connectedComponent]
  refine ⟨x, ?_⟩
  rw [← hq.isCoinducing.preimage_connectedComponent hfib x,
    Set.eq_univ_of_univ_subset (isPreconnected_univ.subset_connectedComponent (Set.mem_univ (f x))),
    Set.preimage_univ]

theorem partB (G H : Type) [Group G] [Group H] (φ : G →* H) :
    Function.Surjective φ ↔
      ∀ (Ω : Type) [MulAction H Ω], (∀ x y : Ω, ∃ h : H, h • x = y) →
        ∀ x y : Ω, ∃ g : G, φ g • x = y := by
  constructor
  · intro hs Ω _ htr x y
    obtain ⟨h, hh⟩ := htr x y
    obtain ⟨g, rfl⟩ := hs h
    exact ⟨g, hh⟩
  · intro hall h
    obtain ⟨g, hg⟩ := hall H (fun x y => ⟨y * x⁻¹, by rw [smul_eq_mul, inv_mul_cancel_right]⟩) 1 h
    exact ⟨g, by simpa only [smul_eq_mul, mul_one] using hg⟩

end OMA.Proof_mo_451689

open OMA.Proof_mo_451689 in
theorem OMA.solution : type_of% @OMA.S_mo_451689.main :=
  ⟨fun X Y _ _ f hc hs hcl hY hfib => partA X Y f hc hs hcl hY hfib,
    fun G H _ _ φ => partB G H φ⟩
