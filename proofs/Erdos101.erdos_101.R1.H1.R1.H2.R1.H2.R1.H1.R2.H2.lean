import OMAReductions.R_Erdos101_erdos_101_R1_H1_R1_H2_R1_H2_R1_H1_R2

namespace Erdos101R1H2R2H2

open EuclideanGeometry MvPolynomial
open scoped Classical

private lemma irreducible_degree_pos {F : MvPolynomial (Fin 2) ℝ} (h : Irreducible F) :
    0 < F.totalDegree := by
  by_contra! hdeg
  have he := totalDegree_eq_zero_iff_eq_C.mp (Nat.eq_zero_of_le_zero hdeg)
  have hc : F.coeff 0 ≠ 0 := by
    intro hz
    rw [hz, map_zero] at he
    exact h.ne_zero he
  exact h.not_isUnit (he ▸ (isUnit_iff_ne_zero.mpr hc).map C)

private lemma count_factors_le_degree (s : Multiset (MvPolynomial (Fin 2) ℝ))
    (hs : ∀ F ∈ s, Irreducible F) : s.card ≤ s.prod.totalDegree := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons F s ih =>
    have hF := hs F (by simp)
    have hr : ∀ G ∈ s, Irreducible G := fun G hG => hs G (by simp [hG])
    rw [Multiset.card_cons, Multiset.prod_cons, totalDegree_mul_of_isDomain hF.ne_zero
      fun he => (hr 0 (Multiset.prod_eq_zero_iff.1 he)).ne_zero rfl]
    linarith [irreducible_degree_pos hF, ih hr]

theorem component_cover_dvd (d : ℕ) (F : MvPolynomial (Fin 2) ℝ) (hF : F ≠ 0)
    (hdeg : F.totalDegree ≤ d) :
    ∃ C : Finset (MvPolynomial (Fin 2) ℝ), C.card ≤ d ∧
      (∀ g ∈ C, Irreducible g ∧ g.totalDegree ≤ d ∧ g ∣ F) ∧
      ∀ p : ℝ², eval (fun i => p i) F = 0 → ∃ g ∈ C, eval (fun i => p i) g = 0 := by
  classical
  obtain ⟨s, hprime, hassoc⟩ := UniqueFactorizationMonoid.exists_prime_factors F hF
  refine ⟨s.toFinset, ((Multiset.toFinset_card_le _).trans ((count_factors_le_degree s
    fun G hG => (hprime G hG).irreducible).trans (totalDegree_le_of_dvd_of_isDomain hassoc.dvd hF))).trans hdeg, ?_, ?_⟩
  · intro g hg
    rw [Multiset.mem_toFinset] at hg
    have hdvd := (Multiset.dvd_prod hg).trans hassoc.dvd
    exact ⟨(hprime g hg).irreducible, (totalDegree_le_of_dvd_of_isDomain hdvd hF).trans hdeg, hdvd⟩
  · intro p hp
    let e := eval (fun i => p i)
    obtain ⟨g, hg, he⟩ := Multiset.mem_map.1 (Multiset.prod_eq_zero_iff.1
      ((Multiset.prod_hom s e).trans ((Associated.map e hassoc).eq_zero_iff.2 hp)))
    exact ⟨g, Multiset.mem_toFinset.2 hg, he⟩

end Erdos101R1H2R2H2

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R1_H1_R1_H2_R1_H2_R1_H1_R2.H2 :=
  Erdos101R1H2R2H2.component_cover_dvd
