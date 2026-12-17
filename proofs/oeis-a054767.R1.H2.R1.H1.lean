import OMAReductions.R_oeis_a054767_R1_H2_R1

/-!
Proof of `oeis-a054767.R1.H2.R1.H1`:
annihilation of positive Bell-residue periods modulo a prime `p` by the irreducible
Artin-Schreier-Touchard polynomial `X ^ p - X - 1` over `ZMod p`.
-/

namespace OeisA054767R1H2R1H1Proof
open Polynomial Finset

private def umbral (p : ℕ) (P : Polynomial (ZMod p)) : ZMod p :=
  P.sum fun i c => c * (Nat.bell i : ZMod p)

private lemma umbral_add (p : ℕ) (P Q : Polynomial (ZMod p)) :
    umbral p (P + Q) = umbral p P + umbral p Q := by
  unfold umbral
  exact sum_add_index P Q (fun i c => c * (Nat.bell i : ZMod p))
    (fun _ => zero_mul _) (fun _ _ _ => add_mul _ _ _)

private lemma umbral_sub (p : ℕ) (P Q : Polynomial (ZMod p)) :
    umbral p (P - Q) = umbral p P - umbral p Q := by
  have h := umbral_add p (P - Q) Q
  rw [sub_add_cancel] at h
  exact eq_sub_of_add_eq h.symm

private lemma umbral_zero (p : ℕ) : umbral p 0 = 0 := by
  unfold umbral
  simp

private lemma umbral_monomial (p n : ℕ) (c : ZMod p) :
    umbral p (Polynomial.monomial n c) = c * (Nat.bell n : ZMod p) := by
  unfold umbral
  exact sum_monomial_index c (fun i a => a * (Nat.bell i : ZMod p)) (zero_mul _)

private lemma umbral_X_pow (p n : ℕ) :
    umbral p (X ^ n) = (Nat.bell n : ZMod p) := by
  rw [Polynomial.X_pow_eq_monomial, umbral_monomial, one_mul]

private lemma umbral_C_mul (p : ℕ) (c : ZMod p) (P : Polynomial (ZMod p)) :
    umbral p (C c * P) = c * umbral p P := by
  induction P using Polynomial.induction_on' with
  | add P Q ihP ihQ =>
    rw [mul_add, umbral_add, umbral_add, mul_add, ihP, ihQ]
  | monomial n a =>
    rw [Polynomial.C_mul_monomial, umbral_monomial, umbral_monomial, mul_assoc]

private lemma umbral_comp_X_add_one (p : ℕ) (P : Polynomial (ZMod p)) :
    umbral p (P.comp (X + 1)) = umbral p (X * P) := by
  induction P using Polynomial.induction_on' with
  | add P Q ihP ihQ =>
    rw [add_comp, mul_add, umbral_add, umbral_add, ihP, ihQ]
  | monomial n c =>
    have hmon : Polynomial.monomial n c = C c * X ^ n := by
      rw [Polynomial.C_mul_X_pow_eq_monomial]
    rw [hmon, mul_comp, Polynomial.C_comp, pow_comp, Polynomial.X_comp]
    rw [mul_left_comm, umbral_C_mul, umbral_C_mul]
    congr 1
    rw [add_pow, ← pow_succ', umbral_X_pow]
    have hsum : umbral p (∑ m ∈ range (n + 1), X ^ m * 1 ^ (n - m) * (n.choose m : Polynomial (ZMod p))) =
        ∑ m ∈ range (n + 1), umbral p (C (n.choose m : ZMod p) * X ^ m) := by
      have hlin : ∀ (s : Finset ℕ) (f : ℕ → Polynomial (ZMod p)),
          umbral p (∑ m ∈ s, f m) = ∑ m ∈ s, umbral p (f m) := by
        intro s f
        induction s using Finset.induction_on with
        | empty => simp [umbral_zero]
        | insert a t ha ih =>
          rw [sum_insert ha, sum_insert ha, umbral_add, ih]
      rw [hlin]
      refine sum_congr rfl fun m _ => ?_
      simp [mul_comm]
    rw [hsum]
    have hterms : ∑ m ∈ range (n + 1), umbral p (C (n.choose m : ZMod p) * X ^ m) =
        ∑ m ∈ range (n + 1), ((n.choose m * Nat.bell m : ℕ) : ZMod p) := by
      refine sum_congr rfl fun m _ => ?_
      rw [umbral_C_mul, umbral_X_pow, Nat.cast_mul]
    rw [hterms, ← Nat.cast_sum]
    congr 1
    rw [Nat.bell_succ, show Finset.Iic n = range (n + 1) by ext x; simp]
    rw [← sum_range_reflect (fun m => n.choose m * Nat.bell m) (n + 1)]
    refine sum_congr rfl fun m hm => ?_
    rw [mem_range] at hm
    have hsub : n + 1 - 1 - m = n - m := by omega
    rw [hsub, Nat.choose_symm (by omega : m ≤ n)]

private lemma umbral_falling_mul (p : ℕ) :
    ∀ (k : ℕ) (P : Polynomial (ZMod p)),
      umbral p ((∏ j ∈ range k, (X - C (j : ZMod p))) * P) =
        umbral p (P.comp (X + C (k : ZMod p))) := by
  intro k
  induction k with
  | zero =>
    intro P
    simp
  | succ k ih =>
    intro P
    rw [prod_range_succ, mul_assoc]
    have hstep := ih ((X - C (k : ZMod p)) * P)
    rw [hstep, mul_comp, sub_comp, Polynomial.X_comp, Polynomial.C_comp]
    have hcancel : (X + C (k : ZMod p) - C (k : ZMod p)) = X := by ring
    rw [hcancel, ← umbral_comp_X_add_one, comp_assoc]
    have hcomp : (X + C (k : ZMod p)).comp (X + 1) = X + C ((k + 1 : ℕ) : ZMod p) := by
      simp [add_comp, Polynomial.X_comp, add_assoc, add_comm]
    rw [hcomp]

private lemma prod_X_sub_eq_X_pow_sub_X {p : ℕ} (hp : p.Prime) :
    ∏ j ∈ range p, (X - C (j : ZMod p)) = X ^ p - X := by
  have : Fact p.Prime := ⟨hp⟩
  have h1 : ∏ j ∈ range p, (X - C (j : ZMod p)) = ∏ a : ZMod p, (X - C a) := by
    refine prod_nbij' (fun j => (j : ZMod p)) (fun a => a.val) ?_ ?_ ?_ ?_ ?_
    · intro _ _; exact mem_univ _
    · intro a _; exact mem_range.mpr (ZMod.val_lt a)
    · intro j hj; exact ZMod.val_natCast_of_lt (mem_range.mp hj)
    · intro a _; exact ZMod.natCast_zmod_val a
    · intro _ _; rfl
  rw [h1]
  have hdvd : (∏ a : ZMod p, (X - C a)) ∣ X ^ p - X := by
    refine prod_dvd_of_coprime ?_ ?_
    · intro a _ b _ hab
      exact isCoprime_X_sub_C_of_isUnit_sub
        (isUnit_iff_ne_zero.mpr (sub_ne_zero.mpr hab))
    · intro a _
      rw [dvd_iff_isRoot, Polynomial.IsRoot, eval_sub, eval_pow, eval_X, ZMod.pow_card,
        sub_self]
  have hmon1 : (∏ a : ZMod p, (X - C a)).Monic :=
    monic_prod_of_monic _ _ (fun _ _ => monic_X_sub_C _)
  have hmon2 : (X ^ p - X : Polynomial (ZMod p)).Monic := by
    have hlt : (X : Polynomial (ZMod p)).degree < (X ^ p : Polynomial (ZMod p)).degree := by
      rw [degree_X, degree_X_pow]
      exact_mod_cast hp.one_lt
    exact (monic_X_pow p).sub_of_left hlt
  have hdeg1 : (∏ a : ZMod p, (X - C a)).natDegree = p := by
    rw [natDegree_prod_of_monic _ _ (fun _ _ => monic_X_sub_C _)]
    simp [ZMod.card p]
  have hdeg2 : (X ^ p - X : Polynomial (ZMod p)).natDegree ≤ p := by
    refine (natDegree_sub_le _ _).trans (max_le (natDegree_X_pow_le p) ?_)
    rw [natDegree_X]
    exact hp.one_le
  exact (eq_of_monic_of_dvd_of_natDegree_le hmon1 hmon2 hdvd (by omega)).symm

private lemma umbral_touchard_mul {p : ℕ} (hp : p.Prime) (P : Polynomial (ZMod p)) :
    umbral p ((X ^ p - X - 1) * P) = 0 := by
  have h := umbral_falling_mul p p P
  rw [prod_X_sub_eq_X_pow_sub_X hp] at h
  have hp0 : (p : ZMod p) = 0 := ZMod.natCast_self p
  rw [hp0, map_zero, add_zero, comp_X] at h
  have hsub : (X ^ p - X - 1) * P = (X ^ p - X) * P - P := by ring
  rw [hsub, umbral_sub, h, sub_self]

private lemma umbral_period_mul {p m : ℕ}
    (hm : m ∈ OMA.S_oeis_a054767.positiveBellPeriods p) (P : Polynomial (ZMod p)) :
    umbral p ((X ^ m - 1) * P) = 0 := by
  induction P using Polynomial.induction_on' with
  | add P Q ihP ihQ =>
    rw [mul_add, umbral_add, ihP, ihQ, add_zero]
  | monomial n c =>
    rw [← Polynomial.C_mul_X_pow_eq_monomial]
    have hmul : (X ^ m - 1) * (C c * X ^ n) = C c * (X ^ (n + m) - X ^ n) := by
      rw [pow_add]
      ring
    rw [hmul, umbral_C_mul, umbral_sub, umbral_X_pow, umbral_X_pow]
    have heq : (Nat.bell (n + m) : ZMod p) = (Nat.bell n : ZMod p) :=
      (ZMod.natCast_eq_natCast_iff _ _ p).mpr (hm.2 n)
    rw [heq, sub_self, mul_zero]

private lemma comp_shift_cancel {R : Type*} [CommRing R] (f : Polynomial R) (c : R) :
    (f.comp (X + C c)).comp (X - C c) = f := by
  rw [comp_assoc]
  have h : (X + C c).comp (X - C c) = X := by
    rw [add_comp, Polynomial.X_comp, Polynomial.C_comp]
    ring
  rw [h, comp_X]

private lemma irreducible_comp_X_add_C {F : Type*} [Field F] {h : Polynomial F}
    (hh : Irreducible h) (c : F) : Irreducible (h.comp (X + C c)) := by
  have hd_pos : 0 < (h.comp (X + C c)).natDegree := by
    rw [natDegree_comp, natDegree_X_add_C, mul_one]
    exact hh.natDegree_pos
  refine ⟨not_isUnit_of_natDegree_pos _ hd_pos, fun u v huv => ?_⟩
  have heq : h = u.comp (X - C c) * v.comp (X - C c) := by
    calc h = (h.comp (X + C c)).comp (X - C c) := (comp_shift_cancel h c).symm
      _ = (u * v).comp (X - C c) := by rw [huv]
      _ = u.comp (X - C c) * v.comp (X - C c) := mul_comp u v (X - C c)
  have hunit_of : ∀ g : Polynomial F, IsUnit (g.comp (X - C c)) → IsUnit g := by
    intro g hg
    obtain ⟨w, hw⟩ := isUnit_iff_exists_inv.mp hg
    refine isUnit_iff_exists_inv.mpr ⟨w.comp (X + C c), ?_⟩
    have h1 := congrArg (fun P : Polynomial F => P.comp (X + C c)) hw
    rw [mul_comp, one_comp] at h1
    have h2 : (g.comp (X - C c)).comp (X + C c) = g := by
      simpa [sub_eq_add_neg] using comp_shift_cancel g (-c)
    rwa [h2] at h1
  rcases hh.isUnit_or_isUnit heq with hu | hv
  · exact Or.inl (hunit_of u hu)
  · exact Or.inr (hunit_of v hv)

private lemma coeff_sub_one_comp_X_add_C {F : Type*} [Field F] {h : Polynomial F}
    (hh_mon : h.Monic) (hd1 : 1 ≤ h.natDegree) (c : F) :
    (h.comp (X + C c)).coeff (h.natDegree - 1) =
      h.coeff (h.natDegree - 1) + (h.natDegree : F) * c := by
  set d : ℕ := h.natDegree
  have hd_decomp : h = (∑ i ∈ range (d - 1), C (h.coeff i) * X ^ i) +
      C (h.coeff (d - 1)) * X ^ (d - 1) + X ^ d := by
    have hsum := h.as_sum_range' (d + 1) (Nat.lt_succ_self d)
    have hlen : d + 1 = (d - 1) + 1 + 1 := by omega
    rw [hlen, Finset.sum_range_succ, Finset.sum_range_succ] at hsum
    have hd_sub : (d - 1) + 1 = d := by omega
    rw [hd_sub] at hsum
    have htop : Polynomial.monomial d (h.coeff d) = X ^ d := by
      rw [← Polynomial.C_mul_X_pow_eq_monomial]
      have hcd : h.coeff d = 1 := hh_mon.coeff_natDegree
      rw [hcd, map_one, one_mul]
    calc h = (∑ x ∈ range (d - 1), Polynomial.monomial x (h.coeff x)) +
            Polynomial.monomial (d - 1) (h.coeff (d - 1)) +
            Polynomial.monomial d (h.coeff d) := hsum
      _ = (∑ i ∈ range (d - 1), C (h.coeff i) * X ^ i) +
            C (h.coeff (d - 1)) * X ^ (d - 1) + X ^ d := by
          rw [htop, ← Polynomial.C_mul_X_pow_eq_monomial]
          congr 2
          refine sum_congr rfl fun i _ => ?_
          rw [Polynomial.C_mul_X_pow_eq_monomial]
  have hcomp : h.comp (X + C c) =
      (∑ i ∈ range (d - 1), C (h.coeff i) * (X + C c) ^ i) +
        C (h.coeff (d - 1)) * (X + C c) ^ (d - 1) + (X + C c) ^ d := by
    conv_lhs => rw [hd_decomp]
    simp only [add_comp, Polynomial.sum_comp, mul_comp,
      Polynomial.C_comp, pow_comp, Polynomial.X_comp]
  rw [hcomp, Polynomial.coeff_add, Polynomial.coeff_add]
  have hlow0 : (∑ i ∈ range (d - 1), C (h.coeff i) * (X + C c) ^ i).coeff (d - 1) = 0 := by
    rw [finsetSum_coeff]
    refine sum_eq_zero fun i hi => ?_
    have hi_lt : i < d - 1 := mem_range.mp hi
    apply coeff_eq_zero_of_natDegree_lt
    calc (C (h.coeff i) * (X + C c) ^ i).natDegree
        ≤ ((X + C c) ^ i).natDegree := natDegree_C_mul_le _ _
      _ ≤ i * (X + C c).natDegree := natDegree_pow_le
      _ = i := by rw [natDegree_X_add_C, mul_one]
      _ < d - 1 := hi_lt
  have hmid : (C (h.coeff (d - 1)) * (X + C c) ^ (d - 1)).coeff (d - 1) = h.coeff (d - 1) := by
    rw [coeff_C_mul]
    have hmon_pow : ((X + C c) ^ (d - 1)).Monic := (monic_X_add_C c).pow (d - 1)
    have hdeg_pow : ((X + C c) ^ (d - 1)).natDegree = d - 1 := by
      rw [(monic_X_add_C c).natDegree_pow, natDegree_X_add_C, mul_one]
    have hc1 : ((X + C c) ^ (d - 1)).coeff (d - 1) = 1 := by
      have h1 := hmon_pow.coeff_natDegree
      rwa [hdeg_pow] at h1
    rw [hc1, mul_one]
  have htop_c : ((X + C c) ^ d).coeff (d - 1) = (d : F) * c := by
    rw [add_pow, finsetSum_coeff]
    have hmem : d - 1 ∈ range (d + 1) := mem_range.mpr (by omega)
    have hrw : ∀ k ∈ range (d + 1),
        (X ^ k * (C c) ^ (d - k) * (d.choose k : Polynomial F)).coeff (d - 1) =
          if d - 1 = k then c ^ (d - k) * (d.choose k : F) else 0 := by
      intro k _
      have heq : X ^ k * (C c) ^ (d - k) * (d.choose k : Polynomial F) =
          C (c ^ (d - k) * (d.choose k : F)) * X ^ k := by
        rw [map_mul, map_pow, map_natCast]
        ring
      rw [heq, coeff_C_mul, coeff_X_pow]
      by_cases hk : d - 1 = k <;> simp [hk]
    rw [sum_congr rfl hrw, sum_ite_eq _ _]
    simp only [hmem, ite_true]
    have hsub1 : d - (d - 1) = 1 := by omega
    have hch : d.choose (d - 1) = d := by
      rw [← Nat.choose_symm (by omega : d - 1 ≤ d), hsub1, Nat.choose_one_right]
    rw [hsub1, pow_one, hch, mul_comm]
  rw [hlow0, zero_add, hmid, htop_c]

private lemma irreducible_touchard {p : ℕ} (hp : p.Prime) :
    Irreducible (X ^ p - X - 1 : Polynomial (ZMod p)) := by
  have : Fact p.Prime := ⟨hp⟩
  let M : Polynomial (ZMod p) := X ^ p - X - 1
  have hM_eq : M = X ^ p - (X + C 1) := by
    dsimp [M]
    simp [sub_sub]
  have hlt_deg : (X + C 1 : Polynomial (ZMod p)).degree < (X ^ p : Polynomial (ZMod p)).degree := by
    rw [degree_X_add_C, degree_X_pow]
    exact_mod_cast hp.one_lt
  have hM_mon : M.Monic := by
    rw [hM_eq]
    exact (monic_X_pow p).sub_of_left hlt_deg
  have hlt_natdeg : (X + C 1 : Polynomial (ZMod p)).natDegree < (X ^ p : Polynomial (ZMod p)).natDegree := by
    rw [natDegree_X_add_C, natDegree_X_pow]
    exact hp.one_lt
  have hM_deg : M.natDegree = p := by
    rw [hM_eq, natDegree_sub_eq_left_of_natDegree_lt hlt_natdeg, natDegree_X_pow]
  have hM_ne0 : M ≠ 0 := hM_mon.ne_zero
  have hM_nu : ¬ IsUnit M :=
    not_isUnit_of_natDegree_pos M (by rw [hM_deg]; exact hp.pos)
  have hM_noroot : ∀ a : ZMod p, ¬ M.IsRoot a := by
    intro a ha
    rw [Polynomial.IsRoot, eval_sub, eval_sub, eval_pow, eval_X, eval_one,
      ZMod.pow_card, sub_self, zero_sub] at ha
    exact neg_ne_zero.mpr one_ne_zero ha
  have hM_shift : ∀ c : ZMod p, M.comp (X + C c) = M := by
    intro c
    dsimp [M]
    rw [sub_comp, sub_comp, pow_comp,
      Polynomial.X_comp, one_comp, add_pow_char, ← map_pow, ZMod.pow_card]
    ring
  obtain ⟨h₀, hh₀_irr, hh₀_dvd⟩ := WfDvdMonoid.exists_irreducible_factor hM_nu hM_ne0
  have hh₀_lc : h₀.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr hh₀_irr.ne_zero
  let h : Polynomial (ZMod p) := C h₀.leadingCoeff⁻¹ * h₀
  have hu_unit : IsUnit (C h₀.leadingCoeff⁻¹ : Polynomial (ZMod p)) :=
    (IsUnit.mk0 h₀.leadingCoeff⁻¹ (inv_ne_zero hh₀_lc)).map C
  have hh_assoc : Associated h₀ h := associated_unit_mul_left h₀ _ hu_unit |>.symm
  have hh_irr : Irreducible h := hh_assoc.irreducible hh₀_irr
  have hh_mon : h.Monic := by
    rw [Polynomial.Monic, leadingCoeff_mul, leadingCoeff_C,
      inv_mul_cancel₀ hh₀_lc]
  have hh_dvd : h ∣ M := hh_assoc.dvd_iff_dvd_left.mp hh₀_dvd
  set d : ℕ := h.natDegree
  have hd_pos : 1 ≤ d := hh_irr.natDegree_pos
  have hd_le : d ≤ p := by
    rw [← hM_deg]
    exact natDegree_le_of_dvd hh_dvd hM_ne0
  have hd_ne1 : d ≠ 1 := by
    intro hd1
    let a0 : ZMod p := h.coeff 0
    have hh_form : h = C a0 + X := by
      have hs := h.as_sum_range' 2 (by omega : h.natDegree < 2)
      rw [Finset.sum_range_succ, Finset.sum_range_succ, sum_range_zero, zero_add] at hs
      have hc1 : h.coeff 1 = 1 := hd1 ▸ hh_mon.coeff_natDegree
      rw [hc1, ← Polynomial.C_mul_X_pow_eq_monomial, ← Polynomial.C_mul_X_pow_eq_monomial] at hs
      simpa [a0] using hs
    obtain ⟨q, hMq⟩ := hh_dvd
    apply hM_noroot (-a0)
    rw [Polynomial.IsRoot, hMq, eval_mul, hh_form, eval_add, eval_C, eval_X,
      add_neg_cancel, zero_mul]
  by_cases hdp : d = p
  · have hMeq : M = h := eq_of_monic_of_dvd_of_natDegree_le hh_mon hM_mon hh_dvd
      (by omega)
    change Irreducible M
    rwa [hMeq]
  · exfalso
    have hd_lt : d < p := lt_of_le_of_ne hd_le hdp
    have hd_gt1 : 1 < d := lt_of_le_of_ne hd_pos (Ne.symm hd_ne1)
    have hd_cast_ne0 : (d : ZMod p) ≠ 0 := by
      intro h0
      have hdvd_p : p ∣ d := (ZMod.natCast_eq_zero_iff d p).mp h0
      have := Nat.le_of_dvd (by omega) hdvd_p
      omega
    let hc_poly (c : ZMod p) : Polynomial (ZMod p) := h.comp (X + C c)
    have hmon_c : ∀ c : ZMod p, (hc_poly c).Monic := fun c =>
      hh_mon.comp (monic_X_add_C c)
        (by rw [natDegree_X_add_C]; exact one_ne_zero)
    have hirr_c : ∀ c : ZMod p, Irreducible (hc_poly c) := fun c =>
      irreducible_comp_X_add_C hh_irr c
    have hdvd_c : ∀ c : ZMod p, hc_poly c ∣ M := by
      intro c
      obtain ⟨q, hMq⟩ := hh_dvd
      refine ⟨q.comp (X + C c), ?_⟩
      calc M = M.comp (X + C c) := (hM_shift c).symm
        _ = (h * q).comp (X + C c) := by rw [hMq]
        _ = hc_poly c * q.comp (X + C c) := mul_comp h q (X + C c)
    have hcop_c : ∀ a ∈ (univ : Finset (ZMod p)),
        ∀ b ∈ (univ : Finset (ZMod p)), a ≠ b → IsCoprime (hc_poly a) (hc_poly b) := by
      intro a _ b _ hab
      rw [(hirr_c a).coprime_iff_not_dvd]
      intro hdvd_ab
      have hdvd_ba : hc_poly b ∣ hc_poly a := (hirr_c a).dvd_symm (hirr_c b) hdvd_ab
      have heq_ab : hc_poly a = hc_poly b :=
        eq_of_monic_of_associated (hmon_c a) (hmon_c b)
          (associated_of_dvd_dvd hdvd_ab hdvd_ba)
      have hcf := congrArg (fun P : Polynomial (ZMod p) => P.coeff (d - 1)) heq_ab
      dsimp [hc_poly] at hcf
      rw [coeff_sub_one_comp_X_add_C hh_mon hd_pos a,
        coeff_sub_one_comp_X_add_C hh_mon hd_pos b] at hcf
      have hmul0 : (d : ZMod p) * (a - b) = 0 := by linear_combination hcf
      rcases mul_eq_zero.mp hmul0 with h1 | h2
      · exact hd_cast_ne0 h1
      · exact hab (sub_eq_zero.mp h2)
    have hprod_dvd : (∏ c : ZMod p, hc_poly c) ∣ M :=
      prod_dvd_of_coprime hcop_c (fun c _ => hdvd_c c)
    have hprod_deg : (∏ c : ZMod p, hc_poly c).natDegree = p * d := by
      rw [natDegree_prod_of_monic _ _ (fun c _ => hmon_c c)]
      have hdeg_each : ∀ c : ZMod p, (hc_poly c).natDegree = d := fun c => by
        dsimp [hc_poly]
        rw [natDegree_comp, natDegree_X_add_C, mul_one]
      simp [hdeg_each, ZMod.card p]
    have hdeg_le := natDegree_le_of_dvd hprod_dvd hM_ne0
    rw [hprod_deg, hM_deg] at hdeg_le
    nlinarith [hp.two_le]

theorem period_dvd : OMA.R_oeis_a054767_R1_H2_R1.H1 := by
  intro p hp m hm
  have : Fact p.Prime := ⟨hp⟩
  by_contra hndvd
  have hcop : IsCoprime (X ^ p - X - 1 : Polynomial (ZMod p)) (X ^ m - 1) :=
    (irreducible_touchard hp).coprime_iff_not_dvd.mpr hndvd
  obtain ⟨u, v, huv⟩ := hcop
  have hum := congrArg (umbral p) huv
  have hlhs : umbral p (u * (X ^ p - X - 1) + v * (X ^ m - 1)) = 0 := by
    rw [mul_comm u, mul_comm v, umbral_add,
      umbral_touchard_mul hp u, umbral_period_mul hm v, add_zero]
  have hrhs : umbral p 1 = (1 : ZMod p) := by
    have h1 : (1 : Polynomial (ZMod p)) = X ^ 0 := by simp
    rw [h1, umbral_X_pow, Nat.bell_zero, Nat.cast_one]
  rw [hlhs, hrhs] at hum
  exact one_ne_zero hum.symm

end OeisA054767R1H2R1H1Proof

theorem OMA.solution : OMA.R_oeis_a054767_R1_H2_R1.H1 := OeisA054767R1H2R1H1Proof.period_dvd
