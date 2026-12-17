import OMAReductions.R_mo_268765_R1
import Mathlib

namespace OMA.P_mo_268765

open OMA.S_mo_268765
open LaurentPolynomial

section LaurentHelpers

variable {F : Type} [Field F]

private theorem coeff_one_apply (m : ℤ) :
    (1 : LaurentPolynomial F).coeff m = if m = 0 then 1 else 0 := by
  rw [AddMonoidAlgebra.one_def, AddMonoidAlgebra.coeff_single, Finsupp.single_apply]
  by_cases h : m = 0
  · subst h; simp
  · simp [h, Ne.symm h]

private theorem coeff_add_apply (p q : LaurentPolynomial F) (m : ℤ) :
    (p + q).coeff m = p.coeff m + q.coeff m := by
  rw [AddMonoidAlgebra.coeff_add]; rfl

private theorem coeff_neg_apply (p : LaurentPolynomial F) (m : ℤ) :
    (-p).coeff m = -(p.coeff m) := by
  rw [AddMonoidAlgebra.coeff_neg]; rfl

private theorem coeff_sub_apply (p q : LaurentPolynomial F) (m : ℤ) :
    (p - q).coeff m = p.coeff m - q.coeff m := by
  rw [sub_eq_add_neg, coeff_add_apply, coeff_neg_apply, sub_eq_add_neg]

private theorem coeff_sum_apply {ι : Type*} (s : Finset ι) (f : ι → LaurentPolynomial F) (m : ℤ) :
    (∑ i ∈ s, f i).coeff m = ∑ i ∈ s, (f i).coeff m := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, coeff_add_apply, ih]

private theorem coeff_smul_int_apply (z : ℤ) (p : LaurentPolynomial F) (m : ℤ) :
    (z • p).coeff m = z • (p.coeff m) := by
  have h : (z • p).coeff = z • p.coeff := by
    induction z using Int.induction_on with
    | zero => simp [AddMonoidAlgebra.coeff_zero]
    | succ k ih =>
      rw [add_zsmul, add_zsmul, one_zsmul, one_zsmul, AddMonoidAlgebra.coeff_add, ih]
    | pred k ih =>
      rw [sub_zsmul, sub_zsmul, one_zsmul, one_zsmul,
        AddMonoidAlgebra.coeff_add, AddMonoidAlgebra.coeff_neg, ih]
  rw [h]; rfl

private theorem coeff_smul_units_int_apply (u : ℤˣ) (p : LaurentPolynomial F) (m : ℤ) :
    (u • p).coeff m = u • (p.coeff m) := by
  rw [Units.smul_def, Units.smul_def]
  exact coeff_smul_int_apply (u : ℤ) p m

private theorem coeff_mul_pos {p q : LaurentPolynomial F}
    (hp : ∀ k : ℤ, k < 0 → p.coeff k = 0)
    (hq : ∀ k : ℤ, k < 0 → q.coeff k = 0) :
    (∀ m : ℤ, m < 0 → (p * q).coeff m = 0) ∧
    (p * q).coeff 0 = p.coeff 0 * q.coeff 0 := by
  constructor
  · intro m hm
    rw [AddMonoidAlgebra.coeff_mul]
    rw [Finsupp.sum]; apply Finset.sum_eq_zero
    intro m₁ hm₁
    rw [Finsupp.sum]; apply Finset.sum_eq_zero
    intro m₂ hm₂
    split_ifs with h
    · have h1 : ¬ m₁ < 0 := fun hlt => (Finsupp.mem_support_iff.mp hm₁) (hp m₁ hlt)
      have h2 : ¬ m₂ < 0 := fun hlt => (Finsupp.mem_support_iff.mp hm₂) (hq m₂ hlt)
      omega
    · rfl
  · rw [AddMonoidAlgebra.coeff_mul]
    rw [Finsupp.sum, Finset.sum_eq_single 0]
    · rw [Finsupp.sum, Finset.sum_eq_single 0]
      · simp
      · intro m₂ _ hm₂
        split_ifs with h
        · omega
        · rfl
      · intro h0
        have hq0 : q.coeff 0 = 0 := Finsupp.notMem_support_iff.mp h0
        simp [hq0]
    · intro m₁ hm₁ hm₁0
      have h1 : 0 < m₁ := by
        have hne : ¬ m₁ < 0 := fun hlt => (Finsupp.mem_support_iff.mp hm₁) (hp m₁ hlt)
        omega
      rw [Finsupp.sum]; apply Finset.sum_eq_zero
      intro m₂ hm₂
      split_ifs with h
      · have h2 : ¬ m₂ < 0 := fun hlt => (Finsupp.mem_support_iff.mp hm₂) (hq m₂ hlt)
        omega
      · rfl
    · intro h0
      have hp0 : p.coeff 0 = 0 := Finsupp.notMem_support_iff.mp h0
      simp [hp0]

private theorem coeff_mul_neg {p q : LaurentPolynomial F}
    (hp : ∀ k : ℤ, 0 < k → p.coeff k = 0)
    (hq : ∀ k : ℤ, 0 < k → q.coeff k = 0) :
    (∀ m : ℤ, 0 < m → (p * q).coeff m = 0) ∧
    (p * q).coeff 0 = p.coeff 0 * q.coeff 0 := by
  constructor
  · intro m hm
    rw [AddMonoidAlgebra.coeff_mul]
    rw [Finsupp.sum]; apply Finset.sum_eq_zero
    intro m₁ hm₁
    rw [Finsupp.sum]; apply Finset.sum_eq_zero
    intro m₂ hm₂
    split_ifs with h
    · have h1 : ¬ 0 < m₁ := fun hgt => (Finsupp.mem_support_iff.mp hm₁) (hp m₁ hgt)
      have h2 : ¬ 0 < m₂ := fun hgt => (Finsupp.mem_support_iff.mp hm₂) (hq m₂ hgt)
      omega
    · rfl
  · rw [AddMonoidAlgebra.coeff_mul]
    rw [Finsupp.sum, Finset.sum_eq_single 0]
    · rw [Finsupp.sum, Finset.sum_eq_single 0]
      · simp
      · intro m₂ _ hm₂
        split_ifs with h
        · omega
        · rfl
      · intro h0
        have hq0 : q.coeff 0 = 0 := Finsupp.notMem_support_iff.mp h0
        simp [hq0]
    · intro m₁ hm₁ hm₁0
      have h1 : m₁ < 0 := by
        have hne : ¬ 0 < m₁ := fun hgt => (Finsupp.mem_support_iff.mp hm₁) (hp m₁ hgt)
        omega
      rw [Finsupp.sum]; apply Finset.sum_eq_zero
      intro m₂ hm₂
      split_ifs with h
      · have h2 : ¬ 0 < m₂ := fun hgt => (Finsupp.mem_support_iff.mp hm₂) (hq m₂ hgt)
        omega
      · rfl
    · intro h0
      have hp0 : p.coeff 0 = 0 := Finsupp.notMem_support_iff.mp h0
      simp [hp0]

private theorem coeff_mul_strictNeg {p q : LaurentPolynomial F}
    (hp : ∀ k : ℤ, 0 < k → p.coeff k = 0)
    (hq : ∀ k : ℤ, 0 ≤ k → q.coeff k = 0) :
    ∀ m : ℤ, 0 ≤ m → (p * q).coeff m = 0 := by
  intro m hm
  rw [AddMonoidAlgebra.coeff_mul]
  rw [Finsupp.sum]; apply Finset.sum_eq_zero
  intro m₁ hm₁
  rw [Finsupp.sum]; apply Finset.sum_eq_zero
  intro m₂ hm₂
  split_ifs with h
  · have h1 : ¬ 0 < m₁ := fun hgt => (Finsupp.mem_support_iff.mp hm₁) (hp m₁ hgt)
    have h2 : ¬ 0 ≤ m₂ := fun hge => (Finsupp.mem_support_iff.mp hm₂) (hq m₂ hge)
    omega
  · rfl

private theorem coeff_prod_pos {ι : Type*} (s : Finset ι) (f : ι → LaurentPolynomial F)
    (hf : ∀ i ∈ s, ∀ k : ℤ, k < 0 → (f i).coeff k = 0) :
    (∀ m : ℤ, m < 0 → (∏ i ∈ s, f i).coeff m = 0) ∧
    (∏ i ∈ s, f i).coeff 0 = ∏ i ∈ s, (f i).coeff 0 := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    constructor
    · intro m hm; rw [Finset.prod_empty, coeff_one_apply, if_neg (ne_of_lt hm)]
    · rw [Finset.prod_empty, Finset.prod_empty, coeff_one_apply, if_pos rfl]
  | insert a s ha ih =>
    have hfa := hf a (Finset.mem_insert_self a s)
    have ih' := ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))
    have hmul := coeff_mul_pos hfa ih'.1
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    exact ⟨hmul.1, by rw [hmul.2, ih'.2]⟩

private theorem coeff_prod_neg {ι : Type*} (s : Finset ι) (f : ι → LaurentPolynomial F)
    (hf : ∀ i ∈ s, ∀ k : ℤ, 0 < k → (f i).coeff k = 0) :
    (∀ m : ℤ, 0 < m → (∏ i ∈ s, f i).coeff m = 0) ∧
    (∏ i ∈ s, f i).coeff 0 = ∏ i ∈ s, (f i).coeff 0 := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    constructor
    · intro m hm; rw [Finset.prod_empty, coeff_one_apply, if_neg (ne_of_gt hm)]
    · rw [Finset.prod_empty, Finset.prod_empty, coeff_one_apply, if_pos rfl]
  | insert a s ha ih =>
    have hfa := hf a (Finset.mem_insert_self a s)
    have ih' := ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))
    have hmul := coeff_mul_neg hfa ih'.1
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    exact ⟨hmul.1, by rw [hmul.2, ih'.2]⟩

private theorem truncPos_coeff (p : LaurentPolynomial F) (m : ℤ) :
    (truncPos p).coeff m = if 0 ≤ m then p.coeff m else 0 := by
  change (Finsupp.filter (fun r : ℤ => 0 ≤ r) p.coeff) m = if 0 ≤ m then p.coeff m else 0
  exact Finsupp.filter_apply _ _ _

private theorem truncPos_eq_self {p : LaurentPolynomial F}
    (hp : ∀ k : ℤ, k < 0 → p.coeff k = 0) : truncPos p = p := by
  ext m
  rw [truncPos_coeff]
  split_ifs with h
  · rfl
  · exact (hp m (not_le.mp h)).symm

private theorem coeff_one_matrix {n : ℕ} (i j : Fin n) (m : ℤ) :
    ((1 : Matrix (Fin n) (Fin n) (LaurentPolynomial F)) i j).coeff m =
      if i = j ∧ m = 0 then 1 else 0 := by
  by_cases hij : i = j
  · subst hij
    simp [Matrix.one_apply_eq, coeff_one_apply]
  · simp [Matrix.one_apply_ne hij, hij]

end LaurentHelpers

section MatrixLoopHelpers

variable {F : Type} [Field F] {n : ℕ}

private theorem det_pos {M : Matrix (Fin n) (Fin n) (LaurentPolynomial F)} (hM : isPosLoop M) :
    (∀ k : ℤ, k < 0 → M.det.coeff k = 0) ∧ M.det.coeff 0 = (evalZero M).det := by
  constructor
  · intro k hk
    rw [Matrix.det_apply, coeff_sum_apply]
    apply Finset.sum_eq_zero
    intro σ _
    rw [coeff_smul_units_int_apply]
    have hprod := (coeff_prod_pos Finset.univ (fun i => M (σ i) i) (fun i _ => hM (σ i) i)).1 k hk
    rw [hprod, smul_zero]
  · rw [Matrix.det_apply, Matrix.det_apply, coeff_sum_apply]
    apply Finset.sum_congr rfl
    intro σ _
    rw [coeff_smul_units_int_apply]
    congr 1
    exact (coeff_prod_pos Finset.univ (fun i => M (σ i) i) (fun i _ => hM (σ i) i)).2

private theorem det_neg {M : Matrix (Fin n) (Fin n) (LaurentPolynomial F)} (hM : isNegLoop M) :
    (∀ k : ℤ, 0 < k → M.det.coeff k = 0) ∧ M.det.coeff 0 = (evalZero M).det := by
  constructor
  · intro k hk
    rw [Matrix.det_apply, coeff_sum_apply]
    apply Finset.sum_eq_zero
    intro σ _
    rw [coeff_smul_units_int_apply]
    have hprod := (coeff_prod_neg Finset.univ (fun i => M (σ i) i) (fun i _ => hM (σ i) i)).1 k hk
    rw [hprod, smul_zero]
  · rw [Matrix.det_apply, Matrix.det_apply, coeff_sum_apply]
    apply Finset.sum_congr rfl
    intro σ _
    rw [coeff_smul_units_int_apply]
    congr 1
    exact (coeff_prod_neg Finset.univ (fun i => M (σ i) i) (fun i _ => hM (σ i) i)).2

private theorem isPosLoop_updateRow {M : Matrix (Fin n) (Fin n) (LaurentPolynomial F)}
    (hM : isPosLoop M) (j i : Fin n) :
    isPosLoop (M.updateRow j (Pi.single i 1)) ∧
    evalZero (M.updateRow j (Pi.single i 1)) = (evalZero M).updateRow j (Pi.single i 1) := by
  constructor
  · intro r c k hk
    by_cases hr : r = j
    · subst hr
      rw [Matrix.updateRow_self]
      by_cases hc : c = i
      · subst hc; simp [Pi.single_eq_same, coeff_one_apply, ne_of_lt hk]
      · simp [Pi.single_eq_of_ne hc]
    · rw [Matrix.updateRow_ne hr]
      exact hM r c k hk
  · ext r c
    by_cases hr : r = j
    · subst hr
      simp only [evalZero, Matrix.updateRow_self]
      by_cases hc : c = i
      · subst hc; simp [Pi.single_eq_same]
      · simp [Pi.single_eq_of_ne hc]
    · simp [evalZero, Matrix.updateRow_ne hr]

private theorem isNegLoop_updateRow {M : Matrix (Fin n) (Fin n) (LaurentPolynomial F)}
    (hM : isNegLoop M) (j i : Fin n) :
    isNegLoop (M.updateRow j (Pi.single i 1)) ∧
    evalZero (M.updateRow j (Pi.single i 1)) = (evalZero M).updateRow j (Pi.single i 1) := by
  constructor
  · intro r c k hk
    by_cases hr : r = j
    · subst hr
      rw [Matrix.updateRow_self]
      by_cases hc : c = i
      · subst hc; simp [Pi.single_eq_same, coeff_one_apply, ne_of_gt hk]
      · simp [Pi.single_eq_of_ne hc]
    · rw [Matrix.updateRow_ne hr]
      exact hM r c k hk
  · ext r c
    by_cases hr : r = j
    · subst hr
      simp only [evalZero, Matrix.updateRow_self]
      by_cases hc : c = i
      · subst hc; simp [Pi.single_eq_same]
      · simp [Pi.single_eq_of_ne hc]
    · simp [evalZero, Matrix.updateRow_ne hr]

private theorem isPosLoop_adjugate {M : Matrix (Fin n) (Fin n) (LaurentPolynomial F)}
    (hM : isPosLoop M) :
    isPosLoop M.adjugate ∧ evalZero M.adjugate = (evalZero M).adjugate := by
  constructor
  · intro i j k hk
    rw [Matrix.adjugate_apply]
    exact (det_pos (isPosLoop_updateRow hM j i).1).1 k hk
  · ext i j
    simp only [evalZero, Matrix.adjugate_apply]
    rw [(det_pos (isPosLoop_updateRow hM j i).1).2, (isPosLoop_updateRow hM j i).2]

private theorem isNegLoop_adjugate {M : Matrix (Fin n) (Fin n) (LaurentPolynomial F)}
    (hM : isNegLoop M) :
    isNegLoop M.adjugate ∧ evalZero M.adjugate = (evalZero M).adjugate := by
  constructor
  · intro i j k hk
    rw [Matrix.adjugate_apply]
    exact (det_neg (isNegLoop_updateRow hM j i).1).1 k hk
  · ext i j
    simp only [evalZero, Matrix.adjugate_apply]
    rw [(det_neg (isNegLoop_updateRow hM j i).1).2, (isNegLoop_updateRow hM j i).2]

private theorem mul_adjugate_of_det_one {R : Type} [CommRing R] {M : Matrix (Fin n) (Fin n) R}
    (h : M.det = 1) : M * M.adjugate = 1 := by
  rw [Matrix.mul_adjugate, h, one_smul]

private theorem adjugate_mul_of_det_one {R : Type} [CommRing R] {M : Matrix (Fin n) (Fin n) R}
    (h : M.det = 1) : M.adjugate * M = 1 := by
  rw [Matrix.adjugate_mul, h, one_smul]

private theorem det_adjugate_of_det_one {R : Type} [CommRing R] {M : Matrix (Fin n) (Fin n) R}
    (h : M.det = 1) : M.adjugate.det = 1 := by
  have h1 : (M * M.adjugate).det = 1 := by rw [mul_adjugate_of_det_one h, Matrix.det_one]
  rw [Matrix.det_mul, h, one_mul] at h1
  exact h1

private theorem inGMinus_adjugate {g : Matrix (Fin n) (Fin n) (LaurentPolynomial F)}
    (hg : inGMinus g) : inGMinus g.adjugate := by
  have ha := isNegLoop_adjugate hg.2.1
  refine ⟨det_adjugate_of_det_one hg.1, ha.1, ?_⟩
  rw [ha.2, hg.2.2, Matrix.adjugate_one]

private theorem inGPlus_adjugate {g : Matrix (Fin n) (Fin n) (LaurentPolynomial F)}
    (hg : inGPlus g) : inGPlus g.adjugate :=
  ⟨det_adjugate_of_det_one hg.1, (isPosLoop_adjugate hg.2).1⟩

end MatrixLoopHelpers

section Part3Birkhoff

variable {F : Type} [Field F] {n : ℕ}

private theorem mulVec_pos {M : Matrix (Fin n) (Fin n) (LaurentPolynomial F)} (hM : isPosLoop M)
    {v : Fin n → LaurentPolynomial F} (hv : ∀ i, ∀ m : ℤ, m < 0 → (v i).coeff m = 0) :
    ∀ i, ∀ m : ℤ, m < 0 → (M.mulVec v i).coeff m = 0 := by
  intro i m hm
  rw [Matrix.mulVec, dotProduct, coeff_sum_apply]
  apply Finset.sum_eq_zero
  intro j _
  exact (coeff_mul_pos (hM i j) (hv j)).1 m hm

private theorem truncPos_mulVec_of_neg {g : Matrix (Fin n) (Fin n) (LaurentPolynomial F)}
    (hg : isNegLoop g) (v : Fin n → LaurentPolynomial F) (i : Fin n) :
    truncPos (g.mulVec (fun j => truncPos (v j)) i) = truncPos (g.mulVec v i) := by
  ext m
  rw [truncPos_coeff, truncPos_coeff]
  split_ifs with hm
  · have hdiff : g.mulVec v i - g.mulVec (fun j => truncPos (v j)) i =
        g.mulVec (fun j => v j - truncPos (v j)) i := by
      simp only [Matrix.mulVec, dotProduct, ← Finset.sum_sub_distrib, mul_sub]
    have hzero : (g.mulVec (fun j => v j - truncPos (v j)) i).coeff m = 0 := by
      rw [Matrix.mulVec, dotProduct, coeff_sum_apply]
      apply Finset.sum_eq_zero
      intro j _
      apply coeff_mul_strictNeg (hg i j) _ m hm
      intro r hr
      rw [coeff_sub_apply, truncPos_coeff, if_pos hr, sub_self]
    have hsub : (g.mulVec v i).coeff m - (g.mulVec (fun j => truncPos (v j)) i).coeff m = 0 := by
      rw [← coeff_sub_apply, hdiff, hzero]
    exact (sub_eq_zero.mp hsub).symm
  · rfl

private theorem birkhoff_iff_toeplitzPos
    (M : Matrix (Fin n) (Fin n) (LaurentPolynomial F)) (hdet : M.det = 1) :
    (∃ gNeg gPos : Matrix (Fin n) (Fin n) (LaurentPolynomial F),
      inGMinus gNeg ∧ inGPlus gPos ∧ M = gNeg * gPos) ↔
    Function.Bijective (toeplitzPos M) := by
  constructor
  · rintro ⟨gNeg, gPos, hgNeg, hgPos, rfl⟩
    have hgNeg' := inGMinus_adjugate hgNeg
    have hgPos' := inGPlus_adjugate hgPos
    let inv : PosVec F n → PosVec F n := fun v =>
      ⟨gPos.adjugate.mulVec (toeplitzPos gNeg.adjugate v).1,
        mulVec_pos hgPos'.2 (toeplitzPos gNeg.adjugate v).2⟩
    refine Function.bijective_iff_has_inverse.mpr ⟨inv, ?_, ?_⟩
    · intro v
      apply Subtype.ext
      funext i
      change gPos.adjugate.mulVec (fun r => truncPos (gNeg.adjugate.mulVec
        (fun s => truncPos ((gNeg * gPos).mulVec v.1 s)) r)) i = v.1 i
      have h1 : (fun r => truncPos (gNeg.adjugate.mulVec
          (fun s => truncPos ((gNeg * gPos).mulVec v.1 s)) r)) = gPos.mulVec v.1 := by
        funext r
        rw [truncPos_mulVec_of_neg hgNeg'.2.1, Matrix.mulVec_mulVec, ← Matrix.mul_assoc,
          adjugate_mul_of_det_one hgNeg.1, Matrix.one_mul]
        exact truncPos_eq_self (mulVec_pos hgPos.2 v.2 r)
      rw [h1, Matrix.mulVec_mulVec, adjugate_mul_of_det_one hgPos.1, Matrix.one_mulVec]
    · intro v
      apply Subtype.ext
      funext i
      change truncPos ((gNeg * gPos).mulVec (gPos.adjugate.mulVec
        (fun r => truncPos (gNeg.adjugate.mulVec v.1 r))) i) = v.1 i
      rw [Matrix.mulVec_mulVec, Matrix.mul_assoc, mul_adjugate_of_det_one hgPos.1, Matrix.mul_one,
        truncPos_mulVec_of_neg hgNeg.2.1, Matrix.mulVec_mulVec, mul_adjugate_of_det_one hgNeg.1,
        Matrix.one_mulVec]
      exact truncPos_eq_self (v.2 i)
  · intro hbij
    have hsurj := hbij.2
    have hcol : ∀ j : Fin n, ∃ c : PosVec F n,
        toeplitzPos M c = ⟨Pi.single j (1 : LaurentPolynomial F), fun i m hm => by
          by_cases hij : i = j
          · subst hij; simp [Pi.single_eq_same, coeff_one_apply, ne_of_lt hm]
          · simp [Pi.single_eq_of_ne hij]⟩ := fun j => hsurj _
    choose c hc using hcol
    let Cmat : Matrix (Fin n) (Fin n) (LaurentPolynomial F) := fun i j => (c j).1 i
    have hCpos : isPosLoop Cmat := fun i j m hm => (c j).2 i m hm
    let gNeg : Matrix (Fin n) (Fin n) (LaurentPolynomial F) := M * Cmat
    have hgNeg_trunc : ∀ i j : Fin n,
        truncPos (gNeg i j) = (1 : Matrix (Fin n) (Fin n) (LaurentPolynomial F)) i j := by
      intro i j
      have hmul : gNeg i j = M.mulVec (c j).1 i := by
        change (M * Cmat) i j = _; rw [Matrix.mul_apply]; rfl
      rw [hmul]
      have hcij := congr_fun (congr_arg Subtype.val (hc j)) i
      change truncPos (M.mulVec (c j).1 i) = Pi.single (M := fun _ => LaurentPolynomial F) j 1 i at hcij
      rw [hcij]
      by_cases hij : i = j
      · subst hij; simp [Pi.single_eq_same, Matrix.one_apply_eq]
      · simp [Pi.single_eq_of_ne hij, Matrix.one_apply_ne hij]
    have hgNeg_neg : isNegLoop gNeg := by
      intro i j m hm
      have h1 := congr_arg (fun p : LaurentPolynomial F => p.coeff m) (hgNeg_trunc i j)
      rw [truncPos_coeff, if_pos (le_of_lt hm), coeff_one_matrix,
        if_neg (fun h => ne_of_gt hm h.2)] at h1
      exact h1
    have hgNeg_zero : evalZero gNeg = 1 := by
      ext i j
      have h1 := congr_arg (fun p : LaurentPolynomial F => p.coeff 0) (hgNeg_trunc i j)
      rw [truncPos_coeff, if_pos (le_refl 0), coeff_one_matrix] at h1
      simpa [evalZero, Matrix.one_apply] using h1
    have hdet_eq : gNeg.det = Cmat.det := by
      simp [gNeg, Matrix.det_mul, hdet]
    have hdet_C : Cmat.det = 1 := by
      ext m
      rw [coeff_one_apply]
      rcases lt_trichotomy m 0 with hlt | rfl | hgt
      · rw [(det_pos hCpos).1 m hlt, if_neg (ne_of_lt hlt)]
      · rw [← hdet_eq, (det_neg hgNeg_neg).2, hgNeg_zero, Matrix.det_one, if_pos rfl]
      · rw [← hdet_eq, (det_neg hgNeg_neg).1 m hgt, if_neg (ne_of_gt hgt)]
    have hdet_gNeg : gNeg.det = 1 := by rw [hdet_eq, hdet_C]
    refine ⟨gNeg, Cmat.adjugate, ⟨hdet_gNeg, hgNeg_neg, hgNeg_zero⟩,
      ⟨det_adjugate_of_det_one hdet_C, (isPosLoop_adjugate hCpos).1⟩, ?_⟩
    calc M = M * (Cmat * Cmat.adjugate) := by rw [mul_adjugate_of_det_one hdet_C, Matrix.mul_one]
      _ = gNeg * Cmat.adjugate := by rw [Matrix.mul_assoc]

end Part3Birkhoff

section Part6Periodic

variable {F : Type} [Field F] {n : ℕ}

private theorem toPeriodic_periodic (hn : 0 < n)
    (M : Matrix (Fin n) (Fin n) (LaurentPolynomial F)) (i j : ℤ) :
    toPeriodic hn M (i + n) (j + n) = toPeriodic hn M i j := by
  have hpos : (0 : ℤ) < (n : ℤ) := Int.natCast_pos.mpr hn
  have hne : (n : ℤ) ≠ 0 := ne_of_gt hpos
  simp only [toPeriodic]
  have hmod_i : (i + (n : ℤ)) % (n : ℤ) = i % (n : ℤ) := Int.add_emod_right i (n : ℤ)
  have hmod_j : (j + (n : ℤ)) % (n : ℤ) = j % (n : ℤ) := Int.add_emod_right j (n : ℤ)
  have hdiv_i : (i + (n : ℤ)) / (n : ℤ) = i / (n : ℤ) + 1 := by
    simpa [one_mul] using Int.add_mul_ediv_right i 1 hne
  have hdiv_j : (j + (n : ℤ)) / (n : ℤ) = j / (n : ℤ) + 1 := by
    simpa [one_mul] using Int.add_mul_ediv_right j 1 hne
  have hsub : (j + (n : ℤ)) / (n : ℤ) - (i + (n : ℤ)) / (n : ℤ) = j / (n : ℤ) - i / (n : ℤ) := by
    rw [hdiv_i, hdiv_j]; omega
  rw [hsub]
  have hi1 := Int.emod_nonneg (i + (n : ℤ)) hne
  have hi2 := Int.emod_lt_of_pos (i + (n : ℤ)) hpos
  have hi3 := Int.emod_nonneg i hne
  have hi4 := Int.emod_lt_of_pos i hpos
  have hj1 := Int.emod_nonneg (j + (n : ℤ)) hne
  have hj2 := Int.emod_lt_of_pos (j + (n : ℤ)) hpos
  have hj3 := Int.emod_nonneg j hne
  have hj4 := Int.emod_lt_of_pos j hpos
  have hi_fin : (⟨((i + (n : ℤ)) % (n : ℤ)).toNat, by omega⟩ : Fin n) =
      ⟨(i % (n : ℤ)).toNat, by omega⟩ := Fin.ext (by simp [hmod_i])
  have hj_fin : (⟨((j + (n : ℤ)) % (n : ℤ)).toNat, by omega⟩ : Fin n) =
      ⟨(j % (n : ℤ)).toNat, by omega⟩ := Fin.ext (by simp [hmod_j])
  rw [hi_fin, hj_fin]

private theorem toPeriodic_eval (hn : 0 < n)
    (M : Matrix (Fin n) (Fin n) (LaurentPolynomial F)) (r s : Fin n) (q : ℤ) :
    toPeriodic hn M (r.val : ℤ) (q * (n : ℤ) + (s.val : ℤ)) = (M r s).coeff q := by
  have hpos : (0 : ℤ) < (n : ℤ) := Int.natCast_pos.mpr hn
  have hne : (n : ℤ) ≠ 0 := ne_of_gt hpos
  have hr_mod : (r.val : ℤ) % (n : ℤ) = (r.val : ℤ) :=
    Int.emod_eq_of_lt (Int.natCast_nonneg r.val) (Int.ofNat_lt.mpr r.isLt)
  have hr_div : (r.val : ℤ) / (n : ℤ) = 0 :=
    Int.ediv_eq_zero_of_lt (Int.natCast_nonneg r.val) (Int.ofNat_lt.mpr r.isLt)
  have hs_mod : (q * (n : ℤ) + (s.val : ℤ)) % (n : ℤ) = (s.val : ℤ) := by
    rw [Int.add_comm, Int.add_mul_emod_self_right]
    exact Int.emod_eq_of_lt (Int.natCast_nonneg s.val) (Int.ofNat_lt.mpr s.isLt)
  have hs_div : (q * (n : ℤ) + (s.val : ℤ)) / (n : ℤ) = q := by
    rw [Int.add_comm, Int.add_mul_ediv_right _ _ hne,
      Int.ediv_eq_zero_of_lt (Int.natCast_nonneg s.val) (Int.ofNat_lt.mpr s.isLt), zero_add]
  simp only [toPeriodic, hr_div, hs_div, sub_zero]
  have h1 : (⟨((r.val : ℤ) % (n : ℤ)).toNat, by omega⟩ : Fin n) = r := by
    apply Fin.ext; simp [hr_mod]
  have h2 : (⟨((q * (n : ℤ) + (s.val : ℤ)) % (n : ℤ)).toNat, by omega⟩ : Fin n) = s := by
    apply Fin.ext; simp [hs_mod]
  rw [h1, h2]

private theorem toPeriodic_injective (hn : 0 < n)
    (M N : Matrix (Fin n) (Fin n) (LaurentPolynomial F))
    (h : toPeriodic hn M = toPeriodic hn N) : M = N := by
  ext r s q
  rw [← toPeriodic_eval hn M r s q, ← toPeriodic_eval hn N r s q, h]

private theorem inBMin_iff_toPeriodic (hn : 0 < n)
    (M : Matrix (Fin n) (Fin n) (LaurentPolynomial F)) :
    inBMin M ↔ (M.det = 1 ∧ ∀ i j : ℤ, j < i → toPeriodic hn M i j = 0) := by
  have hpos : (0 : ℤ) < (n : ℤ) := Int.natCast_pos.mpr hn
  constructor
  · rintro ⟨hdet, hposM, htri⟩
    refine ⟨hdet, fun i j hji => ?_⟩
    simp only [toPeriodic]
    have hi_eq : (n : ℤ) * (i / (n : ℤ)) + i % (n : ℤ) = i := Int.mul_ediv_add_emod i (n : ℤ)
    have hj_eq : (n : ℤ) * (j / (n : ℤ)) + j % (n : ℤ) = j := Int.mul_ediv_add_emod j (n : ℤ)
    have hi_nn : 0 ≤ i % (n : ℤ) := Int.emod_nonneg i (ne_of_gt hpos)
    have hi_lt : i % (n : ℤ) < (n : ℤ) := Int.emod_lt_of_pos i hpos
    have hj_nn : 0 ≤ j % (n : ℤ) := Int.emod_nonneg j (ne_of_gt hpos)
    have hj_lt : j % (n : ℤ) < (n : ℤ) := Int.emod_lt_of_pos j hpos
    rcases lt_trichotomy (j / (n : ℤ)) (i / (n : ℤ)) with hlt | heq | hgt
    · exact hposM _ _ (j / (n : ℤ) - i / (n : ℤ)) (by omega)
    · rw [heq, sub_self]
      have hmul_eq : (n : ℤ) * (j / (n : ℤ)) = (n : ℤ) * (i / (n : ℤ)) := by rw [heq]
      have hrm : j % (n : ℤ) < i % (n : ℤ) := by omega
      exact htri _ _ (Fin.mk_lt_mk.mpr (by omega))
    · exfalso
      have h1 : (n : ℤ) * (i / (n : ℤ) + 1) ≤ (n : ℤ) * (j / (n : ℤ)) :=
        Int.mul_le_mul_of_nonneg_left (by omega) (le_of_lt hpos)
      rw [Int.mul_add, Int.mul_one] at h1
      omega
  · rintro ⟨hdet, hzero⟩
    refine ⟨hdet, fun r s q hq => ?_, fun r s hrs => ?_⟩
    · rw [← toPeriodic_eval hn M r s q]
      apply hzero
      have h1 : q * (n : ℤ) ≤ -((n : ℤ)) := by
        have := Int.mul_le_mul_of_nonneg_right (show q ≤ -1 by omega) (le_of_lt hpos)
        simpa using this
      have hs : (s.val : ℤ) < (n : ℤ) := Int.ofNat_lt.mpr s.isLt
      have hr : (0 : ℤ) ≤ (r.val : ℤ) := Int.natCast_nonneg r.val
      omega
    · change (M r s).coeff 0 = 0
      rw [← toPeriodic_eval hn M r s 0]
      apply hzero
      simp only [zero_mul, zero_add]
      exact Int.ofNat_lt.mpr hrs

private theorem inUMinus_iff_toPeriodic (hn : 0 < n)
    (M : Matrix (Fin n) (Fin n) (LaurentPolynomial F)) :
    inUMinus M ↔ (M.det = 1 ∧ (∀ i j : ℤ, i < j → toPeriodic hn M i j = 0) ∧
      ∀ i : ℤ, toPeriodic hn M i i = 1) := by
  have hpos : (0 : ℤ) < (n : ℤ) := Int.natCast_pos.mpr hn
  constructor
  · rintro ⟨hdet, hnegM, htri⟩
    refine ⟨hdet, fun i j hij => ?_, fun i => ?_⟩
    · simp only [toPeriodic]
      have hi_eq : (n : ℤ) * (i / (n : ℤ)) + i % (n : ℤ) = i := Int.mul_ediv_add_emod i (n : ℤ)
      have hj_eq : (n : ℤ) * (j / (n : ℤ)) + j % (n : ℤ) = j := Int.mul_ediv_add_emod j (n : ℤ)
      have hi_nn : 0 ≤ i % (n : ℤ) := Int.emod_nonneg i (ne_of_gt hpos)
      have hi_lt : i % (n : ℤ) < (n : ℤ) := Int.emod_lt_of_pos i hpos
      have hj_nn : 0 ≤ j % (n : ℤ) := Int.emod_nonneg j (ne_of_gt hpos)
      have hj_lt : j % (n : ℤ) < (n : ℤ) := Int.emod_lt_of_pos j hpos
      rcases lt_trichotomy (i / (n : ℤ)) (j / (n : ℤ)) with hlt | heq | hgt
      · exact hnegM _ _ (j / (n : ℤ) - i / (n : ℤ)) (by omega)
      · rw [heq, sub_self]
        have hmul_eq : (n : ℤ) * (i / (n : ℤ)) = (n : ℤ) * (j / (n : ℤ)) := by rw [heq]
        have hrm : i % (n : ℤ) < j % (n : ℤ) := by omega
        exact htri.1 _ _ (Fin.mk_lt_mk.mpr (by omega))
      · exfalso
        have h1 : (n : ℤ) * (j / (n : ℤ) + 1) ≤ (n : ℤ) * (i / (n : ℤ)) :=
          Int.mul_le_mul_of_nonneg_left (by omega) (le_of_lt hpos)
        rw [Int.mul_add, Int.mul_one] at h1
        omega
    · simp only [toPeriodic, sub_self]
      exact htri.2 _
  · rintro ⟨hdet, hzero, hdiag⟩
    refine ⟨hdet, fun r s q hq => ?_, ⟨fun r s hrs => ?_, fun r => ?_⟩⟩
    · rw [← toPeriodic_eval hn M r s q]
      apply hzero
      have h1 : (n : ℤ) ≤ q * (n : ℤ) := by
        have := Int.mul_le_mul_of_nonneg_right (show (1 : ℤ) ≤ q by omega) (le_of_lt hpos)
        simpa using this
      have hr : (r.val : ℤ) < (n : ℤ) := Int.ofNat_lt.mpr r.isLt
      have hs : (0 : ℤ) ≤ (s.val : ℤ) := Int.natCast_nonneg s.val
      omega
    · change (M r s).coeff 0 = 0
      rw [← toPeriodic_eval hn M r s 0]
      apply hzero
      simp only [zero_mul, zero_add]
      exact Int.ofNat_lt.mpr hrs
    · change (M r r).coeff 0 = 1
      rw [← toPeriodic_eval hn M r r 0]
      simpa using hdiag (r.val : ℤ)

end Part6Periodic

end OMA.P_mo_268765

-- Step H3 of mo-268765.R1: the accepted root's bullet 3 (`birkhoff_iff_toeplitzPos`) and bullet 6
-- (the four periodic-embedding facts), verbatim.
theorem OMA.solution : OMA.R_mo_268765_R1.H3 := by
  unfold OMA.R_mo_268765_R1.H3
  refine ⟨fun F _ n M hdet => OMA.P_mo_268765.birkhoff_iff_toeplitzPos M hdet, fun F _ n hn =>
    ⟨OMA.P_mo_268765.toPeriodic_periodic hn, OMA.P_mo_268765.toPeriodic_injective hn,
      OMA.P_mo_268765.inBMin_iff_toPeriodic hn, OMA.P_mo_268765.inUMinus_iff_toPeriodic hn⟩⟩
