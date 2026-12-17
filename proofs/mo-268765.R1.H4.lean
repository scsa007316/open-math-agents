import OMAReductions.R_mo_268765_R1
import Mathlib

namespace OMA.P_mo_268765

open OMA.S_mo_268765
open LaurentPolynomial

section LaurentHelpers

variable {F : Type} [Field F]

private theorem coeff_zero_apply (m : ℤ) : (0 : LaurentPolynomial F).coeff m = 0 := by
  simp [AddMonoidAlgebra.coeff_zero]

private theorem coeff_one_apply (m : ℤ) :
    (1 : LaurentPolynomial F).coeff m = if m = 0 then 1 else 0 := by
  rw [AddMonoidAlgebra.one_def, AddMonoidAlgebra.coeff_single, Finsupp.single_apply]
  by_cases h : m = 0
  · subst h; simp
  · simp [h, Ne.symm h]

private theorem coeff_add_apply (p q : LaurentPolynomial F) (m : ℤ) :
    (p + q).coeff m = p.coeff m + q.coeff m := by
  rw [AddMonoidAlgebra.coeff_add]; rfl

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

private theorem coeff_mul_bound {p q : LaurentPolynomial F} {d₁ d₂ : ℕ}
    (hp : ∀ k : ℤ, (d₁ : ℤ) < |k| → p.coeff k = 0)
    (hq : ∀ k : ℤ, (d₂ : ℤ) < |k| → q.coeff k = 0) :
    ∀ m : ℤ, ((d₁ + d₂ : ℕ) : ℤ) < |m| → (p * q).coeff m = 0 := by
  intro m hm
  rw [AddMonoidAlgebra.coeff_mul]
  rw [Finsupp.sum]; apply Finset.sum_eq_zero
  intro m₁ hm₁
  rw [Finsupp.sum]; apply Finset.sum_eq_zero
  intro m₂ hm₂
  split_ifs with h
  · have h1 : |m₁| ≤ (d₁ : ℤ) := not_lt.mp fun hgt => (Finsupp.mem_support_iff.mp hm₁) (hp m₁ hgt)
    have h2 : |m₂| ≤ (d₂ : ℤ) := not_lt.mp fun hgt => (Finsupp.mem_support_iff.mp hm₂) (hq m₂ hgt)
    have htri : |m| ≤ |m₁| + |m₂| := by rw [← h]; exact abs_add_le m₁ m₂
    push_cast at hm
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

private theorem coeff_prod_bound {ι : Type*} (s : Finset ι) (f : ι → LaurentPolynomial F) (d : ℕ)
    (hf : ∀ i ∈ s, ∀ k : ℤ, (d : ℤ) < |k| → (f i).coeff k = 0) :
    ∀ m : ℤ, ((s.card * d : ℕ) : ℤ) < |m| → (∏ i ∈ s, f i).coeff m = 0 := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    intro m hm
    rw [Finset.prod_empty, coeff_one_apply]
    have hm0 : m ≠ 0 := by simp at hm; omega
    exact if_neg hm0
  | insert a s ha ih =>
    intro m hm
    rw [Finset.prod_insert ha]
    have hfa := hf a (Finset.mem_insert_self a s)
    have ih' := ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))
    have hcard : (insert a s).card * d = d + s.card * d := by
      rw [Finset.card_insert_of_notMem ha, Nat.add_mul, Nat.one_mul, Nat.add_comm]
    rw [hcard] at hm
    exact coeff_mul_bound hfa ih' m hm

end LaurentHelpers

section MatrixLoopHelpers

variable {F : Type} [Field F] {n : ℕ}

private theorem isPosLoop_mul {M N : Matrix (Fin n) (Fin n) (LaurentPolynomial F)}
    (hM : isPosLoop M) (hN : isPosLoop N) :
    isPosLoop (M * N) ∧ evalZero (M * N) = evalZero M * evalZero N := by
  constructor
  · intro i j k hk
    rw [Matrix.mul_apply, coeff_sum_apply]
    apply Finset.sum_eq_zero
    intro r _
    exact (coeff_mul_pos (hM i r) (hN r j)).1 k hk
  · ext i j
    simp only [evalZero, Matrix.mul_apply, coeff_sum_apply]
    apply Finset.sum_congr rfl
    intro r _
    exact (coeff_mul_pos (hM i r) (hN r j)).2

private theorem isNegLoop_mul {M N : Matrix (Fin n) (Fin n) (LaurentPolynomial F)}
    (hM : isNegLoop M) (hN : isNegLoop N) :
    isNegLoop (M * N) ∧ evalZero (M * N) = evalZero M * evalZero N := by
  constructor
  · intro i j k hk
    rw [Matrix.mul_apply, coeff_sum_apply]
    apply Finset.sum_eq_zero
    intro r _
    exact (coeff_mul_neg (hM i r) (hN r j)).1 k hk
  · ext i j
    simp only [evalZero, Matrix.mul_apply, coeff_sum_apply]
    apply Finset.sum_congr rfl
    intro r _
    exact (coeff_mul_neg (hM i r) (hN r j)).2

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

private theorem det_adjugate_of_det_one {R : Type} [CommRing R] {M : Matrix (Fin n) (Fin n) R}
    (h : M.det = 1) : M.adjugate.det = 1 := by
  have h1 : (M * M.adjugate).det = 1 := by rw [mul_adjugate_of_det_one h, Matrix.det_one]
  rw [Matrix.det_mul, h, one_mul] at h1
  exact h1

private theorem isUpperTri_mul {A B : Matrix (Fin n) (Fin n) F}
    (hA : isUpperTri A) (hB : isUpperTri B) : isUpperTri (A * B) := by
  intro i j hji
  rw [Matrix.mul_apply]
  apply Finset.sum_eq_zero
  intro k _
  by_cases hki : k < i
  · rw [hA i k hki, zero_mul]
  · have hjk : j < k := lt_of_lt_of_le hji (not_lt.mp hki)
    rw [hB k j hjk, mul_zero]

private theorem isUnitLowerTri_mul {A B : Matrix (Fin n) (Fin n) F}
    (hA : isUnitLowerTri A) (hB : isUnitLowerTri B) : isUnitLowerTri (A * B) := by
  constructor
  · intro i j hij
    rw [Matrix.mul_apply]
    apply Finset.sum_eq_zero
    intro k _
    by_cases hik : i < k
    · rw [hA.1 i k hik, zero_mul]
    · have hkj : k < j := lt_of_le_of_lt (not_lt.mp hik) hij
      rw [hB.1 k j hkj, mul_zero]
  · intro i
    rw [Matrix.mul_apply, Finset.sum_eq_single i]
    · rw [hA.2 i, hB.2 i, mul_one]
    · intro k _ hki
      rcases lt_or_gt_of_ne hki with hlt | hgt
      · rw [hB.1 k i hlt, mul_zero]
      · rw [hA.1 i k hgt, zero_mul]
    · intro hi; exact absurd (Finset.mem_univ i) hi

private theorem isUpperTri_det_eq_prod {A : Matrix (Fin n) (Fin n) F} (hA : isUpperTri A) :
    A.det = ∏ i : Fin n, A i i := by
  rw [Matrix.det_apply, Finset.sum_eq_single 1]
  · simp
  · intro σ _ hσ
    have hex : ∃ i : Fin n, i < σ i := by
      by_contra h
      push Not at h
      have hle : ∀ i : Fin n, σ i ≤ i := h
      have heq : ∀ i : Fin n, σ i = i := by
        intro i
        have hsum : ∑ j : Fin n, (σ j).val = ∑ j : Fin n, j.val :=
          Equiv.sum_comp σ (fun j : Fin n => j.val)
        by_contra hne
        have hlt : (σ i).val < i.val := lt_of_le_of_ne (hle i) (fun hval => hne (Fin.ext hval))
        have hlt_sum : ∑ j : Fin n, (σ j).val < ∑ j : Fin n, j.val :=
          Finset.sum_lt_sum (fun j _ => hle j) ⟨i, Finset.mem_univ i, hlt⟩
        exact ne_of_lt hlt_sum hsum
      exact hσ (Equiv.ext heq)
    rcases hex with ⟨i, hi⟩
    have hprod : ∏ j : Fin n, A (σ j) j = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ i) (hA (σ i) i hi)
    rw [hprod, smul_zero]
  · intro h1; exact absurd (Finset.mem_univ 1) h1

private theorem isUpperTri_inv_of_mul_eq_one {A B : Matrix (Fin n) (Fin n) F}
    (hA : isUpperTri A) (hAB : A * B = 1) : isUpperTri B := by
  have hdet : A.det ≠ 0 := by
    intro h0
    have h1 : (A * B).det = 1 := by rw [hAB, Matrix.det_one]
    rw [Matrix.det_mul, h0, zero_mul] at h1
    exact zero_ne_one h1
  have hdiag : ∀ i : Fin n, A i i ≠ 0 := by
    intro i hi
    rw [isUpperTri_det_eq_prod hA] at hdet
    exact hdet (Finset.prod_eq_zero (Finset.mem_univ i) hi)
  intro i
  induction hgap : n - 1 - i.val using Nat.strong_induction_on generalizing i with
  | h m ih =>
    intro j hji
    have h0 : (A * B) i j = 0 := by rw [hAB, Matrix.one_apply_ne (ne_of_gt hji)]
    rw [Matrix.mul_apply] at h0
    have hsum : ∑ k : Fin n, A i k * B k j = A i i * B i j := by
      rw [Finset.sum_eq_single i]
      · intro k _ hki
        rcases lt_or_gt_of_ne hki with hlt | hgt
        · rw [hA i k hlt, zero_mul]
        · have hkj : j < k := lt_trans hji hgt
          have hltm : n - 1 - k.val < m := by omega
          rw [ih (n - 1 - k.val) hltm k rfl j hkj, mul_zero]
      · intro hi; exact absurd (Finset.mem_univ i) hi
    rw [hsum] at h0
    exact (mul_eq_zero.mp h0).resolve_left (hdiag i)

private theorem isUnitLowerTri_inv_of_mul_eq_one {A B : Matrix (Fin n) (Fin n) F}
    (hA : isUnitLowerTri A) (hAB : A * B = 1) : isUnitLowerTri B := by
  have htri : ∀ i j : Fin n, i < j → B i j = 0 := by
    intro i
    induction hi : i.val using Nat.strong_induction_on generalizing i with
    | h m ih =>
      intro j hij
      have h0 : (A * B) i j = 0 := by rw [hAB, Matrix.one_apply_ne (ne_of_lt hij)]
      rw [Matrix.mul_apply] at h0
      have hsum : ∑ k : Fin n, A i k * B k j = B i j := by
        rw [Finset.sum_eq_single i]
        · rw [hA.2 i, one_mul]
        · intro k _ hki
          rcases lt_or_gt_of_ne hki with hlt | hgt
          · have hltm : k.val < m := by omega
            have hkj : k < j := lt_trans hlt hij
            rw [ih k.val hltm k rfl j hkj, mul_zero]
          · rw [hA.1 i k hgt, zero_mul]
        · intro hi; exact absurd (Finset.mem_univ i) hi
      rw [hsum] at h0
      exact h0
  refine ⟨htri, fun i => ?_⟩
  have h1 : (A * B) i i = 1 := by rw [hAB, Matrix.one_apply_eq]
  rw [Matrix.mul_apply, Finset.sum_eq_single i] at h1
  · rw [hA.2 i, one_mul] at h1; exact h1
  · intro k _ hki
    rcases lt_or_gt_of_ne hki with hlt | hgt
    · rw [htri k i hlt, mul_zero]
    · rw [hA.1 i k hgt, zero_mul]
  · intro hi; exact absurd (Finset.mem_univ i) hi

private theorem inUMinus_mul {u₁ u₂ : Matrix (Fin n) (Fin n) (LaurentPolynomial F)}
    (h1 : inUMinus u₁) (h2 : inUMinus u₂) : inUMinus (u₁ * u₂) := by
  have hm := isNegLoop_mul h1.2.1 h2.2.1
  refine ⟨by rw [Matrix.det_mul, h1.1, h2.1, mul_one], hm.1, ?_⟩
  rw [hm.2]
  exact isUnitLowerTri_mul h1.2.2 h2.2.2

private theorem inUMinus_adjugate {u : Matrix (Fin n) (Fin n) (LaurentPolynomial F)}
    (hu : inUMinus u) : inUMinus u.adjugate := by
  have ha := isNegLoop_adjugate hu.2.1
  refine ⟨det_adjugate_of_det_one hu.1, ha.1, ?_⟩
  rw [ha.2]
  have hdet0 : (evalZero u).det = 1 := by
    rw [← (det_neg hu.2.1).2, hu.1, coeff_one_apply, if_pos rfl]
  exact isUnitLowerTri_inv_of_mul_eq_one hu.2.2 (mul_adjugate_of_det_one hdet0)

private theorem inBMin_mul {b₁ b₂ : Matrix (Fin n) (Fin n) (LaurentPolynomial F)}
    (h1 : inBMin b₁) (h2 : inBMin b₂) : inBMin (b₁ * b₂) := by
  have hm := isPosLoop_mul h1.2.1 h2.2.1
  refine ⟨by rw [Matrix.det_mul, h1.1, h2.1, mul_one], hm.1, ?_⟩
  rw [hm.2]
  exact isUpperTri_mul h1.2.2 h2.2.2

private theorem inBMin_adjugate {b : Matrix (Fin n) (Fin n) (LaurentPolynomial F)}
    (hb : inBMin b) : inBMin b.adjugate := by
  have ha := isPosLoop_adjugate hb.2.1
  refine ⟨det_adjugate_of_det_one hb.1, ha.1, ?_⟩
  rw [ha.2]
  have hdet0 : (evalZero b).det = 1 := by
    rw [← (det_pos hb.2.1).2, hb.1, coeff_one_apply, if_pos rfl]
  exact isUpperTri_inv_of_mul_eq_one hb.2.2 (mul_adjugate_of_det_one hdet0)

end MatrixLoopHelpers

section Part2Filtration

variable {F : Type} [Field F] {n : ℕ}

private theorem filtration_mul {d₁ d₂ : ℕ} {M N : Matrix (Fin n) (Fin n) (LaurentPolynomial F)}
    (hM : inFiltration d₁ M) (hN : inFiltration d₂ N) : inFiltration (d₁ + d₂) (M * N) := by
  refine ⟨by rw [Matrix.det_mul, hM.1, hN.1, mul_one], fun i j k hk => ?_⟩
  rw [Matrix.mul_apply, coeff_sum_apply]
  apply Finset.sum_eq_zero
  intro r _
  exact coeff_mul_bound (hM.2 i r) (hN.2 r j) k hk

private theorem filtration_adjugate {d : ℕ} {M : Matrix (Fin n) (Fin n) (LaurentPolynomial F)}
    (hM : inFiltration d M) : inFiltration ((n - 1) * d) M.adjugate := by
  refine ⟨det_adjugate_of_det_one hM.1, fun i j k hk => ?_⟩
  rw [Matrix.adjugate_apply, Matrix.det_apply, coeff_sum_apply]
  apply Finset.sum_eq_zero
  intro σ _
  rw [coeff_smul_units_int_apply]
  set r₀ : Fin n := σ⁻¹ j
  have hr₀ : σ r₀ = j := σ.apply_symm_apply j
  have hprod_split :
      (∏ r : Fin n, (M.updateRow j (Pi.single i 1)) (σ r) r) =
      (M.updateRow j (Pi.single i 1)) (σ r₀) r₀ *
        ∏ r ∈ Finset.univ.erase r₀, (M.updateRow j (Pi.single i 1)) (σ r) r :=
    (Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ r₀)).symm
  rw [hprod_split, hr₀, Matrix.updateRow_self]
  by_cases hri : r₀ = i
  · rw [hri, Pi.single_eq_same, one_mul]
    have hcard : (Finset.univ.erase r₀).card = n - 1 := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ r₀), Finset.card_univ, Fintype.card_fin]
    have hbound : ∀ r ∈ Finset.univ.erase r₀, ∀ m : ℤ, (d : ℤ) < |m| →
        ((M.updateRow j (Pi.single i 1)) (σ r) r).coeff m = 0 := by
      intro r hr m hm
      have hne : σ r ≠ j := by
        intro heq
        have : r = r₀ := by rw [← σ.symm_apply_apply r, heq]; rfl
        exact (Finset.mem_erase.mp hr).1 this
      rw [Matrix.updateRow_ne hne]
      exact hM.2 (σ r) r m hm
    have h0 := coeff_prod_bound (Finset.univ.erase r₀) _ d hbound k (by rw [hcard]; exact hk)
    rw [hri] at h0; rw [h0, smul_zero]
  · rw [Pi.single_eq_of_ne hri, zero_mul, coeff_zero_apply, smul_zero]

private theorem filtration_exhaustive (M : Matrix (Fin n) (Fin n) (LaurentPolynomial F))
    (hdet : M.det = 1) : ∃ d : ℕ, inFiltration d M := by
  let d : ℕ := Finset.univ.sup fun p : Fin n × Fin n =>
    (M p.1 p.2).coeff.support.sup fun k : ℤ => k.natAbs
  refine ⟨d, hdet, fun i j k hk => ?_⟩
  by_contra hne
  have hmem : k ∈ (M i j).coeff.support := Finsupp.mem_support_iff.mpr hne
  have hle1 : k.natAbs ≤ (M i j).coeff.support.sup fun m : ℤ => m.natAbs :=
    Finset.le_sup (f := fun m : ℤ => m.natAbs) hmem
  have hle2 : ((M i j).coeff.support.sup fun m : ℤ => m.natAbs) ≤ d :=
    Finset.le_sup (f := fun p : Fin n × Fin n => (M p.1 p.2).coeff.support.sup fun m : ℤ => m.natAbs)
      (Finset.mem_univ (i, j))
  have hle : k.natAbs ≤ d := le_trans hle1 hle2
  have habs : |k| = (k.natAbs : ℤ) := (Int.natCast_natAbs k).symm
  omega

end Part2Filtration

end OMA.P_mo_268765

-- Step H4 of mo-268765.R1: the accepted root's bullet 1 (the two closure components of U^- and B^min) and
-- bullet 2 (filtration products, adjugate, exhaustiveness), verbatim.
theorem OMA.solution : OMA.R_mo_268765_R1.H4 := by
  unfold OMA.R_mo_268765_R1.H4
  refine ⟨fun F _ n => ⟨fun u v h1 h2 => ⟨OMA.P_mo_268765.inUMinus_mul h1 h2, OMA.P_mo_268765.inUMinus_adjugate h1⟩,
    fun b c h1 h2 => ⟨OMA.P_mo_268765.inBMin_mul h1 h2, OMA.P_mo_268765.inBMin_adjugate h1⟩⟩,
    fun F _ n => ⟨fun _ _ _ _ hM hN => OMA.P_mo_268765.filtration_mul hM hN,
      fun _ _ hM => OMA.P_mo_268765.filtration_adjugate hM,
      fun M hdet => OMA.P_mo_268765.filtration_exhaustive M hdet⟩⟩
