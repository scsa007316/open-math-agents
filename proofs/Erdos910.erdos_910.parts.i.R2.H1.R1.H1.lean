import OMAReductions.R_Erdos910_erdos_910_parts_i_R2_H1_R1
open Cardinal

-- Step Erdos910.erdos_910.parts.i.R2.H1.R1.H1: hypothesis H1 of reduction Erdos910.erdos_910.parts.i.R2.H1.R1

open Set in
theorem OMA.solution : OMA.R_Erdos910_erdos_910_parts_i_R2_H1_R1.H1 := by
  intro n X _ _ _ _ ⟨A, hAX, hAconn, hAnt, hcard⟩
  by_contra hno
  push Not at hno
  let B : Set (EuclideanSpace ℝ (Fin n)) := (X ∩ closure A) \ A
  let Y : Set B → Set (EuclideanSpace ℝ (Fin n)) := fun S => A ∪ Subtype.val '' S
  have hYX : ∀ S : Set B, Y S ⊆ X := by
    intro S
    refine union_subset hAX ?_
    rintro _ ⟨b, _, rfl⟩
    exact b.2.1.1
  have hYconn : ∀ S : Set B, IsConnected (Y S) := by
    intro S
    refine ⟨hAconn.nonempty.mono subset_union_left,
      hAconn.isPreconnected.subset_closure subset_union_left ?_⟩
    refine union_subset subset_closure ?_
    rintro _ ⟨b, _, rfl⟩
    exact b.2.1.2
  have hYnt : ∀ S : Set B, (Y S).Nontrivial := fun S => hAnt.mono subset_union_left
  let e : ∀ S : Set B, ↥X ≃ₜ ↥(Y S) :=
    fun S => (Classical.choice (hno (Y S) (hYX S) (hYconn S) (hYnt S))).symm
  let f : Set B → C(↥X, EuclideanSpace ℝ (Fin n)) :=
    fun S => ⟨fun x => (e S x : EuclideanSpace ℝ (Fin n)),
      continuous_subtype_val.comp (e S).continuous⟩
  have hrange : ∀ S : Set B, range (f S) = Y S := by
    intro S
    ext x
    constructor
    · rintro ⟨y, rfl⟩
      exact (e S y).2
    · intro hx
      refine ⟨(e S).symm ⟨x, hx⟩, ?_⟩
      simp [f]
  have hf : Function.Injective f := by
    intro S₁ S₂ h
    have hYeq : Y S₁ = Y S₂ := by rw [← hrange S₁, ← hrange S₂, h]
    ext b
    have hmem : ∀ S : Set B, b ∈ S ↔ (b : EuclideanSpace ℝ (Fin n)) ∈ Y S := by
      intro S
      constructor
      · intro hb
        exact Or.inr ⟨b, hb, rfl⟩
      · rintro (hbA | ⟨b', hb', hEq⟩)
        · exact (b.2.2 hbA).elim
        · have : b' = b := Subtype.ext hEq
          rwa [← this]
    rw [hmem S₁, hmem S₂, hYeq]
  obtain ⟨D, hDcount, hDdense⟩ := TopologicalSpace.exists_countable_dense ↥X
  let res : C(↥X, EuclideanSpace ℝ (Fin n)) → (D → EuclideanSpace ℝ (Fin n)) :=
    fun g d => g d
  have hres : Function.Injective res := by
    intro g₁ g₂ h
    apply DFunLike.ext
    intro x
    have heq : (g₁ : ↥X → EuclideanSpace ℝ (Fin n)) = g₂ :=
      g₁.continuous.ext_on hDdense g₂.continuous (fun d hd => congr_fun h ⟨d, hd⟩)
    exact congr_fun heq x
  have hmk_D : mk D ≤ aleph0 := by
    have : Countable D := hDcount.to_subtype
    exact mk_le_aleph0
  have hmk_E : mk (EuclideanSpace ℝ (Fin n)) ≤ continuum := by
    have heq : EuclideanSpace ℝ (Fin n) ≃ (Fin n → ℝ) := WithLp.equiv 2 (Fin n → ℝ)
    rw [mk_congr heq, mk_pi, prod_const, mk_fin,
      mk_real, lift_id, lift_id]
    calc continuum ^ (n : Cardinal)
        ≤ continuum ^ aleph0 :=
          power_le_power_left continuum_ne_zero natCast_lt_aleph0.le
      _ = continuum := by
          rw [← two_power_aleph0, ← power_mul, aleph0_mul_aleph0]
  have hmk_C : mk C(↥X, EuclideanSpace ℝ (Fin n)) ≤ continuum := by
    calc mk C(↥X, EuclideanSpace ℝ (Fin n))
        ≤ mk (D → EuclideanSpace ℝ (Fin n)) := mk_le_of_injective hres
      _ = mk (EuclideanSpace ℝ (Fin n)) ^ mk D := by simp
      _ ≤ continuum ^ aleph0 :=
          le_trans (power_le_power_right hmk_E)
            (power_le_power_left continuum_ne_zero hmk_D)
      _ = continuum := by
          rw [← two_power_aleph0, ← power_mul, aleph0_mul_aleph0]
  have hlt : continuum < continuum := by
    calc continuum
        < (2 : Cardinal) ^ continuum := cantor _
      _ ≤ (2 : Cardinal) ^ mk B := power_le_power_left (by norm_num) hcard
      _ = mk (Set B) := (mk_set).symm
      _ ≤ mk C(↥X, EuclideanSpace ℝ (Fin n)) := mk_le_of_injective hf
      _ ≤ continuum := hmk_C
  exact lt_irrefl _ hlt
