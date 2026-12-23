import OMAStatements.S_mo_332206
import Mathlib

open MeasureTheory

theorem exists_mem_of_ae {P : ℝ → Prop} (hP : ∀ᵐ x ∂(volume : Measure ℝ), P x) {Z : Set ℝ}
    (hZ : volume Z ≠ 0) : ∃ x ∈ Z, P x := by
  by_contra hcon
  push Not at hcon
  exact hZ (measure_mono_null (fun x hx => hcon x hx) (ae_iff.1 hP))

theorem triple {A : ℝ → ℝ → Prop}
    (hA : ∀ᵐ x ∂(volume : Measure ℝ), ∀ᵐ y ∂(volume : Measure ℝ), A x y)
    {Z : Set ℝ} (hZ : volume Z ≠ 0) :
    ∃ p ∈ Z, ∃ q ∈ Z, ∃ r ∈ Z, A p q ∧ A p r ∧ A q r := by
  obtain ⟨p, hpZ, hp⟩ := exists_mem_of_ae hA hZ
  obtain ⟨q, hqZ, hpq, hq⟩ := exists_mem_of_ae (hp.and hA) hZ
  obtain ⟨r, hrZ, hpr, hqr⟩ := exists_mem_of_ae (hp.and hq) hZ
  exact ⟨p, hpZ, q, hqZ, r, hrZ, hpq, hpr, hqr⟩

theorem null_level (u w : ℝ → ℝ)
    (hA : ∀ᵐ x ∂(volume : Measure ℝ), ∀ᵐ y ∂(volume : Measure ℝ),
      u x + u y = 0 ∨ u x + w y = 0 ∨ w x + u y = 0 ∨ w x + w y = 0) (a : ℝ) :
    volume {y | (u y ≠ 0 ∧ w y ≠ 0 ∧ u y + w y ≠ 0) ∧ u y = a} = 0 := by
  by_contra hZ
  obtain ⟨p, hp, q, hq, r, hr, hpq, hpr, hqr⟩ := triple hA hZ
  obtain ⟨⟨hp1, hp2, hp3⟩, hp4⟩ := hp
  obtain ⟨⟨hq1, hq2, hq3⟩, hq4⟩ := hq
  obtain ⟨⟨hr1, hr2, hr3⟩, hr4⟩ := hr
  -- Equal u-values exclude the first three alternatives on each edge.
  have e1 : w p + w q = 0 := by grind
  have e2 : w p + w r = 0 := by grind
  have e3 : w q + w r = 0 := by grind
  exact hq2 (by linarith)

theorem OMA.solution : type_of% @OMA.S_mo_332206.main := by
  intro f g _ _ _ h
  rw [Measure.volume_eq_prod] at h
  have hA := Measure.ae_ae_of_ae_prod h
  have hA1 : ∀ᵐ x ∂(volume : Measure ℝ), ∀ᵐ y ∂(volume : Measure ℝ),
      (f x + g x) + (f y + g y) = 0 ∨ (f x + g x) + (f y - g y) = 0 ∨
      (f x - g x) + (f y + g y) = 0 ∨ (f x - g x) + (f y - g y) = 0 := by
    filter_upwards [hA] with x hx
    filter_upwards [hx] with y hy
    grind
  have hA2 : ∀ᵐ x ∂(volume : Measure ℝ), ∀ᵐ y ∂(volume : Measure ℝ),
      (f x - g x) + (f y - g y) = 0 ∨ (f x - g x) + (f y + g y) = 0 ∨
      (f x + g x) + (f y - g y) = 0 ∨ (f x + g x) + (f y + g y) = 0 := by
    filter_upwards [hA1] with x hx
    filter_upwards [hx] with y hy
    tauto
  obtain ⟨x0, hx0⟩ := hA1.exists
  have plus := null_level (fun x => f x + g x) (fun x => f x - g x) hA1
  have minus := null_level (fun x => f x - g x) (fun x => f x + g x) hA2
  let a := -(f x0 + g x0)
  let b := -(f x0 - g x0)
  filter_upwards [hx0, measure_eq_zero_iff_ae_notMem.1 (plus a),
    measure_eq_zero_iff_ae_notMem.1 (plus b), measure_eq_zero_iff_ae_notMem.1 (minus a),
    measure_eq_zero_iff_ae_notMem.1 (minus b)] with y hy m1 m2 m3 m4
  dsimp [a, b] at m1 m2 m3 m4
  by_contra hbad
  push Not at hbad
  obtain ⟨b1, b2, b3⟩ := hbad
  simp only [not_and] at m1 m2 m3 m4
  have c1 : f y + g y + (f y - g y) ≠ 0 := fun hc => b2 (by linarith)
  have c2 : f y - g y + (f y + g y) ≠ 0 := fun hc => b2 (by linarith)
  rcases hy with k | k | k | k
  · exact m1 ⟨b3, b1, c1⟩ (by linarith)
  · exact m3 ⟨b1, b3, c2⟩ (by linarith)
  · exact m2 ⟨b3, b1, c1⟩ (by linarith)
  · exact m4 ⟨b1, b3, c2⟩ (by linarith)
