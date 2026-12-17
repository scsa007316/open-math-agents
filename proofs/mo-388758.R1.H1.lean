import OMAReductions.R_mo_388758_R1
open Real

-- Step mo-388758.R1.H1: hypothesis H1 of reduction mo-388758.R1
-- H1 := finite Cauchy-Schwarz for the probability-normalised L2 norm, with the conjugate
-- equality case.
-- Proof: conjugation preserves norms; conj z * z = |z|^2 and n * (S / n) = S; and
-- |sum f g| <= sum |f| |g| <= sqrt(sum |f|^2) sqrt(sum |g|^2) = n * P f * P g.

open OMA.S_mo_388758 (probL2Norm)
open scoped BigOperators ComplexConjugate

theorem OMA.solution : OMA.R_mo_388758_R1.H1 := by
  intro V _ hV g
  have hn : (0 : ℝ) < Fintype.card V := mod_cast hV
  have hsq : ∀ h : V → ℂ, probL2Norm h ^ 2 = (∑ v, ‖h v‖ ^ 2) / (Fintype.card V : ℝ) := by
    intro h
    unfold probL2Norm
    rw [sq_sqrt]
    exact div_nonneg (Finset.sum_nonneg fun v _ => by positivity) hn.le
  have hP : ∀ h : V → ℂ, (Fintype.card V : ℝ) * probL2Norm h =
      sqrt (Fintype.card V : ℝ) * sqrt (∑ v, ‖h v‖ ^ 2) := by
    intro h
    unfold probL2Norm
    rw [sqrt_div' _ hn.le]
    have key : (Fintype.card V : ℝ) = sqrt (Fintype.card V) * sqrt (Fintype.card V) :=
      (mul_self_sqrt hn.le).symm
    set s := sqrt (Fintype.card V : ℝ) with hsdef
    have hs : s ≠ 0 := (sqrt_pos.mpr hn).ne'
    rw [key]
    field_simp
  refine ⟨?_, ?_, ?_⟩
  · unfold probL2Norm
    simp only [Complex.norm_conj]
  · rw [hsq g, mul_div_cancel₀ _ hn.ne']
    push_cast
    exact Finset.sum_congr rfl fun v _ => Complex.conj_mul' (g v)
  · intro f
    calc ‖∑ v, f v * g v‖ ≤ ∑ v, ‖f v‖ * ‖g v‖ := by
          refine (norm_sum_le _ _).trans (le_of_eq ?_)
          exact Finset.sum_congr rfl fun v _ => norm_mul _ _
      _ ≤ sqrt (∑ v, ‖f v‖ ^ 2) * sqrt (∑ v, ‖g v‖ ^ 2) :=
          sum_mul_le_sqrt_mul_sqrt _ _ _
      _ = (Fintype.card V : ℝ) * probL2Norm f * probL2Norm g := by
          have h1 := hP f
          have h2 : probL2Norm g = sqrt (∑ v, ‖g v‖ ^ 2) / sqrt (Fintype.card V) := by
            unfold probL2Norm
            rw [sqrt_div' _ hn.le]
          have hs : sqrt (Fintype.card V : ℝ) ≠ 0 := (sqrt_pos.mpr hn).ne'
          rw [h1, h2]
          field_simp
