import OMAStatements.S_mo_337221
open PowerSeries

open OMA.S_mo_337221

private theorem multiply (f g : PowerSeries ℚ) (hf : PowerSeries.HasSubst f) (i j : ℕ) :
  (∑ᶠ k : ℕ, entry f i k * entry g k j) = entry (subst f g) i j := by
  unfold entry
  rw [← subst_pow hf, coeff_subst' hf]
  simp [smul_eq_mul, mul_comm]

theorem OMA.solution : type_of% @OMA.S_mo_337221.main := by
  intro f g hf hg hfg hgf i j
  rw [multiply f g hf i j, multiply g f hg i j, hfg, hgf]
  simp [entry]
