import OMAReductions.R_Erdos626_erdos_626_variants_h_even_conjecture_R2
open Real
/-! Taking positive integer roots transfers both bounds to real exponents. -/

open Filter

theorem OMA.solution : OMA.R_Erdos626_erdos_626_variants_h_even_conjecture_R2.H1 := by
  intro h m hm hm2 ε hε
  obtain ⟨k, hk⟩ := exists_nat_one_div_lt hε
  let j := k + 1
  have hj : 0 < j := Nat.succ_pos _
  have hjε : 1 / (j : ℝ) ≤ ε := mod_cast hk.le
  have hm' : 0 < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
  have hj' : 0 < (j : ℝ) := by positivity
  filter_upwards [h m hm hm2 j hj, eventually_ge_atTop 1] with n hb hn
  have hn1 : 1 ≤ (n : ℝ) := mod_cast hn
  have hn0 : 0 < (n : ℝ) := by linarith
  let a : ℝ := Erdos626.h m n
  have ha : 0 ≤ a := Nat.cast_nonneg _
  have hl : (n : ℝ) ^ (2*j) ≤ a ^ (j*(m+2)) * (n : ℝ) ^ (m+2) := by
    dsimp only [a]
    exact_mod_cast hb.1
  have hu : a ^ (j*m) ≤ (n : ℝ) ^ (2*j+m) := by
    dsimp only [a]
    exact_mod_cast hb.2
  constructor
  · apply le_trans (rpow_le_rpow_of_exponent_le hn1 (sub_le_sub_left hjε _))
    apply (pow_le_pow_iff_left₀ (rpow_nonneg hn0.le _) ha (by positivity : j*(m+2) ≠ 0)).mp
    apply le_of_mul_le_mul_right _ (by positivity : 0 < (n : ℝ) ^ (m+2))
    calc
      _ = (n : ℝ) ^ (2*j) := by
        rw [← rpow_natCast ((n : ℝ) ^ _), ← rpow_mul hn0.le,
          ← rpow_natCast (n : ℝ) (m+2), ← rpow_add hn0, ← rpow_natCast]
        congr 1
        push_cast
        field_simp
        ring
      _ ≤ _ := hl
  · apply le_trans _ (rpow_le_rpow_of_exponent_le hn1 (add_le_add_right hjε _))
    apply (pow_le_pow_iff_left₀ ha (rpow_nonneg hn0.le _) (by positivity : j*m ≠ 0)).mp
    calc
      _ ≤ _ := hu
      _ = _ := by
        rw [← rpow_natCast ((n : ℝ) ^ _), ← rpow_mul hn0.le, ← rpow_natCast]
        congr 1
        push_cast
        field_simp
