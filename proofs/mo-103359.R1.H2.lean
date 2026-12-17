import OMAReductions.R_mo_103359_R1
open Real


open Filter
open scoped Topology

/-- Bound the error of normalizing a difference by the logarithm of the lower endpoint. -/
private theorem normalization_error {p q : ℝ} (hq : 1 < q) (hqp : q ≤ p) :
    let d := (p - q) / log q
    0 ≤ d - (p / log p - q / log q) ∧
      d - (p / log p - q / log q) ≤ d * ((log p)⁻¹ + d / q) := by
  intro d
  have hq0 : 0 < q := zero_lt_one.trans hq
  have hp0 : 0 < p := hq0.trans_le hqp
  have hlogq : 0 < log q := log_pos hq
  have hlogp : 0 < log p := log_pos (hq.trans_le hqp)
  have hlogs : log q ≤ log p := log_le_log hq0 hqp
  have hd : 0 ≤ d := div_nonneg (sub_nonneg.mpr hqp) hlogq.le
  have hlog_diff : log p - log q ≤ (p - q) / q := by
    have h := log_le_sub_one_of_pos (div_pos hp0 hq0)
    rw [log_div hp0.ne' hq0.ne'] at h
    rwa [sub_div, div_self hq0.ne']
  have error_eq : d - (p / log p - q / log q) =
      (p / log p) * ((log p - log q) / log q) := by
    dsimp [d]
    field_simp
    ring
  constructor
  · rw [error_eq]
    exact mul_nonneg (div_nonneg hp0.le hlogp.le)
      (div_nonneg (sub_nonneg.mpr hlogs) hlogq.le)
  · calc
      d - (p / log p - q / log q) =
          (p / log p) * ((log p - log q) / log q) := error_eq
      _ ≤ (p / log p) * (((p - q) / q) / log q) :=
        mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hlog_diff hlogq.le)
          (div_nonneg hp0.le hlogp.le)
      _ = d * ((log p)⁻¹ + ((p - q) / log p) / q) := by
        dsimp [d]
        field_simp
        ring
      _ ≤ d * ((log p)⁻¹ + d / q) := by
        apply mul_le_mul_of_nonneg_left _ hd
        gcongr
        exact div_le_div_of_nonneg_left (sub_nonneg.mpr hqp) hlogq hlogs

theorem OMA.solution : OMA.R_mo_103359_R1.H2 := by
  intro p q α hq hp horder hgap
  let d : ℕ → ℝ := fun i => (p i - q i) / log (q i)
  let r : ℕ → ℝ := fun i => p i / log (p i) - q i / log (q i)
  have hgap' : Tendsto d atTop (𝓝 α) := hgap
  have hq_inv : Tendsto (fun i => (q i)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp hq
  have hlogp_inv : Tendsto (fun i => (log (p i))⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_log_atTop.comp hp)
  have hd_div : Tendsto (fun i => d i / q i) atTop (𝓝 0) := by
    simpa only [div_eq_mul_inv, mul_zero] using hgap'.mul hq_inv
  have hupper : Tendsto (fun i => d i * ((log (p i))⁻¹ + d i / q i)) atTop (𝓝 0) := by
    simpa only [zero_add, mul_zero] using hgap'.mul (hlogp_inv.add hd_div)
  have herr : Tendsto (fun i => d i - r i) atTop (𝓝 0) :=
    squeeze_zero (fun i => (normalization_error (horder i).1 (horder i).2).1)
      (fun i => (normalization_error (horder i).1 (horder i).2).2) hupper
  simpa only [r, sub_zero, sub_sub_cancel] using hgap'.sub herr
