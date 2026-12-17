import OMAStatements.S_mo_318992
open Real
open Finset

open OMA.S_mo_318992

noncomputable def A (k : ℕ) : ℝ := ∑ n ∈ Finset.Icc 1 k, (sqrt n)⁻¹

lemma S_eq (N : ℕ) :
    S N = ∑ m ∈ Finset.Icc 1 N, (ArithmeticFunction.moebius m : ℝ) / m * A (N / m) := by
  unfold S A
  rw [Finset.sum_comm' (t' := Finset.Icc 1 N) (s' := fun m => (Finset.Icc 1 N).filter (m ∣ ·))]
  · refine sum_congr rfl fun m hm => ?_
    have hm1 : 1 ≤ m := (mem_Icc.1 hm).1
    have hm0 : (0 : ℝ) < m := mod_cast hm1
    rw [mul_sum]
    refine sum_nbij' (fun c => c / m) (fun n => m * n) ?_ ?_ ?_ ?_ ?_
    · intro c hc
      simp only [mem_filter, mem_Icc] at hc ⊢
      obtain ⟨⟨hc1, hcN⟩, k, rfl⟩ := hc
      have hk : 0 < k := by
        rcases Nat.eq_zero_or_pos k with h | h
        · subst h; omega
        · exact h
      rw [Nat.mul_div_cancel_left _ hm1]
      refine ⟨hk, ?_⟩
      exact (Nat.le_div_iff_mul_le hm1).2 (by linarith)
    · intro n hn
      simp only [mem_filter, mem_Icc] at hn ⊢
      refine ⟨⟨?_, ?_⟩, dvd_mul_right _ _⟩
      · exact Nat.mul_pos hm1 hn.1
      · calc m * n ≤ m * (N / m) := Nat.mul_le_mul_left _ hn.2
          _ ≤ N := Nat.mul_div_le N m
    · intro c hc
      simp only [mem_filter] at hc
      exact Nat.mul_div_cancel' hc.2
    · intro n _
      exact Nat.mul_div_cancel_left _ hm1
    · intro c hc
      simp only [mem_filter, mem_Icc] at hc
      obtain ⟨⟨hc1, hcN⟩, k, rfl⟩ := hc
      rw [Nat.mul_div_cancel_left _ hm1]
      have hk : (0 : ℝ) < k := by
        have : 0 < k := by
          rcases Nat.eq_zero_or_pos k with h | h
          · subst h; omega
          · exact h
        exact_mod_cast this
      push_cast
      have : sqrt ((m : ℝ) * k * m) = m * sqrt k := by
        rw [show (m : ℝ) * k * m = (m : ℝ) ^ 2 * k by ring, sqrt_mul (by positivity),
          sqrt_sq hm0.le]
      rw [this]
      field_simp
  · intro c m
    simp only [mem_Icc, mem_filter, Nat.mem_divisors]
    constructor
    · rintro ⟨⟨h1, h2⟩, hmc, hc0⟩
      refine ⟨⟨⟨h1, h2⟩, hmc⟩, ?_, ?_⟩
      · exact Nat.pos_of_dvd_of_pos hmc h1
      · exact (Nat.le_of_dvd h1 hmc).trans h2
    · rintro ⟨⟨⟨h1, h2⟩, hmc⟩, h3, h4⟩
      exact ⟨⟨h1, h2⟩, hmc, by omega⟩


lemma A_upper (k : ℕ) : A k ≤ 2 * sqrt k := by
  induction k with
  | zero => simp [A]
  | succ k ih =>
    have hs : A (k + 1) = A k + (sqrt ((k + 1 : ℕ) : ℝ))⁻¹ := by
      unfold A
      rw [sum_Icc_succ_top (by omega)]
    rw [hs]
    set a := sqrt k with ha
    set b := sqrt ((k + 1 : ℕ) : ℝ) with hb
    have ha0 : 0 ≤ a := sqrt_nonneg _
    have hb2 : b ^ 2 = (k : ℝ) + 1 := by
      rw [hb, sq_sqrt (by positivity)]; push_cast; ring
    have ha2 : a ^ 2 = (k : ℝ) := sq_sqrt (by positivity)
    have hbpos : 0 < b := by
      rw [hb]; exact sqrt_pos.2 (by positivity)
    have key : (b)⁻¹ ≤ 2 * b - 2 * a := by
      rw [inv_le_iff_one_le_mul₀ hbpos]
      nlinarith [sq_nonneg (a - b)]
    linarith

lemma A_lower (k : ℕ) : 2 * sqrt ((k : ℝ) + 1) - 2 ≤ A k := by
  induction k with
  | zero => simp [A]
  | succ k ih =>
    have hs : A (k + 1) = A k + (sqrt ((k + 1 : ℕ) : ℝ))⁻¹ := by
      unfold A
      rw [sum_Icc_succ_top (by omega)]
    rw [hs]
    have hb : sqrt ((k + 1 : ℕ) : ℝ) = sqrt ((k : ℝ) + 1) := by push_cast; rfl
    rw [hb]
    set b := sqrt ((k : ℝ) + 1) with hbdef
    set c := sqrt (((k + 1 : ℕ) : ℝ) + 1) with hc
    have hb2 : b ^ 2 = (k : ℝ) + 1 := sq_sqrt (by positivity)
    have hc2 : c ^ 2 = (k : ℝ) + 2 := by
      rw [hc, sq_sqrt (by positivity)]; push_cast; ring
    have hbpos : 0 < b := sqrt_pos.2 (by positivity)
    have key : 2 * c - 2 * b ≤ b⁻¹ := by
      rw [← one_div, le_div_iff₀ hbpos]
      nlinarith [sq_nonneg (b - c)]
    linarith

lemma A_div (N m : ℕ) (hm : 1 ≤ m) :
    |A (N / m) - 2 * sqrt ((N : ℝ) / m)| ≤ 2 := by
  have hm0 : (0 : ℝ) < m := mod_cast hm
  have h1 : ((N / m : ℕ) : ℝ) ≤ (N : ℝ) / m := Nat.cast_div_le
  have h2 : (N : ℝ) / m < ((N / m : ℕ) : ℝ) + 1 := by
    rw [div_lt_iff₀ hm0]
    have := Nat.lt_div_mul_add (a := N) hm
    have h3 : (N : ℝ) < ((N / m : ℕ) : ℝ) * m + m := mod_cast this
    nlinarith
  have hu := A_upper (N / m)
  have hl := A_lower (N / m)
  have s1 : sqrt ((N / m : ℕ) : ℝ) ≤ sqrt ((N : ℝ) / m) := sqrt_le_sqrt h1
  have s2 : sqrt ((N : ℝ) / m) ≤ sqrt (((N / m : ℕ) : ℝ) + 1) :=
    sqrt_le_sqrt h2.le
  rw [abs_le]
  constructor <;> linarith


open Filter Topology in
lemma limit_moebius : ∃ L : ℝ, 0 < L ∧ Tendsto
    (fun N : ℕ => ∑ m ∈ Finset.Icc 1 N, (ArithmeticFunction.moebius m : ℝ) / m / sqrt m)
    atTop (nhds L) := by
  set w : ℕ → ℝ := fun m => (ArithmeticFunction.moebius m : ℝ) * (m : ℝ) ^ (-(3 / 2 : ℝ)) with hw
  set z : ℕ → ℝ := fun m => (m : ℝ) ^ (-(3 / 2 : ℝ)) with hz
  have hzs : Summable z := by
    have := summable_nat_rpow.2 (show (-(3 / 2 : ℝ)) < -1 by norm_num)
    exact this
  have hws : Summable w := by
    refine Summable.of_norm_bounded hzs fun m => ?_
    rw [hw, norm_mul]
    have h1 : ‖(ArithmeticFunction.moebius m : ℝ)‖ ≤ 1 := by
      rw [norm_eq_abs]
      exact_mod_cast ArithmeticFunction.abs_moebius_le_one
    have h2 : ‖(m : ℝ) ^ (-(3 / 2 : ℝ))‖ = z m := by
      rw [hz, norm_eq_abs, abs_of_nonneg (by positivity)]
    rw [h2]
    calc _ ≤ 1 * z m := by
          apply mul_le_mul_of_nonneg_right h1
          rw [hz]; positivity
      _ = z m := one_mul _
  have hzpos : 0 < ∑' m, z m := by
    refine hzs.tsum_pos (fun m => by rw [hz]; positivity) 1 ?_
    simp [hz]
  set s : ℂ := (3 / 2 : ℂ) with hs
  have hsre : 1 < s.re := by
    rw [hs]; norm_num
  have hmu : LSeries (fun n => ((ArithmeticFunction.moebius n : ℤ) : ℂ)) s = ((∑' m, w m : ℝ) : ℂ) := by
    rw [LSeries, Complex.ofReal_tsum]
    refine tsum_congr fun n => ?_
    rcases Nat.eq_zero_or_pos n with h | h
    · subst h; simp [LSeries.term, hw]
    · rw [LSeries.term_of_ne_zero h.ne', hw]
      have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
      push_cast
      rw [Complex.ofReal_cpow hn]
      push_cast
      rw [Complex.cpow_neg, hs]
      field_simp
  have hze : LSeries (fun n => ((ArithmeticFunction.zeta n : ℕ) : ℂ)) s = ((∑' m, z m : ℝ) : ℂ) := by
    rw [LSeries, Complex.ofReal_tsum]
    refine tsum_congr fun n => ?_
    rcases Nat.eq_zero_or_pos n with h | h
    · subst h; simp [LSeries.term, hz]
    · rw [LSeries.term_of_ne_zero h.ne', hz]
      have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
      rw [Complex.ofReal_cpow hn]
      push_cast
      rw [Complex.cpow_neg, hs]
      simp [ArithmeticFunction.zeta_apply, h.ne']
  have hprod := ArithmeticFunction.LSeries_zeta_mul_Lseries_moebius hsre
  rw [hmu, hze, ← Complex.ofReal_mul] at hprod
  have hprod' : (∑' m, z m) * (∑' m, w m) = 1 := mod_cast hprod
  have hLpos : 0 < ∑' m, w m := by
    by_contra hneg
    push Not at hneg
    nlinarith
  refine ⟨∑' m, w m, hLpos, ?_⟩
  have ht := hws.hasSum.tendsto_sum_nat
  have hfun : ∀ N : ℕ, ∑ m ∈ Finset.Icc 1 N, (ArithmeticFunction.moebius m : ℝ) / m / sqrt m
      = ∑ i ∈ range (N + 1), w i := by
    intro N
    rw [range_eq_Ico, sum_eq_sum_Ico_succ_bot (by omega)]
    have h0 : w 0 = 0 := by simp [hw]
    rw [h0, zero_add]
    have : Finset.Icc 1 N = Finset.Ico (0 + 1) (N + 1) := by
      ext x; simp [mem_Icc, mem_Ico]
    rw [this]
    refine sum_congr rfl fun m hm => ?_
    have hm1 : 1 ≤ m := by
      have := (mem_Ico.1 hm).1; omega
    have hm0 : (0 : ℝ) < m := mod_cast hm1
    rw [hw]
    show _ = (ArithmeticFunction.moebius m : ℝ) * (m : ℝ) ^ (-(3 / 2 : ℝ))
    rw [show (-(3 / 2 : ℝ)) = -(1 + 1 / 2) by norm_num, rpow_neg hm0.le,
      rpow_add hm0, rpow_one, ← sqrt_eq_rpow]
    field_simp
  simp_rw [hfun]
  exact ht.comp (tendsto_add_atTop_nat 1)


noncomputable def Lsum (N : ℕ) : ℝ :=
  ∑ m ∈ Finset.Icc 1 N, (ArithmeticFunction.moebius m : ℝ) / m / sqrt m

lemma err_bound (N : ℕ) : |S N - 2 * sqrt N * Lsum N| ≤ 2 * (1 + log N) := by
  rw [S_eq, Lsum, mul_sum, ← sum_sub_distrib]
  have hterm : ∀ m ∈ Finset.Icc 1 N,
      (ArithmeticFunction.moebius m : ℝ) / m * A (N / m) -
        2 * sqrt N * ((ArithmeticFunction.moebius m : ℝ) / m / sqrt m)
      = (ArithmeticFunction.moebius m : ℝ) / m * (A (N / m) - 2 * sqrt ((N : ℝ) / m)) := by
    intro m hm
    have hm1 : 1 ≤ m := (mem_Icc.1 hm).1
    have hm0 : (0 : ℝ) < m := mod_cast hm1
    have hsq : sqrt ((N : ℝ) / m) = sqrt N / sqrt m :=
      sqrt_div (Nat.cast_nonneg N) _
    have hsm : 0 < sqrt m := sqrt_pos.2 hm0
    rw [hsq]
    field_simp
  rw [sum_congr rfl hterm]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  have hb : ∀ m ∈ Finset.Icc 1 N,
      |(ArithmeticFunction.moebius m : ℝ) / m * (A (N / m) - 2 * sqrt ((N : ℝ) / m))|
        ≤ 2 * ((m : ℝ))⁻¹ := by
    intro m hm
    have hm1 : 1 ≤ m := (mem_Icc.1 hm).1
    have hm0 : (0 : ℝ) < m := mod_cast hm1
    rw [abs_mul, abs_div, abs_of_pos hm0]
    have h1 : |(ArithmeticFunction.moebius m : ℝ)| ≤ 1 := by
      exact_mod_cast ArithmeticFunction.abs_moebius_le_one
    have h2 := A_div N m hm1
    calc |(ArithmeticFunction.moebius m : ℝ)| / m * |A (N / m) - 2 * sqrt ((N : ℝ) / m)|
        ≤ 1 / m * 2 := by
          apply mul_le_mul _ h2 (abs_nonneg _) (by positivity)
          exact div_le_div_of_nonneg_right h1 hm0.le
      _ = 2 * ((m : ℝ))⁻¹ := by ring
  refine (Finset.sum_le_sum hb).trans ?_
  rw [← mul_sum]
  have hh := harmonic_le_one_add_log N
  simp_rw [harmonic_eq_sum_Icc, Rat.cast_sum, Rat.cast_inv, Rat.cast_natCast] at hh
  linarith

open Filter Topology in
lemma growth (K a : ℝ) (ha : 0 < a) : ∀ᶠ N : ℕ in atTop, K * log N + 2 ≤ a * sqrt N := by
  have hK : 0 < 2 * (|K| + 1) := by positivity
  have h := (isLittleO_log_rpow_atTop (r := 1 / 2) (by norm_num)).bound
    (show 0 < a / (2 * (|K| + 1)) by positivity)
  have h2 := tendsto_natCast_atTop_atTop (R := ℝ) |>.eventually h
  have h3 : ∀ᶠ N : ℕ in atTop, 4 / a ≤ sqrt N := by
    have := (tendsto_sqrt_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))).eventually_ge_atTop (4 / a)
    exact this
  filter_upwards [h2, h3, eventually_ge_atTop 1] with N hN hN3 hN1
  have hNpos : (0 : ℝ) < N := mod_cast hN1
  rw [norm_eq_abs, norm_eq_abs, abs_of_pos (rpow_pos_of_pos hNpos _),
    ← sqrt_eq_rpow] at hN
  have hsq0 : 0 ≤ sqrt N := sqrt_nonneg _
  have hKl : K * log N ≤ |K| * |log N| := by
    rw [← abs_mul]; exact le_abs_self _
  have h4 : |K| * |log N| ≤ |K| * (a / (2 * (|K| + 1)) * sqrt N) :=
    mul_le_mul_of_nonneg_left hN (abs_nonneg _)
  have h5 : |K| * (a / (2 * (|K| + 1)) * sqrt N) ≤ a / 2 * sqrt N := by
    have : |K| / (|K| + 1) ≤ 1 := by
      rw [div_le_one (by positivity)]; linarith
    calc |K| * (a / (2 * (|K| + 1)) * sqrt N)
        = (|K| / (|K| + 1)) * (a / 2 * sqrt N) := by field_simp
      _ ≤ 1 * (a / 2 * sqrt N) :=
          mul_le_mul_of_nonneg_right this (by positivity)
      _ = a / 2 * sqrt N := one_mul _
  have h6 : 2 ≤ a / 2 * sqrt N := by
    rw [div_le_iff₀ ha] at hN3
    nlinarith
  linarith

theorem OMA.solution : type_of% @OMA.S_mo_318992.main := by
  obtain ⟨L, hL, ht⟩ := limit_moebius
  have hev : ∀ᶠ N : ℕ in Filter.atTop, L / 2 < Lsum N :=
    ht.eventually (lt_mem_nhds (half_lt_self hL))
  have hg := growth 2 (L / 2) (by positivity)
  have hg2 : ∀ C : ℝ, ∀ᶠ N : ℕ in Filter.atTop, (C + 2) * log N + 2 ≤ (L / 2) * sqrt N :=
    fun C => growth (C + 2) (L / 2) (by positivity)
  have key : ∀ N : ℕ, L / 2 < Lsum N → L * sqrt N - 2 * (1 + log N) ≤ S N := by
    intro N hN
    have h1 := (abs_le.1 (err_bound N)).1
    have h2 : 2 * sqrt N * (L / 2) ≤ 2 * sqrt N * Lsum N :=
      mul_le_mul_of_nonneg_left hN.le (by positivity)
    nlinarith
  refine ⟨⟨L / 2, by positivity, ?_⟩, fun C => ?_⟩
  · obtain ⟨N₀, hN₀⟩ := Filter.eventually_atTop.1 (hev.and hg)
    refine ⟨N₀, fun N hN => ?_⟩
    obtain ⟨h1, h2⟩ := hN₀ N hN
    have := key N h1
    linarith
  · obtain ⟨N₀, hN₀⟩ := Filter.eventually_atTop.1 (hev.and ((hg2 C).and (Filter.eventually_ge_atTop 1)))
    refine ⟨N₀, fun N hN => ?_⟩
    obtain ⟨h1, h2, h3⟩ := hN₀ N hN
    have := key N h1
    have hpos : 0 < sqrt N := sqrt_pos.2 (by exact_mod_cast h3)
    nlinarith
