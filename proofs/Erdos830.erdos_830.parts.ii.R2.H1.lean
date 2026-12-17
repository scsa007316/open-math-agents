import OMAReductions.R_Erdos830_erdos_830_parts_ii_R2
import Mathlib
open Set
open Real

open Filter Asymptotics Topology
open scoped ArithmeticFunction.sigma Classical

theorem OMA.solution : OMA.R_Erdos830_erdos_830_parts_ii_R2.H1 := by
  intro hcore
  obtain ⟨cnt, hcnt⟩ : ∃ cnt : ℕ → ℕ, ∀ x, cnt x = ((Finset.Icc 1 x ×ˢ Finset.Icc 1 x).filter
      fun (a, b) ↦ a ≤ b ∧ IsAmicable a b).card := ⟨_, fun _ => rfl⟩
  have hA : ∀ y : ℝ, Erdos830.A y = (cnt ⌊y⌋₊ : ℝ) := fun y => by rw [hcnt]
  have hle : ∀ x, cnt x ≤ x := by
    intro x
    rw [hcnt]
    calc _ ≤ (Finset.Icc 1 x).card := by
          apply Finset.card_le_card_of_injOn Prod.fst
          · intro p hp
            simp only [Finset.coe_filter, Finset.mem_product, mem_setOf_eq] at hp
            exact hp.1.1
          · intro p hp q hq hpq
            simp only [Finset.coe_filter, Finset.mem_product, mem_setOf_eq] at hp hq
            obtain ⟨-, -, hpa⟩ := hp
            obtain ⟨-, -, hqa⟩ := hq
            have h1 := hpa.left
            have h2 := hqa.left
            rw [hpq] at h1
            exact Prod.ext hpq (by omega)
      _ = x := by simp
  have hcore' : ∀ j : ℕ, 1 ≤ j → ∃ X : ℕ, ∀ x : ℕ, X ≤ x → x ^ (j - 1) ≤ cnt x ^ j := by
    intro j hj
    obtain ⟨X, hX⟩ := hcore j hj
    exact ⟨X, fun x hx => (hcnt x) ▸ hX x hx⟩
  obtain ⟨X2, hX2⟩ := hcore' 2 (by norm_num)
  -- positivity of A eventually
  have hApos : ∀ y : ℝ, (max X2 1 : ℝ) ≤ y → (1:ℝ) ≤ Erdos830.A y := by
    intro y hy
    rw [hA]
    have hfl : max X2 1 ≤ ⌊y⌋₊ := Nat.le_floor (by exact_mod_cast hy)
    have h := hX2 ⌊y⌋₊ (le_trans (le_max_left _ _) hfl)
    have h1 : 1 ≤ ⌊y⌋₊ := le_trans (le_max_right _ _) hfl
    have : 1 ≤ cnt ⌊y⌋₊ := by
      by_contra hc
      push_neg at hc
      have h0 : cnt ⌊y⌋₊ = 0 := by omega
      have hpow : 1 ≤ ⌊y⌋₊ ^ (2 - 1) := Nat.one_le_pow _ _ h1
      rw [h0, zero_pow two_ne_zero] at h
      omega
    exact_mod_cast this
  refine ⟨fun y => 1 - log (Erdos830.A y) / log y + 1 / y, ?_, ?_⟩
  · rw [show (1 : ℝ → ℝ) = fun _ => (1 : ℝ) from rfl, isLittleO_one_iff, Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨j, hj⟩ := exists_nat_gt (3 / ε)
    have hj0 : (0:ℝ) < j := lt_trans (by positivity) hj
    have hj1 : 1 ≤ j := by
      have : 0 < j := mod_cast hj0
      omega
    have hjε : 1 / (j:ℝ) < ε / 3 := by
      rw [div_lt_iff₀ hj0]
      rw [div_lt_iff₀ hε] at hj
      linarith
    obtain ⟨X, hX⟩ := hcore' j hj1
    have hlog2 : Tendsto (fun y : ℝ => log 2 / log y) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_log_atTop
    have hinv : Tendsto (fun y : ℝ => 1 / y) atTop (𝓝 0) := by
      simpa using tendsto_inv_atTop_zero (𝕜 := ℝ)
    have e1 := (hlog2.eventually (gt_mem_nhds (show (0:ℝ) < ε / 3 by positivity)))
    have e2 := (hinv.eventually (gt_mem_nhds (show (0:ℝ) < ε / 3 by positivity)))
    rw [eventually_atTop] at e1 e2
    obtain ⟨Y1, hY1⟩ := e1
    obtain ⟨Y2, hY2⟩ := e2
    refine ⟨max (max Y1 Y2) (max ((max X X2 : ℕ) : ℝ) 4), fun y hy => ?_⟩
    have hy1 : Y1 ≤ y := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hy
    have hy2 : Y2 ≤ y := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hy
    have hyX : ((max X X2 : ℕ) : ℝ) ≤ y := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hy
    have hy4 : (4:ℝ) ≤ y := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hy
    have hypos : 0 < y := by linarith
    have hly : 0 < log y := log_pos (by linarith)
    have hfl : max X X2 ≤ ⌊y⌋₊ := Nat.le_floor hyX
    have hfl1 : (y / 2 : ℝ) ≤ (⌊y⌋₊ : ℝ) := by
      have := Nat.lt_floor_add_one y
      linarith
    have hflpos : (0:ℝ) < (⌊y⌋₊ : ℝ) := by linarith
    have hApos' := hApos y (by
      have : ((max X2 1 : ℕ) : ℝ) ≤ y := by
        have : max X2 1 ≤ max X X2 ∨ max X2 1 ≤ 4 := by omega
        rcases this with h | h
        · exact le_trans (by exact_mod_cast h) hyX
        · exact le_trans (by exact_mod_cast h) hy4
      simpa using this)
    rw [hA] at hApos' ⊢
    have hc := hX ⌊y⌋₊ (le_trans (le_max_left _ _) hfl)
    have hcR : (⌊y⌋₊ : ℝ) ^ (j - 1) ≤ (cnt ⌊y⌋₊ : ℝ) ^ j := mod_cast hc
    have hlogc : ((j - 1 : ℕ) : ℝ) * log ⌊y⌋₊ ≤ j * log (cnt ⌊y⌋₊) := by
      rw [← log_pow, ← log_pow]
      exact log_le_log (by positivity) hcR
    have hj1R : ((j - 1 : ℕ) : ℝ) = (j:ℝ) - 1 := by
      rw [Nat.cast_sub hj1]; simp
    rw [hj1R] at hlogc
    have hlfl : log y - log 2 ≤ log ⌊y⌋₊ := by
      rw [← log_div (by linarith) (by norm_num)]
      exact log_le_log (by positivity) hfl1
    have hupper : log (cnt ⌊y⌋₊) ≤ log y := by
      apply log_le_log (by linarith)
      have : (cnt ⌊y⌋₊ : ℝ) ≤ ⌊y⌋₊ := by exact_mod_cast hle _
      linarith [Nat.floor_le hypos.le]
    have hb1 := hY1 y hy1
    have hb2 := hY2 y hy2
    have hinvpos : 0 < 1 / y := by positivity
    have hl2 : 0 < log 2 := log_pos (by norm_num)
    -- 0 ≤ 1 - log A / log y ≤ 1/j + log 2 / log y
    have hq1 : log (cnt ⌊y⌋₊) / log y ≤ 1 := by
      rw [div_le_one hly]; exact hupper
    have hq2 : 1 - 1 / (j:ℝ) - log 2 / log y ≤ log (cnt ⌊y⌋₊) / log y := by
      rw [le_div_iff₀ hly]
      have e : (1 - 1 / (j:ℝ) - log 2 / log y) * log y =
          log y - log y / j - log 2 := by
        field_simp
      rw [e]
      have : ((j:ℝ) - 1) * (log y - log 2) ≤ j * log (cnt ⌊y⌋₊) := by
        have h0 : (0:ℝ) ≤ (j:ℝ) - 1 := by
          have : (1:ℝ) ≤ j := mod_cast hj1
          linarith
        nlinarith
      have hjd : log y / j = log y * (1 / j) := by ring
      rw [hjd]
      have hj1' : (1:ℝ) / j ≤ 1 := by
        rw [div_le_one hj0]; exact_mod_cast hj1
      have : log y - log y * (1 / j) - log 2 ≤
          log (cnt ⌊y⌋₊) := by
        have hmul : j * (log y - log y * (1 / j) - log 2) ≤
            j * log (cnt ⌊y⌋₊) := by
          have : j * (log y - log y * (1 / j) - log 2) =
              ((j:ℝ) - 1) * log y - j * log 2 := by
            field_simp
          rw [this]
          nlinarith
        exact le_of_mul_le_mul_left hmul hj0
      exact this
    rw [dist_eq, sub_zero, abs_lt]
    constructor <;> linarith
  · rw [eventually_atTop]
    refine ⟨max ((max X2 1 : ℕ) : ℝ) 2, fun y hy => ?_⟩
    have hy2 : (2:ℝ) ≤ y := le_trans (le_max_right _ _) hy
    have hA1 := hApos y (by simpa using le_trans (le_max_left _ _) hy)
    have hypos : 0 < y := by linarith
    have hly : 0 < log y := log_pos (by linarith)
    have hApos2 : 0 < Erdos830.A y := by linarith
    rw [rpow_def_of_pos hypos]
    have e : log y * (1 - (1 - log (Erdos830.A y) / log y + 1 / y)) =
        log (Erdos830.A y) + (-(log y / y)) := by
      field_simp
      ring
    rw [e, exp_add, exp_log hApos2]
    have : exp (-(log y / y)) < 1 := by
      have hneg : -(log y / y) < 0 := by
        have : 0 < log y / y := by positivity
        linarith
      have := exp_lt_exp.2 hneg
      rwa [exp_zero] at this
    nlinarith
