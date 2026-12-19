import OMAReductions.R_mo_209664_R2
open Real

/-!. -/

open OMA.S_mo_209664

private noncomputable def agreement (i : ℕ) : Fin 2 :=
  if digit (sqrt 2) (i + 1) = digit (sqrt 3) (i + 1) then 1 else 0

private lemma c_eq_ofDigits : c = ofDigits agreement := by
  unfold c ofDigits
  congr 1
  funext i
  by_cases h : digit (sqrt 2) (i + 1) = digit (sqrt 3) (i + 1) <;>
    simp [ofDigitsTerm, agreement, h, div_eq_mul_inv]

private lemma scale_agreement (n : ℕ) : ∃ z : ℤ,
    (2 : ℝ) ^ n * c = z + ofDigits (fun i => agreement (i + n)) := by
  induction n with
  | zero => exact ⟨0, by simpa using c_eq_ofDigits⟩
  | succ n ih =>
    obtain ⟨z, hz⟩ := ih
    refine ⟨2 * z + (agreement n).val, ?_⟩
    rw [pow_succ', mul_assoc, hz, mul_add, OMA.R_mo_209664_R2.tail_step]
    push_cast
    ring

private lemma endpoint_step (b : ℕ → Fin 2) (n : ℕ) (d : Fin 2)
    (h : ofDigits (fun i => b (i + n)) = (d.val : ℝ)) :
    b n = d ∧ ofDigits (fun i => b (i + (n + 1))) = (d.val : ℝ) := by
  have hs := OMA.R_mo_209664_R2.tail_step b n
  change 2 * ofDigits (fun i => b (i + n)) = ((b n).val : ℝ) + _ at hs
  rw [h] at hs
  have hl := ofDigits_nonneg (fun i => b (i + (n + 1)))
  have hu := ofDigits_le_one (fun i => b (i + (n + 1)))
  generalize b n = a at hs ⊢
  fin_cases a <;> fin_cases d <;> norm_num at hs ⊢ <;> linarith

private lemma endpoint_bits (b : ℕ → Fin 2) (n : ℕ) (d : Fin 2)
    (h : ofDigits (fun i => b (i + n)) = (d.val : ℝ)) (k : ℕ) : b (k + n) = d := by
  have ht : ∀ k : ℕ, ofDigits (fun i => b (i + (k + n))) = (d.val : ℝ) := by
    intro k
    induction k with
    | zero => simpa only [Nat.zero_add] using h
    | succ k ih =>
      rw [Nat.succ_add, ← Nat.add_one]
      exact (endpoint_step b (k + n) d ih).2
  exact (endpoint_step b (k + n) d (ht k)).1

private noncomputable def bits (x : ℝ) (i : ℕ) : Fin 2 :=
  ⟨digit x (i + 1), Nat.mod_lt _ (by decide)⟩

private lemma ofDigits_bits (x : ℝ) (hx : 0 ≤ x) (n : ℕ) :
    ofDigits (fun i => bits x (i + n)) =
      (2 : ℝ) ^ n * x - (⌊(2 : ℝ) ^ n * x⌋₊ : ℝ) := by
  let m := ⌊(2 : ℝ) ^ n * x⌋₊
  let r := (2 : ℝ) ^ n * x - (m : ℝ)
  have hr₀ : 0 ≤ r := sub_nonneg.mpr (Nat.floor_le (by positivity))
  have hr₁ : r < 1 := by
    dsimp [r, m]
    linarith [Nat.lt_floor_add_one ((2 : ℝ) ^ n * x)]
  change _ = r
  rw [← ofDigits_digits (b := 2) (by decide) (show r ∈ Set.Ico 0 1 from ⟨hr₀, hr₁⟩)]
  congr 1
  funext i
  apply Fin.ext
  change ⌊(2 : ℝ) ^ (i + n + 1) * x⌋₊ % 2 = ⌊r * (2 : ℝ) ^ (i + 1)⌋₊ % 2
  have he : (2 : ℝ) ^ (i + n + 1) * x =
      r * (2 : ℝ) ^ (i + 1) + (((2 : ℕ) ^ (i + 1) * m : ℕ) : ℝ) := by
    rw [show i + n + 1 = (i + 1) + n by omega, pow_add]
    push_cast
    dsimp only [r]
    ring
  rw [he, Nat.floor_add_natCast (by positivity), Nat.pow_succ', mul_assoc]
  omega

private lemma ofDigits_complement (a b : ℕ → Fin 2) (h : ∀ i, a i ≠ b i) :
    ofDigits a + ofDigits b = 1 := by
  rw [← ofDigits_const_last_eq_one' (b := 2) (by decide)]
  unfold ofDigits
  rw [← summable_ofDigitsTerm.tsum_add summable_ofDigitsTerm]
  congr 1
  funext i
  simp only [ofDigitsTerm, ← add_mul]
  have hi₁ := (a i).isLt
  have hi₂ := (b i).isLt
  have hne : (a i).val ≠ (b i).val := fun he => h i (Fin.ext he)
  have hs : (a i).val + (b i).val = 1 := by omega
  have hs' : ((a i).val : ℝ) + ((b i).val : ℝ) = 1 := mod_cast hs
  rw [hs']
  norm_num

private lemma sqrt_six_eq : sqrt 6 = sqrt 3 * sqrt 2 := by
  rw [show (6 : ℝ) = 3 * 2 by norm_num, sqrt_mul (by norm_num : (0 : ℝ) ≤ 3)]

private lemma irrational_add_roots : Irrational (sqrt 3 + sqrt 2) := by
  rintro ⟨q, hq⟩
  have hi : Irrational (sqrt 6) := by norm_num
  apply hi
  refine ⟨(q ^ 2 - 5) / 2, ?_⟩
  push_cast
  rw [sqrt_six_eq]
  have hs := congrArg (fun x : ℝ => x ^ 2) hq
  nlinarith [sq_sqrt (by norm_num : (0 : ℝ) ≤ 2),
    sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]

private lemma irrational_sub_roots : Irrational (sqrt 3 - sqrt 2) := by
  rintro ⟨q, hq⟩
  have hi : Irrational (sqrt 6) := by norm_num
  apply hi
  refine ⟨(5 - q ^ 2) / 2, ?_⟩
  push_cast
  rw [sqrt_six_eq]
  have hs := congrArg (fun x : ℝ => x ^ 2) hq
  nlinarith [sq_sqrt (by norm_num : (0 : ℝ) ≤ 2),
    sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]

private lemma no_scaled_int {x : ℝ} (hx : Irrational x) (n : ℕ) (z : ℤ) :
    (2 : ℝ) ^ n * x ≠ z := by
  intro he
  have hh := (irrational_iff_ne_rational x).mp hx z ((2 : ℤ) ^ n) (by positivity)
  apply hh
  push_cast
  exact (eq_div_iff (by positivity)).2 (by simpa only [mul_comm] using he)

theorem OMA.solution : OMA.R_mo_209664_R2.H1 := by
  intro n z hz
  obtain ⟨w, hw⟩ := scale_agreement n
  let t := ofDigits (fun i => agreement (i + n))
  have ht : t = ((z - w : ℤ) : ℝ) := by
    push_cast
    change (2 : ℝ) ^ n * c = (w : ℝ) + t at hw
    linarith
  have hl : 0 ≤ t := ofDigits_nonneg _
  have hu : t ≤ 1 := ofDigits_le_one _
  have hl' : 0 ≤ z - w := by exact_mod_cast (ht ▸ hl)
  have hu' : z - w ≤ 1 := by exact_mod_cast (ht ▸ hu)
  have hd : z - w = 0 ∨ z - w = 1 := by omega
  let x := sqrt 2
  let y := sqrt 3
  let u := ⌊(2 : ℝ) ^ n * x⌋₊
  let v := ⌊(2 : ℝ) ^ n * y⌋₊
  have hx : ofDigits (fun i => bits x (i + n)) = (2 : ℝ) ^ n * x - u :=
    ofDigits_bits x (sqrt_nonneg _) n
  have hy : ofDigits (fun i => bits y (i + n)) = (2 : ℝ) ^ n * y - v :=
    ofDigits_bits y (sqrt_nonneg _) n
  rcases hd with h0 | h1
  · have h : t = ((0 : Fin 2).val : ℝ) := by simp [ht, h0]
    have hb (i : ℕ) : bits x (i + n) ≠ bits y (i + n) := by
      intro he
      have he' := congrArg Fin.val he
      change digit (sqrt 2) (i + n + 1) = digit (sqrt 3) (i + n + 1) at he'
      simpa [agreement, he'] using endpoint_bits agreement n 0 h i
    have hs := ofDigits_complement _ _ hb
    rw [hx, hy] at hs
    apply no_scaled_int irrational_add_roots n ((u : ℤ) + v + 1)
    push_cast
    rw [mul_add]
    linarith
  · have h : t = ((1 : Fin 2).val : ℝ) := by simp [ht, h1]
    have hb : (fun i => bits x (i + n)) = (fun i => bits y (i + n)) := by
      funext i
      apply Fin.ext
      change digit (sqrt 2) (i + n + 1) = digit (sqrt 3) (i + n + 1)
      by_contra he
      simpa [agreement, he] using endpoint_bits agreement n 1 h i
    rw [hb, hy] at hx
    apply no_scaled_int irrational_sub_roots n ((v : ℤ) - u)
    push_cast
    rw [mul_sub]
    linarith
