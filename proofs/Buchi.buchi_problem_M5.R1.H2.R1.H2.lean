import OMAReductions.R_Buchi_buchi_problem_M5_R1_H2_R1

/-!
# Proof of `Buchi.buchi_problem_M5.R1.H2.R1.H2`

Refutes the bounded gap case `3 ≤ y4 - y3 ≤ 1023` with `y4 - y3 < y3 - y2` for five
nonnegative integers whose squares have constant second difference `2`.
-/

-- Step Buchi.buchi_problem_M5.R1.H2.R1.H2: hypothesis H2 of reduction Buchi.buchi_problem_M5.R1.H2.R1

namespace BuchiH2Proof

/-- Structural bit-by-bit integer square root on `k` bits. -/
private def isqrtBits (n : ℕ) : ℕ → ℕ → ℕ
  | 0, acc => acc
  | k + 1, acc =>
    let cand := acc + 2 ^ k
    if cand * cand ≤ n then isqrtBits n k cand else isqrtBits n k acc

private lemma isqrtBits_spec (n : ℕ) :
    ∀ k acc : ℕ, acc * acc ≤ n → n < (acc + 2 ^ k) * (acc + 2 ^ k) →
      isqrtBits n k acc * isqrtBits n k acc ≤ n ∧
      n < (isqrtBits n k acc + 1) * (isqrtBits n k acc + 1) := by
  intro k
  induction k with
  | zero =>
    intro acc hlo hhi
    simpa [isqrtBits] using ⟨hlo, hhi⟩
  | succ k ih =>
    intro acc hlo hhi
    unfold isqrtBits
    dsimp only
    have hpow : 2 ^ (k + 1) = 2 ^ k + 2 ^ k := by ring
    by_cases h : (acc + 2 ^ k) * (acc + 2 ^ k) ≤ n
    · simp only [h, ↓reduceIte]
      apply ih (acc + 2 ^ k) h
      rw [show acc + 2 ^ k + 2 ^ k = acc + 2 ^ (k + 1) by omega]
      exact hhi
    · simp only [h, ↓reduceIte]
      exact ih acc hlo (by omega)

private lemma isqrtBits_eq {n r : ℕ} (h : r * r = n) (hr : r < 2 ^ 21) :
    isqrtBits n 21 0 = r := by
  subst h
  have hspec := isqrtBits_spec (r * r) 21 0 (by omega) (by nlinarith)
  nlinarith

private def isSq21 (n : ℕ) : Bool :=
  let r := isqrtBits n 21 0
  r * r == n

private lemma isSq21_of_eq_mul {n r : ℕ} (h : r * r = n) (hr : r < 2 ^ 21) :
    isSq21 n = true := by
  unfold isSq21
  rw [isqrtBits_eq h hr]
  simp [h]

private def badPair (t k : ℕ) : Bool :=
  let s := 2 * t + 1
  let M := 2 * t * (t + 1)
  if M % k != 0 then false
  else
    let q := M / k
    let y3 := q + k + s
    let y2 := q - k
    if 2 * y2 * y2 + 2 < y3 * y3 then false
    else
      let rhs1 := 2 * y2 * y2 + 2 - y3 * y3
      let y1 := isqrtBits rhs1 21 0
      if y1 * y1 != rhs1 then false
      else if 2 * y1 * y1 + 2 < y2 * y2 then false
      else
        let rhs0 := 2 * y1 * y1 + 2 - y2 * y2
        isSq21 rhs0

private def checkK (t : ℕ) : ℕ → ℕ → Bool
  | 0, _ => true
  | fuel + 1, k =>
    let s := 2 * t + 1
    let M := 2 * t * (t + 1)
    if k * (10 * k + 4 * s) < M then
      if badPair t k then false else checkK t fuel (k + 1)
    else true

private lemma checkK_sound (t : ℕ) :
    ∀ (fuel k0 k : ℕ), checkK t fuel k0 = true → k0 ≤ k → k < k0 + fuel →
      k * (10 * k + 4 * (2 * t + 1)) < 2 * t * (t + 1) →
      badPair t k = false := by
  intro fuel
  induction fuel with
  | zero => intro k0 k _ hle hlt _; omega
  | succ f ih =>
    intro k0 k hck hle hlt hbound
    unfold checkK at hck
    have hk0_bound : k0 * (10 * k0 + 4 * (2 * t + 1)) < 2 * t * (t + 1) := by
      have h1 : k0 * (10 * k0 + 4 * (2 * t + 1)) ≤ k * (10 * k + 4 * (2 * t + 1)) := by
        nlinarith only [hle]
      omega
    simp only [hk0_bound, ↓reduceIte] at hck
    by_cases hbad : badPair t k0 = true
    · simp [hbad] at hck
    · have hbad' : badPair t k0 = false := Bool.eq_false_iff.2 hbad
      simp only [hbad', Bool.false_eq_true, ↓reduceIte] at hck
      by_cases heq : k = k0
      · subst heq; exact hbad'
      · exact ih (k0 + 1) k hck (by omega) (by omega) hbound

private def checkRange : ℕ → ℕ → Bool
  | _, 0 => true
  | lo, count + 1 =>
    if checkK lo 105 1 then checkRange (lo + 1) count else false

private lemma checkRange_sound :
    ∀ (count lo t : ℕ), checkRange lo count = true → lo ≤ t → t < lo + count →
      checkK t 105 1 = true := by
  intro count
  induction count with
  | zero => intro lo t _ hle hlt; omega
  | succ c ih =>
    intro lo t hcr hle hlt
    unfold checkRange at hcr
    by_cases hck : checkK lo 105 1 = true
    · simp only [hck, ↓reduceIte] at hcr
      by_cases heq : t = lo
      · subst heq; exact hck
      · exact ih (lo + 1) t hcr (by omega) (by omega)
    · simp [hck] at hcr

private lemma chunk01 : checkRange 1 32 = true := by decide
private lemma chunk02 : checkRange 33 32 = true := by decide
private lemma chunk03 : checkRange 65 32 = true := by decide
private lemma chunk04 : checkRange 97 32 = true := by decide
private lemma chunk05 : checkRange 129 32 = true := by decide
private lemma chunk06 : checkRange 161 32 = true := by decide
private lemma chunk07 : checkRange 193 32 = true := by decide
private lemma chunk08 : checkRange 225 32 = true := by decide
private lemma chunk09 : checkRange 257 32 = true := by decide
private lemma chunk10 : checkRange 289 32 = true := by decide
private lemma chunk11 : checkRange 321 32 = true := by decide
private lemma chunk12 : checkRange 353 32 = true := by decide
private lemma chunk13 : checkRange 385 32 = true := by decide
private lemma chunk14 : checkRange 417 32 = true := by decide
private lemma chunk15 : checkRange 449 32 = true := by decide
private lemma chunk16 : checkRange 481 31 = true := by decide

private lemma cs {lo c t : ℕ} (h : checkRange lo c = true) (h1 : lo ≤ t := by omega)
    (h2 : t < lo + c := by omega) : checkK t 105 1 = true := checkRange_sound c lo t h h1 h2

private lemma all_checkK (t : ℕ) (ht1 : 1 ≤ t) (ht511 : t ≤ 511) :
    checkK t 105 1 = true := by
  obtain ⟨q, r, hr, rfl⟩ : ∃ q r, r < 32 ∧ t = 32 * q + r + 1 := ⟨(t - 1) / 32, (t - 1) % 32, by omega, by omega⟩
  have : q < 16 := by omega
  interval_cases q
  exacts [cs chunk01, cs chunk02, cs chunk03, cs chunk04, cs chunk05, cs chunk06, cs chunk07, cs chunk08, cs chunk09, cs chunk10, cs chunk11, cs chunk12, cs chunk13, cs chunk14, cs chunk15, cs chunk16]

private lemma not_badPair_of_bounds {t k : ℕ} (ht1 : 1 ≤ t) (ht511 : t ≤ 511)
    (hk1 : 1 ≤ k) (hbound : k * (10 * k + 4 * (2 * t + 1)) < 2 * t * (t + 1)) :
    badPair t k = false := by
  have hk_lt : k < 106 := by nlinarith only [ht511, hbound]
  exact checkK_sound t 105 1 k (all_checkK t ht1 ht511) hk1 (by omega) hbound

end BuchiH2Proof

theorem OMA.solution : OMA.R_Buchi_buchi_problem_M5_R1_H2_R1.H2 := by
  intro y0 y1 y2 y3 y4 hy0 hy1 hy2 h012 h123 h234 hs3 hs1023 hsr
  set s : ℤ := y4 - y3
  set r : ℤ := y3 - y2
  set d : ℤ := r - s
  have hd_pos : 0 < d := by omega
  have hy4 : y4 = y3 + s := by omega
  have hy2_eq : y2 = y3 - s - d := by omega
  have h2y3d : 2 * y3 * d = d ^ 2 + 2 * s * d + 2 * s ^ 2 - 2 := by
    rw [hy4, hy2_eq] at h234
    linarith
  have hd_even : ∃ k : ℤ, d = 2 * k := by
    rcases Int.even_or_odd d with ⟨k, hk⟩ | ⟨k, hk⟩
    · exact ⟨k, by omega⟩
    · exfalso
      have hmod : (2 * y3 * d) % 2 = (d ^ 2 + 2 * s * d + 2 * s ^ 2 - 2) % 2 :=
        congrArg (· % 2) h2y3d
      have h1 : (2 * y3 * d) % 2 = 0 := by
        rw [mul_assoc]
        exact Int.mul_emod_right 2 (y3 * d)
      have h2 : (d ^ 2 + 2 * s * d + 2 * s ^ 2 - 2) % 2 = 1 := by
        rw [hk]
        have : (2 * k + 1) ^ 2 + 2 * s * (2 * k + 1) + 2 * s ^ 2 - 2 =
            2 * (2 * k ^ 2 + 2 * k + s * (2 * k + 1) + s ^ 2 - 1) + 1 := by ring
        rw [this]
        omega
      omega
  obtain ⟨k, hdk⟩ := hd_even
  have hk_pos : 1 ≤ k := by omega
  have hky3 : 2 * k * (y3 - k - s) = s ^ 2 - 1 := by
    rw [hdk] at h2y3d
    nlinarith only [h2y3d]
  have hs_odd : ∃ t : ℤ, s = 2 * t + 1 := by
    rcases Int.even_or_odd s with ⟨t, ht⟩ | ⟨t, ht⟩
    · exfalso
      have hmod : (2 * k * (y3 - k - s)) % 2 = (s ^ 2 - 1) % 2 := congrArg (· % 2) hky3
      have h1 : (2 * k * (y3 - k - s)) % 2 = 0 := by
        rw [mul_assoc]
        exact Int.mul_emod_right 2 (k * (y3 - k - s))
      have h2 : (s ^ 2 - 1) % 2 = 1 := by
        rw [ht]
        have : (t + t) ^ 2 - 1 = 2 * (2 * t ^ 2 - 1) + 1 := by ring
        rw [this]
        omega
      omega
    · exact ⟨t, ht⟩
  obtain ⟨t, hst⟩ := hs_odd
  have ht1 : 1 ≤ t := by omega
  have ht511 : t ≤ 511 := by omega
  set qZ : ℤ := y3 - k - s
  have hkq : k * qZ = 2 * t * (t + 1) := by
    have hq_def : 2 * k * qZ = s ^ 2 - 1 := hky3
    rw [hst] at hq_def
    have : 2 * (k * qZ) = 2 * (2 * t * (t + 1)) := by linarith
    omega
  have hy3_eq : y3 = qZ + k + s := by omega
  have hy2_eq' : y2 = qZ - k := by omega
  have hk_le_q : k ≤ qZ := by omega
  have hy1_sq : y1 ^ 2 = 2 * y2 ^ 2 - y3 ^ 2 + 2 := by linarith
  have hy0_sq : y0 ^ 2 = 2 * y1 ^ 2 - y2 ^ 2 + 2 := by linarith
  have h5k : 5 * k < qZ := by
    have hnonneg : 0 ≤ 2 * (qZ - k) ^ 2 - (qZ + k + s) ^ 2 + 2 := by
      rw [← hy2_eq', ← hy3_eq, ← hy1_sq]
      exact sq_nonneg y1
    have hident : 2 * (qZ - k) ^ 2 - (qZ + k + s) ^ 2 + 2 =
        qZ * (qZ - 5 * k) - k * (qZ - k) - 2 * s * (qZ + k) - s ^ 2 + 2 := by ring
    rw [hident] at hnonneg
    nlinarith only [hnonneg, hk_pos, hk_le_q, hs3]
  have hk_lt_s : k < s := by
    have hM : 2 * (2 * t * (t + 1)) = s ^ 2 - 1 := by rw [hst]; ring
    nlinarith only [hkq, h5k, hM, hk_pos, hs3]
  have h10k : 10 * k + 4 * s < qZ := by
    have hnonneg : 0 ≤ 3 * (qZ - k) ^ 2 - 2 * (qZ + k + s) ^ 2 + 6 := by
      have : 3 * y2 ^ 2 - 2 * y3 ^ 2 + 6 = y0 ^ 2 := by linarith
      rw [← hy2_eq', ← hy3_eq, this]
      exact sq_nonneg y0
    have hident : 3 * (qZ - k) ^ 2 - 2 * (qZ + k + s) ^ 2 + 6 =
        qZ * (qZ - 10 * k - 4 * s) + k ^ 2 - 4 * s * k - 2 * s ^ 2 + 6 := by ring
    rw [hident] at hnonneg
    nlinarith only [hnonneg, hk_pos, hk_le_q, hk_lt_s, hs3]
  -- Lift to ℕ
  lift t to ℕ using (by omega : 0 ≤ t)
  lift k to ℕ using (by omega : 0 ≤ k)
  obtain ⟨q, hqZ⟩ := Int.eq_ofNat_of_zero_le (by omega : 0 ≤ qZ)
  lift y0 to ℕ using hy0
  lift y1 to ℕ using hy1
  lift y2 to ℕ using hy2
  lift y3 to ℕ using (by omega : 0 ≤ y3)
  have ht1N : 1 ≤ t := by omega
  have ht511N : t ≤ 511 := by omega
  have hk1N : 1 ≤ k := by omega
  have hkqN : k * q = 2 * t * (t + 1) := by
    rw [hqZ] at hkq
    exact_mod_cast hkq
  have h10kN : 10 * k + 4 * (2 * t + 1) < q := by
    rw [hst, hqZ] at h10k
    exact_mod_cast h10k
  have hboundN : k * (10 * k + 4 * (2 * t + 1)) < 2 * t * (t + 1) := by
    rw [← hkqN]
    exact Nat.mul_lt_mul_of_pos_left h10kN (by omega)
  have hnotbad := BuchiH2Proof.not_badPair_of_bounds ht1N ht511N hk1N hboundN
  have hmod : (2 * t * (t + 1)) % k = 0 := by
    rw [← hkqN, Nat.mul_mod_right]
  have hdiv : (2 * t * (t + 1)) / k = q := by
    rw [← hkqN, Nat.mul_div_cancel_left q (by omega)]
  have hy3N : y3 = q + k + (2 * t + 1) := by
    rw [hst, hqZ] at hy3_eq
    exact_mod_cast hy3_eq
  have hy2N : y2 = q - k := by
    have : (y2 : ℤ) + k = q := by omega
    have h2 : y2 + k = q := by exact_mod_cast this
    omega
  have hrhs1_le : y3 * y3 ≤ 2 * y2 * y2 + 2 := by
    have h2 : y1 * y1 + y3 * y3 = 2 * y2 * y2 + 2 := by
      have : (y1 : ℤ) * y1 + y3 * y3 = 2 * y2 * y2 + 2 := by nlinarith only [hy1_sq]
      exact_mod_cast this
    omega
  have hrhs1 : y1 * y1 = 2 * y2 * y2 + 2 - y3 * y3 := by
    have h2 : y1 * y1 + y3 * y3 = 2 * y2 * y2 + 2 := by
      have : (y1 : ℤ) * y1 + y3 * y3 = 2 * y2 * y2 + 2 := by nlinarith only [hy1_sq]
      exact_mod_cast this
    omega
  have hrhs0_le : y2 * y2 ≤ 2 * y1 * y1 + 2 := by
    have h2 : y0 * y0 + y2 * y2 = 2 * y1 * y1 + 2 := by
      have : (y0 : ℤ) * y0 + y2 * y2 = 2 * y1 * y1 + 2 := by nlinarith only [hy0_sq]
      exact_mod_cast this
    omega
  have hrhs0 : y0 * y0 = 2 * y1 * y1 + 2 - y2 * y2 := by
    have h2 : y0 * y0 + y2 * y2 = 2 * y1 * y1 + 2 := by
      have : (y0 : ℤ) * y0 + y2 * y2 = 2 * y1 * y1 + 2 := by nlinarith only [hy0_sq]
      exact_mod_cast this
    omega
  have hq_le : q ≤ 2 * 511 * 512 := by
    have : q ≤ k * q := Nat.le_mul_of_pos_left q hk1N
    nlinarith only [this, hkqN, ht511N]
  have hy2_le : y2 ≤ 2 * 511 * 512 := by omega
  have hy1_sq_le : y1 * y1 ≤ 2 * y2 * y2 + 2 := by omega
  have hy1_lt : y1 < 2 ^ 21 := by nlinarith only [hy1_sq_le, hy2_le]
  have hy0_sq_le : y0 * y0 ≤ 2 * y1 * y1 + 2 := by omega
  have hy0_lt : y0 < 2 ^ 21 := by nlinarith only [hy0_sq_le, hy1_sq_le, hy2_le]
  have hsqrt1 : BuchiH2Proof.isqrtBits (2 * y2 * y2 + 2 - y3 * y3) 21 0 = y1 :=
    BuchiH2Proof.isqrtBits_eq hrhs1 hy1_lt
  have hsq0 : BuchiH2Proof.isSq21 (2 * y1 * y1 + 2 - y2 * y2) = true :=
    BuchiH2Proof.isSq21_of_eq_mul hrhs0 hy0_lt
  have hbad : BuchiH2Proof.badPair t k = true := by
    unfold BuchiH2Proof.badPair
    have hlt1 : ¬ 2 * y2 * y2 + 2 < y3 * y3 := by omega
    have hlt0 : ¬ 2 * y1 * y1 + 2 < y2 * y2 := by omega
    simp only [hmod, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, hdiv, ← hy3N, ← hy2N,
      hlt1, hsqrt1, hrhs1, hlt0, hsq0]
  rw [hbad] at hnotbad
  exact Bool.false_ne_true hnotbad.symm
