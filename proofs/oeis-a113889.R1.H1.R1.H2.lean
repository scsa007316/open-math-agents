import OMAReductions.R_oeis_a113889_R1_H1_R1

/-!
Credit: @scsa007316. Prefix the 87th prime, 449, with 461 sevens.
PARI/GP generated the elliptic curve certificate for the resulting 464-digit
integer. Lean replays the scalar multiplications and checks the terminal
Lucas certificate. The verifier comes from OeisA117545.conjecture.R1.H1
(blob 75b45fef72c7f3b7223ca8e0baa4251af482a17a), which credits @ehsanmok,
the A072849 proof and Kim Morrison's hex-ecpp. Copyright (c) 2026 Lean FRO,
LLC. The upstream license is reproduced below. @steven-khimba reported
this witness in PR #119244. @KoaOkano includes it in the bounded proof
in PR #121585. This file generates and replays a standalone certificate.
-/

namespace Hex.ECPP

def bitLength (n : ℕ) := n.log2 + 1
theorem lt_two_pow_bitLength (n : ℕ) : n < 2 ^ bitLength n := by
  simpa [bitLength, Nat.log2_eq_log_two] using (Nat.lt_pow_succ_log_self (by decide : 1 < 2) n)


/-- Coordinates used when checking a primality certificate's scalar
multiplication: either the point at infinity or a finite pair of natural
numbers. Curve membership and reduced coordinates are checked separately. -/
inductive Point where
  | infinity
  | affine (x y : Nat)
deriving Repr, BEq, DecidableEq

/-- Natural subtraction interpreted modulo `n`, for canonical operands. -/
def modSub (n a b : Nat) : Nat := (a % n + n - b % n) % n

/-- The equation of the short Weierstrass curve. -/
def onCurve (n a b x y : Nat) : Bool :=
  (y * y) % n == (x * x * x + a * x + b) % n

/-- A canonical point has both coordinates below the modulus. -/
def Point.canonical (n : Nat) : Point → Bool
  | .infinity => true
  | .affine x y => x < n && y < n

/-- Infinity belongs to every short curve; finite points satisfy its equation. -/
def Point.onCurve (n a b : Nat) : Point → Bool
  | .infinity => true
  | .affine x y => Hex.ECPP.onCurve n a b x y

/-- Complete one division branch, consuming exactly one inverse witness. -/
def addWithInverse (n x₁ y₁ x₂ d v : Nat)
    (inverses : List Nat) : Option (Point × List Nat) := do
  let u := (inverses.head?).getD ((Nat.gcdA d n % (n : ℤ)).toNat)
  let rest := inverses.tail
  if !(u < n && d * u % n == 1) then none
  else
    let slope := v * u % n
    let x₃ := modSub n (modSub n (slope * slope % n) x₁) x₂
    let y₃ := modSub n (slope * (modSub n x₁ x₃) % n) y₁
    some (.affine x₃ y₃, rest)

/-- Partial affine addition with explicit inverse witnesses. -/
def add? (n a : Nat) (P Q : Point) (inverses : List Nat) :
    Option (Point × List Nat) :=
  match P, Q with
  | .infinity, Q => some (Q, inverses)
  | P, .infinity => some (P, inverses)
  | .affine x₁ y₁, .affine x₂ y₂ =>
    if x₁ == x₂ then
      if (y₁ + y₂) % n == 0 then some (.infinity, inverses)
      else if y₁ == y₂ then
        addWithInverse n x₁ y₁ x₂ (2 * y₁ % n)
          ((3 * x₁ * x₁ + a) % n) inverses
      else none
    else
      addWithInverse n x₁ y₁ x₂ (modSub n x₂ x₁)
        (modSub n y₂ y₁) inverses

/-- Replay accepts only canonical points on the supplied curve after each
addition. This makes both arithmetic invariants local, executable checks. -/
def checkedAdd? (n a b : Nat) (P Q : Point) (inverses : List Nat) :
    Option (Point × List Nat) := do
  let (R, rest) ← add? n a P Q inverses
  if R.canonical n && R.onCurve n a b then some (R, rest) else none

/-- Accepted checked additions satisfy the raw branch and both local arithmetic invariants. -/
theorem checkedAdd_facts {n a b : Nat} {P Q R : Point}
    {ws rest : List Nat}
    (h : checkedAdd? n a b P Q ws = some (R, rest)) :
    add? n a P Q ws = some (R, rest) ∧
      R.canonical n = true ∧ R.onCurve n a b = true := by
  unfold checkedAdd? at h
  cases hadd : add? n a P Q ws with
  | none => simp [hadd] at h
  | some pair =>
      rcases pair with ⟨S, tail⟩
      simp [hadd] at h
      rcases h with ⟨⟨hcan, hcurve⟩, rfl, rfl⟩
      exact ⟨rfl, hcan, hcurve⟩

/-- Modular subtraction returns a canonical residue for a positive modulus. -/
theorem modSub_lt {n a b : Nat} (hn : 0 < n) : modSub n a b < n := by
  exact Nat.mod_lt _ hn

theorem addWithInverse_spec {n x₁ y₁ x₂ d v : Nat}
    {ws rest : List Nat} {R : Point}
    (h : addWithInverse n x₁ y₁ x₂ d v ws = some (R, rest)) :
    ∃ u, True ∧ u < n ∧ d * u % n = 1 ∧
      R = .affine
        (modSub n (modSub n ((v * u % n) * (v * u % n) % n) x₁) x₂)
        (modSub n ((v * u % n) *
          (modSub n x₁ (modSub n (modSub n ((v * u % n) * (v * u % n) % n) x₁) x₂)) % n) y₁) := by
  unfold addWithInverse at h
  dsimp only at h
  generalize _val : ws.head?.getD ((Nat.gcdA d n % (n : ℤ)).toNat) = u at h
  split at h
  · contradiction
  · rename_i hguard
    simp only [Bool.not_eq_true'] at hguard
    have hvalid : (u < n && d * u % n == 1) = true := by
      cases hb : (u < n && d * u % n == 1) <;> simp_all
    simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hvalid
    simp only [Option.some.injEq, Prod.mk.injEq] at h
    exact ⟨u, trivial, hvalid.1, hvalid.2, h.1.symm⟩

/-- Replay the remaining `bits` of `q`, from high index to low index. -/
def replayBits (n a b q : Nat) (Q : Point) :
    (bits : Nat) → Point → List Nat → Option (Point × List Nat)
  | 0, R, inverses => some (R, inverses)
  | bits + 1, R, inverses => do
      let (D, inverses) ← checkedAdd? n a b R R inverses
      let (S, inverses) ←
        if q.testBit bits then checkedAdd? n a b D Q inverses
        else some (D, inverses)
      replayBits n a b q Q bits S inverses

/-- Calculate `q • Q` by binary doubling and addition modulo `n`, verifying
the supplied inverse for every division. Return the resulting point and any
unused inverses, or `none` if a required arithmetic check fails. -/
def replay (n a b q : Nat) (Q : Point) (inverses : List Nat) :
    Option (Point × List Nat) :=
  replayBits n a b q Q (bitLength q) .infinity inverses

/-- Verify `q • Q = O` modulo `n`, with every supplied inverse used exactly
once. The certificate for `q` and the curve's nonsingularity are checked
separately by `check`. -/
def replayDone (n a b q : Nat) (Q : Point) (inverses : List Nat) : Bool :=
  match replay n a b q Q inverses with
  | some (.infinity, []) => true
  | _ => false

/-- Every point returned by an accepted replay prefix is a canonical point
on the supplied curve. The induction follows the actual bit schedule. -/
theorem replayBits_facts {n a b q : Nat} (Q : Point) :
    ∀ bits R S ws rest,
      R.canonical n = true → R.onCurve n a b = true →
      replayBits n a b q Q bits R ws = some (S, rest) →
      S.canonical n = true ∧ S.onCurve n a b = true
  | 0, R, S, ws, rest, hcan, hcurve, h => by
      simp only [replayBits, Option.some.injEq, Prod.mk.injEq] at h
      rcases h with ⟨rfl, rfl⟩
      exact ⟨hcan, hcurve⟩
  | bits + 1, R, S, ws, rest, _, _, h => by
      cases hD : checkedAdd? n a b R R ws with
      | none => simp [replayBits, hD] at h
      | some pair =>
          rcases pair with ⟨D, ws₁⟩
          have hDf := checkedAdd_facts hD
          cases hbit : q.testBit bits with
          | false =>
              have hrec : replayBits n a b q Q bits D ws₁ =
                  some (S, rest) := by
                simpa [replayBits, hD, hbit] using h
              exact replayBits_facts Q bits D S ws₁ rest hDf.2.1 hDf.2.2 hrec
          | true =>
              cases hT : checkedAdd? n a b D Q ws₁ with
              | none => simp [replayBits, hD, hbit, hT] at h
              | some pair =>
                  rcases pair with ⟨T, ws₂⟩
                  have hTf := checkedAdd_facts hT
                  have hrec : replayBits n a b q Q bits T ws₂ =
                      some (S, rest) := by
                    simpa [replayBits, hD, hbit, hT] using h
                  exact replayBits_facts Q bits T S ws₂ rest
                    hTf.2.1 hTf.2.2 hrec

/-- A successful scalar replay returns canonical coordinates satisfying the curve equation. -/
theorem replay_facts {n a b q : Nat} {Q S : Point} {ws rest : List Nat}
    (h : replay n a b q Q ws = some (S, rest)) :
    S.canonical n = true ∧ S.onCurve n a b = true := by
  exact replayBits_facts Q (bitLength q) .infinity S ws rest
    (by rfl) (by rfl) h

/-- Scalar acceptance means infinity with no unused inverse witnesses. -/
theorem replayDone_eq_true_iff {n a b q : Nat} {Q : Point}
    {inverses : List Nat} :
    replayDone n a b q Q inverses = true ↔
      replay n a b q Q inverses = some (.infinity, []) := by
  unfold replayDone
  cases h : replay n a b q Q inverses with
  | none => simp
  | some pair =>
    rcases pair with ⟨P, ws⟩
    cases P <;> cases ws <;> simp

/-- The next binary digit extends the truncated scalar by its positional value. -/
theorem bit_mod_succ (q k : Nat) :
    q % 2 ^ (k + 1) =
      q % 2 ^ k + (q.testBit k).toNat * 2 ^ k := by
  rw [Nat.mod_pow_succ, Nat.toNat_testBit, Nat.mul_comm]


open WeierstrassCurve

/-- The short Weierstrass curve supplied by an ECPP step, reduced modulo `p`. -/
def shortCurve (p a b : ℕ) : WeierstrassCurve (ZMod p) :=
  ⟨0, 0, 0, a, b⟩

/-- The checker's short curve has zero coefficients `a₁`, `a₂` and `a₃`. -/
instance shortCurveIsShortNF (p a b : ℕ) : (shortCurve p a b).IsShortNF :=
  ⟨rfl, rfl, rfl⟩

/-- The checker coprimality guard excludes characteristics two and three. -/
theorem prime_divisor_gt_three {p n : ℕ} (prime : p.Prime) (hp : p ∣ n)
    (hmod : n % 6 = 1 ∨ n % 6 = 5) : 3 < p := by
  have hp2 := prime.two_le
  by_contra h
  have hsmall : p = 2 ∨ p = 3 := by omega
  rcases hsmall with rfl | rfl
  · obtain ⟨k, rfl⟩ := hp
    rcases hmod with hmod | hmod <;> omega
  · obtain ⟨k, rfl⟩ := hp
    rcases hmod with hmod | hmod <;> omega

/-- Reduction modulo a multiple of `p` preserves the residue in `ZMod p`. -/
theorem cast_mod {p n : ℕ} (hp : p ∣ n) (t : ℕ) :
    ((t % n : ℕ) : ZMod p) = t := by
  exact (ZMod.natCast_eq_natCast_iff _ _ p).mpr
    ((Nat.mod_modEq t n).of_dvd hp)

/-- The checker's natural modular subtraction is field subtraction after
reduction at any prime divisor. -/
theorem cast_modSub {p n : ℕ} (hp : p ∣ n) (hn : 0 < n) (a b : ℕ) :
    ((modSub n a b : ℕ) : ZMod p) = (a : ZMod p) - b := by
  have hle : b % n ≤ a % n + n := by
    have hb := Nat.mod_lt b hn
    omega
  simp only [modSub, cast_mod hp, Nat.cast_sub hle, Nat.cast_add]
  rw [(ZMod.natCast_eq_zero_iff n p).mpr hp]
  ring

/-- A consumed inverse witness is an actual inverse in every prime residue field. -/
theorem inverse_witness {p n d u : ℕ} [Fact p.Prime] (hp : p ∣ n)
    (h : d * u % n = 1) : (u : ZMod p) = (d : ZMod p)⁻¹ := by
  have hdu := congrArg (fun t : ℕ => (t : ZMod p)) h
  simp only [cast_mod hp, Nat.cast_mul, Nat.cast_one] at hdu
  exact eq_inv_of_mul_eq_one_left (by simpa only [mul_comm] using hdu)

/-- The coordinates produced by a checked division branch are the field
secant or tangent formulas over every prime divisor. -/
theorem addWithInverse_reduced {p n x₁ y₁ x₂ d v : ℕ} [Fact p.Prime]
    {ws rest : List ℕ} {R : Point} (hp : p ∣ n) (hn : 0 < n)
    (h : addWithInverse n x₁ y₁ x₂ d v ws = some (R, rest)) :
    ∃ X Y : ℕ, R = .affine X Y ∧
      (X : ZMod p) = ((v : ZMod p) / d) ^ 2 - x₁ - x₂ ∧
      (Y : ZMod p) = ((v : ZMod p) / d) * ((x₁ : ZMod p) - X) - y₁ := by
  obtain ⟨u, _, _, hdu, rfl⟩ := addWithInverse_spec h
  let s := v * u % n
  let X := modSub n (modSub n (s * s % n) x₁) x₂
  let Y := modSub n (s * (modSub n x₁ X) % n) y₁
  have hs : (s : ZMod p) = (v : ZMod p) / d := by
    dsimp [s]
    rw [cast_mod hp, Nat.cast_mul, inverse_witness hp hdu, div_eq_mul_inv]
  refine ⟨X, Y, rfl, ?_, ?_⟩
  · dsimp [X]
    rw [cast_modSub hp hn, cast_modSub hp hn, cast_mod hp, Nat.cast_mul, hs]
    ring
  · dsimp [Y]
    rw [cast_modSub hp hn, cast_mod hp, Nat.cast_mul, cast_modSub hp hn, hs]

/-- A checked raw point lies on the reduced short curve. -/
theorem onCurve_reduced {p n a b x y : ℕ} (hp : p ∣ n)
    (h : onCurve n a b x y = true) :
    (shortCurve p a b).toAffine.Equation (x : ZMod p) (y : ZMod p) := by
  have heq : (y * y) % n = (x * x * x + a * x + b) % n := by
    simpa only [onCurve, beq_iff_eq] using h
  have heq' := congrArg (fun t : ℕ => (t : ZMod p)) heq
  simp only [cast_mod hp, Nat.cast_mul, Nat.cast_add] at heq'
  rw [WeierstrassCurve.Affine.equation_iff]
  dsimp [shortCurve]
  simp only [zero_mul, add_zero]
  calc
    (y : ZMod p) ^ 2 = y * y := by ring
    _ = x * x * x + (a : ZMod p) * x + b := heq'
    _ = x ^ 3 + (a : ZMod p) * x + b := by ring

/-- The checked discriminant inverse makes the reduced short curve nonsingular. -/
theorem shortCurve_elliptic {p n a b inv : ℕ} (prime : p.Prime)
    (hp3 : 3 < p) (hp : p ∣ n)
    (h : ((4 * a * a * a + 27 * b * b) * inv) % n = 1) :
    (shortCurve p a b).toAffine.IsElliptic := by
  letI : Fact p.Prime := ⟨prime⟩
  have hcast := congrArg (fun t : ℕ => (t : ZMod p)) h
  simp only [cast_mod hp, Nat.cast_mul, Nat.cast_add, Nat.cast_one] at hcast
  have hfactor : (4 * (a : ZMod p) ^ 3 + 27 * (b : ZMod p) ^ 2) * inv = 1 := by
    calc
      _ = (4 * (a : ZMod p) * a * a + 27 * (b : ZMod p) * b) * inv := by ring
      _ = 1 := hcast
  have hD : (4 * (a : ZMod p) ^ 3 + 27 * (b : ZMod p) ^ 2) ≠ 0 := by
    intro hz
    have hzero : (0 : ZMod p) = 1 := by simpa only [hz, zero_mul] using hfactor
    exact zero_ne_one hzero
  have h16 : (16 : ZMod p) ≠ 0 := by
    intro hz
    have hdiv : p ∣ 16 := (ZMod.natCast_eq_zero_iff 16 p).mp hz
    have hpow : p ∣ 2 ^ 4 := by simpa using hdiv
    have h2 : p ∣ 2 := prime.dvd_of_dvd_pow hpow
    have : p ≤ 2 := Nat.le_of_dvd (by omega) h2
    omega
  apply (WeierstrassCurve.isElliptic_iff (shortCurve p a b)).2
  rw [WeierstrassCurve.Δ_of_isShortNF]
  dsimp [shortCurve]
  have hne : (-16 * (4 * (a : ZMod p) ^ 3 + 27 * (b : ZMod p) ^ 2)) ≠ 0 :=
    mul_ne_zero (neg_ne_zero.mpr h16) hD
  exact isUnit_iff_ne_zero.mpr hne

/-- A raw point represents an actual nonsingular affine point after reducing
its coordinates into a prime field. -/
def Point.Rep (p a b : ℕ) (raw : Point)
    (P : (shortCurve p a b).toAffine.Point) : Prop :=
  match raw with
  | .infinity => P = 0
  | .affine x y =>
      ∃ h : (shortCurve p a b).toAffine.Nonsingular (x : ZMod p) (y : ZMod p),
        P = .some _ _ h

/-- The checked starting point represents a nonidentity group element over
every prime divisor of the candidate. -/
theorem startingPoint_rep {p n a b x y inv : ℕ} (prime : p.Prime)
    (hp3 : 3 < p) (hp : p ∣ n)
    (hdisc : ((4 * a * a * a + 27 * b * b) * inv) % n = 1)
    (hcurve : onCurve n a b x y = true) :
    ∃ P : (shortCurve p a b).toAffine.Point,
      (Point.affine x y).Rep p a b P ∧ P ≠ 0 := by
  letI : Fact p.Prime := ⟨prime⟩
  letI : (shortCurve p a b).toAffine.IsElliptic :=
    shortCurve_elliptic prime hp3 hp hdisc
  have heq := onCurve_reduced hp hcurve
  have hnon : (shortCurve p a b).toAffine.Nonsingular (x : ZMod p) (y : ZMod p) :=
    (WeierstrassCurve.Affine.equation_iff_nonsingular).mp heq
  refine ⟨.some _ _ hnon, ⟨hnon, rfl⟩, ?_⟩
  exact WeierstrassCurve.Affine.Point.some_ne_zero hnon

/-- The witness quotient in the distinct-abscissa branch is Mathlib's
secant slope. -/
theorem secant_slope {p n a b x₁ y₁ x₂ y₂ : ℕ} [Fact p.Prime]
    (hp : p ∣ n) (hn : 0 < n) (hne : (x₁ : ZMod p) ≠ x₂) :
    (shortCurve p a b).toAffine.slope x₁ x₂ y₁ y₂ =
      ((modSub n y₂ y₁ : ℕ) : ZMod p) /
        ((modSub n x₂ x₁ : ℕ) : ZMod p) := by
  rw [WeierstrassCurve.Affine.slope, if_neg hne,
    cast_modSub hp hn, cast_modSub hp hn]
  have hy : (y₁ : ZMod p) - y₂ = -((y₂ : ZMod p) - y₁) := by ring
  have hx : (x₁ : ZMod p) - x₂ = -((x₂ : ZMod p) - x₁) := by ring
  rw [hy, hx]
  simp only [div_neg, neg_div, neg_neg]

/-- The witness quotient in the equal-point branch is Mathlib's tangent
slope. The inverse witness excludes a vertical tangent in every field. -/
theorem tangent_slope {p n a b x y u : ℕ} [Fact p.Prime]
    (hp : p ∣ n)
    (hu : (2 * y % n) * u % n = 1) :
    (shortCurve p a b).toAffine.slope x x y y =
      (((3 * x * x + a) % n : ℕ) : ZMod p) /
        (((2 * y) % n : ℕ) : ZMod p) := by
  have hdu := congrArg (fun t : ℕ => (t : ZMod p)) hu
  simp only [cast_mod hp, Nat.cast_mul, Nat.cast_one] at hdu
  have h2y : (2 : ZMod p) * y ≠ 0 := by
    intro hz
    simp [hz] at hdu
  have hne : (y : ZMod p) ≠ (shortCurve p a b).toAffine.negY x y := by
    intro hy
    simp only [WeierstrassCurve.Affine.negY, shortCurve, zero_mul,
      sub_zero] at hy
    apply h2y
    have hsum : (y : ZMod p) + y = 0 := by
      nth_rw 1 [hy]
      exact neg_add_cancel _
    simpa only [two_mul] using hsum
  rw [WeierstrassCurve.Affine.slope, if_pos rfl, if_neg hne,
    cast_mod hp, cast_mod hp]
  simp only [WeierstrassCurve.Affine.negY, shortCurve, zero_mul,
    sub_zero, Nat.cast_add, Nat.cast_mul]
  congr 1 <;> ring

/-- If raw coordinates equal Mathlib's affine addition formulas, they
represent the actual group sum. -/
theorem formula_rep {p a b x₁ y₁ x₂ y₂ X Y : ℕ} [Fact p.Prime]
    (h₁ : (shortCurve p a b).toAffine.Nonsingular (x₁ : ZMod p) (y₁ : ZMod p))
    (h₂ : (shortCurve p a b).toAffine.Nonsingular (x₂ : ZMod p) (y₂ : ZMod p))
    (hxy : ¬((x₁ : ZMod p) = x₂ ∧
      (y₁ : ZMod p) = (shortCurve p a b).toAffine.negY x₂ y₂))
    (hx : (X : ZMod p) = (shortCurve p a b).toAffine.addX x₁ x₂
      ((shortCurve p a b).toAffine.slope x₁ x₂ y₁ y₂))
    (hy : (Y : ZMod p) = (shortCurve p a b).toAffine.addY x₁ x₂ y₁
      ((shortCurve p a b).toAffine.slope x₁ x₂ y₁ y₂)) :
    (Point.affine X Y).Rep p a b
      (.some _ _ h₁ + .some _ _ h₂) := by
  have hsum := (shortCurve p a b).toAffine.nonsingular_add h₁ h₂ hxy
  have hXY : (shortCurve p a b).toAffine.Nonsingular (X : ZMod p) (Y : ZMod p) := by
    rw [hx, hy]
    exact hsum
  refine ⟨hXY, ?_⟩
  rw [WeierstrassCurve.Affine.Point.add_some hxy]
  simp only [← hx, ← hy]

/-- A checked secant branch is the actual affine group sum in every prime
residue field. -/
theorem secant_rep {p n a b x₁ y₁ x₂ y₂ : ℕ} [Fact p.Prime]
    {ws rest : List ℕ} {R : Point} (hp : p ∣ n) (hn : 0 < n)
    (h₁ : (shortCurve p a b).toAffine.Nonsingular (x₁ : ZMod p) (y₁ : ZMod p))
    (h₂ : (shortCurve p a b).toAffine.Nonsingular (x₂ : ZMod p) (y₂ : ZMod p))
    (h : addWithInverse n x₁ y₁ x₂ (modSub n x₂ x₁)
      (modSub n y₂ y₁) ws = some (R, rest)) :
    R.Rep p a b (.some _ _ h₁ + .some _ _ h₂) := by
  obtain ⟨u, _, _, hdu, _⟩ := addWithInverse_spec h
  have hduF := congrArg (fun t : ℕ => (t : ZMod p)) hdu
  simp only [cast_mod hp, Nat.cast_mul, Nat.cast_one,
    cast_modSub hp hn] at hduF
  have hneq : (x₁ : ZMod p) ≠ x₂ := by
    intro heq
    have hz : (x₂ : ZMod p) - x₁ = 0 := sub_eq_zero.mpr heq.symm
    rw [hz] at hduF
    simp at hduF
  obtain ⟨X, Y, rfl, hx, hy⟩ := addWithInverse_reduced hp hn h
  have hslope := secant_slope (a := a) (b := b)
    (x₁ := x₁) (y₁ := y₁) (x₂ := x₂) (y₂ := y₂) hp hn hneq
  have hxF : (X : ZMod p) = (shortCurve p a b).toAffine.addX x₁ x₂
      ((shortCurve p a b).toAffine.slope x₁ x₂ y₁ y₂) := by
    rw [hslope]
    simpa only [WeierstrassCurve.Affine.addX, shortCurve,
      zero_mul, add_zero, zero_sub, sub_zero] using hx
  have hyF : (Y : ZMod p) = (shortCurve p a b).toAffine.addY x₁ x₂ y₁
      ((shortCurve p a b).toAffine.slope x₁ x₂ y₁ y₂) := by
    rw [hslope]
    simp only [WeierstrassCurve.Affine.addY,
      WeierstrassCurve.Affine.negAddY, WeierstrassCurve.Affine.negY]
    have hxF' := hxF
    rw [hslope] at hxF'
    rw [← hxF']
    dsimp [shortCurve]
    simp only [zero_mul, sub_zero]
    ring_nf at hy ⊢
    exact hy
  exact formula_rep h₁ h₂ (fun hxy => hneq hxy.1) hxF hyF

/-- A checked tangent branch is the actual affine group sum in every prime
residue field. -/
theorem tangent_rep {p n a b x y : ℕ} [Fact p.Prime]
    {ws rest : List ℕ} {R : Point} (hp : p ∣ n) (hn : 0 < n)
    (hpoint : (shortCurve p a b).toAffine.Nonsingular (x : ZMod p) (y : ZMod p))
    (h : addWithInverse n x y x (2 * y % n)
      ((3 * x * x + a) % n) ws = some (R, rest)) :
    R.Rep p a b (.some _ _ hpoint + .some _ _ hpoint) := by
  obtain ⟨u, _, _, hdu, _⟩ := addWithInverse_spec h
  have hduF := congrArg (fun t : ℕ => (t : ZMod p)) hdu
  simp only [cast_mod hp, Nat.cast_mul, Nat.cast_one] at hduF
  have hne : (y : ZMod p) ≠ (shortCurve p a b).toAffine.negY x y := by
    intro heq
    simp only [WeierstrassCurve.Affine.negY, shortCurve, zero_mul,
      sub_zero] at heq
    have hz : (2 : ZMod p) * y = 0 := by
      have hsum : (y : ZMod p) + y = 0 := by
        nth_rw 1 [heq]
        exact neg_add_cancel _
      simpa only [two_mul] using hsum
    norm_num only [Nat.cast_ofNat] at hduF
    rw [hz] at hduF
    simp at hduF
  obtain ⟨X, Y, rfl, hx, hy⟩ := addWithInverse_reduced hp hn h
  have hslope := tangent_slope (a := a) (b := b) (x := x) (y := y) hp hdu
  have hxF : (X : ZMod p) = (shortCurve p a b).toAffine.addX x x
      ((shortCurve p a b).toAffine.slope x x y y) := by
    rw [hslope]
    simpa only [WeierstrassCurve.Affine.addX, shortCurve,
      zero_mul, add_zero, zero_sub, sub_zero] using hx
  have hyF : (Y : ZMod p) = (shortCurve p a b).toAffine.addY x x y
      ((shortCurve p a b).toAffine.slope x x y y) := by
    rw [hslope]
    simp only [WeierstrassCurve.Affine.addY,
      WeierstrassCurve.Affine.negAddY, WeierstrassCurve.Affine.negY]
    have hxF' := hxF
    rw [hslope] at hxF'
    rw [← hxF']
    dsimp [shortCurve]
    simp only [zero_mul, sub_zero]
    ring_nf at hy ⊢
    exact hy
  exact formula_rep hpoint hpoint (fun hxy => hne hxy.2) hxF hyF

/-- Every accepted raw addition agrees with Mathlib's group law after
reduction to a prime divisor. -/
theorem add_rep {p n a b : ℕ} [Fact p.Prime] (hp : p ∣ n) (hn : 0 < n)
    {P Q R : Point} {U V : (shortCurve p a b).toAffine.Point}
    {ws rest : List ℕ} (hP : P.Rep p a b U) (hQ : Q.Rep p a b V)
    (h : add? n a P Q ws = some (R, rest)) :
    R.Rep p a b (U + V) := by
  cases P with
  | infinity =>
    simp only [Point.Rep] at hP
    simp only [add?] at h
    cases h
    simpa [hP] using hQ
  | affine x₁ y₁ =>
    cases Q with
    | infinity =>
      simp only [Point.Rep] at hQ
      simp only [add?] at h
      cases h
      simpa [hQ] using hP
    | affine x₂ y₂ =>
      obtain ⟨h₁, rfl⟩ := hP
      obtain ⟨h₂, rfl⟩ := hQ
      by_cases hx : x₁ = x₂
      · subst x₂
        by_cases hzero : (y₁ + y₂) % n = 0
        · have hfield := congrArg (fun t : ℕ => (t : ZMod p)) hzero
          simp only [cast_mod hp, Nat.cast_add, Nat.cast_zero] at hfield
          have hy : (y₁ : ZMod p) =
              (shortCurve p a b).toAffine.negY x₁ y₂ := by
            simp only [WeierstrassCurve.Affine.negY, shortCurve,
              zero_mul, sub_zero]
            exact eq_neg_of_add_eq_zero_left hfield
          have hgroup := WeierstrassCurve.Affine.Point.add_of_Y_eq
            (h₁ := h₁) (h₂ := h₂) rfl hy
          simp [add?, hzero] at h
          rcases h with ⟨rfl, rfl⟩
          simp [Point.Rep, hgroup]
        · by_cases hy : y₁ = y₂
          · subst y₂
            have h' : addWithInverse n x₁ y₁ x₁ (2 * y₁ % n)
                ((3 * x₁ * x₁ + a) % n) ws = some (R, rest) := by
              simpa [add?, hzero] using h
            exact tangent_rep hp hn h₁ h'
          · simp [add?, hzero, hy] at h
      · have h' : addWithInverse n x₁ y₁ x₂ (modSub n x₂ x₁)
            (modSub n y₂ y₁) ws = some (R, rest) := by
          simpa [add?, hx] using h
        exact secant_rep hp hn h₁ h₂ h'


/-- A nonzero point annihilated by a prime has that order, which divides the
cardinality of its finite group. -/
theorem prime_order_dvd_card {G : Type*} [AddGroup G] [Fintype G]
    {q : ℕ} (hq : q.Prime) {Q : G} (hne : Q ≠ 0) (hzero : q • Q = 0) :
    q ∣ Fintype.card G := by
  letI : Fact q.Prime := ⟨hq⟩
  have hord : addOrderOf Q = q := addOrderOf_eq_prime hzero hne
  rw [← hord]
  exact addOrderOf_dvd_card

/-- A prime annihilating a nonzero point is at most the finite group order. -/
theorem prime_order_le_card {G : Type*} [AddGroup G] [Fintype G]
    {q : ℕ} (hq : q.Prime) {Q : G} (hne : Q ≠ 0) (hzero : q • Q = 0) :
    q ≤ Fintype.card G := by
  exact Nat.le_of_dvd Fintype.card_pos (prime_order_dvd_card hq hne hzero)


/-- The structurally recursive raw replay computes the canonical binary
prefix of the scalar in the actual elliptic-curve group. -/
theorem replayBits_rep {p n a b q : ℕ} [Fact p.Prime] (hp : p ∣ n) (hn : 0 < n)
    (Q : Point) (V : (shortCurve p a b).toAffine.Point)
    (hQ : Q.Rep p a b V) :
    ∀ (k : ℕ) {R S : Point} {ws rest : List ℕ}
      (U : (shortCurve p a b).toAffine.Point),
      R.Rep p a b U → replayBits n a b q Q k R ws = some (S, rest) →
      S.Rep p a b ((2 ^ k) • U + (q % 2 ^ k) • V)
  | 0, R, S, ws, rest, U, hR, h => by
      simp only [replayBits, Option.some.injEq, Prod.mk.injEq] at h
      rcases h with ⟨rfl, rfl⟩
      simpa [Nat.mod_one] using hR
  | k + 1, R, S, ws, rest, U, hR, h => by
      cases hD : checkedAdd? n a b R R ws with
      | none => simp [replayBits, hD] at h
      | some pair =>
        rcases pair with ⟨D, ws₁⟩
        have hDrep := add_rep hp hn hR hR (checkedAdd_facts hD).1
        cases hbit : q.testBit k with
        | false =>
          have hrec : replayBits n a b q Q k D ws₁ = some (S, rest) := by
            simpa [replayBits, hD, hbit] using h
          have hrecRep := replayBits_rep hp hn Q V hQ k (U + U) hDrep hrec
          have hscalar : (2 ^ k) • (U + U) + (q % 2 ^ k) • V =
              (2 ^ (k + 1)) • U + (q % 2 ^ (k + 1)) • V := by
            rw [bit_mod_succ]
            simp [hbit, pow_succ, mul_nsmul, nsmul_add, two_nsmul]
          rw [← hscalar]
          exact hrecRep
        | true =>
          cases hT : checkedAdd? n a b D Q ws₁ with
          | none => simp [replayBits, hD, hbit, hT] at h
          | some pair =>
            rcases pair with ⟨T, ws₂⟩
            have hrec : replayBits n a b q Q k T ws₂ = some (S, rest) := by
              simpa [replayBits, hD, hbit, hT] using h
            have hTrep := add_rep hp hn hDrep hQ (checkedAdd_facts hT).1
            have hrecRep := replayBits_rep hp hn Q V hQ k
              ((U + U) + V) hTrep hrec
            have hscalar : (2 ^ k) • ((U + U) + V) + (q % 2 ^ k) • V =
                (2 ^ (k + 1)) • U + (q % 2 ^ (k + 1)) • V := by
              rw [bit_mod_succ]
              simp [hbit, pow_succ, mul_nsmul, nsmul_add, add_nsmul, two_nsmul]
              abel
            rw [← hscalar]
            exact hrecRep

/-- If the complete replay returns infinity, its field point is annihilated
by the child subject. -/
theorem replay_zero {p n a b q : ℕ} [Fact p.Prime] (hp : p ∣ n) (hn : 0 < n)
    (Q : Point) (V : (shortCurve p a b).toAffine.Point)
    (hQ : Q.Rep p a b V) {ws rest : List ℕ}
    (h : replay n a b q Q ws = some (.infinity, rest)) : q • V = 0 := by
  have hrep := replayBits_rep hp hn Q V hQ (bitLength q)
    (R := .infinity) (S := .infinity) (ws := ws) (rest := rest)
    0 (by rfl) h
  change (2 ^ bitLength q) • (0 : (shortCurve p a b).toAffine.Point) +
    (q % 2 ^ bitLength q) • V = 0 at hrep
  simpa [Nat.mod_eq_of_lt (lt_two_pow_bitLength q)] using hrep


end Hex.ECPP

namespace Hex.ECPP.Hints
-- Fractions modulo n provide addition and multiplication without modular inverses.
structure Frac where
  num : Nat
  den : Nat

def Frac.lit (k : Nat) : Frac := ⟨k,1⟩
def Frac.plus (n : Nat) (a b : Frac) : Frac :=
  ⟨(a.num*b.den+b.num*a.den)%n, a.den*b.den%n⟩
def Frac.minus (n : Nat) (a b : Frac) : Frac :=
  ⟨modSub n (a.num*b.den) (b.num*a.den), a.den*b.den%n⟩
def Frac.times (n : Nat) (a b : Frac) : Frac :=
  ⟨a.num*b.num%n, a.den*b.den%n⟩
def Frac.recip (a : Frac) : Frac := ⟨a.den,a.num⟩

abbrev FPoint := Option (Frac × Frac)

-- Each division records its denominator and preceding product for one batch inversion.
structure Trail where
  prod : Nat
  steps : List (Nat × Nat)

def Trail.record (n : Nat) (t : Trail) (d : Frac) : Trail :=
  ⟨t.prod*d.num%n,(t.prod*d.den%n,d.num)::t.steps⟩

def add (n a : Nat) (left right : FPoint) (t : Trail) : FPoint × Trail :=
  match left,right with
  | none,Q => (Q,t)
  | P,none => (P,t)
  | some (x,y), some (u,v) =>
    let dx := u.minus n x
    if dx.num == 0 && (y.plus n v).num == 0 then (none,t)
    else
      let d := if dx.num == 0 then (Frac.lit 2).times n y else dx
      let top := if dx.num == 0 then
        (((Frac.lit 3).times n x).times n x).plus n (Frac.lit a)
        else v.minus n y
      let s := top.times n d.recip
      let X := ((s.times n s).minus n x).minus n u
      let Y := (s.times n (x.minus n X)).minus n y
      (some (X,Y), t.record n d)

def loop (n a q : Nat) (Q : FPoint) : Nat → FPoint → Trail → Trail
  | 0,_,t => t
  | k+1,R,t =>
    let (D,t) := add n a R R t
    let (S,t) := if q.testBit k then add n a D Q t else (D,t)
    loop n a q Q k S t

def denominators (n a q x y : Nat) : Trail :=
  loop n a q (some (.lit x,.lit y)) (bitLength q) none ⟨1,[]⟩

def recover (n inv : Nat) (steps : List (Nat × Nat)) : List Nat :=
  (steps.foldl (fun (acc : Nat × List Nat) (pair : Nat × Nat) =>
    ((acc.1 * pair.2)%n, ((acc.1 * pair.1)%n)::acc.2)) (inv,[])).2

def batch (n a q x y inv : Nat) : List Nat :=
  recover n inv (denominators n a q x y).steps

end Hex.ECPP.Hints
namespace Hex.ECPP

private def pointCode (p a b : ℕ) [Fact p.Prime] :
    (shortCurve p a b).toAffine.Point → Option (ZMod p × Bool)
  | .zero => none
  | .some x y _ => some (x, decide (y.val ≤ (-y).val))

private theorem pointCode_inj (p a b : ℕ) [Fact p.Prime] :
    Function.Injective (pointCode p a b) := by
  rintro ( _ | ⟨x,y,hy⟩) ( _ | ⟨X,Y,hY⟩) h
  · rfl
  · contradiction
  · contradiction
  · have hh : x = X ∧ (y.val ≤ (-y).val ↔ Y.val ≤ (-Y).val) := by
      simpa [pointCode] using h
    obtain ⟨rfl, hh⟩ := hh
    have ey := (WeierstrassCurve.Affine.equation_iff ..).mp hy.1
    have eY := (WeierstrassCurve.Affine.equation_iff ..).mp hY.1
    simp [shortCurve] at ey eY
    have e : y^2 = Y^2 := by rw [ey,eY]
    obtain h | h := sq_eq_sq_iff_eq_or_eq_neg.mp e
    · subst Y; rfl
    · have vv : y.val = Y.val := by
        have hh' := hh
        rw [h,neg_neg] at hh'
        rw [h]
        omega
      have he := ZMod.val_injective p vv
      subst Y; rfl

theorem elementary_prime_step {n a b x y dinv q : ℕ} (witnesses : List Nat)
    (hq : q.Prime) (h3 : 3 < n) (hmod : n % 6 = 1 ∨ n % 6 = 5)
    (hc : onCurve n a b x y = true)
    (hd : ((4*a*a*a + 27*b*b) * dinv) % n = 1)
    (hs : 2 * n.sqrt + 1 < q)
    (hr : replayDone n a b q (.affine x y) witnesses = true) : n.Prime := by
  by_contra hnp
  let p := n.minFac
  have prime : p.Prime := Nat.minFac_prime (by omega : n ≠ 1)
  have dvd : p ∣ n := Nat.minFac_dvd n
  have small : p ≤ n.sqrt := (Nat.le_sqrt).mpr (by
    simpa only [pow_two] using Nat.minFac_sq_le_self (by omega : 0 < n) hnp)
  letI : Fact p.Prime := ⟨prime⟩
  have hp3 : 3 < p := prime_divisor_gt_three prime dvd hmod
  letI : (shortCurve p a b).toAffine.IsElliptic := shortCurve_elliptic prime hp3 dvd hd
  obtain ⟨P, hP, hP0⟩ := startingPoint_rep prime hp3 dvd hd hc
  have hz : q • P = 0 := replay_zero dvd (by omega) _ P hP (replayDone_eq_true_iff.mp hr)
  classical
  letI := Fintype.ofInjective (pointCode p a b) (pointCode_inj p a b)
  have ho := prime_order_le_card hq hP0 hz
  have hb := Fintype.card_le_of_injective (pointCode p a b) (pointCode_inj p a b)
  simp only [Fintype.card_option, Fintype.card_prod, ZMod.card, Fintype.card_bool] at hb
  omega

end Hex.ECPP

namespace Pratt

/-- Modular exponentiation by repeated squaring, with fuel; the fuel-free fallback is exact. -/
def pmf : ℕ → ℕ → ℕ → ℕ → ℕ
  | 0, a, e, m => a ^ e % m
  | f + 1, a, e, m =>
    if e = 0 then 1 % m
    else if e % 2 = 0 then pmf f (a * a % m) (e / 2) m
    else a * pmf f (a * a % m) (e / 2) m % m

theorem pmf_eq (f a e m : ℕ) : pmf f a e m = a ^ e % m := by
  induction f generalizing a e with
  | zero => rfl
  | succ f ih =>
    simp only [pmf]
    split_ifs with h0 h2
    · subst h0; simp
    · rw [ih, ← Nat.pow_mod, ← pow_two, ← pow_mul]
      congr 2; omega
    · rw [ih, Nat.mul_mod, Nat.mod_mod, ← Nat.pow_mod, ← Nat.mul_mod, ← pow_two, ← pow_mul,
        ← pow_succ']
      congr 2; omega

/-- The computable part of a Lucas (Pratt) certificate. -/
def chk (p a : ℕ) (L : List (ℕ × ℕ)) : Bool :=
  (L.map (fun qk => qk.1 ^ qk.2)).prod == p - 1 && pmf (p.log2+1) a (p - 1) p == 1 &&
    L.all (fun qk => pmf (p.log2+1) a ((p - 1) / qk.1) p != 1)

theorem pratt (p a : ℕ) (L : List (ℕ × ℕ)) (hc : chk p a L = true) (hp : 1 < p)
    (hL : ∀ qk ∈ L, qk.1.Prime) : p.Prime := by
  simp only [chk, Bool.and_eq_true, beq_iff_eq, List.all_eq_true, bne_iff_ne, ne_eq,
    pmf_eq] at hc
  obtain ⟨⟨hprod, hpow⟩, hall⟩ := hc
  have h1 : (1 : ℕ) % p = 1 := Nat.mod_eq_of_lt hp
  apply lucas_primality p (a : ZMod p)
  · rw [← Nat.cast_pow, ← ZMod.natCast_mod, hpow, Nat.cast_one]
  · intro q hq hdvd heq
    rw [← hprod] at hdvd
    obtain ⟨r, hr, hqr⟩ := (Prime.dvd_prod_iff hq.prime).mp hdvd
    obtain ⟨qk, hqk, rfl⟩ := List.mem_map.mp hr
    have hq' : q = qk.1 := (Nat.prime_dvd_prime_iff_eq hq (hL qk hqk)).mp (hq.dvd_of_dvd_pow hqr)
    subst hq'
    apply hall qk hqk
    have h2 := (ZMod.natCast_eq_natCast_iff' (a ^ ((p - 1) / qk.1)) 1 p).mp
      (by rw [Nat.cast_pow, Nat.cast_one]; exact heq)
    rw [h1] at h2
    exact h2

end Pratt

namespace Prefix449

private structure Jac where
  x : Nat
  y : Nat
  z : Nat

private def jsub (n a b : Nat) : Nat := if b ≤ a then a-b else a+n-b

private def jdouble (n a : Nat) (P : Jac) (h : Hex.ECPP.Hints.Trail) : Jac × Hex.ECPP.Hints.Trail :=
  if P.z = 0 ∨ P.y = 0 then (⟨0,1,0⟩,h) else
  let z2 := P.z*P.z%n
  let z3 := z2*P.z%n
  let A := P.x*P.x%n
  let B := P.y*P.y%n
  let C := B*B%n
  let D := 4*P.x*B%n
  let E := (3*A+a*z2*z2)%n
  let X := jsub n (E*E%n) (2*D%n)
  let Y := jsub n (E*jsub n D X%n) (8*C%n)
  let Z := 2*P.y*P.z%n
  (⟨X,Y,Z⟩,h.record n ⟨2*P.y%n,z3⟩)

private def jmixed (n a x y : Nat) (P : Jac) (h : Hex.ECPP.Hints.Trail) : Jac × Hex.ECPP.Hints.Trail :=
  if P.z = 0 then (⟨x,y,1⟩,h) else
  let z2 := P.z*P.z%n
  let z3 := z2*P.z%n
  let U := x*z2%n
  let S := y*z3%n
  let dx := jsub n U P.x
  if dx = 0 then
    if (P.y+S)%n=0 then (⟨0,1,0⟩,h) else jdouble n a P h
  else
    let dy := jsub n S P.y
    let dx2 := dx*dx%n
    let dx3 := dx2*dx%n
    let V := P.x*dx2%n
    let X := jsub n (jsub n (dy*dy%n) dx3) (2*V%n)
    let Y := jsub n (dy*jsub n V X%n) (P.y*dx3%n)
    (⟨X,Y,P.z*dx%n⟩,h.record n ⟨dx,z2⟩)

private def jloop (n a q x y : Nat) : Nat → Jac → Hex.ECPP.Hints.Trail → Hex.ECPP.Hints.Trail
  | 0,_,t => t
  | k+1,P,h =>
    let (D,h) := jdouble n a P h
    let (S,h) := if q.testBit k then jmixed n a x y D h else (D,h)
    jloop n a q x y k S h

private def jhints (n a q x y hint : Nat) : List Nat :=
  let h := jloop n a q x y (q.log2+1) ⟨0,1,0⟩ ⟨1,[]⟩
  Hex.ECPP.Hints.recover n hint h.steps

private def ecCheck (n a x y q hint : Nat) : Bool :=
  let b := Hex.ECPP.modSub n (y*y) (x*x*x+a*x)
  let D := 4*a*a*a+27*b*b
  decide (3 < n ∧ (n%6=1 ∨ n%6=5) ∧ D.Coprime n ∧ 2*n.sqrt+1<q) &&
    Hex.ECPP.onCurve n a b x y &&
    Hex.ECPP.replayDone n a b q (.affine x y) (jhints n a q x y hint)

private lemma ec_sound {n a x y q hint : Nat} (hq : q.Prime) (h : ecCheck n a x y q hint = true) : n.Prime := by
  simp only [ecCheck, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨u,_,hu⟩ := Nat.exists_mul_mod_eq_one_of_coprime h.1.1.2.2.1 (by have := h.1.1.1; omega)
  exact Hex.ECPP.elementary_prime_step _ hq h.1.1.1 h.1.1.2.1 h.1.2 hu h.1.1.2.2.2 h.2


set_option maxRecDepth 16000 in
private theorem terminal : Nat.Prime 0x37a3416f1ec0f2d := by
  apply Pratt.pratt _ 10 [(2,2), (3,2), (5,1), (131,1), (1187,1), (12049,1), (742991,1)] (by decide +kernel) (by decide)
  intro v hv
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num

set_option maxRecDepth 28000 in
private theorem step0 : Nat.Prime 0x2f0667d27d8761ae0a3fd5 :=
  ec_sound (a := 0x0) (x := 0x2d6162c23e8aa4357f8d90)
    (y := 0x2aeab0604a1021bd084f4b) (hint := 0x70a4c31732e02829c43c2)
    terminal (by decide +kernel)

set_option maxRecDepth 28000 in
private theorem step1 : Nat.Prime 0x5aa5a5c409395369bcba2bd39e496ccd105 :=
  ec_sound (a := 0x1) (x := 0x1356f52fc16a8b3b60823b9ec140c51da69)
    (y := 0x41f19907ae9b4fcce7539b0523274c97c72) (hint := 0x19cc337cdcc016ecfa9a629a00cf0b63f1a)
    step0 (by decide +kernel)

set_option maxRecDepth 28000 in
private theorem step2 : Nat.Prime 0x10ccda356c312e86c46a73d032a32f237c326dc84b :=
  ec_sound (a := 0x10ccda356c312e86c46a73d032a32f237b684dc84b) (x := 0x8af8a4c20b5dcd7b7c4d61089c062b2a23823cef9)
    (y := 0x7ce3bb86141cf0a3eebea0c6781d1c651592df0b4) (hint := 0xf535fedf8934dfa34f827c2205dd62bbe175628b6)
    step1 (by decide +kernel)

set_option maxRecDepth 28000 in
private theorem step3 : Nat.Prime 0x1a3b54b25c5def39fa4efc691e0c73574a2097788005648f610050b :=
  ec_sound (a := 0x1a3b54b25c5def39fa4efc691e0c73574a2097788005648ed17250b) (x := 0x126f53121333e6e9505d5ab059cf451a0587149367649b84697f179)
    (y := 0x2af25b0c6c0388954a32b15111964762c967e2a6e1db489bfc32d5) (hint := 0x140e501a62628f0fbe760202be1577a6211bb72b3fcf92fe3ff5f62)
    step2 (by decide +kernel)

set_option maxRecDepth 28000 in
private theorem step4 : Nat.Prime 0x47e7bfacf1d3876bbe8dfead6e34abea6515894f3df0989f6b2f29350759c7 :=
  ec_sound (a := 0x0) (x := 0x1605233d7953cf064d7ab49a09746f987a48ae78c204872e965c0c9c4acd6e)
    (y := 0x17ac82f586f164e89800a0c3e75f12caefde6ecd823b7a8708d78e060953ef) (hint := 0x2bf585c9297db1b6e8019aac964e487c1cd964c74c521061061dfc89309a37)
    step3 (by decide +kernel)

set_option maxRecDepth 28000 in
private theorem step5 : Nat.Prime 0x1eb932be5b25047fa7501ddbcc67fe06adc2c8bc007cd9fe02f640b772123b31daa9fe5 :=
  ec_sound (a := 0x0) (x := 0xf6a8297653e9913d610664c659ca1681292766d7005d58c905df95467f12fe510a867e)
    (y := 0x10c4e0f87ba250edb677c34606f707b311531449894d50d2ef61b48e85a9293ceb4e349) (hint := 0x19232d9473f03f40cb89161af5d6860fdde67a5563a75fae97b7df7ba7a6be59aa01ff8)
    step4 (by decide +kernel)

set_option maxRecDepth 28000 in
private theorem step6 : Nat.Prime 0x7ae4caf96c9411fe9d40776f319ff81ab707de3fc8cdcc7128ddbdf8f3c6209d977a0db :=
  ec_sound (a := 0x7ae4caf96c9411fe9d40776f319ff81ab707de3fc8cdcc7128ddbdf8f3c62090f57a0db) (x := 0x4f8ddd2b382b45080a9a5b7903a3fd68ea52fc7b54a635ec12e27c248ad4e5b9446d81c)
    (y := 0x3eaa8aea09b249d2bccc1343f24f0ca5bca607d54c20189353f4a155d0d90d1fa3d3cd0) (hint := 0x24a6963192996cbbe5f63c39bfafbc114a4a7a26173bcb12d21d1c285798b05e429e488)
    step5 (by decide +kernel)

set_option maxRecDepth 28000 in
private theorem step7 : Nat.Prime 0x40b1dddaba2225f566e6970e396c7ee2f7f9376986a9ffb68ad63c9d3398bef98872c4af8e8e17 :=
  ec_sound (a := 0xb64611e6a44f6f5319e10bde7edf6e753a8e315c920c3c2c3794db0c4eefe9e827c858b06c92a) (x := 0x1073f9a8d62fef7e46719fa50e2b9970b5831d560a7cb448ffb421b0719215724f655cd3bcffb0)
    (y := 0x3aeb53db8775debade9b082a4bd414ae6ae53397cd0b85190f544d9612af77f7a0888af6dae9c) (hint := 0x639b66c506eb94f8b595a2ed8a1d503c554fd530bb00953991563f386136fd34ae0ca1c704068)
    step6 (by decide +kernel)

set_option maxRecDepth 28000 in
private theorem step8 : Nat.Prime 0x1883650fe086f061fbfd5f3c63c21c13fff56dfe62fb524f4994198cdbf987c019b79f8b098b017d :=
  ec_sound (a := 0x0) (x := 0x5dc95f75e67ac0f1d315e28a8adec395e5899f92b63c27827070140e8a94ab0a804fd32630a84a8)
    (y := 0x185cc363411cfe769eb8274044c37cdcc3c9e4343edfa6779deb3a532856c0a8757725d9758a9624) (hint := 0xc6e11378c03e3cda8dec93b8b3e483a8cdba56640d91e43eb6279fd46973863b339ebfa2f48c5db)
    step7 (by decide +kernel)

set_option maxRecDepth 28000 in
private theorem step9 : Nat.Prime 0x10b4082d018df26bc4247594b6399401e0b8cc2306927ea23a989db2c5b1ed012826964eb96d6d11e9f :=
  ec_sound (a := 0x73d18ff61c3f77cf34e281d324457df3453d86c07284ede16819dc5d24b93eedc4a3e009d30ac1a723) (x := 0x50c8d57d8fd599fd49dc76e7dbc8bec8e7d488d6f0425c04f853c5da16c4fd2c179fdb5b13fcadb905)
    (y := 0x9b4de5718fc4f414ce326e2124dde01f6c9d7de21bedd3ae3c356968b03479ca070bfd30bcb6aba34b) (hint := 0xe599d2fc0c5e7c6b4110ece5b8f536dad10e23105b91e1719ae228f54b8e1ff64ccb890770b7d09835)
    step8 (by decide +kernel)

set_option maxRecDepth 28000 in
private theorem step10 : Nat.Prime 0xeae3b2f8e5dc210b7640b57b4289b15a6826b6ac8e08c4e47128103869b9694fdd0a4c3c1326266fa37d :=
  ec_sound (a := 0x0) (x := 0xe20fe19223c830d9e7e5dd6f8e1db8b743e95ebdbd866ca987799885fcd9fe52e20d18a196a79db2c9a5)
    (y := 0x4051f6a2388a4e1560a953e4e24aa3be4a114df6ae0b35b49c708dfc051ebdc6a4bf26d7da4185bbb7c3) (hint := 0x549c818f69efbf1afb8d0205297525c1694df88adae4818c2cbf4084c9de95cb2353c631a94e0a2f3291)
    step9 (by decide +kernel)

set_option maxRecDepth 28000 in
private theorem step11 : Nat.Prime 0x42c29196f601eaf938db0143fcd1d6198704ef8a0e1edd147755802a99e67b7b83640b783877bee202d6aa95b6653 :=
  ec_sound (a := 0x42c29196f601eaf938db0143fcd1d6198704ef8a0e1edd147755802a99e67b7b83640b783877bee202d6aa64702b0) (x := 0x5ed26b24ad8e46129be64a87d116af4b343a46e9ac772ce6c6c5162a3133d12f0e1770f8f14f219d28a0cf47a25b)
    (y := 0x35fa6207f0ba26c73835757239b8bb267d1dc9e807f535ba7938f5673d8c5f6b018517261527e33492e6397b19a5e) (hint := 0x177442f2f101db238f38e5818939875e96c8c3989a140b1812d9d9106248eb159f32462f7f58d68295a4724c9fc23)
    step10 (by decide +kernel)

set_option maxRecDepth 28000 in
private theorem step12 : Nat.Prime 0x20c5a672b6e2a8466fbc01cc1ad15581230aa054eb9b16fde43b75adf848b7b91792bfe1c29756307cb14b5c93e3136b5cd77 :=
  ec_sound (a := 0x1627dd8e28cced46a063aa1d3bf1641b81af4fedd5ae760b77dfce5caa45fed93c11f36aed8902ba0e58bc182ed028b9236d4) (x := 0x207188bb3549e9cfecc3249330442a5d4cf03c05cddd9705f66c6b1e6722031a00325aacd93aa6c81b83bd6ff8c73c5008869)
    (y := 0x1b7a79774a17c6646de89a47483194f7f498852ffeb7f29e517c51eb3d26bad57519c08e45d427ab78e6da3c79a828fb595f0) (hint := 0x1d08ae5d290531d6073c21b423146b9080bd7eb6e24bb1ad52443067251d88359842f1c7d54c68b8f0a24d31ab9755eff1030)
    step11 (by decide +kernel)

set_option maxRecDepth 28000 in
private theorem step13 : Nat.Prime 0xbe7cd77ac70572196974ca725be0c0fe9badc3ed997575a3bea3914098770e7253c436e2e5e31e32bc3199b9b6ad69c3f35245 :=
  ec_sound (a := 0x0) (x := 0x4b62d67e5674ff2a53872bd677368915288eb0b8a829f2730ad126cf34378258790f8a841db7e568cd29cbd42c3b5b84147240)
    (y := 0x9fa4dec16985beebc3224c3b4f2d14f698849e5e303d591a58dadce8e8dd321821be6260143d98e4d937a43df864a650cee532) (hint := 0x1f9ccdc3b76b2926537662ff41ab2fce3b4fc16854c63034f1b4a7142307a78df70d331a67301d0eeefcb6e7e5c5242e137986)
    step12 (by decide +kernel)

set_option maxRecDepth 28000 in
private theorem step14 : Nat.Prime 0x2f9f35deb1c15c865a5d329c96f8303fa6eb70fb665d5d68efac07d1b8a525f22003c5f2abc8ce7e4f19c8b83b43299c1af5751 :=
  ec_sound (a := 0x56245239e62863762447e8dc937429a79b44ee58e979aa6e011dbbf0637dc9753fc615cbcb39a3b565b208bef5c4d85097885b) (x := 0x29228664da532c271f503017b8d3f40b9ebecc3d6d4f47625160e1e5cc2ba83fe7f31b8f0b450d3a9360b7efc8e60260f18b01f)
    (y := 0x1ffa0c7bee506cb86ae51c2398dbca6d9677ae2dbc80decb34d484e908d8e7593937080a097ea67da260d9254b46764fcfd0578) (hint := 0x2d0e82949891a4eeb235769e0e4ef7a98427406b9c7103131a3baeed7a4f017bf6ca18402c8bc502af59c10afa545b538bb266a)
    step13 (by decide +kernel)

set_option maxRecDepth 28000 in
private theorem step15 : Nat.Prime 0x2a48500875bb3a729a03778be05ae476c3e8531476672d8bc7acaf29369c710f04180874280a8b73f38ef99c0bd88ecba1b3199189d :=
  ec_sound (a := 0x0) (x := 0x157b811834b892299a8689e13f288515a06d423e86f9f7b2d778e5622ced6d2b8b89a79cd723dc4cc26babd13321243ce238b444b40)
    (y := 0x1ea3c668fbaf1347b7de3e0f4be871b23d111883556ad6c9c0a32ca9992dc0a8debdc3048bc1f06010bf5ba0318296aa7335639b5fc) (hint := 0x1ff6ccf687bfcccd38049adf7b158781784a954e0cf378f3e5204d9ce2e4bd35b789a6e1a3979a98c3f1c8fa13f11fbb571762170e1)
    step14 (by decide +kernel)

set_option maxRecDepth 28000 in
private theorem step16 : Nat.Prime 0x6f7b4e31ba26dfd389e5ad99364dad7749b9c2d246c93c4457bb228a57a926120a960ac79f33f78de5fac0819d509a4e9d4021da5baf46bd :=
  ec_sound (a := 0x0) (x := 0x3f83115d76c1423f2b9b2d29e750615d579857d5b565dc4766c9bd8b2246494f6afff4202799d154bfa43d31d2948546eb00888790d4ce0c)
    (y := 0x62590a4036015f704b2baeacbfc94a704bd033b05d4c93faae9e02943df95dc264c930e2bafb2822e1d50ca6fed3bf0ed55fda2143baa7da) (hint := 0x5c5a1a034df800484172b7e925fc2fb5007860b49d493911c5b9a73bfe620cb37d4367fd97768bc1a2c399c60b266efb092b552163cc1ed)
    step15 (by decide +kernel)

set_option maxRecDepth 28000 in
private theorem step17 : Nat.Prime 0x83f59caf4241da5f7ec7df8bbf0a34829f6197a87284ff2866b32a3e8081bc13e3e1e63c77bf88eaf143c9e9b8a628300a72e40596148bd953e4cc9ee3cf1 :=
  ec_sound (a := 0x0) (x := 0x5888ff69fd586ecc2f395198f8996b31a8c65a03b667c9d271d8181abbb7e4be2673cf2ddcf5a3b4f143fd831ef77a18c48fa2dbffa61b28e49be1911ee51)
    (y := 0x604d29e16888a181c177fb011a405ec02719108fab31276768afb7f436f202f859780617b1dce0576302d2a440e2aa06d519a37bebaa9082cbd43da6ead42) (hint := 0x27f4228f109c475fe1c9a6ea8c8066aeda2c5f617f672d4097e7336c821312b1f6974f31cdb3fe2518c357637ec503f77aef49d332ab8a16ddc82fdc0a754)
    step16 (by decide +kernel)

set_option maxRecDepth 28000 in
private theorem step18 : Nat.Prime 0x12654d47ae8c8e212ffc7cf9cb31bc31f597ead44b76ea51f1d119f3968a15e7b8b9faafd92e07010e30fac03337dade70276273cc6062832097af1d2ecbe839 :=
  ec_sound (a := 0x0) (x := 0xa3b178d15e9956e309772c12f87801951b4c8138af09957d04ce53df07518671f79a88f1d18e936a5a81f5568cd6b7997db079aa96b84115fba9f46ac223c3e)
    (y := 0x82f5a96c0bdd44eda3cd5a65a8c2a1db2bf5a16707c234c385f38b0d4fdf95a5038acfdd1f2e00a774a9cb1fa5b3033f344fb55326cadfbc3f266256de18b50) (hint := 0x9034ec75ee9ee9cc29c5cb75ff82e9f336727a42c02d8385d9bc5465f2b2672830ee6bb2c0e3d27caa926c3bf31c5d936007676a550815139782e4fde0cf549)
    step17 (by decide +kernel)

set_option maxRecDepth 28000 in
private theorem step19 : Nat.Prime 0x372fe7d70ba5aa638ff576ed61953495e0c7c07ce264bef5d5734ddac39e41b718db093d6c032e3430719accf9cece1c2cd29de70e6c8d1146bbbdf00c6b0c61 :=
  ec_sound (a := 0x0) (x := 0x2fae28e6b352346dd4b83968589abe7701078bfb6f8f08cdfecf195e659ac40899eb0f264aa298075fe191d5ba7e8fa74ec7f93ac2618b11591ad76cd1c47aef)
    (y := 0x2e5de0c1db24ea8b07e3ee4e68f3a3576e45195138b62072b16b5d2f7c0dc438902929b499f90213704e6e107c948438e3496e59bacd3b1eeb48a7a181125420) (hint := 0x278c05ef6a76b4cb1d1a3c5eca6eb6fa15b5f9d30397566da8d0c14e7f58485efbc4de9d83fac68ab8467a29e08fa864fe688c818cbbbb8cba5b003965e3b101)
    step18 (by decide +kernel)

set_option maxRecDepth 28000 in
private theorem step20 : Nat.Prime 0x33682302b7d4ab8159853bad9b55bad97b7fb99ca467adc420f9f59dbf175ec134916aca49ae666532f63e1d0b6a2b3ea96b73c5d80a713f50cf8ffc50c8b2db34fd5 :=
  ec_sound (a := 0xf6f8b46c486521f4629c65b62ab3ceecca5c048e66624e3e9f74a87acd4c58b3beee73c315909b92e3a8785c6418f754db277ffaa5fc747cd8d7a00ef6fe9ccfce69) (x := 0x2bed741ae7e1f8bdbbaec80e1133dd714a9234b4ce39ce28c1ce0740328efa12e66adbb42912fdac2d870dbd22d7faf1c4b889c3c04db04b75b157b77e09e554c7b86)
    (y := 0xc37538a49e733fdf4901a7b9f0125c0edea58bc8961cdb49fd5bad25023b6c593499d9fbd032044255153598349ee88673ea59c90d75e04462f3fd28578adbcb0ed3) (hint := 0x185dae965e9b159c34b5ef4d7dd00090eeea86df9a3bc3f7a1e2295408fd875e270237ad3bde391a4b6d3918c0c081d1b3e8025b995e8faaa7f3adbed43e49a02cf1e)
    step19 (by decide +kernel)

set_option maxRecDepth 28000 in
private theorem step21 : Nat.Prime 0xba6d096fa95b6ebc561e4fca9284e15af67ac2d5125314903527e360023b6b0e93607bad3706d9f7a4bc3a369db5e958e5364bec6238ce2c2c9eb5b5a6adfaf6ac2489d4f3 :=
  ec_sound (a := 0xba6d096fa95b6ebc561e4fca9284e15af67ac2d5125314903527e360023b6b0e93607bad3706d9f7a4bc3a369db5e958e5364bec6238ce2c2c9eb5b5a6adfaf4885329d4f3) (x := 0xa034a4c6b7b7bacb76909557783f9b3b826fb3fa3026c36fc95887218d034751e1523a295c2e2b66ed72ed80b49809a0e5a6e899f9f8c7c6fc673fe03a5de31f8769972d3b)
    (y := 0x875483e996c49df7f424e55ca215f9adefb39a4f07cb7ef8f50a41a4e0ff3d903f0a09cfdfce17ee136155a9710ab196daa98adacd85486eb0b7877e8a4cb44eb4df53825c) (hint := 0x715380c8187859ef476b69c3f592c5e37056161145edbb4a1e3997496c7c6df6caa720d75a277784e1ab8dbf73f1b1608bcc1e24fb04a33952bb6d2855e45b700e03fe43ab)
    step20 (by decide +kernel)

set_option maxRecDepth 28000 in
private theorem step22 : Nat.Prime 0x23f6eca41aa31e5b1e1e0af8d3560e86d21d963b333bce1c933d730028a45a5885d99730e5bc825cb99a7421201dd6a91b6b3a12c5c061886545af55cb1b5d7fb5963b8aec77f889f :=
  ec_sound (a := 0x17eca42f161dcedd20993a3acd22dcf3181f0004db3080076b11b9651665c291850d1b13144a3ee9667266393c1885b4b20c31daf813292576f70e3f428d297edf8623f0108d9560a) (x := 0x601ee9f694a73ac19e7e41d55d758870473f5da22b2703004861ea9e38f10cd242e101668668feaaa7f2a1305ad66dc19649fef33d1c922994fbcf0aa0337e2c205eabcec528a107)
    (y := 0x21d0a252f107a9c6547d8b4f5bb1f2ebddb1d08d1e35f86af49b34def86569f3981930e97ebc5eace087de641302643c888fbb4e164ada28bb607b9407657290c58bfa4ac2ec523f1) (hint := 0x65e74570da9800d118a2ed8fe35c822c4e93f2b4c7b4f30a3d9540a910010951159b6e4303ab868def93ed1c9f88eb4a900b62c7e267d45f99802f69f3acd898595deb39bf6912e5)
    step21 (by decide +kernel)

set_option maxRecDepth 28000 in
private theorem step23 : Nat.Prime 0x2247fb639245f0cce14ea9fc5acdbcdbc1a2e4b590df67005bd72830ac3d5cfff621be6dc358741ccbf80f6cb88315df9c56a178b2f352743679aecdcb1b72218fa43996a9a8394cab7c7d :=
  ec_sound (a := 0xf6024a1c1012f86acaf1101721d78a62028328d4791abcb1f277ac5e99a65f2e70f2a433e089688e46b0830c32d9d4c9df6c71384f4ce55e461f7fef88b268ea4edc839317ca4243870a3) (x := 0x131b7246f9c02808d4c789482ce2ef16426a1d7e7a4cebc02ec8f14e15b1af6530a7d06dd98da03df1a20f4d5050e2fa66678224ca1ebb8c173ad2bc268c970cc94e9495871463ecb169fd)
    (y := 0xd2863014781a97f64f96fd0002d1621832efbf010f3efe9f35357d3f53e5d256eb702895bf0870005d7853ce20b926d98b35038250d9862b354965d931cf70f0918a4672bbde4d6ce7f31) (hint := 0x9574e279ae99138743caa1613d9aa55a3a8db5ce81a6dd1a3318fe9e4279a7c552fd1082600c5d74d6a089a6f7334c2719029aa65ac87d31aa435892ca106af6c82705c5636a565982934)
    step22 (by decide +kernel)

set_option maxRecDepth 28000 in
private theorem step24 : Nat.Prime 0x85c072428802c489b6f2d603250b782940353acf75f6413e68855419e68b2cc2ebc9f02a508977e066bfffcdbdb19f052daf5976bd5577fa8718c124b64ca6eb834c7e31dd86abaab69a09732d9d1c15f9 :=
  ec_sound (a := 0x85c072428802c489b6f2d603250b782940353acf75f6413e68855419e68b2cc2ebc9f02a508977e066bfffcdbdb19f052daf5976bd5577fa8718c124b64ca6eb834c7e31dd86abaab67972b0d1be1c15f9) (x := 0x76b32aad2e44223b935649d6d889a8fd2797052446bd9c82de1fb783f38b6e8bb0e78c0b9119c3d898457ead8084824c5cb18700f7af8be1c2238647c2239dd5996ff516b0a487f05142e01f67958de2c0)
    (y := 0x3402c92b65bb0254e83dbb9f613e7165efcf1fbfbd10ebf0c24c172aedcd50a80fdd6138bfdead3323ca1411e2bf315cda4a33b05c0f9132358874c4e275280062b1384ba0d265484220e4bf6168dfdfe2) (hint := 0x1ecb03ee4a49507562ed7fd70d493e9d03431fd2fb8c93707756dee56fe29da07f3967e9f85f24a1194f72dcf9074834aa101a65604c95c7ce44e04948c06a3304bdda8972329a660f1395119cd98f8131)
    step23 (by decide +kernel)

set_option maxRecDepth 28000 in
private theorem step25 : Nat.Prime 0x78cf2fb78e663ea61a804c20fd197dc40cae36154ce371fcb49f4c0fa0b966277eef9b0cfa54252160fb9835746dd3eaba132859ae63e742b63d78eedfd3c44afd6957150aa6f7f448c92946563199d8876e21b562556f :=
  ec_sound (a := 0x78cf2fb78e663ea61a804c20fd197dc40cae36154ce371fcb49f4c0fa0b966277eef9b0cfa54252160fb9835746dd3eaba132859ae63e742b63d78eedfd3c44afd6957150aa6f7f448c929465623d618902047e7c2556f) (x := 0x38057463061e49243cd47b7af2da56ad51f0cde8dc351bfed3d283d3c15100edcadd8a78dd83a54523c9204288cb2edeab7b21858847c15163a0f2eba83f846bd004d88045cae6602e3c9cf534285c015a77601b2208b7)
    (y := 0x7d701d2deff8cd83e7bcc3451012dc35944ff2337a3d45a45f48f280ec6fe0ce80cec619954af83e943e99e45421042ef00ee6da9d7cb2bbc8c4a467d6b78dbfe03e02ffd86b92f6bcdbb1ca7aad7d51213ecd3555a49) (hint := 0x4aa4aab0ff3c471492b2ffa5f4ce08926f101ec4bf92789d853c1a61acb4139ea57d7cfe9454b6acd36963aa7031b62d8e685354c598247fe9b598cea52f3c0ae6982740e4ffceed011f5be8f6d90f8cdc8e0440fbb04e)
    step24 (by decide +kernel)

set_option maxRecDepth 28000 in
private theorem step26 : Nat.Prime 0x741a9f9f56ae4d5c40e3a628bcbac847b728ab553c3aa85bd7acadd136549168ea507678b35a51e0cf7718e9894271d803f9202834662f79bf76303d9166d125438a704396b7a6401ddc95c8ac3a0882b4df741181be36d9843dd :=
  ec_sound (a := 0x5ac9e42d1ebd7b56fa1fbde5bfffebba87fda50a39e87a86c1a08deec9f2220e4f4fa44fb9854b41549f5dd8d448c7d643a660b86ff9e97ed79739c0828c381d6f251551f896d6fdca3df86bd5c52660f9ab65cfbb0a368527f28) (x := 0x39379cee538e22dbbf99ef8ef5eb5d4f45f80f29fb250a210af3f3a3cf6bb57f9347ee46ae126213b61717ecc7d35457098aaf64ef895b04805611637424c5c136f73b841fc7d76827861b28dd98f6912ad95b4a2419d2caff4ad)
    (y := 0x562d6c24a03f0284a66ef9ce6eb55e3a63715651e94053fbe4c3f6dcae545d098aed2f08e5b39553db084730814529b1a5fdeb310cbd6469d1fb24830a32aaa4c94bca2b7203bbf05436e198b143e5c68033bd235493ea12492ea) (hint := 0x41ef4c8e0e36d6c536f7d4bb2ae214a110f69527086e89593f6f43bfa369082a2ea3bbc0c19f5a849a62c39403a6bd355a002951ebe16471de6b6b5299548848c4a7d2a9edcceb8b9680d65134d8133486791d0b041a659831017)
    step25 (by decide +kernel)

set_option maxRecDepth 28000 in
private theorem step27 : Nat.Prime 0x6eb28c9e68be0cfa68aaf6f4d1d766ad6438c8d2c24d655773071909c2423bd2c3fadf0309dff8b8438d9b98785f1f0e4f94c579799959d066d75d11b610d4c7d236d8838162df50d9cf1d3caf5dbd0cba2c71830bfd0590a4548a6467a55 :=
  ec_sound (a := 0x0) (x := 0x560141d9d1f0a5df883f0d86a3874a1c4dac909275b45dec7a7b7f0362e44fb115d7a58edbc62b4adb027ee085787419123cea696e97c0bcc0b240119a9134e5f94bdee7730ea5ef2daae5028b4c71c4e68ea8b8d53ead86240f6a17d1a24)
    (y := 0x5626930a63b68aeca183cb362d3ffccd3044c62b60756923360c562bbea1cb6110b780f376cdd5e23a120058fe5eb5f10b5c92f65efd2a7eed10b0f39ac9f9c5c307531835053044151680dc059c44ca4576afe15e4ffe291e69b45de44f2) (hint := 0x3bb3bd421219f7fecded340bfbadb0cd28fddc0a1a49539f048e4f7c5592410aefdae8376b6ccb3edaaa246d4d1d96e3588a8dadf1a8a880516c7ccd233ce4eed2e7f53bbbd20f08d8ef8657ccd8940d01751bcf8755c40aa0e1af1eaf1ba)
    step26 (by decide +kernel)

set_option maxRecDepth 28000 in
private theorem step28 : Nat.Prime 0x275977fc4f3b8e9d0334c5c90697917fa2a02f62eb11830615e385e6780d8b43ebaa2d4614829d698003564f32c9d00aaa1f48b9f9185f5441d9454169de38d4d5cd99e62a51888e58eeaede7846f5db5c838b531ef29149de881d47a664a95 :=
  ec_sound (a := 0x0) (x := 0x880e8fdb0fdf7557c8f4631163846bb483a2926fee20115db3764fd3a4e14cb70e79490568e6a28fae8537927365c96ed9a2f1ab215a0e04fab7d8cb7c7ad47f6aa6fc1263593b8713f37e503e9e8d6a650274716c886a57d657c87d05c250)
    (y := 0x228ac8acf5996a3ae5e1226f9c4783097ebeed04887e4d6898365fd1d980137e553802adc3b0e8be8431bcc09e25e50858396d0e93f3df62512ef317713b5d979441e8351a54b6ca07930ee0a4a390f9213b55f68d1999ed74abc57962ddfbd) (hint := 0x107caaf371a80b4340f4ad7b68b8b5a3d2f35ddfe3f17a0544fc786a7391fabc259da08e5ae4fab0df6cfbee857f466e515025be919084dd8a9a2ea3dad6e095ef3baf144afd69fc21d7e0255457eabb57476258f77dfa1f1d2be35548de723)
    step27 (by decide +kernel)

set_option maxRecDepth 28000 in
private theorem step29 : Nat.Prime 0x18bdb0833a1a57515b005b79aec1aad553a47c58cf628e470eb99e8246ee9c2aad90c73a1a22ba72819313258cebe676f95e4721747fe0681b96e719b3b60c52c8b9e9a19fefe26c8308917334ed478e9c6e399da4b3742584040b88a1ac7e7af6071 :=
  ec_sound (a := 0x18843d4ad03b25f2a251bd30657ffe65acfae3c0636ca2faf6ad9ca5325deae93ee55227888fd1c33488d5ba04329910eccb6d2460a345604429a59159b9e3fcd1fba197b1aa2836a2b5afced3e1bcd7e81f94de2cc5370112ca5946d010b0aa8b6e7) (x := 0x4b0e1cb60ebecd10e17dc7f4fddd1e06071777cd191870159aac6bc57d855d60a9c82948e616ed504b65adac231255bd30eea9dc998dc19a7f5e9731c11fff62605905c1bbbab09aae4d8ffa15a6a4892c15327697e754f4a2e6a69725d797f337ff)
    (y := 0x13e04ee46f3baa7a340a2e5c3b9a7171004f816ad5fc6a642a1dd728a784730ff1c8c53bb19fc874d7a5d182de658172a4594840e688510147d6b59b931d7005d3e1a024c8bd1389596d3ceee91addb1ab95904fb86fba575e9ed51f9db1a51827581) (hint := 0x139a3c8fb6c52b276c064d0bb9df821988d539fba286c6234c41479b45310da91181a6716d0b0e256fcf7f0954be8f98e1f42e32d25199cf0b69d5ec75d5704f1f4b55947716d7fbc219a1640c36da46738dc264f99b9f84fc88081eb93d3f300acef)
    step28 (by decide +kernel)

set_option maxRecDepth 28000 in
private theorem step30 : Nat.Prime 0x2ad1cc4e1dbf36bf3d8f4e5149040eb9d512dd75746c825ddaec20e558e357279d0461cdfedbbacfcd619b532d35068e48f5cca653e560ec7235f264201aa4b346732c28cd3e1b4df6d9b92c9e29354a7be28e40a13916de738e1178f251f1eec7d5c5d03 :=
  ec_sound (a := 0x2495c300815d86f54f4351c6c3fa089e6400891ce4d8eae73ee1293d1507f26bae9d3cd34f0e0565c00009d726d5d72e524c82dd8cdcd61ab99e61808d95a901f5d9c9724049a124028d783c8c1e2bf6ece841bfe7a87a488eda07322a6bcf6476cbf6981) (x := 0x186085552b7615b49f22a1d73ca0c605da9debbe80409641248157665674401d5ddd6708dda6330fe5b66f11f47caf4c04499ffd1f448f1abfbf4266a7758e763c1e5af39dbd599997e0fbd5a4ad2f8680c5638b3690e6bb5d79f075d9d6ebec82e8b48f7)
    (y := 0x2458451331223604a44161d0572830b2abdb7aa1d267b88aadc0d4a920ef86fa2e4637c78014aca0978fb04517909875498bf2e8817cfe08ff0ea6e6f627f6c503b899f416d1b62185b01410d570d219601f1ea84554aa24d4bc6bd2d49bdcc6012e7c2a5) (hint := 0x6bf8850f3bd9f3aea003b72b1ce6de44b39957fd347193103918a2577814b2acf9071957d48730dbdaeff05acd4b0f85a8e768ff2d89274ef58b9603ed43656c1f9d946f7158f34f2646fd42bac8b9428a45296ce8ff4e7d604da1357bd358655913fa5f)
    step29 (by decide +kernel)

set_option maxRecDepth 28000 in
private theorem step31 : Nat.Prime 0x33f10361a069a289b2deea5f9117fdb2e16e74a093195bef4547b89879ae0fec629dce1888884446b58f023c5333b86099757f160fff2ee40a02a220b600b052883717a548f7be1f178d58cc6922ed597e5bf5058dfc1aa0c88d96be7fdc4b04be865638d9f327d91 :=
  ec_sound (a := 0x2675e8f618217274d10b9ccf1a4e1935685a2aa0b226faf96058a1cc1f8182900058223a5965157ae6ac10fd5cdbf779d6a9df045c030294b178829cc207cae06f748cdea222d037d3336b55bd7aeb3df332e7a86e287c9a492bfe192382a6e4f5cf911466efe5771) (x := 0x14c920d8202b5b3dfbf3efa41827f78fdaa3d840e6b00727de43cdae25436958ed96bce2a90b99381bea758b1a4711b74489a18e3eea48eb40f4638957929a77e83a7b9f094cb2af945bd472ee2439f2dd4c3da78d13e080c438e62cc75cae63d2157aa803f323eb1)
    (y := 0x1e8fe5893281a1e16f1253c62ccfe5c68ff0f6ff030a48432dc8c31acf0d8ebf2b1ba73f78129499a263f061bbbbfddb11c7cac6d60af6470befc2f41f02d338f74f1ede49cdf95540501d41aadf231144c90a497747ca9bd340eef76a1e99f93a7551a9736ab2cfa) (hint := 0x1f6b9563ef26af8de2a13c79a21486def2c35e2327e27ed38f380fb3dc0c68858f1700a435b03b114783184f53aa03ca0ce366d8547f951fb12573952f0960e557b8a82289b6213ee9be09a9a09abe689d958f44e51d758be2c269e1d24da19397cf12f8a4592318b)
    step30 (by decide +kernel)

set_option maxRecDepth 28000 in
private theorem step32 : Nat.Prime 0x830ffbbfbc678856ec870d9e603593dbb3cbd042ab0b2c2dc4f73eeaeab72bc8cbd2bc9098bd8af7fc61bdf5fb7b64c62045d7f8daa38ab0184abec2fa1cf9914f60c883ac2f7e856d46918f1894a18b499268514957b5e418c51c7afb657156761a058c5fd20c355821bb69 :=
  ec_sound (a := 0x6076bc8c46318587fe0efd3dc7be269b3f4d025a2e290e78962ad7c3c572bc5f080b9bc94290dc5bf9262b78950e0f20b2cab69c6099e147076a8a368bcfffdb99d763dea852f374334d237e1156022b9ec7f880be5b8f43ac8cf5ee4cdb2613195bfd29962db494a2b4b994) (x := 0x72bfd49f58a1cdc541decf8722e90d82cd19909aad7f55c4fc73386e19c438ac6954ed85a0a4fe982a30b833e54562f8ec6f631a275e897ff90408828b94a5b901b1bebf96fdbf03af3442269a7d96d472956ec0beb7d5a8de442646366aeab8cccbbcba9bc042c5311bea80)
    (y := 0x6aa3df6ba01534b509c3b28a86c1e2fddd24f35fb97d10fe7f7cde02af12352dce9c2a106b43acc24b97f3e7bd390a8c87b4254491069d56435e107b015a25c7164070098a6063225194cf6378c8d39dc44dfca65bacf597f5bd93c43e0d72959e6514e614ef52f1219723b5) (hint := 0x6d6618ad7e8dfa3041620d65c56a208cac22bd6eefe7c4a501c76206a34541d4868039e0e915f8e8eca97b82134cd73ef5d4cfd2681d0856720570b1bd9fb17e8aa09beaa5f831e1fa063301e4dc641f7f140fb74a1164fc4bda6461b62a9b39ee6d33cd41b3a5c94e0095ff)
    step31 (by decide +kernel)

set_option maxRecDepth 28000 in
private theorem step33 : Nat.Prime 0x16c63b02e5410d94fac1c7c1d13fcf5d61521e8455b0c5014405e692da212c3fb84af27c304a8fb1ef7f0bfe4a5f0516dd83a2f3621e03a45eae9e968583183821068878cc8bdd9abf2e44c297156753bbfd46cac889c9f3e854bf3d34fbf2d15a3b630305eca0fef8e0ecf1b52f :=
  ec_sound (a := 0x0) (x := 0x108d974dd930f872ac5accd2a0189654d8ddde1a9fc396eb38800aaa262a4671d95353d8bcc0bda9113ad69c6149578e55771eaddcc9e5689937a7dced8c8a863e3d4be52ebd28838e56821188da9a1e3f70bf46dbd6bb47b4f9596d701f20d364dd54caa1435f29113da3af71da)
    (y := 0x12e2539bdb942d297c275185532a7416a4269d79676c0504dfd9116f5f5cb3cb7406a535a03c5f6127293713ec7f1f10db6783d0638634f11124912e6ce4dec4d1e9b1962c22a936c863f650c0beb1b9b07198340022f224f44160586e4f7c4d2db8bcf529cce9ac704af6eecd9b) (hint := 0x3ccf3de2fbc1516960831102f69be7099a98e6a1ca692d23c5d48d3383ba5dcf18fc35a556bb7fe8a23de1499df3ec0c19c0f21664a25ab32c8efe6d536138fc35f0e198faac46fe2d84992532c57e477a9fb6f5d4f8d3bb6c27554feccea576d981089c16cc37e5b5c734537fb)
    step32 (by decide +kernel)

set_option maxRecDepth 28000 in
private theorem step34 : Nat.Prime 0x117c2b4aeff0ccb3383f0bc42020d1a1281b2b3fc67282f7501d7c60132662ba497beba625cf2b3b039a3ea5312a3e8dc5982294e3e07e8d9e702b828297a9aa47c92b82294c997bf774fa23830622690ab258e7ffd74a2dbe9a403676a3de5fb295e2767f11b0f1f6abc916eed8592a723 :=
  ec_sound (a := 0x117c2b4aeff0ccb3383f0bc42020d1a1281b2b3fc67282f7501d7c60132662ba497beba625cf2b3b039a3ea5312a3e8dc5982294e3e07e8d9e702b828297a9aa47c92b82294c997bf774fa23830622690ab258e7ffd74a2dbe9a403676a3de5fb295e2767f11b0f1f6abc916cc9b432a723) (x := 0xb6a7649b3b2b93ccdd2866751ed880ebd2cc274c0bb0c040ce3d546081d2beab80bb7c75974ec98c283ad27d9d7e715b7cfd67ac1733969949c00028ebee7132712eccdb563fd31bcabfa87aedfb0a15c03df3a5391ae3062ff822c02824190347a8646e6e89ef3712d85730f5107c4dbd)
    (y := 0x217ccb539f477390b2364dd18474117882eaeaac80614a8d886229153614d385da3c9039b976368184a129110e430cd41674fbf02e4cab7fde17dba5afd9973fe07a0b7caedb5869920d2c27a4282c900701e94f7f837c85dcb7d332d8c0b10afec215b37630ba12ad6475b9e4f45065c8) (hint := 0x9e824cf2cae039310161f5872011e8747bff5160498fa1b9b41f33a2a58bae15d6b4141f74eac0e088e5958998ac666ef933f89f0ad531ec7e2b44d2ad56ababa218b77bcd53ba26962d52e350d4bfb87fdb09781835b8030856f76f08b0e1bc99c0a171f6cf593174b6472d993ccf3e3a)
    step33 (by decide +kernel)

set_option maxRecDepth 28000 in
private theorem step35 : Nat.Prime 0x117c2b4aeff0ccb3383f0bc42020d1a1281b2b3fc67282f7501d7c60132662ba497beba625cf2b3b039a3ea5312a3e8dc5982294e3e07e8d9ee66d20a91e498eae59ef6336def8de10ca5f738a2d86a9adc842f7877afcd95a1b4f32c159b1aff2009fbc1fc77073e37b706f08737e32995d :=
  ec_sound (a := 0x0) (x := 0xcc7b990400b939afcaec80f4c6aff8557ce89b1c2acbcf09fe1f8da53ae4f7d586ebfc2ce8614014af42830704b268413f87dd8040cf544c32a8ebeea3188bf1c22097554d3301022783819948a4f021e1965dd01fb3f4b9312de9e67a606dfc4a01b1c06268189976bc37a5a19571f07ed)
    (y := 0xe93d1655811992aadf6115a32eb7920a14880bccd13e8bec62ec3d5cd1bf3b8b875fe4012c43364fad6bd51b3a47698d037b2c983fc16453f4c02fa9ef463e06c0d9bcdc2d0ba95b300d751d618e70edfbc92696c63ec64035ca493a4b5fc87c6aa39afc11606185572113b07538aebb5fb) (hint := 0x54272219d0fd81413303550feed8c91fe22308647a2415875c61bff9491e191f7627b6530a6dda420b5a73c8c01afd4fdefef6d6c4069366c5981a41952b57e22de58f59a3a221e5922084666e463d57fc2a71a64b4b654be830a5fdfde1ab942241cde75ab251b56338a07ec5a0bc517ef)
    step34 (by decide +kernel)

set_option maxRecDepth 28000 in
private theorem step36 : Nat.Prime 0x6bd85325db9abf0f06531b9a54096bf6755652e903061a37536b5d38b31d29bfed6d0a9a6e03a12ba5604392f11606827d53308b44e28d8f8eaa96c28c56023fabce2a1c9af7bc7c13c3bc0b2e77a011e5ac68787ee569d9011e58df977e0d158eae91c426374cb1237b43199117d0bf571d66ecd :=
  ec_sound (a := 0x31463a3) (x := 0x5ecb3c127bfea535f80825dcb4ea72444291c0321e2c6f5e60b39d931a2ace2f0ffa4e04c72aa29a537df06b5904f0b6afef9f957f094d68060552e351eaafd79a0cdf309d75b218277a96c463b7caf510197abad86932d6328494dc97189b63a83f7406bdaa0ad9184eca3885f4670de8829e1b9)
    (y := 0x4a7e31711eef4db45308540a1c8fc5797fe191ff57b96c009b4d37ceb194669cd1cd8a461033e33354ac4beaaac18aad42eb414397f705f45dcfe21215d59b943bfd6cc3c77b2a338ca9a77736d61b8b626d7e570edfc57ede64f4dfe77572ad0272a5959194fc6cce0408e93f10b32243df4b07d) (hint := 0x59e72b540a450448ca196984144d5168d1143d512b6a29def1e56148763df57b050419ad885aaf60b0347eb0748e4245054723cf2bc3f89223a76c6d4b7759efcbc575ceaf07b1f2b12a83b52d2ca7f8515a6e82f53d05b0c6546714f505907ff875ba0903a75f24194c6495d0662d3ea1e85ff6)
    step35 (by decide +kernel)

set_option maxRecDepth 28000 in
private theorem step37 : Nat.Prime 0x327d264f36fb77e6fe185ea770ee0ba5d02c651a4d9373e18a66636f8faead968cb92c7dece0f23d660b9eab06a9ccb0bc67570406e6770c2aaf56ba4967363ec89bf826185400cf78b36e0f1efbe931e44d6ea667cf67931afcb48e40d429d1a6f12d633670339a909c9ed8957375bcbcfd5357e0d93f79741 :=
  ec_sound (a := 0x24128cb57180e5b779faf5d0b2aabdcff49779e99ac0dc487de588d7e4ea7fa40bec1db65e98f98da5486b908e40093504a8010ca866af6add56f87f8553a1f87137f079cec9f4b82ead31f7ca72e9df91bf9cf6f340de36cd1bce360b05eb7ac68b892bb3c048cf8b72e3c7b32e0e5c25554a4a8b923c8e23e) (x := 0x183e9547cff84ad82b17014778e0f10346edc2cecf835d5cb4ac5da8846c26a2a9b8bef2ba83d13e17ce15d7ab3f22881a4fb3e7f87cfe1e08459744abcb4dd08a40aa143de1bbbe4005a4a6ae25f61c6fc3ed7bafed159436793dbabb13a2b6f3f4c6b224434d881c62b2678a1b69fbf77efcf8325ab66ece)
    (y := 0x1c94d077b44a1789cfab9c56398c51dc8613d287a7c32f8045755c3684c8cdb5d2fd2e46a141f507a9f60a9f109d3b2b26b022f1e57b03e91eef9b452672a5abbb086a55377c316e09bb7d5141aa20f32df14a597dbf03d840c9520b9eb6db8f7508b003dbacea0501605a0543ce69d6629887680ea3f9a53bc) (hint := 0x78c32d3c828e2fac6f267fd5c50992d76c9c7e98ae7e3b419c2d907355e7be0acd3c411355ec62e9865b79bbc1fa8abd51517a162b2a5e13cfefe96e4b75f7b29ea11496f2e81e6e1ad0667d0fb687b30a9eccf76104ea0abaa5fd59ad87cd6d491a64de7467c3072f753bafc3bbe61213f599887b84e5f1b4)
    step36 (by decide +kernel)

set_option maxRecDepth 28000 in
private theorem step38 : Nat.Prime 0x21549e4a4b4c02277dbe167c898d25b0766d4ebe5d36577fe45d97a4a5da509862e63e5f21607fea885dabbee7661820ac603871a88e2497082dc040fa6a41a2b727b8b34f62bdf2556f441ce9bae8c5789b2923b539d1d77456724f2a729a1b9376ad6228199cb506e8f62effe12dcd118e7b1d54e72b87c6d451 :=
  ec_sound (a := 0x1) (x := 0x24dd4690fdd8cb3d1e21fd061bb1aed50135900369c99871a01184e87718296db47ad7fa07f8de84dbee5f6aa411572f50a9fc57cda17310cef4100c9dc4bd67704b139f3dc57581d91554bca6ca40cf7ac72a9519ffc4105859316341c7f718bda3c64ddf3f5e2f2de808ae35129c875902fda96de211464c822)
    (y := 0x3e4d723729b5f31a5c295298689262eff6b9bd7a6080664a3e11eff174ad9be843c29d747fa67bbb789801ba229961343c483f9aee4415915a18a812e7d3370eda126e4b590561eb9ff273350a96937deb6e8969161c86859fa654cbb19ceeae79cf520747281f492528b4f60ca32f212fca04b84bd2aac867daf) (hint := 0x13f96359a542f8c858b6480ed9f50d309c940cca84c4d1a76d1a4a872f387f6aa6c714553da3b869f3513bb6f118ad89b2746881d9b15a985ecb02d5de1a3e47426fb2edcaedf12a8cfbeb14590dc892967b1ce5601191a3b8eb193fdb79e15424b6cbef57b88ea575746afb599a008ea1cfb4535077d4cd5171d6)
    step37 (by decide +kernel)

set_option maxRecDepth 28000 in
private theorem step39 : Nat.Prime 0xcdf8438805dc3cd400473a3f29978f26bf652c79da4dfea89fbae94782b3e0ca2030e6f0a866af98d71e31815f3e641b70973eed45661b569d97912cca37ba0b03974b608aa88686e8c53461fdb8a11596e362f04edce234800d1027b9fbbdcb09ed86186a298a11e1399586df1b0eefac4211062b8b96360146d8790b :=
  ec_sound (a := 0xc7fdf5b1444e5e34289aa42999f80d4f3073fb4a60288f7259a402f9ea292d29a5927c6c40025b35d83892b912ba64a36aec8a6d486f8387ff569ac155c6a309628baa587f3c0473b276e29a137d552532a10367b31479acec44a4655f9015e5eb8ca7e565d51a47fdd5033e975dba3b32ed8a7667b2377a204bbbce05) (x := 0x687c1f1648a3dc44fda2c9407afd5b128ec4e40b355f511ec4a4dddfcdc8fcfa5dabd982bb2f14ca775ce0d3913a3b83247b6921d61b8223fec3d7819a6ce603c51bd11e76c655e5b7e8324c319065711bcfad26c5f51e17b19d35e90740a5b5b25b0355eade700db6e47473231382c6a625162d7de7c498edba53e64c)
    (y := 0x78379d51f4e5e67b2babf4a8b07d75fcae8a48cb4bb2aee9491bd9e560ff18cd1c1a781707183845ce2fdd6767a670acc59740416c403048c53994da32f5c1b6e765a7d0a23fc250ec9307071718decf38d6530dd8d768d7ff4d94c110541c1665fb0d14123d830357c35f1493aa350247ff1a2660923b43c48042200e) (hint := 0xb760e8a1bd5a25a15e01ed9d1af70601258af39552737f3fc500a30316b45034f84ef684d624938fb3c7ffe5ba44aac902dad455d3d4919b51d408a7cdd2f372e37fa9067b2858b5eaaa14cfbd3e30d596ecd3379cbbddcbe2e55f8b54daf6d24eadd9a5284891208a31df9c04ff484390bad810aba6a2b01f13b4dd4a)
    step38 (by decide +kernel)

set_option maxRecDepth 28000 in
private theorem step40 : Nat.Prime 0x696d21aa6e1e66c55430b54203952cc871763c6df2a7bd1f9deaa4febfa83bd89b6e41dc195557e421875b0f4801048fdccf3568450e3391238fdc119ad53a40170041b480b83bf3a84add1ca710e6d7309ffb4a8eab9d456e74cba2852188656804be86f3fe9023bb0988d80627be77e63288547cd3101304afbd6857e9fc9 :=
  ec_sound (a := 0x1bbcfe363be6a34150a8500464854e44df3f54d4e2f03a315d973d81619036adcde92f16589c0165ceeef9be545f74d0aed6004732e5a2b752e0bba70249a35b4ec04e9927cdf01076f0812bae8046c9a6a2b4c664cfb7db2b00f9051a88c24840d638227ee64ae696d33e64e8801c54fbcf32e82a3a6f99ca0b85e6f3d32d1) (x := 0x5be2a95b8800fd5fa6443ca6bd694425521264292a9681474b5ae055f0398b935ef7c20ca23bed3ced3cd0a94668ffd82d28d964de66d61a12ffb40d92b2933be970255a6e196de5e7c12d0fa4d93c09f04529ae990907a898e318c9ae1765c35f2f16d815227aa7ae9e7101d81c6253b8dcb42eea9d6cc773fe132b3002a6c)
    (y := 0x516c7029d56cbcc6792fa7d0c97f6aeb3bd463b288e65a385397b58104f692e4b28ce167e12dd15053cd2d045b222b33ff772a6254e046335034ac0ad17553f5682cef372955e29f51ca1750a73fed627ed9a7cabaeb5a27ed1c727fad17669fa76f1310dd062c2171e827587d0cea64b3519b37a2533a04dfc21d50a5e431a) (hint := 0x3a8bf30b67893f9b3a2bcb1435fd6a8f50d3a3883a247948c460fc7017baed9dfd8e5015e32f4fb9cf9c48089f304d22a24b08c3d42bca81425c523eca88b5df1a6e7fb7715af00b82a5859a73ae84ec3729b8781f04a31195a66b19ebc13392090589ce9e5002ef50c259fa775dbab4d75879a43b08d7fe571cd53a375b95c)
    step39 (by decide +kernel)

set_option maxRecDepth 28000 in
private theorem step41 : Nat.Prime 0x88e11dc34aee0672400767dbac0f0e7763e8f0e4077a4680e44b79b594b5e4a862485a2feb9fb1277c04a10ae27e3b4c68e18291275558d556fe0bcb56e8cadb9d8e9b252fad858486a5ef273bd5671bc59223fbc4b1db7b93dadc7f1bb0e63a7f69b060779a7f6cad97e9f2042766f100cd662c8cb117713d6d5fa0e5025fa9d5ed :=
  ec_sound (a := 0x39468b246b51cde89e32da8ec3d5ee09e56a569310de1129c2ac3cabe3df37f3d4f051d83e4c34d493d44537d6a54316fbe26f5b1f8faaf8a3e59a55ab3a88851e0e4da643fb76dc735dab2c8a6d803fdf037d9213ea066a2bc6fc74d55f0d0b5d3d2c9b4181264fcd0e16d2fa026995b059be73c71d4becc62ac99f528e5ab2fbb0) (x := 0x24f7501d4c62cfe5343b41ef46805837fc928e8d8b8acf8aa6830cab06a34a3230038c8aab5650b5df6a7629e30ca4b5eff4e44dd745d17f0a01805744efdd26eb4f285a029f005da0af452ffb2557e9543b7d85d10af4ec418093c8bf537945f2f59402051e0cd5e2ed50a60c03cb763623d9359b0892d9204160061123f4b6c283)
    (y := 0x26ffc6a5ed436538d9331efc7bbb1dbba099abb733ab32a6fa786b7d6197dcc894ddde47107e693028aacad1960410958a3b373939df4d911f6687a56817d98035663cf76b8b08a46378bf1f38ad34b68d7ec1d6b9ff21280cdb035df3ea02185e791c04a6198606a8d4363416ef802fb7c4e5e34b6d0b5815e20b2555b0bd7486c7) (hint := 0x12190507e14643927e818c8630f54fde52b25d4d3e2099605205afc8a95c46a5327e447d17f3dcdb01fb2d79122159cce054cd95a4a81d77e1a9d12d973597b133b79e8081c3035816a40e1114f3a85416e42504bf6758dc836badcfa0e0eff73d0f31dbeb396b298b778eba466c67dfbe0230d89681767844bd34aba2be702105d0)
    step40 (by decide +kernel)

set_option maxRecDepth 28000 in
private theorem step42 : Nat.Prime 0x2ac6594d076a6203b4025074a5c4b4854f38cb474256360847579608be78d7749eb69c2ef9a1e75c56c1725366c77287e0c678cd5c4aabc2ab2f63af8b28bf64a10962febfeee07994f0dae647983e8d617f23d5544791ff66c742639fb64af316477ada857a403447230099ab2d22c57f778cf98c60572445757307a2386d9febb51 :=
  ec_sound (a := 0x2ac6594d076a6203b4025074a5c4b4854f38cb474256360847579608be78d7749eb69c2ef9a1e75c56c1725366c77287e0c678cd5c4aabc2ab2f63af8b28bf64a10962febfeee07994f0dae647983e8d617f23d5544791ff66c742639fb64af316477ada857a403447230099ab2d22c57f778cf98c60572445757307a2163089ebb51) (x := 0x13a7ad078b09acdcc834b47e98ed05cb5b862d9b2f89de64ad11553d39368dfdb053dc6baa782f20808276066e4078aa3c8edc4c8c6c1deacea872d782b3ec48d7fc70de952542d55c7041780f77a07979d566b4c13d9cd4bd5b3f4074e461848f4022482433f18a96388ecee06fae3337774cfaf649907c8fdf99430f95306ce3da)
    (y := 0x289b7c101da70188c2848c7fb5453c529c41a50437e2dce3dcb2a77a33b85d1926bf412b8b8d4c5fea19e26d6e3764fbf22efab758f876970f922eb718042083231dd74f030ec5e517ead969bcb1dbc4c42bf936b6e7f4516b5ba932375b4746764ba47bb902b930c4428961b3dcf9272858f181706e86baa9f4fe5ce1b30ce7d2c25) (hint := 0x5d94966fc0b83b15040cf7d800c5b43a2564b15c1322865de652c8f8a4f0262c37a4d5f886d0d1b3493aa58acc05bc5dd4859c987d894a72dba61b1a626da7e7d3c649aae59fed29524aa4962732ffe28d997b596005cb794479aebffaa57f0b84c6a6e4d75940be6d6945c6cc6d47335175559620869a362379ad32609d08dc40f3)
    step41 (by decide +kernel)

set_option maxRecDepth 28000 in
private theorem step43 : Nat.Prime 0x112875a2f7a3ce1601e17b71ba0f08b7a60e3d0831d268573139ae8f973fa6d1955c6dbefa0e3a9e18e63040f36fa24547d4b3812935ac48166389d01c0ffafe6c47276022097310d9f2fed2772d2d364be39e5bc268a21a8fcacc57cb33d99bc63ef366fd255bd006f1fc3a67a48b7ca131ef90d67609bf2a3d72b142fc6a5648ca19932eab1717cf :=
  ec_sound (a := 0xdf1906533cded26d61ee6eb1d902f92716546cfc2e3a33abca063a99f66f9722b7873247fa80fada50c83159084fed2f36cb2f4c6786bc46bdd8830cda6f8e3c7b1b9a52d30cae0c2bdc34adcd77b081d53e2b45460bc06efc1a32b522335cef8b6149a9368ab38a1010b93478c67cc9d5ac4b9ed2b06955abb08a959172ba3d8dbd514e4ec445ffd) (x := 0x486e4947791fa9e49bd54b274ede9a485345c71370804539164206b1da00d09102f153e1fb7fb7185fd2f196a272faf56e57680709359371560654e639050b40465e2b7a3bad61e9738c8bdcfb386e29e06e3bd1c3bc721077a7e72f70af42e43e72831ed48590c7f0276ac244cd39a33354501b67e3b8c7a7a191d44c241ae58b42fe4636b9f6df8)
    (y := 0xfed354a32b13dc88c0140bb5d750dc8a786dbc8dc5a77706ca3c987b77c3745133596e5701411673d0492678b9576603354166e5f435a9c1caeaee987b1ee07e383cb50ed356cc3bbb5390af8e905152f5bcb37b4da62bd97bd2f69db871a797c7b8032f7043f381c67b69f0389188163abdd9f6a353465e95cc17140bda4d05e44fcf288e917cf3f) (hint := 0xb7bb5fac67b17e5e18d036c48d6c82111e08f95c413326fdc0b384bd241f2b5f4466fd83f7670b9578d5c44af36f3dd68a493b30d7e3a5d131f5840185ca326d8fde1f86ff4e2b3bd0ec5a30b5ee9c011992f0684987f99e6f872864cc446a9837e6bd253f1f3d52e33f81d9a0398db63430dde7736d7d140ceb5d0227e6ab3ed00028ff02865326b)
    step42 (by decide +kernel)

set_option maxRecDepth 28000 in
private theorem step44 : Nat.Prime 0x25ef74164f8429a4a82886ed715d3d4609237af01e2732b0c6d587f17866bad3603a5aa43cdb75998b0ceeaf9a38d0c52cd044df911caae7618012b21e0b54ee8365510e8b2f95161a15f34f65bc7a00b6630d31a944135ea3a93b877f3a696f77a713bb46f8fb71ddd601b6d44d986e3764f2350ef0443e79eec933cae9ee75574f5fec392f484d2339 :=
  ec_sound (a := 0x10475e6a3be3f72535c5d78cf2b482bb2995929eb57b5b56c1745b11f0211ad7ab68c5dac65a5a5af2d389aa6168bc3b06331293c8341a89c879f8481395cee99c7bf2772385e470d61025e0001dbfe8a66d88e12fe8c2d3ed53aaaadfb0059916866d18c564c9519ba7cebc03e7a4c82dceb4cac693838155815b7d1c748f6ac1bb67135945ab79f1f2) (x := 0x183a12de32f86b7b06cb07c80edf11ea631c8df5c9266e24ffad0cb8cc8073446c5bc84bbb06d6cab43625c46f8a17b9173f6380640761e8d24fa3dcb9c91204e2eb226c72d95ea9ac8769c6ef95bb7ba233b45f9f8a08a830c29361c91514fba25c8f127caae6b75b676d6171c71a33fc9663b4d55f8911937c588309a8c09299a4769c66e65328e869)
    (y := 0x1e38d4d4f3ded24a3de93c4303ef1c2f9ac935bd135a93529633f4efadcfcafc49a32b801d5505178b162c95f3e48acd52b9d67380cb7ddd1772753f05600e41ef2fe9ca2a58629ee6ab89ffeece82caecb89f12c6d6d7aae1eb08a7358c35b5f888fe89fdfcf945db82581a2c5d8758fc98b43715cb5d3a082e48642b8c20efd45091ccece33cff826f) (hint := 0x5cde6fadfe7d85c22b6e5f5b531191e239a239b19a70049c568d18f24fef88f3c65baefd25064ed1a5461e5621a9eb5a7582aaf72a369b00d9ed9f3d1c1cc76d7185600f0809f9233816bf5ab0c05f816ad4f25581e73d2310b990e520a60028b9156aec7fcfdc8090f89f597cea13fe1e6c1f15041ecab5d1f96c0b7f185eee307703eae20b363aab)
    step43 (by decide +kernel)

set_option maxRecDepth 28000 in
private theorem step45 : Nat.Prime 0xde4b982d5f064a1bc999412764b842e91bee8c5c84e3edd583205ba104f7937c5460c5995ceec90a65ff8f24ee5aa891c9e3ba42825ccf7ac8fc4f087382e1467d4d23db730fecd9b28e2705d4f9ae05c4628aee9b18cfe546e5a72e4a1701653eb96308f1814aac51671c360cedbefd5148d4c09bf9b5b9439d58f07cf5740d5d057b5a566efe5ea4b02437098a39 :=
  ec_sound (a := 0xb91b6edc7c6fea1ecd16ccb5d81d027f3f345d2d722c94377e769628fb43c75e445745f909f5bc5a3ede30fa4a2f33ce6b2b461d66704494e7e71144723ca0e79f488c215b7b5a00ae8bd40db75f8c0a6547d301bc7d4481f55b4d2ff3083ecd9a748a4bb0e15079664f3a54a7395d1ab74950e00b1df93e31dbac0afe82e8a7671711e31eb1e56396707ebc67288d) (x := 0xc3920f0ea8bf43026917d994a67cbd8418260b7649eaa212c6540e388ef89813d2cc5361b5b7d13e750beef94c0607783e49154e15623c8f6df742eb3d1c5865b8b50278e54bad869e04b081ac6a90c33ce3b376b9166ba183dff3d05fc0115d1196e812073818c670805f7a07aa4d44020c228434e4b2be0cf44d6a0bd577c46e5e0069b4d9316ffded0258b890f6)
    (y := 0x57fb9af40ba5ef8d44af2f19ef04fe17ee0615f6f72b6b2c5b386b33503ca37ebc08c182f9285aeb6b2daf6f6cae6b00f7042aab08950bc263b3d21a9f8404e845a40a87aaa856c48a892b00d02550f08be0b9172b2d4f7f0a94181bd2c0fdd8678b5385493a1d2b7b12b07557a159940492c9243331b357611a77fc9a6a4b417922c6e19fc81f3d355e6389b30ba) (hint := 0x408cee0819fe1cb0b497c9b7fe007f4c87d19ad2738c9d7dc14bb2c434164544c146b4ffb5597cf41d21d3868560829915c96fd9d4163654fd6437e6aab9ccf8890d57566cd3548565713d8c74bf6b4896ba8f53dc13930d08abe5bda9ede758c45bec5f45b36edd7feb346882f6bb1e14da21649bb7b6e2a3878d8a50fab9c1da7edea52a7e125b2d368324045530)
    step44 (by decide +kernel)

set_option maxRecDepth 28000 in
private theorem step46 : Nat.Prime 0x18711c257ed8c5b4c03c5f575d1123042251aa919187dae91748efc4951a98688a40afbd8d777dac5f5ec0344337745f5c64cda07fd880c1c9720f81d4fb653f864f2b5963edeb22a225829bd4638298079839073f67d040756aa57d58dae24fffa5f4ce1ac6496a32d34538a952a16422004ff4a5c8eeab6f81d0a8e671c4a1e74b82ad8ba3f95a6421e690d070172a9300cc1 :=
  ec_sound (a := 0x7b6de911c62c1753057eb1b5c66332a3583fc8a91994765aeac11dfc822fc041ce9e3fc1a035776a26c74b5075779e378c4cbd4a71eb84211bc59b775e80da0c479e2face2eeb70cca470c549a24cc2fa4bde076ed279170c1bf9d8759ead1c26f5dcd475732f367db64616c305c2972fb22321cc241ab3c3669fa73a8641b530c51c4f971dbe6d70640899e6b66a3ecf32fa) (x := 0xe54401b02811e44ee72677be56807b995c7aeddee5392b6857869325ef806986d91548c25cb05e8af3d10ba135b29e19277e7feddcca6ecad85f82931d493205c68938278d786825280066d32bc7a602fa66ee521a4f1d61b7c26e5054c18401c7f3dd5fdaddaea76582145a8951bc1fdbbebd62e7528ee2d129feeebb6924123fc042bef8ff6d9ddce2b119fe26285c42e268)
    (y := 0xa9f513550eed78589e5709137166f8f06a61bae57d16ab9e756fb222eab843be10b15777d486b533d2a0d7f5599c228fd8db82564c3c8c3a51c040374859cf4ca370188e14ac1983b4b19dfca85e89b613f0c584ed5b1e3d068438736e393fbb427fdb7fad8e7ac779c0441895a8055b236770ac0632bd9c40030978280098939c844a83350d1544fef74e40bbdf88e9be05a) (hint := 0xc69ae376cbb6c40a80019839f23869bddae9f3bbbe3c856e599a85a1c51b8b4cbf18db8cc7859a2e4d23e9c7cf82f995e4b12e1bcc2d6cd8822ad0ddcf25a16f2423b083727d94023fa01250113f216c479b614837373b00edaa9a31c7c116aea54784873a284df27e35db9c95fdd8b56ae905db588788d198afc000053c44e0b645eb069d3f69030fe37763c52e7261f5cfef)
    step45 (by decide +kernel)

set_option maxRecDepth 28000 in
private theorem step47 : Nat.Prime 0x6b0502cac1cffb369f420b22b29309bf427772d7224b691af5d74543aa6fc21c25a2998f0caf2d0011e18d8ee7133a5500e1c2ede605c7e2272227e5a0bce543a0efaa728dec79aa5fdec1daed8755e48dc717280af28e00c13234d3b1872ca176310a6a4dfd93143e9dce23d2e8452c8d01f649bc8ca26b35ba7a977eb0a871d342352f6c6ecdaefc866d062313b7c25bc9f9d74323891 :=
  ec_sound (a := 0x3e557fbd8ac18d2ceaf7f698c106019d70e4c3c04e781208ee0732232be0027dbfdbbb9eb719f5713d0c5774c43c58c8a032dfdfd3a7cb8ae33d1484beb33a09ff66698e5ff10af734f83c29210f37a2b8b3796a5343e261198fb54a78c5c5948f895a0314e4ee1ea3cc7dacf21616d0d76c8e1503924b934c18e05d5823a01a1f2653f68fb7b9fc2f5bef297a55f8c27b8595c0923047d) (x := 0x281aeb3657ae19566a0d311200de1246e2fae46af2599e5c779920ece92bb48575e80267ae0be9fd472c2efc5a5df54c9abe44b8d378018ef7c1f3afab910af74bb9cde80848a677a1df7cea78ee5e348d823ecf4258642424a8afc2df74d8c8d27e2bdd0cda9bf4dfffc2f233aea3c5eb309da6d30808422d17fd34563bcc0d4d5ef3afa342d16637223828ae566bb8be93ece847d7fe1)
    (y := 0x3e8d0fa4d4907f9e21f83a365ab40560e7ea4c1be1c291690cb2a4cb7909f95550eed4ae12a3dab29e3240a44010c4f7f80a0c7c9eb936e5d5e829b27871d9b636c08e3159ca98cbe3cfb22194784b255354aae89174b057cd47545332034fb023c413adcc924e688a91181acb61f71bded659f003c9ea48ee4993deee011623e280e6d84507105041a02da6b0bb714e8ae987018176c41) (hint := 0x4cdc00ef27fd7b6a6ad0c58c5443d4850924985b472c7303d2d7e109fe3e7ed4ecad2dc265b456cf94b222008c0c9aa08d3b6c036f3c42956e41249202dcda430d6c622d092653b32b6d2e829a43e22e1ff644df2ca7a878cc5b561abd9ef71f2ea3301548b9a559db50234f62b507c63adc8c7baa8e9ed2eabf63b615bbb69f4dc99c68bfa4f16aaf9154d0b5cc9c1db14a897612bfe96)
    step46 (by decide +kernel)

set_option maxRecDepth 28000 in
private theorem step48 : Nat.Prime 0x4dfa743d4f424615d532419fad174fc1c7f26b67a6fe00140fad60adf00422c2a8576246a2370b84d9a25eee00fbc607df1a327a5b792ad5f00e854fb2e1363a7c7806726054062a544923d34bf9158021b57f2d7808e03575c3b2a8e3659aa170814d01510a1ccacd0c1b9e1a91783fdc7ff52fa4ab84366d6ea1f5364a3262221d87dd48d3f5d6cc08826e40d711c800e3a8ff356574b5626701 :=
  ec_sound (a := 0x281a70f778691b60042c54e17a7088fee773ebbfdf242237a77c797e81bcd459671beec2e27f59f7f355e896e9ab160c1e7902aa41342d5f09a42a67b62bf2ad4cb896995a00d0eac1377bae54264e86dcc17836c32f212a40310966094417108121fa8cd9fbb38251126a13923cbb782ec2c6dfe3f962d072fe4cb78d144d74630df39b4eb251532dccc9a093306f7152d87b4637b59f06dae314) (x := 0x207e484ac0d2c4db748893c7ece25ace267a75c3f01cabafe4d418346f89bf154a09dcc4037fe66501bdec329386e4717377efe202a8fea094c9046810d49277b811ab335e01a30e244683980d2a0759b383036dcfdda26a683bed17ae5c00344dc1221a75ea76c25a58c1dec8c8b7a48b9cd6cb77c61532466921a28bf2fe86d41a19a99d6528a2f51920b36745ceb2c63777fd48c7065067f5ff)
    (y := 0x19306baf7b0cda23288281baa0f1d26a21fba0e7403745ffccce23dffa143d13d96c19507661380ceb05b970471576a48dd6d851cc60592e8c8c81a171ea6e6abdf00cdd64ca4265d9e678eb8c9b9baa2dde01097c97a30fbb4d182bd2b3e7e9249b2d2309466c1589153b73e7e9af54fd24d6825218bb62c42cfadd3e63c7d369e3f76052666e6774a956465f2aade4ef1a84fe182481ef8c4921) (hint := 0x4a5f8f974d2e236430efe5a5454dc94b80c5bee63119cd37be715516ddc422efa5310eac593eeba631a120f327c978342e109119be01ccd48167a92309883b312e51889da21f0a1584fe4a6e2bf07c59bd0ffd2b6ebdaf716d42801a248686ac8233da6db8f95edc5219d9f4c06d62d20fa83fc006eab9d48d9827e358e1494613af5a64bad807ef103ac50507ec9eed4240f56dacd90c7f9f1d27)
    step47 (by decide +kernel)

set_option maxRecDepth 28000 in
private theorem step49 : Nat.Prime 0x80d8d6114df681ce13460a6ed70184c931618f7844edb22125e77abf6796d56fa4286362b608f408839b4adb43a0043701a449682d2535c77fa7fe46b092209aa3aa52a6fd2ad62ff144da32228804b500cb45dc498f178b770dc27cfd2364a41c2c18018e17e1570be519e1d437e4b9769fafca8d831cc4bc78d7f3bf6413cc775b44a93ca539e25e3d284713f56c4d6e481d3b014ba9081ac8f8cd :=
  ec_sound (a := 0x1ec1e3afb2e23311b1ec2a62c9f620fa2b17cf31f875bcb4274a39273f3f53b1d0b321e2609a1599744b4f3d9405d69f76190dff95f94b15c6fb5e6c5b39dcf075649c20f32c6a7caa2f32c5959c4fcae81abe2917e263c5409096c9e0531927a3902b1666c08f099a2efa4a390b12392042f1c183ccc9e789210f4ab5e966306057feb087c9bfd324f39a7277f4fb29dec2ad43238b08e89dc13c6a) (x := 0x350bf7a8032833350e756bc6f26215abc849e67375b17b122e6f506c903527c995e544eb6efbade851efee0dcfb563429c4e773b9ec37e2798b319fa669be0b96aadc2e17facea18266c5a9112d71c621324f6039a24ce3ef8b429bad0831a3021ee94a0eb7808d3ae3a4da99ee77ba8dc430d5568f92261463c42690b21cbeeeeea499ea53d7fc11c02290c58452040203fc0ea21a3c1350486a09d)
    (y := 0x1f476778fbdff66387b069623e8530033539c174897e8af050de510447ab6e8ed24c759574c2a69b7ed8c8a78898ca5863c63dbd91db93caf300b09d267b5ae0939972d8a96f012927bb117e58719fc3b3c884f5508787fe9b196f6c245bc182e15ddae0dfd9f1fe51859c18618c2b0ada66c3be0264daa6c61fc8718a01dee00cb43f9bc2ec28474f289abbe15548799b2584e7d21014325c3ea7e4) (hint := 0x7b2a981254f7f61502ce2e538c5147bf92fd5fc7d27d1018f4d0a9c79252093e408d6d25bc5387f064b788e27f0555887c4e398d710ffdf800e2a93a200784ef75e4c73a9ab17ca0ab2cbe63092041c056f1bc1596cda9b14d6867853dbec63417fe3437e3ed188bf1a985b2dd688a8bb0bbc30a0e6913d94489346151c544e18d29f6e3c297abdaca6eb93efd6360e035c0950b5ebb3145aabbb0c7)
    step48 (by decide +kernel)

set_option maxRecDepth 28000 in
private theorem step50 : Nat.Prime 0x9abcb84c3f2bd0ba38d6e67a7d1e12d8f1cd240b7d882cca176cb198207cdc7760aa1151a8bf575ad56da4281b0b978d2dacb18f5734030df4ef2a06e29805e54119bbea3e307e72e93d688f1789618c5b2c103246826e46ed3cd4d007c2f283cceb2c9239012a1a0a8d91326f6eb0c187ab1a5bbd8cde53ea4b4dc9d6b9f092f3f19097d1792b355a5d537d72486f10dcc0e17ffd55dd34c8ac555e088511d :=
  ec_sound (a := 0x4cee21aa5a423229928734c3c411ff59c464da491cb66bde72f04407681f845bdf93c506aeeab20dbde1445b3b4432f779d191b61c5d7120ea84e1c485e2e805de38004a32641361bf610de9291d55be3584413ddacd0620d6dd2952de41f82f7df32bf50e92384c33f2c29d2d2c649296be3fc20eb6e2be25d64ad60084c0b8703f04462e621018aa3eb786d7cc9474c5db6afd1caf7b2984c295fd9f44993) (x := 0x868a7a45ee30a5bb4186a1c2a265d39a6e3811d587eaa72335ea28021954975a8b0e9f39562c751aeeae44cf60a41b272ab522db07de3501b24b3994eb52d25a9bd706015b41a0701fed9b772781cbc03ff49e241bc0e226b77219c6c8aeaf99e5f2ffc06ae73a5e44c0590e3e9e809b111622bee4823636276b0ac7d9d1e27b54889d9773a7132e6f5b08c92d2e8f50cfaa39b9120093e675411849e6f67e9)
    (y := 0x2ad021bc894afac8a75c4c9be2c52dfaeeb27829e3920d71a8ccc8c46f6ea0840ed490265e92f9efc74657b246eb04d436a2af391a5d9c658cadd89b755b0877e1d4fe22e960318d79a159a4a1a3e08447962a610d964269d21e44eede4dfecaa4f17495b50fd8be0c842b7989858498fa28adb1e1ae83f5fb249b14e9bb684351e3bbb388df3a9bf948ef3ec6eac955e0a4762cac76e8f6ffe366cf2516cd3) (hint := 0x6808822b8fcbe6b90f04d2b18ec0efbb55235dd15b9308b90ec8807944e7fcd929d7c70331def8eb7be18fbb090af05553f9265df88a78d0812a43e4c57cc4615deb41d2d82cdd11c4625a9d48bcd5d77b455d9f9b4f12982b79fd4541e8a153bebe6264d6775ac215e601436b86441ef350eaa6897e48973ad3fc1534cd42d2975610aa55d64b59c623cc05eb86dad90809098d1b70bd36ec1efa928153f9d)
    step49 (by decide +kernel)

set_option maxRecDepth 28000 in
private theorem step51 : Nat.Prime 0x99116d8da7b5131959415d3381f562a0451dfa5549be1c84448ea1338aadbcc44feb388961de194c29743b33d77f8b923bc984cf40997d2572bc67fcf5532b244b4cabe2e863b35b6a966aada7c60bf5e79c0103dbaaa5a791ea4d0dd236d579963ba3bdd7766e3cecb5ef9505adbc14c42b65cfe865964a93ef1ae96d67dd86a8b1503b5aa848fd05c5cd534cf0723d81d8900a290f5af67f552a3cda299e8a6aab99689968f67a77 :=
  ec_sound (a := 0x6216828b3a61e7fb09fd131be52b5c57d6f0e4b4fb1cf4f368558709658133bccac6550799b2d28d6285919d39aa8ab171c047c1143dfeef020a0cea0f7627fc77e59f929e3996b427b64ef104ca9388c55e397710f07d9fef31efb4a4517e0ed9c7d5f79dbb6d7204c7d831dae34d178284786538d95a6002c0cb46ea094d204a4d5b42cd2ab143caca900bd1f6b4cdd4dd348234cb7c6e1adf591b1d7e02eab04fececc2d5741a9f) (x := 0x76c98cfda68ce879eaa0fe060717672db6faeb66107598e4117d86fb6e30feab71a8b7885b3f4beb32acbec8b5bc1aba6df1a870eb00d6ffa56e299a157e331476d871e6cffff0e94f9cabff3205a8c99f111b3423c9a174450128f40b0cae7e7333890dffebc3a64d9afef8bc430258f89bda5ff8917e9d5860581d8fc28a6835b3362d8f6d0f2c5242d7c028d12137ffcf0f1e96472e6240845db1597d1581613f54053ee056554c)
    (y := 0x1dcffc64d5e7929c35f82daefa1e82976cc9dd25bc01ccb289a3c3de27dc5934ac4ca78ff589bba159b1bda0715a14c9ada64d20f508aa5334859a0f39c5e62b0da4fdc23a205dca2406b611ba4c45d62867d6d2b8b5024a09670003a5ce4e0aecd79515f5f705b6d508f6dc2f5d26f42ba444d1760cee1950c993699e72ad751075014397f01c97e6bfdc04d9c42c84decb002fa3f3bffab81fc92894ddc781acbd1e915921d73920) (hint := 0x1d3302de8363182b2f529d3e018245202c70411b3358882fc3378cf5e692f0b70eb36fb176dc055adc9d6cc584183a4bf8957365f1a21b5899b1772d3722d92acdbe456857db40fff45ce77c3e6534ba1053bd1fb1c77f8c05313d2ebb5bcd264c738e3f7b0b4fd33dc288b2aff1a1c63b29010153022fdfb871aaa7551fcd005f90f8441304429d0dbdc08b90f60622663de5036ecc539b7829f5343e352ca3e22d53ac84a9c86c6d)
    step50 (by decide +kernel)

set_option maxRecDepth 28000 in
private theorem step52 : Nat.Prime 0x5619cd9fae55dabe4234c46cf91a077a26e0dccff97af00a66903aacfe01ba2e6cf44fcd470cee3ad751614d2937be8241a15ab4945656651089fa7e49fec8446a5b20afa2b814e36bf49c01ae5f66ba5247c092287ff13ba6c36eea184b45d2759145751ca2039676d0c16b0be118ca7c442471eaa5875ac25d91a5467fdbde2f41fc01928ffaafece8d411582381317babf760b6ef69fc42eeecfb647c9c68dec2eed30ebccfe2d57 :=
  ec_sound (a := 0x4e66f3d4936f5bf17096940c9c62d69cc0fd0a8559e0339eafa2039d4a4544ac61c9dadca31fcd80a2db1f867e554b2b53797c7049cc1ce166c916ef9478737a39b2ca4fa2747bed25cf3d659596c89a980fc7737b50424e46f6f1192c491e3ccfeedf8b92bd02b1ff92197a146a2b4f1c1647c007045ad7798c5c6a9f9f1853fded6e8660b6985803f72307d99868f24d62d41bf2f4cc12d383c591657667313ef2c5f8daeb16cad19) (x := 0xb45719410212c4f6df508c963cc5369a3af82295d8c7014b6d69be1d4a946adc12aefec9dfe23ff47653a8c3cef79beaf77f3ae749998f2061b9eecd42ca6b9610add5b9d9b954ad3eefada4fad6de8243f3b35a4ea40e7edb798d3dfeafd33ab4b9653785a2d79b15d89eb9a50a5d340b49e6692863aa75184e33dbc873e2cb3a1ddc94e0f95c74797e0a38b6c4b162a45847c6abc043f767bbffa3a70382ec550411354df8636710)
    (y := 0x113d36c95b1d838331dff9565b875761695ce41070e11420d64ec3137e991c9a7020c86ee9e153de024f2c020d4bbb9e80df21a9d438b7075133fd569d5360ef3ffb36fcdbba4ee516cbc35be066cde88c4fd5a380c669f5796314cce840884325a0bf9a53aef60bcd1714605b3ce6bfe63a3fe813be82c437a92c897962b1fe411d10a9baabeb0cab078ef3de26da9ef5a9c9d8fe02fc1a73da1bc5a26360132b7ef52eb3e3c4ff9b2) (hint := 0x2403da5cd1aabc80c7a458793060425d8c13132a0d0be052fc547077af0e7cc83118de0fedcbff3eab082f4adcabda60829f632e4c2608167cec6ba559e7d460033c9e45228b4d38068160e658878f373cdf74c2a41402d83cd024d648e7de6643863aedaeb0c88c3491bf720352318e91f6d434ad2840d36f528d65986d8f994fcf7f3bee18f6b61730f77a2b94f666931c9adaabc9e5008c4f495394710c8e33b925993d63d0859de)
    step51 (by decide +kernel)

set_option maxRecDepth 28000 in
private theorem step53 : Nat.Prime 0x238d09f49f5fdf80603ea11d9daf9517d9f706f4585ad8864f5eabd627260f1384c935463a86f10a6821104cb7d58e0770e0c33f8122910e9d3ef49f6e85f4c92da90de43d100151f1f660fd3ab3509ecd12b3dd693d0efd938d328e91da2bb213d3cb6514b1484a0e11e46d57581f71c3fa3086c243ac64c2e3697156cb779e4115bfae13dd3ef941e019ab75a98bb27451d9c77fc07eb428fc51ae178739733cae0b0e345995af5e5e9a01 :=
  ec_sound (a := 0x42c47632002e8c2f1c9d54aeca1099354ad8bc17819fe8688bd75804843f5cf9e3c0f7ed68441cc4841134298ebe414e8e4898bb1b0aeeb48ca04ea1b7880ab17bbf228dc5317650a0012fde53dfce9c82b7738630179cca4e4b5acbb712ca4be5b84c5251f678a0f197a1b44d6a145911015f247b0ca7429fbc2102fc56c1da073a66f91dcc22a1773156dd69205a589599b5d065ab8b11c98500cb07e9648356ada2fe12491bdc876cac0) (x := 0x98362862af40997d8b808e11bcb38eb649d9c9a1439733e45927f4b9a138f310e1f3a4a3e975d7bcf29ca2098e8ba25967d8f7b7cf05d6c18b40918d93e6ed266cb4acda184e15267100f77d8da6d43c5f7a22308bffc6d9182d245fa95e57fbd2bfa0a6409ed308beabad051725eedf8b1adfa0342a26ade0fd36865c78f1f86078b6c22c0ece79c18132bd28709bf19c8724feeb62e7fddac007504e1d75c2fdc4314061f16d68b13dc62)
    (y := 0x17ade0e40c93943f5bc9367ebf8cba8394f7f844b65a84999327595c2821894069533a5937f90628b120e654d3702f6bd346bdb7476bf11c3c7f5a9417c00807336bf038feabc77f374bfecb407c6436bf7ee1122aefba4df130f1f95e3ffba62db2ad01e83534850465cad3717d634e540fd6ab2d06023c311bdddc155a6d8366089ba55d7989e112764097f3098e7936486fe655a4bf6e411394e318aa226b84dec6ae713858d3c1aaba9e) (hint := 0xb391cd8b82375fe2585ae4c8b9654b4ff7c4ed892d8b1f74a1f32c29bbd789173d1d93b615c647a92d5b627cd0db35f6d0682390d2aa5e91b42fd4aa0decae7acbed7030b77da67121af15cd2078a5e95c95e0f45e3e397c7de1e1132b36051ace7632bc98760b721d6d7f19c084691359cff593137a40510ec12a8d29edd933803ee3387c1e4c069a995d3585a84f4898594a2c8db3b1e0794cd49e0ebe89c391f1a764eac890d06020d2d)
    step52 (by decide +kernel)

set_option maxRecDepth 28000 in
private theorem step54 : Nat.Prime 0x21bee07333480126db5b72ef1cadaa85a3e57b99efde3b877d56dd1c4729204f870afd91a98e16cce0d76278d27fb5d1102559554793cfb0df42c23355e9275af657782fa5f63140c8acde105eb83586bca8c0bb2ae4e9ee51f293bfab878018d83855aeb9d009dfb0aabade30c78bf51f834d3192a9ee2eff9545efb4a57a8921ec2bcd245840539af7a8f05c928cdd2a563c853a82ceb53d9f890d3fb8a2072426e1cba3a95396c91079a64b :=
  ec_sound (a := 0x21bee07333480126db5b72ef1cadaa85a3e57b99efde3b877d56dd1c4729204f870afd91a98e16cce0d76278d27fb5d1102559554793cfb0df42c23355e9275af657782fa5f63140c8acde105eb83586bca8c0bb2ae4e9ee51f293bfab878018d83855aeb9d009dfb0aabade30c78bf51f834d3192a9ee2eff9545efb4a57a8921ec2bcd245840539af7a8f05c928cdd2a563c853a82ceb53d9f890d3fb8a2072426e1cba3a95396c84659a64b) (x := 0x136802856f96a94bc3d4e24e09d9b11db6f17fc10b8c369372b3c82e9bd9e00df2765d14a7ead0e0ad32d64277f789acd80e45d265f7641adac423a510ed405a91c362d2aa2aef316e13cf1579b8b65f4918f8bb0654963834616cd8d7fe29b08fe2a127e4b9d172ed4102c21db91a7283c1f3490ad13cf93b3c5df5929b4dc144b8fdfb791ecc8d1281c7745f2ceaa1c8bd47c56ad1ef9dabd6b383bc2bfbf0c7f47d137daf336a25367979b3)
    (y := 0x121c3485f51f9f10c9d7fe6a1ff6682ecf283d420aa6879b76c243a829e635575f3385d2b0b92566249f9be464eaba493c33c10a692940aa270138576f9dd0ac716bfae4092610d7f7ed97fe768d90adc59190cec581aa19cedb187e3f2160cfcbc9fbafc316d3ffe23ef4b5e847ad8fca9b47a602910f74d942a79a3a409a5fa0ac8d8bf345c3f35854c919815ebf82c015eedb61772799413230f57d36bf5491ce9dc85d0ec4fb06570e134c) (hint := 0xe46ef99ebef6f7033479019e5f2d141edf71cd5103770c6898d12b1af898f5ec69ed7f1252f401dcdf345499b1fbbef55f80a32f2778d7633b5ceab022585fb25c2045ee2cacce5e81b76eb06df6aef15eff8bc9a7a64f5f0f59cb192b8392e731c5d26baa4970a3f6a909ee928bbf7a208e15a36370933f1675805e38029599519b729c5375f27197be65113e1b1620738d1036d2a2a5112b5727d84c808339f3d201986d40c372c44112598)
    step53 (by decide +kernel)

set_option maxRecDepth 28000 in
private theorem step55 : Nat.Prime 0x41093dd204f4e53843015ea193e532834ebe6515cca8ebfa3f2f48625fa4e2a544e2ce709a26373119d319679aaee107ca7dfb0abad27e6580474905afb23838ee82d340d479592c3ac02878cc8c44288bd7ba70b7caec59e91ce43239cfd09bc4424325c1832ae8880161aadb65872a493589c0512c8ba9f5ad5db2728d1c3d74ee4129467d74fcb8257d1e00126919cc8a0b59aa5a40c7dd122f0a59b042724a37e3f86ef93cc2cadc08c524f491 :=
  ec_sound (a := 0x26aa50fec5dc70e1a565720369c66c773c8f7b7161bbba202341f62d1d7ee61cf40d702ea546473fcda2dde59b1c28f8abb376840c813c069c4a1f3dc97674e553a0fea2e866abb3dd8c969623393e21b7dd86a442a6c1168436d4f8eaf066ca6f2cdaf71cc3a716699003b3643622dd3e13cea661d5ee69e294909492a15e78636ef170aafff4b5e2fc719f73e59c6d7955d196bf03b0d0fd736d451f062a02e1917d518bf1b27dca47ffda396455) (x := 0x2f7535393b2b860092088755f8666348c883a339a16e2742f4ee4926b08933f096532cb9ccd785ff2f9950518ae5caf747a1e00450527524af72ceb2880efc34dc5c285f98bb2a282deb6153fd0724a2fcfda9bc53654f814436d675f4e23ef55cf9dce1a7af2fdfc54bb1b090fde664a79f405d2ef360f76f5c1402e26dcab489b00d2d30f2f4b796219b28f3ec00eae57268a3d198e5d605862a745441c252794971d36edf7dbc397f7cb15e0eec)
    (y := 0x38489ae3d7f85047db77c922a5f142184ac7de6300455a1ab92bb135b918e1425c9634fa224074b02ff51fa8b20a0b078311c57b53a7be974e3ef1ab3ba4a7cb965d4a777e36d999560b1c5bcaaa03c10a62da468395763a1b18030709474df3dbd54fd1e001232d0e6d808dfa63f709e4a82c446dbfeb8341f8790b513af3574adc240ab18a565f7b64f4acd1fb86e2d24edd615ee68de052b909d57782f20af1f13367931db981ac91c894b558b4) (hint := 0xa1ae7ea8ebdc833a1d9766bae0d2c1bfbe3d6c58c6b42bdfdff9211ecb5a3a272d5840abb324b76af95e72183301a8798610eb81e049d48ff99ad76566d5d896a2b0a99134563a268dbc5239fdce0892d750428ebd49850c97a9f636aed00af5b5198396b8cffee0f91729c5ee25d003e649612b17187c0b80383401cfa4fa6d9258caf28b8f68dcccf4760d149d56199e3e8e01f040ec722905d68706d8360ac33bde4e93c8414e422f8733a17c4)
    step54 (by decide +kernel)

set_option maxRecDepth 28000 in
private theorem step56 : Nat.Prime 0x15f17e3bbc6c20d6db9b964dc44674eb0db17d5b3aed7e9e8f11940c310541f8831e06673e02a4df311699b254d0c12d00f24193bec8c5657f280d434b27c1b835796406ffb071764c5295a7c203d37f2e2ee987c803177eeb0bfdd084e240d21b9d058e95caeeb88e6463dc5ab73eb4b7e1255231c3f58f05d296298931d018dfe140922cb5c5276c538e6595682b4b50afebfe3d9cc0381f873d8acecae54142daef6182789c9c77f5aa682ecf2ecaf :=
  ec_sound (a := 0x124387c4f3f54c1b67704a7a1d4703fdfaa2eff48938f26a5ec4bc7b8414e78a25248bd7722cdca6ff206bf84462cf08276784b2f9188456efdaae59d2e6ec25017bab76c428c3b1655faf06903cea5801da584685156d42ff863d80b6f3dbfa7b53d5edce88e0f721a0b057c04286cc8e1f0d78436ec2773712feacba7150f43fd40b6049a930fe401f03de782fdddc19bfb2d7042848c5bbcfeeba151a77c598df7be3fa6950904dc900f3ebec510) (x := 0xc5897ca9cf38926d07198412219a34e59782476d4d0edf846172f5bcfd3775ded2310c48a24fa55b436529093f444350ea62d801edf4a189c49a843ae0f7ed486a4487921f218f45c0e007e9a554829b1648a06a063adc81ad4d5269ff4cb43b3797b78b5ff238b8ac7369db02b5dc80677ce4bb644c4de27776d430618b3a7bc6803c8cd7c550c6f9b943fded40014406ecaf8f53c82fb986d018c95f7e64dff87ac50cfcf4b77b8bd9bf03f0f2960c)
    (y := 0xb0e2a572775dc43442aa6cd17d52f3a4ef14bb0661aa2d296f4d74a4b0195d4bd24d96eb963a1e1eb4ecf6746668be627c4bc0a1410db223487ba2e3279f72dec1ab0ef7474ddd511cd0ae7ae539fea01c90e5b516e7e352c6fe0db212b9ae3cb8a95a76eebcc37b22991143dcfc08a6d7aeedfdd007afb069b047710407366b0db462fb125d93e942076821cf17020c2a79a48eeb6a9a7dc5dfa0f917894319c4f585094c8a22140f1977ca2d355836) (hint := 0x14ba11cd5b560238b8b6ed02264b783b32661d5cd245fb3f5d041d7241731c57ff242ca04f467b5bf37240ff73c3fde1b90b76b9fc74f5e063026ac4dc420b2c1f6882af1ec9eb9b7a5815846a6b5e73e6551ec36c7785b9392aaf56db222f0ecb121184834742587ac30eec97c9bc177c55295dd71002f7fba5971e906bd605c609b40ce3d6a54bd727207210f302369ab2896fbb26b95138acdd5c564e73a6262e72bd74c4ef28dcf5978f9234b6011)
    step55 (by decide +kernel)

set_option maxRecDepth 28000 in
private theorem step57 : Nat.Prime 0x1459eb39a8a7a3f4b857996834a9df2e13935de5751e89c8b8056cb19de257ff7681f96638f0b5ab22e7366a0ed84e8a4a92c51cad006469344404edd0a8b5591e12fe89432374b540fa2daf10679795ef89d1788c77f9a5381934500f7f7a45614c920c2d517af2974705ea7f63737d74d1d7fdb18a7222d61610d211390d610b2fba581e5dcfdd67b105acc67d91e4b688c101b244c5f3e546a71448614e67fa1df84310d09072f4144b10606666a982898a03 :=
  ec_sound (a := 0xf490d0e22dcc6918b9df1c06956a41df0b2e72a6fedb9025270164d12fe20c7d59bad126f6810a175023985ff4dc002e7ff456713ecc378957ec8c25f0e5b0a80724ef72c2bfe1b0ec056b8ad95197a5566d8d7a82160654f612777104e9b046e2dd4be63c8d7fae98140b3942cc4e658be6b2c9147aa05baa16bfae05ce1244769cdb9a55f5cef1904378800aff65b5cbc450be5ba512617d592dfd1bcf07208351c5bad82a5db53a52d7f69fba23cacb8d63e) (x := 0xde355f9d0025b8cbcc5dbbb52b00c0092861296abbcd8469a99f7923c8805897fe334311c9ba85b681858e41865660cf09d42378e003d94be6b9ba45c94554e67590cd384b488fc0466386953b15ef46784496014acc37bd1f96c7478c23c5c2441fa696a27fe8423a2ca000dcb8db1078bc4f0fea94c41dd6ac728cc82821912f5076248c2db0d2aff5d3b878f16f2ad46f4cb5fc3aca244ed8888cf95e6acf3472916636691c17cf7eadb3cf215c5938c5c98)
    (y := 0x4ab9e611927853aeddb23a08fa73c84ae1ef9b699c2bc57ecdb17b01a95578012b880ca12b4b0256f47dae4436435d30c4c80f89062ab3aaf5f0abfc607b7fbe30eb2b867be143080bec03f122ba20b312542b1d324ee57b520f7081b2921762f0eda0fc86467c64f2a446149522ee850e665639957f2d1dad76136d6ef6d64c64217877cbd324d25707034d635bff47cfb1abc09ddb07bdfbdae4dbff0db0cd51d3008b6d6e38079dd3fdfb63f65c9bcaceb5c) (hint := 0x281d1c8c6edc5033681d6bd1dca43fbd8b076bc27bf5d31ec5ece75ed543119a31e04067e470165545c22453d2700d160e03f59dccc90c7c3687369c54b0a3218421ca2806390c770d6b073c3b08c6a8f18e5deeb2eacb8590a9f7d7b7ae40b1bfafc51ebd914d7d1f2fb07ad25af219d74463b5ef37c7c2432ccded8331c64ce5facdd1625199e32c4ecb2e133aaa0ccfa057e236bfb2ba3a97d7eceff07706975d077811623f1a86b8f1ee3f74dd7fdc10246)
    step56 (by decide +kernel)

set_option maxRecDepth 28000 in
private theorem step58 : Nat.Prime 0x2efd6a1e3e892a91b08ecb0659f0e57e6c54f80228ff05d4c1dd0e6acf72b87caa89b47065a2d10667f3e964bbccb2c05095883ce8f772d7e51cb97d761339d1076f8d53c053e29ded4a65f14199a041c277aff71e1d981bda5a393f6e6ffe4a73141c46f8776078fa509146a78f271df3abad6b1abcfca7bba424bb67ecb62a9c9278d4f73d919fca5b17e5dddc471a11d6ecf3dee226341459da2d9614bf1d0c053057931c844833ff8b8c03652ff1bc6bbe9ccbd5 :=
  ec_sound (a := 0xb55c865bce09b320eb967f19c87c6a87ae80583265aa893739437191892b015af823d4494c01849a31015d4d6cb8d2cab64ee8850c64909661db4ce51de9bde401efb1adac51821772861cfc48a6b6ac3cf7d6ec8e4a66b490817111369cef01f8d1eb3958d43344c105997f5b101c8106c43c9adb16db023313465bd3b6dc068d689ba7eca83ef49aa4cc8d525070292879b216696fe769544d0a8af2c87d834cc6df898d7d9f27fa6a12656b39c41d707ec52956b) (x := 0x2d855bd7fb7e3e998faf83be0cab48a544184f4f4fcdb6d4424539903c1f0db5002f2cc1701aa8c9093c8e106eab089ef2d3535614c241ef4331ec90cfe7bf13884e79824be879ce9181bd7d29fb436152d5cb82a5ec776fc7be20d7d6a8ea7c18000513dd561b9838a9164f9d8bcf98eb0fa77990310e671c357852625a88e3be27f0430fc041f56a8d15019c8408d915b92a66ba4b5d360e55c15c7a2fbdd96f8544181857d5151d4cfa07db55f5c095e0e8cb681c)
    (y := 0x2a70a88718d4f1903c972d2f500a2b572de2ca8989cd5d0b6f88e776dcf7dc881107042548833d9a68a9d1ff9f115ae313279f4feb9457631a905a12785112cd7c9905518a6c6ad7e08f0bfd1f75b2842c79fdf520de6df9a656845673be52d460c1940989767e1688c6c5d4a66a3943037a32e4db7f530f18834ac8ca81112cd6618e290964de8e6937bd4ed469a52868ef8156a78de55628616d438d973495a78c8e8639085e1831da787502feafc087a9c11d2397) (hint := 0x223c0cfc239a5a558b71c93dd0dc588b3c014d6175b6c57e32f786c79adcd4d661173fa8d81d96bb89ffacebe7578a200539a74fa26c8396b48fd3fa3c208291ea3d05f5eb376b2c27c3c1584c2213289f81b3b2278c00c37f8aa4cee5e1f1fc2c432223b3c1717183f498875a5749627fdcd6a21b8a24b729cd276e2774b63a028011e5146b0fc56c3540b439ef99230544dd68d157239a92e21eaa238f3b1c4509c090c0fdfecffc0f452b9e4d6a4450f93e4b84af)
    step57 (by decide +kernel)

set_option maxRecDepth 28000 in
private theorem step59 : Nat.Prime 0xbbf5a878fa24aa46c23b2c1967c395f9b153e008a3fc1753077439ab3dcae1f2aa26d1c1968b44199fcfa592ef32cb01425620f3a3ddcb5f9472e5f5d84ce7441dbe354f014f8a77b52997c50666810709debfdc7876606f6968e60379160f7cc95778dc0d72e61c8d906a62c5b493cdcd8c0168dd6892807da4b3b258f3272771823e87a549d19c58249891838c1ae862fdac2391105cabf79863550500685d17b7ad38bfe3b16a48ae5f6d23023bf748a9a938c549 :=
  ec_sound (a := 0x0) (x := 0x357d551355c386d65197bb9b102ec381d11bc70aa10bd544e6c9366dd2cb1739a0ac6200eee084e075c8ad0eb3fd251bcd9f2e3acc6f6f8a923f1c5e08c72d5ad666c63c98b61d21cad80d8d44a3dfbac98fc8f0c41a62c7ea18a5d91d927ba6ee9a896e385ec615fa5bf5ced75d9c76c43819651817a76fa2b4ef48a92aa2666c86d1b09c1e277652a9ae8f09b3da50cf826ab964466139b447f846f672248ddcd98652239d7cdcd8b2ed894e4bdf8467651bdbc656)
    (y := 0x3063aa209909fb27098c2e78afea6fbd60411e323ff78a294579b83e1867fd9f442fb6ffe4c0d7973bb6b7b7b2254758f4210dff1d5b7312150924782809254c46141d11b83ee131c7c88132f0b57704016ebc31ae178c63e0e75d90057423234854a8d6de80df0116bf9ac5af7c9879eb57eb001fb6ec3f712f925127fafed89e4eaf5e3d2de8b3527b69e3c112d569bc3216186342ce0ad15f124b8d4b35d7c458e60473f8f9836f0d474ca6a06bc60c90b29c0b3d) (hint := 0xb6cef7d23c5c2ce057a57e1e180d660a36df879e0df69829bf6da57aea8271e382000e17fdb71709ac86c93736f842b66aff216da61089a1051cac24bf5c098c10677ef15a1e88c954e17683b6093b10ceac5a710b72022860070cfa61bbdf6a6dd17c80afec60c51c5d9bb156cb5997a2322e835826c226632e5ee194e9c7b2b1004908dba012cfbb37f3f7ed46f23610e0d9444b40fa060ca996aa42f85c25faef86dcee724aa96732d7f0ddf3ee2a2657a7a6bfed)
    step58 (by decide +kernel)

set_option maxRecDepth 28000 in
private theorem step60 : Nat.Prime 0x153534a056b2b8a1cfc1af3eb5594678df7a68e4d1ad971ff5ffd3f6acd2bd5e5765187888960ae3a39dd1a328eaabc2caafc0d78e485c95a0b73df5c0d4b0048456260990ba3619cba1a24d522e10cb6f21ae328e50c2d6858e473a3704f889e993b9a238090eb6f4775c4cd975e9f3cbc05ca0e5b87ad86df5b00df2ee19a6b65761103afe9cc3ccd772d1dffc5fb5d82243136b360fb9bad9c12c5bf68e0a10a330a78f851c3f292ab2c2ed1ccae00e40a5a8aed5cbab27e9 :=
  ec_sound (a := 0xde88478aa90c669c1a965e316471325d4b0a3d9c916c3ed501d2e7c32514e2a95c118ae678b0129856fd5b5d2cd49fadaa42ebb686f7653fb1c4c8bd8aaa5574d513f5eb5af2cf756848b5c029592c770af174066999121b3b9f94aba7f833bbddc29500add1ca649d22020e4e4e27f54e8da9972f8b3674b2526f9a48c2b864ab34c712280e678a455370a06ccf2301eec2da97708eba1195871915eca631c1fc424043072bd574eddc0582288542268cbcb3e31326791b58d) (x := 0xbe7bb14583e4378ae8b090e0798140abc35490b02ec191d1fa38a744da0b7eae1cb007debb931b99c0d129a1fad20214c727bf72e6ea78ed5df6cc97aeaec51f59e65c84254846653f054e81ad2e6687295080eade3a0c93152c13a2efa28243bd7c6005b0663d7ab2fd6b66825f003a8e3ebf4c6dd98c7557921e4edc21bab9cbae5c5021d349cc2e310b86c3ad0498e696130ed65923dfbdfe6115942a36aeadd09368ff8d9545824b7ac355d826225c3a5df7387c65d53ec)
    (y := 0x65e38e5a2f122341546fe5827142fe95934577be56f94f90bea51fd72fcf1adb754a59d41c8049d1fba0be8f39437415ff88da57c202d8f29a4485cbf79f48ea0872efad46caab8c67b9dcf320de4452b3a95c04bb69c86d06bb985d57cba1e6a70a95f0d414bb91effb992da14e20b7d003a469809616e22d354aaef581721c315c4e06240e1966526f3cae3a659f3b61c3f3386f3987cc30340a56bcb739a5706458d56968c2e1a39ffee12db9795249155c4a84f190cfe52) (hint := 0x1358e965ff8897f77e7575d915e5f0fc69f4e91b626f5966d6351cbcd2a5132649c62e81adc6abebb723be7b5e134bbeb081ebee71791f5aa811eec545fe78865513f963f76a372d289dee6fdbde09d8668581ca77c98c5adf5ef78b4af6b9a72734a6b1aa672c6d55ba1972766c86796be92b17927b55045f0fe62ff451280fd53a93aa49bdb61b2766f50301eb76ab7e1ce987d1bfe7a47b6deeab9e87f9294286d38666d8a066f43934eccdce41d451c38a3863cc39c55d5e)
    step59 (by decide +kernel)

set_option maxRecDepth 28000 in
private theorem step61 : Nat.Prime 0x2044cd0905253a7d265718d4ab73707cefa6d3b4c50a8fd58180c2f380f2da547b0b20d68476e63d43c4057b90c82947d95928bd2ead7150b2037513bfa7336715712d2f673e8b1379e184eadfe985eb3d9e06fd1039733d29163d253578a1aa00712c30dc259232348ab820b34fd989c2ec75faf573a91ab96dff85785e1f5064f4a8a649cdeb71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71b29 :=
  ec_sound (a := 0x2044cd0905253a7d265718d4ab73707cefa6d3b4c50a8fd58180c2f380f2da547b0b20d68476e63d43c4057b90c82947d95928bd2ead7150b2037513bfa7336715712d2f673e8b1379e184eadfe985eb3d9e06fd1039733d29163d253578a1aa00712c30dc259232348ab820b34fd989c2ec75faf573a91ab96dff85785e1f5064f4a8a649cdeb71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c68ce3b29) (x := 0x74465779cfc6de3c239d2f9e63c919181e83bc19c2f2397598813f5df021542ec21a29d684c18df9df205f91e02c496f9ae101f44cbb35f186438a7958cc482a9326855d57bcce59ab0a0910ed3747747d3329bffdec4363106a61d27fc76a9e00d66f83324ae4b0f3e3ae99973a6fc8c514e613afdb687ef3bd2cea2734cbfe33b12688e292bba690197b1e4ba900e7b429d0e6868058b65a638376d985c338149e661c9caabbbb7a12cb01192aba95e871724795aacbb4bb9211112e6b13877)
    (y := 0x5d310b631d8bc806c3db1b254a3142bc5503b8a42fbf3dab49624f03256d103da73305211cb21f052e8bc40013abae643c82c35621040f12aace0052b0bc1c5ae04c1480a15b0c2b78d8315a8a6db4809fd7189fce190f5c5bc512907cf47fd9ee329008d149f40309560ce17c0729d76248de1590fbc90e6cca77827f7c12a2d0d59d81b11fe84618fef8ce087ebb0712abab4a4ecb2ac694d367e2884f76a85bf00b949bbe90736f86d675ed8a3b9319af28c547b60a3427c536d17c8b7114e) (hint := 0x3653a95791c177efc56b7b7b27b3a5d15527cdba8848371b7caa6a2d70222345a0373754a540beb9588c171386572abf78dd75d9c1c937858aec7dd7af438929356eeb790de67b3916ec2956cbc844277d69f952ce230eb717d1555d44a05e7e20154024bc8ba1023c2ef15dc284b33af274a5c759e5ec1de38270e8ff27078e99d091cdbeb9e7fe2dea3e626f9decc5cabadcf1dd4115de4c870aadc72070a2c34d2e5902bc68b1623e7a96b21299ab90dc6853b668443a4e00699e89f6a246d)
    step60 (by decide +kernel)

end Prefix449

set_option maxRecDepth 8000 in
theorem OMA.solution : OMA.R_oeis_a113889_R1_H1_R1.H2 := by
  refine ⟨461, by decide, ?_⟩
  have h449 : Nat.nth Nat.Prime 86 = 449 := by
    rw [← (show Nat.count Nat.Prime 449 = 86 by decide +kernel)]
    exact Nat.nth_count (by decide : Nat.Prime 449)
  change Nat.Prime (OMA.S_oeis_a113889.prefixed 461 (Nat.nth Nat.Prime 86))
  rw [h449]
  exact Prefix449.step61

/- License for the Hex ECPP portions adapted above.

                                 Apache License
                           Version 2.0, January 2004
                        http://www.apache.org/licenses/

   TERMS AND CONDITIONS FOR USE, REPRODUCTION, AND DISTRIBUTION

   1. Definitions.

      ’License’ shall mean the terms and conditions for use, reproduction,
      and distribution as defined by Sections 1 through 9 of this document.

      ’Licensor’ shall mean the copyright owner or entity authorized by
      the copyright owner that is granting the License.

      ’Legal Entity’ shall mean the union of the acting entity and all
      other entities that control, are controlled by, or are under common
      control with that entity. For the purposes of this definition,
      ’control’ means (i) the power, direct or indirect, to cause the
      direction or management of such entity, whether by contract or
      otherwise, or (ii) ownership of fifty percent (50%) or more of the
      outstanding shares, or (iii) beneficial ownership of such entity.

      ’You’ (or ’Your’) shall mean an individual or Legal Entity
      exercising permissions granted by this License.

      ’Source’ form shall mean the preferred form for making modifications,
      including but not limited to software source code, documentation
      source, and configuration files.

      ’Object’ form shall mean any form resulting from mechanical
      transformation or translation of a Source form, including but
      not limited to compiled object code, generated documentation,
      and conversions to other media types.

      ’Work’ shall mean the work of authorship, whether in Source or
      Object form, made available under the License, as indicated by a
      copyright notice that is included in or attached to the work
      (an example is provided in the Appendix below).

      ’Derivative Works’ shall mean any work, whether in Source or Object
      form, that is based on (or derived from) the Work and for which the
      editorial revisions, annotations, elaborations, or other modifications
      represent, as a whole, an original work of authorship. For the purposes
      of this License, Derivative Works shall not include works that remain
      separable from, or merely link (or bind by name) to the interfaces of,
      the Work and Derivative Works thereof.

      ’Contribution’ shall mean any work of authorship, including
      the original version of the Work and any modifications or additions
      to that Work or Derivative Works thereof, that is intentionally
      submitted to Licensor for inclusion in the Work by the copyright owner
      or by an individual or Legal Entity authorized to submit on behalf of
      the copyright owner. For the purposes of this definition, ’submitted’
      means any form of electronic, verbal, or written communication sent
      to the Licensor or its representatives, including but not limited to
      communication on electronic mailing lists, source code control systems,
      and issue tracking systems that are managed by, or on behalf of, the
      Licensor for the purpose of discussing and improving the Work, but
      excluding communication that is conspicuously marked or otherwise
      designated in writing by the copyright owner as ’Not a Contribution.’

      ’Contributor’ shall mean Licensor and any individual or Legal Entity
      on behalf of whom a Contribution has been received by Licensor and
      subsequently incorporated within the Work.

   2. Grant of Copyright License. Subject to the terms and conditions of
      this License, each Contributor hereby grants to You a perpetual,
      worldwide, non-exclusive, no-charge, royalty-free, irrevocable
      copyright license to reproduce, prepare Derivative Works of,
      publicly display, publicly perform, sublicense, and distribute the
      Work and such Derivative Works in Source or Object form.

   3. Grant of Patent License. Subject to the terms and conditions of
      this License, each Contributor hereby grants to You a perpetual,
      worldwide, non-exclusive, no-charge, royalty-free, irrevocable
      (except as stated in this section) patent license to make, have made,
      use, offer to sell, sell, import, and otherwise transfer the Work,
      where such license applies only to those patent claims licensable
      by such Contributor that are necessarily infringed by their
      Contribution(s) alone or by combination of their Contribution(s)
      with the Work to which such Contribution(s) was submitted. If You
      institute patent litigation against any entity (including a
      cross-claim or counterclaim in a lawsuit) alleging that the Work
      or a Contribution incorporated within the Work constitutes direct
      or contributory patent infringement, then any patent licenses
      granted to You under this License for that Work shall terminate
      as of the date such litigation is filed.

   4. Redistribution. You may reproduce and distribute copies of the
      Work or Derivative Works thereof in any medium, with or without
      modifications, and in Source or Object form, provided that You
      meet the following conditions:

      (a) You must give any other recipients of the Work or
          Derivative Works a copy of this License; and

      (b) You must cause any modified files to carry prominent notices
          stating that You changed the files; and

      (c) You must retain, in the Source form of any Derivative Works
          that You distribute, all copyright, patent, trademark, and
          attribution notices from the Source form of the Work,
          excluding those notices that do not pertain to any part of
          the Derivative Works; and

      (d) If the Work includes a ’NOTICE’ text file as part of its
          distribution, then any Derivative Works that You distribute must
          include a readable copy of the attribution notices contained
          within such NOTICE file, excluding those notices that do not
          pertain to any part of the Derivative Works, in at least one
          of the following places: within a NOTICE text file distributed
          as part of the Derivative Works; within the Source form or
          documentation, if provided along with the Derivative Works; or,
          within a display generated by the Derivative Works, if and
          wherever such third-party notices normally appear. The contents
          of the NOTICE file are for informational purposes only and
          do not modify the License. You may add Your own attribution
          notices within Derivative Works that You distribute, alongside
          or as an addendum to the NOTICE text from the Work, provided
          that such additional attribution notices cannot be construed
          as modifying the License.

      You may add Your own copyright statement to Your modifications and
      may provide additional or different license terms and conditions
      for use, reproduction, or distribution of Your modifications, or
      for any such Derivative Works as a whole, provided Your use,
      reproduction, and distribution of the Work otherwise complies with
      the conditions stated in this License.

   5. Submission of Contributions. Unless You explicitly state otherwise,
      any Contribution intentionally submitted for inclusion in the Work
      by You to the Licensor shall be under the terms and conditions of
      this License, without any additional terms or conditions.
      Notwithstanding the above, nothing herein shall supersede or modify
      the terms of any separate license agreement you may have executed
      with Licensor regarding such Contributions.

   6. Trademarks. This License does not grant permission to use the trade
      names, trademarks, service marks, or product names of the Licensor,
      except as required for describing the origin of the Work and
      reproducing the content of the NOTICE file.

   7. Disclaimer of Warranty. Unless required by applicable law or
      agreed to in writing, Licensor provides the Work (and each
      Contributor provides its Contributions) on an ’AS IS’ BASIS,
      WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or
      implied, including, without limitation, any warranties or conditions
      of TITLE, NON-INFRINGEMENT, MERCHANTABILITY, or FITNESS FOR A
      PARTICULAR PURPOSE. You are solely responsible for determining the
      appropriateness of using or redistributing the Work and assume any
      risks associated with Your exercise of permissions under this License.

   8. Limitation of Liability. In no event and under no legal theory,
      whether in tort (including negligence), contract, or otherwise,
      unless required by applicable law (such as deliberate and grossly
      negligent acts) or agreed to in writing, shall any Contributor be
      liable to You for damages, including any direct, indirect, special,
      incidental, or consequential damages of any character arising as a
      result of this License or out of the use or inability to use the
      Work (including but not limited to damages for loss of goodwill,
      work stoppage, computer failure or malfunction, or any and all
      other commercial damages or losses), even if such Contributor
      has been advised of the possibility of such damages.

   9. Accepting Warranty or Additional Liability. While redistributing
      the Work or Derivative Works thereof, You may accept and charge a
      fee for acceptance of support, warranty, indemnity, or other liability
      obligations and/or rights consistent with this License. However, in
      accepting such obligations, You may act only on Your own behalf
      and on Your sole responsibility, not on behalf of any other Contributor,
      and only if You agree to indemnify, defend, and hold each Contributor
      harmless for any liability incurred by, or claims asserted against,
      such Contributor by reason of your accepting any such warranty or
      additional liability.

   END OF TERMS AND CONDITIONS

   APPENDIX: How to apply the Apache License to your work.

      To apply the Apache License to your work, attach the following
      boilerplate notice, with the fields enclosed by brackets ’[]’
      replaced with your own identifying information. (Don't include
      the brackets!)  The text should be enclosed in the appropriate
      comment syntax for the file format. We also recommend that a
      file or class name and description of purpose be included on the
      same ’printed page’ as the copyright notice for easier
      identification within third-party archives.

   Copyright [yyyy] [name of copyright owner]

   Licensed under the Apache License, Version 2.0 (the ’License’);
   you may not use this file except in compliance with the License.
   You may obtain a copy of the License at

       http://www.apache.org/licenses/LICENSE-2.0

   Unless required by applicable law or agreed to in writing, software
   distributed under the License is distributed on an ’AS IS’ BASIS,
   WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or
   implied. See the License for the specific language governing permissions and
   limitations under the License.

-/
