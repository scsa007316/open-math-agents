import OMAReductions.R_wp_kusner_conjecture_R2_H2_R1
open Bool (and_eq_true)
open Finset (card_univ mem_univ mul_sum sum_add_distrib sum_comm sum_congr sum_const sum_ite_eq' sum_le_sum sum_mul sum_mul_sum sum_nonneg sum_sub_distrib univ)

/-!
A distance-six grid embeds in a binary cube by six nested cuts per
coordinate. On centered vectors the Gram operator of the complete cut
system is three times the identity. Each coordinate therefore has
operator norm squared at most three. We bound its trace strictly below
six using a weighted sum of its six columns. At 2d+1 points the
total centered trace is exactly 6d, giving a contradiction.

For a cut with smaller side of size s the diagonal bound reads
s(m-s) ≤ 3m, with m odd. Thus s ≤ 5. We use weights 0,2,3,4,4,4
for s = 0,...,5. The finite check eliminates m algebraically, so
the argument applies in arbitrary dimension.
-/

namespace SixCuts

private def left (x : ℕ) := if x ≤ 5 then x else 0
private def right (x : ℕ) := if x ≤ 5 then 0 else 11 - x
private def size (x : ℕ) := left x + right x
private def wt (x : ℕ) := if size x = 0 then 0 else min 4 (Nat.add (size x) 1)
private def gram (x y : ℕ) :=
  Nat.mul (Nat.mul (wt x) (wt y)) (Nat.add (min (left x) (left y)) (min (right x) (right y)))

/-- With u the sum of small-side counts and v their sum of squares,
a trace at least six implies m (u - 6) ≥ v. The second comparison
excludes that range by the weighted column inequality
m (g - 3 c₂) ≤ (l - r)². All operations here are on natural numbers. -/
private def test (a b c d e f : ℕ) : Bool :=
  let sum6 := fun p : ℕ → ℕ =>
    Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (p a) (p b)) (p c)) (p d)) (p e)) (p f)
  let u := sum6 size
  let v := sum6 fun x => Nat.mul (size x) (size x)
  let l := sum6 fun x => Nat.mul (wt x) (left x)
  let r := sum6 fun x => Nat.mul (wt x) (right x)
  let c₂ := sum6 fun x => Nat.mul (wt x) (wt x)
  let g := sum6 fun x => sum6 (gram x)
  Nat.ble u 6 || Nat.blt
    (Nat.add (Nat.mul (Nat.sub u 6) (Nat.add (Nat.mul l l) (Nat.mul r r))) (Nat.mul v (Nat.mul 3 c₂)))
    (Nat.add (Nat.mul v g) (Nat.mul (Nat.sub u 6) (Nat.mul (Nat.mul 2 l) r)))

private def upto (p : ℕ → Bool) : ℕ → Bool
  | 0 => p 0
  | n+1 => upto p n && p (n+1)

private def pairs (e f : ℕ) :=
  upto (fun d => upto (fun c =>
    upto (fun b => upto (fun a => test a b c d e f) b) c) d) e

-- The code runs through 0,...,5 on the small side and 6,...,11
-- on the complementary side. Check the nondecreasing sextuples
-- in separate blocks to bound the memory used by kernel reduction.

theorem ckd1 (ν0 : _) (ν1 : _) (h : upto (fun e => pairs e ν0) ν1 = true := by decide +kernel) :
    upto (fun e => pairs e ν0) ν1 = true := h

private def block0 := ckd1 0 0
private def block1 := ckd1 1 1
private def block2 := ckd1 2 2
private def block3 := ckd1 3 3
private def block4 := ckd1 4 4
private def block5 := ckd1 5 5
private def block6 := ckd1 6 6
private def block7 := ckd1 7 7
private def block8a := ckd1 8 6
theorem ckd2 (ν0 : _) (ν1 : _) (h : pairs ν0 ν1 = true := by decide +kernel) :
    pairs ν0 ν1 = true := h

private def block8_7 := ckd2 7 8
private def block8_8 := ckd2 8 8
private theorem block8 : upto (fun e => pairs e 8) 8 = true := by
  rw [upto, and_eq_true]
  refine ⟨?_, block8_8⟩
  rw [upto, and_eq_true]
  refine ⟨?_, block8_7⟩
  exact block8a
private def block9a := ckd1 9 6
private def block9_7 := ckd2 7 9
private def block9_8 := ckd2 8 9
private def block9_9 := ckd2 9 9
private theorem block9 : upto (fun e => pairs e 9) 9 = true := by
  rw [upto, and_eq_true]
  refine ⟨?_, block9_9⟩
  rw [upto, and_eq_true]
  refine ⟨?_, block9_8⟩
  rw [upto, and_eq_true]
  refine ⟨?_, block9_7⟩
  exact block9a
private def block10a := ckd1 10 6
private def block10_7 := ckd2 7 10
private def block10_8 := ckd2 8 10
private def block10_9 := ckd2 9 10
private def block10_10 := ckd2 10 10
private theorem block10 : upto (fun e => pairs e 10) 10 = true := by
  rw [upto, and_eq_true]
  refine ⟨?_, block10_10⟩
  rw [upto, and_eq_true]
  refine ⟨?_, block10_9⟩
  rw [upto, and_eq_true]
  refine ⟨?_, block10_8⟩
  rw [upto, and_eq_true]
  refine ⟨?_, block10_7⟩
  exact block10a
private def block11a := ckd1 11 6
private def block11_7 := ckd2 7 11
private def block11_8 := ckd2 8 11
private def block11_9 := ckd2 9 11
private def block11_10 := ckd2 10 11
private def block11_11 := ckd2 11 11
private theorem block11 : upto (fun e => pairs e 11) 11 = true := by
  rw [upto, and_eq_true]
  refine ⟨?_, block11_11⟩
  rw [upto, and_eq_true]
  refine ⟨?_, block11_10⟩
  rw [upto, and_eq_true]
  refine ⟨?_, block11_9⟩
  rw [upto, and_eq_true]
  refine ⟨?_, block11_8⟩
  rw [upto, and_eq_true]
  refine ⟨?_, block11_7⟩
  exact block11a
private theorem certificate : upto (fun f => upto (fun e => pairs e f) f) 11 = true := by
  rw [upto, and_eq_true]
  refine ⟨?_, block11⟩
  rw [upto, and_eq_true]
  refine ⟨?_, block10⟩
  rw [upto, and_eq_true]
  refine ⟨?_, block9⟩
  rw [upto, and_eq_true]
  refine ⟨?_, block8⟩
  rw [upto, and_eq_true]
  refine ⟨?_, block7⟩
  rw [upto, and_eq_true]
  refine ⟨?_, block6⟩
  rw [upto, and_eq_true]
  refine ⟨?_, block5⟩
  rw [upto, and_eq_true]
  refine ⟨?_, block4⟩
  rw [upto, and_eq_true]
  refine ⟨?_, block3⟩
  rw [upto, and_eq_true]
  refine ⟨?_, block2⟩
  rw [upto, and_eq_true]
  refine ⟨?_, block1⟩
  exact block0
private theorem extract {p : ℕ → Bool} {n : ℕ} (h : upto p n = true)
    {i : ℕ} (hi : i ≤ n) : p i = true := by
  induction n with
  | zero => simpa [show i = 0 by omega] using (show p 0 = true from h)
  | succ n ih =>
    rw [upto, and_eq_true] at h
    rcases hi.eq_or_lt with rfl | lt
    · exact h.2
    · exact ih h.1 (by omega)

private theorem numeric (z : Fin 6 → ℕ) (hz : Monotone z) (hb : z 5 ≤ 11) :
    let u := ∑ i, size (z i)
    let v := ∑ i, size (z i) * size (z i)
    let l := ∑ i, wt (z i) * left (z i)
    let r := ∑ i, wt (z i) * right (z i)
    let c := ∑ i, wt (z i) * wt (z i)
    let g := ∑ i, ∑ j, gram (z i) (z j)
    u ≤ 6 ∨ (u-6)*(l*l+r*r) + v*(3*c) < v*g + (u-6)*(2*l*r) := by
  have h := extract (extract certificate hb) (hz (show 4 ≤ (5 : Fin 6) by decide))
  unfold pairs at h
  have h3 := extract h (hz (show 3 ≤ (4 : Fin 6) by decide))
  have h2 := extract h3 (hz (show 2 ≤ (3 : Fin 6) by decide))
  have h1 := extract h2 (hz (show 1 ≤ (2 : Fin 6) by decide))
  have h0 := extract h1 (hz (show 0 ≤ (1 : Fin 6) by decide))
  rw [test, Bool.or_eq_true, Nat.ble_eq, Nat.blt_eq] at h0
  simp only [Fin.sum_univ_six]
  exact h0

/-- Record the smaller side of each threshold, keeping the original order. -/
private def code (m t : ℤ) : ℕ := if 2*t < m then t.toNat else 11 - (m-t).toNat

private theorem bounds (m t : ℤ) (hm : 7 ≤ m) (ho : m % 2 = 1)
    (hv : m*t - t*t ≤ 3*m) :
    (2*t < m ∧ t ≤ 5) ∨ (m < 2*t ∧ m-t ≤ 5) := by
  by_cases h : 2*t < m
  · left
    refine ⟨h, ?_⟩
    by_contra! bad
    nlinarith [mul_nonneg (show 0 ≤ m-2*t-1 by omega) (show 0 ≤ t-3 by omega)]
  · right
    refine ⟨by omega, ?_⟩
    by_contra! bad
    nlinarith [mul_nonneg (show 0 ≤ 2*t-m-1 by omega) (show 0 ≤ m-t-3 by omega)]

private def cov (m t u : ℤ) := m * min t u - t*u
private def signed (x : ℕ) : ℤ := (left x : ℤ) - right x

private lemma cov_code (m t u : ℤ) (ht : 0 ≤ t ∧ t ≤ m) (hu : 0 ≤ u ∧ u ≤ m)
    (bt : (2*t < m ∧ t ≤ 5) ∨ (m < 2*t ∧ m-t ≤ 5))
    (bu : (2*u < m ∧ u ≤ 5) ∨ (m < 2*u ∧ m-u ≤ 5)) :
    let a := code m t
    let b := code m u
    cov m t u = m * ((min (left a) (left b) : ℕ) + (min (right a) (right b) : ℕ) : ℤ)
      - signed a * signed b := by
  have aux (v : ℤ) (h : 0 ≤ v ∧ v ≤ m)
      (b : (2*v < m ∧ v ≤ 5) ∨ (m < 2*v ∧ m-v ≤ 5)) :
      (2*v < m ∧ (left (code m v) : ℤ) = v ∧ (right (code m v) : ℤ) = 0) ∨
      (m < 2*v ∧ (left (code m v) : ℤ) = 0 ∧ (right (code m v) : ℤ) = m-v) := by
    unfold left right code
    split_ifs <;> omega
  dsimp only [cov, signed]
  push_cast
  rcases aux t ht bt with ⟨_,hl,hr⟩ | ⟨_,hl,hr⟩ <;>
    rcases aux u hu bu with ⟨_,hl',hr'⟩ | ⟨_,hl',hr'⟩ <;>
    rw [hl,hr,hl',hr'] <;> simp only [min_def] <;>
    split_ifs <;> grind

private lemma finish (m : ℤ) (hm : 0 < m) (u v l r c g : ℕ)
    (h : u ≤ 6 ∨ (u-6)*(l*l+r*r) + v*(3*c) < v*g + (u-6)*(2*l*r))
    (hu : u ≤ v)
    (hg : m * (g : ℤ) - ((l : ℤ)-r)*((l : ℤ)-r) ≤ 3*m*c) :
    m * u - v < 6*m := by
  by_contra! hn
  have h6 : 6 < u := by
    by_contra! le
    have hl : (u : ℤ) ≤ 6 := by omega
    nlinarith [mul_nonneg (sub_nonneg.2 hl) (show 0 ≤ m-1 by omega)]
  have hp := h.resolve_left (by omega)
  have hp' := (Nat.cast_lt (α := ℤ)).2 hp
  push_cast [Nat.cast_sub h6.le] at hp'
  have hpos : 0 < (g : ℤ) - 3*c := by
    by_contra! hle
    nlinarith only [hp', mul_nonpos_of_nonneg_of_nonpos (Int.natCast_nonneg v) hle,
      mul_nonneg (show 0 ≤ (u : ℤ)-6 by omega) (sq_nonneg ((l : ℤ)-r))]
  linarith only [hp', mul_le_mul_of_nonneg_left hg (show 0 ≤ (u : ℤ)-6 by omega),
    mul_le_mul_of_nonneg_right (show (v : ℤ) ≤ m*(u-6 : ℤ) by linarith) hpos.le]

/-- Every chain of six nested columns has centered trace less than six. -/
private lemma trace_bound (m : ℤ) (hm : 7 ≤ m) (ho : m % 2 = 1)
    (t : Fin 6 → ℤ) (ht : Monotone t) (hr : ∀ i, 0 ≤ t i ∧ t i ≤ m)
    (hop : ∀ w : Fin 6 → ℤ, (∑ i, ∑ j, w i*w j*cov m (t i) (t j)) ≤
      3*m*∑ i, w i*w i) :
    (∑ i, cov m (t i) (t i)) < 6*m := by
  have b (i : Fin 6) := bounds m (t i) hm ho (by
    simpa [Pi.single_apply, cov, ite_mul, mul_ite] using hop (Pi.single i 1))
  let z := fun i => code m (t i)
  have mono : Monotone z := by
    intro i j hij
    have := ht hij
    have bi := b i
    have bj := b j
    dsimp [z, code]
    split_ifs <;> omega
  have hb : z 5 ≤ 11 := by
    have := b 5
    dsimp [z, code]
    split <;> omega
  have h := numeric z mono hb
  have he (i j : Fin 6) := cov_code m _ _ (hr i) (hr j) (b i) (b j)
  have hd (i : Fin 6) : cov m (t i) (t i) =
      m * (size (z i) : ℤ) - (size (z i) : ℤ)*size (z i) := by
    rw [he]
    change m * ((min (left (z i)) (left (z i)) : ℕ) + (min (right (z i)) (right (z i)) : ℕ) : ℤ)
      - signed (z i) * signed (z i) = _
    simp only [min_self, size, signed, Nat.cast_add, left, right]
    split <;> push_cast <;> ring
  simp_rw [hd]
  rw [sum_sub_distrib, ← mul_sum, ← Nat.cast_sum]
  have hv : (∑ i, (size (z i) : ℤ)*size (z i)) =
      ((∑ i, size (z i)*size (z i) : ℕ) : ℤ) := by push_cast; rfl
  rw [hv]
  refine finish m (by omega) _ _ _ _ _ _ h (sum_le_sum fun i _ =>
    Nat.le_mul_self _) ?_
  let w (i : Fin 6) : ℤ := wt (z i)
  have key (i j : Fin 6) : w i*w j*cov m (t i) (t j) =
      m * (gram (z i) (z j) : ℤ) -
      (w i * (left (z i) : ℤ) - w i * right (z i)) *
      (w j * (left (z j) : ℤ) - w j * right (z j)) := by
    rw [he]
    dsimp [w, z, gram, signed]
    push_cast
    ring
  have hw := hop w
  simp_rw [key, sum_sub_distrib, ← mul_sum, ← sum_mul] at hw
  push_cast
  simpa only [w, sum_sub_distrib, ← mul_sum, ← sum_mul] using hw

variable {α : Type} [Fintype α] {d : ℕ}

private lemma centered (c f : α → ℤ) (hc : ∑ x, c x = 0) :
    (∑ x, ∑ y, c x*c y*(f x-f y)^2) = -2*(∑ x, c x*f x)^2 := by
  have e (x y : α) : c x*c y*(f x-f y)^2 =
      (c x*f x^2)*c y + c x*(c y*f y^2) - 2*((c x*f x)*(c y*f y)) := by ring
  simp_rw [e, sum_sub_distrib, sum_add_distrib, ← mul_sum,
    ← sum_mul, hc]
  ring

private def EqualDist (B : Fin d → Fin 6 → α → ℤ) :=
  ∀ x y, x ≠ y → (∑ i, ∑ j, (B i j x - B i j y)^2) = 6

private lemma swap {ι κ : Type} [Fintype ι] [Fintype κ] (f : ι → κ → α → α → ℤ) :
    (∑ i, ∑ j, ∑ x, ∑ y, f i j x y) = ∑ x, ∑ y, ∑ i, ∑ j, f i j x y := by
  simp_rw [← Fintype.sum_prod_type' (f := fun i j => ∑ x, ∑ y, f i j x y)]
  rw [sum_comm]
  apply sum_congr rfl
  intro x _
  rw [sum_comm]
  simp_rw [Fintype.sum_prod_type]

/-- Polarization of the distance matrix on the zero-sum subspace. -/
private lemma frame (B : Fin d → Fin 6 → α → ℤ) (he : EqualDist B)
    (c : α → ℤ) (hc : ∑ x, c x = 0) :
    (∑ i, ∑ j, (∑ x, c x*B i j x)^2) = 3*∑ x, c x^2 := by
  classical
  have entry (x y : α) :
      (∑ i, ∑ j, c x*c y*(B i j x - B i j y)^2) =
      c x*c y*6 - if y = x then 6*c x^2 else 0 := by
    simp_rw [← mul_sum]
    by_cases h : y = x
    · subst y
      simp
      ring
    · rw [if_neg h, he x y (Ne.symm h), sub_zero]
  have q : (∑ i, ∑ j, ∑ x, ∑ y, c x*c y*(B i j x - B i j y)^2) =
      ∑ x, ∑ y, (c x*c y*6 - if y = x then 6*c x^2 else 0) := by
    simp_rw [← entry]
    exact swap (fun i j x y => c x*c y*(B i j x - B i j y)^2)
  simp_rw [fun i j => centered c (B i j) hc] at q
  simp only [← mul_sum, sum_sub_distrib, ← sum_mul, hc,
    mul_zero, zero_mul, sum_ite_eq', mem_univ, if_true, Finset.sum_const_zero] at q
  linarith

/-- Complete the square against the six columns of a single coordinate. -/
private lemma block (B : Fin d → Fin 6 → α → ℤ) (he : EqualDist B)
    (i : Fin d) (w : Fin 6 → ℤ) (c : α → ℤ) (hc : ∑ x, c x = 0) :
    2*(∑ x, c x*(∑ j, w j*B i j x)) ≤ (∑ x, c x^2) + 3*∑ j, w j*w j := by
  have le := Finset.single_le_sum
    (f := fun k => ∑ j, (∑ x, c x*B k j x)^2)
    (fun _ _ => sum_nonneg fun _ _ => sq_nonneg _) (mem_univ i)
  rw [frame B he c hc] at le
  have e : (∑ x, c x*(∑ j, w j*B i j x)) = ∑ j, w j*(∑ x, c x*B i j x) := by
    simp_rw [mul_sum]
    rw [sum_comm]
    exact sum_congr rfl fun j _ => sum_congr rfl fun x _ => by ring
  rw [e]
  have h : (∑ j, 6*(w j*(∑ x, c x*B i j x))) ≤
      ∑ j, ((∑ x, c x*B i j x)^2 + 9*(w j*w j)) :=
    sum_le_sum fun j _ => by nlinarith only [sq_nonneg ((∑ x, c x*B i j x)-3*w j)]
  rw [sum_add_distrib, ← mul_sum, ← mul_sum] at h
  linarith

private lemma variance (B : Fin d → Fin 6 → α → ℤ) (he : EqualDist B)
    (i : Fin d) (w : Fin 6 → ℤ) (m : ℤ) (hm : m = Fintype.card α) (hp : 0 < m) :
    let y := fun x => ∑ j, w j*B i j x
    m*(∑ x, y x*y x) - (∑ x, y x)*(∑ x, y x) ≤ 3*m*∑ j, w j*w j := by
  intro y
  let s := ∑ x, y x
  let c := fun x => m*y x-s
  have hc : ∑ x, c x = 0 := by
    simp [c, sum_sub_distrib, ← mul_sum, s, hm]
  have h := block B he i (fun j => m*w j) c hc
  have h1 (x : α) : c x*(∑ j, m*w j*B i j x) = m^2*(y x*y x) - s*m*y x := by
    have hsum : (∑ j, m*w j*B i j x) = m*y x := by simp [y, mul_sum, mul_assoc]
    rw [hsum]
    dsimp [c]
    ring
  have h2 (x : α) : c x^2 = m^2*(y x*y x) - 2*s*m*y x + s^2 := by dsimp [c]; ring
  have h3 (j : Fin 6) : m*w j*(m*w j) = m^2*(w j*w j) := by ring
  simp_rw [h1, h2, h3, sum_add_distrib, sum_sub_distrib,
    ← mul_sum, sum_const, card_univ, nsmul_eq_mul, ← hm] at h
  apply le_of_mul_le_mul_left _ hp
  dsimp [s] at h
  linarith

private lemma operator_bound (B : Fin d → Fin 6 → α → ℤ) (he : EqualDist B)
    (i : Fin d) (w : Fin 6 → ℤ) (m : ℤ) (hm : m = Fintype.card α) (hp : 0 < m)
    (t : Fin 6 → ℤ) (h1 : ∀ j, ∑ x, B i j x = t j)
    (h2 : ∀ j k, ∑ x, B i j x*B i k x = min (t j) (t k)) :
    (∑ j, ∑ k, w j*w k*cov m (t j) (t k)) ≤ 3*m*∑ j, w j*w j := by
  let y := fun x => ∑ j, w j*B i j x
  have hy : ∑ x, y x = ∑ j, w j*t j := by
    unfold y
    rw [sum_comm]
    simp_rw [← mul_sum, h1]
  have hy2 : (∑ x, y x*y x) = ∑ j, ∑ k, w j*w k*min (t j) (t k) := by
    unfold y
    simp_rw [sum_mul_sum]
    rw [sum_comm]
    refine sum_congr rfl fun j _ => ?_
    rw [sum_comm]
    refine sum_congr rfl fun k _ => ?_
    rw [← h2, mul_sum]
    exact sum_congr rfl fun x _ => by ring
  refine le_trans (le_of_eq ?_) (variance B he i w m hm hp)
  change _ = m*(∑ x, y x*y x) - (∑ x, y x)*(∑ x, y x)
  rw [hy, hy2, sum_mul_sum]
  simp_rw [mul_sum, ← sum_sub_distrib]
  exact sum_congr rfl fun j _ => sum_congr rfl fun k _ => by unfold cov; ring

private def bit (a : Fin 7) (j : Fin 6) : ℤ := if a.val ≤ j.val then 1 else 0

private lemma binary_distance (a b : Fin 7) :
    (∑ j, (bit a j-bit b j)^2) = |(a.val : ℤ)-b.val| := by
  revert a b
  decide +kernel

private lemma total (B : Fin d → Fin 6 → α → ℤ) (he : EqualDist B)
    (hb : ∀ i j x, B i j x^2 = B i j x)
    (m : ℤ) (hm : m = Fintype.card α) :
    (∑ i, ∑ j, cov m (∑ x, B i j x) (∑ x, B i j x)) = 3*m*(m-1) := by
  classical
  have local_sum (i : Fin d) (j : Fin 6) :
      (∑ x, ∑ y, (B i j x-B i j y)^2) =
      2*cov m (∑ x, B i j x) (∑ x, B i j x) := by
    simp only [sub_sq, hb, sum_add_distrib, sum_sub_distrib,
      ← mul_sum, sum_const, card_univ, nsmul_eq_mul, ← hm,
      ← sum_mul, cov, min_self]
    ring
  have entry (x y : α) : (∑ i, ∑ j, (B i j x-B i j y)^2) =
      6 - if y = x then 6 else 0 := by
    by_cases h : y = x
    · simp [h]
    · rw [he x y (Ne.symm h), if_neg h, sub_zero]
  have eq := swap (fun i j x y => (B i j x-B i j y)^2)
  simp_rw [local_sum, ← mul_sum, entry] at eq
  simp only [sum_sub_distrib, sum_const, card_univ, nsmul_eq_mul,
    sum_ite_eq', mem_univ, if_true, ← hm] at eq
  linarith

private lemma grid_bound (m : ℤ) (hm : m = Fintype.card α) (hd : 3 ≤ d)
    (hs : m = 2*(d : ℤ)+1)
    (a : α → Fin d → Fin 7) (he : EqualDist (fun i j x => bit (a x i) j)) : False := by
  let B := fun (i : Fin d) (j : Fin 6) (x : α) => bit (a x i) j
  let t := fun i j => ∑ x, B i j x
  have hp : 7 ≤ m := by omega
  have hr (i j) : 0 ≤ t i j ∧ t i j ≤ m := by
    constructor
    · exact sum_nonneg fun x _ => by unfold B bit; split <;> norm_num
    · calc
        _ ≤ ∑ _ : α, (1 : ℤ) := sum_le_sum fun x _ => by unfold B bit; split <;> norm_num
        _ = m := by simp [hm]
  have mono (i) : Monotone (t i) := by
    intro j k hjk
    exact sum_le_sum fun x _ => by unfold B bit; split_ifs <;> omega
  have meet (i j k) : ∑ x, B i j x*B i k x = min (t i j) (t i k) := by
    rcases le_total j k with h | h
    · rw [min_eq_left (mono i h)]
      exact sum_congr rfl fun x _ => by unfold B bit; split_ifs <;> omega
    · rw [min_eq_right (mono i h)]
      exact sum_congr rfl fun x _ => by unfold B bit; split_ifs <;> omega
  have hl (i : Fin d) : (∑ j, cov m (t i j) (t i j)) < 6*m :=
    trace_bound m hp (by omega) (t i) (mono i) (hr i)
      (fun w => operator_bound B he i w m hm (by omega) (t i) (fun _ => rfl) (meet i))
  have hn : (univ : Finset (Fin d)).Nonempty := ⟨⟨0, by omega⟩, mem_univ _⟩
  have hh := Finset.sum_lt_sum_of_nonempty hn (fun i _ => hl i)
  have ht := total B he (fun i j x => by unfold B bit; split <;> norm_num) m hm
  unfold t at hh
  rw [ht, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at hh
  rw [hs] at hh
  linarith

open OMA.S_wp_kusner_conjecture

private theorem six_grid {d : ℕ} (hd : 3 ≤ d) (S : Finset (Fin d → ℝ))
    (hs : S.card = 2*d+1)
    (hgrid : ∀ p ∈ S, ∀ i, ∃ z : Fin 7, p i = z.val)
    (he : ∀ p ∈ S, ∀ q ∈ S, p ≠ q → l1dist p q = 6) : False := by
  choose a ha using fun (x : S) i => hgrid x.val x.property i
  apply grid_bound (S.card : ℤ) (by simp) hd (by exact_mod_cast hs) a _
  intro x y hxy
  have h := he x.val x.property y.val y.property (fun e => hxy (Subtype.ext e))
  unfold l1dist at h
  simp_rw [ha x, ha y] at h
  simp_rw [binary_distance]
  exact_mod_cast h

end SixCuts

theorem OMA.solution : OMA.R_wp_kusner_conjecture_R2_H2_R1.H2 := by
  intro n S hs _ hgrid he _
  exact SixCuts.six_grid (by omega) S hs hgrid he
