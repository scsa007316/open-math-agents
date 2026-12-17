import OMAStatements.S_oeis_a325804
import Mathlib

-- Problem: A325804: Positions of nonzero terms of Product_{k=0..floor(log_2(n))} (1 + A004718(floor(n/(2^k)))).
-- Upstream: formal-conjectures statements/oeis-a325804.lean:0 (declaration OMA.S_oeis_a325804.main)

/-! Write A = A004718 and Z(m) for f(m) ≠ 0. For m ≥ 2, f(m) = (1 + A(m)) f(m/2), so Z(m) says that no
binary prefix of m has A-value -1; appending a 0 maps A to -A and a 1 maps A to A + 1. Hence
Z(2m) iff A(m) ≠ 1 and Z(m), and Z(2m+1) iff A(m) ≠ -2 and Z(m) (m ≥ 1); A never vanishes on Z \ {0}.
Successor of x in Z: x = 0 gives 1. If x = 2^(L+1) - 1 (all ones) the next element is 3*2^L, since every
number in between starts with the binary prefix 10 and A(2) = -1. Otherwise x + 1 = 2^j (2q+1) with q ≥ 1, so
q is a prefix of x; if A(q) ≠ -2 then x + 1 is in Z; if A(q) = -2 every number in (x, (q+1) 2^(j+1)) has
the prefix 2q+1 with A(2q+1) = -1, and (q+1) 2^(j+1) is in Z, because A(m) ≤ -2 forces Z(m+1) with
|A(m+1)| ≥ 2 (induction on m). So every gap is 1 or 2^j + 1, the terms of A094373. -/

namespace OMA.P_oeis_a325804

open OMA.S_oeis_a325804 PowerSeries

private lemma A_zero : A004718 0 = 0 := by
  rw [A004718]
  simp

private lemma A_even (m : ℕ) : A004718 (2 * m) = -A004718 m := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp [A_zero]
  · rw [A004718, dif_neg (by omega), if_pos (by omega), Nat.mul_div_cancel_left m two_pos]

private lemma A_odd (m : ℕ) : A004718 (2 * m + 1) = A004718 m + 1 := by
  rw [A004718, dif_neg (by omega), if_neg (by omega), show (2 * m + 1) / 2 = m by omega]

private lemma A_one : A004718 1 = 1 := by simpa [A_zero] using A_odd 0

private lemma f_zero : f 0 = 1 := by simp [f, A_zero]

private lemma f_one : f 1 = 2 := by
  simp [f, A_one]

private lemma f_rec (m : ℕ) (hm : 2 ≤ m) : f m = (1 + A004718 m) * f (m / 2) := by
  unfold f
  have h1 : 0 < Nat.log 2 m := Nat.log_pos (by norm_num) hm
  have hlog : Nat.log 2 m = Nat.log 2 (m / 2) + 1 := by
    rw [Nat.log_div_base]
    omega
  rw [hlog, Finset.prod_range_succ', pow_zero, Nat.div_one, mul_comm]
  congr 1
  refine Finset.prod_congr rfl (fun k _ => ?_)
  rw [pow_succ', ← Nat.div_div_eq_div_mul]

private lemma Z_rec (m : ℕ) (hm : 2 ≤ m) : f m ≠ 0 ↔ A004718 m ≠ -1 ∧ f (m / 2) ≠ 0 := by
  rw [f_rec m hm, mul_ne_zero_iff]
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨fun h => h1 (by rw [h]; norm_num), h2⟩
  · rintro ⟨h1, h2⟩
    exact ⟨fun h => h1 (by linarith), h2⟩

private lemma Z_even (m : ℕ) (hm : 1 ≤ m) : f (2 * m) ≠ 0 ↔ A004718 m ≠ 1 ∧ f m ≠ 0 := by
  rw [Z_rec _ (by omega), A_even, Nat.mul_div_cancel_left m two_pos]
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨fun h => h1 (by linarith), h2⟩
  · rintro ⟨h1, h2⟩
    exact ⟨fun h => h1 (by linarith), h2⟩

private lemma Z_odd (m : ℕ) (hm : 1 ≤ m) : f (2 * m + 1) ≠ 0 ↔ A004718 m ≠ -2 ∧ f m ≠ 0 := by
  rw [Z_rec _ (by omega), A_odd, show (2 * m + 1) / 2 = m by omega]
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨fun h => h1 (by linarith), h2⟩
  · rintro ⟨h1, h2⟩
    exact ⟨fun h => h1 (by linarith), h2⟩

private lemma Z_half (m : ℕ) (h : f m ≠ 0) : f (m / 2) ≠ 0 := by
  by_cases hm : 2 ≤ m
  · exact ((Z_rec m hm).1 h).2
  · rw [show m / 2 = 0 by omega, f_zero]
    norm_num

private lemma Z_prefix (m k : ℕ) (h : f m ≠ 0) : f (m / 2 ^ k) ≠ 0 := by
  induction k with
  | zero => simpa using h
  | succ k ih =>
    rw [pow_succ, ← Nat.div_div_eq_div_mul]
    exact Z_half _ ih

private lemma Z_self (m : ℕ) (hm : 1 ≤ m) (h : f m ≠ 0) : A004718 m ≠ -1 := by
  by_cases h2 : 2 ≤ m
  · exact ((Z_rec m h2).1 h).1
  · rw [show m = 1 by omega, A_one]
    norm_num

private lemma A_ne_zero (m : ℕ) (hm : 1 ≤ m) (h : f m ≠ 0) : A004718 m ≠ 0 := by
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    obtain ⟨k, rfl | rfl⟩ := Nat.even_or_odd' m
    · have hk : 1 ≤ k := by omega
      have hZk := ((Z_even k hk).1 h).2
      rw [A_even]
      exact neg_ne_zero.2 (ih k (by omega) hk hZk)
    · rcases Nat.eq_zero_or_pos k with rfl | hk
      · rw [A_one]
        norm_num
      · have hZk := ((Z_odd k hk).1 h).2
        have := Z_self k hk hZk
        rw [A_odd]
        intro h'
        exact this (by linarith)

private lemma G (m : ℕ) (hm : 1 ≤ m) (h : f m ≠ 0) (hA : A004718 m ≤ -2) :
    f (m + 1) ≠ 0 ∧ (2 ≤ A004718 (m + 1) ∨ A004718 (m + 1) ≤ -2) := by
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    obtain ⟨k, rfl | rfl⟩ := Nat.even_or_odd' m
    · have hk : 1 ≤ k := by omega
      have hZk := ((Z_even k hk).1 h).2
      rw [A_even] at hA
      refine ⟨(Z_odd k hk).2 ⟨by linarith, hZk⟩, Or.inl ?_⟩
      rw [A_odd]
      linarith
    · rcases Nat.eq_zero_or_pos k with rfl | hk
      · rw [A_one] at hA
        norm_num at hA
      · have hZk := ((Z_odd k hk).1 h).2
        rw [A_odd] at hA
        obtain ⟨h1, h2⟩ := ih k (by omega) hk hZk (by linarith)
        rw [show 2 * k + 1 + 1 = 2 * (k + 1) by ring]
        refine ⟨(Z_even (k + 1) (by omega)).2 ⟨?_, h1⟩, ?_⟩
        · intro h'
          rcases h2 with h2 | h2 <;> linarith
        · rw [A_even]
          rcases h2 with h2 | h2
          · right
            linarith
          · left
            linarith

private lemma zeros (m : ℕ) (hm : 1 ≤ m) (h : f m ≠ 0) (h1 : A004718 m ≠ 1) (h2 : A004718 m ≠ -1) :
    ∀ i, f (m * 2 ^ i) ≠ 0 ∧ (A004718 (m * 2 ^ i) = A004718 m ∨ A004718 (m * 2 ^ i) = -A004718 m) := by
  intro i
  induction i with
  | zero => simpa using h
  | succ i ih =>
    have hpos : 0 < m * 2 ^ i := by positivity
    rw [show m * 2 ^ (i + 1) = 2 * (m * 2 ^ i) by ring]
    obtain ⟨ih1, ih2⟩ := ih
    refine ⟨(Z_even _ (by omega)).2 ⟨?_, ih1⟩, ?_⟩
    · rcases ih2 with e | e <;> rw [e]
      · exact h1
      · intro e'
        exact h2 (by linarith)
    · rw [A_even]
      rcases ih2 with e | e <;> rw [e]
      · right
        rfl
      · left
        ring

private lemma ones (L : ℕ) : f (2 ^ L - 1) ≠ 0 ∧ A004718 (2 ^ L - 1) = L := by
  induction L with
  | zero => simp [f_zero, A_zero]
  | succ L ih =>
    rcases Nat.eq_zero_or_pos L with rfl | hL
    · simp [f_one, A_one]
    · have hw : 1 ≤ 2 ^ L - 1 := by
        have := Nat.one_lt_two_pow (show L ≠ 0 by omega)
        omega
      have e : 2 ^ (L + 1) - 1 = 2 * (2 ^ L - 1) + 1 := by
        rw [pow_succ]
        omega
      rw [e, A_odd, ih.2]
      refine ⟨(Z_odd _ hw).2 ⟨?_, ih.1⟩, by push_cast; ring⟩
      rw [ih.2]
      omega

private lemma f_two : f 2 = 0 := by
  rw [f_rec 2 le_rfl, show (2 : ℕ) = 2 * 1 from rfl, A_even, A_one]
  norm_num

private lemma f_three : f 3 ≠ 0 ∧ A004718 3 = 2 := by
  have h3 : A004718 3 = 2 := by
    rw [show (3 : ℕ) = 2 * 1 + 1 from rfl, A_odd, A_one]
    norm_num
  refine ⟨?_, h3⟩
  rw [f_rec 3 (by norm_num), h3, show (3 : ℕ) / 2 = 1 from rfl, f_one]
  norm_num

/-- The successor of an element x of Z. -/
private lemma gap (x : ℕ) (hx : f x ≠ 0) : ∃ y, x < y ∧ f y ≠ 0 ∧ (∀ z, x < z → z < y → f z = 0) ∧
    (y - x = 1 ∨ ∃ j, y - x = 2 ^ j + 1) := by
  rcases Nat.eq_zero_or_pos x with rfl | hx0
  · exact ⟨1, one_pos, by rw [f_one]; norm_num, fun z h1 h2 => by omega, Or.inl rfl⟩
  obtain ⟨j, o, ho, hxo⟩ := Nat.exists_eq_two_pow_mul_odd (show x + 1 ≠ 0 by omega)
  obtain ⟨q, rfl⟩ := ho
  have hP : 0 < 2 ^ j := Nat.two_pow_pos j
  rcases Nat.eq_zero_or_pos q with rfl | hq
  · -- x = 2^j - 1, j = L + 1
    have hj : j ≠ 0 := by
      rintro rfl
      simp at hxo
      omega
    obtain ⟨L, rfl⟩ : ∃ L, j = L + 1 := ⟨j - 1, by omega⟩
    have hPL : 0 < 2 ^ L := Nat.two_pow_pos L
    have e1 : 2 ^ (L + 1) = 2 * 2 ^ L := by ring
    have hxv : x = 2 * 2 ^ L - 1 := by
      rw [e1] at hxo
      omega
    obtain ⟨h3a, h3b⟩ := f_three
    obtain ⟨hy1, -⟩ := zeros 3 (by norm_num) h3a (by rw [h3b]; norm_num) (by rw [h3b]; norm_num) L
    refine ⟨3 * 2 ^ L, by omega, hy1, fun z hz1 hz2 => ?_, Or.inr ⟨L, by omega⟩⟩
    by_contra hz
    have := Z_prefix z L hz
    rw [Nat.div_eq_of_lt_le (k := 2) (by omega) (by omega), f_two] at this
    exact this rfl
  · -- x + 1 = 2^j (2q+1) with q ≥ 1
    have e1 : 2 ^ (j + 1) = 2 * 2 ^ j := by ring
    have hQ : 2 ^ j * (2 * q + 1) = 2 * (2 ^ j * q) + 2 ^ j := by ring
    have hqx : x / 2 ^ (j + 1) = q := by
      apply Nat.div_eq_of_lt_le
      · rw [e1]
        have : q * (2 * 2 ^ j) = 2 * (2 ^ j * q) := by ring
        omega
      · rw [e1]
        have : (q + 1) * (2 * 2 ^ j) = 2 * (2 ^ j * q) + 2 * 2 ^ j := by ring
        omega
    have hZq : f q ≠ 0 := by
      have := Z_prefix x (j + 1) hx
      rwa [hqx] at this
    by_cases hAq : A004718 q = -2
    · obtain ⟨hG1, hG2⟩ := G q hq hZq (by rw [hAq])
      obtain ⟨hy1, -⟩ := zeros (q + 1) (by omega) hG1 (by rcases hG2 with h | h <;> intro h' <;> linarith)
        (by rcases hG2 with h | h <;> intro h' <;> linarith) (j + 1)
      have hy : (q + 1) * 2 ^ (j + 1) = 2 * (2 ^ j * q) + 2 * 2 ^ j := by ring
      refine ⟨(q + 1) * 2 ^ (j + 1), by omega, hy1, fun z hz1 hz2 => ?_, Or.inr ⟨j, by omega⟩⟩
      by_contra hz
      have h' := Z_prefix z j hz
      have hzq : z / 2 ^ j = 2 * q + 1 := by
        apply Nat.div_eq_of_lt_le
        · have : (2 * q + 1) * 2 ^ j = 2 * (2 ^ j * q) + 2 ^ j := by ring
          omega
        · have : (2 * q + 1 + 1) * 2 ^ j = 2 * (2 ^ j * q) + 2 * 2 ^ j := by ring
          omega
      rw [hzq] at h'
      exact ((Z_odd q hq).1 h').1 hAq
    · have hAq0 := A_ne_zero q hq hZq
      have hZ2 : f (2 * q + 1) ≠ 0 := (Z_odd q hq).2 ⟨hAq, hZq⟩
      obtain ⟨hy1, -⟩ := zeros (2 * q + 1) (by omega) hZ2
        (by rw [A_odd]; intro h'; exact hAq0 (by linarith))
        (by rw [A_odd]; intro h'; exact hAq (by linarith)) j
      refine ⟨(2 * q + 1) * 2 ^ j, ?_, hy1, fun z hz1 hz2 => ?_, Or.inl ?_⟩
      · have : (2 * q + 1) * 2 ^ j = 2 ^ j * (2 * q + 1) := by ring
        omega
      · have : (2 * q + 1) * 2 ^ j = 2 ^ j * (2 * q + 1) := by ring
        omega
      · have : (2 * q + 1) * 2 ^ j = 2 ^ j * (2 * q + 1) := by ring
        omega

private lemma nth_succ_eq (p : ℕ → Prop) [DecidablePred p] (hinf : (Set.ofPred p).Infinite) (j y : ℕ)
    (hy : p y) (hlt : Nat.nth p j < y) (hgap : ∀ z, Nat.nth p j < z → z < y → ¬ p z) :
    Nat.nth p (j + 1) = y := by
  have hpx : p (Nat.nth p j) := Nat.nth_mem_of_infinite hinf j
  have hcx : Nat.count p (Nat.nth p j) = j := Nat.count_nth_of_infinite hinf j
  have hc : ∀ d, Nat.nth p j + 1 + d ≤ y → Nat.count p (Nat.nth p j + 1 + d) = j + 1 := by
    intro d
    induction d with
    | zero =>
      intro _
      rw [add_zero, Nat.count_succ, hcx, if_pos hpx]
    | succ d ih =>
      intro hd
      rw [← add_assoc, Nat.count_succ, ih (by omega), if_neg (hgap _ (by omega) (by omega))]
  have := hc (y - (Nat.nth p j + 1)) (by omega)
  rw [show Nat.nth p j + 1 + (y - (Nat.nth p j + 1)) = y by omega] at this
  rw [← this, Nat.nth_count hy]

-- shorter proof of `a_formula` adapted from merged proofs/oeis-a094373.lean
private lemma a_formula (a : ℕ → ℕ)
    (h : PowerSeries.mk (fun n => (a n : ℤ)) * ((1 - X) * (1 - 2 * X)) = 1 - X - X ^ 2) :
    a 0 = 1 ∧ ∀ k, a (k + 1) = 2 ^ k + 1 := by
  let b : ℕ → ℤ
    | 0 => 1
    | k + 1 => 2 ^ k + 1
  let B := PowerSeries.mk b
  have hb : B * ((1 - X) * (1 - 2 * X)) = 1 - X - X ^ 2 := by
    rw [show B * ((1 - X) * (1 - 2 * X)) = B - C 3 * (X * B) + C 2 * (X * (X * B)) by
      simp
      ring]
    ext n
    rcases n with _|_|_|n <;>
      simp only [map_sub, map_add, coeff_C_mul, coeff_succ_X_mul, coeff_zero_X_mul,
        coeff_X, coeff_X_pow, coeff_one] <;>
      simp [B, b, pow_succ]
    ring
  have hne : ((1 - X) * (1 - 2 * X) : ℤ⟦X⟧) ≠ 0 := fun h' => by
    simpa using congrArg (coeff 0) h'
  have ha := mul_right_cancel₀ hne (h.trans hb.symm)
  have hc (n : ℕ) : (a n : ℤ) = b n := by
    simpa [B] using congrArg (coeff n) ha
  exact ⟨by exact_mod_cast (show (a 0 : ℤ) = 1 from hc 0), fun k => by
    exact_mod_cast (show (a (k + 1) : ℤ) = 2 ^ k + 1 from hc (k + 1))⟩

end OMA.P_oeis_a325804

open OMA.S_oeis_a325804 OMA.P_oeis_a325804 PowerSeries in
theorem OMA.solution : type_of% @OMA.S_oeis_a325804.main := by
  intro b hb n hn
  obtain ⟨hb0, hb1⟩ := a_formula b hb
  have hinf : (Set.ofPred (fun m => f m ≠ 0)).Infinite := by
    apply Set.infinite_of_forall_exists_gt
    intro c
    refine ⟨2 ^ (c + 1) - 1, (ones (c + 1)).1, ?_⟩
    have h1 := Nat.lt_two_pow_self (n := c)
    have h2 : 2 ^ (c + 1) = 2 * 2 ^ c := by ring
    omega
  obtain ⟨y, hxy, hy, hgap, hd⟩ := gap (Nat.nth (fun m => f m ≠ 0) (n - 2))
    (Nat.nth_mem_of_infinite hinf (n - 2))
  have hsucc := nth_succ_eq (fun m => f m ≠ 0) hinf (n - 2) y hy hxy
    (fun z h1 h2 h3 => h3 (hgap z h1 h2))
  have han : a n = y := by
    unfold a
    rw [show n - 1 = n - 2 + 1 by omega, hsucc]
  have han1 : a (n - 1) = Nat.nth (fun m => f m ≠ 0) (n - 2) := by
    unfold a
    rw [show n - 1 - 1 = n - 2 by omega]
  rw [han, han1]
  rcases hd with hd | ⟨j, hd⟩
  · exact ⟨0, by rw [hb0, hd]⟩
  · exact ⟨j + 1, by rw [hb1 j, hd]⟩
