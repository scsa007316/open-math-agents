import OMAReductions.R_oeis_a000215_R2_H4_R1_H3_R3
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.NumberTheory.LucasPrimality
import Mathlib.Tactic
set_option maxRecDepth 1000000 in
section

-- Problem: step oeis-a000215.R2.H4.R1.H3.R3.H1 (x = 16 p^k in Hasler's converse, p other than 241).
-- Method: the exponent-stripping lemma, applied level by level to x - 1, x + 1 and x^2 + 1, with
-- kernel-checked certificates (Lucas certificates for the primes). For p = 3 levels 1 and 2 leave
-- the single class k = 1635520 mod 3098880, which level 3 excludes.

namespace HaslerLevels

private theorem high_order {o t p j k : ℕ} (ht : 0 < t) (hp : p.Prime)
    (hbig : o ∣ t * p ^ (j + k)) (hsmall : ¬ o ∣ t * p ^ j) : p ^ (j + 1) ∣ o := by
  have ho : o ≠ 0 := by
    intro h
    subst o
    exact (Nat.mul_pos ht (Nat.pow_pos hp.pos)).ne' (zero_dvd_iff.mp hbig)
  obtain ⟨a, m, hm, rfl⟩ := Nat.exists_eq_pow_mul_and_not_dvd ho p hp.ne_one
  have hmt : m ∣ t := by
    have hcop := Nat.Coprime.pow_right (j + k) ((hp.coprime_iff_not_dvd.mpr hm).symm)
    exact hcop.dvd_of_dvd_mul_right ((dvd_mul_left m (p ^ a)).trans hbig)
  have ha : j + 1 ≤ a := by
    by_contra! h
    apply hsmall
    rw [mul_comm t (p ^ j)]
    exact mul_dvd_mul (pow_dvd_pow p (by omega)) hmt
  exact dvd_mul_of_dvd_left (pow_dvd_pow p ha) m

-- The merged R2.H4.R1 proves the case j = 1.
private theorem geom_prime (t p j k q : ℕ) (ht : 0 < t) (hp : p.Prime) (hq : q.Prime)
    (hne : q ≠ p) (hd : q ∣ ∑ i ∈ Finset.range (p ^ k), (2 ^ (t * p ^ j)) ^ i) :
    q ≡ 1 [MOD p ^ (j + 1)] := by
  let _ : Fact q.Prime := ⟨hq⟩
  have hsum := (ZMod.natCast_eq_zero_iff _ _).mpr hd
  push_cast at hsum
  by_cases hb : (2 : ZMod q) ^ (t * p ^ j) = 1
  · simp [hb] at hsum
    have hqp : q ∣ p ^ k := (ZMod.natCast_eq_zero_iff _ _).mp (by simpa using hsum)
    exact (hne ((Nat.prime_dvd_prime_iff_eq hq hp).mp (hq.dvd_of_dvd_pow hqp))).elim
  have hbpow : ((2 : ZMod q) ^ (t * p ^ j)) ^ (p ^ k) = 1 := by
    have h := geom_sum_mul ((2 : ZMod q) ^ (t * p ^ j)) (p ^ k)
    rw [hsum, zero_mul] at h
    exact sub_eq_zero.mp h.symm
  rw [← pow_mul, mul_assoc, ← pow_add] at hbpow
  have two0 : (2 : ZMod q) ≠ 0 := by
    intro h
    rw [h, zero_pow (Nat.mul_pos ht (Nat.pow_pos hp.pos)).ne'] at hbpow
    exact zero_ne_one hbpow
  have od := orderOf_dvd_of_pow_eq_one hbpow
  have nd : ¬ orderOf (2 : ZMod q) ∣ t * p ^ j := fun h => hb (orderOf_dvd_iff_pow_eq_one.mp h)
  exact ((Nat.modEq_iff_dvd' hq.one_le).mpr
    ((high_order ht hp od nd).trans (ZMod.orderOf_dvd_card_sub_one two0))).symm

private theorem geom_divisor (t p j k v : ℕ) (ht : 0 < t) (hp : p.Prime) (hn : ¬ p ∣ v)
    (hd : v ∣ ∑ i ∈ Finset.range (p ^ k), (2 ^ (t * p ^ j)) ^ i) : v ≡ 1 [MOD p ^ (j + 1)] := by
  induction v using Nat.recOnMul with
  | zero => simp at hn
  | one => rfl
  | prime q hq => exact geom_prime t p j k q ht hp hq (by rintro rfl; exact hn dvd_rfl) hd
  | mul a b ia ib =>
    have da : a ∣ a * b := dvd_mul_right _ _
    have db : b ∣ a * b := dvd_mul_left _ _
    simpa using (ia (fun h => hn (h.trans da)) (da.trans hd)).mul
      (ib (fun h => hn (h.trans db)) (db.trans hd))

theorem split_test (t p j k v : ℕ) (ht : 0 < t) (hp : p.Prime) (hn : ¬ p ∣ v)
    (h : v ∣ 2 ^ (t * p ^ (j + k)) - 1) :
    ∃ w d : ℕ, v = w * d ∧ d ∣ 2 ^ (t * p ^ j) - 1 ∧
      w ≡ 1 [MOD p ^ (j + 1)] ∧ d = v.gcd (2 ^ (t * p ^ j) - 1) := by
  let G := ∑ i ∈ Finset.range (p ^ k), (2 ^ (t * p ^ j)) ^ i
  have hG : G * (2 ^ (t * p ^ j) - 1) = 2 ^ (t * p ^ (j + k)) - 1 := by
    rw [pow_add, ← mul_assoc, pow_mul 2 (t * p ^ j) (p ^ k)]
    exact geom_sum_mul_of_one_le Nat.one_le_two_pow _
  obtain ⟨w, d, hw, hd, hwd⟩ := exists_dvd_and_dvd_of_dvd_mul (hG.symm ▸ h)
  have hwv : w ∣ v := ⟨d, hwd⟩
  have cop : w.Coprime (2 ^ (t * p ^ j) - 1) := by
    apply Nat.coprime_of_dvd
    intro q hq hqw hqd
    have hsum := (ZMod.natCast_eq_zero_iff _ _).mpr (hqw.trans hw)
    dsimp [G] at hsum
    push_cast at hsum
    have he := (Nat.modEq_iff_dvd' Nat.one_le_two_pow).mpr hqd
    rw [← ZMod.natCast_eq_natCast_iff] at he
    push_cast at he
    rw [he.symm] at hsum
    have hqp : q ∣ p ^ k := (ZMod.natCast_eq_zero_iff _ _).mp (by simpa using hsum)
    have eq := (Nat.prime_dvd_prime_iff_eq hq hp).mp (hq.dvd_of_dvd_pow hqp)
    exact hn (eq ▸ hqw.trans hwv)
  have hgd : v.gcd (2 ^ (t * p ^ j) - 1) = d := hwd ▸ Nat.gcd_mul_of_coprime_of_dvd cop hd
  exact ⟨w, d, hwd, hd, geom_divisor t p j k w ht hp (fun h => hn (h.trans hwv)) hw, hgd.symm⟩

private theorem pow_period (a n period q : ℕ) (h : a ^ period ≡ 1 [MOD q]) :
    a ^ n ≡ a ^ (n % period) [MOD q] := by
  have eq : a ^ n = (a ^ period) ^ (n / period) * a ^ (n % period) := by
    rw [← pow_mul, ← pow_add, Nat.div_add_mod]
  rw [eq]
  simpa using (h.pow (n / period)).mul_right (a ^ (n % period))

/-- If v divides 2^(t p^(j+k)) - 1 and p does not divide v, then the part of v inside
    2^(t p^j) - 1 is congruent to v modulo p^(j+1). -/
theorem gcd_level (t p j k v : ℕ) (ht : 0 < t) (hp : p.Prime) (hn : ¬ p ∣ v)
    (h : v ∣ 2 ^ (t * p ^ (j + k)) - 1) :
    v.gcd (2 ^ (t * p ^ j) - 1) ≡ v [MOD p ^ (j + 1)] := by
  obtain ⟨w, d, hwd, _, hw, hgd⟩ := split_test t p j k v ht hp hn h
  rw [← hgd]
  have h1 := hw.mul_right d
  rw [one_mul, ← hwd] at h1
  exact h1.symm

/-- Modular exponentiation by repeated squaring, with fuel. -/
def pm (q : ℕ) : ℕ → ℕ → ℕ → ℕ
  | 0, _, _ => 1 % q
  | f + 1, a, e => if e = 0 then 1 % q else
      if e % 2 = 1 then a * pm q f (a * a % q) (e / 2) % q else pm q f (a * a % q) (e / 2)

theorem pm_spec (q : ℕ) : ∀ (f a e : ℕ), e < 2 ^ f → pm q f a e = a ^ e % q
  | 0, a, e, h => by
    have h0 : e = 0 := by simpa using h
    subst h0
    simp [pm]
  | f + 1, a, e, h => by
    unfold pm
    by_cases he : e = 0
    · subst he; simp
    · have ih := pm_spec q f (a * a % q) (e / 2) (by rw [pow_succ] at h; omega)
      have h2 : (a * a % q) ^ (e / 2) ≡ (a * a) ^ (e / 2) [MOD q] := (Nat.mod_modEq _ _).pow _
      rw [if_neg he, ih]
      by_cases ho : e % 2 = 1
      · rw [if_pos ho]
        have ea : a ^ e = a * (a * a) ^ (e / 2) := by
          rw [← pow_two, ← pow_mul, ← pow_succ']
          congr 1; omega
        rw [ea]
        exact ((Nat.mod_modEq _ _).trans h2).mul_left a
      · rw [if_neg ho]
        have ea : a ^ e = (a * a) ^ (e / 2) := by
          rw [← pow_two, ← pow_mul]
          congr 1; omega
        rw [ea]
        exact h2

theorem factors (x : ℕ) (hx : 0 < x) :
    x - 1 ∣ x ^ 4 - 1 ∧ x + 1 ∣ x ^ 4 - 1 ∧ x ^ 2 + 1 ∣ x ^ 4 - 1 := by
  obtain ⟨z, rfl⟩ : ∃ z, x = z + 1 := ⟨x - 1, by omega⟩
  refine ⟨⟨(z + 2) * ((z + 1) ^ 2 + 1), ?_⟩, ⟨z * ((z + 1) ^ 2 + 1), ?_⟩, ⟨z * (z + 2), ?_⟩⟩
  · rw [Nat.add_sub_cancel]; exact Nat.sub_eq_of_eq_add (by ring)
  · exact Nat.sub_eq_of_eq_add (by ring)
  · exact Nat.sub_eq_of_eq_add (by ring)

/-- The three congruence conditions at one level, evaluated at a representative xr. -/
def chk (m Ns xr : ℕ) : Bool :=
  Nat.gcd (xr - 1) Ns % m == m - 1 && Nat.gcd (xr + 1) Ns % m == 1 &&
    Nat.gcd (xr ^ 2 + 1) Ns % m == 1

theorem core (x xr m Ns A M : ℕ) (hx : 0 < x) (hxr : 0 < xr) (hm : 1 < m) (hmx : m ∣ x)
    (hM : M = A * Ns) (hA : Nat.Coprime (x ^ 4 - 1) A) (hmod : x ≡ xr [MOD Ns])
    (lev : ∀ v, v ∣ x ^ 4 - 1 → v.gcd M ≡ v [MOD m]) : chk m Ns xr = true := by
  obtain ⟨f1, f2, f3⟩ := factors x hx
  have red : ∀ v v', v ∣ x ^ 4 - 1 → v ≡ v' [MOD Ns] → Nat.gcd v' Ns % m = v % m := by
    intro v v' hv hvv
    have h1 := lev v hv
    have cop : Nat.Coprime A v := (Nat.Coprime.coprime_dvd_left hv hA).symm
    rw [hM, Nat.Coprime.gcd_mul_left_cancel_right Ns cop, hvv.gcd_eq] at h1
    exact h1
  obtain ⟨c, hc⟩ := hmx
  have hc0 : c ≠ 0 := by
    rintro rfl
    simp at hc
    omega
  obtain ⟨c', rfl⟩ : ∃ c', c = c' + 1 := ⟨c - 1, by omega⟩
  have e1 : (x - 1) % m = m - 1 := by
    have h1 : x - 1 = (m - 1) + m * c' := by
      rw [hc, Nat.mul_succ]; omega
    rw [h1, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]
  have e2 : (x + 1) % m = 1 := by rw [hc, Nat.mul_add_mod, Nat.mod_eq_of_lt hm]
  have e3 : (x ^ 2 + 1) % m = 1 := by
    rw [hc, show (m * (c' + 1)) ^ 2 + 1 = m * ((c' + 1) * (m * (c' + 1))) + 1 by ring,
      Nat.mul_add_mod, Nat.mod_eq_of_lt hm]
  have m1 : x - 1 ≡ xr - 1 [MOD Ns] := by
    apply Nat.ModEq.add_right_cancel' 1
    rw [Nat.sub_add_cancel hx, Nat.sub_add_cancel hxr]
    exact hmod
  have g1 := red _ _ f1 m1
  have g2 := red _ _ f2 (hmod.add_right 1)
  have g3 := red _ _ f3 ((hmod.pow 2).add_right 1)
  simp [chk, g1, g2, g3, e1, e2, e3]

/-- Necessary condition at level j for x = t p^K to pass the test. -/
theorem level_nec (t p j L Ns A K : ℕ) (ht : 0 < t) (hp : p.Prime) (hj : j < K)
    (hM : 2 ^ (t * p ^ j) - 1 = A * Ns) (hper : p ^ L ≡ 1 [MOD Ns])
    (hA : Nat.Coprime ((t * p ^ K) ^ 4 - 1) A)
    (test : (t * p ^ K) ^ 4 - 1 ∣ 2 ^ (t * p ^ K) - 1) :
    chk (p ^ (j + 1)) Ns (t * p ^ (K % L)) = true := by
  have hx : 0 < t * p ^ K := Nat.mul_pos ht (Nat.pow_pos hp.pos)
  have e : j + (K - j) = K := by omega
  have lev : ∀ v, v ∣ (t * p ^ K) ^ 4 - 1 → v.gcd (2 ^ (t * p ^ j) - 1) ≡ v [MOD p ^ (j + 1)] := by
    intro v hv
    have hn : ¬ p ∣ v := by
      intro h
      have h4 : p ∣ (t * p ^ K) ^ 4 :=
        dvd_pow (dvd_mul_of_dvd_right (dvd_pow_self p (by omega)) t) (by norm_num)
      have h5 := Nat.dvd_sub h4 (h.trans hv)
      rw [Nat.sub_sub_self (Nat.one_le_pow _ _ hx)] at h5
      exact hp.not_dvd_one h5
    exact gcd_level t p j (K - j) v ht hp hn (by rw [e]; exact hv.trans test)
  exact core (t * p ^ K) (t * p ^ (K % L)) (p ^ (j + 1)) Ns A _ hx
    (Nat.mul_pos ht (Nat.pow_pos hp.pos)) (Nat.one_lt_pow (by omega) hp.one_lt)
    (dvd_mul_of_dvd_right (pow_dvd_pow p hj) t) hM hA ((pow_period p K L Ns hper).mul_left t) lev

theorem class_index (K L a b : ℕ) (hbpos : 0 < b) (hb : b ∣ L) (hL : 0 < L) (hKa : K % b = a) :
    K % L = a + b * (K % L / b) ∧ K % L / b < L / b := by
  constructor
  · have h := Nat.mod_add_div (K % L) b
    rw [Nat.mod_mod_of_dvd K hb, hKa] at h
    exact h.symm
  · rw [Nat.div_lt_iff_lt_mul hbpos, Nat.div_mul_cancel hb]
    exact Nat.mod_lt _ hL

/-- One level suffices: no exponent in the class K % b = a passes. -/
theorem family (t p j L Ns A a b K : ℕ) (hj : j < K)
    (hKa : K % b = a)
    
    (hA : Nat.Coprime ((t * p ^ K) ^ 4 - 1) A) (ht : 0 < t := by norm_num) (hp : p.Prime := by norm_num) (hbpos : 0 < b := by norm_num) (hb : b ∣ L := by norm_num) (hL : 0 < L := by norm_num) (hM : 2 ^ (t * p ^ j) - 1 = A * Ns := by decide +kernel) (hper : p ^ L ≡ 1 [MOD Ns] := by decide +kernel)
    (hcheck : (List.range (L / b)).all
      (fun i => !chk (p ^ (j + 1)) Ns (t * p ^ (a + b * i))) = true := by decide +kernel) :
    ¬ ((t * p ^ K) ^ 4 - 1 ∣ 2 ^ (t * p ^ K) - 1) := by
  intro test
  obtain ⟨hr, hi⟩ := class_index K L a b hbpos hb hL hKa
  have hall := List.all_eq_true.mp hcheck _ (List.mem_range.mpr hi)
  rw [← hr, level_nec t p j L Ns A K ht hp hj hM hper hA test] at hall
  simp at hall

theorem cop_ppow (x p e : ℕ) (hp : p.Prime) (hpx : p ∣ x) (hx : 0 < x) :
    Nat.Coprime (x ^ 4 - 1) (p ^ e) := by
  apply Nat.Coprime.pow_right
  rw [Nat.coprime_comm, hp.coprime_iff_not_dvd]
  intro h
  have h5 := Nat.dvd_sub (dvd_pow hpx (by norm_num : 4 ≠ 0)) h
  rw [Nat.sub_sub_self (Nat.one_le_pow _ _ hx)] at h5
  exact hp.not_dvd_one h5

/-- A prime q that never divides x^4 - 1 in the class K % b = a. -/
theorem prime_excl (t p q E P f a b K : ℕ) (hq : q.Prime) (hP : 0 < P) (hbpos : 0 < b)
    (hb : b ∣ P) (hKa : K % b = a) (hf : 4 * E * P < 2 ^ f)
    (hper : pm q f p (4 * E * P) = 1 % q)
    (hcheck : (List.range (P / b)).all
      (fun i => pm q f t (4 * E) * pm q f p (4 * E * (a + b * i)) % q != 1 % q) = true)
    (hx : 0 < t * p ^ K) : Nat.Coprime ((t * p ^ K) ^ 4 - 1) q := by
  rw [Nat.coprime_comm, hq.coprime_iff_not_dvd]
  intro hd
  have h1 : (t * p ^ K) ^ 4 ≡ 1 [MOD q] :=
    ((Nat.modEq_iff_dvd' (Nat.one_le_pow _ _ hx)).mpr hd).symm
  have h2 := h1.pow E
  have e : ((t * p ^ K) ^ 4) ^ E = t ^ (4 * E) * (p ^ (4 * E)) ^ K := by ring
  rw [e, one_pow] at h2
  have hper' : (p ^ (4 * E)) ^ P ≡ 1 [MOD q] := by
    rw [← pow_mul]
    rw [pm_spec q f p _ hf] at hper
    exact hper
  have h3 := ((pow_period (p ^ (4 * E)) K P q hper').mul_left (t ^ (4 * E))).symm.trans h2
  obtain ⟨hr, hi⟩ := class_index K P a b hbpos hb hP hKa
  have hall := List.all_eq_true.mp hcheck _ (List.mem_range.mpr hi)
  rw [← hr] at hall
  have hle : 4 * E * (K % P) ≤ 4 * E * P := Nat.mul_le_mul_left _ (Nat.mod_lt _ hP).le
  have hle2 : 4 * E ≤ 4 * E * P := Nat.le_mul_of_pos_right _ hP
  have key : pm q f t (4 * E) * pm q f p (4 * E * (K % P)) % q = 1 % q := by
    rw [pm_spec q f t _ (by omega), pm_spec q f p _ (by omega), ← Nat.mul_mod,
      pow_mul p (4 * E) (K % P)]
    exact h3
  rw [key] at hall
  simp at hall

/-- Two levels combined, as a necessary condition: passing forces K % b2 = a2. -/
theorem family2_nec (t p j L Ns A j' L' Ns' A' a b a2 b2 K : ℕ) (ht : 0 < t) (hp : p.Prime)
    (hj : j < K) (hj' : j' < K) (hLL : L ∣ L')
    (hbpos : 0 < b) (hb : b ∣ L') (hL : 0 < L') (hb2 : b2 ∣ L') (hKa : K % b = a)
    (hM : 2 ^ (t * p ^ j) - 1 = A * Ns) (hper : p ^ L ≡ 1 [MOD Ns])
    (hA : Nat.Coprime ((t * p ^ K) ^ 4 - 1) A)
    (hM' : 2 ^ (t * p ^ j') - 1 = A' * Ns') (hper' : p ^ L' ≡ 1 [MOD Ns'])
    (hA' : Nat.Coprime ((t * p ^ K) ^ 4 - 1) A')
    (hcheck : (List.range (L' / b)).all
      (fun i => (a + b * i) % b2 == a2 ||
        !(chk (p ^ (j + 1)) Ns (t * p ^ ((a + b * i) % L)) &&
          chk (p ^ (j' + 1)) Ns' (t * p ^ (a + b * i)))) = true)
    (test : (t * p ^ K) ^ 4 - 1 ∣ 2 ^ (t * p ^ K) - 1) : K % b2 = a2 := by
  obtain ⟨hr, hi⟩ := class_index K L' a b hbpos hb hL hKa
  have hall := List.all_eq_true.mp hcheck _ (List.mem_range.mpr hi)
  have c0 := level_nec t p j L Ns A K ht hp hj hM hper hA test
  rw [← Nat.mod_mod_of_dvd K hLL] at c0
  rw [← hr, c0, level_nec t p j' L' Ns' A' K ht hp hj' hM' hper' hA' test] at hall
  simp at hall
  rw [← Nat.mod_mod_of_dvd K hb2]
  exact hall

theorem excl_16_13_2_mod_4 (K : ℕ) (hK : K % 4 = 2) (hj : 0 < K) :
    ¬ ((16 * 13 ^ K) ^ 4 - 1 ∣ 2 ^ (16 * 13 ^ K) - 1) := by
  have hx : 0 < 16 * 13 ^ K := by positivity
  have hpx : 13 ∣ 16 * 13 ^ K := dvd_mul_of_dvd_right (dvd_pow_self 13 (by omega)) 16
  have c0 := cop_ppow (16 * 13 ^ K) 13 0 (by norm_num) hpx hx
  exact family 16 13 0 128 (3 * 5 * 17 * 257) (13 ^ 0) 2 4 K hj
    hK c0

theorem excl_16_43_4_mod_8 (K : ℕ) (hK : K % 8 = 4) (hj : 0 < K) :
    ¬ ((16 * 43 ^ K) ^ 4 - 1 ∣ 2 ^ (16 * 43 ^ K) - 1) := by
  have hx : 0 < 16 * 43 ^ K := by positivity
  have hpx : 43 ∣ 16 * 43 ^ K := dvd_mul_of_dvd_right (dvd_pow_self 43 (by omega)) 16
  have c0 := cop_ppow (16 * 43 ^ K) 43 0 (by norm_num) hpx hx
  exact family 16 43 0 256 (3 * 5 * 17 * 257) (43 ^ 0) 4 8 K hj
    hK c0

theorem excl_16_43_192_mod_256 (K : ℕ) (hK : K % 256 = 192) (hj : 0 < K) :
    ¬ ((16 * 43 ^ K) ^ 4 - 1 ∣ 2 ^ (16 * 43 ^ K) - 1) := by
  have hx : 0 < 16 * 43 ^ K := by positivity
  have hpx : 43 ∣ 16 * 43 ^ K := dvd_mul_of_dvd_right (dvd_pow_self 43 (by omega)) 16
  have c0 := cop_ppow (16 * 43 ^ K) 43 0 (by norm_num) hpx hx
  exact family 16 43 0 256 (3 * 5 * 17 * 257) (43 ^ 0) 192 256 K hj
    hK c0

theorem excl_16_193_2_mod_8 (K : ℕ) (hK : K % 8 = 2) (hj : 0 < K) :
    ¬ ((16 * 193 ^ K) ^ 4 - 1 ∣ 2 ^ (16 * 193 ^ K) - 1) := by
  have hx : 0 < 16 * 193 ^ K := by positivity
  have hpx : 193 ∣ 16 * 193 ^ K := dvd_mul_of_dvd_right (dvd_pow_self 193 (by omega)) 16
  have c0 := cop_ppow (16 * 193 ^ K) 193 0 (by norm_num) hpx hx
  exact family 16 193 0 16 (3 * 5 * 17 * 257) (193 ^ 0) 2 8 K hj
    hK c0

theorem excl_16_643_4_mod_16 (K : ℕ) (hK : K % 16 = 4) (hj : 0 < K) :
    ¬ ((16 * 643 ^ K) ^ 4 - 1 ∣ 2 ^ (16 * 643 ^ K) - 1) := by
  have hx : 0 < 16 * 643 ^ K := by positivity
  have hpx : 643 ∣ 16 * 643 ^ K := dvd_mul_of_dvd_right (dvd_pow_self 643 (by omega)) 16
  have c0 := cop_ppow (16 * 643 ^ K) 643 0 (by norm_num) hpx hx
  exact family 16 643 0 16 (3 * 5 * 17 * 257) (643 ^ 0) 4 16 K hj
    hK c0

theorem nec_16_3_0_mod_4 (K : ℕ) (hK : K % 4 = 0) (hj : 1 < K)
    (test : (16 * 3 ^ K) ^ 4 - 1 ∣ 2 ^ (16 * 3 ^ K) - 1) : K % 3840 = 3520 := by
  have hx : 0 < 16 * 3 ^ K := by positivity
  have hpx : 3 ∣ 16 * 3 ^ K := dvd_mul_of_dvd_right (dvd_pow_self 3 (by omega)) 16
  have ca0 := cop_ppow (16 * 3 ^ K) 3 1 (by norm_num) hpx hx
  have cb0 := cop_ppow (16 * 3 ^ K) 3 2 (by norm_num) hpx hx
  exact family2_nec 16 3 0 256 (5 * 17 * 257) (3 ^ 1) 1 26880 (5 * 7 * 13 * 17 * 97 * 241 * 257 * 673) (3 ^ 2) 0 4 3520 3840 K
    (by norm_num) (by norm_num) (by omega) hj (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) hK (by decide +kernel) (by decide +kernel) ca0 (by decide +kernel)
    (by decide +kernel) cb0 (by decide +kernel) test

/-- Every divisor of U is 1 modulo m. -/
def OneMod (m U : ℕ) : Prop := ∀ d, d ∣ U → d % m = 1

theorem oneMod_prime (m q : ℕ) (hq : q.Prime := by norm_num) (hm : 1 < m := by norm_num) (h : q % m = 1 := by norm_num) : OneMod m q := by
  intro d hd
  rcases (Nat.dvd_prime hq).mp hd with rfl | rfl
  · exact Nat.mod_eq_of_lt hm
  · exact h

theorem oneMod_mul (m a b : ℕ) (ha : OneMod m a) (hb : OneMod m b) (hm : 1 < m := by norm_num) :
    OneMod m (a * b) := by
  intro d hd
  obtain ⟨d1, d2, h1, h2, rfl⟩ := Nat.dvd_mul.mp hd
  rw [Nat.mul_mod, ha d1 h1, hb d2 h2, one_mul, Nat.mod_eq_of_lt hm]

/-- Lucas primality test with the modular powers computed by pm. -/
theorem lucas_pm (Q a f : ℕ) (qs : List ℕ) (hQ : 1 < Q) (hf : Q - 1 < 2 ^ f)
    (h1 : pm Q f a (Q - 1) = 1) (hqs : ∀ q, q.Prime → q ∣ Q - 1 → q ∈ qs)
    (hall : qs.all (fun q => pm Q f a ((Q - 1) / q) != 1) = true) : Q.Prime := by
  apply lucas_primality Q (a : ZMod Q)
  · have h := pm_spec Q f a (Q - 1) hf
    rw [h1] at h
    have h2 : ((a ^ (Q - 1) : ℕ) : ZMod Q) = ((1 : ℕ) : ZMod Q) :=
      (ZMod.natCast_eq_natCast_iff' _ _ _).mpr (by rw [← h, Nat.mod_eq_of_lt hQ])
    simpa using h2
  · intro q hq hd hcontra
    have hb := List.all_eq_true.mp hall q (hqs q hq hd)
    have hlt : (Q - 1) / q < 2 ^ f := lt_of_le_of_lt (Nat.div_le_self _ _) hf
    have h := pm_spec Q f a ((Q - 1) / q) hlt
    have h2 : a ^ ((Q - 1) / q) % Q = 1 % Q :=
      (ZMod.natCast_eq_natCast_iff' _ _ _).mp (by push_cast; exact hcontra)
    rw [← h, Nat.mod_eq_of_lt hQ] at h2
    simp [h2] at hb

theorem core_u (x xr m Ns A U M : ℕ) (hx : 0 < x) (hxr : 0 < xr) (hm : 1 < m) (hmx : m ∣ x)
    (hM : M = A * (U * Ns)) (hU : OneMod m U) (hUN : Nat.Coprime U Ns)
    (hA : Nat.Coprime (x ^ 4 - 1) A) (hmod : x ≡ xr [MOD Ns])
    (lev : ∀ v, v ∣ x ^ 4 - 1 → v.gcd M ≡ v [MOD m]) : chk m Ns xr = true := by
  apply core x xr m Ns A (A * Ns) hx hxr hm hmx rfl hA hmod
  intro v hv
  have cop : Nat.Coprime A v := (Nat.Coprime.coprime_dvd_left hv hA).symm
  have h1 := lev v hv
  rw [hM, Nat.Coprime.gcd_mul_left_cancel_right (U * Ns) cop, Nat.Coprime.gcd_mul v hUN] at h1
  have hu := hU _ (Nat.gcd_dvd_right v U)
  rw [Nat.Coprime.gcd_mul_left_cancel_right Ns cop]
  have h3 : (v.gcd U * v.gcd Ns) % m = v % m := h1
  rw [Nat.mul_mod, hu, one_mul, Nat.mod_mod] at h3
  exact h3

/-- One level as a necessary condition, with modular powers and a part U of the
    modulus whose divisors are all 1 modulo p^(j+1). -/
theorem family_pm_nec (t p j L Ns A U a b a2 b2 f K : ℕ) (ht : 0 < t) (hp : p.Prime)
    (hj : j < K) (hbpos : 0 < b) (hb : b ∣ L) (hL : 0 < L) (hb2 : b2 ∣ L) (hKa : K % b = a)
    (hf : L < 2 ^ f) (hNs : 0 < Ns)
    (hM : 2 ^ (t * p ^ j) - 1 = A * (U * Ns)) (hU : OneMod (p ^ (j + 1)) U)
    (hUN : Nat.Coprime U Ns) (hper : pm Ns f p L = 1 % Ns)
    (hA : Nat.Coprime ((t * p ^ K) ^ 4 - 1) A)
    (hcheck : (List.range (L / b)).all
      (fun i => (a + b * i) % b2 == a2 ||
        !chk (p ^ (j + 1)) Ns (t * pm Ns f p (a + b * i) + Ns)) = true)
    (test : (t * p ^ K) ^ 4 - 1 ∣ 2 ^ (t * p ^ K) - 1) : K % b2 = a2 := by
  have hx : 0 < t * p ^ K := Nat.mul_pos ht (Nat.pow_pos hp.pos)
  have e : j + (K - j) = K := by omega
  have lev : ∀ v, v ∣ (t * p ^ K) ^ 4 - 1 → v.gcd (2 ^ (t * p ^ j) - 1) ≡ v [MOD p ^ (j + 1)] := by
    intro v hv
    have hn : ¬ p ∣ v := by
      intro h
      have h4 : p ∣ (t * p ^ K) ^ 4 :=
        dvd_pow (dvd_mul_of_dvd_right (dvd_pow_self p (by omega)) t) (by norm_num)
      have h5 := Nat.dvd_sub h4 (h.trans hv)
      rw [Nat.sub_sub_self (Nat.one_le_pow _ _ hx)] at h5
      exact hp.not_dvd_one h5
    exact gcd_level t p j (K - j) v ht hp hn (by rw [e]; exact hv.trans test)
  obtain ⟨hr, hi⟩ := class_index K L a b hbpos hb hL hKa
  have hall := List.all_eq_true.mp hcheck _ (List.mem_range.mpr hi)
  rw [← hr] at hall
  have hlt : K % L < 2 ^ f := lt_trans (Nat.mod_lt _ hL) hf
  have hper' : p ^ L ≡ 1 [MOD Ns] := by
    rw [pm_spec Ns f p L hf] at hper
    exact hper
  have hmod : t * p ^ K ≡ t * pm Ns f p (K % L) + Ns [MOD Ns] := by
    rw [pm_spec Ns f p _ hlt]
    have h1 := (pow_period p K L Ns hper').mul_left t
    have h2 := (Nat.mod_modEq (p ^ (K % L)) Ns).symm.mul_left t
    have h3 : t * (p ^ (K % L) % Ns) ≡ t * (p ^ (K % L) % Ns) + Ns [MOD Ns] :=
      (Nat.add_mod_right _ _).symm
    exact (h1.trans h2).trans h3
  have hc := core_u (t * p ^ K) (t * pm Ns f p (K % L) + Ns) (p ^ (j + 1)) Ns A U _ hx
    (by omega) (Nat.one_lt_pow (by omega) hp.one_lt)
    (dvd_mul_of_dvd_right (pow_dvd_pow p hj) t) hM hU hUN hA hmod lev
  rw [hc] at hall
  simp at hall
  rw [← Nat.mod_mod_of_dvd K hb2]
  exact hall

theorem prime_487824887233 : Nat.Prime 487824887233 := by
  apply lucas_pm 487824887233 5 40 [2, 3, 1091, 28751] (by norm_num) (by norm_num)
    (by decide +kernel) _ (by decide +kernel)
  intro q hq hd
  have key : ∀ r e : ℕ, r.Prime → q ∣ r ^ e → q = r := fun r e hr h =>
    (Nat.prime_dvd_prime_iff_eq hq hr).mp (hq.dvd_of_dvd_pow h)
  have e : 487824887233 - 1 = 2 ^ 6 * 3 ^ 5 * 1091 ^ 1 * 28751 ^ 1 := by norm_num
  rw [e] at hd
  rcases hq.dvd_mul.mp hd with hd | h
  · rcases hq.dvd_mul.mp hd with hd | h
    · rcases hq.dvd_mul.mp hd with h | h
      · have h0 := key 2 6 (by norm_num) h
        subst h0
        decide
      · have h0 := key 3 5 (by norm_num) h
        subst h0
        decide
    · have h0 := key 1091 1 (by norm_num) h
      subst h0
      decide
  · have h0 := key 28751 1 (by norm_num) h
    subst h0
    decide

/-- Level 2 for x = 16 * 3^K with K % 3840 = 3520: only one class modulo 3098880 survives. -/
theorem nec_16_3_3520_mod_3840 (K : ℕ) (hK : K % 3840 = 3520)
    (test : (16 * 3 ^ K) ^ 4 - 1 ∣ 2 ^ (16 * 3 ^ K) - 1) : K % 3098880 = 1635520 := by
  have hx : 0 < 16 * 3 ^ K := by positivity
  have hpx : 3 ∣ 16 * 3 ^ K := dvd_mul_of_dvd_right (dvd_pow_self 3 (by omega)) 16
  have c0 := cop_ppow (16 * 3 ^ K) 3 3 (by norm_num) hpx hx
  have hU : OneMod (3 ^ (2 + 1)) (109 * 433 * 487824887233) :=
    oneMod_mul _ _ _
      (oneMod_mul _ _ _ (oneMod_prime _ 109)
        (oneMod_prime _ 433))
      (oneMod_prime _ 487824887233 prime_487824887233)
  exact family_pm_nec 16 3 2 21692160 (5 * 7 * 13 * 17 * 19 * 37 * 73 * 97 * 241 * 257 * 577 * 673 * 38737)
    (3 ^ 3) (109 * 433 * 487824887233)
    3520 3840 1635520 3098880 26 K (by norm_num) (by norm_num) (by omega) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) hK (by norm_num) (by norm_num)
    (by decide +kernel) hU (by decide +kernel) (by decide +kernel) c0 (by decide +kernel) test

/-- The classes left open for x = 16 p^k by theorem sixteen_prime_power all fail,
    except possibly p = 3 with k % 3098880 = 1635520, and p = 241. -/
theorem sixteen_closed (p k : ℕ) (hk : k ≠ 0)
    (h : (p = 3 ∧ (k % 4 = 0 ∨ k % 16 = 8 ∨ k % 256 = 64)) ∨ (p = 13 ∧ k % 4 = 2) ∨
      (p = 43 ∧ (k % 8 = 4 ∨ k % 256 = 192)) ∨ (p = 193 ∧ k % 8 = 2) ∨
      (p = 241 ∧ k % 4 = 1) ∨ (p = 643 ∧ k % 16 = 4))
    (hn3 : p = 3 → k % 3098880 ≠ 1635520) (hn241 : p ≠ 241) :
    ¬ ((16 * p ^ k) ^ 4 - 1 ∣ 2 ^ (16 * p ^ k) - 1) := by
  rcases h with ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩
  · intro test
    have h1 := nec_16_3_0_mod_4 k (by omega) (by omega) test
    exact hn3 rfl (nec_16_3_3520_mod_3840 k h1 test)
  · exact excl_16_13_2_mod_4 k h (by omega)
  · rcases h with h | h
    · exact excl_16_43_4_mod_8 k h (by omega)
    · exact excl_16_43_192_mod_256 k h (by omega)
  · exact excl_16_193_2_mod_8 k h (by omega)
  · exact (hn241 rfl).elim
  · exact excl_16_643_4_mod_16 k h (by omega)

end HaslerLevels

namespace HaslerLevelsS
export HaslerLevels (high_order geom_prime geom_divisor split_test pow_period gcd_level pm pm_spec lucas_pm factors cop_ppow class_index prime_excl prime_487824887233)

-- The merged R2.H4.R1 proves the case j = 1.
/-- Every divisor of U has its residue modulo m in the list S. -/
def Res (m U : ℕ) (S : List ℕ) : Prop := ∀ d, d ∣ U → d % m ∈ S

theorem res_prime (m q : ℕ) (hq : q.Prime := by norm_num) (hm : 1 < m := by norm_num) : Res m q [1, q % m] := by
  intro d hd
  rcases (Nat.dvd_prime hq).mp hd with rfl | rfl
  · rw [Nat.mod_eq_of_lt hm]; simp
  · simp

theorem res_mul (m a b : ℕ) (S T : List ℕ) (ha : Res m a S) (hb : Res m b T) :
    Res m (a * b) (S.flatMap (fun s => T.map (fun u => s * u % m))) := by
  intro d hd
  obtain ⟨d1, d2, h1, h2, rfl⟩ := Nat.dvd_mul.mp hd
  rw [List.mem_flatMap]
  refine ⟨d1 % m, ha d1 h1, ?_⟩
  rw [List.mem_map]
  exact ⟨d2 % m, hb d2 h2, (Nat.mul_mod d1 d2 m).symm⟩

/-- The three congruence conditions at one level, allowing any residue in S for the
    undetermined part of each gcd. -/
def chkS (m Ns : ℕ) (S : List ℕ) (xr : ℕ) : Bool :=
  S.any (fun s => s * Nat.gcd (xr - 1) Ns % m == m - 1) &&
    S.any (fun s => s * Nat.gcd (xr + 1) Ns % m == 1) &&
    S.any (fun s => s * Nat.gcd (xr ^ 2 + 1) Ns % m == 1)

theorem coreS (x xr m Ns A U M : ℕ) (S : List ℕ) (hx : 0 < x) (hxr : 0 < xr) (hm : 1 < m)
    (hmx : m ∣ x) (hM : M = A * (U * Ns)) (hU : Res m U S) (hUN : Nat.Coprime U Ns)
    (hA : Nat.Coprime (x ^ 4 - 1) A) (hmod : x ≡ xr [MOD Ns])
    (lev : ∀ v, v ∣ x ^ 4 - 1 → v.gcd M ≡ v [MOD m]) : chkS m Ns S xr = true := by
  obtain ⟨f1, f2, f3⟩ := factors x hx
  have red : ∀ v v', v ∣ x ^ 4 - 1 → v ≡ v' [MOD Ns] → ∀ r, v % m = r →
      S.any (fun s => s * Nat.gcd v' Ns % m == r) = true := by
    intro v v' hv hvv r hr
    have cop : Nat.Coprime A v := (Nat.Coprime.coprime_dvd_left hv hA).symm
    have h1 := lev v hv
    rw [hM, Nat.Coprime.gcd_mul_left_cancel_right (U * Ns) cop, Nat.Coprime.gcd_mul v hUN] at h1
    have h3 : (v.gcd U * v.gcd Ns) % m = v % m := h1
    rw [List.any_eq_true]
    refine ⟨v.gcd U % m, hU _ (Nat.gcd_dvd_right v U), ?_⟩
    rw [beq_iff_eq, ← hr, ← hvv.gcd_eq, Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod]
    exact h3
  obtain ⟨c, hc⟩ := hmx
  have hc0 : c ≠ 0 := by
    rintro rfl
    simp at hc
    omega
  obtain ⟨c', rfl⟩ : ∃ c', c = c' + 1 := ⟨c - 1, by omega⟩
  have e1 : (x - 1) % m = m - 1 := by
    have h1 : x - 1 = (m - 1) + m * c' := by
      rw [hc, Nat.mul_succ]; omega
    rw [h1, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]
  have e2 : (x + 1) % m = 1 := by rw [hc, Nat.mul_add_mod, Nat.mod_eq_of_lt hm]
  have e3 : (x ^ 2 + 1) % m = 1 := by
    rw [hc, show (m * (c' + 1)) ^ 2 + 1 = m * ((c' + 1) * (m * (c' + 1))) + 1 by ring,
      Nat.mul_add_mod, Nat.mod_eq_of_lt hm]
  have m1 : x - 1 ≡ xr - 1 [MOD Ns] := by
    apply Nat.ModEq.add_right_cancel' 1
    rw [Nat.sub_add_cancel hx, Nat.sub_add_cancel hxr]
    exact hmod
  simp only [chkS, Bool.and_eq_true]
  exact ⟨⟨red _ _ f1 m1 _ e1, red _ _ f2 (hmod.add_right 1) _ e2⟩,
    red _ _ f3 ((hmod.pow 2).add_right 1) _ e3⟩

/-- Necessary condition at level j for x = t p^K to pass the test. -/
theorem levelS (t p j L Ns A U f K : ℕ) (S : List ℕ) (ht : 0 < t) (hp : p.Prime) (hj : j < K)
    (hL : 0 < L) (hf : L < 2 ^ f) (hNs : 0 < Ns)
    (hM : 2 ^ (t * p ^ j) - 1 = A * (U * Ns)) (hU : Res (p ^ (j + 1)) U S)
    (hUN : Nat.Coprime U Ns) (hper : pm Ns f p L = 1 % Ns)
    (hA : Nat.Coprime ((t * p ^ K) ^ 4 - 1) A)
    (test : (t * p ^ K) ^ 4 - 1 ∣ 2 ^ (t * p ^ K) - 1) :
    chkS (p ^ (j + 1)) Ns S (t * pm Ns f p (K % L) + Ns) = true := by
  have hx : 0 < t * p ^ K := Nat.mul_pos ht (Nat.pow_pos hp.pos)
  have e : j + (K - j) = K := by omega
  have lev : ∀ v, v ∣ (t * p ^ K) ^ 4 - 1 → v.gcd (2 ^ (t * p ^ j) - 1) ≡ v [MOD p ^ (j + 1)] := by
    intro v hv
    have hn : ¬ p ∣ v := by
      intro h
      have h4 : p ∣ (t * p ^ K) ^ 4 :=
        dvd_pow (dvd_mul_of_dvd_right (dvd_pow_self p (by omega)) t) (by norm_num)
      have h5 := Nat.dvd_sub h4 (h.trans hv)
      rw [Nat.sub_sub_self (Nat.one_le_pow _ _ hx)] at h5
      exact hp.not_dvd_one h5
    exact gcd_level t p j (K - j) v ht hp hn (by rw [e]; exact hv.trans test)
  have hlt : K % L < 2 ^ f := lt_trans (Nat.mod_lt _ hL) hf
  have hper' : p ^ L ≡ 1 [MOD Ns] := by
    rw [pm_spec Ns f p L hf] at hper
    exact hper
  have hmod : t * p ^ K ≡ t * pm Ns f p (K % L) + Ns [MOD Ns] := by
    rw [pm_spec Ns f p _ hlt]
    have h1 := (pow_period p K L Ns hper').mul_left t
    have h2 := (Nat.mod_modEq (p ^ (K % L)) Ns).symm.mul_left t
    have h3 : t * (p ^ (K % L) % Ns) ≡ t * (p ^ (K % L) % Ns) + Ns [MOD Ns] :=
      (Nat.add_mod_right _ _).symm
    exact (h1.trans h2).trans h3
  exact coreS (t * p ^ K) (t * pm Ns f p (K % L) + Ns) (p ^ (j + 1)) Ns A U _ S hx
    (by omega) (Nat.one_lt_pow (by omega) hp.one_lt)
    (dvd_mul_of_dvd_right (pow_dvd_pow p hj) t) hM hU hUN hA hmod lev

/-- One level as a necessary condition: from the class K % b = a, passing forces K % b2 = a2. -/
theorem familyS_nec (t p j L Ns A U a b a2 b2 f K : ℕ) (S : List ℕ) (ht : 0 < t) (hp : p.Prime)
    (hj : j < K) (hbpos : 0 < b) (hb : b ∣ L) (hL : 0 < L) (hb2 : b2 ∣ L) (hKa : K % b = a)
    (hf : L < 2 ^ f) (hNs : 0 < Ns)
    (hM : 2 ^ (t * p ^ j) - 1 = A * (U * Ns)) (hU : Res (p ^ (j + 1)) U S)
    (hUN : Nat.Coprime U Ns) (hper : pm Ns f p L = 1 % Ns)
    (hA : Nat.Coprime ((t * p ^ K) ^ 4 - 1) A)
    (hcheck : (List.range (L / b)).all
      (fun i => (a + b * i) % b2 == a2 ||
        !chkS (p ^ (j + 1)) Ns S (t * pm Ns f p (a + b * i) + Ns)) = true)
    (test : (t * p ^ K) ^ 4 - 1 ∣ 2 ^ (t * p ^ K) - 1) : K % b2 = a2 := by
  obtain ⟨hr, hi⟩ := class_index K L a b hbpos hb hL hKa
  have hall := List.all_eq_true.mp hcheck _ (List.mem_range.mpr hi)
  rw [← hr, levelS t p j L Ns A U f K S ht hp hj hL hf hNs hM hU hUN hper hA test] at hall
  simp at hall
  rw [← Nat.mod_mod_of_dvd K hb2]
  exact hall

theorem prime_1151709203540183 : Nat.Prime 1151709203540183 := by
  apply lucas_pm 1151709203540183 5 52 [2, 7, 17, 907481, 5332469] (by norm_num) (by norm_num)
    (by decide +kernel) _ (by decide +kernel)
  intro q hq hd
  have key : ∀ r e : ℕ, r.Prime → q ∣ r ^ e → q = r := fun r e hr h =>
    (Nat.prime_dvd_prime_iff_eq hq hr).mp (hq.dvd_of_dvd_pow h)
  have e : 1151709203540183 - 1 = 2 ^ 1 * 7 ^ 1 * 17 ^ 1 * 907481 ^ 1 * 5332469 ^ 1 := by norm_num
  rw [e] at hd
  rcases hq.dvd_mul.mp hd with hd | h
  · rcases hq.dvd_mul.mp hd with hd | h
    · rcases hq.dvd_mul.mp hd with hd | h
      · rcases hq.dvd_mul.mp hd with h | h
        · have h0 := key 2 1 (by norm_num) h
          subst h0
          decide
        · have h0 := key 7 1 (by norm_num) h
          subst h0
          decide
      · have h0 := key 17 1 (by norm_num) h
        subst h0
        decide
    · have h0 := key 907481 1 (by norm_num) h
      subst h0
      decide
  · have h0 := key 5332469 1 (by norm_num) h
    subst h0
    decide

theorem prime_2303418407080367 : Nat.Prime 2303418407080367 := by
  apply lucas_pm 2303418407080367 5 53 [2, 1151709203540183] (by norm_num) (by norm_num)
    (by decide +kernel) _ (by decide +kernel)
  intro q hq hd
  have key : ∀ r e : ℕ, r.Prime → q ∣ r ^ e → q = r := fun r e hr h =>
    (Nat.prime_dvd_prime_iff_eq hq hr).mp (hq.dvd_of_dvd_pow h)
  have e : 2303418407080367 - 1 = 2 ^ 1 * 1151709203540183 ^ 1 := by norm_num
  rw [e] at hd
  rcases hq.dvd_mul.mp hd with h | h
  · have h0 := key 2 1 (by norm_num) h
    subst h0
    decide
  · have h0 := key 1151709203540183 1 prime_1151709203540183 h
    subst h0
    decide

theorem prime_9617693216923364371801 : Nat.Prime 9617693216923364371801 := by
  apply lucas_pm 9617693216923364371801 11 75 [2, 3, 5, 6959, 2303418407080367] (by norm_num) (by norm_num)
    (by decide +kernel) _ (by decide +kernel)
  intro q hq hd
  have key : ∀ r e : ℕ, r.Prime → q ∣ r ^ e → q = r := fun r e hr h =>
    (Nat.prime_dvd_prime_iff_eq hq hr).mp (hq.dvd_of_dvd_pow h)
  have e : 9617693216923364371801 - 1 = 2 ^ 3 * 3 ^ 1 * 5 ^ 2 * 6959 ^ 1 * 2303418407080367 ^ 1 := by norm_num
  rw [e] at hd
  rcases hq.dvd_mul.mp hd with hd | h
  · rcases hq.dvd_mul.mp hd with hd | h
    · rcases hq.dvd_mul.mp hd with hd | h
      · rcases hq.dvd_mul.mp hd with h | h
        · have h0 := key 2 3 (by norm_num) h
          subst h0
          decide
        · have h0 := key 3 1 (by norm_num) h
          subst h0
          decide
      · have h0 := key 5 2 (by norm_num) h
        subst h0
        decide
    · have h0 := key 6959 1 (by norm_num) h
      subst h0
      decide
  · have h0 := key 2303418407080367 1 prime_2303418407080367 h
    subst h0
    decide

theorem prime_24929060818265360451708193 : Nat.Prime 24929060818265360451708193 := by
  apply lucas_pm 24929060818265360451708193 15 86 [2, 3, 9617693216923364371801] (by norm_num) (by norm_num)
    (by decide +kernel) _ (by decide +kernel)
  intro q hq hd
  have key : ∀ r e : ℕ, r.Prime → q ∣ r ^ e → q = r := fun r e hr h =>
    (Nat.prime_dvd_prime_iff_eq hq hr).mp (hq.dvd_of_dvd_pow h)
  have e : 24929060818265360451708193 - 1 = 2 ^ 5 * 3 ^ 4 * 9617693216923364371801 ^ 1 := by norm_num
  rw [e] at hd
  rcases hq.dvd_mul.mp hd with hd | h
  · rcases hq.dvd_mul.mp hd with h | h
    · have h0 := key 2 5 (by norm_num) h
      subst h0
      decide
    · have h0 := key 3 4 (by norm_num) h
      subst h0
      decide
  · have h0 := key 9617693216923364371801 1 prime_9617693216923364371801 h
    subst h0
    decide

theorem prime_138991501037953 : Nat.Prime 138991501037953 := by
  apply lucas_pm 138991501037953 5 48 [2, 3, 79, 509081623] (by norm_num) (by norm_num)
    (by decide +kernel) _ (by decide +kernel)
  intro q hq hd
  have key : ∀ r e : ℕ, r.Prime → q ∣ r ^ e → q = r := fun r e hr h =>
    (Nat.prime_dvd_prime_iff_eq hq hr).mp (hq.dvd_of_dvd_pow h)
  have e : 138991501037953 - 1 = 2 ^ 7 * 3 ^ 3 * 79 ^ 1 * 509081623 ^ 1 := by norm_num
  rw [e] at hd
  rcases hq.dvd_mul.mp hd with hd | h
  · rcases hq.dvd_mul.mp hd with hd | h
    · rcases hq.dvd_mul.mp hd with h | h
      · have h0 := key 2 7 (by norm_num) h
        subst h0
        decide
      · have h0 := key 3 3 (by norm_num) h
        subst h0
        decide
    · have h0 := key 79 1 (by norm_num) h
      subst h0
      decide
  · have h0 := key 509081623 1 (by norm_num) h
    subst h0
    decide

/-- Level 3 inside the class K % 3098880 = 1635520: x = 16 * 3^K fails the test. -/
theorem excl_16_3_class (K : ℕ) (hc : K % 3098880 = 1635520) :
    ¬ ((16 * 3 ^ K) ^ 4 - 1 ∣ 2 ^ (16 * 3 ^ K) - 1) := by
  intro test
  have hx : 0 < 16 * 3 ^ K := by positivity
  have hpx : 3 ∣ 16 * 3 ^ K := dvd_mul_of_dvd_right (dvd_pow_self 3 (by omega)) 16
  have c0 := cop_ppow (16 * 3 ^ K) 3 4 (by norm_num) hpx hx
  have c1 := prime_excl 16 3 87211 5814 3098880 38 1635520 3098880 K (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) hc (by norm_num) (by decide +kernel) (by decide +kernel) hx
  have c2 := prime_excl 16 3 262657 14592 3098880 39 1635520 3098880 K (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) hc (by norm_num) (by decide +kernel) (by decide +kernel) hx
  have c3 := prime_excl 16 3 279073 7752 3098880 38 1635520 3098880 K (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) hc (by norm_num) (by decide +kernel) (by decide +kernel) hx
  have c4 := prime_excl 16 3 209924353 34987392 3098880 50 1635520 3098880 K (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) hc (by norm_num) (by decide +kernel) (by decide +kernel) hx
  have c5 := prime_excl 16 3 4261383649 44389413 3098880 50 1635520 3098880 K (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) hc (by norm_num) (by decide +kernel) (by decide +kernel) hx
  have c6 := prime_excl 16 3 138991501037953 5791312543248 3098880 67 1635520 3098880 K prime_138991501037953 (by norm_num) (by norm_num)
    (by norm_num) hc (by norm_num) (by decide +kernel) (by decide +kernel) hx
  have h := familyS_nec 16 3 3 65076480 (5 * 7 * 13 * 17 * 19 * 37 * 73 * 97 * 109 * 241 * 257 * 433 * 577 * 673 * 38737) (3 ^ 4 * 87211 * 262657 * 279073 * 209924353 * 4261383649 * 138991501037953) (246241 * 33975937 * 487824887233 * 24929060818265360451708193) 1635520 3098880 65076480 65076480 27 K _
    (by norm_num) (by norm_num) (by omega) (by norm_num) (by norm_num) (by norm_num) (dvd_refl _)
    hc (by norm_num) (by norm_num) (by decide +kernel) (res_mul _ (246241 * 33975937 * 487824887233) 24929060818265360451708193 _ _ (res_mul _ (246241 * 33975937) 487824887233 _ _ (res_mul _ (246241) 33975937 _ _ (res_prime _ 246241) (res_prime _ 33975937)) (res_prime _ 487824887233 prime_487824887233)) (res_prime _ 24929060818265360451708193 prime_24929060818265360451708193)) (by decide +kernel)
    (by decide +kernel) ((((((c0.mul_right c1).mul_right c2).mul_right c3).mul_right c4).mul_right c5).mul_right c6) (by decide +kernel) test
  have h2 := Nat.mod_lt K (by norm_num : 0 < 65076480)
  omega

end HaslerLevelsS

theorem OMA.solution : OMA.R_oeis_a000215_R2_H4_R1_H3_R3.H1 := by
  intro p k hk h test
  have h241 : p ≠ 241 := by
    rcases h with ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> norm_num
  have h' : (p = 3 ∧ (k % 4 = 0 ∨ k % 16 = 8 ∨ k % 256 = 64)) ∨ (p = 13 ∧ k % 4 = 2) ∨
      (p = 43 ∧ (k % 8 = 4 ∨ k % 256 = 192)) ∨ (p = 193 ∧ k % 8 = 2) ∨
      (p = 241 ∧ k % 4 = 1) ∨ (p = 643 ∧ k % 16 = 4) := by
    rcases h with h | h | h | h | h
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr (Or.inl h))
    · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h))))
  by_cases hc : p = 3 ∧ k % 3098880 = 1635520
  · obtain ⟨rfl, hc⟩ := hc
    exact HaslerLevelsS.excl_16_3_class k hc test
  · exact HaslerLevels.sixteen_closed p k hk h' (fun h3 h4 => hc ⟨h3, h4⟩) h241 test
