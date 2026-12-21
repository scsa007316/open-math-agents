import OMAReductions.R_oeis_a000215_R2_H4_R1_H3_R3
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.NumberTheory.LucasPrimality
import Mathlib.Tactic
set_option maxRecDepth 100000 in
section

-- Problem: step oeis-a000215.R2.H4.R1.H3.R3.H2 (x = 32 p^k in Hasler's converse).
-- Method: the exponent-stripping lemma, applied level by level to x - 1, x + 1 and x^2 + 1, with
-- kernel-checked certificates (Lucas certificates for the primes).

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
    (h : v ∣ 2 ^ (t * p ^ (j + k)) - 1 := by rw [e]; exact hv.trans test) :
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
    exact gcd_level t p j (K - j) v ht hp hn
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

theorem cop_ppow (x p e : ℕ) (hpx : p ∣ x) (hx : 0 < x) (hp : p.Prime := by norm_num) :
    Nat.Coprime (x ^ 4 - 1) (p ^ e) := by
  apply Nat.Coprime.pow_right
  rw [Nat.coprime_comm, hp.coprime_iff_not_dvd]
  intro h
  have h5 := Nat.dvd_sub (dvd_pow hpx (by norm_num : 4 ≠ 0)) h
  rw [Nat.sub_sub_self (Nat.one_le_pow _ _ hx)] at h5
  exact hp.not_dvd_one h5

/-- A prime q that never divides x^4 - 1 in the class K % b = a. -/
theorem prime_excl (t p q E P f a b K : ℕ)
    (hKa : K % b = a)
    
    
    (hx : 0 < t * p ^ K) (hq : q.Prime := by norm_num) (hP : 0 < P := by norm_num) (hbpos : 0 < b := by norm_num) (hb : b ∣ P := by norm_num) (hf : 4 * E * P < 2 ^ f := by norm_num) (hper : pm q f p (4 * E * P) = 1 % q := by decide +kernel) (hcheck : (List.range (P / b)).all
      (fun i => pm q f t (4 * E) * pm q f p (4 * E * (a + b * i)) % q != 1 % q) = true := by decide +kernel) : Nat.Coprime ((t * p ^ K) ^ 4 - 1) q := by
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

/-- A fixed divisor q of x^4-1 forces the prime d to divide x, by
    inspecting a single period of powers of two modulo q. -/
theorem exclude (t p period r q o d k : ℕ) (ht : 0 < t) (hp : 0 < p)
    (hper : (p ^ 4) ^ period ≡ 1 [MOD q]) (hr : t ^ 4 * (p ^ 4) ^ r ≡ 1 [MOD q])
    (hk : k % period = r) (ho : 0 < o) (htwo : 2 ^ o ≡ 1 [MOD q])
    (hcheck : ∀ u : Fin o, 2 ^ (u : ℕ) ≡ 1 [MOD q] → d ∣ (u : ℕ))
    (hdo : d ∣ o) (hd : d.Prime) (hdt : ¬ d ∣ t) (hdp : ¬ d ∣ p) :
    ¬ ((t * p ^ k) ^ 4 - 1 ∣ 2 ^ (t * p ^ k) - 1) := by
  let x := t * p ^ k
  have hx : 0 < x := Nat.mul_pos ht (Nat.pow_pos hp)
  have hfour : x ^ 4 ≡ 1 [MOD q] := by
    change (t * p ^ k) ^ 4 ≡ 1 [MOD q]
    rw [mul_pow, ← pow_mul, mul_comm k 4, pow_mul]
    exact ((pow_period (p ^ 4) k period q hper).mul_left (t ^ 4)).trans (hk ▸ hr)
  intro h
  have qdiv := (Nat.modEq_iff_dvd' (Nat.one_le_pow _ _ hx)).mp hfour.symm
  have qtwo := qdiv.trans h
  have hmod : 1 ≡ 2 ^ x [MOD q] := (Nat.modEq_iff_dvd' (Nat.one_le_pow x 2 (by decide))).mpr qtwo
  have small := (hmod.trans (pow_period 2 x o q htwo)).symm
  have ds := hcheck ⟨x % o, Nat.mod_lt _ ho⟩ small
  have dx : d ∣ x := by
    rw [← Nat.mod_add_div x o]
    exact dvd_add ds (dvd_mul_of_dvd_left hdo _)
  rcases hd.dvd_mul.mp dx with h | h
  · exact hdt h
  · exact hdp (hd.dvd_of_dvd_pow h)

theorem exclude_32_715827883 (k : ℕ) :
    ¬ ((32 * 715827883 ^ k) ^ 4 - 1 ∣ 2 ^ (32 * 715827883 ^ k) - 1) := by
  apply exclude 32 715827883 1 0 11 10 5 k <;> first | assumption | exact Nat.mod_one k | decide +kernel

theorem exclude_32_331 (k : ℕ) :
    ¬ ((32 * 331 ^ k) ^ 4 - 1 ∣ 2 ^ (32 * 331 ^ k) - 1) := by
  apply exclude 32 331 1 0 11 10 5 k <;> first | assumption | exact Nat.mod_one k | decide +kernel

theorem exclude_32_3 (k : ℕ) (hk : k % 2 = 0) :
    ¬ ((32 * 3 ^ k) ^ 4 - 1 ∣ 2 ^ (32 * 3 ^ k) - 1) := by
  apply exclude 32 3 2 0 41 20 5 k <;> first | assumption | exact Nat.mod_one k | decide +kernel

theorem exclude_32_43 (k : ℕ) :
    ¬ ((32 * 43 ^ k) ^ 4 - 1 ∣ 2 ^ (32 * 43 ^ k) - 1) := by
  apply exclude 32 43 1 0 11 10 5 k <;> first | assumption | exact Nat.mod_one k | decide +kernel

theorem exclude_32_643 (k : ℕ) :
    ¬ ((32 * 643 ^ k) ^ 4 - 1 ∣ 2 ^ (32 * 643 ^ k) - 1) := by
  apply exclude 32 643 1 0 25 20 5 k <;> first | exact Nat.mod_one k | decide +kernel

theorem excl_32_3_1_mod_4 (K : ℕ) (hK : K % 4 = 1) (hj : 1 < K) :
    ¬ ((32 * 3 ^ K) ^ 4 - 1 ∣ 2 ^ (32 * 3 ^ K) - 1) := by
  have hx : 0 < 32 * 3 ^ K := by positivity
  have hpx : 3 ∣ 32 * 3 ^ K := dvd_mul_of_dvd_right (dvd_pow_self 3 (by omega)) 32
  have c0 := cop_ppow (32 * 3 ^ K) 3 2 hpx hx
  have c1 := prime_excl 32 3 65537 8192 4 19 1 4 K
    hK hx
  have c2 := prime_excl 32 3 22253377 695418 4 25 1 4 K
    hK hx
  exact family 32 3 1 26880 (5 * 7 * 13 * 17 * 97 * 193 * 241 * 257 * 673) (3 ^ 2 * 65537 * 22253377) 1 4 K hj
    hK ((c0.mul_right c1).mul_right c2)

theorem excl_32_11_14336_mod_65536 (K : ℕ) (hK : K % 65536 = 14336) (hj : 0 < K) :
    ¬ ((32 * 11 ^ K) ^ 4 - 1 ∣ 2 ^ (32 * 11 ^ K) - 1) := by
  have hx : 0 < 32 * 11 ^ K := by positivity
  have hpx : 11 ∣ 32 * 11 ^ K := dvd_mul_of_dvd_right (dvd_pow_self 11 (by omega)) 32
  have c0 := cop_ppow (32 * 11 ^ K) 11 0 hpx hx
  exact family 32 11 0 65536 (3 * 5 * 17 * 257 * 65537) (11 ^ 0) 14336 65536 K hj
    hK c0

/-- Every exponent class that the merged reduction oeis-a000215.R2.H4.R1
    (theorem thirtytwo_prime_power) leaves open for x = 32 p^k fails the test. -/
theorem thirtytwo_closed (p k : ℕ) (hk : k ≠ 0)
    (h : (p = 3 ∧ (k % 4 = 1 ∨ k % 16 = 10 ∨ k % 256 = 16 ∨ k % 65536 = 51200)) ∨
      (p = 11 ∧ k % 65536 = 14336) ∨ (p = 43 ∧ (k % 8 = 5 ∨ k % 256 = 240)) ∨
      (p = 331 ∧ k % 65536 = 14336) ∨ (p = 643 ∧ k % 16 = 5) ∨
      (p = 715827883 ∧ k % 32 = 5)) :
    ¬ ((32 * p ^ k) ^ 4 - 1 ∣ 2 ^ (32 * p ^ k) - 1) := by
  rcases h with ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩
  · by_cases h1 : k % 4 = 1
    · by_cases hk1 : k = 1
      · subst hk1
        decide +kernel
      · exact excl_32_3_1_mod_4 k h1 (by omega)
    · exact exclude_32_3 k (by omega)
  · exact excl_32_11_14336_mod_65536 k h (by omega)
  · exact exclude_32_43 k
  · exact exclude_32_331 k
  · exact exclude_32_643 k
  · exact exclude_32_715827883 k

end HaslerLevels

theorem OMA.solution : OMA.R_oeis_a000215_R2_H4_R1_H3_R3.H2 := by
  intro p k hk h
  exact HaslerLevels.thirtytwo_closed p k hk h
