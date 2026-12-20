import OMAReductions.R_oeis_a344620_R1
import Mathlib
open Nat (ModEq ble ble_eq factorial)
open Finset

-- Step oeis-a344620.R1.H1: hypothesis H1 of reduction oeis-a344620.R1 (all primes 828 < p ≤ 10^6)

/-!
Finite check of the step `oeis-a344620.R1.H1`.

For every prime `828 < p ≤ 10^6` some `a` from a fixed list of 51 witnesses satisfies
`2 ≤ a`, `a^2 + 2 ≤ p` and passes Euler's criterion for `2a`, `a^2 - 1` and `a^2 + 1`.
The kernel checks this for all odd `n` in `[829, 1000828]` in 100 blocks of 5000 numbers each;
a composite `n` is skipped through a nontrivial gcd with a product of small primes
(primes up to 31 for `n ≤ 1000`, primes up to 1000 otherwise). Euler's criterion
(`legendreSym.eq_pow`) turns each test into `jacobiSym = 1`.
-/

namespace OMA.P_a344620

def pm (m : ℕ) : ℕ → ℕ → ℕ → ℕ → ℕ
  | 0, _, _, acc => acc
  | f + 1, b, e, acc =>
    bif e == 0 then acc else pm m f (b * b % m) (e / 2) (bif e % 2 == 1 then acc * b % m else acc)

def eu (n x : ℕ) : Bool := pm n 20 (x % n) (n / 2) 1 == 1

def good (n a : ℕ) : Bool :=
  ble 2 a && ble (a * a + 2) n && eu n (2 * a) && eu n (a * a - 1) && eu n (a * a + 1)

def wit : List ℕ := [18, 50, 8, 2, 32, 98, 72, 25, 15, 27, 20, 71, 17, 57, 51, 70, 78, 12, 80, 16, 35, 13, 19, 11, 33, 77, 29, 55, 87, 74, 28, 41, 48, 44, 42, 95, 66, 90, 21, 14, 45, 54, 23, 85, 10, 24, 83, 4, 6, 9, 62]

def bigP : ℕ := 19590340644999083431262508198206381046123972390589368223882605328968666316379870661851951648789482321596229559115436019149189529725215266728292282990852649023362731392404017939142010958261393634959471483757196721672243410067118516227661133135192488848989914892157188308679896875137439519338903968094905549750386407106033836586660683539201011635917900039904495065203299749542985993134669814805318474080581207891125910

def smallQ : ℕ := 200560490130

def ok (n : ℕ) : Bool :=
  !(Nat.gcd n (bif ble n 1000 then smallQ else bigP) == 1) || wit.any (good n)

def allOk : ℕ → ℕ → Bool
  | 0, _ => true
  | k + 1, n => ok n && allOk k (n + 2)

theorem ckd1 (ν3 : _) (h : allOk 5000 (829 + 10000 * ν3) = true := by decide +kernel) :
    allOk 5000 (829 + 10000 * ν3) = true := h

def blk0 := ckd1 0

def blk1 := ckd1 1

def blk2 := ckd1 2

def blk3 := ckd1 3

def blk4 := ckd1 4

def blk5 := ckd1 5

def blk6 := ckd1 6

def blk7 := ckd1 7

def blk8 := ckd1 8

def blk9 := ckd1 9

def blk10 := ckd1 10

def blk11 := ckd1 11

def blk12 := ckd1 12

def blk13 := ckd1 13

def blk14 := ckd1 14

def blk15 := ckd1 15

def blk16 := ckd1 16

def blk17 := ckd1 17

def blk18 := ckd1 18

def blk19 := ckd1 19

def blk20 := ckd1 20

def blk21 := ckd1 21

def blk22 := ckd1 22

def blk23 := ckd1 23

def blk24 := ckd1 24

def blk25 := ckd1 25

def blk26 := ckd1 26

def blk27 := ckd1 27

def blk28 := ckd1 28

def blk29 := ckd1 29

def blk30 := ckd1 30

def blk31 := ckd1 31

def blk32 := ckd1 32

def blk33 := ckd1 33

def blk34 := ckd1 34

def blk35 := ckd1 35

def blk36 := ckd1 36

def blk37 := ckd1 37

def blk38 := ckd1 38

def blk39 := ckd1 39

def blk40 := ckd1 40

def blk41 := ckd1 41

def blk42 := ckd1 42

def blk43 := ckd1 43

def blk44 := ckd1 44

def blk45 := ckd1 45

def blk46 := ckd1 46

def blk47 := ckd1 47

def blk48 := ckd1 48

def blk49 := ckd1 49

def blk50 := ckd1 50

def blk51 := ckd1 51

def blk52 := ckd1 52

def blk53 := ckd1 53

def blk54 := ckd1 54

def blk55 := ckd1 55

def blk56 := ckd1 56

def blk57 := ckd1 57

def blk58 := ckd1 58

def blk59 := ckd1 59

def blk60 := ckd1 60

def blk61 := ckd1 61

def blk62 := ckd1 62

def blk63 := ckd1 63

def blk64 := ckd1 64

def blk65 := ckd1 65

def blk66 := ckd1 66

def blk67 := ckd1 67

def blk68 := ckd1 68

def blk69 := ckd1 69

def blk70 := ckd1 70

def blk71 := ckd1 71

def blk72 := ckd1 72

def blk73 := ckd1 73

def blk74 := ckd1 74

def blk75 := ckd1 75

def blk76 := ckd1 76

def blk77 := ckd1 77

def blk78 := ckd1 78

def blk79 := ckd1 79

def blk80 := ckd1 80

def blk81 := ckd1 81

def blk82 := ckd1 82

def blk83 := ckd1 83

def blk84 := ckd1 84

def blk85 := ckd1 85

def blk86 := ckd1 86

def blk87 := ckd1 87

def blk88 := ckd1 88

def blk89 := ckd1 89

def blk90 := ckd1 90

def blk91 := ckd1 91

def blk92 := ckd1 92

def blk93 := ckd1 93

def blk94 := ckd1 94

def blk95 := ckd1 95

def blk96 := ckd1 96

def blk97 := ckd1 97

def blk98 := ckd1 98

def blk99 := ckd1 99

lemma blocks : ∀ i < 100, allOk 5000 (829 + 10000 * i) = true := by
  intro i hi
  interval_cases i
  exacts [blk0, blk1, blk2, blk3, blk4, blk5, blk6, blk7, blk8, blk9, blk10, blk11, blk12, blk13, blk14, blk15, blk16, blk17, blk18, blk19, blk20, blk21, blk22, blk23, blk24, blk25, blk26, blk27, blk28, blk29, blk30, blk31, blk32, blk33, blk34, blk35, blk36, blk37, blk38, blk39, blk40, blk41, blk42, blk43, blk44, blk45, blk46, blk47, blk48, blk49, blk50, blk51, blk52, blk53, blk54, blk55, blk56, blk57, blk58, blk59, blk60, blk61, blk62, blk63, blk64, blk65, blk66, blk67, blk68, blk69, blk70, blk71, blk72, blk73, blk74, blk75, blk76, blk77, blk78, blk79, blk80, blk81, blk82, blk83, blk84, blk85, blk86, blk87, blk88, blk89, blk90, blk91, blk92, blk93, blk94, blk95, blk96, blk97, blk98, blk99]

lemma pm_spec (m : ℕ) : ∀ f b e acc, e < 2 ^ f → pm m f b e acc ≡ acc * b ^ e [MOD m] := by
  intro f
  induction f with
  | zero =>
    intro b e acc he
    have : e = 0 := by simpa using he
    subst this
    simp [pm, ModEq]
  | succ f ih =>
    intro b e acc he
    by_cases h0 : e = 0
    · subst h0
      simp [pm, ModEq]
    · have hlt : e / 2 < 2 ^ f := by
        rw [Nat.div_lt_iff_lt_mul (by norm_num)]
        rw [pow_succ] at he
        exact he
      have hrec := ih (b * b % m) (e / 2) (bif e % 2 == 1 then acc * b % m else acc) hlt
      have hstep : pm m (f + 1) b e acc
          = pm m f (b * b % m) (e / 2) (bif e % 2 == 1 then acc * b % m else acc) := by
        have hb : (e == 0) = false := by simpa using h0
        show (bif e == 0 then acc else _) = _
        rw [hb]; rfl
      rw [hstep]
      refine hrec.trans ?_
      have hsq : (b * b % m) ^ (e / 2) ≡ (b * b) ^ (e / 2) [MOD m] := (Nat.mod_modEq _ _).pow _
      have hsplit : b ^ e = (b * b) ^ (e / 2) * b ^ (e % 2) := by
        rw [← pow_two, ← pow_mul, ← pow_add, Nat.div_add_mod]
      rw [hsplit]
      rcases Nat.mod_two_eq_zero_or_one e with h | h
      · simp only [h, pow_zero, mul_one]
        have : ((0 : ℕ) == 1) = false := rfl
        simp only [this, cond_false]
        exact hsq.mul_left _
      · simp only [h, pow_one]
        have : ((1 : ℕ) == 1) = true := rfl
        simp only [this, cond_true]
        calc acc * b % m * (b * b % m) ^ (e / 2)
            ≡ acc * b * (b * b) ^ (e / 2) [MOD m] := (Nat.mod_modEq _ _).mul hsq
          _ = acc * ((b * b) ^ (e / 2) * b) := by ring

lemma eu_spec {n x : ℕ} (hn : n ≤ 1000000) (h : eu n x = true) : ((x : ZMod n)) ^ (n / 2) = 1 := by
  have h1 : pm n 20 (x % n) (n / 2) 1 = 1 := by simpa [eu] using h
  have h2 := pm_spec n 20 (x % n) (n / 2) 1 (by omega)
  rw [h1] at h2
  have h3 := (ZMod.natCast_eq_natCast_iff _ _ _).2 h2
  simpa using h3.symm

lemma euler {p x : ℕ} (hp : p.Prime) (h2 : 2 < p) (h : ((x : ZMod p)) ^ (p / 2) = 1) :
    jacobiSym (x : ℤ) p = 1 := by
  have : Fact p.Prime := ⟨hp⟩
  rw [← jacobiSym.legendreSym.to_jacobiSym]
  have hx : ((x : ℤ) : ZMod p) ≠ 0 := by
    intro h0
    have : (x : ZMod p) = 0 := by simpa using h0
    rw [this, zero_pow (by omega)] at h
    exact zero_ne_one h
  have he := legendreSym.eq_pow p (x : ℤ)
  rcases legendreSym.eq_one_or_neg_one p hx with h1 | h1
  · exact h1
  · exfalso
    rw [h1] at he
    have hm : ((-1 : ℤ) : ZMod p) = 1 := by rw [he]; simpa using h
    have _f : Fact (2 < p) := ⟨h2⟩
    exact ZMod.neg_one_ne_one (by simpa using hm)

lemma allOk_spec : ∀ k n, allOk k n = true → ∀ j < k, ok (n + 2 * j) = true := by
  intro k
  induction k with
  | zero => intro n _ j hj; omega
  | succ k ih =>
    intro n h j hj
    simp only [allOk, Bool.and_eq_true] at h
    rcases j with _ | j
    · simpa using h.1
    · have := ih (n + 2) h.2 j (by omega)
      rw [show n + 2 * (j + 1) = n + 2 + 2 * j by ring]
      exact this

lemma bigP_dvd : bigP ∣ factorial 1000 := Nat.dvd_of_mod_eq_zero (by decide +kernel)

lemma smallQ_dvd : smallQ ∣ factorial 31 := Nat.dvd_of_mod_eq_zero (by decide +kernel)

lemma gcd_one {p : ℕ} (hp : p.Prime) (h : 829 ≤ p) :
    Nat.gcd p (bif ble p 1000 then smallQ else bigP) = 1 := by
  have key : ∀ (N M : ℕ), N ∣ factorial M → M < p → Nat.gcd p N = 1 := by
    intro N M hN hM
    exact (Nat.Prime.coprime_iff_not_dvd hp).2 fun hd =>
      absurd ((hp.dvd_factorial).1 (hd.trans hN)) (by omega)
  by_cases hb : p ≤ 1000
  · have : ble p 1000 = true := ble_eq.mpr hb
    rw [this]
    exact key _ _ smallQ_dvd (by omega)
  · have : ble p 1000 = false := Bool.eq_false_iff.2 fun h => hb (ble_eq.mp h)
    rw [this]
    exact key _ _ bigP_dvd (by omega)

theorem solution : ∀ p : ℕ, p.Prime → 828 < p → p ≤ 1000000 →
    ∃ a ∈ Finset.Icc 2 (p-2).sqrt, jacobiSym (2*a : ℕ) p +
      jacobiSym (a^2-1 : ℕ) p + jacobiSym (a^2+1 : ℕ) p = 3 := by
  intro p hp h1 h2
  have hodd : p % 2 = 1 := (Nat.Prime.eq_two_or_odd hp).resolve_left (by omega)
  have hi : (p - 829) / 10000 < 100 := by omega
  have hj : (p - 829) % 10000 / 2 < 5000 := by omega
  have hpe : 829 + 10000 * ((p - 829) / 10000) + 2 * ((p - 829) % 10000 / 2) = p := by omega
  have hok := allOk_spec _ _ (blocks _ hi) _ hj
  rw [hpe] at hok
  simp only [ok, gcd_one hp (by omega), beq_self_eq_true, Bool.not_true, Bool.false_or,
    List.any_eq_true] at hok
  obtain ⟨a, -, ha⟩ := hok
  simp only [good, Bool.and_eq_true, ble_eq] at ha
  obtain ⟨⟨⟨⟨h2a, hsq⟩, e1⟩, e2⟩, e3⟩ := ha
  refine ⟨a, mem_Icc.2 ⟨h2a, Nat.le_sqrt.2 (by omega)⟩, ?_⟩
  rw [sq, euler hp (by omega) (eu_spec h2 e1), euler hp (by omega) (eu_spec h2 e2),
    euler hp (by omega) (eu_spec h2 e3)]
  norm_num

end OMA.P_a344620

theorem OMA.solution : OMA.R_oeis_a344620_R1.H1 := OMA.P_a344620.solution
