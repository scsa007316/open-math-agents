import OMAReductions.R_oeis_a216944_R1
open Bool (and_eq_true)
open List (contains_eq_mem)
open Nat

private def primesLeB : List ℕ := [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157]

private def tinyP : List ℕ := [2, 3, 5, 7, 11, 13]

private lemma tinyP_iff (m : ℕ) (hm : m ≤ 16) : tinyP.contains m = true ↔ m.Prime := by
  have : ∀ x : Fin 17, tinyP.contains x.1 = true ↔ x.1.Prime := by decide
  exact this ⟨m, by omega⟩

private def isPrime16 (m : ℕ) : Bool :=
  if m ≤ 16 then tinyP.contains m else tinyP.all (fun q => m % q != 0)

private lemma isPrime16_iff (m : ℕ) (hm : m ≤ 158) : isPrime16 m = true ↔ m.Prime := by
  unfold isPrime16
  split_ifs with hle
  · exact tinyP_iff m hle
  · simp only [List.all_eq_true, bne_iff_ne, ne_eq]
    constructor
    · intro h
      by_contra hnp
      have hmin_p : m.minFac.Prime := minFac_prime (by omega)
      have hmin_sq : m.minFac ^ 2 ≤ m := minFac_sq_le_self (by omega) hnp
      have hmin_le : m.minFac ≤ 16 := by nlinarith
      have hmem : m.minFac ∈ tinyP := by
        simpa [contains_eq_mem] using (tinyP_iff m.minFac hmin_le).2 hmin_p
      exact h m.minFac hmem (dvd_iff_mod_eq_zero.1 (minFac_dvd m))
    · intro hp q hqm hmod
      have hqle : q ≤ 16 := by
        have : ∀ x ∈ tinyP, x ≤ 16 := by decide
        exact this q hqm
      have hqp : q.Prime := (tinyP_iff q hqle).1 (by simpa [contains_eq_mem] using hqm)
      rcases hp.eq_one_or_self_of_dvd q (dvd_of_mod_eq_zero hmod) with h1 | h1
      · have := hqp.two_le; omega
      · omega

private def checkPrimIff (start : ℕ) : ℕ → Bool
  | 0 => true
  | k + 1 => (primesLeB.contains (start + k) == isPrime16 (start + k)) && checkPrimIff start k

private lemma checkPrimIff_sound (start : ℕ) :
    ∀ k : ℕ, checkPrimIff start k = true → ∀ m : ℕ, start ≤ m → m < start + k → primesLeB.contains m = isPrime16 m
  | 0, _, m, h1, h2 => by omega
  | k + 1, h, m, h1, h2 => by
    simp only [checkPrimIff, and_eq_true, beq_iff_eq] at h
    by_cases heq : m = start + k
    · subst heq; exact h.1
    · exact checkPrimIff_sound start k h.2 m h1 (by omega)

private lemma primesLeB_iff (m : ℕ) (hm : m ≤ 158) : primesLeB.contains m = true ↔ m.Prime := by
  rw [← isPrime16_iff m hm]
  suffices h : primesLeB.contains m = isPrime16 m by rw [h]

  if hc0 : m < 50 then exact checkPrimIff_sound 0 50 rfl m (by omega) hc0
  else
  if hc1 : m < 100 then exact checkPrimIff_sound 50 50 rfl m (by omega) hc1
  else
  if hc2 : m < 150 then exact checkPrimIff_sound 100 50 rfl m (by omega) hc2
  else
  exact checkPrimIff_sound 150 9 rfl m (by omega) (by omega)

private def isPrimeFast (n : ℕ) : Bool :=
  if n ≤ 158 then primesLeB.contains n else primesLeB.all (fun q => n % q != 0)

private lemma isPrimeFast_iff (n : ℕ) (hn : n < 25281) : isPrimeFast n = true ↔ n.Prime := by
  unfold isPrimeFast
  split_ifs with hle
  · exact primesLeB_iff n hle
  · simp only [List.all_eq_true, bne_iff_ne, ne_eq]
    constructor
    · intro h
      by_contra hnp
      have hmin_p : n.minFac.Prime := minFac_prime (by omega)
      have hmin_sq : n.minFac ^ 2 ≤ n := minFac_sq_le_self (by omega) hnp
      have hmin_le : n.minFac ≤ 158 := by nlinarith
      have hmem : n.minFac ∈ primesLeB := by
        simpa [contains_eq_mem] using (primesLeB_iff n.minFac hmin_le).2 hmin_p
      exact h n.minFac hmem (dvd_iff_mod_eq_zero.1 (minFac_dvd n))
    · intro hp q hqm hmod
      have hqle : q ≤ 158 := by
        have : ∀ x ∈ primesLeB, x ≤ 158 := by decide
        exact this q hqm
      have hqp : q.Prime := (primesLeB_iff q hqle).1 (by simpa [contains_eq_mem] using hqm)
      rcases hp.eq_one_or_self_of_dvd q (dvd_of_mod_eq_zero hmod) with h1 | h1
      · have := hqp.two_le; omega
      · omega

private def checkOddWits (start : ℕ) : List ℕ → Bool
  | [] => true
  | p :: ps =>
    let ok := if p == 0 then !isPrimeFast start
      else
        let q := start + 3 - 3 * p
        (3 ≤ p) && (p < 25281) && (3 * p ≤ start) && (3 ≤ q) && (q < 25281) && isPrimeFast p && isPrimeFast q
    ok && checkOddWits (start + 2) ps

private lemma checkOddWits_sound :
    ∀ (start : ℕ) (ws : List ℕ), start % 2 = 1 → start + 2 * ws.length ≤ 25281 → checkOddWits start ws = true →
      ∀ r : ℕ, r.Prime → r % 2 = 1 → start ≤ r → r < start + 2 * ws.length →
        ∃ p q : ℕ, p.Prime ∧ p ≠ 2 ∧ q.Prime ∧ q ≠ 2 ∧ 3 * p + q - 3 = r
  | _, [], _, _, _, r, _, _, h1, h2 => by simp at h2; omega
  | start, p :: ps, hst, hbd, h, r, hr_prime, hr, h1, h2 => by
    simp only [checkOddWits, and_eq_true] at h
    by_cases heq : r = start
    · subst heq
      have hok := h.1
      by_cases hp0 : p = 0
      · subst hp0
        simp only [beq_self_eq_true, ↓reduceIte, Bool.not_eq_true'] at hok
        have hr_t : isPrimeFast r = true := (isPrimeFast_iff r (by simp at hbd; omega)).2 hr_prime
        rw [hr_t] at hok; cases hok
      · have hp0b : (p == 0) = false := beq_false_of_ne hp0
        simp only [hp0b, Bool.false_eq_true, ↓reduceIte, and_eq_true, decide_eq_true_eq] at hok
        rcases hok with ⟨⟨⟨⟨⟨⟨hp3, hpb⟩, h3p⟩, hq3⟩, hqb⟩, hpp⟩, hqp⟩
        exact ⟨p, r + 3 - 3 * p, (isPrimeFast_iff p hpb).1 hpp, by omega, (isPrimeFast_iff _ hqb).1 hqp, by omega, by omega⟩
    · exact checkOddWits_sound (start + 2) ps (by omega) (by simp at hbd ⊢; omega) h.2 r hr_prime hr (by omega) (by simp at h2; omega)

def Q (ν2 ν3 : ℕ) : Prop := ∀ r : ℕ, r.Prime → r % 2 = 1 → ν2 ≤ r → r < ν3 → ∃ p q : ℕ, p.Prime ∧ p ≠ 2 ∧ q.Prime ∧ q ≠ 2 ∧ 3 * p + q - 3 = r

private lemma ch0 : Q 11 111 :=
  checkOddWits_sound 11 [3, 3, 0, 3, 3, 0, 3, 0, 0, 3, 5, 0, 0, 3, 0, 5, 3, 0, 3, 0, 0, 3, 0, 0, 3, 7, 0, 0, 3, 0, 5, 3, 0, 0, 3, 0, 5, 0, 0, 3, 0, 0, 0, 7, 0, 5, 3, 0, 3, 3] (by omega) (by decide) rfl
private lemma ch1 : Q 111 211 :=
  checkOddWits_sound 111 [0, 3, 0, 0, 0, 0, 0, 0, 7, 0, 7, 0, 0, 3, 5, 0, 0, 0, 0, 5, 5, 0, 0, 3, 0, 0, 3, 0, 7, 0, 0, 3, 0, 0, 3, 7, 0, 0, 0, 0, 5, 5, 0, 3, 3, 0, 0, 0, 0, 0] (by omega) (by decide) rfl
private lemma ch2 : Q 211 311 :=
  checkOddWits_sound 211 [5, 0, 0, 0, 0, 0, 5, 0, 11, 3, 0, 3, 0, 0, 3, 5, 0, 0, 0, 0, 5, 0, 0, 3, 0, 0, 3, 0, 0, 3, 11, 0, 0, 3, 0, 5, 3, 0, 0, 0, 0, 5, 0, 0, 0, 0, 0, 0, 11, 0] (by omega) (by decide) rfl
private lemma ch3 : Q 311 411 :=
  checkOddWits_sound 311 [7, 3, 0, 3, 0, 0, 0, 0, 0, 0, 7, 0, 0, 3, 0, 0, 0, 0, 11, 5, 0, 3, 0, 0, 3, 0, 0, 0, 7, 0, 0, 3, 0, 0, 3, 0, 11, 0, 0, 3, 0, 0, 0, 7, 0, 5, 0, 0, 0, 5] (by omega) (by decide) rfl
private lemma ch4 : Q 411 511 :=
  checkOddWits_sound 411 [0, 0, 0, 0, 7, 5, 0, 0, 0, 0, 5, 5, 0, 0, 3, 0, 5, 0, 0, 3, 0, 0, 0, 7, 0, 5, 3, 0, 3, 0, 0, 0, 0, 0, 5, 0, 0, 0, 11, 0, 5, 0, 0, 0, 5, 0, 5, 0, 0, 3] (by omega) (by decide) rfl
private lemma ch5 : Q 511 611 :=
  checkOddWits_sound 511 [0, 0, 0, 0, 0, 5, 13, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 3, 0, 0, 0, 0, 13, 0, 0, 3, 0, 0, 3, 11, 0, 0, 3, 0, 0, 0, 0, 7, 0, 0, 3, 0, 0, 3, 11, 0, 0, 3, 0] (by omega) (by decide) rfl
private lemma ch6 : Q 611 711 :=
  checkOddWits_sound 611 [0, 3, 0, 7, 3, 0, 0, 0, 0, 0, 5, 0, 0, 0, 0, 17, 5, 0, 3, 0, 0, 3, 0, 0, 3, 7, 0, 0, 0, 0, 0, 5, 0, 7, 0, 0, 3, 0, 0, 0, 7, 0, 0, 0, 0, 7, 0, 0, 0, 7] (by omega) (by decide) rfl
private lemma ch7 : Q 711 811 :=
  checkOddWits_sound 711 [0, 0, 0, 0, 7, 0, 0, 0, 7, 0, 0, 3, 0, 0, 3, 0, 23, 0, 0, 0, 5, 0, 0, 3, 0, 7, 0, 0, 0, 5, 0, 5, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 13, 0, 0, 0, 0, 0, 5] (by omega) (by decide) rfl
private lemma ch8 : Q 811 911 :=
  checkOddWits_sound 811 [19, 0, 0, 0, 0, 5, 5, 0, 3, 3, 0, 0, 0, 0, 5, 0, 0, 0, 0, 0, 0, 11, 0, 7, 3, 0, 3, 0, 0, 0, 0, 0, 0, 7, 0, 7, 3, 0, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 11, 0] (by omega) (by decide) rfl
private lemma ch9 : Q 911 1011 :=
  checkOddWits_sound 911 [11, 0, 0, 0, 5, 0, 0, 0, 0, 7, 0, 0, 0, 7, 0, 5, 0, 0, 3, 0, 0, 3, 0, 0, 0, 0, 0, 0, 11, 0, 7, 0, 0, 3, 0, 0, 3, 0, 0, 0, 19, 0, 0, 3, 0, 0, 0, 0, 0, 5] (by omega) (by decide) rfl
private lemma ch10 : Q 1011 1111 :=
  checkOddWits_sound 1011 [0, 11, 0, 0, 3, 5, 0, 0, 0, 0, 5, 5, 0, 0, 3, 0, 0, 0, 0, 7, 5, 0, 0, 0, 0, 5, 5, 0, 0, 3, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 11, 3, 0, 3, 0, 0, 3, 0, 0, 3] (by omega) (by decide) rfl
private lemma ch11 : Q 1111 1211 :=
  checkOddWits_sound 1111 [0, 0, 0, 11, 0, 0, 3, 0, 0, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 17, 11, 0, 0, 0, 0, 5, 0, 0, 0, 7, 0, 0, 0, 0, 7, 0, 0, 3, 0, 0, 3, 0, 0, 0, 11, 0, 0, 0, 0] (by omega) (by decide) rfl
private lemma ch12 : Q 1211 1311 :=
  checkOddWits_sound 1211 [0, 5, 0, 11, 0, 0, 3, 0, 0, 3, 7, 0, 0, 3, 0, 0, 0, 0, 0, 5, 0, 0, 0, 0, 11, 0, 0, 0, 0, 0, 0, 0, 0, 7, 11, 0, 3, 0, 0, 3, 5, 0, 0, 3, 0, 5, 3, 0, 3, 0] (by omega) (by decide) rfl
private lemma ch13 : Q 1311 1411 :=
  checkOddWits_sound 1311 [0, 0, 0, 0, 5, 7, 0, 0, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 19, 0, 0, 3, 0, 0, 3, 0, 0, 0, 19, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 13] (by omega) (by decide) rfl
private lemma ch14 : Q 1411 1511 :=
  checkOddWits_sound 1411 [0, 0, 0, 0, 0, 0, 41, 0, 7, 3, 0, 3, 0, 0, 3, 0, 0, 0, 7, 0, 5, 3, 0, 0, 3, 0, 0, 0, 0, 0, 5, 0, 0, 0, 0, 11, 5, 0, 3, 3, 0, 3, 0, 0, 3, 0, 0, 0, 0, 0] (by omega) (by decide) rfl
private lemma ch15 : Q 1511 1611 :=
  checkOddWits_sound 1511 [5, 0, 0, 0, 0, 0, 5, 0, 0, 0, 17, 0, 0, 0, 0, 0, 5, 0, 0, 3, 0, 11, 0, 0, 3, 0, 0, 0, 7, 0, 5, 0, 0, 0, 5, 0, 5, 0, 0, 0, 0, 0, 0, 7, 0, 7, 0, 0, 3, 5] (by omega) (by decide) rfl
private lemma ch16 : Q 1611 1711 :=
  checkOddWits_sound 1611 [0, 3, 0, 0, 3, 5, 0, 0, 3, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 11, 0, 0, 3, 0, 11, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 11, 0, 11, 3, 0, 0, 0, 0, 5] (by omega) (by decide) rfl
private lemma ch17 : Q 1711 1811 :=
  checkOddWits_sound 1711 [0, 0, 0, 0, 0, 5, 11, 0, 0, 0, 0, 5, 0, 0, 0, 7, 0, 0, 3, 0, 0, 3, 0, 0, 3, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 3, 0, 19, 3, 0, 0, 0, 0, 0, 5, 0, 0, 0, 0] (by omega) (by decide) rfl
private lemma ch18 : Q 1811 1911 :=
  checkOddWits_sound 1811 [31, 0, 0, 0, 0, 0, 5, 0, 0, 0, 11, 0, 0, 0, 0, 0, 0, 0, 13, 0, 0, 0, 0, 0, 0, 11, 0, 0, 3, 0, 17, 3, 0, 3, 3, 0, 0, 0, 0, 5, 0, 0, 0, 0, 0, 5, 0, 0, 3, 0] (by omega) (by decide) rfl
private lemma ch19 : Q 1911 2011 :=
  checkOddWits_sound 1911 [0, 3, 0, 0, 0, 0, 0, 0, 0, 0, 7, 19, 0, 0, 0, 0, 0, 0, 0, 7, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 23, 0, 0, 3, 0, 0, 0, 13, 0, 0, 3, 0, 7, 3, 0, 3, 0, 0, 0] (by omega) (by decide) rfl
private lemma ch20 : Q 2011 2111 :=
  checkOddWits_sound 2011 [5, 0, 0, 3, 0, 0, 0, 0, 11, 5, 0, 0, 0, 0, 5, 0, 0, 0, 0, 0, 0, 13, 0, 0, 0, 0, 13, 0, 0, 3, 0, 0, 0, 0, 0, 5, 11, 0, 3, 3, 0, 0, 0, 0, 5, 0, 0, 0, 0, 0] (by omega) (by decide) rfl
private lemma ch21 : Q 2111 2211 :=
  checkOddWits_sound 2111 [5, 11, 0, 0, 0, 0, 0, 0, 0, 7, 7, 0, 0, 3, 0, 5, 3, 0, 0, 0, 0, 5, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 23, 0, 19, 0] (by omega) (by decide) rfl
private lemma ch22 : Q 2211 2311 :=
  checkOddWits_sound 2211 [0, 3, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 11, 7, 0, 3, 0, 0, 0, 5, 0, 0, 0, 0, 0, 0, 0, 11, 7, 0, 3, 0, 0, 0, 5, 0, 0, 3, 0, 0, 3, 0, 11, 0, 0, 0, 0, 0, 5] (by omega) (by decide) rfl
private lemma ch23 : Q 2311 2411 :=
  checkOddWits_sound 2311 [7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 13, 0, 0, 3, 11, 0, 0, 3, 0, 5, 0, 0, 3, 0, 0, 0, 0, 0, 0, 11, 0, 0, 3, 0, 11, 3, 0, 0, 3, 0, 5, 0, 0, 3, 0, 0, 0, 0, 0] (by omega) (by decide) rfl
private lemma ch24 : Q 2411 2511 :=
  checkOddWits_sound 2411 [5, 0, 0, 3, 0, 0, 3, 0, 0, 0, 0, 0, 0, 17, 0, 7, 0, 0, 3, 0, 0, 0, 0, 0, 5, 0, 0, 0, 11, 0, 0, 3, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 11, 0, 0, 0] (by omega) (by decide) rfl
private lemma ch25 : Q 2511 2611 :=
  checkOddWits_sound 2511 [0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 19, 0, 0, 0, 7, 0, 5, 0, 0, 3, 5, 0, 0, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 11, 0, 0, 0, 0, 0, 5, 13, 0, 0, 0, 0, 0, 0, 0, 7] (by omega) (by decide) rfl
private lemma ch26 : Q 2611 2711 :=
  checkOddWits_sound 2611 [0, 0, 0, 23, 0, 5, 0, 0, 0, 0, 0, 5, 0, 0, 0, 0, 0, 0, 11, 0, 0, 0, 0, 13, 5, 0, 3, 0, 0, 0, 5, 0, 0, 3, 0, 0, 3, 0, 11, 3, 0, 3, 0, 0, 3, 0, 0, 0, 7, 0] (by omega) (by decide) rfl
private lemma ch27 : Q 2711 2811 :=
  checkOddWits_sound 2711 [5, 3, 0, 0, 3, 0, 0, 0, 0, 7, 5, 0, 0, 0, 0, 5, 0, 0, 0, 7, 0, 5, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 13, 0, 0, 0, 0, 0, 5, 29, 0, 0, 3, 0, 5, 3, 0, 0, 0] (by omega) (by decide) rfl
private lemma ch28 : Q 2811 2911 :=
  checkOddWits_sound 2811 [0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 11, 0, 7, 0, 0, 3, 0, 0, 0, 7, 0, 0, 3, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 11, 0, 0, 0, 0, 7, 0, 0, 3, 0, 0, 3] (by omega) (by decide) rfl
private lemma ch29 : Q 2911 3011 :=
  checkOddWits_sound 2911 [0, 0, 0, 11, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 5, 0, 0, 0, 0, 0, 0, 13, 0, 7, 0, 0, 3, 0, 0, 3, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 11, 11, 0, 0, 0, 0] (by omega) (by decide) rfl
private lemma ch30 : Q 3011 3111 :=
  checkOddWits_sound 3011 [5, 0, 0, 0, 7, 0, 5, 0, 0, 0, 0, 0, 0, 7, 0, 7, 0, 0, 0, 5, 0, 0, 0, 0, 0, 5, 0, 0, 3, 0, 0, 0, 0, 0, 5, 0, 29, 0, 0, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 11] (by omega) (by decide) rfl
private lemma ch31 : Q 3111 3211 :=
  checkOddWits_sound 3111 [0, 0, 0, 0, 11, 5, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 19, 0, 11, 3, 0, 0, 0, 0, 0, 5, 0, 0, 3, 0, 19, 0, 0, 0, 0, 0, 5, 0, 0, 3] (by omega) (by decide) rfl
private lemma ch32 : Q 3211 3311 :=
  checkOddWits_sound 3211 [0, 0, 0, 11, 0, 5, 0, 0, 0, 5, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 11, 13, 0, 3, 3, 0, 0, 0, 0, 0, 5, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 17, 11, 0, 0, 3, 0] (by omega) (by decide) rfl
private lemma ch33 : Q 3311 3411 :=
  checkOddWits_sound 3311 [0, 3, 0, 0, 3, 0, 23, 0, 0, 3, 5, 0, 0, 0, 0, 0, 5, 0, 7, 0, 0, 0, 0, 0, 5, 7, 0, 0, 0, 0, 5, 5, 0, 0, 0, 0, 0, 0, 0, 7, 7, 0, 0, 0, 0, 0, 0, 0, 7, 0] (by omega) (by decide) rfl
private lemma ch34 : Q 3411 3511 :=
  checkOddWits_sound 3411 [0, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 31, 0, 0, 0, 0, 0, 0, 0, 13, 0, 0, 0, 23, 0, 5, 3, 0, 3, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 11, 0, 0, 0, 11, 0, 0, 0, 0, 0] (by omega) (by decide) rfl
private lemma ch35 : Q 3511 3611 :=
  checkOddWits_sound 3511 [5, 0, 0, 3, 0, 0, 0, 0, 13, 5, 0, 3, 0, 0, 3, 5, 0, 0, 3, 0, 0, 0, 0, 7, 5, 0, 0, 0, 0, 0, 5, 0, 0, 0, 0, 17, 5, 0, 0, 0, 0, 5, 0, 0, 0, 0, 0, 0, 13, 0] (by omega) (by decide) rfl
private lemma ch36 : Q 3611 3711 :=
  checkOddWits_sound 3611 [0, 3, 0, 13, 0, 0, 3, 0, 0, 0, 7, 0, 0, 3, 0, 0, 3, 0, 0, 0, 0, 0, 0, 0, 13, 0, 0, 0, 0, 0, 5, 11, 0, 3, 0, 0, 0, 0, 0, 0, 7, 0, 0, 3, 0, 11, 0, 0, 0, 5] (by omega) (by decide) rfl
private lemma ch37 : Q 3711 3811 :=
  checkOddWits_sound 3711 [0, 0, 0, 0, 7, 0, 0, 0, 7, 0, 0, 3, 0, 0, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 29, 0, 0, 3, 11, 0, 0, 0, 0, 5, 0, 0, 0, 0, 0, 0, 19, 0, 7, 0, 0, 3, 0, 0, 0] (by omega) (by decide) rfl
private lemma ch38 : Q 3811 3911 :=
  checkOddWits_sound 3811 [0, 0, 0, 0, 0, 7, 11, 0, 0, 0, 0, 5, 0, 0, 0, 0, 0, 0, 19, 0, 7, 3, 0, 0, 0, 0, 5, 0, 0, 0, 0, 0, 0, 11, 0, 7, 0, 0, 0, 5, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0] (by omega) (by decide) rfl
private lemma ch39 : Q 3911 4011 :=
  checkOddWits_sound 3911 [11, 0, 0, 3, 5, 0, 3, 0, 0, 3, 5, 0, 0, 0, 0, 0, 5, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 13, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 23, 0, 0, 0, 0, 0, 5, 13, 0, 3, 0] (by omega) (by decide) rfl
private lemma ch40 : Q 4011 4111 :=
  checkOddWits_sound 4011 [0, 3, 0, 0, 3, 7, 0, 0, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 11, 11, 0, 0, 3, 0, 0, 0, 0, 0, 0, 0, 19, 0, 0, 3, 0, 0, 0, 0, 0, 5, 13, 0, 0, 3, 0, 0, 0, 0, 0] (by omega) (by decide) rfl
private lemma ch41 : Q 4111 4211 :=
  checkOddWits_sound 4111 [5, 0, 0, 0, 0, 0, 0, 0, 13, 7, 0, 3, 0, 0, 3, 0, 0, 0, 0, 0, 0, 19, 0, 7, 3, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 17, 0, 0, 0, 0] (by omega) (by decide) rfl
private lemma ch42 : Q 4211 4311 :=
  checkOddWits_sound 4211 [19, 0, 0, 3, 7, 0, 0, 0, 0, 5, 5, 0, 0, 0, 0, 5, 5, 0, 0, 0, 0, 5, 0, 0, 3, 7, 0, 0, 0, 0, 5, 5, 0, 0, 0, 0, 5, 0, 0, 3, 0, 0, 0, 13, 0, 0, 0, 0, 0, 0] (by omega) (by decide) rfl
private lemma ch43 : Q 4311 4411 :=
  checkOddWits_sound 4311 [0, 0, 0, 0, 0, 0, 0, 0, 11, 0, 0, 0, 0, 17, 5, 0, 0, 0, 0, 5, 0, 0, 0, 7, 0, 0, 3, 0, 0, 0, 0, 13, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 3, 0, 0, 0, 0, 0, 5] (by omega) (by decide) rfl
private lemma ch44 : Q 4411 4511 :=
  checkOddWits_sound 4411 [0, 0, 0, 0, 0, 5, 23, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 3, 0, 11, 0, 0, 3, 0, 0, 3, 0, 0, 0, 0, 0, 0, 0, 0, 7, 13, 0, 0, 0, 0, 5, 0, 0, 0, 0, 0, 0, 23, 0] (by omega) (by decide) rfl
private lemma ch45 : Q 4511 4611 :=
  checkOddWits_sound 4511 [0, 3, 0, 13, 3, 0, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 11, 11, 0, 0, 0, 0, 0, 5, 0, 0, 3, 0, 0, 0, 0, 0, 0, 0, 13, 0, 0, 0, 11, 0, 0, 3, 0, 0, 3, 0, 0, 0] (by omega) (by decide) rfl
private lemma ch46 : Q 4611 4711 :=
  checkOddWits_sound 4611 [0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 19, 7, 0, 3, 0, 0, 3, 5, 0, 0, 3, 0, 0, 3, 0, 0, 0, 0, 11, 0, 0, 3, 0, 0, 0, 0, 0, 5, 0, 0, 0, 0, 0, 5, 0, 0, 0] (by omega) (by decide) rfl
private lemma ch47 : Q 4711 4811 :=
  checkOddWits_sound 4711 [0, 0, 0, 0, 0, 7, 23, 0, 0, 3, 0, 5, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 11, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 19, 0, 13, 3, 0, 3, 0, 0, 3, 5, 0, 0, 0, 0] (by omega) (by decide) rfl
private lemma ch48 : Q 4811 4911 :=
  checkOddWits_sound 4811 [0, 5, 0, 7, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 11, 0, 0, 0, 0, 19, 0, 0, 3, 0, 0, 0, 0, 0, 5, 0, 0, 0, 0, 0, 0, 31, 0, 0, 3] (by omega) (by decide) rfl
private lemma ch49 : Q 4911 5011 :=
  checkOddWits_sound 4911 [0, 0, 0, 0, 11, 0, 0, 0, 0, 0, 5, 11, 0, 3, 0, 0, 3, 0, 0, 0, 7, 0, 0, 3, 0, 0, 0, 0, 11, 5, 0, 3, 0, 0, 0, 0, 0, 0, 7, 0, 0, 3, 0, 0, 3, 0, 11, 0, 0, 3] (by omega) (by decide) rfl
private lemma ch50 : Q 5011 5111 :=
  checkOddWits_sound 5011 [5, 0, 0, 0, 0, 5, 5, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 5, 0, 0, 0, 13, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 11, 0, 0, 3, 0, 0, 0, 0, 0, 5, 31, 0, 0, 3, 0] (by omega) (by decide) rfl
private lemma ch51 : Q 5111 5211 :=
  checkOddWits_sound 5111 [0, 3, 0, 0, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 17, 0, 0, 3, 0, 0, 0, 0, 0, 0, 17, 0, 7, 0, 0, 0, 5, 0, 0, 0, 0, 7, 0, 0, 0, 7, 0, 0, 0, 0, 0, 5] (by omega) (by decide) rfl
private lemma ch52 : Q 5211 5311 :=
  checkOddWits_sound 5211 [0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 29, 3, 0, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 11, 0, 0, 0, 0, 0, 5, 0, 0, 3, 17, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 3, 0, 0, 3] (by omega) (by decide) rfl
private lemma ch53 : Q 5311 5411 :=
  checkOddWits_sound 5311 [0, 0, 0, 0, 0, 0, 31, 0, 0, 0, 0, 11, 0, 0, 0, 0, 0, 0, 23, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 11, 0, 0, 3, 0, 0, 3, 0, 0, 3, 0, 0, 0, 29, 0] (by omega) (by decide) rfl
private lemma ch54 : Q 5411 5511 :=
  checkOddWits_sound 5411 [0, 3, 0, 7, 3, 0, 0, 0, 0, 0, 5, 0, 0, 3, 0, 17, 3, 0, 0, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 11, 0, 0, 3, 11, 0, 3, 0, 0, 0, 0, 0, 0, 0, 0, 7, 19, 0, 3, 0] (by omega) (by decide) rfl
private lemma ch55 : Q 5511 5611 :=
  checkOddWits_sound 5511 [0, 0, 0, 0, 5, 7, 0, 0, 3, 0, 5, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 11, 0, 0, 3, 0, 0, 3, 0, 19, 0, 0, 0, 5, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0] (by omega) (by decide) rfl
private lemma ch56 : Q 5611 5711 :=
  checkOddWits_sound 5611 [0, 0, 0, 0, 0, 0, 19, 0, 0, 0, 0, 0, 0, 0, 17, 7, 0, 0, 3, 0, 5, 3, 0, 3, 3, 0, 0, 0, 0, 5, 0, 0, 0, 0, 0, 0, 11, 0, 0, 3, 0, 13, 0, 0, 0, 5, 0, 0, 0, 0] (by omega) (by decide) rfl
private lemma ch57 : Q 5711 5811 :=
  checkOddWits_sound 5711 [7, 0, 0, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 13, 0, 11, 3, 0, 0, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 11, 0, 23, 0, 0, 0, 5, 0, 0, 0, 0, 7, 0, 0, 3, 0] (by omega) (by decide) rfl
private lemma ch58 : Q 5811 5911 :=
  checkOddWits_sound 5811 [0, 3, 0, 0, 0, 11, 0, 0, 3, 0, 0, 0, 0, 0, 5, 0, 11, 0, 0, 3, 5, 0, 0, 3, 0, 5, 0, 0, 3, 5, 0, 0, 0, 0, 5, 5, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 3, 0, 0, 0] (by omega) (by decide) rfl
private lemma ch59 : Q 5911 6011 :=
  checkOddWits_sound 5911 [0, 0, 0, 0, 0, 0, 19, 0, 11, 0, 0, 0, 0, 0, 5, 0, 0, 0, 0, 0, 0, 11, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 19, 0, 0, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 19, 0] (by omega) (by decide) rfl
private lemma ch60 : Q 6011 6111 :=
  checkOddWits_sound 6011 [11, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 11, 0, 0, 3, 0, 7, 0, 0, 3, 0, 0, 0, 0, 0, 0, 11, 0, 0, 3, 0, 0, 3, 0, 0, 0, 0, 13, 5, 0, 0, 0, 0, 5, 0, 0, 0, 0] (by omega) (by decide) rfl
private lemma ch61 : Q 6111 6211 :=
  checkOddWits_sound 6111 [0, 5, 0, 0, 0, 11, 0, 0, 0, 0, 7, 5, 0, 0, 0, 0, 5, 0, 0, 0, 7, 0, 0, 0, 0, 0, 5, 0, 0, 0, 0, 11, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 19, 13, 0, 3, 0, 0, 0] (by omega) (by decide) rfl
private lemma ch62 : Q 6211 6311 :=
  checkOddWits_sound 6211 [5, 0, 0, 3, 0, 7, 0, 0, 0, 5, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 13, 0, 0, 3, 0, 0, 3, 19, 0, 0, 3, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 5, 11, 0, 0, 0, 0] (by omega) (by decide) rfl
private lemma ch63 : Q 6311 6411 :=
  checkOddWits_sound 6311 [5, 0, 0, 3, 0, 0, 3, 0, 0, 3, 0, 0, 0, 13, 0, 0, 3, 0, 0, 0, 0, 11, 0, 0, 3, 7, 0, 0, 3, 0, 0, 3, 0, 0, 3, 0, 0, 0, 0, 11, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0] (by omega) (by decide) rfl
private lemma ch64 : Q 6411 6511 :=
  checkOddWits_sound 6411 [0, 0, 0, 0, 0, 17, 0, 0, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 31, 11, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 29, 0, 0, 0, 5, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0] (by omega) (by decide) rfl
private lemma ch65 : Q 6511 6611 :=
  checkOddWits_sound 6511 [0, 0, 0, 0, 0, 11, 0, 0, 0, 17, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 11, 3, 0, 0, 0, 0, 5, 0, 0, 3, 7, 0, 0, 3, 0, 5, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 11, 0] (by omega) (by decide) rfl
private lemma ch66 : Q 6611 6711 :=
  checkOddWits_sound 6611 [0, 0, 0, 0, 5, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 19, 0, 0, 3, 19, 0, 0, 0, 0, 0, 5, 0, 0, 3, 0, 0, 0, 0, 11, 5, 0, 0, 0, 0, 5, 5, 0, 0, 3] (by omega) (by decide) rfl
private lemma ch67 : Q 6711 6811 :=
  checkOddWits_sound 6711 [0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 11, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 37, 11, 0, 0, 0, 0, 0, 0, 0, 7, 7, 0, 0, 0, 0, 5, 5, 0, 0, 0, 0, 5, 0, 0, 0] (by omega) (by decide) rfl
private lemma ch68 : Q 6811 6911 :=
  checkOddWits_sound 6811 [0, 0, 0, 0, 0, 0, 11, 0, 13, 3, 0, 3, 0, 0, 0, 5, 0, 0, 0, 0, 0, 0, 0, 11, 0, 0, 3, 0, 0, 3, 11, 0, 0, 0, 0, 0, 5, 0, 0, 0, 0, 0, 0, 0, 11, 0, 0, 0, 13, 0] (by omega) (by decide) rfl
private lemma ch69 : Q 6911 7011 :=
  checkOddWits_sound 6911 [5, 0, 0, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 11, 23, 0, 0, 0, 0, 5, 5, 0, 0, 3, 0, 5, 0, 0, 3, 0, 0, 3, 0, 0, 0, 11, 0, 0, 3, 0, 7, 0, 0, 0, 0] (by omega) (by decide) rfl
private lemma ch70 : Q 7011 7111 :=
  checkOddWits_sound 7011 [0, 5, 0, 0, 3, 0, 0, 0, 11, 0, 0, 0, 0, 0, 5, 0, 11, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 5, 0, 0, 0, 0, 13, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 29, 0, 0, 3] (by omega) (by decide) rfl
private lemma ch71 : Q 7111 7211 :=
  checkOddWits_sound 7111 [0, 0, 0, 0, 0, 5, 0, 0, 3, 31, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 11, 0, 0, 0, 11, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 13, 0, 0, 3, 0, 0, 0, 0, 0, 0, 11, 0] (by omega) (by decide) rfl
private lemma ch72 : Q 7211 7311 :=
  checkOddWits_sound 7211 [7, 3, 0, 0, 3, 0, 0, 0, 0, 7, 0, 0, 0, 7, 0, 0, 3, 0, 7, 0, 0, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 11, 0, 0, 0, 0, 0, 0, 19, 0, 0, 0, 0, 19, 5] (by omega) (by decide) rfl
private lemma ch73 : Q 7311 7411 :=
  checkOddWits_sound 7311 [0, 0, 0, 0, 0, 5, 0, 0, 0, 0, 17, 5, 0, 0, 0, 0, 0, 0, 0, 7, 7, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 29, 0, 0, 0, 0, 0, 0, 0, 0] (by omega) (by decide) rfl
private lemma ch74 : Q 7411 7511 :=
  checkOddWits_sound 7411 [7, 0, 0, 3, 0, 0, 0, 0, 0, 0, 0, 29, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 3, 17, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 11, 0, 0, 3, 5, 0, 0, 0, 0, 5, 0, 0, 0, 7, 0] (by omega) (by decide) rfl
private lemma ch75 : Q 7511 7611 :=
  checkOddWits_sound 7511 [0, 0, 0, 7, 0, 0, 3, 0, 0, 3, 0, 0, 0, 11, 0, 5, 0, 0, 3, 5, 0, 0, 0, 0, 5, 5, 0, 0, 0, 0, 0, 5, 0, 7, 0, 0, 3, 0, 0, 3, 7, 0, 0, 0, 0, 0, 5, 0, 7, 0] (by omega) (by decide) rfl
private lemma ch76 : Q 7611 7711 :=
  checkOddWits_sound 7611 [0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 13, 0, 0, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 11, 0, 11, 0, 0, 0, 5, 0, 0, 3, 0, 7, 0, 0, 0, 5, 0, 5, 0, 0, 0] (by omega) (by decide) rfl
private lemma ch77 : Q 7711 7811 :=
  checkOddWits_sound 7711 [0, 0, 0, 7, 0, 0, 3, 0, 13, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 5, 0, 11, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 11, 0, 13, 0, 0, 0, 0, 0, 0, 0, 0] (by omega) (by decide) rfl
private lemma ch78 : Q 7811 7911 :=
  checkOddWits_sound 7811 [0, 0, 0, 31, 0, 0, 3, 0, 0, 3, 0, 0, 0, 0, 0, 5, 0, 0, 0, 0, 0, 5, 0, 0, 0, 0, 0, 0, 37, 0, 0, 3, 0, 13, 3, 0, 3, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 3, 0] (by omega) (by decide) rfl
private lemma ch79 : Q 7911 8011 :=
  checkOddWits_sound 7911 [0, 0, 0, 0, 5, 0, 0, 0, 17, 0, 0, 3, 0, 7, 0, 0, 0, 0, 0, 5, 7, 0, 0, 0, 0, 0, 5, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 11, 0, 0, 0, 0, 0, 0, 0, 31] (by omega) (by decide) rfl
private lemma ch80 : Q 8011 8111 :=
  checkOddWits_sound 8011 [7, 0, 0, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 11, 0, 0, 0, 0, 0, 0, 13, 0, 0, 3, 0, 0, 0, 0, 11, 0, 0, 0, 0, 0, 5, 0, 0, 3, 11, 0, 3, 0, 0, 0, 5, 0, 0, 0, 0] (by omega) (by decide) rfl
private lemma ch81 : Q 8111 8211 :=
  checkOddWits_sound 8111 [7, 0, 0, 3, 0, 0, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 11, 0, 0, 0, 0, 0, 0, 37, 0, 0, 3, 0, 17, 0, 0, 0, 5, 0, 0, 0, 0, 0, 5, 0, 0, 0, 0, 0, 0, 0, 0, 7] (by omega) (by decide) rfl
private lemma ch82 : Q 8211 8311 :=
  checkOddWits_sound 8211 [0, 0, 0, 0, 17, 5, 0, 0, 0, 0, 5, 5, 0, 3, 0, 0, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 11, 0, 0, 3, 0, 11, 0, 0, 0, 0, 0, 0, 7, 0, 7, 3, 0, 3, 0, 0, 0, 0, 0, 0] (by omega) (by decide) rfl
private lemma ch83 : Q 8311 8411 :=
  checkOddWits_sound 8311 [7, 0, 0, 3, 0, 0, 0, 0, 0, 5, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 13, 0, 0, 0, 0, 23, 0, 0, 3, 0, 0, 0, 17, 0, 0, 0, 0, 7, 5, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] (by omega) (by decide) rfl
private lemma ch84 : Q 8411 8511 :=
  checkOddWits_sound 8411 [0, 0, 0, 0, 11, 0, 13, 0, 0, 3, 5, 0, 0, 0, 0, 0, 5, 0, 7, 0, 0, 0, 0, 0, 0, 7, 0, 0, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 19, 0, 0, 0, 0] (by omega) (by decide) rfl
private lemma ch85 : Q 8511 8611 :=
  checkOddWits_sound 8511 [0, 5, 0, 0, 0, 19, 0, 0, 3, 0, 0, 0, 0, 13, 5, 0, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 13, 0, 0, 0, 0, 11, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 19, 7, 0, 0, 0, 0, 5] (by omega) (by decide) rfl
private lemma ch86 : Q 8611 8711 :=
  checkOddWits_sound 8611 [0, 0, 0, 0, 0, 0, 29, 0, 7, 3, 0, 0, 0, 0, 0, 5, 0, 0, 3, 0, 0, 0, 0, 0, 0, 0, 13, 0, 0, 3, 0, 0, 0, 11, 0, 5, 0, 0, 0, 5, 0, 5, 0, 0, 3, 0, 0, 0, 7, 0] (by omega) (by decide) rfl
private lemma ch87 : Q 8711 8811 :=
  checkOddWits_sound 8711 [0, 3, 0, 0, 3, 0, 0, 0, 0, 0, 5, 0, 0, 3, 0, 17, 0, 0, 3, 0, 0, 3, 0, 0, 0, 11, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 11, 0, 0, 0, 0, 0, 0, 0, 0, 0, 23, 0, 19, 0] (by omega) (by decide) rfl
private lemma ch88 : Q 8811 8911 :=
  checkOddWits_sound 8811 [0, 0, 0, 0, 5, 7, 0, 0, 0, 0, 5, 0, 0, 3, 7, 0, 0, 0, 0, 5, 0, 0, 0, 0, 0, 5, 29, 0, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 17, 0, 0, 3, 0, 0, 0, 0, 0, 0, 0, 0] (by omega) (by decide) rfl
private lemma ch89 : Q 8911 9011 :=
  checkOddWits_sound 8911 [0, 0, 0, 0, 0, 0, 11, 0, 0, 3, 0, 23, 0, 0, 0, 5, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 5, 0, 0, 3, 11, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 11, 11, 0, 0, 3, 0] (by omega) (by decide) rfl
private lemma ch90 : Q 9011 9111 :=
  checkOddWits_sound 9011 [5, 3, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 5, 11, 0, 0, 3, 0, 0, 0, 0, 7, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 17, 0, 0, 0, 0, 0, 5, 0, 0, 3] (by omega) (by decide) rfl
private lemma ch91 : Q 9111 9211 :=
  checkOddWits_sound 9111 [0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 3, 0, 37, 0, 0, 0, 0, 0, 0, 7, 0, 0, 3, 0, 41, 0, 0, 0, 0, 0, 5, 0, 0, 0, 11, 0, 0, 3, 0, 0, 0, 0, 0, 5, 0, 11, 0, 0, 3] (by omega) (by decide) rfl
private lemma ch92 : Q 9211 9311 :=
  checkOddWits_sound 9211 [0, 0, 0, 0, 0, 5, 0, 0, 3, 0, 0, 0, 0, 0, 5, 19, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 13, 0, 19, 3, 0, 0, 0, 0, 5, 0, 0, 0, 0, 0, 0, 0, 0] (by omega) (by decide) rfl
private lemma ch93 : Q 9311 9411 :=
  checkOddWits_sound 9311 [7, 0, 0, 0, 13, 0, 5, 0, 0, 0, 0, 0, 0, 7, 0, 7, 3, 0, 0, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 11, 0, 0, 3, 0, 0, 0, 0, 0, 0, 17, 0, 0, 3, 0, 0, 3, 0, 0, 0] (by omega) (by decide) rfl
private lemma ch94 : Q 9411 9511 :=
  checkOddWits_sound 9411 [0, 13, 0, 0, 3, 7, 0, 0, 0, 0, 5, 5, 0, 3, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 11, 11, 0, 3, 0, 0, 3, 0, 0, 3, 0, 0, 0, 0, 0, 5, 0, 0, 3, 0, 0, 0, 0, 0, 0] (by omega) (by decide) rfl
private lemma ch95 : Q 9511 9611 :=
  checkOddWits_sound 9511 [17, 0, 0, 0, 0, 11, 0, 0, 0, 0, 0, 5, 0, 0, 3, 0, 0, 0, 13, 0, 5, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 13, 0, 0, 0, 0, 0, 0, 19, 0, 0, 0, 0] (by omega) (by decide) rfl
private lemma ch96 : Q 9611 9711 :=
  checkOddWits_sound 9611 [0, 5, 0, 0, 3, 0, 13, 0, 0, 3, 5, 0, 0, 0, 0, 0, 5, 0, 0, 3, 0, 0, 0, 0, 0, 5, 0, 0, 0, 0, 0, 0, 0, 17, 7, 0, 0, 0, 0, 5, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0] (by omega) (by decide) rfl
private lemma ch97 : Q 9711 9811 :=
  checkOddWits_sound 9711 [0, 0, 0, 0, 11, 31, 0, 0, 0, 0, 0, 5, 0, 0, 3, 0, 19, 0, 0, 3, 0, 0, 0, 0, 0, 0, 0, 0, 7, 11, 0, 0, 0, 0, 0, 5, 0, 0, 3, 0, 17, 0, 0, 0, 0, 0, 5, 0, 0, 0] (by omega) (by decide) rfl
private lemma ch98 : Q 9811 9911 :=
  checkOddWits_sound 9811 [11, 0, 0, 3, 0, 0, 0, 0, 0, 5, 0, 11, 0, 0, 3, 0, 0, 0, 0, 0, 5, 0, 0, 3, 11, 0, 0, 0, 0, 0, 5, 0, 0, 0, 0, 0, 5, 0, 11, 0, 0, 0, 0, 0, 0, 7, 0, 0, 3, 0] (by omega) (by decide) rfl
private lemma ch99 : Q 9911 10011 :=
  checkOddWits_sound 9911 [0, 0, 0, 0, 0, 0, 13, 0, 0, 3, 11, 0, 0, 0, 0, 5, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 23, 13] (by omega) (by decide) rfl
private lemma ch100 : Q 10011 10111 :=
  checkOddWits_sound 10011 [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 11, 11, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 19, 0, 0, 3, 11, 0, 0, 0, 0, 5, 0, 0, 0, 0, 0, 5, 19, 0, 0, 3, 0, 5, 0, 0, 0] (by omega) (by decide) rfl
private lemma ch101 : Q 10111 10211 :=
  checkOddWits_sound 10111 [5, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 11, 0, 0, 3, 11, 0, 0, 0, 0, 5, 0, 0, 0, 7, 0, 5, 0, 0, 3, 0, 0, 0, 7, 0, 5, 0, 0, 0, 0, 0, 5, 0, 0, 0, 0, 0, 0, 0, 0] (by omega) (by decide) rfl
private lemma ch102 : Q 10211 10311 :=
  checkOddWits_sound 10211 [7, 0, 0, 0, 0, 0, 5, 0, 0, 0, 0, 0, 0, 0, 0, 0, 23, 0, 13, 0, 0, 3, 0, 0, 3, 0, 0, 0, 31, 0, 5, 3, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 5, 11, 0, 0, 0] (by omega) (by decide) rfl
private lemma ch103 : Q 10311 10411 :=
  checkOddWits_sound 10311 [0, 5, 0, 0, 0, 7, 0, 0, 0, 0, 7, 5, 0, 3, 0, 0, 3, 0, 0, 0, 0, 0, 0, 13, 0, 0, 0, 0, 0, 5, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 17, 0, 0, 0, 11, 0, 0, 0, 0, 0] (by omega) (by decide) rfl
private lemma ch104 : Q 10411 10511 :=
  checkOddWits_sound 10411 [0, 0, 0, 0, 0, 0, 0, 0, 13, 11, 0, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 19, 0, 11, 3, 0, 3, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 11, 0, 0, 0, 0, 0, 5, 17, 0, 0, 0, 0] (by omega) (by decide) rfl
private lemma ch105 : Q 10511 10611 :=
  checkOddWits_sound 10511 [0, 5, 0, 0, 0, 0, 0, 0, 0, 11, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 11, 0, 0, 0, 13, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 11, 0, 0, 0, 11, 0, 5, 0, 0, 3, 0] (by omega) (by decide) rfl
private lemma ch106 : Q 10611 10711 :=
  checkOddWits_sound 10611 [0, 3, 0, 0, 0, 0, 0, 0, 11, 0, 7, 0, 0, 0, 5, 0, 0, 0, 0, 0, 5, 0, 0, 3, 0, 0, 3, 0, 13, 0, 0, 0, 0, 0, 0, 0, 0, 0, 11, 0, 29, 0, 0, 0, 0, 0, 0, 0, 0, 7] (by omega) (by decide) rfl
private lemma ch107 : Q 10711 10811 :=
  checkOddWits_sound 10711 [17, 0, 0, 0, 0, 0, 5, 0, 0, 3, 0, 23, 0, 0, 3, 0, 0, 0, 0, 0, 0, 11, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 17, 0, 0, 0, 7, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0] (by omega) (by decide) rfl
private lemma ch108 : Q 10811 10911 :=
  checkOddWits_sound 10811 [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 37, 0, 0, 3, 0, 0, 0, 0, 17, 0, 0, 3, 0, 0, 3, 11, 0, 0, 3, 0, 0, 0, 0, 0, 0, 0, 11, 0, 0, 3, 11, 0, 0, 0, 0, 0, 5, 0, 0, 3] (by omega) (by decide) rfl
private lemma ch109 : Q 10911 11011 :=
  checkOddWits_sound 10911 [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 17, 11, 0, 0, 0, 0, 5, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 13, 0, 0, 3, 0, 0, 0, 11, 0, 0, 3, 0, 0, 0, 0, 11, 0, 0, 0] (by omega) (by decide) rfl
private lemma ch110 : Q 11011 11111 :=
  checkOddWits_sound 11011 [0, 0, 0, 0, 0, 0, 0, 0, 17, 0, 0, 0, 0, 0, 0, 0, 0, 0, 19, 0, 0, 0, 0, 11, 5, 0, 0, 0, 0, 5, 5, 0, 0, 0, 0, 0, 5, 0, 7, 0, 0, 3, 0, 0, 0, 0, 0, 0, 0, 0] (by omega) (by decide) rfl
private lemma ch111 : Q 11111 11211 :=
  checkOddWits_sound 11111 [0, 11, 0, 11, 3, 0, 0, 0, 0, 0, 5, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 23, 5, 0, 0, 0, 0, 5, 5, 0, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 13, 0, 0, 0, 0, 0, 0] (by omega) (by decide) rfl
private lemma ch112 : Q 11211 11311 :=
  checkOddWits_sound 11211 [0, 13, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 23, 0, 11, 0, 0, 0, 5, 0, 0, 3, 0, 7, 0, 0, 0, 0, 0, 5, 0, 0, 3, 0, 0, 0, 11, 0, 0, 0, 0, 0, 5, 0, 0, 0, 0, 0] (by omega) (by decide) rfl
private lemma ch113 : Q 11311 11411 :=
  checkOddWits_sound 11311 [5, 0, 0, 3, 0, 17, 0, 0, 0, 5, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 11, 13, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 11, 0, 0, 0, 0, 41, 0, 0, 3, 0, 0, 0, 0, 0] (by omega) (by decide) rfl
private lemma ch114 : Q 11411 11511 :=
  checkOddWits_sound 11411 [5, 0, 0, 0, 0, 0, 5, 0, 0, 0, 0, 0, 0, 19, 0, 0, 3, 0, 13, 0, 0, 0, 0, 0, 0, 0, 0, 0, 11, 0, 17, 0, 0, 0, 0, 0, 5, 0, 0, 3, 17, 0, 0, 3, 0, 0, 3, 0, 0, 0] (by omega) (by decide) rfl
private lemma ch115 : Q 11511 11611 :=
  checkOddWits_sound 11511 [0, 0, 0, 0, 11, 0, 0, 0, 11, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 11, 17, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 11, 0, 0, 0, 13, 0, 0, 3, 0, 7, 0, 0, 0, 0, 0, 0] (by omega) (by decide) rfl
private lemma ch116 : Q 11611 11711 :=
  checkOddWits_sound 11611 [0, 0, 0, 11, 0, 47, 0, 0, 0, 0, 0, 5, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 13, 0, 0, 0, 0, 0, 0, 0, 0, 0, 29, 0, 17, 0, 0, 0, 5, 0, 0, 0, 0, 7, 5, 0, 0, 0, 0] (by omega) (by decide) rfl
private lemma ch117 : Q 11711 11811 :=
  checkOddWits_sound 11711 [0, 0, 0, 7, 7, 0, 0, 0, 0, 0, 5, 0, 0, 0, 0, 0, 5, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 41, 13, 0, 3, 0, 0, 3, 0, 0, 0, 0, 0, 5, 0, 0, 3, 0] (by omega) (by decide) rfl
private lemma ch118 : Q 11811 11911 :=
  checkOddWits_sound 11811 [0, 3, 0, 0, 0, 31, 0, 0, 3, 0, 7, 3, 0, 0, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 11, 0, 13, 0, 0, 0, 0, 0, 0, 0, 0, 0, 17, 0, 0, 0, 0, 11, 0, 0, 3, 0, 0, 3] (by omega) (by decide) rfl
private lemma ch119 : Q 11911 12011 :=
  checkOddWits_sound 11911 [0, 0, 0, 0, 0, 0, 13, 0, 7, 0, 0, 3, 0, 0, 3, 7, 0, 0, 0, 0, 0, 5, 0, 0, 3, 0, 0, 0, 0, 11, 5, 0, 0, 0, 0, 5, 0, 0, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 13, 0] (by omega) (by decide) rfl
private lemma ch120 : Q 12011 12111 :=
  checkOddWits_sound 12011 [11, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 11, 0, 11, 3, 0, 0, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 11, 11, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 17, 0, 11, 0, 0, 3, 5] (by omega) (by decide) rfl
private lemma ch121 : Q 12111 12211 :=
  checkOddWits_sound 12111 [0, 3, 0, 0, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 11, 0, 0, 3, 0, 0, 0, 17, 0, 5, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 13, 0, 0, 3, 0, 0, 0] (by omega) (by decide) rfl
private lemma ch122 : Q 12211 12311 :=
  checkOddWits_sound 12211 [17, 0, 0, 0, 0, 0, 0, 0, 11, 0, 0, 0, 0, 0, 5, 11, 0, 0, 0, 0, 5, 5, 0, 0, 0, 0, 5, 0, 0, 3, 0, 0, 0, 13, 0, 5, 0, 0, 0, 5, 0, 0, 0, 0, 0, 5, 0, 0, 0, 0] (by omega) (by decide) rfl
private lemma ch123 : Q 12311 12411 :=
  checkOddWits_sound 12311 [0, 0, 0, 0, 0, 0, 19, 0, 0, 3, 0, 0, 0, 0, 0, 0, 19, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 11, 0, 11, 3, 0, 0, 0, 0, 0, 5, 0, 0, 0, 0, 19, 0, 0, 0, 7] (by omega) (by decide) rfl
private lemma ch124 : Q 12411 12511 :=
  checkOddWits_sound 12411 [0, 5, 0, 0, 0, 5, 0, 0, 0, 0, 0, 5, 0, 13, 0, 0, 0, 0, 0, 0, 7, 0, 0, 3, 0, 0, 0, 0, 0, 0, 0, 13, 0, 0, 3, 0, 0, 0, 11, 0, 5, 0, 0, 3, 0, 0, 3, 0, 0, 0] (by omega) (by decide) rfl
private lemma ch125 : Q 12511 12611 :=
  checkOddWits_sound 12511 [19, 0, 0, 3, 0, 0, 0, 0, 11, 0, 0, 0, 0, 0, 5, 11, 0, 0, 3, 0, 0, 3, 0, 0, 0, 0, 0, 0, 0, 11, 0, 0, 0, 11, 0, 0, 3, 0, 0, 3, 0, 0, 0, 0, 0, 5, 0, 0, 0, 0] (by omega) (by decide) rfl
private lemma ch126 : Q 12611 12711 :=
  checkOddWits_sound 12611 [29, 5, 0, 0, 3, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 11, 0, 0, 3, 0, 0, 3, 0, 0, 3, 0, 0, 0, 0, 0, 5, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 29, 0, 0, 3, 0, 0, 0] (by omega) (by decide) rfl
private lemma ch127 : Q 12711 12811 :=
  checkOddWits_sound 12711 [0, 19, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 11, 0, 0, 0, 0, 0, 0, 7, 0, 0, 3, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 17, 0, 0, 0, 7, 0, 0, 0, 0, 7] (by omega) (by decide) rfl
private lemma ch128 : Q 12811 12911 :=
  checkOddWits_sound 12811 [0, 0, 0, 0, 0, 5, 23, 0, 0, 3, 0, 0, 0, 0, 0, 5, 0, 0, 0, 0, 0, 5, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 13, 0, 29, 0, 0, 3, 0, 0, 0, 7, 0] (by omega) (by decide) rfl
private lemma ch129 : Q 12911 13011 :=
  checkOddWits_sound 12911 [5, 0, 0, 3, 5, 0, 3, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 5, 0, 0, 3, 0, 0, 0, 17, 0, 0, 3, 0, 0, 3, 0, 11, 0, 0, 0, 0, 0, 0, 0, 0, 7, 11, 0, 3, 3] (by omega) (by decide) rfl
private lemma ch130 : Q 13011 13111 :=
  checkOddWits_sound 13011 [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 11, 0, 11, 0, 0, 3, 0, 0, 3, 0, 0, 0, 0, 0, 0, 11, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 11, 0, 0, 3, 0, 19, 0, 0, 3] (by omega) (by decide) rfl
private lemma ch131 : Q 13111 13211 :=
  checkOddWits_sound 13111 [0, 0, 0, 0, 0, 5, 0, 0, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 17, 0, 11, 0, 0, 0, 5, 0, 5, 0, 0, 0, 5, 0, 0, 3, 0, 0, 3, 0, 13, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] (by omega) (by decide) rfl
private lemma ch132 : Q 13211 13311 :=
  checkOddWits_sound 13211 [0, 0, 0, 11, 13, 0, 0, 0, 0, 5, 0, 0, 0, 0, 0, 5, 0, 0, 0, 11, 0, 0, 0, 0, 7, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 37, 0, 0, 3, 0, 0, 0, 0, 0, 5] (by omega) (by decide) rfl
private lemma ch133 : Q 13311 13411 :=
  checkOddWits_sound 13311 [0, 19, 0, 0, 0, 0, 0, 0, 7, 0, 7, 0, 0, 3, 5, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 11, 0, 0, 0, 0, 0, 0, 19, 0, 0, 0, 0, 0, 0, 0, 11, 7, 0, 0, 0, 0, 0] (by omega) (by decide) rfl
private lemma ch134 : Q 13411 13511 :=
  checkOddWits_sound 13411 [5, 0, 0, 3, 0, 19, 0, 0, 0, 0, 0, 0, 0, 0, 0, 11, 0, 0, 0, 0, 11, 0, 0, 3, 0, 0, 3, 0, 0, 3, 0, 0, 0, 13, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 5, 0, 0, 0, 0, 0] (by omega) (by decide) rfl
private lemma ch135 : Q 13511 13611 :=
  checkOddWits_sound 13511 [0, 13, 0, 0, 0, 0, 13, 0, 0, 0, 0, 0, 0, 41, 0, 0, 0, 0, 0, 0, 0, 11, 0, 0, 0, 0, 0, 0, 11, 0, 0, 0, 0, 19, 0, 0, 0, 0, 0, 0, 19, 0, 0, 3, 0, 0, 0, 0, 0, 0] (by omega) (by decide) rfl
private lemma ch136 : Q 13611 13711 :=
  checkOddWits_sound 13611 [0, 13, 0, 0, 3, 0, 0, 0, 11, 0, 0, 3, 0, 0, 0, 0, 0, 0, 0, 11, 0, 0, 0, 0, 0, 0, 0, 0, 0, 13, 0, 0, 0, 0, 11, 5, 0, 0, 3, 0, 5, 3, 0, 3, 0, 0, 0, 0, 0, 5] (by omega) (by decide) rfl
private lemma ch137 : Q 13711 13811 :=
  checkOddWits_sound 13711 [7, 0, 0, 0, 0, 5, 5, 0, 0, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 11, 0, 0, 3, 11, 0, 3, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 11, 0, 0, 0, 0, 7, 0, 0, 0, 7, 0] (by omega) (by decide) rfl
private lemma ch138 : Q 13811 13911 :=
  checkOddWits_sound 13811 [0, 0, 0, 0, 0, 0, 0, 0, 0, 11, 37, 0, 0, 0, 0, 5, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 23, 0, 7, 3, 0, 3, 0, 0, 0, 0, 0, 0, 0, 0, 7, 11, 0, 3, 0] (by omega) (by decide) rfl
private lemma ch139 : Q 13911 14011 :=
  checkOddWits_sound 13911 [0, 3, 0, 0, 0, 7, 0, 0, 0, 0, 7, 5, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 11, 0, 13, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 11, 13, 0, 0, 0, 0, 5] (by omega) (by decide) rfl
private lemma ch140 : Q 14011 14111 :=
  checkOddWits_sound 14011 [5, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 13, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 3, 0, 0, 0, 0, 0, 0, 37, 0, 0, 0, 0, 11, 5, 0, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 13, 0] (by omega) (by decide) rfl
private lemma ch141 : Q 14111 14211 :=
  checkOddWits_sound 14111 [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 13, 0, 0, 3, 0, 23, 0, 0, 3, 0, 0, 0, 0, 0, 0, 11, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 17, 0, 0, 0, 0, 11, 0] (by omega) (by decide) rfl
private lemma ch142 : Q 14211 14311 :=
  checkOddWits_sound 14211 [0, 0, 0, 0, 0, 17, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 13, 0, 0, 3, 11, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 11, 0, 0, 0, 0, 0, 5, 0, 0, 0, 0, 19, 0, 0, 0] (by omega) (by decide) rfl
private lemma ch143 : Q 14311 14411 :=
  checkOddWits_sound 14311 [0, 0, 0, 0, 0, 7, 11, 0, 3, 0, 0, 0, 0, 0, 0, 7, 0, 0, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 17, 0, 0, 0, 0, 0, 0, 0, 0, 7, 17, 0, 0, 0, 0, 0, 5, 0, 0, 3, 0] (by omega) (by decide) rfl
private lemma ch144 : Q 14411 14511 :=
  checkOddWits_sound 14411 [29, 0, 0, 0, 5, 0, 5, 0, 0, 0, 5, 0, 0, 3, 0, 0, 0, 0, 13, 5, 0, 0, 0, 0, 0, 5, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 23, 0, 0, 0, 0, 0, 0, 19, 0, 0, 0] (by omega) (by decide) rfl
private lemma ch145 : Q 14511 14611 :=
  checkOddWits_sound 14511 [0, 0, 0, 0, 11, 0, 0, 0, 0, 0, 0, 11, 0, 7, 0, 0, 3, 0, 0, 3, 7, 0, 0, 3, 0, 5, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 11, 11, 0, 0, 0, 0, 0, 0, 0, 0] (by omega) (by decide) rfl
private lemma ch146 : Q 14611 14711 :=
  checkOddWits_sound 14611 [0, 0, 0, 0, 0, 11, 0, 0, 3, 13, 0, 3, 0, 0, 3, 0, 0, 0, 0, 0, 0, 31, 0, 7, 0, 0, 0, 0, 0, 5, 0, 0, 0, 0, 0, 0, 11, 0, 0, 0, 0, 0, 0, 0, 11, 0, 0, 0, 0, 0] (by omega) (by decide) rfl
private lemma ch147 : Q 14711 14811 :=
  checkOddWits_sound 14711 [0, 11, 0, 7, 0, 0, 3, 0, 0, 0, 7, 0, 0, 3, 0, 7, 0, 0, 3, 0, 0, 3, 0, 0, 3, 0, 0, 0, 11, 0, 5, 0, 0, 0, 5, 0, 5, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0] (by omega) (by decide) rfl
private lemma ch148 : Q 14811 14911 :=
  checkOddWits_sound 14811 [0, 11, 0, 0, 0, 19, 0, 0, 3, 0, 7, 0, 0, 0, 0, 0, 5, 0, 0, 0, 11, 0, 0, 0, 0, 0, 0, 0, 13, 7, 0, 0, 0, 0, 5, 0, 0, 0, 7, 0, 5, 0, 0, 3, 0, 0, 0, 0, 0, 0] (by omega) (by decide) rfl
private lemma ch149 : Q 14911 15011 :=
  checkOddWits_sound 14911 [0, 0, 0, 0, 0, 0, 13, 0, 0, 3, 0, 0, 0, 0, 17, 0, 0, 0, 7, 0, 5, 0, 0, 3, 0, 0, 0, 0, 0, 5, 0, 0, 0, 0, 0, 0, 13, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] (by omega) (by decide) rfl
private lemma ch150 : Q 15011 15111 :=
  checkOddWits_sound 15011 [0, 11, 0, 17, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 13, 0, 0, 0, 11, 0, 0, 0, 0, 0, 5, 0, 37, 0, 0, 3, 0, 0, 0, 7, 0, 0, 0, 0, 7, 0, 0, 3, 0] (by omega) (by decide) rfl
private lemma ch151 : Q 15111 15211 :=
  checkOddWits_sound 15111 [0, 0, 0, 0, 0, 11, 0, 0, 0, 0, 11, 0, 0, 3, 7, 0, 0, 0, 0, 5, 0, 0, 0, 0, 0, 5, 0, 0, 0, 0, 0, 5, 0, 0, 0, 0, 0, 0, 17, 0, 0, 3, 0, 0, 3, 0, 0, 0, 0, 0] (by omega) (by decide) rfl
private lemma ch152 : Q 15211 15311 :=
  checkOddWits_sound 15211 [0, 0, 0, 7, 0, 0, 0, 0, 19, 0, 0, 3, 0, 0, 0, 17, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 11, 0, 0, 3, 5, 0, 0, 3, 0, 0, 0, 0, 7, 5, 0, 0, 0, 0, 5, 0, 0, 0, 7, 0] (by omega) (by decide) rfl
private lemma ch153 : Q 15311 15411 :=
  checkOddWits_sound 15311 [0, 3, 0, 0, 3, 0, 0, 0, 0, 11, 5, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 11, 5, 0, 0, 0, 0, 0, 5, 0, 7, 0, 0, 3, 0, 0, 0, 7, 0, 0, 0, 0, 7, 0, 0, 0, 0] (by omega) (by decide) rfl
private lemma ch154 : Q 15411 15511 :=
  checkOddWits_sound 15411 [0, 5, 0, 0, 0, 0, 0, 0, 13, 0, 0, 0, 0, 0, 5, 0, 11, 0, 0, 0, 5, 0, 0, 0, 0, 7, 0, 0, 3, 0, 0, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 19, 0, 11, 0, 0, 0, 0, 0, 0] (by omega) (by decide) rfl
private lemma ch155 : Q 15511 15611 :=
  checkOddWits_sound 15511 [7, 0, 0, 0, 0, 0, 0, 0, 11, 0, 0, 0, 0, 0, 0, 11, 0, 0, 0, 0, 19, 0, 0, 0, 7, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 5, 31, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 3, 0] (by omega) (by decide) rfl
private lemma ch156 : Q 15611 15711 :=
  checkOddWits_sound 15611 [0, 0, 0, 0, 5, 0, 0, 0, 0, 17, 0, 0, 0, 0, 0, 5, 13, 0, 3, 3, 0, 0, 0, 0, 0, 5, 0, 0, 3, 0, 11, 0, 0, 0, 5, 0, 5, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] (by omega) (by decide) rfl
private lemma ch157 : Q 15711 15811 :=
  checkOddWits_sound 15711 [0, 0, 0, 0, 0, 0, 0, 0, 17, 0, 17, 3, 0, 3, 3, 0, 0, 0, 0, 5, 0, 0, 0, 0, 0, 5, 0, 0, 3, 0, 0, 3, 0, 0, 0, 0, 0, 0, 17, 0, 7, 0, 0, 3, 0, 0, 3, 0, 0, 3] (by omega) (by decide) rfl
private lemma ch158 : Q 15811 15911 :=
  checkOddWits_sound 15811 [0, 0, 0, 11, 0, 0, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 13, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 29, 0, 0, 3, 5, 0, 0, 0, 0, 0, 5, 0, 0, 3, 0] (by omega) (by decide) rfl
private lemma ch159 : Q 15911 16011 :=
  checkOddWits_sound 15911 [0, 3, 0, 0, 3, 0, 13, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 13, 0, 0, 0, 0, 0, 5, 13, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 11, 0, 0, 3, 0] (by omega) (by decide) rfl
private lemma ch160 : Q 16011 16111 :=
  checkOddWits_sound 16011 [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 41, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 23, 0, 19, 3, 0, 3, 3, 0, 3, 0, 0, 0, 0, 0, 0, 7, 0, 7, 0, 0, 3, 0, 0, 3, 0, 0, 0] (by omega) (by decide) rfl
private lemma ch161 : Q 16111 16211 :=
  checkOddWits_sound 16111 [17, 0, 0, 0, 0, 0, 0, 0, 11, 0, 0, 0, 0, 0, 5, 11, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 41, 0, 17, 3, 0, 3, 0, 0, 0, 0, 0, 0, 0, 0] (by omega) (by decide) rfl
private lemma ch162 : Q 16211 16311 :=
  checkOddWits_sound 16211 [0, 0, 0, 11, 0, 0, 3, 0, 0, 3, 17, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 11, 0, 0, 0, 0, 0, 0, 7, 0, 0, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 17, 0, 0, 0, 0] (by omega) (by decide) rfl
private lemma ch163 : Q 16311 16411 :=
  checkOddWits_sound 16311 [0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 23, 0, 0, 3, 0, 0, 0, 0, 11, 0, 0, 0, 0, 0, 5, 11, 0, 0, 3, 0, 0, 0, 0, 0, 5, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] (by omega) (by decide) rfl
private lemma ch164 : Q 16411 16511 :=
  checkOddWits_sound 16411 [11, 0, 0, 3, 0, 41, 0, 0, 3, 0, 0, 3, 0, 0, 0, 0, 0, 0, 11, 0, 7, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 11, 0, 11, 0, 0, 3, 0, 0, 3, 0, 0, 0, 0, 0, 0, 0, 0] (by omega) (by decide) rfl
private lemma ch165 : Q 16511 16611 :=
  checkOddWits_sound 16511 [0, 0, 0, 0, 23, 0, 0, 0, 0, 13, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 3, 0, 0, 0, 29, 0, 0, 3, 0, 0, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 11, 0, 19, 0] (by omega) (by decide) rfl
private lemma ch166 : Q 16611 16711 :=
  checkOddWits_sound 16611 [0, 0, 0, 0, 5, 0, 0, 0, 0, 0, 5, 11, 0, 0, 0, 0, 0, 0, 0, 7, 7, 0, 0, 3, 0, 5, 0, 0, 0, 0, 0, 5, 0, 0, 0, 0, 0, 0, 0, 0, 7, 13, 0, 0, 3, 0, 5, 0, 0, 0] (by omega) (by decide) rfl
private lemma ch167 : Q 16711 16811 :=
  checkOddWits_sound 16711 [0, 0, 0, 0, 0, 0, 0, 0, 0, 11, 0, 0, 0, 0, 0, 5, 0, 0, 3, 0, 0, 0, 0, 0, 5, 0, 31, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 29, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] (by omega) (by decide) rfl
private lemma ch168 : Q 16811 16911 :=
  checkOddWits_sound 16811 [17, 0, 0, 0, 0, 0, 5, 0, 0, 3, 29, 0, 0, 0, 0, 0, 5, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 17, 0, 0, 0, 13, 0, 5, 0, 0, 3, 0, 0, 0, 0, 0, 5, 53, 0, 0, 0] (by omega) (by decide) rfl
private lemma ch169 : Q 16911 17011 :=
  checkOddWits_sound 16911 [0, 0, 0, 0, 0, 7, 0, 0, 3, 0, 11, 0, 0, 3, 0, 0, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 13, 0, 0, 0, 0, 0, 0, 0, 13, 7, 0, 0, 3, 0, 0, 3, 0, 0, 0, 0, 0, 0, 0, 0] (by omega) (by decide) rfl
private lemma ch170 : Q 17011 17111 :=
  checkOddWits_sound 17011 [7, 0, 0, 0, 0, 29, 0, 0, 3, 7, 0, 3, 0, 0, 0, 5, 0, 0, 3, 0, 0, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 11, 0, 0, 0, 0, 0, 0, 0, 23, 0, 0, 3, 0, 0, 0, 11, 0] (by omega) (by decide) rfl
private lemma ch171 : Q 17111 17211 :=
  checkOddWits_sound 17111 [0, 0, 0, 7, 0, 0, 3, 0, 0, 0, 0, 0, 0, 11, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 13, 0, 0, 0, 11, 0, 0, 0, 0, 0, 0, 0, 23, 0, 0, 3, 19, 0, 0, 0, 0, 0, 5, 0, 7, 3] (by omega) (by decide) rfl
private lemma ch172 : Q 17211 17311 :=
  checkOddWits_sound 17211 [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 17, 0, 0, 0, 11, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 29, 13, 0, 0, 3, 0, 0, 0, 0, 0] (by omega) (by decide) rfl
private lemma ch173 : Q 17311 17411 :=
  checkOddWits_sound 17311 [0, 0, 0, 7, 0, 11, 0, 0, 3, 0, 0, 3, 0, 0, 0, 17, 0, 0, 0, 0, 7, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 3, 0, 13, 3, 0, 3, 0, 0, 0, 5, 0, 0, 0, 0] (by omega) (by decide) rfl
private lemma ch174 : Q 17411 17511 :=
  checkOddWits_sound 17411 [0, 0, 0, 11, 7, 0, 0, 0, 0, 0, 5, 0, 0, 0, 0, 0, 5, 0, 0, 3, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 19, 0, 0, 3, 0, 0, 3, 0, 0, 3, 17, 0, 0, 3, 0, 0, 0, 0, 0, 5] (by omega) (by decide) rfl
private lemma ch175 : Q 17511 17611 :=
  checkOddWits_sound 17511 [0, 0, 0, 0, 11, 0, 0, 0, 0, 0, 0, 0, 0, 0, 11, 0, 0, 0, 0, 0, 5, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 19, 0, 0, 3, 5, 0, 0, 0, 0, 0, 0, 0, 7, 7, 0, 0, 0, 0, 5] (by omega) (by decide) rfl
private lemma ch176 : Q 17611 17711 :=
  checkOddWits_sound 17611 [0, 0, 0, 0, 0, 0, 19, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 11, 13, 0, 0, 0, 0, 5, 0, 0, 0, 0, 0, 5, 29, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 17, 0] (by omega) (by decide) rfl
private lemma ch177 : Q 17711 17811 :=
  checkOddWits_sound 17711 [0, 3, 0, 0, 0, 0, 0, 0, 0, 17, 0, 0, 0, 11, 0, 0, 0, 0, 7, 5, 0, 0, 0, 0, 0, 5, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 13, 0, 0, 3, 11, 0, 0, 0, 0, 0, 0, 0, 7, 0] (by omega) (by decide) rfl
private lemma ch178 : Q 17811 17911 :=
  checkOddWits_sound 17811 [0, 0, 0, 0, 0, 0, 0, 0, 13, 0, 0, 0, 0, 11, 5, 0, 0, 0, 0, 0, 5, 0, 0, 0, 0, 0, 5, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 19, 0, 0, 0, 0, 0, 5, 0, 0, 3] (by omega) (by decide) rfl
private lemma ch179 : Q 17911 18011 :=
  checkOddWits_sound 17911 [11, 0, 0, 0, 0, 5, 5, 0, 0, 3, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 7, 11, 0, 0, 0, 0, 0, 5, 0, 0, 3, 0, 31, 0, 0, 3, 5, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] (by omega) (by decide) rfl
private lemma ch180 : Q 18011 18111 :=
  checkOddWits_sound 18011 [0, 13, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 19, 11, 0, 3, 3, 0, 0, 0, 0, 5, 5, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 5, 0, 0, 0, 13, 0, 0, 0, 0, 0, 0] (by omega) (by decide) rfl
private lemma ch181 : Q 18111 18211 :=
  checkOddWits_sound 18111 [0, 0, 0, 0, 11, 37, 0, 0, 3, 0, 5, 3, 0, 0, 0, 0, 5, 0, 0, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 13, 0, 0, 0, 0, 0, 5, 0, 0, 0, 0, 17, 0, 0, 0, 7, 0, 0, 0, 0, 0] (by omega) (by decide) rfl
private lemma ch182 : Q 18211 18311 :=
  checkOddWits_sound 18211 [5, 0, 0, 3, 0, 0, 3, 0, 0, 3, 0, 29, 0, 0, 0, 0, 0, 0, 0, 0, 7, 11, 0, 3, 0, 0, 0, 0, 0, 5, 0, 0, 0, 0, 0, 0, 0, 0, 7, 13, 0, 0, 0, 0, 0, 5, 0, 0, 3, 0] (by omega) (by decide) rfl
private lemma ch183 : Q 18311 18411 :=
  checkOddWits_sound 18311 [19, 3, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 5, 0, 0, 0, 0, 0, 5, 0, 0, 0, 0, 0, 0, 19, 0, 7, 0, 0, 0, 5, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 11, 0, 0, 0, 0] (by omega) (by decide) rfl
private lemma ch184 : Q 18411 18511 :=
  checkOddWits_sound 18411 [0, 5, 0, 0, 0, 0, 0, 0, 11, 0, 0, 3, 0, 0, 3, 0, 11, 0, 0, 0, 5, 0, 0, 3, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 11, 0, 0, 0, 0, 0, 5, 0, 0, 0, 0, 31, 0, 0, 0] (by omega) (by decide) rfl
private lemma ch185 : Q 18511 18611 :=
  checkOddWits_sound 18511 [0, 0, 0, 13, 0, 7, 3, 0, 0, 0, 0, 0, 0, 0, 7, 7, 0, 0, 0, 0, 0, 5, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 11, 0, 17, 0, 0, 3, 0, 0, 0, 0, 0, 0, 0, 0] (by omega) (by decide) rfl
private lemma ch186 : Q 18611 18711 :=
  checkOddWits_sound 18611 [0, 0, 0, 11, 0, 0, 0, 0, 0, 0, 0, 0, 0, 19, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 37, 0, 0, 0, 0, 19, 0, 0, 0, 7, 0, 0, 0, 0, 0, 5, 0, 0, 0, 0, 11, 0, 0, 0, 0] (by omega) (by decide) rfl
private lemma ch187 : Q 18711 18811 :=
  checkOddWits_sound 18711 [0, 5, 0, 0, 3, 0, 0, 0, 0, 0, 5, 0, 0, 0, 0, 0, 5, 0, 0, 3, 0, 0, 0, 23, 0, 0, 0, 0, 0, 0, 0, 11, 0, 0, 0, 0, 0, 0, 11, 0, 0, 3, 0, 17, 0, 0, 3, 0, 0, 0] (by omega) (by decide) rfl
private lemma ch188 : Q 18811 18911 :=
  checkOddWits_sound 18811 [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 13, 0, 0, 0, 0, 0, 0, 0, 0, 0, 23, 0, 0, 0, 0, 11, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 11, 0, 0, 0, 0, 0] (by omega) (by decide) rfl
private lemma ch189 : Q 18911 19011 :=
  checkOddWits_sound 18911 [5, 19, 0, 3, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 11, 0, 0, 0, 0, 0, 5, 0, 0, 0, 0, 0, 0, 19, 0, 0, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 19, 0, 0, 0, 11] (by omega) (by decide) rfl
private lemma ch190 : Q 19011 19111 :=
  checkOddWits_sound 19011 [0, 5, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 3, 0, 0, 0, 0, 0, 0, 47, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 13, 0, 0, 3, 5, 0, 0, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] (by omega) (by decide) rfl
private lemma ch191 : Q 19111 19211 :=
  checkOddWits_sound 19111 [0, 0, 0, 0, 0, 17, 0, 0, 0, 0, 0, 0, 0, 0, 7, 19, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 3, 0, 0, 0, 0, 0, 0, 0, 0, 7, 59, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 23, 0] (by omega) (by decide) rfl
private lemma ch192 : Q 19211 19311 :=
  checkOddWits_sound 19211 [11, 3, 0, 0, 3, 0, 0, 0, 0, 0, 5, 0, 0, 3, 0, 0, 0, 0, 0, 5, 0, 0, 0, 0, 17, 0, 0, 0, 7, 0, 0, 3, 0, 0, 0, 0, 0, 0, 0, 11, 0, 0, 0, 0, 0, 5, 0, 0, 0, 13] (by omega) (by decide) rfl
private lemma ch193 : Q 19311 19411 :=
  checkOddWits_sound 19311 [0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 23, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 19, 0, 0, 3, 17, 0, 0, 3, 0, 5, 0, 0, 0, 0, 0, 5, 0, 0, 0] (by omega) (by decide) rfl
private lemma ch194 : Q 19411 19511 :=
  checkOddWits_sound 19411 [0, 0, 0, 11, 0, 7, 3, 0, 3, 3, 0, 3, 0, 0, 0, 5, 0, 0, 3, 0, 0, 0, 0, 11, 0, 0, 3, 0, 0, 3, 11, 0, 0, 3, 0, 0, 3, 0, 0, 3, 0, 0, 0, 0, 0, 5, 0, 0, 3, 0] (by omega) (by decide) rfl
private lemma ch195 : Q 19511 19611 :=
  checkOddWits_sound 19511 [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 11, 0, 0, 0, 0, 29, 5, 0, 0, 0, 0, 5, 0, 0, 3, 0, 0, 0, 0, 0, 5, 0, 0, 3, 0, 0, 3, 0, 0, 0, 0, 0, 0, 19, 0, 0, 3, 0, 0, 3] (by omega) (by decide) rfl
private lemma ch196 : Q 19611 19711 :=
  checkOddWits_sound 19611 [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 29, 0, 0, 0, 0, 0, 0, 0, 0, 0, 29, 0, 0, 3, 0, 0, 0, 0, 13, 5, 0, 0, 0, 0, 5] (by omega) (by decide) rfl
private lemma ch197 : Q 19711 19811 :=
  checkOddWits_sound 19711 [0, 0, 0, 7, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 5, 0, 0, 0, 0, 0, 5, 13, 0, 0, 3, 0, 5, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 11, 0, 0, 0, 17, 0, 0, 0, 0] (by omega) (by decide) rfl
private lemma ch198 : Q 19811 19911 :=
  checkOddWits_sound 19811 [0, 5, 0, 0, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 17, 11, 0, 0, 0, 0, 5, 0, 0, 0, 7, 0, 0, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 13, 11, 0, 0, 0, 0, 0, 0, 0, 0, 0] (by omega) (by decide) rfl
private lemma ch199 : Q 19911 20011 :=
  checkOddWits_sound 19911 [0, 41, 0, 0, 3, 0, 0, 0, 13, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 5, 0, 0, 0, 0, 0, 5, 13, 0, 0, 0, 0, 5, 0, 0, 3, 0, 0, 0, 0, 0, 5, 11, 0, 3, 0, 0, 0, 0, 0, 0] (by omega) (by decide) rfl
private lemma ch200 : Q 20011 20111 :=
  checkOddWits_sound 20011 [7, 0, 0, 0, 0, 11, 5, 0, 0, 3, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 11, 0, 0, 0, 0, 0, 5, 0, 0, 0, 17, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 5, 0, 0, 3, 0] (by omega) (by decide) rfl
private lemma ch201 : Q 20111 20211 :=
  checkOddWits_sound 20111 [0, 3, 0, 19, 0, 0, 3, 0, 0, 3, 0, 0, 0, 0, 0, 0, 11, 0, 7, 3, 0, 0, 0, 0, 0, 5, 0, 0, 0, 0, 0, 5, 0, 11, 0, 0, 3, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0] (by omega) (by decide) rfl
private lemma ch202 : Q 20211 20311 :=
  checkOddWits_sound 20211 [0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 5, 29, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 5, 0, 0, 0, 13, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 13, 0, 0, 0, 0, 0, 0] (by omega) (by decide) rfl
private lemma ch203 : Q 20311 20411 :=
  checkOddWits_sound 20311 [0, 0, 0, 0, 0, 0, 13, 0, 11, 0, 0, 3, 0, 0, 0, 7, 0, 0, 3, 0, 0, 3, 0, 11, 3, 0, 0, 0, 0, 5, 0, 0, 0, 0, 0, 0, 0, 0, 0, 11, 0, 13, 0, 0, 3, 0, 0, 0, 7, 0] (by omega) (by decide) rfl
private lemma ch204 : Q 20411 20511 :=
  checkOddWits_sound 20411 [5, 0, 0, 0, 0, 0, 0, 0, 0, 0, 29, 0, 0, 0, 0, 11, 5, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 13, 13, 0, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 11, 11] (by omega) (by decide) rfl
private lemma ch205 : Q 20511 20611 :=
  checkOddWits_sound 20511 [0, 0, 0, 0, 0, 5, 0, 0, 0, 0, 0, 5, 0, 0, 0, 0, 13, 0, 0, 3, 7, 0, 0, 0, 0, 0, 5, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 11, 0, 0, 3, 0, 0, 0, 0, 0] (by omega) (by decide) rfl
private lemma ch206 : Q 20611 20711 :=
  checkOddWits_sound 20611 [5, 0, 0, 0, 0, 0, 0, 0, 29, 0, 0, 0, 0, 0, 5, 11, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 13, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 5, 0, 0, 0, 0, 0, 0, 23, 0] (by omega) (by decide) rfl
private lemma ch207 : Q 20711 20811 :=
  checkOddWits_sound 20711 [0, 0, 0, 13, 5, 0, 0, 0, 0, 0, 5, 0, 0, 0, 0, 0, 5, 0, 11, 3, 0, 3, 0, 0, 3, 0, 0, 0, 0, 0, 5, 11, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 7, 13] (by omega) (by decide) rfl
private lemma ch208 : Q 20811 20911 :=
  checkOddWits_sound 20811 [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 31, 0, 0, 0, 17, 0, 0, 0, 0, 0, 0, 0, 23, 0, 0, 3, 0, 0, 0, 11, 0, 0, 0, 0, 7, 5, 0, 3, 0, 0, 0] (by omega) (by decide) rfl
private lemma ch209 : Q 20911 21011 :=
  checkOddWits_sound 20911 [0, 0, 0, 0, 0, 7, 0, 0, 0, 11, 0, 0, 0, 0, 7, 0, 0, 0, 7, 0, 0, 0, 0, 0, 5, 0, 23, 0, 0, 0, 0, 0, 0, 0, 0, 7, 13, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0] (by omega) (by decide) rfl
private lemma ch210 : Q 21011 21111 :=
  checkOddWits_sound 21011 [11, 5, 0, 3, 3, 0, 3, 0, 0, 0, 5, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 13, 11, 0, 0, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 11, 0, 0, 0, 0, 0, 5, 0, 0, 3, 0] (by omega) (by decide) rfl
private lemma ch211 : Q 21111 21211 :=
  checkOddWits_sound 21111 [0, 0, 0, 0, 0, 19, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 13, 0, 0, 3, 0, 0, 0, 7, 0, 0, 3, 0, 0, 3, 0, 0, 0, 0, 11, 0, 0, 0, 7, 0, 5, 3, 0, 0, 0, 0, 0, 0, 0, 0] (by omega) (by decide) rfl
private lemma ch212 : Q 21211 21311 :=
  checkOddWits_sound 21211 [7, 0, 0, 0, 0, 11, 0, 0, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 13, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 17, 0, 0, 0, 11, 0, 0, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] (by omega) (by decide) rfl
private lemma ch213 : Q 21311 21411 :=
  checkOddWits_sound 21311 [0, 11, 0, 17, 3, 0, 3, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 11, 23, 0, 3, 0, 0, 0, 5, 0, 0, 3, 0, 7, 0, 0, 3, 0] (by omega) (by decide) rfl
private lemma ch214 : Q 21411 21511 :=
  checkOddWits_sound 21411 [0, 0, 0, 0, 5, 0, 0, 0, 0, 0, 0, 13, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 17, 0, 0, 0, 0, 0, 0, 17, 0, 0, 3, 0, 29, 3, 0, 0, 3, 0, 5, 0, 0, 0] (by omega) (by decide) rfl
private lemma ch215 : Q 21511 21611 :=
  checkOddWits_sound 21511 [0, 0, 0, 7, 0, 7, 3, 0, 0, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 13, 11, 0, 3, 0, 0, 3, 0, 0, 0, 7, 0, 0, 0, 0, 7, 5, 0, 0, 0, 0, 5, 5, 0, 0, 0, 0] (by omega) (by decide) rfl
private lemma ch216 : Q 21611 21711 :=
  checkOddWits_sound 21611 [5, 5, 0, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 11, 13, 0, 0, 0, 0, 0, 5, 0, 0, 0, 0, 0, 5, 0, 0, 0, 0, 13, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0] (by omega) (by decide) rfl
private lemma ch217 : Q 21711 21811 :=
  checkOddWits_sound 21711 [0, 5, 0, 0, 0, 0, 0, 0, 19, 0, 0, 0, 0, 13, 5, 0, 0, 0, 0, 0, 5, 0, 0, 3, 0, 0, 0, 0, 11, 0, 0, 3, 0, 0, 0, 0, 0, 0, 11, 0, 0, 0, 0, 0, 5, 0, 11, 0, 0, 0] (by omega) (by decide) rfl
private lemma ch218 : Q 21811 21911 :=
  checkOddWits_sound 21811 [0, 0, 0, 7, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 7, 19, 0, 0, 0, 0, 5, 0, 0, 0, 7, 0, 5, 0, 0, 0, 5, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 5, 0, 0, 0, 0, 0, 0, 0, 0] (by omega) (by decide) rfl
private lemma ch219 : Q 21911 22011 :=
  checkOddWits_sound 21911 [7, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 23, 0, 0, 3, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 17, 0, 0, 0, 0, 0, 0, 11, 0, 0, 3, 0, 0, 3, 0, 0, 0] (by omega) (by decide) rfl
private lemma ch220 : Q 22011 22111 :=
  checkOddWits_sound 22011 [0, 13, 0, 0, 0, 0, 0, 0, 11, 0, 7, 0, 0, 3, 5, 0, 0, 0, 0, 0, 5, 0, 0, 0, 0, 0, 5, 0, 11, 0, 0, 3, 0, 0, 3, 0, 0, 0, 0, 0, 5, 11, 0, 0, 0, 0, 0, 0, 0, 7] (by omega) (by decide) rfl
private lemma ch221 : Q 22111 22211 :=
  checkOddWits_sound 22111 [7, 0, 0, 0, 0, 0, 5, 0, 0, 3, 0, 19, 0, 0, 0, 0, 0, 0, 7, 0, 0, 3, 0, 17, 3, 0, 0, 0, 0, 0, 5, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 13, 0, 0, 0, 0, 0, 0, 0, 0] (by omega) (by decide) rfl
private lemma ch222 : Q 22211 22311 :=
  checkOddWits_sound 22211 [0, 0, 0, 0, 0, 0, 0, 0, 0, 13, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 5, 0, 0, 0, 0, 0, 5, 29, 0, 3, 3, 0, 3, 0, 0, 0, 5, 0, 0, 0, 0, 0, 5, 0, 11, 0] (by omega) (by decide) rfl
private lemma ch223 : Q 22311 22411 :=
  checkOddWits_sound 22311 [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 13, 0, 0, 3, 0, 0, 0, 0, 0, 0, 0, 0, 7, 23, 0, 0, 0, 0, 0, 5, 0, 0, 0, 0, 17, 0, 0, 3, 0, 0, 0, 0, 0, 5] (by omega) (by decide) rfl
private lemma ch224 : Q 22411 22511 :=
  checkOddWits_sound 22411 [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 13, 0, 0, 0, 47, 0, 0, 3, 0, 0, 3, 0, 0, 0, 0, 0, 0, 0, 13, 0, 0, 0, 0, 0, 5, 11, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0] (by omega) (by decide) rfl
private lemma ch225 : Q 22511 22611 :=
  checkOddWits_sound 22511 [11, 0, 0, 0, 0, 0, 0, 0, 0, 0, 11, 0, 0, 0, 0, 11, 5, 0, 0, 3, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 11, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] (by omega) (by decide) rfl
private lemma ch226 : Q 22611 22711 :=
  checkOddWits_sound 22611 [0, 61, 0, 0, 3, 17, 0, 0, 0, 0, 0, 0, 0, 7, 7, 0, 3, 0, 0, 0, 5, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 13, 0, 0, 0, 0, 0, 5, 0, 0, 3, 11, 0, 0, 0, 0, 5] (by omega) (by decide) rfl
private lemma ch227 : Q 22711 22811 :=
  checkOddWits_sound 22711 [0, 0, 0, 7, 0, 5, 0, 0, 3, 0, 0, 0, 0, 0, 5, 31, 0, 0, 0, 0, 5, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 13, 0, 0, 3, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 11, 0] (by omega) (by decide) rfl
private lemma ch228 : Q 22811 22911 :=
  checkOddWits_sound 22811 [29, 0, 0, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 13, 0, 0, 3, 19, 0, 0, 0, 0, 5, 0, 0, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 11, 0, 0, 3, 0] (by omega) (by decide) rfl
private lemma ch229 : Q 22911 23011 :=
  checkOddWits_sound 22911 [0, 0, 0, 0, 0, 47, 0, 0, 0, 0, 0, 0, 0, 11, 0, 0, 3, 0, 0, 0, 0, 0, 0, 0, 0, 7, 53, 0, 0, 0, 0, 5, 0, 0, 0, 0, 0, 0, 0, 0, 0, 11, 0, 0, 0, 0, 11, 0, 0, 0] (by omega) (by decide) rfl
private lemma ch230 : Q 23011 23111 :=
  checkOddWits_sound 23011 [7, 0, 0, 3, 0, 7, 0, 0, 3, 5, 0, 0, 0, 0, 5, 5, 0, 0, 0, 0, 0, 5, 0, 7, 3, 0, 3, 0, 0, 0, 5, 0, 0, 0, 0, 7, 0, 0, 3, 0, 0, 0, 0, 0, 5, 0, 0, 0, 0, 0] (by omega) (by decide) rfl
private lemma ch231 : Q 23111 23211 :=
  checkOddWits_sound 23111 [0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 31, 0, 0, 0, 0, 0, 5, 0, 0, 0, 0, 0, 0, 0, 41, 0, 0, 0, 13, 0, 0, 3, 0, 0, 0, 0, 0, 0, 0, 11, 0, 0, 0, 11, 0, 5, 3, 0, 0, 3] (by omega) (by decide) rfl
private lemma ch232 : Q 23211 23311 :=
  checkOddWits_sound 23211 [0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 17, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 31, 0, 0, 0, 0, 0, 5, 23, 0, 3, 0, 0, 0, 0, 0, 0] (by omega) (by decide) rfl
private lemma ch233 : Q 23311 23411 :=
  checkOddWits_sound 23311 [7, 0, 0, 0, 0, 11, 0, 0, 3, 0, 0, 3, 0, 0, 3, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 5, 41, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 11, 0, 0, 0, 0, 0] (by omega) (by decide) rfl
private lemma ch234 : Q 23411 23511 :=
  checkOddWits_sound 23411 [0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 41, 0, 0, 0, 0, 0, 0, 0, 11, 0, 0, 0, 0, 0, 5, 0, 0, 0, 0, 0, 0, 61, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 23, 0, 0, 0, 0, 0, 5] (by omega) (by decide) rfl
private lemma ch235 : Q 23511 23611 :=
  checkOddWits_sound 23511 [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 29, 0, 0, 3, 11, 0, 0, 0, 0, 5, 0, 0, 0, 7, 0, 5, 3, 0, 3, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 5, 0, 0, 3, 0, 13, 0, 0, 3] (by omega) (by decide) rfl
private lemma ch236 : Q 23611 23711 :=
  checkOddWits_sound 23611 [0, 0, 0, 0, 0, 0, 11, 0, 7, 3, 0, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 11, 0, 0, 3, 17, 0, 0, 3, 0, 0, 0, 0, 7, 5, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] (by omega) (by decide) rfl
private lemma ch237 : Q 23711 23811 :=
  checkOddWits_sound 23711 [0, 0, 0, 0, 11, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 19, 19, 0, 3, 0, 0, 3, 0, 0, 0, 7, 0, 0, 3, 0, 0, 3, 0, 0, 0, 0, 0, 0, 0, 13, 0, 0, 0, 0, 0, 5, 0, 0, 0, 0] (by omega) (by decide) rfl
private lemma ch238 : Q 23811 23911 :=
  checkOddWits_sound 23811 [0, 5, 0, 0, 3, 0, 0, 0, 19, 0, 5, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 11, 0, 0, 0, 0, 0, 5, 0, 19, 0, 0, 3, 0, 0, 0, 7, 0, 0, 3, 0, 0, 3, 0, 0, 0, 0, 11] (by omega) (by decide) rfl
private lemma ch239 : Q 23911 24011 :=
  checkOddWits_sound 23911 [5, 0, 0, 3, 0, 0, 0, 0, 0, 5, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 17, 0, 0, 0, 0, 0, 0, 19, 0, 0, 3, 0, 37, 0, 0, 0, 0, 0, 5, 0, 0, 0, 11, 0, 0, 3, 0] (by omega) (by decide) rfl
private lemma ch240 : Q 24011 24111 :=
  checkOddWits_sound 24011 [0, 0, 0, 0, 5, 0, 11, 0, 0, 3, 0, 0, 0, 0, 0, 0, 13, 0, 0, 3, 0, 0, 0, 0, 0, 5, 0, 0, 0, 0, 17, 0, 0, 3, 0, 0, 3, 0, 0, 0, 11, 0, 0, 3, 0, 0, 3, 0, 11, 3] (by omega) (by decide) rfl
private lemma ch241 : Q 24111 24211 :=
  checkOddWits_sound 24111 [0, 3, 0, 0, 0, 5, 0, 0, 0, 0, 0, 5, 0, 11, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 23, 5, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 3, 0, 0, 0] (by omega) (by decide) rfl
private lemma ch242 : Q 24211 24311 :=
  checkOddWits_sound 24211 [0, 0, 0, 0, 0, 0, 19, 0, 0, 3, 0, 0, 0, 0, 13, 0, 0, 0, 7, 0, 5, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 11, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] (by omega) (by decide) rfl
private lemma ch243 : Q 24311 24411 :=
  checkOddWits_sound 24311 [0, 0, 0, 13, 0, 0, 0, 0, 0, 5, 0, 0, 0, 31, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 11, 0, 0, 0, 0, 0, 5, 13, 0, 0, 3, 0, 0, 0, 0, 0, 5, 0, 0, 0, 0, 0, 0, 0, 13, 0] (by omega) (by decide) rfl
private lemma ch244 : Q 24411 24511 :=
  checkOddWits_sound 24411 [0, 3, 0, 0, 3, 11, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 11, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 11, 0, 11, 0, 0, 0, 5, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 13] (by omega) (by decide) rfl
private lemma ch245 : Q 24511 24611 :=
  checkOddWits_sound 24511 [0, 0, 0, 7, 0, 0, 0, 0, 7, 0, 0, 3, 0, 0, 0, 0, 0, 0, 11, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 19, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 23, 0, 0, 0, 0, 0, 0, 0, 0] (by omega) (by decide) rfl
private lemma ch246 : Q 24611 24711 :=
  checkOddWits_sound 24611 [7, 0, 0, 0, 0, 0, 5, 0, 0, 0, 29, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 13, 0, 0, 0, 0, 0, 5, 0, 0, 3, 0, 0, 3, 0, 0, 0, 41, 0, 0, 3, 0, 0, 0, 0, 0, 5] (by omega) (by decide) rfl
private lemma ch247 : Q 24711 24811 :=
  checkOddWits_sound 24711 [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 13, 0, 0, 0, 0, 0, 0, 0, 23, 0, 0, 0, 0, 0, 0, 11, 0, 7, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 5, 0, 0, 3, 0, 0, 0, 0, 43] (by omega) (by decide) rfl
private lemma ch248 : Q 24811 24911 :=
  checkOddWits_sound 24811 [0, 0, 0, 0, 0, 5, 0, 0, 0, 0, 0, 0, 0, 0, 0, 17, 0, 0, 3, 0, 11, 0, 0, 0, 5, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 5, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0] (by omega) (by decide) rfl
private lemma ch249 : Q 24911 25001 :=
  checkOddWits_sound 24911 [0, 0, 0, 23, 5, 0, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 13, 0, 0, 0, 0, 11, 0, 0, 0, 0, 0, 0, 17, 0, 7, 0, 0, 3, 5, 0, 0, 0, 0, 5, 0, 0, 0, 0, 0] (by omega) (by decide) rfl

theorem OMA.solution : OMA.R_oeis_a216944_R1.H1 := by
  intro r hr h11 h25000
  have hodd : r % 2 = 1 := (hr.eq_two_or_odd).resolve_left (by omega)
  if hb_12511 : r < 12511 then
    if hb_6211 : r < 6211 then
      if hb_3111 : r < 3111 then
        if hb_1511 : r < 1511 then
          if hb_711 : r < 711 then
            if hb_311 : r < 311 then
              if hb_111 : r < 111 then
                exact ch0 r hr hodd (by omega) (by omega)
              else
                if hb_211 : r < 211 then
                  exact ch1 r hr hodd (by omega) (by omega)
                else
                  exact ch2 r hr hodd (by omega) (by omega)
            else
              if hb_511 : r < 511 then
                if hb_411 : r < 411 then
                  exact ch3 r hr hodd (by omega) (by omega)
                else
                  exact ch4 r hr hodd (by omega) (by omega)
              else
                if hb_611 : r < 611 then
                  exact ch5 r hr hodd (by omega) (by omega)
                else
                  exact ch6 r hr hodd (by omega) (by omega)
          else
            if hb_1111 : r < 1111 then
              if hb_911 : r < 911 then
                if hb_811 : r < 811 then
                  exact ch7 r hr hodd (by omega) (by omega)
                else
                  exact ch8 r hr hodd (by omega) (by omega)
              else
                if hb_1011 : r < 1011 then
                  exact ch9 r hr hodd (by omega) (by omega)
                else
                  exact ch10 r hr hodd (by omega) (by omega)
            else
              if hb_1311 : r < 1311 then
                if hb_1211 : r < 1211 then
                  exact ch11 r hr hodd (by omega) (by omega)
                else
                  exact ch12 r hr hodd (by omega) (by omega)
              else
                if hb_1411 : r < 1411 then
                  exact ch13 r hr hodd (by omega) (by omega)
                else
                  exact ch14 r hr hodd (by omega) (by omega)
        else
          if hb_2311 : r < 2311 then
            if hb_1911 : r < 1911 then
              if hb_1711 : r < 1711 then
                if hb_1611 : r < 1611 then
                  exact ch15 r hr hodd (by omega) (by omega)
                else
                  exact ch16 r hr hodd (by omega) (by omega)
              else
                if hb_1811 : r < 1811 then
                  exact ch17 r hr hodd (by omega) (by omega)
                else
                  exact ch18 r hr hodd (by omega) (by omega)
            else
              if hb_2111 : r < 2111 then
                if hb_2011 : r < 2011 then
                  exact ch19 r hr hodd (by omega) (by omega)
                else
                  exact ch20 r hr hodd (by omega) (by omega)
              else
                if hb_2211 : r < 2211 then
                  exact ch21 r hr hodd (by omega) (by omega)
                else
                  exact ch22 r hr hodd (by omega) (by omega)
          else
            if hb_2711 : r < 2711 then
              if hb_2511 : r < 2511 then
                if hb_2411 : r < 2411 then
                  exact ch23 r hr hodd (by omega) (by omega)
                else
                  exact ch24 r hr hodd (by omega) (by omega)
              else
                if hb_2611 : r < 2611 then
                  exact ch25 r hr hodd (by omega) (by omega)
                else
                  exact ch26 r hr hodd (by omega) (by omega)
            else
              if hb_2911 : r < 2911 then
                if hb_2811 : r < 2811 then
                  exact ch27 r hr hodd (by omega) (by omega)
                else
                  exact ch28 r hr hodd (by omega) (by omega)
              else
                if hb_3011 : r < 3011 then
                  exact ch29 r hr hodd (by omega) (by omega)
                else
                  exact ch30 r hr hodd (by omega) (by omega)
      else
        if hb_4611 : r < 4611 then
          if hb_3811 : r < 3811 then
            if hb_3411 : r < 3411 then
              if hb_3211 : r < 3211 then
                exact ch31 r hr hodd (by omega) (by omega)
              else
                if hb_3311 : r < 3311 then
                  exact ch32 r hr hodd (by omega) (by omega)
                else
                  exact ch33 r hr hodd (by omega) (by omega)
            else
              if hb_3611 : r < 3611 then
                if hb_3511 : r < 3511 then
                  exact ch34 r hr hodd (by omega) (by omega)
                else
                  exact ch35 r hr hodd (by omega) (by omega)
              else
                if hb_3711 : r < 3711 then
                  exact ch36 r hr hodd (by omega) (by omega)
                else
                  exact ch37 r hr hodd (by omega) (by omega)
          else
            if hb_4211 : r < 4211 then
              if hb_4011 : r < 4011 then
                if hb_3911 : r < 3911 then
                  exact ch38 r hr hodd (by omega) (by omega)
                else
                  exact ch39 r hr hodd (by omega) (by omega)
              else
                if hb_4111 : r < 4111 then
                  exact ch40 r hr hodd (by omega) (by omega)
                else
                  exact ch41 r hr hodd (by omega) (by omega)
            else
              if hb_4411 : r < 4411 then
                if hb_4311 : r < 4311 then
                  exact ch42 r hr hodd (by omega) (by omega)
                else
                  exact ch43 r hr hodd (by omega) (by omega)
              else
                if hb_4511 : r < 4511 then
                  exact ch44 r hr hodd (by omega) (by omega)
                else
                  exact ch45 r hr hodd (by omega) (by omega)
        else
          if hb_5411 : r < 5411 then
            if hb_5011 : r < 5011 then
              if hb_4811 : r < 4811 then
                if hb_4711 : r < 4711 then
                  exact ch46 r hr hodd (by omega) (by omega)
                else
                  exact ch47 r hr hodd (by omega) (by omega)
              else
                if hb_4911 : r < 4911 then
                  exact ch48 r hr hodd (by omega) (by omega)
                else
                  exact ch49 r hr hodd (by omega) (by omega)
            else
              if hb_5211 : r < 5211 then
                if hb_5111 : r < 5111 then
                  exact ch50 r hr hodd (by omega) (by omega)
                else
                  exact ch51 r hr hodd (by omega) (by omega)
              else
                if hb_5311 : r < 5311 then
                  exact ch52 r hr hodd (by omega) (by omega)
                else
                  exact ch53 r hr hodd (by omega) (by omega)
          else
            if hb_5811 : r < 5811 then
              if hb_5611 : r < 5611 then
                if hb_5511 : r < 5511 then
                  exact ch54 r hr hodd (by omega) (by omega)
                else
                  exact ch55 r hr hodd (by omega) (by omega)
              else
                if hb_5711 : r < 5711 then
                  exact ch56 r hr hodd (by omega) (by omega)
                else
                  exact ch57 r hr hodd (by omega) (by omega)
            else
              if hb_6011 : r < 6011 then
                if hb_5911 : r < 5911 then
                  exact ch58 r hr hodd (by omega) (by omega)
                else
                  exact ch59 r hr hodd (by omega) (by omega)
              else
                if hb_6111 : r < 6111 then
                  exact ch60 r hr hodd (by omega) (by omega)
                else
                  exact ch61 r hr hodd (by omega) (by omega)
    else
      if hb_9311 : r < 9311 then
        if hb_7711 : r < 7711 then
          if hb_6911 : r < 6911 then
            if hb_6511 : r < 6511 then
              if hb_6311 : r < 6311 then
                exact ch62 r hr hodd (by omega) (by omega)
              else
                if hb_6411 : r < 6411 then
                  exact ch63 r hr hodd (by omega) (by omega)
                else
                  exact ch64 r hr hodd (by omega) (by omega)
            else
              if hb_6711 : r < 6711 then
                if hb_6611 : r < 6611 then
                  exact ch65 r hr hodd (by omega) (by omega)
                else
                  exact ch66 r hr hodd (by omega) (by omega)
              else
                if hb_6811 : r < 6811 then
                  exact ch67 r hr hodd (by omega) (by omega)
                else
                  exact ch68 r hr hodd (by omega) (by omega)
          else
            if hb_7311 : r < 7311 then
              if hb_7111 : r < 7111 then
                if hb_7011 : r < 7011 then
                  exact ch69 r hr hodd (by omega) (by omega)
                else
                  exact ch70 r hr hodd (by omega) (by omega)
              else
                if hb_7211 : r < 7211 then
                  exact ch71 r hr hodd (by omega) (by omega)
                else
                  exact ch72 r hr hodd (by omega) (by omega)
            else
              if hb_7511 : r < 7511 then
                if hb_7411 : r < 7411 then
                  exact ch73 r hr hodd (by omega) (by omega)
                else
                  exact ch74 r hr hodd (by omega) (by omega)
              else
                if hb_7611 : r < 7611 then
                  exact ch75 r hr hodd (by omega) (by omega)
                else
                  exact ch76 r hr hodd (by omega) (by omega)
        else
          if hb_8511 : r < 8511 then
            if hb_8111 : r < 8111 then
              if hb_7911 : r < 7911 then
                if hb_7811 : r < 7811 then
                  exact ch77 r hr hodd (by omega) (by omega)
                else
                  exact ch78 r hr hodd (by omega) (by omega)
              else
                if hb_8011 : r < 8011 then
                  exact ch79 r hr hodd (by omega) (by omega)
                else
                  exact ch80 r hr hodd (by omega) (by omega)
            else
              if hb_8311 : r < 8311 then
                if hb_8211 : r < 8211 then
                  exact ch81 r hr hodd (by omega) (by omega)
                else
                  exact ch82 r hr hodd (by omega) (by omega)
              else
                if hb_8411 : r < 8411 then
                  exact ch83 r hr hodd (by omega) (by omega)
                else
                  exact ch84 r hr hodd (by omega) (by omega)
          else
            if hb_8911 : r < 8911 then
              if hb_8711 : r < 8711 then
                if hb_8611 : r < 8611 then
                  exact ch85 r hr hodd (by omega) (by omega)
                else
                  exact ch86 r hr hodd (by omega) (by omega)
              else
                if hb_8811 : r < 8811 then
                  exact ch87 r hr hodd (by omega) (by omega)
                else
                  exact ch88 r hr hodd (by omega) (by omega)
            else
              if hb_9111 : r < 9111 then
                if hb_9011 : r < 9011 then
                  exact ch89 r hr hodd (by omega) (by omega)
                else
                  exact ch90 r hr hodd (by omega) (by omega)
              else
                if hb_9211 : r < 9211 then
                  exact ch91 r hr hodd (by omega) (by omega)
                else
                  exact ch92 r hr hodd (by omega) (by omega)
      else
        if hb_10911 : r < 10911 then
          if hb_10111 : r < 10111 then
            if hb_9711 : r < 9711 then
              if hb_9511 : r < 9511 then
                if hb_9411 : r < 9411 then
                  exact ch93 r hr hodd (by omega) (by omega)
                else
                  exact ch94 r hr hodd (by omega) (by omega)
              else
                if hb_9611 : r < 9611 then
                  exact ch95 r hr hodd (by omega) (by omega)
                else
                  exact ch96 r hr hodd (by omega) (by omega)
            else
              if hb_9911 : r < 9911 then
                if hb_9811 : r < 9811 then
                  exact ch97 r hr hodd (by omega) (by omega)
                else
                  exact ch98 r hr hodd (by omega) (by omega)
              else
                if hb_10011 : r < 10011 then
                  exact ch99 r hr hodd (by omega) (by omega)
                else
                  exact ch100 r hr hodd (by omega) (by omega)
          else
            if hb_10511 : r < 10511 then
              if hb_10311 : r < 10311 then
                if hb_10211 : r < 10211 then
                  exact ch101 r hr hodd (by omega) (by omega)
                else
                  exact ch102 r hr hodd (by omega) (by omega)
              else
                if hb_10411 : r < 10411 then
                  exact ch103 r hr hodd (by omega) (by omega)
                else
                  exact ch104 r hr hodd (by omega) (by omega)
            else
              if hb_10711 : r < 10711 then
                if hb_10611 : r < 10611 then
                  exact ch105 r hr hodd (by omega) (by omega)
                else
                  exact ch106 r hr hodd (by omega) (by omega)
              else
                if hb_10811 : r < 10811 then
                  exact ch107 r hr hodd (by omega) (by omega)
                else
                  exact ch108 r hr hodd (by omega) (by omega)
        else
          if hb_11711 : r < 11711 then
            if hb_11311 : r < 11311 then
              if hb_11111 : r < 11111 then
                if hb_11011 : r < 11011 then
                  exact ch109 r hr hodd (by omega) (by omega)
                else
                  exact ch110 r hr hodd (by omega) (by omega)
              else
                if hb_11211 : r < 11211 then
                  exact ch111 r hr hodd (by omega) (by omega)
                else
                  exact ch112 r hr hodd (by omega) (by omega)
            else
              if hb_11511 : r < 11511 then
                if hb_11411 : r < 11411 then
                  exact ch113 r hr hodd (by omega) (by omega)
                else
                  exact ch114 r hr hodd (by omega) (by omega)
              else
                if hb_11611 : r < 11611 then
                  exact ch115 r hr hodd (by omega) (by omega)
                else
                  exact ch116 r hr hodd (by omega) (by omega)
          else
            if hb_12111 : r < 12111 then
              if hb_11911 : r < 11911 then
                if hb_11811 : r < 11811 then
                  exact ch117 r hr hodd (by omega) (by omega)
                else
                  exact ch118 r hr hodd (by omega) (by omega)
              else
                if hb_12011 : r < 12011 then
                  exact ch119 r hr hodd (by omega) (by omega)
                else
                  exact ch120 r hr hodd (by omega) (by omega)
            else
              if hb_12311 : r < 12311 then
                if hb_12211 : r < 12211 then
                  exact ch121 r hr hodd (by omega) (by omega)
                else
                  exact ch122 r hr hodd (by omega) (by omega)
              else
                if hb_12411 : r < 12411 then
                  exact ch123 r hr hodd (by omega) (by omega)
                else
                  exact ch124 r hr hodd (by omega) (by omega)
  else
    if hb_18711 : r < 18711 then
      if hb_15611 : r < 15611 then
        if hb_14011 : r < 14011 then
          if hb_13211 : r < 13211 then
            if hb_12811 : r < 12811 then
              if hb_12611 : r < 12611 then
                exact ch125 r hr hodd (by omega) (by omega)
              else
                if hb_12711 : r < 12711 then
                  exact ch126 r hr hodd (by omega) (by omega)
                else
                  exact ch127 r hr hodd (by omega) (by omega)
            else
              if hb_13011 : r < 13011 then
                if hb_12911 : r < 12911 then
                  exact ch128 r hr hodd (by omega) (by omega)
                else
                  exact ch129 r hr hodd (by omega) (by omega)
              else
                if hb_13111 : r < 13111 then
                  exact ch130 r hr hodd (by omega) (by omega)
                else
                  exact ch131 r hr hodd (by omega) (by omega)
          else
            if hb_13611 : r < 13611 then
              if hb_13411 : r < 13411 then
                if hb_13311 : r < 13311 then
                  exact ch132 r hr hodd (by omega) (by omega)
                else
                  exact ch133 r hr hodd (by omega) (by omega)
              else
                if hb_13511 : r < 13511 then
                  exact ch134 r hr hodd (by omega) (by omega)
                else
                  exact ch135 r hr hodd (by omega) (by omega)
            else
              if hb_13811 : r < 13811 then
                if hb_13711 : r < 13711 then
                  exact ch136 r hr hodd (by omega) (by omega)
                else
                  exact ch137 r hr hodd (by omega) (by omega)
              else
                if hb_13911 : r < 13911 then
                  exact ch138 r hr hodd (by omega) (by omega)
                else
                  exact ch139 r hr hodd (by omega) (by omega)
        else
          if hb_14811 : r < 14811 then
            if hb_14411 : r < 14411 then
              if hb_14211 : r < 14211 then
                if hb_14111 : r < 14111 then
                  exact ch140 r hr hodd (by omega) (by omega)
                else
                  exact ch141 r hr hodd (by omega) (by omega)
              else
                if hb_14311 : r < 14311 then
                  exact ch142 r hr hodd (by omega) (by omega)
                else
                  exact ch143 r hr hodd (by omega) (by omega)
            else
              if hb_14611 : r < 14611 then
                if hb_14511 : r < 14511 then
                  exact ch144 r hr hodd (by omega) (by omega)
                else
                  exact ch145 r hr hodd (by omega) (by omega)
              else
                if hb_14711 : r < 14711 then
                  exact ch146 r hr hodd (by omega) (by omega)
                else
                  exact ch147 r hr hodd (by omega) (by omega)
          else
            if hb_15211 : r < 15211 then
              if hb_15011 : r < 15011 then
                if hb_14911 : r < 14911 then
                  exact ch148 r hr hodd (by omega) (by omega)
                else
                  exact ch149 r hr hodd (by omega) (by omega)
              else
                if hb_15111 : r < 15111 then
                  exact ch150 r hr hodd (by omega) (by omega)
                else
                  exact ch151 r hr hodd (by omega) (by omega)
            else
              if hb_15411 : r < 15411 then
                if hb_15311 : r < 15311 then
                  exact ch152 r hr hodd (by omega) (by omega)
                else
                  exact ch153 r hr hodd (by omega) (by omega)
              else
                if hb_15511 : r < 15511 then
                  exact ch154 r hr hodd (by omega) (by omega)
                else
                  exact ch155 r hr hodd (by omega) (by omega)
      else
        if hb_17111 : r < 17111 then
          if hb_16311 : r < 16311 then
            if hb_15911 : r < 15911 then
              if hb_15711 : r < 15711 then
                exact ch156 r hr hodd (by omega) (by omega)
              else
                if hb_15811 : r < 15811 then
                  exact ch157 r hr hodd (by omega) (by omega)
                else
                  exact ch158 r hr hodd (by omega) (by omega)
            else
              if hb_16111 : r < 16111 then
                if hb_16011 : r < 16011 then
                  exact ch159 r hr hodd (by omega) (by omega)
                else
                  exact ch160 r hr hodd (by omega) (by omega)
              else
                if hb_16211 : r < 16211 then
                  exact ch161 r hr hodd (by omega) (by omega)
                else
                  exact ch162 r hr hodd (by omega) (by omega)
          else
            if hb_16711 : r < 16711 then
              if hb_16511 : r < 16511 then
                if hb_16411 : r < 16411 then
                  exact ch163 r hr hodd (by omega) (by omega)
                else
                  exact ch164 r hr hodd (by omega) (by omega)
              else
                if hb_16611 : r < 16611 then
                  exact ch165 r hr hodd (by omega) (by omega)
                else
                  exact ch166 r hr hodd (by omega) (by omega)
            else
              if hb_16911 : r < 16911 then
                if hb_16811 : r < 16811 then
                  exact ch167 r hr hodd (by omega) (by omega)
                else
                  exact ch168 r hr hodd (by omega) (by omega)
              else
                if hb_17011 : r < 17011 then
                  exact ch169 r hr hodd (by omega) (by omega)
                else
                  exact ch170 r hr hodd (by omega) (by omega)
        else
          if hb_17911 : r < 17911 then
            if hb_17511 : r < 17511 then
              if hb_17311 : r < 17311 then
                if hb_17211 : r < 17211 then
                  exact ch171 r hr hodd (by omega) (by omega)
                else
                  exact ch172 r hr hodd (by omega) (by omega)
              else
                if hb_17411 : r < 17411 then
                  exact ch173 r hr hodd (by omega) (by omega)
                else
                  exact ch174 r hr hodd (by omega) (by omega)
            else
              if hb_17711 : r < 17711 then
                if hb_17611 : r < 17611 then
                  exact ch175 r hr hodd (by omega) (by omega)
                else
                  exact ch176 r hr hodd (by omega) (by omega)
              else
                if hb_17811 : r < 17811 then
                  exact ch177 r hr hodd (by omega) (by omega)
                else
                  exact ch178 r hr hodd (by omega) (by omega)
          else
            if hb_18311 : r < 18311 then
              if hb_18111 : r < 18111 then
                if hb_18011 : r < 18011 then
                  exact ch179 r hr hodd (by omega) (by omega)
                else
                  exact ch180 r hr hodd (by omega) (by omega)
              else
                if hb_18211 : r < 18211 then
                  exact ch181 r hr hodd (by omega) (by omega)
                else
                  exact ch182 r hr hodd (by omega) (by omega)
            else
              if hb_18511 : r < 18511 then
                if hb_18411 : r < 18411 then
                  exact ch183 r hr hodd (by omega) (by omega)
                else
                  exact ch184 r hr hodd (by omega) (by omega)
              else
                if hb_18611 : r < 18611 then
                  exact ch185 r hr hodd (by omega) (by omega)
                else
                  exact ch186 r hr hodd (by omega) (by omega)
    else
      if hb_21811 : r < 21811 then
        if hb_20211 : r < 20211 then
          if hb_19411 : r < 19411 then
            if hb_19011 : r < 19011 then
              if hb_18811 : r < 18811 then
                exact ch187 r hr hodd (by omega) (by omega)
              else
                if hb_18911 : r < 18911 then
                  exact ch188 r hr hodd (by omega) (by omega)
                else
                  exact ch189 r hr hodd (by omega) (by omega)
            else
              if hb_19211 : r < 19211 then
                if hb_19111 : r < 19111 then
                  exact ch190 r hr hodd (by omega) (by omega)
                else
                  exact ch191 r hr hodd (by omega) (by omega)
              else
                if hb_19311 : r < 19311 then
                  exact ch192 r hr hodd (by omega) (by omega)
                else
                  exact ch193 r hr hodd (by omega) (by omega)
          else
            if hb_19811 : r < 19811 then
              if hb_19611 : r < 19611 then
                if hb_19511 : r < 19511 then
                  exact ch194 r hr hodd (by omega) (by omega)
                else
                  exact ch195 r hr hodd (by omega) (by omega)
              else
                if hb_19711 : r < 19711 then
                  exact ch196 r hr hodd (by omega) (by omega)
                else
                  exact ch197 r hr hodd (by omega) (by omega)
            else
              if hb_20011 : r < 20011 then
                if hb_19911 : r < 19911 then
                  exact ch198 r hr hodd (by omega) (by omega)
                else
                  exact ch199 r hr hodd (by omega) (by omega)
              else
                if hb_20111 : r < 20111 then
                  exact ch200 r hr hodd (by omega) (by omega)
                else
                  exact ch201 r hr hodd (by omega) (by omega)
        else
          if hb_21011 : r < 21011 then
            if hb_20611 : r < 20611 then
              if hb_20411 : r < 20411 then
                if hb_20311 : r < 20311 then
                  exact ch202 r hr hodd (by omega) (by omega)
                else
                  exact ch203 r hr hodd (by omega) (by omega)
              else
                if hb_20511 : r < 20511 then
                  exact ch204 r hr hodd (by omega) (by omega)
                else
                  exact ch205 r hr hodd (by omega) (by omega)
            else
              if hb_20811 : r < 20811 then
                if hb_20711 : r < 20711 then
                  exact ch206 r hr hodd (by omega) (by omega)
                else
                  exact ch207 r hr hodd (by omega) (by omega)
              else
                if hb_20911 : r < 20911 then
                  exact ch208 r hr hodd (by omega) (by omega)
                else
                  exact ch209 r hr hodd (by omega) (by omega)
          else
            if hb_21411 : r < 21411 then
              if hb_21211 : r < 21211 then
                if hb_21111 : r < 21111 then
                  exact ch210 r hr hodd (by omega) (by omega)
                else
                  exact ch211 r hr hodd (by omega) (by omega)
              else
                if hb_21311 : r < 21311 then
                  exact ch212 r hr hodd (by omega) (by omega)
                else
                  exact ch213 r hr hodd (by omega) (by omega)
            else
              if hb_21611 : r < 21611 then
                if hb_21511 : r < 21511 then
                  exact ch214 r hr hodd (by omega) (by omega)
                else
                  exact ch215 r hr hodd (by omega) (by omega)
              else
                if hb_21711 : r < 21711 then
                  exact ch216 r hr hodd (by omega) (by omega)
                else
                  exact ch217 r hr hodd (by omega) (by omega)
      else
        if hb_23411 : r < 23411 then
          if hb_22611 : r < 22611 then
            if hb_22211 : r < 22211 then
              if hb_22011 : r < 22011 then
                if hb_21911 : r < 21911 then
                  exact ch218 r hr hodd (by omega) (by omega)
                else
                  exact ch219 r hr hodd (by omega) (by omega)
              else
                if hb_22111 : r < 22111 then
                  exact ch220 r hr hodd (by omega) (by omega)
                else
                  exact ch221 r hr hodd (by omega) (by omega)
            else
              if hb_22411 : r < 22411 then
                if hb_22311 : r < 22311 then
                  exact ch222 r hr hodd (by omega) (by omega)
                else
                  exact ch223 r hr hodd (by omega) (by omega)
              else
                if hb_22511 : r < 22511 then
                  exact ch224 r hr hodd (by omega) (by omega)
                else
                  exact ch225 r hr hodd (by omega) (by omega)
          else
            if hb_23011 : r < 23011 then
              if hb_22811 : r < 22811 then
                if hb_22711 : r < 22711 then
                  exact ch226 r hr hodd (by omega) (by omega)
                else
                  exact ch227 r hr hodd (by omega) (by omega)
              else
                if hb_22911 : r < 22911 then
                  exact ch228 r hr hodd (by omega) (by omega)
                else
                  exact ch229 r hr hodd (by omega) (by omega)
            else
              if hb_23211 : r < 23211 then
                if hb_23111 : r < 23111 then
                  exact ch230 r hr hodd (by omega) (by omega)
                else
                  exact ch231 r hr hodd (by omega) (by omega)
              else
                if hb_23311 : r < 23311 then
                  exact ch232 r hr hodd (by omega) (by omega)
                else
                  exact ch233 r hr hodd (by omega) (by omega)
        else
          if hb_24211 : r < 24211 then
            if hb_23811 : r < 23811 then
              if hb_23611 : r < 23611 then
                if hb_23511 : r < 23511 then
                  exact ch234 r hr hodd (by omega) (by omega)
                else
                  exact ch235 r hr hodd (by omega) (by omega)
              else
                if hb_23711 : r < 23711 then
                  exact ch236 r hr hodd (by omega) (by omega)
                else
                  exact ch237 r hr hodd (by omega) (by omega)
            else
              if hb_24011 : r < 24011 then
                if hb_23911 : r < 23911 then
                  exact ch238 r hr hodd (by omega) (by omega)
                else
                  exact ch239 r hr hodd (by omega) (by omega)
              else
                if hb_24111 : r < 24111 then
                  exact ch240 r hr hodd (by omega) (by omega)
                else
                  exact ch241 r hr hodd (by omega) (by omega)
          else
            if hb_24611 : r < 24611 then
              if hb_24411 : r < 24411 then
                if hb_24311 : r < 24311 then
                  exact ch242 r hr hodd (by omega) (by omega)
                else
                  exact ch243 r hr hodd (by omega) (by omega)
              else
                if hb_24511 : r < 24511 then
                  exact ch244 r hr hodd (by omega) (by omega)
                else
                  exact ch245 r hr hodd (by omega) (by omega)
            else
              if hb_24811 : r < 24811 then
                if hb_24711 : r < 24711 then
                  exact ch246 r hr hodd (by omega) (by omega)
                else
                  exact ch247 r hr hodd (by omega) (by omega)
              else
                if hb_24911 : r < 24911 then
                  exact ch248 r hr hodd (by omega) (by omega)
                else
                  exact ch249 r hr hodd (by omega) (by omega)
