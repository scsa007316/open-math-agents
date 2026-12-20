import OMAReductions.R_oeis_a306995_R1
open Bool (and_eq_true or_eq_true)
open List (mem_cons not_mem_nil)
open Nat

private def primesLeB0 : List ℕ := [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173]
private lemma primesLeB0_prime : ∀ p ∈ primesLeB0, p.Prime := by
  intro p hp; simp only [primesLeB0, mem_cons, not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals norm_num
private def primesLeB1 : List ℕ := [179, 181, 191, 193, 197, 199, 211, 223, 227, 229, 233, 239, 241, 251, 257, 263]
private lemma primesLeB1_prime : ∀ p ∈ primesLeB1, p.Prime := by
  intro p hp; simp only [primesLeB1, mem_cons, not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals norm_num
private def inPrimesLeB (n : ℕ) : Bool := primesLeB0.contains n || primesLeB1.contains n
private lemma inPrimesLeB_prime {n : ℕ} (h : inPrimesLeB n = true) : n.Prime := by
  simp only [inPrimesLeB, or_eq_true, List.contains_eq_mem, decide_eq_true_eq] at h
  rcases h with h0 | h1
  · exact primesLeB0_prime n h0
  · exact primesLeB1_prime n h1
private def goodQ0 : List ℕ := [3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 173, 181, 191]
private lemma goodQ0_prime : ∀ q ∈ goodQ0, q.Prime := by
  intro q hq; simp only [goodQ0, mem_cons, not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals norm_num
private def goodQ1 : List ℕ := [197]
private lemma goodQ1_prime : ∀ q ∈ goodQ1, q.Prime := by
  intro q hq; simp only [goodQ1, mem_cons, not_mem_nil, or_false] at hq
  rcases hq with rfl
  · norm_num
private def isGoodQ (q : ℕ) : Bool := goodQ0.contains q || goodQ1.contains q
private lemma isGoodQ_prime {q : ℕ} (h : isGoodQ q = true) : q.Prime := by
  simp only [isGoodQ, or_eq_true, List.contains_eq_mem, decide_eq_true_eq] at h
  rcases h with h0 | h1
  · exact goodQ0_prime q h0
  · exact goodQ1_prime q h1

private def checkRange (start : ℕ) : ℕ → Bool
  | 0 => true
  | k + 1 => (primesLeB0.any (fun q => (start + k) % q == 0) || primesLeB1.any (fun q => (start + k) % q == 0)) && checkRange start k

private lemma checkRange_sound (start : ℕ) :
    ∀ k : ℕ, checkRange start k = true → ∀ d : ℕ, start ≤ d → d < start + k → ∃ q, (q ∈ primesLeB0 ∨ q ∈ primesLeB1) ∧ q ∣ d
  | 0, _, d, h1, h2 => by omega
  | k + 1, h, d, h1, h2 => by
    simp only [checkRange, and_eq_true, or_eq_true, List.any_eq_true, beq_iff_eq] at h
    by_cases heq : d = start + k
    · subst heq
      rcases h.1 with ⟨q, hqm, hmod⟩ | ⟨q, hqm, hmod⟩
      · exact ⟨q, Or.inl hqm, dvd_of_mod_eq_zero hmod⟩
      · exact ⟨q, Or.inr hqm, dvd_of_mod_eq_zero hmod⟩
    · exact checkRange_sound start k h.2 d h1 (by omega)

private lemma primorialB_covers : ∀ d : ℕ, 2 ≤ d → d ≤ 265 → ∃ q, (q ∈ primesLeB0 ∨ q ∈ primesLeB1) ∧ q ∣ d := by
  intro d hlo hhi
  if hr1 : d < 52 then exact checkRange_sound 2 50 rfl d hlo hr1
  else if hr2 : d < 102 then exact checkRange_sound 52 50 rfl d (by omega) hr2
  else if hr3 : d < 152 then exact checkRange_sound 102 50 rfl d (by omega) hr3
  else if hr4 : d < 202 then exact checkRange_sound 152 50 rfl d (by omega) hr4
  else if hr5 : d < 252 then exact checkRange_sound 202 50 rfl d (by omega) hr5
  else exact checkRange_sound 252 14 rfl d (by omega) (by omega)

private lemma isPrimeFast_sound {n : ℕ} (h : (inPrimesLeB n || (265 < n && n < 70756 && (primesLeB0.all (fun q => n % q != 0) && primesLeB1.all (fun q => n % q != 0)))) = true) :
    n.Prime := by
  simp only [or_eq_true, and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
  rcases h with hmem | ⟨⟨hlo, hhi⟩, hgcd⟩
  · exact inPrimesLeB_prime hmem
  · by_contra hnp
    have hn1 : n ≠ 1 := by omega
    have hn0 : 0 < n := by omega
    have hmin_prime : n.minFac.Prime := minFac_prime hn1
    have hmin_sq : n.minFac ^ 2 ≤ n := minFac_sq_le_self hn0 hnp
    have hmin_le : n.minFac ≤ 265 := by nlinarith
    rcases primorialB_covers n.minFac hmin_prime.two_le hmin_le with ⟨q, hqm, hqdvd⟩
    have hq_dvd_n : q ∣ n := hqdvd.trans (minFac_dvd n)
    have hmod0 : n % q = 0 := dvd_iff_mod_eq_zero.1 hq_dvd_n
    simp only [and_eq_true, List.all_eq_true, bne_iff_ne, ne_eq] at hgcd
    rcases hqm with hqm | hqm
    · exact hgcd.1 q hqm hmod0
    · exact hgcd.2 q hqm hmod0

private def checkOddWits (start : ℕ) : List ℕ → Bool
  | [] => true
  | q :: qs =>
    let val := 2 * start + q
    isGoodQ q && (q < start) &&
      (inPrimesLeB val || (265 < val && val < 70756 && (primesLeB0.all (fun q => val % q != 0) && primesLeB1.all (fun q => val % q != 0)))) &&
      checkOddWits (start + 2) qs

private lemma checkOddWits_sound :
    ∀ (start : ℕ) (ws : List ℕ), start % 2 = 1 → checkOddWits start ws = true →
      ∀ p : ℕ, p % 2 = 1 → start ≤ p → p < start + 2 * ws.length →
        0 < OMA.S_oeis_a306995.countPrimes p
  | _, [], _, _, p, _, h1, h2 => by simp at h2; omega
  | start, q :: qs, hst, h, p, hp, h1, h2 => by
    simp only [checkOddWits, and_eq_true, decide_eq_true_eq] at h
    by_cases heq : p = start
    · subst heq
      obtain ⟨⟨⟨hqg, hlt⟩, hvalb⟩, _⟩ := h
      unfold OMA.S_oeis_a306995.countPrimes
      exact Finset.card_pos.2 ⟨q, Finset.mem_filter.2 ⟨Finset.mem_range.2 hlt, isGoodQ_prime hqg, isPrimeFast_sound hvalb⟩⟩
    · exact checkOddWits_sound (start + 2) qs (by omega) h.2 p hp (by omega) (by simp at h2; omega)

def Q (ν2 ν3 : ℕ) : Prop := ∀ p : ℕ, p % 2 = 1 → ν2 ≤ p → p < ν3 → 0 < OMA.S_oeis_a306995.countPrimes p

private lemma chunk0 : Q 5 105 :=
  checkOddWits_sound 5 [3, 3, 5, 7, 3, 7, 3, 3, 5, 7, 3, 5, 3, 5, 5, 3, 5, 5, 7, 3, 7, 3, 3, 5, 3, 3, 13, 13, 5, 5, 7, 3, 11, 7, 3, 7, 3, 5, 5, 7, 3, 5, 3, 11, 5, 3, 3, 13, 31, 5] (by omega) rfl
private lemma chunk1 : Q 105 205 :=
  checkOddWits_sound 105 [13, 13, 5, 5, 3, 3, 5, 3, 29, 5, 7, 3, 5, 7, 3, 7, 3, 3, 11, 7, 3, 13, 13, 5, 5, 3, 3, 13, 31, 5, 7, 3, 11, 5, 3, 3, 5, 31, 5, 7, 3, 5, 5, 7, 3, 7, 3, 3, 7, 3] (by omega) rfl
private lemma chunk2 : Q 205 305 :=
  checkOddWits_sound 205 [11, 5, 3, 11, 5, 3, 5, 5, 7, 3, 7, 3, 3, 5, 13, 17, 5, 13, 5, 5, 13, 5, 5, 7, 3, 11, 7, 3, 19, 31, 11, 7, 3, 5, 11, 7, 3, 5, 7, 3, 7, 3, 23, 5, 7, 3, 5, 3, 5, 7] (by omega) rfl
private lemma chunk3 : Q 305 405 :=
  checkOddWits_sound 305 [3, 3, 13, 19, 5, 11, 7, 3, 5, 7, 3, 5, 3, 11, 7, 3, 3, 5, 19, 5, 11, 7, 3, 7, 3, 17, 5, 43, 5, 7, 3, 5, 5, 19, 5, 7, 3, 3, 7, 3, 3, 13, 19, 5, 11, 7, 3, 11, 7, 3] (by omega) rfl
private lemma chunk4 : Q 405 505 :=
  checkOddWits_sound 405 [11, 7, 3, 5, 3, 23, 5, 19, 11, 7, 3, 3, 5, 19, 11, 7, 3, 3, 5, 43, 17, 13, 13, 5, 5, 19, 5, 11, 7, 3, 7, 3, 3, 5, 7, 3, 13, 13, 5, 5, 7, 3, 5, 31, 5, 7, 3, 11, 7, 3] (by omega) rfl
private lemma chunk5 : Q 505 605 :=
  checkOddWits_sound 505 [3, 5, 3, 11, 5, 3, 5, 11, 7, 3, 11, 7, 3, 7, 3, 17, 13, 13, 5, 5, 3, 3, 5, 7, 3, 7, 3, 5, 7, 3, 23, 17, 13, 11, 5, 3, 17, 5, 19, 5, 11, 7, 3, 5, 7, 3, 7, 3, 11, 7] (by omega) rfl
private lemma chunk6 : Q 605 705 :=
  checkOddWits_sound 605 [3, 3, 5, 7, 3, 7, 3, 11, 7, 3, 29, 5, 19, 17, 11, 7, 3, 5, 7, 3, 7, 3, 3, 5, 13, 11, 5, 3, 5, 41, 31, 47, 23, 19, 53, 11, 7, 3, 5, 7, 3, 7, 3, 17, 13, 19, 5, 11, 7, 3] (by omega) rfl
private lemma chunk7 : Q 705 805 :=
  checkOddWits_sound 705 [13, 13, 5, 5, 3, 3, 5, 13, 5, 5, 3, 5, 13, 19, 5, 11, 7, 3, 5, 3, 3, 5, 13, 29, 5, 13, 17, 5, 31, 5, 13, 19, 5, 7, 3, 3, 5, 13, 5, 5, 13, 5, 5, 19, 11, 7, 3, 3, 5, 3] (by omega) rfl
private lemma chunk8 : Q 805 905 :=
  checkOddWits_sound 805 [3, 5, 3, 5, 11, 7, 3, 19, 67, 11, 7, 3, 5, 5, 3, 23, 19, 19, 11, 7, 3, 3, 11, 7, 3, 11, 7, 3, 11, 7, 3, 7, 3, 5, 7, 3, 5, 19, 61, 11, 7, 3, 5, 5, 3, 11, 7, 3, 29, 5] (by omega) rfl
private lemma chunk9 : Q 905 1005 :=
  checkOddWits_sound 905 [13, 17, 5, 67, 5, 17, 13, 23, 5, 31, 11, 7, 3, 5, 5, 3, 3, 11, 7, 3, 11, 7, 3, 5, 7, 3, 17, 13, 11, 5, 3, 17, 11, 7, 3, 23, 19, 29, 11, 7, 3, 5, 19, 5, 7, 3, 3, 5, 37, 5] (by omega) rfl
private lemma chunk10 : Q 1005 1105 :=
  checkOddWits_sound 1005 [7, 3, 11, 5, 3, 23, 5, 31, 11, 7, 3, 29, 5, 7, 3, 11, 7, 3, 5, 3, 23, 5, 13, 11, 5, 3, 17, 11, 7, 3, 7, 3, 3, 11, 7, 3, 7, 3, 17, 13, 37, 5, 29, 31, 17, 13, 13, 5, 5, 7] (by omega) rfl
private lemma chunk11 : Q 1105 1205 :=
  checkOddWits_sound 1105 [3, 7, 3, 17, 11, 7, 3, 5, 31, 5, 17, 13, 11, 5, 3, 3, 7, 3, 5, 7, 3, 3, 11, 7, 3, 23, 19, 23, 11, 7, 3, 5, 3, 5, 5, 7, 3, 13, 19, 5, 7, 3, 3, 7, 3, 3, 5, 13, 71, 5] (by omega) rfl
private lemma chunk12 : Q 1205 1305 :=
  checkOddWits_sound 1205 [7, 3, 5, 19, 11, 7, 3, 3, 5, 13, 17, 5, 19, 5, 7, 3, 3, 43, 61, 17, 13, 37, 5, 19, 37, 11, 7, 3, 17, 5, 13, 5, 5, 7, 3, 7, 3, 59, 17, 13, 23, 5, 13, 11, 5, 3, 23, 11, 7, 3] (by omega) rfl
private lemma chunk13 : Q 1305 1405 :=
  checkOddWits_sound 1305 [7, 3, 3, 11, 7, 3, 13, 19, 5, 11, 7, 3, 5, 31, 5, 7, 3, 5, 5, 3, 3, 5, 13, 5, 5, 3, 5, 11, 7, 3, 11, 7, 3, 7, 3, 3, 13, 19, 5, 11, 7, 3, 11, 7, 3, 7, 3, 3, 17, 13] (by omega) rfl
private lemma chunk14 : Q 1405 1505 :=
  checkOddWits_sound 1405 [23, 5, 19, 11, 7, 3, 3, 5, 19, 5, 7, 3, 3, 17, 13, 17, 5, 19, 5, 11, 7, 3, 5, 7, 3, 7, 3, 53, 5, 13, 23, 5, 19, 11, 7, 3, 3, 5, 7, 3, 29, 37, 23, 17, 13, 11, 5, 3, 17, 5] (by omega) rfl
private lemma chunk15 : Q 1505 1605 :=
  checkOddWits_sound 1505 [13, 5, 5, 19, 11, 7, 3, 3, 7, 3, 11, 7, 3, 5, 13, 13, 5, 5, 7, 3, 19, 43, 11, 7, 3, 11, 5, 3, 41, 11, 7, 3, 29, 61, 17, 13, 13, 5, 5, 3, 11, 7, 3, 5, 5, 13, 23, 5, 7, 3] (by omega) rfl
private lemma chunk16 : Q 1605 1705 :=
  checkOddWits_sound 1605 [7, 3, 3, 7, 3, 23, 17, 13, 11, 5, 3, 3, 13, 37, 5, 29, 73, 23, 17, 13, 11, 5, 3, 5, 7, 3, 5, 5, 7, 3, 13, 13, 5, 5, 13, 11, 5, 3, 11, 5, 3, 17, 11, 7, 3, 17, 13, 59, 5, 7] (by omega) rfl
private lemma chunk17 : Q 1705 1805 :=
  checkOddWits_sound 1705 [3, 19, 31, 11, 7, 3, 23, 11, 7, 3, 7, 3, 3, 5, 3, 29, 17, 13, 17, 5, 37, 5, 13, 31, 5, 7, 3, 11, 5, 3, 3, 5, 3, 5, 11, 7, 3, 13, 19, 5, 11, 7, 3, 11, 7, 3, 13, 19, 5, 7] (by omega) rfl
private lemma chunk18 : Q 1805 1905 :=
  checkOddWits_sound 1805 [3, 3, 5, 37, 5, 7, 3, 5, 17, 13, 23, 5, 13, 11, 5, 3, 3, 13, 19, 5, 7, 3, 3, 7, 3, 17, 5, 43, 5, 7, 3, 5, 23, 19, 23, 11, 7, 3, 5, 3, 23, 5, 19, 11, 7, 3, 3, 5, 19, 17] (by omega) rfl
private lemma chunk19 : Q 1905 2005 :=
  checkOddWits_sound 1905 [11, 7, 3, 11, 7, 3, 13, 13, 5, 5, 3, 23, 5, 19, 11, 7, 3, 3, 7, 3, 17, 13, 13, 5, 5, 7, 3, 5, 7, 3, 13, 13, 5, 5, 43, 17, 13, 31, 5, 23, 19, 29, 11, 7, 3, 11, 7, 3, 5, 7] (by omega) rfl
private lemma chunk20 : Q 2005 2105 :=
  checkOddWits_sound 2005 [3, 5, 3, 5, 23, 19, 17, 11, 7, 3, 7, 3, 41, 11, 7, 3, 5, 13, 11, 5, 3, 5, 13, 31, 5, 17, 13, 11, 5, 3, 3, 5, 19, 11, 7, 3, 3, 19, 67, 11, 7, 3, 23, 19, 31, 11, 7, 3, 17, 5] (by omega) rfl
private lemma chunk21 : Q 2105 2205 :=
  checkOddWits_sound 2105 [7, 3, 11, 7, 3, 11, 7, 3, 11, 7, 3, 5, 3, 11, 5, 3, 23, 5, 7, 3, 7, 3, 29, 37, 31, 17, 13, 19, 5, 11, 7, 3, 11, 7, 3, 7, 3, 5, 11, 7, 3, 17, 13, 41, 5, 7, 3, 11, 7, 3] (by omega) rfl
private lemma chunk22 : Q 2205 2305 :=
  checkOddWits_sound 2205 [11, 7, 3, 19, 31, 11, 7, 3, 5, 5, 7, 3, 5, 19, 17, 11, 7, 3, 11, 7, 3, 13, 19, 5, 7, 3, 3, 5, 61, 23, 17, 13, 11, 5, 3, 11, 7, 3, 5, 17, 13, 17, 5, 61, 5, 7, 3, 5, 19, 31] (by omega) rfl
private lemma chunk23 : Q 2305 2405 :=
  checkOddWits_sound 2305 [11, 7, 3, 17, 11, 7, 3, 5, 7, 3, 7, 3, 5, 11, 7, 3, 5, 13, 41, 5, 13, 29, 5, 19, 17, 11, 7, 3, 7, 3, 3, 17, 13, 17, 5, 37, 5, 29, 31, 17, 13, 13, 5, 5, 3, 3, 5, 3, 11, 7] (by omega) rfl
private lemma chunk24 : Q 2405 2505 :=
  checkOddWits_sound 2405 [3, 3, 13, 67, 5, 31, 37, 23, 19, 31, 11, 7, 3, 41, 5, 7, 3, 11, 7, 3, 13, 37, 5, 7, 3, 23, 5, 13, 11, 5, 3, 3, 5, 31, 5, 7, 3, 11, 5, 3, 3, 13, 31, 5, 7, 3, 5, 5, 7, 3] (by omega) rfl
private lemma chunk25 : Q 2505 2605 :=
  checkOddWits_sound 2505 [11, 7, 3, 17, 13, 29, 5, 13, 17, 5, 31, 5, 19, 19, 11, 7, 3, 3, 5, 13, 11, 5, 3, 5, 7, 3, 5, 29, 31, 41, 17, 13, 29, 5, 7, 3, 13, 13, 5, 5, 19, 5, 11, 7, 3, 7, 3, 11, 7, 3] (by omega) rfl
private lemma chunk26 : Q 2605 2705 :=
  checkOddWits_sound 2605 [17, 13, 13, 5, 5, 3, 3, 23, 19, 101, 11, 7, 3, 11, 7, 3, 5, 3, 41, 11, 7, 3, 5, 7, 3, 13, 19, 5, 11, 7, 3, 13, 13, 5, 5, 31, 53, 23, 19, 41, 11, 7, 3, 5, 7, 3, 5, 19, 5, 7] (by omega) rfl
private lemma chunk27 : Q 2705 2805 :=
  checkOddWits_sound 2705 [3, 3, 13, 19, 5, 7, 3, 3, 7, 3, 29, 17, 13, 17, 5, 7, 3, 5, 19, 17, 11, 7, 3, 5, 13, 11, 5, 3, 5, 5, 43, 23, 19, 31, 11, 7, 3, 5, 7, 3, 3, 7, 3, 41, 5, 61, 29, 41, 37, 17] (by omega) rfl
private lemma chunk28 : Q 2805 2905 :=
  checkOddWits_sound 2805 [13, 37, 5, 17, 13, 11, 5, 3, 5, 5, 3, 3, 11, 7, 3, 13, 19, 5, 7, 3, 3, 7, 3, 41, 5, 7, 3, 19, 19, 11, 7, 3, 3, 7, 3, 29, 29, 43, 17, 13, 13, 5, 5, 19, 5, 11, 7, 3, 5, 7] (by omega) rfl
private lemma chunk29 : Q 2905 3005 :=
  checkOddWits_sound 2905 [3, 7, 3, 5, 13, 13, 5, 5, 7, 3, 7, 3, 3, 5, 3, 11, 5, 3, 41, 11, 7, 3, 5, 37, 17, 13, 13, 5, 5, 13, 23, 5, 43, 11, 7, 3, 53, 23, 19, 41, 11, 7, 3, 5, 43, 17, 13, 13, 5, 5] (by omega) rfl
private lemma chunk30 : Q 3005 3105 :=
  checkOddWits_sound 3005 [19, 23, 11, 7, 3, 7, 3, 5, 5, 7, 3, 13, 31, 5, 7, 3, 5, 11, 7, 3, 11, 7, 3, 11, 7, 3, 7, 3, 11, 5, 3, 17, 5, 31, 5, 13, 19, 5, 11, 7, 3, 23, 19, 17, 11, 7, 3, 5, 19, 5] (by omega) rfl
private lemma chunk31 : Q 3105 3205 :=
  checkOddWits_sound 3105 [7, 3, 3, 7, 3, 17, 13, 19, 5, 11, 7, 3, 5, 7, 3, 7, 3, 23, 5, 13, 11, 5, 3, 41, 5, 7, 3, 5, 7, 3, 7, 3, 5, 11, 7, 3, 5, 3, 5, 7, 3, 5, 11, 7, 3, 7, 3, 23, 19, 43] (by omega) rfl
private lemma chunk32 : Q 3205 3305 :=
  checkOddWits_sound 3205 [11, 7, 3, 5, 23, 19, 17, 11, 7, 3, 19, 19, 11, 7, 3, 3, 7, 3, 47, 5, 31, 53, 23, 19, 23, 11, 7, 3, 7, 3, 17, 13, 13, 5, 5, 3, 17, 5, 7, 3, 7, 3, 3, 17, 13, 17, 5, 61, 5, 13] (by omega) rfl
private lemma chunk33 : Q 3305 3405 :=
  checkOddWits_sound 3305 [43, 5, 19, 31, 11, 7, 3, 23, 11, 7, 3, 5, 3, 11, 7, 3, 5, 11, 7, 3, 11, 7, 3, 7, 3, 23, 5, 19, 11, 7, 3, 3, 23, 19, 17, 11, 7, 3, 17, 13, 11, 5, 3, 11, 5, 3, 29, 5, 31, 17] (by omega) rfl
private lemma chunk34 : Q 3405 3505 :=
  checkOddWits_sound 3405 [13, 13, 5, 5, 3, 3, 7, 3, 29, 11, 7, 3, 5, 7, 3, 13, 37, 5, 17, 13, 17, 5, 13, 5, 5, 7, 3, 29, 37, 23, 17, 13, 11, 5, 3, 11, 5, 3, 5, 5, 7, 3, 5, 19, 5, 7, 3, 3, 11, 7] (by omega) rfl
private lemma chunk35 : Q 3505 3605 :=
  checkOddWits_sound 3505 [3, 5, 61, 5, 13, 13, 5, 5, 37, 11, 7, 3, 11, 7, 3, 59, 5, 31, 47, 17, 13, 83, 5, 7, 3, 11, 7, 3, 5, 3, 29, 17, 13, 17, 5, 37, 5, 19, 31, 11, 7, 3, 29, 5, 7, 3, 13, 13, 5, 5] (by omega) rfl
private lemma chunk36 : Q 3605 3705 :=
  checkOddWits_sound 3605 [3, 5, 11, 7, 3, 7, 3, 5, 5, 7, 3, 29, 73, 47, 17, 13, 23, 5, 67, 11, 7, 3, 11, 5, 3, 11, 7, 3, 11, 5, 3, 17, 11, 7, 3, 19, 79, 11, 7, 3, 23, 19, 73, 11, 7, 3, 17, 13, 31, 5] (by omega) rfl
private lemma chunk37 : Q 3705 3805 :=
  checkOddWits_sound 3705 [7, 3, 41, 11, 7, 3, 17, 13, 17, 5, 7, 3, 19, 19, 11, 7, 3, 3, 5, 3, 17, 5, 19, 5, 11, 7, 3, 5, 7, 3, 7, 3, 3, 5, 3, 11, 5, 3, 11, 7, 3, 3, 5, 7, 3, 13, 13, 5, 5, 37] (by omega) rfl
private lemma chunk38 : Q 3805 3905 :=
  checkOddWits_sound 3805 [11, 7, 3, 17, 13, 13, 5, 5, 7, 3, 19, 19, 11, 7, 3, 3, 7, 3, 5, 5, 13, 5, 5, 127, 11, 7, 3, 5, 5, 31, 11, 7, 3, 11, 7, 3, 3, 31, 31, 23, 19, 19, 11, 7, 3, 3, 23, 19, 71, 11] (by omega) rfl
private lemma chunk39 : Q 3905 4005 :=
  checkOddWits_sound 3905 [7, 3, 5, 7, 3, 11, 7, 3, 11, 7, 3, 13, 19, 5, 7, 3, 3, 5, 19, 41, 11, 7, 3, 5, 13, 17, 5, 19, 5, 7, 3, 3, 11, 7, 3, 13, 127, 5, 31, 43, 23, 19, 31, 11, 7, 3, 17, 11, 7, 3] (by omega) rfl
private lemma chunk40 : Q 4005 4105 :=
  checkOddWits_sound 4005 [7, 3, 41, 17, 13, 23, 5, 31, 11, 7, 3, 5, 11, 7, 3, 11, 7, 3, 5, 3, 3, 7, 3, 59, 5, 7, 3, 5, 97, 41, 17, 13, 23, 5, 73, 11, 7, 3, 5, 5, 61, 5, 13, 37, 5, 19, 37, 11, 7, 3] (by omega) rfl
private lemma chunk41 : Q 4105 4205 :=
  checkOddWits_sound 4105 [11, 5, 3, 11, 5, 3, 3, 5, 31, 17, 13, 19, 5, 7, 3, 3, 13, 13, 5, 5, 3, 3, 13, 61, 5, 7, 3, 11, 7, 3, 23, 19, 31, 11, 7, 3, 23, 5, 7, 3, 7, 3, 11, 5, 3, 29, 29, 31, 17, 13] (by omega) rfl
private lemma chunk42 : Q 4205 4305 :=
  checkOddWits_sound 4205 [13, 5, 5, 7, 3, 13, 13, 5, 5, 67, 11, 7, 3, 5, 47, 31, 47, 23, 19, 41, 11, 7, 3, 11, 7, 3, 7, 3, 5, 11, 7, 3, 5, 31, 17, 13, 19, 5, 11, 7, 3, 7, 3, 17, 11, 7, 3, 11, 7, 3] (by omega) rfl
private lemma chunk43 : Q 4305 4405 :=
  checkOddWits_sound 4305 [13, 13, 5, 5, 3, 11, 7, 3, 5, 17, 13, 23, 5, 7, 3, 7, 3, 3, 7, 3, 3, 5, 43, 5, 7, 3, 5, 13, 19, 5, 7, 3, 3, 5, 7, 3, 7, 3, 17, 13, 13, 5, 5, 37, 17, 13, 13, 5, 5, 13] (by omega) rfl
private lemma chunk44 : Q 4405 4505 :=
  checkOddWits_sound 4405 [11, 5, 3, 17, 5, 7, 3, 11, 7, 3, 11, 7, 3, 5, 67, 17, 13, 73, 5, 7, 3, 29, 31, 31, 17, 13, 19, 5, 7, 3, 3, 7, 3, 29, 5, 13, 17, 5, 7, 3, 29, 37, 23, 17, 13, 11, 5, 3, 5, 5] (by omega) rfl
private lemma chunk45 : Q 4505 4605 :=
  checkOddWits_sound 4505 [3, 29, 11, 7, 3, 11, 7, 3, 7, 3, 17, 5, 79, 5, 37, 67, 17, 13, 79, 5, 13, 43, 5, 7, 3, 17, 13, 19, 5, 7, 3, 3, 13, 19, 5, 7, 3, 3, 11, 7, 3, 7, 3, 5, 13, 13, 5, 5, 7, 3] (by omega) rfl
private lemma chunk46 : Q 4605 4705 :=
  checkOddWits_sound 4605 [11, 7, 3, 5, 13, 11, 5, 3, 41, 11, 7, 3, 19, 19, 11, 7, 3, 3, 11, 7, 3, 17, 13, 17, 5, 13, 5, 5, 19, 11, 7, 3, 3, 7, 3, 41, 17, 13, 29, 5, 7, 3, 13, 31, 5, 7, 3, 5, 11, 7] (by omega) rfl
private lemma chunk47 : Q 4705 4805 :=
  checkOddWits_sound 4705 [3, 5, 3, 11, 5, 3, 3, 23, 19, 17, 11, 7, 3, 5, 7, 3, 5, 13, 29, 5, 7, 3, 13, 19, 5, 11, 7, 3, 11, 7, 3, 5, 13, 5, 5, 37, 47, 29, 61, 47, 17, 13, 23, 5, 37, 11, 7, 3, 11, 7] (by omega) rfl
private lemma chunk48 : Q 4805 4905 :=
  checkOddWits_sound 4805 [3, 5, 5, 7, 3, 13, 43, 5, 7, 3, 11, 7, 3, 17, 11, 7, 3, 11, 7, 3, 7, 3, 23, 17, 13, 11, 5, 3, 11, 7, 3, 5, 5, 7, 3, 17, 13, 11, 5, 3, 11, 7, 3, 5, 5, 13, 17, 5, 31, 5] (by omega) rfl
private lemma chunk49 : Q 4905 5005 :=
  checkOddWits_sound 4905 [7, 3, 11, 7, 3, 3, 5, 13, 17, 5, 7, 3, 13, 61, 5, 13, 13, 5, 5, 37, 11, 7, 3, 5, 17, 13, 17, 5, 7, 3, 11, 7, 3, 7, 3, 17, 13, 79, 5, 7, 3, 137, 29, 79, 23, 17, 13, 11, 5, 3] (by omega) rfl
private lemma chunk50 : Q 5005 5105 :=
  checkOddWits_sound 5005 [29, 23, 19, 17, 11, 7, 3, 23, 19, 23, 11, 7, 3, 5, 3, 23, 5, 13, 11, 5, 3, 5, 5, 31, 5, 23, 19, 23, 11, 7, 3, 5, 3, 17, 5, 13, 5, 5, 7, 3, 7, 3, 3, 11, 7, 3, 17, 13, 41, 5] (by omega) rfl
private lemma chunk51 : Q 5105 5205 :=
  checkOddWits_sound 5105 [13, 29, 5, 31, 17, 13, 13, 5, 5, 7, 3, 5, 13, 5, 5, 3, 29, 11, 7, 3, 11, 7, 3, 11, 7, 3, 7, 3, 11, 5, 3, 3, 5, 157, 11, 7, 3, 11, 7, 3, 29, 17, 13, 17, 5, 37, 5, 29, 31, 23] (by omega) rfl
private lemma chunk52 : Q 5205 5305 :=
  checkOddWits_sound 5205 [17, 13, 11, 5, 3, 3, 19, 19, 11, 7, 3, 3, 5, 37, 11, 7, 3, 23, 5, 13, 11, 5, 3, 11, 7, 3, 17, 11, 7, 3, 29, 67, 29, 17, 13, 17, 5, 31, 5, 23, 19, 23, 11, 7, 3, 7, 3, 3, 5, 7] (by omega) rfl
private lemma chunk53 : Q 5305 5405 :=
  checkOddWits_sound 5305 [3, 13, 13, 5, 5, 37, 5, 13, 67, 5, 7, 3, 5, 5, 43, 17, 13, 13, 5, 5, 19, 17, 11, 7, 3, 13, 19, 5, 7, 3, 3, 5, 43, 11, 7, 3, 17, 13, 19, 5, 11, 7, 3, 7, 3, 41, 5, 61, 29, 31] (by omega) rfl
private lemma chunk54 : Q 5405 5505 :=
  checkOddWits_sound 5405 [37, 17, 13, 31, 5, 7, 3, 23, 5, 7, 3, 5, 3, 5, 17, 13, 17, 5, 7, 3, 13, 43, 5, 7, 3, 29, 23, 19, 17, 11, 7, 3, 11, 7, 3, 7, 3, 29, 11, 7, 3, 5, 79, 5, 7, 3, 53, 5, 67, 41] (by omega) rfl
private lemma chunk55 : Q 5505 5605 :=
  checkOddWits_sound 5505 [17, 13, 29, 5, 31, 17, 13, 19, 5, 11, 7, 3, 11, 7, 3, 13, 13, 5, 5, 7, 3, 19, 19, 11, 7, 3, 3, 13, 37, 5, 19, 37, 11, 7, 3, 11, 5, 3, 11, 5, 3, 3, 19, 31, 11, 7, 3, 41, 11, 7] (by omega) rfl
private lemma chunk56 : Q 5605 5705 :=
  checkOddWits_sound 5605 [3, 29, 43, 17, 13, 13, 5, 5, 19, 5, 7, 3, 3, 11, 7, 3, 5, 43, 5, 13, 31, 5, 13, 19, 5, 7, 3, 3, 7, 3, 23, 17, 13, 11, 5, 3, 29, 11, 7, 3, 13, 19, 5, 11, 7, 3, 5, 13, 41, 5] (by omega) rfl
private lemma chunk57 : Q 5705 5805 :=
  checkOddWits_sound 5705 [13, 23, 5, 61, 11, 7, 3, 5, 5, 37, 17, 13, 13, 5, 5, 13, 17, 5, 7, 3, 7, 3, 5, 17, 13, 17, 5, 31, 5, 23, 19, 17, 11, 7, 3, 29, 43, 29, 17, 13, 17, 5, 19, 5, 7, 3, 3, 19, 19, 11] (by omega) rfl
private lemma chunk58 : Q 5805 5905 :=
  checkOddWits_sound 5805 [7, 3, 3, 11, 7, 3, 23, 19, 47, 11, 7, 3, 19, 19, 11, 7, 3, 3, 7, 3, 11, 5, 3, 17, 11, 7, 3, 13, 61, 5, 13, 43, 5, 37, 31, 29, 23, 19, 17, 11, 7, 3, 5, 7, 3, 11, 7, 3, 5, 7] (by omega) rfl
private lemma chunk59 : Q 5905 6005 :=
  checkOddWits_sound 5905 [3, 7, 3, 5, 5, 3, 5, 29, 61, 17, 13, 13, 5, 5, 31, 17, 13, 19, 5, 11, 7, 3, 5, 7, 3, 13, 13, 5, 5, 7, 3, 5, 3, 11, 7, 3, 5, 11, 7, 3, 11, 7, 3, 5, 127, 17, 13, 13, 5, 5] (by omega) rfl
private lemma chunk60 : Q 6005 6105 :=
  checkOddWits_sound 6005 [31, 23, 19, 19, 11, 7, 3, 3, 7, 3, 23, 17, 13, 11, 5, 3, 23, 19, 19, 11, 7, 3, 3, 5, 3, 3, 5, 31, 41, 17, 13, 23, 5, 7, 3, 7, 3, 3, 41, 31, 41, 23, 19, 29, 11, 7, 3, 5, 37, 5] (by omega) rfl
private lemma chunk61 : Q 6105 6205 :=
  checkOddWits_sound 6105 [17, 13, 23, 5, 13, 11, 5, 3, 11, 5, 3, 23, 5, 7, 3, 7, 3, 3, 7, 3, 11, 7, 3, 41, 17, 13, 29, 5, 7, 3, 13, 13, 5, 5, 31, 23, 19, 19, 11, 7, 3, 3, 13, 19, 5, 11, 7, 3, 7, 3] (by omega) rfl
private lemma chunk62 : Q 6205 6305 :=
  checkOddWits_sound 6205 [3, 7, 3, 11, 7, 3, 3, 13, 31, 5, 7, 3, 29, 11, 7, 3, 5, 13, 5, 5, 7, 3, 5, 37, 5, 7, 3, 23, 5, 13, 11, 5, 3, 5, 7, 3, 23, 11, 7, 3, 7, 3, 5, 7, 3, 11, 7, 3, 11, 5] (by omega) rfl
private lemma chunk63 : Q 6305 6405 :=
  checkOddWits_sound 6305 [3, 5, 19, 19, 11, 7, 3, 3, 5, 7, 3, 5, 13, 41, 5, 19, 23, 11, 7, 3, 7, 3, 5, 11, 7, 3, 7, 3, 17, 13, 13, 5, 5, 67, 11, 7, 3, 5, 19, 43, 11, 7, 3, 17, 5, 19, 5, 11, 7, 3] (by omega) rfl
private lemma chunk64 : Q 6405 6505 :=
  checkOddWits_sound 6405 [11, 7, 3, 7, 3, 11, 7, 3, 11, 7, 3, 53, 31, 31, 23, 19, 19, 11, 7, 3, 3, 5, 13, 5, 5, 7, 3, 5, 19, 41, 11, 7, 3, 11, 7, 3, 5, 43, 5, 7, 3, 5, 5, 19, 17, 11, 7, 3, 5, 3] (by omega) rfl
private lemma chunk65 : Q 6505 6605 :=
  checkOddWits_sound 6505 [23, 19, 19, 11, 7, 3, 3, 5, 7, 3, 13, 67, 5, 31, 37, 23, 19, 31, 11, 7, 3, 5, 5, 7, 3, 11, 7, 3, 5, 37, 17, 13, 13, 5, 5, 13, 5, 5, 67, 5, 7, 3, 5, 5, 31, 29, 23, 19, 17, 11] (by omega) rfl
private lemma chunk66 : Q 6605 6705 :=
  checkOddWits_sound 6605 [7, 3, 11, 7, 3, 11, 7, 3, 7, 3, 17, 5, 73, 5, 31, 43, 17, 13, 31, 5, 7, 3, 11, 7, 3, 3, 13, 13, 5, 5, 7, 3, 29, 79, 53, 17, 13, 23, 5, 31, 11, 7, 3, 17, 11, 7, 3, 13, 19, 5] (by omega) rfl
private lemma chunk67 : Q 6705 6805 :=
  checkOddWits_sound 6705 [7, 3, 3, 19, 31, 11, 7, 3, 71, 5, 7, 3, 5, 7, 3, 7, 3, 59, 5, 13, 23, 5, 79, 11, 7, 3, 23, 5, 31, 11, 7, 3, 29, 11, 7, 3, 13, 19, 5, 11, 7, 3, 13, 31, 5, 7, 3, 29, 11, 7] (by omega) rfl
private lemma chunk68 : Q 6805 6905 :=
  checkOddWits_sound 6805 [3, 5, 31, 5, 7, 3, 47, 11, 7, 3, 19, 37, 11, 7, 3, 11, 5, 3, 5, 5, 3, 3, 11, 7, 3, 11, 7, 3, 7, 3, 29, 17, 13, 17, 5, 7, 3, 5, 19, 23, 11, 7, 3, 7, 3, 17, 5, 31, 5, 23] (by omega) rfl
private lemma chunk69 : Q 6905 7005 :=
  checkOddWits_sound 6905 [19, 17, 11, 7, 3, 11, 7, 3, 17, 13, 23, 5, 19, 11, 7, 3, 3, 5, 19, 17, 11, 7, 3, 5, 7, 3, 7, 3, 11, 5, 3, 29, 29, 67, 17, 13, 13, 5, 5, 31, 29, 23, 19, 17, 11, 7, 3, 11, 7, 3] (by omega) rfl
private lemma chunk70 : Q 7005 7105 :=
  checkOddWits_sound 7005 [19, 19, 11, 7, 3, 3, 17, 13, 29, 5, 7, 3, 13, 19, 5, 11, 7, 3, 5, 67, 17, 13, 61, 5, 37, 43, 29, 31, 31, 17, 13, 19, 5, 7, 3, 3, 5, 19, 11, 7, 3, 3, 19, 61, 11, 7, 3, 23, 5, 37] (by omega) rfl
private lemma chunk71 : Q 7105 7205 :=
  checkOddWits_sound 7105 [11, 7, 3, 29, 17, 13, 17, 5, 7, 3, 31, 67, 23, 19, 37, 11, 7, 3, 11, 7, 3, 29, 5, 19, 17, 11, 7, 3, 5, 43, 11, 7, 3, 5, 23, 19, 47, 11, 7, 3, 17, 13, 11, 5, 3, 11, 7, 3, 5, 5] (by omega) rfl
private lemma chunk72 : Q 7205 7305 :=
  checkOddWits_sound 7205 [13, 5, 5, 67, 5, 7, 3, 11, 5, 3, 11, 7, 3, 17, 13, 19, 5, 11, 7, 3, 13, 43, 5, 17, 13, 23, 5, 19, 11, 7, 3, 3, 5, 7, 3, 7, 3, 3, 29, 61, 23, 17, 13, 11, 5, 3, 59, 23, 19, 23] (by omega) rfl
private lemma chunk73 : Q 7305 7405 :=
  checkOddWits_sound 7305 [11, 7, 3, 5, 3, 3, 5, 19, 11, 7, 3, 3, 11, 7, 3, 13, 43, 5, 17, 13, 23, 5, 19, 11, 7, 3, 3, 5, 19, 5, 7, 3, 3, 5, 7, 3, 5, 13, 5, 5, 13, 5, 5, 31, 11, 7, 3, 23, 11, 7] (by omega) rfl
private lemma chunk74 : Q 7405 7505 :=
  checkOddWits_sound 7405 [3, 7, 3, 5, 5, 13, 17, 5, 37, 5, 17, 13, 11, 5, 3, 17, 5, 13, 5, 5, 7, 3, 31, 37, 17, 13, 37, 5, 7, 3, 17, 5, 13, 5, 5, 7, 3, 11, 7, 3, 13, 43, 5, 31, 31, 23, 19, 19, 11, 7] (by omega) rfl
private lemma chunk75 : Q 7505 7605 :=
  checkOddWits_sound 7505 [3, 3, 13, 31, 5, 23, 19, 23, 11, 7, 3, 7, 3, 11, 7, 3, 3, 5, 19, 5, 11, 7, 3, 5, 31, 11, 7, 3, 17, 5, 7, 3, 11, 7, 3, 11, 7, 3, 11, 7, 3, 13, 109, 5, 7, 3, 5, 19, 31, 11] (by omega) rfl
private lemma chunk76 : Q 7605 7705 :=
  checkOddWits_sound 7605 [7, 3, 23, 5, 7, 3, 7, 3, 17, 13, 13, 5, 5, 7, 3, 7, 3, 11, 5, 3, 17, 5, 31, 5, 7, 3, 5, 11, 7, 3, 19, 43, 11, 7, 3, 11, 5, 3, 11, 7, 3, 3, 5, 19, 5, 11, 7, 3, 11, 7] (by omega) rfl
private lemma chunk77 : Q 7705 7805 :=
  checkOddWits_sound 7705 [3, 13, 43, 5, 13, 13, 5, 5, 19, 5, 11, 7, 3, 5, 7, 3, 19, 19, 11, 7, 3, 3, 13, 67, 5, 17, 13, 23, 5, 43, 11, 7, 3, 17, 5, 19, 5, 11, 7, 3, 11, 7, 3, 19, 43, 11, 7, 3, 5, 13] (by omega) rfl
private lemma chunk78 : Q 7805 7905 :=
  checkOddWits_sound 7805 [19, 5, 11, 7, 3, 11, 7, 3, 5, 3, 11, 7, 3, 5, 5, 13, 5, 5, 67, 41, 37, 37, 29, 29, 31, 17, 13, 13, 5, 5, 3, 3, 11, 7, 3, 11, 7, 3, 5, 7, 3, 13, 13, 5, 5, 7, 3, 5, 7, 3] (by omega) rfl
private lemma chunk79 : Q 7905 8005 :=
  checkOddWits_sound 7905 [7, 3, 5, 37, 61, 29, 43, 43, 17, 13, 31, 5, 19, 19, 11, 7, 3, 3, 5, 3, 11, 7, 3, 5, 7, 3, 5, 5, 37, 11, 7, 3, 53, 17, 13, 23, 5, 13, 11, 5, 3, 17, 13, 19, 5, 11, 7, 3, 5, 61] (by omega) rfl
private lemma chunk80 : Q 8005 8105 :=
  checkOddWits_sound 8005 [23, 19, 43, 11, 7, 3, 23, 19, 19, 11, 7, 3, 3, 5, 3, 3, 13, 13, 5, 5, 7, 3, 5, 37, 5, 17, 13, 23, 5, 13, 11, 5, 3, 41, 37, 37, 29, 29, 31, 17, 13, 13, 5, 5, 3, 3, 23, 19, 29, 11] (by omega) rfl
private lemma chunk81 : Q 8105 8205 :=
  checkOddWits_sound 8105 [7, 3, 5, 7, 3, 19, 19, 11, 7, 3, 3, 13, 43, 5, 7, 3, 59, 23, 19, 47, 11, 7, 3, 17, 13, 23, 5, 31, 11, 7, 3, 5, 11, 7, 3, 11, 7, 3, 7, 3, 11, 7, 3, 29, 31, 31, 17, 13, 19, 5] (by omega) rfl
private lemma chunk82 : Q 8205 8305 :=
  checkOddWits_sound 8205 [7, 3, 3, 5, 7, 3, 13, 13, 5, 5, 3, 23, 19, 19, 11, 7, 3, 3, 5, 7, 3, 53, 31, 17, 13, 19, 5, 11, 7, 3, 17, 13, 23, 5, 7, 3, 7, 3, 5, 7, 3, 29, 29, 37, 17, 13, 13, 5, 5, 13] (by omega) rfl
private lemma chunk83 : Q 8305 8405 :=
  checkOddWits_sound 8305 [23, 5, 13, 11, 5, 3, 17, 11, 7, 3, 7, 3, 3, 11, 7, 3, 17, 13, 11, 5, 3, 5, 5, 61, 23, 19, 73, 11, 7, 3, 11, 7, 3, 5, 13, 13, 5, 5, 61, 113, 17, 13, 53, 5, 37, 41, 17, 13, 29, 5] (by omega) rfl
private lemma chunk84 : Q 8405 8505 :=
  checkOddWits_sound 8405 [13, 17, 5, 7, 3, 13, 37, 5, 29, 37, 29, 17, 13, 17, 5, 13, 5, 5, 7, 3, 11, 7, 3, 19, 31, 11, 7, 3, 5, 5, 7, 3, 5, 37, 17, 13, 67, 5, 17, 13, 11, 5, 3, 5, 7, 3, 17, 13, 19, 5] (by omega) rfl
private lemma chunk85 : Q 8505 8605 :=
  checkOddWits_sound 8505 [11, 7, 3, 5, 3, 3, 7, 3, 5, 7, 3, 23, 19, 31, 11, 7, 3, 29, 11, 7, 3, 5, 19, 5, 11, 7, 3, 5, 37, 11, 7, 3, 29, 17, 13, 17, 5, 31, 5, 17, 13, 17, 5, 7, 3, 13, 13, 5, 5, 3] (by omega) rfl
private lemma chunk86 : Q 8605 8705 :=
  checkOddWits_sound 8605 [29, 17, 13, 17, 5, 61, 5, 19, 79, 11, 7, 3, 41, 29, 61, 23, 17, 13, 11, 5, 3, 5, 19, 19, 11, 7, 3, 3, 5, 7, 3, 7, 3, 17, 5, 37, 5, 19, 31, 11, 7, 3, 5, 5, 3, 3, 7, 3, 17, 11] (by omega) rfl
private lemma chunk87 : Q 8705 8805 :=
  checkOddWits_sound 8705 [7, 3, 13, 61, 5, 13, 37, 5, 7, 3, 17, 13, 13, 5, 5, 7, 3, 5, 7, 3, 7, 3, 11, 7, 3, 29, 5, 61, 17, 13, 43, 5, 13, 31, 5, 19, 19, 11, 7, 3, 3, 5, 3, 17, 11, 7, 3, 11, 7, 3] (by omega) rfl
private lemma chunk88 : Q 8805 8905 :=
  checkOddWits_sound 8805 [13, 13, 5, 5, 31, 29, 23, 19, 17, 11, 7, 3, 11, 7, 3, 11, 7, 3, 31, 43, 17, 13, 31, 5, 7, 3, 23, 11, 7, 3, 7, 3, 11, 5, 3, 11, 7, 3, 29, 17, 13, 17, 5, 7, 3, 17, 13, 29, 5, 31] (by omega) rfl
private lemma chunk89 : Q 8905 9005 :=
  checkOddWits_sound 8905 [17, 13, 19, 5, 11, 7, 3, 13, 61, 5, 13, 37, 5, 19, 37, 11, 7, 3, 29, 5, 13, 17, 5, 7, 3, 11, 7, 3, 7, 3, 29, 5, 19, 17, 11, 7, 3, 13, 19, 5, 7, 3, 3, 5, 3, 23, 19, 43, 11, 7] (by omega) rfl
private lemma chunk90 : Q 9005 9105 :=
  checkOddWits_sound 9005 [3, 29, 23, 19, 17, 11, 7, 3, 5, 3, 11, 5, 3, 59, 11, 7, 3, 11, 7, 3, 7, 3, 23, 17, 13, 11, 5, 3, 5, 5, 3, 47, 5, 7, 3, 19, 37, 11, 7, 3, 11, 7, 3, 17, 5, 43, 5, 13, 31, 5] (by omega) rfl
private lemma chunk91 : Q 9105 9205 :=
  checkOddWits_sound 9105 [7, 3, 5, 7, 3, 3, 17, 13, 11, 5, 3, 3, 11, 7, 3, 17, 13, 11, 5, 3, 11, 7, 3, 5, 5, 3, 53, 11, 7, 3, 11, 7, 3, 11, 7, 3, 13, 13, 5, 5, 31, 5, 19, 19, 11, 7, 3, 3, 11, 7] (by omega) rfl
private lemma chunk92 : Q 9205 9305 :=
  checkOddWits_sound 9205 [3, 13, 43, 5, 7, 3, 5, 5, 19, 5, 7, 3, 3, 19, 37, 11, 7, 3, 11, 7, 3, 23, 5, 19, 11, 7, 3, 3, 17, 13, 11, 5, 3, 11, 7, 3, 29, 29, 31, 17, 13, 13, 5, 5, 7, 3, 23, 19, 59, 11] (by omega) rfl
private lemma chunk93 : Q 9305 9405 :=
  checkOddWits_sound 9305 [7, 3, 19, 79, 11, 7, 3, 23, 19, 67, 11, 7, 3, 17, 5, 31, 5, 13, 19, 5, 11, 7, 3, 11, 7, 3, 5, 13, 71, 5, 13, 23, 5, 7, 3, 7, 3, 29, 11, 7, 3, 13, 19, 5, 7, 3, 3, 5, 37, 53] (by omega) rfl
private lemma chunk94 : Q 9405 9505 :=
  checkOddWits_sound 9405 [29, 97, 41, 17, 13, 29, 5, 31, 17, 13, 19, 5, 11, 7, 3, 29, 37, 41, 17, 13, 23, 5, 13, 11, 5, 3, 3, 29, 37, 47, 17, 13, 41, 5, 13, 23, 5, 43, 11, 7, 3, 5, 23, 19, 23, 11, 7, 3, 7, 3] (by omega) rfl
private lemma chunk95 : Q 9505 9605 :=
  checkOddWits_sound 9505 [3, 17, 13, 29, 5, 7, 3, 13, 31, 5, 19, 19, 11, 7, 3, 3, 5, 3, 5, 53, 31, 47, 23, 19, 101, 11, 7, 3, 17, 13, 11, 5, 3, 41, 11, 7, 3, 5, 19, 17, 11, 7, 3, 29, 73, 17, 13, 13, 5, 5] (by omega) rfl
private lemma chunk96 : Q 9605 9705 :=
  checkOddWits_sound 9605 [3, 5, 13, 37, 5, 7, 3, 11, 7, 3, 17, 5, 31, 5, 7, 3, 59, 11, 7, 3, 11, 7, 3, 7, 3, 23, 5, 61, 11, 7, 3, 47, 41, 31, 41, 23, 19, 23, 11, 7, 3, 5, 3, 5, 5, 13, 23, 5, 19, 11] (by omega) rfl
private lemma chunk97 : Q 9705 9805 :=
  checkOddWits_sound 9705 [7, 3, 3, 5, 3, 3, 7, 3, 5, 11, 7, 3, 5, 7, 3, 7, 3, 5, 7, 3, 11, 7, 3, 5, 37, 31, 17, 13, 19, 5, 11, 7, 3, 11, 7, 3, 5, 13, 41, 5, 7, 3, 5, 79, 11, 7, 3, 5, 7, 3] (by omega) rfl
private lemma chunk98 : Q 9805 9905 :=
  checkOddWits_sound 9805 [71, 47, 43, 59, 61, 31, 47, 23, 19, 41, 11, 7, 3, 19, 31, 11, 7, 3, 5, 11, 7, 3, 11, 7, 3, 7, 3, 41, 5, 13, 23, 5, 13, 11, 5, 3, 5, 5, 31, 11, 7, 3, 23, 11, 7, 3, 7, 3, 11, 7] (by omega) rfl
private lemma chunk99 : Q 9905 10005 :=
  checkOddWits_sound 9905 [3, 5, 23, 19, 17, 11, 7, 3, 11, 7, 3, 7, 3, 5, 23, 19, 17, 11, 7, 3, 23, 19, 29, 11, 7, 3, 5, 19, 5, 11, 7, 3, 11, 7, 3, 11, 7, 3, 11, 7, 3, 5, 13, 11, 5, 3, 3, 13, 19, 5] (by omega) rfl
private lemma chunk100 : Q 10005 10105 :=
  checkOddWits_sound 10005 [11, 7, 3, 7, 3, 17, 13, 13, 5, 5, 13, 17, 5, 61, 5, 19, 43, 11, 7, 3, 11, 7, 3, 5, 7, 3, 3, 5, 7, 3, 13, 13, 5, 5, 3, 11, 7, 3, 11, 7, 3, 3, 5, 19, 47, 11, 7, 3, 17, 13] (by omega) rfl
private lemma chunk101 : Q 10105 10205 :=
  checkOddWits_sound 10105 [23, 5, 13, 11, 5, 3, 53, 11, 7, 3, 11, 7, 3, 7, 3, 17, 13, 19, 5, 11, 7, 3, 29, 31, 17, 13, 13, 5, 5, 7, 3, 7, 3, 5, 7, 3, 3, 11, 7, 3, 19, 19, 11, 7, 3, 3, 5, 13, 5, 5] (by omega) rfl
private lemma chunk102 : Q 10205 10305 :=
  checkOddWits_sound 10205 [31, 17, 13, 19, 5, 11, 7, 3, 37, 31, 29, 23, 19, 17, 11, 7, 3, 5, 61, 23, 17, 13, 11, 5, 3, 11, 7, 3, 11, 7, 3, 17, 5, 7, 3, 13, 73, 5, 31, 61, 23, 19, 61, 11, 7, 3, 5, 13, 37, 5] (by omega) rfl
private lemma chunk103 : Q 10305 10405 :=
  checkOddWits_sound 10305 [17, 13, 23, 5, 13, 11, 5, 3, 89, 17, 13, 53, 5, 19, 41, 11, 7, 3, 11, 7, 3, 13, 19, 5, 11, 7, 3, 13, 31, 5, 13, 13, 5, 5, 3, 3, 5, 13, 11, 5, 3, 83, 11, 7, 3, 17, 13, 11, 5, 3] (by omega) rfl
private lemma chunk104 : Q 10405 10505 :=
  checkOddWits_sound 10405 [47, 43, 31, 107, 23, 19, 23, 11, 7, 3, 7, 3, 29, 11, 7, 3, 5, 19, 5, 11, 7, 3, 5, 19, 23, 11, 7, 3, 7, 3, 17, 5, 43, 5, 13, 13, 5, 5, 19, 17, 11, 7, 3, 19, 31, 11, 7, 3, 11, 5] (by omega) rfl
private lemma chunk105 : Q 10505 10605 :=
  checkOddWits_sound 10505 [3, 3, 5, 37, 5, 29, 67, 23, 17, 13, 11, 5, 3, 5, 23, 19, 47, 11, 7, 3, 11, 7, 3, 5, 37, 11, 7, 3, 17, 13, 13, 5, 5, 7, 3, 7, 3, 5, 7, 3, 17, 5, 13, 5, 5, 3, 17, 13, 19, 5] (by omega) rfl
private lemma chunk106 : Q 10605 10705 :=
  checkOddWits_sound 10605 [11, 7, 3, 5, 43, 17, 13, 31, 5, 23, 19, 23, 11, 7, 3, 7, 3, 5, 31, 31, 23, 19, 19, 11, 7, 3, 3, 5, 19, 53, 11, 7, 3, 5, 31, 29, 23, 19, 17, 11, 7, 3, 5, 19, 5, 7, 3, 3, 5, 13] (by omega) rfl
private lemma chunk107 : Q 10705 10805 :=
  checkOddWits_sound 10705 [23, 5, 73, 11, 7, 3, 47, 29, 61, 41, 17, 13, 23, 5, 37, 11, 7, 3, 5, 5, 3, 5, 5, 19, 11, 7, 3, 3, 7, 3, 29, 23, 19, 17, 11, 7, 3, 5, 7, 3, 7, 3, 11, 5, 3, 11, 5, 3, 11, 5] (by omega) rfl
private lemma chunk108 : Q 10805 10905 :=
  checkOddWits_sound 10805 [3, 3, 29, 61, 23, 17, 13, 11, 5, 3, 11, 7, 3, 11, 7, 3, 53, 5, 19, 41, 11, 7, 3, 11, 7, 3, 13, 19, 5, 11, 7, 3, 13, 31, 5, 7, 3, 29, 5, 7, 3, 13, 43, 5, 13, 13, 5, 5, 19, 11] (by omega) rfl
private lemma chunk109 : Q 10905 11005 :=
  checkOddWits_sound 10905 [7, 3, 3, 17, 13, 11, 5, 3, 17, 5, 13, 5, 5, 19, 5, 11, 7, 3, 11, 7, 3, 17, 13, 41, 5, 19, 23, 11, 7, 3, 7, 3, 5, 19, 31, 11, 7, 3, 29, 11, 7, 3, 13, 31, 5, 7, 3, 5, 11, 7] (by omega) rfl
private lemma chunk110 : Q 11005 11105 :=
  checkOddWits_sound 11005 [3, 13, 13, 5, 5, 7, 3, 13, 31, 5, 13, 13, 5, 5, 7, 3, 5, 13, 11, 5, 3, 17, 11, 7, 3, 13, 19, 5, 7, 3, 3, 13, 19, 5, 7, 3, 3, 13, 31, 5, 19, 19, 11, 7, 3, 3, 53, 31, 71, 23] (by omega) rfl
private lemma chunk111 : Q 11105 11205 :=
  checkOddWits_sound 11105 [19, 59, 11, 7, 3, 17, 13, 41, 5, 13, 23, 5, 13, 11, 5, 3, 3, 5, 61, 5, 13, 13, 5, 5, 37, 59, 29, 31, 47, 17, 13, 47, 5, 7, 3, 17, 13, 11, 5, 3, 11, 7, 3, 59, 5, 7, 3, 11, 7, 3] (by omega) rfl
private lemma chunk112 : Q 11205 11305 :=
  checkOddWits_sound 11205 [23, 19, 23, 11, 7, 3, 7, 3, 5, 7, 3, 29, 11, 7, 3, 11, 7, 3, 19, 127, 11, 7, 3, 29, 5, 31, 17, 13, 19, 5, 11, 7, 3, 7, 3, 17, 13, 13, 5, 5, 3, 47, 41, 31, 53, 23, 19, 23, 11, 7] (by omega) rfl
private lemma chunk113 : Q 11305 11405 :=
  checkOddWits_sound 11305 [3, 5, 3, 17, 11, 7, 3, 5, 37, 5, 19, 37, 11, 7, 3, 29, 5, 13, 17, 5, 7, 3, 11, 7, 3, 7, 3, 3, 5, 13, 11, 5, 3, 41, 5, 19, 23, 11, 7, 3, 7, 3, 5, 5, 31, 17, 13, 13, 5, 5] (by omega) rfl
private lemma chunk114 : Q 11405 11505 :=
  checkOddWits_sound 11405 [7, 3, 41, 31, 137, 23, 19, 23, 11, 7, 3, 5, 3, 59, 5, 7, 3, 23, 19, 107, 11, 7, 3, 5, 31, 11, 7, 3, 41, 11, 7, 3, 5, 19, 17, 11, 7, 3, 11, 7, 3, 19, 43, 11, 7, 3, 17, 5, 19, 5] (by omega) rfl
private lemma chunk115 : Q 11505 11605 :=
  checkOddWits_sound 11505 [7, 3, 3, 5, 3, 11, 5, 3, 11, 7, 3, 3, 5, 19, 5, 11, 7, 3, 5, 13, 41, 5, 19, 29, 11, 7, 3, 13, 37, 5, 13, 67, 5, 17, 13, 17, 5, 31, 5, 7, 3, 23, 11, 7, 3, 7, 3, 3, 7, 3] (by omega) rfl
private lemma chunk116 : Q 11605 11705 :=
  checkOddWits_sound 11605 [17, 13, 61, 5, 43, 61, 17, 13, 37, 5, 19, 37, 11, 7, 3, 23, 5, 13, 11, 5, 3, 3, 13, 19, 5, 11, 7, 3, 5, 7, 3, 5, 19, 29, 11, 7, 3, 11, 7, 3, 29, 43, 53, 17, 13, 41, 5, 19, 29, 11] (by omega) rfl
private lemma chunk117 : Q 11705 11805 :=
  checkOddWits_sound 11705 [7, 3, 13, 37, 5, 17, 13, 59, 5, 13, 23, 5, 73, 11, 7, 3, 23, 19, 67, 11, 7, 3, 11, 7, 3, 29, 17, 13, 17, 5, 7, 3, 11, 7, 3, 7, 3, 3, 5, 37, 11, 7, 3, 11, 7, 3, 5, 5, 7, 3] (by omega) rfl
private lemma chunk118 : Q 11805 11905 :=
  checkOddWits_sound 11805 [13, 13, 5, 5, 3, 3, 29, 31, 29, 17, 13, 17, 5, 7, 3, 7, 3, 11, 5, 3, 29, 47, 43, 17, 13, 31, 5, 23, 19, 17, 11, 7, 3, 5, 7, 3, 7, 3, 5, 7, 3, 53, 11, 7, 3, 11, 7, 3, 11, 7] (by omega) rfl
private lemma chunk119 : Q 11905 12005 :=
  checkOddWits_sound 11905 [3, 5, 13, 5, 5, 3, 23, 19, 31, 11, 7, 3, 11, 7, 3, 3, 5, 31, 5, 7, 3, 5, 11, 7, 3, 7, 3, 11, 7, 3, 41, 23, 19, 29, 11, 7, 3, 13, 19, 5, 7, 3, 3, 11, 7, 3, 7, 3, 5, 13] (by omega) rfl
private lemma chunk120 : Q 12005 12105 :=
  checkOddWits_sound 12005 [13, 5, 5, 7, 3, 13, 37, 5, 7, 3, 11, 7, 3, 29, 5, 7, 3, 5, 31, 5, 7, 3, 5, 5, 3, 3, 7, 3, 11, 7, 3, 3, 13, 37, 5, 19, 43, 11, 7, 3, 11, 5, 3, 41, 11, 7, 3, 5, 37, 17] (by omega) rfl
private lemma chunk121 : Q 12105 12205 :=
  checkOddWits_sound 12105 [13, 37, 5, 7, 3, 17, 5, 13, 5, 5, 31, 83, 23, 19, 71, 11, 7, 3, 47, 31, 47, 23, 19, 71, 11, 7, 3, 11, 7, 3, 7, 3, 41, 17, 13, 23, 5, 13, 11, 5, 3, 5, 13, 31, 5, 17, 13, 23, 5, 7] (by omega) rfl
private lemma chunk122 : Q 12205 12305 :=
  checkOddWits_sound 12205 [3, 5, 3, 17, 13, 13, 5, 5, 31, 23, 19, 19, 11, 7, 3, 3, 7, 3, 17, 13, 19, 5, 11, 7, 3, 7, 3, 29, 5, 7, 3, 13, 13, 5, 5, 43, 17, 13, 31, 5, 23, 19, 53, 11, 7, 3, 17, 13, 29, 5] (by omega) rfl
private lemma chunk123 : Q 12305 12405 :=
  checkOddWits_sound 12305 [13, 17, 5, 37, 5, 29, 37, 53, 17, 13, 41, 5, 13, 29, 5, 7, 3, 5, 67, 5, 7, 3, 11, 7, 3, 23, 19, 31, 11, 7, 3, 29, 11, 7, 3, 13, 13, 5, 5, 43, 11, 7, 3, 11, 7, 3, 5, 11, 7, 3] (by omega) rfl
private lemma chunk124 : Q 12405 12505 :=
  checkOddWits_sound 12405 [11, 7, 3, 19, 97, 11, 7, 3, 5, 5, 67, 5, 19, 61, 11, 7, 3, 11, 7, 3, 17, 13, 19, 5, 11, 7, 3, 5, 31, 17, 13, 19, 5, 11, 7, 3, 13, 13, 5, 5, 7, 3, 11, 7, 3, 23, 19, 59, 11, 7] (by omega) rfl
private lemma chunk125 : Q 12505 12605 :=
  checkOddWits_sound 12505 [3, 17, 13, 11, 5, 3, 3, 19, 31, 11, 7, 3, 29, 11, 7, 3, 13, 19, 5, 11, 7, 3, 13, 19, 5, 7, 3, 3, 5, 37, 17, 13, 31, 5, 7, 3, 17, 5, 7, 3, 13, 73, 5, 7, 3, 29, 43, 31, 17, 13] (by omega) rfl
private lemma chunk126 : Q 12605 12705 :=
  checkOddWits_sound 12605 [19, 5, 11, 7, 3, 7, 3, 5, 5, 7, 3, 7, 3, 41, 37, 31, 29, 23, 19, 17, 11, 7, 3, 5, 3, 11, 7, 3, 17, 13, 13, 5, 5, 7, 3, 7, 3, 53, 5, 7, 3, 17, 13, 29, 5, 19, 17, 11, 7, 3] (by omega) rfl
private lemma chunk127 : Q 12705 12805 :=
  checkOddWits_sound 12705 [13, 43, 5, 17, 13, 17, 5, 19, 5, 7, 3, 3, 5, 7, 3, 53, 67, 59, 41, 37, 47, 29, 43, 59, 17, 13, 23, 5, 19, 11, 7, 3, 3, 19, 31, 11, 7, 3, 17, 11, 7, 3, 5, 7, 3, 11, 7, 3, 7, 3] (by omega) rfl
private lemma chunk128 : Q 12805 12905 :=
  checkOddWits_sound 12805 [11, 7, 3, 11, 7, 3, 5, 5, 31, 11, 7, 3, 59, 5, 7, 3, 5, 163, 11, 7, 3, 23, 5, 31, 11, 7, 3, 23, 11, 7, 3, 7, 3, 5, 13, 13, 5, 5, 31, 5, 23, 19, 23, 11, 7, 3, 5, 3, 17, 13] (by omega) rfl
private lemma chunk129 : Q 12905 13005 :=
  checkOddWits_sound 12905 [31, 5, 23, 19, 23, 11, 7, 3, 5, 3, 17, 13, 31, 5, 7, 3, 29, 11, 7, 3, 13, 19, 5, 11, 7, 3, 5, 13, 11, 5, 3, 5, 5, 61, 5, 19, 43, 11, 7, 3, 11, 7, 3, 17, 11, 7, 3, 5, 19, 11] (by omega) rfl
private lemma chunk130 : Q 13005 13105 :=
  checkOddWits_sound 13005 [7, 3, 3, 7, 3, 11, 7, 3, 11, 7, 3, 29, 41, 37, 17, 13, 37, 5, 17, 13, 17, 5, 13, 5, 5, 3, 5, 23, 19, 83, 11, 7, 3, 11, 7, 3, 7, 3, 41, 5, 7, 3, 5, 7, 3, 13, 43, 5, 7, 3] (by omega) rfl
private lemma chunk131 : Q 13105 13205 :=
  checkOddWits_sound 13105 [17, 13, 19, 5, 11, 7, 3, 11, 7, 3, 11, 7, 3, 5, 31, 23, 19, 19, 11, 7, 3, 3, 11, 7, 3, 7, 3, 3, 17, 13, 17, 5, 19, 5, 11, 7, 3, 13, 31, 5, 17, 13, 29, 5, 7, 3, 5, 19, 5, 11] (by omega) rfl
private lemma chunk132 : Q 13205 13305 :=
  checkOddWits_sound 13205 [7, 3, 5, 37, 5, 7, 3, 11, 7, 3, 29, 5, 31, 17, 13, 19, 5, 11, 7, 3, 7, 3, 3, 11, 7, 3, 43, 43, 17, 13, 31, 5, 19, 19, 11, 7, 3, 3, 11, 7, 3, 17, 13, 59, 5, 7, 3, 29, 31, 41] (by omega) rfl
private lemma chunk133 : Q 13305 13405 :=
  checkOddWits_sound 13305 [17, 13, 23, 5, 7, 3, 7, 3, 5, 23, 19, 29, 11, 7, 3, 11, 7, 3, 5, 7, 3, 5, 3, 11, 5, 3, 3, 5, 7, 3, 7, 3, 83, 17, 13, 71, 5, 19, 59, 11, 7, 3, 5, 19, 47, 11, 7, 3, 11, 7] (by omega) rfl
private lemma chunk134 : Q 13405 13505 :=
  checkOddWits_sound 13405 [3, 7, 3, 11, 7, 3, 5, 11, 7, 3, 11, 7, 3, 17, 13, 11, 5, 3, 11, 5, 3, 53, 5, 19, 41, 11, 7, 3, 5, 61, 17, 13, 13, 5, 5, 3, 5, 23, 19, 101, 11, 7, 3, 5, 7, 3, 17, 13, 29, 5] (by omega) rfl
private lemma chunk135 : Q 13505 13605 :=
  checkOddWits_sound 13505 [7, 3, 13, 37, 5, 13, 43, 5, 17, 13, 11, 5, 3, 5, 7, 3, 3, 13, 61, 5, 13, 13, 5, 5, 3, 17, 13, 61, 5, 17, 13, 107, 5, 37, 107, 29, 37, 53, 17, 13, 41, 5, 13, 29, 5, 7, 3, 13, 37, 5] (by omega) rfl
private lemma chunk136 : Q 13605 13705 :=
  checkOddWits_sound 13605 [29, 67, 23, 17, 13, 11, 5, 3, 11, 7, 3, 5, 13, 19, 5, 7, 3, 3, 17, 13, 47, 5, 31, 59, 23, 19, 23, 11, 7, 3, 7, 3, 23, 19, 61, 11, 7, 3, 5, 31, 37, 23, 19, 67, 11, 7, 3, 11, 5, 3] (by omega) rfl
private lemma chunk137 : Q 13705 13805 :=
  checkOddWits_sound 13705 [17, 13, 13, 5, 5, 7, 3, 11, 7, 3, 7, 3, 23, 17, 13, 11, 5, 3, 5, 23, 19, 47, 11, 7, 3, 17, 13, 11, 5, 3, 11, 5, 3, 41, 5, 31, 29, 23, 19, 17, 11, 7, 3, 29, 31, 41, 17, 13, 29, 5] (by omega) rfl
private lemma chunk138 : Q 13805 13905 :=
  checkOddWits_sound 13805 [7, 3, 13, 31, 5, 17, 13, 53, 5, 7, 3, 19, 31, 11, 7, 3, 17, 11, 7, 3, 7, 3, 3, 31, 31, 23, 19, 19, 11, 7, 3, 3, 5, 7, 3, 13, 13, 5, 5, 7, 3, 5, 13, 11, 5, 3, 5, 5, 7, 3] (by omega) rfl
private lemma chunk139 : Q 13905 14005 :=
  checkOddWits_sound 13905 [7, 3, 5, 5, 67, 17, 13, 13, 5, 5, 43, 29, 43, 31, 17, 13, 19, 5, 11, 7, 3, 7, 3, 17, 11, 7, 3, 23, 19, 17, 11, 7, 3, 5, 7, 3, 7, 3, 5, 17, 13, 23, 5, 19, 11, 7, 3, 3, 17, 13] (by omega) rfl
private lemma chunk140 : Q 14005 14105 :=
  checkOddWits_sound 14005 [17, 5, 13, 5, 5, 67, 17, 13, 67, 5, 7, 3, 11, 7, 3, 11, 7, 3, 5, 11, 7, 3, 11, 7, 3, 13, 37, 5, 29, 37, 53, 17, 13, 41, 5, 13, 29, 5, 19, 17, 11, 7, 3, 19, 43, 11, 7, 3, 17, 5] (by omega) rfl
private lemma chunk141 : Q 14105 14205 :=
  checkOddWits_sound 14105 [19, 5, 11, 7, 3, 47, 43, 41, 37, 31, 29, 23, 19, 17, 11, 7, 3, 5, 7, 3, 7, 3, 11, 5, 3, 41, 5, 31, 29, 23, 19, 17, 11, 7, 3, 37, 79, 29, 31, 37, 17, 13, 31, 5, 7, 3, 17, 5, 7, 3] (by omega) rfl
private lemma chunk142 : Q 14205 14305 :=
  checkOddWits_sound 14205 [19, 19, 11, 7, 3, 3, 5, 61, 5, 17, 13, 23, 5, 31, 11, 7, 3, 59, 11, 7, 3, 5, 19, 11, 7, 3, 3, 19, 19, 11, 7, 3, 3, 5, 3, 23, 5, 13, 11, 5, 3, 5, 13, 37, 5, 7, 3, 5, 5, 13] (by omega) rfl
private lemma chunk143 : Q 14305 14405 :=
  checkOddWits_sound 14305 [11, 5, 3, 5, 5, 13, 23, 5, 7, 3, 7, 3, 3, 7, 3, 17, 13, 19, 5, 11, 7, 3, 5, 157, 5, 13, 37, 5, 7, 3, 23, 17, 13, 11, 5, 3, 5, 13, 31, 5, 19, 19, 11, 7, 3, 3, 13, 19, 5, 7] (by omega) rfl
private lemma chunk144 : Q 14405 14505 :=
  checkOddWits_sound 14405 [3, 3, 19, 37, 11, 7, 3, 5, 17, 13, 17, 5, 13, 5, 5, 31, 5, 23, 19, 23, 11, 7, 3, 7, 3, 11, 7, 3, 5, 7, 3, 83, 11, 7, 3, 11, 7, 3, 17, 13, 47, 5, 31, 41, 23, 19, 23, 11, 7, 3] (by omega) rfl
private lemma chunk145 : Q 14505 14605 :=
  checkOddWits_sound 14505 [7, 3, 3, 5, 7, 3, 29, 109, 17, 13, 13, 5, 5, 61, 11, 7, 3, 23, 19, 37, 11, 7, 3, 29, 17, 13, 17, 5, 7, 3, 7, 3, 29, 5, 7, 3, 13, 43, 5, 7, 3, 5, 13, 19, 5, 11, 7, 3, 5, 3] (by omega) rfl
private lemma chunk146 : Q 14605 14705 :=
  checkOddWits_sound 14605 [11, 7, 3, 29, 5, 13, 17, 5, 61, 5, 19, 43, 11, 7, 3, 17, 13, 19, 5, 11, 7, 3, 5, 31, 5, 17, 13, 29, 5, 7, 3, 5, 61, 5, 17, 13, 29, 5, 37, 17, 13, 13, 5, 5, 3, 11, 5, 3, 41, 5] (by omega) rfl
private lemma chunk147 : Q 14705 14805 :=
  checkOddWits_sound 14705 [13, 23, 5, 7, 3, 7, 3, 5, 11, 7, 3, 19, 43, 11, 7, 3, 53, 5, 19, 41, 11, 7, 3, 29, 31, 17, 13, 13, 5, 5, 7, 3, 29, 31, 23, 17, 13, 11, 5, 3, 3, 7, 3, 5, 13, 43, 5, 13, 31, 5] (by omega) rfl
private lemma chunk148 : Q 14805 14905 :=
  checkOddWits_sound 14805 [19, 19, 11, 7, 3, 3, 7, 3, 29, 17, 13, 17, 5, 7, 3, 13, 43, 5, 41, 31, 71, 23, 19, 59, 11, 7, 3, 5, 19, 107, 11, 7, 3, 11, 7, 3, 5, 3, 41, 23, 19, 29, 11, 7, 3, 13, 43, 5, 17, 13] (by omega) rfl
private lemma chunk149 : Q 14905 15005 :=
  checkOddWits_sound 14905 [23, 5, 19, 11, 7, 3, 3, 13, 31, 5, 13, 13, 5, 5, 7, 3, 5, 3, 101, 31, 31, 23, 19, 19, 11, 7, 3, 3, 5, 103, 17, 13, 73, 5, 13, 61, 5, 31, 67, 17, 13, 37, 5, 7, 3, 23, 17, 13, 11, 5] (by omega) rfl
private lemma chunk150 : Q 15005 15105 :=
  checkOddWits_sound 15005 [3, 83, 11, 7, 3, 17, 13, 53, 5, 13, 41, 5, 13, 29, 5, 19, 17, 11, 7, 3, 7, 3, 5, 7, 3, 3, 5, 19, 11, 7, 3, 3, 23, 19, 23, 11, 7, 3, 7, 3, 11, 7, 3, 5, 11, 7, 3, 5, 67, 5] (by omega) rfl
private lemma chunk151 : Q 15105 15205 :=
  checkOddWits_sound 15105 [13, 79, 5, 19, 43, 11, 7, 3, 11, 7, 3, 5, 11, 7, 3, 23, 19, 29, 11, 7, 3, 13, 43, 5, 7, 3, 5, 5, 19, 41, 11, 7, 3, 5, 43, 17, 13, 31, 5, 23, 19, 17, 11, 7, 3, 13, 37, 5, 29, 43] (by omega) rfl
private lemma chunk152 : Q 15205 15305 :=
  checkOddWits_sound 15205 [17, 13, 13, 5, 5, 19, 59, 11, 7, 3, 17, 13, 11, 5, 3, 23, 17, 13, 11, 5, 3, 3, 11, 7, 3, 7, 3, 11, 7, 3, 23, 5, 19, 11, 7, 3, 3, 19, 31, 11, 7, 3, 53, 11, 7, 3, 37, 73, 29, 31] (by omega) rfl
private lemma chunk153 : Q 15305 15405 :=
  checkOddWits_sound 15305 [61, 17, 13, 67, 5, 7, 3, 5, 7, 3, 11, 7, 3, 41, 5, 7, 3, 11, 7, 3, 7, 3, 5, 5, 7, 3, 13, 151, 5, 31, 43, 23, 19, 31, 11, 7, 3, 5, 11, 7, 3, 7, 3, 47, 17, 13, 23, 5, 7, 3] (by omega) rfl
private lemma chunk154 : Q 15405 15505 :=
  checkOddWits_sound 15405 [7, 3, 11, 7, 3, 11, 5, 3, 11, 5, 3, 5, 11, 7, 3, 11, 7, 3, 11, 7, 3, 17, 13, 29, 5, 31, 17, 13, 19, 5, 7, 3, 3, 7, 3, 83, 17, 13, 71, 5, 7, 3, 5, 31, 47, 23, 19, 41, 11, 7] (by omega) rfl
private lemma chunk155 : Q 15505 15605 :=
  checkOddWits_sound 15505 [3, 5, 61, 11, 7, 3, 5, 13, 37, 5, 13, 37, 5, 7, 3, 11, 5, 3, 41, 5, 31, 29, 23, 19, 17, 11, 7, 3, 17, 13, 17, 5, 13, 5, 5, 3, 5, 19, 19, 11, 7, 3, 3, 7, 3, 3, 29, 61, 17, 13] (by omega) rfl
private lemma chunk156 : Q 15605 15705 :=
  checkOddWits_sound 15605 [13, 5, 5, 31, 5, 7, 3, 11, 5, 3, 3, 5, 13, 5, 5, 7, 3, 29, 37, 41, 17, 13, 23, 5, 13, 11, 5, 3, 5, 7, 3, 3, 19, 37, 11, 7, 3, 29, 17, 13, 17, 5, 13, 5, 5, 3, 3, 71, 67, 71] (by omega) rfl
private lemma chunk157 : Q 15705 15805 :=
  checkOddWits_sound 15705 [59, 67, 59, 47, 43, 47, 43, 31, 47, 23, 19, 23, 11, 7, 3, 7, 3, 3, 7, 3, 23, 17, 13, 11, 5, 3, 3, 13, 19, 5, 11, 7, 3, 5, 37, 17, 13, 43, 5, 7, 3, 53, 5, 19, 41, 11, 7, 3, 5, 37] (by omega) rfl
private lemma chunk158 : Q 15805 15905 :=
  checkOddWits_sound 15805 [17, 13, 31, 5, 17, 13, 23, 5, 7, 3, 7, 3, 5, 5, 61, 17, 13, 43, 5, 13, 31, 5, 23, 19, 17, 11, 7, 3, 5, 3, 11, 7, 3, 29, 5, 19, 17, 11, 7, 3, 23, 19, 71, 11, 7, 3, 5, 19, 47, 11] (by omega) rfl
private lemma chunk159 : Q 15905 16005 :=
  checkOddWits_sound 15905 [7, 3, 29, 37, 23, 17, 13, 11, 5, 3, 23, 5, 151, 11, 7, 3, 17, 5, 109, 5, 17, 13, 59, 5, 67, 47, 43, 73, 41, 31, 43, 23, 19, 31, 11, 7, 3, 5, 11, 7, 3, 7, 3, 47, 5, 13, 83, 5, 7, 3] (by omega) rfl
private lemma chunk160 : Q 16005 16105 :=
  checkOddWits_sound 16005 [17, 13, 11, 5, 3, 29, 17, 13, 17, 5, 7, 3, 5, 7, 3, 7, 3, 5, 7, 3, 29, 5, 19, 17, 11, 7, 3, 23, 19, 17, 11, 7, 3, 17, 13, 23, 5, 31, 11, 7, 3, 17, 5, 7, 3, 13, 19, 5, 11, 7] (by omega) rfl
private lemma chunk161 : Q 16105 16205 :=
  checkOddWits_sound 16105 [3, 19, 19, 11, 7, 3, 3, 13, 19, 5, 7, 3, 3, 37, 31, 29, 23, 19, 17, 11, 7, 3, 5, 7, 3, 11, 7, 3, 5, 37, 11, 7, 3, 11, 7, 3, 5, 5, 7, 3, 7, 3, 3, 19, 37, 11, 7, 3, 11, 5] (by omega) rfl
private lemma chunk162 : Q 16205 16305 :=
  checkOddWits_sound 16205 [3, 29, 5, 7, 3, 11, 7, 3, 37, 61, 17, 13, 73, 5, 13, 37, 5, 13, 79, 5, 7, 3, 5, 5, 31, 23, 17, 13, 11, 5, 3, 3, 23, 19, 17, 11, 7, 3, 7, 3, 3, 5, 31, 5, 17, 13, 17, 5, 7, 3] (by omega) rfl
private lemma chunk163 : Q 16305 16405 :=
  checkOddWits_sound 16305 [11, 7, 3, 11, 7, 3, 13, 79, 5, 7, 3, 53, 29, 31, 41, 17, 13, 29, 5, 7, 3, 13, 19, 5, 7, 3, 3, 31, 61, 23, 19, 37, 11, 7, 3, 29, 17, 13, 17, 5, 13, 5, 5, 7, 3, 7, 3, 3, 29, 37] (by omega) rfl
private lemma chunk164 : Q 16405 16505 :=
  checkOddWits_sound 16405 [23, 17, 13, 11, 5, 3, 5, 5, 67, 23, 19, 79, 11, 7, 3, 17, 13, 31, 5, 23, 19, 17, 11, 7, 3, 7, 3, 23, 11, 7, 3, 5, 3, 29, 11, 7, 3, 11, 7, 3, 13, 13, 5, 5, 7, 3, 5, 31, 11, 7] (by omega) rfl
private lemma chunk165 : Q 16505 16605 :=
  checkOddWits_sound 16505 [3, 23, 5, 7, 3, 7, 3, 11, 7, 3, 3, 17, 13, 11, 5, 3, 17, 5, 31, 5, 17, 13, 53, 5, 7, 3, 5, 31, 29, 23, 19, 17, 11, 7, 3, 11, 7, 3, 17, 13, 11, 5, 3, 17, 5, 13, 5, 5, 109, 5] (by omega) rfl
private lemma chunk166 : Q 16605 16705 :=
  checkOddWits_sound 16605 [13, 73, 5, 67, 61, 17, 13, 73, 5, 41, 37, 47, 29, 67, 23, 17, 13, 11, 5, 3, 11, 7, 3, 29, 5, 7, 3, 11, 7, 3, 13, 13, 5, 5, 3, 3, 5, 19, 29, 11, 7, 3, 13, 31, 5, 13, 19, 5, 7, 3] (by omega) rfl
private lemma chunk167 : Q 16705 16805 :=
  checkOddWits_sound 16705 [3, 13, 43, 5, 31, 31, 23, 19, 19, 11, 7, 3, 3, 7, 3, 17, 5, 43, 5, 7, 3, 53, 5, 19, 23, 11, 7, 3, 7, 3, 3, 13, 31, 5, 17, 13, 23, 5, 7, 3, 7, 3, 3, 5, 3, 11, 5, 3, 11, 7] (by omega) rfl
private lemma chunk168 : Q 16805 16905 :=
  checkOddWits_sound 16805 [3, 3, 5, 7, 3, 7, 3, 3, 5, 67, 29, 59, 109, 17, 13, 43, 5, 43, 31, 17, 13, 19, 5, 11, 7, 3, 7, 3, 17, 13, 19, 5, 11, 7, 3, 7, 3, 11, 5, 3, 3, 17, 13, 29, 5, 7, 3, 11, 7, 3] (by omega) rfl
private lemma chunk169 : Q 16905 17005 :=
  checkOddWits_sound 16905 [17, 13, 11, 5, 3, 41, 17, 13, 29, 5, 7, 3, 5, 31, 5, 19, 19, 11, 7, 3, 3, 17, 13, 29, 5, 13, 17, 5, 19, 5, 7, 3, 3, 19, 73, 11, 7, 3, 5, 31, 61, 23, 19, 37, 11, 7, 3, 41, 17, 13] (by omega) rfl
private lemma chunk170 : Q 17005 17105 :=
  checkOddWits_sound 17005 [23, 5, 13, 11, 5, 3, 5, 19, 19, 11, 7, 3, 3, 61, 61, 53, 53, 79, 41, 37, 37, 29, 29, 109, 17, 13, 13, 5, 5, 3, 11, 7, 3, 5, 11, 7, 3, 13, 97, 5, 13, 37, 5, 29, 31, 23, 17, 13, 11, 5] (by omega) rfl
private lemma chunk171 : Q 17105 17205 :=
  checkOddWits_sound 17105 [3, 3, 13, 31, 5, 23, 19, 23, 11, 7, 3, 5, 3, 5, 7, 3, 23, 5, 19, 11, 7, 3, 3, 11, 7, 3, 5, 19, 5, 11, 7, 3, 13, 19, 5, 11, 7, 3, 5, 3, 11, 7, 3, 47, 17, 13, 89, 5, 19, 23] (by omega) rfl
private lemma chunk172 : Q 17205 17305 :=
  checkOddWits_sound 17205 [11, 7, 3, 7, 3, 41, 5, 19, 29, 11, 7, 3, 11, 7, 3, 13, 13, 5, 5, 13, 11, 5, 3, 11, 5, 3, 5, 19, 61, 11, 7, 3, 5, 7, 3, 41, 29, 31, 29, 17, 13, 17, 5, 7, 3, 13, 13, 5, 5, 7] (by omega) rfl
private lemma chunk173 : Q 17305 17405 :=
  checkOddWits_sound 17305 [3, 17, 13, 29, 5, 19, 17, 11, 7, 3, 17, 13, 29, 5, 7, 3, 5, 43, 5, 7, 3, 53, 5, 19, 23, 11, 7, 3, 7, 3, 17, 5, 19, 5, 11, 7, 3, 5, 19, 41, 11, 7, 3, 37, 61, 17, 13, 43, 5, 13] (by omega) rfl
private lemma chunk174 : Q 17405 17505 :=
  checkOddWits_sound 17405 [31, 5, 23, 19, 17, 11, 7, 3, 5, 3, 47, 17, 13, 101, 5, 7, 3, 5, 31, 11, 7, 3, 41, 11, 7, 3, 5, 31, 17, 13, 19, 5, 11, 7, 3, 11, 7, 3, 19, 61, 11, 7, 3, 41, 37, 37, 29, 29, 67, 17] (by omega) rfl
private lemma chunk175 : Q 17505 17605 :=
  checkOddWits_sound 17505 [13, 13, 5, 5, 43, 23, 17, 13, 11, 5, 3, 5, 11, 7, 3, 11, 7, 3, 7, 3, 17, 5, 13, 5, 5, 7, 3, 11, 7, 3, 11, 7, 3, 7, 3, 3, 5, 13, 59, 5, 31, 47, 23, 19, 41, 11, 7, 3, 19, 61] (by omega) rfl
private lemma chunk176 : Q 17605 17705 :=
  checkOddWits_sound 17605 [11, 7, 3, 5, 31, 37, 17, 13, 37, 5, 7, 3, 23, 5, 13, 11, 5, 3, 29, 5, 37, 17, 13, 37, 5, 7, 3, 5, 5, 13, 23, 5, 43, 11, 7, 3, 47, 5, 19, 41, 11, 7, 3, 11, 7, 3, 7, 3, 5, 13] (by omega) rfl
private lemma chunk177 : Q 17705 17805 :=
  checkOddWits_sound 17705 [13, 5, 5, 109, 11, 7, 3, 11, 5, 3, 11, 7, 3, 29, 41, 37, 17, 13, 61, 5, 17, 13, 11, 5, 3, 11, 7, 3, 5, 5, 3, 3, 5, 31, 23, 19, 19, 11, 7, 3, 3, 17, 13, 11, 5, 3, 3, 5, 127, 11] (by omega) rfl
private lemma chunk178 : Q 17805 17905 :=
  checkOddWits_sound 17805 [7, 3, 53, 107, 103, 41, 37, 109, 29, 31, 79, 17, 13, 67, 5, 7, 3, 53, 47, 43, 41, 37, 31, 29, 23, 19, 17, 11, 7, 3, 17, 13, 59, 5, 7, 3, 5, 13, 41, 5, 31, 23, 19, 19, 11, 7, 3, 3, 7, 3] (by omega) rfl
private lemma chunk179 : Q 17905 18005 :=
  checkOddWits_sound 17905 [29, 17, 13, 17, 5, 7, 3, 13, 37, 5, 13, 43, 5, 7, 3, 29, 5, 19, 17, 11, 7, 3, 13, 31, 5, 13, 19, 5, 11, 7, 3, 17, 13, 41, 5, 13, 23, 5, 7, 3, 7, 3, 5, 11, 7, 3, 5, 13, 5, 5] (by omega) rfl
private lemma chunk180 : Q 18005 18105 :=
  checkOddWits_sound 18005 [3, 3, 19, 61, 11, 7, 3, 23, 19, 37, 11, 7, 3, 5, 7, 3, 23, 5, 79, 11, 7, 3, 11, 5, 3, 41, 17, 13, 29, 5, 7, 3, 13, 19, 5, 11, 7, 3, 29, 43, 17, 13, 13, 5, 5, 19, 23, 11, 7, 3] (by omega) rfl
private lemma chunk181 : Q 18105 18205 :=
  checkOddWits_sound 18105 [7, 3, 11, 7, 3, 11, 7, 3, 71, 5, 13, 23, 5, 7, 3, 7, 3, 29, 11, 7, 3, 5, 43, 5, 7, 3, 5, 23, 19, 17, 11, 7, 3, 11, 7, 3, 19, 31, 11, 7, 3, 59, 5, 7, 3, 43, 73, 53, 31, 61] (by omega) rfl
private lemma chunk182 : Q 18205 18305 :=
  checkOddWits_sound 18205 [23, 19, 61, 11, 7, 3, 17, 13, 31, 5, 7, 3, 11, 5, 3, 3, 5, 19, 11, 7, 3, 3, 29, 61, 17, 13, 13, 5, 5, 3, 11, 7, 3, 17, 5, 13, 5, 5, 37, 5, 13, 13, 5, 5, 13, 17, 5, 31, 5, 23] (by omega) rfl
private lemma chunk183 : Q 18305 18405 :=
  checkOddWits_sound 18305 [19, 23, 11, 7, 3, 7, 3, 5, 11, 7, 3, 17, 13, 29, 5, 7, 3, 5, 31, 5, 7, 3, 11, 7, 3, 3, 7, 3, 17, 13, 19, 5, 11, 7, 3, 11, 7, 3, 5, 13, 11, 5, 3, 5, 5, 3, 53, 11, 7, 3] (by omega) rfl
private lemma chunk184 : Q 18405 18505 :=
  checkOddWits_sound 18405 [11, 7, 3, 11, 7, 3, 13, 19, 5, 11, 7, 3, 13, 37, 5, 7, 3, 23, 5, 13, 11, 5, 3, 11, 7, 3, 5, 5, 7, 3, 13, 13, 5, 5, 67, 23, 19, 61, 11, 7, 3, 5, 19, 31, 11, 7, 3, 5, 11, 7] (by omega) rfl
private lemma chunk185 : Q 18505 18605 :=
  checkOddWits_sound 18505 [3, 5, 3, 17, 13, 19, 5, 11, 7, 3, 7, 3, 3, 61, 31, 17, 13, 19, 5, 11, 7, 3, 19, 37, 11, 7, 3, 5, 17, 13, 29, 5, 43, 17, 13, 31, 5, 13, 19, 5, 11, 7, 3, 7, 3, 11, 5, 3, 41, 11] (by omega) rfl
private lemma chunk186 : Q 18605 18705 :=
  checkOddWits_sound 18605 [7, 3, 5, 31, 17, 13, 19, 5, 11, 7, 3, 19, 19, 11, 7, 3, 3, 29, 31, 23, 17, 13, 11, 5, 3, 3, 7, 3, 17, 11, 7, 3, 19, 19, 11, 7, 3, 3, 7, 3, 53, 5, 19, 41, 11, 7, 3, 11, 7, 3] (by omega) rfl
private lemma chunk187 : Q 18705 18805 :=
  checkOddWits_sound 18705 [13, 79, 5, 19, 37, 11, 7, 3, 5, 17, 13, 29, 5, 31, 17, 13, 19, 5, 7, 3, 3, 7, 3, 5, 5, 7, 3, 11, 7, 3, 7, 3, 11, 5, 3, 11, 7, 3, 5, 5, 3, 5, 11, 7, 3, 17, 13, 59, 5, 13] (by omega) rfl
private lemma chunk188 : Q 18805 18905 :=
  checkOddWits_sound 18805 [23, 5, 31, 11, 7, 3, 23, 5, 7, 3, 7, 3, 5, 29, 181, 23, 17, 13, 11, 5, 3, 5, 19, 79, 11, 7, 3, 29, 59, 73, 17, 13, 43, 5, 37, 31, 29, 23, 19, 17, 11, 7, 3, 17, 13, 23, 5, 13, 11, 5] (by omega) rfl
private lemma chunk189 : Q 18905 19005 :=
  checkOddWits_sound 18905 [3, 17, 13, 31, 5, 17, 13, 23, 5, 7, 3, 7, 3, 17, 5, 19, 5, 11, 7, 3, 7, 3, 53, 5, 61, 41, 37, 73, 29, 31, 37, 17, 13, 97, 5, 7, 3, 5, 5, 31, 17, 13, 13, 5, 5, 3, 3, 13, 37, 5] (by omega) rfl
private lemma chunk190 : Q 19005 19105 :=
  checkOddWits_sound 19005 [29, 139, 29, 17, 13, 17, 5, 31, 5, 7, 3, 29, 11, 7, 3, 13, 79, 5, 31, 67, 23, 19, 79, 11, 7, 3, 5, 31, 31, 23, 19, 19, 11, 7, 3, 3, 13, 19, 5, 11, 7, 3, 5, 7, 3, 7, 3, 3, 17, 13] (by omega) rfl
private lemma chunk191 : Q 19105 19205 :=
  checkOddWits_sound 19105 [29, 5, 13, 17, 5, 7, 3, 23, 19, 41, 11, 7, 3, 11, 7, 3, 7, 3, 5, 13, 13, 5, 5, 19, 11, 7, 3, 3, 5, 3, 3, 17, 13, 29, 5, 43, 17, 13, 31, 5, 7, 3, 53, 11, 7, 3, 37, 61, 29, 41] (by omega) rfl
private lemma chunk192 : Q 19205 19305 :=
  checkOddWits_sound 19205 [37, 17, 13, 31, 5, 17, 13, 11, 5, 3, 3, 5, 3, 107, 101, 31, 83, 23, 19, 71, 11, 7, 3, 41, 37, 47, 29, 43, 47, 17, 13, 23, 5, 19, 11, 7, 3, 3, 5, 3, 23, 19, 31, 11, 7, 3, 17, 5, 7, 3] (by omega) rfl
private lemma chunk193 : Q 19305 19405 :=
  checkOddWits_sound 19305 [19, 37, 11, 7, 3, 23, 5, 13, 11, 5, 3, 17, 11, 7, 3, 7, 3, 29, 11, 7, 3, 5, 13, 5, 5, 3, 23, 5, 7, 3, 7, 3, 11, 5, 3, 17, 13, 103, 5, 17, 13, 17, 5, 79, 5, 13, 67, 5, 19, 61] (by omega) rfl
private lemma chunk194 : Q 19405 19505 :=
  checkOddWits_sound 19405 [11, 7, 3, 11, 7, 3, 5, 13, 19, 5, 11, 7, 3, 5, 7, 3, 17, 13, 41, 5, 13, 23, 5, 19, 11, 7, 3, 3, 11, 7, 3, 19, 103, 11, 7, 3, 5, 13, 31, 5, 7, 3, 41, 11, 7, 3, 29, 43, 17, 13] (by omega) rfl
private lemma chunk195 : Q 19505 19605 :=
  checkOddWits_sound 19505 [13, 5, 5, 19, 17, 11, 7, 3, 5, 43, 29, 43, 31, 17, 13, 19, 5, 11, 7, 3, 7, 3, 5, 5, 7, 3, 5, 43, 11, 7, 3, 5, 19, 19, 11, 7, 3, 3, 19, 43, 11, 7, 3, 17, 5, 19, 5, 11, 7, 3] (by omega) rfl
private lemma chunk196 : Q 19605 19705 :=
  checkOddWits_sound 19605 [7, 3, 11, 5, 3, 3, 5, 3, 59, 5, 43, 47, 43, 31, 47, 23, 19, 23, 11, 7, 3, 7, 3, 11, 7, 3, 3, 5, 19, 17, 11, 7, 3, 17, 13, 17, 5, 13, 5, 5, 3, 23, 5, 37, 11, 7, 3, 11, 7, 3] (by omega) rfl
private lemma chunk197 : Q 19705 19805 :=
  checkOddWits_sound 19705 [29, 5, 43, 17, 13, 13, 5, 5, 19, 5, 11, 7, 3, 37, 37, 29, 29, 31, 17, 13, 13, 5, 5, 7, 3, 11, 7, 3, 19, 37, 11, 7, 3, 89, 5, 13, 53, 5, 7, 3, 11, 7, 3, 37, 37, 17, 13, 61, 5, 13] (by omega) rfl
private lemma chunk198 : Q 19805 19905 :=
  checkOddWits_sound 19805 [13, 5, 5, 37, 5, 29, 37, 29, 17, 13, 17, 5, 13, 5, 5, 79, 5, 31, 37, 17, 13, 67, 5, 7, 3, 17, 5, 31, 5, 7, 3, 107, 11, 7, 3, 11, 7, 3, 7, 3, 29, 5, 13, 17, 5, 31, 5, 23, 19, 23] (by omega) rfl
private lemma chunk199 : Q 19905 20005 :=
  checkOddWits_sound 19905 [11, 7, 3, 5, 3, 11, 5, 3, 5, 11, 7, 3, 5, 7, 3, 7, 3, 5, 5, 43, 11, 7, 3, 107, 23, 19, 23, 11, 7, 3, 7, 3, 41, 11, 7, 3, 17, 13, 17, 5, 13, 5, 5, 7, 3, 19, 19, 11, 7, 3] (by omega) rfl
private lemma chunk200 : Q 20005 20105 :=
  checkOddWits_sound 20005 [3, 17, 13, 17, 5, 7, 3, 61, 109, 17, 13, 73, 5, 31, 61, 17, 13, 73, 5, 7, 3, 5, 13, 61, 5, 13, 13, 5, 5, 3, 23, 17, 13, 11, 5, 3, 23, 5, 7, 3, 7, 3, 11, 7, 3, 3, 19, 43, 11, 7] (by omega) rfl
private lemma chunk201 : Q 20105 20205 :=
  checkOddWits_sound 20105 [3, 17, 13, 19, 5, 7, 3, 3, 11, 7, 3, 23, 19, 89, 11, 7, 3, 5, 7, 3, 53, 67, 53, 41, 37, 41, 29, 43, 29, 17, 13, 17, 5, 19, 5, 7, 3, 3, 61, 61, 17, 13, 109, 5, 37, 37, 29, 29, 31, 17] (by omega) rfl
private lemma chunk202 : Q 20205 20305 :=
  checkOddWits_sound 20205 [13, 13, 5, 5, 3, 3, 37, 61, 17, 13, 37, 5, 13, 31, 5, 13, 13, 5, 5, 7, 3, 5, 31, 5, 13, 19, 5, 11, 7, 3, 13, 43, 5, 17, 13, 41, 5, 19, 29, 11, 7, 3, 5, 127, 5, 7, 3, 11, 7, 3] (by omega) rfl
private lemma chunk203 : Q 20305 20405 :=
  checkOddWits_sound 20305 [17, 13, 19, 5, 11, 7, 3, 59, 67, 47, 43, 43, 41, 31, 31, 23, 19, 19, 11, 7, 3, 3, 11, 7, 3, 29, 37, 41, 17, 13, 29, 5, 13, 17, 5, 13, 5, 5, 61, 5, 17, 13, 23, 5, 37, 11, 7, 3, 11, 7] (by omega) rfl
private lemma chunk204 : Q 20405 20505 :=
  checkOddWits_sound 20405 [3, 5, 5, 7, 3, 11, 7, 3, 5, 3, 3, 13, 103, 5, 13, 13, 5, 5, 67, 11, 7, 3, 5, 31, 43, 17, 13, 31, 5, 7, 3, 5, 11, 7, 3, 11, 7, 3, 11, 7, 3, 19, 61, 11, 7, 3, 17, 13, 37, 5] (by omega) rfl
private lemma chunk205 : Q 20505 20605 :=
  checkOddWits_sound 20505 [7, 3, 5, 17, 13, 17, 5, 13, 5, 5, 7, 3, 19, 19, 11, 7, 3, 3, 31, 31, 23, 19, 19, 11, 7, 3, 3, 13, 19, 5, 11, 7, 3, 7, 3, 11, 7, 3, 17, 11, 7, 3, 5, 7, 3, 11, 7, 3, 11, 7] (by omega) rfl
private lemma chunk206 : Q 20605 20705 :=
  checkOddWits_sound 20605 [3, 7, 3, 5, 5, 3, 23, 5, 109, 11, 7, 3, 5, 7, 3, 11, 7, 3, 17, 13, 43, 5, 43, 31, 83, 23, 19, 23, 11, 7, 3, 7, 3, 47, 5, 7, 3, 23, 19, 23, 11, 7, 3, 5, 3, 23, 5, 13, 11, 5] (by omega) rfl
private lemma chunk207 : Q 20705 20805 :=
  checkOddWits_sound 20705 [3, 29, 61, 31, 17, 13, 19, 5, 11, 7, 3, 13, 61, 5, 13, 37, 5, 13, 31, 5, 17, 13, 23, 5, 7, 3, 5, 3, 17, 13, 13, 5, 5, 7, 3, 29, 43, 53, 17, 13, 23, 5, 19, 11, 7, 3, 3, 5, 7, 3] (by omega) rfl
private lemma chunk208 : Q 20805 20905 :=
  checkOddWits_sound 20805 [7, 3, 3, 5, 43, 11, 7, 3, 5, 5, 19, 5, 11, 7, 3, 11, 7, 3, 5, 43, 29, 43, 31, 17, 13, 19, 5, 11, 7, 3, 7, 3, 23, 17, 13, 11, 5, 3, 47, 5, 7, 3, 23, 19, 23, 11, 7, 3, 7, 3] (by omega) rfl
private lemma chunk209 : Q 20905 21005 :=
  checkOddWits_sound 20905 [3, 29, 31, 29, 17, 13, 17, 5, 7, 3, 13, 43, 5, 17, 13, 17, 5, 19, 5, 7, 3, 3, 5, 67, 5, 17, 13, 23, 5, 31, 11, 7, 3, 5, 7, 3, 3, 11, 7, 3, 11, 7, 3, 17, 13, 23, 5, 19, 11, 7] (by omega) rfl
private lemma chunk210 : Q 21005 21105 :=
  checkOddWits_sound 21005 [3, 3, 5, 61, 17, 13, 37, 5, 19, 37, 11, 7, 3, 11, 5, 3, 83, 5, 7, 3, 11, 7, 3, 29, 73, 29, 17, 13, 17, 5, 67, 5, 19, 37, 11, 7, 3, 11, 7, 3, 11, 5, 3, 5, 7, 3, 3, 11, 7, 3] (by omega) rfl
private lemma chunk211 : Q 21105 21205 :=
  checkOddWits_sound 21105 [11, 7, 3, 5, 13, 53, 5, 19, 41, 11, 7, 3, 23, 19, 17, 11, 7, 3, 11, 7, 3, 5, 61, 5, 17, 13, 17, 5, 37, 5, 7, 3, 11, 7, 3, 23, 5, 79, 11, 7, 3, 5, 13, 61, 5, 7, 3, 5, 5, 3] (by omega) rfl
private lemma chunk212 : Q 21205 21305 :=
  checkOddWits_sound 21205 [23, 19, 19, 11, 7, 3, 3, 5, 19, 5, 7, 3, 3, 5, 7, 3, 13, 13, 5, 5, 19, 5, 11, 7, 3, 23, 19, 53, 11, 7, 3, 23, 19, 29, 11, 7, 3, 11, 7, 3, 7, 3, 11, 7, 3, 53, 17, 13, 41, 5] (by omega) rfl
private lemma chunk213 : Q 21305 21405 :=
  checkOddWits_sound 21305 [31, 29, 23, 19, 17, 11, 7, 3, 7, 3, 17, 13, 19, 5, 11, 7, 3, 5, 7, 3, 7, 3, 3, 7, 3, 17, 5, 19, 5, 11, 7, 3, 5, 31, 5, 17, 13, 29, 5, 7, 3, 13, 19, 5, 7, 3, 3, 23, 19, 23] (by omega) rfl
private lemma chunk214 : Q 21405 21505 :=
  checkOddWits_sound 21405 [11, 7, 3, 7, 3, 11, 5, 3, 11, 7, 3, 5, 5, 37, 71, 29, 79, 23, 17, 13, 11, 5, 3, 41, 17, 13, 23, 5, 7, 3, 7, 3, 5, 11, 7, 3, 7, 3, 5, 13, 19, 5, 11, 7, 3, 13, 19, 5, 11, 7] (by omega) rfl
private lemma chunk215 : Q 21505 21605 :=
  checkOddWits_sound 21505 [3, 5, 19, 29, 11, 7, 3, 11, 7, 3, 13, 13, 5, 5, 37, 23, 19, 73, 11, 7, 3, 23, 5, 31, 11, 7, 3, 41, 11, 7, 3, 17, 13, 17, 5, 73, 5, 19, 61, 11, 7, 3, 11, 7, 3, 11, 7, 3, 5, 17] (by omega) rfl
private lemma chunk216 : Q 21605 21705 :=
  checkOddWits_sound 21605 [13, 23, 5, 61, 11, 7, 3, 23, 19, 37, 11, 7, 3, 29, 5, 13, 17, 5, 31, 5, 23, 19, 23, 11, 7, 3, 5, 3, 89, 5, 61, 107, 53, 61, 53, 41, 37, 41, 29, 31, 29, 17, 13, 17, 5, 7, 3, 5, 79, 5] (by omega) rfl
private lemma chunk217 : Q 21705 21805 :=
  checkOddWits_sound 21705 [17, 13, 23, 5, 31, 11, 7, 3, 101, 5, 7, 3, 23, 19, 107, 11, 7, 3, 5, 13, 53, 5, 19, 41, 11, 7, 3, 23, 19, 17, 11, 7, 3, 31, 31, 23, 19, 19, 11, 7, 3, 3, 13, 31, 5, 7, 3, 11, 5, 3] (by omega) rfl
private lemma chunk218 : Q 21805 21905 :=
  checkOddWits_sound 21805 [3, 13, 31, 5, 7, 3, 17, 11, 7, 3, 11, 7, 3, 7, 3, 41, 17, 13, 29, 5, 31, 17, 13, 19, 5, 7, 3, 3, 31, 61, 23, 19, 43, 11, 7, 3, 5, 19, 19, 11, 7, 3, 3, 5, 3, 3, 7, 3, 89, 47] (by omega) rfl
private lemma chunk219 : Q 21905 22005 :=
  checkOddWits_sound 21905 [43, 53, 71, 31, 41, 23, 19, 29, 11, 7, 3, 13, 31, 5, 23, 19, 17, 11, 7, 3, 23, 19, 53, 11, 7, 3, 19, 43, 11, 7, 3, 17, 5, 19, 5, 11, 7, 3, 7, 3, 3, 13, 13, 5, 5, 7, 3, 19, 19, 11] (by omega) rfl
private lemma chunk220 : Q 22005 22105 :=
  checkOddWits_sound 22005 [7, 3, 3, 5, 3, 11, 7, 3, 11, 7, 3, 5, 13, 61, 5, 17, 13, 11, 5, 3, 11, 7, 3, 17, 5, 13, 5, 5, 7, 3, 29, 37, 41, 17, 13, 29, 5, 13, 17, 5, 19, 5, 11, 7, 3, 11, 7, 3, 5, 43] (by omega) rfl
private lemma chunk221 : Q 22105 22205 :=
  checkOddWits_sound 22105 [11, 7, 3, 41, 23, 19, 23, 11, 7, 3, 7, 3, 5, 5, 3, 3, 5, 3, 11, 7, 3, 89, 53, 79, 83, 41, 37, 53, 29, 31, 41, 17, 13, 29, 5, 7, 3, 13, 19, 5, 11, 7, 3, 7, 3, 59, 23, 19, 47, 11] (by omega) rfl
private lemma chunk222 : Q 22205 22305 :=
  checkOddWits_sound 22205 [7, 3, 31, 31, 23, 19, 19, 11, 7, 3, 3, 29, 43, 29, 17, 13, 17, 5, 19, 5, 7, 3, 3, 5, 13, 23, 5, 13, 11, 5, 3, 3, 5, 7, 3, 13, 67, 5, 17, 13, 17, 5, 43, 5, 31, 31, 23, 19, 19, 11] (by omega) rfl
private lemma chunk223 : Q 22305 22405 :=
  checkOddWits_sound 22305 [7, 3, 3, 11, 7, 3, 7, 3, 5, 5, 7, 3, 29, 37, 17, 13, 13, 5, 5, 13, 11, 5, 3, 71, 5, 19, 59, 11, 7, 3, 11, 7, 3, 11, 7, 3, 17, 13, 11, 5, 3, 3, 11, 7, 3, 7, 3, 11, 7, 3] (by omega) rfl
private lemma chunk224 : Q 22405 22505 :=
  checkOddWits_sound 22405 [29, 5, 61, 17, 13, 13, 5, 5, 37, 5, 17, 13, 29, 5, 13, 17, 5, 31, 5, 7, 3, 23, 11, 7, 3, 7, 3, 41, 5, 13, 23, 5, 139, 11, 7, 3, 5, 5, 157, 5, 13, 13, 5, 5, 67, 17, 13, 79, 5, 7] (by omega) rfl
private lemma chunk225 : Q 22505 22605 :=
  checkOddWits_sound 22505 [3, 47, 43, 31, 101, 23, 19, 23, 11, 7, 3, 7, 3, 59, 11, 7, 3, 5, 37, 41, 29, 37, 23, 17, 13, 11, 5, 3, 5, 5, 7, 3, 23, 19, 101, 11, 7, 3, 17, 13, 11, 5, 3, 107, 5, 7, 3, 61, 31, 41] (by omega) rfl
private lemma chunk226 : Q 22605 22705 :=
  checkOddWits_sound 22605 [23, 19, 29, 11, 7, 3, 13, 43, 5, 13, 13, 5, 5, 19, 23, 11, 7, 3, 7, 3, 3, 13, 19, 5, 11, 7, 3, 11, 7, 3, 7, 3, 3, 19, 31, 11, 7, 3, 41, 11, 7, 3, 11, 7, 3, 13, 19, 5, 11, 7] (by omega) rfl
private lemma chunk227 : Q 22705 22805 :=
  checkOddWits_sound 22705 [3, 13, 73, 5, 7, 3, 5, 43, 61, 107, 31, 37, 23, 19, 31, 11, 7, 3, 41, 5, 7, 3, 5, 31, 17, 13, 19, 5, 11, 7, 3, 7, 3, 11, 7, 3, 3, 11, 7, 3, 17, 13, 11, 5, 3, 23, 5, 43, 11, 7] (by omega) rfl
private lemma chunk228 : Q 22805 22905 :=
  checkOddWits_sound 22805 [3, 17, 13, 19, 5, 11, 7, 3, 17, 13, 17, 5, 19, 5, 7, 3, 3, 13, 97, 5, 7, 3, 53, 5, 31, 41, 23, 19, 29, 11, 7, 3, 13, 37, 5, 7, 3, 5, 5, 13, 47, 5, 43, 41, 31, 31, 23, 19, 19, 11] (by omega) rfl
private lemma chunk229 : Q 22905 23005 :=
  checkOddWits_sound 22905 [7, 3, 3, 5, 7, 3, 7, 3, 11, 7, 3, 89, 5, 7, 3, 17, 13, 71, 5, 7, 3, 59, 61, 41, 37, 43, 29, 31, 31, 17, 13, 19, 5, 7, 3, 3, 5, 13, 17, 5, 19, 5, 11, 7, 3, 31, 67, 23, 19, 43] (by omega) rfl
private lemma chunk230 : Q 23005 23105 :=
  checkOddWits_sound 23005 [11, 7, 3, 5, 23, 19, 17, 11, 7, 3, 11, 7, 3, 11, 7, 3, 17, 13, 11, 5, 3, 5, 5, 31, 41, 23, 19, 23, 11, 7, 3, 7, 3, 5, 7, 3, 17, 13, 19, 5, 11, 7, 3, 5, 13, 29, 5, 31, 17, 13] (by omega) rfl
private lemma chunk231 : Q 23105 23205 :=
  checkOddWits_sound 23105 [19, 5, 11, 7, 3, 7, 3, 23, 19, 61, 11, 7, 3, 11, 5, 3, 5, 23, 19, 23, 11, 7, 3, 5, 3, 17, 13, 19, 5, 11, 7, 3, 11, 7, 3, 31, 97, 23, 19, 73, 11, 7, 3, 17, 13, 61, 5, 13, 37, 5] (by omega) rfl
private lemma chunk232 : Q 23205 23305 :=
  checkOddWits_sound 23205 [29, 37, 23, 17, 13, 11, 5, 3, 5, 5, 7, 3, 13, 37, 5, 7, 3, 11, 7, 3, 17, 5, 13, 5, 5, 13, 53, 5, 37, 23, 19, 67, 11, 7, 3, 17, 5, 31, 5, 7, 3, 17, 11, 7, 3, 11, 7, 3, 17, 13] (by omega) rfl
private lemma chunk233 : Q 23305 23405 :=
  checkOddWits_sound 23305 [23, 5, 31, 11, 7, 3, 5, 5, 7, 3, 13, 37, 5, 17, 13, 11, 5, 3, 5, 5, 13, 29, 5, 67, 17, 13, 13, 5, 5, 31, 17, 13, 13, 5, 5, 7, 3, 11, 7, 3, 37, 37, 29, 29, 31, 17, 13, 13, 5, 5] (by omega) rfl
private lemma chunk234 : Q 23405 23505 :=
  checkOddWits_sound 23405 [7, 3, 11, 7, 3, 23, 19, 23, 11, 7, 3, 7, 3, 5, 11, 7, 3, 11, 7, 3, 11, 7, 3, 17, 13, 23, 5, 79, 11, 7, 3, 23, 19, 109, 11, 7, 3, 59, 31, 31, 23, 19, 19, 11, 7, 3, 3, 19, 109, 11] (by omega) rfl
private lemma chunk235 : Q 23505 23605 :=
  checkOddWits_sound 23505 [7, 3, 23, 19, 31, 11, 7, 3, 17, 5, 7, 3, 29, 31, 53, 17, 13, 41, 5, 7, 3, 17, 13, 17, 5, 13, 5, 5, 7, 3, 7, 3, 5, 5, 3, 11, 7, 3, 59, 23, 19, 47, 11, 7, 3, 17, 13, 23, 5, 31] (by omega) rfl
private lemma chunk236 : Q 23605 23705 :=
  checkOddWits_sound 23605 [11, 7, 3, 29, 11, 7, 3, 13, 37, 5, 19, 43, 11, 7, 3, 17, 5, 19, 5, 7, 3, 3, 5, 7, 3, 7, 3, 71, 17, 13, 23, 5, 13, 11, 5, 3, 53, 5, 19, 23, 11, 7, 3, 5, 3, 17, 13, 19, 5, 11] (by omega) rfl
private lemma chunk237 : Q 23705 23805 :=
  checkOddWits_sound 23705 [7, 3, 13, 19, 5, 11, 7, 3, 17, 13, 41, 5, 43, 29, 31, 31, 17, 13, 19, 5, 7, 3, 3, 5, 7, 3, 7, 3, 5, 7, 3, 29, 5, 67, 17, 13, 37, 5, 7, 3, 11, 7, 3, 17, 5, 19, 5, 11, 7, 3] (by omega) rfl
private lemma chunk238 : Q 23805 23905 :=
  checkOddWits_sound 23805 [13, 43, 5, 7, 3, 23, 5, 19, 11, 7, 3, 3, 23, 19, 47, 11, 7, 3, 17, 13, 11, 5, 3, 11, 5, 3, 3, 19, 19, 11, 7, 3, 3, 37, 31, 29, 23, 19, 17, 11, 7, 3, 13, 37, 5, 7, 3, 11, 5, 3] (by omega) rfl
private lemma chunk239 : Q 23905 24005 :=
  checkOddWits_sound 23905 [47, 5, 19, 47, 11, 7, 3, 5, 61, 11, 7, 3, 11, 7, 3, 11, 7, 3, 29, 17, 13, 17, 5, 31, 5, 7, 3, 29, 11, 7, 3, 5, 13, 5, 5, 13, 23, 5, 7, 3, 7, 3, 3, 41, 31, 59, 23, 19, 47, 11] (by omega) rfl
private lemma chunk240 : Q 24005 24105 :=
  checkOddWits_sound 24005 [7, 3, 5, 7, 3, 19, 97, 11, 7, 3, 23, 19, 61, 11, 7, 3, 5, 13, 37, 5, 19, 37, 11, 7, 3, 11, 5, 3, 41, 5, 67, 23, 19, 37, 11, 7, 3, 5, 17, 13, 17, 5, 19, 5, 7, 3, 3, 23, 19, 41] (by omega) rfl
private lemma chunk241 : Q 24105 24205 :=
  checkOddWits_sound 24105 [11, 7, 3, 17, 13, 17, 5, 43, 5, 13, 31, 5, 13, 19, 5, 11, 7, 3, 17, 13, 23, 5, 13, 11, 5, 3, 23, 19, 19, 11, 7, 3, 3, 11, 7, 3, 17, 13, 47, 5, 13, 23, 5, 31, 11, 7, 3, 11, 5, 3] (by omega) rfl
private lemma chunk242 : Q 24205 24305 :=
  checkOddWits_sound 24205 [3, 23, 19, 41, 11, 7, 3, 11, 7, 3, 13, 19, 5, 11, 7, 3, 5, 3, 5, 5, 7, 3, 29, 31, 17, 13, 13, 5, 5, 7, 3, 5, 3, 29, 17, 13, 17, 5, 31, 5, 19, 19, 11, 7, 3, 3, 17, 13, 17, 5] (by omega) rfl
private lemma chunk243 : Q 24305 24405 :=
  checkOddWits_sound 24305 [13, 5, 5, 109, 23, 17, 13, 11, 5, 3, 11, 7, 3, 11, 7, 3, 3, 53, 79, 47, 41, 37, 53, 29, 61, 23, 17, 13, 11, 5, 3, 17, 13, 19, 5, 7, 3, 3, 5, 13, 11, 5, 3, 5, 13, 19, 5, 11, 7, 3] (by omega) rfl
private lemma chunk244 : Q 24405 24505 :=
  checkOddWits_sound 24405 [7, 3, 3, 37, 31, 17, 13, 19, 5, 11, 7, 3, 11, 7, 3, 13, 73, 5, 7, 3, 17, 13, 139, 5, 41, 37, 59, 29, 31, 47, 17, 13, 53, 5, 7, 3, 19, 31, 11, 7, 3, 17, 11, 7, 3, 13, 37, 5, 7, 3] (by omega) rfl
private lemma chunk245 : Q 24505 24605 :=
  checkOddWits_sound 24505 [23, 5, 13, 11, 5, 3, 3, 5, 61, 11, 7, 3, 11, 7, 3, 11, 7, 3, 41, 17, 13, 23, 5, 7, 3, 7, 3, 3, 17, 13, 41, 5, 19, 29, 11, 7, 3, 11, 7, 3, 7, 3, 23, 11, 7, 3, 5, 3, 5, 5] (by omega) rfl
private lemma chunk246 : Q 24605 24705 :=
  checkOddWits_sound 24605 [13, 47, 5, 31, 53, 23, 19, 23, 11, 7, 3, 7, 3, 17, 11, 7, 3, 19, 109, 11, 7, 3, 41, 5, 61, 23, 17, 13, 11, 5, 3, 5, 29, 67, 17, 13, 13, 5, 5, 3, 23, 17, 13, 11, 5, 3, 17, 11, 7, 3] (by omega) rfl
private lemma chunk247 : Q 24705 24805 :=
  checkOddWits_sound 24705 [7, 3, 11, 7, 3, 3, 17, 13, 17, 5, 13, 5, 5, 19, 11, 7, 3, 3, 17, 13, 41, 5, 31, 29, 17, 13, 17, 5, 7, 3, 7, 3, 11, 5, 3, 47, 5, 109, 41, 31, 43, 23, 19, 31, 11, 7, 3, 5, 11, 7] (by omega) rfl
private lemma chunk248 : Q 24805 24905 :=
  checkOddWits_sound 24805 [3, 13, 79, 5, 7, 3, 5, 29, 97, 17, 13, 13, 5, 5, 3, 11, 7, 3, 29, 11, 7, 3, 13, 37, 5, 17, 13, 23, 5, 13, 11, 5, 3, 5, 11, 7, 3, 29, 61, 17, 13, 13, 5, 5, 3, 11, 7, 3, 5, 5] (by omega) rfl
private lemma chunk249 : Q 24905 25005 :=
  checkOddWits_sound 24905 [13, 17, 5, 31, 5, 13, 19, 5, 11, 7, 3, 17, 13, 29, 5, 7, 3, 13, 37, 5, 29, 43, 23, 17, 13, 11, 5, 3, 5, 11, 7, 3, 5, 79, 11, 7, 3, 41, 29, 67, 23, 17, 13, 11, 5, 3, 5, 23, 19, 17] (by omega) rfl
private lemma chunk250 : Q 25005 25105 :=
  checkOddWits_sound 25005 [11, 7, 3, 11, 7, 3, 13, 13, 5, 5, 3, 23, 11, 7, 3, 7, 3, 23, 5, 7, 3, 7, 3, 17, 5, 13, 5, 5, 7, 3, 17, 13, 83, 5, 7, 3, 5, 19, 59, 11, 7, 3, 29, 79, 41, 17, 13, 23, 5, 67] (by omega) rfl
private lemma chunk251 : Q 25105 25205 :=
  checkOddWits_sound 25105 [11, 7, 3, 5, 5, 31, 29, 23, 19, 17, 11, 7, 3, 11, 7, 3, 13, 13, 5, 5, 31, 17, 13, 19, 5, 11, 7, 3, 7, 3, 3, 7, 3, 17, 13, 13, 5, 5, 61, 11, 7, 3, 5, 5, 31, 71, 17, 13, 59, 5] (by omega) rfl
private lemma chunk252 : Q 25205 25305 :=
  checkOddWits_sound 25205 [7, 3, 5, 19, 71, 11, 7, 3, 17, 13, 11, 5, 3, 41, 31, 43, 23, 19, 31, 11, 7, 3, 5, 11, 7, 3, 13, 31, 5, 13, 13, 5, 5, 7, 3, 31, 37, 23, 19, 61, 11, 7, 3, 5, 5, 3, 5, 29, 139, 41] (by omega) rfl
private lemma chunk253 : Q 25305 25405 :=
  checkOddWits_sound 25305 [17, 13, 29, 5, 97, 17, 13, 13, 5, 5, 73, 17, 13, 61, 5, 13, 67, 5, 41, 37, 17, 13, 43, 5, 17, 13, 53, 5, 19, 41, 11, 7, 3, 11, 7, 3, 13, 19, 5, 7, 3, 3, 11, 7, 3, 31, 73, 23, 19, 43] (by omega) rfl
private lemma chunk254 : Q 25405 25505 :=
  checkOddWits_sound 25405 [11, 7, 3, 11, 7, 3, 5, 11, 7, 3, 7, 3, 71, 5, 7, 3, 17, 13, 11, 5, 3, 29, 11, 7, 3, 13, 37, 5, 7, 3, 41, 17, 13, 29, 5, 7, 3, 11, 7, 3, 19, 19, 11, 7, 3, 3, 7, 3, 29, 37] (by omega) rfl
private lemma chunk255 : Q 25505 25605 :=
  checkOddWits_sound 25505 [37, 17, 13, 37, 5, 13, 13, 5, 5, 13, 11, 5, 3, 47, 5, 61, 59, 31, 157, 23, 19, 37, 11, 7, 3, 23, 17, 13, 11, 5, 3, 3, 13, 61, 5, 7, 3, 11, 7, 3, 23, 19, 19, 11, 7, 3, 3, 5, 37, 11] (by omega) rfl
private lemma chunk256 : Q 25605 25705 :=
  checkOddWits_sound 25605 [7, 3, 11, 7, 3, 11, 5, 3, 41, 11, 7, 3, 5, 67, 17, 13, 13, 5, 5, 43, 17, 13, 31, 5, 23, 19, 29, 11, 7, 3, 11, 7, 3, 5, 3, 11, 7, 3, 59, 17, 13, 47, 5, 31, 41, 17, 13, 23, 5, 7] (by omega) rfl
private lemma chunk257 : Q 25705 25805 :=
  checkOddWits_sound 25705 [3, 5, 3, 5, 5, 7, 3, 11, 7, 3, 11, 7, 3, 11, 7, 3, 5, 3, 5, 17, 13, 17, 5, 19, 5, 7, 3, 3, 17, 13, 47, 5, 13, 71, 5, 13, 23, 5, 19, 11, 7, 3, 3, 11, 7, 3, 5, 61, 5, 7] (by omega) rfl
private lemma chunk258 : Q 25805 25905 :=
  checkOddWits_sound 25805 [3, 17, 13, 37, 5, 7, 3, 41, 5, 13, 23, 5, 61, 11, 7, 3, 5, 5, 31, 5, 23, 19, 23, 11, 7, 3, 5, 3, 47, 23, 19, 53, 11, 7, 3, 17, 13, 11, 5, 3, 17, 13, 19, 5, 11, 7, 3, 5, 37, 11] (by omega) rfl
private lemma chunk259 : Q 25905 26005 :=
  checkOddWits_sound 25905 [7, 3, 11, 5, 3, 23, 5, 31, 11, 7, 3, 5, 11, 7, 3, 23, 19, 29, 11, 7, 3, 5, 31, 5, 7, 3, 59, 11, 7, 3, 11, 7, 3, 7, 3, 23, 17, 13, 11, 5, 3, 3, 13, 139, 5, 19, 73, 11, 7, 3] (by omega) rfl
private lemma chunk260 : Q 26005 26105 :=
  checkOddWits_sound 26005 [11, 7, 3, 5, 31, 37, 17, 13, 61, 5, 7, 3, 11, 5, 3, 11, 7, 3, 71, 17, 13, 53, 5, 19, 41, 11, 7, 3, 5, 37, 17, 13, 43, 5, 7, 3, 23, 5, 19, 11, 7, 3, 3, 7, 3, 11, 7, 3, 47, 17] (by omega) rfl
private lemma chunk261 : Q 26105 26205 :=
  checkOddWits_sound 26105 [13, 23, 5, 31, 11, 7, 3, 11, 7, 3, 3, 5, 31, 5, 23, 19, 17, 11, 7, 3, 11, 7, 3, 11, 7, 3, 7, 3, 41, 37, 31, 29, 23, 19, 17, 11, 7, 3, 7, 3, 17, 5, 13, 5, 5, 43, 59, 59, 31, 47] (by omega) rfl
private lemma chunk262 : Q 26205 26305 :=
  checkOddWits_sound 26205 [23, 19, 71, 11, 7, 3, 19, 19, 11, 7, 3, 3, 31, 67, 23, 19, 37, 11, 7, 3, 11, 7, 3, 41, 5, 7, 3, 11, 7, 3, 11, 7, 3, 11, 7, 3, 7, 3, 5, 5, 13, 5, 5, 109, 23, 19, 37, 11, 7, 3] (by omega) rfl
private lemma chunk263 : Q 26305 26405 :=
  checkOddWits_sound 26305 [17, 13, 13, 5, 5, 37, 5, 29, 31, 101, 17, 13, 53, 5, 7, 3, 17, 13, 29, 5, 7, 3, 11, 7, 3, 11, 7, 3, 5, 7, 3, 13, 19, 5, 11, 7, 3, 11, 7, 3, 13, 43, 5, 31, 31, 17, 13, 19, 5, 7] (by omega) rfl
private lemma chunk264 : Q 26405 26505 :=
  checkOddWits_sound 26405 [3, 3, 19, 37, 11, 7, 3, 23, 17, 13, 11, 5, 3, 17, 13, 13, 5, 5, 7, 3, 11, 7, 3, 17, 13, 41, 5, 19, 29, 11, 7, 3, 13, 31, 5, 7, 3, 5, 5, 7, 3, 7, 3, 17, 13, 13, 5, 5, 67, 11] (by omega) rfl
private lemma chunk265 : Q 26505 26605 :=
  checkOddWits_sound 26505 [7, 3, 29, 29, 43, 17, 13, 13, 5, 5, 19, 23, 11, 7, 3, 7, 3, 11, 5, 3, 3, 7, 3, 11, 7, 3, 3, 11, 7, 3, 17, 13, 11, 5, 3, 11, 7, 3, 11, 5, 3, 23, 11, 7, 3, 7, 3, 3, 29, 61] (by omega) rfl
private lemma chunk266 : Q 26605 26705 :=
  checkOddWits_sound 26605 [23, 17, 13, 11, 5, 3, 5, 29, 37, 23, 17, 13, 11, 5, 3, 11, 5, 3, 17, 13, 19, 5, 11, 7, 3, 13, 13, 5, 5, 127, 23, 19, 43, 11, 7, 3, 5, 19, 19, 11, 7, 3, 3, 19, 67, 11, 7, 3, 5, 5] (by omega) rfl
private lemma chunk267 : Q 26705 26805 :=
  checkOddWits_sound 26705 [31, 5, 19, 19, 11, 7, 3, 3, 11, 7, 3, 53, 139, 17, 13, 37, 5, 29, 67, 17, 13, 13, 5, 5, 43, 17, 13, 31, 5, 23, 19, 17, 11, 7, 3, 19, 37, 11, 7, 3, 23, 17, 13, 11, 5, 3, 3, 11, 7, 3] (by omega) rfl
private lemma chunk268 : Q 26805 26905 :=
  checkOddWits_sound 26805 [7, 3, 5, 7, 3, 3, 5, 19, 11, 7, 3, 3, 23, 19, 53, 11, 7, 3, 11, 7, 3, 5, 19, 17, 11, 7, 3, 13, 37, 5, 29, 43, 53, 17, 13, 23, 5, 19, 11, 7, 3, 3, 5, 31, 5, 23, 19, 59, 11, 7] (by omega) rfl
private lemma chunk269 : Q 26905 27005 :=
  checkOddWits_sound 26905 [3, 5, 13, 59, 5, 19, 23, 11, 7, 3, 7, 3, 3, 19, 31, 11, 7, 3, 5, 5, 7, 3, 19, 37, 11, 7, 3, 5, 5, 13, 29, 5, 13, 17, 5, 37, 5, 29, 31, 47, 17, 13, 23, 5, 7, 3, 7, 3, 11, 5] (by omega) rfl
private lemma chunk270 : Q 27005 27105 :=
  checkOddWits_sound 27005 [3, 23, 19, 37, 11, 7, 3, 11, 7, 3, 41, 5, 43, 29, 17, 13, 17, 5, 19, 5, 11, 7, 3, 19, 61, 11, 7, 3, 11, 7, 3, 5, 13, 109, 5, 13, 13, 5, 5, 103, 11, 7, 3, 11, 7, 3, 23, 19, 67, 11] (by omega) rfl
private lemma chunk271 : Q 27105 27205 :=
  checkOddWits_sound 27105 [7, 3, 59, 29, 43, 47, 17, 13, 89, 5, 19, 23, 11, 7, 3, 7, 3, 41, 5, 7, 3, 17, 13, 17, 5, 13, 5, 5, 79, 5, 17, 13, 23, 5, 31, 11, 7, 3, 5, 5, 7, 3, 23, 19, 17, 11, 7, 3, 7, 3] (by omega) rfl
private lemma chunk272 : Q 27205 27305 :=
  checkOddWits_sound 27205 [3, 5, 3, 47, 11, 7, 3, 5, 7, 3, 19, 43, 11, 7, 3, 23, 19, 19, 11, 7, 3, 3, 5, 19, 11, 7, 3, 3, 17, 13, 11, 5, 3, 5, 13, 13, 5, 5, 19, 11, 7, 3, 3, 19, 31, 11, 7, 3, 29, 11] (by omega) rfl
private lemma chunk273 : Q 27305 27405 :=
  checkOddWits_sound 27305 [7, 3, 5, 7, 3, 17, 13, 29, 5, 67, 17, 13, 109, 5, 7, 3, 5, 31, 31, 23, 19, 19, 11, 7, 3, 3, 7, 3, 5, 41, 37, 17, 13, 31, 5, 17, 13, 29, 5, 7, 3, 5, 73, 5, 13, 43, 5, 31, 31, 23] (by omega) rfl
private lemma chunk274 : Q 27405 27505 :=
  checkOddWits_sound 27405 [19, 19, 11, 7, 3, 3, 17, 13, 107, 5, 19, 23, 11, 7, 3, 7, 3, 3, 37, 31, 17, 13, 19, 5, 11, 7, 3, 23, 19, 23, 11, 7, 3, 7, 3, 23, 5, 43, 11, 7, 3, 5, 5, 19, 23, 11, 7, 3, 7, 3] (by omega) rfl
private lemma chunk275 : Q 27505 27605 :=
  checkOddWits_sound 27505 [11, 7, 3, 29, 23, 19, 17, 11, 7, 3, 7, 3, 3, 11, 7, 3, 5, 31, 89, 17, 13, 23, 5, 7, 3, 7, 3, 29, 5, 37, 17, 13, 79, 5, 17, 13, 17, 5, 67, 5, 31, 43, 23, 19, 31, 11, 7, 3, 5, 7] (by omega) rfl
private lemma chunk276 : Q 27605 27705 :=
  checkOddWits_sound 27605 [3, 3, 11, 7, 3, 13, 79, 5, 7, 3, 41, 5, 73, 29, 47, 43, 17, 13, 31, 5, 23, 19, 41, 11, 7, 3, 17, 13, 11, 5, 3, 3, 5, 31, 5, 23, 19, 23, 11, 7, 3, 7, 3, 17, 13, 67, 5, 13, 37, 5] (by omega) rfl
private lemma chunk277 : Q 27705 27805 :=
  checkOddWits_sound 27705 [29, 43, 23, 17, 13, 11, 5, 3, 59, 11, 7, 3, 11, 7, 3, 17, 13, 23, 5, 43, 11, 7, 3, 101, 5, 19, 89, 11, 7, 3, 11, 7, 3, 5, 43, 29, 67, 31, 17, 13, 19, 5, 11, 7, 3, 13, 37, 5, 7, 3] (by omega) rfl
private lemma chunk278 : Q 27805 27905 :=
  checkOddWits_sound 27805 [11, 5, 3, 11, 5, 3, 5, 23, 19, 17, 11, 7, 3, 5, 7, 3, 7, 3, 29, 5, 7, 3, 13, 19, 5, 7, 3, 3, 11, 7, 3, 29, 61, 71, 17, 13, 53, 5, 31, 41, 17, 13, 29, 5, 7, 3, 5, 19, 5, 7] (by omega) rfl
private lemma chunk279 : Q 27905 28005 :=
  checkOddWits_sound 27905 [3, 3, 5, 7, 3, 7, 3, 5, 7, 3, 47, 17, 13, 41, 5, 19, 23, 11, 7, 3, 7, 3, 3, 19, 43, 11, 7, 3, 5, 5, 3, 53, 11, 7, 3, 17, 13, 29, 5, 31, 17, 13, 19, 5, 11, 7, 3, 5, 7, 3] (by omega) rfl
private lemma chunk280 : Q 28005 28105 :=
  checkOddWits_sound 28005 [29, 67, 23, 17, 13, 11, 5, 3, 11, 7, 3, 47, 23, 19, 47, 11, 7, 3, 5, 7, 3, 5, 3, 11, 7, 3, 17, 5, 127, 5, 19, 37, 11, 7, 3, 17, 13, 13, 5, 5, 37, 5, 19, 67, 11, 7, 3, 11, 5, 3] (by omega) rfl
private lemma chunk281 : Q 28105 28205 :=
  checkOddWits_sound 28105 [29, 23, 19, 17, 11, 7, 3, 11, 7, 3, 13, 13, 5, 5, 3, 29, 37, 139, 17, 13, 43, 5, 13, 31, 5, 23, 19, 41, 11, 7, 3, 43, 31, 17, 13, 19, 5, 11, 7, 3, 7, 3, 5, 11, 7, 3, 7, 3, 29, 11] (by omega) rfl
private lemma chunk282 : Q 28205 28305 :=
  checkOddWits_sound 28205 [7, 3, 13, 31, 5, 7, 3, 5, 11, 7, 3, 13, 19, 5, 7, 3, 3, 11, 7, 3, 11, 7, 3, 7, 3, 17, 5, 13, 5, 5, 3, 137, 5, 139, 23, 19, 37, 11, 7, 3, 29, 17, 13, 17, 5, 7, 3, 13, 31, 5] (by omega) rfl
private lemma chunk283 : Q 28305 28405 :=
  checkOddWits_sound 28305 [19, 19, 11, 7, 3, 3, 29, 43, 17, 13, 13, 5, 5, 19, 5, 11, 7, 3, 5, 61, 11, 7, 3, 11, 5, 3, 17, 13, 61, 5, 7, 3, 29, 5, 37, 17, 13, 139, 5, 7, 3, 5, 5, 31, 23, 17, 13, 11, 5, 3] (by omega) rfl
private lemma chunk284 : Q 28405 28505 :=
  checkOddWits_sound 28405 [3, 7, 3, 5, 17, 13, 23, 5, 31, 11, 7, 3, 53, 11, 7, 3, 17, 13, 11, 5, 3, 3, 11, 7, 3, 11, 7, 3, 7, 3, 11, 7, 3, 41, 5, 7, 3, 5, 31, 17, 13, 19, 5, 7, 3, 3, 5, 43, 71, 31] (by omega) rfl
private lemma chunk285 : Q 28505 28605 :=
  checkOddWits_sound 28505 [31, 23, 19, 19, 11, 7, 3, 3, 5, 13, 23, 5, 19, 11, 7, 3, 3, 11, 7, 3, 7, 3, 41, 5, 13, 29, 5, 13, 17, 5, 13, 5, 5, 7, 3, 13, 19, 5, 11, 7, 3, 5, 13, 11, 5, 3, 29, 5, 19, 17] (by omega) rfl
private lemma chunk286 : Q 28605 28705 :=
  checkOddWits_sound 28605 [11, 7, 3, 19, 43, 11, 7, 3, 17, 5, 19, 5, 11, 7, 3, 13, 13, 5, 5, 43, 11, 7, 3, 29, 23, 19, 17, 11, 7, 3, 17, 13, 11, 5, 3, 17, 13, 31, 5, 7, 3, 23, 5, 7, 3, 7, 3, 29, 11, 7] (by omega) rfl
private lemma chunk287 : Q 28705 28805 :=
  checkOddWits_sound 28705 [3, 13, 109, 5, 31, 37, 23, 19, 61, 11, 7, 3, 29, 5, 37, 17, 13, 79, 5, 7, 3, 107, 5, 139, 23, 17, 13, 11, 5, 3, 29, 23, 19, 17, 11, 7, 3, 13, 31, 5, 17, 13, 23, 5, 7, 3, 7, 3, 47, 31] (by omega) rfl
private lemma chunk288 : Q 28805 28905 :=
  checkOddWits_sound 28805 [31, 23, 19, 19, 11, 7, 3, 3, 7, 3, 3, 13, 31, 5, 13, 19, 5, 11, 7, 3, 7, 3, 11, 7, 3, 3, 5, 13, 5, 5, 7, 3, 13, 31, 5, 23, 19, 23, 11, 7, 3, 7, 3, 5, 5, 3, 53, 5, 7, 3] (by omega) rfl
private lemma chunk289 : Q 28905 29005 :=
  checkOddWits_sound 28905 [19, 67, 11, 7, 3, 17, 5, 43, 5, 7, 3, 5, 23, 19, 107, 11, 7, 3, 17, 13, 11, 5, 3, 41, 11, 7, 3, 5, 109, 17, 13, 13, 5, 5, 31, 23, 19, 19, 11, 7, 3, 3, 13, 31, 5, 23, 19, 29, 11, 7] (by omega) rfl
private lemma chunk290 : Q 29005 29105 :=
  checkOddWits_sound 29005 [3, 13, 13, 5, 5, 13, 23, 5, 7, 3, 7, 3, 3, 5, 7, 3, 37, 31, 17, 13, 19, 5, 11, 7, 3, 19, 37, 11, 7, 3, 17, 13, 13, 5, 5, 3, 17, 11, 7, 3, 19, 19, 11, 7, 3, 3, 5, 13, 5, 5] (by omega) rfl
private lemma chunk291 : Q 29105 29205 :=
  checkOddWits_sound 29105 [7, 3, 11, 7, 3, 7, 3, 5, 29, 67, 59, 17, 13, 47, 5, 43, 47, 31, 31, 23, 19, 19, 11, 7, 3, 3, 7, 3, 41, 11, 7, 3, 29, 37, 17, 13, 13, 5, 5, 3, 23, 5, 13, 11, 5, 3, 17, 5, 37, 5] (by omega) rfl
private lemma chunk292 : Q 29205 29305 :=
  checkOddWits_sound 29205 [7, 3, 23, 5, 13, 11, 5, 3, 11, 5, 3, 23, 19, 19, 11, 7, 3, 3, 29, 127, 47, 17, 13, 41, 5, 103, 23, 19, 79, 11, 7, 3, 5, 7, 3, 17, 13, 43, 5, 7, 3, 5, 23, 19, 17, 11, 7, 3, 11, 7] (by omega) rfl
private lemma chunk293 : Q 29305 29405 :=
  checkOddWits_sound 29305 [3, 17, 13, 71, 5, 31, 23, 19, 19, 11, 7, 3, 3, 17, 13, 17, 5, 79, 5, 7, 3, 5, 13, 31, 5, 17, 13, 23, 5, 7, 3, 7, 3, 29, 11, 7, 3, 5, 127, 5, 17, 13, 11, 5, 3, 41, 37, 103, 29, 83] (by omega) rfl
private lemma chunk294 : Q 29405 29505 :=
  checkOddWits_sound 29405 [79, 17, 13, 67, 5, 59, 67, 59, 47, 43, 47, 43, 31, 47, 23, 19, 23, 11, 7, 3, 7, 3, 3, 5, 3, 3, 7, 3, 41, 11, 7, 3, 5, 37, 17, 13, 13, 5, 5, 13, 41, 5, 13, 29, 5, 7, 3, 11, 7, 3] (by omega) rfl
private lemma chunk295 : Q 29505 29605 :=
  checkOddWits_sound 29505 [11, 7, 3, 7, 3, 23, 17, 13, 11, 5, 3, 23, 5, 7, 3, 7, 3, 5, 11, 7, 3, 13, 43, 5, 7, 3, 5, 5, 19, 23, 11, 7, 3, 7, 3, 17, 5, 61, 5, 17, 13, 23, 5, 37, 11, 7, 3, 11, 5, 3] (by omega) rfl
private lemma chunk296 : Q 29605 29705 :=
  checkOddWits_sound 29605 [11, 5, 3, 11, 7, 3, 5, 5, 31, 17, 13, 19, 5, 11, 7, 3, 7, 3, 59, 47, 43, 47, 43, 31, 53, 23, 19, 23, 11, 7, 3, 7, 3, 17, 5, 7, 3, 11, 7, 3, 7, 3, 29, 5, 7, 3, 5, 19, 5, 11] (by omega) rfl
private lemma chunk297 : Q 29705 29805 :=
  checkOddWits_sound 29705 [7, 3, 23, 19, 17, 11, 7, 3, 5, 7, 3, 13, 13, 5, 5, 3, 23, 19, 31, 11, 7, 3, 11, 7, 3, 3, 43, 43, 17, 13, 31, 5, 19, 19, 11, 7, 3, 3, 5, 61, 11, 7, 3, 29, 31, 31, 17, 13, 19, 5] (by omega) rfl
private lemma chunk298 : Q 29805 29905 :=
  checkOddWits_sound 29805 [7, 3, 3, 5, 3, 29, 17, 13, 17, 5, 13, 5, 5, 7, 3, 23, 19, 29, 11, 7, 3, 5, 31, 5, 17, 13, 29, 5, 7, 3, 13, 13, 5, 5, 7, 3, 17, 13, 17, 5, 109, 5, 13, 97, 5, 7, 3, 11, 7, 3] (by omega) rfl
private lemma chunk299 : Q 29905 30005 :=
  checkOddWits_sound 29905 [23, 19, 61, 11, 7, 3, 29, 41, 37, 17, 13, 67, 5, 17, 13, 17, 5, 43, 5, 43, 31, 197, 23, 19, 23, 11, 7, 3, 7, 3, 41, 17, 13, 29, 5, 7, 3, 13, 19, 5, 11, 7, 3, 17, 13, 23, 5, 19, 11, 7] (by omega) rfl
private lemma chunk300 : Q 30005 30105 :=
  checkOddWits_sound 30005 [3, 3, 11, 7, 3, 7, 3, 3, 41, 31, 41, 23, 19, 29, 11, 7, 3, 5, 7, 3, 11, 7, 3, 5, 43, 17, 13, 31, 5, 7, 3, 5, 11, 7, 3, 11, 7, 3, 5, 3, 47, 43, 31, 41, 23, 19, 23, 11, 7, 3] (by omega) rfl
private lemma chunk301 : Q 30105 30205 :=
  checkOddWits_sound 30105 [7, 3, 5, 29, 31, 29, 17, 13, 17, 5, 7, 3, 13, 31, 5, 19, 19, 11, 7, 3, 3, 23, 19, 29, 11, 7, 3, 13, 31, 5, 7, 3, 5, 11, 7, 3, 19, 139, 11, 7, 3, 23, 5, 31, 11, 7, 3, 29, 11, 7] (by omega) rfl
private lemma chunk302 : Q 30205 30305 :=
  checkOddWits_sound 30205 [3, 13, 31, 5, 17, 13, 23, 5, 7, 3, 7, 3, 131, 31, 31, 23, 19, 19, 11, 7, 3, 3, 11, 7, 3, 11, 7, 3, 5, 13, 59, 5, 73, 47, 43, 61, 47, 31, 61, 23, 19, 37, 11, 7, 3, 11, 7, 3, 5, 5] (by omega) rfl
private lemma chunk303 : Q 30305 30405 :=
  checkOddWits_sound 30305 [7, 3, 5, 37, 5, 7, 3, 11, 5, 3, 11, 5, 3, 17, 13, 19, 5, 11, 7, 3, 13, 43, 5, 17, 13, 17, 5, 19, 5, 7, 3, 3, 19, 19, 11, 7, 3, 3, 11, 7, 3, 5, 43, 11, 7, 3, 17, 13, 19, 5] (by omega) rfl
private lemma chunk304 : Q 30405 30505 :=
  checkOddWits_sound 30405 [11, 7, 3, 37, 43, 29, 53, 31, 17, 13, 19, 5, 11, 7, 3, 17, 13, 11, 5, 3, 11, 5, 3, 11, 7, 3, 3, 5, 31, 11, 7, 3, 5, 11, 7, 3, 7, 3, 89, 41, 31, 53, 23, 19, 41, 11, 7, 3, 5, 37] (by omega) rfl
private lemma chunk305 : Q 30505 30605 :=
  checkOddWits_sound 30505 [17, 13, 13, 5, 5, 13, 17, 5, 79, 5, 7, 3, 41, 29, 103, 29, 17, 13, 17, 5, 31, 5, 23, 19, 23, 11, 7, 3, 7, 3, 11, 7, 3, 11, 5, 3, 107, 11, 7, 3, 41, 37, 53, 29, 37, 41, 17, 13, 29, 5] (by omega) rfl
private lemma chunk306 : Q 30605 30705 :=
  checkOddWits_sound 30605 [13, 17, 5, 31, 5, 23, 19, 23, 11, 7, 3, 7, 3, 29, 17, 13, 17, 5, 61, 5, 7, 3, 41, 29, 37, 23, 17, 13, 11, 5, 3, 5, 5, 37, 11, 7, 3, 5, 17, 13, 11, 5, 3, 59, 17, 13, 23, 5, 7, 3] (by omega) rfl
private lemma chunk307 : Q 30705 30805 :=
  checkOddWits_sound 30705 [7, 3, 23, 19, 37, 11, 7, 3, 29, 17, 13, 17, 5, 7, 3, 13, 13, 5, 5, 7, 3, 13, 13, 5, 5, 37, 5, 29, 31, 17, 13, 13, 5, 5, 7, 3, 5, 3, 41, 17, 13, 29, 5, 31, 17, 13, 19, 5, 7, 3] (by omega) rfl
private lemma chunk308 : Q 30805 30905 :=
  checkOddWits_sound 30805 [3, 13, 13, 5, 5, 7, 3, 5, 31, 5, 7, 3, 23, 5, 7, 3, 7, 3, 5, 17, 13, 23, 5, 79, 11, 7, 3, 5, 7, 3, 83, 17, 13, 71, 5, 7, 3, 23, 19, 47, 11, 7, 3, 31, 163, 23, 19, 73, 11, 7] (by omega) rfl
private lemma chunk309 : Q 30905 31005 :=
  checkOddWits_sound 30905 [3, 5, 19, 127, 11, 7, 3, 5, 19, 103, 11, 7, 3, 17, 5, 79, 5, 31, 67, 23, 19, 67, 11, 7, 3, 17, 13, 31, 5, 7, 3, 47, 11, 7, 3, 11, 7, 3, 5, 13, 11, 5, 3, 5, 5, 13, 17, 5, 37, 5] (by omega) rfl
private lemma chunk310 : Q 31005 31105 :=
  checkOddWits_sound 31005 [7, 3, 29, 17, 13, 17, 5, 19, 5, 7, 3, 3, 13, 19, 5, 11, 7, 3, 17, 13, 29, 5, 31, 17, 13, 19, 5, 11, 7, 3, 7, 3, 3, 29, 43, 41, 17, 13, 29, 5, 19, 17, 11, 7, 3, 11, 7, 3, 5, 7] (by omega) rfl
private lemma chunk311 : Q 31105 31205 :=
  checkOddWits_sound 31105 [3, 5, 79, 11, 7, 3, 89, 59, 31, 53, 23, 19, 41, 11, 7, 3, 23, 19, 17, 11, 7, 3, 5, 157, 5, 13, 13, 5, 5, 97, 17, 13, 13, 5, 5, 67, 29, 43, 61, 17, 13, 43, 5, 19, 31, 11, 7, 3, 71, 11] (by omega) rfl
private lemma chunk312 : Q 31205 31305 :=
  checkOddWits_sound 31205 [7, 3, 5, 37, 41, 29, 43, 29, 17, 13, 17, 5, 19, 5, 7, 3, 3, 5, 19, 11, 7, 3, 3, 5, 43, 23, 19, 31, 11, 7, 3, 5, 11, 7, 3, 13, 37, 5, 19, 31, 11, 7, 3, 71, 5, 7, 3, 5, 31, 11] (by omega) rfl
private lemma chunk313 : Q 31305 31405 :=
  checkOddWits_sound 31305 [7, 3, 41, 5, 7, 3, 5, 163, 11, 7, 3, 5, 29, 61, 17, 13, 13, 5, 5, 37, 11, 7, 3, 29, 17, 13, 17, 5, 31, 5, 13, 19, 5, 11, 7, 3, 7, 3, 11, 7, 3, 17, 13, 19, 5, 11, 7, 3, 17, 13] (by omega) rfl
private lemma chunk314 : Q 31405 31505 :=
  checkOddWits_sound 31405 [17, 5, 43, 5, 43, 31, 17, 13, 19, 5, 11, 7, 3, 7, 3, 3, 23, 19, 47, 11, 7, 3, 5, 19, 23, 11, 7, 3, 5, 3, 41, 5, 31, 29, 23, 19, 17, 11, 7, 3, 11, 7, 3, 5, 3, 41, 37, 31, 29, 23] (by omega) rfl
private lemma chunk315 : Q 31505 31605 :=
  checkOddWits_sound 31505 [19, 17, 11, 7, 3, 29, 79, 29, 17, 13, 17, 5, 73, 5, 7, 3, 5, 19, 31, 11, 7, 3, 5, 11, 7, 3, 13, 13, 5, 5, 19, 107, 11, 7, 3, 29, 43, 41, 17, 13, 29, 5, 19, 17, 11, 7, 3, 13, 79, 5] (by omega) rfl
private lemma chunk316 : Q 31605 31705 :=
  checkOddWits_sound 31605 [31, 67, 23, 19, 73, 11, 7, 3, 5, 31, 31, 23, 19, 19, 11, 7, 3, 3, 17, 13, 23, 5, 13, 11, 5, 3, 3, 13, 31, 5, 7, 3, 23, 5, 7, 3, 7, 3, 5, 11, 7, 3, 11, 7, 3, 7, 3, 11, 7, 3] (by omega) rfl
private lemma chunk317 : Q 31705 31805 :=
  checkOddWits_sound 31705 [11, 5, 3, 17, 13, 13, 5, 5, 31, 17, 13, 13, 5, 5, 7, 3, 13, 43, 5, 7, 3, 5, 23, 19, 53, 11, 7, 3, 5, 7, 3, 7, 3, 17, 13, 37, 5, 19, 37, 11, 7, 3, 11, 5, 3, 11, 5, 3, 5, 5] (by omega) rfl
private lemma chunk318 : Q 31805 31905 :=
  checkOddWits_sound 31805 [7, 3, 11, 7, 3, 17, 13, 11, 5, 3, 17, 5, 13, 5, 5, 19, 17, 11, 7, 3, 7, 3, 5, 7, 3, 17, 5, 19, 5, 11, 7, 3, 5, 19, 47, 11, 7, 3, 11, 7, 3, 7, 3, 11, 7, 3, 5, 5, 7, 3] (by omega) rfl
private lemma chunk319 : Q 31905 32005 :=
  checkOddWits_sound 31905 [13, 43, 5, 17, 13, 11, 5, 3, 11, 7, 3, 3, 5, 67, 41, 31, 103, 23, 19, 43, 11, 7, 3, 5, 7, 3, 83, 11, 7, 3, 19, 43, 11, 7, 3, 47, 23, 19, 71, 11, 7, 3, 19, 31, 11, 7, 3, 83, 5, 7] (by omega) rfl
private lemma chunk320 : Q 32005 32105 :=
  checkOddWits_sound 32005 [3, 5, 19, 11, 7, 3, 3, 29, 67, 17, 13, 13, 5, 5, 43, 11, 7, 3, 41, 5, 19, 29, 11, 7, 3, 13, 37, 5, 29, 31, 23, 17, 13, 11, 5, 3, 3, 13, 61, 5, 17, 13, 11, 5, 3, 41, 23, 19, 29, 11] (by omega) rfl
private lemma chunk321 : Q 32105 32205 :=
  checkOddWits_sound 32105 [7, 3, 5, 61, 5, 7, 3, 41, 29, 37, 29, 17, 13, 17, 5, 13, 5, 5, 19, 17, 11, 7, 3, 17, 13, 17, 5, 181, 5, 7, 3, 47, 43, 31, 53, 23, 19, 23, 11, 7, 3, 7, 3, 17, 13, 13, 5, 5, 31, 47] (by omega) rfl
private lemma chunk322 : Q 32205 32305 :=
  checkOddWits_sound 32205 [23, 19, 71, 11, 7, 3, 5, 13, 11, 5, 3, 29, 31, 37, 17, 13, 79, 5, 7, 3, 23, 5, 79, 11, 7, 3, 53, 59, 31, 41, 23, 19, 29, 11, 7, 3, 13, 19, 5, 11, 7, 3, 13, 19, 5, 11, 7, 3, 7, 3] (by omega) rfl
private lemma chunk323 : Q 32305 32405 :=
  checkOddWits_sound 32305 [3, 7, 3, 5, 7, 3, 29, 23, 19, 17, 11, 7, 3, 5, 13, 23, 5, 31, 11, 7, 3, 23, 11, 7, 3, 7, 3, 29, 41, 37, 17, 13, 43, 5, 17, 13, 29, 5, 19, 17, 11, 7, 3, 11, 7, 3, 17, 13, 47, 5] (by omega) rfl
private lemma chunk324 : Q 32405 32505 :=
  checkOddWits_sound 32405 [7, 3, 31, 31, 23, 19, 19, 11, 7, 3, 3, 17, 13, 17, 5, 7, 3, 13, 19, 5, 11, 7, 3, 17, 13, 11, 5, 3, 5, 11, 7, 3, 13, 61, 5, 19, 43, 11, 7, 3, 41, 23, 19, 29, 11, 7, 3, 5, 31, 5] (by omega) rfl
private lemma chunk325 : Q 32505 32605 :=
  checkOddWits_sound 32505 [17, 13, 11, 5, 3, 3, 19, 61, 11, 7, 3, 17, 5, 37, 5, 19, 37, 11, 7, 3, 11, 5, 3, 17, 5, 13, 5, 5, 7, 3, 11, 7, 3, 5, 37, 17, 13, 13, 5, 5, 3, 5, 5, 31, 17, 13, 19, 5, 11, 7] (by omega) rfl
private lemma chunk326 : Q 32605 32705 :=
  checkOddWits_sound 32605 [3, 43, 109, 17, 13, 37, 5, 19, 67, 11, 7, 3, 11, 5, 3, 17, 13, 31, 5, 7, 3, 29, 11, 7, 3, 13, 13, 5, 5, 31, 23, 19, 19, 11, 7, 3, 3, 13, 19, 5, 11, 7, 3, 11, 7, 3, 13, 139, 5, 7] (by omega) rfl
private lemma chunk327 : Q 32705 32805 :=
  checkOddWits_sound 32705 [3, 5, 5, 97, 11, 7, 3, 11, 5, 3, 29, 43, 61, 17, 13, 67, 5, 19, 37, 11, 7, 3, 23, 17, 13, 11, 5, 3, 17, 11, 7, 3, 5, 37, 5, 7, 3, 5, 17, 13, 11, 5, 3, 5, 13, 19, 5, 11, 7, 3] (by omega) rfl
private lemma chunk328 : Q 32805 32905 :=
  checkOddWits_sound 32805 [7, 3, 11, 7, 3, 3, 13, 13, 5, 5, 7, 3, 19, 37, 11, 7, 3, 23, 5, 13, 11, 5, 3, 5, 7, 3, 3, 11, 7, 3, 31, 43, 23, 19, 31, 11, 7, 3, 47, 11, 7, 3, 11, 7, 3, 19, 37, 11, 7, 3] (by omega) rfl
private lemma chunk329 : Q 32905 33005 :=
  checkOddWits_sound 32905 [17, 13, 13, 5, 5, 7, 3, 5, 79, 5, 17, 13, 23, 5, 61, 11, 7, 3, 17, 13, 31, 5, 23, 19, 23, 11, 7, 3, 5, 3, 53, 17, 13, 41, 5, 7, 3, 5, 19, 17, 11, 7, 3, 11, 7, 3, 43, 31, 101, 23] (by omega) rfl
private lemma chunk330 : Q 33005 33105 :=
  checkOddWits_sound 33005 [19, 23, 11, 7, 3, 7, 3, 3, 5, 37, 17, 13, 13, 5, 5, 13, 29, 5, 7, 3, 13, 13, 5, 5, 3, 59, 23, 19, 47, 11, 7, 3, 23, 19, 23, 11, 7, 3, 7, 3, 3, 5, 13, 89, 5, 31, 107, 23, 19, 131] (by omega) rfl
private lemma chunk331 : Q 33105 33205 :=
  checkOddWits_sound 33105 [11, 7, 3, 17, 13, 41, 5, 109, 29, 47, 43, 17, 13, 31, 5, 23, 19, 23, 11, 7, 3, 7, 3, 41, 31, 37, 23, 19, 37, 11, 7, 3, 5, 5, 13, 11, 5, 3, 11, 7, 3, 3, 5, 31, 17, 13, 19, 5, 11, 7] (by omega) rfl
private lemma chunk332 : Q 33205 33305 :=
  checkOddWits_sound 33205 [3, 17, 13, 41, 5, 19, 23, 11, 7, 3, 7, 3, 5, 5, 43, 29, 17, 13, 17, 5, 19, 5, 11, 7, 3, 13, 19, 5, 7, 3, 3, 7, 3, 11, 7, 3, 17, 11, 7, 3, 17, 13, 23, 5, 7, 3, 7, 3, 41, 11] (by omega) rfl
private lemma chunk333 : Q 33305 33405 :=
  checkOddWits_sound 33305 [7, 3, 11, 7, 3, 13, 19, 5, 11, 7, 3, 29, 43, 59, 17, 13, 23, 5, 19, 11, 7, 3, 3, 11, 7, 3, 7, 3, 11, 7, 3, 5, 11, 7, 3, 13, 37, 5, 29, 31, 71, 17, 13, 59, 5, 7, 3, 11, 7, 3] (by omega) rfl
private lemma chunk334 : Q 33405 33505 :=
  checkOddWits_sound 33405 [11, 7, 3, 19, 37, 11, 7, 3, 11, 5, 3, 23, 5, 61, 11, 7, 3, 5, 7, 3, 29, 29, 61, 17, 13, 13, 5, 5, 37, 5, 13, 13, 5, 5, 3, 23, 5, 19, 11, 7, 3, 3, 43, 61, 17, 13, 67, 5, 19, 37] (by omega) rfl
private lemma chunk335 : Q 33505 33605 :=
  checkOddWits_sound 33505 [11, 7, 3, 11, 7, 3, 23, 5, 7, 3, 7, 3, 3, 11, 7, 3, 5, 43, 47, 17, 13, 47, 5, 19, 23, 11, 7, 3, 7, 3, 11, 5, 3, 11, 7, 3, 3, 11, 7, 3, 11, 7, 3, 5, 3, 23, 17, 13, 11, 5] (by omega) rfl
private lemma chunk336 : Q 33605 33705 :=
  checkOddWits_sound 33605 [3, 3, 13, 67, 5, 17, 13, 23, 5, 43, 11, 7, 3, 11, 5, 3, 137, 11, 7, 3, 17, 13, 41, 5, 37, 29, 29, 31, 17, 13, 13, 5, 5, 7, 3, 19, 37, 11, 7, 3, 29, 17, 13, 17, 5, 19, 5, 11, 7, 3] (by omega) rfl
private lemma chunk337 : Q 33705 33805 :=
  checkOddWits_sound 33705 [11, 7, 3, 5, 3, 3, 13, 43, 5, 7, 3, 23, 19, 19, 11, 7, 3, 3, 7, 3, 3, 5, 13, 29, 5, 13, 17, 5, 37, 5, 7, 3, 29, 5, 13, 17, 5, 19, 5, 11, 7, 3, 11, 7, 3, 11, 7, 3, 5, 13] (by omega) rfl
private lemma chunk338 : Q 33805 33905 :=
  checkOddWits_sound 33805 [41, 5, 13, 29, 5, 79, 17, 13, 37, 5, 29, 79, 41, 17, 13, 29, 5, 31, 17, 13, 19, 5, 11, 7, 3, 13, 19, 5, 11, 7, 3, 7, 3, 17, 5, 7, 3, 5, 67, 11, 7, 3, 5, 7, 3, 11, 7, 3, 5, 13] (by omega) rfl
private lemma chunk339 : Q 33905 34005 :=
  checkOddWits_sound 33905 [19, 5, 11, 7, 3, 13, 19, 5, 11, 7, 3, 13, 43, 5, 17, 13, 17, 5, 19, 5, 11, 7, 3, 29, 37, 17, 13, 13, 5, 5, 3, 5, 5, 19, 11, 7, 3, 3, 5, 13, 17, 5, 109, 5, 7, 3, 29, 43, 97, 17] (by omega) rfl
private lemma chunk340 : Q 34005 34105 :=
  checkOddWits_sound 34005 [13, 73, 5, 19, 61, 11, 7, 3, 11, 7, 3, 5, 13, 37, 5, 17, 13, 83, 5, 13, 23, 5, 13, 11, 5, 3, 47, 23, 19, 83, 11, 7, 3, 5, 61, 11, 7, 3, 47, 5, 37, 53, 29, 31, 23, 17, 13, 11, 5, 3] (by omega) rfl
private lemma chunk341 : Q 34105 34205 :=
  checkOddWits_sound 34105 [3, 5, 43, 5, 13, 31, 5, 23, 19, 83, 11, 7, 3, 17, 13, 11, 5, 3, 29, 43, 61, 17, 13, 97, 5, 19, 37, 11, 7, 3, 41, 17, 13, 29, 5, 97, 17, 13, 37, 5, 19, 73, 11, 7, 3, 47, 5, 79, 41, 31] (by omega) rfl
private lemma chunk342 : Q 34205 34305 :=
  checkOddWits_sound 34205 [37, 23, 19, 61, 11, 7, 3, 5, 5, 3, 23, 19, 19, 11, 7, 3, 3, 5, 7, 3, 11, 7, 3, 5, 37, 11, 7, 3, 17, 5, 13, 5, 5, 97, 113, 17, 13, 23, 5, 31, 11, 7, 3, 29, 11, 7, 3, 13, 31, 5] (by omega) rfl
private lemma chunk343 : Q 34305 34405 :=
  checkOddWits_sound 34305 [23, 19, 41, 11, 7, 3, 5, 31, 17, 13, 19, 5, 11, 7, 3, 13, 13, 5, 5, 13, 23, 5, 13, 11, 5, 3, 23, 11, 7, 3, 7, 3, 5, 7, 3, 17, 13, 13, 5, 5, 7, 3, 13, 31, 5, 23, 19, 23, 11, 7] (by omega) rfl
private lemma chunk344 : Q 34405 34505 :=
  checkOddWits_sound 34405 [3, 5, 3, 41, 37, 61, 29, 41, 37, 17, 13, 37, 5, 17, 13, 11, 5, 3, 17, 5, 7, 3, 5, 7, 3, 7, 3, 29, 5, 37, 17, 13, 73, 5, 17, 13, 47, 5, 31, 53, 23, 19, 23, 11, 7, 3, 7, 3, 17, 5] (by omega) rfl
private lemma chunk345 : Q 34505 34605 :=
  checkOddWits_sound 34505 [19, 5, 11, 7, 3, 31, 109, 23, 19, 73, 11, 7, 3, 5, 7, 3, 53, 31, 37, 23, 19, 97, 11, 7, 3, 17, 5, 31, 5, 17, 13, 17, 5, 7, 3, 13, 37, 5, 29, 31, 23, 17, 13, 11, 5, 3, 3, 5, 19, 41] (by omega) rfl
private lemma chunk346 : Q 34605 34705 :=
  checkOddWits_sound 34605 [11, 7, 3, 11, 7, 3, 5, 19, 5, 11, 7, 3, 5, 79, 47, 43, 43, 59, 31, 31, 23, 19, 19, 11, 7, 3, 3, 19, 19, 11, 7, 3, 3, 29, 37, 29, 17, 13, 17, 5, 13, 5, 5, 7, 3, 11, 7, 3, 29, 61] (by omega) rfl
private lemma chunk347 : Q 34705 34805 :=
  checkOddWits_sound 34705 [17, 13, 13, 5, 5, 37, 5, 19, 31, 11, 7, 3, 5, 5, 7, 3, 7, 3, 11, 5, 3, 3, 41, 37, 191, 29, 43, 173, 17, 13, 131, 5, 19, 149, 11, 7, 3, 103, 31, 131, 23, 19, 83, 11, 7, 3, 29, 79, 59, 17] (by omega) rfl
private lemma chunk348 : Q 34805 34905 :=
  checkOddWits_sound 34805 [13, 47, 5, 31, 71, 23, 19, 23, 11, 7, 3, 7, 3, 29, 11, 7, 3, 13, 79, 5, 7, 3, 11, 7, 3, 29, 23, 19, 17, 11, 7, 3, 23, 19, 17, 11, 7, 3, 5, 13, 59, 5, 31, 47, 23, 19, 53, 11, 7, 3] (by omega) rfl
private lemma chunk349 : Q 34905 35001 :=
  checkOddWits_sound 34905 [11, 7, 3, 5, 3, 3, 13, 19, 5, 11, 7, 3, 19, 37, 11, 7, 3, 53, 17, 13, 41, 5, 13, 29, 5, 19, 17, 11, 7, 3, 11, 7, 3, 17, 13, 41, 5, 43, 29, 31, 31, 17, 13, 19, 5, 7, 3, 3] (by omega) rfl

theorem OMA.solution : OMA.R_oeis_a306995_R1.H1 := by
  intro p hp hp5 hp35000
  have hodd : p % 2 = 1 := by
    have := hp.eq_two_or_odd
    omega
  if hb1 : p < 17505 then
    if hb2 : p < 8805 then
      if hb3 : p < 4405 then
        if hb4 : p < 2205 then
          if hb5 : p < 1105 then
            if hb6 : p < 605 then
              if hb7 : p < 305 then
                if hb8 : p < 205 then
                  if hb9 : p < 105 then
                    exact chunk0 p hodd (by omega) (by omega)
                  else
                    exact chunk1 p hodd (by omega) (by omega)
                else
                  exact chunk2 p hodd (by omega) (by omega)
              else
                if hb10 : p < 505 then
                  if hb11 : p < 405 then
                    exact chunk3 p hodd (by omega) (by omega)
                  else
                    exact chunk4 p hodd (by omega) (by omega)
                else
                  exact chunk5 p hodd (by omega) (by omega)
            else
              if hb12 : p < 905 then
                if hb13 : p < 805 then
                  if hb14 : p < 705 then
                    exact chunk6 p hodd (by omega) (by omega)
                  else
                    exact chunk7 p hodd (by omega) (by omega)
                else
                  exact chunk8 p hodd (by omega) (by omega)
              else
                if hb15 : p < 1005 then
                  exact chunk9 p hodd (by omega) (by omega)
                else
                  exact chunk10 p hodd (by omega) (by omega)
          else
            if hb16 : p < 1705 then
              if hb17 : p < 1405 then
                if hb18 : p < 1305 then
                  if hb19 : p < 1205 then
                    exact chunk11 p hodd (by omega) (by omega)
                  else
                    exact chunk12 p hodd (by omega) (by omega)
                else
                  exact chunk13 p hodd (by omega) (by omega)
              else
                if hb20 : p < 1605 then
                  if hb21 : p < 1505 then
                    exact chunk14 p hodd (by omega) (by omega)
                  else
                    exact chunk15 p hodd (by omega) (by omega)
                else
                  exact chunk16 p hodd (by omega) (by omega)
            else
              if hb22 : p < 2005 then
                if hb23 : p < 1905 then
                  if hb24 : p < 1805 then
                    exact chunk17 p hodd (by omega) (by omega)
                  else
                    exact chunk18 p hodd (by omega) (by omega)
                else
                  exact chunk19 p hodd (by omega) (by omega)
              else
                if hb25 : p < 2105 then
                  exact chunk20 p hodd (by omega) (by omega)
                else
                  exact chunk21 p hodd (by omega) (by omega)
        else
          if hb26 : p < 3305 then
            if hb27 : p < 2805 then
              if hb28 : p < 2505 then
                if hb29 : p < 2405 then
                  if hb30 : p < 2305 then
                    exact chunk22 p hodd (by omega) (by omega)
                  else
                    exact chunk23 p hodd (by omega) (by omega)
                else
                  exact chunk24 p hodd (by omega) (by omega)
              else
                if hb31 : p < 2705 then
                  if hb32 : p < 2605 then
                    exact chunk25 p hodd (by omega) (by omega)
                  else
                    exact chunk26 p hodd (by omega) (by omega)
                else
                  exact chunk27 p hodd (by omega) (by omega)
            else
              if hb33 : p < 3105 then
                if hb34 : p < 3005 then
                  if hb35 : p < 2905 then
                    exact chunk28 p hodd (by omega) (by omega)
                  else
                    exact chunk29 p hodd (by omega) (by omega)
                else
                  exact chunk30 p hodd (by omega) (by omega)
              else
                if hb36 : p < 3205 then
                  exact chunk31 p hodd (by omega) (by omega)
                else
                  exact chunk32 p hodd (by omega) (by omega)
          else
            if hb37 : p < 3905 then
              if hb38 : p < 3605 then
                if hb39 : p < 3505 then
                  if hb40 : p < 3405 then
                    exact chunk33 p hodd (by omega) (by omega)
                  else
                    exact chunk34 p hodd (by omega) (by omega)
                else
                  exact chunk35 p hodd (by omega) (by omega)
              else
                if hb41 : p < 3805 then
                  if hb42 : p < 3705 then
                    exact chunk36 p hodd (by omega) (by omega)
                  else
                    exact chunk37 p hodd (by omega) (by omega)
                else
                  exact chunk38 p hodd (by omega) (by omega)
            else
              if hb43 : p < 4205 then
                if hb44 : p < 4105 then
                  if hb45 : p < 4005 then
                    exact chunk39 p hodd (by omega) (by omega)
                  else
                    exact chunk40 p hodd (by omega) (by omega)
                else
                  exact chunk41 p hodd (by omega) (by omega)
              else
                if hb46 : p < 4305 then
                  exact chunk42 p hodd (by omega) (by omega)
                else
                  exact chunk43 p hodd (by omega) (by omega)
      else
        if hb47 : p < 6605 then
          if hb48 : p < 5505 then
            if hb49 : p < 5005 then
              if hb50 : p < 4705 then
                if hb51 : p < 4605 then
                  if hb52 : p < 4505 then
                    exact chunk44 p hodd (by omega) (by omega)
                  else
                    exact chunk45 p hodd (by omega) (by omega)
                else
                  exact chunk46 p hodd (by omega) (by omega)
              else
                if hb53 : p < 4905 then
                  if hb54 : p < 4805 then
                    exact chunk47 p hodd (by omega) (by omega)
                  else
                    exact chunk48 p hodd (by omega) (by omega)
                else
                  exact chunk49 p hodd (by omega) (by omega)
            else
              if hb55 : p < 5305 then
                if hb56 : p < 5205 then
                  if hb57 : p < 5105 then
                    exact chunk50 p hodd (by omega) (by omega)
                  else
                    exact chunk51 p hodd (by omega) (by omega)
                else
                  exact chunk52 p hodd (by omega) (by omega)
              else
                if hb58 : p < 5405 then
                  exact chunk53 p hodd (by omega) (by omega)
                else
                  exact chunk54 p hodd (by omega) (by omega)
          else
            if hb59 : p < 6105 then
              if hb60 : p < 5805 then
                if hb61 : p < 5705 then
                  if hb62 : p < 5605 then
                    exact chunk55 p hodd (by omega) (by omega)
                  else
                    exact chunk56 p hodd (by omega) (by omega)
                else
                  exact chunk57 p hodd (by omega) (by omega)
              else
                if hb63 : p < 6005 then
                  if hb64 : p < 5905 then
                    exact chunk58 p hodd (by omega) (by omega)
                  else
                    exact chunk59 p hodd (by omega) (by omega)
                else
                  exact chunk60 p hodd (by omega) (by omega)
            else
              if hb65 : p < 6405 then
                if hb66 : p < 6305 then
                  if hb67 : p < 6205 then
                    exact chunk61 p hodd (by omega) (by omega)
                  else
                    exact chunk62 p hodd (by omega) (by omega)
                else
                  exact chunk63 p hodd (by omega) (by omega)
              else
                if hb68 : p < 6505 then
                  exact chunk64 p hodd (by omega) (by omega)
                else
                  exact chunk65 p hodd (by omega) (by omega)
        else
          if hb69 : p < 7705 then
            if hb70 : p < 7205 then
              if hb71 : p < 6905 then
                if hb72 : p < 6805 then
                  if hb73 : p < 6705 then
                    exact chunk66 p hodd (by omega) (by omega)
                  else
                    exact chunk67 p hodd (by omega) (by omega)
                else
                  exact chunk68 p hodd (by omega) (by omega)
              else
                if hb74 : p < 7105 then
                  if hb75 : p < 7005 then
                    exact chunk69 p hodd (by omega) (by omega)
                  else
                    exact chunk70 p hodd (by omega) (by omega)
                else
                  exact chunk71 p hodd (by omega) (by omega)
            else
              if hb76 : p < 7505 then
                if hb77 : p < 7405 then
                  if hb78 : p < 7305 then
                    exact chunk72 p hodd (by omega) (by omega)
                  else
                    exact chunk73 p hodd (by omega) (by omega)
                else
                  exact chunk74 p hodd (by omega) (by omega)
              else
                if hb79 : p < 7605 then
                  exact chunk75 p hodd (by omega) (by omega)
                else
                  exact chunk76 p hodd (by omega) (by omega)
          else
            if hb80 : p < 8305 then
              if hb81 : p < 8005 then
                if hb82 : p < 7905 then
                  if hb83 : p < 7805 then
                    exact chunk77 p hodd (by omega) (by omega)
                  else
                    exact chunk78 p hodd (by omega) (by omega)
                else
                  exact chunk79 p hodd (by omega) (by omega)
              else
                if hb84 : p < 8205 then
                  if hb85 : p < 8105 then
                    exact chunk80 p hodd (by omega) (by omega)
                  else
                    exact chunk81 p hodd (by omega) (by omega)
                else
                  exact chunk82 p hodd (by omega) (by omega)
            else
              if hb86 : p < 8605 then
                if hb87 : p < 8505 then
                  if hb88 : p < 8405 then
                    exact chunk83 p hodd (by omega) (by omega)
                  else
                    exact chunk84 p hodd (by omega) (by omega)
                else
                  exact chunk85 p hodd (by omega) (by omega)
              else
                if hb89 : p < 8705 then
                  exact chunk86 p hodd (by omega) (by omega)
                else
                  exact chunk87 p hodd (by omega) (by omega)
    else
      if hb90 : p < 13205 then
        if hb91 : p < 11005 then
          if hb92 : p < 9905 then
            if hb93 : p < 9405 then
              if hb94 : p < 9105 then
                if hb95 : p < 9005 then
                  if hb96 : p < 8905 then
                    exact chunk88 p hodd (by omega) (by omega)
                  else
                    exact chunk89 p hodd (by omega) (by omega)
                else
                  exact chunk90 p hodd (by omega) (by omega)
              else
                if hb97 : p < 9305 then
                  if hb98 : p < 9205 then
                    exact chunk91 p hodd (by omega) (by omega)
                  else
                    exact chunk92 p hodd (by omega) (by omega)
                else
                  exact chunk93 p hodd (by omega) (by omega)
            else
              if hb99 : p < 9705 then
                if hb100 : p < 9605 then
                  if hb101 : p < 9505 then
                    exact chunk94 p hodd (by omega) (by omega)
                  else
                    exact chunk95 p hodd (by omega) (by omega)
                else
                  exact chunk96 p hodd (by omega) (by omega)
              else
                if hb102 : p < 9805 then
                  exact chunk97 p hodd (by omega) (by omega)
                else
                  exact chunk98 p hodd (by omega) (by omega)
          else
            if hb103 : p < 10505 then
              if hb104 : p < 10205 then
                if hb105 : p < 10105 then
                  if hb106 : p < 10005 then
                    exact chunk99 p hodd (by omega) (by omega)
                  else
                    exact chunk100 p hodd (by omega) (by omega)
                else
                  exact chunk101 p hodd (by omega) (by omega)
              else
                if hb107 : p < 10405 then
                  if hb108 : p < 10305 then
                    exact chunk102 p hodd (by omega) (by omega)
                  else
                    exact chunk103 p hodd (by omega) (by omega)
                else
                  exact chunk104 p hodd (by omega) (by omega)
            else
              if hb109 : p < 10805 then
                if hb110 : p < 10705 then
                  if hb111 : p < 10605 then
                    exact chunk105 p hodd (by omega) (by omega)
                  else
                    exact chunk106 p hodd (by omega) (by omega)
                else
                  exact chunk107 p hodd (by omega) (by omega)
              else
                if hb112 : p < 10905 then
                  exact chunk108 p hodd (by omega) (by omega)
                else
                  exact chunk109 p hodd (by omega) (by omega)
        else
          if hb113 : p < 12105 then
            if hb114 : p < 11605 then
              if hb115 : p < 11305 then
                if hb116 : p < 11205 then
                  if hb117 : p < 11105 then
                    exact chunk110 p hodd (by omega) (by omega)
                  else
                    exact chunk111 p hodd (by omega) (by omega)
                else
                  exact chunk112 p hodd (by omega) (by omega)
              else
                if hb118 : p < 11505 then
                  if hb119 : p < 11405 then
                    exact chunk113 p hodd (by omega) (by omega)
                  else
                    exact chunk114 p hodd (by omega) (by omega)
                else
                  exact chunk115 p hodd (by omega) (by omega)
            else
              if hb120 : p < 11905 then
                if hb121 : p < 11805 then
                  if hb122 : p < 11705 then
                    exact chunk116 p hodd (by omega) (by omega)
                  else
                    exact chunk117 p hodd (by omega) (by omega)
                else
                  exact chunk118 p hodd (by omega) (by omega)
              else
                if hb123 : p < 12005 then
                  exact chunk119 p hodd (by omega) (by omega)
                else
                  exact chunk120 p hodd (by omega) (by omega)
          else
            if hb124 : p < 12705 then
              if hb125 : p < 12405 then
                if hb126 : p < 12305 then
                  if hb127 : p < 12205 then
                    exact chunk121 p hodd (by omega) (by omega)
                  else
                    exact chunk122 p hodd (by omega) (by omega)
                else
                  exact chunk123 p hodd (by omega) (by omega)
              else
                if hb128 : p < 12605 then
                  if hb129 : p < 12505 then
                    exact chunk124 p hodd (by omega) (by omega)
                  else
                    exact chunk125 p hodd (by omega) (by omega)
                else
                  exact chunk126 p hodd (by omega) (by omega)
            else
              if hb130 : p < 13005 then
                if hb131 : p < 12905 then
                  if hb132 : p < 12805 then
                    exact chunk127 p hodd (by omega) (by omega)
                  else
                    exact chunk128 p hodd (by omega) (by omega)
                else
                  exact chunk129 p hodd (by omega) (by omega)
              else
                if hb133 : p < 13105 then
                  exact chunk130 p hodd (by omega) (by omega)
                else
                  exact chunk131 p hodd (by omega) (by omega)
      else
        if hb134 : p < 15405 then
          if hb135 : p < 14305 then
            if hb136 : p < 13805 then
              if hb137 : p < 13505 then
                if hb138 : p < 13405 then
                  if hb139 : p < 13305 then
                    exact chunk132 p hodd (by omega) (by omega)
                  else
                    exact chunk133 p hodd (by omega) (by omega)
                else
                  exact chunk134 p hodd (by omega) (by omega)
              else
                if hb140 : p < 13705 then
                  if hb141 : p < 13605 then
                    exact chunk135 p hodd (by omega) (by omega)
                  else
                    exact chunk136 p hodd (by omega) (by omega)
                else
                  exact chunk137 p hodd (by omega) (by omega)
            else
              if hb142 : p < 14105 then
                if hb143 : p < 14005 then
                  if hb144 : p < 13905 then
                    exact chunk138 p hodd (by omega) (by omega)
                  else
                    exact chunk139 p hodd (by omega) (by omega)
                else
                  exact chunk140 p hodd (by omega) (by omega)
              else
                if hb145 : p < 14205 then
                  exact chunk141 p hodd (by omega) (by omega)
                else
                  exact chunk142 p hodd (by omega) (by omega)
          else
            if hb146 : p < 14905 then
              if hb147 : p < 14605 then
                if hb148 : p < 14505 then
                  if hb149 : p < 14405 then
                    exact chunk143 p hodd (by omega) (by omega)
                  else
                    exact chunk144 p hodd (by omega) (by omega)
                else
                  exact chunk145 p hodd (by omega) (by omega)
              else
                if hb150 : p < 14805 then
                  if hb151 : p < 14705 then
                    exact chunk146 p hodd (by omega) (by omega)
                  else
                    exact chunk147 p hodd (by omega) (by omega)
                else
                  exact chunk148 p hodd (by omega) (by omega)
            else
              if hb152 : p < 15205 then
                if hb153 : p < 15105 then
                  if hb154 : p < 15005 then
                    exact chunk149 p hodd (by omega) (by omega)
                  else
                    exact chunk150 p hodd (by omega) (by omega)
                else
                  exact chunk151 p hodd (by omega) (by omega)
              else
                if hb155 : p < 15305 then
                  exact chunk152 p hodd (by omega) (by omega)
                else
                  exact chunk153 p hodd (by omega) (by omega)
        else
          if hb156 : p < 16505 then
            if hb157 : p < 16005 then
              if hb158 : p < 15705 then
                if hb159 : p < 15605 then
                  if hb160 : p < 15505 then
                    exact chunk154 p hodd (by omega) (by omega)
                  else
                    exact chunk155 p hodd (by omega) (by omega)
                else
                  exact chunk156 p hodd (by omega) (by omega)
              else
                if hb161 : p < 15905 then
                  if hb162 : p < 15805 then
                    exact chunk157 p hodd (by omega) (by omega)
                  else
                    exact chunk158 p hodd (by omega) (by omega)
                else
                  exact chunk159 p hodd (by omega) (by omega)
            else
              if hb163 : p < 16305 then
                if hb164 : p < 16205 then
                  if hb165 : p < 16105 then
                    exact chunk160 p hodd (by omega) (by omega)
                  else
                    exact chunk161 p hodd (by omega) (by omega)
                else
                  exact chunk162 p hodd (by omega) (by omega)
              else
                if hb166 : p < 16405 then
                  exact chunk163 p hodd (by omega) (by omega)
                else
                  exact chunk164 p hodd (by omega) (by omega)
          else
            if hb167 : p < 17005 then
              if hb168 : p < 16805 then
                if hb169 : p < 16705 then
                  if hb170 : p < 16605 then
                    exact chunk165 p hodd (by omega) (by omega)
                  else
                    exact chunk166 p hodd (by omega) (by omega)
                else
                  exact chunk167 p hodd (by omega) (by omega)
              else
                if hb171 : p < 16905 then
                  exact chunk168 p hodd (by omega) (by omega)
                else
                  exact chunk169 p hodd (by omega) (by omega)
            else
              if hb172 : p < 17305 then
                if hb173 : p < 17205 then
                  if hb174 : p < 17105 then
                    exact chunk170 p hodd (by omega) (by omega)
                  else
                    exact chunk171 p hodd (by omega) (by omega)
                else
                  exact chunk172 p hodd (by omega) (by omega)
              else
                if hb175 : p < 17405 then
                  exact chunk173 p hodd (by omega) (by omega)
                else
                  exact chunk174 p hodd (by omega) (by omega)
  else
    if hb176 : p < 26305 then
      if hb177 : p < 21905 then
        if hb178 : p < 19705 then
          if hb179 : p < 18605 then
            if hb180 : p < 18105 then
              if hb181 : p < 17805 then
                if hb182 : p < 17705 then
                  if hb183 : p < 17605 then
                    exact chunk175 p hodd (by omega) (by omega)
                  else
                    exact chunk176 p hodd (by omega) (by omega)
                else
                  exact chunk177 p hodd (by omega) (by omega)
              else
                if hb184 : p < 18005 then
                  if hb185 : p < 17905 then
                    exact chunk178 p hodd (by omega) (by omega)
                  else
                    exact chunk179 p hodd (by omega) (by omega)
                else
                  exact chunk180 p hodd (by omega) (by omega)
            else
              if hb186 : p < 18405 then
                if hb187 : p < 18305 then
                  if hb188 : p < 18205 then
                    exact chunk181 p hodd (by omega) (by omega)
                  else
                    exact chunk182 p hodd (by omega) (by omega)
                else
                  exact chunk183 p hodd (by omega) (by omega)
              else
                if hb189 : p < 18505 then
                  exact chunk184 p hodd (by omega) (by omega)
                else
                  exact chunk185 p hodd (by omega) (by omega)
          else
            if hb190 : p < 19205 then
              if hb191 : p < 18905 then
                if hb192 : p < 18805 then
                  if hb193 : p < 18705 then
                    exact chunk186 p hodd (by omega) (by omega)
                  else
                    exact chunk187 p hodd (by omega) (by omega)
                else
                  exact chunk188 p hodd (by omega) (by omega)
              else
                if hb194 : p < 19105 then
                  if hb195 : p < 19005 then
                    exact chunk189 p hodd (by omega) (by omega)
                  else
                    exact chunk190 p hodd (by omega) (by omega)
                else
                  exact chunk191 p hodd (by omega) (by omega)
            else
              if hb196 : p < 19505 then
                if hb197 : p < 19405 then
                  if hb198 : p < 19305 then
                    exact chunk192 p hodd (by omega) (by omega)
                  else
                    exact chunk193 p hodd (by omega) (by omega)
                else
                  exact chunk194 p hodd (by omega) (by omega)
              else
                if hb199 : p < 19605 then
                  exact chunk195 p hodd (by omega) (by omega)
                else
                  exact chunk196 p hodd (by omega) (by omega)
        else
          if hb200 : p < 20805 then
            if hb201 : p < 20305 then
              if hb202 : p < 20005 then
                if hb203 : p < 19905 then
                  if hb204 : p < 19805 then
                    exact chunk197 p hodd (by omega) (by omega)
                  else
                    exact chunk198 p hodd (by omega) (by omega)
                else
                  exact chunk199 p hodd (by omega) (by omega)
              else
                if hb205 : p < 20205 then
                  if hb206 : p < 20105 then
                    exact chunk200 p hodd (by omega) (by omega)
                  else
                    exact chunk201 p hodd (by omega) (by omega)
                else
                  exact chunk202 p hodd (by omega) (by omega)
            else
              if hb207 : p < 20605 then
                if hb208 : p < 20505 then
                  if hb209 : p < 20405 then
                    exact chunk203 p hodd (by omega) (by omega)
                  else
                    exact chunk204 p hodd (by omega) (by omega)
                else
                  exact chunk205 p hodd (by omega) (by omega)
              else
                if hb210 : p < 20705 then
                  exact chunk206 p hodd (by omega) (by omega)
                else
                  exact chunk207 p hodd (by omega) (by omega)
          else
            if hb211 : p < 21405 then
              if hb212 : p < 21105 then
                if hb213 : p < 21005 then
                  if hb214 : p < 20905 then
                    exact chunk208 p hodd (by omega) (by omega)
                  else
                    exact chunk209 p hodd (by omega) (by omega)
                else
                  exact chunk210 p hodd (by omega) (by omega)
              else
                if hb215 : p < 21305 then
                  if hb216 : p < 21205 then
                    exact chunk211 p hodd (by omega) (by omega)
                  else
                    exact chunk212 p hodd (by omega) (by omega)
                else
                  exact chunk213 p hodd (by omega) (by omega)
            else
              if hb217 : p < 21705 then
                if hb218 : p < 21605 then
                  if hb219 : p < 21505 then
                    exact chunk214 p hodd (by omega) (by omega)
                  else
                    exact chunk215 p hodd (by omega) (by omega)
                else
                  exact chunk216 p hodd (by omega) (by omega)
              else
                if hb220 : p < 21805 then
                  exact chunk217 p hodd (by omega) (by omega)
                else
                  exact chunk218 p hodd (by omega) (by omega)
      else
        if hb221 : p < 24105 then
          if hb222 : p < 23005 then
            if hb223 : p < 22505 then
              if hb224 : p < 22205 then
                if hb225 : p < 22105 then
                  if hb226 : p < 22005 then
                    exact chunk219 p hodd (by omega) (by omega)
                  else
                    exact chunk220 p hodd (by omega) (by omega)
                else
                  exact chunk221 p hodd (by omega) (by omega)
              else
                if hb227 : p < 22405 then
                  if hb228 : p < 22305 then
                    exact chunk222 p hodd (by omega) (by omega)
                  else
                    exact chunk223 p hodd (by omega) (by omega)
                else
                  exact chunk224 p hodd (by omega) (by omega)
            else
              if hb229 : p < 22805 then
                if hb230 : p < 22705 then
                  if hb231 : p < 22605 then
                    exact chunk225 p hodd (by omega) (by omega)
                  else
                    exact chunk226 p hodd (by omega) (by omega)
                else
                  exact chunk227 p hodd (by omega) (by omega)
              else
                if hb232 : p < 22905 then
                  exact chunk228 p hodd (by omega) (by omega)
                else
                  exact chunk229 p hodd (by omega) (by omega)
          else
            if hb233 : p < 23605 then
              if hb234 : p < 23305 then
                if hb235 : p < 23205 then
                  if hb236 : p < 23105 then
                    exact chunk230 p hodd (by omega) (by omega)
                  else
                    exact chunk231 p hodd (by omega) (by omega)
                else
                  exact chunk232 p hodd (by omega) (by omega)
              else
                if hb237 : p < 23505 then
                  if hb238 : p < 23405 then
                    exact chunk233 p hodd (by omega) (by omega)
                  else
                    exact chunk234 p hodd (by omega) (by omega)
                else
                  exact chunk235 p hodd (by omega) (by omega)
            else
              if hb239 : p < 23905 then
                if hb240 : p < 23805 then
                  if hb241 : p < 23705 then
                    exact chunk236 p hodd (by omega) (by omega)
                  else
                    exact chunk237 p hodd (by omega) (by omega)
                else
                  exact chunk238 p hodd (by omega) (by omega)
              else
                if hb242 : p < 24005 then
                  exact chunk239 p hodd (by omega) (by omega)
                else
                  exact chunk240 p hodd (by omega) (by omega)
        else
          if hb243 : p < 25205 then
            if hb244 : p < 24705 then
              if hb245 : p < 24405 then
                if hb246 : p < 24305 then
                  if hb247 : p < 24205 then
                    exact chunk241 p hodd (by omega) (by omega)
                  else
                    exact chunk242 p hodd (by omega) (by omega)
                else
                  exact chunk243 p hodd (by omega) (by omega)
              else
                if hb248 : p < 24605 then
                  if hb249 : p < 24505 then
                    exact chunk244 p hodd (by omega) (by omega)
                  else
                    exact chunk245 p hodd (by omega) (by omega)
                else
                  exact chunk246 p hodd (by omega) (by omega)
            else
              if hb250 : p < 25005 then
                if hb251 : p < 24905 then
                  if hb252 : p < 24805 then
                    exact chunk247 p hodd (by omega) (by omega)
                  else
                    exact chunk248 p hodd (by omega) (by omega)
                else
                  exact chunk249 p hodd (by omega) (by omega)
              else
                if hb253 : p < 25105 then
                  exact chunk250 p hodd (by omega) (by omega)
                else
                  exact chunk251 p hodd (by omega) (by omega)
          else
            if hb254 : p < 25805 then
              if hb255 : p < 25505 then
                if hb256 : p < 25405 then
                  if hb257 : p < 25305 then
                    exact chunk252 p hodd (by omega) (by omega)
                  else
                    exact chunk253 p hodd (by omega) (by omega)
                else
                  exact chunk254 p hodd (by omega) (by omega)
              else
                if hb258 : p < 25705 then
                  if hb259 : p < 25605 then
                    exact chunk255 p hodd (by omega) (by omega)
                  else
                    exact chunk256 p hodd (by omega) (by omega)
                else
                  exact chunk257 p hodd (by omega) (by omega)
            else
              if hb260 : p < 26105 then
                if hb261 : p < 26005 then
                  if hb262 : p < 25905 then
                    exact chunk258 p hodd (by omega) (by omega)
                  else
                    exact chunk259 p hodd (by omega) (by omega)
                else
                  exact chunk260 p hodd (by omega) (by omega)
              else
                if hb263 : p < 26205 then
                  exact chunk261 p hodd (by omega) (by omega)
                else
                  exact chunk262 p hodd (by omega) (by omega)
    else
      if hb264 : p < 30705 then
        if hb265 : p < 28505 then
          if hb266 : p < 27405 then
            if hb267 : p < 26905 then
              if hb268 : p < 26605 then
                if hb269 : p < 26505 then
                  if hb270 : p < 26405 then
                    exact chunk263 p hodd (by omega) (by omega)
                  else
                    exact chunk264 p hodd (by omega) (by omega)
                else
                  exact chunk265 p hodd (by omega) (by omega)
              else
                if hb271 : p < 26805 then
                  if hb272 : p < 26705 then
                    exact chunk266 p hodd (by omega) (by omega)
                  else
                    exact chunk267 p hodd (by omega) (by omega)
                else
                  exact chunk268 p hodd (by omega) (by omega)
            else
              if hb273 : p < 27205 then
                if hb274 : p < 27105 then
                  if hb275 : p < 27005 then
                    exact chunk269 p hodd (by omega) (by omega)
                  else
                    exact chunk270 p hodd (by omega) (by omega)
                else
                  exact chunk271 p hodd (by omega) (by omega)
              else
                if hb276 : p < 27305 then
                  exact chunk272 p hodd (by omega) (by omega)
                else
                  exact chunk273 p hodd (by omega) (by omega)
          else
            if hb277 : p < 28005 then
              if hb278 : p < 27705 then
                if hb279 : p < 27605 then
                  if hb280 : p < 27505 then
                    exact chunk274 p hodd (by omega) (by omega)
                  else
                    exact chunk275 p hodd (by omega) (by omega)
                else
                  exact chunk276 p hodd (by omega) (by omega)
              else
                if hb281 : p < 27905 then
                  if hb282 : p < 27805 then
                    exact chunk277 p hodd (by omega) (by omega)
                  else
                    exact chunk278 p hodd (by omega) (by omega)
                else
                  exact chunk279 p hodd (by omega) (by omega)
            else
              if hb283 : p < 28305 then
                if hb284 : p < 28205 then
                  if hb285 : p < 28105 then
                    exact chunk280 p hodd (by omega) (by omega)
                  else
                    exact chunk281 p hodd (by omega) (by omega)
                else
                  exact chunk282 p hodd (by omega) (by omega)
              else
                if hb286 : p < 28405 then
                  exact chunk283 p hodd (by omega) (by omega)
                else
                  exact chunk284 p hodd (by omega) (by omega)
        else
          if hb287 : p < 29605 then
            if hb288 : p < 29105 then
              if hb289 : p < 28805 then
                if hb290 : p < 28705 then
                  if hb291 : p < 28605 then
                    exact chunk285 p hodd (by omega) (by omega)
                  else
                    exact chunk286 p hodd (by omega) (by omega)
                else
                  exact chunk287 p hodd (by omega) (by omega)
              else
                if hb292 : p < 29005 then
                  if hb293 : p < 28905 then
                    exact chunk288 p hodd (by omega) (by omega)
                  else
                    exact chunk289 p hodd (by omega) (by omega)
                else
                  exact chunk290 p hodd (by omega) (by omega)
            else
              if hb294 : p < 29405 then
                if hb295 : p < 29305 then
                  if hb296 : p < 29205 then
                    exact chunk291 p hodd (by omega) (by omega)
                  else
                    exact chunk292 p hodd (by omega) (by omega)
                else
                  exact chunk293 p hodd (by omega) (by omega)
              else
                if hb297 : p < 29505 then
                  exact chunk294 p hodd (by omega) (by omega)
                else
                  exact chunk295 p hodd (by omega) (by omega)
          else
            if hb298 : p < 30205 then
              if hb299 : p < 29905 then
                if hb300 : p < 29805 then
                  if hb301 : p < 29705 then
                    exact chunk296 p hodd (by omega) (by omega)
                  else
                    exact chunk297 p hodd (by omega) (by omega)
                else
                  exact chunk298 p hodd (by omega) (by omega)
              else
                if hb302 : p < 30105 then
                  if hb303 : p < 30005 then
                    exact chunk299 p hodd (by omega) (by omega)
                  else
                    exact chunk300 p hodd (by omega) (by omega)
                else
                  exact chunk301 p hodd (by omega) (by omega)
            else
              if hb304 : p < 30505 then
                if hb305 : p < 30405 then
                  if hb306 : p < 30305 then
                    exact chunk302 p hodd (by omega) (by omega)
                  else
                    exact chunk303 p hodd (by omega) (by omega)
                else
                  exact chunk304 p hodd (by omega) (by omega)
              else
                if hb307 : p < 30605 then
                  exact chunk305 p hodd (by omega) (by omega)
                else
                  exact chunk306 p hodd (by omega) (by omega)
      else
        if hb308 : p < 32905 then
          if hb309 : p < 31805 then
            if hb310 : p < 31305 then
              if hb311 : p < 31005 then
                if hb312 : p < 30905 then
                  if hb313 : p < 30805 then
                    exact chunk307 p hodd (by omega) (by omega)
                  else
                    exact chunk308 p hodd (by omega) (by omega)
                else
                  exact chunk309 p hodd (by omega) (by omega)
              else
                if hb314 : p < 31205 then
                  if hb315 : p < 31105 then
                    exact chunk310 p hodd (by omega) (by omega)
                  else
                    exact chunk311 p hodd (by omega) (by omega)
                else
                  exact chunk312 p hodd (by omega) (by omega)
            else
              if hb316 : p < 31605 then
                if hb317 : p < 31505 then
                  if hb318 : p < 31405 then
                    exact chunk313 p hodd (by omega) (by omega)
                  else
                    exact chunk314 p hodd (by omega) (by omega)
                else
                  exact chunk315 p hodd (by omega) (by omega)
              else
                if hb319 : p < 31705 then
                  exact chunk316 p hodd (by omega) (by omega)
                else
                  exact chunk317 p hodd (by omega) (by omega)
          else
            if hb320 : p < 32405 then
              if hb321 : p < 32105 then
                if hb322 : p < 32005 then
                  if hb323 : p < 31905 then
                    exact chunk318 p hodd (by omega) (by omega)
                  else
                    exact chunk319 p hodd (by omega) (by omega)
                else
                  exact chunk320 p hodd (by omega) (by omega)
              else
                if hb324 : p < 32305 then
                  if hb325 : p < 32205 then
                    exact chunk321 p hodd (by omega) (by omega)
                  else
                    exact chunk322 p hodd (by omega) (by omega)
                else
                  exact chunk323 p hodd (by omega) (by omega)
            else
              if hb326 : p < 32705 then
                if hb327 : p < 32605 then
                  if hb328 : p < 32505 then
                    exact chunk324 p hodd (by omega) (by omega)
                  else
                    exact chunk325 p hodd (by omega) (by omega)
                else
                  exact chunk326 p hodd (by omega) (by omega)
              else
                if hb329 : p < 32805 then
                  exact chunk327 p hodd (by omega) (by omega)
                else
                  exact chunk328 p hodd (by omega) (by omega)
        else
          if hb330 : p < 34005 then
            if hb331 : p < 33505 then
              if hb332 : p < 33205 then
                if hb333 : p < 33105 then
                  if hb334 : p < 33005 then
                    exact chunk329 p hodd (by omega) (by omega)
                  else
                    exact chunk330 p hodd (by omega) (by omega)
                else
                  exact chunk331 p hodd (by omega) (by omega)
              else
                if hb335 : p < 33405 then
                  if hb336 : p < 33305 then
                    exact chunk332 p hodd (by omega) (by omega)
                  else
                    exact chunk333 p hodd (by omega) (by omega)
                else
                  exact chunk334 p hodd (by omega) (by omega)
            else
              if hb337 : p < 33805 then
                if hb338 : p < 33705 then
                  if hb339 : p < 33605 then
                    exact chunk335 p hodd (by omega) (by omega)
                  else
                    exact chunk336 p hodd (by omega) (by omega)
                else
                  exact chunk337 p hodd (by omega) (by omega)
              else
                if hb340 : p < 33905 then
                  exact chunk338 p hodd (by omega) (by omega)
                else
                  exact chunk339 p hodd (by omega) (by omega)
          else
            if hb341 : p < 34505 then
              if hb342 : p < 34305 then
                if hb343 : p < 34205 then
                  if hb344 : p < 34105 then
                    exact chunk340 p hodd (by omega) (by omega)
                  else
                    exact chunk341 p hodd (by omega) (by omega)
                else
                  exact chunk342 p hodd (by omega) (by omega)
              else
                if hb345 : p < 34405 then
                  exact chunk343 p hodd (by omega) (by omega)
                else
                  exact chunk344 p hodd (by omega) (by omega)
            else
              if hb346 : p < 34805 then
                if hb347 : p < 34705 then
                  if hb348 : p < 34605 then
                    exact chunk345 p hodd (by omega) (by omega)
                  else
                    exact chunk346 p hodd (by omega) (by omega)
                else
                  exact chunk347 p hodd (by omega) (by omega)
              else
                if hb349 : p < 34905 then
                  exact chunk348 p hodd (by omega) (by omega)
                else
                  exact chunk349 p hodd (by omega) (by omega)
