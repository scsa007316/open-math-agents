import OMAReductions.R_oeis_a128913_R1
open Nat

-- Step oeis-a128913.R1.H1: hypothesis H1 of reduction oeis-a128913.R1
-- Finite range 1 <= n <= 3000, checked in the kernel by certified trial division, in 30 chunks.

namespace X

open OMA.S_oeis_a128913

def td (n : ℕ) : ℕ → ℕ → Bool
  | _, 0 => false
  | d, k + 1 => if n < d * d then true else if n % d = 0 then false else td n (d + 2) k

def isPr (n : ℕ) : Bool := decide (n = 2) || (decide (2 < n) && decide (n % 2 = 1) && td n 3 n)

lemma td_sound (n : ℕ) (hodd : n % 2 = 1) : ∀ k d, td n d k = true → 3 ≤ d → d % 2 = 1 →
    (∀ m, 2 ≤ m → m < d → ¬ m ∣ n) → 2 ≤ n → n.Prime := by
  intro k
  induction k with
  | zero => intro d h; simp [td] at h
  | succ k ih =>
    intro d h hd hdo hm hn
    unfold td at h
    split_ifs at h with h1 h2
    · rw [prime_def_minFac]
      refine ⟨hn, ?_⟩
      by_contra hne
      have hmf : 2 ≤ n.minFac := (minFac_prime (by omega)).two_le
      have hle : n.minFac * n.minFac ≤ n := by
        have := minFac_sq_le_self (by omega) (fun hp => hne (Nat.Prime.minFac_eq hp))
        simpa [sq] using this
      by_cases hlt : n.minFac < d
      · exact hm _ hmf hlt (minFac_dvd n)
      · have : d * d ≤ n.minFac * n.minFac := Nat.mul_le_mul (by omega) (by omega)
        omega
    · refine ih (d + 2) h (by omega) (by omega) (fun m hm2 hmd hdv => ?_) hn
      by_cases h3 : m < d
      · exact hm m hm2 h3 hdv
      · by_cases h4 : m = d
        · subst h4; exact h2 (mod_eq_zero_of_dvd hdv)
        · have h5 : 2 ∣ m := by omega
          have h6 := Nat.dvd_trans h5 hdv
          omega

lemma isPr_sound {n : ℕ} (h : isPr n = true) : n.Prime := by
  simp only [isPr, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
  rcases h with h | ⟨⟨h1, h2⟩, h3⟩
  · subst h; exact prime_two
  · refine td_sound n h2 n 3 h3 le_rfl (by norm_num) (fun m hm1 hm2 hdv => ?_) (by omega)
    have : m = 2 := by omega
    subst this; omega

lemma td_complete (n : ℕ) (hp : n.Prime) : ∀ k d, 3 ≤ d → d ≤ n → n < d + 2 * k →
    td n d k = true := by
  intro k
  induction k with
  | zero => intro d _ h1 h2; omega
  | succ k ih =>
    intro d hd h1 h2
    unfold td
    split_ifs with h3 h4
    · rfl
    · exfalso
      have hdv : d ∣ n := dvd_of_mod_eq_zero h4
      rcases (dvd_prime hp).1 hdv with h5 | h5
      · omega
      · subst h5; nlinarith
    · have : d + 2 ≤ n := by nlinarith
      exact ih (d + 2) (by omega) (by omega) (by omega)

lemma isPr_iff (n : ℕ) : isPr n = true ↔ n.Prime := by
  refine ⟨isPr_sound, fun hp => ?_⟩
  simp only [isPr, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq]
  rcases hp.eq_two_or_odd with h | h
  · exact Or.inl h
  · have := hp.two_le
    have h2 : n ≠ 2 := by omega
    exact Or.inr ⟨⟨by omega, h⟩, td_complete n hp n 3 le_rfl (by omega) (by omega)⟩

lemma pi_succ (n : ℕ) : primeCounting (n + 1) =
    primeCounting n + (bif isPr (n + 1) then 1 else 0) := by
  simp only [primeCounting, primeCounting', count_succ]
  cases h : isPr (n + 1)
  · have : ¬ (n + 1).Prime := fun hp => by rw [(isPr_iff _).2 hp] at h; cases h
    simp [this]
  · simp [(isPr_iff _).1 h]

def srch (hi : ℕ) : ℕ → ℕ → Bool
  | _, 0 => false
  | m, k + 1 => if hi ≤ m then false else if isPr m then true else srch hi (m + 1) k

lemma srch_sound (hi : ℕ) : ∀ k m, srch hi m k = true → ∃ p, p.Prime ∧ m ≤ p ∧ p < hi := by
  intro k
  induction k with
  | zero => intro m h; simp [srch] at h
  | succ k ih =>
    intro m h
    unfold srch at h
    split_ifs at h with h1 h2
    · exact ⟨m, (isPr_iff m).1 h2, le_rfl, by omega⟩
    · obtain ⟨p, hp, h3, h4⟩ := ih (m + 1) h
      exact ⟨p, hp, by omega, h4⟩

def run2 : ℕ → ℕ → ℕ → Option ℕ
  | 0, _, c => some c
  | k + 1, n, c =>
    if srch (2 * ((n + 1) * (c + bif isPr (n + 1) then 1 else 0))) (2 * (n * c) + 1)
      (2 * ((n + 1) * (c + bif isPr (n + 1) then 1 else 0))) = true
    then run2 k (n + 1) (c + bif isPr (n + 1) then 1 else 0) else none

lemma run2_ok : ∀ k n c', run2 k n (primeCounting n) = some c' →
    primeCounting (n + k) = c' ∧
    ∀ m, n ≤ m → m < n + k → ∃ p : ℕ, p.Prime ∧ 2 * a m < p ∧ p < 2 * a (m + 1) := by
  intro k
  induction k with
  | zero => intro n c' h; simp only [run2, Option.some.injEq] at h; exact ⟨h, fun m h1 h2 => by omega⟩
  | succ k ih =>
    intro n c' h
    simp only [run2, ← pi_succ] at h
    split_ifs at h with hs
    obtain ⟨h1, h2⟩ := ih (n + 1) c' h
    refine ⟨by rw [← h1]; ring_nf, fun m hm1 hm2 => ?_⟩
    rcases Nat.eq_or_lt_of_le hm1 with h3 | h3
    · subst h3
      obtain ⟨p, hp, h4, h5⟩ := srch_sound _ _ _ hs
      exact ⟨p, hp, by unfold a; omega, by unfold a; omega⟩
    · exact h2 m (by omega) (by omega)

lemma step {k n c c' : ℕ} (h : run2 k n c = some c') (e : primeCounting n = c) :
    primeCounting (n + k) = c' ∧ ∀ m, n ≤ m → m < n + k → ∃ p : ℕ, p.Prime ∧ 2 * a m < p ∧ p < 2 * a (m + 1) :=
  run2_ok k n c' (e ▸ h)

lemma chunk0 : run2 100 1 0 = some 26 := by decide +kernel

lemma chunk1 : run2 100 101 26 = some 46 := by decide +kernel

lemma chunk2 : run2 100 201 46 = some 62 := by decide +kernel

lemma chunk3 : run2 100 301 62 = some 79 := by decide +kernel

lemma chunk4 : run2 100 401 79 = some 95 := by decide +kernel

lemma chunk5 : run2 100 501 95 = some 110 := by decide +kernel

lemma chunk6 : run2 100 601 110 = some 126 := by decide +kernel

lemma chunk7 : run2 100 701 126 = some 139 := by decide +kernel

lemma chunk8 : run2 100 801 139 = some 154 := by decide +kernel

lemma chunk9 : run2 100 901 154 = some 168 := by decide +kernel

lemma chunk10 : run2 100 1001 168 = some 184 := by decide +kernel

lemma chunk11 : run2 100 1101 184 = some 197 := by decide +kernel

lemma chunk12 : run2 100 1201 197 = some 212 := by decide +kernel

lemma chunk13 : run2 100 1301 212 = some 222 := by decide +kernel

lemma chunk14 : run2 100 1401 222 = some 239 := by decide +kernel

lemma chunk15 : run2 100 1501 239 = some 252 := by decide +kernel

lemma chunk16 : run2 100 1601 252 = some 266 := by decide +kernel

lemma chunk17 : run2 100 1701 266 = some 279 := by decide +kernel

lemma chunk18 : run2 100 1801 279 = some 291 := by decide +kernel

lemma chunk19 : run2 100 1901 291 = some 303 := by decide +kernel

lemma chunk20 : run2 100 2001 303 = some 317 := by decide +kernel

lemma chunk21 : run2 100 2101 317 = some 327 := by decide +kernel

lemma chunk22 : run2 100 2201 327 = some 342 := by decide +kernel

lemma chunk23 : run2 100 2301 342 = some 357 := by decide +kernel

lemma chunk24 : run2 100 2401 357 = some 367 := by decide +kernel

lemma chunk25 : run2 100 2501 367 = some 378 := by decide +kernel

lemma chunk26 : run2 100 2601 378 = some 393 := by decide +kernel

lemma chunk27 : run2 100 2701 393 = some 408 := by decide +kernel

lemma chunk28 : run2 100 2801 408 = some 419 := by decide +kernel

lemma chunk29 : run2 100 2901 419 = some 431 := by decide +kernel

lemma finite_part : ∀ n, 1 ≤ n → n ≤ 3000 →
    ∃ p : ℕ, p.Prime ∧ 2 * a n < p ∧ p < 2 * a (n + 1) := by
  intro n h1 h2
  have s0 := step chunk0 (by decide)
  have s1 := step chunk1 s0.1
  have s2 := step chunk2 s1.1
  have s3 := step chunk3 s2.1
  have s4 := step chunk4 s3.1
  have s5 := step chunk5 s4.1
  have s6 := step chunk6 s5.1
  have s7 := step chunk7 s6.1
  have s8 := step chunk8 s7.1
  have s9 := step chunk9 s8.1
  have s10 := step chunk10 s9.1
  have s11 := step chunk11 s10.1
  have s12 := step chunk12 s11.1
  have s13 := step chunk13 s12.1
  have s14 := step chunk14 s13.1
  have s15 := step chunk15 s14.1
  have s16 := step chunk16 s15.1
  have s17 := step chunk17 s16.1
  have s18 := step chunk18 s17.1
  have s19 := step chunk19 s18.1
  have s20 := step chunk20 s19.1
  have s21 := step chunk21 s20.1
  have s22 := step chunk22 s21.1
  have s23 := step chunk23 s22.1
  have s24 := step chunk24 s23.1
  have s25 := step chunk25 s24.1
  have s26 := step chunk26 s25.1
  have s27 := step chunk27 s26.1
  have s28 := step chunk28 s27.1
  have s29 := step chunk29 s28.1
  obtain ⟨q, r, hr, rfl⟩ : ∃ q r, r < 100 ∧ n = 1 + 100 * q + r := ⟨(n - 1) / 100, (n - 1) % 100, by omega, by omega⟩
  have : q < 30 := by omega
  interval_cases q
  exacts [s0.2 _ (by omega) (by omega), s1.2 _ (by omega) (by omega), s2.2 _ (by omega) (by omega), s3.2 _ (by omega) (by omega), s4.2 _ (by omega) (by omega), s5.2 _ (by omega) (by omega), s6.2 _ (by omega) (by omega), s7.2 _ (by omega) (by omega), s8.2 _ (by omega) (by omega), s9.2 _ (by omega) (by omega), s10.2 _ (by omega) (by omega), s11.2 _ (by omega) (by omega), s12.2 _ (by omega) (by omega), s13.2 _ (by omega) (by omega), s14.2 _ (by omega) (by omega), s15.2 _ (by omega) (by omega), s16.2 _ (by omega) (by omega), s17.2 _ (by omega) (by omega), s18.2 _ (by omega) (by omega), s19.2 _ (by omega) (by omega), s20.2 _ (by omega) (by omega), s21.2 _ (by omega) (by omega), s22.2 _ (by omega) (by omega), s23.2 _ (by omega) (by omega), s24.2 _ (by omega) (by omega), s25.2 _ (by omega) (by omega), s26.2 _ (by omega) (by omega), s27.2 _ (by omega) (by omega), s28.2 _ (by omega) (by omega), s29.2 _ (by omega) (by omega)]

end X

theorem OMA.solution : OMA.R_oeis_a128913_R1.H1 := X.finite_part
