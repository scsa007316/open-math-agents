import OMAReductions.R_oeis_a024451_R1_H2_R1
open Nat
open Finset

-- Step oeis-a024451.R1.H2.R1.H1: hypothesis H1 of reduction oeis-a024451.R1.H2.R1
-- H1 := ∀ r : ℕ, r.Prime → 1000 < r → r ≤ 10000 → r ∣ a (Nat.count Nat.Prime r) → ¬ r ∣ a (Nat.count Nat.Prime r) / r
-- Certificate: write the sum of 1/p over the primes p < r as N / D with D the product of those primes.
-- A kernel run over k < 10001 builds (N, D) and checks that N mod r is nonzero for every prime r in (1000, 10000].
-- Since r is coprime to the reduced denominator, r never divides a (count r), so the hypothesis is vacuous.

namespace A024451BandOne

/-- Trial division from `d` on, with fuel: true when no `m ≥ d` with `m * m ≤ p` divides `p`. -/
def tr (p : ℕ) : ℕ → ℕ → Bool
  | 0, _ => true
  | f + 1, d => if p < d * d then true else if p % d = 0 then false else tr p f (d + 1)

theorem tr_iff (p : ℕ) : ∀ f d : ℕ,
    tr p f d = true ↔ ∀ m, d ≤ m → m < d + f → m * m ≤ p → ¬ m ∣ p := by
  intro f
  induction f with
  | zero =>
    intro d
    simp only [tr, true_iff]
    intro m h1 h2
    omega
  | succ f ih =>
    intro d
    simp only [tr]
    by_cases h : p < d * d
    · simp only [h, if_true, true_iff]
      intro m hm _ hmm
      have : d * d ≤ m * m := Nat.mul_le_mul hm hm
      omega
    · simp only [h, if_false]
      by_cases h2 : p % d = 0
      · simp only [h2, if_true]
        constructor
        · nofun
        · intro hall
          exact absurd (dvd_of_mod_eq_zero h2) (hall d le_rfl (by omega) (by omega))
      · simp only [h2, if_false, ih]
        constructor
        · intro hall m hm1 hm2 hm3
          rcases Nat.eq_or_lt_of_le hm1 with rfl | hlt
          · intro hd; exact h2 (mod_eq_zero_of_dvd hd)
          · exact hall m (by omega) (by omega) hm3
        · intro hall m hm1 hm2 hm3
          exact hall m (by omega) (by omega) hm3

def isP (p : ℕ) : Bool := decide (2 ≤ p) && tr p p 2

theorem isP_iff (p : ℕ) : isP p = true ↔ p.Prime := by
  simp only [isP, Bool.and_eq_true, decide_eq_true_eq, tr_iff]
  constructor
  · rintro ⟨h2, hall⟩
    by_contra hnp
    have hm := minFac_sq_le_self (by omega) hnp
    have hmp := minFac_prime (show p ≠ 1 by omega)
    have hmle : p.minFac ≤ p := minFac_le (by omega)
    exact hall p.minFac hmp.two_le (by omega) (by nlinarith) (minFac_dvd p)
  · intro hp
    refine ⟨hp.two_le, ?_⟩
    intro m hm1 _ hm3 hdvd
    rcases hp.eq_one_or_self_of_dvd m hdvd with h | h
    · omega
    · subst h
      have := hp.two_le
      nlinarith

def stepS (k : ℕ) (s : ℕ × ℕ) : ℕ × ℕ :=
  if isP k then (s.1 * k + s.2, s.2 * k) else s

def F : ℕ → ℕ × ℕ
  | 0 => (0, 1)
  | k + 1 => stepS k (F k)

theorem F_spec (r : ℕ) : ((F r).1 : ℚ) =
    (∑ p ∈ (range r).filter Nat.Prime, (1 : ℚ) / p) * (F r).2 := by
  induction r with
  | zero => simp [F]
  | succ k ih =>
    rw [range_add_one, filter_insert]
    by_cases hk : k.Prime
    · have hb : isP k = true := (isP_iff k).2 hk
      have hk0 : (k : ℚ) ≠ 0 := by exact_mod_cast hk.ne_zero
      have hnot : k ∉ (range k).filter Nat.Prime := by simp
      rw [if_pos hk, sum_insert hnot]
      simp only [F, stepS, hb, if_true]
      push_cast
      rw [ih]
      field_simp
      ring
    · have hb : isP k = false := Bool.eq_false_iff.2 fun h => hk ((isP_iff k).1 h)
      rw [if_neg hk]
      simp only [F, stepS, hb]
      exact ih

def go : ℕ → ℕ → ℕ × ℕ → Bool
  | 0, _, _ => true
  | f + 1, k, s => (!(decide (1000 < k) && isP k) || s.1 % k != 0) && go f (k + 1) (stepS k s)

theorem go_sound : ∀ f k : ℕ, go f k (F k) = true →
    ∀ r, k ≤ r → r < k + f → 1000 < r → r.Prime → (F r).1 % r ≠ 0 := by
  intro f
  induction f with
  | zero => intro k _ r h1 h2; omega
  | succ f ih =>
    intro k hg r h1 h2 h3 h4
    simp only [go, Bool.and_eq_true] at hg
    obtain ⟨hc, hrest⟩ := hg
    rcases Nat.eq_or_lt_of_le h1 with rfl | hlt
    · have hb : isP k = true := (isP_iff k).2 h4
      simp only [hb, Bool.and_true, Bool.or_eq_true, Bool.not_eq_true', decide_eq_false_iff_not,
        bne_iff_ne, ne_eq] at hc
      exact hc.resolve_left (by omega)
    · exact ih (k + 1) hrest r (by omega) (by omega) h3 h4

theorem cert : go 10001 0 (F 0) = true := by
  decide +kernel

theorem sum_eq (r : ℕ) :
    ∑ i ∈ range (count Nat.Prime r), (1 : ℚ) / (nth Nat.Prime i : ℚ) =
      ∑ p ∈ (range r).filter Nat.Prime, (1 : ℚ) / p := by
  have himg : (range (count Nat.Prime r)).image (nth Nat.Prime) =
      (range r).filter Nat.Prime := by
    ext p
    simp only [mem_image, mem_range, mem_filter]
    exact ⟨by rintro ⟨i, hi, rfl⟩; exact ⟨nth_lt_of_lt_count hi, prime_nth_prime i⟩,
      fun ⟨hp, hpp⟩ => ⟨_, count_strict_mono hpp hp, nth_count hpp⟩⟩
  rw [← himg, sum_image fun x _ y _ h => nth_injective infinite_setOfPred_prime h]

end A024451BandOne

open A024451BandOne in
theorem OMA.solution : OMA.R_oeis_a024451_R1_H2_R1.H1 := by
  intro r hr h1 h2 hdiv _
  exfalso
  set S : ℚ := ∑ i ∈ range (count Nat.Prime r), (1 : ℚ) / (nth Nat.Prime i : ℚ)
    with hS
  change r ∣ S.num.natAbs at hdiv
  have hF := F_spec r
  rw [← sum_eq r, ← hS] at hF
  have key : (S.num : ℚ) * (F r).2 = ((F r).1 : ℚ) * S.den := by
    rw [hF, ← Rat.mul_den_eq_num]
    ring
  have keyZ : S.num * ((F r).2 : ℤ) = ((F r).1 : ℤ) * S.den := mod_cast key
  have h4 : r ∣ (F r).1 * S.den := Int.natCast_dvd_natCast.1 (by
    push_cast
    rw [← keyZ]
    exact (Int.natCast_dvd.2 hdiv).mul_right _)
  rcases hr.dvd_mul.1 h4 with h5 | h5
  · exact go_sound 10001 0 cert r (by omega) (by omega) h1 hr (mod_eq_zero_of_dvd h5)
  · exact hr.one_lt.ne' (eq_one_of_dvd_coprimes S.reduced hdiv h5)
