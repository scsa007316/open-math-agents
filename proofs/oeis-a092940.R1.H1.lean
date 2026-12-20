import OMAReductions.R_oeis_a092940_R1
-- For 1 <= n <= 100: a(n) = prime(n) exactly when n = 1 or n = 2.
--
-- For n >= 3 the kernel checks a second Goldbach decomposition 2 * p_n = p + q with
-- p > p_n, so the largest such prime exceeds p_n. The n-th prime is pinned down by an
-- exact prime count (`cntP_spec`) with a gcd-against-factorial primality test (`isP_iff`).

namespace A092940Fin
open OMA.S_oeis_a092940

def force {α : Sort u} (n : ℕ) (k : ℕ → α) : α :=
  Nat.rec (motive := fun _ => α) (k 0) (fun m _ => k (m+1)) n

theorem force_eq {α : Sort u} (n : ℕ) (k : ℕ → α) : force n k = k n := by
  cases n <;> rfl

def fct : ℕ → ℕ
  | 0 => 1
  | n+1 => (n+1) * fct n

theorem dvd_fct : ∀ (m q : ℕ), 0 < q → q ≤ m → q ∣ fct m
  | 0, q, h0, h => by omega
  | m+1, q, h0, h => by
    rcases Nat.lt_or_ge q (m+1) with h1 | h1
    · exact Dvd.dvd.mul_left (dvd_fct m q h0 (by omega)) _
    · have : q = m+1 := by omega
      subst this
      exact Dvd.intro _ rfl

theorem le_of_prime_dvd_fct : ∀ (m q : ℕ), q.Prime → q ∣ fct m → q ≤ m
  | 0, q, hq, h => by
    have := Nat.le_of_dvd Nat.one_pos h
    have := hq.two_le
    omega
  | m+1, q, hq, h => by
    rcases (Nat.Prime.dvd_mul hq).mp h with h1 | h1
    · exact Nat.le_of_dvd (Nat.succ_pos m) h1
    · exact (le_of_prime_dvd_fct m q hq h1).trans (Nat.le_succ m)

theorem prime_of_gcd (p B : ℕ) (h1 : 1 < p) (h2 : p < B*B) (h3 : Nat.gcd p (fct (B-1)) = 1) :
    p.Prime := by
  by_contra hnp
  have hq : (p.minFac).Prime := Nat.minFac_prime (by omega)
  have hsq : p.minFac * p.minFac ≤ p := by
    have := Nat.minFac_sq_le_self (by omega : 0 < p) hnp
    nlinarith [this]
  have hlt : p.minFac < B := by
    by_contra hge
    have : B * B ≤ p.minFac * p.minFac := Nat.mul_le_mul (by omega) (by omega)
    omega
  have hd : p.minFac ∣ Nat.gcd p (fct (B-1)) :=
    Nat.dvd_gcd (Nat.minFac_dvd p) (dvd_fct _ _ hq.pos (by omega))
  rw [h3] at hd
  exact hq.one_lt.ne' (Nat.dvd_one.mp hd)

theorem blt_iff (a b : ℕ) : Nat.blt a b = true ↔ a < b := by
  rw [Nat.blt_eq]

theorem beq_iff (a b : ℕ) : Nat.beq a b = true ↔ a = b :=
  ⟨Nat.eq_of_beq_eq_true, fun h => by subst h; exact Nat.beq_refl a⟩

def g (k j : ℕ) : Bool := Nat.beq (Nat.gcd k (fct j)) 1

theorem tier (k B : ℕ) (h1 : 1 < k) (hB : B ≤ k) (h : k < B*B) :
    g k (B-1) = true ↔ k.Prime := by
  unfold g
  rw [beq_iff]
  constructor
  · exact prime_of_gcd k B h1 h
  · intro hk
    apply (Nat.Prime.coprime_iff_not_dvd hk).mpr
    intro hd
    have := le_of_prime_dvd_fct _ _ hk hd
    omega

def isP (k : ℕ) : Bool :=
  bif Nat.blt k 3 then Nat.beq k 2
  else bif Nat.blt k 9 then g k 2
  else bif Nat.blt k 81 then g k 8
  else bif Nat.blt k 5041 then g k 70
  else g k 5040

theorem blt_false {a b : ℕ} (h : ¬ a < b) : Nat.blt a b = false := by
  cases e : Nat.blt a b with
  | false => rfl
  | true => exact absurd ((blt_iff a b).mp e) h

theorem isP_iff (k : ℕ) (hk : k < 25000000) : isP k = true ↔ k.Prime := by
  unfold isP
  by_cases h3 : k < 3
  · rw [(blt_iff _ _).mpr h3, cond_true, beq_iff]
    constructor
    · rintro rfl; exact Nat.prime_two
    · intro hp; have := hp.two_le; omega
  rw [blt_false h3, cond_false]
  by_cases h9 : k < 9
  · rw [(blt_iff _ _).mpr h9, cond_true]
    exact tier k 3 (by omega) (by omega) (by omega)
  rw [blt_false h9, cond_false]
  by_cases h81 : k < 81
  · rw [(blt_iff _ _).mpr h81, cond_true]
    exact tier k 9 (by omega) (by omega) (by omega)
  rw [blt_false h81, cond_false]
  by_cases h5041 : k < 5041
  · rw [(blt_iff _ _).mpr h5041, cond_true]
    exact tier k 71 (by omega) (by omega) (by omega)
  rw [blt_false h5041, cond_false]
  exact tier k 5041 (by omega) (by omega) (by omega)

def cntP : ℕ → ℕ → ℕ → ℕ
  | 0, _, acc => acc
  | f+1, k, acc =>
    force (bif isP k then acc+1 else acc) fun c => force (k+1) fun k' => cntP f k' c

theorem cntP_spec : ∀ (f k acc : ℕ), k + f ≤ 25000000 → acc = Nat.count Nat.Prime k →
    cntP f k acc = Nat.count Nat.Prime (k+f)
  | 0, k, acc, _, h => h
  | f+1, k, acc, hb, h => by
    simp only [cntP, force_eq]
    have e : k + (f+1) = k + 1 + f := by omega
    rw [e]
    apply cntP_spec f (k+1) _ (by omega)
    rw [Nat.count_succ, ← h]
    by_cases hp : k.Prime
    · rw [(isP_iff k (by omega)).mpr hp, cond_true, if_pos hp]
    · have : isP k = false := by
        cases e2 : isP k with
        | false => rfl
        | true => exact absurd ((isP_iff k (by omega)).mp e2) hp
      rw [this, cond_false, if_neg hp, Nat.add_zero]


theorem prime_val (n P : ℕ) (hP : P.Prime) (hc : Nat.count Nat.Prime P = n - 1) : prime n = P := by
  unfold prime
  rw [← hc]
  exact Nat.nth_count hP

def okn (n P p : ℕ) : Bool :=
  Nat.blt (2*P) 25000000 && (isP P && (Nat.beq (cntP P 0 0) (n-1) && (isP p && (isP (2*P-p) &&
    (Nat.blt P p && Nat.blt p (2*P))))))

theorem ne_of_okn {n P p : ℕ} (h : okn n P p = true) : a n ≠ prime n := by
  unfold okn at h
  simp only [Bool.and_eq_true, blt_iff, beq_iff] at h
  obtain ⟨hb, hP, hc, hp, hq, h1, h2⟩ := h
  have hP' : P.Prime := (isP_iff P (by omega)).mp hP
  have hcnt : Nat.count Nat.Prime P = n - 1 := by
    rw [← hc]
    have := cntP_spec P 0 0 (by omega) (by simp)
    rw [Nat.zero_add] at this
    exact this.symm
  have hpv : prime n = P := prime_val n P hP' hcnt
  have hp' : p.Prime := (isP_iff p (by omega)).mp hp
  have hq' : (2*P-p).Prime := (isP_iff _ (by omega)).mp hq
  have hle : p ≤ a n := by
    unfold a
    rw [hpv]
    exact Finset.le_sup (f := id) (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr h2, hp', hq'⟩)
  rw [hpv]
  omega

theorem a_le (n P : ℕ) (hpv : prime n = P) (h : ∀ p, p < 2*P → p.Prime → (2*P-p).Prime → p ≤ P)
    (hP : P.Prime) (hP0 : 0 < P) (hPP : (2*P-P).Prime) : a n = prime n := by
  rw [hpv]
  unfold a
  rw [hpv]
  apply le_antisymm
  · apply Finset.sup_le
    intro p hp
    rw [Finset.mem_filter, Finset.mem_range] at hp
    exact h p hp.1 hp.2.1 hp.2.2
  · exact Finset.le_sup (f := id) (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hP, hPP⟩)

theorem a1 : a 1 = prime 1 := by
  have hpv : prime 1 = 2 := prime_val 1 2 Nat.prime_two (by decide)
  refine a_le 1 2 hpv ?_ Nat.prime_two (by norm_num) (by norm_num)
  intro p hp hpp hq
  interval_cases p <;> first | omega | (exfalso; revert hq; decide) | (exfalso; revert hpp; decide)

theorem a2 : a 2 = prime 2 := by
  have hpv : prime 2 = 3 := prime_val 2 3 Nat.prime_three (by decide)
  refine a_le 2 3 hpv ?_ Nat.prime_three (by norm_num) (by norm_num)
  intro p hp hpp hq
  interval_cases p <;> first | omega | (exfalso; revert hq; decide) | (exfalso; revert hpp; decide)

def W : List (ℕ × ℕ) := [(5, 7), (7, 11), (11, 19), (13, 23), (17, 31), (19, 31), (23, 43), (29, 53), (31, 59), (37, 71), (41, 79), (43, 83), (47, 89), (53, 103), (59, 113), (61, 109), (67, 131), (71, 139), (73, 139), (79, 151), (83, 163), (89, 173), (97, 191), (101, 199), (103, 199), (107, 211), (109, 211), (113, 223), (127, 251), (131, 257), (137, 271), (139, 271), (149, 293), (151, 283), (157, 311), (163, 313), (167, 331), (173, 317), (179, 353), (181, 359), (191, 379), (193, 383), (197, 389), (199, 379), (211, 419), (223, 443), (227, 449), (229, 439), (233, 463), (239, 467), (241, 479), (251, 499), (257, 509), (263, 523), (269, 521), (271, 523), (277, 547), (281, 557), (283, 563), (293, 569), (307, 607), (311, 619), (313, 619), (317, 631), (331, 659), (337, 661), (347, 691), (349, 691), (353, 701), (359, 701), (367, 727), (373, 743), (379, 751), (383, 761), (389, 773), (397, 787), (401, 797), (409, 811), (419, 827), (421, 839), (431, 859), (433, 863), (439, 859), (443, 883), (449, 887), (457, 911), (461, 919), (463, 919), (467, 929), (479, 953), (487, 971), (491, 977), (499, 991), (503, 983), (509, 1013), (521, 1039), (523, 1039), (541, 1069)]
theorem kW : ∀ i < 98, okn (i + 3) (W.getD i (0, 0)).1 (W.getD i (0, 0)).2 = true := by decide +kernel

end A092940Fin

open A092940Fin in
theorem OMA.solution : OMA.R_oeis_a092940_R1.H1 := by
  intro n h1 h100
  rcases (by omega : n = 1 ∨ n = 2 ∨ 3 ≤ n) with rfl | rfl | h3
  · exact ⟨fun _ => Or.inl rfl, fun _ => a1⟩
  · exact ⟨fun _ => Or.inr rfl, fun _ => a2⟩
  have h := kW (n - 3) (by omega)
  rw [Nat.sub_add_cancel h3] at h
  exact ⟨fun e => absurd e (ne_of_okn h), fun e => by omega⟩
