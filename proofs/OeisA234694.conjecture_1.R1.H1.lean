import OMAReductions.R_OeisA234694_conjecture_1_R1
open Nat (primeCounting)
open Finset

-- Step OeisA234694.conjecture_1.R1.H1: hypothesis H1 of reduction OeisA234694.conjecture_1.R1

theorem OMA.A234694c1.sP (k k' v : ℕ) (e : k' = k + 1) (h : k'.Prime) (hv : primeCounting k = v) :
    primeCounting k' = v + 1 := by
  subst e
  rw [← hv, ← Nat.primesLE_card_eq_primeCounting, ← Nat.primesLE_card_eq_primeCounting,
    Nat.primesLE_succ, if_pos h, card_insert_of_notMem (Nat.notMem_primesLE k)]

theorem OMA.A234694c1.sN (k k' v : ℕ) (e : k' = k + 1) (h : ¬ k'.Prime) (hv : primeCounting k = v) :
    primeCounting k' = v := by
  subst e
  rw [← hv, ← Nat.primesLE_card_eq_primeCounting, ← Nat.primesLE_card_eq_primeCounting,
    Nat.primesLE_succ, if_neg h]


/-- Trial division, exact for `q < 2025`. -/
def OMA.A234694c1.tq (q : ℕ) : Bool :=
  2 ≤ q && (List.range 45).all fun d => d < 2 || q < d * d || q % d != 0

theorem OMA.A234694c1.tq_iff (q : ℕ) (hq : q < 2025) : OMA.A234694c1.tq q = true ↔ q.Prime := by
  simp only [OMA.A234694c1.tq, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range,
    Bool.or_eq_true, bne_iff_ne, ne_eq]
  constructor
  · rintro ⟨h1, h3⟩
    by_contra hp
    have hm := Nat.minFac_sq_le_self (by omega) hp
    have hp' := Nat.minFac_prime (show q ≠ 1 by omega)
    have h4 : q.minFac < 45 := by nlinarith [hp'.two_le]
    rcases h3 _ h4 with (h5 | h5) | h5
    · exact absurd hp'.two_le (by omega)
    · nlinarith
    · exact h5 (Nat.mod_eq_zero_of_dvd (Nat.minFac_dvd q))
  · intro hp
    refine ⟨hp.two_le, fun d _ => ?_⟩
    by_contra h
    simp only [not_or, not_lt, not_not] at h
    rcases hp.eq_one_or_self_of_dvd d (Nat.dvd_of_mod_eq_zero h.2) with rfl | rfl
    · omega
    · nlinarith [hp.two_le]

/-- `π n` computed with `tq`. -/
def OMA.A234694c1.pcB : ℕ → ℕ
  | 0 => 0
  | n + 1 => OMA.A234694c1.pcB n + if OMA.A234694c1.tq (n + 1) then 1 else 0

theorem OMA.A234694c1.pcE : ∀ n, n < 2025 → primeCounting n = OMA.A234694c1.pcB n
  | 0, _ => Nat.primeCounting_zero
  | n + 1, h => by
    have ih := OMA.A234694c1.pcE n (by omega)
    by_cases ht : OMA.A234694c1.tq (n + 1) = true
    · rw [OMA.A234694c1.pcB, if_pos ht]
      exact OMA.A234694c1.sP n _ _ rfl ((OMA.A234694c1.tq_iff _ h).1 ht) ih
    · rw [OMA.A234694c1.pcB, if_neg ht, Nat.add_zero]
      exact OMA.A234694c1.sN n _ _ rfl (fun hp => ht ((OMA.A234694c1.tq_iff _ h).2 hp)) ih

theorem OMA.A234694c1.pc (n v : ℕ) (h : OMA.A234694c1.pcB n = v := by decide +kernel)
    (hn : n < 2025 := by norm_num) : primeCounting n = v :=
  (OMA.A234694c1.pcE n hn).trans h

theorem OMA.A234694c1.nthP (q i : ℕ) (hq : q.Prime := by norm_num)
    (h : primeCounting (q - 1) = i := by exact OMA.A234694c1.pc _ _) :
    Nat.nth Nat.Prime i = q := by
  rw [← h, Nat.primeCounting_sub_one]
  exact Nat.nth_count hq

open OMA.A234694c1 in
set_option maxHeartbeats 0 in
theorem OMA.solution : OMA.R_OeisA234694_conjecture_1_R1.H1 := by
  intro n hy0 hN
  interval_cases n
  · have e0 := nthP 13 5; have e1 := nthP 59 16; unfold OeisA234694.a; apply sum_pos' (fun _ _ => Nat.zero_le _); exact ⟨4, by simp, by norm_num [e0,e1]⟩
  · have e0 := nthP 11 4; have e1 := nthP 59 16; unfold OeisA234694.a; apply sum_pos' (fun _ _ => Nat.zero_le _); exact ⟨6, by simp, by norm_num [e0,e1]⟩
  · have e0 := nthP 29 9; have e1 := nthP 127 30; unfold OeisA234694.a; apply sum_pos' (fun _ _ => Nat.zero_le _); exact ⟨2, by simp, by norm_num [e0,e1]⟩
  · have e0 := nthP 17 6; have e1 := nthP 83 22; unfold OeisA234694.a; apply sum_pos' (fun _ _ => Nat.zero_le _); exact ⟨6, by simp, by norm_num [e0,e1]⟩
  · have e0 := nthP 7 3; have e1 := nthP 59 16; unfold OeisA234694.a; apply sum_pos' (fun _ _ => Nat.zero_le _); exact ⟨10, by simp, by norm_num [e0,e1]⟩
  · have e0 := nthP 41 12; have e1 := nthP 191 42; unfold OeisA234694.a; apply sum_pos' (fun _ _ => Nat.zero_le _); exact ⟨2, by simp, by norm_num [e0,e1]⟩
  · have e0 := nthP 37 11; have e1 := nthP 179 40; unfold OeisA234694.a; apply sum_pos' (fun _ _ => Nat.zero_le _); exact ⟨4, by simp, by norm_num [e0,e1]⟩
  · have e0 := nthP 23 8; have e1 := nthP 127 30; unfold OeisA234694.a; apply sum_pos' (fun _ _ => Nat.zero_le _); exact ⟨8, by simp, by norm_num [e0,e1]⟩
  · have e0 := nthP 37 11; have e1 := nthP 191 42; unfold OeisA234694.a; apply sum_pos' (fun _ _ => Nat.zero_le _); exact ⟨6, by simp, by norm_num [e0,e1]⟩
  · have e0 := nthP 59 16; have e1 := nthP 283 60; unfold OeisA234694.a; apply sum_pos' (fun _ _ => Nat.zero_le _); exact ⟨2, by simp, by norm_num [e0,e1]⟩
  · have e0 := nthP 19 7; have e1 := nthP 127 30; unfold OeisA234694.a; apply sum_pos' (fun _ _ => Nat.zero_le _); exact ⟨12, by simp, by norm_num [e0,e1]⟩
  · have e0 := nthP 31 10; have e1 := nthP 179 40; unfold OeisA234694.a; apply sum_pos' (fun _ _ => Nat.zero_le _); exact ⟨10, by simp, by norm_num [e0,e1]⟩
  · have e0 := nthP 29 9; have e1 := nthP 179 40; unfold OeisA234694.a; apply sum_pos' (fun _ _ => Nat.zero_le _); exact ⟨12, by simp, by norm_num [e0,e1]⟩
  · have e0 := nthP 67 18; have e1 := nthP 353 70; unfold OeisA234694.a; apply sum_pos' (fun _ _ => Nat.zero_le _); exact ⟨4, by simp, by norm_num [e0,e1]⟩
  · have e0 := nthP 53 15; have e1 := nthP 283 60; unfold OeisA234694.a; apply sum_pos' (fun _ _ => Nat.zero_le _); exact ⟨8, by simp, by norm_num [e0,e1]⟩
  · have e0 := nthP 11 4; have e1 := nthP 127 30; unfold OeisA234694.a; apply sum_pos' (fun _ _ => Nat.zero_le _); exact ⟨20, by simp, by norm_num [e0,e1]⟩
  · have e0 := nthP 79 21; have e1 := nthP 431 82; unfold OeisA234694.a; apply sum_pos' (fun _ _ => Nat.zero_le _); exact ⟨4, by simp, by norm_num [e0,e1]⟩
  · have e0 := nthP 23 8; have e1 := nthP 179 40; unfold OeisA234694.a; apply sum_pos' (fun _ _ => Nat.zero_le _); exact ⟨18, by simp, by norm_num [e0,e1]⟩
  · have e0 := nthP 101 25; have e1 := nthP 563 102; unfold OeisA234694.a; apply sum_pos' (fun _ _ => Nat.zero_le _); exact ⟨2, by simp, by norm_num [e0,e1]⟩
  · have e0 := nthP 83 22; have e1 := nthP 461 88; unfold OeisA234694.a; apply sum_pos' (fun _ _ => Nat.zero_le _); exact ⟨6, by simp, by norm_num [e0,e1]⟩
  · have e0 := nthP 107 27; have e1 := nthP 599 108; unfold OeisA234694.a; apply sum_pos' (fun _ _ => Nat.zero_le _); exact ⟨2, by simp, by norm_num [e0,e1]⟩
  · have e0 := nthP 97 24; have e1 := nthP 563 102; unfold OeisA234694.a; apply sum_pos' (fun _ _ => Nat.zero_le _); exact ⟨6, by simp, by norm_num [e0,e1]⟩
  · have e0 := nthP 79 21; have e1 := nthP 461 88; unfold OeisA234694.a; apply sum_pos' (fun _ _ => Nat.zero_le _); exact ⟨10, by simp, by norm_num [e0,e1]⟩
  · have e0 := nthP 103 26; have e1 := nthP 599 108; unfold OeisA234694.a; apply sum_pos' (fun _ _ => Nat.zero_le _); exact ⟨6, by simp, by norm_num [e0,e1]⟩
  · have e0 := nthP 101 25; have e1 := nthP 599 108; unfold OeisA234694.a; apply sum_pos' (fun _ _ => Nat.zero_le _); exact ⟨8, by simp, by norm_num [e0,e1]⟩
  · have e0 := nthP 137 32; have e1 := nthP 797 138; unfold OeisA234694.a; apply sum_pos' (fun _ _ => Nat.zero_le _); exact ⟨2, by simp, by norm_num [e0,e1]⟩
  · have e0 := nthP 37 11; have e1 := nthP 283 60; unfold OeisA234694.a; apply sum_pos' (fun _ _ => Nat.zero_le _); exact ⟨24, by simp, by norm_num [e0,e1]⟩
  · have e0 := nthP 149 34; have e1 := nthP 877 150; unfold OeisA234694.a; apply sum_pos' (fun _ _ => Nat.zero_le _); exact ⟨2, by simp, by norm_num [e0,e1]⟩
  · have e0 := nthP 89 23; have e1 := nthP 563 102; unfold OeisA234694.a; apply sum_pos' (fun _ _ => Nat.zero_le _); exact ⟨14, by simp, by norm_num [e0,e1]⟩
  · have e0 := nthP 47 14; have e1 := nthP 353 70; unfold OeisA234694.a; apply sum_pos' (fun _ _ => Nat.zero_le _); exact ⟨24, by simp, by norm_num [e0,e1]⟩
  · have e0 := nthP 131 31; have e1 := nthP 797 138; unfold OeisA234694.a; apply sum_pos' (fun _ _ => Nat.zero_le _); exact ⟨8, by simp, by norm_num [e0,e1]⟩
  · have e0 := nthP 67 18; have e1 := nthP 461 88; unfold OeisA234694.a; apply sum_pos' (fun _ _ => Nat.zero_le _); exact ⟨22, by simp, by norm_num [e0,e1]⟩
  · have e0 := nthP 43 13; have e1 := nthP 353 70; unfold OeisA234694.a; apply sum_pos' (fun _ _ => Nat.zero_le _); exact ⟨28, by simp, by norm_num [e0,e1]⟩
  · have e0 := nthP 179 40; have e1 := nthP 1087 180; unfold OeisA234694.a; apply sum_pos' (fun _ _ => Nat.zero_le _); exact ⟨2, by simp, by norm_num [e0,e1]⟩
  · have e0 := nthP 89 23; have e1 := nthP 599 108; unfold OeisA234694.a; apply sum_pos' (fun _ _ => Nat.zero_le _); exact ⟨20, by simp, by norm_num [e0,e1]⟩
  · have e0 := nthP 167 38; have e1 := nthP 1031 172; unfold OeisA234694.a; apply sum_pos' (fun _ _ => Nat.zero_le _); exact ⟨6, by simp, by norm_num [e0,e1]⟩
  · have e0 := nthP 139 33; have e1 := nthP 877 150; unfold OeisA234694.a; apply sum_pos' (fun _ _ => Nat.zero_le _); exact ⟨12, by simp, by norm_num [e0,e1]⟩
  · have e0 := nthP 197 44; have e1 := nthP 1217 198; unfold OeisA234694.a; apply sum_pos' (fun _ _ => Nat.zero_le _); exact ⟨2, by simp, by norm_num [e0,e1]⟩
  · have e0 := nthP 173 39; have e1 := nthP 1087 180; unfold OeisA234694.a; apply sum_pos' (fun _ _ => Nat.zero_le _); exact ⟨8, by simp, by norm_num [e0,e1]⟩
  · have e0 := nthP 83 22; have e1 := nthP 599 108; unfold OeisA234694.a; apply sum_pos' (fun _ _ => Nat.zero_le _); exact ⟨26, by simp, by norm_num [e0,e1]⟩
  · have e0 := nthP 193 43; have e1 := nthP 1217 198; unfold OeisA234694.a; apply sum_pos' (fun _ _ => Nat.zero_le _); exact ⟨6, by simp, by norm_num [e0,e1]⟩
  · have e0 := nthP 191 42; have e1 := nthP 1217 198; unfold OeisA234694.a; apply sum_pos' (fun _ _ => Nat.zero_le _); exact ⟨8, by simp, by norm_num [e0,e1]⟩
  · have e0 := nthP 131 31; have e1 := nthP 877 150; unfold OeisA234694.a; apply sum_pos' (fun _ _ => Nat.zero_le _); exact ⟨20, by simp, by norm_num [e0,e1]⟩
  · have e0 := nthP 167 38; have e1 := nthP 1087 180; unfold OeisA234694.a; apply sum_pos' (fun _ _ => Nat.zero_le _); exact ⟨14, by simp, by norm_num [e0,e1]⟩
  · have e0 := nthP 239 51; have e1 := nthP 1523 240; unfold OeisA234694.a; apply sum_pos' (fun _ _ => Nat.zero_le _); exact ⟨2, by simp, by norm_num [e0,e1]⟩
  · have e0 := nthP 127 30; have e1 := nthP 877 150; unfold OeisA234694.a; apply sum_pos' (fun _ _ => Nat.zero_le _); exact ⟨24, by simp, by norm_num [e0,e1]⟩
  · have e0 := nthP 163 37; have e1 := nthP 1087 180; unfold OeisA234694.a; apply sum_pos' (fun _ _ => Nat.zero_le _); exact ⟨18, by simp, by norm_num [e0,e1]⟩
  · have e0 := nthP 73 20; have e1 := nthP 599 108; unfold OeisA234694.a; apply sum_pos' (fun _ _ => Nat.zero_le _); exact ⟨36, by simp, by norm_num [e0,e1]⟩
  · have e0 := nthP 199 45; have e1 := nthP 1297 210; unfold OeisA234694.a; apply sum_pos' (fun _ _ => Nat.zero_le _); exact ⟨12, by simp, by norm_num [e0,e1]⟩
  · have e0 := nthP 269 56; have e1 := nthP 1741 270; unfold OeisA234694.a; apply sum_pos' (fun _ _ => Nat.zero_le _); exact ⟨2, by simp, by norm_num [e0,e1]⟩
  · have e0 := nthP 181 41; have e1 := nthP 1217 198; unfold OeisA234694.a; apply sum_pos' (fun _ _ => Nat.zero_le _); exact ⟨18, by simp, by norm_num [e0,e1]⟩
