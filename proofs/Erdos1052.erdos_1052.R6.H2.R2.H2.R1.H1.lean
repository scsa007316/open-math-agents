import OMAReductions.R_Erdos1052_erdos_1052_R6_H2_R2_H2_R1

-- Step Erdos1052.erdos_1052.R6.H2.R2.H2.R1.H1: hypothesis H1 of reduction Erdos1052.erdos_1052.R6.H2.R2.H2.R1
--
-- Proof: with a = v_2(n) and m = n / (3 * 2^a), the unitary product formula (copied below from the
-- R1 reduction file) splits as (1 + 2^a) * 4 * S = 2n = 6 * 2^a * m. Taking 2-adic valuations
-- gives a = v_2(S) + 1 (a = 0 is impossible by parity), and cancelling 2^a gives
-- (1 + 2^a) * S' = 3m with S' = S / 2^(v_2 S), that is 3m = 2S + S'. The prime factors of m
-- avoid 2 and 3 and keep their exponents from n, which gives the coprimality and the count.

namespace OMA.Agent4R6

-- shorter proof of `prod_eq_two_mul` adapted from merged proofs/Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H1.R2.H2.R2.H3.lean
lemma od_ppe {n : ℕ} (hn : n ≠ 0) : ∏ p ∈ n.primeFactors, p ^ n.factorization p = n :=
  Nat.prod_factorization_pow_eq_self hn

open Finset in
lemma od_g_pf (e : ℕ → ℕ) (T : Finset ℕ) : (∀ p ∈ T, p.Prime ∧ e p ≠ 0) →
    (∏ p ∈ T, p ^ e p).primeFactors = T := by
  induction T using Finset.induction_on with
  | empty => simp
  | @insert a T ha ih =>
    intro hT
    have ⟨hap, he⟩ := hT a (mem_insert_self a T)
    rw [prod_insert ha, Nat.primeFactors_mul (pow_ne_zero _ hap.ne_zero)
      (prod_ne_zero_iff.mpr fun p hp => pow_ne_zero _ (hT p (mem_insert_of_mem hp)).1.ne_zero),
      Nat.primeFactors_pow _ he, hap.primeFactors, ih fun p hp => hT p (mem_insert_of_mem hp)]
    rfl

open Finset in
lemma od_usum (n : ℕ) (hn : 0 < n) :
    ∑ d ∈ Erdos1052.properUnitaryDivisors n, d + n =
      ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) := by
  have hP : ∀ p ∈ n.primeFactors, p.Prime ∧ n.factorization p ≠ 0 := fun p hp =>
    ⟨Nat.prime_of_mem_primeFactors hp, Finsupp.mem_support_iff.mp (by simpa using hp)⟩
  have hins : {d ∈ Icc 1 n | d ∣ n ∧ d.Coprime (n / d)} =
      insert n (Erdos1052.properUnitaryDivisors n) := by
    rw [Erdos1052.properUnitaryDivisors, ← Ico_insert_right hn, filter_insert,
      if_pos ⟨dvd_rfl, by simp [Nat.div_self hn]⟩]
  rw [prod_one_add, add_comm, ← show ∑ d ∈ insert n (Erdos1052.properUnitaryDivisors n), d = _ from
    sum_insert (by simp [Erdos1052.properUnitaryDivisors]), ← hins]
  refine (sum_nbij' (fun T => ∏ p ∈ T, p ^ n.factorization p) (fun d => d.primeFactors)
    ?_ ?_ ?_ ?_ fun _ _ => rfl).symm
  · intro T hT
    simp only [mem_powerset] at hT ⊢
    have hsd := prod_sdiff (f := fun p => p ^ n.factorization p) hT
    rw [od_ppe hn.ne'] at hsd
    have hapos : 0 < ∏ p ∈ T, p ^ n.factorization p :=
      prod_pos fun p hp => pow_pos (hP p (hT hp)).1.pos _
    have hdvd : (∏ p ∈ T, p ^ n.factorization p) ∣ n := Dvd.intro_left _ hsd
    refine mem_filter.mpr ⟨mem_Icc.mpr ⟨hapos, Nat.le_of_dvd hn hdvd⟩, hdvd, ?_⟩
    rw [Nat.div_eq_of_eq_mul_left hapos hsd.symm]
    refine Nat.Coprime.prod_left fun p hp => Nat.Coprime.prod_right fun q hq => ?_
    have hq' := mem_sdiff.mp hq
    exact Nat.coprime_pow_primes _ _ (hP p (hT hp)).1 (hP q hq'.1).1 fun h => hq'.2 (h ▸ hp)
  · intro d hd
    simp only [mem_filter] at hd
    exact mem_powerset.mpr (Nat.primeFactors_mono hd.2.1 hn.ne')
  · intro T hT
    simp only [mem_powerset] at hT
    exact od_g_pf _ T fun p hp => hP p (hT hp)
  · intro d hd
    simp only [mem_filter, mem_Icc] at hd
    obtain ⟨⟨hd1, -⟩, hdn, hcop⟩ := hd
    conv_rhs => rw [← od_ppe (n := d) (by omega)]
    refine prod_congr rfl fun p hp => ?_
    conv_lhs => rw [← Nat.mul_div_cancel' hdn]
    rw [Nat.factorization_mul (by omega) (Nat.div_pos (Nat.le_of_dvd hn hdn) hd1).ne',
      Finsupp.add_apply, Nat.factorization_eq_zero_of_not_dvd (n := n / d) fun h => ?_, add_zero]
    have := Nat.dvd_gcd (Nat.dvd_of_mem_primeFactors hp) h
    rw [hcop.gcd_eq_one] at this
    exact (Nat.prime_of_mem_primeFactors hp).one_lt.ne' (Nat.dvd_one.mp this)

theorem prod_eq_two_mul {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n) :
    ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) = 2 * n := by
  rw [← od_usum n h.2, h.1, two_mul]

theorem r6_identity (n : ℕ) (h : Erdos1052.IsUnitaryPerfect n) (h3 : n.factorization 3 = 1)
    (hT : (n.primeFactors.filter (fun p => p % 3 = 2 ∧ Odd (n.factorization p))).card ≤ 1) :
    (n / (3 * 2 ^ padicValNat 2 n)).Coprime 6 ∧
    ((n / (3 * 2 ^ padicValNat 2 n)).primeFactors.filter
      (fun p => p % 3 = 2 ∧ Odd ((n / (3 * 2 ^ padicValNat 2 n)).factorization p))).card ≤ 1 ∧
    padicValNat 2 n = padicValNat 2 (∏ p ∈ (n / (3 * 2 ^ padicValNat 2 n)).primeFactors,
      (p ^ (n / (3 * 2 ^ padicValNat 2 n)).factorization p + 1)) + 1 ∧
    3 * (n / (3 * 2 ^ padicValNat 2 n)) =
      2 * (∏ p ∈ (n / (3 * 2 ^ padicValNat 2 n)).primeFactors,
        (p ^ (n / (3 * 2 ^ padicValNat 2 n)).factorization p + 1)) +
      (∏ p ∈ (n / (3 * 2 ^ padicValNat 2 n)).primeFactors,
        (p ^ (n / (3 * 2 ^ padicValNat 2 n)).factorization p + 1)) /
        2 ^ padicValNat 2 (∏ p ∈ (n / (3 * 2 ^ padicValNat 2 n)).primeFactors,
          (p ^ (n / (3 * 2 ^ padicValNat 2 n)).factorization p + 1)) := by
  have hn0 : n ≠ 0 := h.2.ne'
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hbal := prod_eq_two_mul h
  set a := padicValNat 2 n with ha
  set m := n / (3 * 2 ^ a) with hm
  set S := ∏ p ∈ m.primeFactors, (p ^ m.factorization p + 1) with hS
  have ha2 : n.factorization 2 = a := by rw [ha, Nat.factorization_def n Nat.prime_two]
  have h2a : 2 ^ a ∣ n := pow_padicValNat_dvd
  have h3n : 3 ∣ n := Nat.dvd_of_factorization_pos (by rw [h3]; norm_num)
  have hcop32 : Nat.Coprime 3 (2 ^ a) := Nat.Coprime.pow_right _ (by norm_num)
  have hdvd : 3 * 2 ^ a ∣ n := Nat.Coprime.mul_dvd_of_dvd_of_dvd hcop32 h3n h2a
  have hnm : n = 3 * 2 ^ a * m := (Nat.mul_div_cancel' hdvd).symm
  have hm0 : m ≠ 0 := by
    intro h0
    rw [h0, mul_zero] at hnm
    exact hn0 hnm
  have hc0 : 3 * 2 ^ a ≠ 0 := by positivity
  have hfac : ∀ p, n.factorization p = (3 * 2 ^ a).factorization p + m.factorization p := by
    intro p
    conv_lhs => rw [hnm]
    rw [Nat.factorization_mul hc0 hm0, Finsupp.add_apply]
  have hf32 : (3 * 2 ^ a).factorization 2 = a := by
    rw [Nat.factorization_mul (by norm_num) (by positivity), Finsupp.add_apply,
      Nat.Prime.factorization_pow Nat.prime_two, Finsupp.single_eq_same,
      Nat.factorization_eq_zero_of_not_dvd (by norm_num), zero_add]
  have hf33 : (3 * 2 ^ a).factorization 3 = 1 := by
    rw [Nat.factorization_mul (by norm_num) (by positivity), Finsupp.add_apply,
      Nat.Prime.factorization_pow Nat.prime_two, Finsupp.single_eq_of_ne (by norm_num),
      Nat.Prime.factorization_self Nat.prime_three, add_zero]
  have hm2 : m.factorization 2 = 0 := by have := hfac 2; omega
  have hm3 : m.factorization 3 = 0 := by have := hfac 3; omega
  have hnd2 : ¬ 2 ∣ m := fun hd =>
    absurd hm2 (Nat.Prime.factorization_pos_of_dvd Nat.prime_two hm0 hd).ne'
  have hnd3 : ¬ 3 ∣ m := fun hd =>
    absurd hm3 (Nat.Prime.factorization_pos_of_dvd Nat.prime_three hm0 hd).ne'
  have hmcop : m.Coprime 6 := by
    have h1 : m.Coprime 2 := Nat.Coprime.symm ((Nat.Prime.coprime_iff_not_dvd Nat.prime_two).mpr hnd2)
    have h2 : m.Coprime 3 := Nat.Coprime.symm ((Nat.Prime.coprime_iff_not_dvd Nat.prime_three).mpr hnd3)
    have := Nat.Coprime.mul_right h1 h2
    simpa using this
  -- on the prime factors of m the exponents agree with those of n
  have hpm : ∀ p ∈ m.primeFactors, p ≠ 2 ∧ p ≠ 3 ∧ m.factorization p = n.factorization p ∧
      p ∈ n.primeFactors := by
    intro p hp
    have hpp := Nat.prime_of_mem_primeFactors hp
    have hpd := Nat.dvd_of_mem_primeFactors hp
    have hp2 : p ≠ 2 := by rintro rfl; exact hnd2 hpd
    have hp3 : p ≠ 3 := by rintro rfl; exact hnd3 hpd
    have h0 : (3 * 2 ^ a).factorization p = 0 := by
      apply Nat.factorization_eq_zero_of_not_dvd
      intro hd
      rcases (Nat.Prime.dvd_mul hpp).mp hd with h1 | h1
      · exact hp3 ((Nat.prime_dvd_prime_iff_eq hpp Nat.prime_three).mp h1)
      · exact hp2 ((Nat.prime_dvd_prime_iff_eq hpp Nat.prime_two).mp (hpp.dvd_of_dvd_pow h1))
    refine ⟨hp2, hp3, by rw [hfac p, h0, zero_add], ?_⟩
    exact Nat.mem_primeFactors.mpr ⟨hpp, hpd.trans (Dvd.intro_left _ hnm.symm), hn0⟩
  -- the filtered count
  have hcount : (m.primeFactors.filter (fun p => p % 3 = 2 ∧ Odd (m.factorization p))).card ≤ 1 := by
    refine le_trans (Finset.card_le_card ?_) hT
    intro p hp
    obtain ⟨hpm', hc⟩ := Finset.mem_filter.mp hp
    obtain ⟨-, -, he, hpn⟩ := hpm p hpm'
    exact Finset.mem_filter.mpr ⟨hpn, hc.1, he ▸ hc.2⟩
  -- the product formula split along n = (3 * 2^a) * m
  have hdisj : Disjoint (3 * 2 ^ a).primeFactors m.primeFactors := by
    rw [Finset.disjoint_left]
    intro p hp1 hp2
    obtain ⟨h2', h3', -, -⟩ := hpm p hp2
    have hpp := Nat.prime_of_mem_primeFactors hp1
    rcases (Nat.Prime.dvd_mul hpp).mp (Nat.dvd_of_mem_primeFactors hp1) with h1 | h1
    · exact h3' ((Nat.prime_dvd_prime_iff_eq hpp Nat.prime_three).mp h1)
    · exact h2' ((Nat.prime_dvd_prime_iff_eq hpp Nat.prime_two).mp (hpp.dvd_of_dvd_pow h1))
  have hpf : n.primeFactors = (3 * 2 ^ a).primeFactors ∪ m.primeFactors := by
    conv_lhs => rw [hnm]
    exact Nat.primeFactors_mul hc0 hm0
  have hSm : ∏ p ∈ m.primeFactors, (1 + p ^ n.factorization p) = S := by
    rw [hS]
    refine Finset.prod_congr rfl fun p hp => ?_
    rw [(hpm p hp).2.2.1, add_comm]
  have hsplit : (∏ p ∈ (3 * 2 ^ a).primeFactors, (1 + p ^ n.factorization p)) * S = 2 * n := by
    rw [← hSm, ← Finset.prod_union hdisj, ← hpf]
    exact hbal
  have hS0 : S ≠ 0 := Finset.prod_ne_zero_iff.mpr fun p _ => by omega
  have hmodd : m % 2 = 1 := by omega
  -- a is positive
  have ha1 : 1 ≤ a := by
    by_contra h0
    have ha0 : a = 0 := by omega
    have hpf3 : (3 * 2 ^ a).primeFactors = {3} := by
      rw [ha0, pow_zero, mul_one]
      exact Nat.Prime.primeFactors Nat.prime_three
    rw [hpf3, Finset.prod_singleton, h3, pow_one, hnm, ha0, pow_zero, mul_one] at hsplit
    omega
  have hpf32 : (3 * 2 ^ a).primeFactors = {2, 3} := by
    rw [Nat.primeFactors_mul (by norm_num) (by positivity), Nat.Prime.primeFactors Nat.prime_three,
      Nat.primeFactors_prime_pow (by omega) Nat.prime_two]
    ext x
    simp only [Finset.mem_union, Finset.mem_singleton, Finset.mem_insert]
    tauto
  rw [hpf32, Finset.prod_pair (by norm_num), ha2, h3, pow_one, hnm] at hsplit
  -- hsplit : (1 + 2^a) * (1 + 3) * S = 2 * (3 * 2^a * m)
  have E2 : (1 + 2 ^ a) * 2 * S = 3 * 2 ^ a * m := by nlinarith
  have hodd1 : ¬ 2 ∣ 1 + 2 ^ a := by
    have : 2 ∣ 2 ^ a := dvd_pow_self 2 (by omega)
    omega
  have hv := congrArg (padicValNat 2) E2
  rw [padicValNat.mul (by positivity) hS0, padicValNat.mul (by positivity) (by norm_num),
    padicValNat.eq_zero_of_not_dvd hodd1, padicValNat.self (by norm_num),
    padicValNat.mul (by positivity) hm0, padicValNat.mul (by norm_num) (by positivity),
    padicValNat.eq_zero_of_not_dvd (by norm_num : ¬ 2 ∣ 3), padicValNat.prime_pow,
    padicValNat.eq_zero_of_not_dvd hnd2] at hv
  have hav : a = padicValNat 2 S + 1 := by omega
  refine ⟨hmcop, hcount, hav, ?_⟩
  -- 3 m = 2 S + S / 2^s
  set s := padicValNat 2 S with hs
  have hSdvd : 2 ^ s ∣ S := pow_padicValNat_dvd
  set S' := S / 2 ^ s with hS'
  have hSS : S = 2 ^ s * S' := (Nat.mul_div_cancel' hSdvd).symm
  have hpow : 2 ^ a = 2 * 2 ^ s := by rw [hav, pow_succ, mul_comm]
  have E2' := E2
  rw [hSS] at E2'
  have E3 : 2 ^ a * ((1 + 2 ^ a) * S') = 2 ^ a * (3 * m) := by
    calc 2 ^ a * ((1 + 2 ^ a) * S') = (1 + 2 ^ a) * (2 * 2 ^ s) * S' := by rw [hpow]; ring
      _ = (1 + 2 ^ a) * 2 * (2 ^ s * S') := by ring
      _ = 3 * 2 ^ a * m := E2'
      _ = 2 ^ a * (3 * m) := by ring
  have E4 : (1 + 2 ^ a) * S' = 3 * m := Nat.eq_of_mul_eq_mul_left (by positivity) E3
  calc 3 * m = (1 + 2 ^ a) * S' := E4.symm
    _ = 2 * (2 ^ s * S') + S' := by rw [hpow]; ring
    _ = 2 * S + S' := by rw [← hSS]

end OMA.Agent4R6

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R6_H2_R2_H2_R1.H1 := by
  intro n h h3 hT
  exact OMA.Agent4R6.r6_identity n h h3 hT
