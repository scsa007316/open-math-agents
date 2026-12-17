import OMAReductions.R_Erdos1052_erdos_1052_R3_H2_R1_H2_R1_H2_R2_H2_R2_H2_R3

-- Step Erdos1052.erdos_1052.R3.H2.R1.H2.R1.H2.R2.H2.R2.H2.R3.H1: hypothesis H1 of reduction Erdos1052.erdos_1052.R3.H2.R1.H2.R1.H2.R2.H2.R2.H2.R3
-- H1 := ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →     2 ∈ n.primeFactors ∧ (n.primeFactors.erase 2).card ≤ n.factorization 2 + 1

namespace OMA.SWMaster
open Finset

-- shorter proof of `prod_eq_two_mul` adapted from merged proofs/Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H1.R2.H2.R2.H3.lean
lemma od_ppe {n : ℕ} (hn : n ≠ 0) : ∏ p ∈ n.primeFactors, p ^ n.factorization p = n :=
  Nat.prod_factorization_pow_eq_self hn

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

theorem odd_prime_two_dvd {p e : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) :
    2 ∣ 1 + p ^ e := by
  have ho : Odd (p ^ e) := (hp.odd_of_ne_two hp2).pow
  obtain ⟨k, hk⟩ := ho
  exact ⟨k + 1, by omega⟩

theorem two_mem_pf {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n) : 2 ∈ n.primeFactors := by
  have hn0 : n ≠ 0 := h.2.ne'
  have hprod := prod_eq_two_mul h
  by_contra h2
  have hne1 : n ≠ 1 := by
    rintro rfl
    have h1 := h.1
    simp [Erdos1052.properUnitaryDivisors] at h1
  have hne : n.primeFactors.Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro hemp
    have := Nat.prod_primeFactors_pow_factorization hn0
    rw [hemp, Finset.prod_empty] at this
    exact hne1 this
  have h2pow : 2 ^ n.primeFactors.card ∣ ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) := by
    rw [← Finset.prod_const]
    apply Finset.prod_dvd_prod_of_dvd
    intro p hp
    have hp2 : p ≠ 2 := fun heq => h2 (heq ▸ hp)
    exact odd_prime_two_dvd (Nat.prime_of_mem_primeFactors hp) hp2
  rw [hprod] at h2pow
  have hndvd2 : ¬ 2 ∣ n := fun hd => h2 (Nat.mem_primeFactors.mpr ⟨Nat.prime_two, hd, hn0⟩)
  have hcard1 : n.primeFactors.card = 1 := by
    by_contra hne_one
    have hge2 : 2 ≤ n.primeFactors.card := by
      have := hne.card_pos; omega
    have h4 : 4 ∣ 2 * n := (Nat.pow_dvd_pow 2 hge2).trans h2pow
    obtain ⟨m, hm⟩ := h4
    exact hndvd2 ⟨m, by omega⟩
  obtain ⟨p, hp_eq⟩ := Finset.card_eq_one.mp hcard1
  have hn_eq : n = p ^ n.factorization p := by
    have := Nat.prod_primeFactors_pow_factorization hn0
    rw [hp_eq, Finset.prod_singleton] at this
    exact this
  rw [hp_eq, Finset.prod_singleton] at hprod
  have hp_mem : p ∈ n.primeFactors := by rw [hp_eq]; exact Finset.mem_singleton_self p
  have hp_gt : 1 < p ^ n.factorization p := by
    have hpp := Nat.prime_of_mem_primeFactors hp_mem
    have hpe : 0 < n.factorization p :=
      hpp.factorization_pos_of_dvd hn0 (Nat.dvd_of_mem_primeFactors hp_mem)
    exact one_lt_pow₀ hpp.one_lt hpe.ne'
  have : 1 + p ^ n.factorization p = 2 * p ^ n.factorization p := hprod.trans (congrArg (2 * ·) hn_eq)
  omega

theorem padic_eq_fac2 {n : ℕ} : n.factorization 2 = padicValNat 2 n :=
  Nat.factorization_def n Nat.prime_two

theorem sum_val2_odd {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n) :
    ∑ p ∈ n.primeFactors.erase 2, (1 + p ^ n.factorization p).factorization 2 =
      padicValNat 2 n + 1 := by
  have hn0 : n ≠ 0 := h.2.ne'
  have h2 := two_mem_pf h
  have hprod := prod_eq_two_mul h
  rw [← Finset.mul_prod_erase _ _ h2] at hprod
  have ha_pos : 0 < n.factorization 2 :=
    Nat.prime_two.factorization_pos_of_dvd hn0 (Nat.dvd_of_mem_primeFactors h2)
  have h2ne : 1 + 2 ^ n.factorization 2 ≠ 0 := by positivity
  have hprod_ne : ∏ p ∈ n.primeFactors.erase 2, (1 + p ^ n.factorization p) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun _ _ => by positivity
  have hfac := congrArg (fun x => x.factorization 2) hprod
  rw [Nat.factorization_mul h2ne hprod_ne, Nat.factorization_mul (by decide) hn0,
    Nat.factorization_prod (fun _ _ => by positivity)] at hfac
  simp only [Finsupp.coe_add, Pi.add_apply, Finsupp.coe_finsetSum, Finset.sum_apply,
    Nat.Prime.factorization_self Nat.prime_two] at hfac
  have h2odd : ¬ 2 ∣ 1 + 2 ^ n.factorization 2 := by
    obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le ha_pos
    rw [hk, pow_add, pow_one]
    intro ⟨m, hm⟩; omega
  rw [Nat.factorization_eq_zero_of_not_dvd h2odd, zero_add, padic_eq_fac2] at hfac
  omega

theorem card_odd_le {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n) :
    (n.primeFactors.erase 2).card ≤ padicValNat 2 n + 1 := by
  have hsum := sum_val2_odd h
  have hle : (n.primeFactors.erase 2).card ≤
      ∑ p ∈ n.primeFactors.erase 2, (1 + p ^ n.factorization p).factorization 2 := by
    calc (n.primeFactors.erase 2).card = ∑ _p ∈ n.primeFactors.erase 2, 1 := by simp
      _ ≤ _ := Finset.sum_le_sum fun p hp => by
        have hpp := Nat.prime_of_mem_primeFactors (Finset.mem_of_mem_erase hp)
        have hp2 := (Finset.mem_erase.mp hp).1
        exact Nat.prime_two.factorization_pos_of_dvd (by positivity) (odd_prime_two_dvd hpp hp2)
  omega

end OMA.SWMaster

open OMA.SWMaster

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R3_H2_R1_H2_R1_H2_R2_H2_R2_H2_R3.H1 := by
  intro n hn
  refine ⟨two_mem_pf hn, ?_⟩
  rw [padic_eq_fac2]
  exact card_odd_le hn
