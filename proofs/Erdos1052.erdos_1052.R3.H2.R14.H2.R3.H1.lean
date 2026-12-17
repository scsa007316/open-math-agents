import OMAReductions.R_Erdos1052_erdos_1052_R3_H2_R14_H2_R3
import Mathlib

/-! Bound the contribution from primes dividing the successor of the exact power of two. -/
namespace OMA.UnitaryValuationBudget

-- Product formula from the proofs of adammcarter and weed1231.
-- Membership in the set of all unitary divisors of n (n itself included).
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

theorem odd_case (p a : ℕ) (hp : p.Prime) (hp2 : p ≠ 2) (hdvd : p ∣ 2 ^ a + 1) (ha : ¬ Even a) :
    p % 8 = 1 ∨ p % 8 = 3 := by
  have : Fact p.Prime := ⟨hp⟩
  have h0 := (ZMod.natCast_eq_zero_iff (2 ^ a + 1) p).mpr hdvd
  push_cast at h0
  rcases Nat.even_or_odd' a with ⟨k, rfl | rfl⟩
  · exact absurd (even_two_mul k) ha
  · have hsq : IsSquare (-2 : ZMod p) := ⟨2 ^ (k + 1), by linear_combination (-2 : ZMod p) * h0⟩
    exact (ZMod.exists_sq_eq_neg_two_iff hp2).mp hsq

theorem no_dvd (p a : ℕ) (hp : p.Prime) (h8 : 8 ∣ 1 + p) : ¬ p ∣ 2 ^ a + 1 := by
  intro hdvd
  have : Fact p.Prime := ⟨hp⟩
  by_cases ha : Even a
  · obtain ⟨k, rfl⟩ := ha
    have h0 := (ZMod.natCast_eq_zero_iff (2 ^ (k + k) + 1) p).mpr hdvd
    push_cast at h0
    have hsq : IsSquare (-1 : ZMod p) := ⟨2 ^ k, by linear_combination (-1 : ZMod p) * h0⟩
    have h4 := ZMod.exists_sq_eq_neg_one_iff.mp hsq
    omega
  · have h := odd_case p a hp (by omega) hdvd ha
    omega

private lemma valuation_bound {p a : ℕ} (hp : p.Prime) (hd : p ∣ 2 ^ a + 1) (e : ℕ) :
    padicValNat 2 (p ^ e + 1) ≤ 2 := by
  by_contra! h
  have h8 : 8 ∣ p ^ e + 1 :=
    (Nat.pow_dvd_iff_le_padicValNat (k := 3) (by decide : 2 ≠ 1) (by positivity)).2 h
  have hz := (ZMod.natCast_eq_zero_iff _ 8).2 h8
  push_cast at hz
  have hne : (p : ZMod 8) + 1 ≠ 0 := by
    intro he
    refine no_dvd p a hp ?_ hd
    exact (ZMod.natCast_eq_zero_iff (1 + p) 8).1 (by push_cast; rw [add_comm]; exact he)
  obtain ⟨k, rfl | rfl⟩ := Nat.even_or_odd' e
  · rw [mul_comm 2 k, pow_mul] at hz
    exact (show ∀ y : ZMod 8, y ^ 2 + 1 ≠ 0 by decide) _ hz
  · rw [pow_succ, mul_comm 2 k, pow_mul] at hz
    exact (show ∀ x y : ZMod 8, x + 1 ≠ 0 → y ^ 2 * x + 1 ≠ 0 by decide) _ _ hne hz

end OMA.UnitaryValuationBudget

open OMA.UnitaryValuationBudget in
theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R3_H2_R14_H2_R3.H1 := by
  intro n hn
  let S := (2 ^ padicValNat 2 n + 1).primeFactors
  let f := fun p => padicValNat 2 (p ^ n.factorization p + 1)
  have hp := prod_eq_two_mul hn
  have hv := congrArg (fun m : ℕ => m.factorization 2) hp
  simp only [Nat.factorization_prod ((fun p _ => by positivity) : ∀ p ∈ n.primeFactors, 1 + p ^ n.factorization p ≠ 0),
    Finsupp.finsetSum_apply, Nat.factorization_mul (by decide : 2 ≠ 0) hn.2.ne',
    Finsupp.add_apply, Nat.factorization_def _ Nat.prime_two] at hv
  have ht : padicValNat 2 n ≤ ∑ p ∈ n.primeFactors, f p := by
    dsimp [f]
    simp only [add_comm 1] at hv
    omega
  rw [← n.primeFactors.sum_inter_add_sum_sdiff S] at ht
  have hb : (∑ p ∈ n.primeFactors ∩ S, f p) ≤ ∑ _p ∈ n.primeFactors ∩ S, 2 := by
    apply Finset.sum_le_sum
    intro p hp
    obtain ⟨_, hs⟩ := Finset.mem_inter.mp hp
    exact valuation_bound (Nat.prime_of_mem_primeFactors hs) (Nat.dvd_of_mem_primeFactors hs) _
  simp only [Finset.sum_const, smul_eq_mul] at hb
  have hc := Finset.card_le_card (Finset.inter_subset_right : n.primeFactors ∩ S ⊆ S)
  change padicValNat 2 n ≤ 2 * S.card + ∑ p ∈ n.primeFactors \ S, f p
  omega
