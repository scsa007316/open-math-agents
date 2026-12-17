import OMAReductions.R_Erdos1052_erdos_1052_R4_H1_R3_H3_R1_H2_R2_H2_R1

-- Step Erdos1052.erdos_1052.R4.H1.R3.H3.R1.H2.R2.H2.R1.H1: hypothesis H1 of reduction Erdos1052.erdos_1052.R4.H1.R3.H3.R1.H2.R2.H2.R1
-- H1 has the same text as hypothesis H2 of reduction Erdos1052.erdos_1052.R2.H1.R2.H1.R4.H2.R1.H2.R1, proved on main.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/Erdos1052.erdos_1052.R2.H1.R2.H1.R4.H2.R1.H2.R1.H2.lean

namespace OMA.UPFinTK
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

end OMA.UPFinTK

namespace OMA.UPFin
open Finset

theorem pow_bound (t : ℚ) (h0 : 0 ≤ t) (h1 : t ≤ 1) :
    ∀ n : ℕ, (1 + t) ^ n ≤ 1 + (2 ^ n - 1) * t := by
  intro n
  induction n with
  | zero => simp
  | succ n ih =>
    have h2 : (1 : ℚ) ≤ 2 ^ n := one_le_pow₀ (by norm_num)
    rw [pow_succ, pow_succ]
    have hA : 0 ≤ 1 + t := by linarith
    calc (1 + t) ^ n * (1 + t) ≤ (1 + (2 ^ n - 1) * t) * (1 + t) :=
          mul_le_mul_of_nonneg_right ih hA
      _ ≤ 1 + (2 ^ n * 2 - 1) * t := by
          nlinarith [mul_nonneg (sub_nonneg.mpr h2) (mul_nonneg h0 (sub_nonneg.mpr h1))]

/-- Sets of `k` positive integers `x` with `∏ (x+1)/x = r`. -/
def F (k : ℕ) (r : ℚ) : Set (Finset ℕ) :=
  {s | s.card = k ∧ (∀ x ∈ s, 0 < x) ∧ ∏ x ∈ s, ((x : ℚ) + 1) / x = r}

theorem factor_le {a b : ℕ} (ha : 0 < a) (hab : a ≤ b) :
    ((b : ℚ) + 1) / b ≤ ((a : ℚ) + 1) / a := by
  have ha' : (0 : ℚ) < a := by exact_mod_cast ha
  have hb' : (0 : ℚ) < b := by exact_mod_cast (lt_of_lt_of_le ha hab)
  have hab' : (a : ℚ) ≤ b := by exact_mod_cast hab
  rw [div_le_div_iff₀ hb' ha']
  nlinarith

theorem factor_ge_one {x : ℕ} (hx : 0 < x) : (1 : ℚ) ≤ ((x : ℚ) + 1) / x := by
  have hx' : (0 : ℚ) < x := by exact_mod_cast hx
  rw [le_div_iff₀ hx']
  linarith

theorem F_finite : ∀ (k : ℕ) (r : ℚ), (F k r).Finite := by
  intro k
  induction k with
  | zero =>
    intro r
    apply Set.Finite.subset (Set.finite_singleton (∅ : Finset ℕ))
    intro s hs
    exact Finset.card_eq_zero.mp hs.1
  | succ k ih =>
    intro r
    set X : ℕ := ⌈((2 : ℚ) ^ (k + 1) - 1) / (r - 1)⌉₊ with hX
    apply Set.Finite.subset (Set.Finite.biUnion (Set.finite_Iic X)
      (fun m _ => Set.Finite.image (fun t => insert m t) (ih (r * m / (m + 1)))))
    intro s hs
    obtain ⟨hcard, hpos, hprod⟩ := hs
    have hne : s.Nonempty := by
      rw [← Finset.card_pos, hcard]; omega
    set m := s.min' hne with hm
    have hms : m ∈ s := Finset.min'_mem s hne
    have hmpos : 0 < m := hpos m hms
    have hmQ : (0 : ℚ) < m := by exact_mod_cast hmpos
    have hmin : ∀ x ∈ s, m ≤ x := fun x hx => Finset.min'_le s x hx
    set t := s.erase m with ht
    have hins : insert m t = s := Finset.insert_erase hms
    have htcard : t.card = k := by
      rw [ht, Finset.card_erase_of_mem hms, hcard]; rfl
    have hsplit : ∏ x ∈ s, ((x : ℚ) + 1) / x =
        (((m : ℚ) + 1) / m) * ∏ x ∈ t, ((x : ℚ) + 1) / x :=
      (Finset.mul_prod_erase s _ hms).symm
    have htprod : ∏ x ∈ t, ((x : ℚ) + 1) / x = r * m / (m + 1) := by
      rw [hsplit] at hprod
      have h1 : ((m : ℚ) + 1) ≠ 0 := by positivity
      field_simp
      rw [← hprod]
      field_simp
    have hmemt : t ∈ F k (r * m / (m + 1)) :=
      ⟨htcard, fun x hx => hpos x (Finset.mem_of_mem_erase hx), htprod⟩
    simp only [Set.mem_iUnion, Set.mem_image]
    refine ⟨m, ?_, t, hmemt, hins⟩
    -- bound on m
    have hge1 : (1 : ℚ) ≤ ∏ x ∈ t, ((x : ℚ) + 1) / x :=
      Finset.one_le_prod (fun x hx => factor_ge_one (hpos x (Finset.mem_of_mem_erase hx)))
    have hfm : ((m : ℚ) + 1) / m = 1 + 1 / m := by field_simp
    have hr1 : 1 < r := by
      rw [← hprod, hsplit]
      have : (1 : ℚ) < ((m : ℚ) + 1) / m := by
        rw [lt_div_iff₀ hmQ]; linarith
      nlinarith
    have hup : r ≤ (((m : ℚ) + 1) / m) ^ (k + 1) := by
      rw [← hprod, ← hcard]
      rw [← Finset.prod_const]
      exact Finset.prod_le_prod (fun x hx => by positivity)
        (fun x hx => factor_le hmpos (hmin x hx))
    have hinv0 : (0 : ℚ) ≤ 1 / m := by positivity
    have hinv1 : (1 : ℚ) / m ≤ 1 := by
      rw [div_le_one hmQ]; exact_mod_cast hmpos
    have hpb := pow_bound (1 / m) hinv0 hinv1 (k + 1)
    rw [hfm] at hup
    have hkey : (r - 1) * m ≤ 2 ^ (k + 1) - 1 := by
      have h3 : r - 1 ≤ (2 ^ (k + 1) - 1) * (1 / m) := by linarith
      have h4 := mul_le_mul_of_nonneg_right h3 hmQ.le
      rw [mul_assoc, one_div, inv_mul_cancel₀ hmQ.ne', mul_one] at h4
      exact h4
    have hmle : (m : ℚ) ≤ ((2 : ℚ) ^ (k + 1) - 1) / (r - 1) := by
      rw [le_div_iff₀ (by linarith)]; linarith
    show m ≤ X
    exact Nat.cast_le.mp (hmle.trans (Nat.le_ceil _))

end OMA.UPFin

namespace OMA.UPFin
open Finset

theorem up_mem {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n) :
    n.primeFactors.image (fun p => p ^ n.factorization p) ∈ F n.primeFactors.card 2 ∧
    ∏ x ∈ n.primeFactors.image (fun p => p ^ n.factorization p), x = n := by
  have hn0 : n ≠ 0 := h.2.ne'
  have hinj : Set.InjOn (fun p => p ^ n.factorization p) (n.primeFactors : Set ℕ) := by
    intro p hp q hq hpq
    have hp' : p ∈ n.primeFactors := hp
    have hq' : q ∈ n.primeFactors := hq
    have hpp := Nat.prime_of_mem_primeFactors hp'
    have hqp := Nat.prime_of_mem_primeFactors hq'
    have hep : 0 < n.factorization p :=
      hpp.factorization_pos_of_dvd hn0 (Nat.dvd_of_mem_primeFactors hp')
    have hd : p ∣ q ^ n.factorization q := by
      have : p ∣ p ^ n.factorization p := dvd_pow_self p hep.ne'
      simpa [hpq] using this
    exact (Nat.prime_dvd_prime_iff_eq hpp hqp).mp (hpp.dvd_of_dvd_pow hd)
  have hn_eq : ∏ p ∈ n.primeFactors, p ^ n.factorization p = n :=
    (Nat.prod_primeFactors_pow_factorization hn0).symm
  refine ⟨⟨Finset.card_image_of_injOn hinj, ?_, ?_⟩, ?_⟩
  · intro x hx
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hx
    exact pow_pos (Nat.prime_of_mem_primeFactors hp).pos _
  · rw [Finset.prod_image hinj]
    have hprod := OMA.UPFinTK.prod_eq_two_mul h
    rw [Finset.prod_div_distrib]
    have hnum : ∏ p ∈ n.primeFactors, (((p ^ n.factorization p : ℕ) : ℚ) + 1) = (2 * n : ℚ) := by
      have h' : ∏ p ∈ n.primeFactors, (p ^ n.factorization p + 1) = 2 * n := by
        simpa [add_comm] using hprod
      exact_mod_cast h'
    have hden : ∏ p ∈ n.primeFactors, ((p ^ n.factorization p : ℕ) : ℚ) = (n : ℚ) := by
      exact_mod_cast hn_eq
    rw [hnum, hden]
    have hnQ : (n : ℚ) ≠ 0 := by exact_mod_cast hn0
    field_simp
  · rw [Finset.prod_image hinj, hn_eq]

theorem fin_card (K : ℕ) :
    {n : ℕ | Erdos1052.IsUnitaryPerfect n ∧ n.primeFactors.card ≤ K}.Finite := by
  apply ((Set.finite_Iic K).biUnion
    (fun k _ => (F_finite k 2).image (fun s => ∏ x ∈ s, x))).subset
  rintro n ⟨hn, hc⟩
  simp only [Set.mem_iUnion, Set.mem_image]
  obtain ⟨hF, hP⟩ := up_mem hn
  exact ⟨n.primeFactors.card, hc, _, hF, hP⟩

theorem bound : ∀ K : ℕ, ∃ N : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    n.primeFactors.card ≤ K → n ≤ N := by
  intro K
  obtain ⟨N, hN⟩ := (fin_card K).bddAbove
  exact ⟨N, fun n hn hc => hN ⟨hn, hc⟩⟩

end OMA.UPFin

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R4_H1_R3_H3_R1_H2_R2_H2_R1.H1 :=
  OMA.UPFin.bound
