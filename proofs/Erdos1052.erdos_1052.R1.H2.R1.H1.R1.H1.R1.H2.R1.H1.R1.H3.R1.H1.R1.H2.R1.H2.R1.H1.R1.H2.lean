import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1
open List (not_mem_nil)
open Nat (mod_lt)
open Finset

/-! The exponent class 488 modulo 976 is impossible. Two simple prime factors contribute 11
R1.H2.R1.H1.R1.H2.R1.H4.R1.H4.R1.H2.R1.H3.R4. The binary Lucas checker is from
. Both certificates are checked here against the present branch. -/

namespace Exclude488
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1 (two_pow_add_one_dvd_of_odd_mul)

private theorem prime_of_cert (p a : ℕ) (L : List ℕ) :
    let power := Nat.binaryRec (motive := fun _ => ℕ) (1 % p)
      (fun b _ t => (if b then a * (t * t) else t * t) % p)
    (decide (1 < p) && (p - 1 == L.prod) && (power (p - 1) == 1) &&
      L.all (fun q => power ((p - 1) / q) != 1)) = true →
    (∀ q ∈ L, q.Prime) → p.Prime := by
  intro power hc hL
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, List.all_eq_true,
    bne_iff_ne, ne_eq] at hc
  obtain ⟨⟨⟨hp, hprod⟩, hfull⟩, hall⟩ := hc
  have cast_power (n : ℕ) : (power n : ZMod p) = (a : ZMod p) ^ n := by
    induction n using Nat.binaryRec with
    | zero => simp [power, Nat.binaryRec_zero, ZMod.natCast_mod]
    | bit b n ih =>
      unfold power
      rw [Nat.binaryRec_eq b n (Or.inl (by
        change ((1 % p) * (1 % p)) % p = 1 % p
        simpa only [one_mul] using (Nat.mul_mod 1 1 p).symm))]
      change (((if b then a * (power n * power n) else power n * power n) % p : ℕ) : ZMod p) =
        (a : ZMod p) ^ (n.bit b)
      rw [ZMod.natCast_mod]
      cases b
      · simp [Nat.bit, two_mul, pow_add, ih]
      · simp [Nat.bit, pow_add, ih, mul_comm, pow_mul, pow_two]
  have power_lt (n : ℕ) : power n < p := by
    induction n using Nat.binaryRec with
    | zero => exact mod_lt _ (by omega)
    | bit b n _ =>
      unfold power
      rw [Nat.binaryRec_eq b n (Or.inl (by
        change ((1 % p) * (1 % p)) % p = 1 % p
        simpa only [one_mul] using (Nat.mul_mod 1 1 p).symm))]
      exact mod_lt _ (by omega)
  apply lucas_primality p (a : ZMod p)
  · simpa only [hfull, Nat.cast_one] using (cast_power (p - 1)).symm
  · intro q hq hqd h
    rw [hprod] at hqd
    obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff hq.prime).1 hqd
    have hqx' : q = x := (Nat.prime_dvd_prime_iff_eq hq (hL x hx)).1 hqx
    subst hqx'
    have hcast : (power ((p - 1) / q) : ZMod p) = ((1 : ℕ) : ZMod p) := by
      rw [cast_power, h, Nat.cast_one]
    have hmod := (ZMod.natCast_eq_natCast_iff' _ _ _).1 hcast
    exact hall q hx (by simpa only [Nat.mod_eq_of_lt (power_lt _), Nat.mod_eq_of_lt hp] using hmod)

private theorem prime1035817877926014488587133818491976759389034764353 : Nat.Prime 1035817877926014488587133818491976759389034764353 := by
  apply prime_of_cert 1035817877926014488587133818491976759389034764353 3 [2, 2, 2, 2, 2, 2, 23, 29, 61, 40879, 23913791599, 406910649418155548474076559] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · apply prime_of_cert 23913791599 3 [2, 3, 97, 41088989] (by decide +kernel)
    intro q hq
    simp only [List.mem_cons, not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · apply prime_of_cert 41088989 2 [2, 2, 10272247] (by decide +kernel)
      intro q hq
      simp only [List.mem_cons, not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl
      · norm_num
      · norm_num
      · apply prime_of_cert 10272247 3 [2, 3, 83, 20627] (by decide +kernel)
        intro q hq
        simp only [List.mem_cons, not_mem_nil, or_false] at hq
        rcases hq with rfl | rfl | rfl | rfl
        · norm_num
        · norm_num
        · norm_num
        · norm_num
  · apply prime_of_cert 406910649418155548474076559 3 [2, 3, 3, 19, 30003977429, 39654649898881] (by decide +kernel)
    intro q hq
    simp only [List.mem_cons, not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · apply prime_of_cert 30003977429 2 [2, 2, 107, 1051, 66701] (by decide +kernel)
      intro q hq
      simp only [List.mem_cons, not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      · norm_num
      · norm_num
      · norm_num
      · norm_num
      · norm_num
    · apply prime_of_cert 39654649898881 11 [2, 2, 2, 2, 2, 2, 2, 3, 5, 17, 103, 11795239] (by decide +kernel)
      intro q hq
      simp only [List.mem_cons, not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · norm_num
      · norm_num
      · norm_num
      · norm_num
      · norm_num
      · norm_num
      · norm_num
      · norm_num
      · norm_num
      · norm_num
      · norm_num
      · apply prime_of_cert 11795239 6 [2, 3, 3, 7, 13, 19, 379] (by decide +kernel)
        intro q hq
        simp only [List.mem_cons, not_mem_nil, or_false] at hq
        rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · norm_num
        · norm_num
        · norm_num
        · norm_num
        · norm_num
        · norm_num
        · norm_num

private theorem prime172636312987669081431188969748662793231505794059 : Nat.Prime 172636312987669081431188969748662793231505794059 := by
  apply prime_of_cert 172636312987669081431188969748662793231505794059 2 [2, 571, 151170151477818810360060393825449030850705599] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · norm_num
  · norm_num
  · apply prime_of_cert 151170151477818810360060393825449030850705599 11 [2, 7, 11, 981624360245576690649742817048370330199387] (by decide +kernel)
    intro q hq
    simp only [List.mem_cons, not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · apply prime_of_cert 981624360245576690649742817048370330199387 2 [2, 3, 103, 1567, 29039512946627, 34905874893880942231853] (by decide +kernel)
      intro q hq
      simp only [List.mem_cons, not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
      · norm_num
      · norm_num
      · norm_num
      · norm_num
      · apply prime_of_cert 29039512946627 2 [2, 7, 13, 13, 7043, 1742677] (by decide +kernel)
        intro q hq
        simp only [List.mem_cons, not_mem_nil, or_false] at hq
        rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
        · norm_num
        · norm_num
        · norm_num
        · norm_num
        · norm_num
        · norm_num
      · apply prime_of_cert 34905874893880942231853 2 [2, 2, 11, 13, 22739, 20327, 132025508897] (by decide +kernel)
        intro q hq
        simp only [List.mem_cons, not_mem_nil, or_false] at hq
        rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · norm_num
        · norm_num
        · norm_num
        · norm_num
        · norm_num
        · norm_num
        · apply prime_of_cert 132025508897 3 [2, 2, 2, 2, 2, 43, 1187, 80833] (by decide +kernel)
          intro q hq
          simp only [List.mem_cons, not_mem_nil, or_false] at hq
          rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
          · norm_num
          · norm_num
          · norm_num
          · norm_num
          · norm_num
          · norm_num
          · norm_num
          · norm_num

/-- A prime factor of the seed 2^488 + 1. -/
abbrev seedPrime : ℕ := 1035817877926014488587133818491976759389034764353

/-- The prime (seedPrime + 1) / 6. -/
abbrev successorPrime : ℕ := 172636312987669081431188969748662793231505794059

/-- For any unitary-perfect number in the residue class, at least one of five
specified odd primes divides it to the second power. -/
theorem repeated_of_residue {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hr : padicValNat 2 n % 976 = 488) :
    ∃ p ∈ ({11, 43, 257, seedPrime, successorPrime} : Finset ℕ), p.Prime ∧ p^2 ∣ n := by
  let candidates : Finset ℕ := {11, 43, 257, seedPrime, successorPrime}
  have hP : Nat.Prime seedPrime := prime1035817877926014488587133818491976759389034764353
  have hQ : Nat.Prime successorPrime := prime172636312987669081431188969748662793231505794059
  by_contra absent
  have simple {p : ℕ} (mem : p ∈ candidates) (hp : Nat.Prime p) (hd : p ∣ n) :
      n.factorization p = 1 := by
    have pos := hp.factorization_pos_of_dvd hn.2.ne' hd
    have small : ¬ 2 ≤ n.factorization p := fun h =>
      absent ⟨p, mem, hp, (hp.pow_dvd_iff_le_factorization hn.2.ne').2 h⟩
    omega
  have component {p d : ℕ} (hp : p.Prime) (hd : p ∣ n) (odd : d.Coprime 2)
      (divides : d ∣ 1 + p^n.factorization p) : d ∣ n := by
    apply odd.dvd_of_dvd_mul_left
    rw [← OMA.R_Erdos1052_erdos_1052_R1.prod_eq_two_mul hn]
    exact divides.trans (dvd_prod_of_mem _ (Nat.mem_primeFactors.2 ⟨hp,hd,hn.2.ne'⟩))
  have two : 2 ∣ n := by
    by_contra missing
    rw [padicValNat.eq_zero_of_not_dvd missing] at hr
    exact (by decide : (0 : ℕ) % 976 ≠ 488) hr
  rw [← Nat.factorization_def n Nat.prime_two] at hr
  have seed := two_pow_add_one_dvd_of_odd_mul (d := 488) hr
  have fromSeed {d : ℕ} (odd : d.Coprime 2) (hd : d ∣ 2^488 + 1) : d ∣ n := by
    apply component Nat.prime_two two odd
    rw [Nat.add_comm]
    exact hd.trans seed
  have fromSimple {p d : ℕ} (mem : p ∈ candidates) (hp : Nat.Prime p) (hd : p ∣ n)
      (odd : d.Coprime 2) (divides : d ∣ 1 + p) : d ∣ n := by
    apply component hp hd odd
    rwa [simple mem hp hd, pow_one]
  have dP : seedPrime ∣ n := fromSeed (by decide) (by decide +kernel)
  have d257 : 257 ∣ n := fromSeed (by decide) (by decide +kernel)
  have dQ : successorPrime ∣ n := fromSimple (by decide) hP dP (by decide) (by decide)
  have d43 : 43 ∣ n := fromSimple (by decide) (by norm_num) d257 (by decide) (by decide)
  have subset : ({successorPrime, 43} : Finset ℕ) ⊆ n.primeFactors := by
    intro p hp
    simp only [mem_insert, mem_singleton] at hp
    rcases hp with rfl | rfl
    · exact Nat.mem_primeFactors.2 ⟨hQ,dQ,hn.2.ne'⟩
    · exact Nat.mem_primeFactors.2 ⟨by norm_num,d43,hn.2.ne'⟩
  have pair := prod_dvd_prod_of_subset _ _ (fun p => 1 + p ^ n.factorization p) subset
  rw [OMA.R_Erdos1052_erdos_1052_R1.prod_eq_two_mul hn,
    prod_pair (by decide : successorPrime ≠ 43)] at pair
  rw [simple (p := successorPrime) (by decide) hQ dQ,
    simple (p := 43) (by decide) (by norm_num) d43, pow_one, pow_one] at pair
  exact absent ⟨11, by decide, by norm_num, (by decide : Nat.Coprime (11^2) 2).dvd_of_dvd_mul_left
    ((by decide : 11 ^ 2 ∣ (1 + successorPrime) * (1 + 43)).trans pair)⟩

end Exclude488

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1.H2 := by
  refine ⟨0, ?_⟩
  intro n hn hu _ _ _ _ _ _ hr _ _ _
  obtain ⟨p, hp, prime, square⟩ := Exclude488.repeated_of_residue hn hr
  have n2 : p ≠ 2 := by
    rintro rfl
    exact (by decide : (2 : ℕ) ∉ {11, 43, 257, Exclude488.seedPrime, Exclude488.successorPrime}) hp
  have eq := (hu p).1 ⟨prime, n2, square⟩
  subst p
  exact ((by decide : (3 : ℕ) ∉ {11, 43, 257, Exclude488.seedPrime, Exclude488.successorPrime}) hp).elim
