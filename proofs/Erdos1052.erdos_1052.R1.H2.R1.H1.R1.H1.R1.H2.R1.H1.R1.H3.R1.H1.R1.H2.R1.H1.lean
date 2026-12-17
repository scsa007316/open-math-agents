import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1
import Mathlib.NumberTheory.LucasPrimality
import Mathlib.Tactic.NormNum.Prime

/-! The prime 25342605037666235678081 divides 2^472 + 1. Its successor
forces both 29 and 73, and the latter forces 37 and then 19.
Thus 5 divides the successors of two distinct simple primes, contradicting
uniqueness in the unitary divisor sum. The two Lucas certificates below
verify the large prime using the factorization of its predecessor. -/

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (facts prime_dvd_prime_pow kernel_balance_one)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1 (two_pow_add_one_dvd_of_odd_mul)

-- shorter proof of `prime_seed` adapted from merged proofs/Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H2.R1.H1.R1.H3.R4.H1.R1.H1.R1.H1.lean
def Pm (a m : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 1
  | f + 1, e => if e = 0 then 1 else Pm a m f (e / 2) ^ 2 * a ^ (e % 2) % m

theorem PmOk (a m : ℕ) : ∀ f e, e < 2 ^ f → Pm a m f e % m = a ^ e % m := by
  intro f
  induction f with
  | zero => intro e h; simp at h; simp [h, Pm]
  | succ f ih =>
    intro e h
    rw [Pm]
    split_ifs with h0
    · simp [h0]
    rw [Nat.mod_mod, Nat.mul_mod, Nat.pow_mod (Pm a m f (e / 2)), ih _ (by rw [pow_succ] at h; omega),
      ← Nat.pow_mod, ← Nat.mul_mod, ← pow_mul, ← pow_add, Nat.div_add_mod']

-- Lucas test with kernel-computed powers, replacing the per-factor reduce_mod_char proofs.
theorem Luc (p a : ℕ) (l : List ℕ) (e : p - 1 = l.prod) (hl : ∀ q ∈ l, q.Prime)
    (h : Pm a p p (p - 1) % p = 1 ∧ ∀ q ∈ l, Pm a p p ((p - 1) / q) % p ≠ 1) : p.Prime := by
  have hp : p ≠ 1 := by rintro rfl; have := h.1; omega
  have k : ∀ n ≤ p, ((a : ZMod p) ^ n = 1 ↔ Pm a p p n % p = 1) := by
    intro n hn
    rw [PmOk a p p n (by have : p < 2 ^ p := Nat.lt_two_pow_self; omega), ← Nat.one_mod_eq_one.2 hp,
      ← ZMod.natCast_eq_natCast_iff']
    simp
  refine lucas_primality p a ((k _ (by omega)).2 h.1) fun q hq hd => ?_
  rw [e] at hd
  obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff hq.prime).1 hd
  rw [(Nat.prime_dvd_prime_iff_eq hq (hl x hx)).1 hqx, Ne, k _ ((Nat.div_le_self _ _).trans (by omega))]
  exact h.2 x hx


theorem prime_231388057 : Nat.Prime 231388057 := Luc _ 5 [2, 2, 2, 3, 3, 3, 1071241] (by norm_num) (by norm_num) (by decide +kernel)

theorem prime_seed : Nat.Prime 25342605037666235678081 := Luc _ 3 [2, 2, 2, 2, 2, 2, 2, 5, 59, 41771, 69439, 231388057] (by norm_num) (by simp [prime_231388057] <;> norm_num) (by decide +kernel)

private theorem impossible_seed {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hrepeated : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 3)
    (he : n.factorization 3 = 11) (hclass : padicValNat 2 n % 944 = 472) : False := by
  classical
  have hn : n ≠ 0 := h.2.ne'
  have hsimple : ∀ r ∈ n.primeFactors, r ≠ 2 → r ≠ 3 → n.factorization r = 1 := by
    intro r hr hodd hthree
    have hp := Nat.prime_of_mem_primeFactors hr
    have hpos := hp.factorization_pos_of_dvd hn (Nat.dvd_of_mem_primeFactors hr)
    have hlt : ¬ 2 ≤ n.factorization r := fun h2 =>
      hthree ((hrepeated r).mp ⟨hp, hodd, (hp.pow_dvd_iff_le_factorization hn).mpr h2⟩)
    omega
  have h3n : 3 ∣ n := Nat.dvd_of_factorization_pos (by omega)
  have h3pf := Nat.mem_primeFactors.mpr ⟨Nat.prime_three, h3n, hn⟩
  obtain ⟨hP, hbalance⟩ := kernel_balance_one h h3pf (by norm_num) hsimple
  rw [he, Nat.factorization_def n Nat.prime_two] at hbalance
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ 11 → c ∈ ({3} : Finset ℕ) :=
    prime_dvd_prime_pow Nat.prime_three
  obtain ⟨succ_mem, root_mem, unique, _⟩ := facts hP hK hbalance
  have hd := two_pow_add_one_dvd_of_odd_mul (d := 472) hclass
  have hroot := root_mem 25342605037666235678081 prime_seed (by decide) (by decide)
    (dvd_trans (show 25342605037666235678081 ∣ (2:ℕ)^472+1 by decide +kernel) hd)
  have h29 := succ_mem 29 (by norm_num) (by decide) (by decide) _ hroot (by decide +kernel)
  have h73 := succ_mem 73 (by norm_num) (by decide) (by decide) _ hroot (by decide +kernel)
  have h37 := succ_mem 37 (by norm_num) (by decide) (by decide) _ h73 (by decide)
  have h19 := succ_mem 19 (by norm_num) (by decide) (by decide) _ h37 (by decide)
  exact (by decide : (19:ℕ) ≠ 29)
    (unique 5 (by norm_num) (by decide) (by decide) _ h19 _ h29 (by decide) (by decide))

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1.H1 := by
  refine ⟨0, ?_⟩
  intro n h hr he _ _ _ hclass _ _ _
  exact (impossible_seed h hr he hclass).elim

