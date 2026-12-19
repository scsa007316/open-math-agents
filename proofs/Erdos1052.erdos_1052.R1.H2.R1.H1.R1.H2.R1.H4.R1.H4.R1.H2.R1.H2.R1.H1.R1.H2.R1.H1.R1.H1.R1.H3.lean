import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1
open Nat
open Finset

-- Step Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H4.R1.H4.R1.H2.R1.H2.R1.H1.R1.H2.R1.H1.R1.H1.R1.H3
/-!
The divisor 2309192848273921 of 23^256 + 1 was located with FactorDB.
The successors of 103 and the certified divisor both supply a factor of 13,
contrary to uniqueness in the unitary balance.
-/

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (facts prime_dvd_prime_pow kernel_balance_one)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1 (simple_of_unique_repeated)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1 (natCast_ne_one_zmod dvd_one_add_pow_of_eq)

set_option maxHeartbeats 1700000 in
private theorem primeSeed23 : Nat.Prime 2309192848273921 := by
  refine lucas_primality 2309192848273921 (17 : ZMod 2309192848273921) ?_ (fun r hr hd => ?_)
  · rw [show 2309192848273921 - 1 = 2309192848273920 from by norm_num]; reduce_mod_char
  · have hfac : 2309192848273921 - 1 = [2 ^ 9, 3 ^ 1, 5 ^ 1, 7 ^ 1, 1297 ^ 1, 1381 ^ 1, 23981 ^ 1].prod := by norm_num
    rw [hfac] at hd
    obtain ⟨x, hx, hrx⟩ := (Prime.dvd_prod_iff hr.prime).1 hd
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals
      have h1 := (Nat.prime_dvd_prime_iff_eq hr (by norm_num)).1 (hr.dvd_of_dvd_pow hrx)
      subst h1
      reduce_mod_char
      decide

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.H3 := by
  refine ⟨0, ?_⟩
  intro n hn hs he _ _ _ hCore _ _ _
  exfalso
  obtain ⟨h23, hSimple⟩ := simple_of_unique_repeated hn.2.ne' hs
  have h23P : 23 ∈ n.primeFactors := mem_primeFactors.2 ⟨by decide, h23, hn.2.ne'⟩
  obtain ⟨hP, hE⟩ := kernel_balance_one hn h23P (by decide) hSimple
  have h103 : 103 ∈ (n.primeFactors.erase 2).filter (fun q => ¬ q ∈ ({23} : Finset ℕ)) :=
    mem_filter.2 ⟨mem_erase.2 ⟨by decide, mem_primeFactors.2
      ⟨by norm_num, hCore 103 (by simp), hn.2.ne'⟩⟩, by simp⟩
  obtain ⟨_, _, hUnique, _, _, _, hSeed, _⟩ :=
    facts hP (prime_dvd_prime_pow (e := n.factorization 23) (by decide : Nat.Prime 23)) hE
  have hd := dvd_one_add_pow_of_eq (q := 2309192848273921) (b := 23) (d := 256) (by norm_num)
    (by push_cast; reduce_mod_char) he
  have hq := hSeed 2309192848273921 primeSeed23 (by decide) (by decide) hd
  exact (by decide : (2309192848273921 : ℕ) ≠ 103)
    (hUnique 13 (by norm_num) (by decide) (by decide) 2309192848273921 hq 103 h103 (by norm_num) (by norm_num))
