import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1
open Nat

-- Step Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H4.R1.H4.R1.H2.R1.H2.R1.H1.R1.H2.R1.H1.R1.H1.R1.H2
/-!
The divisor 179130288069377 of 23^128 + 1 was located with FactorDB.
The successors of 5 and the certified divisor both supply a factor of 3,
contrary to uniqueness in the unitary balance.
-/

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (facts prime_dvd_prime_pow kernel_balance_one five_dvd_two_pow_add_one)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1 (simple_of_unique_repeated)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1 (natCast_ne_one_zmod dvd_one_add_pow_of_eq)

set_option maxHeartbeats 1700000 in
private theorem primeSeed23 : Nat.Prime 179130288069377 := by
  refine lucas_primality 179130288069377 (3 : ZMod 179130288069377) ?_ (fun r hr hd => ?_)
  · rw [show 179130288069377 - 1 = 179130288069376 from by norm_num]; reduce_mod_char
  · have hfac : 179130288069377 - 1 = [2 ^ 8, 7 ^ 1, 3313 ^ 1, 3919 ^ 1, 7699 ^ 1].prod := by norm_num
    rw [hfac] at hd
    obtain ⟨x, hx, hrx⟩ := (Prime.dvd_prod_iff hr.prime).1 hd
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl
    all_goals
      have h1 := (Nat.prime_dvd_prime_iff_eq hr (by norm_num)).1 (hr.dvd_of_dvd_pow hrx)
      subst h1
      reduce_mod_char
      decide

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.H2 := by
  refine ⟨0, ?_⟩
  intro n hn hs he _ _ ha _ _ _ _
  exfalso
  obtain ⟨h23, hSimple⟩ := simple_of_unique_repeated hn.2.ne' hs
  have h23P : 23 ∈ n.primeFactors := mem_primeFactors.2 ⟨by decide, h23, hn.2.ne'⟩
  obtain ⟨hP, hE⟩ := kernel_balance_one hn h23P (by decide) hSimple
  obtain ⟨_, hRoot2, hUnique, _, _, _, hSeed, _⟩ :=
    facts hP (prime_dvd_prime_pow (e := n.factorization 23) (by decide : Nat.Prime 23)) hE
  have hd := dvd_one_add_pow_of_eq (q := 179130288069377) (b := 23) (d := 128) (by norm_num)
    (by push_cast; reduce_mod_char) he
  have hq := hSeed 179130288069377 primeSeed23 (by decide) (by decide) hd
  have h5 := hRoot2 5 (by norm_num) (by decide) (by decide) (five_dvd_two_pow_add_one ha)
  exact (by decide : (179130288069377 : ℕ) ≠ 5)
    (hUnique 3 (by norm_num) (by decide) (by decide) 179130288069377 hq 5 h5 (by norm_num) (by norm_num))
