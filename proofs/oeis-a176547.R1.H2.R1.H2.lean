import OMAReductions.R_oeis_a176547_R1_H2_R1

-- Step oeis-a176547.R1.H2.R1.H2: prime exponents up to 1000.

private lemma npd {P : Prop} {n d : ℕ} (hd : d ∣ n := by decide) (hd1 : 1 < d := by norm_num)
    (hdn : d < n := by decide) (h : n.Prime := by assumption) : P := by
  exfalso
  rcases h.eq_one_or_self_of_dvd d hd with rfl | rfl
  · omega
  · exact lt_irrefl d hdn

set_option maxRecDepth 10000 in
theorem OMA.solution : OMA.R_oeis_a176547_R1_H2_R1.H2 := by
  intro p hp1000 hpPrime hpMod hpMersenne
  have hp : p = 1 ∨ p = 37 ∨ p = 73 ∨ p = 109 ∨ p = 145 ∨ p = 181 ∨
      p = 217 ∨ p = 253 ∨ p = 289 ∨ p = 325 ∨ p = 361 ∨ p = 397 ∨
      p = 433 ∨ p = 469 ∨ p = 505 ∨ p = 541 ∨ p = 577 ∨ p = 613 ∨
      p = 649 ∨ p = 685 ∨ p = 721 ∨ p = 757 ∨ p = 793 ∨ p = 829 ∨
      p = 865 ∨ p = 901 ∨ p = 937 ∨ p = 973 := by omega
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl
  all_goals try norm_num at hpPrime
  exacts [npd (n := mersenne 37) (d := 223), npd (n := mersenne 73) (d := 439), npd (n := mersenne 109) (d := 745988807), npd (n := mersenne 181) (d := 43441), npd (n := mersenne 397) (d := 2383), npd (n := mersenne 433) (d := 22086765417396827057), npd (n := mersenne 541) (d := 4312790327), npd (n := mersenne 577) (d := 3463), npd (n := mersenne 613) (d := 44599476833089207), npd (n := mersenne 757) (d := 9815263), npd (n := mersenne 829) (d := 72953), npd (n := mersenne 937) (d := 28111)]
