import OMAReductions.R_oeis_a096659_R1

-- Step oeis-a096659.R1.H1: hypothesis H1 of reduction oeis-a096659.R1
-- For each n = 1..20 an explicit constant C (the least one) makes x^2 + (2n-1)x + C prime for all
-- x <= n; every value is below 1700 and is checked prime by norm_num.

theorem OMA.solution : OMA.R_oeis_a096659_R1.H1 := by
  intro n hn1 hn20
  interval_cases n <;> [use 3; use 3; use 5; use 23; use 31; use 47; use 59; use 13; use 29; use 17; use 37; use 23; use 47; use 73; use 251; use 281; use 313; use 347; use 383; use 421]
  all_goals intro x hx; interval_cases x <;> norm_num
