import OMAReductions.R_Erdos699_erdos_699_R3_H1_R1

/-!
# A prime in every interval (N, 12N/11] for N at least 8000

This proves hypothesis H2 of the reduction Erdos699.erdos_699.R3.H1.R1 (reduction by
`goldjoshua81-dev`). It reuses the Chebyshev weight machinery of the parent file
Erdos699.erdos_699.R3 (bootstrap rounds, Lucas certificates, prime chains), opened with
`open private`. New here: one more lower and one more upper bootstrap round for psi
(L = 0.955147, U = 1.03849, ratio below 12/11), the large range N at least 2^40 by the
psi minus theta bound, and a Lucas-certified chain of primes with ratio 12/11 below 2^40.
-/

namespace S94E699
open Real Finset E699N3 E699Luc
open private Weights Runs fW mkW posW negW evN loopAll LB UB S rr rt gainR errR KW absW sumN hR chainR lucOK primeB from OMAReductions.R_Erdos699_erdos_699_R3

theorem s94rt_1 : rt 1 = 1000 := by decide +kernel
theorem s94rt_10 : rt 10 = 3162 := by decide +kernel
theorem s94rt_13 : rt 13 = 3605 := by decide +kernel
theorem s94rt_14 : rt 14 = 3741 := by decide +kernel
theorem s94rt_15 : rt 15 = 3872 := by decide +kernel
theorem s94rt_17 : rt 17 = 4123 := by decide +kernel
theorem s94rt_19 : rt 19 = 4358 := by decide +kernel
theorem s94rt_20 : rt 20 = 4472 := by decide +kernel
theorem s94rt_23 : rt 23 = 4795 := by decide +kernel
theorem s94rt_24 : rt 24 = 4898 := by decide +kernel
theorem s94rt_35 : rt 35 = 5916 := by decide +kernel
theorem s94rt_36 : rt 36 = 6000 := by decide +kernel
theorem s94rt_37 : rt 37 = 6082 := by decide +kernel
theorem s94rt_41 : rt 41 = 6403 := by decide +kernel
theorem s94rt_47 : rt 47 = 6855 := by decide +kernel
theorem s94rt_48 : rt 48 = 6928 := by decide +kernel
theorem s94rt_53 : rt 53 = 7280 := by decide +kernel
theorem s94rt_54 : rt 54 = 7348 := by decide +kernel
theorem s94rt_55 : rt 55 = 7416 := by decide +kernel
theorem s94rt_60 : rt 60 = 7745 := by decide +kernel
theorem s94rt_61 : rt 61 = 7810 := by decide +kernel
theorem s94rt_79 : rt 79 = 8888 := by decide +kernel
theorem s94rt_83 : rt 83 = 9110 := by decide +kernel
theorem s94rt_84 : rt 84 = 9165 := by decide +kernel
theorem s94rt_88 : rt 88 = 9380 := by decide +kernel
theorem s94rt_90 : rt 90 = 9486 := by decide +kernel
theorem s94rt_100 : rt 100 = 10000 := by decide +kernel
theorem s94rt_101 : rt 101 = 10049 := by decide +kernel
theorem s94rt_103 : rt 103 = 10148 := by decide +kernel
theorem s94rt_120 : rt 120 = 10954 := by decide +kernel
theorem s94rt_126 : rt 126 = 11224 := by decide +kernel
theorem s94rt_139 : rt 139 = 11789 := by decide +kernel
theorem s94rt_140 : rt 140 = 11832 := by decide +kernel
theorem s94rt_144 : rt 144 = 12000 := by decide +kernel
theorem s94rt_167 : rt 167 = 12922 := by decide +kernel
theorem s94rt_169 : rt 169 = 13000 := by decide +kernel
theorem s94rt_173 : rt 173 = 13152 := by decide +kernel
theorem s94rt_179 : rt 179 = 13379 := by decide +kernel
theorem s94rt_193 : rt 193 = 13892 := by decide +kernel
theorem s94rt_200 : rt 200 = 14142 := by decide +kernel

theorem s94glue {f : ℕ → Bool} {a b c : ℕ} (h₁ : ∀ k, a ≤ k → k < b → f k = true)
    (h₂ : ∀ k, b ≤ k → k < c → f k = true) : ∀ k, a ≤ k → k < c → f k = true := by
  intro k hak hkc
  by_cases hb : k < b
  · exact h₁ k hak hb
  · exact h₂ k (by omega) hkc

private def L2_p : List (ℕ × ℕ) := [(1, 6), (6, 6), (10, 2), (14, 2), (15, 4), (20, 2), (21, 6), (33, 6), (35, 6), (36, 2), (44, 4), (55, 4), (60, 2), (77, 2), (84, 5), (90, 7), (110, 6), (126, 4), (154, 4), (198, 8), (210, 12), (308, 2), (315, 6), (330, 1), (462, 1), (660, 6), (693, 5), (770, 8), (924, 2), (1155, 14), (1260, 3), (1980, 7), (2772, 9), (4620, 6), (6930, 8), (13860, 17)]
private def L2_n : List (ℕ × ℕ) := [(2, 6), (3, 6), (5, 6), (7, 6), (11, 6), (12, 2), (18, 6), (28, 2), (30, 6), (42, 8), (45, 2), (66, 6), (70, 4), (105, 10), (132, 3), (140, 2), (165, 4), (180, 3), (220, 6), (231, 4), (252, 3), (385, 8), (396, 3), (420, 1), (630, 9), (990, 12), (1386, 12), (2310, 11), (3465, 5)]
private def WL2 : Weights := mkW L2_p L2_n
private def RL2 : Runs := [(10, 13, 4), (14, 17, 4), (15, 17, 2), (20, 41, 2), (24, 41, 2), (48, 53, 2), (54, 61, 2), (54, 83, 2), (54, 103, 2), (55, 83, 2), (84, 103, 1), (90, 103, 3), (120, 139, 1), (120, 173, 1), (120, 193, 2), (140, 167, 2), (140, 169, 1), (140, 173, 1), (140, 179, 4)]

theorem WL2_pos : ∀ p ∈ WL2, 1 ≤ p.1 := by decide +kernel
theorem WL2_dvd : ∀ p ∈ WL2, p.1 ∣ 13860 := by decide +kernel
theorem WL2_mean : fW WL2 13860 = 0 := by rw [WL2, fW_mkW]; decide +kernel
theorem RL2_ok : ∀ r ∈ RL2, 1 ≤ r.1 ∧ r.1 ≤ r.2.1 := by decide +kernel

private def L2_f : ℕ → Bool := fun k => Nat.ble (evN L2_p k) (6 + evN L2_n k)
private theorem ls (f : ℕ → Bool) (n a : ℕ) (h : loopAll f n a = true := by decide +kernel) :
    ∀ k, a ≤ k → k < a + n → f k = true := loopAll_sound f n a h

private def L2_c0 := ls L2_f 99 0
private def L2_c1 := ls L2_f 99 99
private def L2_c2 := ls L2_f 99 198
private def L2_c3 := ls L2_f 99 297
private def L2_c4 := ls L2_f 99 396
private def L2_c5 := ls L2_f 99 495
private def L2_c6 := ls L2_f 99 594
private def L2_c7 := ls L2_f 99 693
private def L2_c8 := ls L2_f 99 792
private def L2_c9 := ls L2_f 99 891
private def L2_c10 := ls L2_f 99 990
private def L2_c11 := ls L2_f 99 1089
private def L2_c12 := ls L2_f 99 1188
private def L2_c13 := ls L2_f 99 1287
private def L2_c14 := ls L2_f 99 1386
private def L2_c15 := ls L2_f 99 1485
private def L2_c16 := ls L2_f 99 1584
private def L2_c17 := ls L2_f 99 1683
private def L2_c18 := ls L2_f 99 1782
private def L2_c19 := ls L2_f 99 1881
private def L2_c20 := ls L2_f 99 1980
private def L2_c21 := ls L2_f 99 2079
private def L2_c22 := ls L2_f 99 2178
private def L2_c23 := ls L2_f 99 2277
private def L2_c24 := ls L2_f 99 2376
private def L2_c25 := ls L2_f 99 2475
private def L2_c26 := ls L2_f 99 2574
private def L2_c27 := ls L2_f 99 2673
private def L2_c28 := ls L2_f 99 2772
private def L2_c29 := ls L2_f 99 2871
private def L2_c30 := ls L2_f 99 2970
private def L2_c31 := ls L2_f 99 3069
private def L2_c32 := ls L2_f 99 3168
private def L2_c33 := ls L2_f 99 3267
private def L2_c34 := ls L2_f 99 3366
private def L2_c35 := ls L2_f 99 3465
private def L2_c36 := ls L2_f 99 3564
private def L2_c37 := ls L2_f 99 3663
private def L2_c38 := ls L2_f 99 3762
private def L2_c39 := ls L2_f 99 3861
private def L2_c40 := ls L2_f 99 3960
private def L2_c41 := ls L2_f 99 4059
private def L2_c42 := ls L2_f 99 4158
private def L2_c43 := ls L2_f 99 4257
private def L2_c44 := ls L2_f 99 4356
private def L2_c45 := ls L2_f 99 4455
private def L2_c46 := ls L2_f 99 4554
private def L2_c47 := ls L2_f 99 4653
private def L2_c48 := ls L2_f 99 4752
private def L2_c49 := ls L2_f 99 4851
private def L2_c50 := ls L2_f 99 4950
private def L2_c51 := ls L2_f 99 5049
private def L2_c52 := ls L2_f 99 5148
private def L2_c53 := ls L2_f 99 5247
private def L2_c54 := ls L2_f 99 5346
private def L2_c55 := ls L2_f 99 5445
private def L2_c56 := ls L2_f 99 5544
private def L2_c57 := ls L2_f 99 5643
private def L2_c58 := ls L2_f 99 5742
private def L2_c59 := ls L2_f 99 5841
private def L2_c60 := ls L2_f 99 5940
private def L2_c61 := ls L2_f 99 6039
private def L2_c62 := ls L2_f 99 6138
private def L2_c63 := ls L2_f 99 6237
private def L2_c64 := ls L2_f 99 6336
private def L2_c65 := ls L2_f 99 6435
private def L2_c66 := ls L2_f 99 6534
private def L2_c67 := ls L2_f 99 6633
private def L2_c68 := ls L2_f 99 6732
private def L2_c69 := ls L2_f 99 6831
private def L2_c70 := ls L2_f 99 6930
private def L2_c71 := ls L2_f 99 7029
private def L2_c72 := ls L2_f 99 7128
private def L2_c73 := ls L2_f 99 7227
private def L2_c74 := ls L2_f 99 7326
private def L2_c75 := ls L2_f 99 7425
private def L2_c76 := ls L2_f 99 7524
private def L2_c77 := ls L2_f 99 7623
private def L2_c78 := ls L2_f 99 7722
private def L2_c79 := ls L2_f 99 7821
private def L2_c80 := ls L2_f 99 7920
private def L2_c81 := ls L2_f 99 8019
private def L2_c82 := ls L2_f 99 8118
private def L2_c83 := ls L2_f 99 8217
private def L2_c84 := ls L2_f 99 8316
private def L2_c85 := ls L2_f 99 8415
private def L2_c86 := ls L2_f 99 8514
private def L2_c87 := ls L2_f 99 8613
private def L2_c88 := ls L2_f 99 8712
private def L2_c89 := ls L2_f 99 8811
private def L2_c90 := ls L2_f 99 8910
private def L2_c91 := ls L2_f 99 9009
private def L2_c92 := ls L2_f 99 9108
private def L2_c93 := ls L2_f 99 9207
private def L2_c94 := ls L2_f 99 9306
private def L2_c95 := ls L2_f 99 9405
private def L2_c96 := ls L2_f 99 9504
private def L2_c97 := ls L2_f 99 9603
private def L2_c98 := ls L2_f 99 9702
private def L2_c99 := ls L2_f 99 9801
private def L2_c100 := ls L2_f 99 9900
private def L2_c101 := ls L2_f 99 9999
private def L2_c102 := ls L2_f 99 10098
private def L2_c103 := ls L2_f 99 10197
private def L2_c104 := ls L2_f 99 10296
private def L2_c105 := ls L2_f 99 10395
private def L2_c106 := ls L2_f 99 10494
private def L2_c107 := ls L2_f 99 10593
private def L2_c108 := ls L2_f 99 10692
private def L2_c109 := ls L2_f 99 10791
private def L2_c110 := ls L2_f 99 10890
private def L2_c111 := ls L2_f 99 10989
private def L2_c112 := ls L2_f 99 11088
private def L2_c113 := ls L2_f 99 11187
private def L2_c114 := ls L2_f 99 11286
private def L2_c115 := ls L2_f 99 11385
private def L2_c116 := ls L2_f 99 11484
private def L2_c117 := ls L2_f 99 11583
private def L2_c118 := ls L2_f 99 11682
private def L2_c119 := ls L2_f 99 11781
private def L2_c120 := ls L2_f 99 11880
private def L2_c121 := ls L2_f 99 11979
private def L2_c122 := ls L2_f 99 12078
private def L2_c123 := ls L2_f 99 12177
private def L2_c124 := ls L2_f 99 12276
private def L2_c125 := ls L2_f 99 12375
private def L2_c126 := ls L2_f 99 12474
private def L2_c127 := ls L2_f 99 12573
private def L2_c128 := ls L2_f 99 12672
private def L2_c129 := ls L2_f 99 12771
private def L2_c130 := ls L2_f 99 12870
private def L2_c131 := ls L2_f 99 12969
private def L2_c132 := ls L2_f 99 13068
private def L2_c133 := ls L2_f 99 13167
private def L2_c134 := ls L2_f 99 13266
private def L2_c135 := ls L2_f 99 13365
private def L2_c136 := ls L2_f 99 13464
private def L2_c137 := ls L2_f 99 13563
private def L2_c138 := ls L2_f 99 13662
private def L2_c139 := ls L2_f 99 13761
theorem L2_per : ∀ k < 13860, fW WL2 k ≤ 6 := by
  intro k hk
  have key : Nat.ble (evN L2_p k) (6 + evN L2_n k) = true := (s94glue (s94glue (s94glue (s94glue (s94glue (s94glue (s94glue (s94glue L2_c0 L2_c1) L2_c2) (s94glue L2_c3 L2_c4)) (s94glue (s94glue L2_c5 L2_c6) (s94glue L2_c7 L2_c8))) (s94glue (s94glue (s94glue (s94glue L2_c9 L2_c10) L2_c11) (s94glue L2_c12 L2_c13)) (s94glue (s94glue L2_c14 L2_c15) (s94glue L2_c16 L2_c17)))) (s94glue (s94glue (s94glue (s94glue (s94glue L2_c18 L2_c19) L2_c20) (s94glue L2_c21 L2_c22)) (s94glue (s94glue L2_c23 L2_c24) (s94glue L2_c25 L2_c26))) (s94glue (s94glue (s94glue L2_c27 L2_c28) (s94glue L2_c29 L2_c30)) (s94glue (s94glue L2_c31 L2_c32) (s94glue L2_c33 L2_c34))))) (s94glue (s94glue (s94glue (s94glue (s94glue (s94glue L2_c35 L2_c36) L2_c37) (s94glue L2_c38 L2_c39)) (s94glue (s94glue L2_c40 L2_c41) (s94glue L2_c42 L2_c43))) (s94glue (s94glue (s94glue (s94glue L2_c44 L2_c45) L2_c46) (s94glue L2_c47 L2_c48)) (s94glue (s94glue L2_c49 L2_c50) (s94glue L2_c51 L2_c52)))) (s94glue (s94glue (s94glue (s94glue (s94glue L2_c53 L2_c54) L2_c55) (s94glue L2_c56 L2_c57)) (s94glue (s94glue L2_c58 L2_c59) (s94glue L2_c60 L2_c61))) (s94glue (s94glue (s94glue L2_c62 L2_c63) (s94glue L2_c64 L2_c65)) (s94glue (s94glue L2_c66 L2_c67) (s94glue L2_c68 L2_c69)))))) (s94glue (s94glue (s94glue (s94glue (s94glue (s94glue (s94glue L2_c70 L2_c71) L2_c72) (s94glue L2_c73 L2_c74)) (s94glue (s94glue L2_c75 L2_c76) (s94glue L2_c77 L2_c78))) (s94glue (s94glue (s94glue (s94glue L2_c79 L2_c80) L2_c81) (s94glue L2_c82 L2_c83)) (s94glue (s94glue L2_c84 L2_c85) (s94glue L2_c86 L2_c87)))) (s94glue (s94glue (s94glue (s94glue (s94glue L2_c88 L2_c89) L2_c90) (s94glue L2_c91 L2_c92)) (s94glue (s94glue L2_c93 L2_c94) (s94glue L2_c95 L2_c96))) (s94glue (s94glue (s94glue L2_c97 L2_c98) (s94glue L2_c99 L2_c100)) (s94glue (s94glue L2_c101 L2_c102) (s94glue L2_c103 L2_c104))))) (s94glue (s94glue (s94glue (s94glue (s94glue (s94glue L2_c105 L2_c106) L2_c107) (s94glue L2_c108 L2_c109)) (s94glue (s94glue L2_c110 L2_c111) (s94glue L2_c112 L2_c113))) (s94glue (s94glue (s94glue (s94glue L2_c114 L2_c115) L2_c116) (s94glue L2_c117 L2_c118)) (s94glue (s94glue L2_c119 L2_c120) (s94glue L2_c121 L2_c122)))) (s94glue (s94glue (s94glue (s94glue (s94glue L2_c123 L2_c124) L2_c125) (s94glue L2_c126 L2_c127)) (s94glue (s94glue L2_c128 L2_c129) (s94glue L2_c130 L2_c131))) (s94glue (s94glue (s94glue L2_c132 L2_c133) (s94glue L2_c134 L2_c135)) (s94glue (s94glue L2_c136 L2_c137) (s94glue L2_c138 L2_c139))))))) k (Nat.zero_le _) (by omega)
  rw [Nat.ble_eq] at key
  rw [WL2, fW_mkW]
  omega

theorem RL2_B : ∀ r ∈ RL2, r.2.1 ≤ 193 := by decide +kernel
private def L2_g : ℕ → Bool := fun k => decide (fW WL2 k + hR RL2 k ≤ 6)
private def L2_sm0 := ls L2_g 24 1
private def L2_sm1 := ls L2_g 24 25
private def L2_sm2 := ls L2_g 24 49
private def L2_sm3 := ls L2_g 24 73
private def L2_sm4 := ls L2_g 24 97
private def L2_sm5 := ls L2_g 24 121
private def L2_sm6 := ls L2_g 24 145
private def L2_sm7 := ls L2_g 24 169
theorem L2_small : ∀ k < 193, 1 ≤ k → fW WL2 k + hR RL2 k ≤ 6 :=
  fun k hk h1 => of_decide_eq_true ((s94glue (s94glue (s94glue L2_sm0 L2_sm1) (s94glue L2_sm2 L2_sm3)) (s94glue (s94glue L2_sm4 L2_sm5) (s94glue L2_sm6 L2_sm7))) k h1 (by omega))

theorem L2_pt : ∀ k, 1 ≤ k → fW WL2 k + hR RL2 k ≤ 6 :=
  lower_pt WL2 RL2 6 13860 193 (by norm_num) WL2_dvd WL2_mean RL2_B L2_small L2_per

set_option maxRecDepth 20000 in
theorem L2_KW : ((5517930296547 : ℝ) / 1000000000000) ≤ KW WL2 := by
  simp only [WL2, L2_p, L2_n, mkW, posW, negW, List.map_cons, List.map_nil, List.cons_append, List.nil_append, KW]
  push_cast
  simp only [Real.log_one, lg_4, lg_6, lg_9, lg_10, lg_12, lg_14, lg_15, lg_18, lg_20, lg_21, lg_22, lg_28, lg_30, lg_33, lg_35, lg_36, lg_42, lg_44, lg_45, lg_55, lg_60, lg_63, lg_66, lg_70, lg_77, lg_84, lg_90, lg_99, lg_105, lg_110, lg_126, lg_132, lg_140, lg_154, lg_165, lg_180, lg_198, lg_210, lg_220, lg_231, lg_252, lg_308, lg_315, lg_330, lg_385, lg_396, lg_420, lg_462, lg_495, lg_630, lg_660, lg_693, lg_770, lg_924, lg_990, lg_1155, lg_1260, lg_1386, lg_1540, lg_1980, lg_2310, lg_2772, lg_3465, lg_4620, lg_6930, lg_13860]
  linarith [log2_lo', log2_hi', log3_lo, log3_hi, log5_lo, log5_hi, log7_lo, log7_hi, log11_lo, log11_hi]

theorem L2_abs : absW WL2 ≤ 357 := by
  rw [WL2, absW_mkW]; norm_num [sumN, L2_p, L2_n]

theorem LB_L2 : LB ((955147 : ℝ) / 1000000) ((989 : ℝ) / 1) :=
  lower_round WL2 RL2 6 13860 (by norm_num) (by norm_num) WL2_pos WL2_dvd WL2_mean RL2_ok L2_pt
    (G := (gainR ((950833 : ℝ) / 1000000) ((65269 : ℝ) / 62500) RL2)) (E := (errR ((950833 : ℝ) / 1000000) ((339 : ℝ) / 1) ((539 : ℝ) / 1) RL2)) L2_KW L2_abs (SR_ge RL2 RL2_ok (L := ((950833 : ℝ) / 1000000)) (U := ((65269 : ℝ) / 62500)) (eL := ((339 : ℝ) / 1)) (eU := ((539 : ℝ) / 1)) (by norm_num) (by norm_num) (by norm_num) (by norm_num) LB_L1 UB_U1)
    (by norm_num [gainR, errR, RL2, rr, s94rt_1, s94rt_10, s94rt_13, s94rt_14, s94rt_15, s94rt_17, s94rt_19, s94rt_20, s94rt_23, s94rt_24, s94rt_35, s94rt_36, s94rt_37, s94rt_41, s94rt_47, s94rt_48, s94rt_53, s94rt_54, s94rt_55, s94rt_60, s94rt_61, s94rt_79, s94rt_83, s94rt_84, s94rt_88, s94rt_90, s94rt_100, s94rt_101, s94rt_103, s94rt_120, s94rt_126, s94rt_139, s94rt_140, s94rt_144, s94rt_167, s94rt_169, s94rt_173, s94rt_179, s94rt_193, s94rt_200])
    (by norm_num [gainR, errR, RL2, rr, s94rt_1, s94rt_10, s94rt_13, s94rt_14, s94rt_15, s94rt_17, s94rt_19, s94rt_20, s94rt_23, s94rt_24, s94rt_35, s94rt_36, s94rt_37, s94rt_41, s94rt_47, s94rt_48, s94rt_53, s94rt_54, s94rt_55, s94rt_60, s94rt_61, s94rt_79, s94rt_83, s94rt_84, s94rt_88, s94rt_90, s94rt_100, s94rt_101, s94rt_103, s94rt_120, s94rt_126, s94rt_139, s94rt_140, s94rt_144, s94rt_167, s94rt_169, s94rt_173, s94rt_179, s94rt_193, s94rt_200])

private def U2_p : List (ℕ × ℕ) := [(1, 2), (6, 2), (10, 2), (14, 2), (15, 2), (21, 2), (22, 2), (35, 1), (55, 1), (90, 2), (210, 5), (220, 2), (252, 1), (308, 1), (315, 1), (330, 4), (396, 3), (462, 4), (495, 3), (693, 3), (770, 4), (1155, 4), (1260, 1), (1980, 2)]
private def U2_n : List (ℕ × ℕ) := [(2, 2), (3, 2), (5, 2), (7, 2), (11, 2), (18, 1), (20, 1), (30, 4), (36, 1), (42, 4), (44, 1), (45, 1), (63, 2), (70, 3), (105, 3), (110, 3), (132, 2), (154, 2), (165, 1), (198, 1), (231, 5), (385, 2), (420, 2), (630, 1), (660, 3), (990, 4), (1386, 1), (1540, 2), (2310, 3), (3465, 2), (6930, 2), (13860, 6)]
private def WU2 : Weights := mkW U2_p U2_n
private def RU2 : Runs := [(13, 35, 1), (13, 126, 1), (17, 144, 1), (19, 88, 1), (23, 60, 1), (23, 200, 1), (37, 126, 1), (47, 100, 1), (47, 120, 1), (79, 126, 1), (101, 126, 2)]

theorem WU2_pos : ∀ p ∈ WU2, 1 ≤ p.1 := by decide +kernel
theorem WU2_dvd : ∀ p ∈ WU2, p.1 ∣ 13860 := by decide +kernel
theorem WU2_mean : fW WU2 13860 = 0 := by rw [WU2, fW_mkW]; decide +kernel
theorem RU2_ok : ∀ r ∈ RU2, 1 ≤ r.1 ∧ r.1 ≤ r.2.1 := by decide +kernel

private def U2_f : ℕ → Bool := fun k => Nat.ble (evN U2_n k) (evN U2_p k)
private def U2_c0 := ls U2_f 99 0
private def U2_c1 := ls U2_f 99 99
private def U2_c2 := ls U2_f 99 198
private def U2_c3 := ls U2_f 99 297
private def U2_c4 := ls U2_f 99 396
private def U2_c5 := ls U2_f 99 495
private def U2_c6 := ls U2_f 99 594
private def U2_c7 := ls U2_f 99 693
private def U2_c8 := ls U2_f 99 792
private def U2_c9 := ls U2_f 99 891
private def U2_c10 := ls U2_f 99 990
private def U2_c11 := ls U2_f 99 1089
private def U2_c12 := ls U2_f 99 1188
private def U2_c13 := ls U2_f 99 1287
private def U2_c14 := ls U2_f 99 1386
private def U2_c15 := ls U2_f 99 1485
private def U2_c16 := ls U2_f 99 1584
private def U2_c17 := ls U2_f 99 1683
private def U2_c18 := ls U2_f 99 1782
private def U2_c19 := ls U2_f 99 1881
private def U2_c20 := ls U2_f 99 1980
private def U2_c21 := ls U2_f 99 2079
private def U2_c22 := ls U2_f 99 2178
private def U2_c23 := ls U2_f 99 2277
private def U2_c24 := ls U2_f 99 2376
private def U2_c25 := ls U2_f 99 2475
private def U2_c26 := ls U2_f 99 2574
private def U2_c27 := ls U2_f 99 2673
private def U2_c28 := ls U2_f 99 2772
private def U2_c29 := ls U2_f 99 2871
private def U2_c30 := ls U2_f 99 2970
private def U2_c31 := ls U2_f 99 3069
private def U2_c32 := ls U2_f 99 3168
private def U2_c33 := ls U2_f 99 3267
private def U2_c34 := ls U2_f 99 3366
private def U2_c35 := ls U2_f 99 3465
private def U2_c36 := ls U2_f 99 3564
private def U2_c37 := ls U2_f 99 3663
private def U2_c38 := ls U2_f 99 3762
private def U2_c39 := ls U2_f 99 3861
private def U2_c40 := ls U2_f 99 3960
private def U2_c41 := ls U2_f 99 4059
private def U2_c42 := ls U2_f 99 4158
private def U2_c43 := ls U2_f 99 4257
private def U2_c44 := ls U2_f 99 4356
private def U2_c45 := ls U2_f 99 4455
private def U2_c46 := ls U2_f 99 4554
private def U2_c47 := ls U2_f 99 4653
private def U2_c48 := ls U2_f 99 4752
private def U2_c49 := ls U2_f 99 4851
private def U2_c50 := ls U2_f 99 4950
private def U2_c51 := ls U2_f 99 5049
private def U2_c52 := ls U2_f 99 5148
private def U2_c53 := ls U2_f 99 5247
private def U2_c54 := ls U2_f 99 5346
private def U2_c55 := ls U2_f 99 5445
private def U2_c56 := ls U2_f 99 5544
private def U2_c57 := ls U2_f 99 5643
private def U2_c58 := ls U2_f 99 5742
private def U2_c59 := ls U2_f 99 5841
private def U2_c60 := ls U2_f 99 5940
private def U2_c61 := ls U2_f 99 6039
private def U2_c62 := ls U2_f 99 6138
private def U2_c63 := ls U2_f 99 6237
private def U2_c64 := ls U2_f 99 6336
private def U2_c65 := ls U2_f 99 6435
private def U2_c66 := ls U2_f 99 6534
private def U2_c67 := ls U2_f 99 6633
private def U2_c68 := ls U2_f 99 6732
private def U2_c69 := ls U2_f 99 6831
private def U2_c70 := ls U2_f 99 6930
private def U2_c71 := ls U2_f 99 7029
private def U2_c72 := ls U2_f 99 7128
private def U2_c73 := ls U2_f 99 7227
private def U2_c74 := ls U2_f 99 7326
private def U2_c75 := ls U2_f 99 7425
private def U2_c76 := ls U2_f 99 7524
private def U2_c77 := ls U2_f 99 7623
private def U2_c78 := ls U2_f 99 7722
private def U2_c79 := ls U2_f 99 7821
private def U2_c80 := ls U2_f 99 7920
private def U2_c81 := ls U2_f 99 8019
private def U2_c82 := ls U2_f 99 8118
private def U2_c83 := ls U2_f 99 8217
private def U2_c84 := ls U2_f 99 8316
private def U2_c85 := ls U2_f 99 8415
private def U2_c86 := ls U2_f 99 8514
private def U2_c87 := ls U2_f 99 8613
private def U2_c88 := ls U2_f 99 8712
private def U2_c89 := ls U2_f 99 8811
private def U2_c90 := ls U2_f 99 8910
private def U2_c91 := ls U2_f 99 9009
private def U2_c92 := ls U2_f 99 9108
private def U2_c93 := ls U2_f 99 9207
private def U2_c94 := ls U2_f 99 9306
private def U2_c95 := ls U2_f 99 9405
private def U2_c96 := ls U2_f 99 9504
private def U2_c97 := ls U2_f 99 9603
private def U2_c98 := ls U2_f 99 9702
private def U2_c99 := ls U2_f 99 9801
private def U2_c100 := ls U2_f 99 9900
private def U2_c101 := ls U2_f 99 9999
private def U2_c102 := ls U2_f 99 10098
private def U2_c103 := ls U2_f 99 10197
private def U2_c104 := ls U2_f 99 10296
private def U2_c105 := ls U2_f 99 10395
private def U2_c106 := ls U2_f 99 10494
private def U2_c107 := ls U2_f 99 10593
private def U2_c108 := ls U2_f 99 10692
private def U2_c109 := ls U2_f 99 10791
private def U2_c110 := ls U2_f 99 10890
private def U2_c111 := ls U2_f 99 10989
private def U2_c112 := ls U2_f 99 11088
private def U2_c113 := ls U2_f 99 11187
private def U2_c114 := ls U2_f 99 11286
private def U2_c115 := ls U2_f 99 11385
private def U2_c116 := ls U2_f 99 11484
private def U2_c117 := ls U2_f 99 11583
private def U2_c118 := ls U2_f 99 11682
private def U2_c119 := ls U2_f 99 11781
private def U2_c120 := ls U2_f 99 11880
private def U2_c121 := ls U2_f 99 11979
private def U2_c122 := ls U2_f 99 12078
private def U2_c123 := ls U2_f 99 12177
private def U2_c124 := ls U2_f 99 12276
private def U2_c125 := ls U2_f 99 12375
private def U2_c126 := ls U2_f 99 12474
private def U2_c127 := ls U2_f 99 12573
private def U2_c128 := ls U2_f 99 12672
private def U2_c129 := ls U2_f 99 12771
private def U2_c130 := ls U2_f 99 12870
private def U2_c131 := ls U2_f 99 12969
private def U2_c132 := ls U2_f 99 13068
private def U2_c133 := ls U2_f 99 13167
private def U2_c134 := ls U2_f 99 13266
private def U2_c135 := ls U2_f 99 13365
private def U2_c136 := ls U2_f 99 13464
private def U2_c137 := ls U2_f 99 13563
private def U2_c138 := ls U2_f 99 13662
private def U2_c139 := ls U2_f 99 13761
theorem U2_per : ∀ k < 13860, 0 ≤ fW WU2 k := by
  intro k hk
  have key : Nat.ble (evN U2_n k) (evN U2_p k) = true := (s94glue (s94glue (s94glue (s94glue (s94glue (s94glue (s94glue (s94glue U2_c0 U2_c1) U2_c2) (s94glue U2_c3 U2_c4)) (s94glue (s94glue U2_c5 U2_c6) (s94glue U2_c7 U2_c8))) (s94glue (s94glue (s94glue (s94glue U2_c9 U2_c10) U2_c11) (s94glue U2_c12 U2_c13)) (s94glue (s94glue U2_c14 U2_c15) (s94glue U2_c16 U2_c17)))) (s94glue (s94glue (s94glue (s94glue (s94glue U2_c18 U2_c19) U2_c20) (s94glue U2_c21 U2_c22)) (s94glue (s94glue U2_c23 U2_c24) (s94glue U2_c25 U2_c26))) (s94glue (s94glue (s94glue U2_c27 U2_c28) (s94glue U2_c29 U2_c30)) (s94glue (s94glue U2_c31 U2_c32) (s94glue U2_c33 U2_c34))))) (s94glue (s94glue (s94glue (s94glue (s94glue (s94glue U2_c35 U2_c36) U2_c37) (s94glue U2_c38 U2_c39)) (s94glue (s94glue U2_c40 U2_c41) (s94glue U2_c42 U2_c43))) (s94glue (s94glue (s94glue (s94glue U2_c44 U2_c45) U2_c46) (s94glue U2_c47 U2_c48)) (s94glue (s94glue U2_c49 U2_c50) (s94glue U2_c51 U2_c52)))) (s94glue (s94glue (s94glue (s94glue (s94glue U2_c53 U2_c54) U2_c55) (s94glue U2_c56 U2_c57)) (s94glue (s94glue U2_c58 U2_c59) (s94glue U2_c60 U2_c61))) (s94glue (s94glue (s94glue U2_c62 U2_c63) (s94glue U2_c64 U2_c65)) (s94glue (s94glue U2_c66 U2_c67) (s94glue U2_c68 U2_c69)))))) (s94glue (s94glue (s94glue (s94glue (s94glue (s94glue (s94glue U2_c70 U2_c71) U2_c72) (s94glue U2_c73 U2_c74)) (s94glue (s94glue U2_c75 U2_c76) (s94glue U2_c77 U2_c78))) (s94glue (s94glue (s94glue (s94glue U2_c79 U2_c80) U2_c81) (s94glue U2_c82 U2_c83)) (s94glue (s94glue U2_c84 U2_c85) (s94glue U2_c86 U2_c87)))) (s94glue (s94glue (s94glue (s94glue (s94glue U2_c88 U2_c89) U2_c90) (s94glue U2_c91 U2_c92)) (s94glue (s94glue U2_c93 U2_c94) (s94glue U2_c95 U2_c96))) (s94glue (s94glue (s94glue U2_c97 U2_c98) (s94glue U2_c99 U2_c100)) (s94glue (s94glue U2_c101 U2_c102) (s94glue U2_c103 U2_c104))))) (s94glue (s94glue (s94glue (s94glue (s94glue (s94glue U2_c105 U2_c106) U2_c107) (s94glue U2_c108 U2_c109)) (s94glue (s94glue U2_c110 U2_c111) (s94glue U2_c112 U2_c113))) (s94glue (s94glue (s94glue (s94glue U2_c114 U2_c115) U2_c116) (s94glue U2_c117 U2_c118)) (s94glue (s94glue U2_c119 U2_c120) (s94glue U2_c121 U2_c122)))) (s94glue (s94glue (s94glue (s94glue (s94glue U2_c123 U2_c124) U2_c125) (s94glue U2_c126 U2_c127)) (s94glue (s94glue U2_c128 U2_c129) (s94glue U2_c130 U2_c131))) (s94glue (s94glue (s94glue U2_c132 U2_c133) (s94glue U2_c134 U2_c135)) (s94glue (s94glue U2_c136 U2_c137) (s94glue U2_c138 U2_c139))))))) k (Nat.zero_le _) (by omega)
  rw [Nat.ble_eq] at key
  rw [WU2, fW_mkW]
  omega

theorem U2_B : ∀ r ∈ (((1, 36, 2) :: RU2) : Runs), r.2.1 ≤ 200 := by decide +kernel
private def U2_g : ℕ → Bool := fun k => decide (hR ((1, 36, 2) :: RU2) k ≤ fW WU2 k)
private def U2_sm0 := ls U2_g 25 1
private def U2_sm1 := ls U2_g 25 26
private def U2_sm2 := ls U2_g 25 51
private def U2_sm3 := ls U2_g 25 76
private def U2_sm4 := ls U2_g 25 101
private def U2_sm5 := ls U2_g 25 126
private def U2_sm6 := ls U2_g 25 151
private def U2_sm7 := ls U2_g 24 176
theorem U2_small : ∀ k < 200, 1 ≤ k → hR ((1, 36, 2) :: RU2) k ≤ fW WU2 k :=
  fun k hk h1 => of_decide_eq_true ((s94glue (s94glue (s94glue U2_sm0 U2_sm1) (s94glue U2_sm2 U2_sm3)) (s94glue (s94glue U2_sm4 U2_sm5) (s94glue U2_sm6 U2_sm7))) k h1 (by omega))

theorem U2_pt : ∀ k, 1 ≤ k → hR ((1, 36, 2) :: RU2) k ≤ fW WU2 k :=
  upper_pt WU2 ((1, 36, 2) :: RU2) 13860 200 (by norm_num) WU2_dvd WU2_mean U2_B U2_small U2_per

set_option maxRecDepth 20000 in
theorem U2_KW : KW WU2 ≤ ((2321037212073 : ℝ) / 1000000000000) := by
  simp only [WU2, U2_p, U2_n, mkW, posW, negW, List.map_cons, List.map_nil, List.cons_append, List.nil_append, KW]
  push_cast
  simp only [Real.log_one, lg_4, lg_6, lg_9, lg_10, lg_12, lg_14, lg_15, lg_18, lg_20, lg_21, lg_22, lg_28, lg_30, lg_33, lg_35, lg_36, lg_42, lg_44, lg_45, lg_55, lg_60, lg_63, lg_66, lg_70, lg_77, lg_84, lg_90, lg_99, lg_105, lg_110, lg_126, lg_132, lg_140, lg_154, lg_165, lg_180, lg_198, lg_210, lg_220, lg_231, lg_252, lg_308, lg_315, lg_330, lg_385, lg_396, lg_420, lg_462, lg_495, lg_630, lg_660, lg_693, lg_770, lg_924, lg_990, lg_1155, lg_1260, lg_1386, lg_1540, lg_1980, lg_2310, lg_2772, lg_3465, lg_4620, lg_6930, lg_13860]
  linarith [log2_lo', log2_hi', log3_lo, log3_hi, log5_lo, log5_hi, log7_lo, log7_hi, log11_lo, log11_hi]

theorem U2_abs : absW WU2 ≤ 129 := by
  rw [WU2, absW_mkW]; norm_num [sumN, U2_p, U2_n]

theorem UB_U2 : UB ((103849 : ℝ) / 100000) ((1841 : ℝ) / 1) :=
  upper_round WU2 RU2 2 13860 36 (by norm_num) (by norm_num) (by norm_num) WU2_pos WU2_dvd WU2_mean RU2_ok U2_pt
    (G := (gainR ((955147 : ℝ) / 1000000) ((65269 : ℝ) / 62500) RU2)) (E := (errR ((955147 : ℝ) / 1000000) ((989 : ℝ) / 1) ((539 : ℝ) / 1) RU2)) U2_KW U2_abs (SR_ge RU2 RU2_ok (L := ((955147 : ℝ) / 1000000)) (U := ((65269 : ℝ) / 62500)) (eL := ((989 : ℝ) / 1)) (eU := ((539 : ℝ) / 1)) (by norm_num) (by norm_num) (by norm_num) (by norm_num) LB_L2 UB_U1)
    (by norm_num [gainR, errR, RU2, rr, s94rt_1, s94rt_10, s94rt_13, s94rt_14, s94rt_15, s94rt_17, s94rt_19, s94rt_20, s94rt_23, s94rt_24, s94rt_35, s94rt_36, s94rt_37, s94rt_41, s94rt_47, s94rt_48, s94rt_53, s94rt_54, s94rt_55, s94rt_60, s94rt_61, s94rt_79, s94rt_83, s94rt_84, s94rt_88, s94rt_90, s94rt_100, s94rt_101, s94rt_103, s94rt_120, s94rt_126, s94rt_139, s94rt_140, s94rt_144, s94rt_167, s94rt_169, s94rt_173, s94rt_179, s94rt_193, s94rt_200])
    (by norm_num [gainR, errR, RU2, rr, s94rt_1, s94rt_10, s94rt_13, s94rt_14, s94rt_15, s94rt_17, s94rt_19, s94rt_20, s94rt_23, s94rt_24, s94rt_35, s94rt_36, s94rt_37, s94rt_41, s94rt_47, s94rt_48, s94rt_53, s94rt_54, s94rt_55, s94rt_60, s94rt_61, s94rt_79, s94rt_83, s94rt_84, s94rt_88, s94rt_90, s94rt_100, s94rt_101, s94rt_103, s94rt_120, s94rt_126, s94rt_139, s94rt_140, s94rt_144, s94rt_167, s94rt_169, s94rt_173, s94rt_179, s94rt_193, s94rt_200])
    (by norm_num) (by norm_num)

private def smallC12 : List ℕ := [235723]

private def smallC12_ok : smallC12.all primeB = true := by decide +kernel

theorem smallC12_prime : ∀ p ∈ smallC12, p.Prime :=
  fun p hp => primeB_sound (List.all_eq_true.1 smallC12_ok p hp)

theorem lucOf {l : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ)}
    (h : l.all (fun t => lucOK t.1 t.2.1 t.2.2.1 t.2.2.2.1 t.2.2.2.2.1 t.2.2.2.2.2) = true) :
    ∀ p ∈ l.map (·.1), p.Prime := by
  intro p hp
  obtain ⟨t, ht, rfl⟩ := List.mem_map.1 hp
  exact lucOK_sound (List.all_eq_true.1 h t ht)

theorem primeApp {l₁ l₂ : List ℕ} (h₁ : ∀ p ∈ l₁, p.Prime) (h₂ : ∀ p ∈ l₂, p.Prime) :
    ∀ p ∈ l₁ ++ l₂, p.Prime :=
  fun p hp => (List.mem_append.1 hp).elim (h₁ p) (h₂ p)

private def lucC12_0 : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [(8641, 17, 6, 3, 1, 0), (9001, 7, 3, 2, 3, 0), (9721, 7, 3, 5, 1, 0), (10501, 2, 2, 1, 3, 1), (11251, 13, 1, 2, 4, 0), (12251, 2, 1, 0, 3, 2)]
private def lucC12_ok0 : lucC12_0.all (fun t => lucOK t.1 t.2.1 t.2.2.1 t.2.2.2.1 t.2.2.2.2.1 t.2.2.2.2.2) = true := by
  decide +kernel

private def lucC12_1 : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [(12601, 11, 3, 2, 2, 1), (13721, 3, 3, 0, 1, 3), (14407, 19, 1, 1, 0, 4), (15361, 7, 10, 1, 1, 0), (16001, 3, 7, 0, 3, 0), (17011, 2, 1, 5, 1, 1)]
private def lucC12_ok1 : lucC12_1.all (fun t => lucOK t.1 t.2.1 t.2.2.1 t.2.2.2.1 t.2.2.2.2.1 t.2.2.2.2.2) = true := by
  decide +kernel

private def lucC12_2 : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [(18523, 3, 1, 3, 0, 3), (20161, 13, 6, 2, 1, 1), (21871, 6, 1, 7, 1, 0), (23041, 11, 9, 2, 1, 0), (24697, 5, 3, 2, 0, 3), (26881, 11, 8, 1, 1, 1)]
private def lucC12_ok2 : lucC12_2.all (fun t => lucOK t.1 t.2.1 t.2.2.1 t.2.2.2.1 t.2.2.2.2.1 t.2.2.2.2.2) = true := by
  decide +kernel

private def lucC12_3 : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [(28813, 2, 2, 1, 0, 4), (30871, 3, 1, 2, 1, 3), (33601, 29, 6, 1, 2, 1), (36451, 7, 1, 6, 2, 0), (39367, 3, 1, 9, 0, 0), (42337, 5, 5, 3, 0, 2)]
private def lucC12_ok3 : lucC12_3.all (fun t => lucOK t.1 t.2.1 t.2.2.1 t.2.2.2.1 t.2.2.2.2.1 t.2.2.2.2.2) = true := by
  decide +kernel

private def lucC12_4 : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [(45361, 11, 4, 4, 1, 1), (49393, 5, 4, 2, 0, 3), (52501, 10, 2, 1, 4, 1), (56701, 2, 2, 4, 2, 1), (61441, 17, 12, 1, 1, 0), (65537, 3, 16, 0, 0, 0)]
private def lucC12_ok4 : lucC12_4.all (fun t => lucOK t.1 t.2.1 t.2.2.1 t.2.2.2.1 t.2.2.2.2.1 t.2.2.2.2.2) = true := by
  decide +kernel

private def lucC12_5 : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [(71443, 11, 1, 6, 0, 2), (77761, 11, 6, 5, 1, 0), (84673, 10, 6, 3, 0, 2), (90001, 13, 4, 2, 4, 0), (96769, 22, 9, 3, 0, 1), (103681, 11, 8, 4, 1, 0)]
private def lucC12_ok5 : lucC12_5.all (fun t => lucOK t.1 t.2.1 t.2.2.1 t.2.2.2.1 t.2.2.2.2.1 t.2.2.2.2.2) = true := by
  decide +kernel

private def lucC12_6 : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [(112501, 10, 2, 2, 5, 0), (122501, 2, 2, 0, 4, 2), (131713, 5, 7, 1, 0, 3), (141121, 11, 6, 2, 1, 2), (151201, 17, 5, 3, 2, 1), (163841, 3, 15, 0, 1, 0)]
private def lucC12_ok6 : lucC12_6.all (fun t => lucOK t.1 t.2.1 t.2.2.1 t.2.2.2.1 t.2.2.2.2.1 t.2.2.2.2.2) = true := by
  decide +kernel

private def lucC12_7 : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [(176401, 23, 4, 2, 2, 2), (185221, 2, 2, 3, 1, 3), (197569, 13, 6, 2, 0, 3), (211681, 13, 5, 3, 1, 2), (216091, 10, 1, 2, 1, 4)]
private def lucC12_ok7 : lucC12_7.all (fun t => lucOK t.1 t.2.1 t.2.2.1 t.2.2.2.1 t.2.2.2.2.1 t.2.2.2.2.2) = true := by
  decide +kernel

private def lucC12_8 : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [(252001, 11, 5, 2, 3, 1), (270001, 11, 4, 3, 4, 0), (294001, 17, 4, 1, 3, 2), (311041, 7, 8, 5, 1, 0), (333397, 2, 2, 5, 0, 3), (357211, 17, 1, 6, 1, 2), (388963, 3, 1, 4, 0, 4), (420001, 11, 5, 1, 4, 1), (453601, 29, 5, 4, 2, 1), (490001, 6, 4, 0, 4, 2), (525001, 19, 3, 1, 5, 1), (562501, 14, 2, 2, 6, 0), (604801, 11, 7, 3, 2, 1), (629857, 5, 5, 9, 0, 0), (680401, 11, 4, 5, 2, 1), (737281, 11, 14, 2, 1, 0), (786433, 10, 18, 1, 0, 0), (846721, 22, 7, 3, 1, 2), (921601, 11, 12, 2, 2, 0), (995329, 7, 12, 5, 0, 0), (1080451, 3, 1, 2, 2, 4), (1166401, 7, 6, 6, 2, 0), (1190701, 11, 2, 5, 2, 2), (1275751, 3, 1, 6, 3, 1), (1382977, 17, 6, 2, 0, 4)]
private def lucC12_ok8 : lucC12_8.all (fun t => lucOK t.1 t.2.1 t.2.2.1 t.2.2.2.1 t.2.2.2.2.1 t.2.2.2.2.2) = true := by
  decide +kernel

private def lucC12_9 : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [(1500283, 19, 1, 7, 0, 3), (1620001, 13, 5, 4, 4, 0), (1764001, 11, 5, 2, 3, 2), (1920001, 7, 10, 1, 4, 0), (2073601, 7, 10, 4, 2, 0), (2205001, 13, 3, 2, 4, 2), (2400001, 13, 8, 1, 5, 0), (2551501, 11, 2, 6, 3, 1), (2765953, 10, 7, 2, 0, 4), (2903041, 19, 10, 4, 1, 1), (3161089, 11, 10, 2, 0, 3), (3333961, 17, 3, 5, 1, 3), (3612673, 5, 13, 2, 0, 2), (3937501, 2, 2, 2, 6, 1), (4233601, 13, 7, 3, 2, 2), (4609921, 11, 7, 1, 1, 4), (4960117, 6, 2, 11, 0, 1), (5400001, 22, 6, 3, 5, 0), (5834431, 3, 1, 5, 1, 4), (6174001, 38, 4, 2, 3, 3), (6722801, 6, 4, 0, 2, 5), (7290001, 14, 4, 6, 4, 0), (7779241, 11, 3, 4, 1, 4), (8470729, 17, 3, 2, 0, 6), (9219841, 17, 8, 1, 1, 4)]
private def lucC12_ok9 : lucC12_9.all (fun t => lucOK t.1 t.2.1 t.2.2.1 t.2.2.2.1 t.2.2.2.2.1 t.2.2.2.2.2) = true := by
  decide +kernel

private def lucC12_10 : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [(10001881, 39, 3, 6, 1, 3), (10886401, 13, 8, 5, 2, 1), (11524801, 11, 6, 1, 2, 4), (12544001, 3, 11, 0, 3, 2), (13668751, 6, 1, 7, 5, 0), (14817601, 13, 6, 3, 2, 3), (16128001, 13, 11, 2, 3, 1), (17496001, 11, 6, 7, 3, 0), (18966529, 11, 11, 3, 0, 3), (20667151, 6, 1, 10, 2, 1), (22127617, 5, 10, 2, 0, 4), (24000001, 23, 9, 1, 6, 0), (25815553, 5, 9, 1, 0, 5), (28125001, 13, 3, 2, 8, 0), (30618001, 22, 4, 7, 3, 1), (33177601, 26, 14, 4, 2, 0), (35389441, 7, 18, 3, 1, 0), (38535169, 11, 18, 1, 0, 2), (41990401, 11, 8, 8, 2, 0), (45722881, 11, 8, 6, 1, 2), (49601161, 17, 3, 11, 1, 1), (53593751, 7, 1, 0, 7, 3), (58060801, 33, 12, 4, 2, 1), (62500001, 6, 5, 0, 9, 0), (66679201, 22, 5, 5, 2, 3)]
private def lucC12_ok10 : lucC12_10.all (fun t => lucOK t.1 t.2.1 t.2.2.1 t.2.2.2.1 t.2.2.2.2.1 t.2.2.2.2.2) = true := by
  decide +kernel

private def lucC12_11 : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [(72576001, 23, 10, 4, 3, 1), (79060129, 13, 5, 1, 0, 7), (86093443, 2, 1, 16, 0, 0), (93312001, 7, 10, 6, 3, 0), (101250001, 21, 4, 4, 7, 0), (108864001, 23, 9, 5, 3, 1), (118540801, 23, 9, 3, 2, 3), (125440001, 3, 12, 0, 4, 2), (135475201, 31, 12, 3, 2, 2), (147517441, 13, 12, 1, 1, 4), (160781251, 2, 1, 1, 7, 3), (172872001, 23, 6, 2, 3, 4), (188160001, 17, 11, 1, 4, 2), (201600001, 13, 10, 2, 5, 1), (217728001, 11, 10, 5, 3, 1), (233377201, 17, 4, 5, 2, 4), (254121841, 11, 4, 3, 1, 6), (276710449, 13, 4, 1, 0, 8), (300056401, 19, 4, 7, 2, 3), (322694401, 17, 8, 1, 2, 5), (345888061, 2, 2, 1, 1, 8), (372008701, 22, 2, 12, 2, 1), (403536071, 7, 1, 0, 1, 9), (438939649, 13, 12, 7, 0, 2), (478296901, 2, 2, 14, 2, 0)]
private def lucC12_ok11 : lucC12_11.all (fun t => lucOK t.1 t.2.1 t.2.2.1 t.2.2.2.1 t.2.2.2.2.1 t.2.2.2.2.2) = true := by
  decide +kernel

private def lucC12_12 : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [(516678751, 6, 1, 10, 4, 1), (551250001, 29, 4, 2, 7, 2), (600000001, 11, 9, 1, 8, 0), (653184001, 11, 10, 6, 3, 1), (711541153, 5, 5, 3, 0, 7), (770703361, 11, 20, 1, 1, 2), (833490001, 19, 4, 5, 4, 3), (889426441, 22, 3, 3, 1, 7), (956593801, 13, 3, 14, 2, 0), (1041862501, 6, 2, 5, 5, 3), (1133740801, 11, 8, 11, 2, 0), (1230468751, 12, 1, 2, 10, 1), (1339537501, 2, 2, 7, 5, 2), (1451520001, 11, 12, 4, 4, 1), (1580544001, 31, 12, 2, 3, 3), (1694145601, 13, 6, 2, 2, 6), (1843200001, 13, 16, 2, 5, 0), (2008846981, 2, 2, 15, 1, 1), (2187000001, 22, 6, 7, 6, 0), (2382392251, 2, 1, 4, 3, 6), (2594160451, 3, 1, 2, 2, 8), (2823576001, 23, 6, 1, 3, 6), (3010560001, 26, 15, 1, 4, 2), (3281250001, 22, 4, 1, 10, 1), (3528000001, 26, 9, 2, 6, 2)]
private def lucC12_ok12 : lucC12_12.all (fun t => lucOK t.1 t.2.1 t.2.2.1 t.2.2.2.1 t.2.2.2.2.1 t.2.2.2.2.2) = true := by
  decide +kernel

private def lucC12_13 : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [(3796875001, 14, 3, 5, 9, 0), (4101562501, 6, 2, 1, 11, 1), (4447132201, 13, 3, 3, 2, 7), (4821232753, 5, 4, 16, 0, 1), (5202247681, 13, 18, 4, 1, 2), (5627343751, 3, 1, 1, 8, 4), (6000000001, 19, 10, 1, 9, 0), (6482700001, 13, 5, 3, 5, 4), (7000000001, 6, 9, 0, 9, 1), (7560000001, 13, 9, 3, 7, 1), (8235430001, 3, 4, 0, 4, 7), (8859375001, 19, 3, 4, 9, 1), (9633792001, 26, 19, 1, 3, 2), (10485760001, 3, 24, 0, 4, 0), (11435482801, 33, 4, 5, 2, 6), (12152284201, 11, 3, 11, 2, 3), (13235512501, 10, 2, 2, 5, 6), (14400000001, 11, 12, 2, 8, 0), (15496819561, 7, 3, 18, 1, 0), (16875000001, 7, 6, 3, 10, 0), (18382656251, 2, 1, 0, 7, 6), (20003760001, 19, 7, 6, 4, 3), (21772800001, 22, 12, 5, 5, 1), (23702740993, 5, 13, 10, 0, 2), (25804800001, 11, 17, 2, 5, 1)]
private def lucC12_ok13 : lucC12_13.all (fun t => lucOK t.1 t.2.1 t.2.2.1 t.2.2.2.1 t.2.2.2.2.1 t.2.2.2.2.2) = true := by
  decide +kernel

private def lucC12_14 : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [(27783000001, 17, 6, 4, 6, 3), (30000000001, 29, 10, 1, 10, 0), (32672808001, 13, 6, 5, 3, 5), (35232153601, 17, 26, 1, 2, 1), (38272500001, 11, 5, 7, 7, 1), (41682334807, 5, 1, 11, 0, 6), (45298483201, 7, 26, 3, 2, 0), (49216751011, 3, 1, 15, 1, 3), (53331167233, 10, 11, 12, 0, 2), (58109194081, 37, 5, 2, 1, 9), (62511750001, 11, 4, 6, 6, 3), (67794059761, 11, 4, 1, 1, 10), (73500000001, 29, 8, 1, 9, 2), (78400000001, 3, 12, 0, 8, 2), (85030560001, 11, 8, 12, 4, 0), (92522938369, 29, 18, 1, 0, 6), (100884017501, 2, 2, 0, 4, 9), (108864000001, 29, 12, 5, 6, 1), (118590192001, 13, 7, 2, 3, 7), (129169687501, 6, 2, 10, 7, 1), (140683593751, 3, 1, 1, 10, 4), (153090000001, 19, 7, 7, 7, 1), (166767457501, 2, 2, 4, 4, 7), (181515600001, 11, 7, 3, 5, 5), (196867004041, 17, 3, 15, 1, 3)]
private def lucC12_ok14 : lucC12_14.all (fun t => lucOK t.1 t.2.1 t.2.2.1 t.2.2.2.1 t.2.2.2.2.1 t.2.2.2.2.2) = true := by
  decide +kernel

private def lucC12_15 : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [(213574218751, 3, 1, 7, 11, 0), (231568526701, 11, 2, 9, 2, 6), (252105000001, 31, 6, 1, 7, 5), (274565942029, 10, 2, 5, 0, 10), (297271296001, 31, 22, 4, 3, 1), (324270056251, 2, 1, 2, 5, 8), (352866326401, 11, 7, 8, 2, 5), (384072192001, 17, 12, 7, 3, 3), (413515226251, 2, 1, 9, 4, 5), (447897600001, 7, 16, 7, 5, 0), (482123275201, 19, 6, 16, 2, 1), (522982746721, 13, 5, 4, 1, 9), (568995840001, 11, 15, 4, 4, 3), (620156250001, 11, 4, 4, 10, 2), (672126336001, 11, 10, 7, 3, 4), (732224724211, 15, 1, 21, 1, 1), (790420571137, 5, 10, 8, 0, 6), (860321710081, 13, 15, 7, 1, 4), (936794750977, 13, 15, 5, 0, 6), (1019640545281, 11, 20, 4, 1, 4), (1110275260417, 10, 20, 2, 0, 6)]
private def lucC12_ok15 : lucC12_15.all (fun t => lucOK t.1 t.2.1 t.2.2.1 t.2.2.2.1 t.2.2.2.2.1 t.2.2.2.2.2) = true := by
  decide +kernel

private def chain12 : List ℕ := lucC12_0.map (·.1) ++ lucC12_1.map (·.1) ++ lucC12_2.map (·.1) ++ lucC12_3.map (·.1) ++ lucC12_4.map (·.1) ++ lucC12_5.map (·.1) ++ lucC12_6.map (·.1) ++ lucC12_7.map (·.1) ++ smallC12 ++ lucC12_8.map (·.1) ++ lucC12_9.map (·.1) ++ lucC12_10.map (·.1) ++ lucC12_11.map (·.1) ++ lucC12_12.map (·.1) ++ lucC12_13.map (·.1) ++ lucC12_14.map (·.1) ++ lucC12_15.map (·.1)

theorem chain12_prime : ∀ p ∈ chain12, p.Prime := by
  unfold chain12
  exact primeApp (primeApp (primeApp (primeApp (primeApp (primeApp (primeApp (primeApp (primeApp (primeApp (primeApp (primeApp (primeApp (primeApp (primeApp (primeApp (lucOf lucC12_ok0) (lucOf lucC12_ok1)) (lucOf lucC12_ok2)) (lucOf lucC12_ok3)) (lucOf lucC12_ok4)) (lucOf lucC12_ok5)) (lucOf lucC12_ok6)) (lucOf lucC12_ok7)) (smallC12_prime)) (lucOf lucC12_ok8)) (lucOf lucC12_ok9)) (lucOf lucC12_ok10)) (lucOf lucC12_ok11)) (lucOf lucC12_ok12)) (lucOf lucC12_ok13)) (lucOf lucC12_ok14)) (lucOf lucC12_ok15)

set_option maxRecDepth 100000 in
private def chain12_chain : chainR 12 11 8000 chain12 = true := by decide +kernel

set_option maxRecDepth 100000 in
private def chain12_last : 1110275260417 ∈ chain12 := by decide +kernel

theorem prime12_mid (N : ℕ) (h1 : 8000 ≤ N) (h2 : N < 1099511627776) :
    ∃ p, p.Prime ∧ N < p ∧ 11 * p ≤ 12 * N :=
  chainR_cover 12 11 chain12 8000 chain12_prime chain12_chain N h1 ⟨_, chain12_last, by omega⟩

theorem prime12_large (N : ℕ) (hN : 1099511627776 ≤ N) : ∃ p, p.Prime ∧ N < p ∧ 11 * p ≤ 12 * N := by
  by_contra hcon
  push_neg at hcon
  set M := 12 * N / 11 with hMdef
  have hNM : N ≤ M := by omega
  have hth : Chebyshev.theta M = Chebyshev.theta N :=
    theta_eq_of_no_prime N M hNM (fun p hp hlt => by have := hcon p hp hlt; omega)
  have hM1 : (1 : ℝ) ≤ M := by exact_mod_cast (show 1 ≤ M by omega)
  have h1 := Chebyshev.psi_sub_theta_le hM1
  have h2 := Chebyshev.theta_le_psi (N : ℝ)
  rw [psi_nat] at h1 h2
  have hLM := LB_L2 M
  have hUN := UB_U2 N
  have hN0 : (1099511627776 : ℝ) ≤ N := by exact_mod_cast hN
  set s := Real.sqrt (N : ℝ) with hs
  have hsN : (N : ℝ) = s ^ 2 := (Real.sq_sqrt (by linarith)).symm
  have hs4 : (1048576 : ℝ) ≤ s := by
    rw [hs]; exact Real.le_sqrt_of_sq_le (by norm_num; linarith)
  have hMge : (12 * N - 11 : ℝ) / 11 ≤ M := by
    have : 12 * N ≤ 11 * M + 11 := by omega
    have : (12 : ℝ) * N ≤ 11 * M + 11 := by exact_mod_cast this
    linarith
  have hMle : (M : ℝ) ≤ 12 / 11 * N := by
    have : 11 * M ≤ 12 * N := by omega
    have : (11 : ℝ) * M ≤ 12 * N := by exact_mod_cast this
    linarith
  have hsqM : Real.sqrt (M : ℝ) ≤ ((10445 : ℝ) / 10000) * s :=
    sqrt_le_mul _ _ _ (by norm_num) (by nlinarith)
  have hlogM2 : Real.log M ≤ Real.log 2 + Real.log N := by
    have : M ≤ 2 * N := by omega
    have h := log_nat_mono this
    push_cast at h
    rwa [Real.log_mul (by norm_num) (by positivity)] at h
  have hspos : 0 < s := by linarith
  have hlogN : Real.log N = 2 * Real.log s := by
    rw [hsN, Real.log_pow]; push_cast; ring
  have hlogs0 : Real.log 1048576 = 20 * Real.log 2 := by
    rw [show (1048576 : ℝ) = 2 ^ 20 by norm_num, Real.log_pow]; push_cast; ring
  have hlogs : Real.log s ≤ Real.log 1048576 + (s / 1048576 - 1) := by
    have h := Real.log_le_sub_one_of_pos (show 0 < s / 1048576 by positivity)
    rw [Real.log_div hspos.ne' (by norm_num)] at h
    linarith
  have hlogMb : Real.log M ≤ 27 + s / 524288 := by
    linarith [log2_hi']
  have hlogM0 : 0 ≤ Real.log M := Real.log_nonneg hM1
  have hprod : Real.sqrt (M : ℝ) * Real.log M ≤ (((10445 : ℝ) / 10000) * s) * (27 + s / 524288) :=
    mul_le_mul hsqM hlogMb hlogM0 (by positivity)
  have hsqM0 : 0 ≤ Real.sqrt (M : ℝ) := Real.sqrt_nonneg _
  have hSN : S N ≤ ((103849 : ℝ) / 100000) * s ^ 2 + ((1841 : ℝ) / 1) * s := by rw [← hsN]; exact hUN
  have hSM : ((955147 : ℝ) / 1000000) * M - ((989 : ℝ) / 1) * ((10445 : ℝ) / 10000 * s) ≤ S M := by
    nlinarith
  have hkey : S M ≤ S N + 2 * ((((10445 : ℝ) / 10000) * s) * (27 + s / 524288)) := by
    have : Chebyshev.theta (M : ℝ) = Chebyshev.theta (N : ℝ) := hth
    linarith
  have hMs : (12 * s ^ 2 - 11 : ℝ) / 11 ≤ M := by rw [← hsN]; exact hMge
  have hss : 1048576 * s ≤ s * s := by nlinarith
  nlinarith

theorem prime12 (N : ℕ) (hN : 8000 ≤ N) : ∃ p, p.Prime ∧ N < p ∧ 11 * p ≤ 12 * N := by
  by_cases h : N < 1099511627776
  · exact prime12_mid N hN h
  · exact prime12_large N (by omega)

end S94E699

theorem OMA.solution : OMA.R_Erdos699_erdos_699_R3_H1_R1.H2 := fun N hN => S94E699.prime12 N hN
