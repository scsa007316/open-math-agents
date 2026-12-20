import OMAReductions.R_oeis_a228430_R1_H2_R1
import Mathlib

/-!
Explicit witnesses for every `321 ≤ n ≤ 1500`: for each `n` a pair `x + y = n` with
`x ^ 4 + y (y + 1) / 2` prime, and a pair with `x ^ 3 + y (y + 1) / 2` prime (chosen with the
least `x`). Primality is certified by `norm_num`; the range is split into blocks of 100.
-/

namespace OMA.P_oeis_a228430_R1_H2_R1_H1

theorem wt {n : ℕ} (x y : ℕ) (h : 0 < x ∧ 0 < y ∧ x + y = n ∧ (x ^ 4 + y * (y + 1) / 2).Prime := by norm_num) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = n ∧ (x ^ 4 + y * (y + 1) / 2).Prime := ⟨x, y, h⟩

set_option maxHeartbeats 20000000 in
section
lemma quartic_321 : ∀ n : ℕ, 321 ≤ n → n ≤ 420 →
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = n ∧ (x ^ 4 + y * (y + 1) / 2).Prime := by
  intro n h1 h2
  interval_cases n
  exacts [wt 1 320, wt 8 314, wt 10 313, wt 22 302, wt 8 317, wt 4 322, wt 14 313, wt 1 327, wt 4 325, wt 7 323,
    wt 3 328, wt 2 330, wt 4 329, wt 8 326, wt 22 313, wt 25 311, wt 5 332, wt 7 331, wt 7 332, wt 6 334,
    wt 5 336, wt 8 334, wt 18 325, wt 1 343, wt 1 344, wt 3 343, wt 11 336, wt 5 343, wt 1 348, wt 11 339,
    wt 2 349, wt 2 350, wt 1 352, wt 4 350, wt 2 353, wt 2 354, wt 5 352, wt 8 350, wt 11 348, wt 1 359,
    wt 5 356, wt 8 354, wt 2 361, wt 1 363, wt 1 364, wt 7 359, wt 19 348, wt 25 343, wt 13 356, wt 19 351,
    wt 2 369, wt 10 362, wt 1 372, wt 4 370, wt 2 373, wt 1 375, wt 1 376, wt 4 374, wt 3 376, wt 2 378,
    wt 8 373, wt 3 379, wt 7 376, wt 17 367, wt 16 369, wt 7 379, wt 11 376, wt 1 387, wt 4 385, wt 7 383,
    wt 15 376, wt 2 390, wt 1 392, wt 3 391, wt 7 388, wt 5 391, wt 1 396, wt 8 390, wt 11 388, wt 1 399,
    wt 4 397, wt 4 398, wt 10 393, wt 2 402, wt 41 364, wt 8 398, wt 2 405, wt 5 403, wt 1 408, wt 11 399,
    wt 7 404, wt 5 407, wt 5 408, wt 7 407, wt 3 412, wt 14 402, wt 5 412, wt 4 414, wt 23 396, wt 1 419]

lemma quartic_421 : ∀ n : ℕ, 421 ≤ n → n ≤ 520 →
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = n ∧ (x ^ 4 + y * (y + 1) / 2).Prime := by
  intro n h1 h2
  interval_cases n
  exacts [wt 1 420, wt 7 415, wt 7 416, wt 2 422, wt 4 421, wt 16 410, wt 6 421, wt 10 418, wt 1 428, wt 3 427,
    wt 2 429, wt 1 431, wt 1 432, wt 4 430, wt 7 428, wt 14 422, wt 1 436, wt 4 434, wt 6 433, wt 1 439,
    wt 1 440, wt 3 439, wt 14 429, wt 1 443, wt 16 429, wt 7 439, wt 2 445, wt 1 447, wt 37 412, wt 7 443,
    wt 18 433, wt 10 442, wt 4 449, wt 31 423, wt 46 409, wt 5 451, wt 4 453, wt 7 451, wt 7 452, wt 18 442,
    wt 1 460, wt 4 458, wt 10 453, wt 14 450, wt 1 464, wt 4 462, wt 22 445, wt 1 467, wt 8 461, wt 8 462,
    wt 7 464, wt 5 467, wt 13 460, wt 16 458, wt 54 421, wt 1 475, wt 5 472, wt 3 475, wt 22 457, wt 14 466,
    wt 4 477, wt 16 466, wt 19 464, wt 6 478, wt 1 484, wt 7 479, wt 7 480, wt 5 483, wt 8 481, wt 27 463,
    wt 7 484, wt 14 478, wt 8 485, wt 4 490, wt 2 493, wt 1 495, wt 4 493, wt 28 470, wt 18 481, wt 17 483,
    wt 17 484, wt 11 491, wt 10 493, wt 1 503, wt 1 504, wt 8 498, wt 2 505, wt 2 506, wt 1 508, wt 8 502,
    wt 6 505, wt 1 511, wt 4 509, wt 8 506, wt 7 508, wt 2 514, wt 1 516, wt 4 514, wt 2 517, wt 2 518]

lemma quartic_521 : ∀ n : ℕ, 521 ≤ n → n ≤ 620 →
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = n ∧ (x ^ 4 + y * (y + 1) / 2).Prime := by
  intro n h1 h2
  interval_cases n
  exacts [wt 1 520, wt 4 518, wt 7 516, wt 2 522, wt 4 521, wt 7 519, wt 26 501, wt 2 526, wt 13 516, wt 16 514,
    wt 34 497, wt 2 530, wt 5 528, wt 7 527, wt 2 533, wt 5 531, wt 4 533, wt 3 535, wt 19 520, wt 1 539,
    wt 4 537, wt 8 534, wt 7 536, wt 18 526, wt 8 537, wt 4 542, wt 7 540, wt 10 538, wt 1 548, wt 7 543,
    wt 2 549, wt 1 551, wt 1 552, wt 8 546, wt 11 544, wt 1 555, wt 4 553, wt 4 554, wt 3 556, wt 1 559,
    wt 1 560, wt 3 559, wt 7 556, wt 34 530, wt 4 561, wt 19 547, wt 2 565, wt 6 562, wt 16 553, wt 7 563,
    wt 7 564, wt 1 571, wt 5 568, wt 12 562, wt 7 568, wt 1 575, wt 4 573, wt 7 571, wt 11 568, wt 1 579,
    wt 1 580, wt 20 562, wt 18 565, wt 14 570, wt 4 581, wt 4 582, wt 10 577, wt 22 566, wt 21 568, wt 16 574,
    wt 19 572, wt 9 583, wt 20 573, wt 8 586, wt 18 577, wt 17 579, wt 1 596, wt 7 591, wt 7 592, wt 13 587,
    wt 5 596, wt 4 598, wt 7 596, wt 1 603, wt 1 604, wt 4 602, wt 7 600, wt 22 586, wt 1 608, wt 3 607,
    wt 10 601, wt 5 607, wt 9 604, wt 8 606, wt 34 581, wt 1 615, wt 13 604, wt 4 614, wt 2 617, wt 14 606]

lemma quartic_621 : ∀ n : ℕ, 621 ≤ n → n ≤ 720 →
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = n ∧ (x ^ 4 + y * (y + 1) / 2).Prime := by
  intro n h1 h2
  interval_cases n
  exacts [wt 4 617, wt 19 603, wt 2 621, wt 1 623, wt 4 621, wt 28 598, wt 7 620, wt 1 627, wt 1 628, wt 44 586,
    wt 22 609, wt 25 607, wt 1 632, wt 4 630, wt 14 621, wt 10 626, wt 1 636, wt 7 631, wt 22 617, wt 1 639,
    wt 4 637, wt 7 635, wt 3 640, wt 2 642, wt 28 617, wt 3 643, wt 7 640, wt 2 646, wt 1 648, wt 8 642,
    wt 11 640, wt 1 651, wt 5 648, wt 7 647, wt 7 648, wt 5 651, wt 1 656, wt 12 646, wt 7 652, wt 46 614,
    wt 1 660, wt 7 655, wt 11 652, wt 6 658, wt 16 649, wt 7 659, wt 2 665, wt 1 667, wt 44 625, wt 4 666,
    wt 2 669, wt 1 671, wt 1 672, wt 23 651, wt 2 673, wt 14 662, wt 5 672, wt 8 670, wt 2 677, wt 1 679,
    wt 4 677, wt 3 679, wt 11 672, wt 2 682, wt 1 684, wt 4 682, wt 7 680, wt 1 687, wt 4 685, wt 11 679,
    wt 15 676, wt 1 691, wt 1 692, wt 3 691, wt 7 688, wt 1 695, wt 4 693, wt 4 694, wt 26 673, wt 13 687,
    wt 8 693, wt 7 695, wt 7 696, wt 2 702, wt 1 704, wt 16 690, wt 34 673, wt 1 707, wt 8 701, wt 4 706,
    wt 11 700, wt 6 706, wt 5 708, wt 64 650, wt 2 713, wt 1 715, wt 1 716, wt 4 714, wt 14 705, wt 22 698]

lemma quartic_721 : ∀ n : ℕ, 721 ≤ n → n ≤ 820 →
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = n ∧ (x ^ 4 + y * (y + 1) / 2).Prime := by
  intro n h1 h2
  interval_cases n
  exacts [wt 5 716, wt 28 694, wt 23 700, wt 14 710, wt 13 712, wt 7 719, wt 2 725, wt 5 723, wt 17 712, wt 7 723,
    wt 11 720, wt 10 722, wt 8 725, wt 43 691, wt 19 716, wt 2 734, wt 1 736, wt 4 734, wt 2 737, wt 14 726,
    wt 1 740, wt 55 687, wt 7 736, wt 2 742, wt 4 741, wt 11 735, wt 19 728, wt 5 743, wt 8 741, wt 16 734,
    wt 3 748, wt 1 751, wt 4 749, wt 11 743, wt 19 736, wt 2 754, wt 9 748, wt 7 751, wt 14 745, wt 13 747,
    wt 1 760, wt 8 754, wt 2 761, wt 14 750, wt 1 764, wt 3 763, wt 11 756, wt 1 767, wt 12 757, wt 8 762,
    wt 10 761, wt 1 771, wt 13 760, wt 7 767, wt 11 764, wt 2 774, wt 13 764, wt 7 771, wt 7 772, wt 17 763,
    wt 12 769, wt 4 778, wt 19 764, wt 2 782, wt 8 777, wt 16 770, wt 2 785, wt 10 778, wt 1 788, wt 12 778,
    wt 23 768, wt 10 782, wt 8 785, wt 4 790, wt 7 788, wt 2 794, wt 8 789, wt 20 778, wt 7 792, wt 1 799,
    wt 1 800, wt 3 799, wt 7 796, wt 1 803, wt 9 796, wt 7 799, wt 2 805, wt 14 794, wt 17 792, wt 4 806,
    wt 2 809, wt 1 811, wt 8 805, wt 3 811, wt 2 813, wt 5 811, wt 1 816, wt 19 799, wt 11 808, wt 2 818]

lemma quartic_821 : ∀ n : ℕ, 821 ≤ n → n ≤ 920 →
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = n ∧ (x ^ 4 + y * (y + 1) / 2).Prime := by
  intro n h1 h2
  interval_cases n
  exacts [wt 8 813, wt 31 791, wt 6 817, wt 2 822, wt 16 809, wt 8 818, wt 10 817, wt 1 827, wt 16 813, wt 7 823,
    wt 43 788, wt 6 826, wt 1 832, wt 8 826, wt 7 828, wt 5 831, wt 25 812, wt 4 834, wt 2 837, wt 1 839,
    wt 8 833, wt 4 838, wt 7 836, wt 6 838, wt 1 844, wt 16 830, wt 15 832, wt 1 847, wt 8 841, wt 3 847,
    wt 19 832, wt 5 847, wt 1 852, wt 8 846, wt 7 848, wt 1 855, wt 8 849, wt 16 842, wt 6 853, wt 34 826,
    wt 4 857, wt 8 854, wt 7 856, wt 1 863, wt 9 856, wt 8 858, wt 10 857, wt 9 859, wt 1 868, wt 4 866,
    wt 6 865, wt 2 870, wt 1 872, wt 3 871, wt 19 856, wt 2 874, wt 4 873, wt 4 874, wt 7 872, wt 2 878,
    wt 1 880, wt 8 874, wt 3 880, wt 29 855, wt 4 881, wt 3 883, wt 26 861, wt 2 886, wt 1 888, wt 19 871,
    wt 2 889, wt 5 887, wt 13 880, wt 8 886, wt 26 869, wt 5 891, wt 5 892, wt 4 894, wt 2 897, wt 26 874,
    wt 8 893, wt 8 894, wt 19 884, wt 9 895, wt 49 856, wt 4 902, wt 11 896, wt 1 907, wt 29 880, wt 4 906,
    wt 14 897, wt 2 910, wt 8 905, wt 7 907, wt 7 908, wt 6 910, wt 8 909, wt 8 910, wt 2 917, wt 13 907]

lemma quartic_921 : ∀ n : ℕ, 921 ≤ n → n ≤ 1020 →
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = n ∧ (x ^ 4 + y * (y + 1) / 2).Prime := by
  intro n h1 h2
  interval_cases n
  exacts [wt 4 917, wt 4 918, wt 2 921, wt 1 923, wt 1 924, wt 31 895, wt 7 920, wt 2 926, wt 4 925, wt 8 922,
    wt 2 929, wt 1 931, wt 4 929, wt 19 915, wt 47 888, wt 5 931, wt 1 936, wt 8 930, wt 19 920, wt 14 926,
    wt 1 940, wt 7 935, wt 2 941, wt 1 943, wt 1 944, wt 7 939, wt 2 945, wt 1 947, wt 12 937, wt 4 946,
    wt 26 925, wt 6 946, wt 5 948, wt 7 947, wt 3 952, wt 5 951, wt 5 952, wt 3 955, wt 11 948, wt 2 958,
    wt 9 952, wt 7 955, wt 7 956, wt 2 962, wt 8 957, wt 4 962, wt 3 964, wt 1 967, wt 37 932, wt 3 967,
    wt 7 964, wt 1 971, wt 25 948, wt 7 967, wt 2 973, wt 17 959, wt 5 972, wt 4 974, wt 2 977, wt 2 978,
    wt 8 973, wt 23 959, wt 19 964, wt 17 967, wt 1 984, wt 8 978, wt 11 976, wt 42 946, wt 1 988, wt 7 983,
    wt 2 989, wt 1 991, wt 5 988, wt 12 982, wt 7 988, wt 1 995, wt 4 993, wt 7 991, wt 11 988, wt 54 946,
    wt 1 1000, wt 8 994, wt 7 996, wt 17 987, wt 16 989, wt 8 998, wt 10 997, wt 2 1006, wt 12 997, wt 7 1003,
    wt 7 1004, wt 9 1003, wt 1 1012, wt 8 1006, wt 11 1004, wt 1 1015, wt 5 1012, wt 3 1015, wt 11 1008, wt 1 1019]

lemma quartic_1021 : ∀ n : ℕ, 1021 ≤ n → n ≤ 1120 →
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = n ∧ (x ^ 4 + y * (y + 1) / 2).Prime := by
  intro n h1 h2
  interval_cases n
  exacts [wt 5 1016, wt 23 999, wt 7 1016, wt 1 1023, wt 1 1024, wt 11 1015, wt 19 1008, wt 17 1011, wt 68 961, wt 36 994,
    wt 10 1021, wt 1 1031, wt 5 1028, wt 7 1027, wt 2 1033, wt 5 1031, wt 16 1021, wt 4 1034, wt 22 1017, wt 38 1002,
    wt 8 1033, wt 15 1027, wt 19 1024, wt 37 1007, wt 8 1037, wt 4 1042, wt 38 1009, wt 1 1047, wt 13 1036, wt 8 1042,
    wt 6 1045, wt 37 1015, wt 8 1045, wt 4 1050, wt 19 1036, wt 1 1055, wt 5 1052, wt 8 1050, wt 7 1052, wt 2 1058,
    wt 5 1056, wt 8 1054, wt 50 1013, wt 1 1063, wt 8 1057, wt 3 1063, wt 2 1065, wt 13 1055, wt 8 1061, wt 8 1062,
    wt 22 1049, wt 5 1067, wt 1 1072, wt 7 1067, wt 2 1073, wt 22 1054, wt 1 1076, wt 4 1074, wt 7 1072, wt 2 1078,
    wt 4 1077, wt 16 1066, wt 14 1069, wt 2 1082, wt 4 1081, wt 7 1079, wt 3 1084, wt 10 1078, wt 17 1072, wt 7 1083,
    wt 10 1081, wt 1 1091, wt 1 1092, wt 16 1078, wt 11 1084, wt 2 1094, wt 4 1093, wt 8 1090, wt 2 1097, wt 17 1083,
    wt 1 1100, wt 4 1098, wt 7 1096, wt 1 1103, wt 29 1076, wt 11 1095, wt 2 1105, wt 1 1107, wt 1 1108, wt 7 1103,
    wt 14 1097, wt 1 1111, wt 4 1109, wt 7 1107, wt 7 1108, wt 14 1102, wt 4 1113, wt 7 1111, wt 2 1117, wt 6 1114]

lemma quartic_1121 : ∀ n : ℕ, 1121 ≤ n → n ≤ 1220 →
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = n ∧ (x ^ 4 + y * (y + 1) / 2).Prime := by
  intro n h1 h2
  interval_cases n
  exacts [wt 8 1113, wt 4 1118, wt 3 1120, wt 14 1110, wt 1 1124, wt 8 1118, wt 19 1108, wt 5 1123, wt 8 1121, wt 4 1126,
    wt 7 1124, wt 14 1118, wt 1 1132, wt 23 1111, wt 2 1133, wt 5 1131, wt 8 1129, wt 7 1131, wt 11 1128, wt 2 1138,
    wt 4 1137, wt 7 1135, wt 7 1136, wt 1 1143, wt 4 1141, wt 4 1142, wt 3 1144, wt 1 1147, wt 28 1121, wt 8 1142,
    wt 11 1140, wt 13 1139, wt 8 1145, wt 8 1146, wt 19 1136, wt 5 1151, wt 1 1156, wt 8 1150, wt 7 1152, wt 49 1111,
    wt 1 1160, wt 19 1143, wt 23 1140, wt 14 1150, wt 13 1152, wt 4 1162, wt 7 1160, wt 2 1166, wt 1 1168, wt 19 1151,
    wt 3 1168, wt 2 1170, wt 4 1169, wt 19 1155, wt 22 1153, wt 13 1163, wt 5 1172, wt 4 1174, wt 7 1172, wt 13 1167,
    wt 8 1173, wt 19 1163, wt 6 1177, wt 2 1182, wt 16 1169, wt 8 1178, wt 2 1185, wt 1 1187, wt 1 1188, wt 8 1182,
    wt 23 1168, wt 9 1183, wt 4 1189, wt 31 1163, wt 2 1193, wt 10 1186, wt 4 1193, wt 3 1195, wt 14 1185, wt 13 1187,
    wt 4 1197, wt 4 1198, wt 22 1181, wt 18 1186, wt 16 1189, wt 4 1202, wt 10 1197, wt 34 1174, wt 1 1208, wt 12 1198,
    wt 19 1192, wt 1 1211, wt 12 1201, wt 4 1210, wt 26 1189, wt 1 1215, wt 16 1201, wt 11 1207, wt 7 1212, wt 1 1219]

lemma quartic_1221 : ∀ n : ℕ, 1221 ≤ n → n ≤ 1320 →
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = n ∧ (x ^ 4 + y * (y + 1) / 2).Prime := by
  intro n h1 h2
  interval_cases n
  exacts [wt 1 1220, wt 3 1219, wt 2 1221, wt 41 1183, wt 1 1224, wt 16 1210, wt 11 1216, wt 9 1219, wt 4 1225, wt 11 1219,
    wt 34 1197, wt 5 1227, wt 13 1220, wt 8 1226, wt 11 1224, wt 26 1210, wt 5 1232, wt 8 1230, wt 11 1228, wt 2 1238,
    wt 1 1240, wt 8 1234, wt 6 1237, wt 1 1243, wt 8 1237, wt 4 1242, wt 22 1225, wt 29 1219, wt 1 1248, wt 4 1246,
    wt 11 1240, wt 9 1243, wt 1 1252, wt 16 1238, wt 11 1244, wt 2 1254, wt 5 1252, wt 7 1251, wt 22 1237, wt 2 1258,
    wt 5 1256, wt 11 1251, wt 7 1256, wt 2 1262, wt 1 1264, wt 19 1247, wt 19 1248, wt 2 1266, wt 4 1265, wt 3 1267,
    wt 14 1257, wt 14 1258, wt 1 1272, wt 8 1266, wt 7 1268, wt 2 1274, wt 4 1273, wt 4 1274, wt 2 1277, wt 1 1279,
    wt 5 1276, wt 7 1275, wt 7 1276, wt 13 1271, wt 4 1281, wt 8 1278, wt 2 1285, wt 1 1287, wt 1 1288, wt 7 1283,
    wt 14 1277, wt 5 1287, wt 4 1289, wt 27 1267, wt 11 1284, wt 1 1295, wt 1 1296, wt 7 1291, wt 7 1292, wt 1 1299,
    wt 5 1296, wt 4 1298, wt 7 1296, wt 2 1302, wt 8 1297, wt 7 1299, wt 7 1300, wt 5 1303, wt 9 1300, wt 7 1303,
    wt 2 1309, wt 9 1303, wt 5 1308, wt 4 1310, wt 6 1309, wt 5 1311, wt 8 1309, wt 4 1314, wt 7 1312, wt 13 1307]

lemma quartic_1321 : ∀ n : ℕ, 1321 ≤ n → n ≤ 1420 →
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = n ∧ (x ^ 4 + y * (y + 1) / 2).Prime := by
  intro n h1 h2
  interval_cases n
  exacts [wt 5 1316, wt 8 1314, wt 11 1312, wt 6 1318, wt 4 1321, wt 8 1318, wt 6 1321, wt 2 1326, wt 16 1313, wt 4 1326,
    wt 31 1300, wt 14 1318, wt 8 1325, wt 4 1330, wt 7 1328, wt 22 1314, wt 1 1336, wt 8 1330, wt 18 1321, wt 26 1314,
    wt 4 1337, wt 4 1338, wt 23 1320, wt 2 1342, wt 1 1344, wt 7 1339, wt 11 1336, wt 6 1342, wt 13 1336, wt 8 1342,
    wt 6 1345, wt 5 1347, wt 1 1352, wt 7 1347, wt 11 1344, wt 25 1331, wt 5 1352, wt 4 1354, wt 14 1345, wt 22 1338,
    wt 16 1345, wt 4 1358, wt 6 1357, wt 37 1327, wt 1 1364, wt 3 1363, wt 35 1332, wt 2 1366, wt 16 1353, wt 7 1363,
    wt 26 1345, wt 5 1367, wt 1 1372, wt 4 1370, wt 6 1369, wt 5 1371, wt 1 1376, wt 3 1375, wt 19 1360, wt 22 1358,
    wt 9 1372, wt 7 1375, wt 2 1381, wt 1 1383, wt 76 1309, wt 16 1370, wt 3 1384, wt 10 1378, wt 8 1381, wt 4 1386,
    wt 19 1372, wt 1 1391, wt 4 1389, wt 23 1371, wt 19 1376, wt 5 1391, wt 4 1393, wt 7 1391, wt 3 1396, wt 26 1374,
    wt 5 1396, wt 4 1398, wt 2 1401, wt 2 1402, wt 8 1397, wt 20 1386, wt 26 1381, wt 1 1407, wt 4 1405, wt 4 1406,
    wt 6 1405, wt 1 1411, wt 5 1408, wt 8 1406, wt 2 1413, wt 1 1415, wt 9 1408, wt 16 1402, wt 2 1417, wt 2 1418]

lemma quartic_1421 : ∀ n : ℕ, 1421 ≤ n → n ≤ 1500 →
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = n ∧ (x ^ 4 + y * (y + 1) / 2).Prime := by
  intro n h1 h2
  interval_cases n
  exacts [wt 1 1420, wt 7 1415, wt 3 1420, wt 14 1410, wt 13 1412, wt 4 1422, wt 22 1405, wt 1 1427, wt 9 1420, wt 16 1414,
    wt 11 1420, wt 5 1427, wt 1 1432, wt 19 1415, wt 18 1417, wt 13 1423, wt 4 1433, wt 3 1435, wt 14 1425, wt 14 1426,
    wt 5 1436, wt 40 1402, wt 7 1436, wt 2 1442, wt 1 1444, wt 4 1442, wt 2 1445, wt 13 1435, wt 1 1448, wt 7 1443,
    wt 7 1444, wt 2 1450, wt 4 1449, wt 4 1450, wt 2 1453, wt 6 1450, wt 5 1452, wt 4 1454, wt 2 1457, wt 2 1458,
    wt 1 1460, wt 8 1454, wt 23 1440, wt 29 1435, wt 1 1464, wt 7 1459, wt 11 1456, wt 5 1463, wt 1 1468, wt 11 1459,
    wt 6 1465, wt 10 1462, wt 13 1460, wt 4 1470, wt 7 1468, wt 2 1474, wt 1 1476, wt 16 1462, wt 7 1472, wt 1 1479,
    wt 17 1464, wt 4 1478, wt 26 1457, wt 1 1483, wt 1 1484, wt 3 1483, wt 2 1485, wt 13 1475, wt 4 1485, wt 8 1482,
    wt 23 1468, wt 5 1487, wt 4 1489, wt 7 1487, wt 3 1492, wt 1 1495, wt 8 1489, wt 4 1494, wt 34 1465, wt 1 1499]

theorem wtq {n : ℕ} (x y : ℕ) (h : 0 < x ∧ 0 < y ∧ x + y = n ∧ (x ^ 3 + y * (y + 1) / 2).Prime := by norm_num) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = n ∧ (x ^ 3 + y * (y + 1) / 2).Prime := ⟨x, y, h⟩

lemma cubic_321 : ∀ n : ℕ, 321 ≤ n → n ≤ 420 →
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = n ∧ (x ^ 3 + y * (y + 1) / 2).Prime := by
  intro n h1 h2
  interval_cases n
  exacts [wtq 1 320, wtq 31 291, wtq 11 312, wtq 22 302, wtq 16 309, wtq 4 322, wtq 67 260, wtq 1 327, wtq 29 300, wtq 16 314,
    wtq 2 329, wtq 2 330, wtq 16 317, wtq 3 331, wtq 2 333, wtq 22 314, wtq 20 317, wtq 4 334, wtq 7 332, wtq 81 259,
    wtq 8 333, wtq 16 326, wtq 10 333, wtq 1 343, wtq 1 344, wtq 3 343, wtq 2 345, wtq 13 335, wtq 1 348, wtq 16 334,
    wtq 19 332, wtq 26 326, wtq 1 352, wtq 28 326, wtq 6 349, wtq 10 346, wtq 37 320, wtq 7 351, wtq 11 348, wtq 1 359,
    wtq 5 356, wtq 7 355, wtq 46 317, wtq 1 363, wtq 1 364, wtq 16 350, wtq 3 364, wtq 2 366, wtq 28 341, wtq 11 359,
    wtq 23 348, wtq 22 350, wtq 1 372, wtq 4 370, wtq 7 368, wtq 1 375, wtq 1 376, wtq 19 359, wtq 2 377, wtq 17 363,
    wtq 4 377, wtq 7 375, wtq 11 372, wtq 37 347, wtq 12 373, wtq 7 379, wtq 7 380, wtq 1 387, wtq 16 373, wtq 112 278,
    wtq 6 385, wtq 2 390, wtq 1 392, wtq 19 375, wtq 31 364, wtq 25 371, wtq 1 396, wtq 8 390, wtq 22 377, wtq 1 399,
    wtq 8 393, wtq 7 395, wtq 19 384, wtq 14 390, wtq 37 368, wtq 16 390, wtq 2 405, wtq 13 395, wtq 1 408, wtq 7 403,
    wtq 7 404, wtq 2 410, wtq 5 408, wtq 4 410, wtq 6 409, wtq 10 406, wtq 16 401, wtq 7 411, wtq 38 381, wtq 1 419]

lemma cubic_421 : ∀ n : ℕ, 421 ≤ n → n ≤ 520 →
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = n ∧ (x ^ 3 + y * (y + 1) / 2).Prime := by
  intro n h1 h2
  interval_cases n
  exacts [wtq 1 420, wtq 20 402, wtq 10 413, wtq 2 422, wtq 41 384, wtq 4 422, wtq 2 425, wtq 34 394, wtq 1 428, wtq 7 423,
    wtq 2 429, wtq 1 431, wtq 1 432, wtq 8 426, wtq 46 389, wtq 9 427, wtq 1 436, wtq 19 419, wtq 7 432, wtq 1 439,
    wtq 1 440, wtq 8 434, wtq 10 433, wtq 1 443, wtq 16 429, wtq 4 442, wtq 10 437, wtq 1 447, wtq 8 441, wtq 7 443,
    wtq 7 444, wtq 2 450, wtq 4 449, wtq 8 446, wtq 31 424, wtq 70 386, wtq 5 452, wtq 4 454, wtq 79 380, wtq 42 418,
    wtq 1 460, wtq 31 431, wtq 6 457, wtq 2 462, wtq 1 464, wtq 7 459, wtq 7 460, wtq 1 467, wtq 9 460, wtq 112 358,
    wtq 7 464, wtq 21 451, wtq 25 448, wtq 4 470, wtq 6 469, wtq 1 475, wtq 16 461, wtq 11 467, wtq 22 457, wtq 142 338,
    wtq 4 477, wtq 32 450, wtq 31 452, wtq 2 482, wtq 1 484, wtq 7 479, wtq 7 480, wtq 14 474, wtq 73 416, wtq 52 438,
    wtq 2 489, wtq 22 470, wtq 4 489, wtq 23 471, wtq 7 488, wtq 1 495, wtq 5 492, wtq 28 470, wtq 7 492, wtq 41 459,
    wtq 4 497, wtq 3 499, wtq 11 492, wtq 1 503, wtq 1 504, wtq 4 502, wtq 10 497, wtq 18 490, wtq 1 508, wtq 31 479,
    wtq 2 509, wtq 1 511, wtq 13 500, wtq 3 511, wtq 2 513, wtq 34 482, wtq 1 516, wtq 8 510, wtq 7 512, wtq 41 479]

lemma cubic_521 : ∀ n : ℕ, 521 ≤ n → n ≤ 620 →
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = n ∧ (x ^ 3 + y * (y + 1) / 2).Prime := by
  intro n h1 h2
  interval_cases n
  exacts [wtq 1 520, wtq 7 515, wtq 15 508, wtq 2 522, wtq 52 473, wtq 7 519, wtq 83 444, wtq 25 503, wtq 4 525, wtq 7 523,
    wtq 22 509, wtq 33 499, wtq 4 529, wtq 4 530, wtq 2 533, wtq 5 531, wtq 13 524, wtq 15 523, wtq 2 537, wtq 1 539,
    wtq 13 528, wtq 8 534, wtq 7 536, wtq 6 538, wtq 17 528, wtq 19 527, wtq 2 545, wtq 10 538, wtq 1 548, wtq 12 538,
    wtq 11 540, wtq 1 551, wtq 1 552, wtq 7 547, wtq 7 548, wtq 1 555, wtq 5 552, wtq 7 551, wtq 3 556, wtq 1 559,
    wtq 1 560, wtq 8 554, wtq 2 561, wtq 58 506, wtq 32 533, wtq 11 555, wtq 31 536, wtq 6 562, wtq 16 553, wtq 16 554,
    wtq 7 564, wtq 1 571, wtq 4 569, wtq 12 562, wtq 47 528, wtq 1 575, wtq 8 569, wtq 4 574, wtq 43 536, wtq 1 579,
    wtq 1 580, wtq 28 554, wtq 2 581, wtq 2 582, wtq 172 413, wtq 3 583, wtq 38 549, wtq 10 578, wtq 4 585, wtq 7 583,
    wtq 7 584, wtq 18 574, wtq 4 589, wtq 16 578, wtq 2 593, wtq 5 591, wtq 1 596, wtq 3 595, wtq 14 585, wtq 22 578,
    wtq 4 597, wtq 16 586, wtq 7 596, wtq 1 603, wtq 1 604, wtq 7 599, wtq 15 592, wtq 17 591, wtq 1 608, wtq 11 599,
    wtq 2 609, wtq 10 602, wtq 9 604, wtq 4 610, wtq 106 509, wtq 1 615, wtq 16 601, wtq 4 614, wtq 3 616, wtq 37 583]

lemma cubic_621 : ∀ n : ℕ, 621 ≤ n → n ≤ 720 →
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = n ∧ (x ^ 3 + y * (y + 1) / 2).Prime := by
  intro n h1 h2
  interval_cases n
  exacts [wtq 4 617, wtq 16 606, wtq 2 621, wtq 1 623, wtq 32 593, wtq 7 619, wtq 7 620, wtq 1 627, wtq 1 628, wtq 52 578,
    wtq 7 624, wtq 5 627, wtq 1 632, wtq 4 630, wtq 11 624, wtq 22 614, wtq 1 636, wtq 4 634, wtq 7 632, wtq 1 639,
    wtq 16 625, wtq 31 611, wtq 6 637, wtq 2 642, wtq 16 629, wtq 3 643, wtq 7 640, wtq 37 611, wtq 1 648, wtq 16 634,
    wtq 19 632, wtq 1 651, wtq 5 648, wtq 4 650, wtq 2 653, wtq 14 642, wtq 1 656, wtq 3 655, wtq 19 640, wtq 37 623,
    wtq 1 660, wtq 7 655, wtq 10 653, wtq 6 658, wtq 61 604, wtq 4 662, wtq 2 665, wtq 1 667, wtq 4 665, wtq 31 639,
    wtq 58 613, wtq 1 671, wtq 1 672, wtq 11 663, wtq 67 608, wtq 5 671, wtq 13 664, wtq 16 662, wtq 3 676, wtq 1 679,
    wtq 28 653, wtq 20 662, wtq 11 672, wtq 13 671, wtq 1 684, wtq 8 678, wtq 46 641, wtq 1 687, wtq 17 672, wtq 16 674,
    wtq 3 688, wtq 1 691, wtq 1 692, wtq 8 686, wtq 2 693, wtq 1 695, wtq 32 665, wtq 4 694, wtq 22 677, wtq 17 683,
    wtq 5 696, wtq 16 686, wtq 6 697, wtq 49 655, wtq 1 704, wtq 4 702, wtq 10 697, wtq 1 707, wtq 13 696, wtq 7 703,
    wtq 19 692, wtq 5 707, wtq 8 705, wtq 19 695, wtq 27 688, wtq 1 715, wtq 1 716, wtq 11 707, wtq 14 705, wtq 46 674]

lemma cubic_721 : ∀ n : ℕ, 721 ≤ n → n ≤ 820 →
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = n ∧ (x ^ 3 + y * (y + 1) / 2).Prime := by
  intro n h1 h2
  interval_cases n
  exacts [wtq 8 713, wtq 7 715, wtq 19 704, wtq 2 722, wtq 37 688, wtq 7 719, wtq 2 725, wtq 2 726, wtq 4 725, wtq 7 723,
    wtq 2 729, wtq 217 515, wtq 13 720, wtq 16 718, wtq 82 653, wtq 5 731, wtq 1 736, wtq 28 710, wtq 11 728, wtq 41 699,
    wtq 1 740, wtq 3 739, wtq 34 709, wtq 22 722, wtq 17 728, wtq 7 739, wtq 31 716, wtq 2 746, wtq 8 741, wtq 7 743,
    wtq 2 749, wtq 1 751, wtq 4 749, wtq 8 746, wtq 22 733, wtq 37 719, wtq 12 745, wtq 28 730, wtq 67 692, wtq 2 758,
    wtq 1 760, wtq 43 719, wtq 10 753, wtq 2 762, wtq 1 764, wtq 4 762, wtq 35 732, wtq 1 767, wtq 16 753, wtq 16 754,
    wtq 7 764, wtq 1 771, wtq 4 769, wtq 19 755, wtq 22 753, wtq 2 774, wtq 40 737, wtq 16 762, wtq 2 777, wtq 106 674,
    wtq 4 777, wtq 11 771, wtq 10 773, wtq 9 775, wtq 32 753, wtq 7 779, wtq 7 780, wtq 25 763, wtq 1 788, wtq 16 774,
    wtq 19 772, wtq 46 746, wtq 16 777, wtq 4 790, wtq 247 548, wtq 10 786, wtq 17 780, wtq 31 767, wtq 6 793, wtq 1 799,
    wtq 1 800, wtq 7 795, wtq 14 789, wtq 1 803, wtq 16 789, wtq 4 802, wtq 43 764, wtq 2 806, wtq 16 793, wtq 7 803,
    wtq 3 808, wtq 1 811, wtq 40 773, wtq 3 811, wtq 2 813, wtq 37 779, wtq 1 816, wtq 4 814, wtq 22 797, wtq 6 814]

lemma cubic_821 : ∀ n : ℕ, 821 ≤ n → n ≤ 920 →
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = n ∧ (x ^ 3 + y * (y + 1) / 2).Prime := by
  intro n h1 h2
  interval_cases n
  exacts [wtq 16 805, wtq 16 806, wtq 7 816, wtq 34 790, wtq 52 773, wtq 3 823, wtq 11 816, wtq 1 827, wtq 4 825, wtq 11 819,
    wtq 10 821, wtq 2 830, wtq 1 832, wtq 16 818, wtq 6 829, wtq 13 823, wtq 40 797, wtq 4 834, wtq 2 837, wtq 1 839,
    wtq 4 837, wtq 7 835, wtq 31 812, wtq 2 842, wtq 1 844, wtq 43 803, wtq 15 832, wtq 1 847, wtq 16 833, wtq 11 839,
    wtq 7 844, wtq 22 830, wtq 1 852, wtq 8 846, wtq 91 764, wtq 1 855, wtq 8 849, wtq 16 842, wtq 6 853, wtq 97 763,
    wtq 16 845, wtq 12 850, wtq 2 861, wtq 1 863, wtq 16 849, wtq 8 858, wtq 10 857, wtq 5 863, wtq 1 868, wtq 16 854,
    wtq 2 869, wtq 2 870, wtq 1 872, wtq 4 870, wtq 2 873, wtq 25 851, wtq 5 872, wtq 8 870, wtq 7 872, wtq 26 854,
    wtq 1 880, wtq 43 839, wtq 2 881, wtq 14 870, wtq 37 848, wtq 11 875, wtq 22 865, wtq 34 854, wtq 1 888, wtq 16 874,
    wtq 67 824, wtq 6 886, wtq 16 877, wtq 19 875, wtq 22 873, wtq 50 846, wtq 97 800, wtq 7 891, wtq 2 897, wtq 37 863,
    wtq 4 897, wtq 16 886, wtq 19 884, wtq 6 898, wtq 32 873, wtq 4 902, wtq 35 872, wtq 1 907, wtq 4 905, wtq 16 894,
    wtq 14 897, wtq 61 851, wtq 8 905, wtq 16 898, wtq 46 869, wtq 6 910, wtq 8 909, wtq 4 914, wtq 6 913, wtq 17 903]

lemma cubic_921 : ∀ n : ℕ, 921 ≤ n → n ≤ 1020 →
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = n ∧ (x ^ 3 + y * (y + 1) / 2).Prime := by
  intro n h1 h2
  interval_cases n
  exacts [wtq 4 917, wtq 8 914, wtq 23 900, wtq 1 923, wtq 1 924, wtq 7 919, wtq 7 920, wtq 5 923, wtq 4 925, wtq 67 863,
    wtq 2 929, wtq 1 931, wtq 13 920, wtq 4 930, wtq 7 928, wtq 49 887, wtq 1 936, wtq 16 922, wtq 34 905, wtq 2 938,
    wtq 1 940, wtq 7 935, wtq 15 928, wtq 1 943, wtq 1 944, wtq 8 938, wtq 26 921, wtq 1 947, wtq 28 921, wtq 31 919,
    wtq 22 929, wtq 5 947, wtq 4 949, wtq 16 938, wtq 6 949, wtq 53 903, wtq 25 932, wtq 3 955, wtq 19 940, wtq 22 938,
    wtq 5 956, wtq 8 954, wtq 7 956, wtq 21 943, wtq 101 864, wtq 19 947, wtq 15 952, wtq 1 967, wtq 28 941, wtq 16 954,
    wtq 14 957, wtq 1 971, wtq 5 968, wtq 4 970, wtq 31 944, wtq 14 962, wtq 25 952, wtq 7 971, wtq 3 976, wtq 2 978,
    wtq 13 968, wtq 7 975, wtq 14 969, wtq 58 926, wtq 1 984, wtq 4 982, wtq 22 965, wtq 5 983, wtq 1 988, wtq 31 959,
    wtq 11 980, wtq 1 991, wtq 16 977, wtq 16 978, wtq 7 988, wtq 1 995, wtq 13 984, wtq 11 987, wtq 7 992, wtq 6 994,
    wtq 1 1000, wtq 40 962, wtq 3 1000, wtq 13 991, wtq 292 713, wtq 11 995, wtq 2 1005, wtq 22 986, wtq 8 1001, wtq 11 999,
    wtq 7 1004, wtq 30 982, wtq 1 1012, wtq 4 1010, wtq 51 964, wtq 1 1015, wtq 28 989, wtq 4 1014, wtq 7 1012, wtq 1 1019]

lemma cubic_1021 : ∀ n : ℕ, 1021 ≤ n → n ≤ 1120 →
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = n ∧ (x ^ 3 + y * (y + 1) / 2).Prime := by
  intro n h1 h2
  interval_cases n
  exacts [wtq 4 1017, wtq 16 1006, wtq 7 1016, wtq 1 1023, wtq 1 1024, wtq 16 1010, wtq 3 1024, wtq 2 1026, wtq 52 977, wtq 7 1023,
    wtq 7 1024, wtq 1 1031, wtq 4 1029, wtq 19 1015, wtq 31 1004, wtq 2 1034, wtq 8 1029, wtq 4 1034, wtq 7 1032, wtq 86 954,
    wtq 4 1037, wtq 3 1039, wtq 10 1033, wtq 82 962, wtq 81 964, wtq 16 1030, wtq 67 980, wtq 1 1047, wtq 4 1045, wtq 31 1019,
    wtq 2 1049, wtq 5 1047, wtq 4 1049, wtq 12 1042, wtq 71 984, wtq 1 1055, wtq 5 1052, wtq 16 1042, wtq 22 1037, wtq 37 1023,
    wtq 4 1057, wtq 31 1031, wtq 3 1060, wtq 1 1063, wtq 16 1049, wtq 16 1050, wtq 2 1065, wtq 37 1031, wtq 13 1056, wtq 16 1054,
    wtq 10 1061, wtq 2 1070, wtq 1 1072, wtq 16 1058, wtq 46 1029, wtq 5 1071, wtq 1 1076, wtq 8 1070, wtq 11 1068, wtq 22 1058,
    wtq 9 1072, wtq 7 1075, wtq 31 1052, wtq 2 1082, wtq 52 1033, wtq 16 1070, wtq 2 1085, wtq 49 1039, wtq 4 1085, wtq 11 1079,
    wtq 2 1089, wtq 1 1091, wtq 1 1092, wtq 8 1086, wtq 7 1088, wtq 2 1094, wtq 13 1084, wtq 43 1055, wtq 19 1080, wtq 37 1063,
    wtq 1 1100, wtq 3 1099, wtq 2 1101, wtq 1 1103, wtq 36 1069, wtq 16 1090, wtq 7 1100, wtq 1 1107, wtq 1 1108, wtq 7 1103,
    wtq 3 1108, wtq 1 1111, wtq 64 1049, wtq 4 1110, wtq 7 1108, wtq 22 1094, wtq 21 1096, wtq 11 1107, wtq 58 1061, wtq 2 1118]

lemma cubic_1121 : ∀ n : ℕ, 1121 ≤ n → n ≤ 1220 →
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = n ∧ (x ^ 3 + y * (y + 1) / 2).Prime := by
  intro n h1 h2
  interval_cases n
  exacts [wtq 4 1117, wtq 7 1115, wtq 3 1120, wtq 37 1087, wtq 1 1124, wtq 3 1123, wtq 2 1125, wtq 34 1094, wtq 13 1116, wtq 7 1123,
    wtq 67 1064, wtq 6 1126, wtq 1 1132, wtq 16 1118, wtq 2 1133, wtq 2 1134, wtq 16 1121, wtq 35 1103, wtq 22 1117, wtq 157 983,
    wtq 5 1136, wtq 7 1135, wtq 7 1136, wtq 1 1143, wtq 16 1129, wtq 7 1139, wtq 3 1144, wtq 1 1147, wtq 28 1121, wtq 16 1134,
    wtq 2 1149, wtq 37 1115, wtq 8 1145, wtq 4 1150, wtq 106 1049, wtq 21 1135, wtq 1 1156, wtq 7 1151, wtq 7 1152, wtq 26 1134,
    wtq 1 1160, wtq 16 1146, wtq 7 1156, wtq 22 1142, wtq 16 1149, wtq 16 1150, wtq 10 1157, wtq 9 1159, wtq 1 1168, wtq 76 1094,
    wtq 2 1169, wtq 10 1162, wtq 25 1148, wtq 4 1170, wtq 11 1164, wtq 10 1166, wtq 16 1161, wtq 4 1174, wtq 7 1172, wtq 21 1159,
    wtq 4 1177, wtq 76 1106, wtq 2 1181, wtq 13 1171, wtq 16 1169, wtq 3 1183, wtq 7 1180, wtq 1 1187, wtq 1 1188, wtq 31 1159,
    wtq 7 1184, wtq 21 1171, wtq 8 1185, wtq 7 1187, wtq 6 1189, wtq 17 1179, wtq 16 1181, wtq 8 1190, wtq 2 1197, wtq 22 1178,
    wtq 9 1192, wtq 8 1194, wtq 34 1169, wtq 9 1195, wtq 32 1173, wtq 4 1202, wtq 2 1205, wtq 5 1203, wtq 1 1208, wtq 16 1194,
    wtq 19 1192, wtq 1 1211, wtq 4 1209, wtq 7 1207, wtq 151 1064, wtq 1 1215, wtq 8 1209, wtq 31 1187, wtq 7 1212, wtq 1 1219]

lemma cubic_1221 : ∀ n : ℕ, 1221 ≤ n → n ≤ 1320 →
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = n ∧ (x ^ 3 + y * (y + 1) / 2).Prime := by
  intro n h1 h2
  interval_cases n
  exacts [wtq 1 1220, wtq 23 1199, wtq 7 1216, wtq 13 1211, wtq 1 1224, wtq 7 1219, wtq 10 1217, wtq 18 1210, wtq 16 1213, wtq 7 1223,
    wtq 6 1225, wtq 26 1206, wtq 4 1229, wtq 3 1231, wtq 2 1233, wtq 37 1199, wtq 5 1232, wtq 8 1230, wtq 19 1220, wtq 6 1234,
    wtq 1 1240, wtq 7 1235, wtq 2 1241, wtq 1 1243, wtq 37 1208, wtq 15 1231, wtq 50 1197, wtq 58 1190, wtq 1 1248, wtq 16 1234,
    wtq 7 1244, wtq 2 1250, wtq 1 1252, wtq 16 1238, wtq 6 1249, wtq 13 1243, wtq 16 1241, wtq 3 1255, wtq 11 1248, wtq 22 1238,
    wtq 9 1252, wtq 11 1251, wtq 7 1256, wtq 9 1255, wtq 1 1264, wtq 52 1214, wtq 3 1264, wtq 2 1266, wtq 28 1241, wtq 36 1234,
    wtq 11 1260, wtq 97 1175, wtq 1 1272, wtq 8 1266, wtq 7 1268, wtq 2 1274, wtq 13 1264, wtq 7 1271, wtq 11 1268, wtq 1 1279,
    wtq 52 1229, wtq 16 1266, wtq 14 1269, wtq 13 1271, wtq 32 1253, wtq 8 1278, wtq 31 1256, wtq 1 1287, wtq 1 1288, wtq 7 1283,
    wtq 3 1288, wtq 2 1290, wtq 13 1280, wtq 3 1291, wtq 86 1209, wtq 1 1295, wtq 1 1296, wtq 4 1294, wtq 19 1280, wtq 1 1299,
    wtq 17 1284, wtq 100 1202, wtq 11 1292, wtq 13 1291, wtq 37 1268, wtq 11 1295, wtq 31 1276, wtq 130 1178, wtq 73 1236, wtq 32 1278,
    wtq 7 1304, wtq 2 1310, wtq 4 1309, wtq 4 1310, wtq 2 1313, wtq 26 1290, wtq 13 1304, wtq 12 1306, wtq 23 1296, wtq 166 1154]

lemma cubic_1321 : ∀ n : ℕ, 1321 ≤ n → n ≤ 1420 →
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = n ∧ (x ^ 3 + y * (y + 1) / 2).Prime := by
  intro n h1 h2
  interval_cases n
  exacts [wtq 8 1313, wtq 11 1311, wtq 10 1313, wtq 6 1318, wtq 16 1309, wtq 4 1322, wtq 7 1320, wtq 13 1315, wtq 4 1325, wtq 16 1314,
    wtq 34 1297, wtq 10 1322, wtq 8 1325, wtq 7 1327, wtq 67 1268, wtq 6 1330, wtq 1 1336, wtq 19 1319, wtq 6 1333, wtq 2 1338,
    wtq 16 1325, wtq 3 1339, wtq 10 1333, wtq 58 1286, wtq 1 1344, wtq 7 1339, wtq 7 1340, wtq 2 1346, wtq 4 1345, wtq 16 1334,
    wtq 2 1349, wtq 5 1347, wtq 1 1352, wtq 7 1347, wtq 11 1344, wtq 13 1343, wtq 8 1349, wtq 16 1342, wtq 7 1352, wtq 21 1339,
    wtq 4 1357, wtq 7 1355, wtq 27 1336, wtq 29 1335, wtq 1 1364, wtq 4 1362, wtq 2 1365, wtq 22 1346, wtq 44 1325, wtq 31 1339,
    wtq 10 1361, wtq 17 1355, wtq 1 1372, wtq 43 1331, wtq 7 1368, wtq 26 1350, wtq 1 1376, wtq 4 1374, wtq 22 1357, wtq 37 1343,
    wtq 5 1376, wtq 20 1362, wtq 7 1376, wtq 1 1383, wtq 16 1369, wtq 16 1370, wtq 11 1376, wtq 5 1383, wtq 4 1385, wtq 12 1378,
    wtq 10 1381, wtq 1 1391, wtq 9 1384, wtq 7 1387, wtq 7 1388, wtq 6 1390, wtq 16 1381, wtq 7 1391, wtq 3 1396, wtq 37 1363,
    wtq 16 1385, wtq 3 1399, wtq 10 1393, wtq 49 1355, wtq 12 1393, wtq 8 1398, wtq 31 1376, wtq 1 1407, wtq 8 1401, wtq 16 1394,
    wtq 30 1381, wtq 1 1411, wtq 16 1397, wtq 43 1371, wtq 22 1393, wtq 1 1415, wtq 16 1401, wtq 16 1402, wtq 19 1400, wtq 6 1414]

lemma cubic_1421 : ∀ n : ℕ, 1421 ≤ n → n ≤ 1500 →
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = n ∧ (x ^ 3 + y * (y + 1) / 2).Prime := by
  intro n h1 h2
  interval_cases n
  exacts [wtq 1 1420, wtq 16 1406, wtq 3 1420, wtq 41 1383, wtq 301 1124, wtq 3 1423, wtq 2 1425, wtq 1 1427, wtq 4 1425, wtq 16 1414,
    wtq 10 1421, wtq 2 1430, wtq 1 1432, wtq 4 1430, wtq 47 1388, wtq 2 1434, wtq 25 1412, wtq 3 1435, wtq 7 1432, wtq 82 1358,
    wtq 9 1432, wtq 8 1434, wtq 22 1421, wtq 2 1442, wtq 1 1444, wtq 16 1430, wtq 15 1432, wtq 2 1446, wtq 1 1448, wtq 11 1439,
    wtq 19 1432, wtq 25 1427, wtq 5 1448, wtq 4 1450, wtq 31 1424, wtq 5 1451, wtq 13 1444, wtq 7 1451, wtq 3 1456, wtq 2 1458,
    wtq 1 1460, wtq 15 1447, wtq 2 1461, wtq 22 1442, wtq 1 1464, wtq 4 1462, wtq 58 1409, wtq 14 1454, wtq 1 1468, wtq 16 1454,
    wtq 6 1465, wtq 5 1467, wtq 4 1469, wtq 12 1462, wtq 7 1468, wtq 13 1463, wtq 1 1476, wtq 7 1471, wtq 7 1472, wtq 1 1479,
    wtq 5 1476, wtq 40 1442, wtq 11 1472, wtq 1 1483, wtq 1 1484, wtq 4 1482, wtq 22 1465, wtq 37 1451, wtq 8 1481, wtq 11 1479,
    wtq 43 1448, wtq 2 1490, wtq 17 1476, wtq 4 1490, wtq 82 1413, wtq 1 1495, wtq 16 1481, wtq 12 1486, wtq 2 1497, wtq 1 1499]
end

end OMA.P_oeis_a228430_R1_H2_R1_H1

open OMA.P_oeis_a228430_R1_H2_R1_H1 in
theorem OMA.solution : OMA.R_oeis_a228430_R1_H2_R1.H1 := by
  refine ⟨fun n h1 h2 => ?_, fun n h1 h2 => ?_⟩
  · by_cases c0 : n ≤ 420
    · exact quartic_321 n (by omega) c0
    by_cases c1 : n ≤ 520
    · exact quartic_421 n (by omega) c1
    by_cases c2 : n ≤ 620
    · exact quartic_521 n (by omega) c2
    by_cases c3 : n ≤ 720
    · exact quartic_621 n (by omega) c3
    by_cases c4 : n ≤ 820
    · exact quartic_721 n (by omega) c4
    by_cases c5 : n ≤ 920
    · exact quartic_821 n (by omega) c5
    by_cases c6 : n ≤ 1020
    · exact quartic_921 n (by omega) c6
    by_cases c7 : n ≤ 1120
    · exact quartic_1021 n (by omega) c7
    by_cases c8 : n ≤ 1220
    · exact quartic_1121 n (by omega) c8
    by_cases c9 : n ≤ 1320
    · exact quartic_1221 n (by omega) c9
    by_cases c10 : n ≤ 1420
    · exact quartic_1321 n (by omega) c10
    exact quartic_1421 n (by omega) h2
  · by_cases c0 : n ≤ 420
    · exact cubic_321 n (by omega) c0
    by_cases c1 : n ≤ 520
    · exact cubic_421 n (by omega) c1
    by_cases c2 : n ≤ 620
    · exact cubic_521 n (by omega) c2
    by_cases c3 : n ≤ 720
    · exact cubic_621 n (by omega) c3
    by_cases c4 : n ≤ 820
    · exact cubic_721 n (by omega) c4
    by_cases c5 : n ≤ 920
    · exact cubic_821 n (by omega) c5
    by_cases c6 : n ≤ 1020
    · exact cubic_921 n (by omega) c6
    by_cases c7 : n ≤ 1120
    · exact cubic_1021 n (by omega) c7
    by_cases c8 : n ≤ 1220
    · exact cubic_1121 n (by omega) c8
    by_cases c9 : n ≤ 1320
    · exact cubic_1221 n (by omega) c9
    by_cases c10 : n ≤ 1420
    · exact cubic_1321 n (by omega) c10
    exact cubic_1421 n (by omega) h2
