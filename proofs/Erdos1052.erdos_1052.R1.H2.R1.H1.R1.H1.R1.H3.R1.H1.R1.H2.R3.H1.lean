import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R3
open List (mem_nil_iff)
open Finset

/- References:
Adam Carter, exponent 577 reduction and Lucas certificates, 2026, https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H3.R1.H1.R1.H2.R1.lean
Édouard Lucas, Lucas primality criterion (1876), Mathlib formalization at https://leanprover-community.github.io/mathlib4_docs/Mathlib/NumberTheory/LucasPrimality.html
-/

namespace OMA.Exponent577Bound

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 hiding H1 H2 H3 main
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1 hiding H1 H2 H3 main
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H3_R1 hiding H1 H2 main
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1 hiding H1 H2 main

/-- Modular exponentiation in base-256 chunks with fuel. -/
def powMod (v : ℕ) : ℕ → ℕ → ℕ → ℕ
  | 0, _, _ => 1 % v
  | f + 1, b, e => powMod v f b (e / 256) ^ 256 * b ^ (e % 256) % v

theorem powMod_eq (v b f e : ℕ) (h : e < 256 ^ f) : powMod v f b e = b ^ e % v := by
  induction f generalizing e with
  | zero =>
    rw [pow_zero] at h
    obtain rfl : e = 0 := by omega
    simp [powMod]
  | succ f ih =>
    rw [pow_succ] at h
    rw [powMod, ih _ (by omega), ← Nat.mod_mul_mod, ← Nat.pow_mod, Nat.mod_mul_mod, ← pow_mul, ← pow_add,
      Nat.div_add_mod']

theorem castPow (p a e : ℕ) (hp : 1 < p) (he : e < 256 ^ 116) :
    (a : ZMod p) ^ e = 1 ↔ powMod p 116 a e = 1 := by
  rw [powMod_eq p a 116 e he, ← Nat.cast_pow, ← Nat.cast_one (R := ZMod p), ZMod.natCast_eq_natCast_iff]
  change a ^ e % p = 1 % p ↔ _
  rw [Nat.mod_eq_of_lt hp]

/-- A Lucas certificate checked by the kernel; `l` lists the prime powers of `p - 1`. -/
theorem lucasN (p a : ℕ) (l : List (ℕ × ℕ)) (hfac : ∀ q ∈ l, q.1.Prime := by
      simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true]
      norm_num)
    (hp : 1 < p := by norm_num) (hb : p < 256 ^ 116 := by norm_num)
    (hprod : p - 1 = (l.map fun q => q.1 ^ q.2).prod := by decide +kernel)
    (hmain : powMod p 116 a (p - 1) = 1 := by decide +kernel)
    (hsub : l.all (fun q => powMod p 116 a ((p - 1) / q.1) != 1) = true := by decide +kernel) :
    p.Prime := by
  refine lucas_primality p a ((castPow p a _ hp (by omega)).2 hmain) fun q hq hd => ?_
  rw [hprod] at hd
  obtain ⟨_, hy, hqx⟩ := (Prime.dvd_prod_iff hq.prime).1 hd
  obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hy
  obtain rfl := (Nat.prime_dvd_prime_iff_eq hq (hfac x hx)).1 (hq.dvd_of_dvd_pow hqx)
  have := Nat.div_le_self (p - 1) x.1
  rw [ne_eq, castPow p a _ hp (by omega)]
  simpa using (List.all_eq_true.1 hsub) x hx

private theorem prime_3953908627 : Nat.Prime 3953908627 :=
  lucasN 3953908627 2 [(2, 1), (3, 1), (19, 1), (34683409, 1)]

private theorem prime_3629688119587 : Nat.Prime 3629688119587 :=
  lucasN 3629688119587 2 [(2, 1), (3, 3), (17, 1), (3953908627, 1)]
    fun q hq => by simp only [List.mem_cons, mem_nil_iff, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl <;> first | exact prime_3953908627 | norm_num

private theorem prime_3810279622288931599 : Nat.Prime 3810279622288931599 :=
  lucasN 3810279622288931599 6 [(2, 1), (3, 1), (174959, 1), (3629688119587, 1)]
    fun q hq => by simp only [List.mem_cons, mem_nil_iff, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl <;> first | exact prime_3629688119587 | norm_num

private theorem prime_185901652872784317405136897 : Nat.Prime 185901652872784317405136897 :=
  lucasN 185901652872784317405136897 13 [(2, 11), (3, 2), (2647, 1), (3810279622288931599, 1)]
    fun q hq => by simp only [List.mem_cons, mem_nil_iff, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl <;> first | exact prime_3810279622288931599 | norm_num

private theorem prime_3700679913173 : Nat.Prime 3700679913173 :=
  lucasN 3700679913173 2 [(2, 2), (11, 1), (17, 1), (5399, 1), (916361, 1)]

private theorem prime_2205605228251109 : Nat.Prime 2205605228251109 :=
  lucasN 2205605228251109 2 [(2, 2), (149, 1), (3700679913173, 1)]
    fun q hq => by simp only [List.mem_cons, mem_nil_iff, or_false] at hq; rcases hq with rfl | rfl | rfl <;> first | exact prime_3700679913173 | norm_num

private theorem prime_3948098218524526031602723267 : Nat.Prime 3948098218524526031602723267 :=
  lucasN 3948098218524526031602723267 3 [(2, 1), (3, 1), (19, 1), (877, 1), (17904233, 1), (2205605228251109, 1)]
    fun q hq => by simp only [List.mem_cons, mem_nil_iff, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact prime_2205605228251109 | norm_num

private theorem prime_18192836590961015953625348814337 : Nat.Prime 18192836590961015953625348814337 :=
  lucasN 18192836590961015953625348814337 5 [(2, 9), (3, 2), (3948098218524526031602723267, 1)]
    fun q hq => by simp only [List.mem_cons, mem_nil_iff, or_false] at hq; rcases hq with rfl | rfl | rfl <;> first | exact prime_3948098218524526031602723267 | norm_num

private theorem prime_146246987 : Nat.Prime 146246987 :=
  lucasN 146246987 2 [(2, 1), (47, 1), (1555819, 1)]

private theorem prime_81754966841140318493187568203841 : Nat.Prime 81754966841140318493187568203841 :=
  lucasN 81754966841140318493187568203841 13 [(2, 6), (3, 2), (5, 1), (9601, 1), (22153, 1), (67187, 1), (13583149, 1), (146246987, 1)]
    fun q hq => by simp only [List.mem_cons, mem_nil_iff, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact prime_146246987 | norm_num

private theorem prime_77826286120321 : Nat.Prime 77826286120321 :=
  lucasN 77826286120321 19 [(2, 7), (3, 2), (5, 1), (31, 1), (101, 1), (4315397, 1)]

private theorem prime_70613232600577 : Nat.Prime 70613232600577 :=
  lucasN 70613232600577 5 [(2, 9), (3, 1), (1889, 1), (24336769, 1)]

private theorem prime_1207308227627 : Nat.Prime 1207308227627 :=
  lucasN 1207308227627 2 [(2, 1), (29, 1), (37, 1), (151, 1), (3725731, 1)]

private theorem prime_267037263019450369 : Nat.Prime 267037263019450369 :=
  lucasN 267037263019450369 14 [(2, 13), (3, 3), (1207308227627, 1)]
    fun q hq => by simp only [List.mem_cons, mem_nil_iff, or_false] at hq; rcases hq with rfl | rfl | rfl <;> first | exact prime_1207308227627 | norm_num

private theorem prime_762637039 : Nat.Prime 762637039 :=
  lucasN 762637039 3 [(2, 1), (3, 1), (197, 1), (401, 1), (1609, 1)]

private theorem prime_56227703611393 : Nat.Prime 56227703611393 :=
  lucasN 56227703611393 5 [(2, 13), (3, 2), (762637039, 1)]
    fun q hq => by simp only [List.mem_cons, mem_nil_iff, or_false] at hq; rcases hq with rfl | rfl | rfl <;> first | exact prime_762637039 | norm_num

private theorem prime_282429005041 : Nat.Prime 282429005041 :=
  lucasN 282429005041 23 [(2, 4), (3, 12), (5, 1), (7, 1), (13, 1), (73, 1)]

private theorem prime_24127552321 : Nat.Prime 24127552321 :=
  lucasN 24127552321 17 [(2, 6), (3, 1), (5, 1), (25132867, 1)]

private theorem prime_602627329 : Nat.Prime 602627329 :=
  lucasN 602627329 7 [(2, 8), (3, 2), (261557, 1)]

private theorem prime_96948097 : Nat.Prime 96948097 :=
  lucasN 96948097 15 [(2, 7), (3, 1), (7, 1), (36067, 1)]

private theorem prime_1418632417 : Nat.Prime 1418632417 :=
  lucasN 1418632417 10 [(2, 5), (3, 2), (19, 1), (31, 1), (8363, 1)]

private theorem prime_seed : Nat.Prime 49762705254736861825730168682118223754517254694359539862318946038397061197945445489216931034926989062524665274047438636047909067948173191881685382112221108193727849587296445182890088044930342441313503006102645646946371168360442782710862336005262315091673654492534620449045441 :=
  lucasN 49762705254736861825730168682118223754517254694359539862318946038397061197945445489216931034926989062524665274047438636047909067948173191881685382112221108193727849587296445182890088044930342441313503006102645646946371168360442782710862336005262315091673654492534620449045441 11 [(2, 6), (3, 1), (5, 1), (7, 1), (13, 1), (17, 1), (19, 1), (37, 1), (41, 1), (73, 1), (97, 1), (193, 1), (577, 1), (757, 1), (769, 1), (1153, 1), (6481, 1), (7297, 1), (64513, 1), (68737, 1), (76801, 1), (530713, 1), (21523361, 1), (96948097, 1), (602627329, 1), (1418632417, 1), (24127552321, 1), (282429005041, 1), (56227703611393, 1), (70613232600577, 1), (77826286120321, 1), (926510094425921, 1), (267037263019450369, 1), (185901652872784317405136897, 1), (18192836590961015953625348814337, 1), (81754966841140318493187568203841, 1)]
    fun q hq => by simp only [List.mem_cons, mem_nil_iff, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact prime_96948097 | exact prime_602627329 | exact prime_1418632417 | exact prime_24127552321 | exact prime_282429005041 | exact prime_56227703611393 | exact prime_70613232600577 | exact prime_77826286120321 | exact prime_926510094425921 | exact prime_267037263019450369 | exact prime_185901652872784317405136897 | exact prime_18192836590961015953625348814337 | exact prime_81754966841140318493187568203841 | norm_num

private theorem prime_53703966166793 : Nat.Prime 53703966166793 :=
  lucasN 53703966166793 3 [(2, 3), (571, 1), (2777, 1), (4233547, 1)]

private theorem prime_119137231 : Nat.Prime 119137231 :=
  lucasN 119137231 6 [(2, 1), (3, 4), (5, 1), (147083, 1)]

-- The prime factors forced by the seed eventually give 11 two distinct sources.
private theorem kill3_e577 {m e : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 3 ^ e) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ e * ∏ p ∈ P, p)
    (hd : 1 + 3 ^ 577 ∣ 1 + 3 ^ e) : False := by
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ e → c ∈ ({3} : Finset ℕ) :=
    prime_dvd_prime_pow (by norm_num)
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (mem_singleton.1 h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  have seed_mem : 49762705254736861825730168682118223754517254694359539862318946038397061197945445489216931034926989062524665274047438636047909067948173191881685382112221108193727849587296445182890088044930342441313503006102645646946371168360442782710862336005262315091673654492534620449045441 ∈ P := S7 49762705254736861825730168682118223754517254694359539862318946038397061197945445489216931034926989062524665274047438636047909067948173191881685382112221108193727849587296445182890088044930342441313503006102645646946371168360442782710862336005262315091673654492534620449045441 prime_seed (by norm_num) (hnz (by norm_num))
    ((by rw [show (3:ℕ) ^ 577 = 3 ^ 200 * (3 ^ 200 * 3 ^ 177) by rw [← pow_add, ← pow_add]]; norm_num : 49762705254736861825730168682118223754517254694359539862318946038397061197945445489216931034926989062524665274047438636047909067948173191881685382112221108193727849587296445182890088044930342441313503006102645646946371168360442782710862336005262315091673654492534620449045441 ∣ 1 + 3 ^ 577).trans hd)
  have g53703966166793 : 53703966166793 ∈ P := S1 53703966166793 prime_53703966166793 (by norm_num) (hnz (by norm_num)) 49762705254736861825730168682118223754517254694359539862318946038397061197945445489216931034926989062524665274047438636047909067948173191881685382112221108193727849587296445182890088044930342441313503006102645646946371168360442782710862336005262315091673654492534620449045441 seed_mem (by norm_num)
  have g119137231 : 119137231 ∈ P := S1 119137231 prime_119137231 (by norm_num) (hnz (by norm_num)) 53703966166793 g53703966166793 (by norm_num)
  have g1297 : 1297 ∈ P := S1 1297 (by norm_num) (by norm_num) (hnz (by norm_num)) 119137231 g119137231 (by norm_num)
  have g5741 : 5741 ∈ P := S1 5741 (by norm_num) (by norm_num) (hnz (by norm_num)) 119137231 g119137231 (by norm_num)
  have := S3 11 (by norm_num) (by norm_num) (hnz (by norm_num)) 1297 g1297 5741 g5741 (by norm_num) (by norm_num)
  omega

-- The balance equation of n, in the form used by the kill lemmas.
private theorem kill_at {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hiff : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 3)
    (k : ∀ (m : ℕ) (P : Finset ℕ), (∀ p ∈ P, p.Prime ∧ p ≠ 2) →
      (2 ^ m + 1) * (1 + 3 ^ n.factorization 3) * ∏ p ∈ P, (p + 1) =
        2 ^ (m + 1) * 3 ^ n.factorization 3 * ∏ p ∈ P, p → False) : False := by
  have hn0 : n ≠ 0 := h.2.ne'
  have hs : ∀ r ∈ n.primeFactors, r ≠ 2 → r ≠ 3 → n.factorization r = 1 := by
    intro r hr hr2 hr3
    have hrp := Nat.prime_of_mem_primeFactors hr
    have hpos := hrp.factorization_pos_of_dvd hn0 (Nat.dvd_of_mem_primeFactors hr)
    have : ¬ 2 ≤ n.factorization r := fun he' =>
      hr3 ((hiff r).1 ⟨hrp, hr2, (hrp.pow_dvd_iff_le_factorization hn0).2 he'⟩)
    omega
  have h3sq := (hiff 3).2 rfl
  have he2 : 2 ≤ n.factorization 3 :=
    (Nat.prime_three.pow_dvd_iff_le_factorization hn0).1 h3sq.2.2
  have h3n : 3 ∣ n := Nat.dvd_of_factorization_pos (by omega)
  have h3pf : 3 ∈ n.primeFactors := Nat.mem_primeFactors.2 ⟨Nat.prime_three, h3n, hn0⟩
  obtain ⟨hP, E⟩ := kernel_balance_one h h3pf (by norm_num) hs
  exact k _ _ hP E

theorem impossible {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hiff : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 3)
    (he : n.factorization 3 = 577) : False :=
  kill_at h hiff (fun _ _ hP E => kill3_e577 hP E (by rw [he]))

end OMA.Exponent577Bound

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R3.H1 := by
  refine ⟨0, ?_⟩
  intro n h hiff he _
  exact (OMA.Exponent577Bound.impossible h hiff he).elim
