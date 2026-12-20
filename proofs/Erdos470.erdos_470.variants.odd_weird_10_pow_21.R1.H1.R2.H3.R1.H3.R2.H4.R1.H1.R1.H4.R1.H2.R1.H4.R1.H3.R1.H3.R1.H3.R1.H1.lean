import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H3_R2_H4_R1_H1_R1_H4_R1_H2_R1_H4_R1_H3_R1_H3_R1_H3_R1
open Bool (and_eq_true or_eq_true)
open List (all_eq_true foldr_cons mem_range'_1 mem_toFinset nodup_cons nodup_nil range')
open Nat (Deficient blt le_of_dvd mem_properDivisors mod_lt one_le_pow)
open Finset (mem_image range sdiff_subset sum_insert sum_sdiff)
open ArithmeticFunction (sigma sigma_apply)

/-! Proof of Erdos470.erdos_470.variants.odd_weird_10_pow_21.R1.H1.R2.H3.R1.H3.R2.H4.R1.H1.R1.H4.R1.H2.R1.H4.R1.H3.R1.H3.R1.H3.R1.H1 (s199, the s185 and s188 general gap method as extended by s193 and s199). The link fixes the prefix and leaves 5 more primes, the first at least 45. Premises of this step cover the listed first primes and exponent cases. Otherwise a kernel table checks, for every exponent box of the prefix, either abundance of the prefix, or a subset-sum interval for its proper divisors (threshold 23, small sums other than 2, 7, 11, 22 come from divisors of 3772575) and, for every first prime and exponent, either a gcd g of sigma(n1) and 2 n1 with g at least 6 and no hole a multiple of g, or a bounded search over the later primes (s199) in which every branch ends in a non-deficient proper divisor, a gcd test as above, or a last-prime check: abundance bounds the last prime, at exponent 2 or more it is forced, and the subset-sum gap left at the last step is not a hole. The gap argument then grows the subset sums along each later prime and closes with the complement lemma. Divisor-sum lemmas, subset-sum intervals and the complement lemma follow the box proofs of bdolan02 (PRs 235310, 235023) and the s185 and s188 files. -/
namespace Erdos470S199A21

private def sigmaPE (p : ℕ) : ℕ → ℕ
  | 0 => 1
  | e + 1 => sigmaPE p e + p ^ (e + 1)

private lemma sigmaPE_pos (p e : ℕ) : 0 < sigmaPE p e := by
  induction e with
  | zero => simp [sigmaPE]
  | succ e ih => simp only [sigmaPE]; exact Nat.add_pos_left ih _

private lemma sigmaPE_ge_pow (p e : ℕ) : p ^ e ≤ sigmaPE p e := by
  cases e with
  | zero => simp [sigmaPE]
  | succ e => simp only [sigmaPE]; exact Nat.le_add_left _ _

private lemma sigmaPE_eq_sum (p e : ℕ) :
    sigmaPE p e = ∑ i ∈ range (e + 1), p ^ i := by
  induction e with
  | zero => simp [sigmaPE]
  | succ e ih => rw [sigmaPE, Finset.sum_range_succ, ih]

private lemma sum_divisors_prime_pow_eq_sigmaPE {p : ℕ} (hp : p.Prime) (e : ℕ) :
    ∑ d ∈ (p ^ e).divisors, d = sigmaPE p e := by
  rw [Nat.sum_divisors_prime_pow hp, sigmaPE_eq_sum]

private lemma sigmaPE_succ_eq (p e : ℕ) :
    sigmaPE p (e + 1) = 1 + p * sigmaPE p e := by
  induction e with
  | zero => simp [sigmaPE]
  | succ e ih =>
    change sigmaPE p (e + 1) + p ^ (e + 2) = 1 + p * (sigmaPE p e + p ^ (e + 1))
    rw [ih]
    have hpow : p * p ^ (e + 1) = p ^ (e + 2) := by rw [← pow_succ']
    rw [mul_add, hpow]; ring

private lemma sum_divisors_mul_coprime {a b : ℕ} (h : Nat.Coprime a b) :
    ∑ d ∈ (a * b).divisors, d = (∑ d ∈ a.divisors, d) * (∑ d ∈ b.divisors, d) := by
  have h1 : (sigma 1) (a * b) =
      (sigma 1) a * (sigma 1) b :=
    ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime h
  simpa [sigma_apply] using h1

private lemma pseudoperfect_of_complement {n : ℕ} (hn : 0 < n)
    (hAb : 2 * n < ∑ d ∈ n.divisors, d)
    {T : Finset ℕ} (hT : T ⊆ n.properDivisors)
    (hsum : ∑ d ∈ T, d = (∑ d ∈ n.divisors, d) - 2 * n) :
    n.Pseudoperfect := by
  have hsplit : ∑ d ∈ n.divisors, d = (∑ d ∈ n.properDivisors, d) + n := by
    rw [← Nat.insert_self_properDivisors hn.ne', sum_insert Nat.self_notMem_properDivisors]; omega
  refine ⟨hn, n.properDivisors \ T, sdiff_subset, ?_⟩
  have hsdiff := sum_sdiff (f := fun d : ℕ => d) hT
  omega

private def ValidIvs (S : Finset ℕ) (ivs : List (ℕ × ℕ)) : Prop :=
  ∀ iv ∈ ivs, ∀ t, iv.1 ≤ t → t ≤ iv.2 → ∃ T ⊆ S, ∑ d ∈ T, d = t

private def pushIv (iv : ℕ × ℕ) : List (ℕ × ℕ) → List (ℕ × ℕ)
  | [] => [iv]
  | (a, b) :: rest =>
    if a ≤ iv.1 ∧ iv.1 ≤ b + 1 then (a, max b iv.2) :: rest
    else iv :: (a, b) :: rest

private lemma validIvs_pushIv {S : Finset ℕ} {iv : ℕ × ℕ} {acc : List (ℕ × ℕ)}
    (hiv : ∀ t, iv.1 ≤ t → t ≤ iv.2 → ∃ T ⊆ S, ∑ d ∈ T, d = t)
    (hacc : ValidIvs S acc) :
    ValidIvs S (pushIv iv acc) := by
  cases acc with
  | nil =>
    intro j hj t ht1 ht2
    simp only [pushIv, List.mem_singleton] at hj
    subst hj
    exact hiv t ht1 ht2
  | cons hd tl =>
    rcases hd with ⟨a, b⟩
    dsimp only [pushIv]
    split_ifs with h
    · intro j hj t ht1 ht2
      rcases List.mem_cons.1 hj with rfl | htl
      · by_cases htb : t ≤ b
        · exact hacc (a, b) (List.mem_cons_self ..) t ht1 htb
        · exact hiv t (by omega) (by omega)
      · exact hacc j (List.mem_cons_of_mem _ htl) t ht1 ht2
    · intro j hj t ht1 ht2
      rcases List.mem_cons.1 hj with rfl | htl
      · exact hiv t ht1 ht2
      · exact hacc j htl t ht1 ht2

private def mergeIvsRev : ℕ → List (ℕ × ℕ) → List (ℕ × ℕ) → List (ℕ × ℕ) → List (ℕ × ℕ)
  | 0, xs, ys, acc => xs ++ ys ++ acc
  | _ + 1, [], [], acc => acc
  | fuel + 1, x :: xs, [], acc => mergeIvsRev fuel xs [] (pushIv x acc)
  | fuel + 1, [], y :: ys, acc => mergeIvsRev fuel [] ys (pushIv y acc)
  | fuel + 1, x :: xs, y :: ys, acc =>
    if x.1 ≤ y.1 then mergeIvsRev fuel xs (y :: ys) (pushIv x acc)
    else mergeIvsRev fuel (x :: xs) ys (pushIv y acc)

private lemma validIvs_mergeIvsRev {S : Finset ℕ} :
    ∀ (fuel : ℕ) (xs ys acc : List (ℕ × ℕ)),
      ValidIvs S xs → ValidIvs S ys → ValidIvs S acc →
      ValidIvs S (mergeIvsRev fuel xs ys acc)
  | 0, xs, ys, acc, hxs, hys, hacc => by
    intro j hj t ht1 ht2
    simp only [mergeIvsRev, List.mem_append] at hj
    rcases hj with (h | h) | h
    exacts [hxs j h t ht1 ht2, hys j h t ht1 ht2, hacc j h t ht1 ht2]
  | _ + 1, [], [], acc, _, _, hacc => hacc
  | fuel + 1, x :: xs, [], acc, hxs, _, hacc =>
    validIvs_mergeIvsRev fuel xs [] (pushIv x acc)
      (fun j hj => hxs j (List.mem_cons_of_mem _ hj))
      (fun _ h => nomatch h)
      (validIvs_pushIv (hxs x (List.mem_cons_self ..)) hacc)
  | fuel + 1, [], y :: ys, acc, _, hys, hacc =>
    validIvs_mergeIvsRev fuel [] ys (pushIv y acc)
      (fun _ h => nomatch h)
      (fun j hj => hys j (List.mem_cons_of_mem _ hj))
      (validIvs_pushIv (hys y (List.mem_cons_self ..)) hacc)
  | fuel + 1, x :: xs, y :: ys, acc, hxs, hys, hacc => by
    dsimp only [mergeIvsRev]
    split_ifs
    · exact validIvs_mergeIvsRev fuel xs (y :: ys) (pushIv x acc)
        (fun j hj => hxs j (List.mem_cons_of_mem _ hj)) hys
        (validIvs_pushIv (hxs x (List.mem_cons_self ..)) hacc)
    · exact validIvs_mergeIvsRev fuel (x :: xs) ys (pushIv y acc)
        hxs (fun j hj => hys j (List.mem_cons_of_mem _ hj))
        (validIvs_pushIv (hys y (List.mem_cons_self ..)) hacc)

private def mergeIvs (xs ys : List (ℕ × ℕ)) : List (ℕ × ℕ) :=
  (mergeIvsRev (xs.length + ys.length + 1) xs ys []).reverse

private lemma validIvs_mergeIvs {S : Finset ℕ} {xs ys : List (ℕ × ℕ)}
    (hxs : ValidIvs S xs) (hys : ValidIvs S ys) :
    ValidIvs S (mergeIvs xs ys) := by
  intro j hj t ht1 ht2
  exact validIvs_mergeIvsRev _ xs ys [] hxs hys (fun _ h => nomatch h) j (List.mem_reverse.1 hj) t ht1 ht2

private def stepIvs (ivs : List (ℕ × ℕ)) (x : ℕ) : List (ℕ × ℕ) :=
  mergeIvs ivs (ivs.map fun iv => (iv.1 + x, iv.2 + x))

private lemma validIvs_stepIvs {S : Finset ℕ} {x : ℕ} {ivs : List (ℕ × ℕ)}
    (hx : x ∉ S) (h : ValidIvs S ivs) :
    ValidIvs (insert x S) (stepIvs ivs x) := by
  apply validIvs_mergeIvs
  · intro j hj t ht1 ht2
    obtain ⟨T, hT, hs⟩ := h j hj t ht1 ht2
    exact ⟨T, Finset.Subset.trans hT (Finset.subset_insert x S), hs⟩
  · intro j hj t ht1 ht2
    obtain ⟨iv, hiv, rfl⟩ := List.mem_map.1 hj
    obtain ⟨T, hT, hs⟩ := h iv hiv (t - x) (by omega) (by omega)
    have hnx : x ∉ T := fun hxt => hx (hT hxt)
    refine ⟨insert x T, Finset.insert_subset_insert x hT, ?_⟩
    rw [sum_insert hnx, hs]; omega

private def subsetSumIvs : List ℕ → List (ℕ × ℕ)
  | [] => [(0, 0)]
  | x :: xs => stepIvs (subsetSumIvs xs) x

private lemma validIvs_subsetSumIvs : ∀ (l : List ℕ), l.Nodup → ValidIvs l.toFinset (subsetSumIvs l)
  | [], _ => by
    intro j hj t ht1 ht2
    simp only [subsetSumIvs, List.mem_singleton] at hj
    subst hj
    refine ⟨∅, Finset.empty_subset _, ?_⟩
    simp; omega
  | x :: xs, hnd => by
    obtain ⟨hx, hnd'⟩ := nodup_cons.1 hnd
    have hnot : x ∉ xs.toFinset := by simpa [mem_toFinset] using hx
    have ih := validIvs_subsetSumIvs xs hnd'
    have hstep := validIvs_stepIvs hnot ih
    simpa [subsetSumIvs, List.toFinset_cons] using hstep

private def nodupBool : List ℕ → Bool
  | [] => true
  | x :: xs => !(xs.contains x) && nodupBool xs

private lemma nodup_of_nodupBool : ∀ {l : List ℕ}, nodupBool l = true → l.Nodup
  | [], _ => nodup_nil
  | x :: xs, h => by
    simp only [nodupBool, and_eq_true, Bool.not_eq_true'] at h
    refine nodup_cons.2 ⟨?_, nodup_of_nodupBool h.2⟩
    intro hmem
    have : xs.contains x = true := List.contains_iff_mem.2 hmem
    rw [h.1] at this; cases this

private lemma validIvs_sub {A B : Finset ℕ} {ivs : List (ℕ × ℕ)} (hAB : A ⊆ B) (h : ValidIvs A ivs) :
    ValidIvs B ivs := by
  intro iv hiv t h1 h2
  obtain ⟨T, hT, hs⟩ := h iv hiv t h1 h2
  exact ⟨T, hT.trans hAB, hs⟩

private def insD (x : ℕ) : List ℕ → List ℕ
  | [] => [x]
  | y :: ys => bif Nat.ble y x then x :: y :: ys else y :: insD x ys

private def divsD (fs : List (ℕ × ℕ)) : List ℕ :=
  (fs.foldr (fun pe acc => acc.flatMap (fun d => (List.range (pe.2 + 1)).map (fun i => d * pe.1 ^ i))) [1]).foldr insD []

private def containedB (ivs' ivs : List (ℕ × ℕ)) : Bool :=
  ivs'.all (fun iv => ivs.any (fun iv0 => decide (iv0.1 ≤ iv.1) && decide (iv.2 ≤ iv0.2)))

private lemma validIvs_contained {S : Finset ℕ} {ivs ivs' : List (ℕ × ℕ)} (hv : ValidIvs S ivs)
    (hc : containedB ivs' ivs = true) : ValidIvs S ivs' := by
  intro iv hiv t h1 h2
  obtain ⟨iv0, hiv0, h0⟩ := List.any_eq_true.1 (all_eq_true.1 hc iv hiv)
  simp only [and_eq_true, decide_eq_true_eq] at h0
  exact hv iv0 hiv0 t (by omega) (by omega)

private lemma sum_div_split {n : ℕ} (hn : 0 < n) :
    ∑ d ∈ n.divisors, d = (∑ d ∈ n.properDivisors, d) + n := by
  rw [← Nat.insert_self_properDivisors hn.ne', sum_insert Nat.self_notMem_properDivisors]
  omega

private lemma combine {A q B : ℕ} (hA : 0 < A) (hq : q.Prime) (hqA : ¬ q ∣ A) (hAB : A ∣ B)
    (hB : 0 < B) {U V : Finset ℕ} (hU : U ⊆ A.divisors) (hV : V ⊆ B.properDivisors) :
    ∃ T ⊆ (q * B).properDivisors, ∑ d ∈ T, d = ∑ d ∈ U, d + q * ∑ d ∈ V, d := by
  refine ⟨U ∪ V.image (fun v => q * v), ?_, ?_⟩
  · intro x hx
    rcases Finset.mem_union.1 hx with hx | hx
    · have hxA := Nat.mem_divisors.1 (hU hx)
      have h1 := le_of_dvd hA hxA.1
      have h2 := le_of_dvd hB hAB
      have h3 := hq.two_le
      rw [mem_properDivisors]
      refine ⟨dvd_trans hxA.1 (dvd_trans hAB (dvd_mul_left B q)), ?_⟩
      nlinarith
    · obtain ⟨v, hv, rfl⟩ := mem_image.1 hx
      have hv' := mem_properDivisors.1 (hV hv)
      rw [mem_properDivisors]
      exact ⟨Nat.mul_dvd_mul_left q hv'.1, Nat.mul_lt_mul_of_pos_left hv'.2 hq.pos⟩
  · have hdisj : Disjoint U (V.image (fun v => q * v)) := by
      rw [Finset.disjoint_left]
      intro x hxU hxV
      obtain ⟨v, _, rfl⟩ := mem_image.1 hxV
      exact hqA (dvd_trans (dvd_mul_right q v) (Nat.mem_divisors.1 (hU hxU)).1)
    rw [Finset.sum_union hdisj, Finset.sum_image
      (fun a _ b _ h => Nat.eq_of_mul_eq_mul_left hq.pos h), Finset.mul_sum]

private lemma sig_mul_pow {A q : ℕ} (hq : q.Prime) (hqA : ¬ q ∣ A) (j : ℕ) :
    ∑ d ∈ (A * q ^ j).divisors, d = (∑ d ∈ A.divisors, d) * sigmaPE q j := by
  rw [sum_divisors_mul_coprime
    (Nat.Coprime.pow_right _ ((Nat.Prime.coprime_iff_not_dvd hq).2 hqA).symm),
    sum_divisors_prime_pow_eq_sigmaPE hq]


private lemma sigmaPE_one (q : ℕ) : sigmaPE q 1 = q + 1 := by
  simp only [sigmaPE]; ring

/- ### Subset sums grow along a coprime prime power (threshold 23) -/

private def PP (A : ℕ) : Prop :=
  ∀ t, 23 ≤ t → t + 23 + A ≤ ∑ d ∈ A.divisors, d → ∃ U ⊆ A.properDivisors, ∑ d ∈ U, d = t

private def holes : List ℕ := [2, 7, 11, 22]

private def bad (b : ℕ) : Bool := holes.contains b

private def holesOK (g : ℕ) : Bool := holes.all (fun h => h % g != 0)

private def rep : ℕ → List ℕ
  | 1 => [1]
  | 3 => [3]
  | 4 => [1, 3]
  | 5 => [5]
  | 6 => [1, 5]
  | 8 => [3, 5]
  | 9 => [9]
  | 10 => [1, 9]
  | 12 => [3, 9]
  | 13 => [1, 3, 9]
  | 14 => [5, 9]
  | 15 => [15]
  | 16 => [1, 15]
  | 17 => [3, 5, 9]
  | 18 => [3, 15]
  | 19 => [1, 3, 15]
  | 20 => [5, 15]
  | 21 => [1, 5, 15]
  | _ => []

private def shf : ℕ → ℕ
  | 2 => 1
  | 7 => 1
  | 11 => 1
  | 22 => 1
  | _ => 0

private lemma rep_ok : ∀ b, b < 23 → bad b = false →
    (rep b).sum = b ∧ (rep b).Nodup ∧ ∀ x ∈ rep b, 3772575 % x = 0 ∧ x < 3772575 := by decide

private lemma shift_ok : ∀ b, b < 23 → bad b = true →
    bad (b - shf b) = false ∧ shf b ≤ b ∧ shf b ≤ 1 := by decide

private lemma holes_bad {g G : ℕ} (hh : holesOK g = true) (hd : g ∣ G) : bad G = false := by
  cases hb : bad G
  · rfl
  · exfalso
    have hm : G ∈ holes := List.contains_iff_mem.1 hb
    have h2 := all_eq_true.1 hh G hm
    rw [Nat.mod_eq_zero_of_dvd hd] at h2
    exact absurd h2 (by decide)

private lemma small_rep {B b : ℕ} (hP0 : 3772575 ∣ B) (hB : 3772575 ≤ B) (hb : b < 23) (hbad : bad b = false) :
    ∃ V ⊆ B.properDivisors, ∑ d ∈ V, d = b := by
  obtain ⟨hs, hnd, hx⟩ := rep_ok b hb hbad
  refine ⟨(rep b).toFinset, ?_, ?_⟩
  · intro x hxm
    have hx' := hx x (mem_toFinset.1 hxm)
    rw [mem_properDivisors]
    exact ⟨dvd_trans (Nat.dvd_of_mod_eq_zero hx'.1) hP0, by omega⟩
  · rw [List.sum_toFinset _ hnd]
    simpa using hs

private lemma half_core {A q B : ℕ} (hA : 3772575 ≤ A) (hP0 : 3772575 ∣ A) (hq : q.Prime) (hqA : ¬ q ∣ A)
    (hAB : A ∣ B) (hAleB : A ≤ B) (hPA : PP A) (hPB : PP B)
    (h1 : 2 * q + 45 + A ≤ ∑ d ∈ A.divisors, d)
    (h2 : (∑ d ∈ A.divisors, d) + 46 * q + q * A ≤ q * ∑ d ∈ A.divisors, d)
    (hmono : (∑ d ∈ A.divisors, d) + B ≤ (∑ d ∈ B.divisors, d) + A)
    (t : ℕ) (ht : 23 ≤ t)
    (ht2 : 2 * t + q * B ≤ (∑ d ∈ A.divisors, d) + q * ∑ d ∈ B.divisors, d) :
    ∃ U ⊆ (q * B).properDivisors, ∑ d ∈ U, d = t := by
  have hq2 := hq.two_le
  have hdm := Nat.div_add_mod (t - 23) q
  have hml := mod_lt (t - 23) hq.pos
  obtain ⟨a, b, hab, ha3, haq, hbb, hbt⟩ : ∃ a b, t = a + q * b ∧ 23 ≤ a ∧ a ≤ 2 * q + 22 ∧
      (b < 23 → bad b = false) ∧ q * b + 23 ≤ t := by
    by_cases hbad : (t - 23) / q < 23 ∧ bad ((t - 23) / q) = true
    · obtain ⟨hb1, hb2, hb3⟩ := shift_ok _ hbad.1 hbad.2
      have hqs : q * shf ((t - 23) / q) ≤ q * 1 := Nat.mul_le_mul_left q hb3
      have hqb : q * shf ((t - 23) / q) ≤ q * ((t - 23) / q) := Nat.mul_le_mul_left q hb2
      have hsub : q * ((t - 23) / q - shf ((t - 23) / q)) =
          q * ((t - 23) / q) - q * shf ((t - 23) / q) := Nat.mul_sub _ _ _
      exact ⟨23 + (t - 23) % q + q * shf ((t - 23) / q), (t - 23) / q - shf ((t - 23) / q),
        by omega, by omega, by omega, fun _ => hb1, by omega⟩
    · refine ⟨23 + (t - 23) % q, (t - 23) / q, by omega, by omega, by omega, ?_, by omega⟩
      intro hlt
      cases hbq : bad ((t - 23) / q)
      · rfl
      · exact absurd ⟨hlt, hbq⟩ hbad
  obtain ⟨U, hU, hUs⟩ := hPA a ha3 (by omega)
  have hV : ∃ V ⊆ B.properDivisors, ∑ d ∈ V, d = b := by
    rcases Nat.lt_or_ge b 23 with hb | hb
    · exact small_rep (dvd_trans hP0 hAB) (by omega) hb (hbb hb)
    · refine hPB b hb ?_
      by_contra hc
      have e1 : q * (∑ d ∈ B.divisors, d) < q * (b + 23 + B) :=
        Nat.mul_lt_mul_of_pos_left (by omega) hq.pos
      have e2 : q * ((∑ d ∈ A.divisors, d) + B) ≤ q * ((∑ d ∈ B.divisors, d) + A) :=
        Nat.mul_le_mul_left q hmono
      simp only [Nat.mul_add] at e1 e2
      omega
  obtain ⟨V, hVs, hVsum⟩ := hV
  obtain ⟨W, hW, hWs⟩ := combine (by omega) hq hqA hAB (by omega)
    (hU.trans Nat.properDivisors_subset_divisors) hVs
  exact ⟨W, hW, by rw [hWs, hUs, hVsum, hab]⟩

private lemma step {A q : ℕ} (hA : 3772575 ≤ A) (hP0 : 3772575 ∣ A) (hq : q.Prime) (hqA : ¬ q ∣ A) (hP : PP A)
    (h1 : 2 * q + 45 + A ≤ ∑ d ∈ A.divisors, d)
    (h2 : (∑ d ∈ A.divisors, d) + 46 * q + q * A ≤ q * ∑ d ∈ A.divisors, d) :
    ∀ j, PP (A * q ^ j) := by
  intro j
  induction j with
  | zero => simpa using hP
  | succ j ih =>
    have hq2 := hq.two_le
    have hX : 1 ≤ q ^ j := one_le_pow _ _ hq.pos
    have hXY := sigmaPE_ge_pow q j
    have hBpos : 0 < A * q ^ j := Nat.mul_pos (by omega) (by omega)
    have hAleB : A ≤ A * q ^ j := Nat.le_mul_of_pos_right A hX
    have hN : A * q ^ (j + 1) = q * (A * q ^ j) := by rw [pow_succ]; ring
    have hσB := sig_mul_pow hq hqA j
    have hσN : ∑ d ∈ (A * q ^ (j + 1)).divisors, d =
        (∑ d ∈ A.divisors, d) + q * ∑ d ∈ (A * q ^ j).divisors, d := by
      rw [sig_mul_pow hq hqA (j + 1), sigmaPE_succ_eq, hσB]; ring
    have hsA := sum_div_split (show 0 < A by omega)
    have hAσ : A ≤ ∑ d ∈ A.divisors, d := by omega
    have hmono : (∑ d ∈ A.divisors, d) + A * q ^ j ≤ (∑ d ∈ (A * q ^ j).divisors, d) + A := by
      rw [hσB]
      have k1 : (∑ d ∈ A.divisors, d) * q ^ j ≤ (∑ d ∈ A.divisors, d) * sigmaPE q j :=
        Nat.mul_le_mul_left _ hXY
      have k2 : ((∑ d ∈ A.divisors, d) - A) * 1 ≤ ((∑ d ∈ A.divisors, d) - A) * q ^ j :=
        Nat.mul_le_mul_left _ hX
      rw [Nat.sub_mul, Nat.sub_mul, mul_one] at k2
      have k3 : A * q ^ j ≤ (∑ d ∈ A.divisors, d) * q ^ j := Nat.mul_le_mul_right _ hAσ
      omega
    have hsN := sum_div_split (show 0 < A * q ^ (j + 1) by rw [hN]; exact Nat.mul_pos hq.pos hBpos)
    intro t ht3 htle
    rw [hσN] at htle hsN
    rw [hN] at htle hsN ⊢
    by_cases hh : 2 * t + q * (A * q ^ j) ≤
        (∑ d ∈ A.divisors, d) + q * ∑ d ∈ (A * q ^ j).divisors, d
    · exact half_core hA hP0 hq hqA (dvd_mul_right A _) hAleB hP ih h1 h2 hmono t ht3 hh
    · obtain ⟨U, hU, hUs⟩ := half_core hA hP0 hq hqA (dvd_mul_right A _) hAleB hP ih h1 h2 hmono
        ((∑ d ∈ A.divisors, d) + q * (∑ d ∈ (A * q ^ j).divisors, d) - q * (A * q ^ j) - t)
        (by omega) (by omega)
      refine ⟨(q * (A * q ^ j)).properDivisors \ U, sdiff_subset, ?_⟩
      have := sum_sdiff (f := fun d : ℕ => d) hU
      omega

/- ### Growing the base: the condition h2 comes from the ratio sigma(A)/A >= 1940/1000 -/

private lemma grow' {A q : ℕ} (hA : 3772575 ≤ A) (hP0 : 3772575 ∣ A) (hP : PP A)
    (hr : 1940 * A ≤ 1000 * ∑ d ∈ A.divisors, d)
    (hq : q.Prime) (hqA : ¬ q ∣ A) (hlo : 45 ≤ q)
    (h1 : 2 * q + 45 + A ≤ ∑ d ∈ A.divisors, d) (e : ℕ) :
    PP (A * q ^ e) ∧ 1940 * (A * q ^ e) ≤ 1000 * ∑ d ∈ (A * q ^ e).divisors, d := by
  have h2 : (∑ d ∈ A.divisors, d) + 46 * q + q * A ≤ q * ∑ d ∈ A.divisors, d := by
    have k1 : q * (1940 * A) ≤ q * (1000 * ∑ d ∈ A.divisors, d) := Nat.mul_le_mul_left q hr
    have k2 : 45 * (∑ d ∈ A.divisors, d) ≤ q * ∑ d ∈ A.divisors, d := Nat.mul_le_mul_right _ hlo
    have k3 : q * 3772575 ≤ q * A := Nat.mul_le_mul_left q hA
    have e1 : q * (1940 * A) = 1940 * (q * A) := by ring
    have e2 : q * (1000 * ∑ d ∈ A.divisors, d) = 1000 * (q * ∑ d ∈ A.divisors, d) := by ring
    rw [e1, e2] at k1
    omega
  refine ⟨step hA hP0 hq hqA hP h1 h2 e, ?_⟩
  rw [sig_mul_pow hq hqA e]
  calc 1940 * (A * q ^ e) = (1940 * A) * q ^ e := by ring
    _ ≤ (1000 * ∑ d ∈ A.divisors, d) * q ^ e := Nat.mul_le_mul_right _ hr
    _ ≤ (1000 * ∑ d ∈ A.divisors, d) * sigmaPE q e := Nat.mul_le_mul_left _ (sigmaPE_ge_pow q e)
    _ = 1000 * ((∑ d ∈ A.divisors, d) * sigmaPE q e) := by ring

private lemma grow {A q : ℕ} (hA : 3772575 ≤ A) (hP0 : 3772575 ∣ A) (hP : PP A)
    (hr : 1940 * A ≤ 1000 * ∑ d ∈ A.divisors, d)
    (hq : q.Prime) (hqA : ¬ q ∣ A) (hlo : 45 ≤ q) (hs : 3 * q + 48 ≤ A) (e : ℕ) :
    PP (A * q ^ e) ∧ 1940 * (A * q ^ e) ≤ 1000 * ∑ d ∈ (A * q ^ e).divisors, d :=
  grow' hA hP0 hP hr hq hqA hlo (by omega) e

private lemma size_ok {A q k M : ℕ} (QB : ℕ) (h : A * q ^ k < 10 ^ 21) (hM : M ≤ A)
    (hc : 3 * QB + 48 ≤ M + 3) (hbig : 10 ^ 21 ≤ M * QB ^ k) : 3 * q + 48 ≤ A := by
  by_contra hc'
  have hq : QB ≤ q := by omega
  have := Nat.mul_le_mul hM (Nat.pow_le_pow_left hq k)
  omega

private lemma carry {A q g e : ℕ} (hq : q.Prime) (hqA : ¬ q ∣ A) (h1 : g ∣ ∑ d ∈ A.divisors, d)
    (h2 : g ∣ 2 * A) : g ∣ ∑ d ∈ (A * q ^ e).divisors, d ∧ g ∣ 2 * (A * q ^ e) :=
  ⟨by rw [sig_mul_pow hq hqA e]; exact Dvd.dvd.mul_right h1 _,
   by rw [← mul_assoc]; exact Dvd.dvd.mul_right h2 _⟩

/- ### The last prime: g divides sigma(n) - 2n and 2b - sigma(b) for b = n/r -/

private lemma finish {A r e g : ℕ} (hA : 3772575 ≤ A) (hP0 : 3772575 ∣ A) (hP : PP A)
    (hr0 : 1940 * A ≤ 1000 * ∑ d ∈ A.divisors, d)
    (hr : r.Prime) (hrA : ¬ r ∣ A) (hlo : 53 ≤ r) (he : 0 < e)
    (hg1 : g ∣ ∑ d ∈ A.divisors, d) (hg2 : g ∣ 2 * A) (hgm : 6 ≤ g) (hho : holesOK g = true)
    (hab : (A * r ^ e).Abundant)
    (hdef : ∀ d ∈ (A * r ^ e).properDivisors, d.Deficient) :
    (A * r ^ e).Pseudoperfect := by
  obtain ⟨k, rfl⟩ : ∃ k, e = k + 1 := ⟨e - 1, by omega⟩
  have hr2 := hr.two_le
  have hX : 1 ≤ r ^ k := one_le_pow _ _ hr.pos
  have hApos : 0 < A := by omega
  have hBpos : 0 < A * r ^ k := Nat.mul_pos hApos (by omega)
  have hN : A * r ^ (k + 1) = r * (A * r ^ k) := by rw [pow_succ]; ring
  have hNpos : 0 < A * r ^ (k + 1) := by rw [hN]; exact Nat.mul_pos hr.pos hBpos
  have hBmem : A * r ^ k ∈ (A * r ^ (k + 1)).properDivisors := by
    rw [mem_properDivisors, hN]
    refine ⟨dvd_mul_left _ _, ?_⟩
    have := Nat.mul_le_mul_right (A * r ^ k) hr2
    omega
  have hBdef := hdef _ hBmem
  unfold Deficient at hBdef
  unfold Nat.Abundant at hab
  have hsB := sum_div_split hBpos
  have hsN := sum_div_split hNpos
  have hσB := sig_mul_pow hr hrA k
  have hσN : ∑ d ∈ (A * r ^ (k + 1)).divisors, d =
      (∑ d ∈ A.divisors, d) + r * ∑ d ∈ (A * r ^ k).divisors, d := by
    rw [sig_mul_pow hr hrA (k + 1), sigmaPE_succ_eq, hσB]; ring
  have gB := carry (e := k) hr hrA hg1 hg2
  have gN := carry (e := k + 1) hr hrA hg1 hg2
  have gD : g ∣ 2 * (A * r ^ k) - ∑ d ∈ (A * r ^ k).divisors, d := Nat.dvd_sub gB.2 gB.1
  have hDg : g ≤ 2 * (A * r ^ k) - ∑ d ∈ (A * r ^ k).divisors, d := le_of_dvd (by omega) gD
  have gG : g ∣ (∑ d ∈ (A * r ^ (k + 1)).divisors, d) - 2 * (A * r ^ (k + 1)) := Nat.dvd_sub gN.1 gN.2
  have hGg : g ≤ (∑ d ∈ (A * r ^ (k + 1)).divisors, d) - 2 * (A * r ^ (k + 1)) :=
    le_of_dvd (by omega) gG
  have k1 : r * g ≤ r * (2 * (A * r ^ k) - ∑ d ∈ (A * r ^ k).divisors, d) := Nat.mul_le_mul_left r hDg
  have k2 : r * (2 * (A * r ^ k) - ∑ d ∈ (A * r ^ k).divisors, d) + r * ∑ d ∈ (A * r ^ k).divisors, d =
      r * (2 * (A * r ^ k)) := by
    rw [← Nat.mul_add]; congr 1; omega
  have k3 : r * 6 ≤ r * g := Nat.mul_le_mul_left r hgm
  have k4 : r * (2 * (A * r ^ k)) = 2 * (r * (A * r ^ k)) := by ring
  have h1 : 2 * r + 45 + A ≤ ∑ d ∈ A.divisors, d := by omega
  obtain ⟨hPN, -⟩ := grow' hA hP0 hP hr0 hr hrA (by omega) h1 (k + 1)
  have hP0N : 3772575 ∣ A * r ^ (k + 1) := Dvd.dvd.mul_right hP0 _
  have hP0le : 3772575 ≤ A * r ^ (k + 1) := by rw [hN]; nlinarith
  have K1 : 2 * (A * r ^ (k + 1)) < ∑ d ∈ (A * r ^ (k + 1)).divisors, d := by omega
  by_cases hbig : 23 ≤ (∑ d ∈ (A * r ^ (k + 1)).divisors, d) - 2 * (A * r ^ (k + 1))
  · obtain ⟨U, hU, hUs⟩ := hPN _ hbig (by omega)
    exact pseudoperfect_of_complement hNpos K1 hU hUs
  · obtain ⟨U, hU, hUs⟩ := small_rep hP0N hP0le (by omega) (holes_bad hho gG)
    exact pseudoperfect_of_complement hNpos K1 hU hUs

/- ### Base boxes: subset sums of the proper divisors by intervals -/

private def descB : List ℕ → Bool
  | x :: y :: ys => blt y x && descB (y :: ys)
  | _ => true

private lemma descB_lt : ∀ {x : ℕ} {l : List ℕ}, descB (x :: l) = true → ∀ z ∈ l, z < x
  | _, [], _, z, hz => by simp at hz
  | x, y :: ys, h, z, hz => by
    simp only [descB, and_eq_true, Nat.blt_eq] at h
    rcases List.mem_cons.1 hz with rfl | hz
    · exact h.1
    · exact lt_trans (descB_lt h.2 z hz) h.1

private lemma nodup_of_descB : ∀ {l : List ℕ}, descB l = true → l.Nodup
  | [], _ => nodup_nil
  | x :: l, h => by
    refine nodup_cons.2 ⟨fun hx => lt_irrefl x (descB_lt h x hx), ?_⟩
    cases l with
    | nil => exact nodup_nil
    | cons y ys =>
      simp only [descB, and_eq_true] at h
      exact nodup_of_descB h.2

private def mergeD : List ℕ → List ℕ → List ℕ
  | [], ys => ys
  | x :: xs, ys => ys.takeWhile (fun y => blt x y) ++ x :: mergeD xs (ys.dropWhile (fun y => blt x y))

private def ppowD (p : ℕ) (L : List ℕ) : ℕ → List ℕ
  | 0 => L
  | a + 1 => mergeD (L.map (fun d => d * p ^ (a + 1))) (ppowD p L a)

private def divsS (fs : List (ℕ × ℕ)) : List ℕ := fs.foldr (fun pe acc => ppowD pe.1 acc pe.2) [1]

private def baseOK (P S : ℕ) (fs : List (ℕ × ℕ)) : Bool :=
  descB (divsS fs) &&
  ((divsS fs).filter (fun d => decide (d < P))).all (fun d => decide (P % d = 0)) &&
  (decide (S < P + 46) ||
    containedB [(23, S - P - 23)] (subsetSumIvs ((divsS fs).filter (fun d => decide (d < P))))) &&
  decide (1940 * P ≤ 1000 * S)

private lemma pp_of_baseOK {P S : ℕ} {fs : List (ℕ × ℕ)} (hS : ∑ d ∈ P.divisors, d = S)
    (hok : baseOK P S fs = true) : PP P ∧ 1940 * P ≤ 1000 * ∑ d ∈ P.divisors, d := by
  unfold baseOK at hok
  simp only [and_eq_true, or_eq_true] at hok
  obtain ⟨⟨⟨hnd, hdv⟩, hc⟩, hr⟩ := hok
  refine ⟨?_, by rw [hS]; exact of_decide_eq_true hr⟩
  have hv : ValidIvs P.properDivisors
      (subsetSumIvs ((divsS fs).filter (fun d => decide (d < P)))) := by
    refine validIvs_sub ?_ (validIvs_subsetSumIvs _ ((nodup_of_descB hnd).filter _))
    intro d hd
    rw [mem_toFinset] at hd
    have h4 := of_decide_eq_true (all_eq_true.1 hdv d hd)
    have h5 := of_decide_eq_true (List.mem_filter.1 hd).2
    exact mem_properDivisors.2 ⟨Nat.dvd_of_mod_eq_zero h4, h5⟩
  intro t ht htle
  rw [hS] at htle
  rcases hc with hc | hc
  · have := of_decide_eq_true hc
    omega
  · exact validIvs_contained hv hc _ (List.mem_singleton_self _) t ht (by simp only; omega)

private lemma nd_contra {N d : ℕ} (hdef : ∀ x ∈ N.properDivisors, x.Deficient) (hd : d ∣ N)
    (hlt : d < N) (h : 2 * d ≤ ∑ x ∈ d.divisors, x) : False := by
  have hdp : 0 < d := Nat.pos_of_dvd_of_pos hd (by omega)
  have h1 := hdef d (mem_properDivisors.2 ⟨hd, hlt⟩)
  unfold Deficient at h1
  have := sum_div_split hdp
  omega

private def smallDiv (q : ℕ) : Bool := [3, 5, 7, 11, 13, 17, 19, 23].any (fun d => decide (2 ≤ d) && decide (d < q) && q % d == 0)

private lemma smallDiv_false {q : ℕ} (hq : q.Prime) : smallDiv q = false := by
  unfold smallDiv
  rw [List.any_eq_false]
  intro d _ hc
  simp only [and_eq_true, decide_eq_true_eq, beq_iff_eq] at hc
  obtain ⟨⟨hd2, hdq'⟩, hm⟩ := hc
  have hdq : d ∣ q := Nat.dvd_of_mod_eq_zero hm
  rcases hq.eq_one_or_self_of_dvd d hdq with h1 | h1 <;> omega

private lemma ndvd_mul2 {q a b : ℕ} (hq : q.Prime) (h1 : ¬ q ∣ a) (h2 : ¬ q ∣ b) : ¬ q ∣ a * b :=
  fun h => ((Nat.Prime.dvd_mul hq).1 h).elim h1 h2

private lemma ndvd_pow {q p e : ℕ} (hq : q.Prime) (hp : p.Prime) (hne : q ≠ p) : ¬ q ∣ p ^ e :=
  fun h => hne ((Nat.prime_dvd_prime_iff_eq hq hp).1 (hq.dvd_of_dvd_pow h))

/- ### s199: small-gcd cases by a tree over the middle primes and a direct check on the last prime -/

private def sv (q : ℕ) : Bool :=
  [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47].any (fun d => decide (d < q) && q % d == 0)

private lemma sv_false {q : ℕ} (hq : q.Prime) : sv q = false := by
  unfold sv
  rw [List.any_eq_false]
  intro d hd hc
  have h2 : 2 ≤ d := by simp only [List.mem_cons, List.not_mem_nil, or_false] at hd; omega
  simp only [and_eq_true, decide_eq_true_eq, beq_iff_eq] at hc
  obtain ⟨hdq', hm⟩ := hc
  have hdq : d ∣ q := Nat.dvd_of_mod_eq_zero hm
  rcases hq.eq_one_or_self_of_dvd d hdq with h1 | h1 <;> omega

private def gtest (num den : ℕ) : Bool :=
  decide (2 * den ≤ num) || (decide (6 ≤ Nat.gcd num (2 * den)) && holesOK (Nat.gcd num (2 * den)))

private def floop (S A r cap : ℕ) : ℕ → ℕ → ℕ → Bool
  | 0, _, _ => false
  | n + 1, pw, s => decide (cap < pw) || (!bad (S * s - 2 * (A * pw)) && floop S A r cap n (pw * r) (1 + r * s))

private def leafD (lo cap S A d : ℕ) : Bool :=
  decide (2 * A ≤ S) || decide (cap < lo) || decide ((2 * A - 1) / d < lo) ||
  (decide (2 * min cap ((2 * A - 1) / d) + 45 + A ≤ S) &&
    holes.all (fun h => decide (S ≤ h) || (S - h) % d != 0 || decide ((S - h) / d < lo) ||
      decide (cap < (S - h) / d)) &&
    (S % d == 0 || decide (S / d + 1 < lo) ||
      floop S A (S / d + 1) cap 100 ((S / d + 1) ^ 2) (1 + (S / d + 1) * (S / d + 1 + 1))))

private def leafOK (lo cap S A : ℕ) : Bool := leafD lo cap S A (2 * A - S)

private def eloop (rec : ℕ → ℕ → ℕ → ℕ → Bool) (j q cap num den : ℕ) : ℕ → ℕ → ℕ → Bool
  | 0, _, _ => false
  | n + 1, pw, s => decide (cap < pw * q ^ j) ||
      ((gtest (num * s) (den * pw) || rec (q + 2) (cap / pw) (num * s) (den * pw)) &&
        eloop rec j q cap num den n (pw * q) (1 + q * s))

private def qloop (rec : ℕ → ℕ → ℕ → ℕ → Bool) (j : ℕ) : ℕ → ℕ → ℕ → ℕ → ℕ → Bool
  | 0, _, _, _, _ => false
  | n + 1, q, cap, num, den => decide (cap < q ^ (j + 1)) ||
      ((sv q || eloop rec j q cap num den 100 q (q + 1)) && qloop rec j n (q + 2) cap num den)

private def gBB : ℕ → ℕ → ℕ → ℕ → ℕ → Bool
  | 0, lo, cap, num, den => leafOK lo cap num den
  | k + 1, lo, cap, num, den => qloop (gBB k) (k + 1) 100000 lo cap num den

private def segQ (rec : ℕ → ℕ → ℕ → ℕ → Bool) (j cap num den : ℕ) : ℕ → ℕ → Bool
  | 0, _ => true
  | n + 1, q => (sv q || eloop rec j q cap num den 100 q (q + 1)) && segQ rec j cap num den n (q + 2)

private lemma qloop_seg (rec : ℕ → ℕ → ℕ → ℕ → Bool) (j cap num den : ℕ) :
    ∀ n m q, segQ rec j cap num den n q = true →
      qloop rec j m (q + 2 * n) cap num den = true → qloop rec j (m + n) q cap num den = true
  | 0, m, q, _, h => by simpa using h
  | n + 1, m, q, hs, h => by
    simp only [segQ, and_eq_true] at hs
    have h' := qloop_seg rec j cap num den n m (q + 2) hs.2
      (by rwa [show q + 2 + 2 * n = q + 2 * (n + 1) by ring])
    rw [show m + (n + 1) = (m + n) + 1 by ring, qloop, h', hs.1]
    simp

private lemma seg_one1 {rec : ℕ → ℕ → ℕ → ℕ → Bool} {j cap num den q : ℕ}
    (h : eloop rec j q cap num den 100 q (q + 1) = true) : segQ rec j cap num den 1 q = true := by
  simp [segQ, h]

private lemma eloop_cons {rec : ℕ → ℕ → ℕ → ℕ → Bool} {j q cap num den n pw s : ℕ}
    (h1 : (gtest (num * s) (den * pw) || rec (q + 2) (cap / pw) (num * s) (den * pw)) = true)
    (h2 : eloop rec j q cap num den n (pw * q) (1 + q * s) = true) :
    eloop rec j q cap num den (n + 1) pw s = true := by
  rw [eloop, h1, h2]
  simp

private lemma rec_ok {a b : Bool} (h : b = true) : (a || b) = true := by simp [h]

private lemma gBB_succ {k lo cap num den : ℕ} (h : qloop (gBB k) (k + 1) 100000 lo cap num den = true) :
    gBB (k + 1) lo cap num den = true := by
  rw [gBB]; exact h

private def tailC : ℕ → ℕ → ℕ → ℕ → Prop
  | 0, lo, A, N => ∃ r f, N = A * r ^ f ∧ r.Prime ∧ lo ≤ r ∧ ¬ r ∣ A ∧ 0 < f ∧
      PP A ∧ 1940 * A ≤ 1000 * ∑ d ∈ A.divisors, d
  | k + 1, lo, A, N => ∃ q e, q.Prime ∧ lo ≤ q ∧ ¬ q ∣ A ∧ 0 < e ∧ tailC k (q + 2) (A * q ^ e) N

private lemma tail_low : ∀ (k lo A N : ℕ), tailC k lo A N → ∃ M, N = A * M ∧ lo ^ (k + 1) ≤ M
  | 0, lo, A, N, h => by
    obtain ⟨r, f, rfl, -, hlo, -, hf, -⟩ := h
    refine ⟨r ^ f, rfl, ?_⟩
    calc lo ^ (0 + 1) = lo := by ring
      _ ≤ r := hlo
      _ ≤ r ^ f := Nat.le_self_pow hf.ne' r
  | k + 1, lo, A, N, h => by
    obtain ⟨q, e, -, hlo, -, he, ht⟩ := h
    obtain ⟨M, rfl, hM⟩ := tail_low k (q + 2) (A * q ^ e) N ht
    refine ⟨q ^ e * M, by ring, ?_⟩
    have k1 : lo ^ (k + 1) ≤ (q + 2) ^ (k + 1) := Nat.pow_le_pow_left (by omega) _
    have k2 : lo ≤ q ^ e := hlo.trans (Nat.le_self_pow he.ne' q)
    calc lo ^ (k + 1 + 1) = lo * lo ^ (k + 1) := by ring
      _ ≤ q ^ e * M := Nat.mul_le_mul k2 (k1.trans hM)

private lemma gcd_tail : ∀ (k lo A N g : ℕ), tailC k lo A N → 3772575 ≤ A → 3772575 ∣ A → 53 ≤ lo + 2 * k →
    g ∣ ∑ d ∈ A.divisors, d → g ∣ 2 * A → 6 ≤ g → holesOK g = true →
    N.Abundant → (∀ d ∈ N.properDivisors, d.Deficient) → N.Pseudoperfect
  | 0, lo, A, N, g, h, hA, hP0, hlo, hg1, hg2, hgm, hho, hab, hdef => by
    obtain ⟨r, f, rfl, hr, hrlo, hrA, hf, hPP, hr0⟩ := h
    exact finish hA hP0 hPP hr0 hr hrA (by omega) hf hg1 hg2 hgm hho hab hdef
  | k + 1, lo, A, N, g, h, hA, hP0, hlo, hg1, hg2, hgm, hho, hab, hdef => by
    obtain ⟨q, e, hq, hqlo, hqA, he, ht⟩ := h
    have c := carry (e := e) hq hqA hg1 hg2
    have hX : 1 ≤ q ^ e := one_le_pow _ _ hq.pos
    exact gcd_tail k (q + 2) (A * q ^ e) N g ht (le_trans hA (Nat.le_mul_of_pos_right A hX))
      (Dvd.dvd.mul_right hP0 _) (by omega) c.1 c.2 hgm hho hab hdef

private lemma geo_sig (s f : ℕ) : s * sigmaPE (s + 1) f + 1 = (s + 1) * (s + 1) ^ f := by
  induction f with
  | zero => simp [sigmaPE]
  | succ f ih => rw [sigmaPE_succ_eq, pow_succ', ← ih]; ring

private lemma abund_key {A S r f : ℕ} (hr : 2 ≤ r) (hS : S < 2 * A)
    (K1 : 2 * (A * r ^ f) < S * sigmaPE r f) : r * (2 * A - S) < 2 * A := by
  obtain ⟨s, rfl⟩ : ∃ s, r = s + 1 := ⟨r - 1, by omega⟩
  have hg := geo_sig s f
  have hs : 0 < s := by omega
  have k1 : s * (2 * (A * (s + 1) ^ f)) < s * (S * sigmaPE (s + 1) f) := Nat.mul_lt_mul_of_pos_left K1 hs
  have k2 : s * (S * sigmaPE (s + 1) f) ≤ S * ((s + 1) * (s + 1) ^ f) := by
    rw [show s * (S * sigmaPE (s + 1) f) = S * (s * sigmaPE (s + 1) f) by ring]
    exact Nat.mul_le_mul_left S (by omega)
  have k3 : (2 * A * s) * (s + 1) ^ f < (S * (s + 1)) * (s + 1) ^ f := by
    calc (2 * A * s) * (s + 1) ^ f = s * (2 * (A * (s + 1) ^ f)) := by ring
      _ < s * (S * sigmaPE (s + 1) f) := k1
      _ ≤ S * ((s + 1) * (s + 1) ^ f) := k2
      _ = (S * (s + 1)) * (s + 1) ^ f := by ring
  have hkey := Nat.lt_of_mul_lt_mul_right k3
  have e1 : (s + 1) * (2 * A - S) + (s + 1) * S = 2 * A * s + 2 * A := by
    rw [← Nat.mul_add, Nat.sub_add_cancel hS.le]; ring
  have e2 : S * (s + 1) = (s + 1) * S := by ring
  omega

private lemma floop_ok {S A r cap : ℕ} (hr : 1 ≤ r) : ∀ (n f F : ℕ),
    floop S A r cap n (r ^ f) (sigmaPE r f) = true → f ≤ F → r ^ F ≤ cap →
    bad (S * sigmaPE r F - 2 * (A * r ^ F)) = false
  | 0, f, F, h, _, _ => by simp [floop] at h
  | n + 1, f, F, h, hfF, hF => by
    simp only [floop, or_eq_true, and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at h
    rcases h with h | ⟨h1, h2⟩
    · exfalso
      have := Nat.pow_le_pow_right hr hfF
      omega
    · rcases Nat.eq_or_lt_of_le hfF with rfl | hlt
      · exact h1
      · rw [← pow_succ, ← sigmaPE_succ_eq] at h2
        exact floop_ok hr n (f + 1) F h2 hlt hF

private lemma leaf_bad {lo cap S A r f : ℕ} (hr2 : 2 ≤ r) (hlo : lo ≤ r) (hf : 0 < f) (hcap : r ^ f ≤ cap)
    (hS : S < 2 * A) (K1 : 2 * (A * r ^ f) < S * sigmaPE r f) (K2 : 2 ≤ f → S * (r + 1) < 2 * (A * r))
    (hok : leafOK lo cap S A = true) :
    2 * r + 45 + A ≤ S ∧ bad (S * sigmaPE r f - 2 * (A * r ^ f)) = false := by
  have hkey := abund_key hr2 hS K1
  have hrf : r ≤ r ^ f := Nat.le_self_pow hf.ne' r
  unfold leafOK at hok
  generalize hdd : 2 * A - S = d at hok hkey
  have hd0 : 0 < d := by omega
  have hrd : r ≤ (2 * A - 1) / d := (Nat.le_div_iff_mul_le hd0).2 (by omega)
  unfold leafD at hok
  simp only [or_eq_true, and_eq_true, decide_eq_true_eq, beq_iff_eq] at hok
  rcases hok with ((ha | hb) | hc) | ⟨⟨hD, hE⟩, hF⟩
  · omega
  · omega
  · omega
  have hmin : r ≤ min cap ((2 * A - 1) / d) := le_min (by omega) hrd
  have hJ := Nat.mul_le_mul_left 2 hmin
  refine ⟨by omega, ?_⟩
  have e3 : 2 * (A * r) = r * d + r * S := by
    rw [← Nat.mul_add, show d + S = 2 * A by omega]; ring
  have e4 : S * (r + 1) = r * S + S := by ring
  have hrd0 : 0 < r * d := Nat.mul_pos (by omega) hd0
  rcases Nat.lt_or_ge f 2 with hf1 | hf2
  · obtain rfl : f = 1 := by omega
    rw [pow_one, sigmaPE_one] at K1 ⊢
    rw [pow_one] at hcap
    generalize hg : S * (r + 1) - 2 * (A * r) = gap
    have hgS : gap + r * d = S := by omega
    cases hb : bad gap
    · rfl
    · exfalso
      have hm : gap ∈ holes := List.contains_iff_mem.1 hb
      have h2 := all_eq_true.1 hE gap hm
      rw [show S - gap = r * d by omega, Nat.mul_mod_left, Nat.mul_div_cancel r hd0] at h2
      simp only [or_eq_true, decide_eq_true_eq, bne_iff_ne, ne_eq, not_true_eq_false, or_false] at h2
      rcases h2 with (h | h) | h <;> omega
  · have k2 := K2 hf2
    have hSr : S < r * d := by omega
    have hm := Nat.mod_add_div S d
    have hml := mod_lt S hd0
    have hlt1 : S / d < r := (Nat.div_lt_iff_lt_mul hd0).2 hSr
    have hreq : S / d + 1 = r := by
      by_contra hne
      have c1 : S / d + 2 ≤ r := by omega
      have c2 := Nat.mul_le_mul_right d c1
      have c3 : (S / d + 2) * d = d * (S / d) + 2 * d := by ring
      omega
    rcases hF with (hF | hF) | hF
    · have c1 : d * (S / d) < d * r := by rw [Nat.mul_comm d r]; omega
      have c2 : d * r < d * (S / d + 1) := by rw [Nat.mul_comm d r, Nat.mul_add, Nat.mul_one]; omega
      have := Nat.lt_of_mul_lt_mul_left c1
      have := Nat.lt_of_mul_lt_mul_left c2
      omega
    · omega
    · rw [hreq] at hF
      have hs2 : 1 + r * (r + 1) = sigmaPE r 2 := by rw [sigmaPE_succ_eq, sigmaPE_one]
      rw [hs2] at hF
      exact floop_ok (by omega) 100 2 f hF hf2 hcap

private lemma leaf_sound {lo cap A r f : ℕ} (hA : 3772575 ≤ A) (hP0 : 3772575 ∣ A) (hP : PP A)
    (hr0 : 1940 * A ≤ 1000 * ∑ d ∈ A.divisors, d) (hr : r.Prime) (hrA : ¬ r ∣ A)
    (hQ : 45 ≤ lo) (hlo : lo ≤ r) (hf : 0 < f) (hcap : r ^ f ≤ cap)
    (hok : leafOK lo cap (∑ d ∈ A.divisors, d) A = true)
    (hab : (A * r ^ f).Abundant) (hdef : ∀ d ∈ (A * r ^ f).properDivisors, d.Deficient) :
    (A * r ^ f).Pseudoperfect := by
  have hr2 := hr.two_le
  have hApos : 0 < A := by omega
  have hrf : r ≤ r ^ f := Nat.le_self_pow hf.ne' r
  have hNpos : 0 < A * r ^ f := Nat.mul_pos hApos (by omega)
  have hAmem : A ∈ (A * r ^ f).properDivisors := by
    rw [mem_properDivisors]
    refine ⟨dvd_mul_right _ _, ?_⟩
    have := Nat.mul_le_mul_left A (show 2 ≤ r ^ f by omega)
    omega
  have hAdef := hdef _ hAmem
  unfold Deficient at hAdef
  have hsA := sum_div_split hApos
  have hσN := sig_mul_pow hr hrA f
  unfold Nat.Abundant at hab
  have hsN := sum_div_split hNpos
  have K1 : 2 * (A * r ^ f) < ∑ d ∈ (A * r ^ f).divisors, d := by omega
  have K2 : 2 ≤ f → (∑ d ∈ A.divisors, d) * (r + 1) < 2 * (A * r) := by
    intro hf2
    have hBpos : 0 < A * r := Nat.mul_pos hApos (by omega)
    have hBmem : A * r ∈ (A * r ^ f).properDivisors := by
      rw [mem_properDivisors]
      have k1 : r ^ 2 ≤ r ^ f := Nat.pow_le_pow_right (by omega) hf2
      have k2 : r * 2 ≤ r ^ 2 := by rw [pow_two]; exact Nat.mul_le_mul_left r hr2
      refine ⟨Nat.mul_dvd_mul_left A (dvd_pow_self r (by omega)), ?_⟩
      have := Nat.mul_le_mul_left A (show r * 2 ≤ r ^ f by omega)
      rw [show A * (r * 2) = A * r * 2 by ring] at this
      omega
    have hBdef := hdef _ hBmem
    unfold Deficient at hBdef
    have hsB := sum_div_split hBpos
    have hσB := sig_mul_pow hr hrA 1
    rw [pow_one, sigmaPE_one] at hσB
    omega
  rw [hσN] at K1
  obtain ⟨h1, hbad⟩ := leaf_bad hr2 hlo hf hcap (by omega) K1 K2 hok
  obtain ⟨hPN, -⟩ := grow' hA hP0 hP hr0 hr hrA (by omega) h1 f
  have hP0N : 3772575 ∣ A * r ^ f := Dvd.dvd.mul_right hP0 _
  have hP0le : 3772575 ≤ A * r ^ f := le_trans hA (Nat.le_mul_of_pos_right A (by omega))
  have K1' : 2 * (A * r ^ f) < ∑ d ∈ (A * r ^ f).divisors, d := by rw [hσN]; exact K1
  by_cases hbig : 23 ≤ (∑ d ∈ (A * r ^ f).divisors, d) - 2 * (A * r ^ f)
  · obtain ⟨U, hU, hUs⟩ := hPN _ hbig (by omega)
    exact pseudoperfect_of_complement hNpos K1' hU hUs
  · rw [← hσN] at hbad
    obtain ⟨U, hU, hUs⟩ := small_rep hP0N hP0le (by omega) hbad
    exact pseudoperfect_of_complement hNpos K1' hU hUs

private lemma gBB_sound : ∀ (k lo cap A N : ℕ), gBB k lo cap (∑ d ∈ A.divisors, d) A = true →
    tailC k lo A N → N / A ≤ cap → 3772575 ≤ A → 3772575 ∣ A → 45 ≤ lo → 53 ≤ lo + 2 * k →
    lo % 2 = 1 → N.Abundant → (∀ d ∈ N.properDivisors, d.Deficient) → N.Pseudoperfect := by
  intro k
  induction k with
  | zero =>
    intro lo cap A N h ht hcap hA hP0 hQ hR hodd hab hdef
    obtain ⟨r, f, rfl, hr, hlo, hrA, hf, hPP, hr0⟩ := ht
    have hApos : 0 < A := by omega
    rw [Nat.mul_div_cancel_left _ hApos] at hcap
    rw [gBB] at h
    exact leaf_sound hA hP0 hPP hr0 hr hrA hQ hlo hf hcap h hab hdef
  | succ k ih =>
    intro lo cap A N h ht hcap hA hP0 hQ hR hodd hab hdef
    have hApos : 0 < A := by omega
    obtain ⟨q, e, hq, hqlo, hqA, he, ht'⟩ := ht
    obtain ⟨M, hNM, hM⟩ := tail_low k (q + 2) (A * q ^ e) N ht'
    have hpos : 0 < q ^ e := pow_pos hq.pos e
    have hNdiv : N / A = q ^ e * M := by rw [hNM, mul_assoc, Nat.mul_div_cancel_left _ hApos]
    rw [hNdiv] at hcap
    have hqk : q ^ (k + 1) ≤ M := le_trans (Nat.pow_le_pow_left (by omega) _) hM
    have hM2 : 2 ≤ M := le_trans (by omega) (le_trans (Nat.le_self_pow (Nat.succ_ne_zero k) (q + 2)) hM)
    have hσq := sig_mul_pow hq hqA e
    have hdvN : A * q ^ e ∣ N := ⟨M, hNM⟩
    have hltN : A * q ^ e < N := by
      have := Nat.mul_le_mul_left (A * q ^ e) hM2
      have := Nat.mul_pos hApos hpos
      rw [hNM]; omega
    have hqodd : q % 2 = 1 := by
      by_contra hc
      have h2 : 2 ∣ q := by omega
      rcases hq.eq_one_or_self_of_dvd 2 h2 with h | h <;> omega
    have hAq : 3772575 ≤ A * q ^ e := le_trans hA (Nat.le_mul_of_pos_right A hpos)
    have final_e : gtest ((∑ d ∈ A.divisors, d) * sigmaPE q e) (A * q ^ e) = true ∨
        gBB k (q + 2) (cap / q ^ e) ((∑ d ∈ A.divisors, d) * sigmaPE q e) (A * q ^ e) = true →
        N.Pseudoperfect := by
      intro hh
      rw [← hσq] at hh
      rcases hh with hg | hg
      · unfold gtest at hg
        simp only [or_eq_true, and_eq_true, decide_eq_true_eq] at hg
        rcases hg with hg | ⟨hgm, hho⟩
        · exact (nd_contra hdef hdvN hltN hg).elim
        · exact gcd_tail k (q + 2) (A * q ^ e) N _ ht' hAq (Dvd.dvd.mul_right hP0 _) (by omega)
            (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_right _ _) hgm hho hab hdef
      · refine ih (q + 2) (cap / q ^ e) (A * q ^ e) N hg ht' ?_ hAq (Dvd.dvd.mul_right hP0 _)
          (by omega) (by omega) (by omega) hab hdef
        rw [hNM, Nat.mul_div_cancel_left _ (Nat.mul_pos hApos hpos), Nat.le_div_iff_mul_le hpos,
          Nat.mul_comm]
        exact hcap
    have keyE : ∀ (n e' pw s : ℕ), pw = q ^ e' → s = sigmaPE q e' → 0 < e' → e' ≤ e →
        eloop (gBB k) (k + 1) q cap (∑ d ∈ A.divisors, d) A n pw s = true → N.Pseudoperfect := by
      intro n
      induction n with
      | zero => intro e' pw s _ _ _ _ h; simp [eloop] at h
      | succ n ihn =>
        intro e' pw s hpw hs he0 hee h
        subst hpw hs
        simp only [eloop, or_eq_true, and_eq_true, decide_eq_true_eq] at h
        rcases h with h | ⟨h1, h2⟩
        · exfalso
          have c1 : q ^ e' ≤ q ^ e := Nat.pow_le_pow_right hq.pos hee
          have c2 := Nat.mul_le_mul c1 hqk
          omega
        · rcases Nat.eq_or_lt_of_le hee with heq | hlt
          · subst heq
            exact final_e h1
          · exact ihn (e' + 1) _ _ (pow_succ q e').symm (sigmaPE_succ_eq q e').symm (by omega) hlt h2
    have keyQ : ∀ (n q' : ℕ), q' % 2 = 1 → q' ≤ q →
        qloop (gBB k) (k + 1) n q' cap (∑ d ∈ A.divisors, d) A = true → N.Pseudoperfect := by
      intro n
      induction n with
      | zero => intro q' _ _ h; simp [qloop] at h
      | succ n ihn =>
        intro q' hq'o hq'q h
        simp only [qloop, or_eq_true, and_eq_true, decide_eq_true_eq] at h
        rcases h with h | ⟨h1, h2⟩
        · exfalso
          have c1 : q' ^ (k + 1 + 1) ≤ q ^ (k + 1 + 1) := Nat.pow_le_pow_left hq'q _
          have c2 : q ^ (k + 1 + 1) ≤ q ^ e * M := by
            rw [pow_succ']
            exact Nat.mul_le_mul (Nat.le_self_pow he.ne' q) hqk
          omega
        · rcases Nat.eq_or_lt_of_le hq'q with heq | hlt
          · subst heq
            rcases h1 with h1 | h1
            · rw [sv_false hq] at h1; exact absurd h1 (by decide)
            · exact keyE 100 1 _ _ (pow_one _).symm (sigmaPE_one _).symm one_pos he h1
          · exact ihn (q' + 2) (by omega) (by omega) h2
    rw [gBB] at h
    exact keyQ 100000 lo hodd hqlo h

/- The link: n = 3^8 * 5^e * 23^e times 5 further primes, the first at least 45. -/

private def PF (b1 b2 : ℕ) : ℕ := 3 ^ 8 * 5 ^ b1 * 23 ^ b2

private def SF (b1 b2 : ℕ) : ℕ := sigmaPE 3 8 * sigmaPE 5 b1 * sigmaPE 23 b2

private lemma sigPF (b1 b2 : ℕ) : ∑ d ∈ (PF b1 b2).divisors, d = SF b1 b2 := by
  unfold PF SF
  rw [sig_mul_pow (A := 3 ^ 8 * 5 ^ b1) (q := 23) (by norm_num) (ndvd_mul2 (by norm_num) (ndvd_pow (by norm_num) (by norm_num) (by norm_num)) (ndvd_pow (by norm_num) (by norm_num) (by norm_num))) b2,
    sig_mul_pow (A := 3 ^ 8) (q := 5) (by norm_num) (ndvd_pow (by norm_num) (by norm_num) (by norm_num)) b1,
    sum_divisors_prime_pow_eq_sigmaPE (by norm_num)]

private lemma ndvdPF {b1 b2 q : ℕ} (hq : q.Prime) (h : 23 < q) : ¬ q ∣ PF b1 b2 := by
  unfold PF
  exact (ndvd_mul2 hq (ndvd_mul2 hq (ndvd_pow hq (by norm_num) (by omega)) (ndvd_pow hq (by norm_num) (by omega))) (ndvd_pow hq (by norm_num) (by omega)))

private lemma P0_le {b1 b2 : ℕ} (hb1 : 2 ≤ b1) (hb2 : 1 ≤ b2) : 3772575 ≤ PF b1 b2 := by
  unfold PF
  calc (3772575 : ℕ) = 3 ^ 8 * 5 ^ 2 * 23 ^ 1 := by norm_num
    _ ≤ 3 ^ 8 * 5 ^ b1 * 23 ^ b2 := by gcongr <;> omega

private lemma P0_dvd {b1 b2 : ℕ} (hb1 : 2 ≤ b1) (hb2 : 1 ≤ b2) : 3772575 ∣ PF b1 b2 := by
  unfold PF
  rw [show (3772575 : ℕ) = 3 ^ 8 * 5 ^ 2 * 23 ^ 1 by norm_num]
  exact (mul_dvd_mul (mul_dvd_mul (dvd_refl _) (pow_dvd_pow 5 hb1)) (pow_dvd_pow 23 hb2))

private def RQ (q : ℕ) : ℕ := (q + 2) * (q + 4) * (q + 6) * (q + 8)

private lemma RQ_mono {a b : ℕ} (h : a ≤ b) : RQ a ≤ RQ b := by
  unfold RQ; gcongr

private def covB (_b1 _b2 q : ℕ) : Bool :=
  (q == 47) ||
  ((q == 61) ||
  ((decide (85 ≤ q))))

private def caseOK (b1 b2 q e : ℕ) : Bool :=
  !decide (PF b1 b2 * q ^ e * RQ q < 10 ^ 21) || covB b1 b2 q ||
  (decide (6 ≤ Nat.gcd (SF b1 b2 * sigmaPE q e) (2 * (PF b1 b2 * q ^ e))) &&
    holesOK (Nat.gcd (SF b1 b2 * sigmaPE q e) (2 * (PF b1 b2 * q ^ e)))) ||
  gBB 3 (q + 2) ((10 ^ 21 - 1) / (PF b1 b2 * q ^ e)) (SF b1 b2 * sigmaPE q e) (PF b1 b2 * q ^ e)

private def qsR (b1 b2 lo cnt : ℕ) : Bool :=
  (range' lo cnt 2).all (fun q => smallDiv q || (range' 1 4).all (fun e => caseOK b1 b2 q e))

private def qsOK (b1 b2 : ℕ) : Bool := qsR b1 b2 45 359

private def boxOK (b1 b2 : ℕ) : Bool :=
  !decide (PF b1 b2 * 280125405 < 10 ^ 21) || decide (2 * PF b1 b2 ≤ SF b1 b2) ||
    (baseOK (PF b1 b2) (SF b1 b2) [(3, 8), (5, b1), (23, b2)] && qsOK b1 b2)

private def baseB (b1 b2 : ℕ) : Bool := baseOK (PF b1 b2) (SF b1 b2) [(3, 8), (5, b1), (23, b2)]

private lemma box_of {b1 b2 : ℕ} (hb : baseB b1 b2 = true) (hq : qsOK b1 b2 = true) : boxOK b1 b2 = true := by
  simp only [baseB] at hb
  simp only [boxOK, hb, hq, Bool.and_self, Bool.or_true]

private lemma qs_split {b1 b2 : ℕ} (lo a c : ℕ) (h1 : qsR b1 b2 lo a = true) (h2 : qsR b1 b2 (lo + 2 * a) c = true) : qsR b1 b2 lo (a + c) = true := by
  unfold qsR at *
  rw [← List.range'_append, List.all_append, h1, h2, Bool.and_self]

private lemma caseOK_of {b1 b2 q e : ℕ} (h : gBB 3 (q + 2) ((10 ^ 21 - 1) / (PF b1 b2 * q ^ e)) (SF b1 b2 * sigmaPE q e) (PF b1 b2 * q ^ e) = true) : caseOK b1 b2 q e = true := by
  unfold caseOK
  simp only [h, Bool.or_true]

private def ckp1 (ν0 : _) (ν1 : _) (h : boxOK ν0 ν1 = true := by decide +kernel) :
    PLift (boxOK ν0 ν1 = true) := ⟨h⟩

private def X0 := ckp1 2 1
private def XB1 : PLift (baseB 2 2 = true) := ⟨by decide +kernel⟩
private def ckp2 (ν2 : _) (ν3 : _) (h : qsR 2 2 ν2 ν3 = true := by decide +kernel) :
    PLift (qsR 2 2 ν2 ν3 = true) := ⟨h⟩

private def QS2 := ckp2 45 11
private def ckp3 (ν0 : _) (ν1 : _) (ν2 : _) (ν3 : _) (ν4 : _) (ν5 : _) (ν6 : _) (h : qloop (gBB ν0) ν1 ν2 ν3 ν4 ν5 ν6 = true := by decide +kernel) :
    PLift (qloop (gBB ν0) ν1 ν2 ν3 ν4 ν5 ν6 = true) := ⟨h⟩

private def T3 := ckp3 1 2 99444 1211 1773322582 1124245208632 563913193275
private def ckp4 (ν0 : _) (ν1 : _) (ν2 : _) (ν3 : _) (ν4 : _) (ν5 : _) (ν6 : _) (h : segQ (gBB ν0) ν1 ν2 ν3 ν4 ν5 ν6 = true := by decide +kernel) :
    PLift (segQ (gBB ν0) ν1 ν2 ν3 ν4 ν5 ν6 = true) := ⟨h⟩

private def S4 := ckp4 1 2 1773322582 1124245208632 563913193275 47 1117
private def S5 := ckp4 1 2 1773322582 1124245208632 563913193275 90 937
private def S6 := ckp4 1 2 1773322582 1124245208632 563913193275 70 797
private def S7 := ckp4 1 2 1773322582 1124245208632 563913193275 53 691
private def S8 := ckp4 1 2 1773322582 1124245208632 563913193275 39 613
private def S9 := ckp4 1 2 1773322582 1124245208632 563913193275 21 571
private def S10 := ckp4 1 2 1773322582 1124245208632 563913193275 43 485
private def S11 := ckp4 1 2 1773322582 1124245208632 563913193275 44 397
private def S12 := ckp4 1 2 1773322582 1124245208632 563913193275 149 99
private lemma O13 : gBB 2 99 1773322582 1124245208632 563913193275 = true :=
  gBB_succ (k := 1) (qloop_seg (gBB 1) 2 1773322582 1124245208632 563913193275 149 99851 99 S12.down (qloop_seg (gBB 1) 2 1773322582 1124245208632 563913193275 44 99807 397 S11.down (qloop_seg (gBB 1) 2 1773322582 1124245208632 563913193275 43 99764 485 S10.down (qloop_seg (gBB 1) 2 1773322582 1124245208632 563913193275 21 99743 571 S9.down (qloop_seg (gBB 1) 2 1773322582 1124245208632 563913193275 39 99704 613 S8.down (qloop_seg (gBB 1) 2 1773322582 1124245208632 563913193275 53 99651 691 S7.down (qloop_seg (gBB 1) 2 1773322582 1124245208632 563913193275 70 99581 797 S6.down (qloop_seg (gBB 1) 2 1773322582 1124245208632 563913193275 90 99491 937 S5.down (qloop_seg (gBB 1) 2 1773322582 1124245208632 563913193275 47 99444 1117 S4.down T3.down)))))))))

private def ckp5 (ν0 : _) (ν1 : _) (ν3 : _) (ν4 : _) (ν5 : _) (ν6 : _) (h : (gtest ν0 ν1 || gBB 2 ν3 ν4 ν5 ν6) = true := by decide +kernel) :
    PLift ((gtest ν0 ν1 || gBB 2 ν3 ν4 ν5 ν6) = true) := ⟨h⟩

private def H14 := ckp5 109063257127188 54699579747675 99 18281676 109063257127188 54699579747675
private def ckp6 (ν2 : _) (ν3 : _) (ν4 : _) (ν5 : _) (ν6 : _) (ν7 : _) (ν8 : _) (h : eloop (gBB 2) 3 ν2 ν3 ν4 ν5 ν6 ν7 ν8 = true := by decide +kernel) :
    PLift (eloop (gBB 2) 3 ν2 ν3 ν4 ν5 ν6 ν7 ν8 = true) := ⟨h⟩

private def E15 := ckp6 97 172012290467 11471889884 5813538075 98 912673 922180
private def T16 := ckp3 1 2 99459 1187 1670022237 1193076547936 598794421725
private def S17 := ckp4 1 2 1670022237 1193076547936 598794421725 62 1063
private def S18 := ckp4 1 2 1670022237 1193076547936 598794421725 90 883
private def S19 := ckp4 1 2 1670022237 1193076547936 598794421725 66 751
private def S20 := ckp4 1 2 1670022237 1193076547936 598794421725 45 661
private def S21 := ckp4 1 2 1670022237 1193076547936 598794421725 34 593
private def S22 := ckp4 1 2 1670022237 1193076547936 598794421725 26 541
private def S23 := ckp4 1 2 1670022237 1193076547936 598794421725 39 463
private def S24 := ckp4 1 2 1670022237 1193076547936 598794421725 21 421
private def S25 := ckp4 1 2 1670022237 1193076547936 598794421725 45 331
private def S26 := ckp4 1 2 1670022237 1193076547936 598794421725 113 105
private lemma O27 : gBB 2 105 1670022237 1193076547936 598794421725 = true :=
  gBB_succ (k := 1) (qloop_seg (gBB 1) 2 1670022237 1193076547936 598794421725 113 99887 105 S26.down (qloop_seg (gBB 1) 2 1670022237 1193076547936 598794421725 45 99842 331 S25.down (qloop_seg (gBB 1) 2 1670022237 1193076547936 598794421725 21 99821 421 S24.down (qloop_seg (gBB 1) 2 1670022237 1193076547936 598794421725 39 99782 463 S23.down (qloop_seg (gBB 1) 2 1670022237 1193076547936 598794421725 26 99756 541 S22.down (qloop_seg (gBB 1) 2 1670022237 1193076547936 598794421725 34 99722 593 S21.down (qloop_seg (gBB 1) 2 1670022237 1193076547936 598794421725 45 99677 661 S20.down (qloop_seg (gBB 1) 2 1670022237 1193076547936 598794421725 66 99611 751 S19.down (qloop_seg (gBB 1) 2 1670022237 1193076547936 598794421725 90 99521 883 S18.down (qloop_seg (gBB 1) 2 1670022237 1193076547936 598794421725 62 99459 1063 S17.down T16.down))))))))))

private def H28 := ckp5 122898356327292 61675825437675 105 16213808 122898356327292 61675825437675
private def E29 := ckp6 103 172012290467 11471889884 5813538075 98 1092727 1103440
private def T30 := ckp3 1 2 99511 1107 1354427483 1468401905152 738319335525
private def S31 := ckp4 1 2 1354427483 1468401905152 738319335525 106 895
private def S32 := ckp4 1 2 1354427483 1468401905152 738319335525 72 751
private def S33 := ckp4 1 2 1354427483 1468401905152 738319335525 55 641
private def S34 := ckp4 1 2 1354427483 1468401905152 738319335525 32 577
private def S35 := ckp4 1 2 1354427483 1468401905152 738319335525 27 523
private def S36 := ckp4 1 2 1354427483 1468401905152 738319335525 33 457
private def S37 := ckp4 1 2 1354427483 1468401905152 738319335525 30 397
private def S38 := ckp4 1 2 1354427483 1468401905152 738319335525 32 333
private def S39 := ckp4 1 2 1354427483 1468401905152 738319335525 13 307
private def S40 := ckp4 1 2 1354427483 1468401905152 738319335525 15 277
private def S41 := ckp4 1 2 1354427483 1468401905152 738319335525 18 241
private def S42 := ckp4 1 2 1354427483 1468401905152 738319335525 56 129
private lemma O43 : gBB 2 129 1354427483 1468401905152 738319335525 = true :=
  gBB_succ (k := 1) (qloop_seg (gBB 1) 2 1354427483 1468401905152 738319335525 56 99944 129 S42.down (qloop_seg (gBB 1) 2 1354427483 1468401905152 738319335525 18 99926 241 S41.down (qloop_seg (gBB 1) 2 1354427483 1468401905152 738319335525 15 99911 277 S40.down (qloop_seg (gBB 1) 2 1354427483 1468401905152 738319335525 13 99898 307 S39.down (qloop_seg (gBB 1) 2 1354427483 1468401905152 738319335525 32 99866 333 S38.down (qloop_seg (gBB 1) 2 1354427483 1468401905152 738319335525 30 99836 397 S37.down (qloop_seg (gBB 1) 2 1354427483 1468401905152 738319335525 33 99803 457 S36.down (qloop_seg (gBB 1) 2 1354427483 1468401905152 738319335525 27 99776 523 S35.down (qloop_seg (gBB 1) 2 1354427483 1468401905152 738319335525 32 99744 577 S34.down (qloop_seg (gBB 1) 2 1354427483 1468401905152 738319335525 55 99689 641 S33.down (qloop_seg (gBB 1) 2 1354427483 1468401905152 738319335525 72 99617 751 S32.down (qloop_seg (gBB 1) 2 1354427483 1468401905152 738319335525 106 99511 895 S31.down T30.down))))))))))))

private def H44 := ckp5 186498513844188 93766555611675 129 10664783 186498513844188 93766555611675
private def E45 := ckp6 127 172012290467 11471889884 5813538075 98 2048383 2064640
private def T46 := ckp3 1 2 99554 1045 1139154241 1743727262368 877844249325
private def S47 := ckp4 1 2 1139154241 1743727262368 877844249325 54 937
private def S48 := ckp4 1 2 1139154241 1743727262368 877844249325 96 745
private def S49 := ckp4 1 2 1139154241 1743727262368 877844249325 57 631
private def S50 := ckp4 1 2 1139154241 1743727262368 877844249325 30 571
private def S51 := ckp4 1 2 1139154241 1743727262368 877844249325 42 487
private def S52 := ckp4 1 2 1139154241 1743727262368 877844249325 27 433
private def S53 := ckp4 1 2 1139154241 1743727262368 877844249325 35 363
private def S54 := ckp4 1 2 1139154241 1743727262368 877844249325 25 313
private def S55 := ckp4 1 2 1139154241 1743727262368 877844249325 15 283
private def S56 := ckp4 1 2 1139154241 1743727262368 877844249325 6 271
private def S57 := ckp4 1 2 1139154241 1743727262368 877844249325 24 223
private def S58 := ckp4 1 2 1139154241 1743727262368 877844249325 15 193
private def S59 := ckp4 1 2 1139154241 1743727262368 877844249325 20 153
private lemma O60 : gBB 2 153 1139154241 1743727262368 877844249325 = true :=
  gBB_succ (k := 1) (qloop_seg (gBB 1) 2 1139154241 1743727262368 877844249325 20 99980 153 S59.down (qloop_seg (gBB 1) 2 1139154241 1743727262368 877844249325 15 99965 193 S58.down (qloop_seg (gBB 1) 2 1139154241 1743727262368 877844249325 24 99941 223 S57.down (qloop_seg (gBB 1) 2 1139154241 1743727262368 877844249325 6 99935 271 S56.down (qloop_seg (gBB 1) 2 1139154241 1743727262368 877844249325 15 99920 283 S55.down (qloop_seg (gBB 1) 2 1139154241 1743727262368 877844249325 25 99895 313 S54.down (qloop_seg (gBB 1) 2 1139154241 1743727262368 877844249325 35 99860 363 S53.down (qloop_seg (gBB 1) 2 1139154241 1743727262368 877844249325 27 99833 433 S52.down (qloop_seg (gBB 1) 2 1139154241 1743727262368 877844249325 42 99791 487 S51.down (qloop_seg (gBB 1) 2 1139154241 1743727262368 877844249325 30 99761 571 S50.down (qloop_seg (gBB 1) 2 1139154241 1743727262368 877844249325 57 99704 631 S49.down (qloop_seg (gBB 1) 2 1139154241 1743727262368 877844249325 96 99608 745 S48.down (qloop_seg (gBB 1) 2 1139154241 1743727262368 877844249325 54 99554 937 S47.down T46.down)))))))))))))

private def H61 := ckp5 263314288507452 132554481648075 153 7544067 263314288507452 132554481648075
private def E62 := ckp6 151 172012290467 11471889884 5813538075 98 3442951 3465904
private def T63 := ckp3 1 2 99564 1031 1095619684 1812558601672 912725477775
private def S64 := ckp4 1 2 1095619684 1812558601672 912725477775 12 1007
private def S65 := ckp4 1 2 1095619684 1812558601672 912725477775 110 787
private def S66 := ckp4 1 2 1095619684 1812558601672 912725477775 63 661
private def S67 := ckp4 1 2 1095619684 1812558601672 912725477775 42 577
private def S68 := ckp4 1 2 1095619684 1812558601672 912725477775 41 495
private def S69 := ckp4 1 2 1095619684 1812558601672 912725477775 31 433
private def S70 := ckp4 1 2 1095619684 1812558601672 912725477775 45 343
private def S71 := ckp4 1 2 1095619684 1812558601672 912725477775 29 285
private def S72 := ckp4 1 2 1095619684 1812558601672 912725477775 7 271
private def S73 := ckp4 1 2 1095619684 1812558601672 912725477775 24 223
private def S74 := ckp4 1 2 1095619684 1812558601672 912725477775 15 193
private def S75 := ckp4 1 2 1095619684 1812558601672 912725477775 17 159
private lemma O76 : gBB 2 159 1095619684 1812558601672 912725477775 = true :=
  gBB_succ (k := 1) (qloop_seg (gBB 1) 2 1095619684 1812558601672 912725477775 17 99983 159 S75.down (qloop_seg (gBB 1) 2 1095619684 1812558601672 912725477775 15 99968 193 S74.down (qloop_seg (gBB 1) 2 1095619684 1812558601672 912725477775 24 99944 223 S73.down (qloop_seg (gBB 1) 2 1095619684 1812558601672 912725477775 7 99937 271 S72.down (qloop_seg (gBB 1) 2 1095619684 1812558601672 912725477775 29 99908 285 S71.down (qloop_seg (gBB 1) 2 1095619684 1812558601672 912725477775 45 99863 343 S70.down (qloop_seg (gBB 1) 2 1095619684 1812558601672 912725477775 31 99832 433 S69.down (qloop_seg (gBB 1) 2 1095619684 1812558601672 912725477775 41 99791 495 S68.down (qloop_seg (gBB 1) 2 1095619684 1812558601672 912725477775 42 99749 577 S67.down (qloop_seg (gBB 1) 2 1095619684 1812558601672 912725477775 63 99686 661 S66.down (qloop_seg (gBB 1) 2 1095619684 1812558601672 912725477775 110 99576 787 S65.down (qloop_seg (gBB 1) 2 1095619684 1812558601672 912725477775 12 99564 1007 S64.down T63.down))))))))))))

private def H77 := ckp5 284583172352388 143297900010675 159 6978469 284583172352388 143297900010675
private def E78 := ckp6 157 172012290467 11471889884 5813538075 98 3869893 3894700
private def T79 := ckp3 1 2 99573 1019 1055290125 1881389940976 947606706225
private def S80 := ckp4 1 2 1055290125 1881389940976 947606706225 84 851
private def S81 := ckp4 1 2 1055290125 1881389940976 947606706225 87 677
private def S82 := ckp4 1 2 1055290125 1881389940976 947606706225 45 587
private def S83 := ckp4 1 2 1055290125 1881389940976 947606706225 39 509
private def S84 := ckp4 1 2 1055290125 1881389940976 947606706225 38 433
private def S85 := ckp4 1 2 1055290125 1881389940976 947606706225 30 373
private def S86 := ckp4 1 2 1055290125 1881389940976 947606706225 32 309
private def S87 := ckp4 1 2 1055290125 1881389940976 947606706225 16 277
private def S88 := ckp4 1 2 1055290125 1881389940976 947606706225 18 241
private def S89 := ckp4 1 2 1055290125 1881389940976 947606706225 15 211
private def S90 := ckp4 1 2 1055290125 1881389940976 947606706225 23 165
private lemma O91 : gBB 2 165 1055290125 1881389940976 947606706225 = true :=
  gBB_succ (k := 1) (qloop_seg (gBB 1) 2 1055290125 1881389940976 947606706225 23 99977 165 S90.down (qloop_seg (gBB 1) 2 1055290125 1881389940976 947606706225 15 99962 211 S89.down (qloop_seg (gBB 1) 2 1055290125 1881389940976 947606706225 18 99944 241 S88.down (qloop_seg (gBB 1) 2 1055290125 1881389940976 947606706225 16 99928 277 S87.down (qloop_seg (gBB 1) 2 1055290125 1881389940976 947606706225 32 99896 309 S86.down (qloop_seg (gBB 1) 2 1055290125 1881389940976 947606706225 30 99866 373 S85.down (qloop_seg (gBB 1) 2 1055290125 1881389940976 947606706225 38 99828 433 S84.down (qloop_seg (gBB 1) 2 1055290125 1881389940976 947606706225 39 99789 509 S83.down (qloop_seg (gBB 1) 2 1055290125 1881389940976 947606706225 45 99744 587 S82.down (qloop_seg (gBB 1) 2 1055290125 1881389940976 947606706225 87 99657 677 S81.down (qloop_seg (gBB 1) 2 1055290125 1881389940976 947606706225 84 99573 851 S80.down T79.down)))))))))))

private def H92 := ckp5 306678032268972 154459893114675 165 6474172 306678032268972 154459893114675
private def E93 := ckp6 163 172012290467 11471889884 5813538075 98 4330747 4357480
private def T94 := ckp3 1 2 99599 985 950344146 2087883958888 1052250391575
private def S95 := ckp4 1 2 950344146 2087883958888 1052250391575 87 811
private def S96 := ckp4 1 2 950344146 2087883958888 1052250391575 76 659
private def S97 := ckp4 1 2 950344146 2087883958888 1052250391575 44 571
private def S98 := ckp4 1 2 950344146 2087883958888 1052250391575 42 487
private def S99 := ckp4 1 2 950344146 2087883958888 1052250391575 33 421
private def S100 := ckp4 1 2 950344146 2087883958888 1052250391575 42 337
private def S101 := ckp4 1 2 950344146 2087883958888 1052250391575 15 307
private def S102 := ckp4 1 2 950344146 2087883958888 1052250391575 18 271
private def S103 := ckp4 1 2 950344146 2087883958888 1052250391575 24 223
private def S104 := ckp4 1 2 950344146 2087883958888 1052250391575 20 183
private lemma O105 : gBB 2 183 950344146 2087883958888 1052250391575 = true :=
  gBB_succ (k := 1) (qloop_seg (gBB 1) 2 950344146 2087883958888 1052250391575 20 99980 183 S104.down (qloop_seg (gBB 1) 2 950344146 2087883958888 1052250391575 24 99956 223 S103.down (qloop_seg (gBB 1) 2 950344146 2087883958888 1052250391575 18 99938 271 S102.down (qloop_seg (gBB 1) 2 950344146 2087883958888 1052250391575 15 99923 307 S101.down (qloop_seg (gBB 1) 2 950344146 2087883958888 1052250391575 42 99881 337 S100.down (qloop_seg (gBB 1) 2 950344146 2087883958888 1052250391575 33 99848 421 S99.down (qloop_seg (gBB 1) 2 950344146 2087883958888 1052250391575 42 99806 487 S98.down (qloop_seg (gBB 1) 2 950344146 2087883958888 1052250391575 44 99762 571 S97.down (qloop_seg (gBB 1) 2 950344146 2087883958888 1052250391575 76 99686 659 S96.down (qloop_seg (gBB 1) 2 950344146 2087883958888 1052250391575 87 99599 811 S95.down T94.down))))))))))

private def E106 := ckp6 181 172012290467 11471889884 5813538075 99 32761 32943
private def T107 := ckp3 1 2 99616 963 891255391 2225546637496 1122012848475
private def S108 := ckp4 1 2 891255391 2225546637496 1122012848475 11 941
private def S109 := ckp4 1 2 891255391 2225546637496 1122012848475 117 707
private def S110 := ckp4 1 2 891255391 2225546637496 1122012848475 53 601
private def S111 := ckp4 1 2 891255391 2225546637496 1122012848475 39 523
private def S112 := ckp4 1 2 891255391 2225546637496 1122012848475 45 433
private def S113 := ckp4 1 2 891255391 2225546637496 1122012848475 30 373
private def S114 := ckp4 1 2 891255391 2225546637496 1122012848475 30 313
private def S115 := ckp4 1 2 891255391 2225546637496 1122012848475 18 277
private def S116 := ckp4 1 2 891255391 2225546637496 1122012848475 18 241
private def S117 := ckp4 1 2 891255391 2225546637496 1122012848475 23 195
private lemma O118 : gBB 2 195 891255391 2225546637496 1122012848475 = true :=
  gBB_succ (k := 1) (qloop_seg (gBB 1) 2 891255391 2225546637496 1122012848475 23 99977 195 S117.down (qloop_seg (gBB 1) 2 891255391 2225546637496 1122012848475 18 99959 241 S116.down (qloop_seg (gBB 1) 2 891255391 2225546637496 1122012848475 18 99941 277 S115.down (qloop_seg (gBB 1) 2 891255391 2225546637496 1122012848475 30 99911 313 S114.down (qloop_seg (gBB 1) 2 891255391 2225546637496 1122012848475 30 99881 373 S113.down (qloop_seg (gBB 1) 2 891255391 2225546637496 1122012848475 45 99836 433 S112.down (qloop_seg (gBB 1) 2 891255391 2225546637496 1122012848475 39 99797 523 S111.down (qloop_seg (gBB 1) 2 891255391 2225546637496 1122012848475 53 99744 601 S110.down (qloop_seg (gBB 1) 2 891255391 2225546637496 1122012848475 117 99627 707 S109.down (qloop_seg (gBB 1) 2 891255391 2225546637496 1122012848475 11 99616 941 S108.down T107.down))))))))))

private def E119 := ckp6 193 172012290467 11471889884 5813538075 99 37249 37443
private def T120 := ckp3 1 2 99639 935 815224125 2432040655408 1226656533825
private def S121 := ckp4 1 2 815224125 2432040655408 1226656533825 98 739
private def S122 := ckp4 1 2 815224125 2432040655408 1226656533825 66 607
private def S123 := ckp4 1 2 815224125 2432040655408 1226656533825 42 523
private def S124 := ckp4 1 2 815224125 2432040655408 1226656533825 45 433
private def S125 := ckp4 1 2 815224125 2432040655408 1226656533825 48 337
private def S126 := ckp4 1 2 815224125 2432040655408 1226656533825 15 307
private def S127 := ckp4 1 2 815224125 2432040655408 1226656533825 18 271
private def S128 := ckp4 1 2 815224125 2432040655408 1226656533825 29 213
private lemma O129 : gBB 2 213 815224125 2432040655408 1226656533825 = true :=
  gBB_succ (k := 1) (qloop_seg (gBB 1) 2 815224125 2432040655408 1226656533825 29 99971 213 S128.down (qloop_seg (gBB 1) 2 815224125 2432040655408 1226656533825 18 99953 271 S127.down (qloop_seg (gBB 1) 2 815224125 2432040655408 1226656533825 15 99938 307 S126.down (qloop_seg (gBB 1) 2 815224125 2432040655408 1226656533825 48 99890 337 S125.down (qloop_seg (gBB 1) 2 815224125 2432040655408 1226656533825 45 99845 433 S124.down (qloop_seg (gBB 1) 2 815224125 2432040655408 1226656533825 42 99803 523 S123.down (qloop_seg (gBB 1) 2 815224125 2432040655408 1226656533825 66 99737 607 S122.down (qloop_seg (gBB 1) 2 815224125 2432040655408 1226656533825 98 99639 739 S121.down T120.down))))))))

private def E130 := ckp6 211 172012290467 11471889884 5813538075 99 44521 44733
private def T131 := ckp3 1 2 99653 919 771355562 2569703334016 1296418990725
private def S132 := ckp4 1 2 771355562 2569703334016 1296418990725 32 855
private def S133 := ckp4 1 2 771355562 2569703334016 1296418990725 109 637
private def S134 := ckp4 1 2 771355562 2569703334016 1296418990725 47 543
private def S135 := ckp4 1 2 771355562 2569703334016 1296418990725 46 451
private def S136 := ckp4 1 2 771355562 2569703334016 1296418990725 39 373
private def S137 := ckp4 1 2 771355562 2569703334016 1296418990725 30 313
private def S138 := ckp4 1 2 771355562 2569703334016 1296418990725 18 277
private def S139 := ckp4 1 2 771355562 2569703334016 1296418990725 26 225
private lemma O140 : gBB 2 225 771355562 2569703334016 1296418990725 = true :=
  gBB_succ (k := 1) (qloop_seg (gBB 1) 2 771355562 2569703334016 1296418990725 26 99974 225 S139.down (qloop_seg (gBB 1) 2 771355562 2569703334016 1296418990725 18 99956 277 S138.down (qloop_seg (gBB 1) 2 771355562 2569703334016 1296418990725 30 99926 313 S137.down (qloop_seg (gBB 1) 2 771355562 2569703334016 1296418990725 39 99887 373 S136.down (qloop_seg (gBB 1) 2 771355562 2569703334016 1296418990725 46 99841 451 S135.down (qloop_seg (gBB 1) 2 771355562 2569703334016 1296418990725 47 99794 543 S134.down (qloop_seg (gBB 1) 2 771355562 2569703334016 1296418990725 109 99685 637 S133.down (qloop_seg (gBB 1) 2 771355562 2569703334016 1296418990725 32 99653 855 S132.down T131.down))))))))

private def E141 := ckp6 223 172012290467 11471889884 5813538075 99 49729 49953
private def T142 := ckp3 1 2 99674 895 713743943 2776197351928 1401062676075
private def S143 := ckp4 1 2 713743943 2776197351928 1401062676075 117 661
private def S144 := ckp4 1 2 713743943 2776197351928 1401062676075 58 545
private def S145 := ckp4 1 2 713743943 2776197351928 1401062676075 53 439
private def S146 := ckp4 1 2 713743943 2776197351928 1401062676075 47 345
private def S147 := ckp4 1 2 713743943 2776197351928 1401062676075 19 307
private def S148 := ckp4 1 2 713743943 2776197351928 1401062676075 32 243
private lemma O149 : gBB 2 243 713743943 2776197351928 1401062676075 = true :=
  gBB_succ (k := 1) (qloop_seg (gBB 1) 2 713743943 2776197351928 1401062676075 32 99968 243 S148.down (qloop_seg (gBB 1) 2 713743943 2776197351928 1401062676075 19 99949 307 S147.down (qloop_seg (gBB 1) 2 713743943 2776197351928 1401062676075 47 99902 345 S146.down (qloop_seg (gBB 1) 2 713743943 2776197351928 1401062676075 53 99849 439 S145.down (qloop_seg (gBB 1) 2 713743943 2776197351928 1401062676075 58 99791 545 S144.down (qloop_seg (gBB 1) 2 713743943 2776197351928 1401062676075 117 99674 661 S143.down T142.down))))))

private def E150 := ckp6 241 172012290467 11471889884 5813538075 99 58081 58323
private def T151 := ckp3 1 2 99706 861 634731699 3120354048448 1575468818325
private def S152 := ckp4 1 2 634731699 3120354048448 1575468818325 25 811
private def S153 := ckp4 1 2 634731699 3120354048448 1575468818325 102 607
private def S154 := ckp4 1 2 634731699 3120354048448 1575468818325 66 475
private def S155 := ckp4 1 2 634731699 3120354048448 1575468818325 44 387
private def S156 := ckp4 1 2 634731699 3120354048448 1575468818325 37 313
private def S157 := ckp4 1 2 634731699 3120354048448 1575468818325 20 273
private lemma O158 : gBB 2 273 634731699 3120354048448 1575468818325 = true :=
  gBB_succ (k := 1) (qloop_seg (gBB 1) 2 634731699 3120354048448 1575468818325 20 99980 273 S157.down (qloop_seg (gBB 1) 2 634731699 3120354048448 1575468818325 37 99943 313 S156.down (qloop_seg (gBB 1) 2 634731699 3120354048448 1575468818325 44 99899 387 S155.down (qloop_seg (gBB 1) 2 634731699 3120354048448 1575468818325 66 99833 475 S154.down (qloop_seg (gBB 1) 2 634731699 3120354048448 1575468818325 102 99731 607 S153.down (qloop_seg (gBB 1) 2 634731699 3120354048448 1575468818325 25 99706 811 S152.down T151.down))))))

private def E159 := ckp6 271 172012290467 11471889884 5813538075 99 73441 73713
private def T160 := ckp3 1 2 99712 855 620982998 3189185387752 1610350046775
private def S161 := ckp4 1 2 620982998 3189185387752 1610350046775 115 625
private def S162 := ckp4 1 2 620982998 3189185387752 1610350046775 52 521
private def S163 := ckp4 1 2 620982998 3189185387752 1610350046775 50 421
private def S164 := ckp4 1 2 620982998 3189185387752 1610350046775 45 331
private def S165 := ckp4 1 2 620982998 3189185387752 1610350046775 26 279
private lemma O166 : gBB 2 279 620982998 3189185387752 1610350046775 = true :=
  gBB_succ (k := 1) (qloop_seg (gBB 1) 2 620982998 3189185387752 1610350046775 26 99974 279 S165.down (qloop_seg (gBB 1) 2 620982998 3189185387752 1610350046775 45 99929 331 S164.down (qloop_seg (gBB 1) 2 620982998 3189185387752 1610350046775 50 99879 421 S163.down (qloop_seg (gBB 1) 2 620982998 3189185387752 1610350046775 52 99827 521 S162.down (qloop_seg (gBB 1) 2 620982998 3189185387752 1610350046775 115 99712 625 S161.down T160.down)))))

private def E167 := ckp6 277 172012290467 11471889884 5813538075 99 76729 77007
private def T168 := ckp3 1 2 99718 849 607817280 3258016727056 1645231275225
private def S169 := ckp4 1 2 607817280 3258016727056 1645231275225 62 725
private def S170 := ckp4 1 2 607817280 3258016727056 1645231275225 81 563
private def S171 := ckp4 1 2 607817280 3258016727056 1645231275225 53 457
private def S172 := ckp4 1 2 607817280 3258016727056 1645231275225 54 349
private def S173 := ckp4 1 2 607817280 3258016727056 1645231275225 32 285
private lemma O174 : gBB 2 285 607817280 3258016727056 1645231275225 = true :=
  gBB_succ (k := 1) (qloop_seg (gBB 1) 2 607817280 3258016727056 1645231275225 32 99968 285 S173.down (qloop_seg (gBB 1) 2 607817280 3258016727056 1645231275225 54 99914 349 S172.down (qloop_seg (gBB 1) 2 607817280 3258016727056 1645231275225 53 99861 457 S171.down (qloop_seg (gBB 1) 2 607817280 3258016727056 1645231275225 81 99780 563 S170.down (qloop_seg (gBB 1) 2 607817280 3258016727056 1645231275225 62 99718 725 S169.down T168.down)))))

private def E175 := ckp6 283 172012290467 11471889884 5813538075 99 80089 80373
private def T176 := ckp3 1 2 99742 825 560300620 3533342084272 1784756189025
private def S177 := ckp4 1 2 560300620 3533342084272 1784756189025 101 623
private def S178 := ckp4 1 2 560300620 3533342084272 1784756189025 68 487
private def S179 := ckp4 1 2 560300620 3533342084272 1784756189025 45 397
private def S180 := ckp4 1 2 560300620 3533342084272 1784756189025 44 309
private lemma O181 : gBB 2 309 560300620 3533342084272 1784756189025 = true :=
  gBB_succ (k := 1) (qloop_seg (gBB 1) 2 560300620 3533342084272 1784756189025 44 99956 309 S180.down (qloop_seg (gBB 1) 2 560300620 3533342084272 1784756189025 45 99911 397 S179.down (qloop_seg (gBB 1) 2 560300620 3533342084272 1784756189025 68 99843 487 S178.down (qloop_seg (gBB 1) 2 560300620 3533342084272 1784756189025 101 99742 623 S177.down T176.down))))

private def E182 := ckp6 307 172012290467 11471889884 5813538075 99 94249 94557
private def T183 := ckp3 1 2 99747 821 549560033 3602173423576 1819637417475
private def S184 := ckp4 1 2 549560033 3602173423576 1819637417475 84 653
private def S185 := ckp4 1 2 549560033 3602173423576 1819637417475 65 523
private def S186 := ckp4 1 2 549560033 3602173423576 1819637417475 51 421
private def S187 := ckp4 1 2 549560033 3602173423576 1819637417475 53 315
private lemma O188 : gBB 2 315 549560033 3602173423576 1819637417475 = true :=
  gBB_succ (k := 1) (qloop_seg (gBB 1) 2 549560033 3602173423576 1819637417475 53 99947 315 S187.down (qloop_seg (gBB 1) 2 549560033 3602173423576 1819637417475 51 99896 421 S186.down (qloop_seg (gBB 1) 2 549560033 3602173423576 1819637417475 65 99831 523 S185.down (qloop_seg (gBB 1) 2 549560033 3602173423576 1819637417475 84 99747 653 S184.down T183.down))))

private def E189 := ckp6 313 172012290467 11471889884 5813538075 99 97969 98283
private def T190 := ckp3 1 2 99764 805 519674593 3808667441488 1924281102825
private def S191 := ckp4 1 2 519674593 3808667441488 1924281102825 36 733
private def S192 := ckp4 1 2 519674593 3808667441488 1924281102825 93 547
private def S193 := ckp4 1 2 519674593 3808667441488 1924281102825 57 433
private def S194 := ckp4 1 2 519674593 3808667441488 1924281102825 50 333
private lemma O195 : gBB 2 333 519674593 3808667441488 1924281102825 = true :=
  gBB_succ (k := 1) (qloop_seg (gBB 1) 2 519674593 3808667441488 1924281102825 50 99950 333 S194.down (qloop_seg (gBB 1) 2 519674593 3808667441488 1924281102825 57 99893 433 S193.down (qloop_seg (gBB 1) 2 519674593 3808667441488 1924281102825 93 99800 547 S192.down (qloop_seg (gBB 1) 2 519674593 3808667441488 1924281102825 36 99764 733 S191.down T190.down))))

private def E196 := ckp6 331 172012290467 11471889884 5813538075 99 109561 109893
private def T197 := ckp3 1 2 99769 801 510422226 3877498780792 1959162331275
private def S198 := ckp4 1 2 510422226 3877498780792 1959162331275 100 601
private def S199 := ckp4 1 2 510422226 3877498780792 1959162331275 71 459
private def S200 := ckp4 1 2 510422226 3877498780792 1959162331275 60 339
private lemma O201 : gBB 2 339 510422226 3877498780792 1959162331275 = true :=
  gBB_succ (k := 1) (qloop_seg (gBB 1) 2 510422226 3877498780792 1959162331275 60 99940 339 S200.down (qloop_seg (gBB 1) 2 510422226 3877498780792 1959162331275 71 99869 459 S199.down (qloop_seg (gBB 1) 2 510422226 3877498780792 1959162331275 100 99769 601 S198.down T197.down)))

private def E202 := ckp6 337 172012290467 11471889884 5813538075 99 113569 113907
private def T203 := ckp3 1 2 99801 773 461158955 4290486816616 2168449701975
private def S204 := ckp4 1 2 461158955 4290486816616 2168449701975 56 661
private def S205 := ckp4 1 2 461158955 4290486816616 2168449701975 83 495
private def S206 := ckp4 1 2 461158955 4290486816616 2168449701975 60 375
private lemma O207 : gBB 2 375 461158955 4290486816616 2168449701975 = true :=
  gBB_succ (k := 1) (qloop_seg (gBB 1) 2 461158955 4290486816616 2168449701975 60 99940 375 S206.down (qloop_seg (gBB 1) 2 461158955 4290486816616 2168449701975 83 99857 495 S205.down (qloop_seg (gBB 1) 2 461158955 4290486816616 2168449701975 56 99801 661 S204.down T203.down)))

private def E208 := ckp6 373 172012290467 11471889884 5813538075 99 139129 139503
private def T209 := ckp3 1 2 99821 757 433280328 4565812173832 2307974615775
private def S210 := ckp4 1 2 433280328 4565812173832 2307974615775 13 731
private def S211 := ckp4 1 2 433280328 4565812173832 2307974615775 95 541
private def S212 := ckp4 1 2 433280328 4565812173832 2307974615775 71 399
private lemma O213 : gBB 2 399 433280328 4565812173832 2307974615775 = true :=
  gBB_succ (k := 1) (qloop_seg (gBB 1) 2 433280328 4565812173832 2307974615775 71 99929 399 S212.down (qloop_seg (gBB 1) 2 433280328 4565812173832 2307974615775 95 99834 541 S211.down (qloop_seg (gBB 1) 2 433280328 4565812173832 2307974615775 13 99821 731 S210.down T209.down)))

private def E214 := ckp6 397 172012290467 11471889884 5813538075 99 157609 158007
private def T215 := ckp3 2 3 99712 645 172012290467 11471889884 5813538075
private def S216 := ckp4 2 3 172012290467 11471889884 5813538075 52 541
private def S217 := ckp4 2 3 172012290467 11471889884 5813538075 27 487
private def S218 := ckp4 2 3 172012290467 11471889884 5813538075 12 463
private def S219 := ckp4 2 3 172012290467 11471889884 5813538075 3 457
private def S220 := ckp4 2 3 172012290467 11471889884 5813538075 13 431
private def S221 := ckp4 2 3 172012290467 11471889884 5813538075 5 421
private def S222 := ckp4 2 3 172012290467 11471889884 5813538075 11 399
private def S223 := ckp4 2 3 172012290467 11471889884 5813538075 11 375
private def S224 := ckp4 2 3 172012290467 11471889884 5813538075 17 339
private def S225 := ckp4 2 3 172012290467 11471889884 5813538075 2 333
private def S226 := ckp4 2 3 172012290467 11471889884 5813538075 8 315
private def S227 := ckp4 2 3 172012290467 11471889884 5813538075 2 309
private def S228 := ckp4 2 3 172012290467 11471889884 5813538075 11 285
private def S229 := ckp4 2 3 172012290467 11471889884 5813538075 2 279
private def S230 := ckp4 2 3 172012290467 11471889884 5813538075 2 273
private def S231 := ckp4 2 3 172012290467 11471889884 5813538075 14 243
private def S232 := ckp4 2 3 172012290467 11471889884 5813538075 8 225
private def S233 := ckp4 2 3 172012290467 11471889884 5813538075 5 213
private def S234 := ckp4 2 3 172012290467 11471889884 5813538075 8 195
private def S235 := ckp4 2 3 172012290467 11471889884 5813538075 5 183
private def S236 := ckp4 2 3 172012290467 11471889884 5813538075 8 165
private def S237 := ckp4 2 3 172012290467 11471889884 5813538075 2 159
private def S238 := ckp4 2 3 172012290467 11471889884 5813538075 2 153
private def S239 := ckp4 2 3 172012290467 11471889884 5813538075 11 129
private def S240 := ckp4 2 3 172012290467 11471889884 5813538075 11 105
private def S241 := ckp4 2 3 172012290467 11471889884 5813538075 2 99
private def S242 := ckp4 2 3 172012290467 11471889884 5813538075 14 69
private lemma O243 : gBB 3 69 172012290467 11471889884 5813538075 = true :=
  gBB_succ (k := 2) (qloop_seg (gBB 2) 3 172012290467 11471889884 5813538075 14 99986 69 S242.down (qloop_seg (gBB 2) 3 172012290467 11471889884 5813538075 1 99985 97 (seg_one1 (rec := (gBB 2)) (j := 3) (cap := 172012290467) (num := 11471889884) (den := 5813538075) (q := 97) (eloop_cons (rec := (gBB 2)) (j := 3) (q := 97) (cap := 172012290467) (num := 11471889884) (den := 5813538075) (n := 99) (pw := 97) (s := 98) (rec_ok (a := gtest 1124245208632 563913193275) O13) (eloop_cons (rec := (gBB 2)) (j := 3) (q := 97) (cap := 172012290467) (num := 11471889884) (den := 5813538075) (n := 98) (pw := 9409) (s := 9507) H14.down E15.down))) (qloop_seg (gBB 2) 3 172012290467 11471889884 5813538075 2 99983 99 S241.down (qloop_seg (gBB 2) 3 172012290467 11471889884 5813538075 1 99982 103 (seg_one1 (rec := (gBB 2)) (j := 3) (cap := 172012290467) (num := 11471889884) (den := 5813538075) (q := 103) (eloop_cons (rec := (gBB 2)) (j := 3) (q := 103) (cap := 172012290467) (num := 11471889884) (den := 5813538075) (n := 99) (pw := 103) (s := 104) (rec_ok (a := gtest 1193076547936 598794421725) O27) (eloop_cons (rec := (gBB 2)) (j := 3) (q := 103) (cap := 172012290467) (num := 11471889884) (den := 5813538075) (n := 98) (pw := 10609) (s := 10713) H28.down E29.down))) (qloop_seg (gBB 2) 3 172012290467 11471889884 5813538075 11 99971 105 S240.down (qloop_seg (gBB 2) 3 172012290467 11471889884 5813538075 1 99970 127 (seg_one1 (rec := (gBB 2)) (j := 3) (cap := 172012290467) (num := 11471889884) (den := 5813538075) (q := 127) (eloop_cons (rec := (gBB 2)) (j := 3) (q := 127) (cap := 172012290467) (num := 11471889884) (den := 5813538075) (n := 99) (pw := 127) (s := 128) (rec_ok (a := gtest 1468401905152 738319335525) O43) (eloop_cons (rec := (gBB 2)) (j := 3) (q := 127) (cap := 172012290467) (num := 11471889884) (den := 5813538075) (n := 98) (pw := 16129) (s := 16257) H44.down E45.down))) (qloop_seg (gBB 2) 3 172012290467 11471889884 5813538075 11 99959 129 S239.down (qloop_seg (gBB 2) 3 172012290467 11471889884 5813538075 1 99958 151 (seg_one1 (rec := (gBB 2)) (j := 3) (cap := 172012290467) (num := 11471889884) (den := 5813538075) (q := 151) (eloop_cons (rec := (gBB 2)) (j := 3) (q := 151) (cap := 172012290467) (num := 11471889884) (den := 5813538075) (n := 99) (pw := 151) (s := 152) (rec_ok (a := gtest 1743727262368 877844249325) O60) (eloop_cons (rec := (gBB 2)) (j := 3) (q := 151) (cap := 172012290467) (num := 11471889884) (den := 5813538075) (n := 98) (pw := 22801) (s := 22953) H61.down E62.down))) (qloop_seg (gBB 2) 3 172012290467 11471889884 5813538075 2 99956 153 S238.down (qloop_seg (gBB 2) 3 172012290467 11471889884 5813538075 1 99955 157 (seg_one1 (rec := (gBB 2)) (j := 3) (cap := 172012290467) (num := 11471889884) (den := 5813538075) (q := 157) (eloop_cons (rec := (gBB 2)) (j := 3) (q := 157) (cap := 172012290467) (num := 11471889884) (den := 5813538075) (n := 99) (pw := 157) (s := 158) (rec_ok (a := gtest 1812558601672 912725477775) O76) (eloop_cons (rec := (gBB 2)) (j := 3) (q := 157) (cap := 172012290467) (num := 11471889884) (den := 5813538075) (n := 98) (pw := 24649) (s := 24807) H77.down E78.down))) (qloop_seg (gBB 2) 3 172012290467 11471889884 5813538075 2 99953 159 S237.down (qloop_seg (gBB 2) 3 172012290467 11471889884 5813538075 1 99952 163 (seg_one1 (rec := (gBB 2)) (j := 3) (cap := 172012290467) (num := 11471889884) (den := 5813538075) (q := 163) (eloop_cons (rec := (gBB 2)) (j := 3) (q := 163) (cap := 172012290467) (num := 11471889884) (den := 5813538075) (n := 99) (pw := 163) (s := 164) (rec_ok (a := gtest 1881389940976 947606706225) O91) (eloop_cons (rec := (gBB 2)) (j := 3) (q := 163) (cap := 172012290467) (num := 11471889884) (den := 5813538075) (n := 98) (pw := 26569) (s := 26733) H92.down E93.down))) (qloop_seg (gBB 2) 3 172012290467 11471889884 5813538075 8 99944 165 S236.down (qloop_seg (gBB 2) 3 172012290467 11471889884 5813538075 1 99943 181 (seg_one1 (rec := (gBB 2)) (j := 3) (cap := 172012290467) (num := 11471889884) (den := 5813538075) (q := 181) (eloop_cons (rec := (gBB 2)) (j := 3) (q := 181) (cap := 172012290467) (num := 11471889884) (den := 5813538075) (n := 99) (pw := 181) (s := 182) (rec_ok (a := gtest 2087883958888 1052250391575) O105) E106.down)) (qloop_seg (gBB 2) 3 172012290467 11471889884 5813538075 5 99938 183 S235.down (qloop_seg (gBB 2) 3 172012290467 11471889884 5813538075 1 99937 193 (seg_one1 (rec := (gBB 2)) (j := 3) (cap := 172012290467) (num := 11471889884) (den := 5813538075) (q := 193) (eloop_cons (rec := (gBB 2)) (j := 3) (q := 193) (cap := 172012290467) (num := 11471889884) (den := 5813538075) (n := 99) (pw := 193) (s := 194) (rec_ok (a := gtest 2225546637496 1122012848475) O118) E119.down)) (qloop_seg (gBB 2) 3 172012290467 11471889884 5813538075 8 99929 195 S234.down (qloop_seg (gBB 2) 3 172012290467 11471889884 5813538075 1 99928 211 (seg_one1 (rec := (gBB 2)) (j := 3) (cap := 172012290467) (num := 11471889884) (den := 5813538075) (q := 211) (eloop_cons (rec := (gBB 2)) (j := 3) (q := 211) (cap := 172012290467) (num := 11471889884) (den := 5813538075) (n := 99) (pw := 211) (s := 212) (rec_ok (a := gtest 2432040655408 1226656533825) O129) E130.down)) (qloop_seg (gBB 2) 3 172012290467 11471889884 5813538075 5 99923 213 S233.down (qloop_seg (gBB 2) 3 172012290467 11471889884 5813538075 1 99922 223 (seg_one1 (rec := (gBB 2)) (j := 3) (cap := 172012290467) (num := 11471889884) (den := 5813538075) (q := 223) (eloop_cons (rec := (gBB 2)) (j := 3) (q := 223) (cap := 172012290467) (num := 11471889884) (den := 5813538075) (n := 99) (pw := 223) (s := 224) (rec_ok (a := gtest 2569703334016 1296418990725) O140) E141.down)) (qloop_seg (gBB 2) 3 172012290467 11471889884 5813538075 8 99914 225 S232.down (qloop_seg (gBB 2) 3 172012290467 11471889884 5813538075 1 99913 241 (seg_one1 (rec := (gBB 2)) (j := 3) (cap := 172012290467) (num := 11471889884) (den := 5813538075) (q := 241) (eloop_cons (rec := (gBB 2)) (j := 3) (q := 241) (cap := 172012290467) (num := 11471889884) (den := 5813538075) (n := 99) (pw := 241) (s := 242) (rec_ok (a := gtest 2776197351928 1401062676075) O149) E150.down)) (qloop_seg (gBB 2) 3 172012290467 11471889884 5813538075 14 99899 243 S231.down (qloop_seg (gBB 2) 3 172012290467 11471889884 5813538075 1 99898 271 (seg_one1 (rec := (gBB 2)) (j := 3) (cap := 172012290467) (num := 11471889884) (den := 5813538075) (q := 271) (eloop_cons (rec := (gBB 2)) (j := 3) (q := 271) (cap := 172012290467) (num := 11471889884) (den := 5813538075) (n := 99) (pw := 271) (s := 272) (rec_ok (a := gtest 3120354048448 1575468818325) O158) E159.down)) (qloop_seg (gBB 2) 3 172012290467 11471889884 5813538075 2 99896 273 S230.down (qloop_seg (gBB 2) 3 172012290467 11471889884 5813538075 1 99895 277 (seg_one1 (rec := (gBB 2)) (j := 3) (cap := 172012290467) (num := 11471889884) (den := 5813538075) (q := 277) (eloop_cons (rec := (gBB 2)) (j := 3) (q := 277) (cap := 172012290467) (num := 11471889884) (den := 5813538075) (n := 99) (pw := 277) (s := 278) (rec_ok (a := gtest 3189185387752 1610350046775) O166) E167.down)) (qloop_seg (gBB 2) 3 172012290467 11471889884 5813538075 2 99893 279 S229.down (qloop_seg (gBB 2) 3 172012290467 11471889884 5813538075 1 99892 283 (seg_one1 (rec := (gBB 2)) (j := 3) (cap := 172012290467) (num := 11471889884) (den := 5813538075) (q := 283) (eloop_cons (rec := (gBB 2)) (j := 3) (q := 283) (cap := 172012290467) (num := 11471889884) (den := 5813538075) (n := 99) (pw := 283) (s := 284) (rec_ok (a := gtest 3258016727056 1645231275225) O174) E175.down)) (qloop_seg (gBB 2) 3 172012290467 11471889884 5813538075 11 99881 285 S228.down (qloop_seg (gBB 2) 3 172012290467 11471889884 5813538075 1 99880 307 (seg_one1 (rec := (gBB 2)) (j := 3) (cap := 172012290467) (num := 11471889884) (den := 5813538075) (q := 307) (eloop_cons (rec := (gBB 2)) (j := 3) (q := 307) (cap := 172012290467) (num := 11471889884) (den := 5813538075) (n := 99) (pw := 307) (s := 308) (rec_ok (a := gtest 3533342084272 1784756189025) O181) E182.down)) (qloop_seg (gBB 2) 3 172012290467 11471889884 5813538075 2 99878 309 S227.down (qloop_seg (gBB 2) 3 172012290467 11471889884 5813538075 1 99877 313 (seg_one1 (rec := (gBB 2)) (j := 3) (cap := 172012290467) (num := 11471889884) (den := 5813538075) (q := 313) (eloop_cons (rec := (gBB 2)) (j := 3) (q := 313) (cap := 172012290467) (num := 11471889884) (den := 5813538075) (n := 99) (pw := 313) (s := 314) (rec_ok (a := gtest 3602173423576 1819637417475) O188) E189.down)) (qloop_seg (gBB 2) 3 172012290467 11471889884 5813538075 8 99869 315 S226.down (qloop_seg (gBB 2) 3 172012290467 11471889884 5813538075 1 99868 331 (seg_one1 (rec := (gBB 2)) (j := 3) (cap := 172012290467) (num := 11471889884) (den := 5813538075) (q := 331) (eloop_cons (rec := (gBB 2)) (j := 3) (q := 331) (cap := 172012290467) (num := 11471889884) (den := 5813538075) (n := 99) (pw := 331) (s := 332) (rec_ok (a := gtest 3808667441488 1924281102825) O195) E196.down)) (qloop_seg (gBB 2) 3 172012290467 11471889884 5813538075 2 99866 333 S225.down (qloop_seg (gBB 2) 3 172012290467 11471889884 5813538075 1 99865 337 (seg_one1 (rec := (gBB 2)) (j := 3) (cap := 172012290467) (num := 11471889884) (den := 5813538075) (q := 337) (eloop_cons (rec := (gBB 2)) (j := 3) (q := 337) (cap := 172012290467) (num := 11471889884) (den := 5813538075) (n := 99) (pw := 337) (s := 338) (rec_ok (a := gtest 3877498780792 1959162331275) O201) E202.down)) (qloop_seg (gBB 2) 3 172012290467 11471889884 5813538075 17 99848 339 S224.down (qloop_seg (gBB 2) 3 172012290467 11471889884 5813538075 1 99847 373 (seg_one1 (rec := (gBB 2)) (j := 3) (cap := 172012290467) (num := 11471889884) (den := 5813538075) (q := 373) (eloop_cons (rec := (gBB 2)) (j := 3) (q := 373) (cap := 172012290467) (num := 11471889884) (den := 5813538075) (n := 99) (pw := 373) (s := 374) (rec_ok (a := gtest 4290486816616 2168449701975) O207) E208.down)) (qloop_seg (gBB 2) 3 172012290467 11471889884 5813538075 11 99836 375 S223.down (qloop_seg (gBB 2) 3 172012290467 11471889884 5813538075 1 99835 397 (seg_one1 (rec := (gBB 2)) (j := 3) (cap := 172012290467) (num := 11471889884) (den := 5813538075) (q := 397) (eloop_cons (rec := (gBB 2)) (j := 3) (q := 397) (cap := 172012290467) (num := 11471889884) (den := 5813538075) (n := 99) (pw := 397) (s := 398) (rec_ok (a := gtest 4565812173832 2307974615775) O213) E214.down)) (qloop_seg (gBB 2) 3 172012290467 11471889884 5813538075 11 99824 399 S222.down (qloop_seg (gBB 2) 3 172012290467 11471889884 5813538075 5 99819 421 S221.down (qloop_seg (gBB 2) 3 172012290467 11471889884 5813538075 13 99806 431 S220.down (qloop_seg (gBB 2) 3 172012290467 11471889884 5813538075 3 99803 457 S219.down (qloop_seg (gBB 2) 3 172012290467 11471889884 5813538075 12 99791 463 S218.down (qloop_seg (gBB 2) 3 172012290467 11471889884 5813538075 27 99764 487 S217.down (qloop_seg (gBB 2) 3 172012290467 11471889884 5813538075 52 99712 541 S216.down T215.down)))))))))))))))))))))))))))))))))))))))))))))))

private def ckp7 (ν2 : _) (ν3 : _) (h : caseOK 2 2 ν2 ν3 = true := by decide +kernel) :
    PLift (caseOK 2 2 ν2 ν3 = true) := ⟨h⟩

private def C244 := ckp7 67 2
private def C245 := ckp7 67 3
private def C246 := ckp7 67 4
private lemma QH247 : qsR 2 2 67 1 = true := by
  have hE : ∀ e ∈ range' 1 4, caseOK 2 2 67 e = true := by
    intro e he
    rw [mem_range'_1] at he
    obtain ⟨h1, h2⟩ := he
    interval_cases e
    exacts [(caseOK_of (q := 67) (e := 1) O243), C244.down, C245.down, C246.down]
  show (smallDiv 67 || (range' 1 4).all (fun e => caseOK 2 2 67 e)) && true = true
  rw [all_eq_true.2 hE]
  simp

private def QS248 := ckp2 69 2
private def T249 := ckp3 1 2 99461 1177 1627570041 1223443315276 614412882225
private def S250 := ckp4 1 2 1627570041 1223443315276 614412882225 17 1143
private def S251 := ckp4 1 2 1627570041 1223443315276 614412882225 103 937
private def S252 := ckp4 1 2 1627570041 1223443315276 614412882225 63 811
private def S253 := ckp4 1 2 1627570041 1223443315276 614412882225 60 691
private def S254 := ckp4 1 2 1627570041 1223443315276 614412882225 39 613
private def S255 := ckp4 1 2 1627570041 1223443315276 614412882225 21 571
private def S256 := ckp4 1 2 1627570041 1223443315276 614412882225 25 521
private def S257 := ckp4 1 2 1627570041 1223443315276 614412882225 36 449
private def S258 := ckp4 1 2 1627570041 1223443315276 614412882225 27 395
private def S259 := ckp4 1 2 1627570041 1223443315276 614412882225 32 331
private def S260 := ckp4 1 2 1627570041 1223443315276 614412882225 24 283
private def S261 := ckp4 1 2 1627570041 1223443315276 614412882225 92 99
private lemma O262 : gBB 2 99 1627570041 1223443315276 614412882225 = true :=
  gBB_succ (k := 1) (qloop_seg (gBB 1) 2 1627570041 1223443315276 614412882225 92 99908 99 S261.down (qloop_seg (gBB 1) 2 1627570041 1223443315276 614412882225 24 99884 283 S260.down (qloop_seg (gBB 1) 2 1627570041 1223443315276 614412882225 32 99852 331 S259.down (qloop_seg (gBB 1) 2 1627570041 1223443315276 614412882225 27 99825 395 S258.down (qloop_seg (gBB 1) 2 1627570041 1223443315276 614412882225 36 99789 449 S257.down (qloop_seg (gBB 1) 2 1627570041 1223443315276 614412882225 25 99764 521 S256.down (qloop_seg (gBB 1) 2 1627570041 1223443315276 614412882225 21 99743 571 S255.down (qloop_seg (gBB 1) 2 1627570041 1223443315276 614412882225 39 99704 613 S254.down (qloop_seg (gBB 1) 2 1627570041 1223443315276 614412882225 60 99644 691 S253.down (qloop_seg (gBB 1) 2 1627570041 1223443315276 614412882225 63 99581 811 S252.down (qloop_seg (gBB 1) 2 1627570041 1223443315276 614412882225 103 99478 937 S251.down (qloop_seg (gBB 1) 2 1627570041 1223443315276 614412882225 17 99461 1143 S250.down T249.down))))))))))))

private def H263 := ckp5 118686485697234 59598049575825 99 16779072 118686485697234 59598049575825
private def E264 := ckp6 97 157874293990 12484115462 6334153425 98 912673 922180
private def T265 := ckp3 1 2 99476 1153 1532760135 1298348008048 652417802775
private def S266 := ckp4 1 2 1532760135 1298348008048 652417802775 51 1051
private def S267 := ckp4 1 2 1532760135 1298348008048 652417802775 87 877
private def S268 := ckp4 1 2 1532760135 1298348008048 652417802775 72 733
private def S269 := ckp4 1 2 1532760135 1298348008048 652417802775 51 631
private def S270 := ckp4 1 2 1532760135 1298348008048 652417802775 27 577
private def S271 := ckp4 1 2 1532760135 1298348008048 652417802775 27 523
private def S272 := ckp4 1 2 1532760135 1298348008048 652417802775 37 449
private def S273 := ckp4 1 2 1532760135 1298348008048 652417802775 26 397
private def S274 := ckp4 1 2 1532760135 1298348008048 652417802775 31 335
private def S275 := ckp4 1 2 1532760135 1298348008048 652417802775 14 307
private def S276 := ckp4 1 2 1532760135 1298348008048 652417802775 18 271
private def S277 := ckp4 1 2 1532760135 1298348008048 652417802775 83 105
private lemma O278 : gBB 2 105 1532760135 1298348008048 652417802775 = true :=
  gBB_succ (k := 1) (qloop_seg (gBB 1) 2 1532760135 1298348008048 652417802775 83 99917 105 S277.down (qloop_seg (gBB 1) 2 1532760135 1298348008048 652417802775 18 99899 271 S276.down (qloop_seg (gBB 1) 2 1532760135 1298348008048 652417802775 14 99885 307 S275.down (qloop_seg (gBB 1) 2 1532760135 1298348008048 652417802775 31 99854 335 S274.down (qloop_seg (gBB 1) 2 1532760135 1298348008048 652417802775 26 99828 397 S273.down (qloop_seg (gBB 1) 2 1532760135 1298348008048 652417802775 37 99791 449 S272.down (qloop_seg (gBB 1) 2 1532760135 1298348008048 652417802775 27 99764 523 S271.down (qloop_seg (gBB 1) 2 1532760135 1298348008048 652417802775 27 99737 577 S270.down (qloop_seg (gBB 1) 2 1532760135 1298348008048 652417802775 51 99686 631 S269.down (qloop_seg (gBB 1) 2 1532760135 1298348008048 652417802775 72 99614 733 S268.down (qloop_seg (gBB 1) 2 1532760135 1298348008048 652417802775 87 99527 877 S267.down (qloop_seg (gBB 1) 2 1532760135 1298348008048 652417802775 51 99476 1051 S266.down T265.down))))))))))))

private def H279 := ckp5 133742328944406 67199033685825 105 14881166 133742328944406 67199033685825
private def E280 := ckp6 103 157874293990 12484115462 6334153425 98 1092727 1103440
private def T281 := ckp3 1 2 99526 1077 1243104677 1597966779136 804437484975
private def S282 := ckp4 1 2 1243104677 1597966779136 804437484975 97 883
private def S283 := ckp4 1 2 1243104677 1597966779136 804437484975 75 733
private def S284 := ckp4 1 2 1243104677 1597966779136 804437484975 51 631
private def S285 := ckp4 1 2 1243104677 1597966779136 804437484975 30 571
private def S286 := ckp4 1 2 1243104677 1597966779136 804437484975 42 487
private def S287 := ckp4 1 2 1243104677 1597966779136 804437484975 29 429
private def S288 := ckp4 1 2 1243104677 1597966779136 804437484975 40 349
private def S289 := ckp4 1 2 1243104677 1597966779136 804437484975 18 313
private def S290 := ckp4 1 2 1243104677 1597966779136 804437484975 15 283
private def S291 := ckp4 1 2 1243104677 1597966779136 804437484975 6 271
private def S292 := ckp4 1 2 1243104677 1597966779136 804437484975 24 223
private def S293 := ckp4 1 2 1243104677 1597966779136 804437484975 15 193
private def S294 := ckp4 1 2 1243104677 1597966779136 804437484975 32 129
private lemma O295 : gBB 2 129 1243104677 1597966779136 804437484975 = true :=
  gBB_succ (k := 1) (qloop_seg (gBB 1) 2 1243104677 1597966779136 804437484975 32 99968 129 S294.down (qloop_seg (gBB 1) 2 1243104677 1597966779136 804437484975 15 99953 193 S293.down (qloop_seg (gBB 1) 2 1243104677 1597966779136 804437484975 24 99929 223 S292.down (qloop_seg (gBB 1) 2 1243104677 1597966779136 804437484975 6 99923 271 S291.down (qloop_seg (gBB 1) 2 1243104677 1597966779136 804437484975 15 99908 283 S290.down (qloop_seg (gBB 1) 2 1243104677 1597966779136 804437484975 18 99890 313 S289.down (qloop_seg (gBB 1) 2 1243104677 1597966779136 804437484975 40 99850 349 S288.down (qloop_seg (gBB 1) 2 1243104677 1597966779136 804437484975 29 99821 429 S287.down (qloop_seg (gBB 1) 2 1243104677 1597966779136 804437484975 42 99779 487 S286.down (qloop_seg (gBB 1) 2 1243104677 1597966779136 804437484975 30 99749 571 S285.down (qloop_seg (gBB 1) 2 1243104677 1597966779136 804437484975 51 99698 631 S284.down (qloop_seg (gBB 1) 2 1243104677 1597966779136 804437484975 75 99623 733 S283.down (qloop_seg (gBB 1) 2 1243104677 1597966779136 804437484975 97 99526 883 S282.down T281.down)))))))))))))

private def H296 := ckp5 202954265065734 102163560591825 129 9788225 202954265065734 102163560591825
private def E297 := ckp6 127 157874293990 12484115462 6334153425 98 2048383 2064640
private def T298 := ckp3 1 2 99569 1015 1045525125 1897585550224 956457167175
private def S299 := ckp4 1 2 1045525125 1897585550224 956457167175 24 967
private def S300 := ckp4 1 2 1045525125 1897585550224 956457167175 108 751
private def S301 := ckp4 1 2 1045525125 1897585550224 956457167175 60 631
private def S302 := ckp4 1 2 1045525125 1897585550224 956457167175 30 571
private def S303 := ckp4 1 2 1045525125 1897585550224 956457167175 46 479
private def S304 := ckp4 1 2 1045525125 1897585550224 956457167175 29 421
private def S305 := ckp4 1 2 1045525125 1897585550224 956457167175 42 337
private def S306 := ckp4 1 2 1045525125 1897585550224 956457167175 15 307
private def S307 := ckp4 1 2 1045525125 1897585550224 956457167175 15 277
private def S308 := ckp4 1 2 1045525125 1897585550224 956457167175 18 241
private def S309 := ckp4 1 2 1045525125 1897585550224 956457167175 15 211
private def S310 := ckp4 1 2 1045525125 1897585550224 956457167175 15 181
private def S311 := ckp4 1 2 1045525125 1897585550224 956457167175 14 153
private lemma O312 : gBB 2 153 1045525125 1897585550224 956457167175 = true :=
  gBB_succ (k := 1) (qloop_seg (gBB 1) 2 1045525125 1897585550224 956457167175 14 99986 153 S311.down (qloop_seg (gBB 1) 2 1045525125 1897585550224 956457167175 15 99971 181 S310.down (qloop_seg (gBB 1) 2 1045525125 1897585550224 956457167175 15 99956 211 S309.down (qloop_seg (gBB 1) 2 1045525125 1897585550224 956457167175 18 99938 241 S308.down (qloop_seg (gBB 1) 2 1045525125 1897585550224 956457167175 15 99923 277 S307.down (qloop_seg (gBB 1) 2 1045525125 1897585550224 956457167175 15 99908 307 S306.down (qloop_seg (gBB 1) 2 1045525125 1897585550224 956457167175 42 99866 337 S305.down (qloop_seg (gBB 1) 2 1045525125 1897585550224 956457167175 29 99837 421 S304.down (qloop_seg (gBB 1) 2 1045525125 1897585550224 956457167175 46 99791 479 S303.down (qloop_seg (gBB 1) 2 1045525125 1897585550224 956457167175 30 99761 571 S302.down (qloop_seg (gBB 1) 2 1045525125 1897585550224 956457167175 60 99701 631 S301.down (qloop_seg (gBB 1) 2 1045525125 1897585550224 956457167175 108 99593 751 S300.down (qloop_seg (gBB 1) 2 1045525125 1897585550224 956457167175 24 99569 967 S299.down T298.down)))))))))))))

private def H313 := ckp5 286547902199286 144425032243425 153 6924007 286547902199286 144425032243425
private def E314 := ckp6 151 157874293990 12484115462 6334153425 98 3442951 3465904
private def T315 := ckp3 1 2 99578 1003 1005568751 1972490242996 994462087725
private def S316 := ckp4 1 2 1005568751 1972490242996 994462087725 71 861
private def S317 := ckp4 1 2 1005568751 1972490242996 994462087725 85 691
private def S318 := ckp4 1 2 1005568751 1972490242996 994462087725 53 585
private def S319 := ckp4 1 2 1005568751 1972490242996 994462087725 38 509
private def S320 := ckp4 1 2 1005568751 1972490242996 994462087725 38 433
private def S321 := ckp4 1 2 1005568751 1972490242996 994462087725 36 361
private def S322 := ckp4 1 2 1005568751 1972490242996 994462087725 35 291
private def S323 := ckp4 1 2 1005568751 1972490242996 994462087725 10 271
private def S324 := ckp4 1 2 1005568751 1972490242996 994462087725 24 223
private def S325 := ckp4 1 2 1005568751 1972490242996 994462087725 15 193
private def S326 := ckp4 1 2 1005568751 1972490242996 994462087725 17 159
private lemma O327 : gBB 2 159 1005568751 1972490242996 994462087725 = true :=
  gBB_succ (k := 1) (qloop_seg (gBB 1) 2 1005568751 1972490242996 994462087725 17 99983 159 S326.down (qloop_seg (gBB 1) 2 1005568751 1972490242996 994462087725 15 99968 193 S325.down (qloop_seg (gBB 1) 2 1005568751 1972490242996 994462087725 24 99944 223 S324.down (qloop_seg (gBB 1) 2 1005568751 1972490242996 994462087725 10 99934 271 S323.down (qloop_seg (gBB 1) 2 1005568751 1972490242996 994462087725 35 99899 291 S322.down (qloop_seg (gBB 1) 2 1005568751 1972490242996 994462087725 36 99863 361 S321.down (qloop_seg (gBB 1) 2 1005568751 1972490242996 994462087725 38 99825 433 S320.down (qloop_seg (gBB 1) 2 1005568751 1972490242996 994462087725 38 99787 509 S319.down (qloop_seg (gBB 1) 2 1005568751 1972490242996 994462087725 53 99734 585 S318.down (qloop_seg (gBB 1) 2 1005568751 1972490242996 994462087725 85 99649 691 S317.down (qloop_seg (gBB 1) 2 1005568751 1972490242996 994462087725 71 99578 861 S316.down T315.down)))))))))))

private def H328 := ckp5 309693452265834 156130547772825 159 6404896 309693452265834 156130547772825
private def E329 := ckp6 157 157874293990 12484115462 6334153425 98 3869893 3894700
private def T330 := ckp3 1 2 99587 991 968553950 2047394935768 1032467008275
private def S331 := ckp4 1 2 968553950 2047394935768 1032467008275 57 877
private def S332 := ckp4 1 2 968553950 2047394935768 1032467008275 93 691
private def S333 := ckp4 1 2 968553950 2047394935768 1032467008275 45 601
private def S334 := ckp4 1 2 968553950 2047394935768 1032467008275 39 523
private def S335 := ckp4 1 2 968553950 2047394935768 1032467008275 45 433
private def S336 := ckp4 1 2 968553950 2047394935768 1032467008275 30 373
private def S337 := ckp4 1 2 968553950 2047394935768 1032467008275 30 313
private def S338 := ckp4 1 2 968553950 2047394935768 1032467008275 18 277
private def S339 := ckp4 1 2 968553950 2047394935768 1032467008275 18 241
private def S340 := ckp4 1 2 968553950 2047394935768 1032467008275 15 211
private def S341 := ckp4 1 2 968553950 2047394935768 1032467008275 23 165
private lemma O342 : gBB 2 165 968553950 2047394935768 1032467008275 = true :=
  gBB_succ (k := 1) (qloop_seg (gBB 1) 2 968553950 2047394935768 1032467008275 23 99977 165 S341.down (qloop_seg (gBB 1) 2 968553950 2047394935768 1032467008275 15 99962 211 S340.down (qloop_seg (gBB 1) 2 968553950 2047394935768 1032467008275 18 99944 241 S339.down (qloop_seg (gBB 1) 2 968553950 2047394935768 1032467008275 18 99926 277 S338.down (qloop_seg (gBB 1) 2 968553950 2047394935768 1032467008275 30 99896 313 S337.down (qloop_seg (gBB 1) 2 968553950 2047394935768 1032467008275 30 99866 373 S336.down (qloop_seg (gBB 1) 2 968553950 2047394935768 1032467008275 45 99821 433 S335.down (qloop_seg (gBB 1) 2 968553950 2047394935768 1032467008275 39 99782 523 S334.down (qloop_seg (gBB 1) 2 968553950 2047394935768 1032467008275 45 99737 601 S333.down (qloop_seg (gBB 1) 2 968553950 2047394935768 1032467008275 93 99644 691 S332.down (qloop_seg (gBB 1) 2 968553950 2047394935768 1032467008275 57 99587 877 S331.down T330.down)))))))))))

private def H343 := ckp5 333737858645646 168292122348825 165 5942048 333737858645646 168292122348825
private def E344 := ckp6 163 157874293990 12484115462 6334153425 98 4330747 4357480
private def T345 := ckp3 1 2 99613 957 872233668 2272109014084 1146481769925
private def S346 := ckp4 1 2 872233668 2272109014084 1146481769925 48 861
private def S347 := ckp4 1 2 872233668 2272109014084 1146481769925 94 673
private def S348 := ckp4 1 2 872233668 2272109014084 1146481769925 48 577
private def S349 := ckp4 1 2 872233668 2272109014084 1146481769925 45 487
private def S350 := ckp4 1 2 872233668 2272109014084 1146481769925 33 421
private def S351 := ckp4 1 2 872233668 2272109014084 1146481769925 42 337
private def S352 := ckp4 1 2 872233668 2272109014084 1146481769925 15 307
private def S353 := ckp4 1 2 872233668 2272109014084 1146481769925 18 271
private def S354 := ckp4 1 2 872233668 2272109014084 1146481769925 24 223
private def S355 := ckp4 1 2 872233668 2272109014084 1146481769925 20 183
private lemma O356 : gBB 2 183 872233668 2272109014084 1146481769925 = true :=
  gBB_succ (k := 1) (qloop_seg (gBB 1) 2 872233668 2272109014084 1146481769925 20 99980 183 S355.down (qloop_seg (gBB 1) 2 872233668 2272109014084 1146481769925 24 99956 223 S354.down (qloop_seg (gBB 1) 2 872233668 2272109014084 1146481769925 18 99938 271 S353.down (qloop_seg (gBB 1) 2 872233668 2272109014084 1146481769925 15 99923 307 S352.down (qloop_seg (gBB 1) 2 872233668 2272109014084 1146481769925 42 99881 337 S351.down (qloop_seg (gBB 1) 2 872233668 2272109014084 1146481769925 33 99848 421 S350.down (qloop_seg (gBB 1) 2 872233668 2272109014084 1146481769925 45 99803 487 S349.down (qloop_seg (gBB 1) 2 872233668 2272109014084 1146481769925 48 99755 577 S348.down (qloop_seg (gBB 1) 2 872233668 2272109014084 1146481769925 94 99661 673 S347.down (qloop_seg (gBB 1) 2 872233668 2272109014084 1146481769925 48 99613 861 S346.down T345.down))))))))))

private def E357 := ckp6 181 157874293990 12484115462 6334153425 99 32761 32943
private def T358 := ckp3 1 2 99629 937 818001523 2421918399628 1222491611025
private def S359 := ckp4 1 2 818001523 2421918399628 1222491611025 42 853
private def S360 := ckp4 1 2 818001523 2421918399628 1222491611025 96 661
private def S361 := ckp4 1 2 818001523 2421918399628 1222491611025 52 557
private def S362 := ckp4 1 2 818001523 2421918399628 1222491611025 47 463
private def S363 := ckp4 1 2 818001523 2421918399628 1222491611025 33 397
private def S364 := ckp4 1 2 818001523 2421918399628 1222491611025 33 331
private def S365 := ckp4 1 2 818001523 2421918399628 1222491611025 24 283
private def S366 := ckp4 1 2 818001523 2421918399628 1222491611025 21 241
private def S367 := ckp4 1 2 818001523 2421918399628 1222491611025 23 195
private lemma O368 : gBB 2 195 818001523 2421918399628 1222491611025 = true :=
  gBB_succ (k := 1) (qloop_seg (gBB 1) 2 818001523 2421918399628 1222491611025 23 99977 195 S367.down (qloop_seg (gBB 1) 2 818001523 2421918399628 1222491611025 21 99956 241 S366.down (qloop_seg (gBB 1) 2 818001523 2421918399628 1222491611025 24 99932 283 S365.down (qloop_seg (gBB 1) 2 818001523 2421918399628 1222491611025 33 99899 331 S364.down (qloop_seg (gBB 1) 2 818001523 2421918399628 1222491611025 33 99866 397 S363.down (qloop_seg (gBB 1) 2 818001523 2421918399628 1222491611025 47 99819 463 S362.down (qloop_seg (gBB 1) 2 818001523 2421918399628 1222491611025 52 99767 557 S361.down (qloop_seg (gBB 1) 2 818001523 2421918399628 1222491611025 96 99671 661 S360.down (qloop_seg (gBB 1) 2 818001523 2421918399628 1222491611025 42 99629 853 S359.down T358.down)))))))))

private def E369 := ckp6 193 157874293990 12484115462 6334153425 99 37249 37443
private def T370 := ckp3 1 2 99652 909 748219402 2646632477944 1336506372675
private def S371 := ckp4 1 2 748219402 2646632477944 1336506372675 20 869
private def S372 := ckp4 1 2 748219402 2646632477944 1336506372675 109 651
private def S373 := ckp4 1 2 748219402 2646632477944 1336506372675 52 547
private def S374 := ckp4 1 2 748219402 2646632477944 1336506372675 45 457
private def S375 := ckp4 1 2 748219402 2646632477944 1336506372675 58 341
private def S376 := ckp4 1 2 748219402 2646632477944 1336506372675 17 307
private def S377 := ckp4 1 2 748219402 2646632477944 1336506372675 18 271
private def S378 := ckp4 1 2 748219402 2646632477944 1336506372675 29 213
private lemma O379 : gBB 2 213 748219402 2646632477944 1336506372675 = true :=
  gBB_succ (k := 1) (qloop_seg (gBB 1) 2 748219402 2646632477944 1336506372675 29 99971 213 S378.down (qloop_seg (gBB 1) 2 748219402 2646632477944 1336506372675 18 99953 271 S377.down (qloop_seg (gBB 1) 2 748219402 2646632477944 1336506372675 17 99936 307 S376.down (qloop_seg (gBB 1) 2 748219402 2646632477944 1336506372675 58 99878 341 S375.down (qloop_seg (gBB 1) 2 748219402 2646632477944 1336506372675 45 99833 457 S374.down (qloop_seg (gBB 1) 2 748219402 2646632477944 1336506372675 52 99781 547 S373.down (qloop_seg (gBB 1) 2 748219402 2646632477944 1336506372675 109 99672 651 S372.down (qloop_seg (gBB 1) 2 748219402 2646632477944 1336506372675 20 99652 869 S371.down T370.down))))))))

private def E380 := ckp6 211 157874293990 12484115462 6334153425 99 44521 44733
private def T381 := ckp3 1 2 99666 893 707956475 2796441863488 1412516213775
private def S382 := ckp4 1 2 707956475 2796441863488 1412516213775 101 691
private def S383 := ckp4 1 2 707956475 2796441863488 1412516213775 60 571
private def S384 := ckp4 1 2 707956475 2796441863488 1412516213775 54 463
private def S385 := ckp4 1 2 707956475 2796441863488 1412516213775 33 397
private def S386 := ckp4 1 2 707956475 2796441863488 1412516213775 33 331
private def S387 := ckp4 1 2 707956475 2796441863488 1412516213775 24 283
private def S388 := ckp4 1 2 707956475 2796441863488 1412516213775 29 225
private lemma O389 : gBB 2 225 707956475 2796441863488 1412516213775 = true :=
  gBB_succ (k := 1) (qloop_seg (gBB 1) 2 707956475 2796441863488 1412516213775 29 99971 225 S388.down (qloop_seg (gBB 1) 2 707956475 2796441863488 1412516213775 24 99947 283 S387.down (qloop_seg (gBB 1) 2 707956475 2796441863488 1412516213775 33 99914 331 S386.down (qloop_seg (gBB 1) 2 707956475 2796441863488 1412516213775 33 99881 397 S385.down (qloop_seg (gBB 1) 2 707956475 2796441863488 1412516213775 54 99827 463 S384.down (qloop_seg (gBB 1) 2 707956475 2796441863488 1412516213775 60 99767 571 S383.down (qloop_seg (gBB 1) 2 707956475 2796441863488 1412516213775 101 99666 691 S382.down T381.down)))))))

private def E390 := ckp6 223 157874293990 12484115462 6334153425 99 49729 49953
private def T391 := ckp3 1 2 99687 869 655080058 3021155941804 1526530975425
private def S392 := ckp4 1 2 655080058 3021155941804 1526530975425 100 669
private def S393 := ckp4 1 2 655080058 3021155941804 1526530975425 61 547
private def S394 := ckp4 1 2 655080058 3021155941804 1526530975425 45 457
private def S395 := ckp4 1 2 655080058 3021155941804 1526530975425 49 359
private def S396 := ckp4 1 2 655080058 3021155941804 1526530975425 26 307
private def S397 := ckp4 1 2 655080058 3021155941804 1526530975425 32 243
private lemma O398 : gBB 2 243 655080058 3021155941804 1526530975425 = true :=
  gBB_succ (k := 1) (qloop_seg (gBB 1) 2 655080058 3021155941804 1526530975425 32 99968 243 S397.down (qloop_seg (gBB 1) 2 655080058 3021155941804 1526530975425 26 99942 307 S396.down (qloop_seg (gBB 1) 2 655080058 3021155941804 1526530975425 49 99893 359 S395.down (qloop_seg (gBB 1) 2 655080058 3021155941804 1526530975425 45 99848 457 S394.down (qloop_seg (gBB 1) 2 655080058 3021155941804 1526530975425 61 99787 547 S393.down (qloop_seg (gBB 1) 2 655080058 3021155941804 1526530975425 100 99687 669 S392.down T391.down))))))

private def E399 := ckp6 241 157874293990 12484115462 6334153425 99 58081 58323
private def T400 := ckp3 1 2 99718 837 582561970 3395679405664 1716555578175
private def S401 := ckp4 1 2 582561970 3395679405664 1716555578175 88 661
private def S402 := ckp4 1 2 582561970 3395679405664 1716555578175 69 523
private def S403 := ckp4 1 2 582561970 3395679405664 1716555578175 51 421
private def S404 := ckp4 1 2 582561970 3395679405664 1716555578175 50 321
private def S405 := ckp4 1 2 582561970 3395679405664 1716555578175 24 273
private lemma O406 : gBB 2 273 582561970 3395679405664 1716555578175 = true :=
  gBB_succ (k := 1) (qloop_seg (gBB 1) 2 582561970 3395679405664 1716555578175 24 99976 273 S405.down (qloop_seg (gBB 1) 2 582561970 3395679405664 1716555578175 50 99926 321 S404.down (qloop_seg (gBB 1) 2 582561970 3395679405664 1716555578175 51 99875 421 S403.down (qloop_seg (gBB 1) 2 582561970 3395679405664 1716555578175 69 99806 523 S402.down (qloop_seg (gBB 1) 2 582561970 3395679405664 1716555578175 88 99718 661 S401.down T400.down)))))

private def E407 := ckp6 271 157874293990 12484115462 6334153425 99 73441 73713
private def T408 := ckp3 1 2 99724 831 569943299 3470584098436 1754560498725
private def S409 := ckp4 1 2 569943299 3470584098436 1754560498725 82 667
private def S410 := ckp4 1 2 569943299 3470584098436 1754560498725 63 541
private def S411 := ckp4 1 2 569943299 3470584098436 1754560498725 54 433
private def S412 := ckp4 1 2 569943299 3470584098436 1754560498725 48 337
private def S413 := ckp4 1 2 569943299 3470584098436 1754560498725 29 279
private lemma O414 : gBB 2 279 569943299 3470584098436 1754560498725 = true :=
  gBB_succ (k := 1) (qloop_seg (gBB 1) 2 569943299 3470584098436 1754560498725 29 99971 279 S413.down (qloop_seg (gBB 1) 2 569943299 3470584098436 1754560498725 48 99923 337 S412.down (qloop_seg (gBB 1) 2 569943299 3470584098436 1754560498725 54 99869 433 S411.down (qloop_seg (gBB 1) 2 569943299 3470584098436 1754560498725 63 99806 541 S410.down (qloop_seg (gBB 1) 2 569943299 3470584098436 1754560498725 82 99724 667 S409.down T408.down)))))

private def E415 := ckp6 277 157874293990 12484115462 6334153425 99 76729 77007
private def T416 := ckp3 1 2 99730 825 557859696 3545488791208 1792565419275
private def S417 := ckp4 1 2 557859696 3545488791208 1792565419275 46 733
private def S418 := ckp4 1 2 557859696 3545488791208 1792565419275 81 571
private def S419 := ckp4 1 2 557859696 3545488791208 1792565419275 57 457
private def S420 := ckp4 1 2 557859696 3545488791208 1792565419275 46 365
private def S421 := ckp4 1 2 557859696 3545488791208 1792565419275 40 285
private lemma O422 : gBB 2 285 557859696 3545488791208 1792565419275 = true :=
  gBB_succ (k := 1) (qloop_seg (gBB 1) 2 557859696 3545488791208 1792565419275 40 99960 285 S421.down (qloop_seg (gBB 1) 2 557859696 3545488791208 1792565419275 46 99914 365 S420.down (qloop_seg (gBB 1) 2 557859696 3545488791208 1792565419275 57 99857 457 S419.down (qloop_seg (gBB 1) 2 557859696 3545488791208 1792565419275 81 99776 571 S418.down (qloop_seg (gBB 1) 2 557859696 3545488791208 1792565419275 46 99730 733 S417.down T416.down)))))

private def E423 := ckp6 283 157874293990 12484115462 6334153425 99 80089 80373
private def T424 := ckp3 1 2 99753 803 514248514 3845107562296 1944585101475
private def S425 := ckp4 1 2 514248514 3845107562296 1944585101475 71 661
private def S426 := ckp4 1 2 514248514 3845107562296 1944585101475 84 493
private def S427 := ckp4 1 2 514248514 3845107562296 1944585101475 48 397
private def S428 := ckp4 1 2 514248514 3845107562296 1944585101475 44 309
private lemma O429 : gBB 2 309 514248514 3845107562296 1944585101475 = true :=
  gBB_succ (k := 1) (qloop_seg (gBB 1) 2 514248514 3845107562296 1944585101475 44 99956 309 S428.down (qloop_seg (gBB 1) 2 514248514 3845107562296 1944585101475 48 99908 397 S427.down (qloop_seg (gBB 1) 2 514248514 3845107562296 1944585101475 84 99824 493 S426.down (qloop_seg (gBB 1) 2 514248514 3845107562296 1944585101475 71 99753 661 S425.down T424.down))))

private def E430 := ckp6 307 157874293990 12484115462 6334153425 99 94249 94557
private def T431 := ckp3 1 2 99759 797 504390715 3920012255068 1982590022025
private def S432 := ckp4 1 2 504390715 3920012255068 1982590022025 55 687
private def S433 := ckp4 1 2 504390715 3920012255068 1982590022025 74 539
private def S434 := ckp4 1 2 504390715 3920012255068 1982590022025 59 421
private def S435 := ckp4 1 2 504390715 3920012255068 1982590022025 53 315
private lemma O436 : gBB 2 315 504390715 3920012255068 1982590022025 = true :=
  gBB_succ (k := 1) (qloop_seg (gBB 1) 2 504390715 3920012255068 1982590022025 53 99947 315 S435.down (qloop_seg (gBB 1) 2 504390715 3920012255068 1982590022025 59 99888 421 S434.down (qloop_seg (gBB 1) 2 504390715 3920012255068 1982590022025 74 99814 539 S433.down (qloop_seg (gBB 1) 2 504390715 3920012255068 1982590022025 55 99759 687 S432.down T431.down))))

private def E437 := ckp6 313 157874293990 12484115462 6334153425 99 97969 98283
private def T438 := ckp3 1 2 99775 783 476961613 4144726333384 2096604783675
private def S439 := ckp4 1 2 476961613 4144726333384 2096604783675 103 577
private def S440 := ckp4 1 2 476961613 4144726333384 2096604783675 65 447
private def S441 := ckp4 1 2 476961613 4144726333384 2096604783675 57 333
private lemma O442 : gBB 2 333 476961613 4144726333384 2096604783675 = true :=
  gBB_succ (k := 1) (qloop_seg (gBB 1) 2 476961613 4144726333384 2096604783675 57 99943 333 S441.down (qloop_seg (gBB 1) 2 476961613 4144726333384 2096604783675 65 99878 447 S440.down (qloop_seg (gBB 1) 2 476961613 4144726333384 2096604783675 103 99775 577 S439.down T438.down)))

private def E443 := ckp6 331 157874293990 12484115462 6334153425 99 109561 109893
private def T444 := ckp3 1 2 99781 777 468469715 4219631026156 2134609704225
private def S445 := ckp4 1 2 468469715 4219631026156 2134609704225 85 607
private def S446 := ckp4 1 2 468469715 4219631026156 2134609704225 72 463
private def S447 := ckp4 1 2 468469715 4219631026156 2134609704225 62 339
private lemma O448 : gBB 2 339 468469715 4219631026156 2134609704225 = true :=
  gBB_succ (k := 1) (qloop_seg (gBB 1) 2 468469715 4219631026156 2134609704225 62 99938 339 S447.down (qloop_seg (gBB 1) 2 468469715 4219631026156 2134609704225 72 99866 463 S446.down (qloop_seg (gBB 1) 2 468469715 4219631026156 2134609704225 85 99781 607 S445.down T444.down)))

private def E449 := ckp6 337 157874293990 12484115462 6334153425 99 113569 113907
private def T450 := ckp3 1 2 99812 751 423255479 4669059182788 2362639227525
private def S451 := ckp4 1 2 423255479 4669059182788 2362639227525 34 683
private def S452 := ckp4 1 2 423255479 4669059182788 2362639227525 86 511
private def S453 := ckp4 1 2 423255479 4669059182788 2362639227525 68 375
private lemma O454 : gBB 2 375 423255479 4669059182788 2362639227525 = true :=
  gBB_succ (k := 1) (qloop_seg (gBB 1) 2 423255479 4669059182788 2362639227525 68 99932 375 S453.down (qloop_seg (gBB 1) 2 423255479 4669059182788 2362639227525 86 99846 511 S452.down (qloop_seg (gBB 1) 2 423255479 4669059182788 2362639227525 34 99812 683 S451.down T450.down)))

private def E455 := ckp6 373 157874293990 12484115462 6334153425 99 139129 139503
private def T456 := ckp3 1 2 99831 737 397668246 4968677953876 2514658909725
private def S457 := ckp4 1 2 397668246 4968677953876 2514658909725 98 541
private def S458 := ckp4 1 2 397668246 4968677953876 2514658909725 71 399
private lemma O459 : gBB 2 399 397668246 4968677953876 2514658909725 = true :=
  gBB_succ (k := 1) (qloop_seg (gBB 1) 2 397668246 4968677953876 2514658909725 71 99929 399 S458.down (qloop_seg (gBB 1) 2 397668246 4968677953876 2514658909725 98 99831 541 S457.down T456.down))

private def E460 := ckp6 397 157874293990 12484115462 6334153425 99 157609 158007
private def T461 := ckp3 2 3 99722 631 157874293990 12484115462 6334153425
private def S462 := ckp4 2 3 157874293990 12484115462 6334153425 15 601
private def S463 := ckp4 2 3 157874293990 12484115462 6334153425 46 509
private def S464 := ckp4 2 3 157874293990 12484115462 6334153425 23 463
private def S465 := ckp4 2 3 157874293990 12484115462 6334153425 3 457
private def S466 := ckp4 2 3 157874293990 12484115462 6334153425 12 433
private def S467 := ckp4 2 3 157874293990 12484115462 6334153425 17 399
private def S468 := ckp4 2 3 157874293990 12484115462 6334153425 11 375
private def S469 := ckp4 2 3 157874293990 12484115462 6334153425 17 339
private def S470 := ckp4 2 3 157874293990 12484115462 6334153425 2 333
private def S471 := ckp4 2 3 157874293990 12484115462 6334153425 8 315
private def S472 := ckp4 2 3 157874293990 12484115462 6334153425 2 309
private def S473 := ckp4 2 3 157874293990 12484115462 6334153425 11 285
private def S474 := ckp4 2 3 157874293990 12484115462 6334153425 2 279
private def S475 := ckp4 2 3 157874293990 12484115462 6334153425 2 273
private def S476 := ckp4 2 3 157874293990 12484115462 6334153425 14 243
private def S477 := ckp4 2 3 157874293990 12484115462 6334153425 8 225
private def S478 := ckp4 2 3 157874293990 12484115462 6334153425 5 213
private def S479 := ckp4 2 3 157874293990 12484115462 6334153425 8 195
private def S480 := ckp4 2 3 157874293990 12484115462 6334153425 5 183
private def S481 := ckp4 2 3 157874293990 12484115462 6334153425 8 165
private def S482 := ckp4 2 3 157874293990 12484115462 6334153425 2 159
private def S483 := ckp4 2 3 157874293990 12484115462 6334153425 2 153
private def S484 := ckp4 2 3 157874293990 12484115462 6334153425 11 129
private def S485 := ckp4 2 3 157874293990 12484115462 6334153425 11 105
private def S486 := ckp4 2 3 157874293990 12484115462 6334153425 2 99
private def S487 := ckp4 2 3 157874293990 12484115462 6334153425 11 75
private lemma O488 : gBB 3 75 157874293990 12484115462 6334153425 = true :=
  gBB_succ (k := 2) (qloop_seg (gBB 2) 3 157874293990 12484115462 6334153425 11 99989 75 S487.down (qloop_seg (gBB 2) 3 157874293990 12484115462 6334153425 1 99988 97 (seg_one1 (rec := (gBB 2)) (j := 3) (cap := 157874293990) (num := 12484115462) (den := 6334153425) (q := 97) (eloop_cons (rec := (gBB 2)) (j := 3) (q := 97) (cap := 157874293990) (num := 12484115462) (den := 6334153425) (n := 99) (pw := 97) (s := 98) (rec_ok (a := gtest 1223443315276 614412882225) O262) (eloop_cons (rec := (gBB 2)) (j := 3) (q := 97) (cap := 157874293990) (num := 12484115462) (den := 6334153425) (n := 98) (pw := 9409) (s := 9507) H263.down E264.down))) (qloop_seg (gBB 2) 3 157874293990 12484115462 6334153425 2 99986 99 S486.down (qloop_seg (gBB 2) 3 157874293990 12484115462 6334153425 1 99985 103 (seg_one1 (rec := (gBB 2)) (j := 3) (cap := 157874293990) (num := 12484115462) (den := 6334153425) (q := 103) (eloop_cons (rec := (gBB 2)) (j := 3) (q := 103) (cap := 157874293990) (num := 12484115462) (den := 6334153425) (n := 99) (pw := 103) (s := 104) (rec_ok (a := gtest 1298348008048 652417802775) O278) (eloop_cons (rec := (gBB 2)) (j := 3) (q := 103) (cap := 157874293990) (num := 12484115462) (den := 6334153425) (n := 98) (pw := 10609) (s := 10713) H279.down E280.down))) (qloop_seg (gBB 2) 3 157874293990 12484115462 6334153425 11 99974 105 S485.down (qloop_seg (gBB 2) 3 157874293990 12484115462 6334153425 1 99973 127 (seg_one1 (rec := (gBB 2)) (j := 3) (cap := 157874293990) (num := 12484115462) (den := 6334153425) (q := 127) (eloop_cons (rec := (gBB 2)) (j := 3) (q := 127) (cap := 157874293990) (num := 12484115462) (den := 6334153425) (n := 99) (pw := 127) (s := 128) (rec_ok (a := gtest 1597966779136 804437484975) O295) (eloop_cons (rec := (gBB 2)) (j := 3) (q := 127) (cap := 157874293990) (num := 12484115462) (den := 6334153425) (n := 98) (pw := 16129) (s := 16257) H296.down E297.down))) (qloop_seg (gBB 2) 3 157874293990 12484115462 6334153425 11 99962 129 S484.down (qloop_seg (gBB 2) 3 157874293990 12484115462 6334153425 1 99961 151 (seg_one1 (rec := (gBB 2)) (j := 3) (cap := 157874293990) (num := 12484115462) (den := 6334153425) (q := 151) (eloop_cons (rec := (gBB 2)) (j := 3) (q := 151) (cap := 157874293990) (num := 12484115462) (den := 6334153425) (n := 99) (pw := 151) (s := 152) (rec_ok (a := gtest 1897585550224 956457167175) O312) (eloop_cons (rec := (gBB 2)) (j := 3) (q := 151) (cap := 157874293990) (num := 12484115462) (den := 6334153425) (n := 98) (pw := 22801) (s := 22953) H313.down E314.down))) (qloop_seg (gBB 2) 3 157874293990 12484115462 6334153425 2 99959 153 S483.down (qloop_seg (gBB 2) 3 157874293990 12484115462 6334153425 1 99958 157 (seg_one1 (rec := (gBB 2)) (j := 3) (cap := 157874293990) (num := 12484115462) (den := 6334153425) (q := 157) (eloop_cons (rec := (gBB 2)) (j := 3) (q := 157) (cap := 157874293990) (num := 12484115462) (den := 6334153425) (n := 99) (pw := 157) (s := 158) (rec_ok (a := gtest 1972490242996 994462087725) O327) (eloop_cons (rec := (gBB 2)) (j := 3) (q := 157) (cap := 157874293990) (num := 12484115462) (den := 6334153425) (n := 98) (pw := 24649) (s := 24807) H328.down E329.down))) (qloop_seg (gBB 2) 3 157874293990 12484115462 6334153425 2 99956 159 S482.down (qloop_seg (gBB 2) 3 157874293990 12484115462 6334153425 1 99955 163 (seg_one1 (rec := (gBB 2)) (j := 3) (cap := 157874293990) (num := 12484115462) (den := 6334153425) (q := 163) (eloop_cons (rec := (gBB 2)) (j := 3) (q := 163) (cap := 157874293990) (num := 12484115462) (den := 6334153425) (n := 99) (pw := 163) (s := 164) (rec_ok (a := gtest 2047394935768 1032467008275) O342) (eloop_cons (rec := (gBB 2)) (j := 3) (q := 163) (cap := 157874293990) (num := 12484115462) (den := 6334153425) (n := 98) (pw := 26569) (s := 26733) H343.down E344.down))) (qloop_seg (gBB 2) 3 157874293990 12484115462 6334153425 8 99947 165 S481.down (qloop_seg (gBB 2) 3 157874293990 12484115462 6334153425 1 99946 181 (seg_one1 (rec := (gBB 2)) (j := 3) (cap := 157874293990) (num := 12484115462) (den := 6334153425) (q := 181) (eloop_cons (rec := (gBB 2)) (j := 3) (q := 181) (cap := 157874293990) (num := 12484115462) (den := 6334153425) (n := 99) (pw := 181) (s := 182) (rec_ok (a := gtest 2272109014084 1146481769925) O356) E357.down)) (qloop_seg (gBB 2) 3 157874293990 12484115462 6334153425 5 99941 183 S480.down (qloop_seg (gBB 2) 3 157874293990 12484115462 6334153425 1 99940 193 (seg_one1 (rec := (gBB 2)) (j := 3) (cap := 157874293990) (num := 12484115462) (den := 6334153425) (q := 193) (eloop_cons (rec := (gBB 2)) (j := 3) (q := 193) (cap := 157874293990) (num := 12484115462) (den := 6334153425) (n := 99) (pw := 193) (s := 194) (rec_ok (a := gtest 2421918399628 1222491611025) O368) E369.down)) (qloop_seg (gBB 2) 3 157874293990 12484115462 6334153425 8 99932 195 S479.down (qloop_seg (gBB 2) 3 157874293990 12484115462 6334153425 1 99931 211 (seg_one1 (rec := (gBB 2)) (j := 3) (cap := 157874293990) (num := 12484115462) (den := 6334153425) (q := 211) (eloop_cons (rec := (gBB 2)) (j := 3) (q := 211) (cap := 157874293990) (num := 12484115462) (den := 6334153425) (n := 99) (pw := 211) (s := 212) (rec_ok (a := gtest 2646632477944 1336506372675) O379) E380.down)) (qloop_seg (gBB 2) 3 157874293990 12484115462 6334153425 5 99926 213 S478.down (qloop_seg (gBB 2) 3 157874293990 12484115462 6334153425 1 99925 223 (seg_one1 (rec := (gBB 2)) (j := 3) (cap := 157874293990) (num := 12484115462) (den := 6334153425) (q := 223) (eloop_cons (rec := (gBB 2)) (j := 3) (q := 223) (cap := 157874293990) (num := 12484115462) (den := 6334153425) (n := 99) (pw := 223) (s := 224) (rec_ok (a := gtest 2796441863488 1412516213775) O389) E390.down)) (qloop_seg (gBB 2) 3 157874293990 12484115462 6334153425 8 99917 225 S477.down (qloop_seg (gBB 2) 3 157874293990 12484115462 6334153425 1 99916 241 (seg_one1 (rec := (gBB 2)) (j := 3) (cap := 157874293990) (num := 12484115462) (den := 6334153425) (q := 241) (eloop_cons (rec := (gBB 2)) (j := 3) (q := 241) (cap := 157874293990) (num := 12484115462) (den := 6334153425) (n := 99) (pw := 241) (s := 242) (rec_ok (a := gtest 3021155941804 1526530975425) O398) E399.down)) (qloop_seg (gBB 2) 3 157874293990 12484115462 6334153425 14 99902 243 S476.down (qloop_seg (gBB 2) 3 157874293990 12484115462 6334153425 1 99901 271 (seg_one1 (rec := (gBB 2)) (j := 3) (cap := 157874293990) (num := 12484115462) (den := 6334153425) (q := 271) (eloop_cons (rec := (gBB 2)) (j := 3) (q := 271) (cap := 157874293990) (num := 12484115462) (den := 6334153425) (n := 99) (pw := 271) (s := 272) (rec_ok (a := gtest 3395679405664 1716555578175) O406) E407.down)) (qloop_seg (gBB 2) 3 157874293990 12484115462 6334153425 2 99899 273 S475.down (qloop_seg (gBB 2) 3 157874293990 12484115462 6334153425 1 99898 277 (seg_one1 (rec := (gBB 2)) (j := 3) (cap := 157874293990) (num := 12484115462) (den := 6334153425) (q := 277) (eloop_cons (rec := (gBB 2)) (j := 3) (q := 277) (cap := 157874293990) (num := 12484115462) (den := 6334153425) (n := 99) (pw := 277) (s := 278) (rec_ok (a := gtest 3470584098436 1754560498725) O414) E415.down)) (qloop_seg (gBB 2) 3 157874293990 12484115462 6334153425 2 99896 279 S474.down (qloop_seg (gBB 2) 3 157874293990 12484115462 6334153425 1 99895 283 (seg_one1 (rec := (gBB 2)) (j := 3) (cap := 157874293990) (num := 12484115462) (den := 6334153425) (q := 283) (eloop_cons (rec := (gBB 2)) (j := 3) (q := 283) (cap := 157874293990) (num := 12484115462) (den := 6334153425) (n := 99) (pw := 283) (s := 284) (rec_ok (a := gtest 3545488791208 1792565419275) O422) E423.down)) (qloop_seg (gBB 2) 3 157874293990 12484115462 6334153425 11 99884 285 S473.down (qloop_seg (gBB 2) 3 157874293990 12484115462 6334153425 1 99883 307 (seg_one1 (rec := (gBB 2)) (j := 3) (cap := 157874293990) (num := 12484115462) (den := 6334153425) (q := 307) (eloop_cons (rec := (gBB 2)) (j := 3) (q := 307) (cap := 157874293990) (num := 12484115462) (den := 6334153425) (n := 99) (pw := 307) (s := 308) (rec_ok (a := gtest 3845107562296 1944585101475) O429) E430.down)) (qloop_seg (gBB 2) 3 157874293990 12484115462 6334153425 2 99881 309 S472.down (qloop_seg (gBB 2) 3 157874293990 12484115462 6334153425 1 99880 313 (seg_one1 (rec := (gBB 2)) (j := 3) (cap := 157874293990) (num := 12484115462) (den := 6334153425) (q := 313) (eloop_cons (rec := (gBB 2)) (j := 3) (q := 313) (cap := 157874293990) (num := 12484115462) (den := 6334153425) (n := 99) (pw := 313) (s := 314) (rec_ok (a := gtest 3920012255068 1982590022025) O436) E437.down)) (qloop_seg (gBB 2) 3 157874293990 12484115462 6334153425 8 99872 315 S471.down (qloop_seg (gBB 2) 3 157874293990 12484115462 6334153425 1 99871 331 (seg_one1 (rec := (gBB 2)) (j := 3) (cap := 157874293990) (num := 12484115462) (den := 6334153425) (q := 331) (eloop_cons (rec := (gBB 2)) (j := 3) (q := 331) (cap := 157874293990) (num := 12484115462) (den := 6334153425) (n := 99) (pw := 331) (s := 332) (rec_ok (a := gtest 4144726333384 2096604783675) O442) E443.down)) (qloop_seg (gBB 2) 3 157874293990 12484115462 6334153425 2 99869 333 S470.down (qloop_seg (gBB 2) 3 157874293990 12484115462 6334153425 1 99868 337 (seg_one1 (rec := (gBB 2)) (j := 3) (cap := 157874293990) (num := 12484115462) (den := 6334153425) (q := 337) (eloop_cons (rec := (gBB 2)) (j := 3) (q := 337) (cap := 157874293990) (num := 12484115462) (den := 6334153425) (n := 99) (pw := 337) (s := 338) (rec_ok (a := gtest 4219631026156 2134609704225) O448) E449.down)) (qloop_seg (gBB 2) 3 157874293990 12484115462 6334153425 17 99851 339 S469.down (qloop_seg (gBB 2) 3 157874293990 12484115462 6334153425 1 99850 373 (seg_one1 (rec := (gBB 2)) (j := 3) (cap := 157874293990) (num := 12484115462) (den := 6334153425) (q := 373) (eloop_cons (rec := (gBB 2)) (j := 3) (q := 373) (cap := 157874293990) (num := 12484115462) (den := 6334153425) (n := 99) (pw := 373) (s := 374) (rec_ok (a := gtest 4669059182788 2362639227525) O454) E455.down)) (qloop_seg (gBB 2) 3 157874293990 12484115462 6334153425 11 99839 375 S468.down (qloop_seg (gBB 2) 3 157874293990 12484115462 6334153425 1 99838 397 (seg_one1 (rec := (gBB 2)) (j := 3) (cap := 157874293990) (num := 12484115462) (den := 6334153425) (q := 397) (eloop_cons (rec := (gBB 2)) (j := 3) (q := 397) (cap := 157874293990) (num := 12484115462) (den := 6334153425) (n := 99) (pw := 397) (s := 398) (rec_ok (a := gtest 4968677953876 2514658909725) O459) E460.down)) (qloop_seg (gBB 2) 3 157874293990 12484115462 6334153425 17 99821 399 S467.down (qloop_seg (gBB 2) 3 157874293990 12484115462 6334153425 12 99809 433 S466.down (qloop_seg (gBB 2) 3 157874293990 12484115462 6334153425 3 99806 457 S465.down (qloop_seg (gBB 2) 3 157874293990 12484115462 6334153425 23 99783 463 S464.down (qloop_seg (gBB 2) 3 157874293990 12484115462 6334153425 46 99737 509 S463.down (qloop_seg (gBB 2) 3 157874293990 12484115462 6334153425 15 99722 601 S462.down T461.down))))))))))))))))))))))))))))))))))))))))))))))

private def C489 := ckp7 73 2
private def C490 := ckp7 73 3
private def C491 := ckp7 73 4
private lemma QH492 : qsR 2 2 73 1 = true := by
  have hE : ∀ e ∈ range' 1 4, caseOK 2 2 73 e = true := by
    intro e he
    rw [mem_range'_1] at he
    obtain ⟨h1, h2⟩ := he
    interval_cases e
    exacts [(caseOK_of (q := 73) (e := 1) O488), C489.down, C490.down, C491.down]
  show (smallDiv 73 || (range' 1 4).all (fun e => caseOK 2 2 73 e)) && true = true
  rw [all_eq_true.2 hE]
  simp

private def QS493 := ckp2 75 202
private def QS494 := ckp2 479 142
private def X1 : PLift (boxOK 2 2 = true) := ⟨box_of XB1.down (qs_split 45 11 348 QS2.down (qs_split 67 1 347 QH247 (qs_split 69 2 345 QS248.down (qs_split 73 1 344 QH492 (qs_split 75 202 142 QS493.down QS494.down)))))⟩

private def X2 := ckp1 2 3
private def X3 := ckp1 2 4
private def X4 := ckp1 2 5
private def X5 := ckp1 3 1
private def X6 := ckp1 3 2
private def X7 := ckp1 3 3
private def X8 := ckp1 3 4
private def X9 := ckp1 4 1
private def X10 := ckp1 4 2
private def X11 := ckp1 4 3
private def X12 := ckp1 4 4
private def X13 := ckp1 5 1
private def X14 := ckp1 5 2
private def X15 := ckp1 5 3
private def X16 := ckp1 6 1
private def X17 := ckp1 6 2
private def X18 := ckp1 6 3
private def X19 := ckp1 7 1
private def X20 := ckp1 7 2
private def X21 := ckp1 8 1
private def X22 := ckp1 8 2
private def X23 := ckp1 9 1
private def X24 := ckp1 10 1

private def boxL : List ℕ → Bool
  | [b1, b2] => boxOK b1 b2
  | _ => false

private def liveP : List ℕ → Bool
  | [b1, b2] => decide (PF b1 b2 * 280125405 < 10 ^ 21) && !decide (2 * PF b1 b2 ≤ SF b1 b2)
  | _ => false

private def liveL0 : List (List ℕ) :=
  [[2, 1], [2, 2], [2, 3], [2, 4], [2, 5]]

private lemma LC0 : ∀ l ∈ liveL0, boxL l = true :=
  List.forall_mem_cons.2 ⟨X0.down, List.forall_mem_cons.2 ⟨X1.down, List.forall_mem_cons.2 ⟨X2.down, List.forall_mem_cons.2 ⟨X3.down, List.forall_mem_cons.2 ⟨X4.down, fun _ h => nomatch h⟩⟩⟩⟩⟩

private def allB2 : List (List ℕ) :=
  (range' 1 5).map (fun b2 => [2, b2])

private lemma cover2 : (allB2).filter liveP = liveL0 := by decide +kernel

private lemma boxv2 {b2 : ℕ} (hb2 : 1 ≤ b2) (hna : SF 2 b2 < 2 * PF 2 b2) (hs : PF 2 b2 * 280125405 < 10 ^ 21) : boxOK 2 b2 = true := by
  have u2 : b2 ≤ 5 := by
    by_contra hc
    have k1 : PF 2 6 ≤ PF 2 b2 := by unfold PF; gcongr <;> omega
    have k2 : 10 ^ 21 ≤ PF 2 6 * 280125405 := by norm_num [PF]
    have k3 := Nat.mul_le_mul_right 280125405 k1
    omega
  have hm : [2, b2] ∈ allB2 := List.mem_map.2 ⟨b2, mem_range'_1.2 ⟨hb2, by omega⟩, rfl⟩
  have hlv : [2, b2] ∈ liveL0 := by
    rw [← cover2]
    refine List.mem_filter.2 ⟨hm, ?_⟩
    simp only [liveP, decide_eq_true hs, decide_eq_false (Nat.not_le.2 hna), Bool.not_false, Bool.and_self]
  exact LC0 _ hlv

private def liveL1 : List (List ℕ) :=
  [[3, 1], [3, 2], [3, 3], [3, 4]]

private lemma LC1 : ∀ l ∈ liveL1, boxL l = true :=
  List.forall_mem_cons.2 ⟨X5.down, List.forall_mem_cons.2 ⟨X6.down, List.forall_mem_cons.2 ⟨X7.down, List.forall_mem_cons.2 ⟨X8.down, fun _ h => nomatch h⟩⟩⟩⟩

private def allB3 : List (List ℕ) :=
  (range' 1 4).map (fun b2 => [3, b2])

private lemma cover3 : (allB3).filter liveP = liveL1 := by decide +kernel

private lemma boxv3 {b2 : ℕ} (hb2 : 1 ≤ b2) (hna : SF 3 b2 < 2 * PF 3 b2) (hs : PF 3 b2 * 280125405 < 10 ^ 21) : boxOK 3 b2 = true := by
  have u2 : b2 ≤ 4 := by
    by_contra hc
    have k1 : PF 3 5 ≤ PF 3 b2 := by unfold PF; gcongr <;> omega
    have k2 : 10 ^ 21 ≤ PF 3 5 * 280125405 := by norm_num [PF]
    have k3 := Nat.mul_le_mul_right 280125405 k1
    omega
  have hm : [3, b2] ∈ allB3 := List.mem_map.2 ⟨b2, mem_range'_1.2 ⟨hb2, by omega⟩, rfl⟩
  have hlv : [3, b2] ∈ liveL1 := by
    rw [← cover3]
    refine List.mem_filter.2 ⟨hm, ?_⟩
    simp only [liveP, decide_eq_true hs, decide_eq_false (Nat.not_le.2 hna), Bool.not_false, Bool.and_self]
  exact LC1 _ hlv

private def liveL2 : List (List ℕ) :=
  [[4, 1], [4, 2], [4, 3], [4, 4]]

private lemma LC2 : ∀ l ∈ liveL2, boxL l = true :=
  List.forall_mem_cons.2 ⟨X9.down, List.forall_mem_cons.2 ⟨X10.down, List.forall_mem_cons.2 ⟨X11.down, List.forall_mem_cons.2 ⟨X12.down, fun _ h => nomatch h⟩⟩⟩⟩

private def allB4 : List (List ℕ) :=
  (range' 1 4).map (fun b2 => [4, b2])

private lemma cover4 : (allB4).filter liveP = liveL2 := by decide +kernel

private lemma boxv4 {b2 : ℕ} (hb2 : 1 ≤ b2) (hna : SF 4 b2 < 2 * PF 4 b2) (hs : PF 4 b2 * 280125405 < 10 ^ 21) : boxOK 4 b2 = true := by
  have u2 : b2 ≤ 4 := by
    by_contra hc
    have k1 : PF 4 5 ≤ PF 4 b2 := by unfold PF; gcongr <;> omega
    have k2 : 10 ^ 21 ≤ PF 4 5 * 280125405 := by norm_num [PF]
    have k3 := Nat.mul_le_mul_right 280125405 k1
    omega
  have hm : [4, b2] ∈ allB4 := List.mem_map.2 ⟨b2, mem_range'_1.2 ⟨hb2, by omega⟩, rfl⟩
  have hlv : [4, b2] ∈ liveL2 := by
    rw [← cover4]
    refine List.mem_filter.2 ⟨hm, ?_⟩
    simp only [liveP, decide_eq_true hs, decide_eq_false (Nat.not_le.2 hna), Bool.not_false, Bool.and_self]
  exact LC2 _ hlv

private def liveL3 : List (List ℕ) :=
  [[5, 1], [5, 2], [5, 3]]

private lemma LC3 : ∀ l ∈ liveL3, boxL l = true :=
  List.forall_mem_cons.2 ⟨X13.down, List.forall_mem_cons.2 ⟨X14.down, List.forall_mem_cons.2 ⟨X15.down, fun _ h => nomatch h⟩⟩⟩

private def allB5 : List (List ℕ) :=
  (range' 1 3).map (fun b2 => [5, b2])

private lemma cover5 : (allB5).filter liveP = liveL3 := by decide +kernel

private lemma boxv5 {b2 : ℕ} (hb2 : 1 ≤ b2) (hna : SF 5 b2 < 2 * PF 5 b2) (hs : PF 5 b2 * 280125405 < 10 ^ 21) : boxOK 5 b2 = true := by
  have u2 : b2 ≤ 3 := by
    by_contra hc
    have k1 : PF 5 4 ≤ PF 5 b2 := by unfold PF; gcongr <;> omega
    have k2 : 10 ^ 21 ≤ PF 5 4 * 280125405 := by norm_num [PF]
    have k3 := Nat.mul_le_mul_right 280125405 k1
    omega
  have hm : [5, b2] ∈ allB5 := List.mem_map.2 ⟨b2, mem_range'_1.2 ⟨hb2, by omega⟩, rfl⟩
  have hlv : [5, b2] ∈ liveL3 := by
    rw [← cover5]
    refine List.mem_filter.2 ⟨hm, ?_⟩
    simp only [liveP, decide_eq_true hs, decide_eq_false (Nat.not_le.2 hna), Bool.not_false, Bool.and_self]
  exact LC3 _ hlv

private def liveL4 : List (List ℕ) :=
  [[6, 1], [6, 2], [6, 3]]

private lemma LC4 : ∀ l ∈ liveL4, boxL l = true :=
  List.forall_mem_cons.2 ⟨X16.down, List.forall_mem_cons.2 ⟨X17.down, List.forall_mem_cons.2 ⟨X18.down, fun _ h => nomatch h⟩⟩⟩

private def allB6 : List (List ℕ) :=
  (range' 1 3).map (fun b2 => [6, b2])

private lemma cover6 : (allB6).filter liveP = liveL4 := by decide +kernel

private lemma boxv6 {b2 : ℕ} (hb2 : 1 ≤ b2) (hna : SF 6 b2 < 2 * PF 6 b2) (hs : PF 6 b2 * 280125405 < 10 ^ 21) : boxOK 6 b2 = true := by
  have u2 : b2 ≤ 3 := by
    by_contra hc
    have k1 : PF 6 4 ≤ PF 6 b2 := by unfold PF; gcongr <;> omega
    have k2 : 10 ^ 21 ≤ PF 6 4 * 280125405 := by norm_num [PF]
    have k3 := Nat.mul_le_mul_right 280125405 k1
    omega
  have hm : [6, b2] ∈ allB6 := List.mem_map.2 ⟨b2, mem_range'_1.2 ⟨hb2, by omega⟩, rfl⟩
  have hlv : [6, b2] ∈ liveL4 := by
    rw [← cover6]
    refine List.mem_filter.2 ⟨hm, ?_⟩
    simp only [liveP, decide_eq_true hs, decide_eq_false (Nat.not_le.2 hna), Bool.not_false, Bool.and_self]
  exact LC4 _ hlv

private def liveL5 : List (List ℕ) :=
  [[7, 1], [7, 2]]

private lemma LC5 : ∀ l ∈ liveL5, boxL l = true :=
  List.forall_mem_cons.2 ⟨X19.down, List.forall_mem_cons.2 ⟨X20.down, fun _ h => nomatch h⟩⟩

private def allB7 : List (List ℕ) :=
  (range' 1 2).map (fun b2 => [7, b2])

private lemma cover7 : (allB7).filter liveP = liveL5 := by decide +kernel

private lemma boxv7 {b2 : ℕ} (hb2 : 1 ≤ b2) (hna : SF 7 b2 < 2 * PF 7 b2) (hs : PF 7 b2 * 280125405 < 10 ^ 21) : boxOK 7 b2 = true := by
  have u2 : b2 ≤ 2 := by
    by_contra hc
    have k1 : PF 7 3 ≤ PF 7 b2 := by unfold PF; gcongr <;> omega
    have k2 : 10 ^ 21 ≤ PF 7 3 * 280125405 := by norm_num [PF]
    have k3 := Nat.mul_le_mul_right 280125405 k1
    omega
  have hm : [7, b2] ∈ allB7 := List.mem_map.2 ⟨b2, mem_range'_1.2 ⟨hb2, by omega⟩, rfl⟩
  have hlv : [7, b2] ∈ liveL5 := by
    rw [← cover7]
    refine List.mem_filter.2 ⟨hm, ?_⟩
    simp only [liveP, decide_eq_true hs, decide_eq_false (Nat.not_le.2 hna), Bool.not_false, Bool.and_self]
  exact LC5 _ hlv

private def liveL6 : List (List ℕ) :=
  [[8, 1], [8, 2]]

private lemma LC6 : ∀ l ∈ liveL6, boxL l = true :=
  List.forall_mem_cons.2 ⟨X21.down, List.forall_mem_cons.2 ⟨X22.down, fun _ h => nomatch h⟩⟩

private def allB8 : List (List ℕ) :=
  (range' 1 2).map (fun b2 => [8, b2])

private lemma cover8 : (allB8).filter liveP = liveL6 := by decide +kernel

private lemma boxv8 {b2 : ℕ} (hb2 : 1 ≤ b2) (hna : SF 8 b2 < 2 * PF 8 b2) (hs : PF 8 b2 * 280125405 < 10 ^ 21) : boxOK 8 b2 = true := by
  have u2 : b2 ≤ 2 := by
    by_contra hc
    have k1 : PF 8 3 ≤ PF 8 b2 := by unfold PF; gcongr <;> omega
    have k2 : 10 ^ 21 ≤ PF 8 3 * 280125405 := by norm_num [PF]
    have k3 := Nat.mul_le_mul_right 280125405 k1
    omega
  have hm : [8, b2] ∈ allB8 := List.mem_map.2 ⟨b2, mem_range'_1.2 ⟨hb2, by omega⟩, rfl⟩
  have hlv : [8, b2] ∈ liveL6 := by
    rw [← cover8]
    refine List.mem_filter.2 ⟨hm, ?_⟩
    simp only [liveP, decide_eq_true hs, decide_eq_false (Nat.not_le.2 hna), Bool.not_false, Bool.and_self]
  exact LC6 _ hlv

private def liveL7 : List (List ℕ) :=
  [[9, 1]]

private lemma LC7 : ∀ l ∈ liveL7, boxL l = true :=
  List.forall_mem_cons.2 ⟨X23.down, fun _ h => nomatch h⟩

private def allB9 : List (List ℕ) :=
  (range' 1 1).map (fun b2 => [9, b2])

private lemma cover9 : (allB9).filter liveP = liveL7 := by decide +kernel

private lemma boxv9 {b2 : ℕ} (hb2 : 1 ≤ b2) (hna : SF 9 b2 < 2 * PF 9 b2) (hs : PF 9 b2 * 280125405 < 10 ^ 21) : boxOK 9 b2 = true := by
  have u2 : b2 ≤ 1 := by
    by_contra hc
    have k1 : PF 9 2 ≤ PF 9 b2 := by unfold PF; gcongr <;> omega
    have k2 : 10 ^ 21 ≤ PF 9 2 * 280125405 := by norm_num [PF]
    have k3 := Nat.mul_le_mul_right 280125405 k1
    omega
  have hm : [9, b2] ∈ allB9 := List.mem_map.2 ⟨b2, mem_range'_1.2 ⟨hb2, by omega⟩, rfl⟩
  have hlv : [9, b2] ∈ liveL7 := by
    rw [← cover9]
    refine List.mem_filter.2 ⟨hm, ?_⟩
    simp only [liveP, decide_eq_true hs, decide_eq_false (Nat.not_le.2 hna), Bool.not_false, Bool.and_self]
  exact LC7 _ hlv

private def liveL8 : List (List ℕ) :=
  [[10, 1]]

private lemma LC8 : ∀ l ∈ liveL8, boxL l = true :=
  List.forall_mem_cons.2 ⟨X24.down, fun _ h => nomatch h⟩

private def allB10 : List (List ℕ) :=
  (range' 1 1).map (fun b2 => [10, b2])

private lemma cover10 : (allB10).filter liveP = liveL8 := by decide +kernel

private lemma boxv10 {b2 : ℕ} (hb2 : 1 ≤ b2) (hna : SF 10 b2 < 2 * PF 10 b2) (hs : PF 10 b2 * 280125405 < 10 ^ 21) : boxOK 10 b2 = true := by
  have u2 : b2 ≤ 1 := by
    by_contra hc
    have k1 : PF 10 2 ≤ PF 10 b2 := by unfold PF; gcongr <;> omega
    have k2 : 10 ^ 21 ≤ PF 10 2 * 280125405 := by norm_num [PF]
    have k3 := Nat.mul_le_mul_right 280125405 k1
    omega
  have hm : [10, b2] ∈ allB10 := List.mem_map.2 ⟨b2, mem_range'_1.2 ⟨hb2, by omega⟩, rfl⟩
  have hlv : [10, b2] ∈ liveL8 := by
    rw [← cover10]
    refine List.mem_filter.2 ⟨hm, ?_⟩
    simp only [liveP, decide_eq_true hs, decide_eq_false (Nat.not_le.2 hna), Bool.not_false, Bool.and_self]
  exact LC8 _ hlv

private lemma box_all {b1 b2 : ℕ} (hb1 : 2 ≤ b1) (hb2 : 1 ≤ b2) (hs : PF b1 b2 * 280125405 < 10 ^ 21) : boxOK b1 b2 = true := by
  have u1 : b1 ≤ 10 := by
    by_contra hc
    have k1 : PF 11 1 ≤ PF b1 b2 := by unfold PF; gcongr <;> omega
    have k2 : 10 ^ 21 ≤ PF 11 1 * 280125405 := by norm_num [PF]
    have k3 := Nat.mul_le_mul_right 280125405 k1
    omega
  rcases Nat.lt_or_ge (SF b1 b2) (2 * PF b1 b2) with hna | hab
  · interval_cases b1
    exacts [boxv2 hb2 hna hs, boxv3 hb2 hna hs, boxv4 hb2 hna hs, boxv5 hb2 hna hs, boxv6 hb2 hna hs, boxv7 hb2 hna hs, boxv8 hb2 hna hs, boxv9 hb2 hna hs, boxv10 hb2 hna hs]
  · simp only [boxOK, decide_eq_true hab, Bool.or_true, Bool.true_or]

private lemma qs_dec {b1 b2 q e : ℕ} (h : qsOK b1 b2 = true) (hq : q.Prime) (hlo : 45 ≤ q) (hodd : q % 2 = 1)
    (he : 0 < e) (hs : PF b1 b2 * q ^ e * RQ q < 10 ^ 21) (hP : 3772575 ≤ PF b1 b2) : caseOK b1 b2 q e = true := by
  have k0 : q ≤ q ^ e := Nat.le_self_pow he.ne' q
  have hqhi : q ≤ 762 := by
    by_contra hc
    have k1 : 763 * RQ 763 ≤ q * RQ q := Nat.mul_le_mul (by omega) (RQ_mono (by omega))
    have k3 : 3772575 * (q * RQ q) ≤ PF b1 b2 * q ^ e * RQ q := by
      calc 3772575 * (q * RQ q) = 3772575 * q * RQ q := by ring
        _ ≤ PF b1 b2 * q ^ e * RQ q := Nat.mul_le_mul_right _ (Nat.mul_le_mul hP k0)
    have k4 : 10 ^ 21 ≤ 3772575 * (763 * RQ 763) := by norm_num [RQ]
    have k5 := Nat.mul_le_mul_left 3772575 k1
    omega
  have heq : e ≤ 4 := by
    by_contra hc
    have k1 : 45 ^ 5 ≤ q ^ e := (Nat.pow_le_pow_left hlo _).trans (Nat.pow_le_pow_right (by omega) (by omega))
    have k2 : 3772575 * 45 ^ 5 * RQ 45 ≤ PF b1 b2 * q ^ e * RQ q :=
      Nat.mul_le_mul (Nat.mul_le_mul hP k1) (RQ_mono hlo)
    have k4 : 10 ^ 21 ≤ 3772575 * 45 ^ 5 * RQ 45 := by norm_num [RQ]
    omega
  have hmem : q ∈ range' 45 359 2 := List.mem_range'.2 ⟨(q - 45) / 2, by omega, by omega⟩
  have h1 := all_eq_true.1 h q hmem
  have h2 : smallDiv q = false := smallDiv_false hq
  simp only [h2, Bool.false_or] at h1
  exact all_eq_true.1 h1 e (mem_range'_1.2 ⟨by omega, by omega⟩)

private lemma case_dec {b1 b2 q e : ℕ} (h : caseOK b1 b2 q e = true) (hs : PF b1 b2 * q ^ e * RQ q < 10 ^ 21)
    (hc : covB b1 b2 q = false) :
    (6 ≤ Nat.gcd (SF b1 b2 * sigmaPE q e) (2 * (PF b1 b2 * q ^ e)) ∧
      holesOK (Nat.gcd (SF b1 b2 * sigmaPE q e) (2 * (PF b1 b2 * q ^ e))) = true) ∨
    gBB 3 (q + 2) ((10 ^ 21 - 1) / (PF b1 b2 * q ^ e)) (SF b1 b2 * sigmaPE q e) (PF b1 b2 * q ^ e) = true := by
  unfold caseOK at h
  rw [hc, decide_eq_true hs] at h
  simpa only [Bool.not_true, Bool.false_or, or_eq_true, and_eq_true, decide_eq_true_eq] using h

private lemma box_dec {b1 b2 : ℕ} (h : boxOK b1 b2 = true) (hs : PF b1 b2 * 280125405 < 10 ^ 21) :
    2 * PF b1 b2 ≤ SF b1 b2 ∨ (baseOK (PF b1 b2) (SF b1 b2) [(3, 8), (5, b1), (23, b2)] = true ∧ qsOK b1 b2 = true) := by
  unfold boxOK at h
  rw [decide_eq_true hs] at h
  simpa only [Bool.not_true, Bool.false_or, or_eq_true, and_eq_true, decide_eq_true_eq] using h

private lemma mainC {b1 b2 q1 q2 q3 q4 q5 f1 f2 f3 f4 f5 : ℕ} (hb1 : 2 ≤ b1) (hb2 : 1 ≤ b2)
    (hp1 : q1.Prime) (hp2 : q2.Prime) (hp3 : q3.Prime) (hp4 : q4.Prime) (hp5 : q5.Prime)
    (l1 : 45 ≤ q1) (hc2 : q1 + 2 ≤ q2) (hc3 : q2 + 2 ≤ q3) (hc4 : q3 + 2 ≤ q4) (hc5 : q4 + 2 ≤ q5)
    (hf1 : 0 < f1) (hf2 : 0 < f2) (hf3 : 0 < f3) (hf4 : 0 < f4) (hf5 : 0 < f5)
    (hodd : q1 % 2 = 1) (hcov : covB b1 b2 q1 = false)
    (hlt : PF b1 b2 * q1 ^ f1 * q2 ^ f2 * q3 ^ f3 * q4 ^ f4 * q5 ^ f5 < 10 ^ 21) (hw : (PF b1 b2 * q1 ^ f1 * q2 ^ f2 * q3 ^ f3 * q4 ^ f4 * q5 ^ f5).Weird)
    (hdef : ∀ d ∈ (PF b1 b2 * q1 ^ f1 * q2 ^ f2 * q3 ^ f3 * q4 ^ f4 * q5 ^ f5).properDivisors, d.Deficient) : False := by
  have k1 := Nat.le_self_pow hf1.ne' q1
  have z1 := hp1.pos
  have k2 := Nat.le_self_pow hf2.ne' q2
  have z2 := hp2.pos
  have l2 : 47 ≤ q2 := by omega
  have k3 := Nat.le_self_pow hf3.ne' q3
  have z3 := hp3.pos
  have l3 : 49 ≤ q3 := by omega
  have k4 := Nat.le_self_pow hf4.ne' q4
  have z4 := hp4.pos
  have l4 : 51 ≤ q4 := by omega
  have k5 := Nat.le_self_pow hf5.ne' q5
  have z5 := hp5.pos
  have l5 : 53 ≤ q5 := by omega
  have hP := P0_le hb1 hb2
  have hPd := P0_dvd hb1 hb2
  have hPpos : 0 < PF b1 b2 := by omega
  have s0 : PF b1 b2 * 280125405 < 10 ^ 21 := by
    calc PF b1 b2 * 280125405 = PF b1 b2 * (45 * 47 * 49 * 51 * 53) := by norm_num
      _ ≤ PF b1 b2 * (q1 ^ f1 * q2 ^ f2 * q3 ^ f3 * q4 ^ f4 * q5 ^ f5) := Nat.mul_le_mul_left _ (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul ((show 45 ≤ q1 ^ f1 by omega)) (show 47 ≤ q2 ^ f2 by omega)) (show 49 ≤ q3 ^ f3 by omega)) (show 51 ≤ q4 ^ f4 by omega)) (show 53 ≤ q5 ^ f5 by omega))
      _ = PF b1 b2 * q1 ^ f1 * q2 ^ f2 * q3 ^ f3 * q4 ^ f4 * q5 ^ f5 := by ring
      _ < 10 ^ 21 := hlt
  have s1 : PF b1 b2 * q1 ^ f1 * RQ q1 < 10 ^ 21 := by
    calc PF b1 b2 * q1 ^ f1 * RQ q1 = PF b1 b2 * q1 ^ f1 * ((q1 + 2) * (q1 + 4) * (q1 + 6) * (q1 + 8)) := by rfl
      _ ≤ PF b1 b2 * q1 ^ f1 * (q2 ^ f2 * q3 ^ f3 * q4 ^ f4 * q5 ^ f5) := Nat.mul_le_mul_left _ (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul ((show q1 + 2 ≤ q2 ^ f2 by omega)) (show q1 + 4 ≤ q3 ^ f3 by omega)) (show q1 + 6 ≤ q4 ^ f4 by omega)) (show q1 + 8 ≤ q5 ^ f5 by omega))
      _ = PF b1 b2 * q1 ^ f1 * q2 ^ f2 * q3 ^ f3 * q4 ^ f4 * q5 ^ f5 := by ring
      _ < 10 ^ 21 := hlt
  have sz0 : PF b1 b2 * q1 ^ 5 < 10 ^ 21 := by
    calc PF b1 b2 * q1 ^ 5 = PF b1 b2 * (q1 * q1 * q1 * q1 * q1) := by ring
      _ ≤ PF b1 b2 * (q1 ^ f1 * q2 ^ f2 * q3 ^ f3 * q4 ^ f4 * q5 ^ f5) := Nat.mul_le_mul_left _ (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul ((show q1 ≤ q1 ^ f1 by omega)) (show q1 ≤ q2 ^ f2 by omega)) (show q1 ≤ q3 ^ f3 by omega)) (show q1 ≤ q4 ^ f4 by omega)) (show q1 ≤ q5 ^ f5 by omega))
      _ = PF b1 b2 * q1 ^ f1 * q2 ^ f2 * q3 ^ f3 * q4 ^ f4 * q5 ^ f5 := by ring
      _ < 10 ^ 21 := hlt
  have sz1 : PF b1 b2 * q1 ^ f1 * q2 ^ 4 < 10 ^ 21 := by
    calc PF b1 b2 * q1 ^ f1 * q2 ^ 4 = PF b1 b2 * q1 ^ f1 * (q2 * q2 * q2 * q2) := by ring
      _ ≤ PF b1 b2 * q1 ^ f1 * (q2 ^ f2 * q3 ^ f3 * q4 ^ f4 * q5 ^ f5) := Nat.mul_le_mul_left _ (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul ((show q2 ≤ q2 ^ f2 by omega)) (show q2 ≤ q3 ^ f3 by omega)) (show q2 ≤ q4 ^ f4 by omega)) (show q2 ≤ q5 ^ f5 by omega))
      _ = PF b1 b2 * q1 ^ f1 * q2 ^ f2 * q3 ^ f3 * q4 ^ f4 * q5 ^ f5 := by ring
      _ < 10 ^ 21 := hlt
  have sz2 : PF b1 b2 * q1 ^ f1 * q2 ^ f2 * q3 ^ 3 < 10 ^ 21 := by
    calc PF b1 b2 * q1 ^ f1 * q2 ^ f2 * q3 ^ 3 = PF b1 b2 * q1 ^ f1 * q2 ^ f2 * (q3 * q3 * q3) := by ring
      _ ≤ PF b1 b2 * q1 ^ f1 * q2 ^ f2 * (q3 ^ f3 * q4 ^ f4 * q5 ^ f5) := Nat.mul_le_mul_left _ (Nat.mul_le_mul (Nat.mul_le_mul ((show q3 ≤ q3 ^ f3 by omega)) (show q3 ≤ q4 ^ f4 by omega)) (show q3 ≤ q5 ^ f5 by omega))
      _ = PF b1 b2 * q1 ^ f1 * q2 ^ f2 * q3 ^ f3 * q4 ^ f4 * q5 ^ f5 := by ring
      _ < 10 ^ 21 := hlt
  have sz3 : PF b1 b2 * q1 ^ f1 * q2 ^ f2 * q3 ^ f3 * q4 ^ 2 < 10 ^ 21 := by
    calc PF b1 b2 * q1 ^ f1 * q2 ^ f2 * q3 ^ f3 * q4 ^ 2 = PF b1 b2 * q1 ^ f1 * q2 ^ f2 * q3 ^ f3 * (q4 * q4) := by ring
      _ ≤ PF b1 b2 * q1 ^ f1 * q2 ^ f2 * q3 ^ f3 * (q4 ^ f4 * q5 ^ f5) := Nat.mul_le_mul_left _ (Nat.mul_le_mul ((show q4 ≤ q4 ^ f4 by omega)) (show q4 ≤ q5 ^ f5 by omega))
      _ = PF b1 b2 * q1 ^ f1 * q2 ^ f2 * q3 ^ f3 * q4 ^ f4 * q5 ^ f5 := by ring
      _ < 10 ^ 21 := hlt
  have M1 : 3772575 * 45 ≤ PF b1 b2 * q1 ^ f1 := Nat.mul_le_mul hP (show 45 ≤ q1 ^ f1 by omega)
  have M2 : 3772575 * 45 * 47 ≤ PF b1 b2 * q1 ^ f1 * q2 ^ f2 := Nat.mul_le_mul M1 (show 47 ≤ q2 ^ f2 by omega)
  have M3 : 3772575 * 45 * 47 * 49 ≤ PF b1 b2 * q1 ^ f1 * q2 ^ f2 * q3 ^ f3 := Nat.mul_le_mul M2 (show 49 ≤ q3 ^ f3 by omega)
  have M4 : 3772575 * 45 * 47 * 49 * 51 ≤ PF b1 b2 * q1 ^ f1 * q2 ^ f2 * q3 ^ f3 * q4 ^ f4 := Nat.mul_le_mul M3 (show 51 ≤ q4 ^ f4 by omega)
  have nd1 : ¬ q1 ∣ PF b1 b2 := ndvdPF hp1 (by omega)
  have nd2 : ¬ q2 ∣ PF b1 b2 * q1 ^ f1 := ndvd_mul2 hp2 (ndvdPF hp2 (by omega)) (ndvd_pow hp2 hp1 (by omega))
  have nd3 : ¬ q3 ∣ PF b1 b2 * q1 ^ f1 * q2 ^ f2 := ndvd_mul2 hp3 (ndvd_mul2 hp3 (ndvdPF hp3 (by omega)) (ndvd_pow hp3 hp1 (by omega))) (ndvd_pow hp3 hp2 (by omega))
  have nd4 : ¬ q4 ∣ PF b1 b2 * q1 ^ f1 * q2 ^ f2 * q3 ^ f3 := ndvd_mul2 hp4 (ndvd_mul2 hp4 (ndvd_mul2 hp4 (ndvdPF hp4 (by omega)) (ndvd_pow hp4 hp1 (by omega))) (ndvd_pow hp4 hp2 (by omega))) (ndvd_pow hp4 hp3 (by omega))
  have nd5 : ¬ q5 ∣ PF b1 b2 * q1 ^ f1 * q2 ^ f2 * q3 ^ f3 * q4 ^ f4 := ndvd_mul2 hp5 (ndvd_mul2 hp5 (ndvd_mul2 hp5 (ndvd_mul2 hp5 (ndvdPF hp5 (by omega)) (ndvd_pow hp5 hp1 (by omega))) (ndvd_pow hp5 hp2 (by omega))) (ndvd_pow hp5 hp3 (by omega))) (ndvd_pow hp5 hp4 (by omega))
  have hApos : 0 < PF b1 b2 * q1 ^ f1 * q2 ^ f2 * q3 ^ f3 * q4 ^ f4 := Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (hPpos) (pow_pos z1 _)) (pow_pos z2 _)) (pow_pos z3 _)) (pow_pos z4 _)
  have hlt2 : PF b1 b2 * q1 ^ f1 * q2 ^ f2 * q3 ^ f3 * q4 ^ f4 * 2 ≤ PF b1 b2 * q1 ^ f1 * q2 ^ f2 * q3 ^ f3 * q4 ^ f4 * q5 ^ f5 := Nat.mul_le_mul_left _ (by omega)
  have hPA : PF b1 b2 ∣ PF b1 b2 * q1 ^ f1 * q2 ^ f2 * q3 ^ f3 * q4 ^ f4 := Dvd.dvd.mul_right (Dvd.dvd.mul_right (Dvd.dvd.mul_right (Dvd.dvd.mul_right (dvd_refl _) _) _) _) _
  rcases box_dec (box_all hb1 hb2 s0) s0 with hab0 | ⟨hbase, hqs⟩
  · have := le_of_dvd hApos hPA
    exact nd_contra hdef (d := PF b1 b2) (Dvd.dvd.mul_right hPA _) (by omega) (by rw [sigPF]; exact hab0)
  obtain ⟨PB, RB⟩ := pp_of_baseOK (sigPF b1 b2) hbase
  have hcase := case_dec (qs_dec hqs hp1 l1 hodd hf1 s1 hP) s1 hcov
  have hσ1 : ∑ d ∈ (PF b1 b2 * q1 ^ f1).divisors, d = SF b1 b2 * sigmaPE q1 f1 := by rw [sig_mul_pow hp1 nd1 f1, sigPF]
  rcases hcase with ⟨hgm, hho⟩ | hbb
  · have g1 : Nat.gcd (SF b1 b2 * sigmaPE q1 f1) (2 * (PF b1 b2 * q1 ^ f1)) ∣ ∑ d ∈ (PF b1 b2 * q1 ^ f1).divisors, d := by
      rw [hσ1]; exact Nat.gcd_dvd_left _ _
    have g2 : Nat.gcd (SF b1 b2 * sigmaPE q1 f1) (2 * (PF b1 b2 * q1 ^ f1)) ∣ 2 * (PF b1 b2 * q1 ^ f1) := Nat.gcd_dvd_right _ _
    have G1 := grow (by omega) hPd PB RB hp1 nd1 l1 (size_ok (QB := 767) sz0 hP (by norm_num) (by norm_num)) f1
    have c1 := carry (e := f2) hp2 nd2 g1 g2
    have G2 := grow (by omega) (Dvd.dvd.mul_right (hPd) _) G1.1 G1.2 hp2 nd2 (by omega)
      (size_ok (QB := 1558) sz1 M1 (by norm_num) (by norm_num)) f2
    have c2 := carry (e := f3) hp3 nd3 c1.1 c1.2
    have G3 := grow (by omega) (Dvd.dvd.mul_right (Dvd.dvd.mul_right (hPd) _) _) G2.1 G2.2 hp3 nd3 (by omega)
      (size_ok (QB := 5005) sz2 M2 (by norm_num) (by norm_num)) f3
    have c3 := carry (e := f4) hp4 nd4 c2.1 c2.2
    have G4 := grow (by omega) (Dvd.dvd.mul_right (Dvd.dvd.mul_right (Dvd.dvd.mul_right (hPd) _) _) _) G3.1 G3.2 hp4 nd4 (by omega)
      (size_ok (QB := 50575) sz3 M3 (by norm_num) (by norm_num)) f4
    exact hw.2 (finish (by omega) (Dvd.dvd.mul_right (Dvd.dvd.mul_right (Dvd.dvd.mul_right (Dvd.dvd.mul_right (hPd) _) _) _) _) G4.1 G4.2 hp5 nd5 (by omega) hf5 c3.1 c3.2 hgm hho hw.1 hdef)
  · have G1 := grow (by omega) hPd PB RB hp1 nd1 l1 (size_ok (QB := 767) sz0 hP (by norm_num) (by norm_num)) f1
    have G2 := grow (by omega) (Dvd.dvd.mul_right (hPd) _) G1.1 G1.2 hp2 nd2 (by omega)
      (size_ok (QB := 1558) sz1 M1 (by norm_num) (by norm_num)) f2
    have G3 := grow (by omega) (Dvd.dvd.mul_right (Dvd.dvd.mul_right (hPd) _) _) G2.1 G2.2 hp3 nd3 (by omega)
      (size_ok (QB := 5005) sz2 M2 (by norm_num) (by norm_num)) f3
    have G4 := grow (by omega) (Dvd.dvd.mul_right (Dvd.dvd.mul_right (Dvd.dvd.mul_right (hPd) _) _) _) G3.1 G3.2 hp4 nd4 (by omega)
      (size_ok (QB := 50575) sz3 M3 (by norm_num) (by norm_num)) f4
    rw [← hσ1] at hbb
    have ht : tailC 3 (q1 + 2) (PF b1 b2 * q1 ^ f1) (PF b1 b2 * q1 ^ f1 * q2 ^ f2 * q3 ^ f3 * q4 ^ f4 * q5 ^ f5) := by
      simp only [tailC]
      exact ⟨q2, f2, hp2, hc2, nd2, hf2, q3, f3, hp3, hc3, nd3, hf3, q4, f4, hp4, hc4, nd4, hf4, q5, f5, rfl, hp5, hc5, nd5, hf5, G4.1, G4.2⟩
    have hNle : PF b1 b2 * q1 ^ f1 * q2 ^ f2 * q3 ^ f3 * q4 ^ f4 * q5 ^ f5 ≤ 10 ^ 21 - 1 := by omega
    exact hw.2 (gBB_sound 3 (q1 + 2) _ _ _ hbb ht (Nat.div_le_div_right hNle)
      (le_trans hP (Nat.le_mul_of_pos_right _ (pow_pos z1 _))) (Dvd.dvd.mul_right hPd _)
      (by omega) (by omega) (by omega) hw.1 hdef)

end Erdos470S199A21

theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H3_R2_H4_R1_H1_R1_H4_R1_H2_R1_H4_R1_H3_R1_H3_R1_H3_R1.H1 := by
  dsimp only [OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H3_R2_H4_R1_H1_R1_H4_R1_H2_R1_H4_R1_H3_R1_H3_R1_H3_R1.H1]
  intro hprem xs ys hm hpw
  obtain ⟨prem0, prem1, prem2⟩ := hprem
  obtain ⟨hs, ht, hl⟩ := hm
  rcases xs with _ | ⟨⟨a0, b0⟩, _ | ⟨⟨a1, b1⟩, _ | ⟨⟨a2, b2⟩, _ | ⟨x3, xs⟩⟩⟩⟩ <;> simp at hs
  obtain ⟨⟨-, rfl, -, hb0⟩, ⟨hpa1, rfl, hb1⟩, ⟨hpa2, rfl, hb2⟩⟩ := hs
  subst hb0
  rcases ys with _ | ⟨⟨q1, f1⟩, ys⟩
  · simp at hl
  have ht' := ht
  simp only [foldr_cons] at ht'
  obtain ⟨hc1, h2q1, hp1, hodd1, hf1, hrest⟩ := ht'
  by_cases hcv : Erdos470S199A21.covB b1 b2 q1 = true
  · simp only [Erdos470S199A21.covB, or_eq_true, beq_iff_eq, decide_eq_true_eq] at hcv
    rcases hcv with hx0 | hx0 | hx0
    · subst hx0
      exact prem0 [(3, 8), (5, b1), (23, b2), (47, f1)] ys ⟨List.Forall₂.cons ⟨by norm_num, rfl, by norm_num, fun _ => rfl⟩ (List.Forall₂.cons ⟨hpa1, rfl, by omega, fun h => absurd h (by decide)⟩ (List.Forall₂.cons ⟨hpa2, rfl, by omega, fun h => absurd h (by decide)⟩ (List.Forall₂.cons ⟨hp1, rfl, show 1 ≤ f1 by omega, fun h => absurd h (by decide)⟩ (List.Forall₂.nil)))), hrest, by simpa using hl⟩ hpw
    · subst hx0
      exact prem1 [(3, 8), (5, b1), (23, b2), (61, f1)] ys ⟨List.Forall₂.cons ⟨by norm_num, rfl, by norm_num, fun _ => rfl⟩ (List.Forall₂.cons ⟨hpa1, rfl, by omega, fun h => absurd h (by decide)⟩ (List.Forall₂.cons ⟨hpa2, rfl, by omega, fun h => absurd h (by decide)⟩ (List.Forall₂.cons ⟨hp1, rfl, show 1 ≤ f1 by omega, fun h => absurd h (by decide)⟩ (List.Forall₂.nil)))), hrest, by simpa using hl⟩ hpw
    · exact prem2 [(3, 8), (5, b1), (23, b2)] ((q1, f1) :: ys) ⟨List.Forall₂.cons ⟨by norm_num, rfl, by norm_num, fun _ => rfl⟩ (List.Forall₂.cons ⟨hpa1, rfl, by omega, fun h => absurd h (by decide)⟩ (List.Forall₂.cons ⟨hpa2, rfl, by omega, fun h => absurd h (by decide)⟩ (List.Forall₂.nil))),
        by simp only [foldr_cons]; exact ⟨by omega, h2q1, hp1, hodd1, hf1, hrest⟩, hl⟩ hpw
  · have hcv' : Erdos470S199A21.covB b1 b2 q1 = false := by simpa using hcv
    rcases ys with _ | ⟨⟨q2, f2⟩, _ | ⟨⟨q3, f3⟩, _ | ⟨⟨q4, f4⟩, _ | ⟨⟨q5, f5⟩, _ | ⟨y6, ys⟩⟩⟩⟩⟩ <;> simp at hl
    simp only [foldr_cons, List.foldr_nil] at hrest
    obtain ⟨hc2, -, hp2, -, hf2, hc3, -, hp3, -, hf3, hc4, -, hp4, -, hf4, hc5, -, hp5, -, hf5, -⟩ := hrest
    suffices H : ∀ N : ℕ, N = Erdos470S199A21.PF b1 b2 * q1 ^ f1 * q2 ^ f2 * q3 ^ f3 * q4 ^ f4 * q5 ^ f5 → N < 10 ^ 21 → N.Weird →
        (∀ d ∈ N.properDivisors, d.Deficient) → False by
      exact H _ (by simp only [Erdos470S199A21.PF, List.cons_append, List.nil_append, List.map_cons, List.map_nil,
        List.prod_cons, List.prod_nil]; ring)
    rintro N rfl hlt hw hdef
    exact Erdos470S199A21.mainC hb1 hb2 hp1 hp2 hp3 hp4 hp5 hc1 hc2 hc3 hc4 hc5 hf1 hf2 hf3 hf4 hf5 (Nat.odd_iff.1 hodd1) hcv' hlt hw hdef
