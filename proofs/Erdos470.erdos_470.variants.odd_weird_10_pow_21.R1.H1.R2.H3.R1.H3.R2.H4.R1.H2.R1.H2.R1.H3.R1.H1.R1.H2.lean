import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H3_R2_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1
open Bool (and_eq_true not_eq_true' or_eq_true)
open List (all_eq_true foldr_cons mem_flatMap mem_range' mem_range'_1 mem_reverse mem_toFinset nodup_cons nodup_nil range')
open Nat (Abundant Deficient blt le_of_dvd mem_properDivisors mod_lt one_le_pow)
open Finset (mem_image mem_insert mem_union range sdiff_subset sum_insert sum_sdiff)
open ArithmeticFunction (sigma sigma_apply)

/-! Proof of Erdos470.erdos_470.variants.odd_weird_10_pow_21.R1.H1.R2.H3.R1.H3.R2.H4.R1.H2.R1.H2.R1.H3.R1.H1.R1.H2 (s199, the s185 and s188 general gap method as extended by s193 and s199). The link fixes the prefix and leaves 4 more primes, the first at least 31. Premises of this step cover the listed first primes and exponent cases. Otherwise a kernel table checks, for every exponent box of the prefix, either abundance of the prefix, or a subset-sum interval for its proper divisors (threshold 19, small sums other than 2, 5, 6, 15, 18 come from divisors of 886977) and, for every first prime and exponent, either a gcd g of sigma(n1) and 2 n1 with g at least 14 and no hole a multiple of g, or a bounded search over the later primes (s199) in which every branch ends in a non-deficient proper divisor, a gcd test as above, or a last-prime check: abundance bounds the last prime, at exponent 2 or more it is forced, and the subset-sum gap left at the last step is not a hole. The gap argument then grows the subset sums along each later prime and closes with the complement lemma. Divisor-sum lemmas, subset-sum intervals and the complement lemma follow the box proofs of bdolan02 (PRs 235310, 235023) and the s185 and s188 files. In the search, a branch also stops as soon as the primes still to come cannot make n abundant, since each later prime p multiplies the abundancy by at most p/(p-1) (s206). For the first later prime, each case checks directly that the prefix is large enough for the first growth step, or else closes the case by the same abundance cut applied to all primes after the prefix (s210). This link is one exponent case of its parent, fixed by an exponent split (s224). -/
namespace Erdos470S224S1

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
  exact validIvs_mergeIvsRev _ xs ys [] hxs hys (fun _ h => nomatch h) j (mem_reverse.1 hj) t ht1 ht2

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
    simp only [nodupBool, and_eq_true, not_eq_true'] at h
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
    rcases mem_union.1 hx with hx | hx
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

/- ### Subset sums grow along a coprime prime power (threshold 19) -/

private def PP (A : ℕ) : Prop :=
  ∀ t, 19 ≤ t → t + 19 + A ≤ ∑ d ∈ A.divisors, d → ∃ U ⊆ A.properDivisors, ∑ d ∈ U, d = t

private def holes : List ℕ := [2, 5, 6, 15, 18]

private def bad (b : ℕ) : Bool := holes.contains b

private def holesOK (g : ℕ) : Bool := holes.all (fun h => h % g != 0)

private def rep : ℕ → List ℕ
  | 1 => [1]
  | 3 => [3]
  | 4 => [1, 3]
  | 7 => [7]
  | 8 => [1, 7]
  | 9 => [9]
  | 10 => [1, 9]
  | 11 => [1, 3, 7]
  | 12 => [3, 9]
  | 13 => [13]
  | 14 => [1, 13]
  | 16 => [3, 13]
  | 17 => [1, 3, 13]
  | _ => []

private def shf : ℕ → ℕ
  | 2 => 1
  | 5 => 1
  | 6 => 2
  | 15 => 1
  | 18 => 1
  | _ => 0

private lemma rep_ok : ∀ b, b < 19 → bad b = false →
    (rep b).sum = b ∧ (rep b).Nodup ∧ ∀ x ∈ rep b, 886977 % x = 0 ∧ x < 886977 := by decide

private lemma shift_ok : ∀ b, b < 19 → bad b = true →
    bad (b - shf b) = false ∧ shf b ≤ b ∧ shf b ≤ 2 := by decide

private lemma holes_bad {g G : ℕ} (hh : holesOK g = true) (hd : g ∣ G) : bad G = false := by
  cases hb : bad G
  · rfl
  · exfalso
    have hm : G ∈ holes := List.contains_iff_mem.1 hb
    have h2 := all_eq_true.1 hh G hm
    rw [Nat.mod_eq_zero_of_dvd hd] at h2
    exact absurd h2 (by decide)

private lemma small_rep {B b : ℕ} (hP0 : 886977 ∣ B) (hB : 886977 ≤ B) (hb : b < 19) (hbad : bad b = false) :
    ∃ V ⊆ B.properDivisors, ∑ d ∈ V, d = b := by
  obtain ⟨hs, hnd, hx⟩ := rep_ok b hb hbad
  refine ⟨(rep b).toFinset, ?_, ?_⟩
  · intro x hxm
    have hx' := hx x (mem_toFinset.1 hxm)
    rw [mem_properDivisors]
    exact ⟨dvd_trans (Nat.dvd_of_mod_eq_zero hx'.1) hP0, by omega⟩
  · rw [List.sum_toFinset _ hnd]
    simpa using hs

private lemma half_core {A q B : ℕ} (hA : 886977 ≤ A) (hP0 : 886977 ∣ A) (hq : q.Prime) (hqA : ¬ q ∣ A)
    (hAB : A ∣ B) (hAleB : A ≤ B) (hPA : PP A) (hPB : PP B)
    (h1 : 3 * q + 37 + A ≤ ∑ d ∈ A.divisors, d)
    (h2 : (∑ d ∈ A.divisors, d) + 38 * q + q * A ≤ q * ∑ d ∈ A.divisors, d)
    (hmono : (∑ d ∈ A.divisors, d) + B ≤ (∑ d ∈ B.divisors, d) + A)
    (t : ℕ) (ht : 19 ≤ t)
    (ht2 : 2 * t + q * B ≤ (∑ d ∈ A.divisors, d) + q * ∑ d ∈ B.divisors, d) :
    ∃ U ⊆ (q * B).properDivisors, ∑ d ∈ U, d = t := by
  have hq2 := hq.two_le
  have hdm := Nat.div_add_mod (t - 19) q
  have hml := mod_lt (t - 19) hq.pos
  obtain ⟨a, b, hab, ha3, haq, hbb, hbt⟩ : ∃ a b, t = a + q * b ∧ 19 ≤ a ∧ a ≤ 3 * q + 18 ∧
      (b < 19 → bad b = false) ∧ q * b + 19 ≤ t := by
    by_cases hbad : (t - 19) / q < 19 ∧ bad ((t - 19) / q) = true
    · obtain ⟨hb1, hb2, hb3⟩ := shift_ok _ hbad.1 hbad.2
      have hqs : q * shf ((t - 19) / q) ≤ q * 2 := Nat.mul_le_mul_left q hb3
      have hqb : q * shf ((t - 19) / q) ≤ q * ((t - 19) / q) := Nat.mul_le_mul_left q hb2
      have hsub : q * ((t - 19) / q - shf ((t - 19) / q)) =
          q * ((t - 19) / q) - q * shf ((t - 19) / q) := Nat.mul_sub _ _ _
      exact ⟨19 + (t - 19) % q + q * shf ((t - 19) / q), (t - 19) / q - shf ((t - 19) / q),
        by omega, by omega, by omega, fun _ => hb1, by omega⟩
    · refine ⟨19 + (t - 19) % q, (t - 19) / q, by omega, by omega, by omega, ?_, by omega⟩
      intro hlt
      cases hbq : bad ((t - 19) / q)
      · rfl
      · exact absurd ⟨hlt, hbq⟩ hbad
  obtain ⟨U, hU, hUs⟩ := hPA a ha3 (by omega)
  have hV : ∃ V ⊆ B.properDivisors, ∑ d ∈ V, d = b := by
    rcases Nat.lt_or_ge b 19 with hb | hb
    · exact small_rep (dvd_trans hP0 hAB) (by omega) hb (hbb hb)
    · refine hPB b hb ?_
      by_contra hc
      have e1 : q * (∑ d ∈ B.divisors, d) < q * (b + 19 + B) :=
        Nat.mul_lt_mul_of_pos_left (by omega) hq.pos
      have e2 : q * ((∑ d ∈ A.divisors, d) + B) ≤ q * ((∑ d ∈ B.divisors, d) + A) :=
        Nat.mul_le_mul_left q hmono
      simp only [Nat.mul_add] at e1 e2
      omega
  obtain ⟨V, hVs, hVsum⟩ := hV
  obtain ⟨W, hW, hWs⟩ := combine (by omega) hq hqA hAB (by omega)
    (hU.trans Nat.properDivisors_subset_divisors) hVs
  exact ⟨W, hW, by rw [hWs, hUs, hVsum, hab]⟩

private lemma step {A q : ℕ} (hA : 886977 ≤ A) (hP0 : 886977 ∣ A) (hq : q.Prime) (hqA : ¬ q ∣ A) (hP : PP A)
    (h1 : 3 * q + 37 + A ≤ ∑ d ∈ A.divisors, d)
    (h2 : (∑ d ∈ A.divisors, d) + 38 * q + q * A ≤ q * ∑ d ∈ A.divisors, d) :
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

/- ### Growing the base: the condition h2 comes from the ratio sigma(A)/A >= 1924/1000 -/

private lemma grow' {A q : ℕ} (hA : 886977 ≤ A) (hP0 : 886977 ∣ A) (hP : PP A)
    (hr : 1924 * A ≤ 1000 * ∑ d ∈ A.divisors, d)
    (hq : q.Prime) (hqA : ¬ q ∣ A) (hlo : 31 ≤ q)
    (h1 : 3 * q + 37 + A ≤ ∑ d ∈ A.divisors, d) (e : ℕ) :
    PP (A * q ^ e) ∧ 1924 * (A * q ^ e) ≤ 1000 * ∑ d ∈ (A * q ^ e).divisors, d := by
  have h2 : (∑ d ∈ A.divisors, d) + 38 * q + q * A ≤ q * ∑ d ∈ A.divisors, d := by
    have k1 : q * (1924 * A) ≤ q * (1000 * ∑ d ∈ A.divisors, d) := Nat.mul_le_mul_left q hr
    have k2 : 31 * (∑ d ∈ A.divisors, d) ≤ q * ∑ d ∈ A.divisors, d := Nat.mul_le_mul_right _ hlo
    have k3 : q * 886977 ≤ q * A := Nat.mul_le_mul_left q hA
    have e1 : q * (1924 * A) = 1924 * (q * A) := by ring
    have e2 : q * (1000 * ∑ d ∈ A.divisors, d) = 1000 * (q * ∑ d ∈ A.divisors, d) := by ring
    rw [e1, e2] at k1
    omega
  refine ⟨step hA hP0 hq hqA hP h1 h2 e, ?_⟩
  rw [sig_mul_pow hq hqA e]
  calc 1924 * (A * q ^ e) = (1924 * A) * q ^ e := by ring
    _ ≤ (1000 * ∑ d ∈ A.divisors, d) * q ^ e := Nat.mul_le_mul_right _ hr
    _ ≤ (1000 * ∑ d ∈ A.divisors, d) * sigmaPE q e := Nat.mul_le_mul_left _ (sigmaPE_ge_pow q e)
    _ = 1000 * ((∑ d ∈ A.divisors, d) * sigmaPE q e) := by ring

private lemma grow {A q : ℕ} (hA : 886977 ≤ A) (hP0 : 886977 ∣ A) (hP : PP A)
    (hr : 1924 * A ≤ 1000 * ∑ d ∈ A.divisors, d)
    (hq : q.Prime) (hqA : ¬ q ∣ A) (hlo : 31 ≤ q) (hs : 4 * q + 41 ≤ A) (e : ℕ) :
    PP (A * q ^ e) ∧ 1924 * (A * q ^ e) ≤ 1000 * ∑ d ∈ (A * q ^ e).divisors, d :=
  grow' hA hP0 hP hr hq hqA hlo (by omega) e

private lemma size_ok {A q k M : ℕ} (QB : ℕ) (h : A * q ^ k < 10 ^ 21) (hM : M ≤ A)
    (hc : 4 * QB + 41 ≤ M + 4) (hbig : 10 ^ 21 ≤ M * QB ^ k) : 4 * q + 41 ≤ A := by
  by_contra hc'
  have hq : QB ≤ q := by omega
  have := Nat.mul_le_mul hM (Nat.pow_le_pow_left hq k)
  omega

private lemma carry {A q g e : ℕ} (hq : q.Prime) (hqA : ¬ q ∣ A) (h1 : g ∣ ∑ d ∈ A.divisors, d)
    (h2 : g ∣ 2 * A) : g ∣ ∑ d ∈ (A * q ^ e).divisors, d ∧ g ∣ 2 * (A * q ^ e) :=
  ⟨by rw [sig_mul_pow hq hqA e]; exact Dvd.dvd.mul_right h1 _,
   by rw [← mul_assoc]; exact Dvd.dvd.mul_right h2 _⟩

/- ### The last prime: g divides sigma(n) - 2n and 2b - sigma(b) for b = n/r -/

private lemma finish {A r e g : ℕ} (hA : 886977 ≤ A) (hP0 : 886977 ∣ A) (hP : PP A)
    (hr0 : 1924 * A ≤ 1000 * ∑ d ∈ A.divisors, d)
    (hr : r.Prime) (hrA : ¬ r ∣ A) (hlo : 37 ≤ r) (he : 0 < e)
    (hg1 : g ∣ ∑ d ∈ A.divisors, d) (hg2 : g ∣ 2 * A) (hgm : 14 ≤ g) (hho : holesOK g = true)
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
  unfold Abundant at hab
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
  have k3 : r * 14 ≤ r * g := Nat.mul_le_mul_left r hgm
  have k4 : r * (2 * (A * r ^ k)) = 2 * (r * (A * r ^ k)) := by ring
  have h1 : 3 * r + 37 + A ≤ ∑ d ∈ A.divisors, d := by omega
  obtain ⟨hPN, -⟩ := grow' hA hP0 hP hr0 hr hrA (by omega) h1 (k + 1)
  have hP0N : 886977 ∣ A * r ^ (k + 1) := Dvd.dvd.mul_right hP0 _
  have hP0le : 886977 ≤ A * r ^ (k + 1) := by rw [hN]; nlinarith
  have K1 : 2 * (A * r ^ (k + 1)) < ∑ d ∈ (A * r ^ (k + 1)).divisors, d := by omega
  by_cases hbig : 19 ≤ (∑ d ∈ (A * r ^ (k + 1)).divisors, d) - 2 * (A * r ^ (k + 1))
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

private def gapRun : ℕ → ℕ → List ℕ → Bool
  | U, V, [] => decide (V ≤ U)
  | U, V, x :: xs => decide (x + 19 ≤ U + 1) && gapRun (U + x) V xs

private lemma validIvs_gapRun : ∀ (l : List ℕ) (S0 : Finset ℕ) (U V : ℕ), ValidIvs S0 [(19, U)] →
    l.Nodup → (∀ x ∈ l, x ∉ S0) → gapRun U V l = true → ValidIvs (S0 ∪ l.toFinset) [(19, V)]
  | [], S0, U, V, h, _, _, hg => by
    simp only [gapRun, decide_eq_true_eq] at hg
    intro iv hiv t h1 h2
    rw [List.mem_singleton] at hiv
    subst hiv
    obtain ⟨Q, hQ, hs⟩ := h _ (List.mem_singleton_self _) t h1 (by simp only at h2 ⊢; omega)
    exact ⟨Q, hQ.trans Finset.subset_union_left, hs⟩
  | x :: xs, S0, U, V, h, hnd, hdis, hg => by
    simp only [gapRun, and_eq_true, decide_eq_true_eq] at hg
    obtain ⟨hx, hnd'⟩ := nodup_cons.1 hnd
    have hx0 : x ∉ S0 := hdis x List.mem_cons_self
    have hstep : ValidIvs (insert x S0) [(19, U + x)] := by
      intro iv hiv t h1 h2
      rw [List.mem_singleton] at hiv
      subst hiv
      simp only at h1 h2
      by_cases htU : t ≤ U
      · obtain ⟨Q, hQ, hs⟩ := h _ (List.mem_singleton_self _) t h1 htU
        exact ⟨Q, hQ.trans (Finset.subset_insert _ _), hs⟩
      · obtain ⟨Q, hQ, hs⟩ := h _ (List.mem_singleton_self _) (t - x) (by simp only; omega) (by simp only; omega)
        have hxQ : x ∉ Q := fun hm => hx0 (hQ hm)
        refine ⟨insert x Q, Finset.insert_subset_insert _ hQ, ?_⟩
        rw [sum_insert hxQ, hs]
        omega
    have hdis' : ∀ y ∈ xs, y ∉ insert x S0 := by
      intro y hy hm
      rcases mem_insert.1 hm with rfl | hm
      · exact hx hy
      · exact hdis y (List.mem_cons_of_mem _ hy) hm
    refine validIvs_sub ?_ (validIvs_gapRun xs (insert x S0) (U + x) V hstep hnd' hdis' hg.2)
    intro y hy
    simp only [mem_union, mem_insert, mem_toFinset, List.mem_cons] at hy ⊢
    tauto

private def dsP (P : ℕ) (fs : List (ℕ × ℕ)) : List ℕ := (divsS fs).filter (fun d => decide (d < P))

private def dsLo (P : ℕ) (fs : List (ℕ × ℕ)) : List ℕ := (dsP P fs).filter (fun d => decide (d < 32))

private def dsHi (P : ℕ) (fs : List (ℕ × ℕ)) : List ℕ := (dsP P fs).filter (fun d => !decide (d < 32))

private def baseOK (P S : ℕ) (fs : List (ℕ × ℕ)) : Bool :=
  descB (divsS fs) &&
  (dsP P fs).all (fun d => decide (P % d = 0)) &&
  (decide (S < P + 38) ||
    (containedB [(19, (dsLo P fs).sum - 19)] (subsetSumIvs (dsLo P fs)) &&
      gapRun ((dsLo P fs).sum - 19) (S - P - 19) (dsHi P fs).reverse)) &&
  decide (1924 * P ≤ 1000 * S)

private lemma pp_of_baseOK {P S : ℕ} {fs : List (ℕ × ℕ)} (hS : ∑ d ∈ P.divisors, d = S)
    (hok : baseOK P S fs = true) : PP P ∧ 1924 * P ≤ 1000 * ∑ d ∈ P.divisors, d := by
  unfold baseOK at hok
  simp only [and_eq_true, or_eq_true] at hok
  obtain ⟨⟨⟨hnd, hdv⟩, hc⟩, hr⟩ := hok
  refine ⟨?_, by rw [hS]; exact of_decide_eq_true hr⟩
  have hndP : (dsP P fs).Nodup := (nodup_of_descB hnd).filter _
  have hsub : ∀ d ∈ dsP P fs, d ∈ P.properDivisors := by
    intro d hd
    have h4 := of_decide_eq_true (all_eq_true.1 hdv d hd)
    have h5 := of_decide_eq_true (List.mem_filter.1 hd).2
    exact mem_properDivisors.2 ⟨Nat.dvd_of_mod_eq_zero h4, h5⟩
  intro t ht htle
  rw [hS] at htle
  rcases hc with hc | ⟨hc1, hc2⟩
  · have := of_decide_eq_true hc
    omega
  · have hndLo : (dsLo P fs).Nodup := hndP.filter _
    have hv0 : ValidIvs (dsLo P fs).toFinset [(19, (dsLo P fs).sum - 19)] :=
      validIvs_contained (validIvs_subsetSumIvs _ hndLo) hc1
    have hndHi : (dsHi P fs).reverse.Nodup := List.nodup_reverse.2 (hndP.filter _)
    have hdis : ∀ x ∈ (dsHi P fs).reverse, x ∉ (dsLo P fs).toFinset := by
      intro x hx hx'
      have a1 := (List.mem_filter.1 (mem_reverse.1 hx)).2
      have a2 := (List.mem_filter.1 (mem_toFinset.1 hx')).2
      simp only [not_eq_true', decide_eq_false_iff_not, decide_eq_true_eq] at a1 a2
      exact a1 a2
    have hv := validIvs_gapRun _ _ _ _ hv0 hndHi hdis hc2
    have hv' : ValidIvs P.properDivisors [(19, S - P - 19)] := by
      refine validIvs_sub ?_ hv
      intro d hd
      rcases mem_union.1 hd with hd | hd
      · exact hsub d (List.mem_filter.1 (mem_toFinset.1 hd)).1
      · exact hsub d (List.mem_filter.1 (mem_reverse.1 (mem_toFinset.1 hd))).1
    exact hv' _ (List.mem_singleton_self _) t ht (by simp only; omega)

private lemma nd_contra {N d : ℕ} (hdef : ∀ x ∈ N.properDivisors, x.Deficient) (hd : d ∣ N)
    (hlt : d < N) (h : 2 * d ≤ ∑ x ∈ d.divisors, x) : False := by
  have hdp : 0 < d := Nat.pos_of_dvd_of_pos hd (by omega)
  have h1 := hdef d (mem_properDivisors.2 ⟨hd, hlt⟩)
  unfold Deficient at h1
  have := sum_div_split hdp
  omega

private def smallDiv (q : ℕ) : Bool := [3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73].any (fun d => decide (2 ≤ d) && decide (d < q) && q % d == 0)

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
  decide (2 * den ≤ num) || (decide (14 ≤ Nat.gcd num (2 * den)) && holesOK (Nat.gcd num (2 * den)))

private def floop (S A r cap : ℕ) : ℕ → ℕ → ℕ → Bool
  | 0, _, _ => false
  | n + 1, pw, s => decide (cap < pw) || (!bad (S * s - 2 * (A * pw)) && floop S A r cap n (pw * r) (1 + r * s))

private def leafD (lo cap S A d : ℕ) : Bool :=
  decide (2 * A ≤ S) || decide (cap < lo) || decide ((2 * A - 1) / d < lo) ||
  (decide (3 * min cap ((2 * A - 1) / d) + 37 + A ≤ S) &&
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

private def tN : ℕ → ℕ → ℕ
  | q, 0 => q
  | q, k + 1 => q * tN (q + 2) k

private def tD : ℕ → ℕ → ℕ
  | q, 0 => q - 1
  | q, k + 1 => (q - 1) * tD (q + 2) k

private def qloop (rec : ℕ → ℕ → ℕ → ℕ → Bool) (j : ℕ) : ℕ → ℕ → ℕ → ℕ → ℕ → Bool
  | 0, _, _, _, _ => false
  | n + 1, q, cap, num, den => decide (cap < q ^ (j + 1)) || decide (num * tN q j ≤ 2 * den * tD q j) ||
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

private lemma qsg {rec : ℕ → ℕ → ℕ → ℕ → Bool} {j cap num den : ℕ} (n m q : ℕ)
    (hs : segQ rec j cap num den n q = true) (h : qloop rec j m (q + 2 * n) cap num den = true) :
    qloop rec j (m + n) q cap num den = true :=
  qloop_seg rec j cap num den n m q hs h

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
      PP A ∧ 1924 * A ≤ 1000 * ∑ d ∈ A.divisors, d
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

private lemma gcd_tail : ∀ (k lo A N g : ℕ), tailC k lo A N → 886977 ≤ A → 886977 ∣ A → 37 ≤ lo + 2 * k →
    g ∣ ∑ d ∈ A.divisors, d → g ∣ 2 * A → 14 ≤ g → holesOK g = true →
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
    simp only [floop, or_eq_true, and_eq_true, decide_eq_true_eq, not_eq_true'] at h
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
    3 * r + 37 + A ≤ S ∧ bad (S * sigmaPE r f - 2 * (A * r ^ f)) = false := by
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
  have hJ := Nat.mul_le_mul_left 3 hmin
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

private lemma leaf_sound {lo cap A r f : ℕ} (hA : 886977 ≤ A) (hP0 : 886977 ∣ A) (hP : PP A)
    (hr0 : 1924 * A ≤ 1000 * ∑ d ∈ A.divisors, d) (hr : r.Prime) (hrA : ¬ r ∣ A)
    (hQ : 31 ≤ lo) (hlo : lo ≤ r) (hf : 0 < f) (hcap : r ^ f ≤ cap)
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
  unfold Abundant at hab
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
  have hP0N : 886977 ∣ A * r ^ f := Dvd.dvd.mul_right hP0 _
  have hP0le : 886977 ≤ A * r ^ f := le_trans hA (Nat.le_mul_of_pos_right A (by omega))
  have K1' : 2 * (A * r ^ f) < ∑ d ∈ (A * r ^ f).divisors, d := by rw [hσN]; exact K1
  by_cases hbig : 19 ≤ (∑ d ∈ (A * r ^ f).divisors, d) - 2 * (A * r ^ f)
  · obtain ⟨U, hU, hUs⟩ := hPN _ hbig (by omega)
    exact pseudoperfect_of_complement hNpos K1' hU hUs
  · rw [← hσN] at hbad
    obtain ⟨U, hU, hUs⟩ := small_rep hP0N hP0le (by omega) hbad
    exact pseudoperfect_of_complement hNpos K1' hU hUs

private lemma tD_pos : ∀ (k q : ℕ), 2 ≤ q → 0 < tD q k
  | 0, q, h => by simp only [tD]; omega
  | k + 1, q, h => by simp only [tD]; exact Nat.mul_pos (by omega) (tD_pos k (q + 2) (by omega))

private lemma sig_ratio {q l : ℕ} (e : ℕ) (hl : 2 ≤ l) (hlq : l ≤ q) :
    sigmaPE q e * (l - 1) ≤ q ^ e * l := by
  obtain ⟨s, rfl⟩ : ∃ s, q = s + 1 := ⟨q - 1, by omega⟩
  obtain ⟨m, rfl⟩ : ∃ m, l = m + 1 := ⟨l - 1, by omega⟩
  have hg := geo_sig s e
  rw [Nat.add_sub_cancel]
  have hms : m * (s + 1) ≤ (m + 1) * s := by nlinarith
  have k1 : sigmaPE (s + 1) e * m * (s + 1) ≤ (m + 1) * (s * sigmaPE (s + 1) e) := by
    calc sigmaPE (s + 1) e * m * (s + 1) = sigmaPE (s + 1) e * (m * (s + 1)) := by ring
      _ ≤ sigmaPE (s + 1) e * ((m + 1) * s) := Nat.mul_le_mul_left _ hms
      _ = (m + 1) * (s * sigmaPE (s + 1) e) := by ring
  have k2 : (m + 1) * (s * sigmaPE (s + 1) e) < (m + 1) * ((s + 1) * (s + 1) ^ e) :=
    Nat.mul_lt_mul_of_pos_left (by omega) (by omega)
  have k3 : (sigmaPE (s + 1) e * m) * (s + 1) < ((s + 1) ^ e * (m + 1)) * (s + 1) := by
    calc (sigmaPE (s + 1) e * m) * (s + 1) ≤ (m + 1) * (s * sigmaPE (s + 1) e) := k1
      _ < (m + 1) * ((s + 1) * (s + 1) ^ e) := k2
      _ = ((s + 1) ^ e * (m + 1)) * (s + 1) := by ring
  exact (Nat.lt_of_mul_lt_mul_right k3).le

private lemma tail_sig : ∀ (k lo A N : ℕ), tailC k lo A N → 0 < A → ∀ l, 2 ≤ l → l ≤ lo →
    (∑ d ∈ N.divisors, d) * (A * tD l k) ≤ (∑ d ∈ A.divisors, d) * (N * tN l k)
  | 0, lo, A, N, h, hA, l, hl, hllo => by
    obtain ⟨r, f, rfl, hr, hlo, hrA, hf, -, -⟩ := h
    rw [sig_mul_pow hr hrA f]
    have kr := sig_ratio f hl (hllo.trans hlo)
    simp only [tD, tN]
    calc (∑ d ∈ A.divisors, d) * sigmaPE r f * (A * (l - 1))
        = (∑ d ∈ A.divisors, d) * A * (sigmaPE r f * (l - 1)) := by ring
      _ ≤ (∑ d ∈ A.divisors, d) * A * (r ^ f * l) := Nat.mul_le_mul_left _ kr
      _ = (∑ d ∈ A.divisors, d) * (A * r ^ f * l) := by ring
  | k + 1, lo, A, N, h, hA, l, hl, hllo => by
    obtain ⟨q, e, hq, hqlo, hqA, he, ht⟩ := h
    have hpos : 0 < q ^ e := pow_pos hq.pos e
    have ih := tail_sig k (q + 2) (A * q ^ e) N ht (Nat.mul_pos hA hpos) (l + 2) (by omega) (by omega)
    rw [sig_mul_pow hq hqA e] at ih
    have kr := sig_ratio e hl (hllo.trans hqlo)
    simp only [tD, tN]
    have k1 : (∑ d ∈ N.divisors, d) * (A * ((l - 1) * tD (l + 2) k)) * q ^ e ≤
        (∑ d ∈ A.divisors, d) * (N * (l * tN (l + 2) k)) * q ^ e := by
      calc (∑ d ∈ N.divisors, d) * (A * ((l - 1) * tD (l + 2) k)) * q ^ e
          = (∑ d ∈ N.divisors, d) * (A * q ^ e * tD (l + 2) k) * (l - 1) := by ring
        _ ≤ (∑ d ∈ A.divisors, d) * sigmaPE q e * (N * tN (l + 2) k) * (l - 1) := Nat.mul_le_mul_right _ ih
        _ = (∑ d ∈ A.divisors, d) * (N * tN (l + 2) k) * (sigmaPE q e * (l - 1)) := by ring
        _ ≤ (∑ d ∈ A.divisors, d) * (N * tN (l + 2) k) * (q ^ e * l) := Nat.mul_le_mul_left _ kr
        _ = (∑ d ∈ A.divisors, d) * (N * (l * tN (l + 2) k)) * q ^ e := by ring
    exact Nat.le_of_mul_le_mul_right k1 hpos

private lemma ab_cut {k lo A N : ℕ} (ht : tailC k lo A N) (hA : 0 < A) (hlo : 2 ≤ lo)
    (hc : (∑ d ∈ A.divisors, d) * tN lo k ≤ 2 * A * tD lo k) (hab : N.Abundant) : False := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · simp [Abundant] at hab
  have h1 := tail_sig k lo A N ht hA lo hlo le_rfl
  have hD := tD_pos k lo hlo
  have hs := sum_div_split hN
  unfold Abundant at hab
  have h2 : (∑ d ∈ N.divisors, d) * (A * tD lo k) ≤ (2 * N) * (A * tD lo k) := by
    calc (∑ d ∈ N.divisors, d) * (A * tD lo k) ≤ (∑ d ∈ A.divisors, d) * (N * tN lo k) := h1
      _ = N * ((∑ d ∈ A.divisors, d) * tN lo k) := by ring
      _ ≤ N * (2 * A * tD lo k) := Nat.mul_le_mul_left _ hc
      _ = (2 * N) * (A * tD lo k) := by ring
  have h3 := Nat.le_of_mul_le_mul_right h2 (Nat.mul_pos hA hD)
  omega

private def tailA : ℕ → ℕ → ℕ → ℕ → Prop
  | 0, lo, A, N => ∃ r f, N = A * r ^ f ∧ r.Prime ∧ lo ≤ r ∧ ¬ r ∣ A ∧ 0 < f
  | k + 1, lo, A, N => ∃ q e, q.Prime ∧ lo ≤ q ∧ ¬ q ∣ A ∧ 0 < e ∧ tailA k (q + 2) (A * q ^ e) N

private lemma tail_sigA : ∀ (k lo A N : ℕ), tailA k lo A N → 0 < A → ∀ l, 2 ≤ l → l ≤ lo →
    (∑ d ∈ N.divisors, d) * (A * tD l k) ≤ (∑ d ∈ A.divisors, d) * (N * tN l k)
  | 0, lo, A, N, h, hA, l, hl, hllo => by
    obtain ⟨r, f, rfl, hr, hlo, hrA, hf⟩ := h
    rw [sig_mul_pow hr hrA f]
    have kr := sig_ratio f hl (hllo.trans hlo)
    simp only [tD, tN]
    calc (∑ d ∈ A.divisors, d) * sigmaPE r f * (A * (l - 1))
        = (∑ d ∈ A.divisors, d) * A * (sigmaPE r f * (l - 1)) := by ring
      _ ≤ (∑ d ∈ A.divisors, d) * A * (r ^ f * l) := Nat.mul_le_mul_left _ kr
      _ = (∑ d ∈ A.divisors, d) * (A * r ^ f * l) := by ring
  | k + 1, lo, A, N, h, hA, l, hl, hllo => by
    obtain ⟨q, e, hq, hqlo, hqA, he, ht⟩ := h
    have hpos : 0 < q ^ e := pow_pos hq.pos e
    have ih := tail_sigA k (q + 2) (A * q ^ e) N ht (Nat.mul_pos hA hpos) (l + 2) (by omega) (by omega)
    rw [sig_mul_pow hq hqA e] at ih
    have kr := sig_ratio e hl (hllo.trans hqlo)
    simp only [tD, tN]
    have k1 : (∑ d ∈ N.divisors, d) * (A * ((l - 1) * tD (l + 2) k)) * q ^ e ≤
        (∑ d ∈ A.divisors, d) * (N * (l * tN (l + 2) k)) * q ^ e := by
      calc (∑ d ∈ N.divisors, d) * (A * ((l - 1) * tD (l + 2) k)) * q ^ e
          = (∑ d ∈ N.divisors, d) * (A * q ^ e * tD (l + 2) k) * (l - 1) := by ring
        _ ≤ (∑ d ∈ A.divisors, d) * sigmaPE q e * (N * tN (l + 2) k) * (l - 1) := Nat.mul_le_mul_right _ ih
        _ = (∑ d ∈ A.divisors, d) * (N * tN (l + 2) k) * (sigmaPE q e * (l - 1)) := by ring
        _ ≤ (∑ d ∈ A.divisors, d) * (N * tN (l + 2) k) * (q ^ e * l) := Nat.mul_le_mul_left _ kr
        _ = (∑ d ∈ A.divisors, d) * (N * (l * tN (l + 2) k)) * q ^ e := by ring
    exact Nat.le_of_mul_le_mul_right k1 hpos

private lemma ab_cutA {k lo A N : ℕ} (ht : tailA k lo A N) (hA : 0 < A) (hlo : 2 ≤ lo)
    (hc : (∑ d ∈ A.divisors, d) * tN lo k ≤ 2 * A * tD lo k) (hab : N.Abundant) : False := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · simp [Abundant] at hab
  have h1 := tail_sigA k lo A N ht hA lo hlo le_rfl
  have hD := tD_pos k lo hlo
  have hs := sum_div_split hN
  unfold Abundant at hab
  have h2 : (∑ d ∈ N.divisors, d) * (A * tD lo k) ≤ (2 * N) * (A * tD lo k) := by
    calc (∑ d ∈ N.divisors, d) * (A * tD lo k) ≤ (∑ d ∈ A.divisors, d) * (N * tN lo k) := h1
      _ = N * ((∑ d ∈ A.divisors, d) * tN lo k) := by ring
      _ ≤ N * (2 * A * tD lo k) := Nat.mul_le_mul_left _ hc
      _ = (2 * N) * (A * tD lo k) := by ring
  have h3 := Nat.le_of_mul_le_mul_right h2 (Nat.mul_pos hA hD)
  omega

private lemma gBB_sound : ∀ (k lo cap A N : ℕ), gBB k lo cap (∑ d ∈ A.divisors, d) A = true →
    tailC k lo A N → N / A ≤ cap → 886977 ≤ A → 886977 ∣ A → 31 ≤ lo → 37 ≤ lo + 2 * k →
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
    have hAq : 886977 ≤ A * q ^ e := le_trans hA (Nat.le_mul_of_pos_right A hpos)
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
    have keyQ : ∀ (n q' : ℕ), q' % 2 = 1 → lo ≤ q' → q' ≤ q →
        qloop (gBB k) (k + 1) n q' cap (∑ d ∈ A.divisors, d) A = true → N.Pseudoperfect := by
      intro n
      induction n with
      | zero => intro q' _ _ _ h; simp [qloop] at h
      | succ n ihn =>
        intro q' hq'o hlq' hq'q h
        simp only [qloop, or_eq_true, and_eq_true, decide_eq_true_eq] at h
        rcases h with (h | hc) | ⟨h1, h2⟩
        · exfalso
          have c1 : q' ^ (k + 1 + 1) ≤ q ^ (k + 1 + 1) := Nat.pow_le_pow_left hq'q _
          have c2 : q ^ (k + 1 + 1) ≤ q ^ e * M := by
            rw [pow_succ']
            exact Nat.mul_le_mul (Nat.le_self_pow he.ne' q) hqk
          omega
        · exact (ab_cut (k := k + 1) (lo := q') ⟨q, e, hq, hq'q, hqA, he, ht'⟩ hApos (by omega) hc hab).elim
        · rcases Nat.eq_or_lt_of_le hq'q with heq | hlt
          · subst heq
            rcases h1 with h1 | h1
            · rw [sv_false hq] at h1; exact absurd h1 (by decide)
            · exact keyE 100 1 _ _ (pow_one _).symm (sigmaPE_one _).symm one_pos he h1
          · exact ihn (q' + 2) (by omega) (by omega) (by omega) h2
    rw [gBB] at h
    exact keyQ 100000 lo hodd le_rfl hqlo h

/- The link: n = 3^3 * 7^e * 13^e * 19^e times 4 further primes, the first at least 31. -/

private def PF (b1 b2 b3 : ℕ) : ℕ := 3 ^ 3 * 7 ^ b1 * 13 ^ b2 * 19 ^ b3

private def SF (b1 b2 b3 : ℕ) : ℕ := sigmaPE 3 3 * sigmaPE 7 b1 * sigmaPE 13 b2 * sigmaPE 19 b3

private lemma sigPF (b1 b2 b3 : ℕ) : ∑ d ∈ (PF b1 b2 b3).divisors, d = SF b1 b2 b3 := by
  unfold PF SF
  rw [sig_mul_pow (A := 3 ^ 3 * 7 ^ b1 * 13 ^ b2) (q := 19) (by norm_num) (ndvd_mul2 (by norm_num) (ndvd_mul2 (by norm_num) (ndvd_pow (by norm_num) (by norm_num) (by norm_num)) (ndvd_pow (by norm_num) (by norm_num) (by norm_num))) (ndvd_pow (by norm_num) (by norm_num) (by norm_num))) b3,
    sig_mul_pow (A := 3 ^ 3 * 7 ^ b1) (q := 13) (by norm_num) (ndvd_mul2 (by norm_num) (ndvd_pow (by norm_num) (by norm_num) (by norm_num)) (ndvd_pow (by norm_num) (by norm_num) (by norm_num))) b2,
    sig_mul_pow (A := 3 ^ 3) (q := 7) (by norm_num) (ndvd_pow (by norm_num) (by norm_num) (by norm_num)) b1,
    sum_divisors_prime_pow_eq_sigmaPE (by norm_num)]

private lemma ndvdPF {b1 b2 b3 q : ℕ} (hq : q.Prime) (h : 19 < q) : ¬ q ∣ PF b1 b2 b3 := by
  unfold PF
  exact (ndvd_mul2 hq (ndvd_mul2 hq (ndvd_mul2 hq (ndvd_pow hq (by norm_num) (by omega)) (ndvd_pow hq (by norm_num) (by omega))) (ndvd_pow hq (by norm_num) (by omega))) (ndvd_pow hq (by norm_num) (by omega)))

private lemma P0_le {b1 b2 b3 : ℕ} (hb1 : 1 ≤ b1) (hb2 : 1 ≤ b2) (hb3 : 2 ≤ b3) : 886977 ≤ PF b1 b2 b3 := by
  unfold PF
  calc (886977 : ℕ) = 3 ^ 3 * 7 ^ 1 * 13 ^ 1 * 19 ^ 2 := by norm_num
    _ ≤ 3 ^ 3 * 7 ^ b1 * 13 ^ b2 * 19 ^ b3 := by gcongr; all_goals omega

private lemma P0_dvd {b1 b2 b3 : ℕ} (hb1 : 1 ≤ b1) (hb2 : 1 ≤ b2) (hb3 : 2 ≤ b3) : 886977 ∣ PF b1 b2 b3 := by
  unfold PF
  rw [show (886977 : ℕ) = 3 ^ 3 * 7 ^ 1 * 13 ^ 1 * 19 ^ 2 by norm_num]
  exact (mul_dvd_mul (mul_dvd_mul (mul_dvd_mul (dvd_refl _) (pow_dvd_pow 7 hb1)) (pow_dvd_pow 13 hb2)) (pow_dvd_pow 19 hb3))

private def RQ (q : ℕ) : ℕ := (q + 2) * (q + 4) * (q + 6)

private lemma RQ_mono {a b : ℕ} (h : a ≤ b) : RQ a ≤ RQ b := by
  unfold RQ; gcongr

private def covB (_b1 _b2 _b3 q : ℕ) : Bool :=
  (decide (33 ≤ q))

private def caseOK (b1 b2 b3 q e : ℕ) : Bool :=
  !decide (PF b1 b2 b3 * q ^ e * RQ q < 10 ^ 21) || covB b1 b2 b3 q ||
  decide (SF b1 b2 b3 * sigmaPE q e * tN (q + 2) 2 ≤ 2 * (PF b1 b2 b3 * q ^ e) * tD (q + 2) 2) ||
  (decide (4 * q + 41 ≤ PF b1 b2 b3) && (
  (decide (14 ≤ Nat.gcd (SF b1 b2 b3 * sigmaPE q e) (2 * (PF b1 b2 b3 * q ^ e))) &&
    holesOK (Nat.gcd (SF b1 b2 b3 * sigmaPE q e) (2 * (PF b1 b2 b3 * q ^ e)))) ||
  gBB 2 (q + 2) ((10 ^ 21 - 1) / (PF b1 b2 b3 * q ^ e)) (SF b1 b2 b3 * sigmaPE q e) (PF b1 b2 b3 * q ^ e)))

private def qsR (b1 b2 b3 lo cnt : ℕ) : Bool :=
  (range' lo cnt 2).all (fun q => smallDiv q || (range' 1 6).all (fun e => caseOK b1 b2 b3 q e))

private def qsOK (b1 b2 b3 : ℕ) : Bool := qsR b1 b2 b3 31 2881

private def boxOK (b1 b2 b3 : ℕ) : Bool :=
  !decide (PF b1 b2 b3 * 1324785 < 10 ^ 21) || decide (2 * PF b1 b2 b3 ≤ SF b1 b2 b3) ||
    (baseOK (PF b1 b2 b3) (SF b1 b2 b3) [(3, 3), (7, b1), (13, b2), (19, b3)] && qsOK b1 b2 b3)

private lemma qs_cut {b1 b2 b3 : ℕ} (c : ℕ) (h1 : qsR b1 b2 b3 31 c = true)
    (hout : 10 ^ 21 ≤ PF b1 b2 b3 * (31 + 2 * c) * RQ (31 + 2 * c)) : qsOK b1 b2 b3 = true := by
  unfold qsOK qsR at *
  rw [all_eq_true] at h1 ⊢
  intro q hq
  obtain ⟨i, hi, rfl⟩ := mem_range'.1 hq
  by_cases hic : i < c
  · exact h1 _ (mem_range'.2 ⟨i, hic, rfl⟩)
  · have hqq : 31 + 2 * c ≤ 31 + 2 * i := by omega
    refine Bool.or_eq_true_iff.2 (Or.inr (all_eq_true.2 fun e he => ?_))
    rw [mem_range'_1] at he
    have k0 : 31 + 2 * i ≤ (31 + 2 * i) ^ e := Nat.le_self_pow (by omega) _
    have k1 : PF b1 b2 b3 * (31 + 2 * c) * RQ (31 + 2 * c) ≤ PF b1 b2 b3 * (31 + 2 * i) ^ e * RQ (31 + 2 * i) :=
      Nat.mul_le_mul (Nat.mul_le_mul_left _ (hqq.trans k0)) (RQ_mono hqq)
    unfold caseOK
    simp only [show ¬ (PF b1 b2 b3 * (31 + 2 * i) ^ e * RQ (31 + 2 * i) < 10 ^ 21) by omega, decide_false, Bool.not_false, Bool.true_or]

private def baseB (b1 b2 b3 : ℕ) : Bool := baseOK (PF b1 b2 b3) (SF b1 b2 b3) [(3, 3), (7, b1), (13, b2), (19, b3)]

private lemma box_of {b1 b2 b3 : ℕ} (hb : baseB b1 b2 b3 = true) (hq : qsOK b1 b2 b3 = true) : boxOK b1 b2 b3 = true := by
  simp only [baseB] at hb
  simp only [boxOK, hb, hq, Bool.and_self, Bool.or_true]

private lemma qs_split {b1 b2 b3 : ℕ} (lo a c : ℕ) (h1 : qsR b1 b2 b3 lo a = true) (h2 : qsR b1 b2 b3 (lo + 2 * a) c = true) : qsR b1 b2 b3 lo (a + c) = true := by
  unfold qsR at *
  rw [← List.range'_append, List.all_append, h1, h2, Bool.and_self]

private lemma caseOK_of {b1 b2 b3 q e : ℕ} (hk : 4 * q + 41 ≤ PF b1 b2 b3) (h : gBB 2 (q + 2) ((10 ^ 21 - 1) / (PF b1 b2 b3 * q ^ e)) (SF b1 b2 b3 * sigmaPE q e) (PF b1 b2 b3 * q ^ e) = true) : caseOK b1 b2 b3 q e = true := by
  unfold caseOK
  simp only [h, decide_eq_true hk, Bool.or_true, Bool.and_true]

private def ckp1 (ν0 : _) (ν1 : _) (ν2 : _) (h : baseB ν0 ν1 ν2 = true := by decide +kernel) :
    PLift (baseB ν0 ν1 ν2 = true) := ⟨h⟩

private def XB1 := ckp1 1 1 2
private def ckp2 (ν0 : _) (ν1 : _) (ν2 : _) (ν3 : _) (ν4 : _) (h : qsR ν0 ν1 ν2 ν3 ν4 = true := by decide +kernel) :
    PLift (qsR ν0 ν1 ν2 ν3 ν4 = true) := ⟨h⟩

private def QS2 := ckp2 1 1 2 31 250
private def QS3 := ckp2 1 1 2 531 250
private def QS4 := ckp2 1 1 2 1031 250
private def QS5 := ckp2 1 1 2 1531 250
private def QS6 := ckp2 1 1 2 2031 250
private def QS7 := ckp2 1 1 2 2531 250
private def QS8 := ckp2 1 1 2 3031 250
private def QS9 := ckp2 1 1 2 3531 250
private def QS10 := ckp2 1 1 2 4031 250
private def QS11 := ckp2 1 1 2 4531 250
private def QS12 := ckp2 1 1 2 5031 250
private def QS13 := ckp2 1 1 2 5531 131
private def X0 : PLift (boxOK 1 1 2 = true) := ⟨box_of XB1.down (qs_split 31 250 2631 QS2.down (qs_split 531 250 2381 QS3.down (qs_split 1031 250 2131 QS4.down (qs_split 1531 250 1881 QS5.down (qs_split 2031 250 1631 QS6.down (qs_split 2531 250 1381 QS7.down (qs_split 3031 250 1131 QS8.down (qs_split 3531 250 881 QS9.down (qs_split 4031 250 631 QS10.down (qs_split 4531 250 381 QS11.down (qs_split 5031 250 131 QS12.down QS13.down)))))))))))⟩

private def XB14 := ckp1 1 1 3
private def QS15 := ckp2 1 1 3 31 250
private def QS16 := ckp2 1 1 3 531 250
private def QS17 := ckp2 1 1 3 1031 250
private def QS18 := ckp2 1 1 3 1531 250
private def QS19 := ckp2 1 1 3 2031 250
private def QS20 := ckp2 1 1 3 2531 121
private def X1 : PLift (boxOK 1 1 3 = true) := ⟨box_of XB14.down (qs_cut 1371 (qs_split 31 250 1121 QS15.down (qs_split 531 250 871 QS16.down (qs_split 1031 250 621 QS17.down (qs_split 1531 250 371 QS18.down (qs_split 2031 250 121 QS19.down QS20.down))))) (by decide +kernel))⟩

private def XB21 := ckp1 1 1 4
private def QS22 := ckp2 1 1 4 31 250
private def QS23 := ckp2 1 1 4 531 250
private def QS24 := ckp2 1 1 4 1031 148
private def X2 : PLift (boxOK 1 1 4 = true) := ⟨box_of XB21.down (qs_cut 648 (qs_split 31 250 398 QS22.down (qs_split 531 250 148 QS23.down QS24.down)) (by decide +kernel))⟩

private def XB25 := ckp1 1 1 5
private def QS26 := ckp2 1 1 5 31 250
private def QS27 := ckp2 1 1 5 531 52
private def X3 : PLift (boxOK 1 1 5 = true) := ⟨box_of XB25.down (qs_cut 302 (qs_split 31 250 52 QS26.down QS27.down) (by decide +kernel))⟩

private lemma bq {b1 b2 b3 : ℕ} (c : ℕ) (hb : baseB b1 b2 b3 = true := by decide +kernel)
    (h1 : qsR b1 b2 b3 31 c = true := by decide +kernel)
    (h2 : 10 ^ 21 ≤ PF b1 b2 b3 * (31 + 2 * c) * RQ (31 + 2 * c) := by decide +kernel) :
    boxOK b1 b2 b3 = true := box_of hb (qs_cut c h1 h2)

private def X4 : PLift (boxOK 1 1 6 = true) := ⟨bq 136⟩
private def X5 : PLift (boxOK 1 1 7 = true) := ⟨bq 57⟩
private def X6 : PLift (boxOK 1 1 8 = true) := ⟨bq 19⟩
private def XB28 := ckp1 1 2 2
private def ckp3 (ν0 : _) (ν1 : _) (ν2 : _) (ν3 : _) (ν4 : _) (ν5 : _) (ν6 : _) (h : qloop (gBB ν0) ν1 ν2 ν3 ν4 ν5 ν6 = true := by decide +kernel) :
    PLift (qloop (gBB ν0) ν1 ν2 ν3 ν4 ν5 ν6 = true) := ⟨h⟩

private def T29 := ckp3 0 1 78563 43663 3554740179 562603253760 281314512297
private def ckp4 (ν0 : _) (ν1 : _) (ν2 : _) (ν3 : _) (ν4 : _) (ν5 : _) (ν6 : _) (h : segQ (gBB ν0) ν1 ν2 ν3 ν4 ν5 ν6 = true := by decide +kernel) :
    PLift (segQ (gBB ν0) ν1 ν2 ν3 ν4 ν5 ν6 = true) := ⟨h⟩

private def S30 := ckp4 0 1 3554740179 562603253760 281314512297 1133 41397
private def S31 := ckp4 0 1 3554740179 562603253760 281314512297 1562 38273
private def S32 := ckp4 0 1 3554740179 562603253760 281314512297 1566 35141
private def S33 := ckp4 0 1 3554740179 562603253760 281314512297 1557 32027
private def S34 := ckp4 0 1 3554740179 562603253760 281314512297 1570 28887
private def S35 := ckp4 0 1 3554740179 562603253760 281314512297 1562 25763
private def S36 := ckp4 0 1 3554740179 562603253760 281314512297 1567 22629
private def S37 := ckp4 0 1 3554740179 562603253760 281314512297 1565 19499
private def S38 := ckp4 0 1 3554740179 562603253760 281314512297 1569 16361
private def S39 := ckp4 0 1 3554740179 562603253760 281314512297 1566 13229
private def S40 := ckp4 0 1 3554740179 562603253760 281314512297 1568 10093
private def S41 := ckp4 0 1 3554740179 562603253760 281314512297 1573 6947
private def S42 := ckp4 0 1 3554740179 562603253760 281314512297 1578 3791
private def S43 := ckp4 0 1 3554740179 562603253760 281314512297 1501 789
private lemma O44 : gBB 1 789 3554740179 562603253760 281314512297 = true :=
  gBB_succ (k := 0) (qsg 1501 98499 789 S43.down (qsg 1578 96921 3791 S42.down (qsg 1573 95348 6947 S41.down (qsg 1568 93780 10093 S40.down (qsg 1566 92214 13229 S39.down (qsg 1569 90645 16361 S38.down (qsg 1565 89080 19499 S37.down (qsg 1567 87513 22629 S36.down (qsg 1562 85951 25763 S35.down (qsg 1570 84381 28887 S34.down (qsg 1557 82824 32027 S33.down (qsg 1566 81258 35141 S32.down (qsg 1562 79696 38273 S31.down (qsg 1133 78563 41397 S30.down T29.down))))))))))))))

private def ckp5 (ν0 : _) (ν1 : _) (ν3 : _) (ν4 : _) (ν5 : _) (ν6 : _) (h : (gtest ν0 ν1 || gBB 1 ν3 ν4 ν5 ν6) = true := by decide +kernel) :
    PLift ((gtest ν0 ν1 || gBB 1 ν3 ν4 ν5 ν6) = true) := ⟨h⟩

private def H45 := ckp5 442769474672640 221394521177739 789 4516823 442769474672640 221394521177739
private def ckp6 (ν2 : _) (ν3 : _) (ν4 : _) (ν5 : _) (ν6 : _) (ν7 : _) (ν8 : _) (h : eloop (gBB 1) 2 ν2 ν3 ν4 ν5 ν6 ν7 ν8 = true := by decide +kernel) :
    PLift (eloop (gBB 1) 2 ν2 ν3 ν4 ν5 ν6 ν7 ν8 = true) := ⟨h⟩

private def E46 := ckp6 787 2797580521438 713963520 357451731 98 487443403 488063560
private def T47 := ckp3 0 1 90542 19741 3399247292 588305940480 294182774613
private def S48 := ckp4 0 1 3399247292 588305940480 294182774613 99 19543
private def S49 := ckp4 0 1 3399247292 588305940480 294182774613 1566 16411
private def S50 := ckp4 0 1 3399247292 588305940480 294182774613 1567 13277
private def S51 := ckp4 0 1 3399247292 588305940480 294182774613 1569 10139
private def S52 := ckp4 0 1 3399247292 588305940480 294182774613 1574 6991
private def S53 := ckp4 0 1 3399247292 588305940480 294182774613 1576 3839
private def S54 := ckp4 0 1 3399247292 588305940480 294182774613 1507 825
private lemma O55 : gBB 1 825 3399247292 588305940480 294182774613 = true :=
  gBB_succ (k := 0) (qsg 1507 98493 825 S54.down (qsg 1576 96917 3839 S53.down (qsg 1574 95343 6991 S52.down (qsg 1569 93774 10139 S51.down (qsg 1567 92207 13277 S50.down (qsg 1566 90641 16411 S49.down (qsg 99 90542 19543 S48.down T47.down)))))))

private def H56 := ckp5 484176502978560 242112423506499 825 4130312 484176502978560 242112423506499
private def E57 := ckp6 823 2797580521438 713963520 357451731 98 557441767 558119920
private def T58 := ckp3 0 1 91333 18165 3374644778 592589721600 296327484999
private def S59 := ckp4 0 1 3374644778 592589721600 296327484999 871 16423
private def S60 := ckp4 0 1 3374644778 592589721600 296327484999 1566 13291
private def S61 := ckp4 0 1 3374644778 592589721600 296327484999 1571 10149
private def S62 := ckp4 0 1 3374644778 592589721600 296327484999 1574 7001
private def S63 := ckp4 0 1 3374644778 592589721600 296327484999 1575 3851
private def S64 := ckp4 0 1 3374644778 592589721600 296327484999 1510 831
private lemma O65 : gBB 1 831 3374644778 592589721600 296327484999 = true :=
  gBB_succ (k := 0) (qsg 1510 98490 831 S64.down (qsg 1575 96915 3851 S63.down (qsg 1574 95341 7001 S62.down (qsg 1571 93770 10149 S61.down (qsg 1566 92204 13291 S60.down (qsg 871 91333 16423 S59.down T58.down))))))

private def H66 := ckp5 491257593169920 245655485064171 831 4070741 491257593169920 245655485064171
private def E67 := ckp6 829 2797580521438 713963520 357451731 98 569722789 570410860
private def T68 := ckp3 0 1 93859 13143 3256787568 614008627200 307051036929
private def S69 := ckp4 0 1 3256787568 614008627200 307051036929 1477 10189
private def S70 := ckp4 0 1 3256787568 614008627200 307051036929 1573 7043
private def S71 := ckp4 0 1 3256787568 614008627200 307051036929 1575 3893
private def S72 := ckp4 0 1 3256787568 614008627200 307051036929 1516 861
private lemma O73 : gBB 1 861 3256787568 614008627200 307051036929 = true :=
  gBB_succ (k := 0) (qsg 1516 98484 861 S72.down (qsg 1575 96909 3893 S71.down (qsg 1573 95336 7043 S70.down (qsg 1477 93859 10189 S69.down T68.down))))

private def H74 := ckp5 527434124728320 263756840722011 861 3791370 527434124728320 263756840722011
private def E75 := ckp6 859 2797580521438 713963520 357451731 98 633839779 634578520
private def T76 := ckp3 0 1 94759 11361 3189943582 626859970560 313485168087
private def S77 := ckp4 0 1 3189943582 626859970560 313485168087 575 10211
private def S78 := ckp4 0 1 3189943582 626859970560 313485168087 1571 7069
private def S79 := ckp4 0 1 3189943582 626859970560 313485168087 1576 3917
private def S80 := ckp4 0 1 3189943582 626859970560 313485168087 1519 879
private lemma O81 : gBB 1 879 3189943582 626859970560 313485168087 = true :=
  gBB_succ (k := 0) (qsg 1519 98481 879 S80.down (qsg 1576 96905 3917 S79.down (qsg 1571 95334 7069 S78.down (qsg 575 94759 10211 S77.down T76.down))))

private def H82 := ckp5 549756908144640 274926492412299 879 3637335 549756908144640 274926492412299
private def E83 := ckp6 877 2797580521438 713963520 357451731 98 674526133 675296140
private def T84 := ckp3 0 1 95775 9359 3084432768 648278876160 324208720017
private def S85 := ckp4 0 1 3084432768 648278876160 324208720017 1125 7109
private def S86 := ckp4 0 1 3084432768 648278876160 324208720017 1578 3953
private def S87 := ckp4 0 1 3084432768 648278876160 324208720017 1522 909
private lemma O88 : gBB 1 909 3084432768 648278876160 324208720017 = true :=
  gBB_succ (k := 0) (qsg 1522 98478 909 S87.down (qsg 1578 96900 3953 S86.down (qsg 1125 95775 7109 S85.down T84.down)))

private def H89 := ckp5 587989654640640 294057309055419 909 3400697 587989654640640 294057309055419
private def E90 := ckp6 907 2797580521438 713963520 357451731 98 746142643 746966200
private def T91 := ckp3 0 1 96076 8769 3044157259 656846438400 328498140789
private def S92 := ckp4 0 1 3044157259 656846438400 328498140789 820 7129
private def S93 := ckp4 0 1 3044157259 656846438400 328498140789 1578 3973
private def S94 := ckp4 0 1 3044157259 656846438400 328498140789 1526 921
private lemma O95 : gBB 1 921 3044157259 656846438400 328498140789 = true :=
  gBB_succ (k := 0) (qsg 1526 98474 921 S94.down (qsg 1578 96896 3973 S93.down (qsg 820 96076 7129 S92.down T91.down)))

private def H96 := ckp5 603642590853120 301889791385091 921 3312467 603642590853120 301889791385091
private def E97 := ckp6 919 2797580521438 713963520 357451731 98 776151559 776997040
private def T98 := ckp3 0 1 96939 7091 2893051211 691116687360 345655823877
private def S99 := ckp4 0 1 2893051211 691116687360 345655823877 1526 4039
private def S100 := ckp4 0 1 2893051211 691116687360 345655823877 1535 969
private lemma O101 : gBB 1 969 2893051211 691116687360 345655823877 = true :=
  gBB_succ (k := 0) (qsg 1535 98465 969 S100.down (qsg 1526 96939 4039 S99.down T98.down))

private def H102 := ckp5 668310550640640 334249181689059 969 2991779 668310550640640 334249181689059
private def E103 := ckp6 967 2797580521438 713963520 357451731 98 904231063 905167120
private def T104 := ckp3 0 1 97306 6387 2805998516 712535592960 356379375807
private def S105 := ckp4 0 1 2805998516 712535592960 356379375807 1153 4081
private def S106 := ckp4 0 1 2805998516 712535592960 356379375807 1541 999
private lemma O107 : gBB 1 999 2805998516 712535592960 356379375807 = true :=
  gBB_succ (k := 0) (qsg 1541 98459 999 S106.down (qsg 1153 97306 4081 S105.down T104.down))

private def H108 := ckp5 710398700144640 355310237679579 999 2814441 710398700144640 355310237679579
private def E109 := ckp6 997 2797580521438 713963520 357451731 98 991026973 992021980
private def T110 := ckp3 0 1 97429 6153 2772626879 721103155200 360668796579
private def S111 := ckp4 0 1 2772626879 721103155200 360668796579 1030 4093
private def S112 := ckp4 0 1 2772626879 721103155200 360668796579 1541 1011
private lemma O113 : gBB 1 1011 2772626879 721103155200 360668796579 = true :=
  gBB_succ (k := 0) (qsg 1541 98459 1011 S112.down (qsg 1030 97429 4093 S111.down T110.down))

private def H114 := ckp5 727593797560320 363914815748211 1011 2747895 727593797560320 363914815748211
private def E115 := ckp6 1009 2797580521438 713963520 357451731 98 1027243729 1028262820
private def T116 := ckp3 0 1 97644 5747 2708209604 738238279680 369247638123
private def S117 := ckp4 0 1 2708209604 738238279680 369247638123 808 4131
private def S118 := ckp4 0 1 2708209604 738238279680 369247638123 1548 1035
private lemma O119 : gBB 1 1035 2708209604 738238279680 369247638123 = true :=
  gBB_succ (k := 0) (qsg 1548 98452 1035 S118.down (qsg 808 97644 4131 S117.down T116.down))

private def H120 := ckp5 762600856872960 381432810181059 1035 2621693 762600856872960 381432810181059
private def E121 := ckp6 1033 2797580521438 713963520 357451731 98 1102302937 1103371060
private def T122 := ckp3 0 1 97784 5485 2661827327 751089623040 375681769281
private def S123 := ckp4 0 1 2661827327 751089623040 375681769281 665 4155
private def S124 := ckp4 0 1 2661827327 751089623040 375681769281 1551 1053
private lemma O125 : gBB 1 1053 2661827327 751089623040 375681769281 = true :=
  gBB_succ (k := 0) (qsg 1551 98449 1053 S124.down (qsg 665 97784 4155 S123.down T122.down))

private def H126 := ckp5 789395907778560 394841539514331 1053 2532661 789395907778560 394841539514331
private def E127 := ckp6 1051 2797580521438 713963520 357451731 98 1160935651 1162041304
private def T128 := ckp3 0 1 97908 5255 2617007035 763940966400 382115900439
private def S129 := ckp4 0 1 2617007035 763940966400 382115900439 537 4181
private def S130 := ckp4 0 1 2617007035 763940966400 382115900439 1555 1071
private lemma O131 : gBB 1 1071 2617007035 763940966400 382115900439 = true :=
  gBB_succ (k := 0) (qsg 1555 98445 1071 S130.down (qsg 537 97908 4181 S129.down T128.down))

private def H132 := ckp5 816653607045120 408481897569291 1071 2448088 816653607045120 408481897569291
private def E133 := ckp6 1069 2797580521438 713963520 357451731 98 1221611509 1222755340
private def T134 := ckp3 0 1 98020 5049 2573671132 776792309760 388550031597
private def S135 := ckp4 0 1 2573671132 776792309760 388550031597 424 4201
private def S136 := ckp4 0 1 2573671132 776792309760 388550031597 1556 1089
private lemma O137 : gBB 1 1089 2573671132 776792309760 388550031597 = true :=
  gBB_succ (k := 0) (qsg 1556 98444 1089 S136.down (qsg 424 98020 4201 S135.down T134.down))

private def H138 := ckp5 844373954672640 422353884345939 1089 2367682 844373954672640 422353884345939
private def E139 := ckp6 1087 2797580521438 713963520 357451731 98 1284365503 1285548160
private def T140 := ckp3 0 1 98054 4987 2559543020 781076090880 390694741983
private def S141 := ckp4 0 1 2559543020 781076090880 390694741983 388 4211
private def S142 := ckp4 0 1 2559543020 781076090880 390694741983 1558 1095
private lemma O143 : gBB 1 1095 2559543020 781076090880 390694741983 = true :=
  gBB_succ (k := 0) (qsg 1558 98442 1095 S142.down (qsg 388 98054 4211 S141.down T140.down))

private def H144 := ckp5 853716881295360 427029352987419 1095 2341759 853716881295360 427029352987419
private def E145 := ckp6 1093 2797580521438 713963520 357451731 98 1305751357 1306947100
private def T146 := ckp3 0 1 98212 4701 2491166982 802494996480 401418293913
private def S147 := ckp4 0 1 2491166982 802494996480 401418293913 224 4253
private def S148 := ckp4 0 1 2491166982 802494996480 401418293913 1564 1125
private lemma O149 : gBB 1 1125 2491166982 802494996480 401418293913 = true :=
  gBB_succ (k := 0) (qsg 1564 98436 1125 S148.down (qsg 224 98212 4253 S147.down T146.down))

private def H150 := ckp5 901202595010560 450792744064299 1125 2218314 901202595010560 450792744064299
private def E151 := ckp6 1123 2797580521438 713963520 357451731 98 1416247867 1417510120
private def T152 := ckp3 0 1 98241 4649 2477927831 806778777600 403563004299
private def S153 := ckp4 0 1 2477927831 806778777600 403563004299 195 4259
private def S154 := ckp4 0 1 2477927831 806778777600 403563004299 1564 1131
private lemma O155 : gBB 1 1131 2477927831 806778777600 403563004299 = true :=
  gBB_succ (k := 0) (qsg 1564 98436 1131 S154.down (qsg 195 98241 4259 S153.down T152.down))

private def H156 := ckp5 910853953873920 455622631853571 1131 2194798 910853953873920 455622631853571
private def E157 := ckp6 1129 2797580521438 713963520 357451731 98 1439069689 1440345460
private def T158 := ckp3 0 1 98349 4457 2426349107 823913902080 412141845843
private def S159 := ckp4 0 1 2426349107 823913902080 412141845843 87 4283
private def S160 := ckp4 0 1 2426349107 823913902080 412141845843 1564 1155
private lemma O161 : gBB 1 1155 2426349107 823913902080 412141845843 = true :=
  gBB_succ (k := 0) (qsg 1564 98436 1155 S160.down (qsg 87 98349 4283 S159.down T158.down))

private def H162 := ckp5 949973443061760 475199548256979 1155 2104379 949973443061760 475199548256979
private def E163 := ckp6 1153 2797580521438 713963520 357451731 98 1532808577 1534139140
private def T164 := ckp3 0 1 98422 4329 2389052537 836765245440 418575977001
private def S165 := ckp4 0 1 2389052537 836765245440 418575977001 12 4305
private def S166 := ckp4 0 1 2389052537 836765245440 418575977001 1566 1173
private lemma O167 : gBB 1 1173 2389052537 836765245440 418575977001 = true :=
  gBB_succ (k := 0) (qsg 1566 98434 1173 S166.down (qsg 12 98422 4305 S165.down T164.down))

private def H168 := ckp5 979852816373760 490152469068171 1173 2040181 979852816373760 490152469068171
private def E169 := ckp6 1171 2797580521438 713963520 357451731 98 1605723211 1607095624
private def T170 := ckp3 0 1 98532 4139 2329375954 858184151040 429299528931
private def S171 := ckp4 0 1 2329375954 858184151040 429299528931 1468 1203
private lemma O172 : gBB 1 1203 2329375954 858184151040 429299528931 = true :=
  gBB_succ (k := 0) (qsg 1468 98532 1203 S171.down T170.down)

private def H173 := ckp5 1030679879362560 515588734246131 1203 1939530 1030679879362560 515588734246131
private def E174 := ckp6 1201 2797580521438 713963520 357451731 98 1732323601 1733767204
private def T175 := ckp3 0 1 98573 4069 2306331839 866751713280 433588949703
private def S176 := ckp4 0 1 2306331839 866751713280 433588949703 1427 1215
private lemma O177 : gBB 1 1215 2306331839 866751713280 433588949703 = true :=
  gBB_succ (k := 0) (qsg 1427 98573 1215 S176.down T175.down)

private def H178 := ckp5 1051370542172160 525943395989739 1215 1901345 1051370542172160 525943395989739
private def E179 := ckp6 1213 2797580521438 713963520 357451731 98 1784770597 1786243180
private def T180 := ckp3 0 1 98649 3941 2261584900 883886837760 442167791247
private def S181 := ckp4 0 1 2261584900 883886837760 442167791247 1351 1239
private lemma O182 : gBB 1 1239 2261584900 883886837760 442167791247 = true :=
  gBB_succ (k := 0) (qsg 1351 98649 1239 S181.down T180.down)

private def H183 := ckp5 1093368732272640 546961557772539 1239 1828282 1093368732272640 546961557772539
private def E184 := ckp6 1237 2797580521438 713963520 357451731 98 1892819053 1894350460
private def T185 := ckp3 0 1 98685 3881 2239856302 892454400000 446457212019
private def S186 := ckp4 0 1 2239856302 892454400000 446457212019 1315 1251
private lemma O187 : gBB 1 1251 2239856302 892454400000 446457212019 = true :=
  gBB_succ (k := 0) (qsg 1315 98685 1251 S186.down T185.down)

private def H188 := ckp5 1114676259563520 557625057811731 1251 1793319 1114676259563520 557625057811731
private def E189 := ckp6 1249 2797580521438 713963520 357451731 98 1948441249 1950002500
private def T190 := ckp3 1 2 98877 2279 2797580521438 713963520 357451731
private def S191 := ckp4 1 2 2797580521438 713963520 357451731 98 2083
private def S192 := ckp4 1 2 2797580521438 713963520 357451731 66 1951
private def S193 := ckp4 1 2 2797580521438 713963520 357451731 39 1873
private def S194 := ckp4 1 2 2797580521438 713963520 357451731 36 1801
private def S195 := ckp4 1 2 2797580521438 713963520 357451731 9 1783
private def S196 := ckp4 1 2 2797580521438 713963520 357451731 15 1753
private def S197 := ckp4 1 2 2797580521438 713963520 357451731 27 1699
private def S198 := ckp4 1 2 2797580521438 713963520 357451731 22 1655
private def S199 := ckp4 1 2 2797580521438 713963520 357451731 17 1621
private def S200 := ckp4 1 2 2797580521438 713963520 357451731 12 1597
private def S201 := ckp4 1 2 2797580521438 713963520 357451731 9 1579
private def S202 := ckp4 1 2 2797580521438 713963520 357451731 18 1543
private def S203 := ckp4 1 2 2797580521438 713963520 357451731 6 1531
private def S204 := ckp4 1 2 2797580521438 713963520 357451731 21 1489
private def S205 := ckp4 1 2 2797580521438 713963520 357451731 9 1471
private def S206 := ckp4 1 2 2797580521438 713963520 357451731 6 1459
private def S207 := ckp4 1 2 2797580521438 713963520 357451731 3 1453
private def S208 := ckp4 1 2 2797580521438 713963520 357451731 3 1447
private def S209 := ckp4 1 2 2797580521438 713963520 357451731 12 1423
private def S210 := ckp4 1 2 2797580521438 713963520 357451731 21 1381
private def S211 := ckp4 1 2 2797580521438 713963520 357451731 27 1327
private def S212 := ckp4 1 2 2797580521438 713963520 357451731 3 1321
private def S213 := ckp4 1 2 2797580521438 713963520 357451731 9 1303
private def S214 := ckp4 1 2 2797580521438 713963520 357451731 3 1297
private def S215 := ckp4 1 2 2797580521438 713963520 357451731 9 1279
private def S216 := ckp4 1 2 2797580521438 713963520 357451731 14 1251
private def S217 := ckp4 1 2 2797580521438 713963520 357451731 5 1239
private def S218 := ckp4 1 2 2797580521438 713963520 357451731 11 1215
private def S219 := ckp4 1 2 2797580521438 713963520 357451731 5 1203
private def S220 := ckp4 1 2 2797580521438 713963520 357451731 14 1173
private def S221 := ckp4 1 2 2797580521438 713963520 357451731 8 1155
private def S222 := ckp4 1 2 2797580521438 713963520 357451731 11 1131
private def S223 := ckp4 1 2 2797580521438 713963520 357451731 2 1125
private def S224 := ckp4 1 2 2797580521438 713963520 357451731 14 1095
private def S225 := ckp4 1 2 2797580521438 713963520 357451731 2 1089
private def S226 := ckp4 1 2 2797580521438 713963520 357451731 8 1071
private def S227 := ckp4 1 2 2797580521438 713963520 357451731 8 1053
private def S228 := ckp4 1 2 2797580521438 713963520 357451731 8 1035
private def S229 := ckp4 1 2 2797580521438 713963520 357451731 11 1011
private def S230 := ckp4 1 2 2797580521438 713963520 357451731 5 999
private def S231 := ckp4 1 2 2797580521438 713963520 357451731 14 969
private def S232 := ckp4 1 2 2797580521438 713963520 357451731 23 921
private def S233 := ckp4 1 2 2797580521438 713963520 357451731 5 909
private def S234 := ckp4 1 2 2797580521438 713963520 357451731 14 879
private def S235 := ckp4 1 2 2797580521438 713963520 357451731 8 861
private def S236 := ckp4 1 2 2797580521438 713963520 357451731 14 831
private def S237 := ckp4 1 2 2797580521438 713963520 357451731 2 825
private def S238 := ckp4 1 2 2797580521438 713963520 357451731 17 789
private def S239 := ckp4 1 2 2797580521438 713963520 357451731 7 773
private def S240 := ckp4 1 2 2797580521438 713963520 357451731 370 33
private lemma O241 : gBB 2 33 2797580521438 713963520 357451731 = true :=
  gBB_succ (k := 1) (qsg 370 99630 33 S240.down (qsg 7 99623 773 S239.down (qsg 1 99622 787 (seg_one1 (rec := (gBB 1)) (j := 2) (cap := 2797580521438) (num := 713963520) (den := 357451731) (q := 787) (eloop_cons (rec := (gBB 1)) (j := 2) (q := 787) (cap := 2797580521438) (num := 713963520) (den := 357451731) (n := 99) (pw := 787) (s := 788) (rec_ok (a := gtest 562603253760 281314512297) O44) (eloop_cons (rec := (gBB 1)) (j := 2) (q := 787) (cap := 2797580521438) (num := 713963520) (den := 357451731) (n := 98) (pw := 619369) (s := 620157) H45.down E46.down))) (qsg 17 99605 789 S238.down (qsg 1 99604 823 (seg_one1 (rec := (gBB 1)) (j := 2) (cap := 2797580521438) (num := 713963520) (den := 357451731) (q := 823) (eloop_cons (rec := (gBB 1)) (j := 2) (q := 823) (cap := 2797580521438) (num := 713963520) (den := 357451731) (n := 99) (pw := 823) (s := 824) (rec_ok (a := gtest 588305940480 294182774613) O55) (eloop_cons (rec := (gBB 1)) (j := 2) (q := 823) (cap := 2797580521438) (num := 713963520) (den := 357451731) (n := 98) (pw := 677329) (s := 678153) H56.down E57.down))) (qsg 2 99602 825 S237.down (qsg 1 99601 829 (seg_one1 (rec := (gBB 1)) (j := 2) (cap := 2797580521438) (num := 713963520) (den := 357451731) (q := 829) (eloop_cons (rec := (gBB 1)) (j := 2) (q := 829) (cap := 2797580521438) (num := 713963520) (den := 357451731) (n := 99) (pw := 829) (s := 830) (rec_ok (a := gtest 592589721600 296327484999) O65) (eloop_cons (rec := (gBB 1)) (j := 2) (q := 829) (cap := 2797580521438) (num := 713963520) (den := 357451731) (n := 98) (pw := 687241) (s := 688071) H66.down E67.down))) (qsg 14 99587 831 S236.down (qsg 1 99586 859 (seg_one1 (rec := (gBB 1)) (j := 2) (cap := 2797580521438) (num := 713963520) (den := 357451731) (q := 859) (eloop_cons (rec := (gBB 1)) (j := 2) (q := 859) (cap := 2797580521438) (num := 713963520) (den := 357451731) (n := 99) (pw := 859) (s := 860) (rec_ok (a := gtest 614008627200 307051036929) O73) (eloop_cons (rec := (gBB 1)) (j := 2) (q := 859) (cap := 2797580521438) (num := 713963520) (den := 357451731) (n := 98) (pw := 737881) (s := 738741) H74.down E75.down))) (qsg 8 99578 861 S235.down (qsg 1 99577 877 (seg_one1 (rec := (gBB 1)) (j := 2) (cap := 2797580521438) (num := 713963520) (den := 357451731) (q := 877) (eloop_cons (rec := (gBB 1)) (j := 2) (q := 877) (cap := 2797580521438) (num := 713963520) (den := 357451731) (n := 99) (pw := 877) (s := 878) (rec_ok (a := gtest 626859970560 313485168087) O81) (eloop_cons (rec := (gBB 1)) (j := 2) (q := 877) (cap := 2797580521438) (num := 713963520) (den := 357451731) (n := 98) (pw := 769129) (s := 770007) H82.down E83.down))) (qsg 14 99563 879 S234.down (qsg 1 99562 907 (seg_one1 (rec := (gBB 1)) (j := 2) (cap := 2797580521438) (num := 713963520) (den := 357451731) (q := 907) (eloop_cons (rec := (gBB 1)) (j := 2) (q := 907) (cap := 2797580521438) (num := 713963520) (den := 357451731) (n := 99) (pw := 907) (s := 908) (rec_ok (a := gtest 648278876160 324208720017) O88) (eloop_cons (rec := (gBB 1)) (j := 2) (q := 907) (cap := 2797580521438) (num := 713963520) (den := 357451731) (n := 98) (pw := 822649) (s := 823557) H89.down E90.down))) (qsg 5 99557 909 S233.down (qsg 1 99556 919 (seg_one1 (rec := (gBB 1)) (j := 2) (cap := 2797580521438) (num := 713963520) (den := 357451731) (q := 919) (eloop_cons (rec := (gBB 1)) (j := 2) (q := 919) (cap := 2797580521438) (num := 713963520) (den := 357451731) (n := 99) (pw := 919) (s := 920) (rec_ok (a := gtest 656846438400 328498140789) O95) (eloop_cons (rec := (gBB 1)) (j := 2) (q := 919) (cap := 2797580521438) (num := 713963520) (den := 357451731) (n := 98) (pw := 844561) (s := 845481) H96.down E97.down))) (qsg 23 99533 921 S232.down (qsg 1 99532 967 (seg_one1 (rec := (gBB 1)) (j := 2) (cap := 2797580521438) (num := 713963520) (den := 357451731) (q := 967) (eloop_cons (rec := (gBB 1)) (j := 2) (q := 967) (cap := 2797580521438) (num := 713963520) (den := 357451731) (n := 99) (pw := 967) (s := 968) (rec_ok (a := gtest 691116687360 345655823877) O101) (eloop_cons (rec := (gBB 1)) (j := 2) (q := 967) (cap := 2797580521438) (num := 713963520) (den := 357451731) (n := 98) (pw := 935089) (s := 936057) H102.down E103.down))) (qsg 14 99518 969 S231.down (qsg 1 99517 997 (seg_one1 (rec := (gBB 1)) (j := 2) (cap := 2797580521438) (num := 713963520) (den := 357451731) (q := 997) (eloop_cons (rec := (gBB 1)) (j := 2) (q := 997) (cap := 2797580521438) (num := 713963520) (den := 357451731) (n := 99) (pw := 997) (s := 998) (rec_ok (a := gtest 712535592960 356379375807) O107) (eloop_cons (rec := (gBB 1)) (j := 2) (q := 997) (cap := 2797580521438) (num := 713963520) (den := 357451731) (n := 98) (pw := 994009) (s := 995007) H108.down E109.down))) (qsg 5 99512 999 S230.down (qsg 1 99511 1009 (seg_one1 (rec := (gBB 1)) (j := 2) (cap := 2797580521438) (num := 713963520) (den := 357451731) (q := 1009) (eloop_cons (rec := (gBB 1)) (j := 2) (q := 1009) (cap := 2797580521438) (num := 713963520) (den := 357451731) (n := 99) (pw := 1009) (s := 1010) (rec_ok (a := gtest 721103155200 360668796579) O113) (eloop_cons (rec := (gBB 1)) (j := 2) (q := 1009) (cap := 2797580521438) (num := 713963520) (den := 357451731) (n := 98) (pw := 1018081) (s := 1019091) H114.down E115.down))) (qsg 11 99500 1011 S229.down (qsg 1 99499 1033 (seg_one1 (rec := (gBB 1)) (j := 2) (cap := 2797580521438) (num := 713963520) (den := 357451731) (q := 1033) (eloop_cons (rec := (gBB 1)) (j := 2) (q := 1033) (cap := 2797580521438) (num := 713963520) (den := 357451731) (n := 99) (pw := 1033) (s := 1034) (rec_ok (a := gtest 738238279680 369247638123) O119) (eloop_cons (rec := (gBB 1)) (j := 2) (q := 1033) (cap := 2797580521438) (num := 713963520) (den := 357451731) (n := 98) (pw := 1067089) (s := 1068123) H120.down E121.down))) (qsg 8 99491 1035 S228.down (qsg 1 99490 1051 (seg_one1 (rec := (gBB 1)) (j := 2) (cap := 2797580521438) (num := 713963520) (den := 357451731) (q := 1051) (eloop_cons (rec := (gBB 1)) (j := 2) (q := 1051) (cap := 2797580521438) (num := 713963520) (den := 357451731) (n := 99) (pw := 1051) (s := 1052) (rec_ok (a := gtest 751089623040 375681769281) O125) (eloop_cons (rec := (gBB 1)) (j := 2) (q := 1051) (cap := 2797580521438) (num := 713963520) (den := 357451731) (n := 98) (pw := 1104601) (s := 1105653) H126.down E127.down))) (qsg 8 99482 1053 S227.down (qsg 1 99481 1069 (seg_one1 (rec := (gBB 1)) (j := 2) (cap := 2797580521438) (num := 713963520) (den := 357451731) (q := 1069) (eloop_cons (rec := (gBB 1)) (j := 2) (q := 1069) (cap := 2797580521438) (num := 713963520) (den := 357451731) (n := 99) (pw := 1069) (s := 1070) (rec_ok (a := gtest 763940966400 382115900439) O131) (eloop_cons (rec := (gBB 1)) (j := 2) (q := 1069) (cap := 2797580521438) (num := 713963520) (den := 357451731) (n := 98) (pw := 1142761) (s := 1143831) H132.down E133.down))) (qsg 8 99473 1071 S226.down (qsg 1 99472 1087 (seg_one1 (rec := (gBB 1)) (j := 2) (cap := 2797580521438) (num := 713963520) (den := 357451731) (q := 1087) (eloop_cons (rec := (gBB 1)) (j := 2) (q := 1087) (cap := 2797580521438) (num := 713963520) (den := 357451731) (n := 99) (pw := 1087) (s := 1088) (rec_ok (a := gtest 776792309760 388550031597) O137) (eloop_cons (rec := (gBB 1)) (j := 2) (q := 1087) (cap := 2797580521438) (num := 713963520) (den := 357451731) (n := 98) (pw := 1181569) (s := 1182657) H138.down E139.down))) (qsg 2 99470 1089 S225.down (qsg 1 99469 1093 (seg_one1 (rec := (gBB 1)) (j := 2) (cap := 2797580521438) (num := 713963520) (den := 357451731) (q := 1093) (eloop_cons (rec := (gBB 1)) (j := 2) (q := 1093) (cap := 2797580521438) (num := 713963520) (den := 357451731) (n := 99) (pw := 1093) (s := 1094) (rec_ok (a := gtest 781076090880 390694741983) O143) (eloop_cons (rec := (gBB 1)) (j := 2) (q := 1093) (cap := 2797580521438) (num := 713963520) (den := 357451731) (n := 98) (pw := 1194649) (s := 1195743) H144.down E145.down))) (qsg 14 99455 1095 S224.down (qsg 1 99454 1123 (seg_one1 (rec := (gBB 1)) (j := 2) (cap := 2797580521438) (num := 713963520) (den := 357451731) (q := 1123) (eloop_cons (rec := (gBB 1)) (j := 2) (q := 1123) (cap := 2797580521438) (num := 713963520) (den := 357451731) (n := 99) (pw := 1123) (s := 1124) (rec_ok (a := gtest 802494996480 401418293913) O149) (eloop_cons (rec := (gBB 1)) (j := 2) (q := 1123) (cap := 2797580521438) (num := 713963520) (den := 357451731) (n := 98) (pw := 1261129) (s := 1262253) H150.down E151.down))) (qsg 2 99452 1125 S223.down (qsg 1 99451 1129 (seg_one1 (rec := (gBB 1)) (j := 2) (cap := 2797580521438) (num := 713963520) (den := 357451731) (q := 1129) (eloop_cons (rec := (gBB 1)) (j := 2) (q := 1129) (cap := 2797580521438) (num := 713963520) (den := 357451731) (n := 99) (pw := 1129) (s := 1130) (rec_ok (a := gtest 806778777600 403563004299) O155) (eloop_cons (rec := (gBB 1)) (j := 2) (q := 1129) (cap := 2797580521438) (num := 713963520) (den := 357451731) (n := 98) (pw := 1274641) (s := 1275771) H156.down E157.down))) (qsg 11 99440 1131 S222.down (qsg 1 99439 1153 (seg_one1 (rec := (gBB 1)) (j := 2) (cap := 2797580521438) (num := 713963520) (den := 357451731) (q := 1153) (eloop_cons (rec := (gBB 1)) (j := 2) (q := 1153) (cap := 2797580521438) (num := 713963520) (den := 357451731) (n := 99) (pw := 1153) (s := 1154) (rec_ok (a := gtest 823913902080 412141845843) O161) (eloop_cons (rec := (gBB 1)) (j := 2) (q := 1153) (cap := 2797580521438) (num := 713963520) (den := 357451731) (n := 98) (pw := 1329409) (s := 1330563) H162.down E163.down))) (qsg 8 99431 1155 S221.down (qsg 1 99430 1171 (seg_one1 (rec := (gBB 1)) (j := 2) (cap := 2797580521438) (num := 713963520) (den := 357451731) (q := 1171) (eloop_cons (rec := (gBB 1)) (j := 2) (q := 1171) (cap := 2797580521438) (num := 713963520) (den := 357451731) (n := 99) (pw := 1171) (s := 1172) (rec_ok (a := gtest 836765245440 418575977001) O167) (eloop_cons (rec := (gBB 1)) (j := 2) (q := 1171) (cap := 2797580521438) (num := 713963520) (den := 357451731) (n := 98) (pw := 1371241) (s := 1372413) H168.down E169.down))) (qsg 14 99416 1173 S220.down (qsg 1 99415 1201 (seg_one1 (rec := (gBB 1)) (j := 2) (cap := 2797580521438) (num := 713963520) (den := 357451731) (q := 1201) (eloop_cons (rec := (gBB 1)) (j := 2) (q := 1201) (cap := 2797580521438) (num := 713963520) (den := 357451731) (n := 99) (pw := 1201) (s := 1202) (rec_ok (a := gtest 858184151040 429299528931) O172) (eloop_cons (rec := (gBB 1)) (j := 2) (q := 1201) (cap := 2797580521438) (num := 713963520) (den := 357451731) (n := 98) (pw := 1442401) (s := 1443603) H173.down E174.down))) (qsg 5 99410 1203 S219.down (qsg 1 99409 1213 (seg_one1 (rec := (gBB 1)) (j := 2) (cap := 2797580521438) (num := 713963520) (den := 357451731) (q := 1213) (eloop_cons (rec := (gBB 1)) (j := 2) (q := 1213) (cap := 2797580521438) (num := 713963520) (den := 357451731) (n := 99) (pw := 1213) (s := 1214) (rec_ok (a := gtest 866751713280 433588949703) O177) (eloop_cons (rec := (gBB 1)) (j := 2) (q := 1213) (cap := 2797580521438) (num := 713963520) (den := 357451731) (n := 98) (pw := 1471369) (s := 1472583) H178.down E179.down))) (qsg 11 99398 1215 S218.down (qsg 1 99397 1237 (seg_one1 (rec := (gBB 1)) (j := 2) (cap := 2797580521438) (num := 713963520) (den := 357451731) (q := 1237) (eloop_cons (rec := (gBB 1)) (j := 2) (q := 1237) (cap := 2797580521438) (num := 713963520) (den := 357451731) (n := 99) (pw := 1237) (s := 1238) (rec_ok (a := gtest 883886837760 442167791247) O182) (eloop_cons (rec := (gBB 1)) (j := 2) (q := 1237) (cap := 2797580521438) (num := 713963520) (den := 357451731) (n := 98) (pw := 1530169) (s := 1531407) H183.down E184.down))) (qsg 5 99392 1239 S217.down (qsg 1 99391 1249 (seg_one1 (rec := (gBB 1)) (j := 2) (cap := 2797580521438) (num := 713963520) (den := 357451731) (q := 1249) (eloop_cons (rec := (gBB 1)) (j := 2) (q := 1249) (cap := 2797580521438) (num := 713963520) (den := 357451731) (n := 99) (pw := 1249) (s := 1250) (rec_ok (a := gtest 892454400000 446457212019) O187) (eloop_cons (rec := (gBB 1)) (j := 2) (q := 1249) (cap := 2797580521438) (num := 713963520) (den := 357451731) (n := 98) (pw := 1560001) (s := 1561251) H188.down E189.down))) (qsg 14 99377 1251 S216.down (qsg 9 99368 1279 S215.down (qsg 3 99365 1297 S214.down (qsg 9 99356 1303 S213.down (qsg 3 99353 1321 S212.down (qsg 27 99326 1327 S211.down (qsg 21 99305 1381 S210.down (qsg 12 99293 1423 S209.down (qsg 3 99290 1447 S208.down (qsg 3 99287 1453 S207.down (qsg 6 99281 1459 S206.down (qsg 9 99272 1471 S205.down (qsg 21 99251 1489 S204.down (qsg 6 99245 1531 S203.down (qsg 18 99227 1543 S202.down (qsg 9 99218 1579 S201.down (qsg 12 99206 1597 S200.down (qsg 17 99189 1621 S199.down (qsg 22 99167 1655 S198.down (qsg 27 99140 1699 S197.down (qsg 15 99125 1753 S196.down (qsg 9 99116 1783 S195.down (qsg 36 99080 1801 S194.down (qsg 39 99041 1873 S193.down (qsg 66 98975 1951 S192.down (qsg 98 98877 2083 S191.down T190.down)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))

private def ckp7 (ν0 : _) (ν1 : _) (ν2 : _) (ν4 : _) (h : caseOK ν0 ν1 ν2 31 ν4 = true := by decide +kernel) :
    PLift (caseOK ν0 ν1 ν2 31 ν4 = true) := ⟨h⟩

private def C242 := ckp7 1 2 2 2
private def C243 := ckp7 1 2 2 3
private def C244 := ckp7 1 2 2 4
private def C245 := ckp7 1 2 2 5
private def C246 := ckp7 1 2 2 6
private lemma QH247 : qsR 1 2 2 31 1 = true := by
  have hE : ∀ e ∈ range' 1 6, caseOK 1 2 2 31 e = true := by
    intro e he
    rw [mem_range'_1] at he
    obtain ⟨h1, h2⟩ := he
    interval_cases e
    exacts [(caseOK_of (q := 31) (e := 1) (by norm_num [PF]) O241), C242.down, C243.down, C244.down, C245.down, C246.down]
  show (smallDiv 31 || (range' 1 6).all (fun e => caseOK 1 2 2 31 e)) && true = true
  rw [all_eq_true.2 hE]
  simp

private def QS248 := ckp2 1 2 2 33 250
private def QS249 := ckp2 1 2 2 533 250
private def QS250 := ckp2 1 2 2 1033 250
private def QS251 := ckp2 1 2 2 1533 250
private def QS252 := ckp2 1 2 2 2033 250
private def QS253 := ckp2 1 2 2 2533 250
private def QS254 := ckp2 1 2 2 3033 8
private def X7 : PLift (boxOK 1 2 2 = true) := ⟨box_of XB28.down (qs_cut 1509 (qs_split 31 1 1508 QH247 (qs_split 33 250 1258 QS248.down (qs_split 533 250 1008 QS249.down (qs_split 1033 250 758 QS250.down (qs_split 1533 250 508 QS251.down (qs_split 2033 250 258 QS252.down (qs_split 2533 250 8 QS253.down QS254.down))))))) (by decide +kernel))⟩

private def XB255 := ckp1 1 2 3
private def T256 := ckp3 0 1 93884 13093 171409872 11667775488000 5833969701651
private def S257 := ckp4 0 1 171409872 11667775488000 5833969701651 1384 10325
private def S258 := ckp4 0 1 171409872 11667775488000 5833969701651 1570 7185
private def S259 := ckp4 0 1 171409872 11667775488000 5833969701651 1579 4027
private def S260 := ckp4 0 1 171409872 11667775488000 5833969701651 1583 861
private lemma O261 : gBB 1 861 171409872 11667775488000 5833969701651 = true :=
  gBB_succ (k := 0) (qsg 1583 98417 861 S260.down (qsg 1579 96838 4027 S259.down (qsg 1570 95268 7185 S258.down (qsg 1384 93884 10325 S257.down T256.down))))

private def E262 := ckp6 859 147241080075 13567180800 6791582889 99 737881 738741
private def T263 := ckp3 0 1 93960 12959 167891767 11911984742400 5956218193653
private def S264 := ckp4 0 1 167891767 11911984742400 5956218193653 1309 10341
private def S265 := ckp4 0 1 167891767 11911984742400 5956218193653 1569 7203
private def S266 := ckp4 0 1 167891767 11911984742400 5956218193653 1578 4047
private def S267 := ckp4 0 1 167891767 11911984742400 5956218193653 1584 879
private lemma O268 : gBB 1 879 167891767 11911984742400 5956218193653 = true :=
  gBB_succ (k := 0) (qsg 1584 98416 879 S267.down (qsg 1578 96838 4047 S266.down (qsg 1569 95269 7203 S265.down (qsg 1309 93960 10341 S264.down T263.down))))

private def E269 := ckp6 877 147241080075 13567180800 6791582889 99 769129 770007
private def T270 := ckp3 0 1 94002 12885 165998962 12047656550400 6024134022543
private def S271 := ckp4 0 1 165998962 12047656550400 6024134022543 1267 10351
private def S272 := ckp4 0 1 165998962 12047656550400 6024134022543 1569 7213
private def S273 := ckp4 0 1 165998962 12047656550400 6024134022543 1578 4057
private def S274 := ckp4 0 1 165998962 12047656550400 6024134022543 1584 889
private lemma O275 : gBB 1 889 165998962 12047656550400 6024134022543 = true :=
  gBB_succ (k := 0) (qsg 1584 98416 889 S274.down (qsg 1578 96838 4057 S273.down (qsg 1569 95269 7213 S272.down (qsg 1267 94002 10351 S271.down T270.down))))

private def E276 := ckp6 887 147241080075 13567180800 6791582889 99 786769 787657
private def T277 := ckp3 0 1 94083 12743 162338566 12319000166400 6159965680323
private def S278 := ckp4 0 1 162338566 12319000166400 6159965680323 1186 10371
private def S279 := ckp4 0 1 162338566 12319000166400 6159965680323 1570 7231
private def S280 := ckp4 0 1 162338566 12319000166400 6159965680323 1577 4077
private def S281 := ckp4 0 1 162338566 12319000166400 6159965680323 1584 909
private lemma O282 : gBB 1 909 162338566 12319000166400 6159965680323 = true :=
  gBB_succ (k := 0) (qsg 1584 98416 909 S281.down (qsg 1577 96839 4077 S280.down (qsg 1570 95269 7231 S279.down (qsg 1186 94083 10371 S278.down T277.down))))

private def E283 := ckp6 907 147241080075 13567180800 6791582889 99 822649 823557
private def T284 := ckp3 0 1 94131 12659 160218803 12481806336000 6241464674991
private def S285 := ckp4 0 1 160218803 12481806336000 6241464674991 1138 10383
private def S286 := ckp4 0 1 160218803 12481806336000 6241464674991 1570 7243
private def S287 := ckp4 0 1 160218803 12481806336000 6241464674991 1577 4089
private def S288 := ckp4 0 1 160218803 12481806336000 6241464674991 1584 921
private lemma O289 : gBB 1 921 160218803 12481806336000 6241464674991 = true :=
  gBB_succ (k := 0) (qsg 1584 98416 921 S288.down (qsg 1577 96839 4089 S287.down (qsg 1570 95269 7243 S286.down (qsg 1138 94131 10383 S285.down T284.down))))

private def E290 := ckp6 919 147241080075 13567180800 6791582889 99 844561 845481
private def T291 := ckp3 0 1 94217 12509 156472986 12780284313600 6390879498549
private def S292 := ckp4 0 1 156472986 12780284313600 6390879498549 1051 10407
private def S293 := ckp4 0 1 156472986 12780284313600 6390879498549 1571 7265
private def S294 := ckp4 0 1 156472986 12780284313600 6390879498549 1577 4111
private def S295 := ckp4 0 1 156472986 12780284313600 6390879498549 1584 943
private lemma O296 : gBB 1 943 156472986 12780284313600 6390879498549 = true :=
  gBB_succ (k := 0) (qsg 1584 98416 943 S295.down (qsg 1577 96839 4111 S294.down (qsg 1571 95268 7265 S293.down (qsg 1051 94217 10407 S292.down T291.down))))

private def E297 := ckp6 941 147241080075 13567180800 6791582889 99 885481 886423
private def T298 := ckp3 0 1 94239 12471 155481605 12861687398400 6431628995883
private def S299 := ckp4 0 1 155481605 12861687398400 6431628995883 1028 10415
private def S300 := ckp4 0 1 155481605 12861687398400 6431628995883 1571 7273
private def S301 := ckp4 0 1 155481605 12861687398400 6431628995883 1578 4117
private def S302 := ckp4 0 1 155481605 12861687398400 6431628995883 1584 949
private lemma O303 : gBB 1 949 155481605 12861687398400 6431628995883 = true :=
  gBB_succ (k := 0) (qsg 1584 98416 949 S302.down (qsg 1578 96838 4117 S301.down (qsg 1571 95267 7273 S300.down (qsg 1028 94239 10415 S299.down T298.down))))

private def E304 := ckp6 947 147241080075 13567180800 6791582889 99 896809 897757
private def T305 := ckp3 0 1 94314 12341 152265853 13133031014400 6567460653663
private def S306 := ckp4 0 1 152265853 13133031014400 6567460653663 954 10433
private def S307 := ckp4 0 1 152265853 13133031014400 6567460653663 1569 7295
private def S308 := ckp4 0 1 152265853 13133031014400 6567460653663 1580 4135
private def S309 := ckp4 0 1 152265853 13133031014400 6567460653663 1583 969
private lemma O310 : gBB 1 969 152265853 13133031014400 6567460653663 = true :=
  gBB_succ (k := 0) (qsg 1583 98417 969 S309.down (qsg 1580 96837 4135 S308.down (qsg 1569 95268 7295 S307.down (qsg 954 94314 10433 S306.down T305.down))))

private def E311 := ckp6 967 147241080075 13567180800 6791582889 99 935089 936057
private def T312 := ckp3 0 1 94351 12277 150707349 13268702822400 6635376482553
private def S313 := ckp4 0 1 150707349 13268702822400 6635376482553 916 10445
private def S314 := ckp4 0 1 150707349 13268702822400 6635376482553 1570 7305
private def S315 := ckp4 0 1 150707349 13268702822400 6635376482553 1579 4147
private def S316 := ckp4 0 1 150707349 13268702822400 6635376482553 1584 979
private lemma O317 : gBB 1 979 150707349 13268702822400 6635376482553 = true :=
  gBB_succ (k := 0) (qsg 1584 98416 979 S316.down (qsg 1579 96837 4147 S315.down (qsg 1570 95267 7305 S314.down (qsg 916 94351 10445 S313.down T312.down))))

private def E318 := ckp6 977 147241080075 13567180800 6791582889 99 954529 955507
private def T319 := ckp3 0 1 94373 12239 149787467 13350105907200 6676125979887
private def S320 := ckp4 0 1 149787467 13350105907200 6676125979887 894 10451
private def S321 := ckp4 0 1 149787467 13350105907200 6676125979887 1571 7309
private def S322 := ckp4 0 1 149787467 13350105907200 6676125979887 1578 4153
private def S323 := ckp4 0 1 149787467 13350105907200 6676125979887 1584 985
private lemma O324 : gBB 1 985 149787467 13350105907200 6676125979887 = true :=
  gBB_succ (k := 0) (qsg 1584 98416 985 S323.down (qsg 1578 96838 4153 S322.down (qsg 1571 95267 7309 S321.down (qsg 894 94373 10451 S320.down T319.down))))

private def E325 := ckp6 983 147241080075 13567180800 6791582889 99 966289 967273
private def T326 := ckp3 0 1 94785 11429 147684132 13540046438400 6771208140333
private def S327 := ckp4 0 1 147684132 13540046438400 6771208140333 483 10463
private def S328 := ckp4 0 1 147684132 13540046438400 6771208140333 1570 7323
private def S329 := ckp4 0 1 147684132 13540046438400 6771208140333 1578 4167
private def S330 := ckp4 0 1 147684132 13540046438400 6771208140333 1584 999
private lemma O331 : gBB 1 999 147684132 13540046438400 6771208140333 = true :=
  gBB_succ (k := 0) (qsg 1584 98416 999 S330.down (qsg 1578 96838 4167 S329.down (qsg 1570 95268 7323 S328.down (qsg 483 94785 10463 S327.down T326.down))))

private def E332 := ckp6 997 147241080075 13567180800 6791582889 99 994009 995007
private def T333 := ckp3 0 1 95156 10699 145927730 13702852608000 6852707135001
private def S334 := ckp4 0 1 145927730 13702852608000 6852707135001 112 10475
private def S335 := ckp4 0 1 145927730 13702852608000 6852707135001 1571 7333
private def S336 := ckp4 0 1 145927730 13702852608000 6852707135001 1577 4179
private def S337 := ckp4 0 1 145927730 13702852608000 6852707135001 1584 1011
private lemma O338 : gBB 1 1011 145927730 13702852608000 6852707135001 = true :=
  gBB_succ (k := 0) (qsg 1584 98416 1011 S337.down (qsg 1577 96839 4179 S336.down (qsg 1571 95268 7333 S335.down (qsg 112 95156 10475 S334.down T333.down))))

private def E339 := ckp6 1009 147241080075 13567180800 6791582889 99 1018081 1019091
private def T340 := ckp3 0 1 95425 10171 144495662 13838524416000 6920622963891
private def S341 := ckp4 0 1 144495662 13838524416000 6920622963891 1413 7345
private def S342 := ckp4 0 1 144495662 13838524416000 6920622963891 1578 4189
private def S343 := ckp4 0 1 144495662 13838524416000 6920622963891 1584 1021
private lemma O344 : gBB 1 1021 144495662 13838524416000 6920622963891 = true :=
  gBB_succ (k := 0) (qsg 1584 98416 1021 S343.down (qsg 1578 96838 4189 S342.down (qsg 1413 95425 7345 S341.down T340.down)))

private def E345 := ckp6 1019 147241080075 13567180800 6791582889 99 1038361 1039381
private def T346 := ckp3 0 1 95710 9613 142813850 14001330585600 7002121958559
private def S347 := ckp4 0 1 142813850 14001330585600 7002121958559 1127 7359
private def S348 := ckp4 0 1 142813850 14001330585600 7002121958559 1578 4203
private def S349 := ckp4 0 1 142813850 14001330585600 7002121958559 1585 1033
private lemma O350 : gBB 1 1033 142813850 14001330585600 7002121958559 = true :=
  gBB_succ (k := 0) (qsg 1585 98415 1033 S349.down (qsg 1578 96837 4203 S348.down (qsg 1127 95710 7359 S347.down T346.down)))

private def E351 := ckp6 1031 147241080075 13567180800 6791582889 99 1062961 1063993
private def T352 := ckp3 0 1 95754 9527 142537347 14028464947200 7015705124337
private def S353 := ckp4 0 1 142537347 14028464947200 7015705124337 1082 7363
private def S354 := ckp4 0 1 142537347 14028464947200 7015705124337 1578 4207
private def S355 := ckp4 0 1 142537347 14028464947200 7015705124337 1586 1035
private lemma O356 : gBB 1 1035 142537347 14028464947200 7015705124337 = true :=
  gBB_succ (k := 0) (qsg 1586 98414 1035 S355.down (qsg 1578 96836 4207 S354.down (qsg 1082 95754 7363 S353.down T352.down)))

private def E357 := ckp6 1033 147241080075 13567180800 6791582889 99 1067089 1068123
private def T358 := ckp3 0 1 96111 8831 140096175 14272674201600 7137953616339
private def S359 := ckp4 0 1 140096175 14272674201600 7137953616339 725 7381
private def S360 := ckp4 0 1 140096175 14272674201600 7137953616339 1578 4225
private def S361 := ckp4 0 1 140096175 14272674201600 7137953616339 1586 1053
private lemma O362 : gBB 1 1053 140096175 14272674201600 7137953616339 = true :=
  gBB_succ (k := 0) (qsg 1586 98414 1053 S361.down (qsg 1578 96836 4225 S360.down (qsg 725 96111 7381 S359.down T358.down)))

private def E363 := ckp6 1051 147241080075 13567180800 6791582889 99 1104601 1105653
private def T364 := ckp3 0 1 96412 8247 137737212 14516883456000 7260202108341
private def S365 := ckp4 0 1 137737212 14516883456000 7260202108341 423 7401
private def S366 := ckp4 0 1 137737212 14516883456000 7260202108341 1579 4243
private def S367 := ckp4 0 1 137737212 14516883456000 7260202108341 1586 1071
private lemma O368 : gBB 1 1071 137737212 14516883456000 7260202108341 = true :=
  gBB_succ (k := 0) (qsg 1586 98414 1071 S367.down (qsg 1579 96835 4243 S366.down (qsg 423 96412 7401 S365.down T364.down)))

private def E369 := ckp6 1069 147241080075 13567180800 6791582889 99 1142761 1143831
private def T370 := ckp3 0 1 96668 7753 135456375 14761092710400 7382450600343
private def S371 := ckp4 0 1 135456375 14761092710400 7382450600343 168 7417
private def S372 := ckp4 0 1 135456375 14761092710400 7382450600343 1579 4259
private def S373 := ckp4 0 1 135456375 14761092710400 7382450600343 1585 1089
private lemma O374 : gBB 1 1089 135456375 14761092710400 7382450600343 = true :=
  gBB_succ (k := 0) (qsg 1585 98415 1089 S373.down (qsg 1579 96836 4259 S372.down (qsg 168 96668 7417 S371.down T370.down)))

private def E375 := ckp6 1087 147241080075 13567180800 6791582889 99 1181569 1182657
private def T376 := ckp3 0 1 96745 7605 134712790 14842495795200 7423200097677
private def S377 := ckp4 0 1 134712790 14842495795200 7423200097677 89 7427
private def S378 := ckp4 0 1 134712790 14842495795200 7423200097677 1581 4265
private def S379 := ckp4 0 1 134712790 14842495795200 7423200097677 1585 1095
private lemma O380 : gBB 1 1095 134712790 14842495795200 7423200097677 = true :=
  gBB_succ (k := 0) (qsg 1585 98415 1095 S379.down (qsg 1581 96834 4265 S378.down (qsg 89 96745 7427 S377.down T376.down)))

private def E381 := ckp6 1093 147241080075 13567180800 6791582889 99 1194649 1195743
private def T382 := ckp3 0 1 96866 7373 133491459 14978167603200 7491115926567
private def S383 := ckp4 0 1 133491459 14978167603200 7491115926567 1549 4275
private def S384 := ckp4 0 1 133491459 14978167603200 7491115926567 1585 1105
private lemma O385 : gBB 1 1105 133491459 14978167603200 7491115926567 = true :=
  gBB_succ (k := 0) (qsg 1585 98415 1105 S384.down (qsg 1549 96866 4275 S383.down T382.down))

private def E386 := ckp6 1103 147241080075 13567180800 6791582889 99 1216609 1217713
private def T387 := ckp3 0 1 96935 7241 132769233 15059570688000 7531865423901
private def S388 := ckp4 0 1 132769233 15059570688000 7531865423901 1479 4283
private def S389 := ckp4 0 1 132769233 15059570688000 7531865423901 1586 1111
private lemma O390 : gBB 1 1111 132769233 15059570688000 7531865423901 = true :=
  gBB_succ (k := 0) (qsg 1586 98414 1111 S389.down (qsg 1479 96935 4283 S388.down T387.down))

private def E391 := ckp6 1109 147241080075 13567180800 6791582889 99 1229881 1230991
private def T392 := ckp3 0 1 97083 6959 131114051 15249511219200 7626947584347
private def S393 := ckp4 0 1 131114051 15249511219200 7626947584347 1331 4297
private def S394 := ckp4 0 1 131114051 15249511219200 7626947584347 1586 1125
private lemma O395 : gBB 1 1125 131114051 15249511219200 7626947584347 = true :=
  gBB_succ (k := 0) (qsg 1586 98414 1125 S394.down (qsg 1331 97083 4297 S393.down T392.down))

private def E396 := ckp6 1123 147241080075 13567180800 6791582889 99 1261129 1262253
private def T397 := ckp3 0 1 97143 6845 130417254 15330914304000 7667697081681
private def S398 := ckp4 0 1 130417254 15330914304000 7667697081681 1271 4303
private def S399 := ckp4 0 1 130417254 15330914304000 7667697081681 1586 1131
private lemma O400 : gBB 1 1131 130417254 15330914304000 7667697081681 = true :=
  gBB_succ (k := 0) (qsg 1586 98414 1131 S399.down (qsg 1271 97143 4303 S398.down T397.down))

private def E401 := ckp6 1129 147241080075 13567180800 6791582889 99 1274641 1275771
private def T402 := ckp3 0 1 97358 6439 127702584 15656526643200 7830695071017
private def S403 := ckp4 0 1 127702584 15656526643200 7830695071017 1056 4327
private def S404 := ckp4 0 1 127702584 15656526643200 7830695071017 1586 1155
private lemma O405 : gBB 1 1155 127702584 15656526643200 7830695071017 = true :=
  gBB_succ (k := 0) (qsg 1586 98414 1155 S404.down (qsg 1056 97358 4327 S403.down T402.down))

private def E406 := ckp6 1153 147241080075 13567180800 6791582889 99 1329409 1330563
private def T407 := ckp3 0 1 97438 6289 126604540 15792198451200 7898610899907
private def S408 := ckp4 0 1 126604540 15792198451200 7898610899907 976 4337
private def S409 := ckp4 0 1 126604540 15792198451200 7898610899907 1586 1165
private lemma O410 : gBB 1 1165 126604540 15792198451200 7898610899907 = true :=
  gBB_succ (k := 0) (qsg 1586 98414 1165 S409.down (qsg 976 97438 4337 S408.down T407.down))

private def E411 := ckp6 1163 147241080075 13567180800 6791582889 99 1352569 1353733
private def T412 := ckp3 0 1 97499 6175 125739607 15900735897600 7952943563019
private def S413 := ckp4 0 1 125739607 15900735897600 7952943563019 916 4343
private def S414 := ckp4 0 1 125739607 15900735897600 7952943563019 1585 1173
private lemma O415 : gBB 1 1173 125739607 15900735897600 7952943563019 = true :=
  gBB_succ (k := 0) (qsg 1585 98415 1173 S414.down (qsg 916 97499 4343 S413.down T412.down))

private def E416 := ckp6 1171 147241080075 13567180800 6791582889 99 1371241 1372413
private def T417 := ckp3 0 1 97571 6041 124674919 16036407705600 8020859391909
private def S418 := ckp4 0 1 124674919 16036407705600 8020859391909 844 4353
private def S419 := ckp4 0 1 124674919 16036407705600 8020859391909 1585 1183
private lemma O420 : gBB 1 1183 124674919 16036407705600 8020859391909 = true :=
  gBB_succ (k := 0) (qsg 1585 98415 1183 S419.down (qsg 844 97571 4353 S418.down T417.down))

private def E421 := ckp6 1181 147241080075 13567180800 6791582889 99 1394761 1395943
private def T422 := ckp3 0 1 97653 5889 123420855 16199213875200 8102358386577
private def S423 := ckp4 0 1 123420855 16199213875200 8102358386577 762 4365
private def S424 := ckp4 0 1 123420855 16199213875200 8102358386577 1585 1195
private lemma O425 : gBB 1 1195 123420855 16199213875200 8102358386577 = true :=
  gBB_succ (k := 0) (qsg 1585 98415 1195 S424.down (qsg 762 97653 4365 S423.down T422.down))

private def E426 := ckp6 1193 147241080075 13567180800 6791582889 99 1423249 1424443
private def T427 := ckp3 0 1 97705 5793 122598734 16307751321600 8156691049689
private def S428 := ckp4 0 1 122598734 16307751321600 8156691049689 710 4373
private def S429 := ckp4 0 1 122598734 16307751321600 8156691049689 1585 1203
private lemma O430 : gBB 1 1203 122598734 16307751321600 8156691049689 = true :=
  gBB_succ (k := 0) (qsg 1585 98415 1203 S429.down (qsg 710 97705 4373 S428.down T427.down))

private def E431 := ckp6 1201 147241080075 13567180800 6791582889 99 1442401 1443603
private def T432 := ckp3 0 1 97778 5659 121385886 16470557491200 8238190044357
private def S433 := ckp4 0 1 121385886 16470557491200 8238190044357 636 4387
private def S434 := ckp4 0 1 121385886 16470557491200 8238190044357 1586 1215
private lemma O435 : gBB 1 1215 121385886 16470557491200 8238190044357 = true :=
  gBB_succ (k := 0) (qsg 1586 98414 1215 S434.down (qsg 636 97778 4387 S433.down T432.down))

private def E436 := ckp6 1213 147241080075 13567180800 6791582889 99 1471369 1472583
private def T437 := ckp3 0 1 97869 5493 119805598 16687632384000 8346855370581
private def S438 := ckp4 0 1 119805598 16687632384000 8346855370581 545 4403
private def S439 := ckp4 0 1 119805598 16687632384000 8346855370581 1586 1231
private lemma O440 : gBB 1 1231 119805598 16687632384000 8346855370581 = true :=
  gBB_succ (k := 0) (qsg 1586 98414 1231 S439.down (qsg 545 97869 4403 S438.down T437.down))

private def E441 := ckp6 1229 147241080075 13567180800 6791582889 99 1510441 1511671
private def T442 := ckp3 0 1 97912 5415 119030784 16796169830400 8401188033693
private def S443 := ckp4 0 1 119030784 16796169830400 8401188033693 501 4413
private def S444 := ckp4 0 1 119030784 16796169830400 8401188033693 1587 1239
private lemma O445 : gBB 1 1239 119030784 16796169830400 8401188033693 = true :=
  gBB_succ (k := 0) (qsg 1587 98413 1239 S444.down (qsg 501 97912 4413 S443.down T442.down))

private def E446 := ckp6 1237 147241080075 13567180800 6791582889 99 1530169 1531407
private def T447 := ckp3 0 1 97974 5303 117887173 16958976000000 8482687028361
private def S448 := ckp4 0 1 117887173 16958976000000 8482687028361 440 4423
private def S449 := ckp4 0 1 117887173 16958976000000 8482687028361 1586 1251
private lemma O450 : gBB 1 1251 117887173 16958976000000 8482687028361 = true :=
  gBB_succ (k := 0) (qsg 1586 98414 1251 S449.down (qsg 440 97974 4423 S448.down T447.down))

private def E451 := ckp6 1249 147241080075 13567180800 6791582889 99 1560001 1561251
private def T452 := ckp3 0 1 98115 5051 115122032 17365991424000 8686434515031
private def S453 := ckp4 0 1 115122032 17365991424000 8686434515031 299 4453
private def S454 := ckp4 0 1 115122032 17365991424000 8686434515031 1586 1281
private lemma O455 : gBB 1 1281 115122032 17365991424000 8686434515031 = true :=
  gBB_succ (k := 0) (qsg 1586 98414 1281 S454.down (qsg 299 98115 4453 S453.down T452.down))

private def E456 := ckp6 1279 147241080075 13567180800 6791582889 99 1635841 1637121
private def T457 := ckp3 0 1 98132 5021 114763117 17420260147200 8713600846587
private def S458 := ckp4 0 1 114763117 17420260147200 8713600846587 282 4457
private def S459 := ckp4 0 1 114763117 17420260147200 8713600846587 1586 1285
private lemma O460 : gBB 1 1285 114763117 17420260147200 8713600846587 = true :=
  gBB_succ (k := 0) (qsg 1586 98414 1285 S459.down (qsg 282 98132 4457 S458.down T457.down))

private def E461 := ckp6 1283 147241080075 13567180800 6791582889 99 1646089 1647373
private def T462 := ckp3 0 1 98158 4975 114228921 17501663232000 8754350343921
private def S463 := ckp4 0 1 114228921 17501663232000 8754350343921 256 4463
private def S464 := ckp4 0 1 114228921 17501663232000 8754350343921 1586 1291
private lemma O465 : gBB 1 1291 114228921 17501663232000 8754350343921 = true :=
  gBB_succ (k := 0) (qsg 1586 98414 1291 S464.down (qsg 256 98158 4463 S463.down T462.down))

private def E466 := ckp6 1289 147241080075 13567180800 6791582889 99 1661521 1662811
private def T467 := ckp3 0 1 98191 4917 113524348 17610200678400 8808683007033
private def S468 := ckp4 0 1 113524348 17610200678400 8808683007033 222 4473
private def S469 := ckp4 0 1 113524348 17610200678400 8808683007033 1587 1299
private lemma O470 : gBB 1 1299 113524348 17610200678400 8808683007033 = true :=
  gBB_succ (k := 0) (qsg 1587 98413 1299 S469.down (qsg 222 98191 4473 S468.down T467.down))

private def E471 := ckp6 1297 147241080075 13567180800 6791582889 99 1682209 1683507
private def T472 := ckp3 0 1 98215 4875 113001596 17691603763200 8849432504367
private def S473 := ckp4 0 1 113001596 17691603763200 8849432504367 197 4481
private def S474 := ckp4 0 1 113001596 17691603763200 8849432504367 1588 1305
private lemma O475 : gBB 1 1305 113001596 17691603763200 8849432504367 = true :=
  gBB_succ (k := 0) (qsg 1588 98412 1305 S474.down (qsg 197 98215 4481 S473.down T472.down))

private def E476 := ckp6 1303 147241080075 13567180800 6791582889 99 1697809 1699113
private def T477 := ckp3 0 1 98231 4847 112655761 17745872486400 8876598835923
private def S478 := ckp4 0 1 112655761 17745872486400 8876598835923 181 4485
private def S479 := ckp4 0 1 112655761 17745872486400 8876598835923 1588 1309
private lemma O480 : gBB 1 1309 112655761 17745872486400 8876598835923 = true :=
  gBB_succ (k := 0) (qsg 1588 98412 1309 S479.down (qsg 181 98231 4485 S478.down T477.down))

private def E481 := ckp6 1307 147241080075 13567180800 6791582889 99 1708249 1709557
private def T482 := ckp3 0 1 98277 4767 111630841 17908678656000 8958097830591
private def S483 := ckp4 0 1 111630841 17908678656000 8958097830591 136 4495
private def S484 := ckp4 0 1 111630841 17908678656000 8958097830591 1587 1321
private lemma O485 : gBB 1 1321 111630841 17908678656000 8958097830591 = true :=
  gBB_succ (k := 0) (qsg 1587 98413 1321 S484.down (qsg 136 98277 4495 S483.down T482.down))

private def E486 := ckp6 1319 147241080075 13567180800 6791582889 99 1739761 1741081
private def T487 := ckp3 0 1 98285 4753 111461832 17935813017600 8971680996369
private def S488 := ckp4 0 1 111461832 17935813017600 8971680996369 127 4499
private def S489 := ckp4 0 1 111461832 17935813017600 8971680996369 1588 1323
private lemma O490 : gBB 1 1323 111461832 17935813017600 8971680996369 = true :=
  gBB_succ (k := 0) (qsg 1588 98412 1323 S489.down (qsg 127 98285 4499 S488.down T487.down))

private def E491 := ckp6 1321 147241080075 13567180800 6791582889 99 1745041 1746363
private def T492 := ckp3 0 1 98307 4715 110957859 18017216102400 9012430493703
private def S493 := ckp4 0 1 110957859 18017216102400 9012430493703 104 4507
private def S494 := ckp4 0 1 110957859 18017216102400 9012430493703 1589 1329
private lemma O495 : gBB 1 1329 110957859 18017216102400 9012430493703 = true :=
  gBB_succ (k := 0) (qsg 1589 98411 1329 S494.down (qsg 104 98307 4507 S493.down T492.down))

private def E496 := ckp6 1327 147241080075 13567180800 6791582889 99 1760929 1762257
private def T497 := ckp3 0 1 98424 4515 108185951 18478500249600 9243344311929
private def S498 := ckp4 0 1 108185951 18478500249600 9243344311929 1576 1363
private lemma O499 : gBB 1 1363 108185951 18478500249600 9243344311929 = true :=
  gBB_succ (k := 0) (qsg 1576 98424 1363 S498.down T497.down)

private def E500 := ckp6 1361 147241080075 13567180800 6791582889 99 1852321 1853683
private def T501 := ckp3 0 1 98462 4451 107240407 18641306419200 9324843306597
private def S502 := ckp4 0 1 107240407 18641306419200 9324843306597 1538 1375
private lemma O503 : gBB 1 1375 107240407 18641306419200 9324843306597 = true :=
  gBB_succ (k := 0) (qsg 1538 98462 1375 S502.down T501.down)

private def E504 := ckp6 1373 147241080075 13567180800 6791582889 99 1885129 1886503
private def T505 := ckp3 0 1 98487 4409 106619174 18749843865600 9379175969709
private def S506 := ckp4 0 1 106619174 18749843865600 9379175969709 1513 1383
private lemma O507 : gBB 1 1383 106619174 18749843865600 9379175969709 = true :=
  gBB_succ (k := 0) (qsg 1513 98487 1383 S506.down T505.down)

private def E508 := ckp6 1381 147241080075 13567180800 6791582889 99 1907161 1908543
private def T509 := ckp3 0 1 98569 4273 104500411 19129724928000 9569340290601
private def S510 := ckp4 0 1 104500411 19129724928000 9569340290601 1431 1411
private lemma O511 : gBB 1 1411 104500411 19129724928000 9569340290601 = true :=
  gBB_succ (k := 0) (qsg 1431 98569 1411 S510.down T509.down)

private def E512 := ckp6 1409 147241080075 13567180800 6791582889 99 1985281 1986691
private def T513 := ckp3 0 1 98607 4211 103472298 19319665459200 9664422451047
private def S514 := ckp4 0 1 103472298 19319665459200 9664422451047 1393 1425
private lemma O515 : gBB 1 1425 103472298 19319665459200 9664422451047 = true :=
  gBB_succ (k := 0) (qsg 1393 98607 1425 S514.down T513.down)

private def E516 := ckp6 1423 147241080075 13567180800 6791582889 99 2024929 2026353
private def T517 := ckp3 0 1 98634 4167 102750230 19455337267200 9732338279937
private def S518 := ckp4 0 1 102750230 19455337267200 9732338279937 1366 1435
private lemma O519 : gBB 1 1435 102750230 19455337267200 9732338279937 = true :=
  gBB_succ (k := 0) (qsg 1366 98634 1435 S518.down T517.down)

private def E520 := ckp6 1433 147241080075 13567180800 6791582889 99 2053489 2054923
private def T521 := ckp3 0 1 98669 4111 101756102 19645277798400 9827420440383
private def S522 := ckp4 0 1 101756102 19645277798400 9827420440383 1331 1449
private lemma O523 : gBB 1 1449 101756102 19645277798400 9827420440383 = true :=
  gBB_succ (k := 0) (qsg 1331 98669 1449 S522.down T521.down)

private def E524 := ckp6 1447 147241080075 13567180800 6791582889 99 2093809 2095257
private def T525 := ckp3 0 1 98679 4095 101475589 19699546521600 9854586771939
private def S526 := ckp4 0 1 101475589 19699546521600 9854586771939 1321 1453
private lemma O527 : gBB 1 1453 101475589 19699546521600 9854586771939 = true :=
  gBB_succ (k := 0) (qsg 1321 98679 1453 S526.down T525.down)

private def E528 := ckp6 1451 147241080075 13567180800 6791582889 99 2105401 2106853
private def T529 := ckp3 0 1 98684 4087 101335911 19726680883200 9868169937717
private def S530 := ckp4 0 1 101335911 19726680883200 9868169937717 1316 1455
private lemma O531 : gBB 1 1455 101335911 19726680883200 9868169937717 = true :=
  gBB_succ (k := 0) (qsg 1316 98684 1455 S530.down T529.down)

private def E532 := ckp6 1453 147241080075 13567180800 6791582889 99 2111209 2112663
private def T533 := ckp3 0 1 98699 4063 100919177 19808083968000 9908919435051
private def S534 := ckp4 0 1 100919177 19808083968000 9908919435051 1301 1461
private lemma O535 : gBB 1 1461 100919177 19808083968000 9908919435051 = true :=
  gBB_succ (k := 0) (qsg 1301 98699 1461 S534.down T533.down)

private def E536 := ckp6 1459 147241080075 13567180800 6791582889 99 2128681 2130141
private def T537 := ckp3 0 1 98728 4017 100095907 19970890137600 9990418429719
private def S538 := ckp4 0 1 100095907 19970890137600 9990418429719 1272 1473
private lemma O539 : gBB 1 1473 100095907 19970890137600 9990418429719 = true :=
  gBB_succ (k := 0) (qsg 1272 98728 1473 S538.down T537.down)

private def E540 := ckp6 1471 147241080075 13567180800 6791582889 99 2163841 2165313
private def T541 := ckp3 0 1 98770 3951 98885883 20215099392000 10112666921721
private def S542 := ckp4 0 1 98885883 20215099392000 10112666921721 1230 1491
private lemma O543 : gBB 1 1491 98885883 20215099392000 10112666921721 = true :=
  gBB_succ (k := 0) (qsg 1230 98770 1491 S542.down T541.down)

private def E544 := ckp6 1489 147241080075 13567180800 6791582889 99 2217121 2218611
private def T545 := ckp3 1 2 98743 2547 147241080075 13567180800 6791582889
private def S546 := ckp4 1 2 147241080075 13567180800 6791582889 74 2399
private def S547 := ckp4 1 2 147241080075 13567180800 6791582889 33 2333
private def S548 := ckp4 1 2 147241080075 13567180800 6791582889 41 2251
private def S549 := ckp4 1 2 147241080075 13567180800 6791582889 22 2207
private def S550 := ckp4 1 2 147241080075 13567180800 6791582889 27 2153
private def S551 := ckp4 1 2 147241080075 13567180800 6791582889 12 2129
private def S552 := ckp4 1 2 147241080075 13567180800 6791582889 24 2081
private def S553 := ckp4 1 2 147241080075 13567180800 6791582889 21 2039
private def S554 := ckp4 1 2 147241080075 13567180800 6791582889 14 2011
private def S555 := ckp4 1 2 147241080075 13567180800 6791582889 6 1999
private def S556 := ckp4 1 2 147241080075 13567180800 6791582889 24 1951
private def S557 := ckp4 1 2 147241080075 13567180800 6791582889 19 1913
private def S558 := ckp4 1 2 147241080075 13567180800 6791582889 17 1879
private def S559 := ckp4 1 2 147241080075 13567180800 6791582889 3 1873
private def S560 := ckp4 1 2 147241080075 13567180800 6791582889 3 1867
private def S561 := ckp4 1 2 147241080075 13567180800 6791582889 18 1831
private def S562 := ckp4 1 2 147241080075 13567180800 6791582889 10 1811
private def S563 := ckp4 1 2 147241080075 13567180800 6791582889 5 1801
private def S564 := ckp4 1 2 147241080075 13567180800 6791582889 6 1789
private def S565 := ckp4 1 2 147241080075 13567180800 6791582889 1 1787
private def S566 := ckp4 1 2 147241080075 13567180800 6791582889 2 1783
private def S567 := ckp4 1 2 147241080075 13567180800 6791582889 12 1759
private def S568 := ckp4 1 2 147241080075 13567180800 6791582889 3 1753
private def S569 := ckp4 1 2 147241080075 13567180800 6791582889 10 1733
private def S570 := ckp4 1 2 147241080075 13567180800 6791582889 5 1723
private def S571 := ckp4 1 2 147241080075 13567180800 6791582889 12 1699
private def S572 := ckp4 1 2 147241080075 13567180800 6791582889 1 1697
private def S573 := ckp4 1 2 147241080075 13567180800 6791582889 14 1669
private def S574 := ckp4 1 2 147241080075 13567180800 6791582889 1 1667
private def S575 := ckp4 1 2 147241080075 13567180800 6791582889 5 1657
private def S576 := ckp4 1 2 147241080075 13567180800 6791582889 15 1627
private def S577 := ckp4 1 2 147241080075 13567180800 6791582889 3 1621
private def S578 := ckp4 1 2 147241080075 13567180800 6791582889 4 1613
private def S579 := ckp4 1 2 147241080075 13567180800 6791582889 3 1607
private def S580 := ckp4 1 2 147241080075 13567180800 6791582889 5 1597
private def S581 := ckp4 1 2 147241080075 13567180800 6791582889 9 1579
private def S582 := ckp4 1 2 147241080075 13567180800 6791582889 4 1571
private def S583 := ckp4 1 2 147241080075 13567180800 6791582889 14 1543
private def S584 := ckp4 1 2 147241080075 13567180800 6791582889 6 1531
private def S585 := ckp4 1 2 147241080075 13567180800 6791582889 4 1523
private def S586 := ckp4 1 2 147241080075 13567180800 6791582889 16 1491
private def S587 := ckp4 1 2 147241080075 13567180800 6791582889 8 1473
private def S588 := ckp4 1 2 147241080075 13567180800 6791582889 5 1461
private def S589 := ckp4 1 2 147241080075 13567180800 6791582889 2 1455
private def S590 := ckp4 1 2 147241080075 13567180800 6791582889 1 1449
private def S591 := ckp4 1 2 147241080075 13567180800 6791582889 6 1435
private def S592 := ckp4 1 2 147241080075 13567180800 6791582889 4 1425
private def S593 := ckp4 1 2 147241080075 13567180800 6791582889 6 1411
private def S594 := ckp4 1 2 147241080075 13567180800 6791582889 13 1383
private def S595 := ckp4 1 2 147241080075 13567180800 6791582889 3 1375
private def S596 := ckp4 1 2 147241080075 13567180800 6791582889 5 1363
private def S597 := ckp4 1 2 147241080075 13567180800 6791582889 16 1329
private def S598 := ckp4 1 2 147241080075 13567180800 6791582889 2 1323
private def S599 := ckp4 1 2 147241080075 13567180800 6791582889 5 1309
private def S600 := ckp4 1 2 147241080075 13567180800 6791582889 1 1305
private def S601 := ckp4 1 2 147241080075 13567180800 6791582889 2 1299
private def S602 := ckp4 1 2 147241080075 13567180800 6791582889 3 1291
private def S603 := ckp4 1 2 147241080075 13567180800 6791582889 2 1285
private def S604 := ckp4 1 2 147241080075 13567180800 6791582889 1 1281
private def S605 := ckp4 1 2 147241080075 13567180800 6791582889 14 1251
private def S606 := ckp4 1 2 147241080075 13567180800 6791582889 5 1239
private def S607 := ckp4 1 2 147241080075 13567180800 6791582889 3 1231
private def S608 := ckp4 1 2 147241080075 13567180800 6791582889 7 1215
private def S609 := ckp4 1 2 147241080075 13567180800 6791582889 5 1203
private def S610 := ckp4 1 2 147241080075 13567180800 6791582889 3 1195
private def S611 := ckp4 1 2 147241080075 13567180800 6791582889 5 1183
private def S612 := ckp4 1 2 147241080075 13567180800 6791582889 4 1173
private def S613 := ckp4 1 2 147241080075 13567180800 6791582889 3 1165
private def S614 := ckp4 1 2 147241080075 13567180800 6791582889 4 1155
private def S615 := ckp4 1 2 147241080075 13567180800 6791582889 11 1131
private def S616 := ckp4 1 2 147241080075 13567180800 6791582889 2 1125
private def S617 := ckp4 1 2 147241080075 13567180800 6791582889 6 1111
private def S618 := ckp4 1 2 147241080075 13567180800 6791582889 2 1105
private def S619 := ckp4 1 2 147241080075 13567180800 6791582889 4 1095
private def S620 := ckp4 1 2 147241080075 13567180800 6791582889 2 1089
private def S621 := ckp4 1 2 147241080075 13567180800 6791582889 8 1071
private def S622 := ckp4 1 2 147241080075 13567180800 6791582889 8 1053
private def S623 := ckp4 1 2 147241080075 13567180800 6791582889 8 1035
private def S624 := ckp4 1 2 147241080075 13567180800 6791582889 5 1021
private def S625 := ckp4 1 2 147241080075 13567180800 6791582889 4 1011
private def S626 := ckp4 1 2 147241080075 13567180800 6791582889 5 999
private def S627 := ckp4 1 2 147241080075 13567180800 6791582889 6 985
private def S628 := ckp4 1 2 147241080075 13567180800 6791582889 2 979
private def S629 := ckp4 1 2 147241080075 13567180800 6791582889 4 969
private def S630 := ckp4 1 2 147241080075 13567180800 6791582889 9 949
private def S631 := ckp4 1 2 147241080075 13567180800 6791582889 2 943
private def S632 := ckp4 1 2 147241080075 13567180800 6791582889 10 921
private def S633 := ckp4 1 2 147241080075 13567180800 6791582889 5 909
private def S634 := ckp4 1 2 147241080075 13567180800 6791582889 9 889
private def S635 := ckp4 1 2 147241080075 13567180800 6791582889 4 879
private def S636 := ckp4 1 2 147241080075 13567180800 6791582889 8 861
private def S637 := ckp4 1 2 147241080075 13567180800 6791582889 413 33
private lemma O638 : gBB 2 33 147241080075 13567180800 6791582889 = true :=
  gBB_succ (k := 1) (qsg 413 99587 33 S637.down (qsg 1 99586 859 (seg_one1 (rec := (gBB 1)) (j := 2) (cap := 147241080075) (num := 13567180800) (den := 6791582889) (q := 859) (eloop_cons (rec := (gBB 1)) (j := 2) (q := 859) (cap := 147241080075) (num := 13567180800) (den := 6791582889) (n := 99) (pw := 859) (s := 860) (rec_ok (a := gtest 11667775488000 5833969701651) O261) E262.down)) (qsg 8 99578 861 S636.down (qsg 1 99577 877 (seg_one1 (rec := (gBB 1)) (j := 2) (cap := 147241080075) (num := 13567180800) (den := 6791582889) (q := 877) (eloop_cons (rec := (gBB 1)) (j := 2) (q := 877) (cap := 147241080075) (num := 13567180800) (den := 6791582889) (n := 99) (pw := 877) (s := 878) (rec_ok (a := gtest 11911984742400 5956218193653) O268) E269.down)) (qsg 4 99573 879 S635.down (qsg 1 99572 887 (seg_one1 (rec := (gBB 1)) (j := 2) (cap := 147241080075) (num := 13567180800) (den := 6791582889) (q := 887) (eloop_cons (rec := (gBB 1)) (j := 2) (q := 887) (cap := 147241080075) (num := 13567180800) (den := 6791582889) (n := 99) (pw := 887) (s := 888) (rec_ok (a := gtest 12047656550400 6024134022543) O275) E276.down)) (qsg 9 99563 889 S634.down (qsg 1 99562 907 (seg_one1 (rec := (gBB 1)) (j := 2) (cap := 147241080075) (num := 13567180800) (den := 6791582889) (q := 907) (eloop_cons (rec := (gBB 1)) (j := 2) (q := 907) (cap := 147241080075) (num := 13567180800) (den := 6791582889) (n := 99) (pw := 907) (s := 908) (rec_ok (a := gtest 12319000166400 6159965680323) O282) E283.down)) (qsg 5 99557 909 S633.down (qsg 1 99556 919 (seg_one1 (rec := (gBB 1)) (j := 2) (cap := 147241080075) (num := 13567180800) (den := 6791582889) (q := 919) (eloop_cons (rec := (gBB 1)) (j := 2) (q := 919) (cap := 147241080075) (num := 13567180800) (den := 6791582889) (n := 99) (pw := 919) (s := 920) (rec_ok (a := gtest 12481806336000 6241464674991) O289) E290.down)) (qsg 10 99546 921 S632.down (qsg 1 99545 941 (seg_one1 (rec := (gBB 1)) (j := 2) (cap := 147241080075) (num := 13567180800) (den := 6791582889) (q := 941) (eloop_cons (rec := (gBB 1)) (j := 2) (q := 941) (cap := 147241080075) (num := 13567180800) (den := 6791582889) (n := 99) (pw := 941) (s := 942) (rec_ok (a := gtest 12780284313600 6390879498549) O296) E297.down)) (qsg 2 99543 943 S631.down (qsg 1 99542 947 (seg_one1 (rec := (gBB 1)) (j := 2) (cap := 147241080075) (num := 13567180800) (den := 6791582889) (q := 947) (eloop_cons (rec := (gBB 1)) (j := 2) (q := 947) (cap := 147241080075) (num := 13567180800) (den := 6791582889) (n := 99) (pw := 947) (s := 948) (rec_ok (a := gtest 12861687398400 6431628995883) O303) E304.down)) (qsg 9 99533 949 S630.down (qsg 1 99532 967 (seg_one1 (rec := (gBB 1)) (j := 2) (cap := 147241080075) (num := 13567180800) (den := 6791582889) (q := 967) (eloop_cons (rec := (gBB 1)) (j := 2) (q := 967) (cap := 147241080075) (num := 13567180800) (den := 6791582889) (n := 99) (pw := 967) (s := 968) (rec_ok (a := gtest 13133031014400 6567460653663) O310) E311.down)) (qsg 4 99528 969 S629.down (qsg 1 99527 977 (seg_one1 (rec := (gBB 1)) (j := 2) (cap := 147241080075) (num := 13567180800) (den := 6791582889) (q := 977) (eloop_cons (rec := (gBB 1)) (j := 2) (q := 977) (cap := 147241080075) (num := 13567180800) (den := 6791582889) (n := 99) (pw := 977) (s := 978) (rec_ok (a := gtest 13268702822400 6635376482553) O317) E318.down)) (qsg 2 99525 979 S628.down (qsg 1 99524 983 (seg_one1 (rec := (gBB 1)) (j := 2) (cap := 147241080075) (num := 13567180800) (den := 6791582889) (q := 983) (eloop_cons (rec := (gBB 1)) (j := 2) (q := 983) (cap := 147241080075) (num := 13567180800) (den := 6791582889) (n := 99) (pw := 983) (s := 984) (rec_ok (a := gtest 13350105907200 6676125979887) O324) E325.down)) (qsg 6 99518 985 S627.down (qsg 1 99517 997 (seg_one1 (rec := (gBB 1)) (j := 2) (cap := 147241080075) (num := 13567180800) (den := 6791582889) (q := 997) (eloop_cons (rec := (gBB 1)) (j := 2) (q := 997) (cap := 147241080075) (num := 13567180800) (den := 6791582889) (n := 99) (pw := 997) (s := 998) (rec_ok (a := gtest 13540046438400 6771208140333) O331) E332.down)) (qsg 5 99512 999 S626.down (qsg 1 99511 1009 (seg_one1 (rec := (gBB 1)) (j := 2) (cap := 147241080075) (num := 13567180800) (den := 6791582889) (q := 1009) (eloop_cons (rec := (gBB 1)) (j := 2) (q := 1009) (cap := 147241080075) (num := 13567180800) (den := 6791582889) (n := 99) (pw := 1009) (s := 1010) (rec_ok (a := gtest 13702852608000 6852707135001) O338) E339.down)) (qsg 4 99507 1011 S625.down (qsg 1 99506 1019 (seg_one1 (rec := (gBB 1)) (j := 2) (cap := 147241080075) (num := 13567180800) (den := 6791582889) (q := 1019) (eloop_cons (rec := (gBB 1)) (j := 2) (q := 1019) (cap := 147241080075) (num := 13567180800) (den := 6791582889) (n := 99) (pw := 1019) (s := 1020) (rec_ok (a := gtest 13838524416000 6920622963891) O344) E345.down)) (qsg 5 99501 1021 S624.down (qsg 1 99500 1031 (seg_one1 (rec := (gBB 1)) (j := 2) (cap := 147241080075) (num := 13567180800) (den := 6791582889) (q := 1031) (eloop_cons (rec := (gBB 1)) (j := 2) (q := 1031) (cap := 147241080075) (num := 13567180800) (den := 6791582889) (n := 99) (pw := 1031) (s := 1032) (rec_ok (a := gtest 14001330585600 7002121958559) O350) E351.down)) (qsg 1 99499 1033 (seg_one1 (rec := (gBB 1)) (j := 2) (cap := 147241080075) (num := 13567180800) (den := 6791582889) (q := 1033) (eloop_cons (rec := (gBB 1)) (j := 2) (q := 1033) (cap := 147241080075) (num := 13567180800) (den := 6791582889) (n := 99) (pw := 1033) (s := 1034) (rec_ok (a := gtest 14028464947200 7015705124337) O356) E357.down)) (qsg 8 99491 1035 S623.down (qsg 1 99490 1051 (seg_one1 (rec := (gBB 1)) (j := 2) (cap := 147241080075) (num := 13567180800) (den := 6791582889) (q := 1051) (eloop_cons (rec := (gBB 1)) (j := 2) (q := 1051) (cap := 147241080075) (num := 13567180800) (den := 6791582889) (n := 99) (pw := 1051) (s := 1052) (rec_ok (a := gtest 14272674201600 7137953616339) O362) E363.down)) (qsg 8 99482 1053 S622.down (qsg 1 99481 1069 (seg_one1 (rec := (gBB 1)) (j := 2) (cap := 147241080075) (num := 13567180800) (den := 6791582889) (q := 1069) (eloop_cons (rec := (gBB 1)) (j := 2) (q := 1069) (cap := 147241080075) (num := 13567180800) (den := 6791582889) (n := 99) (pw := 1069) (s := 1070) (rec_ok (a := gtest 14516883456000 7260202108341) O368) E369.down)) (qsg 8 99473 1071 S621.down (qsg 1 99472 1087 (seg_one1 (rec := (gBB 1)) (j := 2) (cap := 147241080075) (num := 13567180800) (den := 6791582889) (q := 1087) (eloop_cons (rec := (gBB 1)) (j := 2) (q := 1087) (cap := 147241080075) (num := 13567180800) (den := 6791582889) (n := 99) (pw := 1087) (s := 1088) (rec_ok (a := gtest 14761092710400 7382450600343) O374) E375.down)) (qsg 2 99470 1089 S620.down (qsg 1 99469 1093 (seg_one1 (rec := (gBB 1)) (j := 2) (cap := 147241080075) (num := 13567180800) (den := 6791582889) (q := 1093) (eloop_cons (rec := (gBB 1)) (j := 2) (q := 1093) (cap := 147241080075) (num := 13567180800) (den := 6791582889) (n := 99) (pw := 1093) (s := 1094) (rec_ok (a := gtest 14842495795200 7423200097677) O380) E381.down)) (qsg 4 99465 1095 S619.down (qsg 1 99464 1103 (seg_one1 (rec := (gBB 1)) (j := 2) (cap := 147241080075) (num := 13567180800) (den := 6791582889) (q := 1103) (eloop_cons (rec := (gBB 1)) (j := 2) (q := 1103) (cap := 147241080075) (num := 13567180800) (den := 6791582889) (n := 99) (pw := 1103) (s := 1104) (rec_ok (a := gtest 14978167603200 7491115926567) O385) E386.down)) (qsg 2 99462 1105 S618.down (qsg 1 99461 1109 (seg_one1 (rec := (gBB 1)) (j := 2) (cap := 147241080075) (num := 13567180800) (den := 6791582889) (q := 1109) (eloop_cons (rec := (gBB 1)) (j := 2) (q := 1109) (cap := 147241080075) (num := 13567180800) (den := 6791582889) (n := 99) (pw := 1109) (s := 1110) (rec_ok (a := gtest 15059570688000 7531865423901) O390) E391.down)) (qsg 6 99455 1111 S617.down (qsg 1 99454 1123 (seg_one1 (rec := (gBB 1)) (j := 2) (cap := 147241080075) (num := 13567180800) (den := 6791582889) (q := 1123) (eloop_cons (rec := (gBB 1)) (j := 2) (q := 1123) (cap := 147241080075) (num := 13567180800) (den := 6791582889) (n := 99) (pw := 1123) (s := 1124) (rec_ok (a := gtest 15249511219200 7626947584347) O395) E396.down)) (qsg 2 99452 1125 S616.down (qsg 1 99451 1129 (seg_one1 (rec := (gBB 1)) (j := 2) (cap := 147241080075) (num := 13567180800) (den := 6791582889) (q := 1129) (eloop_cons (rec := (gBB 1)) (j := 2) (q := 1129) (cap := 147241080075) (num := 13567180800) (den := 6791582889) (n := 99) (pw := 1129) (s := 1130) (rec_ok (a := gtest 15330914304000 7667697081681) O400) E401.down)) (qsg 11 99440 1131 S615.down (qsg 1 99439 1153 (seg_one1 (rec := (gBB 1)) (j := 2) (cap := 147241080075) (num := 13567180800) (den := 6791582889) (q := 1153) (eloop_cons (rec := (gBB 1)) (j := 2) (q := 1153) (cap := 147241080075) (num := 13567180800) (den := 6791582889) (n := 99) (pw := 1153) (s := 1154) (rec_ok (a := gtest 15656526643200 7830695071017) O405) E406.down)) (qsg 4 99435 1155 S614.down (qsg 1 99434 1163 (seg_one1 (rec := (gBB 1)) (j := 2) (cap := 147241080075) (num := 13567180800) (den := 6791582889) (q := 1163) (eloop_cons (rec := (gBB 1)) (j := 2) (q := 1163) (cap := 147241080075) (num := 13567180800) (den := 6791582889) (n := 99) (pw := 1163) (s := 1164) (rec_ok (a := gtest 15792198451200 7898610899907) O410) E411.down)) (qsg 3 99431 1165 S613.down (qsg 1 99430 1171 (seg_one1 (rec := (gBB 1)) (j := 2) (cap := 147241080075) (num := 13567180800) (den := 6791582889) (q := 1171) (eloop_cons (rec := (gBB 1)) (j := 2) (q := 1171) (cap := 147241080075) (num := 13567180800) (den := 6791582889) (n := 99) (pw := 1171) (s := 1172) (rec_ok (a := gtest 15900735897600 7952943563019) O415) E416.down)) (qsg 4 99426 1173 S612.down (qsg 1 99425 1181 (seg_one1 (rec := (gBB 1)) (j := 2) (cap := 147241080075) (num := 13567180800) (den := 6791582889) (q := 1181) (eloop_cons (rec := (gBB 1)) (j := 2) (q := 1181) (cap := 147241080075) (num := 13567180800) (den := 6791582889) (n := 99) (pw := 1181) (s := 1182) (rec_ok (a := gtest 16036407705600 8020859391909) O420) E421.down)) (qsg 5 99420 1183 S611.down (qsg 1 99419 1193 (seg_one1 (rec := (gBB 1)) (j := 2) (cap := 147241080075) (num := 13567180800) (den := 6791582889) (q := 1193) (eloop_cons (rec := (gBB 1)) (j := 2) (q := 1193) (cap := 147241080075) (num := 13567180800) (den := 6791582889) (n := 99) (pw := 1193) (s := 1194) (rec_ok (a := gtest 16199213875200 8102358386577) O425) E426.down)) (qsg 3 99416 1195 S610.down (qsg 1 99415 1201 (seg_one1 (rec := (gBB 1)) (j := 2) (cap := 147241080075) (num := 13567180800) (den := 6791582889) (q := 1201) (eloop_cons (rec := (gBB 1)) (j := 2) (q := 1201) (cap := 147241080075) (num := 13567180800) (den := 6791582889) (n := 99) (pw := 1201) (s := 1202) (rec_ok (a := gtest 16307751321600 8156691049689) O430) E431.down)) (qsg 5 99410 1203 S609.down (qsg 1 99409 1213 (seg_one1 (rec := (gBB 1)) (j := 2) (cap := 147241080075) (num := 13567180800) (den := 6791582889) (q := 1213) (eloop_cons (rec := (gBB 1)) (j := 2) (q := 1213) (cap := 147241080075) (num := 13567180800) (den := 6791582889) (n := 99) (pw := 1213) (s := 1214) (rec_ok (a := gtest 16470557491200 8238190044357) O435) E436.down)) (qsg 7 99402 1215 S608.down (qsg 1 99401 1229 (seg_one1 (rec := (gBB 1)) (j := 2) (cap := 147241080075) (num := 13567180800) (den := 6791582889) (q := 1229) (eloop_cons (rec := (gBB 1)) (j := 2) (q := 1229) (cap := 147241080075) (num := 13567180800) (den := 6791582889) (n := 99) (pw := 1229) (s := 1230) (rec_ok (a := gtest 16687632384000 8346855370581) O440) E441.down)) (qsg 3 99398 1231 S607.down (qsg 1 99397 1237 (seg_one1 (rec := (gBB 1)) (j := 2) (cap := 147241080075) (num := 13567180800) (den := 6791582889) (q := 1237) (eloop_cons (rec := (gBB 1)) (j := 2) (q := 1237) (cap := 147241080075) (num := 13567180800) (den := 6791582889) (n := 99) (pw := 1237) (s := 1238) (rec_ok (a := gtest 16796169830400 8401188033693) O445) E446.down)) (qsg 5 99392 1239 S606.down (qsg 1 99391 1249 (seg_one1 (rec := (gBB 1)) (j := 2) (cap := 147241080075) (num := 13567180800) (den := 6791582889) (q := 1249) (eloop_cons (rec := (gBB 1)) (j := 2) (q := 1249) (cap := 147241080075) (num := 13567180800) (den := 6791582889) (n := 99) (pw := 1249) (s := 1250) (rec_ok (a := gtest 16958976000000 8482687028361) O450) E451.down)) (qsg 14 99377 1251 S605.down (qsg 1 99376 1279 (seg_one1 (rec := (gBB 1)) (j := 2) (cap := 147241080075) (num := 13567180800) (den := 6791582889) (q := 1279) (eloop_cons (rec := (gBB 1)) (j := 2) (q := 1279) (cap := 147241080075) (num := 13567180800) (den := 6791582889) (n := 99) (pw := 1279) (s := 1280) (rec_ok (a := gtest 17365991424000 8686434515031) O455) E456.down)) (qsg 1 99375 1281 S604.down (qsg 1 99374 1283 (seg_one1 (rec := (gBB 1)) (j := 2) (cap := 147241080075) (num := 13567180800) (den := 6791582889) (q := 1283) (eloop_cons (rec := (gBB 1)) (j := 2) (q := 1283) (cap := 147241080075) (num := 13567180800) (den := 6791582889) (n := 99) (pw := 1283) (s := 1284) (rec_ok (a := gtest 17420260147200 8713600846587) O460) E461.down)) (qsg 2 99372 1285 S603.down (qsg 1 99371 1289 (seg_one1 (rec := (gBB 1)) (j := 2) (cap := 147241080075) (num := 13567180800) (den := 6791582889) (q := 1289) (eloop_cons (rec := (gBB 1)) (j := 2) (q := 1289) (cap := 147241080075) (num := 13567180800) (den := 6791582889) (n := 99) (pw := 1289) (s := 1290) (rec_ok (a := gtest 17501663232000 8754350343921) O465) E466.down)) (qsg 3 99368 1291 S602.down (qsg 1 99367 1297 (seg_one1 (rec := (gBB 1)) (j := 2) (cap := 147241080075) (num := 13567180800) (den := 6791582889) (q := 1297) (eloop_cons (rec := (gBB 1)) (j := 2) (q := 1297) (cap := 147241080075) (num := 13567180800) (den := 6791582889) (n := 99) (pw := 1297) (s := 1298) (rec_ok (a := gtest 17610200678400 8808683007033) O470) E471.down)) (qsg 2 99365 1299 S601.down (qsg 1 99364 1303 (seg_one1 (rec := (gBB 1)) (j := 2) (cap := 147241080075) (num := 13567180800) (den := 6791582889) (q := 1303) (eloop_cons (rec := (gBB 1)) (j := 2) (q := 1303) (cap := 147241080075) (num := 13567180800) (den := 6791582889) (n := 99) (pw := 1303) (s := 1304) (rec_ok (a := gtest 17691603763200 8849432504367) O475) E476.down)) (qsg 1 99363 1305 S600.down (qsg 1 99362 1307 (seg_one1 (rec := (gBB 1)) (j := 2) (cap := 147241080075) (num := 13567180800) (den := 6791582889) (q := 1307) (eloop_cons (rec := (gBB 1)) (j := 2) (q := 1307) (cap := 147241080075) (num := 13567180800) (den := 6791582889) (n := 99) (pw := 1307) (s := 1308) (rec_ok (a := gtest 17745872486400 8876598835923) O480) E481.down)) (qsg 5 99357 1309 S599.down (qsg 1 99356 1319 (seg_one1 (rec := (gBB 1)) (j := 2) (cap := 147241080075) (num := 13567180800) (den := 6791582889) (q := 1319) (eloop_cons (rec := (gBB 1)) (j := 2) (q := 1319) (cap := 147241080075) (num := 13567180800) (den := 6791582889) (n := 99) (pw := 1319) (s := 1320) (rec_ok (a := gtest 17908678656000 8958097830591) O485) E486.down)) (qsg 1 99355 1321 (seg_one1 (rec := (gBB 1)) (j := 2) (cap := 147241080075) (num := 13567180800) (den := 6791582889) (q := 1321) (eloop_cons (rec := (gBB 1)) (j := 2) (q := 1321) (cap := 147241080075) (num := 13567180800) (den := 6791582889) (n := 99) (pw := 1321) (s := 1322) (rec_ok (a := gtest 17935813017600 8971680996369) O490) E491.down)) (qsg 2 99353 1323 S598.down (qsg 1 99352 1327 (seg_one1 (rec := (gBB 1)) (j := 2) (cap := 147241080075) (num := 13567180800) (den := 6791582889) (q := 1327) (eloop_cons (rec := (gBB 1)) (j := 2) (q := 1327) (cap := 147241080075) (num := 13567180800) (den := 6791582889) (n := 99) (pw := 1327) (s := 1328) (rec_ok (a := gtest 18017216102400 9012430493703) O495) E496.down)) (qsg 16 99336 1329 S597.down (qsg 1 99335 1361 (seg_one1 (rec := (gBB 1)) (j := 2) (cap := 147241080075) (num := 13567180800) (den := 6791582889) (q := 1361) (eloop_cons (rec := (gBB 1)) (j := 2) (q := 1361) (cap := 147241080075) (num := 13567180800) (den := 6791582889) (n := 99) (pw := 1361) (s := 1362) (rec_ok (a := gtest 18478500249600 9243344311929) O499) E500.down)) (qsg 5 99330 1363 S596.down (qsg 1 99329 1373 (seg_one1 (rec := (gBB 1)) (j := 2) (cap := 147241080075) (num := 13567180800) (den := 6791582889) (q := 1373) (eloop_cons (rec := (gBB 1)) (j := 2) (q := 1373) (cap := 147241080075) (num := 13567180800) (den := 6791582889) (n := 99) (pw := 1373) (s := 1374) (rec_ok (a := gtest 18641306419200 9324843306597) O503) E504.down)) (qsg 3 99326 1375 S595.down (qsg 1 99325 1381 (seg_one1 (rec := (gBB 1)) (j := 2) (cap := 147241080075) (num := 13567180800) (den := 6791582889) (q := 1381) (eloop_cons (rec := (gBB 1)) (j := 2) (q := 1381) (cap := 147241080075) (num := 13567180800) (den := 6791582889) (n := 99) (pw := 1381) (s := 1382) (rec_ok (a := gtest 18749843865600 9379175969709) O507) E508.down)) (qsg 13 99312 1383 S594.down (qsg 1 99311 1409 (seg_one1 (rec := (gBB 1)) (j := 2) (cap := 147241080075) (num := 13567180800) (den := 6791582889) (q := 1409) (eloop_cons (rec := (gBB 1)) (j := 2) (q := 1409) (cap := 147241080075) (num := 13567180800) (den := 6791582889) (n := 99) (pw := 1409) (s := 1410) (rec_ok (a := gtest 19129724928000 9569340290601) O511) E512.down)) (qsg 6 99305 1411 S593.down (qsg 1 99304 1423 (seg_one1 (rec := (gBB 1)) (j := 2) (cap := 147241080075) (num := 13567180800) (den := 6791582889) (q := 1423) (eloop_cons (rec := (gBB 1)) (j := 2) (q := 1423) (cap := 147241080075) (num := 13567180800) (den := 6791582889) (n := 99) (pw := 1423) (s := 1424) (rec_ok (a := gtest 19319665459200 9664422451047) O515) E516.down)) (qsg 4 99300 1425 S592.down (qsg 1 99299 1433 (seg_one1 (rec := (gBB 1)) (j := 2) (cap := 147241080075) (num := 13567180800) (den := 6791582889) (q := 1433) (eloop_cons (rec := (gBB 1)) (j := 2) (q := 1433) (cap := 147241080075) (num := 13567180800) (den := 6791582889) (n := 99) (pw := 1433) (s := 1434) (rec_ok (a := gtest 19455337267200 9732338279937) O519) E520.down)) (qsg 6 99293 1435 S591.down (qsg 1 99292 1447 (seg_one1 (rec := (gBB 1)) (j := 2) (cap := 147241080075) (num := 13567180800) (den := 6791582889) (q := 1447) (eloop_cons (rec := (gBB 1)) (j := 2) (q := 1447) (cap := 147241080075) (num := 13567180800) (den := 6791582889) (n := 99) (pw := 1447) (s := 1448) (rec_ok (a := gtest 19645277798400 9827420440383) O523) E524.down)) (qsg 1 99291 1449 S590.down (qsg 1 99290 1451 (seg_one1 (rec := (gBB 1)) (j := 2) (cap := 147241080075) (num := 13567180800) (den := 6791582889) (q := 1451) (eloop_cons (rec := (gBB 1)) (j := 2) (q := 1451) (cap := 147241080075) (num := 13567180800) (den := 6791582889) (n := 99) (pw := 1451) (s := 1452) (rec_ok (a := gtest 19699546521600 9854586771939) O527) E528.down)) (qsg 1 99289 1453 (seg_one1 (rec := (gBB 1)) (j := 2) (cap := 147241080075) (num := 13567180800) (den := 6791582889) (q := 1453) (eloop_cons (rec := (gBB 1)) (j := 2) (q := 1453) (cap := 147241080075) (num := 13567180800) (den := 6791582889) (n := 99) (pw := 1453) (s := 1454) (rec_ok (a := gtest 19726680883200 9868169937717) O531) E532.down)) (qsg 2 99287 1455 S589.down (qsg 1 99286 1459 (seg_one1 (rec := (gBB 1)) (j := 2) (cap := 147241080075) (num := 13567180800) (den := 6791582889) (q := 1459) (eloop_cons (rec := (gBB 1)) (j := 2) (q := 1459) (cap := 147241080075) (num := 13567180800) (den := 6791582889) (n := 99) (pw := 1459) (s := 1460) (rec_ok (a := gtest 19808083968000 9908919435051) O535) E536.down)) (qsg 5 99281 1461 S588.down (qsg 1 99280 1471 (seg_one1 (rec := (gBB 1)) (j := 2) (cap := 147241080075) (num := 13567180800) (den := 6791582889) (q := 1471) (eloop_cons (rec := (gBB 1)) (j := 2) (q := 1471) (cap := 147241080075) (num := 13567180800) (den := 6791582889) (n := 99) (pw := 1471) (s := 1472) (rec_ok (a := gtest 19970890137600 9990418429719) O539) E540.down)) (qsg 8 99272 1473 S587.down (qsg 1 99271 1489 (seg_one1 (rec := (gBB 1)) (j := 2) (cap := 147241080075) (num := 13567180800) (den := 6791582889) (q := 1489) (eloop_cons (rec := (gBB 1)) (j := 2) (q := 1489) (cap := 147241080075) (num := 13567180800) (den := 6791582889) (n := 99) (pw := 1489) (s := 1490) (rec_ok (a := gtest 20215099392000 10112666921721) O543) E544.down)) (qsg 16 99255 1491 S586.down (qsg 4 99251 1523 S585.down (qsg 6 99245 1531 S584.down (qsg 14 99231 1543 S583.down (qsg 4 99227 1571 S582.down (qsg 9 99218 1579 S581.down (qsg 5 99213 1597 S580.down (qsg 3 99210 1607 S579.down (qsg 4 99206 1613 S578.down (qsg 3 99203 1621 S577.down (qsg 15 99188 1627 S576.down (qsg 5 99183 1657 S575.down (qsg 1 99182 1667 S574.down (qsg 14 99168 1669 S573.down (qsg 1 99167 1697 S572.down (qsg 12 99155 1699 S571.down (qsg 5 99150 1723 S570.down (qsg 10 99140 1733 S569.down (qsg 3 99137 1753 S568.down (qsg 12 99125 1759 S567.down (qsg 2 99123 1783 S566.down (qsg 1 99122 1787 S565.down (qsg 6 99116 1789 S564.down (qsg 5 99111 1801 S563.down (qsg 10 99101 1811 S562.down (qsg 18 99083 1831 S561.down (qsg 3 99080 1867 S560.down (qsg 3 99077 1873 S559.down (qsg 17 99060 1879 S558.down (qsg 19 99041 1913 S557.down (qsg 24 99017 1951 S556.down (qsg 6 99011 1999 S555.down (qsg 14 98997 2011 S554.down (qsg 21 98976 2039 S553.down (qsg 24 98952 2081 S552.down (qsg 12 98940 2129 S551.down (qsg 27 98913 2153 S550.down (qsg 22 98891 2207 S549.down (qsg 41 98850 2251 S548.down (qsg 33 98817 2333 S547.down (qsg 74 98743 2399 S546.down T545.down))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))

private def C639 := ckp7 1 2 3 2
private def C640 := ckp7 1 2 3 3
private def C641 := ckp7 1 2 3 4
private def C642 := ckp7 1 2 3 5
private def C643 := ckp7 1 2 3 6
private lemma QH644 : qsR 1 2 3 31 1 = true := by
  have hE : ∀ e ∈ range' 1 6, caseOK 1 2 3 31 e = true := by
    intro e he
    rw [mem_range'_1] at he
    obtain ⟨h1, h2⟩ := he
    interval_cases e
    exacts [(caseOK_of (q := 31) (e := 1) (by norm_num [PF]) O638), C639.down, C640.down, C641.down, C642.down, C643.down]
  show (smallDiv 31 || (range' 1 6).all (fun e => caseOK 1 2 3 31 e)) && true = true
  rw [all_eq_true.2 hE]
  simp

private def QS645 := ckp2 1 2 3 33 250
private def QS646 := ckp2 1 2 3 533 250
private def QS647 := ckp2 1 2 3 1033 213
private def X8 : PLift (boxOK 1 2 3 = true) := ⟨box_of XB255.down (qs_cut 714 (qs_split 31 1 713 QH644 (qs_split 33 250 463 QS645.down (qs_split 533 250 213 QS646.down QS647.down))) (by decide +kernel))⟩

private def XB648 := ckp1 1 2 4
private def T649 := ckp3 1 2 99027 1979 7749530530 257778309120 129040074891
private def S650 := ckp4 1 2 7749530530 257778309120 129040074891 39 1901
private def S651 := ckp4 1 2 7749530530 257778309120 129040074891 59 1783
private def S652 := ckp4 1 2 7749530530 257778309120 129040074891 43 1697
private def S653 := ckp4 1 2 7749530530 257778309120 129040074891 35 1627
private def S654 := ckp4 1 2 7749530530 257778309120 129040074891 15 1597
private def S655 := ckp4 1 2 7749530530 257778309120 129040074891 27 1543
private def S656 := ckp4 1 2 7749530530 257778309120 129040074891 22 1499
private def S657 := ckp4 1 2 7749530530 257778309120 129040074891 20 1459
private def S658 := ckp4 1 2 7749530530 257778309120 129040074891 4 1451
private def S659 := ckp4 1 2 7749530530 257778309120 129040074891 9 1433
private def S660 := ckp4 1 2 7749530530 257778309120 129040074891 12 1409
private def S661 := ckp4 1 2 7749530530 257778309120 129040074891 18 1373
private def S662 := ckp4 1 2 7749530530 257778309120 129040074891 23 1327
private def S663 := ckp4 1 2 7749530530 257778309120 129040074891 4 1319
private def S664 := ckp4 1 2 7749530530 257778309120 129040074891 8 1303
private def S665 := ckp4 1 2 7749530530 257778309120 129040074891 7 1289
private def S666 := ckp4 1 2 7749530530 257778309120 129040074891 5 1279
private def S667 := ckp4 1 2 7749530530 257778309120 129040074891 21 1237
private def S668 := ckp4 1 2 7749530530 257778309120 129040074891 12 1213
private def S669 := ckp4 1 2 7749530530 257778309120 129040074891 6 1201
private def S670 := ckp4 1 2 7749530530 257778309120 129040074891 4 1193
private def S671 := ckp4 1 2 7749530530 257778309120 129040074891 6 1181
private def S672 := ckp4 1 2 7749530530 257778309120 129040074891 5 1171
private def S673 := ckp4 1 2 7749530530 257778309120 129040074891 4 1163
private def S674 := ckp4 1 2 7749530530 257778309120 129040074891 5 1153
private def S675 := ckp4 1 2 7749530530 257778309120 129040074891 12 1129
private def S676 := ckp4 1 2 7749530530 257778309120 129040074891 3 1123
private def S677 := ckp4 1 2 7749530530 257778309120 129040074891 7 1109
private def S678 := ckp4 1 2 7749530530 257778309120 129040074891 3 1103
private def S679 := ckp4 1 2 7749530530 257778309120 129040074891 5 1093
private def S680 := ckp4 1 2 7749530530 257778309120 129040074891 3 1087
private def S681 := ckp4 1 2 7749530530 257778309120 129040074891 9 1069
private def S682 := ckp4 1 2 7749530530 257778309120 129040074891 9 1051
private def S683 := ckp4 1 2 7749530530 257778309120 129040074891 9 1033
private def S684 := ckp4 1 2 7749530530 257778309120 129040074891 1 1031
private def S685 := ckp4 1 2 7749530530 257778309120 129040074891 6 1019
private def S686 := ckp4 1 2 7749530530 257778309120 129040074891 5 1009
private def S687 := ckp4 1 2 7749530530 257778309120 129040074891 6 997
private def S688 := ckp4 1 2 7749530530 257778309120 129040074891 7 983
private def S689 := ckp4 1 2 7749530530 257778309120 129040074891 3 977
private def S690 := ckp4 1 2 7749530530 257778309120 129040074891 5 967
private def S691 := ckp4 1 2 7749530530 257778309120 129040074891 10 947
private def S692 := ckp4 1 2 7749530530 257778309120 129040074891 3 941
private def S693 := ckp4 1 2 7749530530 257778309120 129040074891 11 919
private def S694 := ckp4 1 2 7749530530 257778309120 129040074891 6 907
private def S695 := ckp4 1 2 7749530530 257778309120 129040074891 10 887
private def S696 := ckp4 1 2 7749530530 257778309120 129040074891 5 877
private def S697 := ckp4 1 2 7749530530 257778309120 129040074891 9 859
private def S698 := ckp4 1 2 7749530530 257778309120 129040074891 413 33
private lemma O699 : gBB 2 33 7749530530 257778309120 129040074891 = true :=
  gBB_succ (k := 1) (qsg 413 99587 33 S698.down (qsg 9 99578 859 S697.down (qsg 5 99573 877 S696.down (qsg 10 99563 887 S695.down (qsg 6 99557 907 S694.down (qsg 11 99546 919 S693.down (qsg 3 99543 941 S692.down (qsg 10 99533 947 S691.down (qsg 5 99528 967 S690.down (qsg 3 99525 977 S689.down (qsg 7 99518 983 S688.down (qsg 6 99512 997 S687.down (qsg 5 99507 1009 S686.down (qsg 6 99501 1019 S685.down (qsg 1 99500 1031 S684.down (qsg 9 99491 1033 S683.down (qsg 9 99482 1051 S682.down (qsg 9 99473 1069 S681.down (qsg 3 99470 1087 S680.down (qsg 5 99465 1093 S679.down (qsg 3 99462 1103 S678.down (qsg 7 99455 1109 S677.down (qsg 3 99452 1123 S676.down (qsg 12 99440 1129 S675.down (qsg 5 99435 1153 S674.down (qsg 4 99431 1163 S673.down (qsg 5 99426 1171 S672.down (qsg 6 99420 1181 S671.down (qsg 4 99416 1193 S670.down (qsg 6 99410 1201 S669.down (qsg 12 99398 1213 S668.down (qsg 21 99377 1237 S667.down (qsg 5 99372 1279 S666.down (qsg 7 99365 1289 S665.down (qsg 8 99357 1303 S664.down (qsg 4 99353 1319 S663.down (qsg 23 99330 1327 S662.down (qsg 18 99312 1373 S661.down (qsg 12 99300 1409 S660.down (qsg 9 99291 1433 S659.down (qsg 4 99287 1451 S658.down (qsg 20 99267 1459 S657.down (qsg 22 99245 1499 S656.down (qsg 27 99218 1543 S655.down (qsg 15 99203 1597 S654.down (qsg 35 99168 1627 S653.down (qsg 43 99125 1697 S652.down (qsg 59 99066 1783 S651.down (qsg 39 99027 1901 S650.down T649.down)))))))))))))))))))))))))))))))))))))))))))))))))

private def C700 := ckp7 1 2 4 2
private def C701 := ckp7 1 2 4 3
private def C702 := ckp7 1 2 4 4
private def C703 := ckp7 1 2 4 5
private def C704 := ckp7 1 2 4 6
private lemma QH705 : qsR 1 2 4 31 1 = true := by
  have hE : ∀ e ∈ range' 1 6, caseOK 1 2 4 31 e = true := by
    intro e he
    rw [mem_range'_1] at he
    obtain ⟨h1, h2⟩ := he
    interval_cases e
    exacts [(caseOK_of (q := 31) (e := 1) (by norm_num [PF]) O699), C700.down, C701.down, C702.down, C703.down, C704.down]
  show (smallDiv 31 || (range' 1 6).all (fun e => caseOK 1 2 4 31 e)) && true = true
  rw [all_eq_true.2 hE]
  simp

private def QS706 := ckp2 1 2 4 33 250
private def QS707 := ckp2 1 2 4 533 83
private def X9 : PLift (boxOK 1 2 4 = true) := ⟨box_of XB648.down (qs_cut 334 (qs_split 31 1 333 QH705 (qs_split 33 250 83 QS706.down QS707.down)) (by decide +kernel))⟩

private def X10 : PLift (boxOK 1 2 5 = true) := ⟨bq 151⟩
private def X11 : PLift (boxOK 1 2 6 = true) := ⟨bq 64⟩
private def X12 : PLift (boxOK 1 2 7 = true) := ⟨bq 22⟩
private def X13 : PLift (boxOK 1 2 8 = true) := ⟨bq 2⟩
private def XB708 := ckp1 1 3 2
private def QS709 := ckp2 1 3 2 31 250
private def QS710 := ckp2 1 3 2 531 250
private def QS711 := ckp2 1 3 2 1031 250
private def QS712 := ckp2 1 3 2 1531 37
private def X14 : PLift (boxOK 1 3 2 = true) := ⟨box_of XB708.down (qs_cut 787 (qs_split 31 250 537 QS709.down (qs_split 531 250 287 QS710.down (qs_split 1031 250 37 QS711.down QS712.down))) (by decide +kernel))⟩

private def XB713 := ckp1 1 3 3
private def QS714 := ckp2 1 3 3 31 250
private def QS715 := ckp2 1 3 3 531 118
private def X15 : PLift (boxOK 1 3 3 = true) := ⟨box_of XB713.down (qs_cut 368 (qs_split 31 250 118 QS714.down QS715.down) (by decide +kernel))⟩

private def X16 : PLift (boxOK 1 3 4 = true) := ⟨bq 168⟩
private def X17 : PLift (boxOK 1 3 5 = true) := ⟨bq 72⟩
private def X18 : PLift (boxOK 1 3 6 = true) := ⟨bq 26⟩
private def X19 : PLift (boxOK 1 3 7 = true) := ⟨bq 4⟩
private def XB716 := ckp1 1 4 2
private def T717 := ckp3 1 2 98742 2549 16553730896 120714455040 60409342539
private def S718 := ckp4 1 2 16553730896 120714455040 60409342539 86 2377
private def S719 := ckp4 1 2 16553730896 120714455040 60409342539 52 2273
private def S720 := ckp4 1 2 16553730896 120714455040 60409342539 26 2221
private def S721 := ckp4 1 2 16553730896 120714455040 60409342539 34 2153
private def S722 := ckp4 1 2 16553730896 120714455040 60409342539 12 2129
private def S723 := ckp4 1 2 16553730896 120714455040 60409342539 24 2081
private def S724 := ckp4 1 2 16553730896 120714455040 60409342539 32 2017
private def S725 := ckp4 1 2 16553730896 120714455040 60409342539 7 2003
private def S726 := ckp4 1 2 16553730896 120714455040 60409342539 5 1993
private def S727 := ckp4 1 2 16553730896 120714455040 60409342539 30 1933
private def S728 := ckp4 1 2 16553730896 120714455040 60409342539 16 1901
private def S729 := ckp4 1 2 16553730896 120714455040 60409342539 12 1877
private def S730 := ckp4 1 2 16553730896 120714455040 60409342539 5 1867
private def S731 := ckp4 1 2 16553730896 120714455040 60409342539 28 1811
private def S732 := ckp4 1 2 16553730896 120714455040 60409342539 11 1789
private def S733 := ckp4 1 2 16553730896 120714455040 60409342539 3 1783
private def S734 := ckp4 1 2 16553730896 120714455040 60409342539 15 1753
private def S735 := ckp4 1 2 16553730896 120714455040 60409342539 10 1733
private def S736 := ckp4 1 2 16553730896 120714455040 60409342539 5 1723
private def S737 := ckp4 1 2 16553730896 120714455040 60409342539 12 1699
private def S738 := ckp4 1 2 16553730896 120714455040 60409342539 1 1697
private def S739 := ckp4 1 2 16553730896 120714455040 60409342539 14 1669
private def S740 := ckp4 1 2 16553730896 120714455040 60409342539 1 1667
private def S741 := ckp4 1 2 16553730896 120714455040 60409342539 5 1657
private def S742 := ckp4 1 2 16553730896 120714455040 60409342539 15 1627
private def S743 := ckp4 1 2 16553730896 120714455040 60409342539 3 1621
private def S744 := ckp4 1 2 16553730896 120714455040 60409342539 4 1613
private def S745 := ckp4 1 2 16553730896 120714455040 60409342539 3 1607
private def S746 := ckp4 1 2 16553730896 120714455040 60409342539 5 1597
private def S747 := ckp4 1 2 16553730896 120714455040 60409342539 9 1579
private def S748 := ckp4 1 2 16553730896 120714455040 60409342539 4 1571
private def S749 := ckp4 1 2 16553730896 120714455040 60409342539 14 1543
private def S750 := ckp4 1 2 16553730896 120714455040 60409342539 6 1531
private def S751 := ckp4 1 2 16553730896 120714455040 60409342539 4 1523
private def S752 := ckp4 1 2 16553730896 120714455040 60409342539 12 1499
private def S753 := ckp4 1 2 16553730896 120714455040 60409342539 5 1489
private def S754 := ckp4 1 2 16553730896 120714455040 60409342539 9 1471
private def S755 := ckp4 1 2 16553730896 120714455040 60409342539 6 1459
private def S756 := ckp4 1 2 16553730896 120714455040 60409342539 3 1453
private def S757 := ckp4 1 2 16553730896 120714455040 60409342539 1 1451
private def S758 := ckp4 1 2 16553730896 120714455040 60409342539 2 1447
private def S759 := ckp4 1 2 16553730896 120714455040 60409342539 7 1433
private def S760 := ckp4 1 2 16553730896 120714455040 60409342539 5 1423
private def S761 := ckp4 1 2 16553730896 120714455040 60409342539 7 1409
private def S762 := ckp4 1 2 16553730896 120714455040 60409342539 14 1381
private def S763 := ckp4 1 2 16553730896 120714455040 60409342539 4 1373
private def S764 := ckp4 1 2 16553730896 120714455040 60409342539 6 1361
private def S765 := ckp4 1 2 16553730896 120714455040 60409342539 17 1327
private def S766 := ckp4 1 2 16553730896 120714455040 60409342539 3 1321
private def S767 := ckp4 1 2 16553730896 120714455040 60409342539 1 1319
private def S768 := ckp4 1 2 16553730896 120714455040 60409342539 6 1307
private def S769 := ckp4 1 2 16553730896 120714455040 60409342539 2 1303
private def S770 := ckp4 1 2 16553730896 120714455040 60409342539 3 1297
private def S771 := ckp4 1 2 16553730896 120714455040 60409342539 4 1289
private def S772 := ckp4 1 2 16553730896 120714455040 60409342539 3 1283
private def S773 := ckp4 1 2 16553730896 120714455040 60409342539 2 1279
private def S774 := ckp4 1 2 16553730896 120714455040 60409342539 15 1249
private def S775 := ckp4 1 2 16553730896 120714455040 60409342539 6 1237
private def S776 := ckp4 1 2 16553730896 120714455040 60409342539 4 1229
private def S777 := ckp4 1 2 16553730896 120714455040 60409342539 8 1213
private def S778 := ckp4 1 2 16553730896 120714455040 60409342539 6 1201
private def S779 := ckp4 1 2 16553730896 120714455040 60409342539 4 1193
private def S780 := ckp4 1 2 16553730896 120714455040 60409342539 6 1181
private def S781 := ckp4 1 2 16553730896 120714455040 60409342539 5 1171
private def S782 := ckp4 1 2 16553730896 120714455040 60409342539 4 1163
private def S783 := ckp4 1 2 16553730896 120714455040 60409342539 565 33
private lemma O784 : gBB 2 33 16553730896 120714455040 60409342539 = true :=
  gBB_succ (k := 1) (qsg 565 99435 33 S783.down (qsg 4 99431 1163 S782.down (qsg 5 99426 1171 S781.down (qsg 6 99420 1181 S780.down (qsg 4 99416 1193 S779.down (qsg 6 99410 1201 S778.down (qsg 8 99402 1213 S777.down (qsg 4 99398 1229 S776.down (qsg 6 99392 1237 S775.down (qsg 15 99377 1249 S774.down (qsg 2 99375 1279 S773.down (qsg 3 99372 1283 S772.down (qsg 4 99368 1289 S771.down (qsg 3 99365 1297 S770.down (qsg 2 99363 1303 S769.down (qsg 6 99357 1307 S768.down (qsg 1 99356 1319 S767.down (qsg 3 99353 1321 S766.down (qsg 17 99336 1327 S765.down (qsg 6 99330 1361 S764.down (qsg 4 99326 1373 S763.down (qsg 14 99312 1381 S762.down (qsg 7 99305 1409 S761.down (qsg 5 99300 1423 S760.down (qsg 7 99293 1433 S759.down (qsg 2 99291 1447 S758.down (qsg 1 99290 1451 S757.down (qsg 3 99287 1453 S756.down (qsg 6 99281 1459 S755.down (qsg 9 99272 1471 S754.down (qsg 5 99267 1489 S753.down (qsg 12 99255 1499 S752.down (qsg 4 99251 1523 S751.down (qsg 6 99245 1531 S750.down (qsg 14 99231 1543 S749.down (qsg 4 99227 1571 S748.down (qsg 9 99218 1579 S747.down (qsg 5 99213 1597 S746.down (qsg 3 99210 1607 S745.down (qsg 4 99206 1613 S744.down (qsg 3 99203 1621 S743.down (qsg 15 99188 1627 S742.down (qsg 5 99183 1657 S741.down (qsg 1 99182 1667 S740.down (qsg 14 99168 1669 S739.down (qsg 1 99167 1697 S738.down (qsg 12 99155 1699 S737.down (qsg 5 99150 1723 S736.down (qsg 10 99140 1733 S735.down (qsg 15 99125 1753 S734.down (qsg 3 99122 1783 S733.down (qsg 11 99111 1789 S732.down (qsg 28 99083 1811 S731.down (qsg 5 99078 1867 S730.down (qsg 12 99066 1877 S729.down (qsg 16 99050 1901 S728.down (qsg 30 99020 1933 S727.down (qsg 5 99015 1993 S726.down (qsg 7 99008 2003 S725.down (qsg 32 98976 2017 S724.down (qsg 24 98952 2081 S723.down (qsg 12 98940 2129 S722.down (qsg 34 98906 2153 S721.down (qsg 26 98880 2221 S720.down (qsg 52 98828 2273 S719.down (qsg 86 98742 2377 S718.down T717.down))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))

private def C785 := ckp7 1 4 2 2
private def C786 := ckp7 1 4 2 3
private def C787 := ckp7 1 4 2 4
private def C788 := ckp7 1 4 2 5
private def C789 := ckp7 1 4 2 6
private lemma QH790 : qsR 1 4 2 31 1 = true := by
  have hE : ∀ e ∈ range' 1 6, caseOK 1 4 2 31 e = true := by
    intro e he
    rw [mem_range'_1] at he
    obtain ⟨h1, h2⟩ := he
    interval_cases e
    exacts [(caseOK_of (q := 31) (e := 1) (by norm_num [PF]) O784), C785.down, C786.down, C787.down, C788.down, C789.down]
  show (smallDiv 31 || (range' 1 6).all (fun e => caseOK 1 4 2 31 e)) && true = true
  rw [all_eq_true.2 hE]
  simp

private def QS791 := ckp2 1 4 2 33 250
private def QS792 := ckp2 1 4 2 533 156
private def X20 : PLift (boxOK 1 4 2 = true) := ⟨box_of XB716.down (qs_cut 407 (qs_split 31 1 406 QH790 (qs_split 33 250 156 QS791.down QS792.down)) (by decide +kernel))⟩

private def XB793 := ckp1 1 4 3
private def QS794 := ckp2 1 4 3 31 119
private def QS795 := ckp2 1 4 3 269 67
private def X21 : PLift (boxOK 1 4 3 = true) := ⟨box_of XB793.down (qs_cut 186 (qs_split 31 119 67 QS794.down QS795.down) (by decide +kernel))⟩

private def X22 : PLift (boxOK 1 4 4 = true) := ⟨bq 81⟩
private def X23 : PLift (boxOK 1 4 5 = true) := ⟨bq 30⟩
private def X24 : PLift (boxOK 1 4 6 = true) := ⟨bq 6⟩
private def X25 : PLift (boxOK 1 5 2 = true) := ⟨bq 206⟩
private def X26 : PLift (boxOK 1 5 3 = true) := ⟨bq 90⟩
private def X27 : PLift (boxOK 1 5 4 = true) := ⟨bq 35⟩
private def X28 : PLift (boxOK 1 5 5 = true) := ⟨bq 8⟩
private def X29 : PLift (boxOK 1 6 2 = true) := ⟨bq 101⟩
private def X30 : PLift (boxOK 1 6 3 = true) := ⟨bq 40⟩
private def X31 : PLift (boxOK 1 6 4 = true) := ⟨bq 10⟩
private def X32 : PLift (boxOK 1 7 2 = true) := ⟨bq 45⟩
private def X33 : PLift (boxOK 1 7 3 = true) := ⟨bq 13⟩
private def X34 : PLift (boxOK 1 8 2 = true) := ⟨bq 16⟩
private def X35 : PLift (boxOK 1 9 2 = true) := ⟨bq 1⟩
private def XB796 := ckp1 2 1 2
private def QS797 := ckp2 2 1 2 31 250
private def QS798 := ckp2 2 1 2 531 250
private def QS799 := ckp2 2 1 2 1031 250
private def QS800 := ckp2 2 1 2 1531 250
private def QS801 := ckp2 2 1 2 2031 250
private def QS802 := ckp2 2 1 2 2531 250
private def QS803 := ckp2 2 1 2 3031 250
private def QS804 := ckp2 2 1 2 3531 15
private def X36 : PLift (boxOK 2 1 2 = true) := ⟨box_of XB796.down (qs_cut 1765 (qs_split 31 250 1515 QS797.down (qs_split 531 250 1265 QS798.down (qs_split 1031 250 1015 QS799.down (qs_split 1531 250 765 QS800.down (qs_split 2031 250 515 QS801.down (qs_split 2531 250 265 QS802.down (qs_split 3031 250 15 QS803.down QS804.down))))))) (by decide +kernel))⟩

private def XB805 := ckp1 2 1 3
private def QS806 := ckp2 2 1 3 31 250
private def QS807 := ckp2 2 1 3 531 250
private def QS808 := ckp2 2 1 3 1031 250
private def QS809 := ckp2 2 1 3 1531 87
private def X37 : PLift (boxOK 2 1 3 = true) := ⟨box_of XB805.down (qs_cut 837 (qs_split 31 250 587 QS806.down (qs_split 531 250 337 QS807.down (qs_split 1031 250 87 QS808.down QS809.down))) (by decide +kernel))⟩

private def XB810 := ckp1 2 1 4
private def QS811 := ckp2 2 1 4 31 250
private def QS812 := ckp2 2 1 4 531 142
private def X38 : PLift (boxOK 2 1 4 = true) := ⟨box_of XB810.down (qs_cut 392 (qs_split 31 250 142 QS811.down QS812.down) (by decide +kernel))⟩

private def X39 : PLift (boxOK 2 1 5 = true) := ⟨bq 179⟩
private def X40 : PLift (boxOK 2 1 6 = true) := ⟨bq 77⟩
private def X41 : PLift (boxOK 2 1 7 = true) := ⟨bq 28⟩
private def X42 : PLift (boxOK 2 1 8 = true) := ⟨bq 5⟩
private def XB813 := ckp1 2 2 2
private def QS814 := ckp2 2 2 2 31 250
private def QS815 := ckp2 2 2 2 531 250
private def QS816 := ckp2 2 2 2 1031 250
private def QS817 := ckp2 2 2 2 1531 172
private def X43 : PLift (boxOK 2 2 2 = true) := ⟨box_of XB813.down (qs_cut 922 (qs_split 31 250 672 QS814.down (qs_split 531 250 422 QS815.down (qs_split 1031 250 172 QS816.down QS817.down))) (by decide +kernel))⟩

private def XB818 := ckp1 2 2 3
private def QS819 := ckp2 2 2 3 31 250
private def QS820 := ckp2 2 2 3 531 183
private def X44 : PLift (boxOK 2 2 3 = true) := ⟨box_of XB818.down (qs_cut 433 (qs_split 31 250 183 QS819.down QS820.down) (by decide +kernel))⟩

private def X45 : PLift (boxOK 2 2 4 = true) := ⟨bq 199⟩
private def X46 : PLift (boxOK 2 2 5 = true) := ⟨bq 87⟩
private def X47 : PLift (boxOK 2 2 6 = true) := ⟨bq 33⟩
private def X48 : PLift (boxOK 2 2 7 = true) := ⟨bq 7⟩
private def XB821 := ckp1 2 3 2
private def QS822 := ckp2 2 3 2 31 250
private def QS823 := ckp2 2 3 2 531 228
private def X49 : PLift (boxOK 2 3 2 = true) := ⟨box_of XB821.down (qs_cut 478 (qs_split 31 250 228 QS822.down QS823.down) (by decide +kernel))⟩

private def X50 : PLift (boxOK 2 3 3 = true) := ⟨bq 220⟩
private def X51 : PLift (boxOK 2 3 4 = true) := ⟨bq 97⟩
private def X52 : PLift (boxOK 2 3 5 = true) := ⟨bq 38⟩
private def X53 : PLift (boxOK 2 3 6 = true) := ⟨bq 10⟩
private def X54 : PLift (boxOK 2 4 2 = true) := ⟨bq 244⟩
private def X55 : PLift (boxOK 2 4 3 = true) := ⟨bq 108⟩
private def X56 : PLift (boxOK 2 4 4 = true) := ⟨bq 43⟩
private def X57 : PLift (boxOK 2 4 5 = true) := ⟨bq 12⟩
private def X58 : PLift (boxOK 2 5 2 = true) := ⟨bq 121⟩
private def X59 : PLift (boxOK 2 5 3 = true) := ⟨bq 49⟩
private def X60 : PLift (boxOK 2 5 4 = true) := ⟨bq 15⟩
private def X61 : PLift (boxOK 2 6 2 = true) := ⟨bq 56⟩
private def X62 : PLift (boxOK 2 6 3 = true) := ⟨bq 18⟩
private def X63 : PLift (boxOK 2 7 2 = true) := ⟨bq 22⟩
private def X64 : PLift (boxOK 2 7 3 = true) := ⟨bq 2⟩
private def X65 : PLift (boxOK 2 8 2 = true) := ⟨bq 4⟩
private def XB824 := ckp1 3 1 2
private def QS825 := ckp2 3 1 2 31 250
private def QS826 := ckp2 3 1 2 531 250
private def QS827 := ckp2 3 1 2 1031 250
private def QS828 := ckp2 3 1 2 1531 250
private def QS829 := ckp2 3 1 2 2031 79
private def X66 : PLift (boxOK 3 1 2 = true) := ⟨box_of XB824.down (qs_cut 1079 (qs_split 31 250 829 QS825.down (qs_split 531 250 579 QS826.down (qs_split 1031 250 329 QS827.down (qs_split 1531 250 79 QS828.down QS829.down)))) (by decide +kernel))⟩

private def XB830 := ckp1 3 1 3
private def QS831 := ckp2 3 1 3 31 250
private def QS832 := ckp2 3 1 3 531 250
private def QS833 := ckp2 3 1 3 1031 8
private def X67 : PLift (boxOK 3 1 3 = true) := ⟨box_of XB830.down (qs_cut 508 (qs_split 31 250 258 QS831.down (qs_split 531 250 8 QS832.down QS833.down)) (by decide +kernel))⟩

private def X68 : PLift (boxOK 3 1 4 = true) := ⟨bq 235⟩
private def X69 : PLift (boxOK 3 1 5 = true) := ⟨bq 104⟩
private def X70 : PLift (boxOK 3 1 6 = true) := ⟨bq 41⟩
private def X71 : PLift (boxOK 3 1 7 = true) := ⟨bq 11⟩
private def XB834 := ckp1 3 2 2
private def T835 := ckp3 1 2 98091 3851 57093480029 35698176000 17515134819
private def S836 := ckp4 1 2 57093480029 35698176000 17515134819 440 2971
private def S837 := ckp4 1 2 57093480029 35698176000 17515134819 1469 33
private lemma O838 : gBB 2 33 57093480029 35698176000 17515134819 = true :=
  gBB_succ (k := 1) (qsg 1469 98531 33 S837.down (qsg 440 98091 2971 S836.down T835.down))

private def C839 := ckp7 3 2 2 2
private def C840 := ckp7 3 2 2 3
private def C841 := ckp7 3 2 2 4
private def C842 := ckp7 3 2 2 5
private def C843 := ckp7 3 2 2 6
private lemma QH844 : qsR 3 2 2 31 1 = true := by
  have hE : ∀ e ∈ range' 1 6, caseOK 3 2 2 31 e = true := by
    intro e he
    rw [mem_range'_1] at he
    obtain ⟨h1, h2⟩ := he
    interval_cases e
    exacts [(caseOK_of (q := 31) (e := 1) (by norm_num [PF]) O838), C839.down, C840.down, C841.down, C842.down, C843.down]
  show (smallDiv 31 || (range' 1 6).all (fun e => caseOK 3 2 2 31 e)) && true = true
  rw [all_eq_true.2 hE]
  simp

private def QS845 := ckp2 3 2 2 33 250
private def QS846 := ckp2 3 2 2 533 250
private def QS847 := ckp2 3 2 2 1033 59
private def X72 : PLift (boxOK 3 2 2 = true) := ⟨box_of XB834.down (qs_cut 560 (qs_split 31 1 559 QH844 (qs_split 33 250 309 QS845.down (qs_split 533 250 59 QS846.down QS847.down))) (by decide +kernel))⟩

private def XB848 := ckp1 3 2 3
private def QS849 := ckp2 3 2 3 31 51
private def QS850 := ckp2 3 2 3 133 209
private def X73 : PLift (boxOK 3 2 3 = true) := ⟨box_of XB848.down (qs_cut 260 (qs_split 31 51 209 QS849.down QS850.down) (by decide +kernel))⟩

private def X74 : PLift (boxOK 3 2 4 = true) := ⟨bq 116⟩
private def X75 : PLift (boxOK 3 2 5 = true) := ⟨bq 47⟩
private def X76 : PLift (boxOK 3 2 6 = true) := ⟨bq 14⟩
private def XB851 := ckp1 3 3 2
private def QS852 := ckp2 3 3 2 31 250
private def QS853 := ckp2 3 3 2 531 37
private def X77 : PLift (boxOK 3 3 2 = true) := ⟨box_of XB851.down (qs_cut 287 (qs_split 31 250 37 QS852.down QS853.down) (by decide +kernel))⟩

private def X78 : PLift (boxOK 3 3 3 = true) := ⟨bq 129⟩
private def X79 : PLift (boxOK 3 3 4 = true) := ⟨bq 53⟩
private def X80 : PLift (boxOK 3 3 5 = true) := ⟨bq 17⟩
private def X81 : PLift (boxOK 3 4 2 = true) := ⟨bq 143⟩
private def X82 : PLift (boxOK 3 4 3 = true) := ⟨bq 60⟩
private def X83 : PLift (boxOK 3 4 4 = true) := ⟨bq 20⟩
private def X84 : PLift (boxOK 3 4 5 = true) := ⟨bq 1⟩
private def X85 : PLift (boxOK 3 5 2 = true) := ⟨bq 68⟩
private def X86 : PLift (boxOK 3 5 3 = true) := ⟨bq 24⟩
private def X87 : PLift (boxOK 3 5 4 = true) := ⟨bq 3⟩
private def X88 : PLift (boxOK 3 6 2 = true) := ⟨bq 28⟩
private def X89 : PLift (boxOK 3 6 3 = true) := ⟨bq 5⟩
private def X90 : PLift (boxOK 3 7 2 = true) := ⟨bq 7⟩
private def XB854 := ckp1 4 1 2
private def QS855 := ckp2 4 1 2 31 250
private def QS856 := ckp2 4 1 2 531 250
private def QS857 := ckp2 4 1 2 1031 157
private def X91 : PLift (boxOK 4 1 2 = true) := ⟨box_of XB854.down (qs_cut 657 (qs_split 31 250 407 QS855.down (qs_split 531 250 157 QS856.down QS857.down)) (by decide +kernel))⟩

private def XB858 := ckp1 4 1 3
private def QS859 := ckp2 4 1 3 31 250
private def QS860 := ckp2 4 1 3 531 56
private def X92 : PLift (boxOK 4 1 3 = true) := ⟨box_of XB858.down (qs_cut 306 (qs_split 31 250 56 QS859.down QS860.down) (by decide +kernel))⟩

private def X93 : PLift (boxOK 4 1 4 = true) := ⟨bq 138⟩
private def X94 : PLift (boxOK 4 1 5 = true) := ⟨bq 57⟩
private def X95 : PLift (boxOK 4 1 6 = true) := ⟨bq 19⟩
private def X96 : PLift (boxOK 4 1 7 = true) := ⟨bq 1⟩
private def XB861 := ckp1 4 2 2
private def QS862 := ckp2 4 2 2 31 40
private def QS863 := ckp2 4 2 2 111 250
private def QS864 := ckp2 4 2 2 611 48
private def X97 : PLift (boxOK 4 2 2 = true) := ⟨box_of XB861.down (qs_cut 338 (qs_split 31 40 298 QS862.down (qs_split 111 250 48 QS863.down QS864.down)) (by decide +kernel))⟩

private def XB865 := ckp1 4 2 3
private def QS866 := ckp2 4 2 3 31 146
private def QS867 := ckp2 4 2 3 323 7
private def X98 : PLift (boxOK 4 2 3 = true) := ⟨box_of XB865.down (qs_cut 153 (qs_split 31 146 7 QS866.down QS867.down) (by decide +kernel))⟩

private def X99 : PLift (boxOK 4 2 4 = true) := ⟨bq 65⟩
private def X100 : PLift (boxOK 4 2 5 = true) := ⟨bq 22⟩
private def X101 : PLift (boxOK 4 2 6 = true) := ⟨bq 2⟩
private def X102 : PLift (boxOK 4 3 2 = true) := ⟨bq 170⟩
private def X103 : PLift (boxOK 4 3 3 = true) := ⟨bq 73⟩
private def X104 : PLift (boxOK 4 3 4 = true) := ⟨bq 26⟩
private def X105 : PLift (boxOK 4 3 5 = true) := ⟨bq 4⟩
private def X106 : PLift (boxOK 4 4 2 = true) := ⟨bq 82⟩
private def X107 : PLift (boxOK 4 4 3 = true) := ⟨bq 31⟩
private def X108 : PLift (boxOK 4 4 4 = true) := ⟨bq 6⟩
private def X109 : PLift (boxOK 4 5 2 = true) := ⟨bq 35⟩
private def X110 : PLift (boxOK 4 5 3 = true) := ⟨bq 8⟩
private def X111 : PLift (boxOK 4 6 2 = true) := ⟨bq 11⟩
private def XB868 := ckp1 5 1 2
private def QS869 := ckp2 5 1 2 31 250
private def QS870 := ckp2 5 1 2 531 147
private def X112 : PLift (boxOK 5 1 2 = true) := ⟨box_of XB868.down (qs_cut 397 (qs_split 31 250 147 QS869.down QS870.down) (by decide +kernel))⟩

private def X113 : PLift (boxOK 5 1 3 = true) := ⟨bq 182⟩
private def X114 : PLift (boxOK 5 1 4 = true) := ⟨bq 78⟩
private def X115 : PLift (boxOK 5 1 5 = true) := ⟨bq 29⟩
private def X116 : PLift (boxOK 5 1 6 = true) := ⟨bq 5⟩
private def X117 : PLift (boxOK 5 2 2 = true) := ⟨bq 201⟩
private def X118 : PLift (boxOK 5 2 3 = true) := ⟨bq 88⟩
private def X119 : PLift (boxOK 5 2 4 = true) := ⟨bq 34⟩
private def X120 : PLift (boxOK 5 2 5 = true) := ⟨bq 7⟩
private def X121 : PLift (boxOK 5 3 2 = true) := ⟨bq 98⟩
private def X122 : PLift (boxOK 5 3 3 = true) := ⟨bq 38⟩
private def X123 : PLift (boxOK 5 3 4 = true) := ⟨bq 10⟩
private def X124 : PLift (boxOK 5 4 2 = true) := ⟨bq 44⟩
private def X125 : PLift (boxOK 5 4 3 = true) := ⟨bq 12⟩
private def X126 : PLift (boxOK 5 5 2 = true) := ⟨bq 15⟩
private def X127 : PLift (boxOK 6 1 2 = true) := ⟨bq 238⟩
private def X128 : PLift (boxOK 6 1 3 = true) := ⟨bq 105⟩
private def X129 : PLift (boxOK 6 1 4 = true) := ⟨bq 42⟩
private def X130 : PLift (boxOK 6 1 5 = true) := ⟨bq 11⟩
private def X131 : PLift (boxOK 6 2 2 = true) := ⟨bq 118⟩
private def X132 : PLift (boxOK 6 2 3 = true) := ⟨bq 48⟩
private def X133 : PLift (boxOK 6 2 4 = true) := ⟨bq 14⟩
private def X134 : PLift (boxOK 6 3 2 = true) := ⟨bq 54⟩
private def X135 : PLift (boxOK 6 3 3 = true) := ⟨bq 17⟩
private def X136 : PLift (boxOK 6 4 2 = true) := ⟨bq 21⟩
private def X137 : PLift (boxOK 6 4 3 = true) := ⟨bq 1⟩
private def X138 : PLift (boxOK 6 5 2 = true) := ⟨bq 3⟩
private def X139 : PLift (boxOK 7 1 2 = true) := ⟨bq 140⟩
private def X140 : PLift (boxOK 7 1 3 = true) := ⟨bq 58⟩
private def X141 : PLift (boxOK 7 1 4 = true) := ⟨bq 19⟩
private def X142 : PLift (boxOK 7 1 5 = true) := ⟨bq 1⟩
private def X143 : PLift (boxOK 7 2 2 = true) := ⟨bq 66⟩
private def X144 : PLift (boxOK 7 2 3 = true) := ⟨bq 23⟩
private def X145 : PLift (boxOK 7 2 4 = true) := ⟨bq 2⟩
private def X146 : PLift (boxOK 7 3 2 = true) := ⟨bq 27⟩
private def X147 : PLift (boxOK 7 3 3 = true) := ⟨bq 4⟩
private def X148 : PLift (boxOK 7 4 2 = true) := ⟨bq 6⟩
private def X149 : PLift (boxOK 8 1 2 = true) := ⟨bq 80⟩
private def X150 : PLift (boxOK 8 1 3 = true) := ⟨bq 30⟩
private def X151 : PLift (boxOK 8 1 4 = true) := ⟨bq 6⟩
private def X152 : PLift (boxOK 8 2 2 = true) := ⟨bq 34⟩
private def X153 : PLift (boxOK 8 2 3 = true) := ⟨bq 8⟩
private def X154 : PLift (boxOK 8 3 2 = true) := ⟨bq 10⟩
private def X155 : PLift (boxOK 9 1 2 = true) := ⟨bq 43⟩
private def X156 : PLift (boxOK 9 1 3 = true) := ⟨bq 12⟩
private def X157 : PLift (boxOK 9 2 2 = true) := ⟨bq 15⟩
private def X158 : PLift (boxOK 10 1 2 = true) := ⟨bq 20⟩
private def X159 : PLift (boxOK 10 1 3 = true) := ⟨bq 1⟩
private def X160 : PLift (boxOK 10 2 2 = true) := ⟨bq 3⟩
private def X161 : PLift (boxOK 11 1 2 = true) := ⟨bq 6⟩

private def boxL : List ℕ → Bool
  | [b1, b2, b3] => boxOK b1 b2 b3
  | _ => false

private def liveP : List ℕ → Bool
  | [b1, b2, b3] => decide (PF b1 b2 b3 * 1324785 < 10 ^ 21) && !decide (2 * PF b1 b2 b3 ≤ SF b1 b2 b3)
  | _ => false

private lemma cov_mem {l : List ℕ} {A G : List (List ℕ)} (hc : A.filter liveP = G) (hm : l ∈ A) (hl : liveP l = true) : l ∈ G :=
  hc ▸ List.mem_filter.2 ⟨hm, hl⟩

private def liveL0 : List (List ℕ) :=
  [[1, 1, 2], [1, 1, 3], [1, 1, 4], [1, 1, 5], [1, 1, 6], [1, 1, 7], [1, 1, 8], [1, 2, 2], [1, 2, 3], [1, 2, 4], [1, 2, 5], [1, 2, 6], [1, 2, 7], [1, 2, 8], [1, 3, 2], [1, 3, 3], [1, 3, 4], [1, 3, 5], [1, 3, 6], [1, 3, 7], [1, 4, 2], [1, 4, 3], [1, 4, 4], [1, 4, 5], [1, 4, 6], [1, 5, 2], [1, 5, 3], [1, 5, 4], [1, 5, 5], [1, 6, 2], [1, 6, 3], [1, 6, 4], [1, 7, 2], [1, 7, 3], [1, 8, 2], [1, 9, 2]]

private lemma LC0 : ∀ l ∈ liveL0, boxL l = true :=
  List.forall_mem_cons.2 ⟨X0.down, List.forall_mem_cons.2 ⟨X1.down, List.forall_mem_cons.2 ⟨X2.down, List.forall_mem_cons.2 ⟨X3.down, List.forall_mem_cons.2 ⟨X4.down, List.forall_mem_cons.2 ⟨X5.down, List.forall_mem_cons.2 ⟨X6.down, List.forall_mem_cons.2 ⟨X7.down, List.forall_mem_cons.2 ⟨X8.down, List.forall_mem_cons.2 ⟨X9.down, List.forall_mem_cons.2 ⟨X10.down, List.forall_mem_cons.2 ⟨X11.down, List.forall_mem_cons.2 ⟨X12.down, List.forall_mem_cons.2 ⟨X13.down, List.forall_mem_cons.2 ⟨X14.down, List.forall_mem_cons.2 ⟨X15.down, List.forall_mem_cons.2 ⟨X16.down, List.forall_mem_cons.2 ⟨X17.down, List.forall_mem_cons.2 ⟨X18.down, List.forall_mem_cons.2 ⟨X19.down, List.forall_mem_cons.2 ⟨X20.down, List.forall_mem_cons.2 ⟨X21.down, List.forall_mem_cons.2 ⟨X22.down, List.forall_mem_cons.2 ⟨X23.down, List.forall_mem_cons.2 ⟨X24.down, List.forall_mem_cons.2 ⟨X25.down, List.forall_mem_cons.2 ⟨X26.down, List.forall_mem_cons.2 ⟨X27.down, List.forall_mem_cons.2 ⟨X28.down, List.forall_mem_cons.2 ⟨X29.down, List.forall_mem_cons.2 ⟨X30.down, List.forall_mem_cons.2 ⟨X31.down, List.forall_mem_cons.2 ⟨X32.down, List.forall_mem_cons.2 ⟨X33.down, List.forall_mem_cons.2 ⟨X34.down, List.forall_mem_cons.2 ⟨X35.down, fun _ h => nomatch h⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

private def allB1 : List (List ℕ) :=
  (range' 1 9).flatMap (fun b2 => (range' 2 7).map (fun b3 => [1, b2, b3]))

private def cover1 : PLift ((allB1).filter liveP = liveL0) := ⟨by decide +kernel⟩

private lemma boxv1 {b2 b3 : ℕ} (hb2 : 1 ≤ b2) (hb3 : 2 ≤ b3) (hna : SF 1 b2 b3 < 2 * PF 1 b2 b3) (hs : PF 1 b2 b3 * 1324785 < 10 ^ 21) : boxOK 1 b2 b3 = true := by
  have u2 : b2 ≤ 9 := by
    by_contra hc
    have k1 : PF 1 10 2 ≤ PF 1 b2 b3 := by unfold PF; gcongr; all_goals omega
    have k2 : 10 ^ 21 ≤ PF 1 10 2 * 1324785 := by norm_num [PF]
    have k3 := Nat.mul_le_mul_right 1324785 k1
    omega
  have u3 : b3 ≤ 8 := by
    by_contra hc
    have k1 : PF 1 1 9 ≤ PF 1 b2 b3 := by unfold PF; gcongr; all_goals omega
    have k2 : 10 ^ 21 ≤ PF 1 1 9 * 1324785 := by norm_num [PF]
    have k3 := Nat.mul_le_mul_right 1324785 k1
    omega
  have hm : [1, b2, b3] ∈ allB1 := mem_flatMap.2 ⟨b2, mem_range'_1.2 ⟨hb2, by omega⟩, List.mem_map.2 ⟨b3, mem_range'_1.2 ⟨hb3, by omega⟩, rfl⟩⟩
  have hlv : [1, b2, b3] ∈ liveL0 := by
    rw [← cover1.down]
    refine List.mem_filter.2 ⟨hm, ?_⟩
    simp only [liveP, decide_eq_true hs, decide_eq_false (Nat.not_le.2 hna), Bool.not_false, Bool.and_self]
  exact LC0 [1, b2, b3] hlv

private def liveL1 : List (List ℕ) :=
  [[2, 1, 2], [2, 1, 3], [2, 1, 4], [2, 1, 5], [2, 1, 6], [2, 1, 7], [2, 1, 8], [2, 2, 2], [2, 2, 3], [2, 2, 4], [2, 2, 5], [2, 2, 6], [2, 2, 7], [2, 3, 2], [2, 3, 3], [2, 3, 4], [2, 3, 5], [2, 3, 6], [2, 4, 2], [2, 4, 3], [2, 4, 4], [2, 4, 5], [2, 5, 2], [2, 5, 3], [2, 5, 4], [2, 6, 2], [2, 6, 3], [2, 7, 2], [2, 7, 3], [2, 8, 2]]

private lemma LC1 : ∀ l ∈ liveL1, boxL l = true :=
  List.forall_mem_cons.2 ⟨X36.down, List.forall_mem_cons.2 ⟨X37.down, List.forall_mem_cons.2 ⟨X38.down, List.forall_mem_cons.2 ⟨X39.down, List.forall_mem_cons.2 ⟨X40.down, List.forall_mem_cons.2 ⟨X41.down, List.forall_mem_cons.2 ⟨X42.down, List.forall_mem_cons.2 ⟨X43.down, List.forall_mem_cons.2 ⟨X44.down, List.forall_mem_cons.2 ⟨X45.down, List.forall_mem_cons.2 ⟨X46.down, List.forall_mem_cons.2 ⟨X47.down, List.forall_mem_cons.2 ⟨X48.down, List.forall_mem_cons.2 ⟨X49.down, List.forall_mem_cons.2 ⟨X50.down, List.forall_mem_cons.2 ⟨X51.down, List.forall_mem_cons.2 ⟨X52.down, List.forall_mem_cons.2 ⟨X53.down, List.forall_mem_cons.2 ⟨X54.down, List.forall_mem_cons.2 ⟨X55.down, List.forall_mem_cons.2 ⟨X56.down, List.forall_mem_cons.2 ⟨X57.down, List.forall_mem_cons.2 ⟨X58.down, List.forall_mem_cons.2 ⟨X59.down, List.forall_mem_cons.2 ⟨X60.down, List.forall_mem_cons.2 ⟨X61.down, List.forall_mem_cons.2 ⟨X62.down, List.forall_mem_cons.2 ⟨X63.down, List.forall_mem_cons.2 ⟨X64.down, List.forall_mem_cons.2 ⟨X65.down, fun _ h => nomatch h⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

private def allB2 : List (List ℕ) :=
  (range' 1 8).flatMap (fun b2 => (range' 2 7).map (fun b3 => [2, b2, b3]))

private def cover2 : PLift ((allB2).filter liveP = liveL1) := ⟨by decide +kernel⟩

private lemma boxv2 {b2 b3 : ℕ} (hb2 : 1 ≤ b2) (hb3 : 2 ≤ b3) (hna : SF 2 b2 b3 < 2 * PF 2 b2 b3) (hs : PF 2 b2 b3 * 1324785 < 10 ^ 21) : boxOK 2 b2 b3 = true := by
  have u2 : b2 ≤ 8 := by
    by_contra hc
    have k1 : PF 2 9 2 ≤ PF 2 b2 b3 := by unfold PF; gcongr; all_goals omega
    have k2 : 10 ^ 21 ≤ PF 2 9 2 * 1324785 := by norm_num [PF]
    have k3 := Nat.mul_le_mul_right 1324785 k1
    omega
  have u3 : b3 ≤ 8 := by
    by_contra hc
    have k1 : PF 2 1 9 ≤ PF 2 b2 b3 := by unfold PF; gcongr; all_goals omega
    have k2 : 10 ^ 21 ≤ PF 2 1 9 * 1324785 := by norm_num [PF]
    have k3 := Nat.mul_le_mul_right 1324785 k1
    omega
  have hm : [2, b2, b3] ∈ allB2 := mem_flatMap.2 ⟨b2, mem_range'_1.2 ⟨hb2, by omega⟩, List.mem_map.2 ⟨b3, mem_range'_1.2 ⟨hb3, by omega⟩, rfl⟩⟩
  have hlv : [2, b2, b3] ∈ liveL1 := by
    rw [← cover2.down]
    refine List.mem_filter.2 ⟨hm, ?_⟩
    simp only [liveP, decide_eq_true hs, decide_eq_false (Nat.not_le.2 hna), Bool.not_false, Bool.and_self]
  exact LC1 [2, b2, b3] hlv

private def liveL2 : List (List ℕ) :=
  [[3, 1, 2], [3, 1, 3], [3, 1, 4], [3, 1, 5], [3, 1, 6], [3, 1, 7], [3, 2, 2], [3, 2, 3], [3, 2, 4], [3, 2, 5], [3, 2, 6], [3, 3, 2], [3, 3, 3], [3, 3, 4], [3, 3, 5], [3, 4, 2], [3, 4, 3], [3, 4, 4], [3, 4, 5], [3, 5, 2], [3, 5, 3], [3, 5, 4], [3, 6, 2], [3, 6, 3], [3, 7, 2]]

private lemma LC2 : ∀ l ∈ liveL2, boxL l = true :=
  List.forall_mem_cons.2 ⟨X66.down, List.forall_mem_cons.2 ⟨X67.down, List.forall_mem_cons.2 ⟨X68.down, List.forall_mem_cons.2 ⟨X69.down, List.forall_mem_cons.2 ⟨X70.down, List.forall_mem_cons.2 ⟨X71.down, List.forall_mem_cons.2 ⟨X72.down, List.forall_mem_cons.2 ⟨X73.down, List.forall_mem_cons.2 ⟨X74.down, List.forall_mem_cons.2 ⟨X75.down, List.forall_mem_cons.2 ⟨X76.down, List.forall_mem_cons.2 ⟨X77.down, List.forall_mem_cons.2 ⟨X78.down, List.forall_mem_cons.2 ⟨X79.down, List.forall_mem_cons.2 ⟨X80.down, List.forall_mem_cons.2 ⟨X81.down, List.forall_mem_cons.2 ⟨X82.down, List.forall_mem_cons.2 ⟨X83.down, List.forall_mem_cons.2 ⟨X84.down, List.forall_mem_cons.2 ⟨X85.down, List.forall_mem_cons.2 ⟨X86.down, List.forall_mem_cons.2 ⟨X87.down, List.forall_mem_cons.2 ⟨X88.down, List.forall_mem_cons.2 ⟨X89.down, List.forall_mem_cons.2 ⟨X90.down, fun _ h => nomatch h⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

private def allB3 : List (List ℕ) :=
  (range' 1 7).flatMap (fun b2 => (range' 2 6).map (fun b3 => [3, b2, b3]))

private def cover3 : PLift ((allB3).filter liveP = liveL2) := ⟨by decide +kernel⟩

private lemma boxv3 {b2 b3 : ℕ} (hb2 : 1 ≤ b2) (hb3 : 2 ≤ b3) (hna : SF 3 b2 b3 < 2 * PF 3 b2 b3) (hs : PF 3 b2 b3 * 1324785 < 10 ^ 21) : boxOK 3 b2 b3 = true := by
  have u2 : b2 ≤ 7 := by
    by_contra hc
    have k1 : PF 3 8 2 ≤ PF 3 b2 b3 := by unfold PF; gcongr; all_goals omega
    have k2 : 10 ^ 21 ≤ PF 3 8 2 * 1324785 := by norm_num [PF]
    have k3 := Nat.mul_le_mul_right 1324785 k1
    omega
  have u3 : b3 ≤ 7 := by
    by_contra hc
    have k1 : PF 3 1 8 ≤ PF 3 b2 b3 := by unfold PF; gcongr; all_goals omega
    have k2 : 10 ^ 21 ≤ PF 3 1 8 * 1324785 := by norm_num [PF]
    have k3 := Nat.mul_le_mul_right 1324785 k1
    omega
  have hm : [3, b2, b3] ∈ allB3 := mem_flatMap.2 ⟨b2, mem_range'_1.2 ⟨hb2, by omega⟩, List.mem_map.2 ⟨b3, mem_range'_1.2 ⟨hb3, by omega⟩, rfl⟩⟩
  have hlv : [3, b2, b3] ∈ liveL2 := by
    rw [← cover3.down]
    refine List.mem_filter.2 ⟨hm, ?_⟩
    simp only [liveP, decide_eq_true hs, decide_eq_false (Nat.not_le.2 hna), Bool.not_false, Bool.and_self]
  exact LC2 [3, b2, b3] hlv

private def liveL3 : List (List ℕ) :=
  [[4, 1, 2], [4, 1, 3], [4, 1, 4], [4, 1, 5], [4, 1, 6], [4, 1, 7], [4, 2, 2], [4, 2, 3], [4, 2, 4], [4, 2, 5], [4, 2, 6], [4, 3, 2], [4, 3, 3], [4, 3, 4], [4, 3, 5], [4, 4, 2], [4, 4, 3], [4, 4, 4], [4, 5, 2], [4, 5, 3], [4, 6, 2]]

private lemma LC3 : ∀ l ∈ liveL3, boxL l = true :=
  List.forall_mem_cons.2 ⟨X91.down, List.forall_mem_cons.2 ⟨X92.down, List.forall_mem_cons.2 ⟨X93.down, List.forall_mem_cons.2 ⟨X94.down, List.forall_mem_cons.2 ⟨X95.down, List.forall_mem_cons.2 ⟨X96.down, List.forall_mem_cons.2 ⟨X97.down, List.forall_mem_cons.2 ⟨X98.down, List.forall_mem_cons.2 ⟨X99.down, List.forall_mem_cons.2 ⟨X100.down, List.forall_mem_cons.2 ⟨X101.down, List.forall_mem_cons.2 ⟨X102.down, List.forall_mem_cons.2 ⟨X103.down, List.forall_mem_cons.2 ⟨X104.down, List.forall_mem_cons.2 ⟨X105.down, List.forall_mem_cons.2 ⟨X106.down, List.forall_mem_cons.2 ⟨X107.down, List.forall_mem_cons.2 ⟨X108.down, List.forall_mem_cons.2 ⟨X109.down, List.forall_mem_cons.2 ⟨X110.down, List.forall_mem_cons.2 ⟨X111.down, fun _ h => nomatch h⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

private def allB4 : List (List ℕ) :=
  (range' 1 6).flatMap (fun b2 => (range' 2 6).map (fun b3 => [4, b2, b3]))

private def cover4 : PLift ((allB4).filter liveP = liveL3) := ⟨by decide +kernel⟩

private lemma boxv4 {b2 b3 : ℕ} (hb2 : 1 ≤ b2) (hb3 : 2 ≤ b3) (hna : SF 4 b2 b3 < 2 * PF 4 b2 b3) (hs : PF 4 b2 b3 * 1324785 < 10 ^ 21) : boxOK 4 b2 b3 = true := by
  have u2 : b2 ≤ 6 := by
    by_contra hc
    have k1 : PF 4 7 2 ≤ PF 4 b2 b3 := by unfold PF; gcongr; all_goals omega
    have k2 : 10 ^ 21 ≤ PF 4 7 2 * 1324785 := by norm_num [PF]
    have k3 := Nat.mul_le_mul_right 1324785 k1
    omega
  have u3 : b3 ≤ 7 := by
    by_contra hc
    have k1 : PF 4 1 8 ≤ PF 4 b2 b3 := by unfold PF; gcongr; all_goals omega
    have k2 : 10 ^ 21 ≤ PF 4 1 8 * 1324785 := by norm_num [PF]
    have k3 := Nat.mul_le_mul_right 1324785 k1
    omega
  have hm : [4, b2, b3] ∈ allB4 := mem_flatMap.2 ⟨b2, mem_range'_1.2 ⟨hb2, by omega⟩, List.mem_map.2 ⟨b3, mem_range'_1.2 ⟨hb3, by omega⟩, rfl⟩⟩
  have hlv : [4, b2, b3] ∈ liveL3 := by
    rw [← cover4.down]
    refine List.mem_filter.2 ⟨hm, ?_⟩
    simp only [liveP, decide_eq_true hs, decide_eq_false (Nat.not_le.2 hna), Bool.not_false, Bool.and_self]
  exact LC3 [4, b2, b3] hlv

private def liveL4 : List (List ℕ) :=
  [[5, 1, 2], [5, 1, 3], [5, 1, 4], [5, 1, 5], [5, 1, 6], [5, 2, 2], [5, 2, 3], [5, 2, 4], [5, 2, 5], [5, 3, 2], [5, 3, 3], [5, 3, 4], [5, 4, 2], [5, 4, 3], [5, 5, 2]]

private lemma LC4 : ∀ l ∈ liveL4, boxL l = true :=
  List.forall_mem_cons.2 ⟨X112.down, List.forall_mem_cons.2 ⟨X113.down, List.forall_mem_cons.2 ⟨X114.down, List.forall_mem_cons.2 ⟨X115.down, List.forall_mem_cons.2 ⟨X116.down, List.forall_mem_cons.2 ⟨X117.down, List.forall_mem_cons.2 ⟨X118.down, List.forall_mem_cons.2 ⟨X119.down, List.forall_mem_cons.2 ⟨X120.down, List.forall_mem_cons.2 ⟨X121.down, List.forall_mem_cons.2 ⟨X122.down, List.forall_mem_cons.2 ⟨X123.down, List.forall_mem_cons.2 ⟨X124.down, List.forall_mem_cons.2 ⟨X125.down, List.forall_mem_cons.2 ⟨X126.down, fun _ h => nomatch h⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

private def allB5 : List (List ℕ) :=
  (range' 1 5).flatMap (fun b2 => (range' 2 5).map (fun b3 => [5, b2, b3]))

private def cover5 : PLift ((allB5).filter liveP = liveL4) := ⟨by decide +kernel⟩

private lemma boxv5 {b2 b3 : ℕ} (hb2 : 1 ≤ b2) (hb3 : 2 ≤ b3) (hna : SF 5 b2 b3 < 2 * PF 5 b2 b3) (hs : PF 5 b2 b3 * 1324785 < 10 ^ 21) : boxOK 5 b2 b3 = true := by
  have u2 : b2 ≤ 5 := by
    by_contra hc
    have k1 : PF 5 6 2 ≤ PF 5 b2 b3 := by unfold PF; gcongr; all_goals omega
    have k2 : 10 ^ 21 ≤ PF 5 6 2 * 1324785 := by norm_num [PF]
    have k3 := Nat.mul_le_mul_right 1324785 k1
    omega
  have u3 : b3 ≤ 6 := by
    by_contra hc
    have k1 : PF 5 1 7 ≤ PF 5 b2 b3 := by unfold PF; gcongr; all_goals omega
    have k2 : 10 ^ 21 ≤ PF 5 1 7 * 1324785 := by norm_num [PF]
    have k3 := Nat.mul_le_mul_right 1324785 k1
    omega
  have hm : [5, b2, b3] ∈ allB5 := mem_flatMap.2 ⟨b2, mem_range'_1.2 ⟨hb2, by omega⟩, List.mem_map.2 ⟨b3, mem_range'_1.2 ⟨hb3, by omega⟩, rfl⟩⟩
  have hlv : [5, b2, b3] ∈ liveL4 := by
    rw [← cover5.down]
    refine List.mem_filter.2 ⟨hm, ?_⟩
    simp only [liveP, decide_eq_true hs, decide_eq_false (Nat.not_le.2 hna), Bool.not_false, Bool.and_self]
  exact LC4 [5, b2, b3] hlv

private def liveL5 : List (List ℕ) :=
  [[6, 1, 2], [6, 1, 3], [6, 1, 4], [6, 1, 5], [6, 2, 2], [6, 2, 3], [6, 2, 4], [6, 3, 2], [6, 3, 3], [6, 4, 2], [6, 4, 3], [6, 5, 2]]

private lemma LC5 : ∀ l ∈ liveL5, boxL l = true :=
  List.forall_mem_cons.2 ⟨X127.down, List.forall_mem_cons.2 ⟨X128.down, List.forall_mem_cons.2 ⟨X129.down, List.forall_mem_cons.2 ⟨X130.down, List.forall_mem_cons.2 ⟨X131.down, List.forall_mem_cons.2 ⟨X132.down, List.forall_mem_cons.2 ⟨X133.down, List.forall_mem_cons.2 ⟨X134.down, List.forall_mem_cons.2 ⟨X135.down, List.forall_mem_cons.2 ⟨X136.down, List.forall_mem_cons.2 ⟨X137.down, List.forall_mem_cons.2 ⟨X138.down, fun _ h => nomatch h⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

private def allB6 : List (List ℕ) :=
  (range' 1 5).flatMap (fun b2 => (range' 2 4).map (fun b3 => [6, b2, b3]))

private def cover6 : PLift ((allB6).filter liveP = liveL5) := ⟨by decide +kernel⟩

private lemma boxv6 {b2 b3 : ℕ} (hb2 : 1 ≤ b2) (hb3 : 2 ≤ b3) (hna : SF 6 b2 b3 < 2 * PF 6 b2 b3) (hs : PF 6 b2 b3 * 1324785 < 10 ^ 21) : boxOK 6 b2 b3 = true := by
  have u2 : b2 ≤ 5 := by
    by_contra hc
    have k1 : PF 6 6 2 ≤ PF 6 b2 b3 := by unfold PF; gcongr; all_goals omega
    have k2 : 10 ^ 21 ≤ PF 6 6 2 * 1324785 := by norm_num [PF]
    have k3 := Nat.mul_le_mul_right 1324785 k1
    omega
  have u3 : b3 ≤ 5 := by
    by_contra hc
    have k1 : PF 6 1 6 ≤ PF 6 b2 b3 := by unfold PF; gcongr; all_goals omega
    have k2 : 10 ^ 21 ≤ PF 6 1 6 * 1324785 := by norm_num [PF]
    have k3 := Nat.mul_le_mul_right 1324785 k1
    omega
  have hm : [6, b2, b3] ∈ allB6 := mem_flatMap.2 ⟨b2, mem_range'_1.2 ⟨hb2, by omega⟩, List.mem_map.2 ⟨b3, mem_range'_1.2 ⟨hb3, by omega⟩, rfl⟩⟩
  have hlv : [6, b2, b3] ∈ liveL5 := by
    rw [← cover6.down]
    refine List.mem_filter.2 ⟨hm, ?_⟩
    simp only [liveP, decide_eq_true hs, decide_eq_false (Nat.not_le.2 hna), Bool.not_false, Bool.and_self]
  exact LC5 [6, b2, b3] hlv

private def liveL6 : List (List ℕ) :=
  [[7, 1, 2], [7, 1, 3], [7, 1, 4], [7, 1, 5], [7, 2, 2], [7, 2, 3], [7, 2, 4], [7, 3, 2], [7, 3, 3], [7, 4, 2]]

private lemma LC6 : ∀ l ∈ liveL6, boxL l = true :=
  List.forall_mem_cons.2 ⟨X139.down, List.forall_mem_cons.2 ⟨X140.down, List.forall_mem_cons.2 ⟨X141.down, List.forall_mem_cons.2 ⟨X142.down, List.forall_mem_cons.2 ⟨X143.down, List.forall_mem_cons.2 ⟨X144.down, List.forall_mem_cons.2 ⟨X145.down, List.forall_mem_cons.2 ⟨X146.down, List.forall_mem_cons.2 ⟨X147.down, List.forall_mem_cons.2 ⟨X148.down, fun _ h => nomatch h⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

private def allB7 : List (List ℕ) :=
  (range' 1 4).flatMap (fun b2 => (range' 2 4).map (fun b3 => [7, b2, b3]))

private def cover7 : PLift ((allB7).filter liveP = liveL6) := ⟨by decide +kernel⟩

private lemma boxv7 {b2 b3 : ℕ} (hb2 : 1 ≤ b2) (hb3 : 2 ≤ b3) (hna : SF 7 b2 b3 < 2 * PF 7 b2 b3) (hs : PF 7 b2 b3 * 1324785 < 10 ^ 21) : boxOK 7 b2 b3 = true := by
  have u2 : b2 ≤ 4 := by
    by_contra hc
    have k1 : PF 7 5 2 ≤ PF 7 b2 b3 := by unfold PF; gcongr; all_goals omega
    have k2 : 10 ^ 21 ≤ PF 7 5 2 * 1324785 := by norm_num [PF]
    have k3 := Nat.mul_le_mul_right 1324785 k1
    omega
  have u3 : b3 ≤ 5 := by
    by_contra hc
    have k1 : PF 7 1 6 ≤ PF 7 b2 b3 := by unfold PF; gcongr; all_goals omega
    have k2 : 10 ^ 21 ≤ PF 7 1 6 * 1324785 := by norm_num [PF]
    have k3 := Nat.mul_le_mul_right 1324785 k1
    omega
  have hm : [7, b2, b3] ∈ allB7 := mem_flatMap.2 ⟨b2, mem_range'_1.2 ⟨hb2, by omega⟩, List.mem_map.2 ⟨b3, mem_range'_1.2 ⟨hb3, by omega⟩, rfl⟩⟩
  have hlv : [7, b2, b3] ∈ liveL6 := by
    rw [← cover7.down]
    refine List.mem_filter.2 ⟨hm, ?_⟩
    simp only [liveP, decide_eq_true hs, decide_eq_false (Nat.not_le.2 hna), Bool.not_false, Bool.and_self]
  exact LC6 [7, b2, b3] hlv

private def liveL7 : List (List ℕ) :=
  [[8, 1, 2], [8, 1, 3], [8, 1, 4], [8, 2, 2], [8, 2, 3], [8, 3, 2]]

private lemma LC7 : ∀ l ∈ liveL7, boxL l = true :=
  List.forall_mem_cons.2 ⟨X149.down, List.forall_mem_cons.2 ⟨X150.down, List.forall_mem_cons.2 ⟨X151.down, List.forall_mem_cons.2 ⟨X152.down, List.forall_mem_cons.2 ⟨X153.down, List.forall_mem_cons.2 ⟨X154.down, fun _ h => nomatch h⟩⟩⟩⟩⟩⟩

private def allB8 : List (List ℕ) :=
  (range' 1 3).flatMap (fun b2 => (range' 2 3).map (fun b3 => [8, b2, b3]))

private def cover8 : PLift ((allB8).filter liveP = liveL7) := ⟨by decide +kernel⟩

private lemma boxv8 {b2 b3 : ℕ} (hb2 : 1 ≤ b2) (hb3 : 2 ≤ b3) (hna : SF 8 b2 b3 < 2 * PF 8 b2 b3) (hs : PF 8 b2 b3 * 1324785 < 10 ^ 21) : boxOK 8 b2 b3 = true := by
  have u2 : b2 ≤ 3 := by
    by_contra hc
    have k1 : PF 8 4 2 ≤ PF 8 b2 b3 := by unfold PF; gcongr; all_goals omega
    have k2 : 10 ^ 21 ≤ PF 8 4 2 * 1324785 := by norm_num [PF]
    have k3 := Nat.mul_le_mul_right 1324785 k1
    omega
  have u3 : b3 ≤ 4 := by
    by_contra hc
    have k1 : PF 8 1 5 ≤ PF 8 b2 b3 := by unfold PF; gcongr; all_goals omega
    have k2 : 10 ^ 21 ≤ PF 8 1 5 * 1324785 := by norm_num [PF]
    have k3 := Nat.mul_le_mul_right 1324785 k1
    omega
  have hm : [8, b2, b3] ∈ allB8 := mem_flatMap.2 ⟨b2, mem_range'_1.2 ⟨hb2, by omega⟩, List.mem_map.2 ⟨b3, mem_range'_1.2 ⟨hb3, by omega⟩, rfl⟩⟩
  have hlv : [8, b2, b3] ∈ liveL7 := by
    rw [← cover8.down]
    refine List.mem_filter.2 ⟨hm, ?_⟩
    simp only [liveP, decide_eq_true hs, decide_eq_false (Nat.not_le.2 hna), Bool.not_false, Bool.and_self]
  exact LC7 [8, b2, b3] hlv

private def liveL8 : List (List ℕ) :=
  [[9, 1, 2], [9, 1, 3], [9, 2, 2]]

private lemma LC8 : ∀ l ∈ liveL8, boxL l = true :=
  List.forall_mem_cons.2 ⟨X155.down, List.forall_mem_cons.2 ⟨X156.down, List.forall_mem_cons.2 ⟨X157.down, fun _ h => nomatch h⟩⟩⟩

private def allB9 : List (List ℕ) :=
  (range' 1 2).flatMap (fun b2 => (range' 2 2).map (fun b3 => [9, b2, b3]))

private def cover9 : PLift ((allB9).filter liveP = liveL8) := ⟨by decide +kernel⟩

private lemma boxv9 {b2 b3 : ℕ} (hb2 : 1 ≤ b2) (hb3 : 2 ≤ b3) (hna : SF 9 b2 b3 < 2 * PF 9 b2 b3) (hs : PF 9 b2 b3 * 1324785 < 10 ^ 21) : boxOK 9 b2 b3 = true := by
  have u2 : b2 ≤ 2 := by
    by_contra hc
    have k1 : PF 9 3 2 ≤ PF 9 b2 b3 := by unfold PF; gcongr; all_goals omega
    have k2 : 10 ^ 21 ≤ PF 9 3 2 * 1324785 := by norm_num [PF]
    have k3 := Nat.mul_le_mul_right 1324785 k1
    omega
  have u3 : b3 ≤ 3 := by
    by_contra hc
    have k1 : PF 9 1 4 ≤ PF 9 b2 b3 := by unfold PF; gcongr; all_goals omega
    have k2 : 10 ^ 21 ≤ PF 9 1 4 * 1324785 := by norm_num [PF]
    have k3 := Nat.mul_le_mul_right 1324785 k1
    omega
  have hm : [9, b2, b3] ∈ allB9 := mem_flatMap.2 ⟨b2, mem_range'_1.2 ⟨hb2, by omega⟩, List.mem_map.2 ⟨b3, mem_range'_1.2 ⟨hb3, by omega⟩, rfl⟩⟩
  have hlv : [9, b2, b3] ∈ liveL8 := by
    rw [← cover9.down]
    refine List.mem_filter.2 ⟨hm, ?_⟩
    simp only [liveP, decide_eq_true hs, decide_eq_false (Nat.not_le.2 hna), Bool.not_false, Bool.and_self]
  exact LC8 [9, b2, b3] hlv

private def liveL9 : List (List ℕ) :=
  [[10, 1, 2], [10, 1, 3], [10, 2, 2]]

private lemma LC9 : ∀ l ∈ liveL9, boxL l = true :=
  List.forall_mem_cons.2 ⟨X158.down, List.forall_mem_cons.2 ⟨X159.down, List.forall_mem_cons.2 ⟨X160.down, fun _ h => nomatch h⟩⟩⟩

private def allB10 : List (List ℕ) :=
  (range' 1 2).flatMap (fun b2 => (range' 2 2).map (fun b3 => [10, b2, b3]))

private def cover10 : PLift ((allB10).filter liveP = liveL9) := ⟨by decide +kernel⟩

private lemma boxv10 {b2 b3 : ℕ} (hb2 : 1 ≤ b2) (hb3 : 2 ≤ b3) (hna : SF 10 b2 b3 < 2 * PF 10 b2 b3) (hs : PF 10 b2 b3 * 1324785 < 10 ^ 21) : boxOK 10 b2 b3 = true := by
  have u2 : b2 ≤ 2 := by
    by_contra hc
    have k1 : PF 10 3 2 ≤ PF 10 b2 b3 := by unfold PF; gcongr; all_goals omega
    have k2 : 10 ^ 21 ≤ PF 10 3 2 * 1324785 := by norm_num [PF]
    have k3 := Nat.mul_le_mul_right 1324785 k1
    omega
  have u3 : b3 ≤ 3 := by
    by_contra hc
    have k1 : PF 10 1 4 ≤ PF 10 b2 b3 := by unfold PF; gcongr; all_goals omega
    have k2 : 10 ^ 21 ≤ PF 10 1 4 * 1324785 := by norm_num [PF]
    have k3 := Nat.mul_le_mul_right 1324785 k1
    omega
  have hm : [10, b2, b3] ∈ allB10 := mem_flatMap.2 ⟨b2, mem_range'_1.2 ⟨hb2, by omega⟩, List.mem_map.2 ⟨b3, mem_range'_1.2 ⟨hb3, by omega⟩, rfl⟩⟩
  have hlv : [10, b2, b3] ∈ liveL9 := by
    rw [← cover10.down]
    refine List.mem_filter.2 ⟨hm, ?_⟩
    simp only [liveP, decide_eq_true hs, decide_eq_false (Nat.not_le.2 hna), Bool.not_false, Bool.and_self]
  exact LC9 [10, b2, b3] hlv

private def liveL10 : List (List ℕ) :=
  [[11, 1, 2]]

private lemma LC10 : ∀ l ∈ liveL10, boxL l = true :=
  List.forall_mem_cons.2 ⟨X161.down, fun _ h => nomatch h⟩

private def allB11 : List (List ℕ) :=
  (range' 1 1).flatMap (fun b2 => (range' 2 1).map (fun b3 => [11, b2, b3]))

private def cover11 : PLift ((allB11).filter liveP = liveL10) := ⟨by decide +kernel⟩

private lemma boxv11 {b2 b3 : ℕ} (hb2 : 1 ≤ b2) (hb3 : 2 ≤ b3) (hna : SF 11 b2 b3 < 2 * PF 11 b2 b3) (hs : PF 11 b2 b3 * 1324785 < 10 ^ 21) : boxOK 11 b2 b3 = true := by
  have u2 : b2 ≤ 1 := by
    by_contra hc
    have k1 : PF 11 2 2 ≤ PF 11 b2 b3 := by unfold PF; gcongr; all_goals omega
    have k2 : 10 ^ 21 ≤ PF 11 2 2 * 1324785 := by norm_num [PF]
    have k3 := Nat.mul_le_mul_right 1324785 k1
    omega
  have u3 : b3 ≤ 2 := by
    by_contra hc
    have k1 : PF 11 1 3 ≤ PF 11 b2 b3 := by unfold PF; gcongr; all_goals omega
    have k2 : 10 ^ 21 ≤ PF 11 1 3 * 1324785 := by norm_num [PF]
    have k3 := Nat.mul_le_mul_right 1324785 k1
    omega
  have hm : [11, b2, b3] ∈ allB11 := mem_flatMap.2 ⟨b2, mem_range'_1.2 ⟨hb2, by omega⟩, List.mem_map.2 ⟨b3, mem_range'_1.2 ⟨hb3, by omega⟩, rfl⟩⟩
  have hlv : [11, b2, b3] ∈ liveL10 := by
    rw [← cover11.down]
    refine List.mem_filter.2 ⟨hm, ?_⟩
    simp only [liveP, decide_eq_true hs, decide_eq_false (Nat.not_le.2 hna), Bool.not_false, Bool.and_self]
  exact LC10 [11, b2, b3] hlv

private lemma box_all {b1 b2 b3 : ℕ} (hb1 : 1 ≤ b1) (hb2 : 1 ≤ b2) (hb3 : 2 ≤ b3) (hs : PF b1 b2 b3 * 1324785 < 10 ^ 21) : boxOK b1 b2 b3 = true := by
  have u1 : b1 ≤ 11 := by
    by_contra hc
    have k1 : PF 12 1 2 ≤ PF b1 b2 b3 := by unfold PF; gcongr; all_goals omega
    have k2 : 10 ^ 21 ≤ PF 12 1 2 * 1324785 := by norm_num [PF]
    have k3 := Nat.mul_le_mul_right 1324785 k1
    omega
  rcases Nat.lt_or_ge (SF b1 b2 b3) (2 * PF b1 b2 b3) with hna | hab
  · interval_cases b1
    exacts [boxv1 hb2 hb3 hna hs, boxv2 hb2 hb3 hna hs, boxv3 hb2 hb3 hna hs, boxv4 hb2 hb3 hna hs, boxv5 hb2 hb3 hna hs, boxv6 hb2 hb3 hna hs, boxv7 hb2 hb3 hna hs, boxv8 hb2 hb3 hna hs, boxv9 hb2 hb3 hna hs, boxv10 hb2 hb3 hna hs, boxv11 hb2 hb3 hna hs]
  · simp only [boxOK, decide_eq_true hab, Bool.or_true, Bool.true_or]

private lemma qs_dec {b1 b2 b3 q e : ℕ} (h : qsOK b1 b2 b3 = true) (hq : q.Prime) (hlo : 31 ≤ q) (hodd : q % 2 = 1)
    (he : 0 < e) (hs : PF b1 b2 b3 * q ^ e * RQ q < 10 ^ 21) (hP : 886977 ≤ PF b1 b2 b3) : caseOK b1 b2 b3 q e = true := by
  have k0 : q ≤ q ^ e := Nat.le_self_pow he.ne' q
  have hqhi : q ≤ 5791 := by
    by_contra hc
    have k1 : 5792 * RQ 5792 ≤ q * RQ q := Nat.mul_le_mul (by omega) (RQ_mono (by omega))
    have k3 : 886977 * (q * RQ q) ≤ PF b1 b2 b3 * q ^ e * RQ q := by
      calc 886977 * (q * RQ q) = 886977 * q * RQ q := by ring
        _ ≤ PF b1 b2 b3 * q ^ e * RQ q := Nat.mul_le_mul_right _ (Nat.mul_le_mul hP k0)
    have k4 : 10 ^ 21 ≤ 886977 * (5792 * RQ 5792) := by norm_num [RQ]
    have k5 := Nat.mul_le_mul_left 886977 k1
    omega
  have heq : e ≤ 6 := by
    by_contra hc
    have k1 : 31 ^ 7 ≤ q ^ e := (Nat.pow_le_pow_left hlo _).trans (Nat.pow_le_pow_right (by omega) (by omega))
    have k2 : 886977 * 31 ^ 7 * RQ 31 ≤ PF b1 b2 b3 * q ^ e * RQ q :=
      Nat.mul_le_mul (Nat.mul_le_mul hP k1) (RQ_mono hlo)
    have k4 : 10 ^ 21 ≤ 886977 * 31 ^ 7 * RQ 31 := by norm_num [RQ]
    omega
  have hmem : q ∈ range' 31 2881 2 := mem_range'.2 ⟨(q - 31) / 2, by omega, by omega⟩
  have h1 := all_eq_true.1 h q hmem
  have h2 : smallDiv q = false := smallDiv_false hq
  simp only [h2, Bool.false_or] at h1
  exact all_eq_true.1 h1 e (mem_range'_1.2 ⟨by omega, by omega⟩)

private lemma case_dec {b1 b2 b3 q e : ℕ} (h : caseOK b1 b2 b3 q e = true) (hs : PF b1 b2 b3 * q ^ e * RQ q < 10 ^ 21)
    (hc : covB b1 b2 b3 q = false) :
    SF b1 b2 b3 * sigmaPE q e * tN (q + 2) 2 ≤ 2 * (PF b1 b2 b3 * q ^ e) * tD (q + 2) 2 ∨ (4 * q + 41 ≤ PF b1 b2 b3 ∧ (
    (14 ≤ Nat.gcd (SF b1 b2 b3 * sigmaPE q e) (2 * (PF b1 b2 b3 * q ^ e)) ∧
      holesOK (Nat.gcd (SF b1 b2 b3 * sigmaPE q e) (2 * (PF b1 b2 b3 * q ^ e))) = true) ∨
    gBB 2 (q + 2) ((10 ^ 21 - 1) / (PF b1 b2 b3 * q ^ e)) (SF b1 b2 b3 * sigmaPE q e) (PF b1 b2 b3 * q ^ e) = true)) := by
  unfold caseOK at h
  rw [hc, decide_eq_true hs] at h
  simpa only [Bool.not_true, Bool.false_or, or_eq_true, and_eq_true, decide_eq_true_eq] using h

private lemma box_dec {b1 b2 b3 : ℕ} (h : boxOK b1 b2 b3 = true) (hs : PF b1 b2 b3 * 1324785 < 10 ^ 21) :
    2 * PF b1 b2 b3 ≤ SF b1 b2 b3 ∨ (baseOK (PF b1 b2 b3) (SF b1 b2 b3) [(3, 3), (7, b1), (13, b2), (19, b3)] = true ∧ qsOK b1 b2 b3 = true) := by
  unfold boxOK at h
  rw [decide_eq_true hs] at h
  simpa only [Bool.not_true, Bool.false_or, or_eq_true, and_eq_true, decide_eq_true_eq] using h

private lemma mainC {b1 b2 b3 q1 q2 q3 q4 f1 f2 f3 f4 : ℕ} (hb1 : 1 ≤ b1) (hb2 : 1 ≤ b2) (hb3 : 2 ≤ b3)
    (hp1 : q1.Prime) (hp2 : q2.Prime) (hp3 : q3.Prime) (hp4 : q4.Prime)
    (l1 : 31 ≤ q1) (hc2 : q1 + 2 ≤ q2) (hc3 : q2 + 2 ≤ q3) (hc4 : q3 + 2 ≤ q4)
    (hf1 : 0 < f1) (hf2 : 0 < f2) (hf3 : 0 < f3) (hf4 : 0 < f4)
    (hodd : q1 % 2 = 1) (hcov : covB b1 b2 b3 q1 = false)
    (hlt : PF b1 b2 b3 * q1 ^ f1 * q2 ^ f2 * q3 ^ f3 * q4 ^ f4 < 10 ^ 21) (hw : (PF b1 b2 b3 * q1 ^ f1 * q2 ^ f2 * q3 ^ f3 * q4 ^ f4).Weird)
    (hdef : ∀ d ∈ (PF b1 b2 b3 * q1 ^ f1 * q2 ^ f2 * q3 ^ f3 * q4 ^ f4).properDivisors, d.Deficient) : False := by
  have k1 := Nat.le_self_pow hf1.ne' q1
  have z1 := hp1.pos
  have k2 := Nat.le_self_pow hf2.ne' q2
  have z2 := hp2.pos
  have l2 : 33 ≤ q2 := by omega
  have k3 := Nat.le_self_pow hf3.ne' q3
  have z3 := hp3.pos
  have l3 : 35 ≤ q3 := by omega
  have k4 := Nat.le_self_pow hf4.ne' q4
  have z4 := hp4.pos
  have l4 : 37 ≤ q4 := by omega
  have hP := P0_le hb1 hb2 hb3
  have hPd := P0_dvd hb1 hb2 hb3
  have hPpos : 0 < PF b1 b2 b3 := by omega
  have s0 : PF b1 b2 b3 * 1324785 < 10 ^ 21 := by
    calc PF b1 b2 b3 * 1324785 = PF b1 b2 b3 * (31 * 33 * 35 * 37) := by norm_num
      _ ≤ PF b1 b2 b3 * (q1 ^ f1 * q2 ^ f2 * q3 ^ f3 * q4 ^ f4) := Nat.mul_le_mul_left _ (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul ((show 31 ≤ q1 ^ f1 by omega)) (show 33 ≤ q2 ^ f2 by omega)) (show 35 ≤ q3 ^ f3 by omega)) (show 37 ≤ q4 ^ f4 by omega))
      _ = PF b1 b2 b3 * q1 ^ f1 * q2 ^ f2 * q3 ^ f3 * q4 ^ f4 := by ring
      _ < 10 ^ 21 := hlt
  have s1 : PF b1 b2 b3 * q1 ^ f1 * RQ q1 < 10 ^ 21 := by
    calc PF b1 b2 b3 * q1 ^ f1 * RQ q1 = PF b1 b2 b3 * q1 ^ f1 * ((q1 + 2) * (q1 + 4) * (q1 + 6)) := by rfl
      _ ≤ PF b1 b2 b3 * q1 ^ f1 * (q2 ^ f2 * q3 ^ f3 * q4 ^ f4) := Nat.mul_le_mul_left _ (Nat.mul_le_mul (Nat.mul_le_mul ((show q1 + 2 ≤ q2 ^ f2 by omega)) (show q1 + 4 ≤ q3 ^ f3 by omega)) (show q1 + 6 ≤ q4 ^ f4 by omega))
      _ = PF b1 b2 b3 * q1 ^ f1 * q2 ^ f2 * q3 ^ f3 * q4 ^ f4 := by ring
      _ < 10 ^ 21 := hlt
  have sz0 : PF b1 b2 b3 * q1 ^ 4 < 10 ^ 21 := by
    calc PF b1 b2 b3 * q1 ^ 4 = PF b1 b2 b3 * (q1 * q1 * q1 * q1) := by ring
      _ ≤ PF b1 b2 b3 * (q1 ^ f1 * q2 ^ f2 * q3 ^ f3 * q4 ^ f4) := Nat.mul_le_mul_left _ (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul ((show q1 ≤ q1 ^ f1 by omega)) (show q1 ≤ q2 ^ f2 by omega)) (show q1 ≤ q3 ^ f3 by omega)) (show q1 ≤ q4 ^ f4 by omega))
      _ = PF b1 b2 b3 * q1 ^ f1 * q2 ^ f2 * q3 ^ f3 * q4 ^ f4 := by ring
      _ < 10 ^ 21 := hlt
  have sz1 : PF b1 b2 b3 * q1 ^ f1 * q2 ^ 3 < 10 ^ 21 := by
    calc PF b1 b2 b3 * q1 ^ f1 * q2 ^ 3 = PF b1 b2 b3 * q1 ^ f1 * (q2 * q2 * q2) := by ring
      _ ≤ PF b1 b2 b3 * q1 ^ f1 * (q2 ^ f2 * q3 ^ f3 * q4 ^ f4) := Nat.mul_le_mul_left _ (Nat.mul_le_mul (Nat.mul_le_mul ((show q2 ≤ q2 ^ f2 by omega)) (show q2 ≤ q3 ^ f3 by omega)) (show q2 ≤ q4 ^ f4 by omega))
      _ = PF b1 b2 b3 * q1 ^ f1 * q2 ^ f2 * q3 ^ f3 * q4 ^ f4 := by ring
      _ < 10 ^ 21 := hlt
  have sz2 : PF b1 b2 b3 * q1 ^ f1 * q2 ^ f2 * q3 ^ 2 < 10 ^ 21 := by
    calc PF b1 b2 b3 * q1 ^ f1 * q2 ^ f2 * q3 ^ 2 = PF b1 b2 b3 * q1 ^ f1 * q2 ^ f2 * (q3 * q3) := by ring
      _ ≤ PF b1 b2 b3 * q1 ^ f1 * q2 ^ f2 * (q3 ^ f3 * q4 ^ f4) := Nat.mul_le_mul_left _ (Nat.mul_le_mul ((show q3 ≤ q3 ^ f3 by omega)) (show q3 ≤ q4 ^ f4 by omega))
      _ = PF b1 b2 b3 * q1 ^ f1 * q2 ^ f2 * q3 ^ f3 * q4 ^ f4 := by ring
      _ < 10 ^ 21 := hlt
  have M1 : 886977 * 31 ≤ PF b1 b2 b3 * q1 ^ f1 := Nat.mul_le_mul hP (show 31 ≤ q1 ^ f1 by omega)
  have M2 : 886977 * 31 * 33 ≤ PF b1 b2 b3 * q1 ^ f1 * q2 ^ f2 := Nat.mul_le_mul M1 (show 33 ≤ q2 ^ f2 by omega)
  have M3 : 886977 * 31 * 33 * 35 ≤ PF b1 b2 b3 * q1 ^ f1 * q2 ^ f2 * q3 ^ f3 := Nat.mul_le_mul M2 (show 35 ≤ q3 ^ f3 by omega)
  have nd1 : ¬ q1 ∣ PF b1 b2 b3 := ndvdPF hp1 (by omega)
  have nd2 : ¬ q2 ∣ PF b1 b2 b3 * q1 ^ f1 := ndvd_mul2 hp2 (ndvdPF hp2 (by omega)) (ndvd_pow hp2 hp1 (by omega))
  have nd3 : ¬ q3 ∣ PF b1 b2 b3 * q1 ^ f1 * q2 ^ f2 := ndvd_mul2 hp3 (ndvd_mul2 hp3 (ndvdPF hp3 (by omega)) (ndvd_pow hp3 hp1 (by omega))) (ndvd_pow hp3 hp2 (by omega))
  have nd4 : ¬ q4 ∣ PF b1 b2 b3 * q1 ^ f1 * q2 ^ f2 * q3 ^ f3 := ndvd_mul2 hp4 (ndvd_mul2 hp4 (ndvd_mul2 hp4 (ndvdPF hp4 (by omega)) (ndvd_pow hp4 hp1 (by omega))) (ndvd_pow hp4 hp2 (by omega))) (ndvd_pow hp4 hp3 (by omega))
  have hApos : 0 < PF b1 b2 b3 * q1 ^ f1 * q2 ^ f2 * q3 ^ f3 := Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (hPpos) (pow_pos z1 _)) (pow_pos z2 _)) (pow_pos z3 _)
  have hlt2 : PF b1 b2 b3 * q1 ^ f1 * q2 ^ f2 * q3 ^ f3 * 2 ≤ PF b1 b2 b3 * q1 ^ f1 * q2 ^ f2 * q3 ^ f3 * q4 ^ f4 := Nat.mul_le_mul_left _ (by omega)
  have hPA : PF b1 b2 b3 ∣ PF b1 b2 b3 * q1 ^ f1 * q2 ^ f2 * q3 ^ f3 := Dvd.dvd.mul_right (Dvd.dvd.mul_right (Dvd.dvd.mul_right (dvd_refl _) _) _) _
  rcases box_dec (box_all hb1 hb2 hb3 s0) s0 with hab0 | ⟨hbase, hqs⟩
  · have := le_of_dvd hApos hPA
    exact nd_contra hdef (d := PF b1 b2 b3) (Dvd.dvd.mul_right hPA _) (by omega) (by rw [sigPF]; exact hab0)
  obtain ⟨PB, RB⟩ := pp_of_baseOK (sigPF b1 b2 b3) hbase
  have hcase := case_dec (qs_dec hqs hp1 l1 hodd hf1 s1 hP) s1 hcov
  have hσ1 : ∑ d ∈ (PF b1 b2 b3 * q1 ^ f1).divisors, d = SF b1 b2 b3 * sigmaPE q1 f1 := by rw [sig_mul_pow hp1 nd1 f1, sigPF]
  rcases hcase with hcut | ⟨hk1, hcase⟩
  · have ht : tailA 2 (q1 + 2) (PF b1 b2 b3 * q1 ^ f1) (PF b1 b2 b3 * q1 ^ f1 * q2 ^ f2 * q3 ^ f3 * q4 ^ f4) := by
      simp only [tailA]
      exact ⟨q2, f2, hp2, hc2, nd2, hf2, q3, f3, hp3, hc3, nd3, hf3, q4, f4, rfl, hp4, hc4, nd4, hf4⟩
    rw [← hσ1] at hcut
    exact (ab_cutA ht (Nat.mul_pos hPpos (pow_pos z1 _)) (by omega) hcut hw.1).elim
  rcases hcase with ⟨hgm, hho⟩ | hbb
  · have g1 : Nat.gcd (SF b1 b2 b3 * sigmaPE q1 f1) (2 * (PF b1 b2 b3 * q1 ^ f1)) ∣ ∑ d ∈ (PF b1 b2 b3 * q1 ^ f1).divisors, d := by
      rw [hσ1]; exact Nat.gcd_dvd_left _ _
    have g2 : Nat.gcd (SF b1 b2 b3 * sigmaPE q1 f1) (2 * (PF b1 b2 b3 * q1 ^ f1)) ∣ 2 * (PF b1 b2 b3 * q1 ^ f1) := Nat.gcd_dvd_right _ _
    have G1 := grow (by omega) hPd PB RB hp1 nd1 l1 hk1 f1
    have c1 := carry (e := f2) hp2 nd2 g1 g2
    have G2 := grow (by omega) (Dvd.dvd.mul_right (hPd) _) G1.1 G1.2 hp2 nd2 (by omega)
      (size_ok (QB := 33132) sz1 M1 (by norm_num) (by norm_num)) f2
    have c2 := carry (e := f3) hp3 nd3 c1.1 c1.2
    have G3 := grow (by omega) (Dvd.dvd.mul_right (Dvd.dvd.mul_right (hPd) _) _) G2.1 G2.2 hp3 nd3 (by omega)
      (size_ok (QB := 1049799) sz2 M2 (by norm_num) (by norm_num)) f3
    exact hw.2 (finish (by omega) (Dvd.dvd.mul_right (Dvd.dvd.mul_right (Dvd.dvd.mul_right (hPd) _) _) _) G3.1 G3.2 hp4 nd4 (by omega) hf4 c2.1 c2.2 hgm hho hw.1 hdef)
  · have G1 := grow (by omega) hPd PB RB hp1 nd1 l1 hk1 f1
    have G2 := grow (by omega) (Dvd.dvd.mul_right (hPd) _) G1.1 G1.2 hp2 nd2 (by omega)
      (size_ok (QB := 33132) sz1 M1 (by norm_num) (by norm_num)) f2
    have G3 := grow (by omega) (Dvd.dvd.mul_right (Dvd.dvd.mul_right (hPd) _) _) G2.1 G2.2 hp3 nd3 (by omega)
      (size_ok (QB := 1049799) sz2 M2 (by norm_num) (by norm_num)) f3
    rw [← hσ1] at hbb
    have ht : tailC 2 (q1 + 2) (PF b1 b2 b3 * q1 ^ f1) (PF b1 b2 b3 * q1 ^ f1 * q2 ^ f2 * q3 ^ f3 * q4 ^ f4) := by
      simp only [tailC]
      exact ⟨q2, f2, hp2, hc2, nd2, hf2, q3, f3, hp3, hc3, nd3, hf3, q4, f4, rfl, hp4, hc4, nd4, hf4, G3.1, G3.2⟩
    have hNle : PF b1 b2 b3 * q1 ^ f1 * q2 ^ f2 * q3 ^ f3 * q4 ^ f4 ≤ 10 ^ 21 - 1 := by omega
    exact hw.2 (gBB_sound 2 (q1 + 2) _ _ _ hbb ht (Nat.div_le_div_right hNle)
      (le_trans hP (Nat.le_mul_of_pos_right _ (pow_pos z1 _))) (Dvd.dvd.mul_right hPd _)
      (by omega) (by omega) (by omega) hw.1 hdef)

end Erdos470S224S1

theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H3_R2_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1.H2 := by
  dsimp only [OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H3_R2_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1.H2]
  intro hprem xs ys hm hpw
  obtain ⟨prem0, -⟩ := hprem
  obtain ⟨hs, ht, hl⟩ := hm
  rcases xs with _ | ⟨⟨a0, b0⟩, _ | ⟨⟨a1, b1⟩, _ | ⟨⟨a2, b2⟩, _ | ⟨⟨a3, b3⟩, _ | ⟨x4, xs⟩⟩⟩⟩⟩ <;> simp at hs
  obtain ⟨⟨-, rfl, -, hb0⟩, ⟨hpa1, rfl, hb1⟩, ⟨hpa2, rfl, hb2⟩, ⟨hpa3, rfl, hb3⟩⟩ := hs
  subst hb0
  rcases ys with _ | ⟨⟨q1, f1⟩, ys⟩
  · simp at hl
  have ht' := ht
  simp only [foldr_cons] at ht'
  obtain ⟨hc1, h2q1, hp1, hodd1, hf1, hrest⟩ := ht'
  by_cases hcv : Erdos470S224S1.covB b1 b2 b3 q1 = true
  · simp only [Erdos470S224S1.covB, decide_eq_true_eq] at hcv
    have hx0 := hcv
    exact prem0 [(3, 3), (7, b1), (13, b2), (19, b3)] ((q1, f1) :: ys) ⟨List.Forall₂.cons ⟨by norm_num, rfl, by norm_num, fun h => absurd h (by decide)⟩ (List.Forall₂.cons ⟨hpa1, rfl, (show 1 ≤ b1 by omega), fun h => absurd h (by decide)⟩ (List.Forall₂.cons ⟨hpa2, rfl, (show 1 ≤ b2 by omega), fun h => absurd h (by decide)⟩ (List.Forall₂.cons ⟨hpa3, rfl, (show 1 ≤ b3 by omega), fun h => absurd h (by decide)⟩ (List.Forall₂.nil)))),
      by simp only [foldr_cons]; exact ⟨by omega, h2q1, hp1, hodd1, hf1, hrest⟩, hl⟩ hpw
  · have hcv' : Erdos470S224S1.covB b1 b2 b3 q1 = false := by simpa using hcv
    rcases ys with _ | ⟨⟨q2, f2⟩, _ | ⟨⟨q3, f3⟩, _ | ⟨⟨q4, f4⟩, _ | ⟨y5, ys⟩⟩⟩⟩ <;> simp at hl
    simp only [foldr_cons, List.foldr_nil] at hrest
    obtain ⟨hc2, -, hp2, -, hf2, hc3, -, hp3, -, hf3, hc4, -, hp4, -, hf4, -⟩ := hrest
    suffices H : ∀ N : ℕ, N = Erdos470S224S1.PF b1 b2 b3 * q1 ^ f1 * q2 ^ f2 * q3 ^ f3 * q4 ^ f4 → N < 10 ^ 21 → N.Weird →
        (∀ d ∈ N.properDivisors, d.Deficient) → False by
      exact H _ (by simp only [Erdos470S224S1.PF, List.cons_append, List.nil_append, List.map_cons, List.map_nil,
        List.prod_cons, List.prod_nil]; ring)
    rintro N rfl hlt hw hdef
    exact Erdos470S224S1.mainC hb1 hb2 hb3 hp1 hp2 hp3 hp4 hc1 hc2 hc3 hc4 hf1 hf2 hf3 hf4 (Nat.odd_iff.1 hodd1) hcv' hlt hw hdef
