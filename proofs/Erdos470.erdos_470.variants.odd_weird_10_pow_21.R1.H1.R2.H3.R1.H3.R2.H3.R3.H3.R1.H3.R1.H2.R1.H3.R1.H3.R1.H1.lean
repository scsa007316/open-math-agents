import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H3_R2_H3_R3_H3_R1_H3_R1_H2_R1_H3_R1_H3_R1
open Bool (and_eq_true or_eq_true)
open List (all_eq_true foldr_cons mem_range' mem_range'_1 mem_toFinset nodup_cons nodup_nil range')
open Nat (Abundant Deficient blt dvd_of_mod_eq_zero le_of_dvd mem_properDivisors mod_lt one_le_pow)
open Finset (mem_image range sdiff_subset sum_insert sum_sdiff)
open ArithmeticFunction (sigma sigma_apply)

/-! Proof of Erdos470.erdos_470.variants.odd_weird_10_pow_21.R1.H1.R2.H3.R1.H3.R2.H3.R3.H3.R1.H3.R1.H2.R1.H3.R1.H3.R1.H1 (s199, the s185 and s188 general gap method as extended by s193 and s199). The link fixes the prefix and leaves 4 more primes, the first at least 99. Premises of this step cover the listed first primes and exponent cases. Otherwise a kernel table checks, for every exponent box of the prefix, either abundance of the prefix, or a subset-sum interval for its proper divisors (threshold 18, small sums other than 2, 14, 17 come from divisors of 12075) and, for every first prime and exponent, either a gcd g of sigma(n1) and 2 n1 with g at least 6 and no hole a multiple of g, or a bounded search over the later primes (s199) in which every branch ends in a non-deficient proper divisor, a gcd test as above, or a last-prime check: abundance bounds the last prime, at exponent 2 or more it is forced, and the subset-sum gap left at the last step is not a hole. The gap argument then grows the subset sums along each later prime and closes with the complement lemma. Divisor-sum lemmas, subset-sum intervals and the complement lemma follow the box proofs of bdolan02 (PRs 235310, 235023) and the s185 and s188 files. In the search, a branch also stops as soon as the primes still to come cannot make n abundant, since each later prime p multiplies the abundancy by at most p/(p-1) (s206). For the first later prime, each case checks directly that the prefix is large enough for the first growth step, or else closes the case by the same abundance cut applied to all primes after the prefix (s210). -/
namespace Erdos470S210A15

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

/- ### Subset sums grow along a coprime prime power (threshold 18) -/

private def PP (A : ℕ) : Prop :=
  ∀ t, 18 ≤ t → t + 18 + A ≤ ∑ d ∈ A.divisors, d → ∃ U ⊆ A.properDivisors, ∑ d ∈ U, d = t

private def holes : List ℕ := [2, 14, 17]

private def bad (b : ℕ) : Bool := holes.contains b

private def holesOK (g : ℕ) : Bool := holes.all (fun h => h % g != 0)

private def rep : ℕ → List ℕ
  | 1 => [1]
  | 3 => [3]
  | 4 => [1, 3]
  | 5 => [5]
  | 6 => [1, 5]
  | 7 => [7]
  | 8 => [1, 7]
  | 9 => [1, 3, 5]
  | 10 => [3, 7]
  | 11 => [1, 3, 7]
  | 12 => [5, 7]
  | 13 => [1, 5, 7]
  | 15 => [15]
  | 16 => [1, 15]
  | _ => []

private def shf : ℕ → ℕ
  | 2 => 1
  | 14 => 1
  | 17 => 1
  | _ => 0

private lemma rep_ok : ∀ b, b < 18 → bad b = false →
    (rep b).sum = b ∧ (rep b).Nodup ∧ ∀ x ∈ rep b, 12075 % x = 0 ∧ x < 12075 := by decide

private lemma shift_ok : ∀ b, b < 18 → bad b = true →
    bad (b - shf b) = false ∧ shf b ≤ b ∧ shf b ≤ 1 := by decide

private lemma holes_bad {g G : ℕ} (hh : holesOK g = true) (hd : g ∣ G) : bad G = false := by
  cases hb : bad G
  · rfl
  · exfalso
    have hm : G ∈ holes := List.contains_iff_mem.1 hb
    have h2 := all_eq_true.1 hh G hm
    rw [Nat.mod_eq_zero_of_dvd hd] at h2
    exact absurd h2 (by decide)

private lemma small_rep {B b : ℕ} (hP0 : 12075 ∣ B) (hB : 12075 ≤ B) (hb : b < 18) (hbad : bad b = false) :
    ∃ V ⊆ B.properDivisors, ∑ d ∈ V, d = b := by
  obtain ⟨hs, hnd, hx⟩ := rep_ok b hb hbad
  refine ⟨(rep b).toFinset, ?_, ?_⟩
  · intro x hxm
    have hx' := hx x (mem_toFinset.1 hxm)
    rw [mem_properDivisors]
    exact ⟨dvd_trans (dvd_of_mod_eq_zero hx'.1) hP0, by omega⟩
  · rw [List.sum_toFinset _ hnd]
    simpa using hs

private lemma half_core {A q B : ℕ} (hA : 12075 ≤ A) (hP0 : 12075 ∣ A) (hq : q.Prime) (hqA : ¬ q ∣ A)
    (hAB : A ∣ B) (hAleB : A ≤ B) (hPA : PP A) (hPB : PP B)
    (h1 : 2 * q + 35 + A ≤ ∑ d ∈ A.divisors, d)
    (h2 : (∑ d ∈ A.divisors, d) + 36 * q + q * A ≤ q * ∑ d ∈ A.divisors, d)
    (hmono : (∑ d ∈ A.divisors, d) + B ≤ (∑ d ∈ B.divisors, d) + A)
    (t : ℕ) (ht : 18 ≤ t)
    (ht2 : 2 * t + q * B ≤ (∑ d ∈ A.divisors, d) + q * ∑ d ∈ B.divisors, d) :
    ∃ U ⊆ (q * B).properDivisors, ∑ d ∈ U, d = t := by
  have hq2 := hq.two_le
  have hdm := Nat.div_add_mod (t - 18) q
  have hml := mod_lt (t - 18) hq.pos
  obtain ⟨a, b, hab, ha3, haq, hbb, hbt⟩ : ∃ a b, t = a + q * b ∧ 18 ≤ a ∧ a ≤ 2 * q + 17 ∧
      (b < 18 → bad b = false) ∧ q * b + 18 ≤ t := by
    by_cases hbad : (t - 18) / q < 18 ∧ bad ((t - 18) / q) = true
    · obtain ⟨hb1, hb2, hb3⟩ := shift_ok _ hbad.1 hbad.2
      have hqs : q * shf ((t - 18) / q) ≤ q * 1 := Nat.mul_le_mul_left q hb3
      have hqb : q * shf ((t - 18) / q) ≤ q * ((t - 18) / q) := Nat.mul_le_mul_left q hb2
      have hsub : q * ((t - 18) / q - shf ((t - 18) / q)) =
          q * ((t - 18) / q) - q * shf ((t - 18) / q) := Nat.mul_sub _ _ _
      exact ⟨18 + (t - 18) % q + q * shf ((t - 18) / q), (t - 18) / q - shf ((t - 18) / q),
        by omega, by omega, by omega, fun _ => hb1, by omega⟩
    · refine ⟨18 + (t - 18) % q, (t - 18) / q, by omega, by omega, by omega, ?_, by omega⟩
      intro hlt
      cases hbq : bad ((t - 18) / q)
      · rfl
      · exact absurd ⟨hlt, hbq⟩ hbad
  obtain ⟨U, hU, hUs⟩ := hPA a ha3 (by omega)
  have hV : ∃ V ⊆ B.properDivisors, ∑ d ∈ V, d = b := by
    rcases Nat.lt_or_ge b 18 with hb | hb
    · exact small_rep (dvd_trans hP0 hAB) (by omega) hb (hbb hb)
    · refine hPB b hb ?_
      by_contra hc
      have e1 : q * (∑ d ∈ B.divisors, d) < q * (b + 18 + B) :=
        Nat.mul_lt_mul_of_pos_left (by omega) hq.pos
      have e2 : q * ((∑ d ∈ A.divisors, d) + B) ≤ q * ((∑ d ∈ B.divisors, d) + A) :=
        Nat.mul_le_mul_left q hmono
      simp only [Nat.mul_add] at e1 e2
      omega
  obtain ⟨V, hVs, hVsum⟩ := hV
  obtain ⟨W, hW, hWs⟩ := combine (by omega) hq hqA hAB (by omega)
    (hU.trans Nat.properDivisors_subset_divisors) hVs
  exact ⟨W, hW, by rw [hWs, hUs, hVsum, hab]⟩

private lemma step {A q : ℕ} (hA : 12075 ≤ A) (hP0 : 12075 ∣ A) (hq : q.Prime) (hqA : ¬ q ∣ A) (hP : PP A)
    (h1 : 2 * q + 35 + A ≤ ∑ d ∈ A.divisors, d)
    (h2 : (∑ d ∈ A.divisors, d) + 36 * q + q * A ≤ q * ∑ d ∈ A.divisors, d) :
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

/- ### Growing the base: the condition h2 comes from the ratio sigma(A)/A >= 1971/1000 -/

private lemma grow' {A q : ℕ} (hA : 12075 ≤ A) (hP0 : 12075 ∣ A) (hP : PP A)
    (hr : 1971 * A ≤ 1000 * ∑ d ∈ A.divisors, d)
    (hq : q.Prime) (hqA : ¬ q ∣ A) (hlo : 99 ≤ q)
    (h1 : 2 * q + 35 + A ≤ ∑ d ∈ A.divisors, d) (e : ℕ) :
    PP (A * q ^ e) ∧ 1971 * (A * q ^ e) ≤ 1000 * ∑ d ∈ (A * q ^ e).divisors, d := by
  have h2 : (∑ d ∈ A.divisors, d) + 36 * q + q * A ≤ q * ∑ d ∈ A.divisors, d := by
    have k1 : q * (1971 * A) ≤ q * (1000 * ∑ d ∈ A.divisors, d) := Nat.mul_le_mul_left q hr
    have k2 : 99 * (∑ d ∈ A.divisors, d) ≤ q * ∑ d ∈ A.divisors, d := Nat.mul_le_mul_right _ hlo
    have k3 : q * 12075 ≤ q * A := Nat.mul_le_mul_left q hA
    have e1 : q * (1971 * A) = 1971 * (q * A) := by ring
    have e2 : q * (1000 * ∑ d ∈ A.divisors, d) = 1000 * (q * ∑ d ∈ A.divisors, d) := by ring
    rw [e1, e2] at k1
    omega
  refine ⟨step hA hP0 hq hqA hP h1 h2 e, ?_⟩
  rw [sig_mul_pow hq hqA e]
  calc 1971 * (A * q ^ e) = (1971 * A) * q ^ e := by ring
    _ ≤ (1000 * ∑ d ∈ A.divisors, d) * q ^ e := Nat.mul_le_mul_right _ hr
    _ ≤ (1000 * ∑ d ∈ A.divisors, d) * sigmaPE q e := Nat.mul_le_mul_left _ (sigmaPE_ge_pow q e)
    _ = 1000 * ((∑ d ∈ A.divisors, d) * sigmaPE q e) := by ring

private lemma grow {A q : ℕ} (hA : 12075 ≤ A) (hP0 : 12075 ∣ A) (hP : PP A)
    (hr : 1971 * A ≤ 1000 * ∑ d ∈ A.divisors, d)
    (hq : q.Prime) (hqA : ¬ q ∣ A) (hlo : 99 ≤ q) (hs : 3 * q + 37 ≤ A) (e : ℕ) :
    PP (A * q ^ e) ∧ 1971 * (A * q ^ e) ≤ 1000 * ∑ d ∈ (A * q ^ e).divisors, d :=
  grow' hA hP0 hP hr hq hqA hlo (by omega) e

private lemma size_ok {A q k M : ℕ} (QB : ℕ) (h : A * q ^ k < 10 ^ 21) (hM : M ≤ A)
    (hc : 3 * QB + 37 ≤ M + 3) (hbig : 10 ^ 21 ≤ M * QB ^ k) : 3 * q + 37 ≤ A := by
  by_contra hc'
  have hq : QB ≤ q := by omega
  have := Nat.mul_le_mul hM (Nat.pow_le_pow_left hq k)
  omega

private lemma carry {A q g e : ℕ} (hq : q.Prime) (hqA : ¬ q ∣ A) (h1 : g ∣ ∑ d ∈ A.divisors, d)
    (h2 : g ∣ 2 * A) : g ∣ ∑ d ∈ (A * q ^ e).divisors, d ∧ g ∣ 2 * (A * q ^ e) :=
  ⟨by rw [sig_mul_pow hq hqA e]; exact Dvd.dvd.mul_right h1 _,
   by rw [← mul_assoc]; exact Dvd.dvd.mul_right h2 _⟩

/- ### The last prime: g divides sigma(n) - 2n and 2b - sigma(b) for b = n/r -/

private lemma finish {A r e g : ℕ} (hA : 12075 ≤ A) (hP0 : 12075 ∣ A) (hP : PP A)
    (hr0 : 1971 * A ≤ 1000 * ∑ d ∈ A.divisors, d)
    (hr : r.Prime) (hrA : ¬ r ∣ A) (hlo : 105 ≤ r) (he : 0 < e)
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
  have k3 : r * 6 ≤ r * g := Nat.mul_le_mul_left r hgm
  have k4 : r * (2 * (A * r ^ k)) = 2 * (r * (A * r ^ k)) := by ring
  have h1 : 2 * r + 35 + A ≤ ∑ d ∈ A.divisors, d := by omega
  obtain ⟨hPN, -⟩ := grow' hA hP0 hP hr0 hr hrA (by omega) h1 (k + 1)
  have hP0N : 12075 ∣ A * r ^ (k + 1) := Dvd.dvd.mul_right hP0 _
  have hP0le : 12075 ≤ A * r ^ (k + 1) := by rw [hN]; nlinarith
  have K1 : 2 * (A * r ^ (k + 1)) < ∑ d ∈ (A * r ^ (k + 1)).divisors, d := by omega
  by_cases hbig : 18 ≤ (∑ d ∈ (A * r ^ (k + 1)).divisors, d) - 2 * (A * r ^ (k + 1))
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
  (decide (S < P + 36) ||
    containedB [(18, S - P - 18)] (subsetSumIvs ((divsS fs).filter (fun d => decide (d < P))))) &&
  decide (1971 * P ≤ 1000 * S)

private lemma pp_of_baseOK {P S : ℕ} {fs : List (ℕ × ℕ)} (hS : ∑ d ∈ P.divisors, d = S)
    (hok : baseOK P S fs = true) : PP P ∧ 1971 * P ≤ 1000 * ∑ d ∈ P.divisors, d := by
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
    exact mem_properDivisors.2 ⟨dvd_of_mod_eq_zero h4, h5⟩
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

private def smallDiv (q : ℕ) : Bool := [3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127].any (fun d => decide (2 ≤ d) && decide (d < q) && q % d == 0)

private lemma smallDiv_false {q : ℕ} (hq : q.Prime) : smallDiv q = false := by
  unfold smallDiv
  rw [List.any_eq_false]
  intro d _ hc
  simp only [and_eq_true, decide_eq_true_eq, beq_iff_eq] at hc
  obtain ⟨⟨hd2, hdq'⟩, hm⟩ := hc
  have hdq : d ∣ q := dvd_of_mod_eq_zero hm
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
  have hdq : d ∣ q := dvd_of_mod_eq_zero hm
  rcases hq.eq_one_or_self_of_dvd d hdq with h1 | h1 <;> omega

private def gtest (num den : ℕ) : Bool :=
  decide (2 * den ≤ num) || (decide (6 ≤ Nat.gcd num (2 * den)) && holesOK (Nat.gcd num (2 * den)))

private def floop (S A r cap : ℕ) : ℕ → ℕ → ℕ → Bool
  | 0, _, _ => false
  | n + 1, pw, s => decide (cap < pw) || (!bad (S * s - 2 * (A * pw)) && floop S A r cap n (pw * r) (1 + r * s))

private def leafD (lo cap S A d : ℕ) : Bool :=
  decide (2 * A ≤ S) || decide (cap < lo) || decide ((2 * A - 1) / d < lo) ||
  (decide (2 * min cap ((2 * A - 1) / d) + 35 + A ≤ S) &&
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
      PP A ∧ 1971 * A ≤ 1000 * ∑ d ∈ A.divisors, d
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

private lemma gcd_tail : ∀ (k lo A N g : ℕ), tailC k lo A N → 12075 ≤ A → 12075 ∣ A → 105 ≤ lo + 2 * k →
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
    2 * r + 35 + A ≤ S ∧ bad (S * sigmaPE r f - 2 * (A * r ^ f)) = false := by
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

private lemma leaf_sound {lo cap A r f : ℕ} (hA : 12075 ≤ A) (hP0 : 12075 ∣ A) (hP : PP A)
    (hr0 : 1971 * A ≤ 1000 * ∑ d ∈ A.divisors, d) (hr : r.Prime) (hrA : ¬ r ∣ A)
    (hQ : 99 ≤ lo) (hlo : lo ≤ r) (hf : 0 < f) (hcap : r ^ f ≤ cap)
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
  have hP0N : 12075 ∣ A * r ^ f := Dvd.dvd.mul_right hP0 _
  have hP0le : 12075 ≤ A * r ^ f := le_trans hA (Nat.le_mul_of_pos_right A (by omega))
  have K1' : 2 * (A * r ^ f) < ∑ d ∈ (A * r ^ f).divisors, d := by rw [hσN]; exact K1
  by_cases hbig : 18 ≤ (∑ d ∈ (A * r ^ f).divisors, d) - 2 * (A * r ^ f)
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
    tailC k lo A N → N / A ≤ cap → 12075 ≤ A → 12075 ∣ A → 99 ≤ lo → 105 ≤ lo + 2 * k →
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
    have hAq : 12075 ≤ A * q ^ e := le_trans hA (Nat.le_mul_of_pos_right A hpos)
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

/- The link: n = 3^1 * 5^e * 7^1 * 23^e times 4 further primes, the first at least 99. -/

private def PF (b1 b3 : ℕ) : ℕ := 3 ^ 1 * 5 ^ b1 * 7 ^ 1 * 23 ^ b3

private def SF (b1 b3 : ℕ) : ℕ := sigmaPE 3 1 * sigmaPE 5 b1 * sigmaPE 7 1 * sigmaPE 23 b3

private lemma sigPF (b1 b3 : ℕ) : ∑ d ∈ (PF b1 b3).divisors, d = SF b1 b3 := by
  unfold PF SF
  rw [sig_mul_pow (A := 3 ^ 1 * 5 ^ b1 * 7 ^ 1) (q := 23) (by norm_num) (ndvd_mul2 (by norm_num) (ndvd_mul2 (by norm_num) (ndvd_pow (by norm_num) (by norm_num) (by norm_num)) (ndvd_pow (by norm_num) (by norm_num) (by norm_num))) (ndvd_pow (by norm_num) (by norm_num) (by norm_num))) b3,
    sig_mul_pow (A := 3 ^ 1 * 5 ^ b1) (q := 7) (by norm_num) (ndvd_mul2 (by norm_num) (ndvd_pow (by norm_num) (by norm_num) (by norm_num)) (ndvd_pow (by norm_num) (by norm_num) (by norm_num))) 1,
    sig_mul_pow (A := 3 ^ 1) (q := 5) (by norm_num) (ndvd_pow (by norm_num) (by norm_num) (by norm_num)) b1,
    sum_divisors_prime_pow_eq_sigmaPE (by norm_num)]

private lemma ndvdPF {b1 b3 q : ℕ} (hq : q.Prime) (h : 23 < q) : ¬ q ∣ PF b1 b3 := by
  unfold PF
  exact (ndvd_mul2 hq (ndvd_mul2 hq (ndvd_mul2 hq (ndvd_pow hq (by norm_num) (by omega)) (ndvd_pow hq (by norm_num) (by omega))) (ndvd_pow hq (by norm_num) (by omega))) (ndvd_pow hq (by norm_num) (by omega)))

private lemma P0_le {b1 b3 : ℕ} (hb1 : 2 ≤ b1) (hb3 : 1 ≤ b3) : 12075 ≤ PF b1 b3 := by
  unfold PF
  calc (12075 : ℕ) = 3 ^ 1 * 5 ^ 2 * 7 ^ 1 * 23 ^ 1 := by norm_num
    _ ≤ 3 ^ 1 * 5 ^ b1 * 7 ^ 1 * 23 ^ b3 := by gcongr; all_goals omega

private lemma P0_dvd {b1 b3 : ℕ} (hb1 : 2 ≤ b1) (hb3 : 1 ≤ b3) : 12075 ∣ PF b1 b3 := by
  unfold PF
  rw [show (12075 : ℕ) = 3 ^ 1 * 5 ^ 2 * 7 ^ 1 * 23 ^ 1 by norm_num]
  exact (mul_dvd_mul (mul_dvd_mul (mul_dvd_mul (dvd_refl _) (pow_dvd_pow 5 hb1)) (dvd_refl _)) (pow_dvd_pow 23 hb3))

private def RQ (q : ℕ) : ℕ := (q + 2) * (q + 4) * (q + 6)

private lemma RQ_mono {a b : ℕ} (h : a ≤ b) : RQ a ≤ RQ b := by
  unfold RQ; gcongr

private def covB (b1 _b3 q : ℕ) : Bool :=
  (q == 103) ||
  ((b1 == 2 && q == 151) ||
  ((b1 == 2 && q == 157) ||
  ((b1 == 2 && q == 163) ||
  ((b1 == 2 && q == 181) ||
  ((b1 == 2 && decide (195 ≤ q)) ||
  ((decide (3 ≤ b1) && decide (225 ≤ q))))))))

private def caseOK (b1 b3 q e : ℕ) : Bool :=
  !decide (PF b1 b3 * q ^ e * RQ q < 10 ^ 21) || covB b1 b3 q ||
  decide (SF b1 b3 * sigmaPE q e * tN (q + 2) 2 ≤ 2 * (PF b1 b3 * q ^ e) * tD (q + 2) 2) ||
  (decide (3 * q + 37 ≤ PF b1 b3) && (
  (decide (6 ≤ Nat.gcd (SF b1 b3 * sigmaPE q e) (2 * (PF b1 b3 * q ^ e))) &&
    holesOK (Nat.gcd (SF b1 b3 * sigmaPE q e) (2 * (PF b1 b3 * q ^ e)))) ||
  gBB 2 (q + 2) ((10 ^ 21 - 1) / (PF b1 b3 * q ^ e)) (SF b1 b3 * sigmaPE q e) (PF b1 b3 * q ^ e)))

private def qsR (b1 b3 lo cnt : ℕ) : Bool :=
  (range' lo cnt 2).all (fun q => smallDiv q || (range' 1 5).all (fun e => caseOK b1 b3 q e))

private def qsOK (b1 b3 : ℕ) : Bool := qsR b1 b3 99 8431

private def boxOK (b1 b3 : ℕ) : Bool :=
  !decide (PF b1 b3 * 108139185 < 10 ^ 21) || decide (2 * PF b1 b3 ≤ SF b1 b3) ||
    qsOK b1 b3

private lemma box_of {b1 b3 : ℕ} (hq : qsOK b1 b3 = true) : boxOK b1 b3 = true := by
  simp only [boxOK, hq, Bool.or_true]

private lemma qs_cut {b1 b3 : ℕ} (c : ℕ) (h1 : qsR b1 b3 99 c = true)
    (hout : 10 ^ 21 ≤ PF b1 b3 * (99 + 2 * c) * RQ (99 + 2 * c)) : qsOK b1 b3 = true := by
  unfold qsOK qsR at *
  rw [all_eq_true] at h1 ⊢
  intro q hq
  obtain ⟨i, hi, rfl⟩ := mem_range'.1 hq
  by_cases hic : i < c
  · exact h1 _ (mem_range'.2 ⟨i, hic, rfl⟩)
  · have hqq : 99 + 2 * c ≤ 99 + 2 * i := by omega
    refine Bool.or_eq_true_iff.2 (Or.inr (all_eq_true.2 fun e he => ?_))
    rw [mem_range'_1] at he
    have k0 : 99 + 2 * i ≤ (99 + 2 * i) ^ e := Nat.le_self_pow (by omega) _
    have k1 : PF b1 b3 * (99 + 2 * c) * RQ (99 + 2 * c) ≤ PF b1 b3 * (99 + 2 * i) ^ e * RQ (99 + 2 * i) :=
      Nat.mul_le_mul (Nat.mul_le_mul_left _ (hqq.trans k0)) (RQ_mono hqq)
    unfold caseOK
    simp only [show ¬ (PF b1 b3 * (99 + 2 * i) ^ e * RQ (99 + 2 * i) < 10 ^ 21) by omega, decide_false, Bool.not_false, Bool.true_or]

/- ### s206: growing PP by one more power of a prime already present (no per-box tables) -/

private lemma bump {m a q w : ℕ} (hq : q.Prime) (hqm : ¬ q ∣ m) (hm : 0 < m) (hP : PP (m * q ^ a))
    (hrun : ∀ s, w ≤ s → s ≤ w + q - 1 → ∃ U ⊆ m.divisors, ∑ d ∈ U, d = s)
    (hH : w + q * 18 + 18 ≤ (∑ d ∈ (m * q ^ a).divisors, d) - m * q ^ a + 1)
    (hM : (∑ d ∈ m.divisors, d) + 36 * q + q * (m * q ^ a) ≤ q * ∑ d ∈ (m * q ^ a).divisors, d) :
    PP (m * q ^ (a + 1)) := by
  have hq2 := hq.two_le
  have hApos : 0 < m * q ^ a := Nat.mul_pos hm (pow_pos hq.pos _)
  have hN : m * q ^ (a + 1) = q * (m * q ^ a) := by rw [pow_succ]; ring
  have hσN : ∑ d ∈ (q * (m * q ^ a)).divisors, d =
      (∑ d ∈ m.divisors, d) + q * ∑ d ∈ (m * q ^ a).divisors, d := by
    rw [← hN, sig_mul_pow hq hqm (a + 1), sigmaPE_succ_eq, sig_mul_pow hq hqm a]; ring
  have hsA := sum_div_split hApos
  have hsN := sum_div_split (Nat.mul_pos hq.pos hApos)
  have hsub : (m * q ^ a).properDivisors ⊆ (q * (m * q ^ a)).properDivisors := by
    intro x hx
    rw [mem_properDivisors] at hx ⊢
    exact ⟨dvd_trans hx.1 (dvd_mul_left _ _), lt_of_lt_of_le hx.2 (Nat.le_mul_of_pos_left _ hq.pos)⟩
  have low : ∀ t, 18 ≤ t → 2 * t + q * (m * q ^ a) ≤ (∑ d ∈ m.divisors, d) + q * ∑ d ∈ (m * q ^ a).divisors, d →
      ∃ U ⊆ (q * (m * q ^ a)).properDivisors, ∑ d ∈ U, d = t := by
    intro t ht hle
    by_cases hlow : t + 18 + m * q ^ a ≤ ∑ d ∈ (m * q ^ a).divisors, d
    · obtain ⟨U, hU, hs⟩ := hP t ht hlow
      exact ⟨U, hU.trans hsub, hs⟩
    · have hdm := Nat.div_add_mod (t - w) q
      have hmod := mod_lt (t - w) hq.pos
      obtain ⟨U, hU, hUs⟩ := hrun (w + (t - w) % q) (by omega) (by omega)
      have hs1lo : 18 ≤ (t - w) / q := by
        rw [Nat.le_div_iff_mul_le hq.pos]; omega
      have hs1hi : (t - w) / q + 18 + m * q ^ a ≤ ∑ d ∈ (m * q ^ a).divisors, d := by
        have e1 : q * ((t - w) / q + 18 + m * q ^ a) = q * ((t - w) / q) + 18 * q + q * (m * q ^ a) := by ring
        have k1 : q * ((t - w) / q + 18 + m * q ^ a) ≤ q * ∑ d ∈ (m * q ^ a).divisors, d := by
          rw [e1]; omega
        exact Nat.le_of_mul_le_mul_left k1 hq.pos
      obtain ⟨V, hV, hVs⟩ := hP _ hs1lo hs1hi
      obtain ⟨T, hT, hTs⟩ := combine hm hq hqm (dvd_mul_right m _) hApos hU hV
      exact ⟨T, hT, by rw [hTs, hUs, hVs]; omega⟩
  intro t ht htle
  rw [hN] at htle ⊢
  rw [hσN] at htle
  rw [hσN] at hsN
  by_cases hh : 2 * t + q * (m * q ^ a) ≤ (∑ d ∈ m.divisors, d) + q * ∑ d ∈ (m * q ^ a).divisors, d
  · exact low t ht hh
  · obtain ⟨U, hU, hUs⟩ := low ((∑ d ∈ m.divisors, d) + q * (∑ d ∈ (m * q ^ a).divisors, d) - q * (m * q ^ a) - t)
      (by omega) (by omega)
    refine ⟨(q * (m * q ^ a)).properDivisors \ U, sdiff_subset, ?_⟩
    have := sum_sdiff (f := fun d : ℕ => d) hU
    omega

private lemma run_of {M lo hi : ℕ} {ds : List ℕ} (hM : 0 < M)
    (hok : (descB ds && ds.all (fun d => decide (M % d = 0)) &&
      containedB [(lo, hi)] (subsetSumIvs ds)) = true) :
    ∀ s, lo ≤ s → s ≤ hi → ∃ U ⊆ M.divisors, ∑ d ∈ U, d = s := by
  simp only [and_eq_true] at hok
  obtain ⟨⟨hnd, hdv⟩, hc⟩ := hok
  have hv : ValidIvs M.divisors (subsetSumIvs ds) := by
    refine validIvs_sub ?_ (validIvs_subsetSumIvs _ (nodup_of_descB hnd))
    intro d hd
    rw [mem_toFinset] at hd
    have h4 := of_decide_eq_true (all_eq_true.1 hdv d hd)
    exact Nat.mem_divisors.2 ⟨dvd_of_mod_eq_zero h4, hM.ne'⟩
  intro s h1 h2
  exact validIvs_contained hv hc _ (List.mem_singleton_self _) s h1 h2

private lemma run5 : ∀ s, 21 ≤ s → s ≤ 21 + 5 - 1 → ∃ U ⊆ (483 : ℕ).divisors, ∑ d ∈ U, d = s :=
  run_of (ds := [23, 21, 7, 3, 1]) (by norm_num) (by decide +kernel)

private lemma bp5 {m a : ℕ} (hqm : ¬ 5 ∣ m) (hm0 : 483 ∣ m) (ha : 1 ≤ a) (hA : 12075 ≤ m * 5 ^ a)
    (hP : PP (m * 5 ^ a)) (hr : 1971 * (m * 5 ^ a) ≤ 1000 * ∑ d ∈ (m * 5 ^ a).divisors, d) :
    PP (m * 5 ^ (a + 1)) ∧ 1971 * (m * 5 ^ (a + 1)) ≤ 1000 * ∑ d ∈ (m * 5 ^ (a + 1)).divisors, d := by
  have hm : 0 < m := Nat.pos_of_ne_zero (by rintro rfl; simp at hA)
  obtain ⟨k, rfl⟩ : ∃ k, a = k + 1 := ⟨a - 1, by omega⟩
  have hσA := sig_mul_pow (A := m) (q := 5) (by norm_num) hqm (k + 1)
  have hge := sigmaPE_pos 5 k
  have k1 : (∑ d ∈ m.divisors, d) * (5 + 1) ≤ ∑ d ∈ (m * 5 ^ (k + 1)).divisors, d := by
    rw [hσA, sigmaPE_succ_eq]; exact Nat.mul_le_mul_left _ (by omega)
  have hσN : ∑ d ∈ (m * 5 ^ (k + 1 + 1)).divisors, d =
      (∑ d ∈ m.divisors, d) + 5 * ∑ d ∈ (m * 5 ^ (k + 1)).divisors, d := by
    rw [sig_mul_pow (by norm_num) hqm (k + 1 + 1), sigmaPE_succ_eq, hσA]; ring
  have hN : m * 5 ^ (k + 1 + 1) = 5 * (m * 5 ^ (k + 1)) := by rw [pow_succ]; ring
  have hrun : ∀ s, 21 ≤ s → s ≤ 21 + 5 - 1 → ∃ U ⊆ m.divisors, ∑ d ∈ U, d = s := fun s h1 h2 => by
    obtain ⟨U, hU, hs⟩ := run5 s h1 h2
    exact ⟨U, hU.trans (Nat.divisors_subset_of_dvd hm.ne' hm0), hs⟩
  refine ⟨bump (by norm_num) hqm hm hP hrun (by omega) (by omega), ?_⟩
  rw [hσN, hN]; omega


private lemma run23 : ∀ s, 18 ≤ s → s ≤ 18 + 23 - 1 → ∃ U ⊆ (525 : ℕ).divisors, ∑ d ∈ U, d = s :=
  run_of (ds := [25, 21, 15, 7, 5, 3, 1]) (by norm_num) (by decide +kernel)

private lemma bp23 {m a : ℕ} (hqm : ¬ 23 ∣ m) (hm0 : 525 ∣ m) (ha : 1 ≤ a) (hA : 12075 ≤ m * 23 ^ a)
    (hP : PP (m * 23 ^ a)) (hr : 1971 * (m * 23 ^ a) ≤ 1000 * ∑ d ∈ (m * 23 ^ a).divisors, d) :
    PP (m * 23 ^ (a + 1)) ∧ 1971 * (m * 23 ^ (a + 1)) ≤ 1000 * ∑ d ∈ (m * 23 ^ (a + 1)).divisors, d := by
  have hm : 0 < m := Nat.pos_of_ne_zero (by rintro rfl; simp at hA)
  obtain ⟨k, rfl⟩ : ∃ k, a = k + 1 := ⟨a - 1, by omega⟩
  have hσA := sig_mul_pow (A := m) (q := 23) (by norm_num) hqm (k + 1)
  have hge := sigmaPE_pos 23 k
  have k1 : (∑ d ∈ m.divisors, d) * (23 + 1) ≤ ∑ d ∈ (m * 23 ^ (k + 1)).divisors, d := by
    rw [hσA, sigmaPE_succ_eq]; exact Nat.mul_le_mul_left _ (by omega)
  have hσN : ∑ d ∈ (m * 23 ^ (k + 1 + 1)).divisors, d =
      (∑ d ∈ m.divisors, d) + 23 * ∑ d ∈ (m * 23 ^ (k + 1)).divisors, d := by
    rw [sig_mul_pow (by norm_num) hqm (k + 1 + 1), sigmaPE_succ_eq, hσA]; ring
  have hN : m * 23 ^ (k + 1 + 1) = 23 * (m * 23 ^ (k + 1)) := by rw [pow_succ]; ring
  have hrun : ∀ s, 18 ≤ s → s ≤ 18 + 23 - 1 → ∃ U ⊆ m.divisors, ∑ d ∈ U, d = s := fun s h1 h2 => by
    obtain ⟨U, hU, hs⟩ := run23 s h1 h2
    exact ⟨U, hU.trans (Nat.divisors_subset_of_dvd hm.ne' hm0), hs⟩
  refine ⟨bump (by norm_num) hqm hm hP hrun (by omega) (by omega), ?_⟩
  rw [hσN, hN]; omega


private lemma ppS0 : PP (PF 2 1) ∧ 1971 * PF 2 1 ≤ 1000 * ∑ d ∈ (PF 2 1).divisors, d :=
  pp_of_baseOK (sigPF 2 1) (fs := [(3, 1), (5, 2), (7, 1), (23, 1)]) (by decide +kernel)

private lemma ppS1 {b1 : ℕ} (hb1 : 2 ≤ b1) : PP (PF b1 1) ∧ 1971 * PF b1 1 ≤ 1000 * ∑ d ∈ (PF b1 1).divisors, d := by
  induction b1, hb1 using Nat.le_induction with
  | base => exact ppS0 
  | succ n hn ih =>
    have e1 : ∀ x, PF x 1 = (3 ^ 1 * 7 ^ 1 * 23 ^ 1) * 5 ^ x := fun x => by unfold PF; ring
    rw [e1] at ih ⊢
    have hd : 483 ∣ 3 ^ 1 * 7 ^ 1 * 23 ^ 1 := by norm_num
    have hA : 12075 ≤ (3 ^ 1 * 7 ^ 1 * 23 ^ 1) * 5 ^ n := by rw [← e1]; exact P0_le hn (le_refl _)
    exact bp5 (ndvd_mul2 (by norm_num) (ndvd_mul2 (by norm_num) (ndvd_pow (by norm_num) (by norm_num) (by norm_num) : ¬ 5 ∣ 3 ^ 1) (ndvd_pow (by norm_num) (by norm_num) (by norm_num) : ¬ 5 ∣ 7 ^ 1)) (ndvd_pow (by norm_num) (by norm_num) (by norm_num) : ¬ 5 ∣ 23 ^ 1)) hd (by omega) hA ih.1 ih.2

private lemma ppS2 {b1 b3 : ℕ} (hb1 : 2 ≤ b1) (hb3 : 1 ≤ b3) : PP (PF b1 b3) ∧ 1971 * PF b1 b3 ≤ 1000 * ∑ d ∈ (PF b1 b3).divisors, d := by
  induction b3, hb3 using Nat.le_induction with
  | base => exact ppS1 hb1
  | succ n hn ih =>
    have e1 : ∀ x, PF b1 x = (3 ^ 1 * 5 ^ b1 * 7 ^ 1) * 23 ^ x := fun x => by unfold PF; ring
    rw [e1] at ih ⊢
    have hd : 525 ∣ 3 ^ 1 * 5 ^ b1 * 7 ^ 1 := by
      rw [show (525 : ℕ) = 3 ^ 1 * 5 ^ 2 * 7 ^ 1 by norm_num]
      exact (mul_dvd_mul (mul_dvd_mul (dvd_refl _) (pow_dvd_pow 5 hb1)) (dvd_refl _))
    have hA : 12075 ≤ (3 ^ 1 * 5 ^ b1 * 7 ^ 1) * 23 ^ n := by rw [← e1]; exact P0_le hb1 hn
    exact bp23 (ndvd_mul2 (by norm_num) (ndvd_mul2 (by norm_num) (ndvd_pow (by norm_num) (by norm_num) (by norm_num) : ¬ 23 ∣ 3 ^ 1) (ndvd_pow (by norm_num) (by norm_num) (by norm_num) : ¬ 23 ∣ 5 ^ b1)) (ndvd_pow (by norm_num) (by norm_num) (by norm_num) : ¬ 23 ∣ 7 ^ 1)) hd (by omega) hA ih.1 ih.2

private lemma qs_split {b1 b3 : ℕ} (lo a c : ℕ) (h1 : qsR b1 b3 lo a = true) (h2 : qsR b1 b3 (lo + 2 * a) c = true) : qsR b1 b3 lo (a + c) = true := by
  unfold qsR at *
  rw [← List.range'_append, List.all_append, h1, h2, Bool.and_self]

private lemma caseOK_of {b1 b3 q e : ℕ} (hk : 3 * q + 37 ≤ PF b1 b3) (h : gBB 2 (q + 2) ((10 ^ 21 - 1) / (PF b1 b3 * q ^ e)) (SF b1 b3 * sigmaPE q e) (PF b1 b3 * q ^ e) = true) : caseOK b1 b3 q e = true := by
  unfold caseOK
  simp only [h, decide_eq_true hk, Bool.or_true, Bool.and_true]

private def ckp1 (ν0 : _) (ν1 : _) (ν2 : _) (ν3 : _) (h : qsR ν0 ν1 ν2 ν3 = true := by decide +kernel) :
    PLift (qsR ν0 ν1 ν2 ν3 = true) := ⟨h⟩

private def QS2 := ckp1 2 1 99 500
private def QS3 := ckp1 2 1 1099 500
private def QS4 := ckp1 2 1 2099 500
private def QS5 := ckp1 2 1 3099 500
private def QS6 := ckp1 2 1 4099 500
private def QS7 := ckp1 2 1 5099 500
private def QS8 := ckp1 2 1 6099 500
private def QS9 := ckp1 2 1 7099 500
private def QS10 := ckp1 2 1 8099 500
private def QS11 := ckp1 2 1 9099 500
private def QS12 := ckp1 2 1 10099 500
private def QS13 := ckp1 2 1 11099 500
private def QS14 := ckp1 2 1 12099 500
private def QS15 := ckp1 2 1 13099 500
private def QS16 := ckp1 2 1 14099 500
private def QS17 := ckp1 2 1 15099 500
private def QS18 := ckp1 2 1 16099 431
private def X0 : PLift (boxOK 2 1 = true) := ⟨box_of (qs_split 99 500 7931 QS2.down (qs_split 1099 500 7431 QS3.down (qs_split 2099 500 6931 QS4.down (qs_split 3099 500 6431 QS5.down (qs_split 4099 500 5931 QS6.down (qs_split 5099 500 5431 QS7.down (qs_split 6099 500 4931 QS8.down (qs_split 7099 500 4431 QS9.down (qs_split 8099 500 3931 QS10.down (qs_split 9099 500 3431 QS11.down (qs_split 10099 500 2931 QS12.down (qs_split 11099 500 2431 QS13.down (qs_split 12099 500 1931 QS14.down (qs_split 13099 500 1431 QS15.down (qs_split 14099 500 931 QS16.down (qs_split 15099 500 431 QS17.down QS18.down))))))))))))))))⟩

private def QS20 := ckp1 2 2 99 1
private def ckp2 (ν0 : _) (ν1 : _) (ν2 : _) (ν3 : _) (h : caseOK ν0 ν1 ν2 ν3 = true := by decide +kernel) :
    PLift (caseOK ν0 ν1 ν2 ν3 = true) := ⟨h⟩

private def C21 := ckp2 2 2 101 1
private def ckp3 (ν0 : _) (ν1 : _) (ν2 : _) (ν3 : _) (ν4 : _) (ν5 : _) (ν6 : _) (h : qloop (gBB ν0) ν1 ν2 ν3 ν4 ν5 ν6 = true := by decide +kernel) :
    PLift (qloop (gBB ν0) ν1 ν2 ν3 ν4 ν5 ν6 = true) := ⟨h⟩

private def T22 := ckp3 0 1 92573 15277 838417203 2385134938816 1192723617225
private def ckp4 (ν0 : _) (ν1 : _) (ν2 : _) (ν3 : _) (ν4 : _) (ν5 : _) (ν6 : _) (h : segQ (gBB ν0) ν1 ν2 ν3 ν4 ν5 ν6 = true := by decide +kernel) :
    PLift (segQ (gBB ν0) ν1 ν2 ν3 ν4 ν5 ν6 = true) := ⟨h⟩

private def S23 := ckp4 0 1 838417203 2385134938816 1192723617225 1190 12897
private def S24 := ckp4 0 1 838417203 2385134938816 1192723617225 3144 6609
private def S25 := ckp4 0 1 838417203 2385134938816 1192723617225 3093 423
private lemma O26 : gBB 1 423 838417203 2385134938816 1192723617225 = true :=
  gBB_succ (k := 0) (qloop_seg (gBB 0) 1 838417203 2385134938816 1192723617225 3093 96907 423 S25.down (qloop_seg (gBB 0) 1 838417203 2385134938816 1192723617225 3144 93763 6609 S24.down (qloop_seg (gBB 0) 1 838417203 2385134938816 1192723617225 1190 92573 12897 S23.down T22.down)))

private def ckp5 (ν0 : _) (ν1 : _) (ν3 : _) (ν4 : _) (ν5 : _) (ν6 : _) (h : (gtest ν0 ν1 || gBB 1 ν3 ν4 ν5 ν6) = true := by decide +kernel) :
    PLift ((gtest ν0 ν1 || gBB 1 ν3 ν4 ν5 ν6) = true) := ⟨h⟩

private def H27 := ckp5 1004147461220064 502136642851725 423 1991489 1004147461220064 502136642851725
private def ckp6 (ν2 : _) (ν3 : _) (ν4 : _) (ν5 : _) (ν6 : _) (ν7 : _) (ν8 : _) (h : eloop (gBB 1) 2 ν2 ν3 ν4 ν5 ν6 ν7 ν8 = true := by decide +kernel) :
    PLift (eloop (gBB 1) 2 ν2 ν3 ν4 ν5 ν6 ν7 ν8 = true) := ⟨h⟩

private def E28 := ckp6 421 352973642778 5651978528 2833072725 98 74618461 74796124
private def T29 := ckp3 0 1 95131 10173 815181623 2452958681152 1226720489925
private def S30 := ckp4 0 1 815181623 2452958681152 1226720489925 1771 6631
private def S31 := ckp4 0 1 815181623 2452958681152 1226720489925 3098 435
private lemma O32 : gBB 1 435 815181623 2452958681152 1226720489925 = true :=
  gBB_succ (k := 0) (qloop_seg (gBB 0) 1 815181623 2452958681152 1226720489925 3098 96902 435 S31.down (qloop_seg (gBB 0) 1 815181623 2452958681152 1226720489925 1771 95131 6631 S30.down T29.down))

private def H33 := ckp5 1062136760917344 531169972137525 435 1882636 1062136760917344 531169972137525
private def E34 := ckp6 433 352973642778 5651978528 2833072725 98 81182737 81370660
private def T35 := ckp3 0 1 97081 6297 772371209 2588606165824 1294714235325
private def S36 := ckp4 0 1 772371209 2588606165824 1294714235325 2919 459
private lemma O37 : gBB 1 459 772371209 2588606165824 1294714235325 = true :=
  gBB_succ (k := 0) (qloop_seg (gBB 0) 1 772371209 2588606165824 1294714235325 2919 97081 459 S36.down T35.down)

private def H38 := ckp5 1182998669760096 591684405543525 459 1690090 1182998669760096 591684405543525
private def E39 := ckp6 457 352973642778 5651978528 2833072725 98 95443993 95653300
private def T40 := ckp3 0 1 97341 5783 762362079 2622518036992 1311712671675
private def S41 := ckp4 0 1 762362079 2622518036992 1311712671675 2659 465
private lemma O42 : gBB 1 465 762362079 2622518036992 1311712671675 = true :=
  gBB_succ (k := 0) (qloop_seg (gBB 0) 1 762362079 2622518036992 1311712671675 2659 97341 465 S41.down T40.down)

private def H43 := ckp5 1214231503105824 607322966985525 465 1646570 1214231503105824 607322966985525
private def E44 := ckp6 463 352973642778 5651978528 2833072725 98 99252847 99467680
private def T45 := ckp3 1 2 99453 1197 352973642778 5651978528 2833072725
private def S46 := ckp4 1 2 352973642778 5651978528 2833072725 130 937
private def S47 := ckp4 1 2 352973642778 5651978528 2833072725 75 787
private def S48 := ckp4 1 2 352973642778 5651978528 2833072725 30 727
private def S49 := ckp4 1 2 352973642778 5651978528 2833072725 33 661
private def S50 := ckp4 1 2 352973642778 5651978528 2833072725 24 613
private def S51 := ckp4 1 2 352973642778 5651978528 2833072725 10 593
private def S52 := ckp4 1 2 352973642778 5651978528 2833072725 11 571
private def S53 := ckp4 1 2 352973642778 5651978528 2833072725 12 547
private def S54 := ckp4 1 2 352973642778 5651978528 2833072725 3 541
private def S55 := ckp4 1 2 352973642778 5651978528 2833072725 19 503
private def S56 := ckp4 1 2 352973642778 5651978528 2833072725 8 487
private def S57 := ckp4 1 2 352973642778 5651978528 2833072725 11 465
private def S58 := ckp4 1 2 352973642778 5651978528 2833072725 2 459
private def S59 := ckp4 1 2 352973642778 5651978528 2833072725 11 435
private def S60 := ckp4 1 2 352973642778 5651978528 2833072725 5 423
private def S61 := ckp4 1 2 352973642778 5651978528 2833072725 159 103
private lemma O62 : gBB 2 103 352973642778 5651978528 2833072725 = true :=
  gBB_succ (k := 1) (qloop_seg (gBB 1) 2 352973642778 5651978528 2833072725 159 99841 103 S61.down (qloop_seg (gBB 1) 2 352973642778 5651978528 2833072725 1 99840 421 (seg_one1 (rec := (gBB 1)) (j := 2) (cap := 352973642778) (num := 5651978528) (den := 2833072725) (q := 421) (eloop_cons (rec := (gBB 1)) (j := 2) (q := 421) (cap := 352973642778) (num := 5651978528) (den := 2833072725) (n := 99) (pw := 421) (s := 422) (rec_ok (a := gtest 2385134938816 1192723617225) O26) (eloop_cons (rec := (gBB 1)) (j := 2) (q := 421) (cap := 352973642778) (num := 5651978528) (den := 2833072725) (n := 98) (pw := 177241) (s := 177663) H27.down E28.down))) (qloop_seg (gBB 1) 2 352973642778 5651978528 2833072725 5 99835 423 S60.down (qloop_seg (gBB 1) 2 352973642778 5651978528 2833072725 1 99834 433 (seg_one1 (rec := (gBB 1)) (j := 2) (cap := 352973642778) (num := 5651978528) (den := 2833072725) (q := 433) (eloop_cons (rec := (gBB 1)) (j := 2) (q := 433) (cap := 352973642778) (num := 5651978528) (den := 2833072725) (n := 99) (pw := 433) (s := 434) (rec_ok (a := gtest 2452958681152 1226720489925) O32) (eloop_cons (rec := (gBB 1)) (j := 2) (q := 433) (cap := 352973642778) (num := 5651978528) (den := 2833072725) (n := 98) (pw := 187489) (s := 187923) H33.down E34.down))) (qloop_seg (gBB 1) 2 352973642778 5651978528 2833072725 11 99823 435 S59.down (qloop_seg (gBB 1) 2 352973642778 5651978528 2833072725 1 99822 457 (seg_one1 (rec := (gBB 1)) (j := 2) (cap := 352973642778) (num := 5651978528) (den := 2833072725) (q := 457) (eloop_cons (rec := (gBB 1)) (j := 2) (q := 457) (cap := 352973642778) (num := 5651978528) (den := 2833072725) (n := 99) (pw := 457) (s := 458) (rec_ok (a := gtest 2588606165824 1294714235325) O37) (eloop_cons (rec := (gBB 1)) (j := 2) (q := 457) (cap := 352973642778) (num := 5651978528) (den := 2833072725) (n := 98) (pw := 208849) (s := 209307) H38.down E39.down))) (qloop_seg (gBB 1) 2 352973642778 5651978528 2833072725 2 99820 459 S58.down (qloop_seg (gBB 1) 2 352973642778 5651978528 2833072725 1 99819 463 (seg_one1 (rec := (gBB 1)) (j := 2) (cap := 352973642778) (num := 5651978528) (den := 2833072725) (q := 463) (eloop_cons (rec := (gBB 1)) (j := 2) (q := 463) (cap := 352973642778) (num := 5651978528) (den := 2833072725) (n := 99) (pw := 463) (s := 464) (rec_ok (a := gtest 2622518036992 1311712671675) O42) (eloop_cons (rec := (gBB 1)) (j := 2) (q := 463) (cap := 352973642778) (num := 5651978528) (den := 2833072725) (n := 98) (pw := 214369) (s := 214833) H43.down E44.down))) (qloop_seg (gBB 1) 2 352973642778 5651978528 2833072725 11 99808 465 S57.down (qloop_seg (gBB 1) 2 352973642778 5651978528 2833072725 8 99800 487 S56.down (qloop_seg (gBB 1) 2 352973642778 5651978528 2833072725 19 99781 503 S55.down (qloop_seg (gBB 1) 2 352973642778 5651978528 2833072725 3 99778 541 S54.down (qloop_seg (gBB 1) 2 352973642778 5651978528 2833072725 12 99766 547 S53.down (qloop_seg (gBB 1) 2 352973642778 5651978528 2833072725 11 99755 571 S52.down (qloop_seg (gBB 1) 2 352973642778 5651978528 2833072725 10 99745 593 S51.down (qloop_seg (gBB 1) 2 352973642778 5651978528 2833072725 24 99721 613 S50.down (qloop_seg (gBB 1) 2 352973642778 5651978528 2833072725 33 99688 661 S49.down (qloop_seg (gBB 1) 2 352973642778 5651978528 2833072725 30 99658 727 S48.down (qloop_seg (gBB 1) 2 352973642778 5651978528 2833072725 75 99583 787 S47.down (qloop_seg (gBB 1) 2 352973642778 5651978528 2833072725 130 99453 937 S46.down T45.down))))))))))))))))))))

private def C63 := ckp2 2 2 101 3
private def C64 := ckp2 2 2 101 4
private def C65 := ckp2 2 2 101 5
private lemma QH66 : qsR 2 2 101 1 = true := by
  have hE : ∀ e ∈ range' 1 5, caseOK 2 2 101 e = true := by
    intro e he
    rw [mem_range'_1] at he
    obtain ⟨h1, h2⟩ := he
    interval_cases e
    exacts [C21.down, (caseOK_of (q := 101) (e := 2) (by norm_num [PF]) O62), C63.down, C64.down, C65.down]
  show (smallDiv 101 || (range' 1 5).all (fun e => caseOK 2 2 101 e)) && true = true
  rw [all_eq_true.2 hE]
  simp

private def QS67 := ckp1 2 2 103 2
private def C68 := ckp2 2 2 107 1
private def T69 := ckp3 0 1 84754 30825 950144098 2104844420224 1052471936775
private def S70 := ckp4 0 1 950144098 2104844420224 1052471936775 2761 25303
private def S71 := ckp4 0 1 950144098 2104844420224 1052471936775 3131 19041
private def S72 := ckp4 0 1 950144098 2104844420224 1052471936775 3136 12769
private def S73 := ckp4 0 1 950144098 2104844420224 1052471936775 3144 6481
private def S74 := ckp4 0 1 950144098 2104844420224 1052471936775 3074 333
private lemma O75 : gBB 1 333 950144098 2104844420224 1052471936775 = true :=
  gBB_succ (k := 0) (qloop_seg (gBB 0) 1 950144098 2104844420224 1052471936775 3074 96926 333 S74.down (qloop_seg (gBB 0) 1 950144098 2104844420224 1052471936775 3144 93782 6481 S73.down (qloop_seg (gBB 0) 1 950144098 2104844420224 1052471936775 3136 90646 12769 S72.down (qloop_seg (gBB 0) 1 950144098 2104844420224 1052471936775 3131 87515 19041 S71.down (qloop_seg (gBB 0) 1 950144098 2104844420224 1052471936775 2761 84754 25303 S70.down T69.down)))))

private def H76 := ckp5 696709842986976 348368211072525 333 2870525 696709842986976 348368211072525
private def E77 := ckp6 331 314497696740 6339892832 3179673525 98 36264691 36374584
private def T78 := ckp3 0 1 90256 19827 933227586 2142883777216 1071549977925
private def S79 := ckp4 0 1 933227586 2142883777216 1071549977925 388 19051
private def S80 := ckp4 0 1 933227586 2142883777216 1071549977925 3137 12777
private def S81 := ckp4 0 1 933227586 2142883777216 1071549977925 3143 6491
private def S82 := ckp4 0 1 933227586 2142883777216 1071549977925 3076 339
private lemma O83 : gBB 1 339 933227586 2142883777216 1071549977925 = true :=
  gBB_succ (k := 0) (qloop_seg (gBB 0) 1 933227586 2142883777216 1071549977925 3076 96924 339 S82.down (qloop_seg (gBB 0) 1 933227586 2142883777216 1071549977925 3143 93781 6491 S81.down (qloop_seg (gBB 0) 1 933227586 2142883777216 1071549977925 3137 90644 12777 S80.down (qloop_seg (gBB 0) 1 933227586 2142883777216 1071549977925 388 90256 19051 S79.down T78.down))))

private def H84 := ckp5 722158172814624 361112342560725 339 2769221 722158172814624 361112342560725
private def E85 := ckp6 337 314497696740 6339892832 3179673525 98 38272753 38386660
private def T86 := ckp3 1 2 99565 979 314497696740 6339892832 3179673525
private def S87 := ckp4 1 2 314497696740 6339892832 3179673525 48 883
private def S88 := ckp4 1 2 314497696740 6339892832 3179673525 105 673
private def S89 := ckp4 1 2 314497696740 6339892832 3179673525 33 607
private def S90 := ckp4 1 2 314497696740 6339892832 3179673525 22 563
private def S91 := ckp4 1 2 314497696740 6339892832 3179673525 21 521
private def S92 := ckp4 1 2 314497696740 6339892832 3179673525 27 467
private def S93 := ckp4 1 2 314497696740 6339892832 3179673525 5 457
private def S94 := ckp4 1 2 314497696740 6339892832 3179673525 12 433
private def S95 := ckp4 1 2 314497696740 6339892832 3179673525 7 419
private def S96 := ckp4 1 2 314497696740 6339892832 3179673525 11 397
private def S97 := ckp4 1 2 314497696740 6339892832 3179673525 7 383
private def S98 := ckp4 1 2 314497696740 6339892832 3179673525 5 373
private def S99 := ckp4 1 2 314497696740 6339892832 3179673525 17 339
private def S100 := ckp4 1 2 314497696740 6339892832 3179673525 2 333
private def S101 := ckp4 1 2 314497696740 6339892832 3179673525 111 109
private lemma O102 : gBB 2 109 314497696740 6339892832 3179673525 = true :=
  gBB_succ (k := 1) (qloop_seg (gBB 1) 2 314497696740 6339892832 3179673525 111 99889 109 S101.down (qloop_seg (gBB 1) 2 314497696740 6339892832 3179673525 1 99888 331 (seg_one1 (rec := (gBB 1)) (j := 2) (cap := 314497696740) (num := 6339892832) (den := 3179673525) (q := 331) (eloop_cons (rec := (gBB 1)) (j := 2) (q := 331) (cap := 314497696740) (num := 6339892832) (den := 3179673525) (n := 99) (pw := 331) (s := 332) (rec_ok (a := gtest 2104844420224 1052471936775) O75) (eloop_cons (rec := (gBB 1)) (j := 2) (q := 331) (cap := 314497696740) (num := 6339892832) (den := 3179673525) (n := 98) (pw := 109561) (s := 109893) H76.down E77.down))) (qloop_seg (gBB 1) 2 314497696740 6339892832 3179673525 2 99886 333 S100.down (qloop_seg (gBB 1) 2 314497696740 6339892832 3179673525 1 99885 337 (seg_one1 (rec := (gBB 1)) (j := 2) (cap := 314497696740) (num := 6339892832) (den := 3179673525) (q := 337) (eloop_cons (rec := (gBB 1)) (j := 2) (q := 337) (cap := 314497696740) (num := 6339892832) (den := 3179673525) (n := 99) (pw := 337) (s := 338) (rec_ok (a := gtest 2142883777216 1071549977925) O83) (eloop_cons (rec := (gBB 1)) (j := 2) (q := 337) (cap := 314497696740) (num := 6339892832) (den := 3179673525) (n := 98) (pw := 113569) (s := 113907) H84.down E85.down))) (qloop_seg (gBB 1) 2 314497696740 6339892832 3179673525 17 99868 339 S99.down (qloop_seg (gBB 1) 2 314497696740 6339892832 3179673525 5 99863 373 S98.down (qloop_seg (gBB 1) 2 314497696740 6339892832 3179673525 7 99856 383 S97.down (qloop_seg (gBB 1) 2 314497696740 6339892832 3179673525 11 99845 397 S96.down (qloop_seg (gBB 1) 2 314497696740 6339892832 3179673525 7 99838 419 S95.down (qloop_seg (gBB 1) 2 314497696740 6339892832 3179673525 12 99826 433 S94.down (qloop_seg (gBB 1) 2 314497696740 6339892832 3179673525 5 99821 457 S93.down (qloop_seg (gBB 1) 2 314497696740 6339892832 3179673525 27 99794 467 S92.down (qloop_seg (gBB 1) 2 314497696740 6339892832 3179673525 21 99773 521 S91.down (qloop_seg (gBB 1) 2 314497696740 6339892832 3179673525 22 99751 563 S90.down (qloop_seg (gBB 1) 2 314497696740 6339892832 3179673525 33 99718 607 S89.down (qloop_seg (gBB 1) 2 314497696740 6339892832 3179673525 105 99613 673 S88.down (qloop_seg (gBB 1) 2 314497696740 6339892832 3179673525 48 99565 883 S87.down T86.down)))))))))))))))))

private def C103 := ckp2 2 2 107 3
private def C104 := ckp2 2 2 107 4
private def C105 := ckp2 2 2 107 5
private lemma QH106 : qsR 2 2 107 1 = true := by
  have hE : ∀ e ∈ range' 1 5, caseOK 2 2 107 e = true := by
    intro e he
    rw [mem_range'_1] at he
    obtain ⟨h1, h2⟩ := he
    interval_cases e
    exacts [C68.down, (caseOK_of (q := 107) (e := 2) (by norm_num [PF]) O102), C103.down, C104.down, C105.down]
  show (smallDiv 107 || (range' 1 5).all (fun e => caseOK 2 2 107 e)) && true = true
  rw [all_eq_true.2 hE]
  simp

private def QS107 := ckp1 2 2 109 2
private def C108 := ckp2 2 2 113 1
private def T109 := ckp3 0 1 84359 31567 996418315 2007114508672 1003594558575
private def S110 := ckp4 0 1 996418315 2007114508672 1003594558575 33 31501
private def S111 := ckp4 0 1 996418315 2007114508672 1003594558575 3129 25243
private def S112 := ckp4 0 1 996418315 2007114508672 1003594558575 3130 18983
private def S113 := ckp4 0 1 996418315 2007114508672 1003594558575 3137 12709
private def S114 := ckp4 0 1 996418315 2007114508672 1003594558575 3144 6421
private def S115 := ckp4 0 1 996418315 2007114508672 1003594558575 3068 285
private lemma O116 : gBB 1 285 996418315 2007114508672 1003594558575 = true :=
  gBB_succ (k := 0) (qloop_seg (gBB 0) 1 996418315 2007114508672 1003594558575 3068 96932 285 S115.down (qloop_seg (gBB 0) 1 996418315 2007114508672 1003594558575 3144 93788 6421 S114.down (qloop_seg (gBB 0) 1 996418315 2007114508672 1003594558575 3137 90651 12709 S113.down (qloop_seg (gBB 0) 1 996418315 2007114508672 1003594558575 3130 87521 18983 S112.down (qloop_seg (gBB 0) 1 996418315 2007114508672 1003594558575 3129 84392 25243 S111.down (qloop_seg (gBB 0) 1 996418315 2007114508672 1003594558575 33 84359 31501 S110.down T109.down))))))

private def H117 := ckp5 568020473258784 284017260076725 285 3520912 568020473258784 284017260076725
private def E118 := ckp6 283 281986383427 7067304608 3546270525 98 22665187 22745560
private def T119 := ckp3 0 1 96954 6401 918522421 2176729819264 1088705051175
private def S120 := ckp4 0 1 918522421 2176729819264 1088705051175 3046 309
private lemma O121 : gBB 1 309 918522421 2176729819264 1088705051175 = true :=
  gBB_succ (k := 0) (qloop_seg (gBB 0) 1 918522421 2176729819264 1088705051175 3046 96954 309 S120.down T119.down)

private def H122 := ckp5 668263121818656 334232450710725 309 2991929 668263121818656 334232450710725
private def E123 := ckp6 307 281986383427 7067304608 3546270525 98 28934443 29029000
private def T124 := ckp3 0 1 97489 5337 900914963 2219133646912 1109982674325
private def S125 := ckp4 0 1 900914963 2219133646912 1109982674325 2511 315
private lemma O126 : gBB 1 315 900914963 2219133646912 1109982674325 = true :=
  gBB_succ (k := 0) (qloop_seg (gBB 0) 1 900914963 2219133646912 1109982674325 2511 97489 315 S125.down T124.down)

private def H127 := ckp5 694595898788064 347424577063725 315 2878322 694595898788064 347424577063725
private def E128 := ckp6 313 281986383427 7067304608 3546270525 98 30664297 30762580
private def T129 := ckp3 1 2 99637 841 281986383427 7067304608 3546270525
private def S130 := ckp4 1 2 281986383427 7067304608 3546270525 75 691
private def S131 := ckp4 1 2 281986383427 7067304608 3546270525 52 587
private def S132 := ckp4 1 2 281986383427 7067304608 3546270525 32 523
private def S133 := ckp4 1 2 281986383427 7067304608 3546270525 28 467
private def S134 := ckp4 1 2 281986383427 7067304608 3546270525 12 443
private def S135 := ckp4 1 2 281986383427 7067304608 3546270525 12 419
private def S136 := ckp4 1 2 281986383427 7067304608 3546270525 18 383
private def S137 := ckp4 1 2 281986383427 7067304608 3546270525 15 353
private def S138 := ckp4 1 2 281986383427 7067304608 3546270525 8 337
private def S139 := ckp4 1 2 281986383427 7067304608 3546270525 11 315
private def S140 := ckp4 1 2 281986383427 7067304608 3546270525 2 309
private def S141 := ckp4 1 2 281986383427 7067304608 3546270525 11 285
private def S142 := ckp4 1 2 281986383427 7067304608 3546270525 84 115
private lemma O143 : gBB 2 115 281986383427 7067304608 3546270525 = true :=
  gBB_succ (k := 1) (qloop_seg (gBB 1) 2 281986383427 7067304608 3546270525 84 99916 115 S142.down (qloop_seg (gBB 1) 2 281986383427 7067304608 3546270525 1 99915 283 (seg_one1 (rec := (gBB 1)) (j := 2) (cap := 281986383427) (num := 7067304608) (den := 3546270525) (q := 283) (eloop_cons (rec := (gBB 1)) (j := 2) (q := 283) (cap := 281986383427) (num := 7067304608) (den := 3546270525) (n := 99) (pw := 283) (s := 284) (rec_ok (a := gtest 2007114508672 1003594558575) O116) (eloop_cons (rec := (gBB 1)) (j := 2) (q := 283) (cap := 281986383427) (num := 7067304608) (den := 3546270525) (n := 98) (pw := 80089) (s := 80373) H117.down E118.down))) (qloop_seg (gBB 1) 2 281986383427 7067304608 3546270525 11 99904 285 S141.down (qloop_seg (gBB 1) 2 281986383427 7067304608 3546270525 1 99903 307 (seg_one1 (rec := (gBB 1)) (j := 2) (cap := 281986383427) (num := 7067304608) (den := 3546270525) (q := 307) (eloop_cons (rec := (gBB 1)) (j := 2) (q := 307) (cap := 281986383427) (num := 7067304608) (den := 3546270525) (n := 99) (pw := 307) (s := 308) (rec_ok (a := gtest 2176729819264 1088705051175) O121) (eloop_cons (rec := (gBB 1)) (j := 2) (q := 307) (cap := 281986383427) (num := 7067304608) (den := 3546270525) (n := 98) (pw := 94249) (s := 94557) H122.down E123.down))) (qloop_seg (gBB 1) 2 281986383427 7067304608 3546270525 2 99901 309 S140.down (qloop_seg (gBB 1) 2 281986383427 7067304608 3546270525 1 99900 313 (seg_one1 (rec := (gBB 1)) (j := 2) (cap := 281986383427) (num := 7067304608) (den := 3546270525) (q := 313) (eloop_cons (rec := (gBB 1)) (j := 2) (q := 313) (cap := 281986383427) (num := 7067304608) (den := 3546270525) (n := 99) (pw := 313) (s := 314) (rec_ok (a := gtest 2219133646912 1109982674325) O126) (eloop_cons (rec := (gBB 1)) (j := 2) (q := 313) (cap := 281986383427) (num := 7067304608) (den := 3546270525) (n := 98) (pw := 97969) (s := 98283) H127.down E128.down))) (qloop_seg (gBB 1) 2 281986383427 7067304608 3546270525 11 99889 315 S139.down (qloop_seg (gBB 1) 2 281986383427 7067304608 3546270525 8 99881 337 S138.down (qloop_seg (gBB 1) 2 281986383427 7067304608 3546270525 15 99866 353 S137.down (qloop_seg (gBB 1) 2 281986383427 7067304608 3546270525 18 99848 383 S136.down (qloop_seg (gBB 1) 2 281986383427 7067304608 3546270525 12 99836 419 S135.down (qloop_seg (gBB 1) 2 281986383427 7067304608 3546270525 12 99824 443 S134.down (qloop_seg (gBB 1) 2 281986383427 7067304608 3546270525 28 99796 467 S133.down (qloop_seg (gBB 1) 2 281986383427 7067304608 3546270525 32 99764 523 S132.down (qloop_seg (gBB 1) 2 281986383427 7067304608 3546270525 52 99712 587 S131.down (qloop_seg (gBB 1) 2 281986383427 7067304608 3546270525 75 99637 691 S130.down T129.down))))))))))))))))

private def C144 := ckp2 2 2 113 3
private def C145 := ckp2 2 2 113 4
private def C146 := ckp2 2 2 113 5
private lemma QH147 : qsR 2 2 113 1 = true := by
  have hE : ∀ e ∈ range' 1 5, caseOK 2 2 113 e = true := by
    intro e he
    rw [mem_range'_1] at he
    obtain ⟨h1, h2⟩ := he
    interval_cases e
    exacts [C108.down, (caseOK_of (q := 113) (e := 2) (by norm_num [PF]) O143), C144.down, C145.down, C146.down]
  show (smallDiv 113 || (range' 1 5).all (fun e => caseOK 2 2 113 e)) && true = true
  rw [all_eq_true.2 hE]
  simp

private def QS148 := ckp1 2 2 115 6
private def T149 := ckp3 0 1 92722 14781 127138311852 15728771072 7865449725
private def S150 := ckp4 0 1 127138311852 15728771072 7865449725 1540 11701
private def S151 := ckp4 0 1 127138311852 15728771072 7865449725 3145 5411
private def S152 := ckp4 0 1 127138311852 15728771072 7865449725 2593 225
private lemma O153 : gBB 1 225 127138311852 15728771072 7865449725 = true :=
  gBB_succ (k := 0) (qloop_seg (gBB 0) 1 127138311852 15728771072 7865449725 2593 97407 225 S152.down (qloop_seg (gBB 0) 1 127138311852 15728771072 7865449725 3145 94262 5411 S151.down (qloop_seg (gBB 0) 1 127138311852 15728771072 7865449725 1540 92722 11701 S150.down T149.down)))

private def H154 := ckp5 3507586166784 1753995288675 225 570126958 3507586166784 1753995288675
private def H155 := ckp5 782191785410560 391140949374525 225 2556623 782191785410560 391140949374525
private def E156 := ckp6 223 28351843543186 70217728 35271075 97 2472973441 2484112961
private def H157 := ckp5 16009641984 8006534025 229 124897989177 16009641984 8006534025
private def T158 := ckp3 0 1 94977 10275 550211406 3634258948096 1817483223675
private def S159 := ckp4 0 1 550211406 3634258948096 1817483223675 1949 6377
private def S160 := ckp4 0 1 550211406 3634258948096 1817483223675 3074 229
private lemma O161 : gBB 1 229 550211406 3634258948096 1817483223675 = true :=
  gBB_succ (k := 0) (qloop_seg (gBB 0) 1 550211406 3634258948096 1817483223675 3074 96926 229 S160.down (qloop_seg (gBB 0) 1 550211406 3634258948096 1817483223675 1949 94977 6377 S159.down T158.down))

private def H162 := ckp5 824976851435520 412568691774225 229 2423838 824976851435520 412568691774225
private def E163 := ckp6 227 28351843543186 70217728 35271075 97 2655237841 2666986681
private def H164 := ckp5 16430948352 8218160475 235 121681731945 16430948352 8218160475
private def T165 := ckp3 0 1 96877 6481 522239192 3828481183744 1914831390675
private def S166 := ckp4 0 1 522239192 3828481183744 1914831390675 45 6391
private def S167 := ckp4 0 1 522239192 3828481183744 1914831390675 3078 235
private lemma O168 : gBB 1 235 522239192 3828481183744 1914831390675 = true :=
  gBB_succ (k := 0) (qloop_seg (gBB 0) 1 522239192 3828481183744 1914831390675 3078 96922 235 S167.down (qloop_seg (gBB 0) 1 522239192 3828481183744 1914831390675 45 96877 6391 S166.down T165.down))

private def H169 := ckp5 892036186030080 446155714027275 235 2241369 892036186030080 446155714027275
private def E170 := ckp6 233 28351843543186 70217728 35271075 97 2947295521 2959999381
private def H171 := ckp5 16992690176 8500329075 243 117642504328 16992690176 8500329075
private def H172 := ckp5 4095308550144 2048579307075 243 488143171 4095308550144 2048579307075
private def H173 := ckp5 986969430802432 493707613005075 243 2025490 986969430802432 493707613005075
private def E174 := ckp6 241 28351843543186 70217728 35271075 97 3373402561 3387458405
private def T175 := ckp3 1 2 99739 651 28351843543186 70217728 35271075
private def S176 := ckp4 1 2 28351843543186 70217728 35271075 40 571
private def S177 := ckp4 1 2 28351843543186 70217728 35271075 57 457
private def S178 := ckp4 1 2 28351843543186 70217728 35271075 30 397
private def S179 := ckp4 1 2 28351843543186 70217728 35271075 25 347
private def S180 := ckp4 1 2 28351843543186 70217728 35271075 15 317
private def S181 := ckp4 1 2 28351843543186 70217728 35271075 5 307
private def S182 := ckp4 1 2 28351843543186 70217728 35271075 12 283
private def S183 := ckp4 1 2 28351843543186 70217728 35271075 3 277
private def S184 := ckp4 1 2 28351843543186 70217728 35271075 3 271
private def S185 := ckp4 1 2 28351843543186 70217728 35271075 4 263
private def S186 := ckp4 1 2 28351843543186 70217728 35271075 3 257
private def S187 := ckp4 1 2 28351843543186 70217728 35271075 7 243
private def S188 := ckp4 1 2 28351843543186 70217728 35271075 3 235
private def S189 := ckp4 1 2 28351843543186 70217728 35271075 2 229
private def S190 := ckp4 1 2 28351843543186 70217728 35271075 1 225
private def S191 := ckp4 1 2 28351843543186 70217728 35271075 47 129
private lemma O192 : gBB 2 129 28351843543186 70217728 35271075 = true :=
  gBB_succ (k := 1) (qloop_seg (gBB 1) 2 28351843543186 70217728 35271075 47 99953 129 S191.down (qloop_seg (gBB 1) 2 28351843543186 70217728 35271075 1 99952 223 (seg_one1 (rec := (gBB 1)) (j := 2) (cap := 28351843543186) (num := 70217728) (den := 35271075) (q := 223) (eloop_cons (rec := (gBB 1)) (j := 2) (q := 223) (cap := 28351843543186) (num := 70217728) (den := 35271075) (n := 99) (pw := 223) (s := 224) (rec_ok (a := gtest 15728771072 7865449725) O153) (eloop_cons (rec := (gBB 1)) (j := 2) (q := 223) (cap := 28351843543186) (num := 70217728) (den := 35271075) (n := 98) (pw := 49729) (s := 49953) H154.down (eloop_cons (rec := (gBB 1)) (j := 2) (q := 223) (cap := 28351843543186) (num := 70217728) (den := 35271075) (n := 97) (pw := 11089567) (s := 11139520) H155.down E156.down)))) (qloop_seg (gBB 1) 2 28351843543186 70217728 35271075 1 99951 225 S190.down (qloop_seg (gBB 1) 2 28351843543186 70217728 35271075 1 99950 227 (seg_one1 (rec := (gBB 1)) (j := 2) (cap := 28351843543186) (num := 70217728) (den := 35271075) (q := 227) (eloop_cons (rec := (gBB 1)) (j := 2) (q := 227) (cap := 28351843543186) (num := 70217728) (den := 35271075) (n := 99) (pw := 227) (s := 228) H157.down (eloop_cons (rec := (gBB 1)) (j := 2) (q := 227) (cap := 28351843543186) (num := 70217728) (den := 35271075) (n := 98) (pw := 51529) (s := 51757) (rec_ok (a := gtest 3634258948096 1817483223675) O161) (eloop_cons (rec := (gBB 1)) (j := 2) (q := 227) (cap := 28351843543186) (num := 70217728) (den := 35271075) (n := 97) (pw := 11697083) (s := 11748840) H162.down E163.down)))) (qloop_seg (gBB 1) 2 28351843543186 70217728 35271075 2 99948 229 S189.down (qloop_seg (gBB 1) 2 28351843543186 70217728 35271075 1 99947 233 (seg_one1 (rec := (gBB 1)) (j := 2) (cap := 28351843543186) (num := 70217728) (den := 35271075) (q := 233) (eloop_cons (rec := (gBB 1)) (j := 2) (q := 233) (cap := 28351843543186) (num := 70217728) (den := 35271075) (n := 99) (pw := 233) (s := 234) H164.down (eloop_cons (rec := (gBB 1)) (j := 2) (q := 233) (cap := 28351843543186) (num := 70217728) (den := 35271075) (n := 98) (pw := 54289) (s := 54523) (rec_ok (a := gtest 3828481183744 1914831390675) O168) (eloop_cons (rec := (gBB 1)) (j := 2) (q := 233) (cap := 28351843543186) (num := 70217728) (den := 35271075) (n := 97) (pw := 12649337) (s := 12703860) H169.down E170.down)))) (qloop_seg (gBB 1) 2 28351843543186 70217728 35271075 3 99944 235 S188.down (qloop_seg (gBB 1) 2 28351843543186 70217728 35271075 1 99943 241 (seg_one1 (rec := (gBB 1)) (j := 2) (cap := 28351843543186) (num := 70217728) (den := 35271075) (q := 241) (eloop_cons (rec := (gBB 1)) (j := 2) (q := 241) (cap := 28351843543186) (num := 70217728) (den := 35271075) (n := 99) (pw := 241) (s := 242) H171.down (eloop_cons (rec := (gBB 1)) (j := 2) (q := 241) (cap := 28351843543186) (num := 70217728) (den := 35271075) (n := 98) (pw := 58081) (s := 58323) H172.down (eloop_cons (rec := (gBB 1)) (j := 2) (q := 241) (cap := 28351843543186) (num := 70217728) (den := 35271075) (n := 97) (pw := 13997521) (s := 14055844) H173.down E174.down)))) (qloop_seg (gBB 1) 2 28351843543186 70217728 35271075 7 99936 243 S187.down (qloop_seg (gBB 1) 2 28351843543186 70217728 35271075 3 99933 257 S186.down (qloop_seg (gBB 1) 2 28351843543186 70217728 35271075 4 99929 263 S185.down (qloop_seg (gBB 1) 2 28351843543186 70217728 35271075 3 99926 271 S184.down (qloop_seg (gBB 1) 2 28351843543186 70217728 35271075 3 99923 277 S183.down (qloop_seg (gBB 1) 2 28351843543186 70217728 35271075 12 99911 283 S182.down (qloop_seg (gBB 1) 2 28351843543186 70217728 35271075 5 99906 307 S181.down (qloop_seg (gBB 1) 2 28351843543186 70217728 35271075 15 99891 317 S180.down (qloop_seg (gBB 1) 2 28351843543186 70217728 35271075 25 99866 347 S179.down (qloop_seg (gBB 1) 2 28351843543186 70217728 35271075 30 99836 397 S178.down (qloop_seg (gBB 1) 2 28351843543186 70217728 35271075 57 99779 457 S177.down (qloop_seg (gBB 1) 2 28351843543186 70217728 35271075 40 99739 571 S176.down T175.down))))))))))))))))))))

private def C193 := ckp2 2 2 127 2
private def C194 := ckp2 2 2 127 3
private def C195 := ckp2 2 2 127 4
private def C196 := ckp2 2 2 127 5
private lemma QH197 : qsR 2 2 127 1 = true := by
  have hE : ∀ e ∈ range' 1 5, caseOK 2 2 127 e = true := by
    intro e he
    rw [mem_range'_1] at he
    obtain ⟨h1, h2⟩ := he
    interval_cases e
    exacts [(caseOK_of (q := 127) (e := 1) (by norm_num [PF]) O192), C193.down, C194.down, C195.down, C196.down]
  show (smallDiv 127 || (range' 1 5).all (fun e => caseOK 2 2 127 e)) && true = true
  rw [all_eq_true.2 hE]
  simp

private def QS198 := ckp1 2 2 129 1
private def C199 := ckp2 2 2 131 1
private def T200 := ckp3 0 1 84339 31535 994397395 2011143250816 1005634170975
private def S201 := ckp4 0 1 994397395 2011143250816 1005634170975 69 31397
private def S202 := ckp4 0 1 994397395 2011143250816 1005634170975 3127 25143
private def S203 := ckp4 0 1 994397395 2011143250816 1005634170975 3131 18881
private def S204 := ckp4 0 1 994397395 2011143250816 1005634170975 3135 12611
private def S205 := ckp4 0 1 994397395 2011143250816 1005634170975 3146 6319
private def S206 := ckp4 0 1 994397395 2011143250816 1005634170975 3053 213
private lemma O207 : gBB 1 213 994397395 2011143250816 1005634170975 = true :=
  gBB_succ (k := 0) (qloop_seg (gBB 0) 1 994397395 2011143250816 1005634170975 3053 96947 213 S206.down (qloop_seg (gBB 0) 1 994397395 2011143250816 1005634170975 3146 93801 6319 S205.down (qloop_seg (gBB 0) 1 994397395 2011143250816 1005634170975 3135 90666 12611 S204.down (qloop_seg (gBB 0) 1 994397395 2011143250816 1005634170975 3131 87535 18881 S203.down (qloop_seg (gBB 0) 1 994397395 2011143250816 1005634170975 3127 84408 25143 S202.down (qloop_seg (gBB 0) 1 994397395 2011143250816 1005634170975 69 84339 31397 S201.down T200.down))))))

private def H208 := ckp5 424360712446944 212188810075725 213 4712783 424360712446944 212188810075725
private def E209 := ckp6 211 209817850357 9486524768 4766038725 98 9393931 9438664
private def T210 := ckp3 0 1 96948 6329 940887221 2124981548032 1062826635675
private def S211 := ckp4 0 1 940887221 2124981548032 1062826635675 3052 225
private lemma O212 : gBB 1 225 940887221 2124981548032 1062826635675 = true :=
  gBB_succ (k := 0) (qloop_seg (gBB 0) 1 940887221 2124981548032 1062826635675 3052 96948 225 S211.down T210.down)

private def H213 := ckp5 473880371735904 237010339755525 225 4219225 473880371735904 237010339755525
private def E214 := ckp6 223 209817850357 9486524768 4766038725 98 11089567 11139520
private def T215 := ckp3 1 2 99754 625 209817850357 9486524768 4766038725
private def S216 := ckp4 1 2 209817850357 9486524768 4766038725 84 457
private def S217 := ckp4 1 2 209817850357 9486524768 4766038725 37 383
private def S218 := ckp4 1 2 209817850357 9486524768 4766038725 26 331
private def S219 := ckp4 1 2 209817850357 9486524768 4766038725 12 307
private def S220 := ckp4 1 2 209817850357 9486524768 4766038725 13 281
private def S221 := ckp4 1 2 209817850357 9486524768 4766038725 6 269
private def S222 := ckp4 1 2 209817850357 9486524768 4766038725 9 251
private def S223 := ckp4 1 2 209817850357 9486524768 4766038725 6 239
private def S224 := ckp4 1 2 209817850357 9486524768 4766038725 7 225
private def S225 := ckp4 1 2 209817850357 9486524768 4766038725 5 213
private def S226 := ckp4 1 2 209817850357 9486524768 4766038725 39 133
private lemma O227 : gBB 2 133 209817850357 9486524768 4766038725 = true :=
  gBB_succ (k := 1) (qloop_seg (gBB 1) 2 209817850357 9486524768 4766038725 39 99961 133 S226.down (qloop_seg (gBB 1) 2 209817850357 9486524768 4766038725 1 99960 211 (seg_one1 (rec := (gBB 1)) (j := 2) (cap := 209817850357) (num := 9486524768) (den := 4766038725) (q := 211) (eloop_cons (rec := (gBB 1)) (j := 2) (q := 211) (cap := 209817850357) (num := 9486524768) (den := 4766038725) (n := 99) (pw := 211) (s := 212) (rec_ok (a := gtest 2011143250816 1005634170975) O207) (eloop_cons (rec := (gBB 1)) (j := 2) (q := 211) (cap := 209817850357) (num := 9486524768) (den := 4766038725) (n := 98) (pw := 44521) (s := 44733) H208.down E209.down))) (qloop_seg (gBB 1) 2 209817850357 9486524768 4766038725 5 99955 213 S225.down (qloop_seg (gBB 1) 2 209817850357 9486524768 4766038725 1 99954 223 (seg_one1 (rec := (gBB 1)) (j := 2) (cap := 209817850357) (num := 9486524768) (den := 4766038725) (q := 223) (eloop_cons (rec := (gBB 1)) (j := 2) (q := 223) (cap := 209817850357) (num := 9486524768) (den := 4766038725) (n := 99) (pw := 223) (s := 224) (rec_ok (a := gtest 2124981548032 1062826635675) O212) (eloop_cons (rec := (gBB 1)) (j := 2) (q := 223) (cap := 209817850357) (num := 9486524768) (den := 4766038725) (n := 98) (pw := 49729) (s := 49953) H213.down E214.down))) (qloop_seg (gBB 1) 2 209817850357 9486524768 4766038725 7 99947 225 S224.down (qloop_seg (gBB 1) 2 209817850357 9486524768 4766038725 6 99941 239 S223.down (qloop_seg (gBB 1) 2 209817850357 9486524768 4766038725 9 99932 251 S222.down (qloop_seg (gBB 1) 2 209817850357 9486524768 4766038725 6 99926 269 S221.down (qloop_seg (gBB 1) 2 209817850357 9486524768 4766038725 13 99913 281 S220.down (qloop_seg (gBB 1) 2 209817850357 9486524768 4766038725 12 99901 307 S219.down (qloop_seg (gBB 1) 2 209817850357 9486524768 4766038725 26 99875 331 S218.down (qloop_seg (gBB 1) 2 209817850357 9486524768 4766038725 37 99838 383 S217.down (qloop_seg (gBB 1) 2 209817850357 9486524768 4766038725 84 99754 457 S216.down T215.down)))))))))))))

private def C228 := ckp2 2 2 131 3
private def C229 := ckp2 2 2 131 4
private def C230 := ckp2 2 2 131 5
private lemma QH231 : qsR 2 2 131 1 = true := by
  have hE : ∀ e ∈ range' 1 5, caseOK 2 2 131 e = true := by
    intro e he
    rw [mem_range'_1] at he
    obtain ⟨h1, h2⟩ := he
    interval_cases e
    exacts [C199.down, (caseOK_of (q := 131) (e := 2) (by norm_num [PF]) O227), C228.down, C229.down, C230.down]
  show (smallDiv 131 || (range' 1 5).all (fun e => caseOK 2 2 131 e)) && true = true
  rw [all_eq_true.2 hE]
  simp

private def QS232 := ckp1 2 2 133 2
private def C233 := ckp2 2 2 137 1
private def T234 := ckp3 1 2 99777 585 191842086951 10371926432 5212620525
private def S235 := ckp4 1 2 191842086951 10371926432 5212620525 61 463
private def S236 := ckp4 1 2 191842086951 10371926432 5212620525 45 373
private def S237 := ckp4 1 2 191842086951 10371926432 5212620525 30 313
private def S238 := ckp4 1 2 191842086951 10371926432 5212620525 16 281
private def S239 := ckp4 1 2 191842086951 10371926432 5212620525 9 263
private def S240 := ckp4 1 2 191842086951 10371926432 5212620525 11 241
private def S241 := ckp4 1 2 191842086951 10371926432 5212620525 4 233
private def S242 := ckp4 1 2 191842086951 10371926432 5212620525 5 223
private def S243 := ckp4 1 2 191842086951 10371926432 5212620525 6 211
private def S244 := ckp4 1 2 191842086951 10371926432 5212620525 36 139
private lemma O245 : gBB 2 139 191842086951 10371926432 5212620525 = true :=
  gBB_succ (k := 1) (qloop_seg (gBB 1) 2 191842086951 10371926432 5212620525 36 99964 139 S244.down (qloop_seg (gBB 1) 2 191842086951 10371926432 5212620525 6 99958 211 S243.down (qloop_seg (gBB 1) 2 191842086951 10371926432 5212620525 5 99953 223 S242.down (qloop_seg (gBB 1) 2 191842086951 10371926432 5212620525 4 99949 233 S241.down (qloop_seg (gBB 1) 2 191842086951 10371926432 5212620525 11 99938 241 S240.down (qloop_seg (gBB 1) 2 191842086951 10371926432 5212620525 9 99929 263 S239.down (qloop_seg (gBB 1) 2 191842086951 10371926432 5212620525 16 99913 281 S238.down (qloop_seg (gBB 1) 2 191842086951 10371926432 5212620525 30 99883 313 S237.down (qloop_seg (gBB 1) 2 191842086951 10371926432 5212620525 45 99838 373 S236.down (qloop_seg (gBB 1) 2 191842086951 10371926432 5212620525 61 99777 463 S235.down T234.down))))))))))

private def C246 := ckp2 2 2 137 3
private def C247 := ckp2 2 2 137 4
private def C248 := ckp2 2 2 137 5
private lemma QH249 : qsR 2 2 137 1 = true := by
  have hE : ∀ e ∈ range' 1 5, caseOK 2 2 137 e = true := by
    intro e he
    rw [mem_range'_1] at he
    obtain ⟨h1, h2⟩ := he
    interval_cases e
    exacts [C233.down, (caseOK_of (q := 137) (e := 2) (by norm_num [PF]) O245), C246.down, C247.down, C248.down]
  show (smallDiv 137 || (range' 1 5).all (fun e => caseOK 2 2 137 e)) && true = true
  rw [all_eq_true.2 hE]
  simp

private def QS250 := ckp1 2 2 139 5
private def C251 := ckp2 2 2 149 1
private def T252 := ckp3 0 1 95315 9553 896053442 2231542436032 1116004863225
private def S253 := ckp4 0 1 896053442 2231542436032 1116004863225 1631 6291
private def S254 := ckp4 0 1 896053442 2231542436032 1116004863225 3054 183
private lemma O255 : gBB 1 183 896053442 2231542436032 1116004863225 = true :=
  gBB_succ (k := 0) (qloop_seg (gBB 0) 1 896053442 2231542436032 1116004863225 3054 96946 183 S254.down (qloop_seg (gBB 0) 1 896053442 2231542436032 1116004863225 1631 95315 6291 S253.down T252.down))

private def H256 := ckp5 403921442143968 201996880243725 183 4950571 403921442143968 201996880243725
private def E257 := ckp6 181 162185673167 12261222176 6165772725 98 5929741 5962684
private def T258 := ckp3 1 2 99813 525 162185673167 12261222176 6165772725
private def S259 := ckp4 1 2 162185673167 12261222176 6165772725 83 359
private def S260 := ckp4 1 2 162185673167 12261222176 6165772725 33 293
private def S261 := ckp4 1 2 162185673167 12261222176 6165772725 15 263
private def S262 := ckp4 1 2 162185673167 12261222176 6165772725 12 239
private def S263 := ckp4 1 2 162185673167 12261222176 6165772725 8 223
private def S264 := ckp4 1 2 162185673167 12261222176 6165772725 13 197
private def S265 := ckp4 1 2 162185673167 12261222176 6165772725 2 193
private def S266 := ckp4 1 2 162185673167 12261222176 6165772725 5 183
private def S267 := ckp4 1 2 162185673167 12261222176 6165772725 15 151
private lemma O268 : gBB 2 151 162185673167 12261222176 6165772725 = true :=
  gBB_succ (k := 1) (qloop_seg (gBB 1) 2 162185673167 12261222176 6165772725 15 99985 151 S267.down (qloop_seg (gBB 1) 2 162185673167 12261222176 6165772725 1 99984 181 (seg_one1 (rec := (gBB 1)) (j := 2) (cap := 162185673167) (num := 12261222176) (den := 6165772725) (q := 181) (eloop_cons (rec := (gBB 1)) (j := 2) (q := 181) (cap := 162185673167) (num := 12261222176) (den := 6165772725) (n := 99) (pw := 181) (s := 182) (rec_ok (a := gtest 2231542436032 1116004863225) O255) (eloop_cons (rec := (gBB 1)) (j := 2) (q := 181) (cap := 162185673167) (num := 12261222176) (den := 6165772725) (n := 98) (pw := 32761) (s := 32943) H256.down E257.down))) (qloop_seg (gBB 1) 2 162185673167 12261222176 6165772725 5 99979 183 S266.down (qloop_seg (gBB 1) 2 162185673167 12261222176 6165772725 2 99977 193 S265.down (qloop_seg (gBB 1) 2 162185673167 12261222176 6165772725 13 99964 197 S264.down (qloop_seg (gBB 1) 2 162185673167 12261222176 6165772725 8 99956 223 S263.down (qloop_seg (gBB 1) 2 162185673167 12261222176 6165772725 12 99944 239 S262.down (qloop_seg (gBB 1) 2 162185673167 12261222176 6165772725 15 99929 263 S261.down (qloop_seg (gBB 1) 2 162185673167 12261222176 6165772725 33 99896 293 S260.down (qloop_seg (gBB 1) 2 162185673167 12261222176 6165772725 83 99813 359 S259.down T258.down))))))))))

private def C269 := ckp2 2 2 149 3
private def C270 := ckp2 2 2 149 4
private def C271 := ckp2 2 2 149 5
private lemma QH272 : qsR 2 2 149 1 = true := by
  have hE : ∀ e ∈ range' 1 5, caseOK 2 2 149 e = true := by
    intro e he
    rw [mem_range'_1] at he
    obtain ⟨h1, h2⟩ := he
    interval_cases e
    exacts [C251.down, (caseOK_of (q := 149) (e := 2) (by norm_num [PF]) O268), C269.down, C270.down, C271.down]
  show (smallDiv 149 || (range' 1 5).all (fun e => caseOK 2 2 149 e)) && true = true
  rw [all_eq_true.2 hE]
  simp

private def QS273 := ckp1 2 2 151 8
private def C274 := ckp2 2 2 167 1
private def T275 := ckp3 1 2 99852 465 129107681522 15391396832 7745472525
private def S276 := ckp4 1 2 129107681522 15391396832 7745472525 76 313
private def S277 := ckp4 1 2 129107681522 15391396832 7745472525 28 257
private def S278 := ckp4 1 2 129107681522 15391396832 7745472525 17 223
private def S279 := ckp4 1 2 129107681522 15391396832 7745472525 15 193
private def S280 := ckp4 1 2 129107681522 15391396832 7745472525 6 181
private def S281 := ckp4 1 2 129107681522 15391396832 7745472525 6 169
private lemma O282 : gBB 2 169 129107681522 15391396832 7745472525 = true :=
  gBB_succ (k := 1) (qloop_seg (gBB 1) 2 129107681522 15391396832 7745472525 6 99994 169 S281.down (qloop_seg (gBB 1) 2 129107681522 15391396832 7745472525 6 99988 181 S280.down (qloop_seg (gBB 1) 2 129107681522 15391396832 7745472525 15 99973 193 S279.down (qloop_seg (gBB 1) 2 129107681522 15391396832 7745472525 17 99956 223 S278.down (qloop_seg (gBB 1) 2 129107681522 15391396832 7745472525 28 99928 257 S277.down (qloop_seg (gBB 1) 2 129107681522 15391396832 7745472525 76 99852 313 S276.down T275.down))))))

private def C283 := ckp2 2 2 167 3
private def C284 := ckp2 2 2 167 4
private def C285 := ckp2 2 2 167 5
private lemma QH286 : qsR 2 2 167 1 = true := by
  have hE : ∀ e ∈ range' 1 5, caseOK 2 2 167 e = true := by
    intro e he
    rw [mem_range'_1] at he
    obtain ⟨h1, h2⟩ := he
    interval_cases e
    exacts [C274.down, (caseOK_of (q := 167) (e := 2) (by norm_num [PF]) O282), C283.down, C284.down, C285.down]
  show (smallDiv 167 || (range' 1 5).all (fun e => caseOK 2 2 167 e)) && true = true
  rw [all_eq_true.2 hE]
  simp

private def QS287 := ckp1 2 2 169 2
private def C288 := ckp2 2 2 173 1
private def T289 := ckp3 1 2 99862 451 120307532158 16513783328 8312031525
private def S290 := ckp4 1 2 120307532158 16513783328 8312031525 39 373
private def S291 := ckp4 1 2 120307532158 16513783328 8312031525 51 271
private def S292 := ckp4 1 2 120307532158 16513783328 8312031525 22 227
private def S293 := ckp4 1 2 120307532158 16513783328 8312031525 17 193
private def S294 := ckp4 1 2 120307532158 16513783328 8312031525 9 175
private lemma O295 : gBB 2 175 120307532158 16513783328 8312031525 = true :=
  gBB_succ (k := 1) (qloop_seg (gBB 1) 2 120307532158 16513783328 8312031525 9 99991 175 S294.down (qloop_seg (gBB 1) 2 120307532158 16513783328 8312031525 17 99974 193 S293.down (qloop_seg (gBB 1) 2 120307532158 16513783328 8312031525 22 99952 227 S292.down (qloop_seg (gBB 1) 2 120307532158 16513783328 8312031525 51 99901 271 S291.down (qloop_seg (gBB 1) 2 120307532158 16513783328 8312031525 39 99862 373 S290.down T289.down)))))

private def C296 := ckp2 2 2 173 3
private def C297 := ckp2 2 2 173 4
private def C298 := ckp2 2 2 173 5
private lemma QH299 : qsR 2 2 173 1 = true := by
  have hE : ∀ e ∈ range' 1 5, caseOK 2 2 173 e = true := by
    intro e he
    rw [mem_range'_1] at he
    obtain ⟨h1, h2⟩ := he
    interval_cases e
    exacts [C288.down, (caseOK_of (q := 173) (e := 2) (by norm_num [PF]) O295), C296.down, C297.down, C298.down]
  show (smallDiv 173 || (range' 1 5).all (fun e => caseOK 2 2 173 e)) && true = true
  rw [all_eq_true.2 hE]
  simp

private def QS300 := ckp1 2 2 175 2
private def C301 := ckp2 2 2 179 1
private def T302 := ckp3 1 2 99872 437 112377395524 17675667296 8898586725
private def S303 := ckp4 1 2 112377395524 17675667296 8898586725 50 337
private def S304 := ckp4 1 2 112377395524 17675667296 8898586725 40 257
private def S305 := ckp4 1 2 112377395524 17675667296 8898586725 23 211
private def S306 := ckp4 1 2 112377395524 17675667296 8898586725 15 181
private lemma O307 : gBB 2 181 112377395524 17675667296 8898586725 = true :=
  gBB_succ (k := 1) (qloop_seg (gBB 1) 2 112377395524 17675667296 8898586725 15 99985 181 S306.down (qloop_seg (gBB 1) 2 112377395524 17675667296 8898586725 23 99962 211 S305.down (qloop_seg (gBB 1) 2 112377395524 17675667296 8898586725 40 99922 257 S304.down (qloop_seg (gBB 1) 2 112377395524 17675667296 8898586725 50 99872 337 S303.down T302.down))))

private def C308 := ckp2 2 2 179 3
private def C309 := ckp2 2 2 179 4
private def C310 := ckp2 2 2 179 5
private lemma QH311 : qsR 2 2 179 1 = true := by
  have hE : ∀ e ∈ range' 1 5, caseOK 2 2 179 e = true := by
    intro e he
    rw [mem_range'_1] at he
    obtain ⟨h1, h2⟩ := he
    interval_cases e
    exacts [C301.down, (caseOK_of (q := 179) (e := 2) (by norm_num [PF]) O307), C308.down, C309.down, C310.down]
  show (smallDiv 179 || (range' 1 5).all (fun e => caseOK 2 2 179 e)) && true = true
  rw [all_eq_true.2 hE]
  simp

private def QS312 := ckp1 2 2 181 5
private def C313 := ckp2 2 2 191 1
private def T314 := ckp3 1 2 99889 415 98700258490 20117927648 10131685725
private def S315 := ckp4 1 2 98700258490 20117927648 10131685725 39 337
private def S316 := ckp4 1 2 98700258490 20117927648 10131685725 48 241
private def S317 := ckp4 1 2 98700258490 20117927648 10131685725 24 193
private lemma O318 : gBB 2 193 98700258490 20117927648 10131685725 = true :=
  gBB_succ (k := 1) (qloop_seg (gBB 1) 2 98700258490 20117927648 10131685725 24 99976 193 S317.down (qloop_seg (gBB 1) 2 98700258490 20117927648 10131685725 48 99928 241 S316.down (qloop_seg (gBB 1) 2 98700258490 20117927648 10131685725 39 99889 337 S315.down T314.down)))

private def C319 := ckp2 2 2 191 3
private def C320 := ckp2 2 2 191 4
private def C321 := ckp2 2 2 191 5
private lemma QH322 : qsR 2 2 191 1 = true := by
  have hE : ∀ e ∈ range' 1 5, caseOK 2 2 191 e = true := by
    intro e he
    rw [mem_range'_1] at he
    obtain ⟨h1, h2⟩ := he
    interval_cases e
    exacts [C313.down, (caseOK_of (q := 191) (e := 2) (by norm_num [PF]) O318), C319.down, C320.down, C321.down]
  show (smallDiv 191 || (range' 1 5).all (fun e => caseOK 2 2 191 e)) && true = true
  rw [all_eq_true.2 hE]
  simp

private def T323 := ckp3 1 2 99892 411 18656394455879 106423744 53600925
private def S324 := ckp4 1 2 18656394455879 106423744 53600925 59 293
private def S325 := ckp4 1 2 18656394455879 106423744 53600925 26 241
private def S326 := ckp4 1 2 18656394455879 106423744 53600925 23 195
private lemma O327 : gBB 2 195 18656394455879 106423744 53600925 = true :=
  gBB_succ (k := 1) (qloop_seg (gBB 1) 2 18656394455879 106423744 53600925 23 99977 195 S326.down (qloop_seg (gBB 1) 2 18656394455879 106423744 53600925 26 99951 241 S325.down (qloop_seg (gBB 1) 2 18656394455879 106423744 53600925 59 99892 293 S324.down T323.down)))

private def C328 := ckp2 2 2 193 2
private def C329 := ckp2 2 2 193 3
private def C330 := ckp2 2 2 193 4
private def C331 := ckp2 2 2 193 5
private lemma QH332 : qsR 2 2 193 1 = true := by
  have hE : ∀ e ∈ range' 1 5, caseOK 2 2 193 e = true := by
    intro e he
    rw [mem_range'_1] at he
    obtain ⟨h1, h2⟩ := he
    interval_cases e
    exacts [(caseOK_of (q := 193) (e := 1) (by norm_num [PF]) O327), C328.down, C329.down, C330.down, C331.down]
  show (smallDiv 193 || (range' 1 5).all (fun e => caseOK 2 2 193 e)) && true = true
  rw [all_eq_true.2 hE]
  simp

private def QS333 := ckp1 2 2 195 500
private def QS334 := ckp1 2 2 1195 500
private def QS335 := ckp1 2 2 2195 500
private def QS336 := ckp1 2 2 3195 500
private def QS337 := ckp1 2 2 4195 500
private def QS338 := ckp1 2 2 5195 500
private def QS339 := ckp1 2 2 6195 500
private def QS340 := ckp1 2 2 7195 275
private def X1 : PLift (boxOK 2 2 = true) := ⟨box_of (qs_cut 3823 (qs_split 99 1 3822 QS20.down (qs_split 101 1 3821 QH66 (qs_split 103 2 3819 QS67.down (qs_split 107 1 3818 QH106 (qs_split 109 2 3816 QS107.down (qs_split 113 1 3815 QH147 (qs_split 115 6 3809 QS148.down (qs_split 127 1 3808 QH197 (qs_split 129 1 3807 QS198.down (qs_split 131 1 3806 QH231 (qs_split 133 2 3804 QS232.down (qs_split 137 1 3803 QH249 (qs_split 139 5 3798 QS250.down (qs_split 149 1 3797 QH272 (qs_split 151 8 3789 QS273.down (qs_split 167 1 3788 QH286 (qs_split 169 2 3786 QS287.down (qs_split 173 1 3785 QH299 (qs_split 175 2 3783 QS300.down (qs_split 179 1 3782 QH311 (qs_split 181 5 3777 QS312.down (qs_split 191 1 3776 QH322 (qs_split 193 1 3775 QH332 (qs_split 195 500 3275 QS333.down (qs_split 1195 500 2775 QS334.down (qs_split 2195 500 2275 QS335.down (qs_split 3195 500 1775 QS336.down (qs_split 4195 500 1275 QS337.down (qs_split 5195 500 775 QS338.down (qs_split 6195 500 275 QS339.down QS340.down)))))))))))))))))))))))))))))) (by decide +kernel))⟩

private def QS342 := ckp1 2 3 99 500
private def QS343 := ckp1 2 3 1099 500
private def QS344 := ckp1 2 3 2099 500
private def QS345 := ckp1 2 3 3099 218
private def X2 : PLift (boxOK 2 3 = true) := ⟨box_of (qs_cut 1718 (qs_split 99 500 1218 QS342.down (qs_split 1099 500 718 QS343.down (qs_split 2099 500 218 QS344.down QS345.down))) (by decide +kernel))⟩

private def QS347 := ckp1 2 4 99 1
private def C348 := ckp2 2 4 101 1
private def T349 := ckp3 1 2 99614 875 667246961 2990141935136 1498695471525
private def S350 := ckp4 1 2 667246961 2990141935136 1498695471525 74 727
private def S351 := ckp4 1 2 667246961 2990141935136 1498695471525 93 541
private def S352 := ckp4 1 2 667246961 2990141935136 1498695471525 219 103
private lemma O353 : gBB 2 103 667246961 2990141935136 1498695471525 = true :=
  gBB_succ (k := 1) (qloop_seg (gBB 1) 2 667246961 2990141935136 1498695471525 219 99781 103 S352.down (qloop_seg (gBB 1) 2 667246961 2990141935136 1498695471525 93 99688 541 S351.down (qloop_seg (gBB 1) 2 667246961 2990141935136 1498695471525 74 99614 727 S350.down T349.down)))

private def C354 := ckp2 2 4 101 3
private def C355 := ckp2 2 4 101 4
private def C356 := ckp2 2 4 101 5
private lemma QH357 : qsR 2 4 101 1 = true := by
  have hE : ∀ e ∈ range' 1 5, caseOK 2 4 101 e = true := by
    intro e he
    rw [mem_range'_1] at he
    obtain ⟨h1, h2⟩ := he
    interval_cases e
    exacts [C348.down, (caseOK_of (q := 101) (e := 2) (by norm_num [PF]) O353), C354.down, C355.down, C356.down]
  show (smallDiv 101 || (range' 1 5).all (fun e => caseOK 2 4 101 e)) && true = true
  rw [all_eq_true.2 hE]
  simp

private def QS358 := ckp1 2 4 103 2
private def C359 := ckp2 2 4 107 1
private def T360 := ckp3 1 2 99634 841 594513604 3354078457184 1682047294725
private def S361 := ckp4 1 2 594513604 3354078457184 1682047294725 117 607
private def S362 := ckp4 1 2 594513604 3354078457184 1682047294725 75 457
private def S363 := ckp4 1 2 594513604 3354078457184 1682047294725 174 109
private lemma O364 : gBB 2 109 594513604 3354078457184 1682047294725 = true :=
  gBB_succ (k := 1) (qloop_seg (gBB 1) 2 594513604 3354078457184 1682047294725 174 99826 109 S363.down (qloop_seg (gBB 1) 2 594513604 3354078457184 1682047294725 75 99751 457 S362.down (qloop_seg (gBB 1) 2 594513604 3354078457184 1682047294725 117 99634 607 S361.down T360.down)))

private def C365 := ckp2 2 4 107 3
private def C366 := ckp2 2 4 107 4
private def C367 := ckp2 2 4 107 5
private lemma QH368 : qsR 2 4 107 1 = true := by
  have hE : ∀ e ∈ range' 1 5, caseOK 2 4 107 e = true := by
    intro e he
    rw [mem_range'_1] at he
    obtain ⟨h1, h2⟩ := he
    interval_cases e
    exacts [C359.down, (caseOK_of (q := 107) (e := 2) (by norm_num [PF]) O364), C365.down, C366.down, C367.down]
  show (smallDiv 107 || (range' 1 5).all (fun e => caseOK 2 4 107 e)) && true = true
  rw [all_eq_true.2 hE]
  simp

private def QS369 := ckp1 2 4 109 2
private def C370 := ckp2 2 4 113 1
private def T371 := ckp3 1 2 99652 811 533055545 3738910856096 1875977107725
private def S372 := ckp4 1 2 533055545 3738910856096 1875977107725 135 541
private def S373 := ckp4 1 2 533055545 3738910856096 1875977107725 72 397
private def S374 := ckp4 1 2 533055545 3738910856096 1875977107725 141 115
private lemma O375 : gBB 2 115 533055545 3738910856096 1875977107725 = true :=
  gBB_succ (k := 1) (qloop_seg (gBB 1) 2 533055545 3738910856096 1875977107725 141 99859 115 S374.down (qloop_seg (gBB 1) 2 533055545 3738910856096 1875977107725 72 99787 397 S373.down (qloop_seg (gBB 1) 2 533055545 3738910856096 1875977107725 135 99652 541 S372.down T371.down)))

private def C376 := ckp2 2 4 113 3
private def C377 := ckp2 2 4 113 4
private def C378 := ckp2 2 4 113 5
private lemma QH379 : qsR 2 4 113 1 = true := by
  have hE : ∀ e ∈ range' 1 5, caseOK 2 4 113 e = true := by
    intro e he
    rw [mem_range'_1] at he
    obtain ⟨h1, h2⟩ := he
    interval_cases e
    exacts [C370.down, (caseOK_of (q := 113) (e := 2) (by norm_num [PF]) O375), C376.down, C377.down, C378.down]
  show (smallDiv 113 || (range' 1 5).all (fun e => caseOK 2 4 113 e)) && true = true
  rw [all_eq_true.2 hE]
  simp

private def QS380 := ckp1 2 4 115 6
private def T381 := ckp3 0 1 92361 15503 240337073 8321202520064 4160822904525
private def S382 := ckp4 0 1 240337073 8321202520064 4160822904525 1398 12707
private def S383 := ckp4 0 1 240337073 8321202520064 4160822904525 3145 6417
private def S384 := ckp4 0 1 240337073 8321202520064 4160822904525 3096 225
private lemma O385 : gBB 1 225 240337073 8321202520064 4160822904525 = true :=
  gBB_succ (k := 0) (qloop_seg (gBB 0) 1 240337073 8321202520064 4160822904525 3096 96904 225 S384.down (qloop_seg (gBB 0) 1 240337073 8321202520064 4160822904525 3145 93759 6417 S383.down (qloop_seg (gBB 0) 1 240337073 8321202520064 4160822904525 1398 92361 12707 S382.down T381.down)))

private def H386 := ckp5 1855665310199808 927863507709075 225 1077744 1855665310199808 927863507709075
private def E387 := ckp6 223 53595167378 37148225536 18658398675 98 11089567 11139520
private def T388 := ckp3 1 2 99733 663 53595167378 37148225536 18658398675
private def S389 := ckp4 1 2 53595167378 37148225536 18658398675 115 433
private def S390 := ckp4 1 2 53595167378 37148225536 18658398675 48 337
private def S391 := ckp4 1 2 53595167378 37148225536 18658398675 15 307
private def S392 := ckp4 1 2 53595167378 37148225536 18658398675 15 277
private def S393 := ckp4 1 2 53595167378 37148225536 18658398675 13 251
private def S394 := ckp4 1 2 53595167378 37148225536 18658398675 5 241
private def S395 := ckp4 1 2 53595167378 37148225536 18658398675 8 225
private def S396 := ckp4 1 2 53595167378 37148225536 18658398675 47 129
private lemma O397 : gBB 2 129 53595167378 37148225536 18658398675 = true :=
  gBB_succ (k := 1) (qloop_seg (gBB 1) 2 53595167378 37148225536 18658398675 47 99953 129 S396.down (qloop_seg (gBB 1) 2 53595167378 37148225536 18658398675 1 99952 223 (seg_one1 (rec := (gBB 1)) (j := 2) (cap := 53595167378) (num := 37148225536) (den := 18658398675) (q := 223) (eloop_cons (rec := (gBB 1)) (j := 2) (q := 223) (cap := 53595167378) (num := 37148225536) (den := 18658398675) (n := 99) (pw := 223) (s := 224) (rec_ok (a := gtest 8321202520064 4160822904525) O385) (eloop_cons (rec := (gBB 1)) (j := 2) (q := 223) (cap := 53595167378) (num := 37148225536) (den := 18658398675) (n := 98) (pw := 49729) (s := 49953) H386.down E387.down))) (qloop_seg (gBB 1) 2 53595167378 37148225536 18658398675 8 99944 225 S395.down (qloop_seg (gBB 1) 2 53595167378 37148225536 18658398675 5 99939 241 S394.down (qloop_seg (gBB 1) 2 53595167378 37148225536 18658398675 13 99926 251 S393.down (qloop_seg (gBB 1) 2 53595167378 37148225536 18658398675 15 99911 277 S392.down (qloop_seg (gBB 1) 2 53595167378 37148225536 18658398675 15 99896 307 S391.down (qloop_seg (gBB 1) 2 53595167378 37148225536 18658398675 48 99848 337 S390.down (qloop_seg (gBB 1) 2 53595167378 37148225536 18658398675 115 99733 433 S389.down T388.down)))))))))

private def C398 := ckp2 2 4 127 2
private def C399 := ckp2 2 4 127 3
private def C400 := ckp2 2 4 127 4
private def C401 := ckp2 2 4 127 5
private lemma QH402 : qsR 2 4 127 1 = true := by
  have hE : ∀ e ∈ range' 1 5, caseOK 2 4 127 e = true := by
    intro e he
    rw [mem_range'_1] at he
    obtain ⟨h1, h2⟩ := he
    interval_cases e
    exacts [(caseOK_of (q := 127) (e := 1) (by norm_num [PF]) O397), C398.down, C399.down, C400.down, C401.down]
  show (smallDiv 127 || (range' 1 5).all (fun e => caseOK 2 4 127 e)) && true = true
  rw [all_eq_true.2 hE]
  simp

private def QS403 := ckp1 2 4 129 1
private def C404 := ckp2 2 4 131 1
private def T405 := ckp3 1 2 99748 637 396631097 5018783314016 2521234485525
private def S406 := ckp4 1 2 396631097 5018783314016 2521234485525 120 397
private def S407 := ckp4 1 2 396631097 5018783314016 2521234485525 57 283
private def S408 := ckp4 1 2 396631097 5018783314016 2521234485525 75 133
private lemma O409 : gBB 2 133 396631097 5018783314016 2521234485525 = true :=
  gBB_succ (k := 1) (qloop_seg (gBB 1) 2 396631097 5018783314016 2521234485525 75 99925 133 S408.down (qloop_seg (gBB 1) 2 396631097 5018783314016 2521234485525 57 99868 283 S407.down (qloop_seg (gBB 1) 2 396631097 5018783314016 2521234485525 120 99748 397 S406.down T405.down)))

private def C410 := ckp2 2 4 131 3
private def C411 := ckp2 2 4 131 4
private def C412 := ckp2 2 4 131 5
private lemma QH413 : qsR 2 4 131 1 = true := by
  have hE : ∀ e ∈ range' 1 5, caseOK 2 4 131 e = true := by
    intro e he
    rw [mem_range'_1] at he
    obtain ⟨h1, h2⟩ := he
    interval_cases e
    exacts [C404.down, (caseOK_of (q := 131) (e := 2) (by norm_num [PF]) O409), C410.down, C411.down, C412.down]
  show (smallDiv 131 || (range' 1 5).all (fun e => caseOK 2 4 131 e)) && true = true
  rw [all_eq_true.2 hE]
  simp

private def QS414 := ckp1 2 4 133 2
private def C415 := ckp2 2 4 137 1
private def T416 := ckp3 1 2 99772 595 362650447 5487199220384 2757476257725
private def S417 := ckp4 1 2 362650447 5487199220384 2757476257725 111 373
private def S418 := ckp4 1 2 362650447 5487199220384 2757476257725 48 277
private def S419 := ckp4 1 2 362650447 5487199220384 2757476257725 69 139
private lemma O420 : gBB 2 139 362650447 5487199220384 2757476257725 = true :=
  gBB_succ (k := 1) (qloop_seg (gBB 1) 2 362650447 5487199220384 2757476257725 69 99931 139 S419.down (qloop_seg (gBB 1) 2 362650447 5487199220384 2757476257725 48 99883 277 S418.down (qloop_seg (gBB 1) 2 362650447 5487199220384 2757476257725 111 99772 373 S417.down T416.down)))

private def C421 := ckp2 2 4 137 3
private def C422 := ckp2 2 4 137 4
private def C423 := ckp2 2 4 137 5
private lemma QH424 : qsR 2 4 137 1 = true := by
  have hE : ∀ e ∈ range' 1 5, caseOK 2 4 137 e = true := by
    intro e he
    rw [mem_range'_1] at he
    obtain ⟨h1, h2⟩ := he
    interval_cases e
    exacts [C415.down, (caseOK_of (q := 137) (e := 2) (by norm_num [PF]) O420), C421.down, C422.down, C423.down]
  show (smallDiv 137 || (range' 1 5).all (fun e => caseOK 2 4 137 e)) && true = true
  rw [all_eq_true.2 hE]
  simp

private def QS425 := ckp1 2 4 139 5
private def C426 := ckp2 2 4 149 1
private def T427 := ckp3 1 2 99810 531 306589174 6486718663712 3261693771525
private def S428 := ckp4 1 2 306589174 6486718663712 3261693771525 97 337
private def S429 := ckp4 1 2 306589174 6486718663712 3261693771525 48 241
private def S430 := ckp4 1 2 306589174 6486718663712 3261693771525 45 151
private lemma O431 : gBB 2 151 306589174 6486718663712 3261693771525 = true :=
  gBB_succ (k := 1) (qloop_seg (gBB 1) 2 306589174 6486718663712 3261693771525 45 99955 151 S430.down (qloop_seg (gBB 1) 2 306589174 6486718663712 3261693771525 48 99907 241 S429.down (qloop_seg (gBB 1) 2 306589174 6486718663712 3261693771525 97 99810 337 S428.down T427.down)))

private def C432 := ckp2 2 4 149 3
private def C433 := ckp2 2 4 149 4
private def C434 := ckp2 2 4 149 5
private lemma QH435 : qsR 2 4 149 1 = true := by
  have hE : ∀ e ∈ range' 1 5, caseOK 2 4 149 e = true := by
    intro e he
    rw [mem_range'_1] at he
    obtain ⟨h1, h2⟩ := he
    interval_cases e
    exacts [C426.down, (caseOK_of (q := 149) (e := 2) (by norm_num [PF]) O431), C432.down, C433.down, C434.down]
  show (smallDiv 149 || (range' 1 5).all (fun e => caseOK 2 4 149 e)) && true = true
  rw [all_eq_true.2 hE]
  simp

private def QS436 := ckp1 2 4 151 8
private def C437 := ckp2 2 4 167 1
private def T438 := ckp3 1 2 99849 471 244059889 8142716905184 4097354965725
private def S439 := ckp4 1 2 244059889 8142716905184 4097354965725 100 271
private def S440 := ckp4 1 2 244059889 8142716905184 4097354965725 51 169
private lemma O441 : gBB 2 169 244059889 8142716905184 4097354965725 = true :=
  gBB_succ (k := 1) (qloop_seg (gBB 1) 2 244059889 8142716905184 4097354965725 51 99949 169 S440.down (qloop_seg (gBB 1) 2 244059889 8142716905184 4097354965725 100 99849 271 S439.down T438.down))

private def C442 := ckp2 2 4 167 3
private def C443 := ckp2 2 4 167 4
private def C444 := ckp2 2 4 167 5
private lemma QH445 : qsR 2 4 167 1 = true := by
  have hE : ∀ e ∈ range' 1 5, caseOK 2 4 167 e = true := by
    intro e he
    rw [mem_range'_1] at he
    obtain ⟨h1, h2⟩ := he
    interval_cases e
    exacts [C437.down, (caseOK_of (q := 167) (e := 2) (by norm_num [PF]) O441), C442.down, C443.down, C444.down]
  show (smallDiv 167 || (range' 1 5).all (fun e => caseOK 2 4 167 e)) && true = true
  rw [all_eq_true.2 hE]
  simp

private def QS446 := ckp1 2 4 169 2
private def C447 := ckp2 2 4 173 1
private def T448 := ckp3 1 2 99860 455 227424446 8736508072736 4397064676725
private def S449 := ckp4 1 2 227424446 8736508072736 4397064676725 89 277
private def S450 := ckp4 1 2 227424446 8736508072736 4397064676725 51 175
private lemma O451 : gBB 2 175 227424446 8736508072736 4397064676725 = true :=
  gBB_succ (k := 1) (qloop_seg (gBB 1) 2 227424446 8736508072736 4397064676725 51 99949 175 S450.down (qloop_seg (gBB 1) 2 227424446 8736508072736 4397064676725 89 99860 277 S449.down T448.down))

private def C452 := ckp2 2 4 173 3
private def C453 := ckp2 2 4 173 4
private def C454 := ckp2 2 4 173 5
private lemma QH455 : qsR 2 4 173 1 = true := by
  have hE : ∀ e ∈ range' 1 5, caseOK 2 4 173 e = true := by
    intro e he
    rw [mem_range'_1] at he
    obtain ⟨h1, h2⟩ := he
    interval_cases e
    exacts [C447.down, (caseOK_of (q := 173) (e := 2) (by norm_num [PF]) O451), C452.down, C453.down, C454.down]
  show (smallDiv 173 || (range' 1 5).all (fun e => caseOK 2 4 173 e)) && true = true
  rw [all_eq_true.2 hE]
  simp

private def QS456 := ckp1 2 4 175 2
private def C457 := ckp2 2 4 179 1
private def T458 := ckp3 1 2 99869 443 212433639 9351195117152 4707352377525
private def S459 := ckp4 1 2 212433639 9351195117152 4707352377525 80 283
private def S460 := ckp4 1 2 212433639 9351195117152 4707352377525 51 181
private lemma O461 : gBB 2 181 212433639 9351195117152 4707352377525 = true :=
  gBB_succ (k := 1) (qloop_seg (gBB 1) 2 212433639 9351195117152 4707352377525 51 99949 181 S460.down (qloop_seg (gBB 1) 2 212433639 9351195117152 4707352377525 80 99869 283 S459.down T458.down))

private def C462 := ckp2 2 4 179 3
private def C463 := ckp2 2 4 179 4
private def C464 := ckp2 2 4 179 5
private lemma QH465 : qsR 2 4 179 1 = true := by
  have hE : ∀ e ∈ range' 1 5, caseOK 2 4 179 e = true := by
    intro e he
    rw [mem_range'_1] at he
    obtain ⟨h1, h2⟩ := he
    interval_cases e
    exacts [C457.down, (caseOK_of (q := 179) (e := 2) (by norm_num [PF]) O461), C462.down, C463.down, C464.down]
  show (smallDiv 179 || (range' 1 5).all (fun e => caseOK 2 4 179 e)) && true = true
  rw [all_eq_true.2 hE]
  simp

private def QS466 := ckp1 2 4 181 6
private def T467 := ckp3 1 2 99889 417 35267286306 56302779328 28354889325
private def S468 := ckp4 1 2 35267286306 56302779328 28354889325 77 263
private def S469 := ckp4 1 2 35267286306 56302779328 28354889325 34 195
private lemma O470 : gBB 2 195 35267286306 56302779328 28354889325 = true :=
  gBB_succ (k := 1) (qloop_seg (gBB 1) 2 35267286306 56302779328 28354889325 34 99966 195 S469.down (qloop_seg (gBB 1) 2 35267286306 56302779328 28354889325 77 99889 263 S468.down T467.down))

private def C471 := ckp2 2 4 193 2
private def C472 := ckp2 2 4 193 3
private def C473 := ckp2 2 4 193 4
private def C474 := ckp2 2 4 193 5
private lemma QH475 : qsR 2 4 193 1 = true := by
  have hE : ∀ e ∈ range' 1 5, caseOK 2 4 193 e = true := by
    intro e he
    rw [mem_range'_1] at he
    obtain ⟨h1, h2⟩ := he
    interval_cases e
    exacts [(caseOK_of (q := 193) (e := 1) (by norm_num [PF]) O470), C471.down, C472.down, C473.down, C474.down]
  show (smallDiv 193 || (range' 1 5).all (fun e => caseOK 2 4 193 e)) && true = true
  rw [all_eq_true.2 hE]
  simp

private def QS476 := ckp1 2 4 195 500
private def QS477 := ckp1 2 4 1195 209
private def X3 : PLift (boxOK 2 4 = true) := ⟨box_of (qs_cut 757 (qs_split 99 1 756 QS347.down (qs_split 101 1 755 QH357 (qs_split 103 2 753 QS358.down (qs_split 107 1 752 QH368 (qs_split 109 2 750 QS369.down (qs_split 113 1 749 QH379 (qs_split 115 6 743 QS380.down (qs_split 127 1 742 QH402 (qs_split 129 1 741 QS403.down (qs_split 131 1 740 QH413 (qs_split 133 2 738 QS414.down (qs_split 137 1 737 QH424 (qs_split 139 5 732 QS425.down (qs_split 149 1 731 QH435 (qs_split 151 8 723 QS436.down (qs_split 167 1 722 QH445 (qs_split 169 2 720 QS446.down (qs_split 173 1 719 QH455 (qs_split 175 2 717 QS456.down (qs_split 179 1 716 QH465 (qs_split 181 6 710 QS466.down (qs_split 193 1 709 QH475 (qs_split 195 500 209 QS476.down QS477.down))))))))))))))))))))))) (by decide +kernel))⟩

private def X4 : PLift (boxOK 2 5 = true) := ⟨box_of (qs_cut 318 (by decide +kernel) (by decide +kernel))⟩
private def QS479 := ckp1 2 6 99 47
private def QS480 := ckp1 2 6 193 71
private def X5 : PLift (boxOK 2 6 = true) := ⟨box_of (qs_cut 118 (qs_split 99 47 71 QS479.down QS480.down) (by decide +kernel))⟩

private def X6 : PLift (boxOK 2 7 = true) := ⟨box_of (qs_cut 26 (by decide +kernel) (by decide +kernel))⟩
private def QS482 := ckp1 3 1 99 500
private def QS483 := ckp1 3 1 1099 500
private def QS484 := ckp1 3 1 2099 500
private def QS485 := ckp1 3 1 3099 500
private def QS486 := ckp1 3 1 4099 500
private def QS487 := ckp1 3 1 5099 500
private def QS488 := ckp1 3 1 6099 500
private def QS489 := ckp1 3 1 7099 500
private def QS490 := ckp1 3 1 8099 500
private def QS491 := ckp1 3 1 9099 500
private def QS492 := ckp1 3 1 10099 500
private def QS493 := ckp1 3 1 11099 122
private def X7 : PLift (boxOK 3 1 = true) := ⟨box_of (qs_cut 5622 (qs_split 99 500 5122 QS482.down (qs_split 1099 500 4622 QS483.down (qs_split 2099 500 4122 QS484.down (qs_split 3099 500 3622 QS485.down (qs_split 4099 500 3122 QS486.down (qs_split 5099 500 2622 QS487.down (qs_split 6099 500 2122 QS488.down (qs_split 7099 500 1622 QS489.down (qs_split 8099 500 1122 QS490.down (qs_split 9099 500 622 QS491.down (qs_split 10099 500 122 QS492.down QS493.down))))))))))) (by decide +kernel))⟩

private def QS495 := ckp1 3 2 99 500
private def QS496 := ckp1 3 2 1099 500
private def QS497 := ckp1 3 2 2099 500
private def QS498 := ckp1 3 2 3099 500
private def QS499 := ckp1 3 2 4099 500
private def QS500 := ckp1 3 2 5099 40
private def X8 : PLift (boxOK 3 2 = true) := ⟨box_of (qs_cut 2540 (qs_split 99 500 2040 QS495.down (qs_split 1099 500 1540 QS496.down (qs_split 2099 500 1040 QS497.down (qs_split 3099 500 540 QS498.down (qs_split 4099 500 40 QS499.down QS500.down))))) (by decide +kernel))⟩

private def QS502 := ckp1 3 3 99 500
private def QS503 := ckp1 3 3 1099 500
private def QS504 := ckp1 3 3 2099 132
private def X9 : PLift (boxOK 3 3 = true) := ⟨box_of (qs_cut 1132 (qs_split 99 500 632 QS502.down (qs_split 1099 500 132 QS503.down QS504.down)) (by decide +kernel))⟩

private def X10 : PLift (boxOK 3 4 = true) := ⟨box_of (qs_cut 490 (by decide +kernel) (by decide +kernel))⟩
private def X11 : PLift (boxOK 3 5 = true) := ⟨box_of (qs_cut 196 (by decide +kernel) (by decide +kernel))⟩
private def X12 : PLift (boxOK 3 6 = true) := ⟨box_of (qs_cut 62 (by decide +kernel) (by decide +kernel))⟩
private def X13 : PLift (boxOK 3 7 = true) := ⟨box_of (qs_cut 1 (by decide +kernel) (by decide +kernel))⟩
private def QS506 := ckp1 4 1 99 500
private def QS507 := ckp1 4 1 1099 500
private def QS508 := ckp1 4 1 2099 500
private def QS509 := ckp1 4 1 3099 500
private def QS510 := ckp1 4 1 4099 500
private def QS511 := ckp1 4 1 5099 500
private def QS512 := ckp1 4 1 6099 500
private def QS513 := ckp1 4 1 7099 243
private def X14 : PLift (boxOK 4 1 = true) := ⟨box_of (qs_cut 3743 (qs_split 99 500 3243 QS506.down (qs_split 1099 500 2743 QS507.down (qs_split 2099 500 2243 QS508.down (qs_split 3099 500 1743 QS509.down (qs_split 4099 500 1243 QS510.down (qs_split 5099 500 743 QS511.down (qs_split 6099 500 243 QS512.down QS513.down))))))) (by decide +kernel))⟩

private def QS515 := ckp1 4 2 99 7
private def QS516 := ckp1 4 2 113 7
private def T517 := ckp3 1 2 94850 10429 1134073741727 1769033728 881776875
private def S518 := ckp4 1 2 1134073741727 1769033728 881776875 2134 6161
private def S519 := ckp4 1 2 1134073741727 1769033728 881776875 3016 129
private lemma O520 : gBB 2 129 1134073741727 1769033728 881776875 = true :=
  gBB_succ (k := 1) (qloop_seg (gBB 1) 2 1134073741727 1769033728 881776875 3016 96984 129 S519.down (qloop_seg (gBB 1) 2 1134073741727 1769033728 881776875 2134 94850 6161 S518.down T517.down))

private def C521 := ckp2 4 2 127 2
private def C522 := ckp2 4 2 127 3
private def C523 := ckp2 4 2 127 4
private def C524 := ckp2 4 2 127 5
private lemma QH525 : qsR 4 2 127 1 = true := by
  have hE : ∀ e ∈ range' 1 5, caseOK 4 2 127 e = true := by
    intro e he
    rw [mem_range'_1] at he
    obtain ⟨h1, h2⟩ := he
    interval_cases e
    exacts [(caseOK_of (q := 127) (e := 1) (by norm_num [PF]) O520), C521.down, C522.down, C523.down, C524.down]
  show (smallDiv 127 || (range' 1 5).all (fun e => caseOK 4 2 127 e)) && true = true
  rw [all_eq_true.2 hE]
  simp

private def QS526 := ckp1 4 2 129 10
private def QS527 := ckp1 4 2 149 1
private def T528 := ckp3 1 2 95154 9845 953823610591 2100727552 1048411875
private def S529 := ckp4 1 2 953823610591 2100727552 1048411875 1814 6217
private def S530 := ckp4 1 2 953823610591 2100727552 1048411875 3032 153
private lemma O531 : gBB 2 153 953823610591 2100727552 1048411875 = true :=
  gBB_succ (k := 1) (qloop_seg (gBB 1) 2 953823610591 2100727552 1048411875 3032 96968 153 S530.down (qloop_seg (gBB 1) 2 953823610591 2100727552 1048411875 1814 95154 6217 S529.down T528.down))

private def C532 := ckp2 4 2 151 2
private def C533 := ckp2 4 2 151 3
private def C534 := ckp2 4 2 151 4
private def C535 := ckp2 4 2 151 5
private lemma QH536 : qsR 4 2 151 1 = true := by
  have hE : ∀ e ∈ range' 1 5, caseOK 4 2 151 e = true := by
    intro e he
    rw [mem_range'_1] at he
    obtain ⟨h1, h2⟩ := he
    interval_cases e
    exacts [(caseOK_of (q := 151) (e := 1) (by norm_num [PF]) O531), C532.down, C533.down, C534.down, C535.down]
  show (smallDiv 151 || (range' 1 5).all (fun e => caseOK 4 2 151 e)) && true = true
  rw [all_eq_true.2 hE]
  simp

private def QS537 := ckp1 4 2 153 2
private def T538 := ckp3 1 2 95221 9717 917371752862 2183651008 1090070625
private def S539 := ckp4 1 2 917371752862 2183651008 1090070625 1744 6229
private def S540 := ckp4 1 2 917371752862 2183651008 1090070625 3035 159
private lemma O541 : gBB 2 159 917371752862 2183651008 1090070625 = true :=
  gBB_succ (k := 1) (qloop_seg (gBB 1) 2 917371752862 2183651008 1090070625 3035 96965 159 S540.down (qloop_seg (gBB 1) 2 917371752862 2183651008 1090070625 1744 95221 6229 S539.down T538.down))

private def C542 := ckp2 4 2 157 2
private def C543 := ckp2 4 2 157 3
private def C544 := ckp2 4 2 157 4
private def C545 := ckp2 4 2 157 5
private lemma QH546 : qsR 4 2 157 1 = true := by
  have hE : ∀ e ∈ range' 1 5, caseOK 4 2 157 e = true := by
    intro e he
    rw [mem_range'_1] at he
    obtain ⟨h1, h2⟩ := he
    interval_cases e
    exacts [(caseOK_of (q := 157) (e := 1) (by norm_num [PF]) O541), C542.down, C543.down, C544.down, C545.down]
  show (smallDiv 157 || (range' 1 5).all (fun e => caseOK 4 2 157 e)) && true = true
  rw [all_eq_true.2 hE]
  simp

private def QS547 := ckp1 4 2 159 2
private def T548 := ckp3 1 2 95284 9597 883603467480 2266574464 1131729375
private def S549 := ckp4 1 2 883603467480 2266574464 1131729375 1678 6241
private def S550 := ckp4 1 2 883603467480 2266574464 1131729375 3038 165
private lemma O551 : gBB 2 165 883603467480 2266574464 1131729375 = true :=
  gBB_succ (k := 1) (qloop_seg (gBB 1) 2 883603467480 2266574464 1131729375 3038 96962 165 S550.down (qloop_seg (gBB 1) 2 883603467480 2266574464 1131729375 1678 95284 6241 S549.down T548.down))

private def C552 := ckp2 4 2 163 2
private def C553 := ckp2 4 2 163 3
private def C554 := ckp2 4 2 163 4
private def C555 := ckp2 4 2 163 5
private lemma QH556 : qsR 4 2 163 1 = true := by
  have hE : ∀ e ∈ range' 1 5, caseOK 4 2 163 e = true := by
    intro e he
    rw [mem_range'_1] at he
    obtain ⟨h1, h2⟩ := he
    interval_cases e
    exacts [(caseOK_of (q := 163) (e := 1) (by norm_num [PF]) O551), C552.down, C553.down, C554.down, C555.down]
  show (smallDiv 163 || (range' 1 5).all (fun e => caseOK 4 2 163 e)) && true = true
  rw [all_eq_true.2 hE]
  simp

private def QS557 := ckp1 4 2 165 8
private def T558 := ckp3 1 2 95458 9267 795731299444 2515344832 1256705625
private def S559 := ckp4 1 2 795731299444 2515344832 1256705625 1494 6279
private def S560 := ckp4 1 2 795731299444 2515344832 1256705625 3048 183
private lemma O561 : gBB 2 183 795731299444 2515344832 1256705625 = true :=
  gBB_succ (k := 1) (qloop_seg (gBB 1) 2 795731299444 2515344832 1256705625 3048 96952 183 S560.down (qloop_seg (gBB 1) 2 795731299444 2515344832 1256705625 1494 95458 6279 S559.down T558.down))

private def C562 := ckp2 4 2 181 2
private def C563 := ckp2 4 2 181 3
private def C564 := ckp2 4 2 181 4
private def C565 := ckp2 4 2 181 5
private lemma QH566 : qsR 4 2 181 1 = true := by
  have hE : ∀ e ∈ range' 1 5, caseOK 4 2 181 e = true := by
    intro e he
    rw [mem_range'_1] at he
    obtain ⟨h1, h2⟩ := he
    interval_cases e
    exacts [(caseOK_of (q := 181) (e := 1) (by norm_num [PF]) O561), C562.down, C563.down, C564.down, C565.down]
  show (smallDiv 181 || (range' 1 5).all (fun e => caseOK 4 2 181 e)) && true = true
  rw [all_eq_true.2 hE]
  simp

private def QS567 := ckp1 4 2 183 5
private def T568 := ckp3 1 2 95562 9071 746255778235 2681191744 1340023125
private def S569 := ckp4 1 2 746255778235 2681191744 1340023125 1385 6301
private def S570 := ckp4 1 2 746255778235 2681191744 1340023125 3053 195
private lemma O571 : gBB 2 195 746255778235 2681191744 1340023125 = true :=
  gBB_succ (k := 1) (qloop_seg (gBB 1) 2 746255778235 2681191744 1340023125 3053 96947 195 S570.down (qloop_seg (gBB 1) 2 746255778235 2681191744 1340023125 1385 95562 6301 S569.down T568.down))

private def C572 := ckp2 4 2 193 2
private def C573 := ckp2 4 2 193 3
private def C574 := ckp2 4 2 193 4
private def C575 := ckp2 4 2 193 5
private lemma QH576 : qsR 4 2 193 1 = true := by
  have hE : ∀ e ∈ range' 1 5, caseOK 4 2 193 e = true := by
    intro e he
    rw [mem_range'_1] at he
    obtain ⟨h1, h2⟩ := he
    interval_cases e
    exacts [(caseOK_of (q := 193) (e := 1) (by norm_num [PF]) O571), C572.down, C573.down, C574.down, C575.down]
  show (smallDiv 193 || (range' 1 5).all (fun e => caseOK 4 2 193 e)) && true = true
  rw [all_eq_true.2 hE]
  simp

private def QS577 := ckp1 4 2 195 8
private def T578 := ckp3 1 2 95704 8805 682594147864 2929962112 1464999375
private def S579 := ckp4 1 2 682594147864 2929962112 1464999375 1236 6333
private def S580 := ckp4 1 2 682594147864 2929962112 1464999375 3060 213
private lemma O581 : gBB 2 213 682594147864 2929962112 1464999375 = true :=
  gBB_succ (k := 1) (qloop_seg (gBB 1) 2 682594147864 2929962112 1464999375 3060 96940 213 S580.down (qloop_seg (gBB 1) 2 682594147864 2929962112 1464999375 1236 95704 6333 S579.down T578.down))

private def C582 := ckp2 4 2 211 2
private def C583 := ckp2 4 2 211 3
private def C584 := ckp2 4 2 211 4
private def C585 := ckp2 4 2 211 5
private lemma QH586 : qsR 4 2 211 1 = true := by
  have hE : ∀ e ∈ range' 1 5, caseOK 4 2 211 e = true := by
    intro e he
    rw [mem_range'_1] at he
    obtain ⟨h1, h2⟩ := he
    interval_cases e
    exacts [(caseOK_of (q := 211) (e := 1) (by norm_num [PF]) O581), C582.down, C583.down, C584.down, C585.down]
  show (smallDiv 211 || (range' 1 5).all (fun e => caseOK 4 2 211 e)) && true = true
  rw [all_eq_true.2 hE]
  simp

private def QS587 := ckp1 4 2 213 5
private def T588 := ckp3 0 1 95372 13051 170277517 11745499437056 5872765906875
private def S589 := ckp4 0 1 170277517 11745499437056 5872765906875 1476 10099
private def S590 := ckp4 0 1 170277517 11745499437056 5872765906875 3152 3795
private lemma O591 : gBB 1 3795 170277517 11745499437056 5872765906875 = true :=
  gBB_succ (k := 0) (qloop_seg (gBB 0) 1 170277517 11745499437056 5872765906875 3152 96848 3795 S590.down (qloop_seg (gBB 0) 1 170277517 11745499437056 5872765906875 1476 95372 10099 S589.down T588.down))

private def E592 := ckp6 3793 645862624212 3095809024 1548316875 99 14386849 14390643
private def T593 := ckp3 0 1 95413 12999 168941308 11838373707776 5919215413125
private def S594 := ckp4 0 1 168941308 11838373707776 5919215413125 1436 10127
private def S595 := ckp4 0 1 168941308 11838373707776 5919215413125 3151 3825
private lemma O596 : gBB 1 3825 168941308 11838373707776 5919215413125 = true :=
  gBB_succ (k := 0) (qloop_seg (gBB 0) 1 168941308 11838373707776 5919215413125 3151 96849 3825 S595.down (qloop_seg (gBB 0) 1 168941308 11838373707776 5919215413125 1436 95413 10127 S594.down T593.down))

private def E597 := ckp6 3823 645862624212 3095809024 1548316875 99 14615329 14619153
private def T598 := ckp3 0 1 95445 12959 167887347 11912673124352 5956375018125
private def S599 := ckp4 0 1 167887347 11912673124352 5956375018125 1406 10147
private def S600 := ckp4 0 1 167887347 11912673124352 5956375018125 3149 3849
private lemma O601 : gBB 1 3849 167887347 11912673124352 5956375018125 = true :=
  gBB_succ (k := 0) (qloop_seg (gBB 0) 1 167887347 11912673124352 5956375018125 3149 96851 3849 S600.down (qloop_seg (gBB 0) 1 167887347 11912673124352 5956375018125 1406 95445 10147 S599.down T598.down))

private def E602 := ckp6 3847 645862624212 3095809024 1548316875 99 14799409 14803257
private def T603 := ckp3 0 1 95453 12949 167625908 11931247978496 5965664919375
private def S604 := ckp4 0 1 167625908 11931247978496 5965664919375 1397 10155
private def S605 := ckp4 0 1 167625908 11931247978496 5965664919375 3150 3855
private lemma O606 : gBB 1 3855 167625908 11931247978496 5965664919375 = true :=
  gBB_succ (k := 0) (qloop_seg (gBB 0) 1 167625908 11931247978496 5965664919375 3150 96850 3855 S605.down (qloop_seg (gBB 0) 1 167625908 11931247978496 5965664919375 1397 95453 10155 S604.down T603.down))

private def E607 := ckp6 3853 645862624212 3095809024 1548316875 99 14845609 14849463
private def T608 := ckp3 0 1 95486 12907 166588244 12005547395072 6002824524375
private def S609 := ckp4 0 1 166588244 12005547395072 6002824524375 1365 10177
private def S610 := ckp4 0 1 166588244 12005547395072 6002824524375 3149 3879
private lemma O611 : gBB 1 3879 166588244 12005547395072 6002824524375 = true :=
  gBB_succ (k := 0) (qloop_seg (gBB 0) 1 166588244 12005547395072 6002824524375 3149 96851 3879 S610.down (qloop_seg (gBB 0) 1 166588244 12005547395072 6002824524375 1365 95486 10177 S609.down T608.down))

private def E612 := ckp6 3877 645862624212 3095809024 1548316875 99 15031129 15035007
private def T613 := ckp3 0 1 95525 12859 165309092 12098421665792 6049274030625
private def S614 := ckp4 0 1 165309092 12098421665792 6049274030625 1327 10205
private def S615 := ckp4 0 1 165309092 12098421665792 6049274030625 3148 3909
private lemma O616 : gBB 1 3909 165309092 12098421665792 6049274030625 = true :=
  gBB_succ (k := 0) (qloop_seg (gBB 0) 1 165309092 12098421665792 6049274030625 3148 96852 3909 S615.down (qloop_seg (gBB 0) 1 165309092 12098421665792 6049274030625 1327 95525 10205 S614.down T613.down))

private def E617 := ckp6 3907 645862624212 3095809024 1548316875 99 15264649 15268557
private def T618 := ckp3 0 1 95557 12819 164299828 12172721082368 6086433635625
private def S619 := ckp4 0 1 164299828 12172721082368 6086433635625 1293 10233
private def S620 := ckp4 0 1 164299828 12172721082368 6086433635625 3150 3933
private lemma O621 : gBB 1 3933 164299828 12172721082368 6086433635625 = true :=
  gBB_succ (k := 0) (qloop_seg (gBB 0) 1 164299828 12172721082368 6086433635625 3150 96850 3933 S620.down (qloop_seg (gBB 0) 1 164299828 12172721082368 6086433635625 1293 95557 10233 S619.down T618.down))

private def E622 := ckp6 3931 645862624212 3095809024 1548316875 99 15452761 15456693
private def T623 := ckp3 0 1 95573 12799 163799803 12209870790656 6105013438125
private def S624 := ckp4 0 1 163799803 12209870790656 6105013438125 1277 10245
private def S625 := ckp4 0 1 163799803 12209870790656 6105013438125 3150 3945
private lemma O626 : gBB 1 3945 163799803 12209870790656 6105013438125 = true :=
  gBB_succ (k := 0) (qloop_seg (gBB 0) 1 163799803 12209870790656 6105013438125 3150 96850 3945 S625.down (qloop_seg (gBB 0) 1 163799803 12209870790656 6105013438125 1277 95573 10245 S624.down T623.down))

private def E627 := ckp6 3943 645862624212 3095809024 1548316875 99 15547249 15551193
private def T628 := ckp3 0 1 95604 12761 162808828 12284170207232 6142173043125
private def S629 := ckp4 0 1 162808828 12284170207232 6142173043125 1247 10267
private def S630 := ckp4 0 1 162808828 12284170207232 6142173043125 3149 3969
private lemma O631 : gBB 1 3969 162808828 12284170207232 6142173043125 = true :=
  gBB_succ (k := 0) (qloop_seg (gBB 0) 1 162808828 12284170207232 6142173043125 3149 96851 3969 S630.down (qloop_seg (gBB 0) 1 162808828 12284170207232 6142173043125 1247 95604 10267 S629.down T628.down))

private def E632 := ckp6 3967 645862624212 3095809024 1548316875 99 15737089 15741057
private def T633 := ckp3 0 1 95651 12703 161344647 12395619332096 6197912450625
private def S634 := ckp4 0 1 161344647 12395619332096 6197912450625 1201 10301
private def S635 := ckp4 0 1 161344647 12395619332096 6197912450625 3148 4005
private lemma O636 : gBB 1 4005 161344647 12395619332096 6197912450625 = true :=
  gBB_succ (k := 0) (qloop_seg (gBB 0) 1 161344647 12395619332096 6197912450625 3148 96852 4005 S635.down (qloop_seg (gBB 0) 1 161344647 12395619332096 6197912450625 1201 95651 10301 S634.down T633.down))

private def E637 := ckp6 4003 645862624212 3095809024 1548316875 99 16024009 16028013
private def T638 := ckp3 0 1 95674 12675 160622388 12451343894528 6225782154375
private def S639 := ckp4 0 1 160622388 12451343894528 6225782154375 1177 10321
private def S640 := ckp4 0 1 160622388 12451343894528 6225782154375 3149 4023
private lemma O641 : gBB 1 4023 160622388 12451343894528 6225782154375 = true :=
  gBB_succ (k := 0) (qloop_seg (gBB 0) 1 160622388 12451343894528 6225782154375 3149 96851 4023 S640.down (qloop_seg (gBB 0) 1 160622388 12451343894528 6225782154375 1177 95674 10321 S639.down T638.down))

private def E642 := ckp6 4021 645862624212 3095809024 1548316875 99 16168441 16172463
private def T643 := ckp3 0 1 95682 12665 160383070 12469918748672 6235072055625
private def S644 := ckp4 0 1 160383070 12469918748672 6235072055625 1168 10329
private def S645 := ckp4 0 1 160383070 12469918748672 6235072055625 3150 4029
private lemma O646 : gBB 1 4029 160383070 12469918748672 6235072055625 = true :=
  gBB_succ (k := 0) (qloop_seg (gBB 0) 1 160383070 12469918748672 6235072055625 3150 96850 4029 S645.down (qloop_seg (gBB 0) 1 160383070 12469918748672 6235072055625 1168 95682 10329 S644.down T643.down))

private def E647 := ckp6 4027 645862624212 3095809024 1548316875 99 16216729 16220757
private def T648 := ckp3 0 1 95713 12627 159432886 12544218165248 6272231660625
private def S649 := ckp4 0 1 159432886 12544218165248 6272231660625 1139 10349
private def S650 := ckp4 0 1 159432886 12544218165248 6272231660625 3148 4053
private lemma O651 : gBB 1 4053 159432886 12544218165248 6272231660625 = true :=
  gBB_succ (k := 0) (qloop_seg (gBB 0) 1 159432886 12544218165248 6272231660625 3148 96852 4053 S650.down (qloop_seg (gBB 0) 1 159432886 12544218165248 6272231660625 1139 95713 10349 S649.down T648.down))

private def E652 := ckp6 4051 645862624212 3095809024 1548316875 99 16410601 16414653
private def T653 := ckp3 0 1 95720 12619 159197097 12562793019392 6281521561875
private def S654 := ckp4 0 1 159197097 12562793019392 6281521561875 1132 10355
private def S655 := ckp4 0 1 159197097 12562793019392 6281521561875 3148 4059
private lemma O656 : gBB 1 4059 159197097 12562793019392 6281521561875 = true :=
  gBB_succ (k := 0) (qloop_seg (gBB 0) 1 159197097 12562793019392 6281521561875 3148 96852 4059 S655.down (qloop_seg (gBB 0) 1 159197097 12562793019392 6281521561875 1132 95720 10355 S654.down T653.down))

private def E657 := ckp6 4057 645862624212 3095809024 1548316875 99 16459249 16463307
private def T658 := ckp3 0 1 95759 12571 158028535 12655667290112 6327971068125
private def S659 := ckp4 0 1 158028535 12655667290112 6327971068125 1093 10385
private def S660 := ckp4 0 1 158028535 12655667290112 6327971068125 3148 4089
private lemma O661 : gBB 1 4089 158028535 12655667290112 6327971068125 = true :=
  gBB_succ (k := 0) (qloop_seg (gBB 0) 1 158028535 12655667290112 6327971068125 3148 96852 4089 S660.down (qloop_seg (gBB 0) 1 158028535 12655667290112 6327971068125 1093 95759 10385 S659.down T658.down))

private def E662 := ckp6 4087 645862624212 3095809024 1548316875 99 16703569 16707657
private def T663 := ckp3 0 1 95789 12535 157105965 12729966706688 6365130673125
private def S664 := ckp4 0 1 157105965 12729966706688 6365130673125 1062 10411
private def S665 := ckp4 0 1 157105965 12729966706688 6365130673125 3149 4113
private lemma O666 : gBB 1 4113 157105965 12729966706688 6365130673125 = true :=
  gBB_succ (k := 0) (qloop_seg (gBB 0) 1 157105965 12729966706688 6365130673125 3149 96851 4113 S665.down (qloop_seg (gBB 0) 1 157105965 12729966706688 6365130673125 1062 95789 10411 S664.down T663.down))

private def E667 := ckp6 4111 645862624212 3095809024 1548316875 99 16900321 16904433
private def T668 := ckp3 0 1 95842 12471 155517125 12859990685696 6430159981875
private def S669 := ckp4 0 1 155517125 12859990685696 6430159981875 1009 10453
private def S670 := ckp4 0 1 155517125 12859990685696 6430159981875 3149 4155
private lemma O671 : gBB 1 4155 155517125 12859990685696 6430159981875 = true :=
  gBB_succ (k := 0) (qloop_seg (gBB 0) 1 155517125 12859990685696 6430159981875 3149 96851 4155 S670.down (qloop_seg (gBB 0) 1 155517125 12859990685696 6430159981875 1009 95842 10453 S669.down T668.down))

private def E672 := ckp6 4153 645862624212 3095809024 1548316875 99 17247409 17251563
private def T673 := ckp3 0 1 95872 12435 154623563 12934290102272 6467319586875
private def S674 := ckp4 0 1 154623563 12934290102272 6467319586875 979 10477
private def S675 := ckp4 0 1 154623563 12934290102272 6467319586875 3149 4179
private lemma O676 : gBB 1 4179 154623563 12934290102272 6467319586875 = true :=
  gBB_succ (k := 0) (qloop_seg (gBB 0) 1 154623563 12934290102272 6467319586875 3149 96851 4179 S675.down (qloop_seg (gBB 0) 1 154623563 12934290102272 6467319586875 979 95872 10477 S674.down T673.down))

private def E677 := ckp6 4177 645862624212 3095809024 1548316875 99 17447329 17451507
private def T678 := ckp3 0 1 95901 12401 153740210 13008589518848 6504479191875
private def S679 := ckp4 0 1 153740210 13008589518848 6504479191875 950 10501
private def S680 := ckp4 0 1 153740210 13008589518848 6504479191875 3149 4203
private lemma O681 : gBB 1 4203 153740210 13008589518848 6504479191875 = true :=
  gBB_succ (k := 0) (qloop_seg (gBB 0) 1 153740210 13008589518848 6504479191875 3149 96851 4203 S680.down (qloop_seg (gBB 0) 1 153740210 13008589518848 6504479191875 950 95901 10501 S679.down T678.down))

private def E682 := ckp6 4201 645862624212 3095809024 1548316875 99 17648401 17652603
private def T683 := ckp3 0 1 95953 12339 152218388 13138613497856 6569508500625
private def S684 := ckp4 0 1 152218388 13138613497856 6569508500625 897 10545
private def S685 := ckp4 0 1 152218388 13138613497856 6569508500625 3150 4245
private lemma O686 : gBB 1 4245 152218388 13138613497856 6569508500625 = true :=
  gBB_succ (k := 0) (qloop_seg (gBB 0) 1 152218388 13138613497856 6569508500625 3150 96850 4245 S685.down (qloop_seg (gBB 0) 1 152218388 13138613497856 6569508500625 897 95953 10545 S684.down T683.down))

private def E687 := ckp6 4243 645862624212 3095809024 1548316875 99 18003049 18007293
private def T688 := ckp3 0 1 95975 12313 151575363 13194338060288 6597378204375
private def S689 := ckp4 0 1 151575363 13194338060288 6597378204375 876 10561
private def S690 := ckp4 0 1 151575363 13194338060288 6597378204375 3149 4263
private lemma O691 : gBB 1 4263 151575363 13194338060288 6597378204375 = true :=
  gBB_succ (k := 0) (qloop_seg (gBB 0) 1 151575363 13194338060288 6597378204375 3149 96851 4263 S690.down (qloop_seg (gBB 0) 1 151575363 13194338060288 6597378204375 876 95975 10561 S689.down T688.down))

private def E692 := ckp6 4261 645862624212 3095809024 1548316875 99 18156121 18160383
private def T693 := ckp3 0 1 95990 12295 151149689 13231487768576 6615958006875
private def S694 := ckp4 0 1 151149689 13231487768576 6615958006875 861 10573
private def S695 := ckp4 0 1 151149689 13231487768576 6615958006875 3149 4275
private lemma O696 : gBB 1 4275 151149689 13231487768576 6615958006875 = true :=
  gBB_succ (k := 0) (qloop_seg (gBB 0) 1 151149689 13231487768576 6615958006875 3149 96851 4275 S695.down (qloop_seg (gBB 0) 1 151149689 13231487768576 6615958006875 861 95990 10573 S694.down T693.down))

private def E697 := ckp6 4273 645862624212 3095809024 1548316875 99 18258529 18262803
private def T698 := ckp3 0 1 96019 12261 150305474 13305787185152 6653117611875
private def S699 := ckp4 0 1 150305474 13305787185152 6653117611875 832 10597
private def S700 := ckp4 0 1 150305474 13305787185152 6653117611875 3149 4299
private lemma O701 : gBB 1 4299 150305474 13305787185152 6653117611875 = true :=
  gBB_succ (k := 0) (qloop_seg (gBB 0) 1 150305474 13305787185152 6653117611875 3149 96851 4299 S700.down (qloop_seg (gBB 0) 1 150305474 13305787185152 6653117611875 832 96019 10597 S699.down T698.down))

private def E702 := ckp6 4297 645862624212 3095809024 1548316875 99 18464209 18468507
private def T703 := ckp3 0 1 96055 12219 149263375 13398661455872 6699567118125
private def S704 := ckp4 0 1 149263375 13398661455872 6699567118125 798 10623
private def S705 := ckp4 0 1 149263375 13398661455872 6699567118125 3147 4329
private lemma O706 : gBB 1 4329 149263375 13398661455872 6699567118125 = true :=
  gBB_succ (k := 0) (qloop_seg (gBB 0) 1 149263375 13398661455872 6699567118125 3147 96853 4329 S705.down (qloop_seg (gBB 0) 1 149263375 13398661455872 6699567118125 798 96055 10623 S704.down T703.down))

private def E707 := ckp6 4327 645862624212 3095809024 1548316875 99 18722929 18727257
private def T708 := ckp3 0 1 96091 12177 148235626 13491535726592 6746016624375
private def S709 := ckp4 0 1 148235626 13491535726592 6746016624375 761 10655
private def S710 := ckp4 0 1 148235626 13491535726592 6746016624375 3148 4359
private lemma O711 : gBB 1 4359 148235626 13491535726592 6746016624375 = true :=
  gBB_succ (k := 0) (qloop_seg (gBB 0) 1 148235626 13491535726592 6746016624375 3148 96852 4359 S710.down (qloop_seg (gBB 0) 1 148235626 13491535726592 6746016624375 761 96091 10655 S709.down T708.down))

private def E712 := ckp6 4357 645862624212 3095809024 1548316875 99 18983449 18987807
private def T713 := ckp3 0 1 96099 12167 148031772 13510110580736 6755306525625
private def S714 := ckp4 0 1 148031772 13510110580736 6755306525625 753 10661
private def S715 := ckp4 0 1 148031772 13510110580736 6755306525625 3148 4365
private lemma O716 : gBB 1 4365 148031772 13510110580736 6755306525625 = true :=
  gBB_succ (k := 0) (qloop_seg (gBB 0) 1 148031772 13510110580736 6755306525625 3148 96852 4365 S715.down (qloop_seg (gBB 0) 1 148031772 13510110580736 6755306525625 753 96099 10661 S714.down T713.down))

private def E717 := ckp6 4363 645862624212 3095809024 1548316875 99 19035769 19040133
private def T718 := ckp3 0 1 96170 12085 146023654 13695859122176 6848205538125
private def S719 := ckp4 0 1 146023654 13695859122176 6848205538125 682 10721
private def S720 := ckp4 0 1 146023654 13695859122176 6848205538125 3148 4425
private lemma O721 : gBB 1 4425 146023654 13695859122176 6848205538125 = true :=
  gBB_succ (k := 0) (qloop_seg (gBB 0) 1 146023654 13695859122176 6848205538125 3148 96852 4425 S720.down (qloop_seg (gBB 0) 1 146023654 13695859122176 6848205538125 682 96170 10721 S719.down T718.down))

private def E722 := ckp6 4423 645862624212 3095809024 1548316875 99 19562929 19567353
private def T723 := ckp3 0 1 96191 12061 145431800 13751583684608 6876075241875
private def S724 := ckp4 0 1 145431800 13751583684608 6876075241875 664 10733
private def S725 := ckp4 0 1 145431800 13751583684608 6876075241875 3145 4443
private lemma O726 : gBB 1 4443 145431800 13751583684608 6876075241875 = true :=
  gBB_succ (k := 0) (qloop_seg (gBB 0) 1 145431800 13751583684608 6876075241875 3145 96855 4443 S725.down (qloop_seg (gBB 0) 1 145431800 13751583684608 6876075241875 664 96191 10733 S724.down T723.down))

private def E727 := ckp6 4441 645862624212 3095809024 1548316875 99 19722481 19726923
private def T728 := ckp3 0 1 96198 12053 145235579 13770158538752 6885365143125
private def S729 := ckp4 0 1 145235579 13770158538752 6885365143125 657 10739
private def S730 := ckp4 0 1 145235579 13770158538752 6885365143125 3145 4449
private lemma O731 : gBB 1 4449 145235579 13770158538752 6885365143125 = true :=
  gBB_succ (k := 0) (qloop_seg (gBB 0) 1 145235579 13770158538752 6885365143125 3145 96855 4449 S730.down (qloop_seg (gBB 0) 1 145235579 13770158538752 6885365143125 657 96198 10739 S729.down T728.down))

private def E732 := ckp6 4447 645862624212 3095809024 1548316875 99 19775809 19780257
private def T733 := ckp3 0 1 96205 12045 145039888 13788733392896 6894655044375
private def S734 := ckp4 0 1 145039888 13788733392896 6894655044375 648 10749
private def S735 := ckp4 0 1 145039888 13788733392896 6894655044375 3147 4455
private lemma O736 : gBB 1 4455 145039888 13788733392896 6894655044375 = true :=
  gBB_succ (k := 0) (qloop_seg (gBB 0) 1 145039888 13788733392896 6894655044375 3147 96853 4455 S735.down (qloop_seg (gBB 0) 1 145039888 13788733392896 6894655044375 648 96205 10749 S734.down T733.down))

private def E737 := ckp6 4453 645862624212 3095809024 1548316875 99 19829209 19833663
private def T738 := ckp3 0 1 96241 12003 144069289 13881607663616 6941104550625
private def S739 := ckp4 0 1 144069289 13881607663616 6941104550625 611 10781
private def S740 := ckp4 0 1 144069289 13881607663616 6941104550625 3148 4485
private lemma O741 : gBB 1 4485 144069289 13881607663616 6941104550625 = true :=
  gBB_succ (k := 0) (qloop_seg (gBB 0) 1 144069289 13881607663616 6941104550625 3148 96852 4485 S740.down (qloop_seg (gBB 0) 1 144069289 13881607663616 6941104550625 611 96241 10781 S739.down T738.down))

private def E742 := ckp6 4483 645862624212 3095809024 1548316875 99 20097289 20101773
private def T743 := ckp3 0 1 96276 11963 143111594 13974481934336 6987554056875
private def S744 := ckp4 0 1 143111594 13974481934336 6987554056875 575 10813
private def S745 := ckp4 0 1 143111594 13974481934336 6987554056875 3149 4515
private lemma O746 : gBB 1 4515 143111594 13974481934336 6987554056875 = true :=
  gBB_succ (k := 0) (qloop_seg (gBB 0) 1 143111594 13974481934336 6987554056875 3149 96851 4515 S745.down (qloop_seg (gBB 0) 1 143111594 13974481934336 6987554056875 575 96276 10813 S744.down T743.down))

private def E747 := ckp6 4513 645862624212 3095809024 1548316875 99 20367169 20371683
private def T748 := ckp3 0 1 96331 11901 141605486 14123080767488 7061873266875
private def S749 := ckp4 0 1 141605486 14123080767488 7061873266875 520 10861
private def S750 := ckp4 0 1 141605486 14123080767488 7061873266875 3149 4563
private lemma O751 : gBB 1 4563 141605486 14123080767488 7061873266875 = true :=
  gBB_succ (k := 0) (qloop_seg (gBB 0) 1 141605486 14123080767488 7061873266875 3149 96851 4563 S750.down (qloop_seg (gBB 0) 1 141605486 14123080767488 7061873266875 520 96331 10861 S749.down T748.down))

private def E752 := ckp6 4561 645862624212 3095809024 1548316875 99 20802721 20807283
private def T753 := ckp3 0 1 96338 11893 141419449 14141655621632 7071163168125
private def S754 := ckp4 0 1 141419449 14141655621632 7071163168125 513 10867
private def S755 := ckp4 0 1 141419449 14141655621632 7071163168125 3149 4569
private lemma O756 : gBB 1 4569 141419449 14141655621632 7071163168125 = true :=
  gBB_succ (k := 0) (qloop_seg (gBB 0) 1 141419449 14141655621632 7071163168125 3149 96851 4569 S755.down (qloop_seg (gBB 0) 1 141419449 14141655621632 7071163168125 513 96338 10867 S754.down T753.down))

private def E757 := ckp6 4567 645862624212 3095809024 1548316875 99 20857489 20862057
private def T758 := ckp3 0 1 96366 11861 140680162 14215955038208 7108322773125
private def S759 := ckp4 0 1 140680162 14215955038208 7108322773125 487 10887
private def S760 := ckp4 0 1 140680162 14215955038208 7108322773125 3147 4593
private lemma O761 : gBB 1 4593 140680162 14215955038208 7108322773125 = true :=
  gBB_succ (k := 0) (qloop_seg (gBB 0) 1 140680162 14215955038208 7108322773125 3147 96853 4593 S760.down (qloop_seg (gBB 0) 1 140680162 14215955038208 7108322773125 487 96366 10887 S759.down T758.down))

private def E762 := ckp6 4591 645862624212 3095809024 1548316875 99 21077281 21081873
private def T763 := ckp3 0 1 96372 11855 140496546 14234529892352 7117612674375
private def S764 := ckp4 0 1 140496546 14234529892352 7117612674375 482 10891
private def S765 := ckp4 0 1 140496546 14234529892352 7117612674375 3146 4599
private lemma O766 : gBB 1 4599 140496546 14234529892352 7117612674375 = true :=
  gBB_succ (k := 0) (qloop_seg (gBB 0) 1 140496546 14234529892352 7117612674375 3146 96854 4599 S765.down (qloop_seg (gBB 0) 1 140496546 14234529892352 7117612674375 482 96372 10891 S764.down T763.down))

private def E767 := ckp6 4597 645862624212 3095809024 1548316875 99 21132409 21137007
private def T768 := ckp3 0 1 96379 11847 140313409 14253104746496 7126902575625
private def S769 := ckp4 0 1 140313409 14253104746496 7126902575625 474 10899
private def S770 := ckp4 0 1 140313409 14253104746496 7126902575625 3147 4605
private lemma O771 : gBB 1 4605 140313409 14253104746496 7126902575625 = true :=
  gBB_succ (k := 0) (qloop_seg (gBB 0) 1 140313409 14253104746496 7126902575625 3147 96853 4605 S770.down (qloop_seg (gBB 0) 1 140313409 14253104746496 7126902575625 474 96379 10899 S769.down T768.down))

private def E772 := ckp6 4603 645862624212 3095809024 1548316875 99 21187609 21192213
private def T773 := ckp3 0 1 96400 11823 139766852 14308829308928 7154772279375
private def S774 := ckp4 0 1 139766852 14308829308928 7154772279375 454 10915
private def S775 := ckp4 0 1 139766852 14308829308928 7154772279375 3146 4623
private lemma O776 : gBB 1 4623 139766852 14308829308928 7154772279375 = true :=
  gBB_succ (k := 0) (qloop_seg (gBB 0) 1 139766852 14308829308928 7154772279375 3146 96854 4623 S775.down (qloop_seg (gBB 0) 1 139766852 14308829308928 7154772279375 454 96400 10915 S774.down T773.down))

private def E777 := ckp6 4621 645862624212 3095809024 1548316875 99 21353641 21358263
private def T778 := ckp3 0 1 96434 11785 138865324 14401703579648 7201221785625
private def S779 := ckp4 0 1 138865324 14401703579648 7201221785625 419 10947
private def S780 := ckp4 0 1 138865324 14401703579648 7201221785625 3147 4653
private lemma O781 : gBB 1 4653 138865324 14401703579648 7201221785625 = true :=
  gBB_succ (k := 0) (qloop_seg (gBB 0) 1 138865324 14401703579648 7201221785625 3147 96853 4653 S780.down (qloop_seg (gBB 0) 1 138865324 14401703579648 7201221785625 419 96434 10947 S779.down T778.down))

private def E782 := ckp6 4651 645862624212 3095809024 1548316875 99 21631801 21636453
private def T783 := ckp3 0 1 96441 11777 138686412 14420278433792 7210511686875
private def S784 := ckp4 0 1 138686412 14420278433792 7210511686875 412 10953
private def S785 := ckp4 0 1 138686412 14420278433792 7210511686875 3147 4659
private lemma O786 : gBB 1 4659 138686412 14420278433792 7210511686875 = true :=
  gBB_succ (k := 0) (qloop_seg (gBB 0) 1 138686412 14420278433792 7210511686875 3147 96853 4659 S785.down (qloop_seg (gBB 0) 1 138686412 14420278433792 7210511686875 412 96441 10953 S784.down T783.down))

private def E787 := ckp6 4657 645862624212 3095809024 1548316875 99 21687649 21692307
private def T788 := ckp3 0 1 96448 11769 138507961 14438853287936 7219801588125
private def S789 := ckp4 0 1 138507961 14438853287936 7219801588125 404 10961
private def S790 := ckp4 0 1 138507961 14438853287936 7219801588125 3148 4665
private lemma O791 : gBB 1 4665 138507961 14438853287936 7219801588125 = true :=
  gBB_succ (k := 0) (qloop_seg (gBB 0) 1 138507961 14438853287936 7219801588125 3148 96852 4665 S790.down (qloop_seg (gBB 0) 1 138507961 14438853287936 7219801588125 404 96448 10961 S789.down T788.down))

private def E792 := ckp6 4663 645862624212 3095809024 1548316875 99 21743569 21748233
private def T793 := ckp3 0 1 96508 11703 136922328 14606026975232 7303410699375
private def S794 := ckp4 0 1 136922328 14606026975232 7303410699375 347 11009
private def S795 := ckp4 0 1 136922328 14606026975232 7303410699375 3145 4719
private lemma O796 : gBB 1 4719 136922328 14606026975232 7303410699375 = true :=
  gBB_succ (k := 0) (qloop_seg (gBB 0) 1 136922328 14606026975232 7303410699375 3145 96855 4719 S795.down (qloop_seg (gBB 0) 1 136922328 14606026975232 7303410699375 347 96508 11009 S794.down T793.down))

private def E797 := ckp6 4717 645862624212 3095809024 1548316875 99 22250089 22254807
private def T798 := ckp3 0 1 96515 11695 136748385 14624601829376 7312700600625
private def S799 := ckp4 0 1 136748385 14624601829376 7312700600625 338 11019
private def S800 := ckp4 0 1 136748385 14624601829376 7312700600625 3147 4725
private lemma O801 : gBB 1 4725 136748385 14624601829376 7312700600625 = true :=
  gBB_succ (k := 0) (qloop_seg (gBB 0) 1 136748385 14624601829376 7312700600625 3147 96853 4725 S800.down (qloop_seg (gBB 0) 1 136748385 14624601829376 7312700600625 338 96515 11019 S799.down T798.down))

private def E802 := ckp6 4723 645862624212 3095809024 1548316875 99 22306729 22311453
private def T803 := ckp3 0 1 96602 11599 134526686 14866074933248 7433469316875
private def S804 := ckp4 0 1 134526686 14866074933248 7433469316875 252 11095
private def S805 := ckp4 0 1 134526686 14866074933248 7433469316875 3146 4803
private lemma O806 : gBB 1 4803 134526686 14866074933248 7433469316875 = true :=
  gBB_succ (k := 0) (qloop_seg (gBB 0) 1 134526686 14866074933248 7433469316875 3146 96854 4803 S805.down (qloop_seg (gBB 0) 1 134526686 14866074933248 7433469316875 252 96602 11095 S804.down T803.down))

private def E807 := ckp6 4801 645862624212 3095809024 1548316875 99 23049601 23054403
private def T808 := ckp3 0 1 96615 11585 134191278 14903224641536 7452049119375
private def S809 := ckp4 0 1 134191278 14903224641536 7452049119375 238 11109
private def S810 := ckp4 0 1 134191278 14903224641536 7452049119375 3147 4815
private lemma O811 : gBB 1 4815 134191278 14903224641536 7452049119375 = true :=
  gBB_succ (k := 0) (qloop_seg (gBB 0) 1 134191278 14903224641536 7452049119375 3147 96853 4815 S810.down (qloop_seg (gBB 0) 1 134191278 14903224641536 7452049119375 238 96615 11109 S809.down T808.down))

private def E812 := ckp6 4813 645862624212 3095809024 1548316875 99 23164969 23169783
private def T813 := ckp3 0 1 96635 11563 133691290 14958949203968 7479918823125
private def S814 := ckp4 0 1 133691290 14958949203968 7479918823125 218 11127
private def S815 := ckp4 0 1 133691290 14958949203968 7479918823125 3147 4833
private lemma O816 : gBB 1 4833 133691290 14958949203968 7479918823125 = true :=
  gBB_succ (k := 0) (qloop_seg (gBB 0) 1 133691290 14958949203968 7479918823125 3147 96853 4833 S815.down (qloop_seg (gBB 0) 1 133691290 14958949203968 7479918823125 218 96635 11127 S814.down T813.down))

private def E817 := ckp6 4831 645862624212 3095809024 1548316875 99 23338561 23343393
private def T818 := ckp3 0 1 96668 11527 132866205 15051823474688 7526368329375
private def S819 := ckp4 0 1 132866205 15051823474688 7526368329375 187 11153
private def S820 := ckp4 0 1 132866205 15051823474688 7526368329375 3145 4863
private lemma O821 : gBB 1 4863 132866205 15051823474688 7526368329375 = true :=
  gBB_succ (k := 0) (qloop_seg (gBB 0) 1 132866205 15051823474688 7526368329375 3145 96855 4863 S820.down (qloop_seg (gBB 0) 1 132866205 15051823474688 7526368329375 187 96668 11153 S819.down T818.down))

private def E822 := ckp6 4861 645862624212 3095809024 1548316875 99 23629321 23634183
private def T823 := ckp3 0 1 96700 11493 132051241 15144697745408 7572817835625
private def S824 := ckp4 0 1 132051241 15144697745408 7572817835625 156 11181
private def S825 := ckp4 0 1 132051241 15144697745408 7572817835625 3144 4893
private lemma O826 : gBB 1 4893 132051241 15144697745408 7572817835625 = true :=
  gBB_succ (k := 0) (qloop_seg (gBB 0) 1 132051241 15144697745408 7572817835625 3144 96856 4893 S825.down (qloop_seg (gBB 0) 1 132051241 15144697745408 7572817835625 156 96700 11181 S824.down T823.down))

private def E827 := ckp6 4891 645862624212 3095809024 1548316875 99 23921881 23926773
private def T828 := ckp3 0 1 96707 11485 131889447 15163272599552 7582107736875
private def S829 := ckp4 0 1 131889447 15163272599552 7582107736875 149 11187
private def S830 := ckp4 0 1 131889447 15163272599552 7582107736875 3144 4899
private lemma O831 : gBB 1 4899 131889447 15163272599552 7582107736875 = true :=
  gBB_succ (k := 0) (qloop_seg (gBB 0) 1 131889447 15163272599552 7582107736875 3144 96856 4899 S830.down (qloop_seg (gBB 0) 1 131889447 15163272599552 7582107736875 149 96707 11187 S829.down T828.down))

private def E832 := ckp6 4897 645862624212 3095809024 1548316875 99 23980609 23985507
private def T833 := ckp3 0 1 96713 11479 131728048 15181847453696 7591397638125
private def S834 := ckp4 0 1 131728048 15181847453696 7591397638125 143 11193
private def S835 := ckp4 0 1 131728048 15181847453696 7591397638125 3144 4905
private lemma O836 : gBB 1 4905 131728048 15181847453696 7591397638125 = true :=
  gBB_succ (k := 0) (qloop_seg (gBB 0) 1 131728048 15181847453696 7591397638125 3144 96856 4905 S835.down (qloop_seg (gBB 0) 1 131728048 15181847453696 7591397638125 143 96713 11193 S834.down T833.down))

private def E837 := ckp6 4903 645862624212 3095809024 1548316875 99 24039409 24044313
private def T838 := ckp3 0 1 96746 11443 130926945 15274721724416 7637847144375
private def S839 := ckp4 0 1 130926945 15274721724416 7637847144375 108 11227
private def S840 := ckp4 0 1 130926945 15274721724416 7637847144375 3146 4935
private lemma O841 : gBB 1 4935 130926945 15274721724416 7637847144375 = true :=
  gBB_succ (k := 0) (qloop_seg (gBB 0) 1 130926945 15274721724416 7637847144375 3146 96854 4935 S840.down (qloop_seg (gBB 0) 1 130926945 15274721724416 7637847144375 108 96746 11227 S839.down T838.down))

private def E842 := ckp6 4933 645862624212 3095809024 1548316875 99 24334489 24339423
private def T843 := ckp3 0 1 96765 11423 130450944 15330446286848 7665716848125
private def S844 := ckp4 0 1 130450944 15330446286848 7665716848125 89 11245
private def S845 := ckp4 0 1 130450944 15330446286848 7665716848125 3146 4953
private lemma O846 : gBB 1 4953 130450944 15330446286848 7665716848125 = true :=
  gBB_succ (k := 0) (qloop_seg (gBB 0) 1 130450944 15330446286848 7665716848125 3146 96854 4953 S845.down (qloop_seg (gBB 0) 1 130450944 15330446286848 7665716848125 89 96765 11245 S844.down T843.down))

private def E847 := ckp6 4951 645862624212 3095809024 1548316875 99 24512401 24517353
private def T848 := ckp3 0 1 96772 11415 130293045 15349021140992 7675006749375
private def S849 := ckp4 0 1 130293045 15349021140992 7675006749375 82 11251
private def S850 := ckp4 0 1 130293045 15349021140992 7675006749375 3146 4959
private lemma O851 : gBB 1 4959 130293045 15349021140992 7675006749375 = true :=
  gBB_succ (k := 0) (qloop_seg (gBB 0) 1 130293045 15349021140992 7675006749375 3146 96854 4959 S850.down (qloop_seg (gBB 0) 1 130293045 15349021140992 7675006749375 82 96772 11251 S849.down T848.down))

private def E852 := ckp6 4957 645862624212 3095809024 1548316875 99 24571849 24576807
private def T853 := ckp3 0 1 96804 11381 129509248 15441895411712 7721456255625
private def S854 := ckp4 0 1 129509248 15441895411712 7721456255625 51 11279
private def S855 := ckp4 0 1 129509248 15441895411712 7721456255625 3145 4989
private lemma O856 : gBB 1 4989 129509248 15441895411712 7721456255625 = true :=
  gBB_succ (k := 0) (qloop_seg (gBB 0) 1 129509248 15441895411712 7721456255625 3145 96855 4989 S855.down (qloop_seg (gBB 0) 1 129509248 15441895411712 7721456255625 51 96804 11279 S854.down T853.down))

private def E857 := ckp6 4987 645862624212 3095809024 1548316875 99 24870169 24875157
private def T858 := ckp3 0 1 96810 11375 129353619 15460470265856 7730746156875
private def S859 := ckp4 0 1 129353619 15460470265856 7730746156875 44 11287
private def S860 := ckp4 0 1 129353619 15460470265856 7730746156875 3146 4995
private lemma O861 : gBB 1 4995 129353619 15460470265856 7730746156875 = true :=
  gBB_succ (k := 0) (qloop_seg (gBB 0) 1 129353619 15460470265856 7730746156875 3146 96854 4995 S860.down (qloop_seg (gBB 0) 1 129353619 15460470265856 7730746156875 44 96810 11287 S859.down T858.down))

private def E862 := ckp6 4993 645862624212 3095809024 1548316875 99 24930049 24935043
private def T863 := ckp3 0 1 96830 11353 128888969 15516194828288 7758615860625
private def S864 := ckp4 0 1 128888969 15516194828288 7758615860625 23 11307
private def S865 := ckp4 0 1 128888969 15516194828288 7758615860625 3147 5013
private lemma O866 : gBB 1 5013 128888969 15516194828288 7758615860625 = true :=
  gBB_succ (k := 0) (qloop_seg (gBB 0) 1 128888969 15516194828288 7758615860625 3147 96853 5013 S865.down (qloop_seg (gBB 0) 1 128888969 15516194828288 7758615860625 23 96830 11307 S864.down T863.down))

private def E867 := ckp6 5011 645862624212 3095809024 1548316875 99 25110121 25115133
private def T868 := ckp3 0 1 96842 11341 128581052 15553344536576 7777195663125
private def S869 := ckp4 0 1 128581052 15553344536576 7777195663125 11 11319
private def S870 := ckp4 0 1 128581052 15553344536576 7777195663125 3147 5025
private lemma O871 : gBB 1 5025 128581052 15553344536576 7777195663125 = true :=
  gBB_succ (k := 0) (qloop_seg (gBB 0) 1 128581052 15553344536576 7777195663125 3147 96853 5025 S870.down (qloop_seg (gBB 0) 1 128581052 15553344536576 7777195663125 11 96842 11319 S869.down T868.down))

private def E872 := ckp6 5023 645862624212 3095809024 1548316875 99 25230529 25235553
private def T873 := ckp3 0 1 96900 11279 127213437 15720518223872 7860804774375
private def S874 := ckp4 0 1 127213437 15720518223872 7860804774375 3100 5079
private lemma O875 : gBB 1 5079 127213437 15720518223872 7860804774375 = true :=
  gBB_succ (k := 0) (qloop_seg (gBB 0) 1 127213437 15720518223872 7860804774375 3100 96900 5079 S874.down T873.down)

private def E876 := ckp6 5077 645862624212 3095809024 1548316875 99 25775929 25781007
private def T877 := ckp3 0 1 96925 11253 126614903 15794817640448 7897964379375
private def S878 := ckp4 0 1 126614903 15794817640448 7897964379375 3075 5103
private lemma O879 : gBB 1 5103 126614903 15794817640448 7897964379375 = true :=
  gBB_succ (k := 0) (qloop_seg (gBB 0) 1 126614903 15794817640448 7897964379375 3075 96925 5103 S878.down T877.down)

private def E880 := ckp6 5101 645862624212 3095809024 1548316875 99 26020201 26025303
private def T881 := ckp3 0 1 96931 11247 126466149 15813392494592 7907254280625
private def S882 := ckp4 0 1 126466149 15813392494592 7907254280625 3069 5109
private lemma O883 : gBB 1 5109 126466149 15813392494592 7907254280625 = true :=
  gBB_succ (k := 0) (qloop_seg (gBB 0) 1 126466149 15813392494592 7907254280625 3069 96931 5109 S882.down T881.down)

private def E884 := ckp6 5107 645862624212 3095809024 1548316875 99 26081449 26086557
private def T885 := ckp3 0 1 96937 11241 126317743 15831967348736 7916544181875
private def S886 := ckp4 0 1 126317743 15831967348736 7916544181875 3063 5115
private lemma O887 : gBB 1 5115 126317743 15831967348736 7916544181875 = true :=
  gBB_succ (k := 0) (qloop_seg (gBB 0) 1 126317743 15831967348736 7916544181875 3063 96937 5115 S886.down T885.down)

private def E888 := ckp6 5113 645862624212 3095809024 1548316875 99 26142769 26147883
private def T889 := ckp3 0 1 96994 11181 124997604 15999141036032 8000153293125
private def S890 := ckp4 0 1 124997604 15999141036032 8000153293125 3006 5169
private lemma O891 : gBB 1 5169 124997604 15999141036032 8000153293125 = true :=
  gBB_succ (k := 0) (qloop_seg (gBB 0) 1 124997604 15999141036032 8000153293125 3006 96994 5169 S890.down T889.down)

private def E892 := ckp6 5167 645862624212 3095809024 1548316875 99 26697889 26703057
private def T893 := ckp3 0 1 97056 11117 123562774 16184889577472 8093052305625
private def S894 := ckp4 0 1 123562774 16184889577472 8093052305625 2944 5229
private lemma O895 : gBB 1 5229 123562774 16184889577472 8093052305625 = true :=
  gBB_succ (k := 0) (qloop_seg (gBB 0) 1 123562774 16184889577472 8093052305625 2944 97056 5229 S894.down T893.down)

private def E896 := ckp6 5227 645862624212 3095809024 1548316875 99 27321529 27326757
private def T897 := ckp3 0 1 97062 11111 123421101 16203464431616 8102342206875
private def S898 := ckp4 0 1 123421101 16203464431616 8102342206875 2938 5235
private lemma O899 : gBB 1 5235 123421101 16203464431616 8102342206875 = true :=
  gBB_succ (k := 0) (qloop_seg (gBB 0) 1 123421101 16203464431616 8102342206875 2938 97062 5235 S898.down T897.down)

private def E900 := ckp6 5233 645862624212 3095809024 1548316875 99 27384289 27389523
private def T901 := ckp3 0 1 97081 11091 122998024 16259188994048 8130211910625
private def S902 := ckp4 0 1 122998024 16259188994048 8130211910625 2919 5253
private lemma O903 : gBB 1 5253 122998024 16259188994048 8130211910625 = true :=
  gBB_succ (k := 0) (qloop_seg (gBB 0) 1 122998024 16259188994048 8130211910625 2919 97081 5253 S902.down T901.down)

private def E904 := ckp6 5251 645862624212 3095809024 1548316875 99 27573001 27578253
private def T905 := ckp3 0 1 97112 11059 122299303 16352063264768 8176661416875
private def S906 := ckp4 0 1 122299303 16352063264768 8176661416875 2888 5283
private lemma O907 : gBB 1 5283 122299303 16352063264768 8176661416875 = true :=
  gBB_succ (k := 0) (qloop_seg (gBB 0) 1 122299303 16352063264768 8176661416875 2888 97112 5283 S906.down T905.down)

private def E908 := ckp6 5281 645862624212 3095809024 1548316875 99 27888961 27894243
private def T909 := ckp3 0 1 97154 11017 121334327 16482087243776 8241690725625
private def S910 := ckp4 0 1 121334327 16482087243776 8241690725625 2846 5325
private lemma O911 : gBB 1 5325 121334327 16482087243776 8241690725625 = true :=
  gBB_succ (k := 0) (qloop_seg (gBB 0) 1 121334327 16482087243776 8241690725625 2846 97154 5325 S910.down T909.down)

private def E912 := ckp6 5323 645862624212 3095809024 1548316875 99 28334329 28339653
private def T913 := ckp3 0 1 97179 10991 120789718 16556386660352 8278850330625
private def S914 := ckp4 0 1 120789718 16556386660352 8278850330625 2821 5349
private lemma O915 : gBB 1 5349 120789718 16556386660352 8278850330625 = true :=
  gBB_succ (k := 0) (qloop_seg (gBB 0) 1 120789718 16556386660352 8278850330625 2821 97179 5349 S914.down T913.down)

private def E916 := ckp6 5347 645862624212 3095809024 1548316875 99 28590409 28595757
private def T917 := ckp3 0 1 97185 10985 120654329 16574961514496 8288140231875
private def S918 := ckp4 0 1 120654329 16574961514496 8288140231875 2815 5355
private lemma O919 : gBB 1 5355 120654329 16574961514496 8288140231875 = true :=
  gBB_succ (k := 0) (qloop_seg (gBB 0) 1 120654329 16574961514496 8288140231875 2815 97185 5355 S918.down T917.down)

private def E920 := ckp6 5353 645862624212 3095809024 1548316875 99 28654609 28659963
private def T921 := ckp3 0 1 97239 10931 119449347 16742135201792 8371749343125
private def S922 := ckp4 0 1 119449347 16742135201792 8371749343125 2761 5409
private lemma O923 : gBB 1 5409 119449347 16742135201792 8371749343125 = true :=
  gBB_succ (k := 0) (qloop_seg (gBB 0) 1 119449347 16742135201792 8371749343125 2761 97239 5409 S922.down T921.down)

private def E924 := ckp6 5407 645862624212 3095809024 1548316875 99 29235649 29241057
private def T925 := ckp3 0 1 97245 10925 119316945 16760710055936 8381039244375
private def S926 := ckp4 0 1 119316945 16760710055936 8381039244375 2755 5415
private lemma O927 : gBB 1 5415 119316945 16760710055936 8381039244375 = true :=
  gBB_succ (k := 0) (qloop_seg (gBB 0) 1 119316945 16760710055936 8381039244375 2755 97245 5415 S926.down T925.down)

private def E928 := ckp6 5413 645862624212 3095809024 1548316875 99 29300569 29305983
private def T929 := ckp3 0 1 97263 10907 118921492 16816434618368 8408908948125
private def S930 := ckp4 0 1 118921492 16816434618368 8408908948125 2737 5433
private lemma O931 : gBB 1 5433 118921492 16816434618368 8408908948125 = true :=
  gBB_succ (k := 0) (qloop_seg (gBB 0) 1 118921492 16816434618368 8408908948125 2737 97263 5433 S930.down T929.down)

private def E932 := ckp6 5431 645862624212 3095809024 1548316875 99 29495761 29501193
private def T933 := ckp3 0 1 97269 10901 118790256 16835009472512 8418198849375
private def S934 := ckp4 0 1 118790256 16835009472512 8418198849375 2731 5439
private lemma O935 : gBB 1 5439 118790256 16835009472512 8418198849375 = true :=
  gBB_succ (k := 0) (qloop_seg (gBB 0) 1 118790256 16835009472512 8418198849375 2731 97269 5439 S934.down T933.down)

private def E936 := ckp6 5437 645862624212 3095809024 1548316875 99 29560969 29566407
private def T937 := ckp3 0 1 97275 10895 118659309 16853584326656 8427488750625
private def S938 := ckp4 0 1 118659309 16853584326656 8427488750625 2725 5445
private lemma O939 : gBB 1 5445 118659309 16853584326656 8427488750625 = true :=
  gBB_succ (k := 0) (qloop_seg (gBB 0) 1 118659309 16853584326656 8427488750625 2725 97275 5445 S938.down T937.down)

private def E940 := ckp6 5443 645862624212 3095809024 1548316875 99 29626249 29631693
private def T941 := ckp3 0 1 97335 10835 117365550 17039332868096 8520387763125
private def S942 := ckp4 0 1 117365550 17039332868096 8520387763125 2665 5505
private lemma O943 : gBB 1 5505 117365550 17039332868096 8520387763125 = true :=
  gBB_succ (k := 0) (qloop_seg (gBB 0) 1 117365550 17039332868096 8520387763125 2665 97335 5505 S942.down T941.down)

private def E944 := ckp6 5503 645862624212 3095809024 1548316875 99 30283009 30288513
private def T945 := ckp3 0 1 97353 10817 116982906 17095057430528 8548257466875
private def S946 := ckp4 0 1 116982906 17095057430528 8548257466875 2647 5523
private lemma O947 : gBB 1 5523 116982906 17095057430528 8548257466875 = true :=
  gBB_succ (k := 0) (qloop_seg (gBB 0) 1 116982906 17095057430528 8548257466875 2647 97353 5523 S946.down T945.down)

private def E948 := ckp6 5521 645862624212 3095809024 1548316875 99 30481441 30486963
private def T949 := ckp3 0 1 97359 10811 116855911 17113632284672 8557547368125
private def S950 := ckp4 0 1 116855911 17113632284672 8557547368125 2641 5529
private lemma O951 : gBB 1 5529 116855911 17113632284672 8557547368125 = true :=
  gBB_succ (k := 0) (qloop_seg (gBB 0) 1 116855911 17113632284672 8557547368125 2641 97359 5529 S950.down T949.down)

private def E952 := ckp6 5527 645862624212 3095809024 1548316875 99 30547729 30553257
private def T953 := ckp3 0 1 97389 10781 116225053 17206506555392 8603996874375
private def S954 := ckp4 0 1 116225053 17206506555392 8603996874375 2611 5559
private lemma O955 : gBB 1 5559 116225053 17206506555392 8603996874375 = true :=
  gBB_succ (k := 0) (qloop_seg (gBB 0) 1 116225053 17206506555392 8603996874375 2611 97389 5559 S954.down T953.down)

private def E956 := ckp6 5557 645862624212 3095809024 1548316875 99 30880249 30885807
private def T957 := ckp3 0 1 97395 10775 116099698 17225081409536 8613286775625
private def S958 := ckp4 0 1 116099698 17225081409536 8613286775625 2605 5565
private lemma O959 : gBB 1 5565 116099698 17225081409536 8613286775625 = true :=
  gBB_succ (k := 0) (qloop_seg (gBB 0) 1 116099698 17225081409536 8613286775625 2605 97395 5565 S958.down T957.down)

private def E960 := ckp6 5563 645862624212 3095809024 1548316875 99 30946969 30952533
private def T961 := ckp3 1 2 95790 8645 645862624212 3095809024 1548316875
private def S962 := ckp4 1 2 645862624212 3095809024 1548316875 176 8293
private def S963 := ckp4 1 2 645862624212 3095809024 1548316875 96 8101
private def S964 := ckp4 1 2 645862624212 3095809024 1548316875 54 7993
private def S965 := ckp4 1 2 645862624212 3095809024 1548316875 33 7927
private def S966 := ckp4 1 2 645862624212 3095809024 1548316875 30 7867
private def S967 := ckp4 1 2 645862624212 3095809024 1548316875 63 7741
private def S968 := ckp4 1 2 645862624212 3095809024 1548316875 27 7687
private def S969 := ckp4 1 2 645862624212 3095809024 1548316875 48 7591
private def S970 := ckp4 1 2 645862624212 3095809024 1548316875 15 7561
private def S971 := ckp4 1 2 645862624212 3095809024 1548316875 27 7507
private def S972 := ckp4 1 2 645862624212 3095809024 1548316875 45 7417
private def S973 := ckp4 1 2 645862624212 3095809024 1548316875 12 7393
private def S974 := ckp4 1 2 645862624212 3095809024 1548316875 21 7351
private def S975 := ckp4 1 2 645862624212 3095809024 1548316875 15 7321
private def S976 := ckp4 1 2 645862624212 3095809024 1548316875 12 7297
private def S977 := ckp4 1 2 645862624212 3095809024 1548316875 27 7243
private def S978 := ckp4 1 2 645862624212 3095809024 1548316875 15 7213
private def S979 := ckp4 1 2 645862624212 3095809024 1548316875 59 7095
private def S980 := ckp4 1 2 645862624212 3095809024 1548316875 19 7057
private def S981 := ckp4 1 2 645862624212 3095809024 1548316875 15 7027
private def S982 := ckp4 1 2 645862624212 3095809024 1548316875 15 6997
private def S983 := ckp4 1 2 645862624212 3095809024 1548316875 15 6967
private def S984 := ckp4 1 2 645862624212 3095809024 1548316875 3 6961
private def S985 := ckp4 1 2 645862624212 3095809024 1548316875 9 6943
private def S986 := ckp4 1 2 645862624212 3095809024 1548316875 18 6907
private def S987 := ckp4 1 2 645862624212 3095809024 1548316875 3 6901
private def S988 := ckp4 1 2 645862624212 3095809024 1548316875 9 6883
private def S989 := ckp4 1 2 645862624212 3095809024 1548316875 6 6871
private def S990 := ckp4 1 2 645862624212 3095809024 1548316875 15 6841
private def S991 := ckp4 1 2 645862624212 3095809024 1548316875 9 6823
private def S992 := ckp4 1 2 645862624212 3095809024 1548316875 15 6793
private def S993 := ckp4 1 2 645862624212 3095809024 1548316875 6 6781
private def S994 := ckp4 1 2 645862624212 3095809024 1548316875 9 6763
private def S995 := ckp4 1 2 645862624212 3095809024 1548316875 15 6733
private def S996 := ckp4 1 2 645862624212 3095809024 1548316875 15 6703
private def S997 := ckp4 1 2 645862624212 3095809024 1548316875 6 6691
private def S998 := ckp4 1 2 645862624212 3095809024 1548316875 9 6673
private def S999 := ckp4 1 2 645862624212 3095809024 1548316875 3 6667
private def S1000 := ckp4 1 2 645862624212 3095809024 1548316875 3 6661
private def S1001 := ckp4 1 2 645862624212 3095809024 1548316875 12 6637
private def S1002 := ckp4 1 2 645862624212 3095809024 1548316875 15 6607
private def S1003 := ckp4 1 2 645862624212 3095809024 1548316875 18 6571
private def S1004 := ckp4 1 2 645862624212 3095809024 1548316875 9 6553
private def S1005 := ckp4 1 2 645862624212 3095809024 1548316875 3 6547
private def S1006 := ckp4 1 2 645862624212 3095809024 1548316875 33 6481
private def S1007 := ckp4 1 2 645862624212 3095809024 1548316875 15 6451
private def S1008 := ckp4 1 2 645862624212 3095809024 1548316875 12 6427
private def S1009 := ckp4 1 2 645862624212 3095809024 1548316875 3 6421
private def S1010 := ckp4 1 2 645862624212 3095809024 1548316875 12 6397
private def S1011 := ckp4 1 2 645862624212 3095809024 1548316875 12 6373
private def S1012 := ckp4 1 2 645862624212 3095809024 1548316875 3 6367
private def S1013 := ckp4 1 2 645862624212 3095809024 1548316875 3 6361
private def S1014 := ckp4 1 2 645862624212 3095809024 1548316875 9 6343
private def S1015 := ckp4 1 2 645862624212 3095809024 1548316875 3 6337
private def S1016 := ckp4 1 2 645862624212 3095809024 1548316875 12 6313
private def S1017 := ckp4 1 2 645862624212 3095809024 1548316875 15 6283
private def S1018 := ckp4 1 2 645862624212 3095809024 1548316875 3 6277
private def S1019 := ckp4 1 2 645862624212 3095809024 1548316875 3 6271
private def S1020 := ckp4 1 2 645862624212 3095809024 1548316875 12 6247
private def S1021 := ckp4 1 2 645862624212 3095809024 1548316875 15 6217
private def S1022 := ckp4 1 2 645862624212 3095809024 1548316875 3 6211
private def S1023 := ckp4 1 2 645862624212 3095809024 1548316875 30 6151
private def S1024 := ckp4 1 2 645862624212 3095809024 1548316875 9 6133
private def S1025 := ckp4 1 2 645862624212 3095809024 1548316875 6 6121
private def S1026 := ckp4 1 2 645862624212 3095809024 1548316875 15 6091
private def S1027 := ckp4 1 2 645862624212 3095809024 1548316875 9 6073
private def S1028 := ckp4 1 2 645862624212 3095809024 1548316875 3 6067
private def S1029 := ckp4 1 2 645862624212 3095809024 1548316875 12 6043
private def S1030 := ckp4 1 2 645862624212 3095809024 1548316875 3 6037
private def S1031 := ckp4 1 2 645862624212 3095809024 1548316875 15 6007
private def S1032 := ckp4 1 2 645862624212 3095809024 1548316875 27 5953
private def S1033 := ckp4 1 2 645862624212 3095809024 1548316875 15 5923
private def S1034 := ckp4 1 2 645862624212 3095809024 1548316875 3 5917
private def S1035 := ckp4 1 2 645862624212 3095809024 1548316875 18 5881
private def S1036 := ckp4 1 2 645862624212 3095809024 1548316875 12 5857
private def S1037 := ckp4 1 2 645862624212 3095809024 1548316875 3 5851
private def S1038 := ckp4 1 2 645862624212 3095809024 1548316875 12 5827
private def S1039 := ckp4 1 2 645862624212 3095809024 1548316875 3 5821
private def S1040 := ckp4 1 2 645862624212 3095809024 1548316875 15 5791
private def S1041 := ckp4 1 2 645862624212 3095809024 1548316875 24 5743
private def S1042 := ckp4 1 2 645862624212 3095809024 1548316875 3 5737
private def S1043 := ckp4 1 2 645862624212 3095809024 1548316875 18 5701
private def S1044 := ckp4 1 2 645862624212 3095809024 1548316875 9 5683
private def S1045 := ckp4 1 2 645862624212 3095809024 1548316875 6 5671
private def S1046 := ckp4 1 2 645862624212 3095809024 1548316875 9 5653
private def S1047 := ckp4 1 2 645862624212 3095809024 1548316875 3 5647
private def S1048 := ckp4 1 2 645862624212 3095809024 1548316875 3 5641
private def S1049 := ckp4 1 2 645862624212 3095809024 1548316875 27 5587
private def S1050 := ckp4 1 2 645862624212 3095809024 1548316875 3 5581
private def S1051 := ckp4 1 2 645862624212 3095809024 1548316875 8 5565
private def S1052 := ckp4 1 2 645862624212 3095809024 1548316875 2 5559
private def S1053 := ckp4 1 2 645862624212 3095809024 1548316875 14 5529
private def S1054 := ckp4 1 2 645862624212 3095809024 1548316875 2 5523
private def S1055 := ckp4 1 2 645862624212 3095809024 1548316875 8 5505
private def S1056 := ckp4 1 2 645862624212 3095809024 1548316875 29 5445
private def S1057 := ckp4 1 2 645862624212 3095809024 1548316875 2 5439
private def S1058 := ckp4 1 2 645862624212 3095809024 1548316875 2 5433
private def S1059 := ckp4 1 2 645862624212 3095809024 1548316875 8 5415
private def S1060 := ckp4 1 2 645862624212 3095809024 1548316875 2 5409
private def S1061 := ckp4 1 2 645862624212 3095809024 1548316875 26 5355
private def S1062 := ckp4 1 2 645862624212 3095809024 1548316875 2 5349
private def S1063 := ckp4 1 2 645862624212 3095809024 1548316875 11 5325
private def S1064 := ckp4 1 2 645862624212 3095809024 1548316875 20 5283
private def S1065 := ckp4 1 2 645862624212 3095809024 1548316875 14 5253
private def S1066 := ckp4 1 2 645862624212 3095809024 1548316875 8 5235
private def S1067 := ckp4 1 2 645862624212 3095809024 1548316875 2 5229
private def S1068 := ckp4 1 2 645862624212 3095809024 1548316875 29 5169
private def S1069 := ckp4 1 2 645862624212 3095809024 1548316875 26 5115
private def S1070 := ckp4 1 2 645862624212 3095809024 1548316875 2 5109
private def S1071 := ckp4 1 2 645862624212 3095809024 1548316875 2 5103
private def S1072 := ckp4 1 2 645862624212 3095809024 1548316875 11 5079
private def S1073 := ckp4 1 2 645862624212 3095809024 1548316875 26 5025
private def S1074 := ckp4 1 2 645862624212 3095809024 1548316875 5 5013
private def S1075 := ckp4 1 2 645862624212 3095809024 1548316875 8 4995
private def S1076 := ckp4 1 2 645862624212 3095809024 1548316875 2 4989
private def S1077 := ckp4 1 2 645862624212 3095809024 1548316875 14 4959
private def S1078 := ckp4 1 2 645862624212 3095809024 1548316875 2 4953
private def S1079 := ckp4 1 2 645862624212 3095809024 1548316875 8 4935
private def S1080 := ckp4 1 2 645862624212 3095809024 1548316875 14 4905
private def S1081 := ckp4 1 2 645862624212 3095809024 1548316875 2 4899
private def S1082 := ckp4 1 2 645862624212 3095809024 1548316875 2 4893
private def S1083 := ckp4 1 2 645862624212 3095809024 1548316875 14 4863
private def S1084 := ckp4 1 2 645862624212 3095809024 1548316875 14 4833
private def S1085 := ckp4 1 2 645862624212 3095809024 1548316875 8 4815
private def S1086 := ckp4 1 2 645862624212 3095809024 1548316875 5 4803
private def S1087 := ckp4 1 2 645862624212 3095809024 1548316875 38 4725
private def S1088 := ckp4 1 2 645862624212 3095809024 1548316875 2 4719
private def S1089 := ckp4 1 2 645862624212 3095809024 1548316875 26 4665
private def S1090 := ckp4 1 2 645862624212 3095809024 1548316875 2 4659
private def S1091 := ckp4 1 2 645862624212 3095809024 1548316875 2 4653
private def S1092 := ckp4 1 2 645862624212 3095809024 1548316875 14 4623
private def S1093 := ckp4 1 2 645862624212 3095809024 1548316875 8 4605
private def S1094 := ckp4 1 2 645862624212 3095809024 1548316875 2 4599
private def S1095 := ckp4 1 2 645862624212 3095809024 1548316875 2 4593
private def S1096 := ckp4 1 2 645862624212 3095809024 1548316875 11 4569
private def S1097 := ckp4 1 2 645862624212 3095809024 1548316875 2 4563
private def S1098 := ckp4 1 2 645862624212 3095809024 1548316875 23 4515
private def S1099 := ckp4 1 2 645862624212 3095809024 1548316875 14 4485
private def S1100 := ckp4 1 2 645862624212 3095809024 1548316875 14 4455
private def S1101 := ckp4 1 2 645862624212 3095809024 1548316875 2 4449
private def S1102 := ckp4 1 2 645862624212 3095809024 1548316875 2 4443
private def S1103 := ckp4 1 2 645862624212 3095809024 1548316875 8 4425
private def S1104 := ckp4 1 2 645862624212 3095809024 1548316875 29 4365
private def S1105 := ckp4 1 2 645862624212 3095809024 1548316875 2 4359
private def S1106 := ckp4 1 2 645862624212 3095809024 1548316875 14 4329
private def S1107 := ckp4 1 2 645862624212 3095809024 1548316875 14 4299
private def S1108 := ckp4 1 2 645862624212 3095809024 1548316875 11 4275
private def S1109 := ckp4 1 2 645862624212 3095809024 1548316875 5 4263
private def S1110 := ckp4 1 2 645862624212 3095809024 1548316875 8 4245
private def S1111 := ckp4 1 2 645862624212 3095809024 1548316875 20 4203
private def S1112 := ckp4 1 2 645862624212 3095809024 1548316875 11 4179
private def S1113 := ckp4 1 2 645862624212 3095809024 1548316875 11 4155
private def S1114 := ckp4 1 2 645862624212 3095809024 1548316875 20 4113
private def S1115 := ckp4 1 2 645862624212 3095809024 1548316875 11 4089
private def S1116 := ckp4 1 2 645862624212 3095809024 1548316875 14 4059
private def S1117 := ckp4 1 2 645862624212 3095809024 1548316875 2 4053
private def S1118 := ckp4 1 2 645862624212 3095809024 1548316875 11 4029
private def S1119 := ckp4 1 2 645862624212 3095809024 1548316875 2 4023
private def S1120 := ckp4 1 2 645862624212 3095809024 1548316875 8 4005
private def S1121 := ckp4 1 2 645862624212 3095809024 1548316875 17 3969
private def S1122 := ckp4 1 2 645862624212 3095809024 1548316875 11 3945
private def S1123 := ckp4 1 2 645862624212 3095809024 1548316875 5 3933
private def S1124 := ckp4 1 2 645862624212 3095809024 1548316875 11 3909
private def S1125 := ckp4 1 2 645862624212 3095809024 1548316875 14 3879
private def S1126 := ckp4 1 2 645862624212 3095809024 1548316875 11 3855
private def S1127 := ckp4 1 2 645862624212 3095809024 1548316875 2 3849
private def S1128 := ckp4 1 2 645862624212 3095809024 1548316875 11 3825
private def S1129 := ckp4 1 2 645862624212 3095809024 1548316875 14 3795
private def S1130 := ckp4 1 2 645862624212 3095809024 1548316875 1784 225
private lemma O1131 : gBB 2 225 645862624212 3095809024 1548316875 = true :=
  gBB_succ (k := 1) (qloop_seg (gBB 1) 2 645862624212 3095809024 1548316875 1784 98216 225 S1130.down (qloop_seg (gBB 1) 2 645862624212 3095809024 1548316875 1 98215 3793 (seg_one1 (rec := (gBB 1)) (j := 2) (cap := 645862624212) (num := 3095809024) (den := 1548316875) (q := 3793) (eloop_cons (rec := (gBB 1)) (j := 2) (q := 3793) (cap := 645862624212) (num := 3095809024) (den := 1548316875) (n := 99) (pw := 3793) (s := 3794) (rec_ok (a := gtest 11745499437056 5872765906875) O591) E592.down)) (qloop_seg (gBB 1) 2 645862624212 3095809024 1548316875 14 98201 3795 S1129.down (qloop_seg (gBB 1) 2 645862624212 3095809024 1548316875 1 98200 3823 (seg_one1 (rec := (gBB 1)) (j := 2) (cap := 645862624212) (num := 3095809024) (den := 1548316875) (q := 3823) (eloop_cons (rec := (gBB 1)) (j := 2) (q := 3823) (cap := 645862624212) (num := 3095809024) (den := 1548316875) (n := 99) (pw := 3823) (s := 3824) (rec_ok (a := gtest 11838373707776 5919215413125) O596) E597.down)) (qloop_seg (gBB 1) 2 645862624212 3095809024 1548316875 11 98189 3825 S1128.down (qloop_seg (gBB 1) 2 645862624212 3095809024 1548316875 1 98188 3847 (seg_one1 (rec := (gBB 1)) (j := 2) (cap := 645862624212) (num := 3095809024) (den := 1548316875) (q := 3847) (eloop_cons (rec := (gBB 1)) (j := 2) (q := 3847) (cap := 645862624212) (num := 3095809024) (den := 1548316875) (n := 99) (pw := 3847) (s := 3848) (rec_ok (a := gtest 11912673124352 5956375018125) O601) E602.down)) (qloop_seg (gBB 1) 2 645862624212 3095809024 1548316875 2 98186 3849 S1127.down (qloop_seg (gBB 1) 2 645862624212 3095809024 1548316875 1 98185 3853 (seg_one1 (rec := (gBB 1)) (j := 2) (cap := 645862624212) (num := 3095809024) (den := 1548316875) (q := 3853) (eloop_cons (rec := (gBB 1)) (j := 2) (q := 3853) (cap := 645862624212) (num := 3095809024) (den := 1548316875) (n := 99) (pw := 3853) (s := 3854) (rec_ok (a := gtest 11931247978496 5965664919375) O606) E607.down)) (qloop_seg (gBB 1) 2 645862624212 3095809024 1548316875 11 98174 3855 S1126.down (qloop_seg (gBB 1) 2 645862624212 3095809024 1548316875 1 98173 3877 (seg_one1 (rec := (gBB 1)) (j := 2) (cap := 645862624212) (num := 3095809024) (den := 1548316875) (q := 3877) (eloop_cons (rec := (gBB 1)) (j := 2) (q := 3877) (cap := 645862624212) (num := 3095809024) (den := 1548316875) (n := 99) (pw := 3877) (s := 3878) (rec_ok (a := gtest 12005547395072 6002824524375) O611) E612.down)) (qloop_seg (gBB 1) 2 645862624212 3095809024 1548316875 14 98159 3879 S1125.down (qloop_seg (gBB 1) 2 645862624212 3095809024 1548316875 1 98158 3907 (seg_one1 (rec := (gBB 1)) (j := 2) (cap := 645862624212) (num := 3095809024) (den := 1548316875) (q := 3907) (eloop_cons (rec := (gBB 1)) (j := 2) (q := 3907) (cap := 645862624212) (num := 3095809024) (den := 1548316875) (n := 99) (pw := 3907) (s := 3908) (rec_ok (a := gtest 12098421665792 6049274030625) O616) E617.down)) (qloop_seg (gBB 1) 2 645862624212 3095809024 1548316875 11 98147 3909 S1124.down (qloop_seg (gBB 1) 2 645862624212 3095809024 1548316875 1 98146 3931 (seg_one1 (rec := (gBB 1)) (j := 2) (cap := 645862624212) (num := 3095809024) (den := 1548316875) (q := 3931) (eloop_cons (rec := (gBB 1)) (j := 2) (q := 3931) (cap := 645862624212) (num := 3095809024) (den := 1548316875) (n := 99) (pw := 3931) (s := 3932) (rec_ok (a := gtest 12172721082368 6086433635625) O621) E622.down)) (qloop_seg (gBB 1) 2 645862624212 3095809024 1548316875 5 98141 3933 S1123.down (qloop_seg (gBB 1) 2 645862624212 3095809024 1548316875 1 98140 3943 (seg_one1 (rec := (gBB 1)) (j := 2) (cap := 645862624212) (num := 3095809024) (den := 1548316875) (q := 3943) (eloop_cons (rec := (gBB 1)) (j := 2) (q := 3943) (cap := 645862624212) (num := 3095809024) (den := 1548316875) (n := 99) (pw := 3943) (s := 3944) (rec_ok (a := gtest 12209870790656 6105013438125) O626) E627.down)) (qloop_seg (gBB 1) 2 645862624212 3095809024 1548316875 11 98129 3945 S1122.down (qloop_seg (gBB 1) 2 645862624212 3095809024 1548316875 1 98128 3967 (seg_one1 (rec := (gBB 1)) (j := 2) (cap := 645862624212) (num := 3095809024) (den := 1548316875) (q := 3967) (eloop_cons (rec := (gBB 1)) (j := 2) (q := 3967) (cap := 645862624212) (num := 3095809024) (den := 1548316875) (n := 99) (pw := 3967) (s := 3968) (rec_ok (a := gtest 12284170207232 6142173043125) O631) E632.down)) (qloop_seg (gBB 1) 2 645862624212 3095809024 1548316875 17 98111 3969 S1121.down (qloop_seg (gBB 1) 2 645862624212 3095809024 1548316875 1 98110 4003 (seg_one1 (rec := (gBB 1)) (j := 2) (cap := 645862624212) (num := 3095809024) (den := 1548316875) (q := 4003) (eloop_cons (rec := (gBB 1)) (j := 2) (q := 4003) (cap := 645862624212) (num := 3095809024) (den := 1548316875) (n := 99) (pw := 4003) (s := 4004) (rec_ok (a := gtest 12395619332096 6197912450625) O636) E637.down)) (qloop_seg (gBB 1) 2 645862624212 3095809024 1548316875 8 98102 4005 S1120.down (qloop_seg (gBB 1) 2 645862624212 3095809024 1548316875 1 98101 4021 (seg_one1 (rec := (gBB 1)) (j := 2) (cap := 645862624212) (num := 3095809024) (den := 1548316875) (q := 4021) (eloop_cons (rec := (gBB 1)) (j := 2) (q := 4021) (cap := 645862624212) (num := 3095809024) (den := 1548316875) (n := 99) (pw := 4021) (s := 4022) (rec_ok (a := gtest 12451343894528 6225782154375) O641) E642.down)) (qloop_seg (gBB 1) 2 645862624212 3095809024 1548316875 2 98099 4023 S1119.down (qloop_seg (gBB 1) 2 645862624212 3095809024 1548316875 1 98098 4027 (seg_one1 (rec := (gBB 1)) (j := 2) (cap := 645862624212) (num := 3095809024) (den := 1548316875) (q := 4027) (eloop_cons (rec := (gBB 1)) (j := 2) (q := 4027) (cap := 645862624212) (num := 3095809024) (den := 1548316875) (n := 99) (pw := 4027) (s := 4028) (rec_ok (a := gtest 12469918748672 6235072055625) O646) E647.down)) (qloop_seg (gBB 1) 2 645862624212 3095809024 1548316875 11 98087 4029 S1118.down (qloop_seg (gBB 1) 2 645862624212 3095809024 1548316875 1 98086 4051 (seg_one1 (rec := (gBB 1)) (j := 2) (cap := 645862624212) (num := 3095809024) (den := 1548316875) (q := 4051) (eloop_cons (rec := (gBB 1)) (j := 2) (q := 4051) (cap := 645862624212) (num := 3095809024) (den := 1548316875) (n := 99) (pw := 4051) (s := 4052) (rec_ok (a := gtest 12544218165248 6272231660625) O651) E652.down)) (qloop_seg (gBB 1) 2 645862624212 3095809024 1548316875 2 98084 4053 S1117.down (qloop_seg (gBB 1) 2 645862624212 3095809024 1548316875 1 98083 4057 (seg_one1 (rec := (gBB 1)) (j := 2) (cap := 645862624212) (num := 3095809024) (den := 1548316875) (q := 4057) (eloop_cons (rec := (gBB 1)) (j := 2) (q := 4057) (cap := 645862624212) (num := 3095809024) (den := 1548316875) (n := 99) (pw := 4057) (s := 4058) (rec_ok (a := gtest 12562793019392 6281521561875) O656) E657.down)) (qloop_seg (gBB 1) 2 645862624212 3095809024 1548316875 14 98069 4059 S1116.down (qloop_seg (gBB 1) 2 645862624212 3095809024 1548316875 1 98068 4087 (seg_one1 (rec := (gBB 1)) (j := 2) (cap := 645862624212) (num := 3095809024) (den := 1548316875) (q := 4087) (eloop_cons (rec := (gBB 1)) (j := 2) (q := 4087) (cap := 645862624212) (num := 3095809024) (den := 1548316875) (n := 99) (pw := 4087) (s := 4088) (rec_ok (a := gtest 12655667290112 6327971068125) O661) E662.down)) (qloop_seg (gBB 1) 2 645862624212 3095809024 1548316875 11 98057 4089 S1115.down (qloop_seg (gBB 1) 2 645862624212 3095809024 1548316875 1 98056 4111 (seg_one1 (rec := (gBB 1)) (j := 2) (cap := 645862624212) (num := 3095809024) (den := 1548316875) (q := 4111) (eloop_cons (rec := (gBB 1)) (j := 2) (q := 4111) (cap := 645862624212) (num := 3095809024) (den := 1548316875) (n := 99) (pw := 4111) (s := 4112) (rec_ok (a := gtest 12729966706688 6365130673125) O666) E667.down)) (qloop_seg (gBB 1) 2 645862624212 3095809024 1548316875 20 98036 4113 S1114.down (qloop_seg (gBB 1) 2 645862624212 3095809024 1548316875 1 98035 4153 (seg_one1 (rec := (gBB 1)) (j := 2) (cap := 645862624212) (num := 3095809024) (den := 1548316875) (q := 4153) (eloop_cons (rec := (gBB 1)) (j := 2) (q := 4153) (cap := 645862624212) (num := 3095809024) (den := 1548316875) (n := 99) (pw := 4153) (s := 4154) (rec_ok (a := gtest 12859990685696 6430159981875) O671) E672.down)) (qloop_seg (gBB 1) 2 645862624212 3095809024 1548316875 11 98024 4155 S1113.down (qloop_seg (gBB 1) 2 645862624212 3095809024 1548316875 1 98023 4177 (seg_one1 (rec := (gBB 1)) (j := 2) (cap := 645862624212) (num := 3095809024) (den := 1548316875) (q := 4177) (eloop_cons (rec := (gBB 1)) (j := 2) (q := 4177) (cap := 645862624212) (num := 3095809024) (den := 1548316875) (n := 99) (pw := 4177) (s := 4178) (rec_ok (a := gtest 12934290102272 6467319586875) O676) E677.down)) (qloop_seg (gBB 1) 2 645862624212 3095809024 1548316875 11 98012 4179 S1112.down (qloop_seg (gBB 1) 2 645862624212 3095809024 1548316875 1 98011 4201 (seg_one1 (rec := (gBB 1)) (j := 2) (cap := 645862624212) (num := 3095809024) (den := 1548316875) (q := 4201) (eloop_cons (rec := (gBB 1)) (j := 2) (q := 4201) (cap := 645862624212) (num := 3095809024) (den := 1548316875) (n := 99) (pw := 4201) (s := 4202) (rec_ok (a := gtest 13008589518848 6504479191875) O681) E682.down)) (qloop_seg (gBB 1) 2 645862624212 3095809024 1548316875 20 97991 4203 S1111.down (qloop_seg (gBB 1) 2 645862624212 3095809024 1548316875 1 97990 4243 (seg_one1 (rec := (gBB 1)) (j := 2) (cap := 645862624212) (num := 3095809024) (den := 1548316875) (q := 4243) (eloop_cons (rec := (gBB 1)) (j := 2) (q := 4243) (cap := 645862624212) (num := 3095809024) (den := 1548316875) (n := 99) (pw := 4243) (s := 4244) (rec_ok (a := gtest 13138613497856 6569508500625) O686) E687.down)) (qloop_seg (gBB 1) 2 645862624212 3095809024 1548316875 8 97982 4245 S1110.down (qloop_seg (gBB 1) 2 645862624212 3095809024 1548316875 1 97981 4261 (seg_one1 (rec := (gBB 1)) (j := 2) (cap := 645862624212) (num := 3095809024) (den := 1548316875) (q := 4261) (eloop_cons (rec := (gBB 1)) (j := 2) (q := 4261) (cap := 645862624212) (num := 3095809024) (den := 1548316875) (n := 99) (pw := 4261) (s := 4262) (rec_ok (a := gtest 13194338060288 6597378204375) O691) E692.down)) (qloop_seg (gBB 1) 2 645862624212 3095809024 1548316875 5 97976 4263 S1109.down (qloop_seg (gBB 1) 2 645862624212 3095809024 1548316875 1 97975 4273 (seg_one1 (rec := (gBB 1)) (j := 2) (cap := 645862624212) (num := 3095809024) (den := 1548316875) (q := 4273) (eloop_cons (rec := (gBB 1)) (j := 2) (q := 4273) (cap := 645862624212) (num := 3095809024) (den := 1548316875) (n := 99) (pw := 4273) (s := 4274) (rec_ok (a := gtest 13231487768576 6615958006875) O696) E697.down)) (qloop_seg (gBB 1) 2 645862624212 3095809024 1548316875 11 97964 4275 S1108.down (qloop_seg (gBB 1) 2 645862624212 3095809024 1548316875 1 97963 4297 (seg_one1 (rec := (gBB 1)) (j := 2) (cap := 645862624212) (num := 3095809024) (den := 1548316875) (q := 4297) (eloop_cons (rec := (gBB 1)) (j := 2) (q := 4297) (cap := 645862624212) (num := 3095809024) (den := 1548316875) (n := 99) (pw := 4297) (s := 4298) (rec_ok (a := gtest 13305787185152 6653117611875) O701) E702.down)) (qloop_seg (gBB 1) 2 645862624212 3095809024 1548316875 14 97949 4299 S1107.down (qloop_seg (gBB 1) 2 645862624212 3095809024 1548316875 1 97948 4327 (seg_one1 (rec := (gBB 1)) (j := 2) (cap := 645862624212) (num := 3095809024) (den := 1548316875) (q := 4327) (eloop_cons (rec := (gBB 1)) (j := 2) (q := 4327) (cap := 645862624212) (num := 3095809024) (den := 1548316875) (n := 99) (pw := 4327) (s := 4328) (rec_ok (a := gtest 13398661455872 6699567118125) O706) E707.down)) (qloop_seg (gBB 1) 2 645862624212 3095809024 1548316875 14 97934 4329 S1106.down (qloop_seg (gBB 1) 2 645862624212 3095809024 1548316875 1 97933 4357 (seg_one1 (rec := (gBB 1)) (j := 2) (cap := 645862624212) (num := 3095809024) (den := 1548316875) (q := 4357) (eloop_cons (rec := (gBB 1)) (j := 2) (q := 4357) (cap := 645862624212) (num := 3095809024) (den := 1548316875) (n := 99) (pw := 4357) (s := 4358) (rec_ok (a := gtest 13491535726592 6746016624375) O711) E712.down)) (qloop_seg (gBB 1) 2 645862624212 3095809024 1548316875 2 97931 4359 S1105.down (qloop_seg (gBB 1) 2 645862624212 3095809024 1548316875 1 97930 4363 (seg_one1 (rec := (gBB 1)) (j := 2) (cap := 645862624212) (num := 3095809024) (den := 1548316875) (q := 4363) (eloop_cons (rec := (gBB 1)) (j := 2) (q := 4363) (cap := 645862624212) (num := 3095809024) (den := 1548316875) (n := 99) (pw := 4363) (s := 4364) (rec_ok (a := gtest 13510110580736 6755306525625) O716) E717.down)) (qloop_seg (gBB 1) 2 645862624212 3095809024 1548316875 29 97901 4365 S1104.down (qloop_seg (gBB 1) 2 645862624212 3095809024 1548316875 1 97900 4423 (seg_one1 (rec := (gBB 1)) (j := 2) (cap := 645862624212) (num := 3095809024) (den := 1548316875) (q := 4423) (eloop_cons (rec := (gBB 1)) (j := 2) (q := 4423) (cap := 645862624212) (num := 3095809024) (den := 1548316875) (n := 99) (pw := 4423) (s := 4424) (rec_ok (a := gtest 13695859122176 6848205538125) O721) E722.down)) (qloop_seg (gBB 1) 2 645862624212 3095809024 1548316875 8 97892 4425 S1103.down (qloop_seg (gBB 1) 2 645862624212 3095809024 1548316875 1 97891 4441 (seg_one1 (rec := (gBB 1)) (j := 2) (cap := 645862624212) (num := 3095809024) (den := 1548316875) (q := 4441) (eloop_cons (rec := (gBB 1)) (j := 2) (q := 4441) (cap := 645862624212) (num := 3095809024) (den := 1548316875) (n := 99) (pw := 4441) (s := 4442) (rec_ok (a := gtest 13751583684608 6876075241875) O726) E727.down)) (qloop_seg (gBB 1) 2 645862624212 3095809024 1548316875 2 97889 4443 S1102.down (qloop_seg (gBB 1) 2 645862624212 3095809024 1548316875 1 97888 4447 (seg_one1 (rec := (gBB 1)) (j := 2) (cap := 645862624212) (num := 3095809024) (den := 1548316875) (q := 4447) (eloop_cons (rec := (gBB 1)) (j := 2) (q := 4447) (cap := 645862624212) (num := 3095809024) (den := 1548316875) (n := 99) (pw := 4447) (s := 4448) (rec_ok (a := gtest 13770158538752 6885365143125) O731) E732.down)) (qloop_seg (gBB 1) 2 645862624212 3095809024 1548316875 2 97886 4449 S1101.down (qloop_seg (gBB 1) 2 645862624212 3095809024 1548316875 1 97885 4453 (seg_one1 (rec := (gBB 1)) (j := 2) (cap := 645862624212) (num := 3095809024) (den := 1548316875) (q := 4453) (eloop_cons (rec := (gBB 1)) (j := 2) (q := 4453) (cap := 645862624212) (num := 3095809024) (den := 1548316875) (n := 99) (pw := 4453) (s := 4454) (rec_ok (a := gtest 13788733392896 6894655044375) O736) E737.down)) (qloop_seg (gBB 1) 2 645862624212 3095809024 1548316875 14 97871 4455 S1100.down (qloop_seg (gBB 1) 2 645862624212 3095809024 1548316875 1 97870 4483 (seg_one1 (rec := (gBB 1)) (j := 2) (cap := 645862624212) (num := 3095809024) (den := 1548316875) (q := 4483) (eloop_cons (rec := (gBB 1)) (j := 2) (q := 4483) (cap := 645862624212) (num := 3095809024) (den := 1548316875) (n := 99) (pw := 4483) (s := 4484) (rec_ok (a := gtest 13881607663616 6941104550625) O741) E742.down)) (qloop_seg (gBB 1) 2 645862624212 3095809024 1548316875 14 97856 4485 S1099.down (qloop_seg (gBB 1) 2 645862624212 3095809024 1548316875 1 97855 4513 (seg_one1 (rec := (gBB 1)) (j := 2) (cap := 645862624212) (num := 3095809024) (den := 1548316875) (q := 4513) (eloop_cons (rec := (gBB 1)) (j := 2) (q := 4513) (cap := 645862624212) (num := 3095809024) (den := 1548316875) (n := 99) (pw := 4513) (s := 4514) (rec_ok (a := gtest 13974481934336 6987554056875) O746) E747.down)) (qloop_seg (gBB 1) 2 645862624212 3095809024 1548316875 23 97832 4515 S1098.down (qloop_seg (gBB 1) 2 645862624212 3095809024 1548316875 1 97831 4561 (seg_one1 (rec := (gBB 1)) (j := 2) (cap := 645862624212) (num := 3095809024) (den := 1548316875) (q := 4561) (eloop_cons (rec := (gBB 1)) (j := 2) (q := 4561) (cap := 645862624212) (num := 3095809024) (den := 1548316875) (n := 99) (pw := 4561) (s := 4562) (rec_ok (a := gtest 14123080767488 7061873266875) O751) E752.down)) (qloop_seg (gBB 1) 2 645862624212 3095809024 1548316875 2 97829 4563 S1097.down (qloop_seg (gBB 1) 2 645862624212 3095809024 1548316875 1 97828 4567 (seg_one1 (rec := (gBB 1)) (j := 2) (cap := 645862624212) (num := 3095809024) (den := 1548316875) (q := 4567) (eloop_cons (rec := (gBB 1)) (j := 2) (q := 4567) (cap := 645862624212) (num := 3095809024) (den := 1548316875) (n := 99) (pw := 4567) (s := 4568) (rec_ok (a := gtest 14141655621632 7071163168125) O756) E757.down)) (qloop_seg (gBB 1) 2 645862624212 3095809024 1548316875 11 97817 4569 S1096.down (qloop_seg (gBB 1) 2 645862624212 3095809024 1548316875 1 97816 4591 (seg_one1 (rec := (gBB 1)) (j := 2) (cap := 645862624212) (num := 3095809024) (den := 1548316875) (q := 4591) (eloop_cons (rec := (gBB 1)) (j := 2) (q := 4591) (cap := 645862624212) (num := 3095809024) (den := 1548316875) (n := 99) (pw := 4591) (s := 4592) (rec_ok (a := gtest 14215955038208 7108322773125) O761) E762.down)) (qloop_seg (gBB 1) 2 645862624212 3095809024 1548316875 2 97814 4593 S1095.down (qloop_seg (gBB 1) 2 645862624212 3095809024 1548316875 1 97813 4597 (seg_one1 (rec := (gBB 1)) (j := 2) (cap := 645862624212) (num := 3095809024) (den := 1548316875) (q := 4597) (eloop_cons (rec := (gBB 1)) (j := 2) (q := 4597) (cap := 645862624212) (num := 3095809024) (den := 1548316875) (n := 99) (pw := 4597) (s := 4598) (rec_ok (a := gtest 14234529892352 7117612674375) O766) E767.down)) (qloop_seg (gBB 1) 2 645862624212 3095809024 1548316875 2 97811 4599 S1094.down (qloop_seg (gBB 1) 2 645862624212 3095809024 1548316875 1 97810 4603 (seg_one1 (rec := (gBB 1)) (j := 2) (cap := 645862624212) (num := 3095809024) (den := 1548316875) (q := 4603) (eloop_cons (rec := (gBB 1)) (j := 2) (q := 4603) (cap := 645862624212) (num := 3095809024) (den := 1548316875) (n := 99) (pw := 4603) (s := 4604) (rec_ok (a := gtest 14253104746496 7126902575625) O771) E772.down)) (qloop_seg (gBB 1) 2 645862624212 3095809024 1548316875 8 97802 4605 S1093.down (qloop_seg (gBB 1) 2 645862624212 3095809024 1548316875 1 97801 4621 (seg_one1 (rec := (gBB 1)) (j := 2) (cap := 645862624212) (num := 3095809024) (den := 1548316875) (q := 4621) (eloop_cons (rec := (gBB 1)) (j := 2) (q := 4621) (cap := 645862624212) (num := 3095809024) (den := 1548316875) (n := 99) (pw := 4621) (s := 4622) (rec_ok (a := gtest 14308829308928 7154772279375) O776) E777.down)) (qloop_seg (gBB 1) 2 645862624212 3095809024 1548316875 14 97787 4623 S1092.down (qloop_seg (gBB 1) 2 645862624212 3095809024 1548316875 1 97786 4651 (seg_one1 (rec := (gBB 1)) (j := 2) (cap := 645862624212) (num := 3095809024) (den := 1548316875) (q := 4651) (eloop_cons (rec := (gBB 1)) (j := 2) (q := 4651) (cap := 645862624212) (num := 3095809024) (den := 1548316875) (n := 99) (pw := 4651) (s := 4652) (rec_ok (a := gtest 14401703579648 7201221785625) O781) E782.down)) (qloop_seg (gBB 1) 2 645862624212 3095809024 1548316875 2 97784 4653 S1091.down (qloop_seg (gBB 1) 2 645862624212 3095809024 1548316875 1 97783 4657 (seg_one1 (rec := (gBB 1)) (j := 2) (cap := 645862624212) (num := 3095809024) (den := 1548316875) (q := 4657) (eloop_cons (rec := (gBB 1)) (j := 2) (q := 4657) (cap := 645862624212) (num := 3095809024) (den := 1548316875) (n := 99) (pw := 4657) (s := 4658) (rec_ok (a := gtest 14420278433792 7210511686875) O786) E787.down)) (qloop_seg (gBB 1) 2 645862624212 3095809024 1548316875 2 97781 4659 S1090.down (qloop_seg (gBB 1) 2 645862624212 3095809024 1548316875 1 97780 4663 (seg_one1 (rec := (gBB 1)) (j := 2) (cap := 645862624212) (num := 3095809024) (den := 1548316875) (q := 4663) (eloop_cons (rec := (gBB 1)) (j := 2) (q := 4663) (cap := 645862624212) (num := 3095809024) (den := 1548316875) (n := 99) (pw := 4663) (s := 4664) (rec_ok (a := gtest 14438853287936 7219801588125) O791) E792.down)) (qloop_seg (gBB 1) 2 645862624212 3095809024 1548316875 26 97754 4665 S1089.down (qloop_seg (gBB 1) 2 645862624212 3095809024 1548316875 1 97753 4717 (seg_one1 (rec := (gBB 1)) (j := 2) (cap := 645862624212) (num := 3095809024) (den := 1548316875) (q := 4717) (eloop_cons (rec := (gBB 1)) (j := 2) (q := 4717) (cap := 645862624212) (num := 3095809024) (den := 1548316875) (n := 99) (pw := 4717) (s := 4718) (rec_ok (a := gtest 14606026975232 7303410699375) O796) E797.down)) (qloop_seg (gBB 1) 2 645862624212 3095809024 1548316875 2 97751 4719 S1088.down (qloop_seg (gBB 1) 2 645862624212 3095809024 1548316875 1 97750 4723 (seg_one1 (rec := (gBB 1)) (j := 2) (cap := 645862624212) (num := 3095809024) (den := 1548316875) (q := 4723) (eloop_cons (rec := (gBB 1)) (j := 2) (q := 4723) (cap := 645862624212) (num := 3095809024) (den := 1548316875) (n := 99) (pw := 4723) (s := 4724) (rec_ok (a := gtest 14624601829376 7312700600625) O801) E802.down)) (qloop_seg (gBB 1) 2 645862624212 3095809024 1548316875 38 97712 4725 S1087.down (qloop_seg (gBB 1) 2 645862624212 3095809024 1548316875 1 97711 4801 (seg_one1 (rec := (gBB 1)) (j := 2) (cap := 645862624212) (num := 3095809024) (den := 1548316875) (q := 4801) (eloop_cons (rec := (gBB 1)) (j := 2) (q := 4801) (cap := 645862624212) (num := 3095809024) (den := 1548316875) (n := 99) (pw := 4801) (s := 4802) (rec_ok (a := gtest 14866074933248 7433469316875) O806) E807.down)) (qloop_seg (gBB 1) 2 645862624212 3095809024 1548316875 5 97706 4803 S1086.down (qloop_seg (gBB 1) 2 645862624212 3095809024 1548316875 1 97705 4813 (seg_one1 (rec := (gBB 1)) (j := 2) (cap := 645862624212) (num := 3095809024) (den := 1548316875) (q := 4813) (eloop_cons (rec := (gBB 1)) (j := 2) (q := 4813) (cap := 645862624212) (num := 3095809024) (den := 1548316875) (n := 99) (pw := 4813) (s := 4814) (rec_ok (a := gtest 14903224641536 7452049119375) O811) E812.down)) (qloop_seg (gBB 1) 2 645862624212 3095809024 1548316875 8 97697 4815 S1085.down (qloop_seg (gBB 1) 2 645862624212 3095809024 1548316875 1 97696 4831 (seg_one1 (rec := (gBB 1)) (j := 2) (cap := 645862624212) (num := 3095809024) (den := 1548316875) (q := 4831) (eloop_cons (rec := (gBB 1)) (j := 2) (q := 4831) (cap := 645862624212) (num := 3095809024) (den := 1548316875) (n := 99) (pw := 4831) (s := 4832) (rec_ok (a := gtest 14958949203968 7479918823125) O816) E817.down)) (qloop_seg (gBB 1) 2 645862624212 3095809024 1548316875 14 97682 4833 S1084.down (qloop_seg (gBB 1) 2 645862624212 3095809024 1548316875 1 97681 4861 (seg_one1 (rec := (gBB 1)) (j := 2) (cap := 645862624212) (num := 3095809024) (den := 1548316875) (q := 4861) (eloop_cons (rec := (gBB 1)) (j := 2) (q := 4861) (cap := 645862624212) (num := 3095809024) (den := 1548316875) (n := 99) (pw := 4861) (s := 4862) (rec_ok (a := gtest 15051823474688 7526368329375) O821) E822.down)) (qloop_seg (gBB 1) 2 645862624212 3095809024 1548316875 14 97667 4863 S1083.down (qloop_seg (gBB 1) 2 645862624212 3095809024 1548316875 1 97666 4891 (seg_one1 (rec := (gBB 1)) (j := 2) (cap := 645862624212) (num := 3095809024) (den := 1548316875) (q := 4891) (eloop_cons (rec := (gBB 1)) (j := 2) (q := 4891) (cap := 645862624212) (num := 3095809024) (den := 1548316875) (n := 99) (pw := 4891) (s := 4892) (rec_ok (a := gtest 15144697745408 7572817835625) O826) E827.down)) (qloop_seg (gBB 1) 2 645862624212 3095809024 1548316875 2 97664 4893 S1082.down (qloop_seg (gBB 1) 2 645862624212 3095809024 1548316875 1 97663 4897 (seg_one1 (rec := (gBB 1)) (j := 2) (cap := 645862624212) (num := 3095809024) (den := 1548316875) (q := 4897) (eloop_cons (rec := (gBB 1)) (j := 2) (q := 4897) (cap := 645862624212) (num := 3095809024) (den := 1548316875) (n := 99) (pw := 4897) (s := 4898) (rec_ok (a := gtest 15163272599552 7582107736875) O831) E832.down)) (qloop_seg (gBB 1) 2 645862624212 3095809024 1548316875 2 97661 4899 S1081.down (qloop_seg (gBB 1) 2 645862624212 3095809024 1548316875 1 97660 4903 (seg_one1 (rec := (gBB 1)) (j := 2) (cap := 645862624212) (num := 3095809024) (den := 1548316875) (q := 4903) (eloop_cons (rec := (gBB 1)) (j := 2) (q := 4903) (cap := 645862624212) (num := 3095809024) (den := 1548316875) (n := 99) (pw := 4903) (s := 4904) (rec_ok (a := gtest 15181847453696 7591397638125) O836) E837.down)) (qloop_seg (gBB 1) 2 645862624212 3095809024 1548316875 14 97646 4905 S1080.down (qloop_seg (gBB 1) 2 645862624212 3095809024 1548316875 1 97645 4933 (seg_one1 (rec := (gBB 1)) (j := 2) (cap := 645862624212) (num := 3095809024) (den := 1548316875) (q := 4933) (eloop_cons (rec := (gBB 1)) (j := 2) (q := 4933) (cap := 645862624212) (num := 3095809024) (den := 1548316875) (n := 99) (pw := 4933) (s := 4934) (rec_ok (a := gtest 15274721724416 7637847144375) O841) E842.down)) (qloop_seg (gBB 1) 2 645862624212 3095809024 1548316875 8 97637 4935 S1079.down (qloop_seg (gBB 1) 2 645862624212 3095809024 1548316875 1 97636 4951 (seg_one1 (rec := (gBB 1)) (j := 2) (cap := 645862624212) (num := 3095809024) (den := 1548316875) (q := 4951) (eloop_cons (rec := (gBB 1)) (j := 2) (q := 4951) (cap := 645862624212) (num := 3095809024) (den := 1548316875) (n := 99) (pw := 4951) (s := 4952) (rec_ok (a := gtest 15330446286848 7665716848125) O846) E847.down)) (qloop_seg (gBB 1) 2 645862624212 3095809024 1548316875 2 97634 4953 S1078.down (qloop_seg (gBB 1) 2 645862624212 3095809024 1548316875 1 97633 4957 (seg_one1 (rec := (gBB 1)) (j := 2) (cap := 645862624212) (num := 3095809024) (den := 1548316875) (q := 4957) (eloop_cons (rec := (gBB 1)) (j := 2) (q := 4957) (cap := 645862624212) (num := 3095809024) (den := 1548316875) (n := 99) (pw := 4957) (s := 4958) (rec_ok (a := gtest 15349021140992 7675006749375) O851) E852.down)) (qloop_seg (gBB 1) 2 645862624212 3095809024 1548316875 14 97619 4959 S1077.down (qloop_seg (gBB 1) 2 645862624212 3095809024 1548316875 1 97618 4987 (seg_one1 (rec := (gBB 1)) (j := 2) (cap := 645862624212) (num := 3095809024) (den := 1548316875) (q := 4987) (eloop_cons (rec := (gBB 1)) (j := 2) (q := 4987) (cap := 645862624212) (num := 3095809024) (den := 1548316875) (n := 99) (pw := 4987) (s := 4988) (rec_ok (a := gtest 15441895411712 7721456255625) O856) E857.down)) (qloop_seg (gBB 1) 2 645862624212 3095809024 1548316875 2 97616 4989 S1076.down (qloop_seg (gBB 1) 2 645862624212 3095809024 1548316875 1 97615 4993 (seg_one1 (rec := (gBB 1)) (j := 2) (cap := 645862624212) (num := 3095809024) (den := 1548316875) (q := 4993) (eloop_cons (rec := (gBB 1)) (j := 2) (q := 4993) (cap := 645862624212) (num := 3095809024) (den := 1548316875) (n := 99) (pw := 4993) (s := 4994) (rec_ok (a := gtest 15460470265856 7730746156875) O861) E862.down)) (qloop_seg (gBB 1) 2 645862624212 3095809024 1548316875 8 97607 4995 S1075.down (qloop_seg (gBB 1) 2 645862624212 3095809024 1548316875 1 97606 5011 (seg_one1 (rec := (gBB 1)) (j := 2) (cap := 645862624212) (num := 3095809024) (den := 1548316875) (q := 5011) (eloop_cons (rec := (gBB 1)) (j := 2) (q := 5011) (cap := 645862624212) (num := 3095809024) (den := 1548316875) (n := 99) (pw := 5011) (s := 5012) (rec_ok (a := gtest 15516194828288 7758615860625) O866) E867.down)) (qloop_seg (gBB 1) 2 645862624212 3095809024 1548316875 5 97601 5013 S1074.down (qloop_seg (gBB 1) 2 645862624212 3095809024 1548316875 1 97600 5023 (seg_one1 (rec := (gBB 1)) (j := 2) (cap := 645862624212) (num := 3095809024) (den := 1548316875) (q := 5023) (eloop_cons (rec := (gBB 1)) (j := 2) (q := 5023) (cap := 645862624212) (num := 3095809024) (den := 1548316875) (n := 99) (pw := 5023) (s := 5024) (rec_ok (a := gtest 15553344536576 7777195663125) O871) E872.down)) (qloop_seg (gBB 1) 2 645862624212 3095809024 1548316875 26 97574 5025 S1073.down (qloop_seg (gBB 1) 2 645862624212 3095809024 1548316875 1 97573 5077 (seg_one1 (rec := (gBB 1)) (j := 2) (cap := 645862624212) (num := 3095809024) (den := 1548316875) (q := 5077) (eloop_cons (rec := (gBB 1)) (j := 2) (q := 5077) (cap := 645862624212) (num := 3095809024) (den := 1548316875) (n := 99) (pw := 5077) (s := 5078) (rec_ok (a := gtest 15720518223872 7860804774375) O875) E876.down)) (qloop_seg (gBB 1) 2 645862624212 3095809024 1548316875 11 97562 5079 S1072.down (qloop_seg (gBB 1) 2 645862624212 3095809024 1548316875 1 97561 5101 (seg_one1 (rec := (gBB 1)) (j := 2) (cap := 645862624212) (num := 3095809024) (den := 1548316875) (q := 5101) (eloop_cons (rec := (gBB 1)) (j := 2) (q := 5101) (cap := 645862624212) (num := 3095809024) (den := 1548316875) (n := 99) (pw := 5101) (s := 5102) (rec_ok (a := gtest 15794817640448 7897964379375) O879) E880.down)) (qloop_seg (gBB 1) 2 645862624212 3095809024 1548316875 2 97559 5103 S1071.down (qloop_seg (gBB 1) 2 645862624212 3095809024 1548316875 1 97558 5107 (seg_one1 (rec := (gBB 1)) (j := 2) (cap := 645862624212) (num := 3095809024) (den := 1548316875) (q := 5107) (eloop_cons (rec := (gBB 1)) (j := 2) (q := 5107) (cap := 645862624212) (num := 3095809024) (den := 1548316875) (n := 99) (pw := 5107) (s := 5108) (rec_ok (a := gtest 15813392494592 7907254280625) O883) E884.down)) (qloop_seg (gBB 1) 2 645862624212 3095809024 1548316875 2 97556 5109 S1070.down (qloop_seg (gBB 1) 2 645862624212 3095809024 1548316875 1 97555 5113 (seg_one1 (rec := (gBB 1)) (j := 2) (cap := 645862624212) (num := 3095809024) (den := 1548316875) (q := 5113) (eloop_cons (rec := (gBB 1)) (j := 2) (q := 5113) (cap := 645862624212) (num := 3095809024) (den := 1548316875) (n := 99) (pw := 5113) (s := 5114) (rec_ok (a := gtest 15831967348736 7916544181875) O887) E888.down)) (qloop_seg (gBB 1) 2 645862624212 3095809024 1548316875 26 97529 5115 S1069.down (qloop_seg (gBB 1) 2 645862624212 3095809024 1548316875 1 97528 5167 (seg_one1 (rec := (gBB 1)) (j := 2) (cap := 645862624212) (num := 3095809024) (den := 1548316875) (q := 5167) (eloop_cons (rec := (gBB 1)) (j := 2) (q := 5167) (cap := 645862624212) (num := 3095809024) (den := 1548316875) (n := 99) (pw := 5167) (s := 5168) (rec_ok (a := gtest 15999141036032 8000153293125) O891) E892.down)) (qloop_seg (gBB 1) 2 645862624212 3095809024 1548316875 29 97499 5169 S1068.down (qloop_seg (gBB 1) 2 645862624212 3095809024 1548316875 1 97498 5227 (seg_one1 (rec := (gBB 1)) (j := 2) (cap := 645862624212) (num := 3095809024) (den := 1548316875) (q := 5227) (eloop_cons (rec := (gBB 1)) (j := 2) (q := 5227) (cap := 645862624212) (num := 3095809024) (den := 1548316875) (n := 99) (pw := 5227) (s := 5228) (rec_ok (a := gtest 16184889577472 8093052305625) O895) E896.down)) (qloop_seg (gBB 1) 2 645862624212 3095809024 1548316875 2 97496 5229 S1067.down (qloop_seg (gBB 1) 2 645862624212 3095809024 1548316875 1 97495 5233 (seg_one1 (rec := (gBB 1)) (j := 2) (cap := 645862624212) (num := 3095809024) (den := 1548316875) (q := 5233) (eloop_cons (rec := (gBB 1)) (j := 2) (q := 5233) (cap := 645862624212) (num := 3095809024) (den := 1548316875) (n := 99) (pw := 5233) (s := 5234) (rec_ok (a := gtest 16203464431616 8102342206875) O899) E900.down)) (qloop_seg (gBB 1) 2 645862624212 3095809024 1548316875 8 97487 5235 S1066.down (qloop_seg (gBB 1) 2 645862624212 3095809024 1548316875 1 97486 5251 (seg_one1 (rec := (gBB 1)) (j := 2) (cap := 645862624212) (num := 3095809024) (den := 1548316875) (q := 5251) (eloop_cons (rec := (gBB 1)) (j := 2) (q := 5251) (cap := 645862624212) (num := 3095809024) (den := 1548316875) (n := 99) (pw := 5251) (s := 5252) (rec_ok (a := gtest 16259188994048 8130211910625) O903) E904.down)) (qloop_seg (gBB 1) 2 645862624212 3095809024 1548316875 14 97472 5253 S1065.down (qloop_seg (gBB 1) 2 645862624212 3095809024 1548316875 1 97471 5281 (seg_one1 (rec := (gBB 1)) (j := 2) (cap := 645862624212) (num := 3095809024) (den := 1548316875) (q := 5281) (eloop_cons (rec := (gBB 1)) (j := 2) (q := 5281) (cap := 645862624212) (num := 3095809024) (den := 1548316875) (n := 99) (pw := 5281) (s := 5282) (rec_ok (a := gtest 16352063264768 8176661416875) O907) E908.down)) (qloop_seg (gBB 1) 2 645862624212 3095809024 1548316875 20 97451 5283 S1064.down (qloop_seg (gBB 1) 2 645862624212 3095809024 1548316875 1 97450 5323 (seg_one1 (rec := (gBB 1)) (j := 2) (cap := 645862624212) (num := 3095809024) (den := 1548316875) (q := 5323) (eloop_cons (rec := (gBB 1)) (j := 2) (q := 5323) (cap := 645862624212) (num := 3095809024) (den := 1548316875) (n := 99) (pw := 5323) (s := 5324) (rec_ok (a := gtest 16482087243776 8241690725625) O911) E912.down)) (qloop_seg (gBB 1) 2 645862624212 3095809024 1548316875 11 97439 5325 S1063.down (qloop_seg (gBB 1) 2 645862624212 3095809024 1548316875 1 97438 5347 (seg_one1 (rec := (gBB 1)) (j := 2) (cap := 645862624212) (num := 3095809024) (den := 1548316875) (q := 5347) (eloop_cons (rec := (gBB 1)) (j := 2) (q := 5347) (cap := 645862624212) (num := 3095809024) (den := 1548316875) (n := 99) (pw := 5347) (s := 5348) (rec_ok (a := gtest 16556386660352 8278850330625) O915) E916.down)) (qloop_seg (gBB 1) 2 645862624212 3095809024 1548316875 2 97436 5349 S1062.down (qloop_seg (gBB 1) 2 645862624212 3095809024 1548316875 1 97435 5353 (seg_one1 (rec := (gBB 1)) (j := 2) (cap := 645862624212) (num := 3095809024) (den := 1548316875) (q := 5353) (eloop_cons (rec := (gBB 1)) (j := 2) (q := 5353) (cap := 645862624212) (num := 3095809024) (den := 1548316875) (n := 99) (pw := 5353) (s := 5354) (rec_ok (a := gtest 16574961514496 8288140231875) O919) E920.down)) (qloop_seg (gBB 1) 2 645862624212 3095809024 1548316875 26 97409 5355 S1061.down (qloop_seg (gBB 1) 2 645862624212 3095809024 1548316875 1 97408 5407 (seg_one1 (rec := (gBB 1)) (j := 2) (cap := 645862624212) (num := 3095809024) (den := 1548316875) (q := 5407) (eloop_cons (rec := (gBB 1)) (j := 2) (q := 5407) (cap := 645862624212) (num := 3095809024) (den := 1548316875) (n := 99) (pw := 5407) (s := 5408) (rec_ok (a := gtest 16742135201792 8371749343125) O923) E924.down)) (qloop_seg (gBB 1) 2 645862624212 3095809024 1548316875 2 97406 5409 S1060.down (qloop_seg (gBB 1) 2 645862624212 3095809024 1548316875 1 97405 5413 (seg_one1 (rec := (gBB 1)) (j := 2) (cap := 645862624212) (num := 3095809024) (den := 1548316875) (q := 5413) (eloop_cons (rec := (gBB 1)) (j := 2) (q := 5413) (cap := 645862624212) (num := 3095809024) (den := 1548316875) (n := 99) (pw := 5413) (s := 5414) (rec_ok (a := gtest 16760710055936 8381039244375) O927) E928.down)) (qloop_seg (gBB 1) 2 645862624212 3095809024 1548316875 8 97397 5415 S1059.down (qloop_seg (gBB 1) 2 645862624212 3095809024 1548316875 1 97396 5431 (seg_one1 (rec := (gBB 1)) (j := 2) (cap := 645862624212) (num := 3095809024) (den := 1548316875) (q := 5431) (eloop_cons (rec := (gBB 1)) (j := 2) (q := 5431) (cap := 645862624212) (num := 3095809024) (den := 1548316875) (n := 99) (pw := 5431) (s := 5432) (rec_ok (a := gtest 16816434618368 8408908948125) O931) E932.down)) (qloop_seg (gBB 1) 2 645862624212 3095809024 1548316875 2 97394 5433 S1058.down (qloop_seg (gBB 1) 2 645862624212 3095809024 1548316875 1 97393 5437 (seg_one1 (rec := (gBB 1)) (j := 2) (cap := 645862624212) (num := 3095809024) (den := 1548316875) (q := 5437) (eloop_cons (rec := (gBB 1)) (j := 2) (q := 5437) (cap := 645862624212) (num := 3095809024) (den := 1548316875) (n := 99) (pw := 5437) (s := 5438) (rec_ok (a := gtest 16835009472512 8418198849375) O935) E936.down)) (qloop_seg (gBB 1) 2 645862624212 3095809024 1548316875 2 97391 5439 S1057.down (qloop_seg (gBB 1) 2 645862624212 3095809024 1548316875 1 97390 5443 (seg_one1 (rec := (gBB 1)) (j := 2) (cap := 645862624212) (num := 3095809024) (den := 1548316875) (q := 5443) (eloop_cons (rec := (gBB 1)) (j := 2) (q := 5443) (cap := 645862624212) (num := 3095809024) (den := 1548316875) (n := 99) (pw := 5443) (s := 5444) (rec_ok (a := gtest 16853584326656 8427488750625) O939) E940.down)) (qloop_seg (gBB 1) 2 645862624212 3095809024 1548316875 29 97361 5445 S1056.down (qloop_seg (gBB 1) 2 645862624212 3095809024 1548316875 1 97360 5503 (seg_one1 (rec := (gBB 1)) (j := 2) (cap := 645862624212) (num := 3095809024) (den := 1548316875) (q := 5503) (eloop_cons (rec := (gBB 1)) (j := 2) (q := 5503) (cap := 645862624212) (num := 3095809024) (den := 1548316875) (n := 99) (pw := 5503) (s := 5504) (rec_ok (a := gtest 17039332868096 8520387763125) O943) E944.down)) (qloop_seg (gBB 1) 2 645862624212 3095809024 1548316875 8 97352 5505 S1055.down (qloop_seg (gBB 1) 2 645862624212 3095809024 1548316875 1 97351 5521 (seg_one1 (rec := (gBB 1)) (j := 2) (cap := 645862624212) (num := 3095809024) (den := 1548316875) (q := 5521) (eloop_cons (rec := (gBB 1)) (j := 2) (q := 5521) (cap := 645862624212) (num := 3095809024) (den := 1548316875) (n := 99) (pw := 5521) (s := 5522) (rec_ok (a := gtest 17095057430528 8548257466875) O947) E948.down)) (qloop_seg (gBB 1) 2 645862624212 3095809024 1548316875 2 97349 5523 S1054.down (qloop_seg (gBB 1) 2 645862624212 3095809024 1548316875 1 97348 5527 (seg_one1 (rec := (gBB 1)) (j := 2) (cap := 645862624212) (num := 3095809024) (den := 1548316875) (q := 5527) (eloop_cons (rec := (gBB 1)) (j := 2) (q := 5527) (cap := 645862624212) (num := 3095809024) (den := 1548316875) (n := 99) (pw := 5527) (s := 5528) (rec_ok (a := gtest 17113632284672 8557547368125) O951) E952.down)) (qloop_seg (gBB 1) 2 645862624212 3095809024 1548316875 14 97334 5529 S1053.down (qloop_seg (gBB 1) 2 645862624212 3095809024 1548316875 1 97333 5557 (seg_one1 (rec := (gBB 1)) (j := 2) (cap := 645862624212) (num := 3095809024) (den := 1548316875) (q := 5557) (eloop_cons (rec := (gBB 1)) (j := 2) (q := 5557) (cap := 645862624212) (num := 3095809024) (den := 1548316875) (n := 99) (pw := 5557) (s := 5558) (rec_ok (a := gtest 17206506555392 8603996874375) O955) E956.down)) (qloop_seg (gBB 1) 2 645862624212 3095809024 1548316875 2 97331 5559 S1052.down (qloop_seg (gBB 1) 2 645862624212 3095809024 1548316875 1 97330 5563 (seg_one1 (rec := (gBB 1)) (j := 2) (cap := 645862624212) (num := 3095809024) (den := 1548316875) (q := 5563) (eloop_cons (rec := (gBB 1)) (j := 2) (q := 5563) (cap := 645862624212) (num := 3095809024) (den := 1548316875) (n := 99) (pw := 5563) (s := 5564) (rec_ok (a := gtest 17225081409536 8613286775625) O959) E960.down)) (qloop_seg (gBB 1) 2 645862624212 3095809024 1548316875 8 97322 5565 S1051.down (qloop_seg (gBB 1) 2 645862624212 3095809024 1548316875 3 97319 5581 S1050.down (qloop_seg (gBB 1) 2 645862624212 3095809024 1548316875 27 97292 5587 S1049.down (qloop_seg (gBB 1) 2 645862624212 3095809024 1548316875 3 97289 5641 S1048.down (qloop_seg (gBB 1) 2 645862624212 3095809024 1548316875 3 97286 5647 S1047.down (qloop_seg (gBB 1) 2 645862624212 3095809024 1548316875 9 97277 5653 S1046.down (qloop_seg (gBB 1) 2 645862624212 3095809024 1548316875 6 97271 5671 S1045.down (qloop_seg (gBB 1) 2 645862624212 3095809024 1548316875 9 97262 5683 S1044.down (qloop_seg (gBB 1) 2 645862624212 3095809024 1548316875 18 97244 5701 S1043.down (qloop_seg (gBB 1) 2 645862624212 3095809024 1548316875 3 97241 5737 S1042.down (qloop_seg (gBB 1) 2 645862624212 3095809024 1548316875 24 97217 5743 S1041.down (qloop_seg (gBB 1) 2 645862624212 3095809024 1548316875 15 97202 5791 S1040.down (qloop_seg (gBB 1) 2 645862624212 3095809024 1548316875 3 97199 5821 S1039.down (qloop_seg (gBB 1) 2 645862624212 3095809024 1548316875 12 97187 5827 S1038.down (qloop_seg (gBB 1) 2 645862624212 3095809024 1548316875 3 97184 5851 S1037.down (qloop_seg (gBB 1) 2 645862624212 3095809024 1548316875 12 97172 5857 S1036.down (qloop_seg (gBB 1) 2 645862624212 3095809024 1548316875 18 97154 5881 S1035.down (qloop_seg (gBB 1) 2 645862624212 3095809024 1548316875 3 97151 5917 S1034.down (qloop_seg (gBB 1) 2 645862624212 3095809024 1548316875 15 97136 5923 S1033.down (qloop_seg (gBB 1) 2 645862624212 3095809024 1548316875 27 97109 5953 S1032.down (qloop_seg (gBB 1) 2 645862624212 3095809024 1548316875 15 97094 6007 S1031.down (qloop_seg (gBB 1) 2 645862624212 3095809024 1548316875 3 97091 6037 S1030.down (qloop_seg (gBB 1) 2 645862624212 3095809024 1548316875 12 97079 6043 S1029.down (qloop_seg (gBB 1) 2 645862624212 3095809024 1548316875 3 97076 6067 S1028.down (qloop_seg (gBB 1) 2 645862624212 3095809024 1548316875 9 97067 6073 S1027.down (qloop_seg (gBB 1) 2 645862624212 3095809024 1548316875 15 97052 6091 S1026.down (qloop_seg (gBB 1) 2 645862624212 3095809024 1548316875 6 97046 6121 S1025.down (qloop_seg (gBB 1) 2 645862624212 3095809024 1548316875 9 97037 6133 S1024.down (qloop_seg (gBB 1) 2 645862624212 3095809024 1548316875 30 97007 6151 S1023.down (qloop_seg (gBB 1) 2 645862624212 3095809024 1548316875 3 97004 6211 S1022.down (qloop_seg (gBB 1) 2 645862624212 3095809024 1548316875 15 96989 6217 S1021.down (qloop_seg (gBB 1) 2 645862624212 3095809024 1548316875 12 96977 6247 S1020.down (qloop_seg (gBB 1) 2 645862624212 3095809024 1548316875 3 96974 6271 S1019.down (qloop_seg (gBB 1) 2 645862624212 3095809024 1548316875 3 96971 6277 S1018.down (qloop_seg (gBB 1) 2 645862624212 3095809024 1548316875 15 96956 6283 S1017.down (qloop_seg (gBB 1) 2 645862624212 3095809024 1548316875 12 96944 6313 S1016.down (qloop_seg (gBB 1) 2 645862624212 3095809024 1548316875 3 96941 6337 S1015.down (qloop_seg (gBB 1) 2 645862624212 3095809024 1548316875 9 96932 6343 S1014.down (qloop_seg (gBB 1) 2 645862624212 3095809024 1548316875 3 96929 6361 S1013.down (qloop_seg (gBB 1) 2 645862624212 3095809024 1548316875 3 96926 6367 S1012.down (qloop_seg (gBB 1) 2 645862624212 3095809024 1548316875 12 96914 6373 S1011.down (qloop_seg (gBB 1) 2 645862624212 3095809024 1548316875 12 96902 6397 S1010.down (qloop_seg (gBB 1) 2 645862624212 3095809024 1548316875 3 96899 6421 S1009.down (qloop_seg (gBB 1) 2 645862624212 3095809024 1548316875 12 96887 6427 S1008.down (qloop_seg (gBB 1) 2 645862624212 3095809024 1548316875 15 96872 6451 S1007.down (qloop_seg (gBB 1) 2 645862624212 3095809024 1548316875 33 96839 6481 S1006.down (qloop_seg (gBB 1) 2 645862624212 3095809024 1548316875 3 96836 6547 S1005.down (qloop_seg (gBB 1) 2 645862624212 3095809024 1548316875 9 96827 6553 S1004.down (qloop_seg (gBB 1) 2 645862624212 3095809024 1548316875 18 96809 6571 S1003.down (qloop_seg (gBB 1) 2 645862624212 3095809024 1548316875 15 96794 6607 S1002.down (qloop_seg (gBB 1) 2 645862624212 3095809024 1548316875 12 96782 6637 S1001.down (qloop_seg (gBB 1) 2 645862624212 3095809024 1548316875 3 96779 6661 S1000.down (qloop_seg (gBB 1) 2 645862624212 3095809024 1548316875 3 96776 6667 S999.down (qloop_seg (gBB 1) 2 645862624212 3095809024 1548316875 9 96767 6673 S998.down (qloop_seg (gBB 1) 2 645862624212 3095809024 1548316875 6 96761 6691 S997.down (qloop_seg (gBB 1) 2 645862624212 3095809024 1548316875 15 96746 6703 S996.down (qloop_seg (gBB 1) 2 645862624212 3095809024 1548316875 15 96731 6733 S995.down (qloop_seg (gBB 1) 2 645862624212 3095809024 1548316875 9 96722 6763 S994.down (qloop_seg (gBB 1) 2 645862624212 3095809024 1548316875 6 96716 6781 S993.down (qloop_seg (gBB 1) 2 645862624212 3095809024 1548316875 15 96701 6793 S992.down (qloop_seg (gBB 1) 2 645862624212 3095809024 1548316875 9 96692 6823 S991.down (qloop_seg (gBB 1) 2 645862624212 3095809024 1548316875 15 96677 6841 S990.down (qloop_seg (gBB 1) 2 645862624212 3095809024 1548316875 6 96671 6871 S989.down (qloop_seg (gBB 1) 2 645862624212 3095809024 1548316875 9 96662 6883 S988.down (qloop_seg (gBB 1) 2 645862624212 3095809024 1548316875 3 96659 6901 S987.down (qloop_seg (gBB 1) 2 645862624212 3095809024 1548316875 18 96641 6907 S986.down (qloop_seg (gBB 1) 2 645862624212 3095809024 1548316875 9 96632 6943 S985.down (qloop_seg (gBB 1) 2 645862624212 3095809024 1548316875 3 96629 6961 S984.down (qloop_seg (gBB 1) 2 645862624212 3095809024 1548316875 15 96614 6967 S983.down (qloop_seg (gBB 1) 2 645862624212 3095809024 1548316875 15 96599 6997 S982.down (qloop_seg (gBB 1) 2 645862624212 3095809024 1548316875 15 96584 7027 S981.down (qloop_seg (gBB 1) 2 645862624212 3095809024 1548316875 19 96565 7057 S980.down (qloop_seg (gBB 1) 2 645862624212 3095809024 1548316875 59 96506 7095 S979.down (qloop_seg (gBB 1) 2 645862624212 3095809024 1548316875 15 96491 7213 S978.down (qloop_seg (gBB 1) 2 645862624212 3095809024 1548316875 27 96464 7243 S977.down (qloop_seg (gBB 1) 2 645862624212 3095809024 1548316875 12 96452 7297 S976.down (qloop_seg (gBB 1) 2 645862624212 3095809024 1548316875 15 96437 7321 S975.down (qloop_seg (gBB 1) 2 645862624212 3095809024 1548316875 21 96416 7351 S974.down (qloop_seg (gBB 1) 2 645862624212 3095809024 1548316875 12 96404 7393 S973.down (qloop_seg (gBB 1) 2 645862624212 3095809024 1548316875 45 96359 7417 S972.down (qloop_seg (gBB 1) 2 645862624212 3095809024 1548316875 27 96332 7507 S971.down (qloop_seg (gBB 1) 2 645862624212 3095809024 1548316875 15 96317 7561 S970.down (qloop_seg (gBB 1) 2 645862624212 3095809024 1548316875 48 96269 7591 S969.down (qloop_seg (gBB 1) 2 645862624212 3095809024 1548316875 27 96242 7687 S968.down (qloop_seg (gBB 1) 2 645862624212 3095809024 1548316875 63 96179 7741 S967.down (qloop_seg (gBB 1) 2 645862624212 3095809024 1548316875 30 96149 7867 S966.down (qloop_seg (gBB 1) 2 645862624212 3095809024 1548316875 33 96116 7927 S965.down (qloop_seg (gBB 1) 2 645862624212 3095809024 1548316875 54 96062 7993 S964.down (qloop_seg (gBB 1) 2 645862624212 3095809024 1548316875 96 95966 8101 S963.down (qloop_seg (gBB 1) 2 645862624212 3095809024 1548316875 176 95790 8293 S962.down T961.down))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))

private def C1132 := ckp2 4 2 223 2
private def C1133 := ckp2 4 2 223 3
private def C1134 := ckp2 4 2 223 4
private def C1135 := ckp2 4 2 223 5
private lemma QH1136 : qsR 4 2 223 1 = true := by
  have hE : ∀ e ∈ range' 1 5, caseOK 4 2 223 e = true := by
    intro e he
    rw [mem_range'_1] at he
    obtain ⟨h1, h2⟩ := he
    interval_cases e
    exacts [(caseOK_of (q := 223) (e := 1) (by norm_num [PF]) O1131), C1132.down, C1133.down, C1134.down, C1135.down]
  show (smallDiv 223 || (range' 1 5).all (fun e => caseOK 4 2 223 e)) && true = true
  rw [all_eq_true.2 hE]
  simp

private def QS1137 := ckp1 4 2 225 500
private def QS1138 := ckp1 4 2 1225 500
private def QS1139 := ckp1 4 2 2225 500
private def QS1140 := ckp1 4 2 3225 119
private def X15 : PLift (boxOK 4 2 = true) := ⟨box_of (qs_cut 1682 (qs_split 99 7 1675 QS515.down (qs_split 113 7 1668 QS516.down (qs_split 127 1 1667 QH525 (qs_split 129 10 1657 QS526.down (qs_split 149 1 1656 QS527.down (qs_split 151 1 1655 QH536 (qs_split 153 2 1653 QS537.down (qs_split 157 1 1652 QH546 (qs_split 159 2 1650 QS547.down (qs_split 163 1 1649 QH556 (qs_split 165 8 1641 QS557.down (qs_split 181 1 1640 QH566 (qs_split 183 5 1635 QS567.down (qs_split 193 1 1634 QH576 (qs_split 195 8 1626 QS577.down (qs_split 211 1 1625 QH586 (qs_split 213 5 1620 QS587.down (qs_split 223 1 1619 QH1136 (qs_split 225 500 1119 QS1137.down (qs_split 1225 500 619 QS1138.down (qs_split 2225 500 119 QS1139.down QS1140.down))))))))))))))))))))) (by decide +kernel))⟩

private def QS1142 := ckp1 4 3 99 500
private def QS1143 := ckp1 4 3 1099 240
private def X16 : PLift (boxOK 4 3 = true) := ⟨box_of (qs_cut 740 (qs_split 99 500 240 QS1142.down QS1143.down) (by decide +kernel))⟩

private def QS1145 := ckp1 4 4 99 32
private def QS1146 := ckp1 4 4 163 30
private def QS1147 := ckp1 4 4 223 249
private def X17 : PLift (boxOK 4 4 = true) := ⟨box_of (qs_cut 311 (qs_split 99 32 279 QS1145.down (qs_split 163 30 249 QS1146.down QS1147.down)) (by decide +kernel))⟩

private def X18 : PLift (boxOK 4 5 = true) := ⟨box_of (qs_cut 114 (by decide +kernel) (by decide +kernel))⟩
private def X19 : PLift (boxOK 4 6 = true) := ⟨box_of (qs_cut 25 (by decide +kernel) (by decide +kernel))⟩
private def QS1149 := ckp1 5 1 99 500
private def QS1150 := ckp1 5 1 1099 500
private def QS1151 := ckp1 5 1 2099 500
private def QS1152 := ckp1 5 1 3099 500
private def QS1153 := ckp1 5 1 4099 486
private def X20 : PLift (boxOK 5 1 = true) := ⟨box_of (qs_cut 2486 (qs_split 99 500 1986 QS1149.down (qs_split 1099 500 1486 QS1150.down (qs_split 2099 500 986 QS1151.down (qs_split 3099 500 486 QS1152.down QS1153.down)))) (by decide +kernel))⟩

private def QS1155 := ckp1 5 2 99 500
private def QS1156 := ckp1 5 2 1099 500
private def QS1157 := ckp1 5 2 2099 108
private def X21 : PLift (boxOK 5 2 = true) := ⟨box_of (qs_cut 1108 (qs_split 99 500 608 QS1155.down (qs_split 1099 500 108 QS1156.down QS1157.down)) (by decide +kernel))⟩

private def X22 : PLift (boxOK 5 3 = true) := ⟨box_of (qs_cut 478 (by decide +kernel) (by decide +kernel))⟩
private def X23 : PLift (boxOK 5 4 = true) := ⟨box_of (qs_cut 191 (by decide +kernel) (by decide +kernel))⟩
private def X24 : PLift (boxOK 5 5 = true) := ⟨box_of (qs_cut 60 (by decide +kernel) (by decide +kernel))⟩
private def QS1159 := ckp1 6 1 99 500
private def QS1160 := ckp1 6 1 1099 500
private def QS1161 := ckp1 6 1 2099 500
private def QS1162 := ckp1 6 1 3099 146
private def X25 : PLift (boxOK 6 1 = true) := ⟨box_of (qs_cut 1646 (qs_split 99 500 1146 QS1159.down (qs_split 1099 500 646 QS1160.down (qs_split 2099 500 146 QS1161.down QS1162.down))) (by decide +kernel))⟩

private def QS1164 := ckp1 6 2 99 14
private def QS1165 := ckp1 6 2 127 11
private def QS1166 := ckp1 6 2 149 4
private def QS1167 := ckp1 6 2 157 3
private def QS1168 := ckp1 6 2 163 9
private def QS1169 := ckp1 6 2 181 6
private def QS1170 := ckp1 6 2 193 9
private def QS1171 := ckp1 6 2 211 6
private def QS1172 := ckp1 6 2 223 230
private def QS1173 := ckp1 6 2 683 432
private def X26 : PLift (boxOK 6 2 = true) := ⟨box_of (qs_cut 724 (qs_split 99 14 710 QS1164.down (qs_split 127 11 699 QS1165.down (qs_split 149 4 695 QS1166.down (qs_split 157 3 692 QS1167.down (qs_split 163 9 683 QS1168.down (qs_split 181 6 677 QS1169.down (qs_split 193 9 668 QS1170.down (qs_split 211 6 662 QS1171.down (qs_split 223 230 432 QS1172.down QS1173.down))))))))) (by decide +kernel))⟩

private def X27 : PLift (boxOK 6 3 = true) := ⟨box_of (qs_cut 303 (by decide +kernel) (by decide +kernel))⟩
private def X28 : PLift (boxOK 6 4 = true) := ⟨box_of (qs_cut 111 (by decide +kernel) (by decide +kernel))⟩
private def X29 : PLift (boxOK 6 5 = true) := ⟨box_of (qs_cut 23 (by decide +kernel) (by decide +kernel))⟩
private def QS1175 := ckp1 7 1 99 500
private def QS1176 := ckp1 7 1 1099 500
private def QS1177 := ckp1 7 1 2099 84
private def X30 : PLift (boxOK 7 1 = true) := ⟨box_of (qs_cut 1084 (qs_split 99 500 584 QS1175.down (qs_split 1099 500 84 QS1176.down QS1177.down)) (by decide +kernel))⟩

private def X31 : PLift (boxOK 7 2 = true) := ⟨box_of (qs_cut 468 (by decide +kernel) (by decide +kernel))⟩
private def X32 : PLift (boxOK 7 3 = true) := ⟨box_of (qs_cut 186 (by decide +kernel) (by decide +kernel))⟩
private def X33 : PLift (boxOK 7 4 = true) := ⟨box_of (qs_cut 58 (by decide +kernel) (by decide +kernel))⟩
private def QS1179 := ckp1 8 1 99 500
private def QS1180 := ckp1 8 1 1099 208
private def X34 : PLift (boxOK 8 1 = true) := ⟨box_of (qs_cut 708 (qs_split 99 500 208 QS1179.down QS1180.down) (by decide +kernel))⟩

private def QS1182 := ckp1 8 2 99 32
private def QS1183 := ckp1 8 2 163 52
private def QS1184 := ckp1 8 2 267 212
private def X35 : PLift (boxOK 8 2 = true) := ⟨box_of (qs_cut 296 (qs_split 99 32 264 QS1182.down (qs_split 163 52 212 QS1183.down QS1184.down)) (by decide +kernel))⟩

private def X36 : PLift (boxOK 8 3 = true) := ⟨box_of (qs_cut 108 (by decide +kernel) (by decide +kernel))⟩
private def X37 : PLift (boxOK 8 4 = true) := ⟨box_of (qs_cut 22 (by decide +kernel) (by decide +kernel))⟩
private def X38 : PLift (boxOK 9 1 = true) := ⟨box_of (qs_cut 457 (by decide +kernel) (by decide +kernel))⟩
private def X39 : PLift (boxOK 9 2 = true) := ⟨box_of (qs_cut 181 (by decide +kernel) (by decide +kernel))⟩
private def X40 : PLift (boxOK 9 3 = true) := ⟨box_of (qs_cut 55 (by decide +kernel) (by decide +kernel))⟩
private def X41 : PLift (boxOK 10 1 = true) := ⟨box_of (qs_cut 289 (by decide +kernel) (by decide +kernel))⟩
private def X42 : PLift (boxOK 10 2 = true) := ⟨box_of (qs_cut 104 (by decide +kernel) (by decide +kernel))⟩
private def X43 : PLift (boxOK 10 3 = true) := ⟨box_of (qs_cut 20 (by decide +kernel) (by decide +kernel))⟩
private def X44 : PLift (boxOK 11 1 = true) := ⟨box_of (qs_cut 176 (by decide +kernel) (by decide +kernel))⟩
private def X45 : PLift (boxOK 11 2 = true) := ⟨box_of (qs_cut 53 (by decide +kernel) (by decide +kernel))⟩
private def X46 : PLift (boxOK 12 1 = true) := ⟨box_of (qs_cut 101 (by decide +kernel) (by decide +kernel))⟩
private def X47 : PLift (boxOK 12 2 = true) := ⟨box_of (qs_cut 19 (by decide +kernel) (by decide +kernel))⟩
private def X48 : PLift (boxOK 13 1 = true) := ⟨box_of (qs_cut 51 (by decide +kernel) (by decide +kernel))⟩
private def X49 : PLift (boxOK 14 1 = true) := ⟨box_of (qs_cut 17 (by decide +kernel) (by decide +kernel))⟩

private def boxL : List ℕ → Bool
  | [b1, b3] => boxOK b1 b3
  | _ => false

private def liveP : List ℕ → Bool
  | [b1, b3] => decide (PF b1 b3 * 108139185 < 10 ^ 21) && !decide (2 * PF b1 b3 ≤ SF b1 b3)
  | _ => false

private lemma cov_mem {l : List ℕ} {A G : List (List ℕ)} (hc : A.filter liveP = G) (hm : l ∈ A) (hl : liveP l = true) : l ∈ G :=
  hc ▸ List.mem_filter.2 ⟨hm, hl⟩

private def liveL0 : List (List ℕ) :=
  [[2, 1], [2, 2], [2, 3], [2, 4], [2, 5], [2, 6], [2, 7]]

private lemma LC0 : ∀ l ∈ liveL0, boxL l = true :=
  List.forall_mem_cons.2 ⟨X0.down, List.forall_mem_cons.2 ⟨X1.down, List.forall_mem_cons.2 ⟨X2.down, List.forall_mem_cons.2 ⟨X3.down, List.forall_mem_cons.2 ⟨X4.down, List.forall_mem_cons.2 ⟨X5.down, List.forall_mem_cons.2 ⟨X6.down, fun _ h => nomatch h⟩⟩⟩⟩⟩⟩⟩

private def allB2 : List (List ℕ) :=
  (range' 1 7).map (fun b3 => [2, b3])

private def cover2 : PLift ((allB2).filter liveP = liveL0) := ⟨by decide +kernel⟩

private lemma boxv2 {b3 : ℕ} (hb3 : 1 ≤ b3) (hna : SF 2 b3 < 2 * PF 2 b3) (hs : PF 2 b3 * 108139185 < 10 ^ 21) : boxOK 2 b3 = true := by
  have u3 : b3 ≤ 7 := by
    by_contra hc
    have k1 : PF 2 8 ≤ PF 2 b3 := by unfold PF; gcongr; all_goals omega
    have k2 : 10 ^ 21 ≤ PF 2 8 * 108139185 := by norm_num [PF]
    have k3 := Nat.mul_le_mul_right 108139185 k1
    omega
  have hm : [2, b3] ∈ allB2 := List.mem_map.2 ⟨b3, mem_range'_1.2 ⟨hb3, by omega⟩, rfl⟩
  have hlv : [2, b3] ∈ liveL0 := by
    rw [← cover2.down]
    refine List.mem_filter.2 ⟨hm, ?_⟩
    simp only [liveP, decide_eq_true hs, decide_eq_false (Nat.not_le.2 hna), Bool.not_false, Bool.and_self]
  exact LC0 [2, b3] hlv

private def liveL1 : List (List ℕ) :=
  [[3, 1], [3, 2], [3, 3], [3, 4], [3, 5], [3, 6], [3, 7]]

private lemma LC1 : ∀ l ∈ liveL1, boxL l = true :=
  List.forall_mem_cons.2 ⟨X7.down, List.forall_mem_cons.2 ⟨X8.down, List.forall_mem_cons.2 ⟨X9.down, List.forall_mem_cons.2 ⟨X10.down, List.forall_mem_cons.2 ⟨X11.down, List.forall_mem_cons.2 ⟨X12.down, List.forall_mem_cons.2 ⟨X13.down, fun _ h => nomatch h⟩⟩⟩⟩⟩⟩⟩

private def allB3 : List (List ℕ) :=
  (range' 1 7).map (fun b3 => [3, b3])

private def cover3 : PLift ((allB3).filter liveP = liveL1) := ⟨by decide +kernel⟩

private lemma boxv3 {b3 : ℕ} (hb3 : 1 ≤ b3) (hna : SF 3 b3 < 2 * PF 3 b3) (hs : PF 3 b3 * 108139185 < 10 ^ 21) : boxOK 3 b3 = true := by
  have u3 : b3 ≤ 7 := by
    by_contra hc
    have k1 : PF 3 8 ≤ PF 3 b3 := by unfold PF; gcongr; all_goals omega
    have k2 : 10 ^ 21 ≤ PF 3 8 * 108139185 := by norm_num [PF]
    have k3 := Nat.mul_le_mul_right 108139185 k1
    omega
  have hm : [3, b3] ∈ allB3 := List.mem_map.2 ⟨b3, mem_range'_1.2 ⟨hb3, by omega⟩, rfl⟩
  have hlv : [3, b3] ∈ liveL1 := by
    rw [← cover3.down]
    refine List.mem_filter.2 ⟨hm, ?_⟩
    simp only [liveP, decide_eq_true hs, decide_eq_false (Nat.not_le.2 hna), Bool.not_false, Bool.and_self]
  exact LC1 [3, b3] hlv

private def liveL2 : List (List ℕ) :=
  [[4, 1], [4, 2], [4, 3], [4, 4], [4, 5], [4, 6]]

private lemma LC2 : ∀ l ∈ liveL2, boxL l = true :=
  List.forall_mem_cons.2 ⟨X14.down, List.forall_mem_cons.2 ⟨X15.down, List.forall_mem_cons.2 ⟨X16.down, List.forall_mem_cons.2 ⟨X17.down, List.forall_mem_cons.2 ⟨X18.down, List.forall_mem_cons.2 ⟨X19.down, fun _ h => nomatch h⟩⟩⟩⟩⟩⟩

private def allB4 : List (List ℕ) :=
  (range' 1 6).map (fun b3 => [4, b3])

private def cover4 : PLift ((allB4).filter liveP = liveL2) := ⟨by decide +kernel⟩

private lemma boxv4 {b3 : ℕ} (hb3 : 1 ≤ b3) (hna : SF 4 b3 < 2 * PF 4 b3) (hs : PF 4 b3 * 108139185 < 10 ^ 21) : boxOK 4 b3 = true := by
  have u3 : b3 ≤ 6 := by
    by_contra hc
    have k1 : PF 4 7 ≤ PF 4 b3 := by unfold PF; gcongr; all_goals omega
    have k2 : 10 ^ 21 ≤ PF 4 7 * 108139185 := by norm_num [PF]
    have k3 := Nat.mul_le_mul_right 108139185 k1
    omega
  have hm : [4, b3] ∈ allB4 := List.mem_map.2 ⟨b3, mem_range'_1.2 ⟨hb3, by omega⟩, rfl⟩
  have hlv : [4, b3] ∈ liveL2 := by
    rw [← cover4.down]
    refine List.mem_filter.2 ⟨hm, ?_⟩
    simp only [liveP, decide_eq_true hs, decide_eq_false (Nat.not_le.2 hna), Bool.not_false, Bool.and_self]
  exact LC2 [4, b3] hlv

private def liveL3 : List (List ℕ) :=
  [[5, 1], [5, 2], [5, 3], [5, 4], [5, 5]]

private lemma LC3 : ∀ l ∈ liveL3, boxL l = true :=
  List.forall_mem_cons.2 ⟨X20.down, List.forall_mem_cons.2 ⟨X21.down, List.forall_mem_cons.2 ⟨X22.down, List.forall_mem_cons.2 ⟨X23.down, List.forall_mem_cons.2 ⟨X24.down, fun _ h => nomatch h⟩⟩⟩⟩⟩

private def allB5 : List (List ℕ) :=
  (range' 1 5).map (fun b3 => [5, b3])

private def cover5 : PLift ((allB5).filter liveP = liveL3) := ⟨by decide +kernel⟩

private lemma boxv5 {b3 : ℕ} (hb3 : 1 ≤ b3) (hna : SF 5 b3 < 2 * PF 5 b3) (hs : PF 5 b3 * 108139185 < 10 ^ 21) : boxOK 5 b3 = true := by
  have u3 : b3 ≤ 5 := by
    by_contra hc
    have k1 : PF 5 6 ≤ PF 5 b3 := by unfold PF; gcongr; all_goals omega
    have k2 : 10 ^ 21 ≤ PF 5 6 * 108139185 := by norm_num [PF]
    have k3 := Nat.mul_le_mul_right 108139185 k1
    omega
  have hm : [5, b3] ∈ allB5 := List.mem_map.2 ⟨b3, mem_range'_1.2 ⟨hb3, by omega⟩, rfl⟩
  have hlv : [5, b3] ∈ liveL3 := by
    rw [← cover5.down]
    refine List.mem_filter.2 ⟨hm, ?_⟩
    simp only [liveP, decide_eq_true hs, decide_eq_false (Nat.not_le.2 hna), Bool.not_false, Bool.and_self]
  exact LC3 [5, b3] hlv

private def liveL4 : List (List ℕ) :=
  [[6, 1], [6, 2], [6, 3], [6, 4], [6, 5]]

private lemma LC4 : ∀ l ∈ liveL4, boxL l = true :=
  List.forall_mem_cons.2 ⟨X25.down, List.forall_mem_cons.2 ⟨X26.down, List.forall_mem_cons.2 ⟨X27.down, List.forall_mem_cons.2 ⟨X28.down, List.forall_mem_cons.2 ⟨X29.down, fun _ h => nomatch h⟩⟩⟩⟩⟩

private def allB6 : List (List ℕ) :=
  (range' 1 5).map (fun b3 => [6, b3])

private def cover6 : PLift ((allB6).filter liveP = liveL4) := ⟨by decide +kernel⟩

private lemma boxv6 {b3 : ℕ} (hb3 : 1 ≤ b3) (hna : SF 6 b3 < 2 * PF 6 b3) (hs : PF 6 b3 * 108139185 < 10 ^ 21) : boxOK 6 b3 = true := by
  have u3 : b3 ≤ 5 := by
    by_contra hc
    have k1 : PF 6 6 ≤ PF 6 b3 := by unfold PF; gcongr; all_goals omega
    have k2 : 10 ^ 21 ≤ PF 6 6 * 108139185 := by norm_num [PF]
    have k3 := Nat.mul_le_mul_right 108139185 k1
    omega
  have hm : [6, b3] ∈ allB6 := List.mem_map.2 ⟨b3, mem_range'_1.2 ⟨hb3, by omega⟩, rfl⟩
  have hlv : [6, b3] ∈ liveL4 := by
    rw [← cover6.down]
    refine List.mem_filter.2 ⟨hm, ?_⟩
    simp only [liveP, decide_eq_true hs, decide_eq_false (Nat.not_le.2 hna), Bool.not_false, Bool.and_self]
  exact LC4 [6, b3] hlv

private def liveL5 : List (List ℕ) :=
  [[7, 1], [7, 2], [7, 3], [7, 4]]

private lemma LC5 : ∀ l ∈ liveL5, boxL l = true :=
  List.forall_mem_cons.2 ⟨X30.down, List.forall_mem_cons.2 ⟨X31.down, List.forall_mem_cons.2 ⟨X32.down, List.forall_mem_cons.2 ⟨X33.down, fun _ h => nomatch h⟩⟩⟩⟩

private def allB7 : List (List ℕ) :=
  (range' 1 4).map (fun b3 => [7, b3])

private def cover7 : PLift ((allB7).filter liveP = liveL5) := ⟨by decide +kernel⟩

private lemma boxv7 {b3 : ℕ} (hb3 : 1 ≤ b3) (hna : SF 7 b3 < 2 * PF 7 b3) (hs : PF 7 b3 * 108139185 < 10 ^ 21) : boxOK 7 b3 = true := by
  have u3 : b3 ≤ 4 := by
    by_contra hc
    have k1 : PF 7 5 ≤ PF 7 b3 := by unfold PF; gcongr; all_goals omega
    have k2 : 10 ^ 21 ≤ PF 7 5 * 108139185 := by norm_num [PF]
    have k3 := Nat.mul_le_mul_right 108139185 k1
    omega
  have hm : [7, b3] ∈ allB7 := List.mem_map.2 ⟨b3, mem_range'_1.2 ⟨hb3, by omega⟩, rfl⟩
  have hlv : [7, b3] ∈ liveL5 := by
    rw [← cover7.down]
    refine List.mem_filter.2 ⟨hm, ?_⟩
    simp only [liveP, decide_eq_true hs, decide_eq_false (Nat.not_le.2 hna), Bool.not_false, Bool.and_self]
  exact LC5 [7, b3] hlv

private def liveL6 : List (List ℕ) :=
  [[8, 1], [8, 2], [8, 3], [8, 4]]

private lemma LC6 : ∀ l ∈ liveL6, boxL l = true :=
  List.forall_mem_cons.2 ⟨X34.down, List.forall_mem_cons.2 ⟨X35.down, List.forall_mem_cons.2 ⟨X36.down, List.forall_mem_cons.2 ⟨X37.down, fun _ h => nomatch h⟩⟩⟩⟩

private def allB8 : List (List ℕ) :=
  (range' 1 4).map (fun b3 => [8, b3])

private def cover8 : PLift ((allB8).filter liveP = liveL6) := ⟨by decide +kernel⟩

private lemma boxv8 {b3 : ℕ} (hb3 : 1 ≤ b3) (hna : SF 8 b3 < 2 * PF 8 b3) (hs : PF 8 b3 * 108139185 < 10 ^ 21) : boxOK 8 b3 = true := by
  have u3 : b3 ≤ 4 := by
    by_contra hc
    have k1 : PF 8 5 ≤ PF 8 b3 := by unfold PF; gcongr; all_goals omega
    have k2 : 10 ^ 21 ≤ PF 8 5 * 108139185 := by norm_num [PF]
    have k3 := Nat.mul_le_mul_right 108139185 k1
    omega
  have hm : [8, b3] ∈ allB8 := List.mem_map.2 ⟨b3, mem_range'_1.2 ⟨hb3, by omega⟩, rfl⟩
  have hlv : [8, b3] ∈ liveL6 := by
    rw [← cover8.down]
    refine List.mem_filter.2 ⟨hm, ?_⟩
    simp only [liveP, decide_eq_true hs, decide_eq_false (Nat.not_le.2 hna), Bool.not_false, Bool.and_self]
  exact LC6 [8, b3] hlv

private def liveL7 : List (List ℕ) :=
  [[9, 1], [9, 2], [9, 3]]

private lemma LC7 : ∀ l ∈ liveL7, boxL l = true :=
  List.forall_mem_cons.2 ⟨X38.down, List.forall_mem_cons.2 ⟨X39.down, List.forall_mem_cons.2 ⟨X40.down, fun _ h => nomatch h⟩⟩⟩

private def allB9 : List (List ℕ) :=
  (range' 1 3).map (fun b3 => [9, b3])

private def cover9 : PLift ((allB9).filter liveP = liveL7) := ⟨by decide +kernel⟩

private lemma boxv9 {b3 : ℕ} (hb3 : 1 ≤ b3) (hna : SF 9 b3 < 2 * PF 9 b3) (hs : PF 9 b3 * 108139185 < 10 ^ 21) : boxOK 9 b3 = true := by
  have u3 : b3 ≤ 3 := by
    by_contra hc
    have k1 : PF 9 4 ≤ PF 9 b3 := by unfold PF; gcongr; all_goals omega
    have k2 : 10 ^ 21 ≤ PF 9 4 * 108139185 := by norm_num [PF]
    have k3 := Nat.mul_le_mul_right 108139185 k1
    omega
  have hm : [9, b3] ∈ allB9 := List.mem_map.2 ⟨b3, mem_range'_1.2 ⟨hb3, by omega⟩, rfl⟩
  have hlv : [9, b3] ∈ liveL7 := by
    rw [← cover9.down]
    refine List.mem_filter.2 ⟨hm, ?_⟩
    simp only [liveP, decide_eq_true hs, decide_eq_false (Nat.not_le.2 hna), Bool.not_false, Bool.and_self]
  exact LC7 [9, b3] hlv

private def liveL8 : List (List ℕ) :=
  [[10, 1], [10, 2], [10, 3]]

private lemma LC8 : ∀ l ∈ liveL8, boxL l = true :=
  List.forall_mem_cons.2 ⟨X41.down, List.forall_mem_cons.2 ⟨X42.down, List.forall_mem_cons.2 ⟨X43.down, fun _ h => nomatch h⟩⟩⟩

private def allB10 : List (List ℕ) :=
  (range' 1 3).map (fun b3 => [10, b3])

private def cover10 : PLift ((allB10).filter liveP = liveL8) := ⟨by decide +kernel⟩

private lemma boxv10 {b3 : ℕ} (hb3 : 1 ≤ b3) (hna : SF 10 b3 < 2 * PF 10 b3) (hs : PF 10 b3 * 108139185 < 10 ^ 21) : boxOK 10 b3 = true := by
  have u3 : b3 ≤ 3 := by
    by_contra hc
    have k1 : PF 10 4 ≤ PF 10 b3 := by unfold PF; gcongr; all_goals omega
    have k2 : 10 ^ 21 ≤ PF 10 4 * 108139185 := by norm_num [PF]
    have k3 := Nat.mul_le_mul_right 108139185 k1
    omega
  have hm : [10, b3] ∈ allB10 := List.mem_map.2 ⟨b3, mem_range'_1.2 ⟨hb3, by omega⟩, rfl⟩
  have hlv : [10, b3] ∈ liveL8 := by
    rw [← cover10.down]
    refine List.mem_filter.2 ⟨hm, ?_⟩
    simp only [liveP, decide_eq_true hs, decide_eq_false (Nat.not_le.2 hna), Bool.not_false, Bool.and_self]
  exact LC8 [10, b3] hlv

private def liveL9 : List (List ℕ) :=
  [[11, 1], [11, 2]]

private lemma LC9 : ∀ l ∈ liveL9, boxL l = true :=
  List.forall_mem_cons.2 ⟨X44.down, List.forall_mem_cons.2 ⟨X45.down, fun _ h => nomatch h⟩⟩

private def allB11 : List (List ℕ) :=
  (range' 1 2).map (fun b3 => [11, b3])

private def cover11 : PLift ((allB11).filter liveP = liveL9) := ⟨by decide +kernel⟩

private lemma boxv11 {b3 : ℕ} (hb3 : 1 ≤ b3) (hna : SF 11 b3 < 2 * PF 11 b3) (hs : PF 11 b3 * 108139185 < 10 ^ 21) : boxOK 11 b3 = true := by
  have u3 : b3 ≤ 2 := by
    by_contra hc
    have k1 : PF 11 3 ≤ PF 11 b3 := by unfold PF; gcongr; all_goals omega
    have k2 : 10 ^ 21 ≤ PF 11 3 * 108139185 := by norm_num [PF]
    have k3 := Nat.mul_le_mul_right 108139185 k1
    omega
  have hm : [11, b3] ∈ allB11 := List.mem_map.2 ⟨b3, mem_range'_1.2 ⟨hb3, by omega⟩, rfl⟩
  have hlv : [11, b3] ∈ liveL9 := by
    rw [← cover11.down]
    refine List.mem_filter.2 ⟨hm, ?_⟩
    simp only [liveP, decide_eq_true hs, decide_eq_false (Nat.not_le.2 hna), Bool.not_false, Bool.and_self]
  exact LC9 [11, b3] hlv

private def liveL10 : List (List ℕ) :=
  [[12, 1], [12, 2]]

private lemma LC10 : ∀ l ∈ liveL10, boxL l = true :=
  List.forall_mem_cons.2 ⟨X46.down, List.forall_mem_cons.2 ⟨X47.down, fun _ h => nomatch h⟩⟩

private def allB12 : List (List ℕ) :=
  (range' 1 2).map (fun b3 => [12, b3])

private def cover12 : PLift ((allB12).filter liveP = liveL10) := ⟨by decide +kernel⟩

private lemma boxv12 {b3 : ℕ} (hb3 : 1 ≤ b3) (hna : SF 12 b3 < 2 * PF 12 b3) (hs : PF 12 b3 * 108139185 < 10 ^ 21) : boxOK 12 b3 = true := by
  have u3 : b3 ≤ 2 := by
    by_contra hc
    have k1 : PF 12 3 ≤ PF 12 b3 := by unfold PF; gcongr; all_goals omega
    have k2 : 10 ^ 21 ≤ PF 12 3 * 108139185 := by norm_num [PF]
    have k3 := Nat.mul_le_mul_right 108139185 k1
    omega
  have hm : [12, b3] ∈ allB12 := List.mem_map.2 ⟨b3, mem_range'_1.2 ⟨hb3, by omega⟩, rfl⟩
  have hlv : [12, b3] ∈ liveL10 := by
    rw [← cover12.down]
    refine List.mem_filter.2 ⟨hm, ?_⟩
    simp only [liveP, decide_eq_true hs, decide_eq_false (Nat.not_le.2 hna), Bool.not_false, Bool.and_self]
  exact LC10 [12, b3] hlv

private def liveL11 : List (List ℕ) :=
  [[13, 1]]

private lemma LC11 : ∀ l ∈ liveL11, boxL l = true :=
  List.forall_mem_cons.2 ⟨X48.down, fun _ h => nomatch h⟩

private def allB13 : List (List ℕ) :=
  (range' 1 1).map (fun b3 => [13, b3])

private def cover13 : PLift ((allB13).filter liveP = liveL11) := ⟨by decide +kernel⟩

private lemma boxv13 {b3 : ℕ} (hb3 : 1 ≤ b3) (hna : SF 13 b3 < 2 * PF 13 b3) (hs : PF 13 b3 * 108139185 < 10 ^ 21) : boxOK 13 b3 = true := by
  have u3 : b3 ≤ 1 := by
    by_contra hc
    have k1 : PF 13 2 ≤ PF 13 b3 := by unfold PF; gcongr; all_goals omega
    have k2 : 10 ^ 21 ≤ PF 13 2 * 108139185 := by norm_num [PF]
    have k3 := Nat.mul_le_mul_right 108139185 k1
    omega
  have hm : [13, b3] ∈ allB13 := List.mem_map.2 ⟨b3, mem_range'_1.2 ⟨hb3, by omega⟩, rfl⟩
  have hlv : [13, b3] ∈ liveL11 := by
    rw [← cover13.down]
    refine List.mem_filter.2 ⟨hm, ?_⟩
    simp only [liveP, decide_eq_true hs, decide_eq_false (Nat.not_le.2 hna), Bool.not_false, Bool.and_self]
  exact LC11 [13, b3] hlv

private def liveL12 : List (List ℕ) :=
  [[14, 1]]

private lemma LC12 : ∀ l ∈ liveL12, boxL l = true :=
  List.forall_mem_cons.2 ⟨X49.down, fun _ h => nomatch h⟩

private def allB14 : List (List ℕ) :=
  (range' 1 1).map (fun b3 => [14, b3])

private def cover14 : PLift ((allB14).filter liveP = liveL12) := ⟨by decide +kernel⟩

private lemma boxv14 {b3 : ℕ} (hb3 : 1 ≤ b3) (hna : SF 14 b3 < 2 * PF 14 b3) (hs : PF 14 b3 * 108139185 < 10 ^ 21) : boxOK 14 b3 = true := by
  have u3 : b3 ≤ 1 := by
    by_contra hc
    have k1 : PF 14 2 ≤ PF 14 b3 := by unfold PF; gcongr; all_goals omega
    have k2 : 10 ^ 21 ≤ PF 14 2 * 108139185 := by norm_num [PF]
    have k3 := Nat.mul_le_mul_right 108139185 k1
    omega
  have hm : [14, b3] ∈ allB14 := List.mem_map.2 ⟨b3, mem_range'_1.2 ⟨hb3, by omega⟩, rfl⟩
  have hlv : [14, b3] ∈ liveL12 := by
    rw [← cover14.down]
    refine List.mem_filter.2 ⟨hm, ?_⟩
    simp only [liveP, decide_eq_true hs, decide_eq_false (Nat.not_le.2 hna), Bool.not_false, Bool.and_self]
  exact LC12 [14, b3] hlv

private lemma box_all {b1 b3 : ℕ} (hb1 : 2 ≤ b1) (hb3 : 1 ≤ b3) (hs : PF b1 b3 * 108139185 < 10 ^ 21) : boxOK b1 b3 = true := by
  have u1 : b1 ≤ 14 := by
    by_contra hc
    have k1 : PF 15 1 ≤ PF b1 b3 := by unfold PF; gcongr; all_goals omega
    have k2 : 10 ^ 21 ≤ PF 15 1 * 108139185 := by norm_num [PF]
    have k3 := Nat.mul_le_mul_right 108139185 k1
    omega
  rcases Nat.lt_or_ge (SF b1 b3) (2 * PF b1 b3) with hna | hab
  · interval_cases b1
    exacts [boxv2 hb3 hna hs, boxv3 hb3 hna hs, boxv4 hb3 hna hs, boxv5 hb3 hna hs, boxv6 hb3 hna hs, boxv7 hb3 hna hs, boxv8 hb3 hna hs, boxv9 hb3 hna hs, boxv10 hb3 hna hs, boxv11 hb3 hna hs, boxv12 hb3 hna hs, boxv13 hb3 hna hs, boxv14 hb3 hna hs]
  · simp only [boxOK, decide_eq_true hab, Bool.or_true, Bool.true_or]

private lemma qs_dec {b1 b3 q e : ℕ} (h : qsOK b1 b3 = true) (hq : q.Prime) (hlo : 99 ≤ q) (hodd : q % 2 = 1)
    (he : 0 < e) (hs : PF b1 b3 * q ^ e * RQ q < 10 ^ 21) (hP : 12075 ≤ PF b1 b3) : caseOK b1 b3 q e = true := by
  have k0 : q ≤ q ^ e := Nat.le_self_pow he.ne' q
  have hqhi : q ≤ 16960 := by
    by_contra hc
    have k1 : 16961 * RQ 16961 ≤ q * RQ q := Nat.mul_le_mul (by omega) (RQ_mono (by omega))
    have k3 : 12075 * (q * RQ q) ≤ PF b1 b3 * q ^ e * RQ q := by
      calc 12075 * (q * RQ q) = 12075 * q * RQ q := by ring
        _ ≤ PF b1 b3 * q ^ e * RQ q := Nat.mul_le_mul_right _ (Nat.mul_le_mul hP k0)
    have k4 : 10 ^ 21 ≤ 12075 * (16961 * RQ 16961) := by norm_num [RQ]
    have k5 := Nat.mul_le_mul_left 12075 k1
    omega
  have heq : e ≤ 5 := by
    by_contra hc
    have k1 : 99 ^ 6 ≤ q ^ e := (Nat.pow_le_pow_left hlo _).trans (Nat.pow_le_pow_right (by omega) (by omega))
    have k2 : 12075 * 99 ^ 6 * RQ 99 ≤ PF b1 b3 * q ^ e * RQ q :=
      Nat.mul_le_mul (Nat.mul_le_mul hP k1) (RQ_mono hlo)
    have k4 : 10 ^ 21 ≤ 12075 * 99 ^ 6 * RQ 99 := by norm_num [RQ]
    omega
  have hmem : q ∈ range' 99 8431 2 := mem_range'.2 ⟨(q - 99) / 2, by omega, by omega⟩
  have h1 := all_eq_true.1 h q hmem
  have h2 : smallDiv q = false := smallDiv_false hq
  simp only [h2, Bool.false_or] at h1
  exact all_eq_true.1 h1 e (mem_range'_1.2 ⟨by omega, by omega⟩)

private lemma case_dec {b1 b3 q e : ℕ} (h : caseOK b1 b3 q e = true) (hs : PF b1 b3 * q ^ e * RQ q < 10 ^ 21)
    (hc : covB b1 b3 q = false) :
    SF b1 b3 * sigmaPE q e * tN (q + 2) 2 ≤ 2 * (PF b1 b3 * q ^ e) * tD (q + 2) 2 ∨ (3 * q + 37 ≤ PF b1 b3 ∧ (
    (6 ≤ Nat.gcd (SF b1 b3 * sigmaPE q e) (2 * (PF b1 b3 * q ^ e)) ∧
      holesOK (Nat.gcd (SF b1 b3 * sigmaPE q e) (2 * (PF b1 b3 * q ^ e))) = true) ∨
    gBB 2 (q + 2) ((10 ^ 21 - 1) / (PF b1 b3 * q ^ e)) (SF b1 b3 * sigmaPE q e) (PF b1 b3 * q ^ e) = true)) := by
  unfold caseOK at h
  rw [hc, decide_eq_true hs] at h
  simpa only [Bool.not_true, Bool.false_or, or_eq_true, and_eq_true, decide_eq_true_eq] using h

private lemma box_dec {b1 b3 : ℕ} (h : boxOK b1 b3 = true) (hs : PF b1 b3 * 108139185 < 10 ^ 21) :
    2 * PF b1 b3 ≤ SF b1 b3 ∨ qsOK b1 b3 = true := by
  unfold boxOK at h
  rw [decide_eq_true hs] at h
  simpa only [Bool.not_true, Bool.false_or, or_eq_true, and_eq_true, decide_eq_true_eq] using h

private lemma mainC {b1 b3 q1 q2 q3 q4 f1 f2 f3 f4 : ℕ} (hb1 : 2 ≤ b1) (hb3 : 1 ≤ b3)
    (hp1 : q1.Prime) (hp2 : q2.Prime) (hp3 : q3.Prime) (hp4 : q4.Prime)
    (l1 : 99 ≤ q1) (hc2 : q1 + 2 ≤ q2) (hc3 : q2 + 2 ≤ q3) (hc4 : q3 + 2 ≤ q4)
    (hf1 : 0 < f1) (hf2 : 0 < f2) (hf3 : 0 < f3) (hf4 : 0 < f4)
    (hodd : q1 % 2 = 1) (hcov : covB b1 b3 q1 = false)
    (hlt : PF b1 b3 * q1 ^ f1 * q2 ^ f2 * q3 ^ f3 * q4 ^ f4 < 10 ^ 21) (hw : (PF b1 b3 * q1 ^ f1 * q2 ^ f2 * q3 ^ f3 * q4 ^ f4).Weird)
    (hdef : ∀ d ∈ (PF b1 b3 * q1 ^ f1 * q2 ^ f2 * q3 ^ f3 * q4 ^ f4).properDivisors, d.Deficient) : False := by
  have k1 := Nat.le_self_pow hf1.ne' q1
  have z1 := hp1.pos
  have k2 := Nat.le_self_pow hf2.ne' q2
  have z2 := hp2.pos
  have l2 : 101 ≤ q2 := by omega
  have k3 := Nat.le_self_pow hf3.ne' q3
  have z3 := hp3.pos
  have l3 : 103 ≤ q3 := by omega
  have k4 := Nat.le_self_pow hf4.ne' q4
  have z4 := hp4.pos
  have l4 : 105 ≤ q4 := by omega
  have hP := P0_le hb1 hb3
  have hPd := P0_dvd hb1 hb3
  have hPpos : 0 < PF b1 b3 := by omega
  have s0 : PF b1 b3 * 108139185 < 10 ^ 21 := by
    calc PF b1 b3 * 108139185 = PF b1 b3 * (99 * 101 * 103 * 105) := by norm_num
      _ ≤ PF b1 b3 * (q1 ^ f1 * q2 ^ f2 * q3 ^ f3 * q4 ^ f4) := Nat.mul_le_mul_left _ (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul ((show 99 ≤ q1 ^ f1 by omega)) (show 101 ≤ q2 ^ f2 by omega)) (show 103 ≤ q3 ^ f3 by omega)) (show 105 ≤ q4 ^ f4 by omega))
      _ = PF b1 b3 * q1 ^ f1 * q2 ^ f2 * q3 ^ f3 * q4 ^ f4 := by ring
      _ < 10 ^ 21 := hlt
  have s1 : PF b1 b3 * q1 ^ f1 * RQ q1 < 10 ^ 21 := by
    calc PF b1 b3 * q1 ^ f1 * RQ q1 = PF b1 b3 * q1 ^ f1 * ((q1 + 2) * (q1 + 4) * (q1 + 6)) := by rfl
      _ ≤ PF b1 b3 * q1 ^ f1 * (q2 ^ f2 * q3 ^ f3 * q4 ^ f4) := Nat.mul_le_mul_left _ (Nat.mul_le_mul (Nat.mul_le_mul ((show q1 + 2 ≤ q2 ^ f2 by omega)) (show q1 + 4 ≤ q3 ^ f3 by omega)) (show q1 + 6 ≤ q4 ^ f4 by omega))
      _ = PF b1 b3 * q1 ^ f1 * q2 ^ f2 * q3 ^ f3 * q4 ^ f4 := by ring
      _ < 10 ^ 21 := hlt
  have sz0 : PF b1 b3 * q1 ^ 4 < 10 ^ 21 := by
    calc PF b1 b3 * q1 ^ 4 = PF b1 b3 * (q1 * q1 * q1 * q1) := by ring
      _ ≤ PF b1 b3 * (q1 ^ f1 * q2 ^ f2 * q3 ^ f3 * q4 ^ f4) := Nat.mul_le_mul_left _ (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul ((show q1 ≤ q1 ^ f1 by omega)) (show q1 ≤ q2 ^ f2 by omega)) (show q1 ≤ q3 ^ f3 by omega)) (show q1 ≤ q4 ^ f4 by omega))
      _ = PF b1 b3 * q1 ^ f1 * q2 ^ f2 * q3 ^ f3 * q4 ^ f4 := by ring
      _ < 10 ^ 21 := hlt
  have sz1 : PF b1 b3 * q1 ^ f1 * q2 ^ 3 < 10 ^ 21 := by
    calc PF b1 b3 * q1 ^ f1 * q2 ^ 3 = PF b1 b3 * q1 ^ f1 * (q2 * q2 * q2) := by ring
      _ ≤ PF b1 b3 * q1 ^ f1 * (q2 ^ f2 * q3 ^ f3 * q4 ^ f4) := Nat.mul_le_mul_left _ (Nat.mul_le_mul (Nat.mul_le_mul ((show q2 ≤ q2 ^ f2 by omega)) (show q2 ≤ q3 ^ f3 by omega)) (show q2 ≤ q4 ^ f4 by omega))
      _ = PF b1 b3 * q1 ^ f1 * q2 ^ f2 * q3 ^ f3 * q4 ^ f4 := by ring
      _ < 10 ^ 21 := hlt
  have sz2 : PF b1 b3 * q1 ^ f1 * q2 ^ f2 * q3 ^ 2 < 10 ^ 21 := by
    calc PF b1 b3 * q1 ^ f1 * q2 ^ f2 * q3 ^ 2 = PF b1 b3 * q1 ^ f1 * q2 ^ f2 * (q3 * q3) := by ring
      _ ≤ PF b1 b3 * q1 ^ f1 * q2 ^ f2 * (q3 ^ f3 * q4 ^ f4) := Nat.mul_le_mul_left _ (Nat.mul_le_mul ((show q3 ≤ q3 ^ f3 by omega)) (show q3 ≤ q4 ^ f4 by omega))
      _ = PF b1 b3 * q1 ^ f1 * q2 ^ f2 * q3 ^ f3 * q4 ^ f4 := by ring
      _ < 10 ^ 21 := hlt
  have M1 : 12075 * 99 ≤ PF b1 b3 * q1 ^ f1 := Nat.mul_le_mul hP (show 99 ≤ q1 ^ f1 by omega)
  have M2 : 12075 * 99 * 101 ≤ PF b1 b3 * q1 ^ f1 * q2 ^ f2 := Nat.mul_le_mul M1 (show 101 ≤ q2 ^ f2 by omega)
  have M3 : 12075 * 99 * 101 * 103 ≤ PF b1 b3 * q1 ^ f1 * q2 ^ f2 * q3 ^ f3 := Nat.mul_le_mul M2 (show 103 ≤ q3 ^ f3 by omega)
  have nd1 : ¬ q1 ∣ PF b1 b3 := ndvdPF hp1 (by omega)
  have nd2 : ¬ q2 ∣ PF b1 b3 * q1 ^ f1 := ndvd_mul2 hp2 (ndvdPF hp2 (by omega)) (ndvd_pow hp2 hp1 (by omega))
  have nd3 : ¬ q3 ∣ PF b1 b3 * q1 ^ f1 * q2 ^ f2 := ndvd_mul2 hp3 (ndvd_mul2 hp3 (ndvdPF hp3 (by omega)) (ndvd_pow hp3 hp1 (by omega))) (ndvd_pow hp3 hp2 (by omega))
  have nd4 : ¬ q4 ∣ PF b1 b3 * q1 ^ f1 * q2 ^ f2 * q3 ^ f3 := ndvd_mul2 hp4 (ndvd_mul2 hp4 (ndvd_mul2 hp4 (ndvdPF hp4 (by omega)) (ndvd_pow hp4 hp1 (by omega))) (ndvd_pow hp4 hp2 (by omega))) (ndvd_pow hp4 hp3 (by omega))
  have hApos : 0 < PF b1 b3 * q1 ^ f1 * q2 ^ f2 * q3 ^ f3 := Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (hPpos) (pow_pos z1 _)) (pow_pos z2 _)) (pow_pos z3 _)
  have hlt2 : PF b1 b3 * q1 ^ f1 * q2 ^ f2 * q3 ^ f3 * 2 ≤ PF b1 b3 * q1 ^ f1 * q2 ^ f2 * q3 ^ f3 * q4 ^ f4 := Nat.mul_le_mul_left _ (by omega)
  have hPA : PF b1 b3 ∣ PF b1 b3 * q1 ^ f1 * q2 ^ f2 * q3 ^ f3 := Dvd.dvd.mul_right (Dvd.dvd.mul_right (Dvd.dvd.mul_right (dvd_refl _) _) _) _
  rcases box_dec (box_all hb1 hb3 s0) s0 with hab0 | hqs
  · have := le_of_dvd hApos hPA
    exact nd_contra hdef (d := PF b1 b3) (Dvd.dvd.mul_right hPA _) (by omega) (by rw [sigPF]; exact hab0)
  obtain ⟨PB, RB⟩ := ppS2 hb1 hb3
  have hcase := case_dec (qs_dec hqs hp1 l1 hodd hf1 s1 hP) s1 hcov
  have hσ1 : ∑ d ∈ (PF b1 b3 * q1 ^ f1).divisors, d = SF b1 b3 * sigmaPE q1 f1 := by rw [sig_mul_pow hp1 nd1 f1, sigPF]
  rcases hcase with hcut | ⟨hk1, hcase⟩
  · have ht : tailA 2 (q1 + 2) (PF b1 b3 * q1 ^ f1) (PF b1 b3 * q1 ^ f1 * q2 ^ f2 * q3 ^ f3 * q4 ^ f4) := by
      simp only [tailA]
      exact ⟨q2, f2, hp2, hc2, nd2, hf2, q3, f3, hp3, hc3, nd3, hf3, q4, f4, rfl, hp4, hc4, nd4, hf4⟩
    rw [← hσ1] at hcut
    exact (ab_cutA ht (Nat.mul_pos hPpos (pow_pos z1 _)) (by omega) hcut hw.1).elim
  rcases hcase with ⟨hgm, hho⟩ | hbb
  · have g1 : Nat.gcd (SF b1 b3 * sigmaPE q1 f1) (2 * (PF b1 b3 * q1 ^ f1)) ∣ ∑ d ∈ (PF b1 b3 * q1 ^ f1).divisors, d := by
      rw [hσ1]; exact Nat.gcd_dvd_left _ _
    have g2 : Nat.gcd (SF b1 b3 * sigmaPE q1 f1) (2 * (PF b1 b3 * q1 ^ f1)) ∣ 2 * (PF b1 b3 * q1 ^ f1) := Nat.gcd_dvd_right _ _
    have G1 := grow (by omega) hPd PB RB hp1 nd1 l1 hk1 f1
    have c1 := carry (e := f2) hp2 nd2 g1 g2
    have G2 := grow (by omega) (Dvd.dvd.mul_right (hPd) _) G1.1 G1.2 hp2 nd2 (by omega)
      (size_ok (QB := 94224) sz1 M1 (by norm_num) (by norm_num)) f2
    have c2 := carry (e := f3) hp3 nd3 c1.1 c1.2
    have G3 := grow (by omega) (Dvd.dvd.mul_right (Dvd.dvd.mul_right (hPd) _) _) G2.1 G2.2 hp3 nd3 (by omega)
      (size_ok (QB := 2877917) sz2 M2 (by norm_num) (by norm_num)) f3
    exact hw.2 (finish (by omega) (Dvd.dvd.mul_right (Dvd.dvd.mul_right (Dvd.dvd.mul_right (hPd) _) _) _) G3.1 G3.2 hp4 nd4 (by omega) hf4 c2.1 c2.2 hgm hho hw.1 hdef)
  · have G1 := grow (by omega) hPd PB RB hp1 nd1 l1 hk1 f1
    have G2 := grow (by omega) (Dvd.dvd.mul_right (hPd) _) G1.1 G1.2 hp2 nd2 (by omega)
      (size_ok (QB := 94224) sz1 M1 (by norm_num) (by norm_num)) f2
    have G3 := grow (by omega) (Dvd.dvd.mul_right (Dvd.dvd.mul_right (hPd) _) _) G2.1 G2.2 hp3 nd3 (by omega)
      (size_ok (QB := 2877917) sz2 M2 (by norm_num) (by norm_num)) f3
    rw [← hσ1] at hbb
    have ht : tailC 2 (q1 + 2) (PF b1 b3 * q1 ^ f1) (PF b1 b3 * q1 ^ f1 * q2 ^ f2 * q3 ^ f3 * q4 ^ f4) := by
      simp only [tailC]
      exact ⟨q2, f2, hp2, hc2, nd2, hf2, q3, f3, hp3, hc3, nd3, hf3, q4, f4, rfl, hp4, hc4, nd4, hf4, G3.1, G3.2⟩
    have hNle : PF b1 b3 * q1 ^ f1 * q2 ^ f2 * q3 ^ f3 * q4 ^ f4 ≤ 10 ^ 21 - 1 := by omega
    exact hw.2 (gBB_sound 2 (q1 + 2) _ _ _ hbb ht (Nat.div_le_div_right hNle)
      (le_trans hP (Nat.le_mul_of_pos_right _ (pow_pos z1 _))) (Dvd.dvd.mul_right hPd _)
      (by omega) (by omega) (by omega) hw.1 hdef)

end Erdos470S210A15

theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H3_R2_H3_R3_H3_R1_H3_R1_H2_R1_H3_R1_H3_R1.H1 := by
  dsimp only [OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H3_R2_H3_R3_H3_R1_H3_R1_H2_R1_H3_R1_H3_R1.H1]
  intro hprem xs ys hm hpw
  obtain ⟨prem0, prem1, prem2, prem3, prem4, prem5, -, prem7⟩ := hprem
  obtain ⟨hs, ht, hl⟩ := hm
  rcases xs with _ | ⟨⟨a0, b0⟩, _ | ⟨⟨a1, b1⟩, _ | ⟨⟨a2, b2⟩, _ | ⟨⟨a3, b3⟩, _ | ⟨x4, xs⟩⟩⟩⟩⟩ <;> simp at hs
  obtain ⟨⟨-, rfl, -, hb0⟩, ⟨hpa1, rfl, hb1⟩, ⟨-, rfl, -, hb2⟩, ⟨hpa3, rfl, hb3⟩⟩ := hs
  subst hb0 hb2
  rcases ys with _ | ⟨⟨q1, f1⟩, ys⟩
  · simp at hl
  have ht' := ht
  simp only [foldr_cons] at ht'
  obtain ⟨hc1, h2q1, hp1, hodd1, hf1, hrest⟩ := ht'
  by_cases hcv : Erdos470S210A15.covB b1 b3 q1 = true
  · simp only [Erdos470S210A15.covB, or_eq_true, and_eq_true, beq_iff_eq, decide_eq_true_eq] at hcv
    rcases hcv with hx0 | ⟨hx0, hx1⟩ | ⟨hx0, hx1⟩ | ⟨hx0, hx1⟩ | ⟨hx0, hx1⟩ | ⟨hx0, hx1⟩ | ⟨hx0, hx1⟩
    · subst hx0
      exact prem0 [(3, 1), (5, b1), (7, 1), (23, b3), (103, f1)] ys ⟨List.Forall₂.cons ⟨by norm_num, rfl, by norm_num, fun _ => rfl⟩ (List.Forall₂.cons ⟨hpa1, rfl, by omega, fun h => absurd h (by decide)⟩ (List.Forall₂.cons ⟨by norm_num, rfl, by norm_num, fun _ => rfl⟩ (List.Forall₂.cons ⟨hpa3, rfl, by omega, fun h => absurd h (by decide)⟩ (List.Forall₂.cons ⟨hp1, rfl, show 1 ≤ f1 by omega, fun h => absurd h (by decide)⟩ (List.Forall₂.nil))))), hrest, by simpa using hl⟩ hpw
    · subst hx1
      exact prem1 [(3, 1), (5, b1), (7, 1), (23, b3), (151, f1)] ys ⟨List.Forall₂.cons ⟨by norm_num, rfl, by norm_num, fun _ => rfl⟩ (List.Forall₂.cons ⟨hpa1, rfl, (show 2 ≤ b1 by omega), fun _ => hx0.symm⟩ (List.Forall₂.cons ⟨by norm_num, rfl, by norm_num, fun _ => rfl⟩ (List.Forall₂.cons ⟨hpa3, rfl, by omega, fun h => absurd h (by decide)⟩ (List.Forall₂.cons ⟨hp1, rfl, show 1 ≤ f1 by omega, fun h => absurd h (by decide)⟩ (List.Forall₂.nil))))), hrest, by simpa using hl⟩ hpw
    · subst hx1
      exact prem2 [(3, 1), (5, b1), (7, 1), (23, b3), (157, f1)] ys ⟨List.Forall₂.cons ⟨by norm_num, rfl, by norm_num, fun _ => rfl⟩ (List.Forall₂.cons ⟨hpa1, rfl, (show 2 ≤ b1 by omega), fun _ => hx0.symm⟩ (List.Forall₂.cons ⟨by norm_num, rfl, by norm_num, fun _ => rfl⟩ (List.Forall₂.cons ⟨hpa3, rfl, by omega, fun h => absurd h (by decide)⟩ (List.Forall₂.cons ⟨hp1, rfl, show 1 ≤ f1 by omega, fun h => absurd h (by decide)⟩ (List.Forall₂.nil))))), hrest, by simpa using hl⟩ hpw
    · subst hx1
      exact prem3 [(3, 1), (5, b1), (7, 1), (23, b3), (163, f1)] ys ⟨List.Forall₂.cons ⟨by norm_num, rfl, by norm_num, fun _ => rfl⟩ (List.Forall₂.cons ⟨hpa1, rfl, (show 2 ≤ b1 by omega), fun _ => hx0.symm⟩ (List.Forall₂.cons ⟨by norm_num, rfl, by norm_num, fun _ => rfl⟩ (List.Forall₂.cons ⟨hpa3, rfl, by omega, fun h => absurd h (by decide)⟩ (List.Forall₂.cons ⟨hp1, rfl, show 1 ≤ f1 by omega, fun h => absurd h (by decide)⟩ (List.Forall₂.nil))))), hrest, by simpa using hl⟩ hpw
    · subst hx1
      exact prem4 [(3, 1), (5, b1), (7, 1), (23, b3), (181, f1)] ys ⟨List.Forall₂.cons ⟨by norm_num, rfl, by norm_num, fun _ => rfl⟩ (List.Forall₂.cons ⟨hpa1, rfl, (show 2 ≤ b1 by omega), fun _ => hx0.symm⟩ (List.Forall₂.cons ⟨by norm_num, rfl, by norm_num, fun _ => rfl⟩ (List.Forall₂.cons ⟨hpa3, rfl, by omega, fun h => absurd h (by decide)⟩ (List.Forall₂.cons ⟨hp1, rfl, show 1 ≤ f1 by omega, fun h => absurd h (by decide)⟩ (List.Forall₂.nil))))), hrest, by simpa using hl⟩ hpw
    · exact prem5 [(3, 1), (5, b1), (7, 1), (23, b3)] ((q1, f1) :: ys) ⟨List.Forall₂.cons ⟨by norm_num, rfl, by norm_num, fun _ => rfl⟩ (List.Forall₂.cons ⟨hpa1, rfl, (show 2 ≤ b1 by omega), fun _ => hx0.symm⟩ (List.Forall₂.cons ⟨by norm_num, rfl, by norm_num, fun _ => rfl⟩ (List.Forall₂.cons ⟨hpa3, rfl, by omega, fun h => absurd h (by decide)⟩ (List.Forall₂.nil)))),
        by simp only [foldr_cons]; exact ⟨by omega, h2q1, hp1, hodd1, hf1, hrest⟩, hl⟩ hpw
    · exact prem7 [(3, 1), (5, b1), (7, 1), (23, b3)] ((q1, f1) :: ys) ⟨List.Forall₂.cons ⟨by norm_num, rfl, by norm_num, fun _ => rfl⟩ (List.Forall₂.cons ⟨hpa1, rfl, by omega, fun h => absurd h (by decide)⟩ (List.Forall₂.cons ⟨by norm_num, rfl, by norm_num, fun _ => rfl⟩ (List.Forall₂.cons ⟨hpa3, rfl, by omega, fun h => absurd h (by decide)⟩ (List.Forall₂.nil)))),
        by simp only [foldr_cons]; exact ⟨by omega, h2q1, hp1, hodd1, hf1, hrest⟩, hl⟩ hpw
  · have hcv' : Erdos470S210A15.covB b1 b3 q1 = false := by simpa using hcv
    rcases ys with _ | ⟨⟨q2, f2⟩, _ | ⟨⟨q3, f3⟩, _ | ⟨⟨q4, f4⟩, _ | ⟨y5, ys⟩⟩⟩⟩ <;> simp at hl
    simp only [foldr_cons, List.foldr_nil] at hrest
    obtain ⟨hc2, -, hp2, -, hf2, hc3, -, hp3, -, hf3, hc4, -, hp4, -, hf4, -⟩ := hrest
    suffices H : ∀ N : ℕ, N = Erdos470S210A15.PF b1 b3 * q1 ^ f1 * q2 ^ f2 * q3 ^ f3 * q4 ^ f4 → N < 10 ^ 21 → N.Weird →
        (∀ d ∈ N.properDivisors, d.Deficient) → False by
      exact H _ (by simp only [Erdos470S210A15.PF, List.cons_append, List.nil_append, List.map_cons, List.map_nil,
        List.prod_cons, List.prod_nil]; ring)
    rintro N rfl hlt hw hdef
    exact Erdos470S210A15.mainC hb1 hb3 hp1 hp2 hp3 hp4 hc1 hc2 hc3 hc4 hf1 hf2 hf3 hf4 (Nat.odd_iff.1 hodd1) hcv' hlt hw hdef
