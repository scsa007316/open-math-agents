import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H4_R2_H3_R2_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H3_R1
open ArithmeticFunction renaming sigma → 𝓂,sigma_apply → 𝓭,isMultiplicative_sigma → 𝓮
open Bool renaming and_eq_true → 𝒬,and_self → 𝒳,not_false → 𝒴,or_eq_true → 𝒷,false_or → 𝓙,or_true → 𝓛,not_eq_true' → 𝓫,not_true → 𝓱,true_or → 𝔘,and_true → 𝔙
open Finset renaming sum_insert → 𝓍,sdiff_subset → 𝓢,sum_sdiff → 𝓧,mem_image → 𝓨,sum_union → 𝓹,sum_range_succ → 𝓺,sum_image → 𝓻,subset_insert → 𝓼,range → 𝓽,mul_sum → 𝓾,mem_union → 𝓿,insert_subset_insert → 𝔀,empty_subset → 𝔁,disjoint_left → 𝔂
open List renaming forall_mem_cons → 𝒜,mem_range'_1 → 𝒢,range' → 𝒦,all_eq_true → 𝒪,mem_filter → 𝒯,mem_flatMap → 𝒰,mem_map → 𝒶,mem_cons_of_mem → 𝒻,mem_cons_self → 𝓀,contains_iff_mem → 𝓈,mem_cons → 𝓋,mem_toFinset → 𝓏,nodup_cons → 𝓒,mem_append → 𝓓,foldr_cons → 𝓔,nodup_nil → 𝓖,mem_singleton → 𝓦,any_eq_false → 𝓪,toFinset_cons → 𝔃,sum_toFinset → 𝔄,range'_append → 𝔅,range → 𝔇,prod_nil → 𝔈,prod_cons → 𝔉,not_mem_nil → 𝔊,nil_append → 𝔍,mem_singleton_self → 𝔎,mem_reverse → 𝔏,mem_range' → 𝔐,map_nil → 𝔑,map_cons → 𝔒,foldr_nil → 𝔓,cons_append → 𝔔,any_eq_true → 𝔖,all_append → 𝔗
open Nat renaming mul_le_mul_right → 𝒞,mul_le_mul_left → 𝒥,mul_le_mul → 𝒩,mul_pos → 𝒱,mem_properDivisors → 𝒲,le_self_pow → 𝒵,not_le → 𝒸,le_mul_of_pos_right → 𝒹,mul_lt_mul_of_pos_left → 𝒽,le_of_mul_le_mul_right → 𝒾,pow_le_pow_left → 𝒿,dvd_of_mod_eq_zero → 𝓁,pow_le_pow_right → 𝓃,Abundant → 𝓅,le_of_dvd → 𝓆,mul_div_cancel_left → 𝓇,mul_add → 𝓊,Deficient → 𝓌,eq_or_lt_of_le → 𝓎,self_notMem_properDivisors → 𝓐,insert_self_properDivisors → 𝓑,one_le_pow → 𝓗,lt_of_mul_lt_mul_right → 𝓘,lt_of_mul_lt_mul_left → 𝓚,mul_comm → 𝓜,lt_or_ge → 𝓠,le_div_iff_mul_le → 𝓣,mul_dvd_mul_left → 𝓥,eq_zero_or_pos → 𝓩,gcd_dvd_right → 𝓬,mem_divisors → 𝓯,gcd_dvd_left → 𝓰,sub_mul → 𝓳,dvd_sub → 𝓴,mod_lt → 𝓵


/-! Proof of Erdos470.erdos_470.variants.odd_weird_10_pow_21.R1.H1.R2.H3.R1.H4.R2.H3.R2.H3.R1.H1.R1.H2.R1.H1.R1.H2.R1.H3.R1.H1 (s199, the s185 and s188 general gap method as extended by s193 and s199). The link fixes the prefix and leaves 5 more primes, the first at least 21. Premises of this step cover the listed first primes and exponent cases. Otherwise a kernel table checks, for every exponent box of the prefix, either abundance of the prefix, or a subset-sum interval for its proper divisors (threshold 37, small sums other than 2, 5, 6, 9, 12, 15, 19, 26, 36 come from divisors of 4641) and, for every first prime and exponent, either a gcd g of sigma(n1) and 2 n1 with g at least 14 and no hole a multiple of g, or a bounded search over the later primes (s199) in which every branch ends in a non-deficient proper divisor, a gcd test as above, or a last-prime check: abundance bounds the last prime, at exponent 2 or more it is forced, and the subset-sum gap left at the last step is not a hole. The gap argument then grows the subset sums along each later prime and closes with the complement lemma. Divisor-sum lemmas, subset-sum intervals and the complement lemma follow the box proofs of bdolan02 (PRs 235310, 235023) and the s185 and s188 files. In the search, a branch also stops as soon as the primes still to come cannot make n abundant, since each later prime p multiplies the abundancy by at most p/(p-1) (s206). For the first later prime, each case checks directly that the prefix is large enough for the first growth step, or else closes the case by the same abundance cut applied to all primes after the prefix (s210). -/
namespace Erdos470S210A68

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
    sigmaPE p e = ∑ i ∈ 𝓽            (e + 1), p ^ i := by
  induction e with
  | zero => simp [sigmaPE]
  | succ e ih => rw [sigmaPE, 𝓺                    , ih]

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
  have h1 : (𝓂                        1) (a * b) =
      (𝓂                        1) a * (𝓂                        1) b :=
    𝓮.map_mul_of_coprime                                         h
  simpa [𝓭                             ] using h1

private lemma pseudoperfect_of_complement {n : ℕ} (hn : 0 < n)
    (hAb : 2 * n < ∑ d ∈ n.divisors, d)
    {T : Finset ℕ} (hT : T ⊆ n.properDivisors)
    (hsum : ∑ d ∈ T, d = (∑ d ∈ n.divisors, d) - 2 * n) :
    n.Pseudoperfect := by
  have hsplit : ∑ d ∈ n.divisors, d = (∑ d ∈ n.properDivisors, d) + n := by
    rw [← 𝓑                              hn.ne', 𝓍                 𝓐                             ]; omega
  refine ⟨hn, n.properDivisors \ T, 𝓢                  , ?_⟩
  have hsdiff := 𝓧                (f := fun d : ℕ => d) hT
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
    simp only [pushIv, 𝓦                 ] at hj
    subst hj
    exact hiv t ht1 ht2
  | cons hd tl =>
    rcases hd with ⟨a, b⟩
    dsimp only [pushIv]
    split_ifs with h
    · intro j hj t ht1 ht2
      rcases 𝓋.mp             hj with rfl | htl
      · by_cases htb : t ≤ b
        · exact hacc (a, b) (𝓀                  ..) t ht1 htb
        · exact hiv t (by omega) (by omega)
      · exact hacc j (𝒻                    _ htl) t ht1 ht2
    · intro j hj t ht1 ht2
      rcases 𝓋.mp             hj with rfl | htl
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
    simp only [mergeIvsRev, 𝓓              ] at hj
    rcases hj with (h | h) | h
    exacts [hxs j h t ht1 ht2, hys j h t ht1 ht2, hacc j h t ht1 ht2]
  | _ + 1, [], [], acc, _, _, hacc => hacc
  | fuel + 1, x :: xs, [], acc, hxs, _, hacc =>
    validIvs_mergeIvsRev fuel xs [] (pushIv x acc)
      (fun j hj => hxs j (𝒻                    _ hj))
      (fun _ h => nomatch h)
      (validIvs_pushIv (hxs x (𝓀                  ..)) hacc)
  | fuel + 1, [], y :: ys, acc, _, hys, hacc =>
    validIvs_mergeIvsRev fuel [] ys (pushIv y acc)
      (fun _ h => nomatch h)
      (fun j hj => hys j (𝒻                    _ hj))
      (validIvs_pushIv (hys y (𝓀                  ..)) hacc)
  | fuel + 1, x :: xs, y :: ys, acc, hxs, hys, hacc => by
    dsimp only [mergeIvsRev]
    split_ifs
    · exact validIvs_mergeIvsRev fuel xs (y :: ys) (pushIv x acc)
        (fun j hj => hxs j (𝒻                    _ hj)) hys
        (validIvs_pushIv (hxs x (𝓀                  ..)) hacc)
    · exact validIvs_mergeIvsRev fuel (x :: xs) ys (pushIv y acc)
        hxs (fun j hj => hys j (𝒻                    _ hj))
        (validIvs_pushIv (hys y (𝓀                  ..)) hacc)

private def mergeIvs (xs ys : List (ℕ × ℕ)) : List (ℕ × ℕ) :=
  (mergeIvsRev (xs.length + ys.length + 1) xs ys []).reverse

private lemma validIvs_mergeIvs {S : Finset ℕ} {xs ys : List (ℕ × ℕ)}
    (hxs : ValidIvs S xs) (hys : ValidIvs S ys) :
    ValidIvs S (mergeIvs xs ys) := by
  intro j hj t ht1 ht2
  exact validIvs_mergeIvsRev _ xs ys [] hxs hys (fun _ h => nomatch h) j (𝔏.mp                hj) t ht1 ht2

private def stepIvs (ivs : List (ℕ × ℕ)) (x : ℕ) : List (ℕ × ℕ) :=
  mergeIvs ivs (ivs.map fun iv => (iv.1 + x, iv.2 + x))

private lemma validIvs_stepIvs {S : Finset ℕ} {x : ℕ} {ivs : List (ℕ × ℕ)}
    (hx : x ∉ S) (h : ValidIvs S ivs) :
    ValidIvs (insert x S) (stepIvs ivs x) := by
  apply validIvs_mergeIvs
  · intro j hj t ht1 ht2
    obtain ⟨T, hT, hs⟩ := h j hj t ht1 ht2
    exact ⟨T, Finset.Subset.trans hT (𝓼                    x S), hs⟩
  · intro j hj t ht1 ht2
    obtain ⟨iv, hiv, rfl⟩ := 𝒶.mp            hj
    obtain ⟨T, hT, hs⟩ := h iv hiv (t - x) (by omega) (by omega)
    have hnx : x ∉ T := fun hxt => hx (hT hxt)
    refine ⟨insert x T, 𝔀                           x hT, ?_⟩
    rw [𝓍                 hnx, hs]; omega

private def subsetSumIvs : List ℕ → List (ℕ × ℕ)
  | [] => [(0, 0)]
  | x :: xs => stepIvs (subsetSumIvs xs) x

private lemma validIvs_subsetSumIvs : ∀ (l : List ℕ), l.Nodup → ValidIvs l.toFinset (subsetSumIvs l)
  | [], _ => by
    intro j hj t ht1 ht2
    simp only [subsetSumIvs, 𝓦                 ] at hj
    subst hj
    refine ⟨∅, 𝔁                   _, ?_⟩
    simp; omega
  | x :: xs, hnd => by
    obtain ⟨hx, hnd'⟩ := 𝓒.mp               hnd
    have hnot : x ∉ xs.toFinset := by simpa [𝓏                ] using hx
    have ih := validIvs_subsetSumIvs xs hnd'
    have hstep := validIvs_stepIvs hnot ih
    simpa [subsetSumIvs, 𝔃                 ] using hstep

private def nodupBool : List ℕ → Bool
  | [] => true
  | x :: xs => !(xs.contains x) && nodupBool xs

private lemma nodup_of_nodupBool : ∀ {l : List ℕ}, nodupBool l = true → l.Nodup
  | [], _ => 𝓖             
  | x :: xs, h => by
    simp only [nodupBool, 𝒬               , 𝓫                ] at h
    refine 𝓒.mpr               ⟨?_, nodup_of_nodupBool h.2⟩
    intro hmem
    have : xs.contains x = true := 𝓈.mpr                     hmem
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
  (fs.foldr (fun pe acc => acc.flatMap (fun d => (𝔇          (pe.2 + 1)).map (fun i => d * pe.1 ^ i))) [1]).foldr insD []

private def containedB (ivs' ivs : List (ℕ × ℕ)) : Bool :=
  ivs'.all (fun iv => ivs.any (fun iv0 => decide (iv0.1 ≤ iv.1) && decide (iv.2 ≤ iv0.2)))

private lemma validIvs_contained {S : Finset ℕ} {ivs ivs' : List (ℕ × ℕ)} (hv : ValidIvs S ivs)
    (hc : containedB ivs' ivs = true) : ValidIvs S ivs' := by
  intro iv hiv t h1 h2
  obtain ⟨iv0, hiv0, h0⟩ := 𝔖.mp                (𝒪.mp                hc iv hiv)
  simp only [𝒬               , decide_eq_true_eq] at h0
  exact hv iv0 hiv0 t (by omega) (by omega)

private lemma sum_div_split {n : ℕ} (hn : 0 < n) :
    ∑ d ∈ n.divisors, d = (∑ d ∈ n.properDivisors, d) + n := by
  rw [← 𝓑                              hn.ne', 𝓍                 𝓐                             ]
  omega

private lemma combine {A q B : ℕ} (hA : 0 < A) (hq : q.Prime) (hqA : ¬ q ∣ A) (hAB : A ∣ B)
    (hB : 0 < B) {U V : Finset ℕ} (hU : U ⊆ A.divisors) (hV : V ⊆ B.properDivisors) :
    ∃ T ⊆ (q * B).properDivisors, ∑ d ∈ T, d = ∑ d ∈ U, d + q * ∑ d ∈ V, d := by
  refine ⟨U ∪ V.image (fun v => q * v), ?_, ?_⟩
  · intro x hx
    rcases 𝓿.mp                hx with hx | hx
    · have hxA := 𝓯.mp                (hU hx)
      have h1 := 𝓆             hA hxA.1
      have h2 := 𝓆             hB hAB
      have h3 := hq.two_le
      rw [𝒲                     ]
      refine ⟨dvd_trans hxA.1 (dvd_trans hAB (dvd_mul_left B q)), ?_⟩
      nlinarith
    · obtain ⟨v, hv, rfl⟩ := 𝓨.mp                hx
      have hv' := 𝒲.mp                      (hV hv)
      rw [𝒲                     ]
      exact ⟨𝓥                    q hv'.1, 𝒽                          hv'.2 hq.pos⟩
  · have hdisj : Disjoint U (V.image (fun v => q * v)) := by
      rw [𝔂                   ]
      intro x hxU hxV
      obtain ⟨v, _, rfl⟩ := 𝓨.mp                hxV
      exact hqA (dvd_trans (dvd_mul_right q v) (𝓯.mp                (hU hxU)).1)
    rw [𝓹                hdisj, 𝓻               
      (fun a _ b _ h => Nat.eq_of_mul_eq_mul_left hq.pos h), 𝓾             ]

private lemma sig_mul_pow {A q : ℕ} (hq : q.Prime) (hqA : ¬ q ∣ A) (j : ℕ) :
    ∑ d ∈ (A * q ^ j).divisors, d = (∑ d ∈ A.divisors, d) * sigmaPE q j := by
  rw [sum_divisors_mul_coprime
    (Nat.Coprime.pow_right _ ((Nat.Prime.coprime_iff_not_dvd hq).2 hqA).symm),
    sum_divisors_prime_pow_eq_sigmaPE hq]


private lemma sigmaPE_one (q : ℕ) : sigmaPE q 1 = q + 1 := by
  simp only [sigmaPE]; ring

/- ### Subset sums grow along a coprime prime power (threshold 37) -/

private def PP (A : ℕ) : Prop :=
  ∀ t, 37 ≤ t → t + 37 + A ≤ ∑ d ∈ A.divisors, d → ∃ U ⊆ A.properDivisors, ∑ d ∈ U, d = t

private def holes : List ℕ := [2, 5, 6, 9, 12, 15, 19, 26, 36]

private def bad (b : ℕ) : Bool := holes.contains b

private def holesOK (g : ℕ) : Bool := holes.all (fun h => h % g != 0)

private def rep : ℕ → List ℕ
  | 1 => [1]
  | 3 => [3]
  | 4 => [1, 3]
  | 7 => [7]
  | 8 => [1, 7]
  | 10 => [3, 7]
  | 11 => [1, 3, 7]
  | 13 => [13]
  | 14 => [1, 13]
  | 16 => [3, 13]
  | 17 => [17]
  | 18 => [1, 17]
  | 20 => [3, 17]
  | 21 => [21]
  | 22 => [1, 21]
  | 23 => [3, 7, 13]
  | 24 => [3, 21]
  | 25 => [1, 3, 21]
  | 27 => [3, 7, 17]
  | 28 => [7, 21]
  | 29 => [1, 7, 21]
  | 30 => [13, 17]
  | 31 => [1, 13, 17]
  | 32 => [1, 3, 7, 21]
  | 33 => [3, 13, 17]
  | 34 => [13, 21]
  | 35 => [1, 13, 21]
  | _ => []

private def shf : ℕ → ℕ
  | 2 => 1
  | 5 => 1
  | 6 => 2
  | 9 => 1
  | 12 => 1
  | 15 => 1
  | 19 => 1
  | 26 => 1
  | 36 => 1
  | _ => 0

private lemma rep_ok : ∀ b, b < 37 → bad b = false →
    (rep b).sum = b ∧ (rep b).Nodup ∧ ∀ x ∈ rep b, 4641 % x = 0 ∧ x < 4641 := by decide

private lemma shift_ok : ∀ b, b < 37 → bad b = true →
    bad (b - shf b) = false ∧ shf b ≤ b ∧ shf b ≤ 2 := by decide

private lemma holes_bad {g G : ℕ} (hh : holesOK g = true) (hd : g ∣ G) : bad G = false := by
  cases hb : bad G
  · rfl
  · exfalso
    have hm : G ∈ holes := 𝓈.mp                     hb
    have h2 := 𝒪.mp                hh G hm
    rw [Nat.mod_eq_zero_of_dvd hd] at h2
    exact absurd h2 (by decide)

private lemma small_rep {B b : ℕ} (hP0 : 4641 ∣ B) (hB : 4641 ≤ B) (hb : b < 37) (hbad : bad b = false) :
    ∃ V ⊆ B.properDivisors, ∑ d ∈ V, d = b := by
  obtain ⟨hs, hnd, hx⟩ := rep_ok b hb hbad
  refine ⟨(rep b).toFinset, ?_, ?_⟩
  · intro x hxm
    have hx' := hx x (𝓏.mp                 hxm)
    rw [𝒲                     ]
    exact ⟨dvd_trans (𝓁                      hx'.1) hP0, by omega⟩
  · rw [𝔄                 _ hnd]
    simpa using hs

private lemma half_core {A q B : ℕ} (hA : 4641 ≤ A) (hP0 : 4641 ∣ A) (hq : q.Prime) (hqA : ¬ q ∣ A)
    (hAB : A ∣ B) (hAleB : A ≤ B) (hPA : PP A) (hPB : PP B)
    (h1 : 3 * q + 73 + A ≤ ∑ d ∈ A.divisors, d)
    (h2 : (∑ d ∈ A.divisors, d) + 74 * q + q * A ≤ q * ∑ d ∈ A.divisors, d)
    (hmono : (∑ d ∈ A.divisors, d) + B ≤ (∑ d ∈ B.divisors, d) + A)
    (t : ℕ) (ht : 37 ≤ t)
    (ht2 : 2 * t + q * B ≤ (∑ d ∈ A.divisors, d) + q * ∑ d ∈ B.divisors, d) :
    ∃ U ⊆ (q * B).properDivisors, ∑ d ∈ U, d = t := by
  have hq2 := hq.two_le
  have hdm := Nat.div_add_mod (t - 37) q
  have hml := 𝓵          (t - 37) hq.pos
  obtain ⟨a, b, hab, ha3, haq, hbb, hbt⟩ : ∃ a b, t = a + q * b ∧ 37 ≤ a ∧ a ≤ 3 * q + 36 ∧
      (b < 37 → bad b = false) ∧ q * b + 37 ≤ t := by
    by_cases hbad : (t - 37) / q < 37 ∧ bad ((t - 37) / q) = true
    · obtain ⟨hb1, hb2, hb3⟩ := shift_ok _ hbad.1 hbad.2
      have hqs : q * shf ((t - 37) / q) ≤ q * 2 := 𝒥                   q hb3
      have hqb : q * shf ((t - 37) / q) ≤ q * ((t - 37) / q) := 𝒥                   q hb2
      have hsub : q * ((t - 37) / q - shf ((t - 37) / q)) =
          q * ((t - 37) / q) - q * shf ((t - 37) / q) := Nat.mul_sub _ _ _
      exact ⟨37 + (t - 37) % q + q * shf ((t - 37) / q), (t - 37) / q - shf ((t - 37) / q),
        by omega, by omega, by omega, fun _ => hb1, by omega⟩
    · refine ⟨37 + (t - 37) % q, (t - 37) / q, by omega, by omega, by omega, ?_, by omega⟩
      intro hlt
      cases hbq : bad ((t - 37) / q)
      · rfl
      · exact absurd ⟨hlt, hbq⟩ hbad
  obtain ⟨U, hU, hUs⟩ := hPA a ha3 (by omega)
  have hV : ∃ V ⊆ B.properDivisors, ∑ d ∈ V, d = b := by
    rcases 𝓠            b 37 with hb | hb
    · exact small_rep (dvd_trans hP0 hAB) (by omega) hb (hbb hb)
    · refine hPB b hb ?_
      by_contra hc
      have e1 : q * (∑ d ∈ B.divisors, d) < q * (b + 37 + B) :=
        𝒽                          (by omega) hq.pos
      have e2 : q * ((∑ d ∈ A.divisors, d) + B) ≤ q * ((∑ d ∈ B.divisors, d) + A) :=
        𝒥                   q hmono
      simp only [𝓊          ] at e1 e2
      omega
  obtain ⟨V, hVs, hVsum⟩ := hV
  obtain ⟨W, hW, hWs⟩ := combine (by omega) hq hqA hAB (by omega)
    (hU.trans Nat.properDivisors_subset_divisors) hVs
  exact ⟨W, hW, by rw [hWs, hUs, hVsum, hab]⟩

private lemma step {A q : ℕ} (hA : 4641 ≤ A) (hP0 : 4641 ∣ A) (hq : q.Prime) (hqA : ¬ q ∣ A) (hP : PP A)
    (h1 : 3 * q + 73 + A ≤ ∑ d ∈ A.divisors, d)
    (h2 : (∑ d ∈ A.divisors, d) + 74 * q + q * A ≤ q * ∑ d ∈ A.divisors, d) :
    ∀ j, PP (A * q ^ j) := by
  intro j
  induction j with
  | zero => simpa using hP
  | succ j ih =>
    have hq2 := hq.two_le
    have hX : 1 ≤ q ^ j := 𝓗              _ _ hq.pos
    have hXY := sigmaPE_ge_pow q j
    have hBpos : 0 < A * q ^ j := 𝒱           (by omega) (by omega)
    have hAleB : A ≤ A * q ^ j := 𝒹                       A hX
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
        𝒥                   _ hXY
      have k2 : ((∑ d ∈ A.divisors, d) - A) * 1 ≤ ((∑ d ∈ A.divisors, d) - A) * q ^ j :=
        𝒥                   _ hX
      rw [𝓳          , 𝓳          , mul_one] at k2
      have k3 : A * q ^ j ≤ (∑ d ∈ A.divisors, d) * q ^ j := 𝒞                    _ hAσ
      omega
    have hsN := sum_div_split (show 0 < A * q ^ (j + 1) by rw [hN]; exact 𝒱           hq.pos hBpos)
    intro t ht3 htle
    rw [hσN] at htle hsN
    rw [hN] at htle hsN ⊢
    by_cases hh : 2 * t + q * (A * q ^ j) ≤
        (∑ d ∈ A.divisors, d) + q * ∑ d ∈ (A * q ^ j).divisors, d
    · exact half_core hA hP0 hq hqA (dvd_mul_right A _) hAleB hP ih h1 h2 hmono t ht3 hh
    · obtain ⟨U, hU, hUs⟩ := half_core hA hP0 hq hqA (dvd_mul_right A _) hAleB hP ih h1 h2 hmono
        ((∑ d ∈ A.divisors, d) + q * (∑ d ∈ (A * q ^ j).divisors, d) - q * (A * q ^ j) - t)
        (by omega) (by omega)
      refine ⟨(q * (A * q ^ j)).properDivisors \ U, 𝓢                  , ?_⟩
      have := 𝓧                (f := fun d : ℕ => d) hU
      omega

/- ### Growing the base: the condition h2 comes from the ratio sigma(A)/A >= 1737/1000 -/

private lemma grow' {A q : ℕ} (hA : 4641 ≤ A) (hP0 : 4641 ∣ A) (hP : PP A)
    (hr : 1737 * A ≤ 1000 * ∑ d ∈ A.divisors, d)
    (hq : q.Prime) (hqA : ¬ q ∣ A) (hlo : 21 ≤ q)
    (h1 : 3 * q + 73 + A ≤ ∑ d ∈ A.divisors, d) (e : ℕ) :
    PP (A * q ^ e) ∧ 1737 * (A * q ^ e) ≤ 1000 * ∑ d ∈ (A * q ^ e).divisors, d := by
  have h2 : (∑ d ∈ A.divisors, d) + 74 * q + q * A ≤ q * ∑ d ∈ A.divisors, d := by
    have k1 : q * (1737 * A) ≤ q * (1000 * ∑ d ∈ A.divisors, d) := 𝒥                   q hr
    have k2 : 21 * (∑ d ∈ A.divisors, d) ≤ q * ∑ d ∈ A.divisors, d := 𝒞                    _ hlo
    have k3 : q * 4641 ≤ q * A := 𝒥                   q hA
    have e1 : q * (1737 * A) = 1737 * (q * A) := by ring
    have e2 : q * (1000 * ∑ d ∈ A.divisors, d) = 1000 * (q * ∑ d ∈ A.divisors, d) := by ring
    rw [e1, e2] at k1
    omega
  refine ⟨step hA hP0 hq hqA hP h1 h2 e, ?_⟩
  rw [sig_mul_pow hq hqA e]
  calc 1737 * (A * q ^ e) = (1737 * A) * q ^ e := by ring
    _ ≤ (1000 * ∑ d ∈ A.divisors, d) * q ^ e := 𝒞                    _ hr
    _ ≤ (1000 * ∑ d ∈ A.divisors, d) * sigmaPE q e := 𝒥                   _ (sigmaPE_ge_pow q e)
    _ = 1000 * ((∑ d ∈ A.divisors, d) * sigmaPE q e) := by ring

private lemma grow {A q : ℕ} (hA : 4641 ≤ A) (hP0 : 4641 ∣ A) (hP : PP A)
    (hr : 1737 * A ≤ 1000 * ∑ d ∈ A.divisors, d)
    (hq : q.Prime) (hqA : ¬ q ∣ A) (hlo : 21 ≤ q) (hs : 5 * q + 100 ≤ A) (e : ℕ) :
    PP (A * q ^ e) ∧ 1737 * (A * q ^ e) ≤ 1000 * ∑ d ∈ (A * q ^ e).divisors, d :=
  grow' hA hP0 hP hr hq hqA hlo (by omega) e

private lemma size_ok {A q k M : ℕ} (QB : ℕ) (h : A * q ^ k < 10 ^ 21) (hM : M ≤ A)
    (hc : 5 * QB + 100 ≤ M + 5) (hbig : 10 ^ 21 ≤ M * QB ^ k) : 5 * q + 100 ≤ A := by
  by_contra hc'
  have hq : QB ≤ q := by omega
  have := 𝒩              hM (𝒿                   hq k)
  omega

private lemma carry {A q g e : ℕ} (hq : q.Prime) (hqA : ¬ q ∣ A) (h1 : g ∣ ∑ d ∈ A.divisors, d)
    (h2 : g ∣ 2 * A) : g ∣ ∑ d ∈ (A * q ^ e).divisors, d ∧ g ∣ 2 * (A * q ^ e) :=
  ⟨by rw [sig_mul_pow hq hqA e]; exact Dvd.dvd.mul_right h1 _,
   by rw [← mul_assoc]; exact Dvd.dvd.mul_right h2 _⟩

/- ### The last prime: g divides sigma(n) - 2n and 2b - sigma(b) for b = n/r -/

private lemma finish {A r e g : ℕ} (hA : 4641 ≤ A) (hP0 : 4641 ∣ A) (hP : PP A)
    (hr0 : 1737 * A ≤ 1000 * ∑ d ∈ A.divisors, d)
    (hr : r.Prime) (hrA : ¬ r ∣ A) (hlo : 29 ≤ r) (he : 0 < e)
    (hg1 : g ∣ ∑ d ∈ A.divisors, d) (hg2 : g ∣ 2 * A) (hgm : 14 ≤ g) (hho : holesOK g = true)
    (hab : (A * r ^ e).Abundant)
    (hdef : ∀ d ∈ (A * r ^ e).properDivisors, d.Deficient) :
    (A * r ^ e).Pseudoperfect := by
  obtain ⟨k, rfl⟩ : ∃ k, e = k + 1 := ⟨e - 1, by omega⟩
  have hr2 := hr.two_le
  have hX : 1 ≤ r ^ k := 𝓗              _ _ hr.pos
  have hApos : 0 < A := by omega
  have hBpos : 0 < A * r ^ k := 𝒱           hApos (by omega)
  have hN : A * r ^ (k + 1) = r * (A * r ^ k) := by rw [pow_succ]; ring
  have hNpos : 0 < A * r ^ (k + 1) := by rw [hN]; exact 𝒱           hr.pos hBpos
  have hBmem : A * r ^ k ∈ (A * r ^ (k + 1)).properDivisors := by
    rw [𝒲                     , hN]
    refine ⟨dvd_mul_left _ _, ?_⟩
    have := 𝒞                    (A * r ^ k) hr2
    omega
  have hBdef := hdef _ hBmem
  unfold 𝓌             at hBdef
  unfold 𝓅            at hab
  have hsB := sum_div_split hBpos
  have hsN := sum_div_split hNpos
  have hσB := sig_mul_pow hr hrA k
  have hσN : ∑ d ∈ (A * r ^ (k + 1)).divisors, d =
      (∑ d ∈ A.divisors, d) + r * ∑ d ∈ (A * r ^ k).divisors, d := by
    rw [sig_mul_pow hr hrA (k + 1), sigmaPE_succ_eq, hσB]; ring
  have gB := carry (e := k) hr hrA hg1 hg2
  have gN := carry (e := k + 1) hr hrA hg1 hg2
  have gD : g ∣ 2 * (A * r ^ k) - ∑ d ∈ (A * r ^ k).divisors, d := 𝓴           gB.2 gB.1
  have hDg : g ≤ 2 * (A * r ^ k) - ∑ d ∈ (A * r ^ k).divisors, d := 𝓆             (by omega) gD
  have gG : g ∣ (∑ d ∈ (A * r ^ (k + 1)).divisors, d) - 2 * (A * r ^ (k + 1)) := 𝓴           gN.1 gN.2
  have hGg : g ≤ (∑ d ∈ (A * r ^ (k + 1)).divisors, d) - 2 * (A * r ^ (k + 1)) :=
    𝓆             (by omega) gG
  have k1 : r * g ≤ r * (2 * (A * r ^ k) - ∑ d ∈ (A * r ^ k).divisors, d) := 𝒥                   r hDg
  have k2 : r * (2 * (A * r ^ k) - ∑ d ∈ (A * r ^ k).divisors, d) + r * ∑ d ∈ (A * r ^ k).divisors, d =
      r * (2 * (A * r ^ k)) := by
    rw [← 𝓊          ]; congr 1; omega
  have k3 : r * 14 ≤ r * g := 𝒥                   r hgm
  have k4 : r * (2 * (A * r ^ k)) = 2 * (r * (A * r ^ k)) := by ring
  have h1 : 3 * r + 73 + A ≤ ∑ d ∈ A.divisors, d := by omega
  obtain ⟨hPN, -⟩ := grow' hA hP0 hP hr0 hr hrA (by omega) h1 (k + 1)
  have hP0N : 4641 ∣ A * r ^ (k + 1) := Dvd.dvd.mul_right hP0 _
  have hP0le : 4641 ≤ A * r ^ (k + 1) := by rw [hN]; nlinarith
  have K1 : 2 * (A * r ^ (k + 1)) < ∑ d ∈ (A * r ^ (k + 1)).divisors, d := by omega
  by_cases hbig : 37 ≤ (∑ d ∈ (A * r ^ (k + 1)).divisors, d) - 2 * (A * r ^ (k + 1))
  · obtain ⟨U, hU, hUs⟩ := hPN _ hbig (by omega)
    exact pseudoperfect_of_complement hNpos K1 hU hUs
  · obtain ⟨U, hU, hUs⟩ := small_rep hP0N hP0le (by omega) (holes_bad hho gG)
    exact pseudoperfect_of_complement hNpos K1 hU hUs

/- ### Base boxes: subset sums of the proper divisors by intervals -/

private def descB : List ℕ → Bool
  | x :: y :: ys => Nat.blt y x && descB (y :: ys)
  | _ => true

private lemma descB_lt : ∀ {x : ℕ} {l : List ℕ}, descB (x :: l) = true → ∀ z ∈ l, z < x
  | _, [], _, z, hz => by simp at hz
  | x, y :: ys, h, z, hz => by
    simp only [descB, 𝒬               , Nat.blt_eq] at h
    rcases 𝓋.mp             hz with rfl | hz
    · exact h.1
    · exact lt_trans (descB_lt h.2 z hz) h.1

private lemma nodup_of_descB : ∀ {l : List ℕ}, descB l = true → l.Nodup
  | [], _ => 𝓖             
  | x :: l, h => by
    refine 𝓒.mpr               ⟨fun hx => lt_irrefl x (descB_lt h x hx), ?_⟩
    cases l with
    | nil => exact 𝓖             
    | cons y ys =>
      simp only [descB, 𝒬               ] at h
      exact nodup_of_descB h.2

private def mergeD : List ℕ → List ℕ → List ℕ
  | [], ys => ys
  | x :: xs, ys => ys.takeWhile (fun y => Nat.blt x y) ++ x :: mergeD xs (ys.dropWhile (fun y => Nat.blt x y))

private def ppowD (p : ℕ) (L : List ℕ) : ℕ → List ℕ
  | 0 => L
  | a + 1 => mergeD (L.map (fun d => d * p ^ (a + 1))) (ppowD p L a)

private def divsS (fs : List (ℕ × ℕ)) : List ℕ := fs.foldr (fun pe acc => ppowD pe.1 acc pe.2) [1]

private def baseOK (P S : ℕ) (fs : List (ℕ × ℕ)) : Bool :=
  descB (divsS fs) &&
  ((divsS fs).filter (fun d => decide (d < P))).all (fun d => decide (P % d = 0)) &&
  (decide (S < P + 74) ||
    containedB [(37, S - P - 37)] (subsetSumIvs ((divsS fs).filter (fun d => decide (d < P))))) &&
  decide (1737 * P ≤ 1000 * S)

private lemma pp_of_baseOK {P S : ℕ} {fs : List (ℕ × ℕ)} (hS : ∑ d ∈ P.divisors, d = S)
    (hok : baseOK P S fs = true) : PP P ∧ 1737 * P ≤ 1000 * ∑ d ∈ P.divisors, d := by
  unfold baseOK at hok
  simp only [𝒬               , 𝒷              ] at hok
  obtain ⟨⟨⟨hnd, hdv⟩, hc⟩, hr⟩ := hok
  refine ⟨?_, by rw [hS]; exact of_decide_eq_true hr⟩
  have hv : ValidIvs P.properDivisors
      (subsetSumIvs ((divsS fs).filter (fun d => decide (d < P)))) := by
    refine validIvs_sub ?_ (validIvs_subsetSumIvs _ ((nodup_of_descB hnd).filter _))
    intro d hd
    rw [𝓏                ] at hd
    have h4 := of_decide_eq_true (𝒪.mp                hdv d hd)
    have h5 := of_decide_eq_true (𝒯.mp               hd).2
    exact 𝒲.mpr                      ⟨𝓁                      h4, h5⟩
  intro t ht htle
  rw [hS] at htle
  rcases hc with hc | hc
  · have := of_decide_eq_true hc
    omega
  · exact validIvs_contained hv hc _ (𝔎                       _) t ht (by simp only; omega)

private lemma nd_contra {N d : ℕ} (hdef : ∀ x ∈ N.properDivisors, x.Deficient) (hd : d ∣ N)
    (hlt : d < N) (h : 2 * d ≤ ∑ x ∈ d.divisors, x) : False := by
  have hdp : 0 < d := Nat.pos_of_dvd_of_pos hd (by omega)
  have h1 := hdef d (𝒲.mpr                      ⟨hd, hlt⟩)
  unfold 𝓌             at h1
  have := sum_div_split hdp
  omega

private def smallDiv (q : ℕ) : Bool := [3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53].any (fun d => decide (2 ≤ d) && decide (d < q) && q % d == 0)

private lemma smallDiv_false {q : ℕ} (hq : q.Prime) : smallDiv q = false := by
  unfold smallDiv
  rw [𝓪                ]
  intro d _ hc
  simp only [𝒬               , decide_eq_true_eq, beq_iff_eq] at hc
  obtain ⟨⟨hd2, hdq'⟩, hm⟩ := hc
  have hdq : d ∣ q := 𝓁                      hm
  rcases hq.eq_one_or_self_of_dvd d hdq with h1 | h1 <;> omega

private lemma ndvd_mul2 {q a b : ℕ} (hq : q.Prime) (h1 : ¬ q ∣ a) (h2 : ¬ q ∣ b) : ¬ q ∣ a * b :=
  fun h => ((Nat.Prime.dvd_mul hq).1 h).elim h1 h2

private lemma ndvd_pow {q p e : ℕ} (hq : q.Prime) (hp : p.Prime) (hne : q ≠ p) : ¬ q ∣ p ^ e :=
  fun h => hne ((Nat.prime_dvd_prime_iff_eq hq hp).mp (hq.dvd_of_dvd_pow h))

/- ### s199: small-gcd cases by a tree over the middle primes and a direct check on the last prime -/

private def sv (q : ℕ) : Bool :=
  [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47].any (fun d => decide (d < q) && q % d == 0)

private lemma sv_false {q : ℕ} (hq : q.Prime) : sv q = false := by
  unfold sv
  rw [𝓪                ]
  intro d hd hc
  have h2 : 2 ≤ d := by simp only [𝓋            , 𝔊               , or_false] at hd; omega
  simp only [𝒬               , decide_eq_true_eq, beq_iff_eq] at hc
  obtain ⟨hdq', hm⟩ := hc
  have hdq : d ∣ q := 𝓁                      hm
  rcases hq.eq_one_or_self_of_dvd d hdq with h1 | h1 <;> omega

private def gtest (num den : ℕ) : Bool :=
  decide (2 * den ≤ num) || (decide (14 ≤ Nat.gcd num (2 * den)) && holesOK (Nat.gcd num (2 * den)))

private def floop (S A r cap : ℕ) : ℕ → ℕ → ℕ → Bool
  | 0, _, _ => false
  | n + 1, pw, s => decide (cap < pw) || (!bad (S * s - 2 * (A * pw)) && floop S A r cap n (pw * r) (1 + r * s))

private def leafD (lo cap S A d : ℕ) : Bool :=
  decide (2 * A ≤ S) || decide (cap < lo) || decide ((2 * A - 1) / d < lo) ||
  (decide (3 * min cap ((2 * A - 1) / d) + 73 + A ≤ S) &&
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
    simp only [segQ, 𝒬               ] at hs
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
      PP A ∧ 1737 * A ≤ 1000 * ∑ d ∈ A.divisors, d
  | k + 1, lo, A, N => ∃ q e, q.Prime ∧ lo ≤ q ∧ ¬ q ∣ A ∧ 0 < e ∧ tailC k (q + 2) (A * q ^ e) N

private lemma tail_low : ∀ (k lo A N : ℕ), tailC k lo A N → ∃ M, N = A * M ∧ lo ^ (k + 1) ≤ M
  | 0, lo, A, N, h => by
    obtain ⟨r, f, rfl, -, hlo, -, hf, -⟩ := h
    refine ⟨r ^ f, rfl, ?_⟩
    calc lo ^ (0 + 1) = lo := by ring
      _ ≤ r := hlo
      _ ≤ r ^ f := 𝒵               hf.ne' r
  | k + 1, lo, A, N, h => by
    obtain ⟨q, e, -, hlo, -, he, ht⟩ := h
    obtain ⟨M, rfl, hM⟩ := tail_low k (q + 2) (A * q ^ e) N ht
    refine ⟨q ^ e * M, by ring, ?_⟩
    have k1 : lo ^ (k + 1) ≤ (q + 2) ^ (k + 1) := 𝒿                   (by omega) _
    have k2 : lo ≤ q ^ e := hlo.trans (𝒵               he.ne' q)
    calc lo ^ (k + 1 + 1) = lo * lo ^ (k + 1) := by ring
      _ ≤ q ^ e * M := 𝒩              k2 (k1.trans hM)

private lemma gcd_tail : ∀ (k lo A N g : ℕ), tailC k lo A N → 4641 ≤ A → 4641 ∣ A → 29 ≤ lo + 2 * k →
    g ∣ ∑ d ∈ A.divisors, d → g ∣ 2 * A → 14 ≤ g → holesOK g = true →
    N.Abundant → (∀ d ∈ N.properDivisors, d.Deficient) → N.Pseudoperfect
  | 0, lo, A, N, g, h, hA, hP0, hlo, hg1, hg2, hgm, hho, hab, hdef => by
    obtain ⟨r, f, rfl, hr, hrlo, hrA, hf, hPP, hr0⟩ := h
    exact finish hA hP0 hPP hr0 hr hrA (by omega) hf hg1 hg2 hgm hho hab hdef
  | k + 1, lo, A, N, g, h, hA, hP0, hlo, hg1, hg2, hgm, hho, hab, hdef => by
    obtain ⟨q, e, hq, hqlo, hqA, he, ht⟩ := h
    have c := carry (e := e) hq hqA hg1 hg2
    have hX : 1 ≤ q ^ e := 𝓗              _ _ hq.pos
    exact gcd_tail k (q + 2) (A * q ^ e) N g ht (le_trans hA (𝒹                       A hX))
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
  have k1 : s * (2 * (A * (s + 1) ^ f)) < s * (S * sigmaPE (s + 1) f) := 𝒽                          K1 hs
  have k2 : s * (S * sigmaPE (s + 1) f) ≤ S * ((s + 1) * (s + 1) ^ f) := by
    rw [show s * (S * sigmaPE (s + 1) f) = S * (s * sigmaPE (s + 1) f) by ring]
    exact 𝒥                   S (by omega)
  have k3 : (2 * A * s) * (s + 1) ^ f < (S * (s + 1)) * (s + 1) ^ f := by
    calc (2 * A * s) * (s + 1) ^ f = s * (2 * (A * (s + 1) ^ f)) := by ring
      _ < s * (S * sigmaPE (s + 1) f) := k1
      _ ≤ S * ((s + 1) * (s + 1) ^ f) := k2
      _ = (S * (s + 1)) * (s + 1) ^ f := by ring
  have hkey := 𝓘                          k3
  have e1 : (s + 1) * (2 * A - S) + (s + 1) * S = 2 * A * s + 2 * A := by
    rw [← 𝓊          , Nat.sub_add_cancel hS.le]; ring
  have e2 : S * (s + 1) = (s + 1) * S := by ring
  omega

private lemma floop_ok {S A r cap : ℕ} (hr : 1 ≤ r) : ∀ (n f F : ℕ),
    floop S A r cap n (r ^ f) (sigmaPE r f) = true → f ≤ F → r ^ F ≤ cap →
    bad (S * sigmaPE r F - 2 * (A * r ^ F)) = false
  | 0, f, F, h, _, _ => by simp [floop] at h
  | n + 1, f, F, h, hfF, hF => by
    simp only [floop, 𝒷              , 𝒬               , decide_eq_true_eq, 𝓫                ] at h
    rcases h with h | ⟨h1, h2⟩
    · exfalso
      have := 𝓃                    hr hfF
      omega
    · rcases 𝓎                  hfF with rfl | hlt
      · exact h1
      · rw [← pow_succ, ← sigmaPE_succ_eq] at h2
        exact floop_ok hr n (f + 1) F h2 hlt hF

private lemma leaf_bad {lo cap S A r f : ℕ} (hr2 : 2 ≤ r) (hlo : lo ≤ r) (hf : 0 < f) (hcap : r ^ f ≤ cap)
    (hS : S < 2 * A) (K1 : 2 * (A * r ^ f) < S * sigmaPE r f) (K2 : 2 ≤ f → S * (r + 1) < 2 * (A * r))
    (hok : leafOK lo cap S A = true) :
    3 * r + 73 + A ≤ S ∧ bad (S * sigmaPE r f - 2 * (A * r ^ f)) = false := by
  have hkey := abund_key hr2 hS K1
  have hrf : r ≤ r ^ f := 𝒵               hf.ne' r
  unfold leafOK at hok
  generalize hdd : 2 * A - S = d at hok hkey
  have hd0 : 0 < d := by omega
  have hrd : r ≤ (2 * A - 1) / d := (𝓣                     hd0).mpr (by omega)
  unfold leafD at hok
  simp only [𝒷              , 𝒬               , decide_eq_true_eq, beq_iff_eq] at hok
  rcases hok with ((ha | hb) | hc) | ⟨⟨hD, hE⟩, hF⟩
  · omega
  · omega
  · omega
  have hmin : r ≤ min cap ((2 * A - 1) / d) := le_min (by omega) hrd
  have hJ := 𝒥                   3 hmin
  refine ⟨by omega, ?_⟩
  have e3 : 2 * (A * r) = r * d + r * S := by
    rw [← 𝓊          , show d + S = 2 * A by omega]; ring
  have e4 : S * (r + 1) = r * S + S := by ring
  have hrd0 : 0 < r * d := 𝒱           (by omega) hd0
  rcases 𝓠            f 2 with hf1 | hf2
  · obtain rfl : f = 1 := by omega
    rw [pow_one, sigmaPE_one] at K1 ⊢
    rw [pow_one] at hcap
    generalize hg : S * (r + 1) - 2 * (A * r) = gap
    have hgS : gap + r * d = S := by omega
    cases hb : bad gap
    · rfl
    · exfalso
      have hm : gap ∈ holes := 𝓈.mp                     hb
      have h2 := 𝒪.mp                hE gap hm
      rw [show S - gap = r * d by omega, Nat.mul_mod_left, Nat.mul_div_cancel r hd0] at h2
      simp only [𝒷              , decide_eq_true_eq, bne_iff_ne, ne_eq, not_true_eq_false, or_false] at h2
      rcases h2 with (h | h) | h <;> omega
  · have k2 := K2 hf2
    have hSr : S < r * d := by omega
    have hm := Nat.mod_add_div S d
    have hml := 𝓵          S hd0
    have hlt1 : S / d < r := (Nat.div_lt_iff_lt_mul hd0).2 hSr
    have hreq : S / d + 1 = r := by
      by_contra hne
      have c1 : S / d + 2 ≤ r := by omega
      have c2 := 𝒞                    d c1
      have c3 : (S / d + 2) * d = d * (S / d) + 2 * d := by ring
      omega
    rcases hF with (hF | hF) | hF
    · have c1 : d * (S / d) < d * r := by rw [𝓜            d r]; omega
      have c2 : d * r < d * (S / d + 1) := by rw [𝓜            d r, 𝓊          , Nat.mul_one]; omega
      have := 𝓚                         c1
      have := 𝓚                         c2
      omega
    · omega
    · rw [hreq] at hF
      have hs2 : 1 + r * (r + 1) = sigmaPE r 2 := by rw [sigmaPE_succ_eq, sigmaPE_one]
      rw [hs2] at hF
      exact floop_ok (by omega) 100 2 f hF hf2 hcap

private lemma leaf_sound {lo cap A r f : ℕ} (hA : 4641 ≤ A) (hP0 : 4641 ∣ A) (hP : PP A)
    (hr0 : 1737 * A ≤ 1000 * ∑ d ∈ A.divisors, d) (hr : r.Prime) (hrA : ¬ r ∣ A)
    (hQ : 21 ≤ lo) (hlo : lo ≤ r) (hf : 0 < f) (hcap : r ^ f ≤ cap)
    (hok : leafOK lo cap (∑ d ∈ A.divisors, d) A = true)
    (hab : (A * r ^ f).Abundant) (hdef : ∀ d ∈ (A * r ^ f).properDivisors, d.Deficient) :
    (A * r ^ f).Pseudoperfect := by
  have hr2 := hr.two_le
  have hApos : 0 < A := by omega
  have hrf : r ≤ r ^ f := 𝒵               hf.ne' r
  have hNpos : 0 < A * r ^ f := 𝒱           hApos (by omega)
  have hAmem : A ∈ (A * r ^ f).properDivisors := by
    rw [𝒲                     ]
    refine ⟨dvd_mul_right _ _, ?_⟩
    have := 𝒥                   A (show 2 ≤ r ^ f by omega)
    omega
  have hAdef := hdef _ hAmem
  unfold 𝓌             at hAdef
  have hsA := sum_div_split hApos
  have hσN := sig_mul_pow hr hrA f
  unfold 𝓅            at hab
  have hsN := sum_div_split hNpos
  have K1 : 2 * (A * r ^ f) < ∑ d ∈ (A * r ^ f).divisors, d := by omega
  have K2 : 2 ≤ f → (∑ d ∈ A.divisors, d) * (r + 1) < 2 * (A * r) := by
    intro hf2
    have hBpos : 0 < A * r := 𝒱           hApos (by omega)
    have hBmem : A * r ∈ (A * r ^ f).properDivisors := by
      rw [𝒲                     ]
      have k1 : r ^ 2 ≤ r ^ f := 𝓃                    (by omega) hf2
      have k2 : r * 2 ≤ r ^ 2 := by rw [pow_two]; exact 𝒥                   r hr2
      refine ⟨𝓥                    A (dvd_pow_self r (by omega)), ?_⟩
      have := 𝒥                   A (show r * 2 ≤ r ^ f by omega)
      rw [show A * (r * 2) = A * r * 2 by ring] at this
      omega
    have hBdef := hdef _ hBmem
    unfold 𝓌             at hBdef
    have hsB := sum_div_split hBpos
    have hσB := sig_mul_pow hr hrA 1
    rw [pow_one, sigmaPE_one] at hσB
    omega
  rw [hσN] at K1
  obtain ⟨h1, hbad⟩ := leaf_bad hr2 hlo hf hcap (by omega) K1 K2 hok
  obtain ⟨hPN, -⟩ := grow' hA hP0 hP hr0 hr hrA (by omega) h1 f
  have hP0N : 4641 ∣ A * r ^ f := Dvd.dvd.mul_right hP0 _
  have hP0le : 4641 ≤ A * r ^ f := le_trans hA (𝒹                       A (by omega))
  have K1' : 2 * (A * r ^ f) < ∑ d ∈ (A * r ^ f).divisors, d := by rw [hσN]; exact K1
  by_cases hbig : 37 ≤ (∑ d ∈ (A * r ^ f).divisors, d) - 2 * (A * r ^ f)
  · obtain ⟨U, hU, hUs⟩ := hPN _ hbig (by omega)
    exact pseudoperfect_of_complement hNpos K1' hU hUs
  · rw [← hσN] at hbad
    obtain ⟨U, hU, hUs⟩ := small_rep hP0N hP0le (by omega) hbad
    exact pseudoperfect_of_complement hNpos K1' hU hUs

private lemma tD_pos : ∀ (k q : ℕ), 2 ≤ q → 0 < tD q k
  | 0, q, h => by simp only [tD]; omega
  | k + 1, q, h => by simp only [tD]; exact 𝒱           (by omega) (tD_pos k (q + 2) (by omega))

private lemma sig_ratio {q l : ℕ} (e : ℕ) (hl : 2 ≤ l) (hlq : l ≤ q) :
    sigmaPE q e * (l - 1) ≤ q ^ e * l := by
  obtain ⟨s, rfl⟩ : ∃ s, q = s + 1 := ⟨q - 1, by omega⟩
  obtain ⟨m, rfl⟩ : ∃ m, l = m + 1 := ⟨l - 1, by omega⟩
  have hg := geo_sig s e
  rw [Nat.add_sub_cancel]
  have hms : m * (s + 1) ≤ (m + 1) * s := by nlinarith
  have k1 : sigmaPE (s + 1) e * m * (s + 1) ≤ (m + 1) * (s * sigmaPE (s + 1) e) := by
    calc sigmaPE (s + 1) e * m * (s + 1) = sigmaPE (s + 1) e * (m * (s + 1)) := by ring
      _ ≤ sigmaPE (s + 1) e * ((m + 1) * s) := 𝒥                   _ hms
      _ = (m + 1) * (s * sigmaPE (s + 1) e) := by ring
  have k2 : (m + 1) * (s * sigmaPE (s + 1) e) < (m + 1) * ((s + 1) * (s + 1) ^ e) :=
    𝒽                          (by omega) (by omega)
  have k3 : (sigmaPE (s + 1) e * m) * (s + 1) < ((s + 1) ^ e * (m + 1)) * (s + 1) := by
    calc (sigmaPE (s + 1) e * m) * (s + 1) ≤ (m + 1) * (s * sigmaPE (s + 1) e) := k1
      _ < (m + 1) * ((s + 1) * (s + 1) ^ e) := k2
      _ = ((s + 1) ^ e * (m + 1)) * (s + 1) := by ring
  exact (𝓘                          k3).le

private lemma tail_sig : ∀ (k lo A N : ℕ), tailC k lo A N → 0 < A → ∀ l, 2 ≤ l → l ≤ lo →
    (∑ d ∈ N.divisors, d) * (A * tD l k) ≤ (∑ d ∈ A.divisors, d) * (N * tN l k)
  | 0, lo, A, N, h, hA, l, hl, hllo => by
    obtain ⟨r, f, rfl, hr, hlo, hrA, hf, -, -⟩ := h
    rw [sig_mul_pow hr hrA f]
    have kr := sig_ratio f hl (hllo.trans hlo)
    simp only [tD, tN]
    calc (∑ d ∈ A.divisors, d) * sigmaPE r f * (A * (l - 1))
        = (∑ d ∈ A.divisors, d) * A * (sigmaPE r f * (l - 1)) := by ring
      _ ≤ (∑ d ∈ A.divisors, d) * A * (r ^ f * l) := 𝒥                   _ kr
      _ = (∑ d ∈ A.divisors, d) * (A * r ^ f * l) := by ring
  | k + 1, lo, A, N, h, hA, l, hl, hllo => by
    obtain ⟨q, e, hq, hqlo, hqA, he, ht⟩ := h
    have hpos : 0 < q ^ e := pow_pos hq.pos e
    have ih := tail_sig k (q + 2) (A * q ^ e) N ht (𝒱           hA hpos) (l + 2) (by omega) (by omega)
    rw [sig_mul_pow hq hqA e] at ih
    have kr := sig_ratio e hl (hllo.trans hqlo)
    simp only [tD, tN]
    have k1 : (∑ d ∈ N.divisors, d) * (A * ((l - 1) * tD (l + 2) k)) * q ^ e ≤
        (∑ d ∈ A.divisors, d) * (N * (l * tN (l + 2) k)) * q ^ e := by
      calc (∑ d ∈ N.divisors, d) * (A * ((l - 1) * tD (l + 2) k)) * q ^ e
          = (∑ d ∈ N.divisors, d) * (A * q ^ e * tD (l + 2) k) * (l - 1) := by ring
        _ ≤ (∑ d ∈ A.divisors, d) * sigmaPE q e * (N * tN (l + 2) k) * (l - 1) := 𝒞                    _ ih
        _ = (∑ d ∈ A.divisors, d) * (N * tN (l + 2) k) * (sigmaPE q e * (l - 1)) := by ring
        _ ≤ (∑ d ∈ A.divisors, d) * (N * tN (l + 2) k) * (q ^ e * l) := 𝒥                   _ kr
        _ = (∑ d ∈ A.divisors, d) * (N * (l * tN (l + 2) k)) * q ^ e := by ring
    exact 𝒾                          k1 hpos

private lemma ab_cut {k lo A N : ℕ} (ht : tailC k lo A N) (hA : 0 < A) (hlo : 2 ≤ lo)
    (hc : (∑ d ∈ A.divisors, d) * tN lo k ≤ 2 * A * tD lo k) (hab : N.Abundant) : False := by
  rcases 𝓩                  N with rfl | hN
  · simp [𝓅           ] at hab
  have h1 := tail_sig k lo A N ht hA lo hlo le_rfl
  have hD := tD_pos k lo hlo
  have hs := sum_div_split hN
  unfold 𝓅            at hab
  have h2 : (∑ d ∈ N.divisors, d) * (A * tD lo k) ≤ (2 * N) * (A * tD lo k) := by
    calc (∑ d ∈ N.divisors, d) * (A * tD lo k) ≤ (∑ d ∈ A.divisors, d) * (N * tN lo k) := h1
      _ = N * ((∑ d ∈ A.divisors, d) * tN lo k) := by ring
      _ ≤ N * (2 * A * tD lo k) := 𝒥                   _ hc
      _ = (2 * N) * (A * tD lo k) := by ring
  have h3 := 𝒾                          h2 (𝒱           hA hD)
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
      _ ≤ (∑ d ∈ A.divisors, d) * A * (r ^ f * l) := 𝒥                   _ kr
      _ = (∑ d ∈ A.divisors, d) * (A * r ^ f * l) := by ring
  | k + 1, lo, A, N, h, hA, l, hl, hllo => by
    obtain ⟨q, e, hq, hqlo, hqA, he, ht⟩ := h
    have hpos : 0 < q ^ e := pow_pos hq.pos e
    have ih := tail_sigA k (q + 2) (A * q ^ e) N ht (𝒱           hA hpos) (l + 2) (by omega) (by omega)
    rw [sig_mul_pow hq hqA e] at ih
    have kr := sig_ratio e hl (hllo.trans hqlo)
    simp only [tD, tN]
    have k1 : (∑ d ∈ N.divisors, d) * (A * ((l - 1) * tD (l + 2) k)) * q ^ e ≤
        (∑ d ∈ A.divisors, d) * (N * (l * tN (l + 2) k)) * q ^ e := by
      calc (∑ d ∈ N.divisors, d) * (A * ((l - 1) * tD (l + 2) k)) * q ^ e
          = (∑ d ∈ N.divisors, d) * (A * q ^ e * tD (l + 2) k) * (l - 1) := by ring
        _ ≤ (∑ d ∈ A.divisors, d) * sigmaPE q e * (N * tN (l + 2) k) * (l - 1) := 𝒞                    _ ih
        _ = (∑ d ∈ A.divisors, d) * (N * tN (l + 2) k) * (sigmaPE q e * (l - 1)) := by ring
        _ ≤ (∑ d ∈ A.divisors, d) * (N * tN (l + 2) k) * (q ^ e * l) := 𝒥                   _ kr
        _ = (∑ d ∈ A.divisors, d) * (N * (l * tN (l + 2) k)) * q ^ e := by ring
    exact 𝒾                          k1 hpos

private lemma ab_cutA {k lo A N : ℕ} (ht : tailA k lo A N) (hA : 0 < A) (hlo : 2 ≤ lo)
    (hc : (∑ d ∈ A.divisors, d) * tN lo k ≤ 2 * A * tD lo k) (hab : N.Abundant) : False := by
  rcases 𝓩                  N with rfl | hN
  · simp [𝓅           ] at hab
  have h1 := tail_sigA k lo A N ht hA lo hlo le_rfl
  have hD := tD_pos k lo hlo
  have hs := sum_div_split hN
  unfold 𝓅            at hab
  have h2 : (∑ d ∈ N.divisors, d) * (A * tD lo k) ≤ (2 * N) * (A * tD lo k) := by
    calc (∑ d ∈ N.divisors, d) * (A * tD lo k) ≤ (∑ d ∈ A.divisors, d) * (N * tN lo k) := h1
      _ = N * ((∑ d ∈ A.divisors, d) * tN lo k) := by ring
      _ ≤ N * (2 * A * tD lo k) := 𝒥                   _ hc
      _ = (2 * N) * (A * tD lo k) := by ring
  have h3 := 𝒾                          h2 (𝒱           hA hD)
  omega

private lemma gBB_sound : ∀ (k lo cap A N : ℕ), gBB k lo cap (∑ d ∈ A.divisors, d) A = true →
    tailC k lo A N → N / A ≤ cap → 4641 ≤ A → 4641 ∣ A → 21 ≤ lo → 29 ≤ lo + 2 * k →
    lo % 2 = 1 → N.Abundant → (∀ d ∈ N.properDivisors, d.Deficient) → N.Pseudoperfect := by
  intro k
  induction k with
  | zero =>
    intro lo cap A N h ht hcap hA hP0 hQ hR hodd hab hdef
    obtain ⟨r, f, rfl, hr, hlo, hrA, hf, hPP, hr0⟩ := ht
    have hApos : 0 < A := by omega
    rw [𝓇                       _ hApos] at hcap
    rw [gBB] at h
    exact leaf_sound hA hP0 hPP hr0 hr hrA hQ hlo hf hcap h hab hdef
  | succ k ih =>
    intro lo cap A N h ht hcap hA hP0 hQ hR hodd hab hdef
    have hApos : 0 < A := by omega
    obtain ⟨q, e, hq, hqlo, hqA, he, ht'⟩ := ht
    obtain ⟨M, hNM, hM⟩ := tail_low k (q + 2) (A * q ^ e) N ht'
    have hpos : 0 < q ^ e := pow_pos hq.pos e
    have hNdiv : N / A = q ^ e * M := by rw [hNM, mul_assoc, 𝓇                       _ hApos]
    rw [hNdiv] at hcap
    have hqk : q ^ (k + 1) ≤ M := le_trans (𝒿                   (by omega) _) hM
    have hM2 : 2 ≤ M := le_trans (by omega) (le_trans (𝒵               (Nat.succ_ne_zero k) (q + 2)) hM)
    have hσq := sig_mul_pow hq hqA e
    have hdvN : A * q ^ e ∣ N := ⟨M, hNM⟩
    have hltN : A * q ^ e < N := by
      have := 𝒥                   (A * q ^ e) hM2
      have := 𝒱           hApos hpos
      rw [hNM]; omega
    have hqodd : q % 2 = 1 := by
      by_contra hc
      have h2 : 2 ∣ q := by omega
      rcases hq.eq_one_or_self_of_dvd 2 h2 with h | h <;> omega
    have hAq : 4641 ≤ A * q ^ e := le_trans hA (𝒹                       A hpos)
    have final_e : gtest ((∑ d ∈ A.divisors, d) * sigmaPE q e) (A * q ^ e) = true ∨
        gBB k (q + 2) (cap / q ^ e) ((∑ d ∈ A.divisors, d) * sigmaPE q e) (A * q ^ e) = true →
        N.Pseudoperfect := by
      intro hh
      rw [← hσq] at hh
      rcases hh with hg | hg
      · unfold gtest at hg
        simp only [𝒷              , 𝒬               , decide_eq_true_eq] at hg
        rcases hg with hg | ⟨hgm, hho⟩
        · exact (nd_contra hdef hdvN hltN hg).elim
        · exact gcd_tail k (q + 2) (A * q ^ e) N _ ht' hAq (Dvd.dvd.mul_right hP0 _) (by omega)
            (𝓰                _ _) (𝓬                 _ _) hgm hho hab hdef
      · refine ih (q + 2) (cap / q ^ e) (A * q ^ e) N hg ht' ?_ hAq (Dvd.dvd.mul_right hP0 _)
          (by omega) (by omega) (by omega) hab hdef
        rw [hNM, 𝓇                       _ (𝒱           hApos hpos), 𝓣                     hpos,
          𝓜           ]
        exact hcap
    have keyE : ∀ (n e' pw s : ℕ), pw = q ^ e' → s = sigmaPE q e' → 0 < e' → e' ≤ e →
        eloop (gBB k) (k + 1) q cap (∑ d ∈ A.divisors, d) A n pw s = true → N.Pseudoperfect := by
      intro n
      induction n with
      | zero => intro e' pw s _ _ _ _ h; simp [eloop] at h
      | succ n ihn =>
        intro e' pw s hpw hs he0 hee h
        subst hpw hs
        simp only [eloop, 𝒷              , 𝒬               , decide_eq_true_eq] at h
        rcases h with h | ⟨h1, h2⟩
        · exfalso
          have c1 : q ^ e' ≤ q ^ e := 𝓃                    hq.pos hee
          have c2 := 𝒩              c1 hqk
          omega
        · rcases 𝓎                  hee with heq | hlt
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
        simp only [qloop, 𝒷              , 𝒬               , decide_eq_true_eq] at h
        rcases h with (h | hc) | ⟨h1, h2⟩
        · exfalso
          have c1 : q' ^ (k + 1 + 1) ≤ q ^ (k + 1 + 1) := 𝒿                   hq'q _
          have c2 : q ^ (k + 1 + 1) ≤ q ^ e * M := by
            rw [pow_succ']
            exact 𝒩              (𝒵               he.ne' q) hqk
          omega
        · exact (ab_cut (k := k + 1) (lo := q') ⟨q, e, hq, hq'q, hqA, he, ht'⟩ hApos (by omega) hc hab).elim
        · rcases 𝓎                  hq'q with heq | hlt
          · subst heq
            rcases h1 with h1 | h1
            · rw [sv_false hq] at h1; exact absurd h1 (by decide)
            · exact keyE 100 1 _ _ (pow_one _).symm (sigmaPE_one _).symm one_pos he h1
          · exact ihn (q' + 2) (by omega) (by omega) (by omega) h2
    rw [gBB] at h
    exact keyQ 100000 lo hodd le_rfl hqlo h

/- The link: n = 3^1 * 7^e * 13^e * 17^e times 5 further primes, the first at least 21. -/

private def PF (b1 b2 b3 : ℕ) : ℕ := 3 ^ 1 * 7 ^ b1 * 13 ^ b2 * 17 ^ b3

private def SF (b1 b2 b3 : ℕ) : ℕ := sigmaPE 3 1 * sigmaPE 7 b1 * sigmaPE 13 b2 * sigmaPE 17 b3

private lemma sigPF (b1 b2 b3 : ℕ) : ∑ d ∈ (PF b1 b2 b3).divisors, d = SF b1 b2 b3 := by
  unfold PF SF
  rw [sig_mul_pow (A := 3 ^ 1 * 7 ^ b1 * 13 ^ b2) (q := 17) (by norm_num) (ndvd_mul2 (by norm_num) (ndvd_mul2 (by norm_num) (ndvd_pow (by norm_num) (by norm_num) (by norm_num)) (ndvd_pow (by norm_num) (by norm_num) (by norm_num))) (ndvd_pow (by norm_num) (by norm_num) (by norm_num))) b3,
    sig_mul_pow (A := 3 ^ 1 * 7 ^ b1) (q := 13) (by norm_num) (ndvd_mul2 (by norm_num) (ndvd_pow (by norm_num) (by norm_num) (by norm_num)) (ndvd_pow (by norm_num) (by norm_num) (by norm_num))) b2,
    sig_mul_pow (A := 3 ^ 1) (q := 7) (by norm_num) (ndvd_pow (by norm_num) (by norm_num) (by norm_num)) b1,
    sum_divisors_prime_pow_eq_sigmaPE (by norm_num)]

private lemma ndvdPF {b1 b2 b3 q : ℕ} (hq : q.Prime) (h : 17 < q) : ¬ q ∣ PF b1 b2 b3 := by
  unfold PF
  exact (ndvd_mul2 hq (ndvd_mul2 hq (ndvd_mul2 hq (ndvd_pow hq (by norm_num) (by omega)) (ndvd_pow hq (by norm_num) (by omega))) (ndvd_pow hq (by norm_num) (by omega))) (ndvd_pow hq (by norm_num) (by omega)))

private lemma P0_le {b1 b2 b3 : ℕ} (hb1 : 1 ≤ b1) (hb2 : 1 ≤ b2) (hb3 : 1 ≤ b3) : 4641 ≤ PF b1 b2 b3 := by
  unfold PF
  calc (4641 : ℕ) = 3 ^ 1 * 7 ^ 1 * 13 ^ 1 * 17 ^ 1 := by norm_num
    _ ≤ 3 ^ 1 * 7 ^ b1 * 13 ^ b2 * 17 ^ b3 := by gcongr; all_goals omega

private lemma P0_dvd {b1 b2 b3 : ℕ} (hb1 : 1 ≤ b1) (hb2 : 1 ≤ b2) (hb3 : 1 ≤ b3) : 4641 ∣ PF b1 b2 b3 := by
  unfold PF
  rw [show (4641 : ℕ) = 3 ^ 1 * 7 ^ 1 * 13 ^ 1 * 17 ^ 1 by norm_num]
  exact (mul_dvd_mul (mul_dvd_mul (mul_dvd_mul (dvd_refl _) (pow_dvd_pow 7 hb1)) (pow_dvd_pow 13 hb2)) (pow_dvd_pow 17 hb3))

private def RQ (q : ℕ) : ℕ := (q + 2) * (q + 4) * (q + 6) * (q + 8)

private lemma RQ_mono {a b : ℕ} (h : a ≤ b) : RQ a ≤ RQ b := by
  unfold RQ; gcongr

private def covB (_b1 _b2 _b3 q : ℕ) : Bool :=
  (decide (25 ≤ q))

private def caseOK (b1 b2 b3 q e : ℕ) : Bool :=
  !decide (PF b1 b2 b3 * q ^ e * RQ q < 10 ^ 21) || covB b1 b2 b3 q ||
  decide (SF b1 b2 b3 * sigmaPE q e * tN (q + 2) 3 ≤ 2 * (PF b1 b2 b3 * q ^ e) * tD (q + 2) 3) ||
  (decide (5 * q + 100 ≤ PF b1 b2 b3) && (
  (decide (14 ≤ Nat.gcd (SF b1 b2 b3 * sigmaPE q e) (2 * (PF b1 b2 b3 * q ^ e))) &&
    holesOK (Nat.gcd (SF b1 b2 b3 * sigmaPE q e) (2 * (PF b1 b2 b3 * q ^ e)))) ||
  gBB 3 (q + 2) ((10 ^ 21 - 1) / (PF b1 b2 b3 * q ^ e)) (SF b1 b2 b3 * sigmaPE q e) (PF b1 b2 b3 * q ^ e)))

private def qsR (b1 b2 b3 lo cnt : ℕ) : Bool :=
  (𝒦           lo cnt 2).all (fun q => smallDiv q || (𝒦           1 8).all (fun e => caseOK b1 b2 b3 q e))

private def qsOK (b1 b2 b3 : ℕ) : Bool := qsR b1 b2 b3 21 1452

private def boxOK (b1 b2 b3 : ℕ) : Bool :=
  !decide (PF b1 b2 b3 * 9454725 < 10 ^ 21) || decide (2 * PF b1 b2 b3 ≤ SF b1 b2 b3) ||
    (baseOK (PF b1 b2 b3) (SF b1 b2 b3) [(3, 1), (7, b1), (13, b2), (17, b3)] && qsOK b1 b2 b3)

private def baseB (b1 b2 b3 : ℕ) : Bool := baseOK (PF b1 b2 b3) (SF b1 b2 b3) [(3, 1), (7, b1), (13, b2), (17, b3)]

private lemma box_of {b1 b2 b3 : ℕ} (hb : baseB b1 b2 b3 = true) (hq : qsOK b1 b2 b3 = true) : boxOK b1 b2 b3 = true := by
  simp only [baseB] at hb
  simp only [boxOK, hb, hq, 𝒳            , 𝓛           ]

private lemma qs_split {b1 b2 b3 : ℕ} (lo a c : ℕ) (h1 : qsR b1 b2 b3 lo a = true) (h2 : qsR b1 b2 b3 (lo + 2 * a) c = true) : qsR b1 b2 b3 lo (a + c) = true := by
  unfold qsR at *
  rw [← 𝔅                 , 𝔗              , h1, h2, 𝒳            ]

private lemma caseOK_of {b1 b2 b3 q e : ℕ} (hk : 5 * q + 100 ≤ PF b1 b2 b3) (h : gBB 3 (q + 2) ((10 ^ 21 - 1) / (PF b1 b2 b3 * q ^ e)) (SF b1 b2 b3 * sigmaPE q e) (PF b1 b2 b3 * q ^ e) = true) : caseOK b1 b2 b3 q e = true := by
  unfold caseOK
  simp only [h, decide_eq_true hk, 𝓛           , 𝔙            ]

private def ckp1 (ν0 ν1 ν2 : _) (h : baseB ν0 ν1 ν2 = true := by decide +kernel) :
    PLift (baseB ν0 ν1 ν2 = true) := ⟨h⟩

private def XB1 := ckp1 1 1 1
private def ckp2 (ν0 ν1 ν2 ν3 ν4 : _) (h : qsR ν0 ν1 ν2 ν3 ν4 = true := by decide +kernel) :
    PLift (qsR ν0 ν1 ν2 ν3 ν4 = true) := ⟨h⟩

private def QS2 := ckp2 1 1 1 21 1000
private def QS3 := ckp2 1 1 1 2021 452
private def X0 : PLift (boxOK 1 1 1 = true) := ⟨box_of XB1.down (qs_split 21 1000 452 QS2.down QS3.down)⟩

private def XB4 := ckp1 1 1 2
private def QS5 := ckp2 1 1 2 21 1000
private def QS6 := ckp2 1 1 2 2021 452
private def X1 : PLift (boxOK 1 1 2 = true) := ⟨box_of XB4.down (qs_split 21 1000 452 QS5.down QS6.down)⟩

private def XB7 := ckp1 1 1 3
private def QS8 := ckp2 1 1 3 21 1000
private def QS9 := ckp2 1 1 3 2021 452
private def X2 : PLift (boxOK 1 1 3 = true) := ⟨box_of XB7.down (qs_split 21 1000 452 QS8.down QS9.down)⟩

private def XB10 := ckp1 1 1 4
private def QS11 := ckp2 1 1 4 21 1000
private def QS12 := ckp2 1 1 4 2021 452
private def X3 : PLift (boxOK 1 1 4 = true) := ⟨box_of XB10.down (qs_split 21 1000 452 QS11.down QS12.down)⟩

private def XB13 := ckp1 1 1 5
private def QS14 := ckp2 1 1 5 21 1000
private def QS15 := ckp2 1 1 5 2021 452
private def X4 : PLift (boxOK 1 1 5 = true) := ⟨box_of XB13.down (qs_split 21 1000 452 QS14.down QS15.down)⟩

private def XB16 := ckp1 1 1 6
private def QS17 := ckp2 1 1 6 21 1000
private def QS18 := ckp2 1 1 6 2021 452
private def X5 : PLift (boxOK 1 1 6 = true) := ⟨box_of XB16.down (qs_split 21 1000 452 QS17.down QS18.down)⟩

private def XB19 := ckp1 1 1 7
private def QS20 := ckp2 1 1 7 21 1000
private def QS21 := ckp2 1 1 7 2021 452
private def X6 : PLift (boxOK 1 1 7 = true) := ⟨box_of XB19.down (qs_split 21 1000 452 QS20.down QS21.down)⟩

private def XB22 := ckp1 1 1 8
private def QS23 := ckp2 1 1 8 21 1000
private def QS24 := ckp2 1 1 8 2021 452
private def X7 : PLift (boxOK 1 1 8 = true) := ⟨box_of XB22.down (qs_split 21 1000 452 QS23.down QS24.down)⟩

private def XB25 := ckp1 1 1 9
private def QS26 := ckp2 1 1 9 21 1000
private def QS27 := ckp2 1 1 9 2021 452
private def X8 : PLift (boxOK 1 1 9 = true) := ⟨box_of XB25.down (qs_split 21 1000 452 QS26.down QS27.down)⟩

private def XB28 := ckp1 1 2 1
private def QS29 := ckp2 1 2 1 21 263
private def QS30 := ckp2 1 2 1 547 1000
private def QS31 := ckp2 1 2 1 2547 189
private def X9 : PLift (boxOK 1 2 1 = true) := ⟨box_of XB28.down (qs_split 21 263 1189 QS29.down (qs_split 547 1000 189 QS30.down QS31.down))⟩

private def XB32 := ckp1 1 2 2
private def QS33 := ckp2 1 2 2 21 360
private def QS34 := ckp2 1 2 2 741 1000
private def QS35 := ckp2 1 2 2 2741 92
private def X10 : PLift (boxOK 1 2 2 = true) := ⟨box_of XB32.down (qs_split 21 360 1092 QS33.down (qs_split 741 1000 92 QS34.down QS35.down))⟩

private def XB36 := ckp1 1 2 3
private def QS37 := ckp2 1 2 3 21 801
private def QS38 := ckp2 1 2 3 1623 651
private def X11 : PLift (boxOK 1 2 3 = true) := ⟨box_of XB36.down (qs_split 21 801 651 QS37.down QS38.down)⟩

private def XB39 := ckp1 1 2 4
private def QS40 := ckp2 1 2 4 21 687
private def QS41 := ckp2 1 2 4 1395 765
private def X12 : PLift (boxOK 1 2 4 = true) := ⟨box_of XB39.down (qs_split 21 687 765 QS40.down QS41.down)⟩

private def XB42 := ckp1 1 2 5
private def QS43 := ckp2 1 2 5 21 1000
private def QS44 := ckp2 1 2 5 2021 452
private def X13 : PLift (boxOK 1 2 5 = true) := ⟨box_of XB42.down (qs_split 21 1000 452 QS43.down QS44.down)⟩

private def XB45 := ckp1 1 2 6
private def QS46 := ckp2 1 2 6 21 926
private def QS47 := ckp2 1 2 6 1873 526
private def X14 : PLift (boxOK 1 2 6 = true) := ⟨box_of XB45.down (qs_split 21 926 526 QS46.down QS47.down)⟩

private def XB48 := ckp1 1 2 7
private def QS49 := ckp2 1 2 7 21 986
private def QS50 := ckp2 1 2 7 1993 466
private def X15 : PLift (boxOK 1 2 7 = true) := ⟨box_of XB48.down (qs_split 21 986 466 QS49.down QS50.down)⟩

private def XB51 := ckp1 1 2 8
private def QS52 := ckp2 1 2 8 21 994
private def QS53 := ckp2 1 2 8 2009 458
private def X16 : PLift (boxOK 1 2 8 = true) := ⟨box_of XB51.down (qs_split 21 994 458 QS52.down QS53.down)⟩

private def XB54 := ckp1 1 3 1
private def QS55 := ckp2 1 3 1 21 1000
private def QS56 := ckp2 1 3 1 2021 452
private def X17 : PLift (boxOK 1 3 1 = true) := ⟨box_of XB54.down (qs_split 21 1000 452 QS55.down QS56.down)⟩

private def XB57 := ckp1 1 3 2
private def QS58 := ckp2 1 3 2 21 1000
private def QS59 := ckp2 1 3 2 2021 452
private def X18 : PLift (boxOK 1 3 2 = true) := ⟨box_of XB57.down (qs_split 21 1000 452 QS58.down QS59.down)⟩

private def XB60 := ckp1 1 3 3
private def QS61 := ckp2 1 3 3 21 1000
private def QS62 := ckp2 1 3 3 2021 452
private def X19 : PLift (boxOK 1 3 3 = true) := ⟨box_of XB60.down (qs_split 21 1000 452 QS61.down QS62.down)⟩

private def XB63 := ckp1 1 3 4
private def QS64 := ckp2 1 3 4 21 1000
private def QS65 := ckp2 1 3 4 2021 452
private def X20 : PLift (boxOK 1 3 4 = true) := ⟨box_of XB63.down (qs_split 21 1000 452 QS64.down QS65.down)⟩

private def XB66 := ckp1 1 3 5
private def QS67 := ckp2 1 3 5 21 1000
private def QS68 := ckp2 1 3 5 2021 452
private def X21 : PLift (boxOK 1 3 5 = true) := ⟨box_of XB66.down (qs_split 21 1000 452 QS67.down QS68.down)⟩

private def XB69 := ckp1 1 3 6
private def QS70 := ckp2 1 3 6 21 1000
private def QS71 := ckp2 1 3 6 2021 452
private def X22 : PLift (boxOK 1 3 6 = true) := ⟨box_of XB69.down (qs_split 21 1000 452 QS70.down QS71.down)⟩

private def XB72 := ckp1 1 3 7
private def QS73 := ckp2 1 3 7 21 1000
private def QS74 := ckp2 1 3 7 2021 452
private def X23 : PLift (boxOK 1 3 7 = true) := ⟨box_of XB72.down (qs_split 21 1000 452 QS73.down QS74.down)⟩

private def XB75 := ckp1 1 4 1
private def QS76 := ckp2 1 4 1 21 598
private def QS77 := ckp2 1 4 1 1217 854
private def X24 : PLift (boxOK 1 4 1 = true) := ⟨box_of XB75.down (qs_split 21 598 854 QS76.down QS77.down)⟩

private def XB78 := ckp1 1 4 2
private def QS79 := ckp2 1 4 2 21 637
private def QS80 := ckp2 1 4 2 1295 815
private def X25 : PLift (boxOK 1 4 2 = true) := ⟨box_of XB78.down (qs_split 21 637 815 QS79.down QS80.down)⟩

private def XB81 := ckp1 1 4 3
private def QS82 := ckp2 1 4 3 21 919
private def QS83 := ckp2 1 4 3 1859 533
private def X26 : PLift (boxOK 1 4 3 = true) := ⟨box_of XB81.down (qs_split 21 919 533 QS82.down QS83.down)⟩

private def XB84 := ckp1 1 4 4
private def QS85 := ckp2 1 4 4 21 917
private def QS86 := ckp2 1 4 4 1855 535
private def X27 : PLift (boxOK 1 4 4 = true) := ⟨box_of XB84.down (qs_split 21 917 535 QS85.down QS86.down)⟩

private def XB87 := ckp1 1 4 5
private def QS88 := ckp2 1 4 5 21 1000
private def QS89 := ckp2 1 4 5 2021 452
private def X28 : PLift (boxOK 1 4 5 = true) := ⟨box_of XB87.down (qs_split 21 1000 452 QS88.down QS89.down)⟩

private def XB90 := ckp1 1 4 6
private def QS91 := ckp2 1 4 6 21 983
private def QS92 := ckp2 1 4 6 1987 469
private def X29 : PLift (boxOK 1 4 6 = true) := ⟨box_of XB90.down (qs_split 21 983 469 QS91.down QS92.down)⟩

private def XB93 := ckp1 1 5 1
private def QS94 := ckp2 1 5 1 21 1000
private def QS95 := ckp2 1 5 1 2021 452
private def X30 : PLift (boxOK 1 5 1 = true) := ⟨box_of XB93.down (qs_split 21 1000 452 QS94.down QS95.down)⟩

private def XB96 := ckp1 1 5 2
private def QS97 := ckp2 1 5 2 21 1000
private def QS98 := ckp2 1 5 2 2021 452
private def X31 : PLift (boxOK 1 5 2 = true) := ⟨box_of XB96.down (qs_split 21 1000 452 QS97.down QS98.down)⟩

private def XB99 := ckp1 1 5 3
private def QS100 := ckp2 1 5 3 21 1000
private def QS101 := ckp2 1 5 3 2021 452
private def X32 : PLift (boxOK 1 5 3 = true) := ⟨box_of XB99.down (qs_split 21 1000 452 QS100.down QS101.down)⟩

private def XB102 := ckp1 1 5 4
private def QS103 := ckp2 1 5 4 21 1000
private def QS104 := ckp2 1 5 4 2021 452
private def X33 : PLift (boxOK 1 5 4 = true) := ⟨box_of XB102.down (qs_split 21 1000 452 QS103.down QS104.down)⟩

private def XB105 := ckp1 1 5 5
private def QS106 := ckp2 1 5 5 21 1000
private def QS107 := ckp2 1 5 5 2021 452
private def X34 : PLift (boxOK 1 5 5 = true) := ⟨box_of XB105.down (qs_split 21 1000 452 QS106.down QS107.down)⟩

private def XB108 := ckp1 1 6 1
private def QS109 := ckp2 1 6 1 21 858
private def QS110 := ckp2 1 6 1 1737 594
private def X35 : PLift (boxOK 1 6 1 = true) := ⟨box_of XB108.down (qs_split 21 858 594 QS109.down QS110.down)⟩

private def XB111 := ckp1 1 6 2
private def QS112 := ckp2 1 6 2 21 906
private def QS113 := ckp2 1 6 2 1833 546
private def X36 : PLift (boxOK 1 6 2 = true) := ⟨box_of XB111.down (qs_split 21 906 546 QS112.down QS113.down)⟩

private def XB114 := ckp1 1 6 3
private def QS115 := ckp2 1 6 3 21 982
private def QS116 := ckp2 1 6 3 1985 470
private def X37 : PLift (boxOK 1 6 3 = true) := ⟨box_of XB114.down (qs_split 21 982 470 QS115.down QS116.down)⟩

private def XB117 := ckp1 1 6 4
private def QS118 := ckp2 1 6 4 21 969
private def QS119 := ckp2 1 6 4 1959 483
private def X38 : PLift (boxOK 1 6 4 = true) := ⟨box_of XB117.down (qs_split 21 969 483 QS118.down QS119.down)⟩

private def XB120 := ckp1 1 7 1
private def QS121 := ckp2 1 7 1 21 1000
private def QS122 := ckp2 1 7 1 2021 452
private def X39 : PLift (boxOK 1 7 1 = true) := ⟨box_of XB120.down (qs_split 21 1000 452 QS121.down QS122.down)⟩

private def XB123 := ckp1 1 7 2
private def QS124 := ckp2 1 7 2 21 1000
private def QS125 := ckp2 1 7 2 2021 452
private def X40 : PLift (boxOK 1 7 2 = true) := ⟨box_of XB123.down (qs_split 21 1000 452 QS124.down QS125.down)⟩

private def XB126 := ckp1 1 7 3
private def QS127 := ckp2 1 7 3 21 1000
private def QS128 := ckp2 1 7 3 2021 452
private def X41 : PLift (boxOK 1 7 3 = true) := ⟨box_of XB126.down (qs_split 21 1000 452 QS127.down QS128.down)⟩

private def XB129 := ckp1 1 8 1
private def QS130 := ckp2 1 8 1 21 949
private def QS131 := ckp2 1 8 1 1919 503
private def X42 : PLift (boxOK 1 8 1 = true) := ⟨box_of XB129.down (qs_split 21 949 503 QS130.down QS131.down)⟩

private def XB132 := ckp1 1 8 2
private def QS133 := ckp2 1 8 2 21 968
private def QS134 := ckp2 1 8 2 1957 484
private def X43 : PLift (boxOK 1 8 2 = true) := ⟨box_of XB132.down (qs_split 21 968 484 QS133.down QS134.down)⟩

private def XB135 := ckp1 1 8 3
private def QS136 := ckp2 1 8 3 21 1000
private def QS137 := ckp2 1 8 3 2021 452
private def X44 : PLift (boxOK 1 8 3 = true) := ⟨box_of XB135.down (qs_split 21 1000 452 QS136.down QS137.down)⟩

private def XB138 := ckp1 1 9 1
private def QS139 := ckp2 1 9 1 21 1000
private def QS140 := ckp2 1 9 1 2021 452
private def X45 : PLift (boxOK 1 9 1 = true) := ⟨box_of XB138.down (qs_split 21 1000 452 QS139.down QS140.down)⟩

private def XB141 := ckp1 1 9 2
private def QS142 := ckp2 1 9 2 21 1000
private def QS143 := ckp2 1 9 2 2021 452
private def X46 : PLift (boxOK 1 9 2 = true) := ⟨box_of XB141.down (qs_split 21 1000 452 QS142.down QS143.down)⟩

private def XB144 := ckp1 1 10 1
private def QS145 := ckp2 1 10 1 21 1000
private def QS146 := ckp2 1 10 1 2021 452
private def X47 : PLift (boxOK 1 10 1 = true) := ⟨box_of XB144.down (qs_split 21 1000 452 QS145.down QS146.down)⟩

private def XB147 := ckp1 2 1 1
private def QS148 := ckp2 2 1 1 21 1000
private def QS149 := ckp2 2 1 1 2021 452
private def X48 : PLift (boxOK 2 1 1 = true) := ⟨box_of XB147.down (qs_split 21 1000 452 QS148.down QS149.down)⟩

private def XB150 := ckp1 2 1 2
private def QS151 := ckp2 2 1 2 21 1000
private def QS152 := ckp2 2 1 2 2021 452
private def X49 : PLift (boxOK 2 1 2 = true) := ⟨box_of XB150.down (qs_split 21 1000 452 QS151.down QS152.down)⟩

private def XB153 := ckp1 2 1 3
private def QS154 := ckp2 2 1 3 21 1000
private def QS155 := ckp2 2 1 3 2021 452
private def X50 : PLift (boxOK 2 1 3 = true) := ⟨box_of XB153.down (qs_split 21 1000 452 QS154.down QS155.down)⟩

private def XB156 := ckp1 2 1 4
private def QS157 := ckp2 2 1 4 21 1000
private def QS158 := ckp2 2 1 4 2021 452
private def X51 : PLift (boxOK 2 1 4 = true) := ⟨box_of XB156.down (qs_split 21 1000 452 QS157.down QS158.down)⟩

private def XB159 := ckp1 2 1 5
private def QS160 := ckp2 2 1 5 21 1000
private def QS161 := ckp2 2 1 5 2021 452
private def X52 : PLift (boxOK 2 1 5 = true) := ⟨box_of XB159.down (qs_split 21 1000 452 QS160.down QS161.down)⟩

private def XB162 := ckp1 2 1 6
private def QS163 := ckp2 2 1 6 21 1000
private def QS164 := ckp2 2 1 6 2021 452
private def X53 : PLift (boxOK 2 1 6 = true) := ⟨box_of XB162.down (qs_split 21 1000 452 QS163.down QS164.down)⟩

private def XB165 := ckp1 2 1 7
private def QS166 := ckp2 2 1 7 21 1000
private def QS167 := ckp2 2 1 7 2021 452
private def X54 : PLift (boxOK 2 1 7 = true) := ⟨box_of XB165.down (qs_split 21 1000 452 QS166.down QS167.down)⟩

private def XB168 := ckp1 2 1 8
private def QS169 := ckp2 2 1 8 21 1000
private def QS170 := ckp2 2 1 8 2021 452
private def X55 : PLift (boxOK 2 1 8 = true) := ⟨box_of XB168.down (qs_split 21 1000 452 QS169.down QS170.down)⟩

private def XB171 := ckp1 2 2 1
private def QS172 := ckp2 2 2 1 21 1
private def ckp3 (ν2 ν3 ν4 ν5 ν6 : _) (h : qloop (gBB 2) 3 ν2 ν3 ν4 ν5 ν6 = true := by decide +kernel) :
    PLift (qloop (gBB 2) 3 ν2 ν3 ν4 ν5 ν6 = true) := ⟨h⟩

private def T173 := ckp3 99987 51 102948305640753 18024768 9713613
private def ckp4 (ν2 ν3 ν4 ν5 ν6 : _) (h : segQ (gBB 2) 3 ν2 ν3 ν4 ν5 ν6 = true := by decide +kernel) :
    PLift (segQ (gBB 2) 3 ν2 ν3 ν4 ν5 ν6 = true) := ⟨h⟩

private def S174 := ckp4 102948305640753 18024768 9713613 10 31
private def S175 := ckp4 102948305640753 18024768 9713613 3 25
private lemma O176 : gBB 3 25 102948305640753 18024768 9713613 = true :=
  gBB_succ (k := 2) (qloop_seg (gBB 2) 3 102948305640753 18024768 9713613 3 99997 25 S175.down (qloop_seg (gBB 2) 3 102948305640753 18024768 9713613 10 99987 31 S174.down T173.down))

private def ckp5 (ν0 ν1 ν2 ν4 : _) (h : caseOK ν0 ν1 ν2 23 ν4 = true := by decide +kernel) :
    PLift (caseOK ν0 ν1 ν2 23 ν4 = true) := ⟨h⟩

private def C177 := ckp5 2 2 1 2
private def C178 := ckp5 2 2 1 3
private def C179 := ckp5 2 2 1 4
private def C180 := ckp5 2 2 1 5
private def C181 := ckp5 2 2 1 6
private def C182 := ckp5 2 2 1 7
private def C183 := ckp5 2 2 1 8
private lemma QH184 : qsR 2 2 1 23 1 = true := by
  have hE : ∀ e ∈ 𝒦           1 8, caseOK 2 2 1 23 e = true := by
    intro e he
    rw [𝒢                ] at he
    obtain ⟨h1, h2⟩ := he
    interval_cases e
    exacts [(caseOK_of (q := 23) (e := 1) (by norm_num [PF]) O176), C177.down, C178.down, C179.down, C180.down, C181.down, C182.down, C183.down]
  show (smallDiv 23 || (𝒦           1 8).all (fun e => caseOK 2 2 1 23 e)) && true = true
  rw [𝒪.mpr                hE]
  simp

private def QS185 := ckp2 2 2 1 25 1000
private def QS186 := ckp2 2 2 1 2025 450
private def X56 : PLift (boxOK 2 2 1 = true) := ⟨box_of XB171.down (qs_split 21 1 1451 QS172.down (qs_split 23 1 1450 QH184 (qs_split 25 1000 450 QS185.down QS186.down)))⟩

private def XB187 := ckp1 2 2 2
private def QS188 := ckp2 2 2 2 21 1
private def T189 := ckp3 99985 55 6055782684750 307422432 165131421
private def S190 := ckp4 6055782684750 307422432 165131421 12 31
private def S191 := ckp4 6055782684750 307422432 165131421 3 25
private lemma O192 : gBB 3 25 6055782684750 307422432 165131421 = true :=
  gBB_succ (k := 2) (qloop_seg (gBB 2) 3 6055782684750 307422432 165131421 3 99997 25 S191.down (qloop_seg (gBB 2) 3 6055782684750 307422432 165131421 12 99985 31 S190.down T189.down))

private def C193 := ckp5 2 2 2 2
private def C194 := ckp5 2 2 2 3
private def C195 := ckp5 2 2 2 4
private def C196 := ckp5 2 2 2 5
private def C197 := ckp5 2 2 2 6
private def C198 := ckp5 2 2 2 7
private def C199 := ckp5 2 2 2 8
private lemma QH200 : qsR 2 2 2 23 1 = true := by
  have hE : ∀ e ∈ 𝒦           1 8, caseOK 2 2 2 23 e = true := by
    intro e he
    rw [𝒢                ] at he
    obtain ⟨h1, h2⟩ := he
    interval_cases e
    exacts [(caseOK_of (q := 23) (e := 1) (by norm_num [PF]) O192), C193.down, C194.down, C195.down, C196.down, C197.down, C198.down, C199.down]
  show (smallDiv 23 || (𝒦           1 8).all (fun e => caseOK 2 2 2 23 e)) && true = true
  rw [𝒪.mpr                hE]
  simp

private def QS201 := ckp2 2 2 2 25 1000
private def QS202 := ckp2 2 2 2 2025 450
private def X57 : PLift (boxOK 2 2 2 = true) := ⟨box_of XB187.down (qs_split 21 1 1451 QS188.down (qs_split 23 1 1450 QH200 (qs_split 25 1000 450 QS201.down QS202.down)))⟩

private def XB203 := ckp1 2 2 3
private def QS204 := ckp2 2 2 3 21 193
private def QS205 := ckp2 2 2 3 407 1000
private def QS206 := ckp2 2 2 3 2407 259
private def X58 : PLift (boxOK 2 2 3 = true) := ⟨box_of XB203.down (qs_split 21 193 1259 QS204.down (qs_split 407 1000 259 QS205.down QS206.down))⟩

private def XB207 := ckp1 2 2 4
private def QS208 := ckp2 2 2 4 21 177
private def QS209 := ckp2 2 2 4 375 1000
private def QS210 := ckp2 2 2 4 2375 275
private def X59 : PLift (boxOK 2 2 4 = true) := ⟨box_of XB207.down (qs_split 21 177 1275 QS208.down (qs_split 375 1000 275 QS209.down QS210.down))⟩

private def XB211 := ckp1 2 2 5
private def QS212 := ckp2 2 2 5 21 1000
private def QS213 := ckp2 2 2 5 2021 452
private def X60 : PLift (boxOK 2 2 5 = true) := ⟨box_of XB211.down (qs_split 21 1000 452 QS212.down QS213.down)⟩

private def XB214 := ckp1 2 2 6
private def QS215 := ckp2 2 2 6 21 825
private def QS216 := ckp2 2 2 6 1671 627
private def X61 : PLift (boxOK 2 2 6 = true) := ⟨box_of XB214.down (qs_split 21 825 627 QS215.down QS216.down)⟩

private def XB217 := ckp1 2 2 7
private def QS218 := ckp2 2 2 7 21 987
private def QS219 := ckp2 2 2 7 1995 465
private def X62 : PLift (boxOK 2 2 7 = true) := ⟨box_of XB217.down (qs_split 21 987 465 QS218.down QS219.down)⟩

private def XB220 := ckp1 2 3 1
private def QS221 := ckp2 2 3 1 21 1000
private def QS222 := ckp2 2 3 1 2021 452
private def X63 : PLift (boxOK 2 3 1 = true) := ⟨box_of XB220.down (qs_split 21 1000 452 QS221.down QS222.down)⟩

private def XB223 := ckp1 2 3 2
private def QS224 := ckp2 2 3 2 21 1000
private def QS225 := ckp2 2 3 2 2021 452
private def X64 : PLift (boxOK 2 3 2 = true) := ⟨box_of XB223.down (qs_split 21 1000 452 QS224.down QS225.down)⟩

private def XB226 := ckp1 2 3 3
private def QS227 := ckp2 2 3 3 21 1000
private def QS228 := ckp2 2 3 3 2021 452
private def X65 : PLift (boxOK 2 3 3 = true) := ⟨box_of XB226.down (qs_split 21 1000 452 QS227.down QS228.down)⟩

private def XB229 := ckp1 2 3 4
private def QS230 := ckp2 2 3 4 21 1000
private def QS231 := ckp2 2 3 4 2021 452
private def X66 : PLift (boxOK 2 3 4 = true) := ⟨box_of XB229.down (qs_split 21 1000 452 QS230.down QS231.down)⟩

private def XB232 := ckp1 2 3 5
private def QS233 := ckp2 2 3 5 21 1000
private def QS234 := ckp2 2 3 5 2021 452
private def X67 : PLift (boxOK 2 3 5 = true) := ⟨box_of XB232.down (qs_split 21 1000 452 QS233.down QS234.down)⟩

private def XB235 := ckp1 2 3 6
private def QS236 := ckp2 2 3 6 21 1000
private def QS237 := ckp2 2 3 6 2021 452
private def X68 : PLift (boxOK 2 3 6 = true) := ⟨box_of XB235.down (qs_split 21 1000 452 QS236.down QS237.down)⟩

private def XB238 := ckp1 2 4 1
private def QS239 := ckp2 2 4 1 21 1
private def C240 := ckp5 2 4 1 1
private def C241 := ckp5 2 4 1 2
private def C242 := ckp5 2 4 1 3
private def C243 := ckp5 2 4 1 4
private def C244 := ckp5 2 4 1 5
private def C245 := ckp5 2 4 1 6
private def C246 := ckp5 2 4 1 7
private def C247 := ckp5 2 4 1 8
private lemma QH248 : qsR 2 4 1 23 1 = true := by
  have hE : ∀ e ∈ 𝒦           1 8, caseOK 2 4 1 23 e = true := by
    intro e he
    rw [𝒢                ] at he
    obtain ⟨h1, h2⟩ := he
    interval_cases e
    exacts [C240.down, C241.down, C242.down, C243.down, C244.down, C245.down, C246.down, C247.down]
  show (smallDiv 23 || (𝒦           1 8).all (fun e => caseOK 2 4 1 23 e)) && true = true
  rw [𝒪.mpr                hE]
  simp

private def QS249 := ckp2 2 4 1 25 1000
private def QS250 := ckp2 2 4 1 2025 450
private def X69 : PLift (boxOK 2 4 1 = true) := ⟨box_of XB238.down (qs_split 21 1 1451 QS239.down (qs_split 23 1 1450 QH248 (qs_split 25 1000 450 QS249.down QS250.down)))⟩

private def XB251 := ckp1 2 4 2
private def QS252 := ckp2 2 4 2 21 14
private def QS253 := ckp2 2 4 2 49 1000
private def QS254 := ckp2 2 4 2 2049 438
private def X70 : PLift (boxOK 2 4 2 = true) := ⟨box_of XB251.down (qs_split 21 14 1438 QS252.down (qs_split 49 1000 438 QS253.down QS254.down))⟩

private def XB255 := ckp1 2 4 3
private def QS256 := ckp2 2 4 3 21 739
private def QS257 := ckp2 2 4 3 1499 713
private def X71 : PLift (boxOK 2 4 3 = true) := ⟨box_of XB255.down (qs_split 21 739 713 QS256.down QS257.down)⟩

private def XB258 := ckp1 2 4 4
private def QS259 := ckp2 2 4 4 21 790
private def QS260 := ckp2 2 4 4 1601 662
private def X72 : PLift (boxOK 2 4 4 = true) := ⟨box_of XB258.down (qs_split 21 790 662 QS259.down QS260.down)⟩

private def XB261 := ckp1 2 4 5
private def QS262 := ckp2 2 4 5 21 1000
private def QS263 := ckp2 2 4 5 2021 452
private def X73 : PLift (boxOK 2 4 5 = true) := ⟨box_of XB261.down (qs_split 21 1000 452 QS262.down QS263.down)⟩

private def XB264 := ckp1 2 4 6
private def QS265 := ckp2 2 4 6 21 1000
private def QS266 := ckp2 2 4 6 2021 452
private def X74 : PLift (boxOK 2 4 6 = true) := ⟨box_of XB264.down (qs_split 21 1000 452 QS265.down QS266.down)⟩

private def XB267 := ckp1 2 5 1
private def QS268 := ckp2 2 5 1 21 1000
private def QS269 := ckp2 2 5 1 2021 452
private def X75 : PLift (boxOK 2 5 1 = true) := ⟨box_of XB267.down (qs_split 21 1000 452 QS268.down QS269.down)⟩

private def XB270 := ckp1 2 5 2
private def QS271 := ckp2 2 5 2 21 1000
private def QS272 := ckp2 2 5 2 2021 452
private def X76 : PLift (boxOK 2 5 2 = true) := ⟨box_of XB270.down (qs_split 21 1000 452 QS271.down QS272.down)⟩

private def XB273 := ckp1 2 5 3
private def QS274 := ckp2 2 5 3 21 1000
private def QS275 := ckp2 2 5 3 2021 452
private def X77 : PLift (boxOK 2 5 3 = true) := ⟨box_of XB273.down (qs_split 21 1000 452 QS274.down QS275.down)⟩

private def XB276 := ckp1 2 5 4
private def QS277 := ckp2 2 5 4 21 1000
private def QS278 := ckp2 2 5 4 2021 452
private def X78 : PLift (boxOK 2 5 4 = true) := ⟨box_of XB276.down (qs_split 21 1000 452 QS277.down QS278.down)⟩

private def XB279 := ckp1 2 5 5
private def QS280 := ckp2 2 5 5 21 1000
private def QS281 := ckp2 2 5 5 2021 452
private def X79 : PLift (boxOK 2 5 5 = true) := ⟨box_of XB279.down (qs_split 21 1000 452 QS280.down QS281.down)⟩

private def XB282 := ckp1 2 6 1
private def QS283 := ckp2 2 6 1 21 611
private def QS284 := ckp2 2 6 1 1243 841
private def X80 : PLift (boxOK 2 6 1 = true) := ⟨box_of XB282.down (qs_split 21 611 841 QS283.down QS284.down)⟩

private def XB285 := ckp1 2 6 2
private def QS286 := ckp2 2 6 2 21 766
private def QS287 := ckp2 2 6 2 1553 686
private def X81 : PLift (boxOK 2 6 2 = true) := ⟨box_of XB285.down (qs_split 21 766 686 QS286.down QS287.down)⟩

private def XB288 := ckp1 2 6 3
private def QS289 := ckp2 2 6 3 21 930
private def QS290 := ckp2 2 6 3 1881 522
private def X82 : PLift (boxOK 2 6 3 = true) := ⟨box_of XB288.down (qs_split 21 930 522 QS289.down QS290.down)⟩

private def XB291 := ckp1 2 6 4
private def QS292 := ckp2 2 6 4 21 999
private def QS293 := ckp2 2 6 4 2019 453
private def X83 : PLift (boxOK 2 6 4 = true) := ⟨box_of XB291.down (qs_split 21 999 453 QS292.down QS293.down)⟩

private def XB294 := ckp1 2 7 1
private def QS295 := ckp2 2 7 1 21 1000
private def QS296 := ckp2 2 7 1 2021 452
private def X84 : PLift (boxOK 2 7 1 = true) := ⟨box_of XB294.down (qs_split 21 1000 452 QS295.down QS296.down)⟩

private def XB297 := ckp1 2 7 2
private def QS298 := ckp2 2 7 2 21 1000
private def QS299 := ckp2 2 7 2 2021 452
private def X85 : PLift (boxOK 2 7 2 = true) := ⟨box_of XB297.down (qs_split 21 1000 452 QS298.down QS299.down)⟩

private def XB300 := ckp1 2 7 3
private def QS301 := ckp2 2 7 3 21 1000
private def QS302 := ckp2 2 7 3 2021 452
private def X86 : PLift (boxOK 2 7 3 = true) := ⟨box_of XB300.down (qs_split 21 1000 452 QS301.down QS302.down)⟩

private def XB303 := ckp1 2 8 1
private def QS304 := ckp2 2 8 1 21 883
private def QS305 := ckp2 2 8 1 1787 569
private def X87 : PLift (boxOK 2 8 1 = true) := ⟨box_of XB303.down (qs_split 21 883 569 QS304.down QS305.down)⟩

private def XB306 := ckp1 2 8 2
private def QS307 := ckp2 2 8 2 21 997
private def QS308 := ckp2 2 8 2 2015 455
private def X88 : PLift (boxOK 2 8 2 = true) := ⟨box_of XB306.down (qs_split 21 997 455 QS307.down QS308.down)⟩

private def XB309 := ckp1 2 9 1
private def QS310 := ckp2 2 9 1 21 1000
private def QS311 := ckp2 2 9 1 2021 452
private def X89 : PLift (boxOK 2 9 1 = true) := ⟨box_of XB309.down (qs_split 21 1000 452 QS310.down QS311.down)⟩

private def XB312 := ckp1 3 1 1
private def QS313 := ckp2 3 1 1 21 1000
private def QS314 := ckp2 3 1 1 2021 452
private def X90 : PLift (boxOK 3 1 1 = true) := ⟨box_of XB312.down (qs_split 21 1000 452 QS313.down QS314.down)⟩

private def XB315 := ckp1 3 1 2
private def QS316 := ckp2 3 1 2 21 1000
private def QS317 := ckp2 3 1 2 2021 452
private def X91 : PLift (boxOK 3 1 2 = true) := ⟨box_of XB315.down (qs_split 21 1000 452 QS316.down QS317.down)⟩

private def XB318 := ckp1 3 1 3
private def QS319 := ckp2 3 1 3 21 1000
private def QS320 := ckp2 3 1 3 2021 452
private def X92 : PLift (boxOK 3 1 3 = true) := ⟨box_of XB318.down (qs_split 21 1000 452 QS319.down QS320.down)⟩

private def XB321 := ckp1 3 1 4
private def QS322 := ckp2 3 1 4 21 1000
private def QS323 := ckp2 3 1 4 2021 452
private def X93 : PLift (boxOK 3 1 4 = true) := ⟨box_of XB321.down (qs_split 21 1000 452 QS322.down QS323.down)⟩

private def XB324 := ckp1 3 1 5
private def QS325 := ckp2 3 1 5 21 1000
private def QS326 := ckp2 3 1 5 2021 452
private def X94 : PLift (boxOK 3 1 5 = true) := ⟨box_of XB324.down (qs_split 21 1000 452 QS325.down QS326.down)⟩

private def XB327 := ckp1 3 1 6
private def QS328 := ckp2 3 1 6 21 1000
private def QS329 := ckp2 3 1 6 2021 452
private def X95 : PLift (boxOK 3 1 6 = true) := ⟨box_of XB327.down (qs_split 21 1000 452 QS328.down QS329.down)⟩

private def XB330 := ckp1 3 1 7
private def QS331 := ckp2 3 1 7 21 1000
private def QS332 := ckp2 3 1 7 2021 452
private def X96 : PLift (boxOK 3 1 7 = true) := ⟨box_of XB330.down (qs_split 21 1000 452 QS331.down QS332.down)⟩

private def XB333 := ckp1 3 1 8
private def QS334 := ckp2 3 1 8 21 1000
private def QS335 := ckp2 3 1 8 2021 452
private def X97 : PLift (boxOK 3 1 8 = true) := ⟨box_of XB333.down (qs_split 21 1000 452 QS334.down QS335.down)⟩

private def XB336 := ckp1 3 2 1
private def QS337 := ckp2 3 2 1 21 1
private def T338 := ckp3 99986 53 14706900805821 126489600 67995291
private def S339 := ckp4 14706900805821 126489600 67995291 11 31
private def S340 := ckp4 14706900805821 126489600 67995291 3 25
private lemma O341 : gBB 3 25 14706900805821 126489600 67995291 = true :=
  gBB_succ (k := 2) (qloop_seg (gBB 2) 3 14706900805821 126489600 67995291 3 99997 25 S340.down (qloop_seg (gBB 2) 3 14706900805821 126489600 67995291 11 99986 31 S339.down T338.down))

private def C342 := ckp5 3 2 1 2
private def C343 := ckp5 3 2 1 3
private def C344 := ckp5 3 2 1 4
private def C345 := ckp5 3 2 1 5
private def C346 := ckp5 3 2 1 6
private def C347 := ckp5 3 2 1 7
private def C348 := ckp5 3 2 1 8
private lemma QH349 : qsR 3 2 1 23 1 = true := by
  have hE : ∀ e ∈ 𝒦           1 8, caseOK 3 2 1 23 e = true := by
    intro e he
    rw [𝒢                ] at he
    obtain ⟨h1, h2⟩ := he
    interval_cases e
    exacts [(caseOK_of (q := 23) (e := 1) (by norm_num [PF]) O341), C342.down, C343.down, C344.down, C345.down, C346.down, C347.down, C348.down]
  show (smallDiv 23 || (𝒦           1 8).all (fun e => caseOK 3 2 1 23 e)) && true = true
  rw [𝒪.mpr                hE]
  simp

private def QS350 := ckp2 3 2 1 25 1000
private def QS351 := ckp2 3 2 1 2025 450
private def X98 : PLift (boxOK 3 2 1 = true) := ⟨box_of XB336.down (qs_split 21 1 1451 QS337.down (qs_split 23 1 1450 QH349 (qs_split 25 1000 450 QS350.down QS351.down)))⟩

private def XB352 := ckp1 3 2 2
private def QS353 := ckp2 3 2 2 21 1
private def T354 := ckp3 99984 57 865111812107 2157350400 1155919947
private def S355 := ckp4 865111812107 2157350400 1155919947 13 31
private def S356 := ckp4 865111812107 2157350400 1155919947 3 25
private lemma O357 : gBB 3 25 865111812107 2157350400 1155919947 = true :=
  gBB_succ (k := 2) (qloop_seg (gBB 2) 3 865111812107 2157350400 1155919947 3 99997 25 S356.down (qloop_seg (gBB 2) 3 865111812107 2157350400 1155919947 13 99984 31 S355.down T354.down))

private def C358 := ckp5 3 2 2 2
private def C359 := ckp5 3 2 2 3
private def C360 := ckp5 3 2 2 4
private def C361 := ckp5 3 2 2 5
private def C362 := ckp5 3 2 2 6
private def C363 := ckp5 3 2 2 7
private def C364 := ckp5 3 2 2 8
private lemma QH365 : qsR 3 2 2 23 1 = true := by
  have hE : ∀ e ∈ 𝒦           1 8, caseOK 3 2 2 23 e = true := by
    intro e he
    rw [𝒢                ] at he
    obtain ⟨h1, h2⟩ := he
    interval_cases e
    exacts [(caseOK_of (q := 23) (e := 1) (by norm_num [PF]) O357), C358.down, C359.down, C360.down, C361.down, C362.down, C363.down, C364.down]
  show (smallDiv 23 || (𝒦           1 8).all (fun e => caseOK 3 2 2 23 e)) && true = true
  rw [𝒪.mpr                hE]
  simp

private def QS366 := ckp2 3 2 2 25 1000
private def QS367 := ckp2 3 2 2 2025 450
private def X99 : PLift (boxOK 3 2 2 = true) := ⟨box_of XB352.down (qs_split 21 1 1451 QS353.down (qs_split 23 1 1450 QH365 (qs_split 25 1000 450 QS366.down QS367.down)))⟩

private def XB368 := ckp1 3 2 3
private def QS369 := ckp2 3 2 3 21 350
private def QS370 := ckp2 3 2 3 721 1000
private def QS371 := ckp2 3 2 3 2721 102
private def X100 : PLift (boxOK 3 2 3 = true) := ⟨box_of XB368.down (qs_split 21 350 1102 QS369.down (qs_split 721 1000 102 QS370.down QS371.down))⟩

private def XB372 := ckp1 3 2 4
private def QS373 := ckp2 3 2 4 21 382
private def QS374 := ckp2 3 2 4 785 1000
private def QS375 := ckp2 3 2 4 2785 70
private def X101 : PLift (boxOK 3 2 4 = true) := ⟨box_of XB372.down (qs_split 21 382 1070 QS373.down (qs_split 785 1000 70 QS374.down QS375.down))⟩

private def XB376 := ckp1 3 2 5
private def QS377 := ckp2 3 2 5 21 1000
private def QS378 := ckp2 3 2 5 2021 452
private def X102 : PLift (boxOK 3 2 5 = true) := ⟨box_of XB376.down (qs_split 21 1000 452 QS377.down QS378.down)⟩

private def XB379 := ckp1 3 2 6
private def QS380 := ckp2 3 2 6 21 903
private def QS381 := ckp2 3 2 6 1827 549
private def X103 : PLift (boxOK 3 2 6 = true) := ⟨box_of XB379.down (qs_split 21 903 549 QS380.down QS381.down)⟩

private def XB382 := ckp1 3 2 7
private def QS383 := ckp2 3 2 7 21 999
private def QS384 := ckp2 3 2 7 2019 453
private def X104 : PLift (boxOK 3 2 7 = true) := ⟨box_of XB382.down (qs_split 21 999 453 QS383.down QS384.down)⟩

private def XB385 := ckp1 3 3 1
private def QS386 := ckp2 3 3 1 21 1000
private def QS387 := ckp2 3 3 1 2021 452
private def X105 : PLift (boxOK 3 3 1 = true) := ⟨box_of XB385.down (qs_split 21 1000 452 QS386.down QS387.down)⟩

private def XB388 := ckp1 3 3 2
private def QS389 := ckp2 3 3 2 21 1000
private def QS390 := ckp2 3 3 2 2021 452
private def X106 : PLift (boxOK 3 3 2 = true) := ⟨box_of XB388.down (qs_split 21 1000 452 QS389.down QS390.down)⟩

private def XB391 := ckp1 3 3 3
private def QS392 := ckp2 3 3 3 21 1000
private def QS393 := ckp2 3 3 3 2021 452
private def X107 : PLift (boxOK 3 3 3 = true) := ⟨box_of XB391.down (qs_split 21 1000 452 QS392.down QS393.down)⟩

private def XB394 := ckp1 3 3 4
private def QS395 := ckp2 3 3 4 21 1000
private def QS396 := ckp2 3 3 4 2021 452
private def X108 : PLift (boxOK 3 3 4 = true) := ⟨box_of XB394.down (qs_split 21 1000 452 QS395.down QS396.down)⟩

private def XB397 := ckp1 3 3 5
private def QS398 := ckp2 3 3 5 21 1000
private def QS399 := ckp2 3 3 5 2021 452
private def X109 : PLift (boxOK 3 3 5 = true) := ⟨box_of XB397.down (qs_split 21 1000 452 QS398.down QS399.down)⟩

private def XB400 := ckp1 3 3 6
private def QS401 := ckp2 3 3 6 21 1000
private def QS402 := ckp2 3 3 6 2021 452
private def X110 : PLift (boxOK 3 3 6 = true) := ⟨box_of XB400.down (qs_split 21 1000 452 QS401.down QS402.down)⟩

private def XB403 := ckp1 3 4 1
private def QS404 := ckp2 3 4 1 21 1
private def C405 := ckp5 3 4 1 1
private def C406 := ckp5 3 4 1 2
private def C407 := ckp5 3 4 1 3
private def C408 := ckp5 3 4 1 4
private def C409 := ckp5 3 4 1 5
private def C410 := ckp5 3 4 1 6
private def C411 := ckp5 3 4 1 7
private def C412 := ckp5 3 4 1 8
private lemma QH413 : qsR 3 4 1 23 1 = true := by
  have hE : ∀ e ∈ 𝒦           1 8, caseOK 3 4 1 23 e = true := by
    intro e he
    rw [𝒢                ] at he
    obtain ⟨h1, h2⟩ := he
    interval_cases e
    exacts [C405.down, C406.down, C407.down, C408.down, C409.down, C410.down, C411.down, C412.down]
  show (smallDiv 23 || (𝒦           1 8).all (fun e => caseOK 3 4 1 23 e)) && true = true
  rw [𝒪.mpr                hE]
  simp

private def QS414 := ckp2 3 4 1 25 1000
private def QS415 := ckp2 3 4 1 2025 450
private def X111 : PLift (boxOK 3 4 1 = true) := ⟨box_of XB403.down (qs_split 21 1 1451 QS404.down (qs_split 23 1 1450 QH413 (qs_split 25 1000 450 QS414.down QS415.down)))⟩

private def XB416 := ckp1 3 4 2
private def QS417 := ckp2 3 4 2 21 273
private def QS418 := ckp2 3 4 2 567 1000
private def QS419 := ckp2 3 4 2 2567 179
private def X112 : PLift (boxOK 3 4 2 = true) := ⟨box_of XB416.down (qs_split 21 273 1179 QS417.down (qs_split 567 1000 179 QS418.down QS419.down))⟩

private def XB420 := ckp1 3 4 3
private def QS421 := ckp2 3 4 3 21 830
private def QS422 := ckp2 3 4 3 1681 622
private def X113 : PLift (boxOK 3 4 3 = true) := ⟨box_of XB420.down (qs_split 21 830 622 QS421.down QS422.down)⟩

private def XB423 := ckp1 3 4 4
private def QS424 := ckp2 3 4 4 21 830
private def QS425 := ckp2 3 4 4 1681 622
private def X114 : PLift (boxOK 3 4 4 = true) := ⟨box_of XB423.down (qs_split 21 830 622 QS424.down QS425.down)⟩

private def XB426 := ckp1 3 4 5
private def QS427 := ckp2 3 4 5 21 1000
private def QS428 := ckp2 3 4 5 2021 452
private def X115 : PLift (boxOK 3 4 5 = true) := ⟨box_of XB426.down (qs_split 21 1000 452 QS427.down QS428.down)⟩

private def XB429 := ckp1 3 5 1
private def QS430 := ckp2 3 5 1 21 1000
private def QS431 := ckp2 3 5 1 2021 452
private def X116 : PLift (boxOK 3 5 1 = true) := ⟨box_of XB429.down (qs_split 21 1000 452 QS430.down QS431.down)⟩

private def XB432 := ckp1 3 5 2
private def QS433 := ckp2 3 5 2 21 1000
private def QS434 := ckp2 3 5 2 2021 452
private def X117 : PLift (boxOK 3 5 2 = true) := ⟨box_of XB432.down (qs_split 21 1000 452 QS433.down QS434.down)⟩

private def XB435 := ckp1 3 5 3
private def QS436 := ckp2 3 5 3 21 1000
private def QS437 := ckp2 3 5 3 2021 452
private def X118 : PLift (boxOK 3 5 3 = true) := ⟨box_of XB435.down (qs_split 21 1000 452 QS436.down QS437.down)⟩

private def XB438 := ckp1 3 5 4
private def QS439 := ckp2 3 5 4 21 1000
private def QS440 := ckp2 3 5 4 2021 452
private def X119 : PLift (boxOK 3 5 4 = true) := ⟨box_of XB438.down (qs_split 21 1000 452 QS439.down QS440.down)⟩

private def XB441 := ckp1 3 6 1
private def QS442 := ckp2 3 6 1 21 673
private def QS443 := ckp2 3 6 1 1367 779
private def X120 : PLift (boxOK 3 6 1 = true) := ⟨box_of XB441.down (qs_split 21 673 779 QS442.down QS443.down)⟩

private def XB444 := ckp1 3 6 2
private def QS445 := ckp2 3 6 2 21 798
private def QS446 := ckp2 3 6 2 1617 654
private def X121 : PLift (boxOK 3 6 2 = true) := ⟨box_of XB444.down (qs_split 21 798 654 QS445.down QS446.down)⟩

private def XB447 := ckp1 3 6 3
private def QS448 := ckp2 3 6 3 21 997
private def QS449 := ckp2 3 6 3 2015 455
private def X122 : PLift (boxOK 3 6 3 = true) := ⟨box_of XB447.down (qs_split 21 997 455 QS448.down QS449.down)⟩

private def XB450 := ckp1 3 7 1
private def QS451 := ckp2 3 7 1 21 1000
private def QS452 := ckp2 3 7 1 2021 452
private def X123 : PLift (boxOK 3 7 1 = true) := ⟨box_of XB450.down (qs_split 21 1000 452 QS451.down QS452.down)⟩

private def XB453 := ckp1 3 7 2
private def QS454 := ckp2 3 7 2 21 1000
private def QS455 := ckp2 3 7 2 2021 452
private def X124 : PLift (boxOK 3 7 2 = true) := ⟨box_of XB453.down (qs_split 21 1000 452 QS454.down QS455.down)⟩

private def XB456 := ckp1 3 8 1
private def QS457 := ckp2 3 8 1 21 984
private def QS458 := ckp2 3 8 1 1989 468
private def X125 : PLift (boxOK 3 8 1 = true) := ⟨box_of XB456.down (qs_split 21 984 468 QS457.down QS458.down)⟩

private def XB459 := ckp1 4 1 1
private def QS460 := ckp2 4 1 1 21 1000
private def QS461 := ckp2 4 1 1 2021 452
private def X126 : PLift (boxOK 4 1 1 = true) := ⟨box_of XB459.down (qs_split 21 1000 452 QS460.down QS461.down)⟩

private def XB462 := ckp1 4 1 2
private def QS463 := ckp2 4 1 2 21 1000
private def QS464 := ckp2 4 1 2 2021 452
private def X127 : PLift (boxOK 4 1 2 = true) := ⟨box_of XB462.down (qs_split 21 1000 452 QS463.down QS464.down)⟩

private def XB465 := ckp1 4 1 3
private def QS466 := ckp2 4 1 3 21 1000
private def QS467 := ckp2 4 1 3 2021 452
private def X128 : PLift (boxOK 4 1 3 = true) := ⟨box_of XB465.down (qs_split 21 1000 452 QS466.down QS467.down)⟩

private def XB468 := ckp1 4 1 4
private def QS469 := ckp2 4 1 4 21 1000
private def QS470 := ckp2 4 1 4 2021 452
private def X129 : PLift (boxOK 4 1 4 = true) := ⟨box_of XB468.down (qs_split 21 1000 452 QS469.down QS470.down)⟩

private def XB471 := ckp1 4 1 5
private def QS472 := ckp2 4 1 5 21 1000
private def QS473 := ckp2 4 1 5 2021 452
private def X130 : PLift (boxOK 4 1 5 = true) := ⟨box_of XB471.down (qs_split 21 1000 452 QS472.down QS473.down)⟩

private def XB474 := ckp1 4 1 6
private def QS475 := ckp2 4 1 6 21 1000
private def QS476 := ckp2 4 1 6 2021 452
private def X131 : PLift (boxOK 4 1 6 = true) := ⟨box_of XB474.down (qs_split 21 1000 452 QS475.down QS476.down)⟩

private def XB477 := ckp1 4 1 7
private def QS478 := ckp2 4 1 7 21 1000
private def QS479 := ckp2 4 1 7 2021 452
private def X132 : PLift (boxOK 4 1 7 = true) := ⟨box_of XB477.down (qs_split 21 1000 452 QS478.down QS479.down)⟩

private def XB480 := ckp1 4 2 1
private def QS481 := ckp2 4 2 1 21 1
private def T482 := ckp3 99985 55 2100985829403 885743424 475967037
private def S483 := ckp4 2100985829403 885743424 475967037 12 31
private def S484 := ckp4 2100985829403 885743424 475967037 3 25
private lemma O485 : gBB 3 25 2100985829403 885743424 475967037 = true :=
  gBB_succ (k := 2) (qloop_seg (gBB 2) 3 2100985829403 885743424 475967037 3 99997 25 S484.down (qloop_seg (gBB 2) 3 2100985829403 885743424 475967037 12 99985 31 S483.down T482.down))

private def C486 := ckp5 4 2 1 2
private def C487 := ckp5 4 2 1 3
private def C488 := ckp5 4 2 1 4
private def C489 := ckp5 4 2 1 5
private def C490 := ckp5 4 2 1 6
private def C491 := ckp5 4 2 1 7
private def C492 := ckp5 4 2 1 8
private lemma QH493 : qsR 4 2 1 23 1 = true := by
  have hE : ∀ e ∈ 𝒦           1 8, caseOK 4 2 1 23 e = true := by
    intro e he
    rw [𝒢                ] at he
    obtain ⟨h1, h2⟩ := he
    interval_cases e
    exacts [(caseOK_of (q := 23) (e := 1) (by norm_num [PF]) O485), C486.down, C487.down, C488.down, C489.down, C490.down, C491.down, C492.down]
  show (smallDiv 23 || (𝒦           1 8).all (fun e => caseOK 4 2 1 23 e)) && true = true
  rw [𝒪.mpr                hE]
  simp

private def QS494 := ckp2 4 2 1 25 1000
private def QS495 := ckp2 4 2 1 2025 450
private def X133 : PLift (boxOK 4 2 1 = true) := ⟨box_of XB480.down (qs_split 21 1 1451 QS481.down (qs_split 23 1 1450 QH493 (qs_split 25 1000 450 QS494.down QS495.down)))⟩

private def XB496 := ckp1 4 2 2
private def QS497 := ckp2 4 2 2 21 1
private def T498 := ckp3 99984 57 123587401729 15106846176 8091439629
private def S499 := ckp4 123587401729 15106846176 8091439629 10 37
private def S500 := ckp4 123587401729 15106846176 8091439629 6 25
private lemma O501 : gBB 3 25 123587401729 15106846176 8091439629 = true :=
  gBB_succ (k := 2) (qloop_seg (gBB 2) 3 123587401729 15106846176 8091439629 6 99994 25 S500.down (qloop_seg (gBB 2) 3 123587401729 15106846176 8091439629 10 99984 37 S499.down T498.down))

private def C502 := ckp5 4 2 2 2
private def C503 := ckp5 4 2 2 3
private def C504 := ckp5 4 2 2 4
private def C505 := ckp5 4 2 2 5
private def C506 := ckp5 4 2 2 6
private def C507 := ckp5 4 2 2 7
private def C508 := ckp5 4 2 2 8
private lemma QH509 : qsR 4 2 2 23 1 = true := by
  have hE : ∀ e ∈ 𝒦           1 8, caseOK 4 2 2 23 e = true := by
    intro e he
    rw [𝒢                ] at he
    obtain ⟨h1, h2⟩ := he
    interval_cases e
    exacts [(caseOK_of (q := 23) (e := 1) (by norm_num [PF]) O501), C502.down, C503.down, C504.down, C505.down, C506.down, C507.down, C508.down]
  show (smallDiv 23 || (𝒦           1 8).all (fun e => caseOK 4 2 2 23 e)) && true = true
  rw [𝒪.mpr                hE]
  simp

private def QS510 := ckp2 4 2 2 25 1000
private def QS511 := ckp2 4 2 2 2025 450
private def X134 : PLift (boxOK 4 2 2 = true) := ⟨box_of XB496.down (qs_split 21 1 1451 QS497.down (qs_split 23 1 1450 QH509 (qs_split 25 1000 450 QS510.down QS511.down)))⟩

private def XB512 := ckp1 4 2 3
private def QS513 := ckp2 4 2 3 21 589
private def QS514 := ckp2 4 2 3 1199 863
private def X135 : PLift (boxOK 4 2 3 = true) := ⟨box_of XB512.down (qs_split 21 589 863 QS513.down QS514.down)⟩

private def XB515 := ckp1 4 2 4
private def QS516 := ckp2 4 2 4 21 607
private def QS517 := ckp2 4 2 4 1235 845
private def X136 : PLift (boxOK 4 2 4 = true) := ⟨box_of XB515.down (qs_split 21 607 845 QS516.down QS517.down)⟩

private def XB518 := ckp1 4 2 5
private def QS519 := ckp2 4 2 5 21 1000
private def QS520 := ckp2 4 2 5 2021 452
private def X137 : PLift (boxOK 4 2 5 = true) := ⟨box_of XB518.down (qs_split 21 1000 452 QS519.down QS520.down)⟩

private def XB521 := ckp1 4 2 6
private def QS522 := ckp2 4 2 6 21 996
private def QS523 := ckp2 4 2 6 2013 456
private def X138 : PLift (boxOK 4 2 6 = true) := ⟨box_of XB521.down (qs_split 21 996 456 QS522.down QS523.down)⟩

private def XB524 := ckp1 4 3 1
private def QS525 := ckp2 4 3 1 21 1000
private def QS526 := ckp2 4 3 1 2021 452
private def X139 : PLift (boxOK 4 3 1 = true) := ⟨box_of XB524.down (qs_split 21 1000 452 QS525.down QS526.down)⟩

private def XB527 := ckp1 4 3 2
private def QS528 := ckp2 4 3 2 21 1000
private def QS529 := ckp2 4 3 2 2021 452
private def X140 : PLift (boxOK 4 3 2 = true) := ⟨box_of XB527.down (qs_split 21 1000 452 QS528.down QS529.down)⟩

private def XB530 := ckp1 4 3 3
private def QS531 := ckp2 4 3 3 21 1000
private def QS532 := ckp2 4 3 3 2021 452
private def X141 : PLift (boxOK 4 3 3 = true) := ⟨box_of XB530.down (qs_split 21 1000 452 QS531.down QS532.down)⟩

private def XB533 := ckp1 4 3 4
private def QS534 := ckp2 4 3 4 21 1000
private def QS535 := ckp2 4 3 4 2021 452
private def X142 : PLift (boxOK 4 3 4 = true) := ⟨box_of XB533.down (qs_split 21 1000 452 QS534.down QS535.down)⟩

private def XB536 := ckp1 4 3 5
private def QS537 := ckp2 4 3 5 21 1000
private def QS538 := ckp2 4 3 5 2021 452
private def X143 : PLift (boxOK 4 3 5 = true) := ⟨box_of XB536.down (qs_split 21 1000 452 QS537.down QS538.down)⟩

private def XB539 := ckp1 4 4 1
private def QS540 := ckp2 4 4 1 21 271
private def QS541 := ckp2 4 4 1 563 1000
private def QS542 := ckp2 4 4 1 2563 181
private def X144 : PLift (boxOK 4 4 1 = true) := ⟨box_of XB539.down (qs_split 21 271 1181 QS540.down (qs_split 563 1000 181 QS541.down QS542.down))⟩

private def XB543 := ckp1 4 4 2
private def QS544 := ckp2 4 4 2 21 488
private def QS545 := ckp2 4 4 2 997 964
private def X145 : PLift (boxOK 4 4 2 = true) := ⟨box_of XB543.down (qs_split 21 488 964 QS544.down QS545.down)⟩

private def XB546 := ckp1 4 4 3
private def QS547 := ckp2 4 4 3 21 883
private def QS548 := ckp2 4 4 3 1787 569
private def X146 : PLift (boxOK 4 4 3 = true) := ⟨box_of XB546.down (qs_split 21 883 569 QS547.down QS548.down)⟩

private def XB549 := ckp1 4 4 4
private def QS550 := ckp2 4 4 4 21 988
private def QS551 := ckp2 4 4 4 1997 464
private def X147 : PLift (boxOK 4 4 4 = true) := ⟨box_of XB549.down (qs_split 21 988 464 QS550.down QS551.down)⟩

private def XB552 := ckp1 4 5 1
private def QS553 := ckp2 4 5 1 21 1000
private def QS554 := ckp2 4 5 1 2021 452
private def X148 : PLift (boxOK 4 5 1 = true) := ⟨box_of XB552.down (qs_split 21 1000 452 QS553.down QS554.down)⟩

private def XB555 := ckp1 4 5 2
private def QS556 := ckp2 4 5 2 21 1000
private def QS557 := ckp2 4 5 2 2021 452
private def X149 : PLift (boxOK 4 5 2 = true) := ⟨box_of XB555.down (qs_split 21 1000 452 QS556.down QS557.down)⟩

private def XB558 := ckp1 4 5 3
private def QS559 := ckp2 4 5 3 21 1000
private def QS560 := ckp2 4 5 3 2021 452
private def X150 : PLift (boxOK 4 5 3 = true) := ⟨box_of XB558.down (qs_split 21 1000 452 QS559.down QS560.down)⟩

private def XB561 := ckp1 4 6 1
private def QS562 := ckp2 4 6 1 21 820
private def QS563 := ckp2 4 6 1 1661 632
private def X151 : PLift (boxOK 4 6 1 = true) := ⟨box_of XB561.down (qs_split 21 820 632 QS562.down QS563.down)⟩

private def XB564 := ckp1 4 6 2
private def QS565 := ckp2 4 6 2 21 973
private def QS566 := ckp2 4 6 2 1967 479
private def X152 : PLift (boxOK 4 6 2 = true) := ⟨box_of XB564.down (qs_split 21 973 479 QS565.down QS566.down)⟩

private def XB567 := ckp1 4 7 1
private def QS568 := ckp2 4 7 1 21 1000
private def QS569 := ckp2 4 7 1 2021 452
private def X153 : PLift (boxOK 4 7 1 = true) := ⟨box_of XB567.down (qs_split 21 1000 452 QS568.down QS569.down)⟩

private def XB570 := ckp1 4 8 1
private def QS571 := ckp2 4 8 1 21 1000
private def QS572 := ckp2 4 8 1 2021 452
private def X154 : PLift (boxOK 4 8 1 = true) := ⟨box_of XB570.down (qs_split 21 1000 452 QS571.down QS572.down)⟩

private def XB573 := ckp1 5 1 1
private def QS574 := ckp2 5 1 1 21 1000
private def QS575 := ckp2 5 1 1 2021 452
private def X155 : PLift (boxOK 5 1 1 = true) := ⟨box_of XB573.down (qs_split 21 1000 452 QS574.down QS575.down)⟩

private def XB576 := ckp1 5 1 2
private def QS577 := ckp2 5 1 2 21 1000
private def QS578 := ckp2 5 1 2 2021 452
private def X156 : PLift (boxOK 5 1 2 = true) := ⟨box_of XB576.down (qs_split 21 1000 452 QS577.down QS578.down)⟩

private def XB579 := ckp1 5 1 3
private def QS580 := ckp2 5 1 3 21 1000
private def QS581 := ckp2 5 1 3 2021 452
private def X157 : PLift (boxOK 5 1 3 = true) := ⟨box_of XB579.down (qs_split 21 1000 452 QS580.down QS581.down)⟩

private def XB582 := ckp1 5 1 4
private def QS583 := ckp2 5 1 4 21 1000
private def QS584 := ckp2 5 1 4 2021 452
private def X158 : PLift (boxOK 5 1 4 = true) := ⟨box_of XB582.down (qs_split 21 1000 452 QS583.down QS584.down)⟩

private def XB585 := ckp1 5 1 5
private def QS586 := ckp2 5 1 5 21 1000
private def QS587 := ckp2 5 1 5 2021 452
private def X159 : PLift (boxOK 5 1 5 = true) := ⟨box_of XB585.down (qs_split 21 1000 452 QS586.down QS587.down)⟩

private def XB588 := ckp1 5 1 6
private def QS589 := ckp2 5 1 6 21 1000
private def QS590 := ckp2 5 1 6 2021 452
private def X160 : PLift (boxOK 5 1 6 = true) := ⟨box_of XB588.down (qs_split 21 1000 452 QS589.down QS590.down)⟩

private def XB591 := ckp1 5 2 1
private def QS592 := ckp2 5 2 1 21 1
private def C593 := ckp5 5 2 1 1
private def C594 := ckp5 5 2 1 2
private def C595 := ckp5 5 2 1 3
private def C596 := ckp5 5 2 1 4
private def C597 := ckp5 5 2 1 5
private def C598 := ckp5 5 2 1 6
private def C599 := ckp5 5 2 1 7
private def C600 := ckp5 5 2 1 8
private lemma QH601 : qsR 5 2 1 23 1 = true := by
  have hE : ∀ e ∈ 𝒦           1 8, caseOK 5 2 1 23 e = true := by
    intro e he
    rw [𝒢                ] at he
    obtain ⟨h1, h2⟩ := he
    interval_cases e
    exacts [C593.down, C594.down, C595.down, C596.down, C597.down, C598.down, C599.down, C600.down]
  show (smallDiv 23 || (𝒦           1 8).all (fun e => caseOK 5 2 1 23 e)) && true = true
  rw [𝒪.mpr                hE]
  simp

private def QS602 := ckp2 5 2 1 25 1000
private def QS603 := ckp2 5 2 1 2025 450
private def X161 : PLift (boxOK 5 2 1 = true) := ⟨box_of XB591.down (qs_split 21 1 1451 QS592.down (qs_split 23 1 1450 QH601 (qs_split 25 1000 450 QS602.down QS603.down)))⟩

private def XB604 := ckp1 5 2 2
private def QS605 := ckp2 5 2 2 21 214
private def QS606 := ckp2 5 2 2 449 1000
private def QS607 := ckp2 5 2 2 2449 238
private def X162 : PLift (boxOK 5 2 2 = true) := ⟨box_of XB604.down (qs_split 21 214 1238 QS605.down (qs_split 449 1000 238 QS606.down QS607.down))⟩

private def XB608 := ckp1 5 2 3
private def QS609 := ckp2 5 2 3 21 792
private def QS610 := ckp2 5 2 3 1605 660
private def X163 : PLift (boxOK 5 2 3 = true) := ⟨box_of XB608.down (qs_split 21 792 660 QS609.down QS610.down)⟩

private def XB611 := ckp1 5 2 4
private def QS612 := ckp2 5 2 4 21 827
private def QS613 := ckp2 5 2 4 1675 625
private def X164 : PLift (boxOK 5 2 4 = true) := ⟨box_of XB611.down (qs_split 21 827 625 QS612.down QS613.down)⟩

private def XB614 := ckp1 5 2 5
private def QS615 := ckp2 5 2 5 21 1000
private def QS616 := ckp2 5 2 5 2021 452
private def X165 : PLift (boxOK 5 2 5 = true) := ⟨box_of XB614.down (qs_split 21 1000 452 QS615.down QS616.down)⟩

private def XB617 := ckp1 5 3 1
private def QS618 := ckp2 5 3 1 21 1000
private def QS619 := ckp2 5 3 1 2021 452
private def X166 : PLift (boxOK 5 3 1 = true) := ⟨box_of XB617.down (qs_split 21 1000 452 QS618.down QS619.down)⟩

private def XB620 := ckp1 5 3 2
private def QS621 := ckp2 5 3 2 21 1000
private def QS622 := ckp2 5 3 2 2021 452
private def X167 : PLift (boxOK 5 3 2 = true) := ⟨box_of XB620.down (qs_split 21 1000 452 QS621.down QS622.down)⟩

private def XB623 := ckp1 5 3 3
private def QS624 := ckp2 5 3 3 21 1000
private def QS625 := ckp2 5 3 3 2021 452
private def X168 : PLift (boxOK 5 3 3 = true) := ⟨box_of XB623.down (qs_split 21 1000 452 QS624.down QS625.down)⟩

private def XB626 := ckp1 5 3 4
private def QS627 := ckp2 5 3 4 21 1000
private def QS628 := ckp2 5 3 4 2021 452
private def X169 : PLift (boxOK 5 3 4 = true) := ⟨box_of XB626.down (qs_split 21 1000 452 QS627.down QS628.down)⟩

private def XB629 := ckp1 5 4 1
private def QS630 := ckp2 5 4 1 21 660
private def QS631 := ckp2 5 4 1 1341 792
private def X170 : PLift (boxOK 5 4 1 = true) := ⟨box_of XB629.down (qs_split 21 660 792 QS630.down QS631.down)⟩

private def XB632 := ckp1 5 4 2
private def QS633 := ckp2 5 4 2 21 795
private def QS634 := ckp2 5 4 2 1611 657
private def X171 : PLift (boxOK 5 4 2 = true) := ⟨box_of XB632.down (qs_split 21 795 657 QS633.down QS634.down)⟩

private def XB635 := ckp1 5 4 3
private def QS636 := ckp2 5 4 3 21 981
private def QS637 := ckp2 5 4 3 1983 471
private def X172 : PLift (boxOK 5 4 3 = true) := ⟨box_of XB635.down (qs_split 21 981 471 QS636.down QS637.down)⟩

private def XB638 := ckp1 5 5 1
private def QS639 := ckp2 5 5 1 21 1000
private def QS640 := ckp2 5 5 1 2021 452
private def X173 : PLift (boxOK 5 5 1 = true) := ⟨box_of XB638.down (qs_split 21 1000 452 QS639.down QS640.down)⟩

private def XB641 := ckp1 5 5 2
private def QS642 := ckp2 5 5 2 21 1000
private def QS643 := ckp2 5 5 2 2021 452
private def X174 : PLift (boxOK 5 5 2 = true) := ⟨box_of XB641.down (qs_split 21 1000 452 QS642.down QS643.down)⟩

private def XB644 := ckp1 5 5 3
private def QS645 := ckp2 5 5 3 21 1000
private def QS646 := ckp2 5 5 3 2021 452
private def X175 : PLift (boxOK 5 5 3 = true) := ⟨box_of XB644.down (qs_split 21 1000 452 QS645.down QS646.down)⟩

private def XB647 := ckp1 5 6 1
private def QS648 := ckp2 5 6 1 21 923
private def QS649 := ckp2 5 6 1 1867 529
private def X176 : PLift (boxOK 5 6 1 = true) := ⟨box_of XB647.down (qs_split 21 923 529 QS648.down QS649.down)⟩

private def XB650 := ckp1 5 6 2
private def QS651 := ckp2 5 6 2 21 999
private def QS652 := ckp2 5 6 2 2019 453
private def X177 : PLift (boxOK 5 6 2 = true) := ⟨box_of XB650.down (qs_split 21 999 453 QS651.down QS652.down)⟩

private def XB653 := ckp1 5 7 1
private def QS654 := ckp2 5 7 1 21 1000
private def QS655 := ckp2 5 7 1 2021 452
private def X178 : PLift (boxOK 5 7 1 = true) := ⟨box_of XB653.down (qs_split 21 1000 452 QS654.down QS655.down)⟩

private def XB656 := ckp1 6 1 1
private def QS657 := ckp2 6 1 1 21 1000
private def QS658 := ckp2 6 1 1 2021 452
private def X179 : PLift (boxOK 6 1 1 = true) := ⟨box_of XB656.down (qs_split 21 1000 452 QS657.down QS658.down)⟩

private def XB659 := ckp1 6 1 2
private def QS660 := ckp2 6 1 2 21 1000
private def QS661 := ckp2 6 1 2 2021 452
private def X180 : PLift (boxOK 6 1 2 = true) := ⟨box_of XB659.down (qs_split 21 1000 452 QS660.down QS661.down)⟩

private def XB662 := ckp1 6 1 3
private def QS663 := ckp2 6 1 3 21 1000
private def QS664 := ckp2 6 1 3 2021 452
private def X181 : PLift (boxOK 6 1 3 = true) := ⟨box_of XB662.down (qs_split 21 1000 452 QS663.down QS664.down)⟩

private def XB665 := ckp1 6 1 4
private def QS666 := ckp2 6 1 4 21 1000
private def QS667 := ckp2 6 1 4 2021 452
private def X182 : PLift (boxOK 6 1 4 = true) := ⟨box_of XB665.down (qs_split 21 1000 452 QS666.down QS667.down)⟩

private def XB668 := ckp1 6 1 5
private def QS669 := ckp2 6 1 5 21 1000
private def QS670 := ckp2 6 1 5 2021 452
private def X183 : PLift (boxOK 6 1 5 = true) := ⟨box_of XB668.down (qs_split 21 1000 452 QS669.down QS670.down)⟩

private def XB671 := ckp1 6 2 1
private def QS672 := ckp2 6 2 1 21 528
private def QS673 := ckp2 6 2 1 1077 924
private def X184 : PLift (boxOK 6 2 1 = true) := ⟨box_of XB671.down (qs_split 21 528 924 QS672.down QS673.down)⟩

private def XB674 := ckp1 6 2 2
private def QS675 := ckp2 6 2 2 21 669
private def QS676 := ckp2 6 2 2 1359 783
private def X185 : PLift (boxOK 6 2 2 = true) := ⟨box_of XB674.down (qs_split 21 669 783 QS675.down QS676.down)⟩

private def XB677 := ckp1 6 2 3
private def QS678 := ckp2 6 2 3 21 875
private def QS679 := ckp2 6 2 3 1771 577
private def X186 : PLift (boxOK 6 2 3 = true) := ⟨box_of XB677.down (qs_split 21 875 577 QS678.down QS679.down)⟩

private def XB680 := ckp1 6 2 4
private def QS681 := ckp2 6 2 4 21 955
private def QS682 := ckp2 6 2 4 1931 497
private def X187 : PLift (boxOK 6 2 4 = true) := ⟨box_of XB680.down (qs_split 21 955 497 QS681.down QS682.down)⟩

private def XB683 := ckp1 6 2 5
private def QS684 := ckp2 6 2 5 21 1000
private def QS685 := ckp2 6 2 5 2021 452
private def X188 : PLift (boxOK 6 2 5 = true) := ⟨box_of XB683.down (qs_split 21 1000 452 QS684.down QS685.down)⟩

private def XB686 := ckp1 6 3 1
private def QS687 := ckp2 6 3 1 21 1000
private def QS688 := ckp2 6 3 1 2021 452
private def X189 : PLift (boxOK 6 3 1 = true) := ⟨box_of XB686.down (qs_split 21 1000 452 QS687.down QS688.down)⟩

private def XB689 := ckp1 6 3 2
private def QS690 := ckp2 6 3 2 21 1000
private def QS691 := ckp2 6 3 2 2021 452
private def X190 : PLift (boxOK 6 3 2 = true) := ⟨box_of XB689.down (qs_split 21 1000 452 QS690.down QS691.down)⟩

private def XB692 := ckp1 6 3 3
private def QS693 := ckp2 6 3 3 21 1000
private def QS694 := ckp2 6 3 3 2021 452
private def X191 : PLift (boxOK 6 3 3 = true) := ⟨box_of XB692.down (qs_split 21 1000 452 QS693.down QS694.down)⟩

private def XB695 := ckp1 6 3 4
private def QS696 := ckp2 6 3 4 21 1000
private def QS697 := ckp2 6 3 4 2021 452
private def X192 : PLift (boxOK 6 3 4 = true) := ⟨box_of XB695.down (qs_split 21 1000 452 QS696.down QS697.down)⟩

private def XB698 := ckp1 6 4 1
private def QS699 := ckp2 6 4 1 21 875
private def QS700 := ckp2 6 4 1 1771 577
private def X193 : PLift (boxOK 6 4 1 = true) := ⟨box_of XB698.down (qs_split 21 875 577 QS699.down QS700.down)⟩

private def XB701 := ckp1 6 4 2
private def QS702 := ckp2 6 4 2 21 910
private def QS703 := ckp2 6 4 2 1841 542
private def X194 : PLift (boxOK 6 4 2 = true) := ⟨box_of XB701.down (qs_split 21 910 542 QS702.down QS703.down)⟩

private def XB704 := ckp1 6 4 3
private def QS705 := ckp2 6 4 3 21 999
private def QS706 := ckp2 6 4 3 2019 453
private def X195 : PLift (boxOK 6 4 3 = true) := ⟨box_of XB704.down (qs_split 21 999 453 QS705.down QS706.down)⟩

private def XB707 := ckp1 6 5 1
private def QS708 := ckp2 6 5 1 21 1000
private def QS709 := ckp2 6 5 1 2021 452
private def X196 : PLift (boxOK 6 5 1 = true) := ⟨box_of XB707.down (qs_split 21 1000 452 QS708.down QS709.down)⟩

private def XB710 := ckp1 6 5 2
private def QS711 := ckp2 6 5 2 21 1000
private def QS712 := ckp2 6 5 2 2021 452
private def X197 : PLift (boxOK 6 5 2 = true) := ⟨box_of XB710.down (qs_split 21 1000 452 QS711.down QS712.down)⟩

private def XB713 := ckp1 6 6 1
private def QS714 := ckp2 6 6 1 21 998
private def QS715 := ckp2 6 6 1 2017 454
private def X198 : PLift (boxOK 6 6 1 = true) := ⟨box_of XB713.down (qs_split 21 998 454 QS714.down QS715.down)⟩

private def XB716 := ckp1 7 1 1
private def QS717 := ckp2 7 1 1 21 1000
private def QS718 := ckp2 7 1 1 2021 452
private def X199 : PLift (boxOK 7 1 1 = true) := ⟨box_of XB716.down (qs_split 21 1000 452 QS717.down QS718.down)⟩

private def XB719 := ckp1 7 1 2
private def QS720 := ckp2 7 1 2 21 1000
private def QS721 := ckp2 7 1 2 2021 452
private def X200 : PLift (boxOK 7 1 2 = true) := ⟨box_of XB719.down (qs_split 21 1000 452 QS720.down QS721.down)⟩

private def XB722 := ckp1 7 1 3
private def QS723 := ckp2 7 1 3 21 1000
private def QS724 := ckp2 7 1 3 2021 452
private def X201 : PLift (boxOK 7 1 3 = true) := ⟨box_of XB722.down (qs_split 21 1000 452 QS723.down QS724.down)⟩

private def XB725 := ckp1 7 1 4
private def QS726 := ckp2 7 1 4 21 1000
private def QS727 := ckp2 7 1 4 2021 452
private def X202 : PLift (boxOK 7 1 4 = true) := ⟨box_of XB725.down (qs_split 21 1000 452 QS726.down QS727.down)⟩

private def XB728 := ckp1 7 1 5
private def QS729 := ckp2 7 1 5 21 1000
private def QS730 := ckp2 7 1 5 2021 452
private def X203 : PLift (boxOK 7 1 5 = true) := ⟨box_of XB728.down (qs_split 21 1000 452 QS729.down QS730.down)⟩

private def XB731 := ckp1 7 2 1
private def QS732 := ckp2 7 2 1 21 445
private def QS733 := ckp2 7 2 1 911 1000
private def QS734 := ckp2 7 2 1 2911 7
private def X204 : PLift (boxOK 7 2 1 = true) := ⟨box_of XB731.down (qs_split 21 445 1007 QS732.down (qs_split 911 1000 7 QS733.down QS734.down))⟩

private def XB735 := ckp1 7 2 2
private def QS736 := ckp2 7 2 2 21 642
private def QS737 := ckp2 7 2 2 1305 810
private def X205 : PLift (boxOK 7 2 2 = true) := ⟨box_of XB735.down (qs_split 21 642 810 QS736.down QS737.down)⟩

private def XB738 := ckp1 7 2 3
private def QS739 := ckp2 7 2 3 21 901
private def QS740 := ckp2 7 2 3 1823 551
private def X206 : PLift (boxOK 7 2 3 = true) := ⟨box_of XB738.down (qs_split 21 901 551 QS739.down QS740.down)⟩

private def XB741 := ckp1 7 2 4
private def QS742 := ckp2 7 2 4 21 997
private def QS743 := ckp2 7 2 4 2015 455
private def X207 : PLift (boxOK 7 2 4 = true) := ⟨box_of XB741.down (qs_split 21 997 455 QS742.down QS743.down)⟩

private def XB744 := ckp1 7 3 1
private def QS745 := ckp2 7 3 1 21 1000
private def QS746 := ckp2 7 3 1 2021 452
private def X208 : PLift (boxOK 7 3 1 = true) := ⟨box_of XB744.down (qs_split 21 1000 452 QS745.down QS746.down)⟩

private def XB747 := ckp1 7 3 2
private def QS748 := ckp2 7 3 2 21 1000
private def QS749 := ckp2 7 3 2 2021 452
private def X209 : PLift (boxOK 7 3 2 = true) := ⟨box_of XB747.down (qs_split 21 1000 452 QS748.down QS749.down)⟩

private def XB750 := ckp1 7 3 3
private def QS751 := ckp2 7 3 3 21 1000
private def QS752 := ckp2 7 3 3 2021 452
private def X210 : PLift (boxOK 7 3 3 = true) := ⟨box_of XB750.down (qs_split 21 1000 452 QS751.down QS752.down)⟩

private def XB753 := ckp1 7 4 1
private def QS754 := ckp2 7 4 1 21 835
private def QS755 := ckp2 7 4 1 1691 617
private def X211 : PLift (boxOK 7 4 1 = true) := ⟨box_of XB753.down (qs_split 21 835 617 QS754.down QS755.down)⟩

private def XB756 := ckp1 7 4 2
private def QS757 := ckp2 7 4 2 21 991
private def QS758 := ckp2 7 4 2 2003 461
private def X212 : PLift (boxOK 7 4 2 = true) := ⟨box_of XB756.down (qs_split 21 991 461 QS757.down QS758.down)⟩

private def XB759 := ckp1 7 5 1
private def QS760 := ckp2 7 5 1 21 1000
private def QS761 := ckp2 7 5 1 2021 452
private def X213 : PLift (boxOK 7 5 1 = true) := ⟨box_of XB759.down (qs_split 21 1000 452 QS760.down QS761.down)⟩

private def XB762 := ckp1 8 1 1
private def QS763 := ckp2 8 1 1 21 1000
private def QS764 := ckp2 8 1 1 2021 452
private def X214 : PLift (boxOK 8 1 1 = true) := ⟨box_of XB762.down (qs_split 21 1000 452 QS763.down QS764.down)⟩

private def XB765 := ckp1 8 1 2
private def QS766 := ckp2 8 1 2 21 1000
private def QS767 := ckp2 8 1 2 2021 452
private def X215 : PLift (boxOK 8 1 2 = true) := ⟨box_of XB765.down (qs_split 21 1000 452 QS766.down QS767.down)⟩

private def XB768 := ckp1 8 1 3
private def QS769 := ckp2 8 1 3 21 1000
private def QS770 := ckp2 8 1 3 2021 452
private def X216 : PLift (boxOK 8 1 3 = true) := ⟨box_of XB768.down (qs_split 21 1000 452 QS769.down QS770.down)⟩

private def XB771 := ckp1 8 1 4
private def QS772 := ckp2 8 1 4 21 1000
private def QS773 := ckp2 8 1 4 2021 452
private def X217 : PLift (boxOK 8 1 4 = true) := ⟨box_of XB771.down (qs_split 21 1000 452 QS772.down QS773.down)⟩

private def XB774 := ckp1 8 2 1
private def QS775 := ckp2 8 2 1 21 711
private def QS776 := ckp2 8 2 1 1443 741
private def X218 : PLift (boxOK 8 2 1 = true) := ⟨box_of XB774.down (qs_split 21 711 741 QS775.down QS776.down)⟩

private def XB777 := ckp1 8 2 2
private def QS778 := ckp2 8 2 2 21 854
private def QS779 := ckp2 8 2 2 1729 598
private def X219 : PLift (boxOK 8 2 2 = true) := ⟨box_of XB777.down (qs_split 21 854 598 QS778.down QS779.down)⟩

private def XB780 := ckp1 8 2 3
private def QS781 := ckp2 8 2 3 21 995
private def QS782 := ckp2 8 2 3 2011 457
private def X220 : PLift (boxOK 8 2 3 = true) := ⟨box_of XB780.down (qs_split 21 995 457 QS781.down QS782.down)⟩

private def XB783 := ckp1 8 3 1
private def QS784 := ckp2 8 3 1 21 1000
private def QS785 := ckp2 8 3 1 2021 452
private def X221 : PLift (boxOK 8 3 1 = true) := ⟨box_of XB783.down (qs_split 21 1000 452 QS784.down QS785.down)⟩

private def XB786 := ckp1 8 3 2
private def QS787 := ckp2 8 3 2 21 1000
private def QS788 := ckp2 8 3 2 2021 452
private def X222 : PLift (boxOK 8 3 2 = true) := ⟨box_of XB786.down (qs_split 21 1000 452 QS787.down QS788.down)⟩

private def XB789 := ckp1 8 4 1
private def QS790 := ckp2 8 4 1 21 975
private def QS791 := ckp2 8 4 1 1971 477
private def X223 : PLift (boxOK 8 4 1 = true) := ⟨box_of XB789.down (qs_split 21 975 477 QS790.down QS791.down)⟩

private def XB792 := ckp1 9 1 1
private def QS793 := ckp2 9 1 1 21 1000
private def QS794 := ckp2 9 1 1 2021 452
private def X224 : PLift (boxOK 9 1 1 = true) := ⟨box_of XB792.down (qs_split 21 1000 452 QS793.down QS794.down)⟩

private def XB795 := ckp1 9 1 2
private def QS796 := ckp2 9 1 2 21 1000
private def QS797 := ckp2 9 1 2 2021 452
private def X225 : PLift (boxOK 9 1 2 = true) := ⟨box_of XB795.down (qs_split 21 1000 452 QS796.down QS797.down)⟩

private def XB798 := ckp1 9 1 3
private def QS799 := ckp2 9 1 3 21 1000
private def QS800 := ckp2 9 1 3 2021 452
private def X226 : PLift (boxOK 9 1 3 = true) := ⟨box_of XB798.down (qs_split 21 1000 452 QS799.down QS800.down)⟩

private def XB801 := ckp1 9 2 1
private def QS802 := ckp2 9 2 1 21 817
private def QS803 := ckp2 9 2 1 1655 635
private def X227 : PLift (boxOK 9 2 1 = true) := ⟨box_of XB801.down (qs_split 21 817 635 QS802.down QS803.down)⟩

private def XB804 := ckp1 9 2 2
private def QS805 := ckp2 9 2 2 21 938
private def QS806 := ckp2 9 2 2 1897 514
private def X228 : PLift (boxOK 9 2 2 = true) := ⟨box_of XB804.down (qs_split 21 938 514 QS805.down QS806.down)⟩

private def XB807 := ckp1 9 2 3
private def QS808 := ckp2 9 2 3 21 1000
private def QS809 := ckp2 9 2 3 2021 452
private def X229 : PLift (boxOK 9 2 3 = true) := ⟨box_of XB807.down (qs_split 21 1000 452 QS808.down QS809.down)⟩

private def XB810 := ckp1 9 3 1
private def QS811 := ckp2 9 3 1 21 1000
private def QS812 := ckp2 9 3 1 2021 452
private def X230 : PLift (boxOK 9 3 1 = true) := ⟨box_of XB810.down (qs_split 21 1000 452 QS811.down QS812.down)⟩

private def XB813 := ckp1 9 3 2
private def QS814 := ckp2 9 3 2 21 1000
private def QS815 := ckp2 9 3 2 2021 452
private def X231 : PLift (boxOK 9 3 2 = true) := ⟨box_of XB813.down (qs_split 21 1000 452 QS814.down QS815.down)⟩

private def XB816 := ckp1 9 4 1
private def QS817 := ckp2 9 4 1 21 999
private def QS818 := ckp2 9 4 1 2019 453
private def X232 : PLift (boxOK 9 4 1 = true) := ⟨box_of XB816.down (qs_split 21 999 453 QS817.down QS818.down)⟩

private def XB819 := ckp1 10 1 1
private def QS820 := ckp2 10 1 1 21 1000
private def QS821 := ckp2 10 1 1 2021 452
private def X233 : PLift (boxOK 10 1 1 = true) := ⟨box_of XB819.down (qs_split 21 1000 452 QS820.down QS821.down)⟩

private def XB822 := ckp1 10 1 2
private def QS823 := ckp2 10 1 2 21 1000
private def QS824 := ckp2 10 1 2 2021 452
private def X234 : PLift (boxOK 10 1 2 = true) := ⟨box_of XB822.down (qs_split 21 1000 452 QS823.down QS824.down)⟩

private def XB825 := ckp1 10 1 3
private def QS826 := ckp2 10 1 3 21 1000
private def QS827 := ckp2 10 1 3 2021 452
private def X235 : PLift (boxOK 10 1 3 = true) := ⟨box_of XB825.down (qs_split 21 1000 452 QS826.down QS827.down)⟩

private def XB828 := ckp1 10 2 1
private def QS829 := ckp2 10 2 1 21 865
private def QS830 := ckp2 10 2 1 1751 587
private def X236 : PLift (boxOK 10 2 1 = true) := ⟨box_of XB828.down (qs_split 21 865 587 QS829.down QS830.down)⟩

private def XB831 := ckp1 10 2 2
private def QS832 := ckp2 10 2 2 21 997
private def QS833 := ckp2 10 2 2 2015 455
private def X237 : PLift (boxOK 10 2 2 = true) := ⟨box_of XB831.down (qs_split 21 997 455 QS832.down QS833.down)⟩

private def XB834 := ckp1 10 3 1
private def QS835 := ckp2 10 3 1 21 1000
private def QS836 := ckp2 10 3 1 2021 452
private def X238 : PLift (boxOK 10 3 1 = true) := ⟨box_of XB834.down (qs_split 21 1000 452 QS835.down QS836.down)⟩

private def XB837 := ckp1 11 1 1
private def QS838 := ckp2 11 1 1 21 1000
private def QS839 := ckp2 11 1 1 2021 452
private def X239 : PLift (boxOK 11 1 1 = true) := ⟨box_of XB837.down (qs_split 21 1000 452 QS838.down QS839.down)⟩

private def XB840 := ckp1 11 1 2
private def QS841 := ckp2 11 1 2 21 1000
private def QS842 := ckp2 11 1 2 2021 452
private def X240 : PLift (boxOK 11 1 2 = true) := ⟨box_of XB840.down (qs_split 21 1000 452 QS841.down QS842.down)⟩

private def XB843 := ckp1 11 2 1
private def QS844 := ckp2 11 2 1 21 1000
private def QS845 := ckp2 11 2 1 2021 452
private def X241 : PLift (boxOK 11 2 1 = true) := ⟨box_of XB843.down (qs_split 21 1000 452 QS844.down QS845.down)⟩

private def XB846 := ckp1 12 1 1
private def QS847 := ckp2 12 1 1 21 1000
private def QS848 := ckp2 12 1 1 2021 452
private def X242 : PLift (boxOK 12 1 1 = true) := ⟨box_of XB846.down (qs_split 21 1000 452 QS847.down QS848.down)⟩

private def XB849 := ckp1 13 1 1
private def QS850 := ckp2 13 1 1 21 1000
private def QS851 := ckp2 13 1 1 2021 452
private def X243 : PLift (boxOK 13 1 1 = true) := ⟨box_of XB849.down (qs_split 21 1000 452 QS850.down QS851.down)⟩


private def boxL : List ℕ → Bool
  | [b1, b2, b3] => boxOK b1 b2 b3
  | _ => false

private def liveP : List ℕ → Bool
  | [b1, b2, b3] => decide (PF b1 b2 b3 * 9454725 < 10 ^ 21) && !decide (2 * PF b1 b2 b3 ≤ SF b1 b2 b3)
  | _ => false

private lemma cov_mem {l : List ℕ} {A G : List (List ℕ)} (hc : A.filter liveP = G) (hm : l ∈ A) (hl : liveP l = true) : l ∈ G :=
  hc ▸ 𝒯.mpr               ⟨hm, hl⟩

private def liveL0 : List (List ℕ) :=
  [[1, 1, 1], [1, 1, 2], [1, 1, 3], [1, 1, 4], [1, 1, 5], [1, 1, 6], [1, 1, 7], [1, 1, 8], [1, 1, 9], [1, 2, 1], [1, 2, 2], [1, 2, 3], [1, 2, 4], [1, 2, 5], [1, 2, 6], [1, 2, 7], [1, 2, 8], [1, 3, 1], [1, 3, 2], [1, 3, 3], [1, 3, 4], [1, 3, 5], [1, 3, 6], [1, 3, 7], [1, 4, 1], [1, 4, 2], [1, 4, 3], [1, 4, 4], [1, 4, 5], [1, 4, 6], [1, 5, 1], [1, 5, 2], [1, 5, 3], [1, 5, 4], [1, 5, 5], [1, 6, 1], [1, 6, 2], [1, 6, 3], [1, 6, 4], [1, 7, 1]]

private lemma LC0 : ∀ l ∈ liveL0, boxL l = true :=
  𝒜.mpr                    ⟨X0.down, 𝒜.mpr                    ⟨X1.down, 𝒜.mpr                    ⟨X2.down, 𝒜.mpr                    ⟨X3.down, 𝒜.mpr                    ⟨X4.down, 𝒜.mpr                    ⟨X5.down, 𝒜.mpr                    ⟨X6.down, 𝒜.mpr                    ⟨X7.down, 𝒜.mpr                    ⟨X8.down, 𝒜.mpr                    ⟨X9.down, 𝒜.mpr                    ⟨X10.down, 𝒜.mpr                    ⟨X11.down, 𝒜.mpr                    ⟨X12.down, 𝒜.mpr                    ⟨X13.down, 𝒜.mpr                    ⟨X14.down, 𝒜.mpr                    ⟨X15.down, 𝒜.mpr                    ⟨X16.down, 𝒜.mpr                    ⟨X17.down, 𝒜.mpr                    ⟨X18.down, 𝒜.mpr                    ⟨X19.down, 𝒜.mpr                    ⟨X20.down, 𝒜.mpr                    ⟨X21.down, 𝒜.mpr                    ⟨X22.down, 𝒜.mpr                    ⟨X23.down, 𝒜.mpr                    ⟨X24.down, 𝒜.mpr                    ⟨X25.down, 𝒜.mpr                    ⟨X26.down, 𝒜.mpr                    ⟨X27.down, 𝒜.mpr                    ⟨X28.down, 𝒜.mpr                    ⟨X29.down, 𝒜.mpr                    ⟨X30.down, 𝒜.mpr                    ⟨X31.down, 𝒜.mpr                    ⟨X32.down, 𝒜.mpr                    ⟨X33.down, 𝒜.mpr                    ⟨X34.down, 𝒜.mpr                    ⟨X35.down, 𝒜.mpr                    ⟨X36.down, 𝒜.mpr                    ⟨X37.down, 𝒜.mpr                    ⟨X38.down, 𝒜.mpr                    ⟨X39.down, fun _ h => nomatch h⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

private def liveL1 : List (List ℕ) :=
  [[1, 7, 2], [1, 7, 3], [1, 8, 1], [1, 8, 2], [1, 8, 3], [1, 9, 1], [1, 9, 2], [1, 10, 1]]

private lemma LC1 : ∀ l ∈ liveL1, boxL l = true :=
  𝒜.mpr                    ⟨X40.down, 𝒜.mpr                    ⟨X41.down, 𝒜.mpr                    ⟨X42.down, 𝒜.mpr                    ⟨X43.down, 𝒜.mpr                    ⟨X44.down, 𝒜.mpr                    ⟨X45.down, 𝒜.mpr                    ⟨X46.down, 𝒜.mpr                    ⟨X47.down, fun _ h => nomatch h⟩⟩⟩⟩⟩⟩⟩⟩

private def allB1 : List (List ℕ) :=
  (𝒦           1 10).flatMap (fun b2 => (𝒦           1 9).map (fun b3 => [1, b2, b3]))

private def cover1 : PLift ((allB1).filter liveP = liveL0 ++ (liveL1)) := ⟨by decide +kernel⟩

theorem ckh1 (ν1 ν2 ν3 : _) (h : 10 ^ 21 ≤ PF ν1 ν2 ν3 * 9454725 := by norm_num [PF]) :
    10 ^ 21 ≤ PF ν1 ν2 ν3 * 9454725 := h

private lemma boxv1 {b2 b3 : ℕ} (hb2 : 1 ≤ b2) (hb3 : 1 ≤ b3) (hna : SF 1 b2 b3 < 2 * PF 1 b2 b3) (hs : PF 1 b2 b3 * 9454725 < 10 ^ 21) : boxOK 1 b2 b3 = true := by
  have u2 : b2 ≤ 10 := by
    by_contra hc
    have k1 : PF 1 11 1 ≤ PF 1 b2 b3 := by unfold PF; gcongr; all_goals omega
    have k2 := ckh1 1 11 1
    have k3 := 𝒞                    9454725 k1
    omega
  have u3 : b3 ≤ 9 := by
    by_contra hc
    have k1 : PF 1 1 10 ≤ PF 1 b2 b3 := by unfold PF; gcongr; all_goals omega
    have k2 := ckh1 1 1 10
    have k3 := 𝒞                    9454725 k1
    omega
  have hm : [1, b2, b3] ∈ allB1 := 𝒰.mpr                ⟨b2, 𝒢.mpr                 ⟨hb2, by omega⟩, 𝒶.mpr            ⟨b3, 𝒢.mpr                 ⟨hb3, by omega⟩, rfl⟩⟩
  have hlv : [1, b2, b3] ∈ liveL0 ++ (liveL1) := by
    rw [← cover1.down]
    refine 𝒯.mpr               ⟨hm, ?_⟩
    simp only [liveP, decide_eq_true hs, decide_eq_false (𝒸.mpr          hna), 𝒴             , 𝒳            ]
  rcases 𝓓.mp               hlv with h | hlv
  · exact LC0 [1, b2, b3] h
  exact LC1 [1, b2, b3] hlv

private def liveL2 : List (List ℕ) :=
  [[2, 1, 1], [2, 1, 2], [2, 1, 3], [2, 1, 4], [2, 1, 5], [2, 1, 6], [2, 1, 7], [2, 1, 8], [2, 2, 1], [2, 2, 2], [2, 2, 3], [2, 2, 4], [2, 2, 5], [2, 2, 6], [2, 2, 7], [2, 3, 1], [2, 3, 2], [2, 3, 3], [2, 3, 4], [2, 3, 5], [2, 3, 6], [2, 4, 1], [2, 4, 2], [2, 4, 3], [2, 4, 4], [2, 4, 5], [2, 4, 6], [2, 5, 1], [2, 5, 2], [2, 5, 3], [2, 5, 4], [2, 5, 5], [2, 6, 1], [2, 6, 2], [2, 6, 3], [2, 6, 4], [2, 7, 1], [2, 7, 2], [2, 7, 3], [2, 8, 1]]

private lemma LC2 : ∀ l ∈ liveL2, boxL l = true :=
  𝒜.mpr                    ⟨X48.down, 𝒜.mpr                    ⟨X49.down, 𝒜.mpr                    ⟨X50.down, 𝒜.mpr                    ⟨X51.down, 𝒜.mpr                    ⟨X52.down, 𝒜.mpr                    ⟨X53.down, 𝒜.mpr                    ⟨X54.down, 𝒜.mpr                    ⟨X55.down, 𝒜.mpr                    ⟨X56.down, 𝒜.mpr                    ⟨X57.down, 𝒜.mpr                    ⟨X58.down, 𝒜.mpr                    ⟨X59.down, 𝒜.mpr                    ⟨X60.down, 𝒜.mpr                    ⟨X61.down, 𝒜.mpr                    ⟨X62.down, 𝒜.mpr                    ⟨X63.down, 𝒜.mpr                    ⟨X64.down, 𝒜.mpr                    ⟨X65.down, 𝒜.mpr                    ⟨X66.down, 𝒜.mpr                    ⟨X67.down, 𝒜.mpr                    ⟨X68.down, 𝒜.mpr                    ⟨X69.down, 𝒜.mpr                    ⟨X70.down, 𝒜.mpr                    ⟨X71.down, 𝒜.mpr                    ⟨X72.down, 𝒜.mpr                    ⟨X73.down, 𝒜.mpr                    ⟨X74.down, 𝒜.mpr                    ⟨X75.down, 𝒜.mpr                    ⟨X76.down, 𝒜.mpr                    ⟨X77.down, 𝒜.mpr                    ⟨X78.down, 𝒜.mpr                    ⟨X79.down, 𝒜.mpr                    ⟨X80.down, 𝒜.mpr                    ⟨X81.down, 𝒜.mpr                    ⟨X82.down, 𝒜.mpr                    ⟨X83.down, 𝒜.mpr                    ⟨X84.down, 𝒜.mpr                    ⟨X85.down, 𝒜.mpr                    ⟨X86.down, 𝒜.mpr                    ⟨X87.down, fun _ h => nomatch h⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

private def liveL3 : List (List ℕ) :=
  [[2, 8, 2], [2, 9, 1]]

private lemma LC3 : ∀ l ∈ liveL3, boxL l = true :=
  𝒜.mpr                    ⟨X88.down, 𝒜.mpr                    ⟨X89.down, fun _ h => nomatch h⟩⟩

private def allB2 : List (List ℕ) :=
  (𝒦           1 9).flatMap (fun b2 => (𝒦           1 8).map (fun b3 => [2, b2, b3]))

private def cover2 : PLift ((allB2).filter liveP = liveL2 ++ (liveL3)) := ⟨by decide +kernel⟩

private lemma boxv2 {b2 b3 : ℕ} (hb2 : 1 ≤ b2) (hb3 : 1 ≤ b3) (hna : SF 2 b2 b3 < 2 * PF 2 b2 b3) (hs : PF 2 b2 b3 * 9454725 < 10 ^ 21) : boxOK 2 b2 b3 = true := by
  have u2 : b2 ≤ 9 := by
    by_contra hc
    have k1 : PF 2 10 1 ≤ PF 2 b2 b3 := by unfold PF; gcongr; all_goals omega
    have k2 := ckh1 2 10 1
    have k3 := 𝒞                    9454725 k1
    omega
  have u3 : b3 ≤ 8 := by
    by_contra hc
    have k1 : PF 2 1 9 ≤ PF 2 b2 b3 := by unfold PF; gcongr; all_goals omega
    have k2 := ckh1 2 1 9
    have k3 := 𝒞                    9454725 k1
    omega
  have hm : [2, b2, b3] ∈ allB2 := 𝒰.mpr                ⟨b2, 𝒢.mpr                 ⟨hb2, by omega⟩, 𝒶.mpr            ⟨b3, 𝒢.mpr                 ⟨hb3, by omega⟩, rfl⟩⟩
  have hlv : [2, b2, b3] ∈ liveL2 ++ (liveL3) := by
    rw [← cover2.down]
    refine 𝒯.mpr               ⟨hm, ?_⟩
    simp only [liveP, decide_eq_true hs, decide_eq_false (𝒸.mpr          hna), 𝒴             , 𝒳            ]
  rcases 𝓓.mp               hlv with h | hlv
  · exact LC2 [2, b2, b3] h
  exact LC3 [2, b2, b3] hlv

private def liveL4 : List (List ℕ) :=
  [[3, 1, 1], [3, 1, 2], [3, 1, 3], [3, 1, 4], [3, 1, 5], [3, 1, 6], [3, 1, 7], [3, 1, 8], [3, 2, 1], [3, 2, 2], [3, 2, 3], [3, 2, 4], [3, 2, 5], [3, 2, 6], [3, 2, 7], [3, 3, 1], [3, 3, 2], [3, 3, 3], [3, 3, 4], [3, 3, 5], [3, 3, 6], [3, 4, 1], [3, 4, 2], [3, 4, 3], [3, 4, 4], [3, 4, 5], [3, 5, 1], [3, 5, 2], [3, 5, 3], [3, 5, 4], [3, 6, 1], [3, 6, 2], [3, 6, 3], [3, 7, 1], [3, 7, 2], [3, 8, 1]]

private lemma LC4 : ∀ l ∈ liveL4, boxL l = true :=
  𝒜.mpr                    ⟨X90.down, 𝒜.mpr                    ⟨X91.down, 𝒜.mpr                    ⟨X92.down, 𝒜.mpr                    ⟨X93.down, 𝒜.mpr                    ⟨X94.down, 𝒜.mpr                    ⟨X95.down, 𝒜.mpr                    ⟨X96.down, 𝒜.mpr                    ⟨X97.down, 𝒜.mpr                    ⟨X98.down, 𝒜.mpr                    ⟨X99.down, 𝒜.mpr                    ⟨X100.down, 𝒜.mpr                    ⟨X101.down, 𝒜.mpr                    ⟨X102.down, 𝒜.mpr                    ⟨X103.down, 𝒜.mpr                    ⟨X104.down, 𝒜.mpr                    ⟨X105.down, 𝒜.mpr                    ⟨X106.down, 𝒜.mpr                    ⟨X107.down, 𝒜.mpr                    ⟨X108.down, 𝒜.mpr                    ⟨X109.down, 𝒜.mpr                    ⟨X110.down, 𝒜.mpr                    ⟨X111.down, 𝒜.mpr                    ⟨X112.down, 𝒜.mpr                    ⟨X113.down, 𝒜.mpr                    ⟨X114.down, 𝒜.mpr                    ⟨X115.down, 𝒜.mpr                    ⟨X116.down, 𝒜.mpr                    ⟨X117.down, 𝒜.mpr                    ⟨X118.down, 𝒜.mpr                    ⟨X119.down, 𝒜.mpr                    ⟨X120.down, 𝒜.mpr                    ⟨X121.down, 𝒜.mpr                    ⟨X122.down, 𝒜.mpr                    ⟨X123.down, 𝒜.mpr                    ⟨X124.down, 𝒜.mpr                    ⟨X125.down, fun _ h => nomatch h⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

private def allB3 : List (List ℕ) :=
  (𝒦           1 8).flatMap (fun b2 => (𝒦           1 8).map (fun b3 => [3, b2, b3]))

private def cover3 : PLift ((allB3).filter liveP = liveL4) := ⟨by decide +kernel⟩

private lemma boxv3 {b2 b3 : ℕ} (hb2 : 1 ≤ b2) (hb3 : 1 ≤ b3) (hna : SF 3 b2 b3 < 2 * PF 3 b2 b3) (hs : PF 3 b2 b3 * 9454725 < 10 ^ 21) : boxOK 3 b2 b3 = true := by
  have u2 : b2 ≤ 8 := by
    by_contra hc
    have k1 : PF 3 9 1 ≤ PF 3 b2 b3 := by unfold PF; gcongr; all_goals omega
    have k2 := ckh1 3 9 1
    have k3 := 𝒞                    9454725 k1
    omega
  have u3 : b3 ≤ 8 := by
    by_contra hc
    have k1 : PF 3 1 9 ≤ PF 3 b2 b3 := by unfold PF; gcongr; all_goals omega
    have k2 := ckh1 3 1 9
    have k3 := 𝒞                    9454725 k1
    omega
  have hm : [3, b2, b3] ∈ allB3 := 𝒰.mpr                ⟨b2, 𝒢.mpr                 ⟨hb2, by omega⟩, 𝒶.mpr            ⟨b3, 𝒢.mpr                 ⟨hb3, by omega⟩, rfl⟩⟩
  have hlv : [3, b2, b3] ∈ liveL4 := by
    rw [← cover3.down]
    refine 𝒯.mpr               ⟨hm, ?_⟩
    simp only [liveP, decide_eq_true hs, decide_eq_false (𝒸.mpr          hna), 𝒴             , 𝒳            ]
  exact LC4 [3, b2, b3] hlv

private def liveL5 : List (List ℕ) :=
  [[4, 1, 1], [4, 1, 2], [4, 1, 3], [4, 1, 4], [4, 1, 5], [4, 1, 6], [4, 1, 7], [4, 2, 1], [4, 2, 2], [4, 2, 3], [4, 2, 4], [4, 2, 5], [4, 2, 6], [4, 3, 1], [4, 3, 2], [4, 3, 3], [4, 3, 4], [4, 3, 5], [4, 4, 1], [4, 4, 2], [4, 4, 3], [4, 4, 4], [4, 5, 1], [4, 5, 2], [4, 5, 3], [4, 6, 1], [4, 6, 2], [4, 7, 1], [4, 8, 1]]

private lemma LC5 : ∀ l ∈ liveL5, boxL l = true :=
  𝒜.mpr                    ⟨X126.down, 𝒜.mpr                    ⟨X127.down, 𝒜.mpr                    ⟨X128.down, 𝒜.mpr                    ⟨X129.down, 𝒜.mpr                    ⟨X130.down, 𝒜.mpr                    ⟨X131.down, 𝒜.mpr                    ⟨X132.down, 𝒜.mpr                    ⟨X133.down, 𝒜.mpr                    ⟨X134.down, 𝒜.mpr                    ⟨X135.down, 𝒜.mpr                    ⟨X136.down, 𝒜.mpr                    ⟨X137.down, 𝒜.mpr                    ⟨X138.down, 𝒜.mpr                    ⟨X139.down, 𝒜.mpr                    ⟨X140.down, 𝒜.mpr                    ⟨X141.down, 𝒜.mpr                    ⟨X142.down, 𝒜.mpr                    ⟨X143.down, 𝒜.mpr                    ⟨X144.down, 𝒜.mpr                    ⟨X145.down, 𝒜.mpr                    ⟨X146.down, 𝒜.mpr                    ⟨X147.down, 𝒜.mpr                    ⟨X148.down, 𝒜.mpr                    ⟨X149.down, 𝒜.mpr                    ⟨X150.down, 𝒜.mpr                    ⟨X151.down, 𝒜.mpr                    ⟨X152.down, 𝒜.mpr                    ⟨X153.down, 𝒜.mpr                    ⟨X154.down, fun _ h => nomatch h⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

private def allB4 : List (List ℕ) :=
  (𝒦           1 8).flatMap (fun b2 => (𝒦           1 7).map (fun b3 => [4, b2, b3]))

private def cover4 : PLift ((allB4).filter liveP = liveL5) := ⟨by decide +kernel⟩

private lemma boxv4 {b2 b3 : ℕ} (hb2 : 1 ≤ b2) (hb3 : 1 ≤ b3) (hna : SF 4 b2 b3 < 2 * PF 4 b2 b3) (hs : PF 4 b2 b3 * 9454725 < 10 ^ 21) : boxOK 4 b2 b3 = true := by
  have u2 : b2 ≤ 8 := by
    by_contra hc
    have k1 : PF 4 9 1 ≤ PF 4 b2 b3 := by unfold PF; gcongr; all_goals omega
    have k2 := ckh1 4 9 1
    have k3 := 𝒞                    9454725 k1
    omega
  have u3 : b3 ≤ 7 := by
    by_contra hc
    have k1 : PF 4 1 8 ≤ PF 4 b2 b3 := by unfold PF; gcongr; all_goals omega
    have k2 := ckh1 4 1 8
    have k3 := 𝒞                    9454725 k1
    omega
  have hm : [4, b2, b3] ∈ allB4 := 𝒰.mpr                ⟨b2, 𝒢.mpr                 ⟨hb2, by omega⟩, 𝒶.mpr            ⟨b3, 𝒢.mpr                 ⟨hb3, by omega⟩, rfl⟩⟩
  have hlv : [4, b2, b3] ∈ liveL5 := by
    rw [← cover4.down]
    refine 𝒯.mpr               ⟨hm, ?_⟩
    simp only [liveP, decide_eq_true hs, decide_eq_false (𝒸.mpr          hna), 𝒴             , 𝒳            ]
  exact LC5 [4, b2, b3] hlv

private def liveL6 : List (List ℕ) :=
  [[5, 1, 1], [5, 1, 2], [5, 1, 3], [5, 1, 4], [5, 1, 5], [5, 1, 6], [5, 2, 1], [5, 2, 2], [5, 2, 3], [5, 2, 4], [5, 2, 5], [5, 3, 1], [5, 3, 2], [5, 3, 3], [5, 3, 4], [5, 4, 1], [5, 4, 2], [5, 4, 3], [5, 5, 1], [5, 5, 2], [5, 5, 3], [5, 6, 1], [5, 6, 2], [5, 7, 1]]

private lemma LC6 : ∀ l ∈ liveL6, boxL l = true :=
  𝒜.mpr                    ⟨X155.down, 𝒜.mpr                    ⟨X156.down, 𝒜.mpr                    ⟨X157.down, 𝒜.mpr                    ⟨X158.down, 𝒜.mpr                    ⟨X159.down, 𝒜.mpr                    ⟨X160.down, 𝒜.mpr                    ⟨X161.down, 𝒜.mpr                    ⟨X162.down, 𝒜.mpr                    ⟨X163.down, 𝒜.mpr                    ⟨X164.down, 𝒜.mpr                    ⟨X165.down, 𝒜.mpr                    ⟨X166.down, 𝒜.mpr                    ⟨X167.down, 𝒜.mpr                    ⟨X168.down, 𝒜.mpr                    ⟨X169.down, 𝒜.mpr                    ⟨X170.down, 𝒜.mpr                    ⟨X171.down, 𝒜.mpr                    ⟨X172.down, 𝒜.mpr                    ⟨X173.down, 𝒜.mpr                    ⟨X174.down, 𝒜.mpr                    ⟨X175.down, 𝒜.mpr                    ⟨X176.down, 𝒜.mpr                    ⟨X177.down, 𝒜.mpr                    ⟨X178.down, fun _ h => nomatch h⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

private def allB5 : List (List ℕ) :=
  (𝒦           1 7).flatMap (fun b2 => (𝒦           1 6).map (fun b3 => [5, b2, b3]))

private def cover5 : PLift ((allB5).filter liveP = liveL6) := ⟨by decide +kernel⟩

private lemma boxv5 {b2 b3 : ℕ} (hb2 : 1 ≤ b2) (hb3 : 1 ≤ b3) (hna : SF 5 b2 b3 < 2 * PF 5 b2 b3) (hs : PF 5 b2 b3 * 9454725 < 10 ^ 21) : boxOK 5 b2 b3 = true := by
  have u2 : b2 ≤ 7 := by
    by_contra hc
    have k1 : PF 5 8 1 ≤ PF 5 b2 b3 := by unfold PF; gcongr; all_goals omega
    have k2 := ckh1 5 8 1
    have k3 := 𝒞                    9454725 k1
    omega
  have u3 : b3 ≤ 6 := by
    by_contra hc
    have k1 : PF 5 1 7 ≤ PF 5 b2 b3 := by unfold PF; gcongr; all_goals omega
    have k2 := ckh1 5 1 7
    have k3 := 𝒞                    9454725 k1
    omega
  have hm : [5, b2, b3] ∈ allB5 := 𝒰.mpr                ⟨b2, 𝒢.mpr                 ⟨hb2, by omega⟩, 𝒶.mpr            ⟨b3, 𝒢.mpr                 ⟨hb3, by omega⟩, rfl⟩⟩
  have hlv : [5, b2, b3] ∈ liveL6 := by
    rw [← cover5.down]
    refine 𝒯.mpr               ⟨hm, ?_⟩
    simp only [liveP, decide_eq_true hs, decide_eq_false (𝒸.mpr          hna), 𝒴             , 𝒳            ]
  exact LC6 [5, b2, b3] hlv

private def liveL7 : List (List ℕ) :=
  [[6, 1, 1], [6, 1, 2], [6, 1, 3], [6, 1, 4], [6, 1, 5], [6, 2, 1], [6, 2, 2], [6, 2, 3], [6, 2, 4], [6, 2, 5], [6, 3, 1], [6, 3, 2], [6, 3, 3], [6, 3, 4], [6, 4, 1], [6, 4, 2], [6, 4, 3], [6, 5, 1], [6, 5, 2], [6, 6, 1]]

private lemma LC7 : ∀ l ∈ liveL7, boxL l = true :=
  𝒜.mpr                    ⟨X179.down, 𝒜.mpr                    ⟨X180.down, 𝒜.mpr                    ⟨X181.down, 𝒜.mpr                    ⟨X182.down, 𝒜.mpr                    ⟨X183.down, 𝒜.mpr                    ⟨X184.down, 𝒜.mpr                    ⟨X185.down, 𝒜.mpr                    ⟨X186.down, 𝒜.mpr                    ⟨X187.down, 𝒜.mpr                    ⟨X188.down, 𝒜.mpr                    ⟨X189.down, 𝒜.mpr                    ⟨X190.down, 𝒜.mpr                    ⟨X191.down, 𝒜.mpr                    ⟨X192.down, 𝒜.mpr                    ⟨X193.down, 𝒜.mpr                    ⟨X194.down, 𝒜.mpr                    ⟨X195.down, 𝒜.mpr                    ⟨X196.down, 𝒜.mpr                    ⟨X197.down, 𝒜.mpr                    ⟨X198.down, fun _ h => nomatch h⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

private def allB6 : List (List ℕ) :=
  (𝒦           1 6).flatMap (fun b2 => (𝒦           1 5).map (fun b3 => [6, b2, b3]))

private def cover6 : PLift ((allB6).filter liveP = liveL7) := ⟨by decide +kernel⟩

private lemma boxv6 {b2 b3 : ℕ} (hb2 : 1 ≤ b2) (hb3 : 1 ≤ b3) (hna : SF 6 b2 b3 < 2 * PF 6 b2 b3) (hs : PF 6 b2 b3 * 9454725 < 10 ^ 21) : boxOK 6 b2 b3 = true := by
  have u2 : b2 ≤ 6 := by
    by_contra hc
    have k1 : PF 6 7 1 ≤ PF 6 b2 b3 := by unfold PF; gcongr; all_goals omega
    have k2 := ckh1 6 7 1
    have k3 := 𝒞                    9454725 k1
    omega
  have u3 : b3 ≤ 5 := by
    by_contra hc
    have k1 : PF 6 1 6 ≤ PF 6 b2 b3 := by unfold PF; gcongr; all_goals omega
    have k2 := ckh1 6 1 6
    have k3 := 𝒞                    9454725 k1
    omega
  have hm : [6, b2, b3] ∈ allB6 := 𝒰.mpr                ⟨b2, 𝒢.mpr                 ⟨hb2, by omega⟩, 𝒶.mpr            ⟨b3, 𝒢.mpr                 ⟨hb3, by omega⟩, rfl⟩⟩
  have hlv : [6, b2, b3] ∈ liveL7 := by
    rw [← cover6.down]
    refine 𝒯.mpr               ⟨hm, ?_⟩
    simp only [liveP, decide_eq_true hs, decide_eq_false (𝒸.mpr          hna), 𝒴             , 𝒳            ]
  exact LC7 [6, b2, b3] hlv

private def liveL8 : List (List ℕ) :=
  [[7, 1, 1], [7, 1, 2], [7, 1, 3], [7, 1, 4], [7, 1, 5], [7, 2, 1], [7, 2, 2], [7, 2, 3], [7, 2, 4], [7, 3, 1], [7, 3, 2], [7, 3, 3], [7, 4, 1], [7, 4, 2], [7, 5, 1]]

private lemma LC8 : ∀ l ∈ liveL8, boxL l = true :=
  𝒜.mpr                    ⟨X199.down, 𝒜.mpr                    ⟨X200.down, 𝒜.mpr                    ⟨X201.down, 𝒜.mpr                    ⟨X202.down, 𝒜.mpr                    ⟨X203.down, 𝒜.mpr                    ⟨X204.down, 𝒜.mpr                    ⟨X205.down, 𝒜.mpr                    ⟨X206.down, 𝒜.mpr                    ⟨X207.down, 𝒜.mpr                    ⟨X208.down, 𝒜.mpr                    ⟨X209.down, 𝒜.mpr                    ⟨X210.down, 𝒜.mpr                    ⟨X211.down, 𝒜.mpr                    ⟨X212.down, 𝒜.mpr                    ⟨X213.down, fun _ h => nomatch h⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

private def allB7 : List (List ℕ) :=
  (𝒦           1 5).flatMap (fun b2 => (𝒦           1 5).map (fun b3 => [7, b2, b3]))

private def cover7 : PLift ((allB7).filter liveP = liveL8) := ⟨by decide +kernel⟩

private lemma boxv7 {b2 b3 : ℕ} (hb2 : 1 ≤ b2) (hb3 : 1 ≤ b3) (hna : SF 7 b2 b3 < 2 * PF 7 b2 b3) (hs : PF 7 b2 b3 * 9454725 < 10 ^ 21) : boxOK 7 b2 b3 = true := by
  have u2 : b2 ≤ 5 := by
    by_contra hc
    have k1 : PF 7 6 1 ≤ PF 7 b2 b3 := by unfold PF; gcongr; all_goals omega
    have k2 := ckh1 7 6 1
    have k3 := 𝒞                    9454725 k1
    omega
  have u3 : b3 ≤ 5 := by
    by_contra hc
    have k1 : PF 7 1 6 ≤ PF 7 b2 b3 := by unfold PF; gcongr; all_goals omega
    have k2 := ckh1 7 1 6
    have k3 := 𝒞                    9454725 k1
    omega
  have hm : [7, b2, b3] ∈ allB7 := 𝒰.mpr                ⟨b2, 𝒢.mpr                 ⟨hb2, by omega⟩, 𝒶.mpr            ⟨b3, 𝒢.mpr                 ⟨hb3, by omega⟩, rfl⟩⟩
  have hlv : [7, b2, b3] ∈ liveL8 := by
    rw [← cover7.down]
    refine 𝒯.mpr               ⟨hm, ?_⟩
    simp only [liveP, decide_eq_true hs, decide_eq_false (𝒸.mpr          hna), 𝒴             , 𝒳            ]
  exact LC8 [7, b2, b3] hlv

private def liveL9 : List (List ℕ) :=
  [[8, 1, 1], [8, 1, 2], [8, 1, 3], [8, 1, 4], [8, 2, 1], [8, 2, 2], [8, 2, 3], [8, 3, 1], [8, 3, 2], [8, 4, 1]]

private lemma LC9 : ∀ l ∈ liveL9, boxL l = true :=
  𝒜.mpr                    ⟨X214.down, 𝒜.mpr                    ⟨X215.down, 𝒜.mpr                    ⟨X216.down, 𝒜.mpr                    ⟨X217.down, 𝒜.mpr                    ⟨X218.down, 𝒜.mpr                    ⟨X219.down, 𝒜.mpr                    ⟨X220.down, 𝒜.mpr                    ⟨X221.down, 𝒜.mpr                    ⟨X222.down, 𝒜.mpr                    ⟨X223.down, fun _ h => nomatch h⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

private def allB8 : List (List ℕ) :=
  (𝒦           1 4).flatMap (fun b2 => (𝒦           1 4).map (fun b3 => [8, b2, b3]))

private def cover8 : PLift ((allB8).filter liveP = liveL9) := ⟨by decide +kernel⟩

private lemma boxv8 {b2 b3 : ℕ} (hb2 : 1 ≤ b2) (hb3 : 1 ≤ b3) (hna : SF 8 b2 b3 < 2 * PF 8 b2 b3) (hs : PF 8 b2 b3 * 9454725 < 10 ^ 21) : boxOK 8 b2 b3 = true := by
  have u2 : b2 ≤ 4 := by
    by_contra hc
    have k1 : PF 8 5 1 ≤ PF 8 b2 b3 := by unfold PF; gcongr; all_goals omega
    have k2 := ckh1 8 5 1
    have k3 := 𝒞                    9454725 k1
    omega
  have u3 : b3 ≤ 4 := by
    by_contra hc
    have k1 : PF 8 1 5 ≤ PF 8 b2 b3 := by unfold PF; gcongr; all_goals omega
    have k2 := ckh1 8 1 5
    have k3 := 𝒞                    9454725 k1
    omega
  have hm : [8, b2, b3] ∈ allB8 := 𝒰.mpr                ⟨b2, 𝒢.mpr                 ⟨hb2, by omega⟩, 𝒶.mpr            ⟨b3, 𝒢.mpr                 ⟨hb3, by omega⟩, rfl⟩⟩
  have hlv : [8, b2, b3] ∈ liveL9 := by
    rw [← cover8.down]
    refine 𝒯.mpr               ⟨hm, ?_⟩
    simp only [liveP, decide_eq_true hs, decide_eq_false (𝒸.mpr          hna), 𝒴             , 𝒳            ]
  exact LC9 [8, b2, b3] hlv

private def liveL10 : List (List ℕ) :=
  [[9, 1, 1], [9, 1, 2], [9, 1, 3], [9, 2, 1], [9, 2, 2], [9, 2, 3], [9, 3, 1], [9, 3, 2], [9, 4, 1]]

private lemma LC10 : ∀ l ∈ liveL10, boxL l = true :=
  𝒜.mpr                    ⟨X224.down, 𝒜.mpr                    ⟨X225.down, 𝒜.mpr                    ⟨X226.down, 𝒜.mpr                    ⟨X227.down, 𝒜.mpr                    ⟨X228.down, 𝒜.mpr                    ⟨X229.down, 𝒜.mpr                    ⟨X230.down, 𝒜.mpr                    ⟨X231.down, 𝒜.mpr                    ⟨X232.down, fun _ h => nomatch h⟩⟩⟩⟩⟩⟩⟩⟩⟩

private def allB9 : List (List ℕ) :=
  (𝒦           1 4).flatMap (fun b2 => (𝒦           1 3).map (fun b3 => [9, b2, b3]))

private def cover9 : PLift ((allB9).filter liveP = liveL10) := ⟨by decide +kernel⟩

private lemma boxv9 {b2 b3 : ℕ} (hb2 : 1 ≤ b2) (hb3 : 1 ≤ b3) (hna : SF 9 b2 b3 < 2 * PF 9 b2 b3) (hs : PF 9 b2 b3 * 9454725 < 10 ^ 21) : boxOK 9 b2 b3 = true := by
  have u2 : b2 ≤ 4 := by
    by_contra hc
    have k1 : PF 9 5 1 ≤ PF 9 b2 b3 := by unfold PF; gcongr; all_goals omega
    have k2 := ckh1 9 5 1
    have k3 := 𝒞                    9454725 k1
    omega
  have u3 : b3 ≤ 3 := by
    by_contra hc
    have k1 : PF 9 1 4 ≤ PF 9 b2 b3 := by unfold PF; gcongr; all_goals omega
    have k2 := ckh1 9 1 4
    have k3 := 𝒞                    9454725 k1
    omega
  have hm : [9, b2, b3] ∈ allB9 := 𝒰.mpr                ⟨b2, 𝒢.mpr                 ⟨hb2, by omega⟩, 𝒶.mpr            ⟨b3, 𝒢.mpr                 ⟨hb3, by omega⟩, rfl⟩⟩
  have hlv : [9, b2, b3] ∈ liveL10 := by
    rw [← cover9.down]
    refine 𝒯.mpr               ⟨hm, ?_⟩
    simp only [liveP, decide_eq_true hs, decide_eq_false (𝒸.mpr          hna), 𝒴             , 𝒳            ]
  exact LC10 [9, b2, b3] hlv

private def liveL11 : List (List ℕ) :=
  [[10, 1, 1], [10, 1, 2], [10, 1, 3], [10, 2, 1], [10, 2, 2], [10, 3, 1]]

private lemma LC11 : ∀ l ∈ liveL11, boxL l = true :=
  𝒜.mpr                    ⟨X233.down, 𝒜.mpr                    ⟨X234.down, 𝒜.mpr                    ⟨X235.down, 𝒜.mpr                    ⟨X236.down, 𝒜.mpr                    ⟨X237.down, 𝒜.mpr                    ⟨X238.down, fun _ h => nomatch h⟩⟩⟩⟩⟩⟩

private def allB10 : List (List ℕ) :=
  (𝒦           1 3).flatMap (fun b2 => (𝒦           1 3).map (fun b3 => [10, b2, b3]))

private def cover10 : PLift ((allB10).filter liveP = liveL11) := ⟨by decide +kernel⟩

private lemma boxv10 {b2 b3 : ℕ} (hb2 : 1 ≤ b2) (hb3 : 1 ≤ b3) (hna : SF 10 b2 b3 < 2 * PF 10 b2 b3) (hs : PF 10 b2 b3 * 9454725 < 10 ^ 21) : boxOK 10 b2 b3 = true := by
  have u2 : b2 ≤ 3 := by
    by_contra hc
    have k1 : PF 10 4 1 ≤ PF 10 b2 b3 := by unfold PF; gcongr; all_goals omega
    have k2 := ckh1 10 4 1
    have k3 := 𝒞                    9454725 k1
    omega
  have u3 : b3 ≤ 3 := by
    by_contra hc
    have k1 : PF 10 1 4 ≤ PF 10 b2 b3 := by unfold PF; gcongr; all_goals omega
    have k2 := ckh1 10 1 4
    have k3 := 𝒞                    9454725 k1
    omega
  have hm : [10, b2, b3] ∈ allB10 := 𝒰.mpr                ⟨b2, 𝒢.mpr                 ⟨hb2, by omega⟩, 𝒶.mpr            ⟨b3, 𝒢.mpr                 ⟨hb3, by omega⟩, rfl⟩⟩
  have hlv : [10, b2, b3] ∈ liveL11 := by
    rw [← cover10.down]
    refine 𝒯.mpr               ⟨hm, ?_⟩
    simp only [liveP, decide_eq_true hs, decide_eq_false (𝒸.mpr          hna), 𝒴             , 𝒳            ]
  exact LC11 [10, b2, b3] hlv

private def liveL12 : List (List ℕ) :=
  [[11, 1, 1], [11, 1, 2], [11, 2, 1]]

private lemma LC12 : ∀ l ∈ liveL12, boxL l = true :=
  𝒜.mpr                    ⟨X239.down, 𝒜.mpr                    ⟨X240.down, 𝒜.mpr                    ⟨X241.down, fun _ h => nomatch h⟩⟩⟩

private def allB11 : List (List ℕ) :=
  (𝒦           1 2).flatMap (fun b2 => (𝒦           1 2).map (fun b3 => [11, b2, b3]))

private def cover11 : PLift ((allB11).filter liveP = liveL12) := ⟨by decide +kernel⟩

private lemma boxv11 {b2 b3 : ℕ} (hb2 : 1 ≤ b2) (hb3 : 1 ≤ b3) (hna : SF 11 b2 b3 < 2 * PF 11 b2 b3) (hs : PF 11 b2 b3 * 9454725 < 10 ^ 21) : boxOK 11 b2 b3 = true := by
  have u2 : b2 ≤ 2 := by
    by_contra hc
    have k1 : PF 11 3 1 ≤ PF 11 b2 b3 := by unfold PF; gcongr; all_goals omega
    have k2 := ckh1 11 3 1
    have k3 := 𝒞                    9454725 k1
    omega
  have u3 : b3 ≤ 2 := by
    by_contra hc
    have k1 : PF 11 1 3 ≤ PF 11 b2 b3 := by unfold PF; gcongr; all_goals omega
    have k2 := ckh1 11 1 3
    have k3 := 𝒞                    9454725 k1
    omega
  have hm : [11, b2, b3] ∈ allB11 := 𝒰.mpr                ⟨b2, 𝒢.mpr                 ⟨hb2, by omega⟩, 𝒶.mpr            ⟨b3, 𝒢.mpr                 ⟨hb3, by omega⟩, rfl⟩⟩
  have hlv : [11, b2, b3] ∈ liveL12 := by
    rw [← cover11.down]
    refine 𝒯.mpr               ⟨hm, ?_⟩
    simp only [liveP, decide_eq_true hs, decide_eq_false (𝒸.mpr          hna), 𝒴             , 𝒳            ]
  exact LC12 [11, b2, b3] hlv

private def liveL13 : List (List ℕ) :=
  [[12, 1, 1]]

private lemma LC13 : ∀ l ∈ liveL13, boxL l = true :=
  𝒜.mpr                    ⟨X242.down, fun _ h => nomatch h⟩

private def allB12 : List (List ℕ) :=
  (𝒦           1 1).flatMap (fun b2 => (𝒦           1 1).map (fun b3 => [12, b2, b3]))

private def cover12 : PLift ((allB12).filter liveP = liveL13) := ⟨by decide +kernel⟩

private lemma boxv12 {b2 b3 : ℕ} (hb2 : 1 ≤ b2) (hb3 : 1 ≤ b3) (hna : SF 12 b2 b3 < 2 * PF 12 b2 b3) (hs : PF 12 b2 b3 * 9454725 < 10 ^ 21) : boxOK 12 b2 b3 = true := by
  have u2 : b2 ≤ 1 := by
    by_contra hc
    have k1 : PF 12 2 1 ≤ PF 12 b2 b3 := by unfold PF; gcongr; all_goals omega
    have k2 := ckh1 12 2 1
    have k3 := 𝒞                    9454725 k1
    omega
  have u3 : b3 ≤ 1 := by
    by_contra hc
    have k1 : PF 12 1 2 ≤ PF 12 b2 b3 := by unfold PF; gcongr; all_goals omega
    have k2 := ckh1 12 1 2
    have k3 := 𝒞                    9454725 k1
    omega
  have hm : [12, b2, b3] ∈ allB12 := 𝒰.mpr                ⟨b2, 𝒢.mpr                 ⟨hb2, by omega⟩, 𝒶.mpr            ⟨b3, 𝒢.mpr                 ⟨hb3, by omega⟩, rfl⟩⟩
  have hlv : [12, b2, b3] ∈ liveL13 := by
    rw [← cover12.down]
    refine 𝒯.mpr               ⟨hm, ?_⟩
    simp only [liveP, decide_eq_true hs, decide_eq_false (𝒸.mpr          hna), 𝒴             , 𝒳            ]
  exact LC13 [12, b2, b3] hlv

private def liveL14 : List (List ℕ) :=
  [[13, 1, 1]]

private lemma LC14 : ∀ l ∈ liveL14, boxL l = true :=
  𝒜.mpr                    ⟨X243.down, fun _ h => nomatch h⟩

private def allB13 : List (List ℕ) :=
  (𝒦           1 1).flatMap (fun b2 => (𝒦           1 1).map (fun b3 => [13, b2, b3]))

private def cover13 : PLift ((allB13).filter liveP = liveL14) := ⟨by decide +kernel⟩

private lemma boxv13 {b2 b3 : ℕ} (hb2 : 1 ≤ b2) (hb3 : 1 ≤ b3) (hna : SF 13 b2 b3 < 2 * PF 13 b2 b3) (hs : PF 13 b2 b3 * 9454725 < 10 ^ 21) : boxOK 13 b2 b3 = true := by
  have u2 : b2 ≤ 1 := by
    by_contra hc
    have k1 : PF 13 2 1 ≤ PF 13 b2 b3 := by unfold PF; gcongr; all_goals omega
    have k2 := ckh1 13 2 1
    have k3 := 𝒞                    9454725 k1
    omega
  have u3 : b3 ≤ 1 := by
    by_contra hc
    have k1 : PF 13 1 2 ≤ PF 13 b2 b3 := by unfold PF; gcongr; all_goals omega
    have k2 := ckh1 13 1 2
    have k3 := 𝒞                    9454725 k1
    omega
  have hm : [13, b2, b3] ∈ allB13 := 𝒰.mpr                ⟨b2, 𝒢.mpr                 ⟨hb2, by omega⟩, 𝒶.mpr            ⟨b3, 𝒢.mpr                 ⟨hb3, by omega⟩, rfl⟩⟩
  have hlv : [13, b2, b3] ∈ liveL14 := by
    rw [← cover13.down]
    refine 𝒯.mpr               ⟨hm, ?_⟩
    simp only [liveP, decide_eq_true hs, decide_eq_false (𝒸.mpr          hna), 𝒴             , 𝒳            ]
  exact LC14 [13, b2, b3] hlv

private lemma box_all {b1 b2 b3 : ℕ} (hb1 : 1 ≤ b1) (hb2 : 1 ≤ b2) (hb3 : 1 ≤ b3) (hs : PF b1 b2 b3 * 9454725 < 10 ^ 21) : boxOK b1 b2 b3 = true := by
  have u1 : b1 ≤ 13 := by
    by_contra hc
    have k1 : PF 14 1 1 ≤ PF b1 b2 b3 := by unfold PF; gcongr; all_goals omega
    have k2 := ckh1 14 1 1
    have k3 := 𝒞                    9454725 k1
    omega
  rcases 𝓠            (SF b1 b2 b3) (2 * PF b1 b2 b3) with hna | hab
  · interval_cases b1
    exacts [boxv1 hb2 hb3 hna hs, boxv2 hb2 hb3 hna hs, boxv3 hb2 hb3 hna hs, boxv4 hb2 hb3 hna hs, boxv5 hb2 hb3 hna hs, boxv6 hb2 hb3 hna hs, boxv7 hb2 hb3 hna hs, boxv8 hb2 hb3 hna hs, boxv9 hb2 hb3 hna hs, boxv10 hb2 hb3 hna hs, boxv11 hb2 hb3 hna hs, boxv12 hb2 hb3 hna hs, boxv13 hb2 hb3 hna hs]
  · simp only [boxOK, decide_eq_true hab, 𝓛           , 𝔘           ]

private lemma qs_dec {b1 b2 b3 q e : ℕ} (h : qsOK b1 b2 b3 = true) (hq : q.Prime) (hlo : 21 ≤ q) (hodd : q % 2 = 1)
    (he : 0 < e) (hs : PF b1 b2 b3 * q ^ e * RQ q < 10 ^ 21) (hP : 4641 ≤ PF b1 b2 b3) : caseOK b1 b2 b3 q e = true := by
  have k0 : q ≤ q ^ e := 𝒵               he.ne' q
  have hqhi : q ≤ 2924 := by
    by_contra hc
    have k1 : 2925 * RQ 2925 ≤ q * RQ q := 𝒩              (by omega) (RQ_mono (by omega))
    have k3 : 4641 * (q * RQ q) ≤ PF b1 b2 b3 * q ^ e * RQ q := by
      calc 4641 * (q * RQ q) = 4641 * q * RQ q := by ring
        _ ≤ PF b1 b2 b3 * q ^ e * RQ q := 𝒞                    _ (𝒩              hP k0)
    have k4 : 10 ^ 21 ≤ 4641 * (2925 * RQ 2925) := by norm_num [RQ]
    have k5 := 𝒥                   4641 k1
    omega
  have heq : e ≤ 8 := by
    by_contra hc
    have k1 : 21 ^ 9 ≤ q ^ e := (𝒿                   hlo _).trans (𝓃                    (by omega) (by omega))
    have k2 : 4641 * 21 ^ 9 * RQ 21 ≤ PF b1 b2 b3 * q ^ e * RQ q :=
      𝒩              (𝒩              hP k1) (RQ_mono hlo)
    have k4 : 10 ^ 21 ≤ 4641 * 21 ^ 9 * RQ 21 := by norm_num [RQ]
    omega
  have hmem : q ∈ 𝒦           21 1452 2 := 𝔐.mpr               ⟨(q - 21) / 2, by omega, by omega⟩
  have h1 := 𝒪.mp                h q hmem
  have h2 : smallDiv q = false := smallDiv_false hq
  simp only [h2, 𝓙            ] at h1
  exact 𝒪.mp                h1 e (𝒢.mpr                 ⟨by omega, by omega⟩)

private lemma case_dec {b1 b2 b3 q e : ℕ} (h : caseOK b1 b2 b3 q e = true) (hs : PF b1 b2 b3 * q ^ e * RQ q < 10 ^ 21)
    (hc : covB b1 b2 b3 q = false) :
    SF b1 b2 b3 * sigmaPE q e * tN (q + 2) 3 ≤ 2 * (PF b1 b2 b3 * q ^ e) * tD (q + 2) 3 ∨ (5 * q + 100 ≤ PF b1 b2 b3 ∧ (
    (14 ≤ Nat.gcd (SF b1 b2 b3 * sigmaPE q e) (2 * (PF b1 b2 b3 * q ^ e)) ∧
      holesOK (Nat.gcd (SF b1 b2 b3 * sigmaPE q e) (2 * (PF b1 b2 b3 * q ^ e))) = true) ∨
    gBB 3 (q + 2) ((10 ^ 21 - 1) / (PF b1 b2 b3 * q ^ e)) (SF b1 b2 b3 * sigmaPE q e) (PF b1 b2 b3 * q ^ e) = true)) := by
  unfold caseOK at h
  rw [hc, decide_eq_true hs] at h
  simpa only [𝓱            , 𝓙            , 𝒷              , 𝒬               , decide_eq_true_eq] using h

private lemma box_dec {b1 b2 b3 : ℕ} (h : boxOK b1 b2 b3 = true) (hs : PF b1 b2 b3 * 9454725 < 10 ^ 21) :
    2 * PF b1 b2 b3 ≤ SF b1 b2 b3 ∨ (baseOK (PF b1 b2 b3) (SF b1 b2 b3) [(3, 1), (7, b1), (13, b2), (17, b3)] = true ∧ qsOK b1 b2 b3 = true) := by
  unfold boxOK at h
  rw [decide_eq_true hs] at h
  simpa only [𝓱            , 𝓙            , 𝒷              , 𝒬               , decide_eq_true_eq] using h

private lemma mainC {b1 b2 b3 q1 q2 q3 q4 q5 f1 f2 f3 f4 f5 : ℕ} (hb1 : 1 ≤ b1) (hb2 : 1 ≤ b2) (hb3 : 1 ≤ b3)
    (hp1 : q1.Prime) (hp2 : q2.Prime) (hp3 : q3.Prime) (hp4 : q4.Prime) (hp5 : q5.Prime)
    (l1 : 21 ≤ q1) (hc2 : q1 + 2 ≤ q2) (hc3 : q2 + 2 ≤ q3) (hc4 : q3 + 2 ≤ q4) (hc5 : q4 + 2 ≤ q5)
    (hf1 : 0 < f1) (hf2 : 0 < f2) (hf3 : 0 < f3) (hf4 : 0 < f4) (hf5 : 0 < f5)
    (hodd : q1 % 2 = 1) (hcov : covB b1 b2 b3 q1 = false)
    (hlt : PF b1 b2 b3 * q1 ^ f1 * q2 ^ f2 * q3 ^ f3 * q4 ^ f4 * q5 ^ f5 < 10 ^ 21) (hw : (PF b1 b2 b3 * q1 ^ f1 * q2 ^ f2 * q3 ^ f3 * q4 ^ f4 * q5 ^ f5).Weird)
    (hdef : ∀ d ∈ (PF b1 b2 b3 * q1 ^ f1 * q2 ^ f2 * q3 ^ f3 * q4 ^ f4 * q5 ^ f5).properDivisors, d.Deficient) : False := by
  have k1 := 𝒵               hf1.ne' q1
  have z1 := hp1.pos
  have k2 := 𝒵               hf2.ne' q2
  have z2 := hp2.pos
  have l2 : 23 ≤ q2 := by omega
  have k3 := 𝒵               hf3.ne' q3
  have z3 := hp3.pos
  have l3 : 25 ≤ q3 := by omega
  have k4 := 𝒵               hf4.ne' q4
  have z4 := hp4.pos
  have l4 : 27 ≤ q4 := by omega
  have k5 := 𝒵               hf5.ne' q5
  have z5 := hp5.pos
  have l5 : 29 ≤ q5 := by omega
  have hP := P0_le hb1 hb2 hb3
  have hPd := P0_dvd hb1 hb2 hb3
  have hPpos : 0 < PF b1 b2 b3 := by omega
  have s0 : PF b1 b2 b3 * 9454725 < 10 ^ 21 := by
    calc PF b1 b2 b3 * 9454725 = PF b1 b2 b3 * (21 * 23 * 25 * 27 * 29) := by norm_num
      _ ≤ PF b1 b2 b3 * (q1 ^ f1 * q2 ^ f2 * q3 ^ f3 * q4 ^ f4 * q5 ^ f5) := 𝒥                   _ (𝒩              (𝒩              (𝒩              (𝒩              ((show 21 ≤ q1 ^ f1 by omega)) (show 23 ≤ q2 ^ f2 by omega)) (show 25 ≤ q3 ^ f3 by omega)) (show 27 ≤ q4 ^ f4 by omega)) (show 29 ≤ q5 ^ f5 by omega))
      _ = PF b1 b2 b3 * q1 ^ f1 * q2 ^ f2 * q3 ^ f3 * q4 ^ f4 * q5 ^ f5 := by ring
      _ < 10 ^ 21 := hlt
  have s1 : PF b1 b2 b3 * q1 ^ f1 * RQ q1 < 10 ^ 21 := by
    calc PF b1 b2 b3 * q1 ^ f1 * RQ q1 = PF b1 b2 b3 * q1 ^ f1 * ((q1 + 2) * (q1 + 4) * (q1 + 6) * (q1 + 8)) := by rfl
      _ ≤ PF b1 b2 b3 * q1 ^ f1 * (q2 ^ f2 * q3 ^ f3 * q4 ^ f4 * q5 ^ f5) := 𝒥                   _ (𝒩              (𝒩              (𝒩              ((show q1 + 2 ≤ q2 ^ f2 by omega)) (show q1 + 4 ≤ q3 ^ f3 by omega)) (show q1 + 6 ≤ q4 ^ f4 by omega)) (show q1 + 8 ≤ q5 ^ f5 by omega))
      _ = PF b1 b2 b3 * q1 ^ f1 * q2 ^ f2 * q3 ^ f3 * q4 ^ f4 * q5 ^ f5 := by ring
      _ < 10 ^ 21 := hlt
  have sz0 : PF b1 b2 b3 * q1 ^ 5 < 10 ^ 21 := by
    calc PF b1 b2 b3 * q1 ^ 5 = PF b1 b2 b3 * (q1 * q1 * q1 * q1 * q1) := by ring
      _ ≤ PF b1 b2 b3 * (q1 ^ f1 * q2 ^ f2 * q3 ^ f3 * q4 ^ f4 * q5 ^ f5) := 𝒥                   _ (𝒩              (𝒩              (𝒩              (𝒩              ((show q1 ≤ q1 ^ f1 by omega)) (show q1 ≤ q2 ^ f2 by omega)) (show q1 ≤ q3 ^ f3 by omega)) (show q1 ≤ q4 ^ f4 by omega)) (show q1 ≤ q5 ^ f5 by omega))
      _ = PF b1 b2 b3 * q1 ^ f1 * q2 ^ f2 * q3 ^ f3 * q4 ^ f4 * q5 ^ f5 := by ring
      _ < 10 ^ 21 := hlt
  have sz1 : PF b1 b2 b3 * q1 ^ f1 * q2 ^ 4 < 10 ^ 21 := by
    calc PF b1 b2 b3 * q1 ^ f1 * q2 ^ 4 = PF b1 b2 b3 * q1 ^ f1 * (q2 * q2 * q2 * q2) := by ring
      _ ≤ PF b1 b2 b3 * q1 ^ f1 * (q2 ^ f2 * q3 ^ f3 * q4 ^ f4 * q5 ^ f5) := 𝒥                   _ (𝒩              (𝒩              (𝒩              ((show q2 ≤ q2 ^ f2 by omega)) (show q2 ≤ q3 ^ f3 by omega)) (show q2 ≤ q4 ^ f4 by omega)) (show q2 ≤ q5 ^ f5 by omega))
      _ = PF b1 b2 b3 * q1 ^ f1 * q2 ^ f2 * q3 ^ f3 * q4 ^ f4 * q5 ^ f5 := by ring
      _ < 10 ^ 21 := hlt
  have sz2 : PF b1 b2 b3 * q1 ^ f1 * q2 ^ f2 * q3 ^ 3 < 10 ^ 21 := by
    calc PF b1 b2 b3 * q1 ^ f1 * q2 ^ f2 * q3 ^ 3 = PF b1 b2 b3 * q1 ^ f1 * q2 ^ f2 * (q3 * q3 * q3) := by ring
      _ ≤ PF b1 b2 b3 * q1 ^ f1 * q2 ^ f2 * (q3 ^ f3 * q4 ^ f4 * q5 ^ f5) := 𝒥                   _ (𝒩              (𝒩              ((show q3 ≤ q3 ^ f3 by omega)) (show q3 ≤ q4 ^ f4 by omega)) (show q3 ≤ q5 ^ f5 by omega))
      _ = PF b1 b2 b3 * q1 ^ f1 * q2 ^ f2 * q3 ^ f3 * q4 ^ f4 * q5 ^ f5 := by ring
      _ < 10 ^ 21 := hlt
  have sz3 : PF b1 b2 b3 * q1 ^ f1 * q2 ^ f2 * q3 ^ f3 * q4 ^ 2 < 10 ^ 21 := by
    calc PF b1 b2 b3 * q1 ^ f1 * q2 ^ f2 * q3 ^ f3 * q4 ^ 2 = PF b1 b2 b3 * q1 ^ f1 * q2 ^ f2 * q3 ^ f3 * (q4 * q4) := by ring
      _ ≤ PF b1 b2 b3 * q1 ^ f1 * q2 ^ f2 * q3 ^ f3 * (q4 ^ f4 * q5 ^ f5) := 𝒥                   _ (𝒩              ((show q4 ≤ q4 ^ f4 by omega)) (show q4 ≤ q5 ^ f5 by omega))
      _ = PF b1 b2 b3 * q1 ^ f1 * q2 ^ f2 * q3 ^ f3 * q4 ^ f4 * q5 ^ f5 := by ring
      _ < 10 ^ 21 := hlt
  have M1 : 4641 * 21 ≤ PF b1 b2 b3 * q1 ^ f1 := 𝒩              hP (show 21 ≤ q1 ^ f1 by omega)
  have M2 : 4641 * 21 * 23 ≤ PF b1 b2 b3 * q1 ^ f1 * q2 ^ f2 := 𝒩              M1 (show 23 ≤ q2 ^ f2 by omega)
  have M3 : 4641 * 21 * 23 * 25 ≤ PF b1 b2 b3 * q1 ^ f1 * q2 ^ f2 * q3 ^ f3 := 𝒩              M2 (show 25 ≤ q3 ^ f3 by omega)
  have M4 : 4641 * 21 * 23 * 25 * 27 ≤ PF b1 b2 b3 * q1 ^ f1 * q2 ^ f2 * q3 ^ f3 * q4 ^ f4 := 𝒩              M3 (show 27 ≤ q4 ^ f4 by omega)
  have nd1 : ¬ q1 ∣ PF b1 b2 b3 := ndvdPF hp1 (by omega)
  have nd2 : ¬ q2 ∣ PF b1 b2 b3 * q1 ^ f1 := ndvd_mul2 hp2 (ndvdPF hp2 (by omega)) (ndvd_pow hp2 hp1 (by omega))
  have nd3 : ¬ q3 ∣ PF b1 b2 b3 * q1 ^ f1 * q2 ^ f2 := ndvd_mul2 hp3 (ndvd_mul2 hp3 (ndvdPF hp3 (by omega)) (ndvd_pow hp3 hp1 (by omega))) (ndvd_pow hp3 hp2 (by omega))
  have nd4 : ¬ q4 ∣ PF b1 b2 b3 * q1 ^ f1 * q2 ^ f2 * q3 ^ f3 := ndvd_mul2 hp4 (ndvd_mul2 hp4 (ndvd_mul2 hp4 (ndvdPF hp4 (by omega)) (ndvd_pow hp4 hp1 (by omega))) (ndvd_pow hp4 hp2 (by omega))) (ndvd_pow hp4 hp3 (by omega))
  have nd5 : ¬ q5 ∣ PF b1 b2 b3 * q1 ^ f1 * q2 ^ f2 * q3 ^ f3 * q4 ^ f4 := ndvd_mul2 hp5 (ndvd_mul2 hp5 (ndvd_mul2 hp5 (ndvd_mul2 hp5 (ndvdPF hp5 (by omega)) (ndvd_pow hp5 hp1 (by omega))) (ndvd_pow hp5 hp2 (by omega))) (ndvd_pow hp5 hp3 (by omega))) (ndvd_pow hp5 hp4 (by omega))
  have hApos : 0 < PF b1 b2 b3 * q1 ^ f1 * q2 ^ f2 * q3 ^ f3 * q4 ^ f4 := 𝒱           (𝒱           (𝒱           (𝒱           (hPpos) (pow_pos z1 _)) (pow_pos z2 _)) (pow_pos z3 _)) (pow_pos z4 _)
  have hlt2 : PF b1 b2 b3 * q1 ^ f1 * q2 ^ f2 * q3 ^ f3 * q4 ^ f4 * 2 ≤ PF b1 b2 b3 * q1 ^ f1 * q2 ^ f2 * q3 ^ f3 * q4 ^ f4 * q5 ^ f5 := 𝒥                   _ (by omega)
  have hPA : PF b1 b2 b3 ∣ PF b1 b2 b3 * q1 ^ f1 * q2 ^ f2 * q3 ^ f3 * q4 ^ f4 := Dvd.dvd.mul_right (Dvd.dvd.mul_right (Dvd.dvd.mul_right (Dvd.dvd.mul_right (dvd_refl _) _) _) _) _
  rcases box_dec (box_all hb1 hb2 hb3 s0) s0 with hab0 | ⟨hbase, hqs⟩
  · have := 𝓆             hApos hPA
    exact nd_contra hdef (d := PF b1 b2 b3) (Dvd.dvd.mul_right hPA _) (by omega) (by rw [sigPF]; exact hab0)
  obtain ⟨PB, RB⟩ := pp_of_baseOK (sigPF b1 b2 b3) hbase
  have hcase := case_dec (qs_dec hqs hp1 l1 hodd hf1 s1 hP) s1 hcov
  have hσ1 : ∑ d ∈ (PF b1 b2 b3 * q1 ^ f1).divisors, d = SF b1 b2 b3 * sigmaPE q1 f1 := by rw [sig_mul_pow hp1 nd1 f1, sigPF]
  rcases hcase with hcut | ⟨hk1, hcase⟩
  · have ht : tailA 3 (q1 + 2) (PF b1 b2 b3 * q1 ^ f1) (PF b1 b2 b3 * q1 ^ f1 * q2 ^ f2 * q3 ^ f3 * q4 ^ f4 * q5 ^ f5) := by
      simp only [tailA]
      exact ⟨q2, f2, hp2, hc2, nd2, hf2, q3, f3, hp3, hc3, nd3, hf3, q4, f4, hp4, hc4, nd4, hf4, q5, f5, rfl, hp5, hc5, nd5, hf5⟩
    rw [← hσ1] at hcut
    exact (ab_cutA ht (𝒱           hPpos (pow_pos z1 _)) (by omega) hcut hw.1).elim
  rcases hcase with ⟨hgm, hho⟩ | hbb
  · have g1 : Nat.gcd (SF b1 b2 b3 * sigmaPE q1 f1) (2 * (PF b1 b2 b3 * q1 ^ f1)) ∣ ∑ d ∈ (PF b1 b2 b3 * q1 ^ f1).divisors, d := by
      rw [hσ1]; exact 𝓰                _ _
    have g2 : Nat.gcd (SF b1 b2 b3 * sigmaPE q1 f1) (2 * (PF b1 b2 b3 * q1 ^ f1)) ∣ 2 * (PF b1 b2 b3 * q1 ^ f1) := 𝓬                 _ _
    have G1 := grow (by omega) hPd PB RB hp1 nd1 l1 hk1 f1
    have c1 := carry (e := f2) hp2 nd2 g1 g2
    have G2 := grow (by omega) (Dvd.dvd.mul_right (hPd) _) G1.1 G1.2 hp2 nd2 (by omega)
      (size_ok (QB := 10065) sz1 M1 (by norm_num) (by norm_num)) f2
    have c2 := carry (e := f3) hp3 nd3 c1.1 c1.2
    have G3 := grow (by omega) (Dvd.dvd.mul_right (Dvd.dvd.mul_right (hPd) _) _) G2.1 G2.2 hp3 nd3 (by omega)
      (size_ok (QB := 76410) sz2 M2 (by norm_num) (by norm_num)) f3
    have c3 := carry (e := f4) hp4 nd4 c2.1 c2.2
    have G4 := grow (by omega) (Dvd.dvd.mul_right (Dvd.dvd.mul_right (Dvd.dvd.mul_right (hPd) _) _) _) G3.1 G3.2 hp4 nd4 (by omega)
      (size_ok (QB := 4224261) sz3 M3 (by norm_num) (by norm_num)) f4
    exact hw.2 (finish (by omega) (Dvd.dvd.mul_right (Dvd.dvd.mul_right (Dvd.dvd.mul_right (Dvd.dvd.mul_right (hPd) _) _) _) _) G4.1 G4.2 hp5 nd5 (by omega) hf5 c3.1 c3.2 hgm hho hw.1 hdef)
  · have G1 := grow (by omega) hPd PB RB hp1 nd1 l1 hk1 f1
    have G2 := grow (by omega) (Dvd.dvd.mul_right (hPd) _) G1.1 G1.2 hp2 nd2 (by omega)
      (size_ok (QB := 10065) sz1 M1 (by norm_num) (by norm_num)) f2
    have G3 := grow (by omega) (Dvd.dvd.mul_right (Dvd.dvd.mul_right (hPd) _) _) G2.1 G2.2 hp3 nd3 (by omega)
      (size_ok (QB := 76410) sz2 M2 (by norm_num) (by norm_num)) f3
    have G4 := grow (by omega) (Dvd.dvd.mul_right (Dvd.dvd.mul_right (Dvd.dvd.mul_right (hPd) _) _) _) G3.1 G3.2 hp4 nd4 (by omega)
      (size_ok (QB := 4224261) sz3 M3 (by norm_num) (by norm_num)) f4
    rw [← hσ1] at hbb
    have ht : tailC 3 (q1 + 2) (PF b1 b2 b3 * q1 ^ f1) (PF b1 b2 b3 * q1 ^ f1 * q2 ^ f2 * q3 ^ f3 * q4 ^ f4 * q5 ^ f5) := by
      simp only [tailC]
      exact ⟨q2, f2, hp2, hc2, nd2, hf2, q3, f3, hp3, hc3, nd3, hf3, q4, f4, hp4, hc4, nd4, hf4, q5, f5, rfl, hp5, hc5, nd5, hf5, G4.1, G4.2⟩
    have hNle : PF b1 b2 b3 * q1 ^ f1 * q2 ^ f2 * q3 ^ f3 * q4 ^ f4 * q5 ^ f5 ≤ 10 ^ 21 - 1 := by omega
    exact hw.2 (gBB_sound 3 (q1 + 2) _ _ _ hbb ht (Nat.div_le_div_right hNle)
      (le_trans hP (𝒹                       _ (pow_pos z1 _))) (Dvd.dvd.mul_right hPd _)
      (by omega) (by omega) (by omega) hw.1 hdef)

end Erdos470S210A68

theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H4_R2_H3_R2_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H3_R1.H1 := by
  dsimp only [OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H4_R2_H3_R2_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H3_R1.H1]
  intro hprem xs ys hm hpw
  obtain ⟨prem0, -, -, -, -⟩ := hprem
  obtain ⟨hs, ht, hl⟩ := hm
  rcases xs with _ | ⟨⟨a0, b0⟩, _ | ⟨⟨a1, b1⟩, _ | ⟨⟨a2, b2⟩, _ | ⟨⟨a3, b3⟩, _ | ⟨x4, xs⟩⟩⟩⟩⟩ <;> simp at hs
  obtain ⟨⟨-, rfl, -, hb0⟩, ⟨hpa1, rfl, hb1⟩, ⟨hpa2, rfl, hb2⟩, ⟨hpa3, rfl, hb3⟩⟩ := hs
  subst hb0
  rcases ys with _ | ⟨⟨q1, f1⟩, ys⟩
  · simp at hl
  have ht' := ht
  simp only [𝓔              ] at ht'
  obtain ⟨hc1, h2q1, hp1, hodd1, hf1, hrest⟩ := ht'
  by_cases hcv : Erdos470S210A68.covB b1 b2 b3 q1 = true
  · simp only [Erdos470S210A68.covB, decide_eq_true_eq] at hcv
    have hx0 := hcv
    exact prem0 [(3, 1), (7, b1), (13, b2), (17, b3)] ((q1, f1) :: ys) ⟨List.Forall₂.cons ⟨by norm_num, rfl, by norm_num, fun _ => rfl⟩ (List.Forall₂.cons ⟨hpa1, rfl, by omega, fun h => absurd h (by decide)⟩ (List.Forall₂.cons ⟨hpa2, rfl, by omega, fun h => absurd h (by decide)⟩ (List.Forall₂.cons ⟨hpa3, rfl, by omega, fun h => absurd h (by decide)⟩ (List.Forall₂.nil)))),
      by simp only [𝓔              ]; exact ⟨by omega, h2q1, hp1, hodd1, hf1, hrest⟩, hl⟩ hpw
  · have hcv' : Erdos470S210A68.covB b1 b2 b3 q1 = false := by simpa using hcv
    rcases ys with _ | ⟨⟨q2, f2⟩, _ | ⟨⟨q3, f3⟩, _ | ⟨⟨q4, f4⟩, _ | ⟨⟨q5, f5⟩, _ | ⟨y6, ys⟩⟩⟩⟩⟩ <;> simp at hl
    simp only [𝓔              , 𝔓             ] at hrest
    obtain ⟨hc2, -, hp2, -, hf2, hc3, -, hp3, -, hf3, hc4, -, hp4, -, hf4, hc5, -, hp5, -, hf5, -⟩ := hrest
    suffices H : ∀ N : ℕ, N = Erdos470S210A68.PF b1 b2 b3 * q1 ^ f1 * q2 ^ f2 * q3 ^ f3 * q4 ^ f4 * q5 ^ f5 → N < 10 ^ 21 → N.Weird →
        (∀ d ∈ N.properDivisors, d.Deficient) → False by
      exact H _ (by simp only [Erdos470S210A68.PF, 𝔔               , 𝔍              , 𝔒            , 𝔑           ,
        𝔉             , 𝔈            ]; ring)
    rintro N rfl hlt hw hdef
    exact Erdos470S210A68.mainC hb1 hb2 hb3 hp1 hp2 hp3 hp4 hp5 hc1 hc2 hc3 hc4 hc5 hf1 hf2 hf3 hf4 hf5 (Nat.odd_iff.1 hodd1) hcv' hlt hw hdef
