import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H4_R2_H3_R2_H3_R1_H2_R1_H2_R1_H2_R1_H4_R1
open ArithmeticFunction renaming sigma → 𝓁,sigma_apply → 𝓨,isMultiplicative_sigma → 𝓩
open Bool renaming and_eq_true → 𝒬,and_self → 𝒱,not_false → 𝒳,or_eq_true → 𝒶,false_or → 𝓔,or_true → 𝓗,not_eq_true' → 𝓦,not_true → 𝓬,true_or → 𝔔
open Finset renaming sum_insert → 𝓋,sdiff_subset → 𝓚,sum_sdiff → 𝓢,mem_image → 𝓣,sum_union → 𝓵,sum_range_succ → 𝓶,sum_image → 𝓷,subset_insert → 𝓸,range → 𝓹,mul_sum → 𝓺,mem_union → 𝓻,insert_subset_insert → 𝓼,empty_subset → 𝓽,disjoint_left → 𝓾
open List renaming forall_mem_cons → 𝒜,mem_range'_1 → 𝒢,range' → 𝒩,mem_filter → 𝒯,mem_flatMap → 𝒰,mem_map → 𝒵,all_eq_true → 𝒹,mem_cons_of_mem → 𝒽,mem_cons_self → 𝒿,contains_iff_mem → 𝓇,mem_cons → 𝓉,mem_toFinset → 𝓍,nodup_cons → 𝓐,foldr_cons → 𝓑,nodup_nil → 𝓒,mem_singleton → 𝓠,any_eq_false → 𝓥,toFinset_cons → 𝓿,sum_toFinset → 𝔀,range'_append → 𝔁,range → 𝔂,prod_nil → 𝔃,prod_cons → 𝔄,not_mem_nil → 𝔅,nil_append → 𝔇,mem_singleton_self → 𝔈,mem_reverse → 𝔉,mem_range' → 𝔊,mem_append → 𝔍,map_nil → 𝔎,map_cons → 𝔏,foldr_nil → 𝔐,cons_append → 𝔑,any_eq_true → 𝔒,all_append → 𝔓
open Nat renaming mul_le_mul_right → 𝒞,mul_le_mul_left → 𝒥,mul_le_mul → 𝒦,mem_properDivisors → 𝒲,le_self_pow → 𝒴,mul_pos → 𝒷,not_le → 𝒸,le_mul_of_pos_right → 𝒻,pow_le_pow_left → 𝒾,dvd_of_mod_eq_zero → 𝓀,pow_le_pow_right → 𝓂,mul_lt_mul_of_pos_left → 𝓃,le_of_dvd → 𝓅,mul_div_cancel_left → 𝓆,mul_add → 𝓈,Deficient → 𝓊,eq_or_lt_of_le → 𝓌,self_notMem_properDivisors → 𝓎,insert_self_properDivisors → 𝓏,one_le_pow → 𝓓,lt_of_mul_lt_mul_left → 𝓖,mul_comm → 𝓘,lt_or_ge → 𝓙,le_div_iff_mul_le → 𝓛,mul_dvd_mul_left → 𝓜,gcd_dvd_right → 𝓧,mem_divisors → 𝓪,gcd_dvd_left → 𝓫,Abundant → 𝓭,sub_mul → 𝓯,dvd_sub → 𝓰,mod_lt → 𝓱


/-! Proof of Erdos470.erdos_470.variants.odd_weird_10_pow_21.R1.H1.R2.H3.R1.H4.R2.H3.R2.H3.R1.H2.R1.H2.R1.H2.R1.H4.R1.H1 (s199, the s185 and s188 general gap method as extended by s193 and s199). The link fixes the prefix and leaves 5 more primes, the first at least 31. Premises of this step cover the listed first primes and exponent cases. Otherwise a kernel table checks, for every exponent box of the prefix, either abundance of the prefix, or a subset-sum interval for its proper divisors (threshold 14, small sums other than 2, 7, 10, 13 come from divisors of 15675) and, for every first prime and exponent, either a gcd g of sigma(n1) and 2 n1 with g at least 6 and no hole a multiple of g, or a bounded search over the later primes (s199) in which every branch ends in a non-deficient proper divisor, a gcd test as above, or a last-prime check: abundance bounds the last prime, at exponent 2 or more it is forced, and the subset-sum gap left at the last step is not a hole. The gap argument then grows the subset sums along each later prime and closes with the complement lemma. Divisor-sum lemmas, subset-sum intervals and the complement lemma follow the box proofs of bdolan02 (PRs 235310, 235023) and the s185 and s188 files. -/
namespace Erdos470S199A112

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
    sigmaPE p e = ∑ i ∈ 𝓹            (e + 1), p ^ i := by
  induction e with
  | zero => simp [sigmaPE]
  | succ e ih => rw [sigmaPE, 𝓶                    , ih]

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
  have h1 : (𝓁                        1) (a * b) =
      (𝓁                        1) a * (𝓁                        1) b :=
    𝓩.map_mul_of_coprime                                         h
  simpa [𝓨                             ] using h1

private lemma pseudoperfect_of_complement {n : ℕ} (hn : 0 < n)
    (hAb : 2 * n < ∑ d ∈ n.divisors, d)
    {T : Finset ℕ} (hT : T ⊆ n.properDivisors)
    (hsum : ∑ d ∈ T, d = (∑ d ∈ n.divisors, d) - 2 * n) :
    n.Pseudoperfect := by
  have hsplit : ∑ d ∈ n.divisors, d = (∑ d ∈ n.properDivisors, d) + n := by
    rw [← 𝓏                              hn.ne', 𝓋                 𝓎                             ]; omega
  refine ⟨hn, n.properDivisors \ T, 𝓚                  , ?_⟩
  have hsdiff := 𝓢                (f := fun d : ℕ => d) hT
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
    simp only [pushIv, 𝓠                 ] at hj
    subst hj
    exact hiv t ht1 ht2
  | cons hd tl =>
    rcases hd with ⟨a, b⟩
    dsimp only [pushIv]
    split_ifs with h
    · intro j hj t ht1 ht2
      rcases 𝓉.mp             hj with rfl | htl
      · by_cases htb : t ≤ b
        · exact hacc (a, b) (𝒿                  ..) t ht1 htb
        · exact hiv t (by omega) (by omega)
      · exact hacc j (𝒽                    _ htl) t ht1 ht2
    · intro j hj t ht1 ht2
      rcases 𝓉.mp             hj with rfl | htl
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
    simp only [mergeIvsRev, 𝔍              ] at hj
    rcases hj with (h | h) | h
    exacts [hxs j h t ht1 ht2, hys j h t ht1 ht2, hacc j h t ht1 ht2]
  | _ + 1, [], [], acc, _, _, hacc => hacc
  | fuel + 1, x :: xs, [], acc, hxs, _, hacc =>
    validIvs_mergeIvsRev fuel xs [] (pushIv x acc)
      (fun j hj => hxs j (𝒽                    _ hj))
      (fun _ h => nomatch h)
      (validIvs_pushIv (hxs x (𝒿                  ..)) hacc)
  | fuel + 1, [], y :: ys, acc, _, hys, hacc =>
    validIvs_mergeIvsRev fuel [] ys (pushIv y acc)
      (fun _ h => nomatch h)
      (fun j hj => hys j (𝒽                    _ hj))
      (validIvs_pushIv (hys y (𝒿                  ..)) hacc)
  | fuel + 1, x :: xs, y :: ys, acc, hxs, hys, hacc => by
    dsimp only [mergeIvsRev]
    split_ifs
    · exact validIvs_mergeIvsRev fuel xs (y :: ys) (pushIv x acc)
        (fun j hj => hxs j (𝒽                    _ hj)) hys
        (validIvs_pushIv (hxs x (𝒿                  ..)) hacc)
    · exact validIvs_mergeIvsRev fuel (x :: xs) ys (pushIv y acc)
        hxs (fun j hj => hys j (𝒽                    _ hj))
        (validIvs_pushIv (hys y (𝒿                  ..)) hacc)

private def mergeIvs (xs ys : List (ℕ × ℕ)) : List (ℕ × ℕ) :=
  (mergeIvsRev (xs.length + ys.length + 1) xs ys []).reverse

private lemma validIvs_mergeIvs {S : Finset ℕ} {xs ys : List (ℕ × ℕ)}
    (hxs : ValidIvs S xs) (hys : ValidIvs S ys) :
    ValidIvs S (mergeIvs xs ys) := by
  intro j hj t ht1 ht2
  exact validIvs_mergeIvsRev _ xs ys [] hxs hys (fun _ h => nomatch h) j (𝔉.mp                hj) t ht1 ht2

private def stepIvs (ivs : List (ℕ × ℕ)) (x : ℕ) : List (ℕ × ℕ) :=
  mergeIvs ivs (ivs.map fun iv => (iv.1 + x, iv.2 + x))

private lemma validIvs_stepIvs {S : Finset ℕ} {x : ℕ} {ivs : List (ℕ × ℕ)}
    (hx : x ∉ S) (h : ValidIvs S ivs) :
    ValidIvs (insert x S) (stepIvs ivs x) := by
  apply validIvs_mergeIvs
  · intro j hj t ht1 ht2
    obtain ⟨T, hT, hs⟩ := h j hj t ht1 ht2
    exact ⟨T, Finset.Subset.trans hT (𝓸                    x S), hs⟩
  · intro j hj t ht1 ht2
    obtain ⟨iv, hiv, rfl⟩ := 𝒵.mp            hj
    obtain ⟨T, hT, hs⟩ := h iv hiv (t - x) (by omega) (by omega)
    have hnx : x ∉ T := fun hxt => hx (hT hxt)
    refine ⟨insert x T, 𝓼                           x hT, ?_⟩
    rw [𝓋                 hnx, hs]; omega

private def subsetSumIvs : List ℕ → List (ℕ × ℕ)
  | [] => [(0, 0)]
  | x :: xs => stepIvs (subsetSumIvs xs) x

private lemma validIvs_subsetSumIvs : ∀ (l : List ℕ), l.Nodup → ValidIvs l.toFinset (subsetSumIvs l)
  | [], _ => by
    intro j hj t ht1 ht2
    simp only [subsetSumIvs, 𝓠                 ] at hj
    subst hj
    refine ⟨∅, 𝓽                   _, ?_⟩
    simp; omega
  | x :: xs, hnd => by
    obtain ⟨hx, hnd'⟩ := 𝓐.mp               hnd
    have hnot : x ∉ xs.toFinset := by simpa [𝓍                ] using hx
    have ih := validIvs_subsetSumIvs xs hnd'
    have hstep := validIvs_stepIvs hnot ih
    simpa [subsetSumIvs, 𝓿                 ] using hstep

private def nodupBool : List ℕ → Bool
  | [] => true
  | x :: xs => !(xs.contains x) && nodupBool xs

private lemma nodup_of_nodupBool : ∀ {l : List ℕ}, nodupBool l = true → l.Nodup
  | [], _ => 𝓒             
  | x :: xs, h => by
    simp only [nodupBool, 𝒬               , 𝓦                ] at h
    refine 𝓐.mpr               ⟨?_, nodup_of_nodupBool h.2⟩
    intro hmem
    have : xs.contains x = true := 𝓇.mpr                     hmem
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
  (fs.foldr (fun pe acc => acc.flatMap (fun d => (𝔂          (pe.2 + 1)).map (fun i => d * pe.1 ^ i))) [1]).foldr insD []

private def containedB (ivs' ivs : List (ℕ × ℕ)) : Bool :=
  ivs'.all (fun iv => ivs.any (fun iv0 => decide (iv0.1 ≤ iv.1) && decide (iv.2 ≤ iv0.2)))

private lemma validIvs_contained {S : Finset ℕ} {ivs ivs' : List (ℕ × ℕ)} (hv : ValidIvs S ivs)
    (hc : containedB ivs' ivs = true) : ValidIvs S ivs' := by
  intro iv hiv t h1 h2
  obtain ⟨iv0, hiv0, h0⟩ := 𝔒.mp                (𝒹.mp                hc iv hiv)
  simp only [𝒬               , decide_eq_true_eq] at h0
  exact hv iv0 hiv0 t (by omega) (by omega)

private lemma sum_div_split {n : ℕ} (hn : 0 < n) :
    ∑ d ∈ n.divisors, d = (∑ d ∈ n.properDivisors, d) + n := by
  rw [← 𝓏                              hn.ne', 𝓋                 𝓎                             ]
  omega

private lemma combine {A q B : ℕ} (hA : 0 < A) (hq : q.Prime) (hqA : ¬ q ∣ A) (hAB : A ∣ B)
    (hB : 0 < B) {U V : Finset ℕ} (hU : U ⊆ A.divisors) (hV : V ⊆ B.properDivisors) :
    ∃ T ⊆ (q * B).properDivisors, ∑ d ∈ T, d = ∑ d ∈ U, d + q * ∑ d ∈ V, d := by
  refine ⟨U ∪ V.image (fun v => q * v), ?_, ?_⟩
  · intro x hx
    rcases 𝓻.mp                hx with hx | hx
    · have hxA := 𝓪.mp                (hU hx)
      have h1 := 𝓅             hA hxA.1
      have h2 := 𝓅             hB hAB
      have h3 := hq.two_le
      rw [𝒲                     ]
      refine ⟨dvd_trans hxA.1 (dvd_trans hAB (dvd_mul_left B q)), ?_⟩
      nlinarith
    · obtain ⟨v, hv, rfl⟩ := 𝓣.mp                hx
      have hv' := 𝒲.mp                      (hV hv)
      rw [𝒲                     ]
      exact ⟨𝓜                    q hv'.1, 𝓃                          hv'.2 hq.pos⟩
  · have hdisj : Disjoint U (V.image (fun v => q * v)) := by
      rw [𝓾                   ]
      intro x hxU hxV
      obtain ⟨v, _, rfl⟩ := 𝓣.mp                hxV
      exact hqA (dvd_trans (dvd_mul_right q v) (𝓪.mp                (hU hxU)).1)
    rw [𝓵                hdisj, 𝓷               
      (fun a _ b _ h => Nat.eq_of_mul_eq_mul_left hq.pos h), 𝓺             ]

private lemma sig_mul_pow {A q : ℕ} (hq : q.Prime) (hqA : ¬ q ∣ A) (j : ℕ) :
    ∑ d ∈ (A * q ^ j).divisors, d = (∑ d ∈ A.divisors, d) * sigmaPE q j := by
  rw [sum_divisors_mul_coprime
    (Nat.Coprime.pow_right _ ((Nat.Prime.coprime_iff_not_dvd hq).2 hqA).symm),
    sum_divisors_prime_pow_eq_sigmaPE hq]


private lemma sigmaPE_one (q : ℕ) : sigmaPE q 1 = q + 1 := by
  simp only [sigmaPE]; ring

/- ### Subset sums grow along a coprime prime power (threshold 14) -/

private def PP (A : ℕ) : Prop :=
  ∀ t, 14 ≤ t → t + 14 + A ≤ ∑ d ∈ A.divisors, d → ∃ U ⊆ A.properDivisors, ∑ d ∈ U, d = t

private def holes : List ℕ := [2, 7, 10, 13]

private def bad (b : ℕ) : Bool := holes.contains b

private def holesOK (g : ℕ) : Bool := holes.all (fun h => h % g != 0)

private def rep : ℕ → List ℕ
  | 1 => [1]
  | 3 => [3]
  | 4 => [1, 3]
  | 5 => [5]
  | 6 => [1, 5]
  | 8 => [3, 5]
  | 9 => [1, 3, 5]
  | 11 => [11]
  | 12 => [1, 11]
  | _ => []

private def shf : ℕ → ℕ
  | 2 => 1
  | 7 => 1
  | 10 => 1
  | 13 => 1
  | _ => 0

private lemma rep_ok : ∀ b, b < 14 → bad b = false →
    (rep b).sum = b ∧ (rep b).Nodup ∧ ∀ x ∈ rep b, 15675 % x = 0 ∧ x < 15675 := by decide

private lemma shift_ok : ∀ b, b < 14 → bad b = true →
    bad (b - shf b) = false ∧ shf b ≤ b ∧ shf b ≤ 1 := by decide

private lemma holes_bad {g G : ℕ} (hh : holesOK g = true) (hd : g ∣ G) : bad G = false := by
  cases hb : bad G
  · rfl
  · exfalso
    have hm : G ∈ holes := 𝓇.mp                     hb
    have h2 := 𝒹.mp                hh G hm
    rw [Nat.mod_eq_zero_of_dvd hd] at h2
    exact absurd h2 (by decide)

private lemma small_rep {B b : ℕ} (hP0 : 15675 ∣ B) (hB : 15675 ≤ B) (hb : b < 14) (hbad : bad b = false) :
    ∃ V ⊆ B.properDivisors, ∑ d ∈ V, d = b := by
  obtain ⟨hs, hnd, hx⟩ := rep_ok b hb hbad
  refine ⟨(rep b).toFinset, ?_, ?_⟩
  · intro x hxm
    have hx' := hx x (𝓍.mp                 hxm)
    rw [𝒲                     ]
    exact ⟨dvd_trans (𝓀                      hx'.1) hP0, by omega⟩
  · rw [𝔀                 _ hnd]
    simpa using hs

private lemma half_core {A q B : ℕ} (hA : 15675 ≤ A) (hP0 : 15675 ∣ A) (hq : q.Prime) (hqA : ¬ q ∣ A)
    (hAB : A ∣ B) (hAleB : A ≤ B) (hPA : PP A) (hPB : PP B)
    (h1 : 2 * q + 27 + A ≤ ∑ d ∈ A.divisors, d)
    (h2 : (∑ d ∈ A.divisors, d) + 28 * q + q * A ≤ q * ∑ d ∈ A.divisors, d)
    (hmono : (∑ d ∈ A.divisors, d) + B ≤ (∑ d ∈ B.divisors, d) + A)
    (t : ℕ) (ht : 14 ≤ t)
    (ht2 : 2 * t + q * B ≤ (∑ d ∈ A.divisors, d) + q * ∑ d ∈ B.divisors, d) :
    ∃ U ⊆ (q * B).properDivisors, ∑ d ∈ U, d = t := by
  have hq2 := hq.two_le
  have hdm := Nat.div_add_mod (t - 14) q
  have hml := 𝓱          (t - 14) hq.pos
  obtain ⟨a, b, hab, ha3, haq, hbb, hbt⟩ : ∃ a b, t = a + q * b ∧ 14 ≤ a ∧ a ≤ 2 * q + 13 ∧
      (b < 14 → bad b = false) ∧ q * b + 14 ≤ t := by
    by_cases hbad : (t - 14) / q < 14 ∧ bad ((t - 14) / q) = true
    · obtain ⟨hb1, hb2, hb3⟩ := shift_ok _ hbad.1 hbad.2
      have hqs : q * shf ((t - 14) / q) ≤ q * 1 := 𝒥                   q hb3
      have hqb : q * shf ((t - 14) / q) ≤ q * ((t - 14) / q) := 𝒥                   q hb2
      have hsub : q * ((t - 14) / q - shf ((t - 14) / q)) =
          q * ((t - 14) / q) - q * shf ((t - 14) / q) := Nat.mul_sub _ _ _
      exact ⟨14 + (t - 14) % q + q * shf ((t - 14) / q), (t - 14) / q - shf ((t - 14) / q),
        by omega, by omega, by omega, fun _ => hb1, by omega⟩
    · refine ⟨14 + (t - 14) % q, (t - 14) / q, by omega, by omega, by omega, ?_, by omega⟩
      intro hlt
      cases hbq : bad ((t - 14) / q)
      · rfl
      · exact absurd ⟨hlt, hbq⟩ hbad
  obtain ⟨U, hU, hUs⟩ := hPA a ha3 (by omega)
  have hV : ∃ V ⊆ B.properDivisors, ∑ d ∈ V, d = b := by
    rcases 𝓙            b 14 with hb | hb
    · exact small_rep (dvd_trans hP0 hAB) (by omega) hb (hbb hb)
    · refine hPB b hb ?_
      by_contra hc
      have e1 : q * (∑ d ∈ B.divisors, d) < q * (b + 14 + B) :=
        𝓃                          (by omega) hq.pos
      have e2 : q * ((∑ d ∈ A.divisors, d) + B) ≤ q * ((∑ d ∈ B.divisors, d) + A) :=
        𝒥                   q hmono
      simp only [𝓈          ] at e1 e2
      omega
  obtain ⟨V, hVs, hVsum⟩ := hV
  obtain ⟨W, hW, hWs⟩ := combine (by omega) hq hqA hAB (by omega)
    (hU.trans Nat.properDivisors_subset_divisors) hVs
  exact ⟨W, hW, by rw [hWs, hUs, hVsum, hab]⟩

private lemma step {A q : ℕ} (hA : 15675 ≤ A) (hP0 : 15675 ∣ A) (hq : q.Prime) (hqA : ¬ q ∣ A) (hP : PP A)
    (h1 : 2 * q + 27 + A ≤ ∑ d ∈ A.divisors, d)
    (h2 : (∑ d ∈ A.divisors, d) + 28 * q + q * A ≤ q * ∑ d ∈ A.divisors, d) :
    ∀ j, PP (A * q ^ j) := by
  intro j
  induction j with
  | zero => simpa using hP
  | succ j ih =>
    have hq2 := hq.two_le
    have hX : 1 ≤ q ^ j := 𝓓              _ _ hq.pos
    have hXY := sigmaPE_ge_pow q j
    have hBpos : 0 < A * q ^ j := 𝒷           (by omega) (by omega)
    have hAleB : A ≤ A * q ^ j := 𝒻                       A hX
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
      rw [𝓯          , 𝓯          , mul_one] at k2
      have k3 : A * q ^ j ≤ (∑ d ∈ A.divisors, d) * q ^ j := 𝒞                    _ hAσ
      omega
    have hsN := sum_div_split (show 0 < A * q ^ (j + 1) by rw [hN]; exact 𝒷           hq.pos hBpos)
    intro t ht3 htle
    rw [hσN] at htle hsN
    rw [hN] at htle hsN ⊢
    by_cases hh : 2 * t + q * (A * q ^ j) ≤
        (∑ d ∈ A.divisors, d) + q * ∑ d ∈ (A * q ^ j).divisors, d
    · exact half_core hA hP0 hq hqA (dvd_mul_right A _) hAleB hP ih h1 h2 hmono t ht3 hh
    · obtain ⟨U, hU, hUs⟩ := half_core hA hP0 hq hqA (dvd_mul_right A _) hAleB hP ih h1 h2 hmono
        ((∑ d ∈ A.divisors, d) + q * (∑ d ∈ (A * q ^ j).divisors, d) - q * (A * q ^ j) - t)
        (by omega) (by omega)
      refine ⟨(q * (A * q ^ j)).properDivisors \ U, 𝓚                  , ?_⟩
      have := 𝓢                (f := fun d : ℕ => d) hU
      omega

/- ### Growing the base: the condition h2 comes from the ratio sigma(A)/A >= 1898/1000 -/

private lemma grow' {A q : ℕ} (hA : 15675 ≤ A) (hP0 : 15675 ∣ A) (hP : PP A)
    (hr : 1898 * A ≤ 1000 * ∑ d ∈ A.divisors, d)
    (hq : q.Prime) (hqA : ¬ q ∣ A) (hlo : 31 ≤ q)
    (h1 : 2 * q + 27 + A ≤ ∑ d ∈ A.divisors, d) (e : ℕ) :
    PP (A * q ^ e) ∧ 1898 * (A * q ^ e) ≤ 1000 * ∑ d ∈ (A * q ^ e).divisors, d := by
  have h2 : (∑ d ∈ A.divisors, d) + 28 * q + q * A ≤ q * ∑ d ∈ A.divisors, d := by
    have k1 : q * (1898 * A) ≤ q * (1000 * ∑ d ∈ A.divisors, d) := 𝒥                   q hr
    have k2 : 31 * (∑ d ∈ A.divisors, d) ≤ q * ∑ d ∈ A.divisors, d := 𝒞                    _ hlo
    have k3 : q * 15675 ≤ q * A := 𝒥                   q hA
    have e1 : q * (1898 * A) = 1898 * (q * A) := by ring
    have e2 : q * (1000 * ∑ d ∈ A.divisors, d) = 1000 * (q * ∑ d ∈ A.divisors, d) := by ring
    rw [e1, e2] at k1
    omega
  refine ⟨step hA hP0 hq hqA hP h1 h2 e, ?_⟩
  rw [sig_mul_pow hq hqA e]
  calc 1898 * (A * q ^ e) = (1898 * A) * q ^ e := by ring
    _ ≤ (1000 * ∑ d ∈ A.divisors, d) * q ^ e := 𝒞                    _ hr
    _ ≤ (1000 * ∑ d ∈ A.divisors, d) * sigmaPE q e := 𝒥                   _ (sigmaPE_ge_pow q e)
    _ = 1000 * ((∑ d ∈ A.divisors, d) * sigmaPE q e) := by ring

private lemma grow {A q : ℕ} (hA : 15675 ≤ A) (hP0 : 15675 ∣ A) (hP : PP A)
    (hr : 1898 * A ≤ 1000 * ∑ d ∈ A.divisors, d)
    (hq : q.Prime) (hqA : ¬ q ∣ A) (hlo : 31 ≤ q) (hs : 3 * q + 31 ≤ A) (e : ℕ) :
    PP (A * q ^ e) ∧ 1898 * (A * q ^ e) ≤ 1000 * ∑ d ∈ (A * q ^ e).divisors, d :=
  grow' hA hP0 hP hr hq hqA hlo (by omega) e

private lemma size_ok {A q k M : ℕ} (QB : ℕ) (h : A * q ^ k < 10 ^ 21) (hM : M ≤ A)
    (hc : 3 * QB + 31 ≤ M + 3) (hbig : 10 ^ 21 ≤ M * QB ^ k) : 3 * q + 31 ≤ A := by
  by_contra hc'
  have hq : QB ≤ q := by omega
  have := 𝒦              hM (𝒾                   hq k)
  omega

private lemma carry {A q g e : ℕ} (hq : q.Prime) (hqA : ¬ q ∣ A) (h1 : g ∣ ∑ d ∈ A.divisors, d)
    (h2 : g ∣ 2 * A) : g ∣ ∑ d ∈ (A * q ^ e).divisors, d ∧ g ∣ 2 * (A * q ^ e) :=
  ⟨by rw [sig_mul_pow hq hqA e]; exact Dvd.dvd.mul_right h1 _,
   by rw [← mul_assoc]; exact Dvd.dvd.mul_right h2 _⟩

/- ### The last prime: g divides sigma(n) - 2n and 2b - sigma(b) for b = n/r -/

private lemma finish {A r e g : ℕ} (hA : 15675 ≤ A) (hP0 : 15675 ∣ A) (hP : PP A)
    (hr0 : 1898 * A ≤ 1000 * ∑ d ∈ A.divisors, d)
    (hr : r.Prime) (hrA : ¬ r ∣ A) (hlo : 39 ≤ r) (he : 0 < e)
    (hg1 : g ∣ ∑ d ∈ A.divisors, d) (hg2 : g ∣ 2 * A) (hgm : 6 ≤ g) (hho : holesOK g = true)
    (hab : (A * r ^ e).Abundant)
    (hdef : ∀ d ∈ (A * r ^ e).properDivisors, d.Deficient) :
    (A * r ^ e).Pseudoperfect := by
  obtain ⟨k, rfl⟩ : ∃ k, e = k + 1 := ⟨e - 1, by omega⟩
  have hr2 := hr.two_le
  have hX : 1 ≤ r ^ k := 𝓓              _ _ hr.pos
  have hApos : 0 < A := by omega
  have hBpos : 0 < A * r ^ k := 𝒷           hApos (by omega)
  have hN : A * r ^ (k + 1) = r * (A * r ^ k) := by rw [pow_succ]; ring
  have hNpos : 0 < A * r ^ (k + 1) := by rw [hN]; exact 𝒷           hr.pos hBpos
  have hBmem : A * r ^ k ∈ (A * r ^ (k + 1)).properDivisors := by
    rw [𝒲                     , hN]
    refine ⟨dvd_mul_left _ _, ?_⟩
    have := 𝒞                    (A * r ^ k) hr2
    omega
  have hBdef := hdef _ hBmem
  unfold 𝓊             at hBdef
  unfold 𝓭            at hab
  have hsB := sum_div_split hBpos
  have hsN := sum_div_split hNpos
  have hσB := sig_mul_pow hr hrA k
  have hσN : ∑ d ∈ (A * r ^ (k + 1)).divisors, d =
      (∑ d ∈ A.divisors, d) + r * ∑ d ∈ (A * r ^ k).divisors, d := by
    rw [sig_mul_pow hr hrA (k + 1), sigmaPE_succ_eq, hσB]; ring
  have gB := carry (e := k) hr hrA hg1 hg2
  have gN := carry (e := k + 1) hr hrA hg1 hg2
  have gD : g ∣ 2 * (A * r ^ k) - ∑ d ∈ (A * r ^ k).divisors, d := 𝓰           gB.2 gB.1
  have hDg : g ≤ 2 * (A * r ^ k) - ∑ d ∈ (A * r ^ k).divisors, d := 𝓅             (by omega) gD
  have gG : g ∣ (∑ d ∈ (A * r ^ (k + 1)).divisors, d) - 2 * (A * r ^ (k + 1)) := 𝓰           gN.1 gN.2
  have hGg : g ≤ (∑ d ∈ (A * r ^ (k + 1)).divisors, d) - 2 * (A * r ^ (k + 1)) :=
    𝓅             (by omega) gG
  have k1 : r * g ≤ r * (2 * (A * r ^ k) - ∑ d ∈ (A * r ^ k).divisors, d) := 𝒥                   r hDg
  have k2 : r * (2 * (A * r ^ k) - ∑ d ∈ (A * r ^ k).divisors, d) + r * ∑ d ∈ (A * r ^ k).divisors, d =
      r * (2 * (A * r ^ k)) := by
    rw [← 𝓈          ]; congr 1; omega
  have k3 : r * 6 ≤ r * g := 𝒥                   r hgm
  have k4 : r * (2 * (A * r ^ k)) = 2 * (r * (A * r ^ k)) := by ring
  have h1 : 2 * r + 27 + A ≤ ∑ d ∈ A.divisors, d := by omega
  obtain ⟨hPN, -⟩ := grow' hA hP0 hP hr0 hr hrA (by omega) h1 (k + 1)
  have hP0N : 15675 ∣ A * r ^ (k + 1) := Dvd.dvd.mul_right hP0 _
  have hP0le : 15675 ≤ A * r ^ (k + 1) := by rw [hN]; nlinarith
  have K1 : 2 * (A * r ^ (k + 1)) < ∑ d ∈ (A * r ^ (k + 1)).divisors, d := by omega
  by_cases hbig : 14 ≤ (∑ d ∈ (A * r ^ (k + 1)).divisors, d) - 2 * (A * r ^ (k + 1))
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
    rcases 𝓉.mp             hz with rfl | hz
    · exact h.1
    · exact lt_trans (descB_lt h.2 z hz) h.1

private lemma nodup_of_descB : ∀ {l : List ℕ}, descB l = true → l.Nodup
  | [], _ => 𝓒             
  | x :: l, h => by
    refine 𝓐.mpr               ⟨fun hx => lt_irrefl x (descB_lt h x hx), ?_⟩
    cases l with
    | nil => exact 𝓒             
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
  (decide (S < P + 28) ||
    containedB [(14, S - P - 14)] (subsetSumIvs ((divsS fs).filter (fun d => decide (d < P))))) &&
  decide (1898 * P ≤ 1000 * S)

private lemma pp_of_baseOK {P S : ℕ} {fs : List (ℕ × ℕ)} (hS : ∑ d ∈ P.divisors, d = S)
    (hok : baseOK P S fs = true) : PP P ∧ 1898 * P ≤ 1000 * ∑ d ∈ P.divisors, d := by
  unfold baseOK at hok
  simp only [𝒬               , 𝒶              ] at hok
  obtain ⟨⟨⟨hnd, hdv⟩, hc⟩, hr⟩ := hok
  refine ⟨?_, by rw [hS]; exact of_decide_eq_true hr⟩
  have hv : ValidIvs P.properDivisors
      (subsetSumIvs ((divsS fs).filter (fun d => decide (d < P)))) := by
    refine validIvs_sub ?_ (validIvs_subsetSumIvs _ ((nodup_of_descB hnd).filter _))
    intro d hd
    rw [𝓍                ] at hd
    have h4 := of_decide_eq_true (𝒹.mp                hdv d hd)
    have h5 := of_decide_eq_true (𝒯.mp               hd).2
    exact 𝒲.mpr                      ⟨𝓀                      h4, h5⟩
  intro t ht htle
  rw [hS] at htle
  rcases hc with hc | hc
  · have := of_decide_eq_true hc
    omega
  · exact validIvs_contained hv hc _ (𝔈                       _) t ht (by simp only; omega)

private lemma nd_contra {N d : ℕ} (hdef : ∀ x ∈ N.properDivisors, x.Deficient) (hd : d ∣ N)
    (hlt : d < N) (h : 2 * d ≤ ∑ x ∈ d.divisors, x) : False := by
  have hdp : 0 < d := Nat.pos_of_dvd_of_pos hd (by omega)
  have h1 := hdef d (𝒲.mpr                      ⟨hd, hlt⟩)
  unfold 𝓊             at h1
  have := sum_div_split hdp
  omega

private def smallDiv (q : ℕ) : Bool := [3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47].any (fun d => decide (2 ≤ d) && decide (d < q) && q % d == 0)

private lemma smallDiv_false {q : ℕ} (hq : q.Prime) : smallDiv q = false := by
  unfold smallDiv
  rw [𝓥                ]
  intro d _ hc
  simp only [𝒬               , decide_eq_true_eq, beq_iff_eq] at hc
  obtain ⟨⟨hd2, hdq'⟩, hm⟩ := hc
  have hdq : d ∣ q := 𝓀                      hm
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
  rw [𝓥                ]
  intro d hd hc
  have h2 : 2 ≤ d := by simp only [𝓉            , 𝔅               , or_false] at hd; omega
  simp only [𝒬               , decide_eq_true_eq, beq_iff_eq] at hc
  obtain ⟨hdq', hm⟩ := hc
  have hdq : d ∣ q := 𝓀                      hm
  rcases hq.eq_one_or_self_of_dvd d hdq with h1 | h1 <;> omega

private def gtest (num den : ℕ) : Bool :=
  decide (2 * den ≤ num) || (decide (6 ≤ Nat.gcd num (2 * den)) && holesOK (Nat.gcd num (2 * den)))

private def floop (S A r cap : ℕ) : ℕ → ℕ → ℕ → Bool
  | 0, _, _ => false
  | n + 1, pw, s => decide (cap < pw) || (!bad (S * s - 2 * (A * pw)) && floop S A r cap n (pw * r) (1 + r * s))

private def leafD (lo cap S A d : ℕ) : Bool :=
  decide (2 * A ≤ S) || decide (cap < lo) || decide ((2 * A - 1) / d < lo) ||
  (decide (2 * min cap ((2 * A - 1) / d) + 27 + A ≤ S) &&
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
      PP A ∧ 1898 * A ≤ 1000 * ∑ d ∈ A.divisors, d
  | k + 1, lo, A, N => ∃ q e, q.Prime ∧ lo ≤ q ∧ ¬ q ∣ A ∧ 0 < e ∧ tailC k (q + 2) (A * q ^ e) N

private lemma tail_low : ∀ (k lo A N : ℕ), tailC k lo A N → ∃ M, N = A * M ∧ lo ^ (k + 1) ≤ M
  | 0, lo, A, N, h => by
    obtain ⟨r, f, rfl, -, hlo, -, hf, -⟩ := h
    refine ⟨r ^ f, rfl, ?_⟩
    calc lo ^ (0 + 1) = lo := by ring
      _ ≤ r := hlo
      _ ≤ r ^ f := 𝒴               hf.ne' r
  | k + 1, lo, A, N, h => by
    obtain ⟨q, e, -, hlo, -, he, ht⟩ := h
    obtain ⟨M, rfl, hM⟩ := tail_low k (q + 2) (A * q ^ e) N ht
    refine ⟨q ^ e * M, by ring, ?_⟩
    have k1 : lo ^ (k + 1) ≤ (q + 2) ^ (k + 1) := 𝒾                   (by omega) _
    have k2 : lo ≤ q ^ e := hlo.trans (𝒴               he.ne' q)
    calc lo ^ (k + 1 + 1) = lo * lo ^ (k + 1) := by ring
      _ ≤ q ^ e * M := 𝒦              k2 (k1.trans hM)

private lemma gcd_tail : ∀ (k lo A N g : ℕ), tailC k lo A N → 15675 ≤ A → 15675 ∣ A → 39 ≤ lo + 2 * k →
    g ∣ ∑ d ∈ A.divisors, d → g ∣ 2 * A → 6 ≤ g → holesOK g = true →
    N.Abundant → (∀ d ∈ N.properDivisors, d.Deficient) → N.Pseudoperfect
  | 0, lo, A, N, g, h, hA, hP0, hlo, hg1, hg2, hgm, hho, hab, hdef => by
    obtain ⟨r, f, rfl, hr, hrlo, hrA, hf, hPP, hr0⟩ := h
    exact finish hA hP0 hPP hr0 hr hrA (by omega) hf hg1 hg2 hgm hho hab hdef
  | k + 1, lo, A, N, g, h, hA, hP0, hlo, hg1, hg2, hgm, hho, hab, hdef => by
    obtain ⟨q, e, hq, hqlo, hqA, he, ht⟩ := h
    have c := carry (e := e) hq hqA hg1 hg2
    have hX : 1 ≤ q ^ e := 𝓓              _ _ hq.pos
    exact gcd_tail k (q + 2) (A * q ^ e) N g ht (le_trans hA (𝒻                       A hX))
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
  have k1 : s * (2 * (A * (s + 1) ^ f)) < s * (S * sigmaPE (s + 1) f) := 𝓃                          K1 hs
  have k2 : s * (S * sigmaPE (s + 1) f) ≤ S * ((s + 1) * (s + 1) ^ f) := by
    rw [show s * (S * sigmaPE (s + 1) f) = S * (s * sigmaPE (s + 1) f) by ring]
    exact 𝒥                   S (by omega)
  have k3 : (2 * A * s) * (s + 1) ^ f < (S * (s + 1)) * (s + 1) ^ f := by
    calc (2 * A * s) * (s + 1) ^ f = s * (2 * (A * (s + 1) ^ f)) := by ring
      _ < s * (S * sigmaPE (s + 1) f) := k1
      _ ≤ S * ((s + 1) * (s + 1) ^ f) := k2
      _ = (S * (s + 1)) * (s + 1) ^ f := by ring
  have hkey := Nat.lt_of_mul_lt_mul_right k3
  have e1 : (s + 1) * (2 * A - S) + (s + 1) * S = 2 * A * s + 2 * A := by
    rw [← 𝓈          , Nat.sub_add_cancel hS.le]; ring
  have e2 : S * (s + 1) = (s + 1) * S := by ring
  omega

private lemma floop_ok {S A r cap : ℕ} (hr : 1 ≤ r) : ∀ (n f F : ℕ),
    floop S A r cap n (r ^ f) (sigmaPE r f) = true → f ≤ F → r ^ F ≤ cap →
    bad (S * sigmaPE r F - 2 * (A * r ^ F)) = false
  | 0, f, F, h, _, _ => by simp [floop] at h
  | n + 1, f, F, h, hfF, hF => by
    simp only [floop, 𝒶              , 𝒬               , decide_eq_true_eq, 𝓦                ] at h
    rcases h with h | ⟨h1, h2⟩
    · exfalso
      have := 𝓂                    hr hfF
      omega
    · rcases 𝓌                  hfF with rfl | hlt
      · exact h1
      · rw [← pow_succ, ← sigmaPE_succ_eq] at h2
        exact floop_ok hr n (f + 1) F h2 hlt hF

private lemma leaf_bad {lo cap S A r f : ℕ} (hr2 : 2 ≤ r) (hlo : lo ≤ r) (hf : 0 < f) (hcap : r ^ f ≤ cap)
    (hS : S < 2 * A) (K1 : 2 * (A * r ^ f) < S * sigmaPE r f) (K2 : 2 ≤ f → S * (r + 1) < 2 * (A * r))
    (hok : leafOK lo cap S A = true) :
    2 * r + 27 + A ≤ S ∧ bad (S * sigmaPE r f - 2 * (A * r ^ f)) = false := by
  have hkey := abund_key hr2 hS K1
  have hrf : r ≤ r ^ f := 𝒴               hf.ne' r
  unfold leafOK at hok
  generalize hdd : 2 * A - S = d at hok hkey
  have hd0 : 0 < d := by omega
  have hrd : r ≤ (2 * A - 1) / d := (𝓛                     hd0).mpr (by omega)
  unfold leafD at hok
  simp only [𝒶              , 𝒬               , decide_eq_true_eq, beq_iff_eq] at hok
  rcases hok with ((ha | hb) | hc) | ⟨⟨hD, hE⟩, hF⟩
  · omega
  · omega
  · omega
  have hmin : r ≤ min cap ((2 * A - 1) / d) := le_min (by omega) hrd
  have hJ := 𝒥                   2 hmin
  refine ⟨by omega, ?_⟩
  have e3 : 2 * (A * r) = r * d + r * S := by
    rw [← 𝓈          , show d + S = 2 * A by omega]; ring
  have e4 : S * (r + 1) = r * S + S := by ring
  have hrd0 : 0 < r * d := 𝒷           (by omega) hd0
  rcases 𝓙            f 2 with hf1 | hf2
  · obtain rfl : f = 1 := by omega
    rw [pow_one, sigmaPE_one] at K1 ⊢
    rw [pow_one] at hcap
    generalize hg : S * (r + 1) - 2 * (A * r) = gap
    have hgS : gap + r * d = S := by omega
    cases hb : bad gap
    · rfl
    · exfalso
      have hm : gap ∈ holes := 𝓇.mp                     hb
      have h2 := 𝒹.mp                hE gap hm
      rw [show S - gap = r * d by omega, Nat.mul_mod_left, Nat.mul_div_cancel r hd0] at h2
      simp only [𝒶              , decide_eq_true_eq, bne_iff_ne, ne_eq, not_true_eq_false, or_false] at h2
      rcases h2 with (h | h) | h <;> omega
  · have k2 := K2 hf2
    have hSr : S < r * d := by omega
    have hm := Nat.mod_add_div S d
    have hml := 𝓱          S hd0
    have hlt1 : S / d < r := (Nat.div_lt_iff_lt_mul hd0).2 hSr
    have hreq : S / d + 1 = r := by
      by_contra hne
      have c1 : S / d + 2 ≤ r := by omega
      have c2 := 𝒞                    d c1
      have c3 : (S / d + 2) * d = d * (S / d) + 2 * d := by ring
      omega
    rcases hF with (hF | hF) | hF
    · have c1 : d * (S / d) < d * r := by rw [𝓘            d r]; omega
      have c2 : d * r < d * (S / d + 1) := by rw [𝓘            d r, 𝓈          , Nat.mul_one]; omega
      have := 𝓖                         c1
      have := 𝓖                         c2
      omega
    · omega
    · rw [hreq] at hF
      have hs2 : 1 + r * (r + 1) = sigmaPE r 2 := by rw [sigmaPE_succ_eq, sigmaPE_one]
      rw [hs2] at hF
      exact floop_ok (by omega) 100 2 f hF hf2 hcap

private lemma leaf_sound {lo cap A r f : ℕ} (hA : 15675 ≤ A) (hP0 : 15675 ∣ A) (hP : PP A)
    (hr0 : 1898 * A ≤ 1000 * ∑ d ∈ A.divisors, d) (hr : r.Prime) (hrA : ¬ r ∣ A)
    (hQ : 31 ≤ lo) (hlo : lo ≤ r) (hf : 0 < f) (hcap : r ^ f ≤ cap)
    (hok : leafOK lo cap (∑ d ∈ A.divisors, d) A = true)
    (hab : (A * r ^ f).Abundant) (hdef : ∀ d ∈ (A * r ^ f).properDivisors, d.Deficient) :
    (A * r ^ f).Pseudoperfect := by
  have hr2 := hr.two_le
  have hApos : 0 < A := by omega
  have hrf : r ≤ r ^ f := 𝒴               hf.ne' r
  have hNpos : 0 < A * r ^ f := 𝒷           hApos (by omega)
  have hAmem : A ∈ (A * r ^ f).properDivisors := by
    rw [𝒲                     ]
    refine ⟨dvd_mul_right _ _, ?_⟩
    have := 𝒥                   A (show 2 ≤ r ^ f by omega)
    omega
  have hAdef := hdef _ hAmem
  unfold 𝓊             at hAdef
  have hsA := sum_div_split hApos
  have hσN := sig_mul_pow hr hrA f
  unfold 𝓭            at hab
  have hsN := sum_div_split hNpos
  have K1 : 2 * (A * r ^ f) < ∑ d ∈ (A * r ^ f).divisors, d := by omega
  have K2 : 2 ≤ f → (∑ d ∈ A.divisors, d) * (r + 1) < 2 * (A * r) := by
    intro hf2
    have hBpos : 0 < A * r := 𝒷           hApos (by omega)
    have hBmem : A * r ∈ (A * r ^ f).properDivisors := by
      rw [𝒲                     ]
      have k1 : r ^ 2 ≤ r ^ f := 𝓂                    (by omega) hf2
      have k2 : r * 2 ≤ r ^ 2 := by rw [pow_two]; exact 𝒥                   r hr2
      refine ⟨𝓜                    A (dvd_pow_self r (by omega)), ?_⟩
      have := 𝒥                   A (show r * 2 ≤ r ^ f by omega)
      rw [show A * (r * 2) = A * r * 2 by ring] at this
      omega
    have hBdef := hdef _ hBmem
    unfold 𝓊             at hBdef
    have hsB := sum_div_split hBpos
    have hσB := sig_mul_pow hr hrA 1
    rw [pow_one, sigmaPE_one] at hσB
    omega
  rw [hσN] at K1
  obtain ⟨h1, hbad⟩ := leaf_bad hr2 hlo hf hcap (by omega) K1 K2 hok
  obtain ⟨hPN, -⟩ := grow' hA hP0 hP hr0 hr hrA (by omega) h1 f
  have hP0N : 15675 ∣ A * r ^ f := Dvd.dvd.mul_right hP0 _
  have hP0le : 15675 ≤ A * r ^ f := le_trans hA (𝒻                       A (by omega))
  have K1' : 2 * (A * r ^ f) < ∑ d ∈ (A * r ^ f).divisors, d := by rw [hσN]; exact K1
  by_cases hbig : 14 ≤ (∑ d ∈ (A * r ^ f).divisors, d) - 2 * (A * r ^ f)
  · obtain ⟨U, hU, hUs⟩ := hPN _ hbig (by omega)
    exact pseudoperfect_of_complement hNpos K1' hU hUs
  · rw [← hσN] at hbad
    obtain ⟨U, hU, hUs⟩ := small_rep hP0N hP0le (by omega) hbad
    exact pseudoperfect_of_complement hNpos K1' hU hUs

private lemma gBB_sound : ∀ (k lo cap A N : ℕ), gBB k lo cap (∑ d ∈ A.divisors, d) A = true →
    tailC k lo A N → N / A ≤ cap → 15675 ≤ A → 15675 ∣ A → 31 ≤ lo → 39 ≤ lo + 2 * k →
    lo % 2 = 1 → N.Abundant → (∀ d ∈ N.properDivisors, d.Deficient) → N.Pseudoperfect := by
  intro k
  induction k with
  | zero =>
    intro lo cap A N h ht hcap hA hP0 hQ hR hodd hab hdef
    obtain ⟨r, f, rfl, hr, hlo, hrA, hf, hPP, hr0⟩ := ht
    have hApos : 0 < A := by omega
    rw [𝓆                       _ hApos] at hcap
    rw [gBB] at h
    exact leaf_sound hA hP0 hPP hr0 hr hrA hQ hlo hf hcap h hab hdef
  | succ k ih =>
    intro lo cap A N h ht hcap hA hP0 hQ hR hodd hab hdef
    have hApos : 0 < A := by omega
    obtain ⟨q, e, hq, hqlo, hqA, he, ht'⟩ := ht
    obtain ⟨M, hNM, hM⟩ := tail_low k (q + 2) (A * q ^ e) N ht'
    have hpos : 0 < q ^ e := pow_pos hq.pos e
    have hNdiv : N / A = q ^ e * M := by rw [hNM, mul_assoc, 𝓆                       _ hApos]
    rw [hNdiv] at hcap
    have hqk : q ^ (k + 1) ≤ M := le_trans (𝒾                   (by omega) _) hM
    have hM2 : 2 ≤ M := le_trans (by omega) (le_trans (𝒴               (Nat.succ_ne_zero k) (q + 2)) hM)
    have hσq := sig_mul_pow hq hqA e
    have hdvN : A * q ^ e ∣ N := ⟨M, hNM⟩
    have hltN : A * q ^ e < N := by
      have := 𝒥                   (A * q ^ e) hM2
      have := 𝒷           hApos hpos
      rw [hNM]; omega
    have hqodd : q % 2 = 1 := by
      by_contra hc
      have h2 : 2 ∣ q := by omega
      rcases hq.eq_one_or_self_of_dvd 2 h2 with h | h <;> omega
    have hAq : 15675 ≤ A * q ^ e := le_trans hA (𝒻                       A hpos)
    have final_e : gtest ((∑ d ∈ A.divisors, d) * sigmaPE q e) (A * q ^ e) = true ∨
        gBB k (q + 2) (cap / q ^ e) ((∑ d ∈ A.divisors, d) * sigmaPE q e) (A * q ^ e) = true →
        N.Pseudoperfect := by
      intro hh
      rw [← hσq] at hh
      rcases hh with hg | hg
      · unfold gtest at hg
        simp only [𝒶              , 𝒬               , decide_eq_true_eq] at hg
        rcases hg with hg | ⟨hgm, hho⟩
        · exact (nd_contra hdef hdvN hltN hg).elim
        · exact gcd_tail k (q + 2) (A * q ^ e) N _ ht' hAq (Dvd.dvd.mul_right hP0 _) (by omega)
            (𝓫                _ _) (𝓧                 _ _) hgm hho hab hdef
      · refine ih (q + 2) (cap / q ^ e) (A * q ^ e) N hg ht' ?_ hAq (Dvd.dvd.mul_right hP0 _)
          (by omega) (by omega) (by omega) hab hdef
        rw [hNM, 𝓆                       _ (𝒷           hApos hpos), 𝓛                     hpos,
          𝓘           ]
        exact hcap
    have keyE : ∀ (n e' pw s : ℕ), pw = q ^ e' → s = sigmaPE q e' → 0 < e' → e' ≤ e →
        eloop (gBB k) (k + 1) q cap (∑ d ∈ A.divisors, d) A n pw s = true → N.Pseudoperfect := by
      intro n
      induction n with
      | zero => intro e' pw s _ _ _ _ h; simp [eloop] at h
      | succ n ihn =>
        intro e' pw s hpw hs he0 hee h
        subst hpw hs
        simp only [eloop, 𝒶              , 𝒬               , decide_eq_true_eq] at h
        rcases h with h | ⟨h1, h2⟩
        · exfalso
          have c1 : q ^ e' ≤ q ^ e := 𝓂                    hq.pos hee
          have c2 := 𝒦              c1 hqk
          omega
        · rcases 𝓌                  hee with heq | hlt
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
        simp only [qloop, 𝒶              , 𝒬               , decide_eq_true_eq] at h
        rcases h with h | ⟨h1, h2⟩
        · exfalso
          have c1 : q' ^ (k + 1 + 1) ≤ q ^ (k + 1 + 1) := 𝒾                   hq'q _
          have c2 : q ^ (k + 1 + 1) ≤ q ^ e * M := by
            rw [pow_succ']
            exact 𝒦              (𝒴               he.ne' q) hqk
          omega
        · rcases 𝓌                  hq'q with heq | hlt
          · subst heq
            rcases h1 with h1 | h1
            · rw [sv_false hq] at h1; exact absurd h1 (by decide)
            · exact keyE 100 1 _ _ (pow_one _).symm (sigmaPE_one _).symm one_pos he h1
          · exact ihn (q' + 2) (by omega) (by omega) h2
    rw [gBB] at h
    exact keyQ 100000 lo hodd hqlo h

/- The link: n = 3^1 * 5^e * 11^e * 19^e times 5 further primes, the first at least 31. -/

private def PF (b1 b2 b3 : ℕ) : ℕ := 3 ^ 1 * 5 ^ b1 * 11 ^ b2 * 19 ^ b3

private def SF (b1 b2 b3 : ℕ) : ℕ := sigmaPE 3 1 * sigmaPE 5 b1 * sigmaPE 11 b2 * sigmaPE 19 b3

private lemma sigPF (b1 b2 b3 : ℕ) : ∑ d ∈ (PF b1 b2 b3).divisors, d = SF b1 b2 b3 := by
  unfold PF SF
  rw [sig_mul_pow (A := 3 ^ 1 * 5 ^ b1 * 11 ^ b2) (q := 19) (by norm_num) (ndvd_mul2 (by norm_num) (ndvd_mul2 (by norm_num) (ndvd_pow (by norm_num) (by norm_num) (by norm_num)) (ndvd_pow (by norm_num) (by norm_num) (by norm_num))) (ndvd_pow (by norm_num) (by norm_num) (by norm_num))) b3,
    sig_mul_pow (A := 3 ^ 1 * 5 ^ b1) (q := 11) (by norm_num) (ndvd_mul2 (by norm_num) (ndvd_pow (by norm_num) (by norm_num) (by norm_num)) (ndvd_pow (by norm_num) (by norm_num) (by norm_num))) b2,
    sig_mul_pow (A := 3 ^ 1) (q := 5) (by norm_num) (ndvd_pow (by norm_num) (by norm_num) (by norm_num)) b1,
    sum_divisors_prime_pow_eq_sigmaPE (by norm_num)]

private lemma ndvdPF {b1 b2 b3 q : ℕ} (hq : q.Prime) (h : 19 < q) : ¬ q ∣ PF b1 b2 b3 := by
  unfold PF
  exact (ndvd_mul2 hq (ndvd_mul2 hq (ndvd_mul2 hq (ndvd_pow hq (by norm_num) (by omega)) (ndvd_pow hq (by norm_num) (by omega))) (ndvd_pow hq (by norm_num) (by omega))) (ndvd_pow hq (by norm_num) (by omega)))

private lemma P0_le {b1 b2 b3 : ℕ} (hb1 : 2 ≤ b1) (hb2 : 1 ≤ b2) (hb3 : 1 ≤ b3) : 15675 ≤ PF b1 b2 b3 := by
  unfold PF
  calc (15675 : ℕ) = 3 ^ 1 * 5 ^ 2 * 11 ^ 1 * 19 ^ 1 := by norm_num
    _ ≤ 3 ^ 1 * 5 ^ b1 * 11 ^ b2 * 19 ^ b3 := by gcongr <;> omega

private lemma P0_dvd {b1 b2 b3 : ℕ} (hb1 : 2 ≤ b1) (hb2 : 1 ≤ b2) (hb3 : 1 ≤ b3) : 15675 ∣ PF b1 b2 b3 := by
  unfold PF
  rw [show (15675 : ℕ) = 3 ^ 1 * 5 ^ 2 * 11 ^ 1 * 19 ^ 1 by norm_num]
  exact (mul_dvd_mul (mul_dvd_mul (mul_dvd_mul (dvd_refl _) (pow_dvd_pow 5 hb1)) (pow_dvd_pow 11 hb2)) (pow_dvd_pow 19 hb3))

private def RQ (q : ℕ) : ℕ := (q + 2) * (q + 4) * (q + 6) * (q + 8)

private lemma RQ_mono {a b : ℕ} (h : a ≤ b) : RQ a ≤ RQ b := by
  unfold RQ; gcongr

private def covB (_b1 _b2 _b3 q : ℕ) : Bool :=
  (q == 41) ||
  ((q == 47) ||
  ((q == 53) ||
  ((q == 59) ||
  ((decide (69 ≤ q))))))

private def caseOK (b1 b2 b3 q e : ℕ) : Bool :=
  !decide (PF b1 b2 b3 * q ^ e * RQ q < 10 ^ 21) || covB b1 b2 b3 q ||
  (decide (6 ≤ Nat.gcd (SF b1 b2 b3 * sigmaPE q e) (2 * (PF b1 b2 b3 * q ^ e))) &&
    holesOK (Nat.gcd (SF b1 b2 b3 * sigmaPE q e) (2 * (PF b1 b2 b3 * q ^ e)))) ||
  gBB 3 (q + 2) ((10 ^ 21 - 1) / (PF b1 b2 b3 * q ^ e)) (SF b1 b2 b3 * sigmaPE q e) (PF b1 b2 b3 * q ^ e)

private def qsR (b1 b2 b3 lo cnt : ℕ) : Bool :=
  (𝒩           lo cnt 2).all (fun q => smallDiv q || (𝒩           1 7).all (fun e => caseOK b1 b2 b3 q e))

private def qsOK (b1 b2 b3 : ℕ) : Bool := qsR b1 b2 b3 31 1131

private def boxOK (b1 b2 b3 : ℕ) : Bool :=
  !decide (PF b1 b2 b3 * 51666615 < 10 ^ 21) || decide (2 * PF b1 b2 b3 ≤ SF b1 b2 b3) ||
    (baseOK (PF b1 b2 b3) (SF b1 b2 b3) [(3, 1), (5, b1), (11, b2), (19, b3)] && qsOK b1 b2 b3)

private def baseB (b1 b2 b3 : ℕ) : Bool := baseOK (PF b1 b2 b3) (SF b1 b2 b3) [(3, 1), (5, b1), (11, b2), (19, b3)]

private lemma box_of {b1 b2 b3 : ℕ} (hb : baseB b1 b2 b3 = true) (hq : qsOK b1 b2 b3 = true) : boxOK b1 b2 b3 = true := by
  simp only [baseB] at hb
  simp only [boxOK, hb, hq, 𝒱            , 𝓗           ]

private lemma qs_split {b1 b2 b3 : ℕ} (lo a c : ℕ) (h1 : qsR b1 b2 b3 lo a = true) (h2 : qsR b1 b2 b3 (lo + 2 * a) c = true) : qsR b1 b2 b3 lo (a + c) = true := by
  unfold qsR at *
  rw [← 𝔁                 , 𝔓              , h1, h2, 𝒱            ]

private lemma caseOK_of {b1 b2 b3 q e : ℕ} (h : gBB 3 (q + 2) ((10 ^ 21 - 1) / (PF b1 b2 b3 * q ^ e)) (SF b1 b2 b3 * sigmaPE q e) (PF b1 b2 b3 * q ^ e) = true) : caseOK b1 b2 b3 q e = true := by
  unfold caseOK
  simp only [h, 𝓗           ]

private def ckp1 (ν0 ν1 ν2 : _) (h : boxOK ν0 ν1 ν2 = true := by decide +kernel) :
    PLift (boxOK ν0 ν1 ν2 = true) := ⟨h⟩

private def X0 := ckp1 2 1 1
private def X1 := ckp1 2 1 2
private def X2 := ckp1 2 1 3
private def X3 := ckp1 2 1 4
private def X4 := ckp1 2 1 5
private def X5 := ckp1 2 1 6
private def X6 := ckp1 2 1 7
private def X7 := ckp1 2 1 8
private def X8 := ckp1 2 2 1
private def X9 := ckp1 2 2 2
private def X10 := ckp1 2 2 3
private def X11 := ckp1 2 2 4
private def X12 := ckp1 2 2 5
private def X13 := ckp1 2 2 6
private def X14 := ckp1 2 2 7
private def X15 := ckp1 2 3 1
private def X16 := ckp1 2 3 2
private def X17 := ckp1 2 3 3
private def X18 := ckp1 2 3 4
private def X19 := ckp1 2 3 5
private def X20 := ckp1 2 3 6
private def X21 := ckp1 2 4 1
private def X22 := ckp1 2 4 2
private def X23 := ckp1 2 4 3
private def X24 := ckp1 2 4 4
private def X25 := ckp1 2 4 5
private def X26 := ckp1 2 5 1
private def X27 := ckp1 2 5 2
private def X28 := ckp1 2 5 3
private def X29 := ckp1 2 5 4
private def XB1 : PLift (baseB 2 6 1 = true) := ⟨by decide +kernel⟩
private def ckp2 (ν3 ν4 : _) (h : qsR 2 6 1 ν3 ν4 = true := by decide +kernel) :
    PLift (qsR 2 6 1 ν3 ν4 = true) := ⟨h⟩

private def QS2 := ckp2 31 15
private def ckp3 (ν0 ν1 ν2 ν3 ν4 ν5 ν6 : _) (h : qloop (gBB ν0) ν1 ν2 ν3 ν4 ν5 ν6 = true := by decide +kernel) :
    PLift (qloop (gBB ν0) ν1 ν2 ν3 ν4 ν5 ν6 = true) := ⟨h⟩

private def T3 := ckp3 1 2 99804 461 96922450 20375161362560 10317526974975
private def ckp4 (ν0 ν1 ν2 ν3 ν4 ν5 ν6 : _) (h : segQ (gBB ν0) ν1 ν2 ν3 ν4 ν5 ν6 = true := by decide +kernel) :
    PLift (segQ (gBB ν0) ν1 ν2 ν3 ν4 ν5 ν6 = true) := ⟨h⟩

private def S4 := ckp4 1 2 96922450 20375161362560 10317526974975 65 331
private def S5 := ckp4 1 2 96922450 20375161362560 10317526974975 75 181
private def S6 := ckp4 1 2 96922450 20375161362560 10317526974975 56 69
private lemma O7 : gBB 2 69 96922450 20375161362560 10317526974975 = true :=
  gBB_succ (k := 1) (qloop_seg (gBB 1) 2 96922450 20375161362560 10317526974975 56 99944 69 S6.down (qloop_seg (gBB 1) 2 96922450 20375161362560 10317526974975 75 99869 181 S5.down (qloop_seg (gBB 1) 2 96922450 20375161362560 10317526974975 65 99804 331 S4.down T3.down)))

private def H8 : PLift ((gtest 1365435446017440 691274307323325 || gBB 2 69 1446603 1365435446017440 691274307323325) = true) := ⟨by decide +kernel⟩
private def E9 : PLift (eloop (gBB 2) 3 67 6493804199 299634725920 153992939925 98 300763 305320 = true) := ⟨by decide +kernel⟩
private def T10 := ckp3 1 2 99814 447 88956221 22172969718080 11241484614525
private def S11 := ckp4 1 2 88956221 22172969718080 11241484614525 55 337
private def S12 := ckp4 1 2 88956221 22172969718080 11241484614525 78 181
private def S13 := ckp4 1 2 88956221 22172969718080 11241484614525 53 75
private lemma O14 : gBB 2 75 88956221 22172969718080 11241484614525 = true :=
  gBB_succ (k := 1) (qloop_seg (gBB 1) 2 88956221 22172969718080 11241484614525 53 99947 75 S13.down (qloop_seg (gBB 1) 2 88956221 22172969718080 11241484614525 78 99869 181 S12.down (qloop_seg (gBB 1) 2 88956221 22172969718080 11241484614525 55 99814 337 S11.down T10.down)))

private def H15 : PLift ((gtest 1618926424145760 820628376860325 || gBB 2 75 1218578 1618926424145760 820628376860325) = true) := ⟨by decide +kernel⟩
private def E16 : PLift (eloop (gBB 2) 3 73 6493804199 299634725920 153992939925 98 389017 394420 = true) := ⟨by decide +kernel⟩
private def T17 := ckp3 2 3 99889 285 6493804199 299634725920 153992939925
private def S18 := ckp4 2 3 6493804199 299634725920 153992939925 14 257
private def S19 := ckp4 2 3 6493804199 299634725920 153992939925 47 163
private def S20 := ckp4 2 3 6493804199 299634725920 153992939925 18 127
private def S21 := ckp4 2 3 6493804199 299634725920 153992939925 12 103
private def S22 := ckp4 2 3 6493804199 299634725920 153992939925 14 75
private def S23 := ckp4 2 3 6493804199 299634725920 153992939925 2 69
private def S24 := ckp4 2 3 6493804199 299634725920 153992939925 2 63
private lemma O25 : gBB 3 63 6493804199 299634725920 153992939925 = true :=
  gBB_succ (k := 2) (qloop_seg (gBB 2) 3 6493804199 299634725920 153992939925 2 99998 63 S24.down (qloop_seg (gBB 2) 3 6493804199 299634725920 153992939925 1 99997 67 (seg_one1 (rec := (gBB 2)) (j := 3) (cap := 6493804199) (num := 299634725920) (den := 153992939925) (q := 67) (eloop_cons (rec := (gBB 2)) (j := 3) (q := 67) (cap := 6493804199) (num := 299634725920) (den := 153992939925) (n := 99) (pw := 67) (s := 68) (rec_ok (a := gtest 20375161362560 10317526974975) O7) (eloop_cons (rec := (gBB 2)) (j := 3) (q := 67) (cap := 6493804199) (num := 299634725920) (den := 153992939925) (n := 98) (pw := 4489) (s := 4557) H8.down E9.down))) (qloop_seg (gBB 2) 3 6493804199 299634725920 153992939925 2 99995 69 S23.down (qloop_seg (gBB 2) 3 6493804199 299634725920 153992939925 1 99994 73 (seg_one1 (rec := (gBB 2)) (j := 3) (cap := 6493804199) (num := 299634725920) (den := 153992939925) (q := 73) (eloop_cons (rec := (gBB 2)) (j := 3) (q := 73) (cap := 6493804199) (num := 299634725920) (den := 153992939925) (n := 99) (pw := 73) (s := 74) (rec_ok (a := gtest 22172969718080 11241484614525) O14) (eloop_cons (rec := (gBB 2)) (j := 3) (q := 73) (cap := 6493804199) (num := 299634725920) (den := 153992939925) (n := 98) (pw := 5329) (s := 5403) H15.down E16.down))) (qloop_seg (gBB 2) 3 6493804199 299634725920 153992939925 14 99980 75 S22.down (qloop_seg (gBB 2) 3 6493804199 299634725920 153992939925 12 99968 103 S21.down (qloop_seg (gBB 2) 3 6493804199 299634725920 153992939925 18 99950 127 S20.down (qloop_seg (gBB 2) 3 6493804199 299634725920 153992939925 47 99903 163 S19.down (qloop_seg (gBB 2) 3 6493804199 299634725920 153992939925 14 99889 257 S18.down T17.down)))))))))

private def ckp5 (ν3 ν4 : _) (h : caseOK 2 6 1 ν3 ν4 = true := by decide +kernel) :
    PLift (caseOK 2 6 1 ν3 ν4 = true) := ⟨h⟩

private def C26 := ckp5 61 2
private def C27 := ckp5 61 3
private def C28 := ckp5 61 4
private def C29 := ckp5 61 5
private def C30 := ckp5 61 6
private def C31 := ckp5 61 7
private lemma QH32 : qsR 2 6 1 61 1 = true := by
  have hE : ∀ e ∈ 𝒩           1 7, caseOK 2 6 1 61 e = true := by
    intro e he
    rw [𝒢                ] at he
    obtain ⟨h1, h2⟩ := he
    interval_cases e
    exacts [(caseOK_of (q := 61) (e := 1) O25), C26.down, C27.down, C28.down, C29.down, C30.down, C31.down]
  show (smallDiv 61 || (𝒩           1 7).all (fun e => caseOK 2 6 1 61 e)) && true = true
  rw [𝒹.mpr                hE]
  simp

private def QS33 := ckp2 63 2
private def T34 := ckp3 1 2 99821 433 80989993 24318740981120 12347204412675
private def S35 := ckp4 1 2 80989993 24318740981120 12347204412675 48 337
private def S36 := ckp4 1 2 80989993 24318740981120 12347204412675 78 181
private def S37 := ckp4 1 2 80989993 24318740981120 12347204412675 53 75
private lemma O38 : gBB 2 75 80989993 24318740981120 12347204412675 = true :=
  gBB_succ (k := 1) (qloop_seg (gBB 1) 2 80989993 24318740981120 12347204412675 53 99947 75 S37.down (qloop_seg (gBB 1) 2 80989993 24318740981120 12347204412675 78 99869 181 S36.down (qloop_seg (gBB 1) 2 80989993 24318740981120 12347204412675 48 99821 337 S35.down T34.down)))

private def H39 : PLift ((gtest 1775596723256640 901345922125275 || gBB 2 75 1109451 1775596723256640 901345922125275) = true) := ⟨by decide +kernel⟩
private def E40 : PLift (eloop (gBB 2) 3 73 5912269495 328631634880 169139786475 98 389017 394420 = true) := ⟨by decide +kernel⟩
private def T41 := ckp3 2 3 99895 279 5912269495 328631634880 169139786475
private def S42 := ckp4 2 3 5912269495 328631634880 169139786475 58 163
private def S43 := ckp4 2 3 5912269495 328631634880 169139786475 18 127
private def S44 := ckp4 2 3 5912269495 328631634880 169139786475 12 103
private def S45 := ckp4 2 3 5912269495 328631634880 169139786475 14 75
private def S46 := ckp4 2 3 5912269495 328631634880 169139786475 2 69
private lemma O47 : gBB 3 69 5912269495 328631634880 169139786475 = true :=
  gBB_succ (k := 2) (qloop_seg (gBB 2) 3 5912269495 328631634880 169139786475 2 99998 69 S46.down (qloop_seg (gBB 2) 3 5912269495 328631634880 169139786475 1 99997 73 (seg_one1 (rec := (gBB 2)) (j := 3) (cap := 5912269495) (num := 328631634880) (den := 169139786475) (q := 73) (eloop_cons (rec := (gBB 2)) (j := 3) (q := 73) (cap := 5912269495) (num := 328631634880) (den := 169139786475) (n := 99) (pw := 73) (s := 74) (rec_ok (a := gtest 24318740981120 12347204412675) O38) (eloop_cons (rec := (gBB 2)) (j := 3) (q := 73) (cap := 5912269495) (num := 328631634880) (den := 169139786475) (n := 98) (pw := 5329) (s := 5403) H39.down E40.down))) (qloop_seg (gBB 2) 3 5912269495 328631634880 169139786475 14 99983 75 S45.down (qloop_seg (gBB 2) 3 5912269495 328631634880 169139786475 12 99971 103 S44.down (qloop_seg (gBB 2) 3 5912269495 328631634880 169139786475 18 99953 127 S43.down (qloop_seg (gBB 2) 3 5912269495 328631634880 169139786475 58 99895 163 S42.down T41.down))))))

private def C48 := ckp5 67 2
private def C49 := ckp5 67 3
private def C50 := ckp5 67 4
private def C51 := ckp5 67 5
private def C52 := ckp5 67 6
private def C53 := ckp5 67 7
private lemma QH54 : qsR 2 6 1 67 1 = true := by
  have hE : ∀ e ∈ 𝒩           1 7, caseOK 2 6 1 67 e = true := by
    intro e he
    rw [𝒢                ] at he
    obtain ⟨h1, h2⟩ := he
    interval_cases e
    exacts [(caseOK_of (q := 67) (e := 1) O47), C48.down, C49.down, C50.down, C51.down, C52.down, C53.down]
  show (smallDiv 67 || (𝒩           1 7).all (fun e => caseOK 2 6 1 67 e)) && true = true
  rw [𝒹.mpr                hE]
  simp

private def QS55 := ckp2 69 250
private def QS56 := ckp2 569 250
private def QS57 := ckp2 1069 250
private def QS58 := ckp2 1569 250
private def QS59 := ckp2 2069 112
private def X30 : PLift (boxOK 2 6 1 = true) := ⟨box_of XB1.down (qs_split 31 15 1116 QS2.down (qs_split 61 1 1115 QH32 (qs_split 63 2 1113 QS33.down (qs_split 67 1 1112 QH54 (qs_split 69 250 862 QS55.down (qs_split 569 250 612 QS56.down (qs_split 1069 250 362 QS57.down (qs_split 1569 250 112 QS58.down QS59.down))))))))⟩

private def X31 := ckp1 2 6 2
private def X32 := ckp1 2 6 3
private def X33 := ckp1 2 6 4
private def X34 := ckp1 2 7 1
private def X35 := ckp1 2 7 2
private def X36 := ckp1 2 7 3
private def X37 := ckp1 2 8 1
private def X38 := ckp1 2 8 2
private def X39 := ckp1 2 9 1
private def X40 := ckp1 3 1 1
private def X41 := ckp1 3 1 2
private def X42 := ckp1 3 1 3
private def X43 := ckp1 3 1 4
private def X44 := ckp1 3 1 5
private def X45 := ckp1 3 1 6
private def X46 := ckp1 3 1 7
private def X47 := ckp1 3 2 1
private def X48 := ckp1 3 2 2
private def X49 := ckp1 3 2 3
private def X50 := ckp1 3 2 4
private def X51 := ckp1 3 2 5
private def X52 := ckp1 3 2 6
private def X53 := ckp1 3 3 1
private def X54 := ckp1 3 3 2
private def X55 := ckp1 3 3 3
private def X56 := ckp1 3 3 4
private def X57 := ckp1 3 3 5
private def X58 := ckp1 3 4 1
private def X59 := ckp1 3 4 2
private def X60 := ckp1 3 4 3
private def X61 := ckp1 3 4 4
private def X62 := ckp1 3 4 5
private def X63 := ckp1 3 5 1
private def X64 := ckp1 3 5 2
private def X65 := ckp1 3 5 3
private def X66 := ckp1 3 5 4
private def X67 := ckp1 3 6 1
private def X68 := ckp1 3 6 2
private def X69 := ckp1 3 6 3
private def X70 := ckp1 3 7 1
private def X71 := ckp1 3 7 2
private def X72 := ckp1 3 8 1
private def X73 := ckp1 3 9 1
private def X74 := ckp1 4 1 1
private def X75 := ckp1 4 1 2
private def X76 := ckp1 4 1 3
private def X77 := ckp1 4 1 4
private def X78 := ckp1 4 1 5
private def X79 := ckp1 4 1 6
private def X80 := ckp1 4 1 7
private def X81 := ckp1 4 2 1
private def X82 := ckp1 4 2 2
private def X83 := ckp1 4 2 3
private def X84 := ckp1 4 2 4
private def X85 := ckp1 4 2 5
private def X86 := ckp1 4 2 6
private def X87 := ckp1 4 3 1
private def X88 := ckp1 4 3 2
private def X89 := ckp1 4 3 3
private def X90 := ckp1 4 3 4
private def X91 := ckp1 4 3 5
private def X92 := ckp1 4 4 1
private def X93 := ckp1 4 4 2
private def X94 := ckp1 4 4 3
private def X95 := ckp1 4 4 4
private def X96 := ckp1 4 5 1
private def X97 := ckp1 4 5 2
private def X98 := ckp1 4 5 3
private def X99 := ckp1 4 6 1
private def X100 := ckp1 4 6 2
private def X101 := ckp1 4 7 1
private def X102 := ckp1 4 7 2
private def X103 := ckp1 4 8 1
private def X104 := ckp1 5 1 1
private def X105 := ckp1 5 1 2
private def X106 := ckp1 5 1 3
private def X107 := ckp1 5 1 4
private def X108 := ckp1 5 1 5
private def X109 := ckp1 5 1 6
private def X110 := ckp1 5 2 1
private def X111 := ckp1 5 2 2
private def X112 := ckp1 5 2 3
private def X113 := ckp1 5 2 4
private def X114 := ckp1 5 2 5
private def X115 := ckp1 5 3 1
private def X116 := ckp1 5 3 2
private def X117 := ckp1 5 3 3
private def X118 := ckp1 5 3 4
private def X119 := ckp1 5 4 1
private def X120 := ckp1 5 4 2
private def X121 := ckp1 5 4 3
private def X122 := ckp1 5 4 4
private def X123 := ckp1 5 5 1
private def X124 := ckp1 5 5 2
private def X125 := ckp1 5 5 3
private def X126 := ckp1 5 6 1
private def X127 := ckp1 5 6 2
private def X128 := ckp1 5 7 1
private def X129 := ckp1 6 1 1
private def X130 := ckp1 6 1 2
private def X131 := ckp1 6 1 3
private def X132 := ckp1 6 1 4
private def X133 := ckp1 6 1 5
private def X134 := ckp1 6 2 1
private def X135 := ckp1 6 2 2
private def X136 := ckp1 6 2 3
private def X137 := ckp1 6 2 4
private def X138 := ckp1 6 2 5
private def X139 := ckp1 6 3 1
private def X140 := ckp1 6 3 2
private def X141 := ckp1 6 3 3
private def X142 := ckp1 6 3 4
private def X143 := ckp1 6 4 1
private def X144 := ckp1 6 4 2
private def X145 := ckp1 6 4 3
private def X146 := ckp1 6 5 1
private def X147 := ckp1 6 5 2
private def X148 := ckp1 6 6 1
private def X149 := ckp1 6 7 1
private def X150 := ckp1 7 1 1
private def X151 := ckp1 7 1 2
private def X152 := ckp1 7 1 3
private def X153 := ckp1 7 1 4
private def X154 := ckp1 7 1 5
private def X155 := ckp1 7 2 1
private def X156 := ckp1 7 2 2
private def X157 := ckp1 7 2 3
private def X158 := ckp1 7 2 4
private def X159 := ckp1 7 3 1
private def X160 := ckp1 7 3 2
private def X161 := ckp1 7 3 3
private def X162 := ckp1 7 4 1
private def X163 := ckp1 7 4 2
private def X164 := ckp1 7 5 1
private def X165 := ckp1 7 5 2
private def X166 := ckp1 7 6 1
private def X167 := ckp1 8 1 1
private def X168 := ckp1 8 1 2
private def X169 := ckp1 8 1 3
private def X170 := ckp1 8 1 4
private def X171 := ckp1 8 2 1
private def X172 := ckp1 8 2 2
private def X173 := ckp1 8 2 3
private def X174 := ckp1 8 2 4
private def X175 := ckp1 8 3 1
private def X176 := ckp1 8 3 2
private def X177 := ckp1 8 3 3
private def X178 := ckp1 8 4 1
private def X179 := ckp1 8 4 2
private def X180 := ckp1 8 5 1
private def X181 := ckp1 9 1 1
private def X182 := ckp1 9 1 2
private def X183 := ckp1 9 1 3
private def X184 := ckp1 9 1 4
private def X185 := ckp1 9 2 1
private def X186 := ckp1 9 2 2
private def X187 := ckp1 9 2 3
private def X188 := ckp1 9 3 1
private def X189 := ckp1 9 3 2
private def X190 := ckp1 9 4 1
private def X191 := ckp1 9 5 1
private def X192 := ckp1 10 1 1
private def X193 := ckp1 10 1 2
private def X194 := ckp1 10 1 3
private def X195 := ckp1 10 2 1
private def X196 := ckp1 10 2 2
private def X197 := ckp1 10 3 1
private def X198 := ckp1 10 3 2
private def X199 := ckp1 10 4 1
private def X200 := ckp1 11 1 1
private def X201 := ckp1 11 1 2
private def X202 := ckp1 11 1 3
private def X203 := ckp1 11 2 1
private def X204 := ckp1 11 2 2
private def X205 := ckp1 11 3 1
private def X206 := ckp1 12 1 1
private def X207 := ckp1 12 1 2
private def X208 := ckp1 12 2 1
private def X209 := ckp1 12 3 1
private def X210 := ckp1 13 1 1
private def X211 := ckp1 13 1 2
private def X212 := ckp1 13 2 1
private def X213 := ckp1 14 1 1
private def X214 := ckp1 15 1 1

private def boxL : List ℕ → Bool
  | [b1, b2, b3] => boxOK b1 b2 b3
  | _ => false

private def liveP : List ℕ → Bool
  | [b1, b2, b3] => decide (PF b1 b2 b3 * 51666615 < 10 ^ 21) && !decide (2 * PF b1 b2 b3 ≤ SF b1 b2 b3)
  | _ => false

private def liveL0 : List (List ℕ) :=
  [[2, 1, 1], [2, 1, 2], [2, 1, 3], [2, 1, 4], [2, 1, 5], [2, 1, 6], [2, 1, 7], [2, 1, 8], [2, 2, 1], [2, 2, 2], [2, 2, 3], [2, 2, 4], [2, 2, 5], [2, 2, 6], [2, 2, 7], [2, 3, 1], [2, 3, 2], [2, 3, 3], [2, 3, 4], [2, 3, 5], [2, 3, 6], [2, 4, 1], [2, 4, 2], [2, 4, 3], [2, 4, 4], [2, 4, 5], [2, 5, 1], [2, 5, 2], [2, 5, 3], [2, 5, 4], [2, 6, 1], [2, 6, 2], [2, 6, 3], [2, 6, 4], [2, 7, 1], [2, 7, 2], [2, 7, 3], [2, 8, 1], [2, 8, 2], [2, 9, 1]]

private lemma LC0 : ∀ l ∈ liveL0, boxL l = true :=
  𝒜.mpr                    ⟨X0.down, 𝒜.mpr                    ⟨X1.down, 𝒜.mpr                    ⟨X2.down, 𝒜.mpr                    ⟨X3.down, 𝒜.mpr                    ⟨X4.down, 𝒜.mpr                    ⟨X5.down, 𝒜.mpr                    ⟨X6.down, 𝒜.mpr                    ⟨X7.down, 𝒜.mpr                    ⟨X8.down, 𝒜.mpr                    ⟨X9.down, 𝒜.mpr                    ⟨X10.down, 𝒜.mpr                    ⟨X11.down, 𝒜.mpr                    ⟨X12.down, 𝒜.mpr                    ⟨X13.down, 𝒜.mpr                    ⟨X14.down, 𝒜.mpr                    ⟨X15.down, 𝒜.mpr                    ⟨X16.down, 𝒜.mpr                    ⟨X17.down, 𝒜.mpr                    ⟨X18.down, 𝒜.mpr                    ⟨X19.down, 𝒜.mpr                    ⟨X20.down, 𝒜.mpr                    ⟨X21.down, 𝒜.mpr                    ⟨X22.down, 𝒜.mpr                    ⟨X23.down, 𝒜.mpr                    ⟨X24.down, 𝒜.mpr                    ⟨X25.down, 𝒜.mpr                    ⟨X26.down, 𝒜.mpr                    ⟨X27.down, 𝒜.mpr                    ⟨X28.down, 𝒜.mpr                    ⟨X29.down, 𝒜.mpr                    ⟨X30.down, 𝒜.mpr                    ⟨X31.down, 𝒜.mpr                    ⟨X32.down, 𝒜.mpr                    ⟨X33.down, 𝒜.mpr                    ⟨X34.down, 𝒜.mpr                    ⟨X35.down, 𝒜.mpr                    ⟨X36.down, 𝒜.mpr                    ⟨X37.down, 𝒜.mpr                    ⟨X38.down, 𝒜.mpr                    ⟨X39.down, fun _ h => nomatch h⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

private def allB2 : List (List ℕ) :=
  (𝒩           1 9).flatMap (fun b2 => (𝒩           1 8).map (fun b3 => [2, b2, b3]))

private lemma cover2 : (allB2).filter liveP = liveL0 := by decide +kernel

theorem ckh1 (ν1 ν2 ν3 : _) (h : 10 ^ 21 ≤ PF ν1 ν2 ν3 * 51666615 := by norm_num [PF]) :
    10 ^ 21 ≤ PF ν1 ν2 ν3 * 51666615 := h

private lemma boxv2 {b2 b3 : ℕ} (hb2 : 1 ≤ b2) (hb3 : 1 ≤ b3) (hna : SF 2 b2 b3 < 2 * PF 2 b2 b3) (hs : PF 2 b2 b3 * 51666615 < 10 ^ 21) : boxOK 2 b2 b3 = true := by
  have u2 : b2 ≤ 9 := by
    by_contra hc
    have k1 : PF 2 10 1 ≤ PF 2 b2 b3 := by unfold PF; gcongr <;> omega
    have k2 := ckh1 2 10 1
    have k3 := 𝒞                    51666615 k1
    omega
  have u3 : b3 ≤ 8 := by
    by_contra hc
    have k1 : PF 2 1 9 ≤ PF 2 b2 b3 := by unfold PF; gcongr <;> omega
    have k2 := ckh1 2 1 9
    have k3 := 𝒞                    51666615 k1
    omega
  have hm : [2, b2, b3] ∈ allB2 := 𝒰.mpr                ⟨b2, 𝒢.mpr                 ⟨hb2, by omega⟩, 𝒵.mpr            ⟨b3, 𝒢.mpr                 ⟨hb3, by omega⟩, rfl⟩⟩
  have hlv : [2, b2, b3] ∈ liveL0 := by
    rw [← cover2]
    refine 𝒯.mpr               ⟨hm, ?_⟩
    simp only [liveP, decide_eq_true hs, decide_eq_false (𝒸.mpr          hna), 𝒳             , 𝒱            ]
  exact LC0 _ hlv

private def liveL1 : List (List ℕ) :=
  [[3, 1, 1], [3, 1, 2], [3, 1, 3], [3, 1, 4], [3, 1, 5], [3, 1, 6], [3, 1, 7], [3, 2, 1], [3, 2, 2], [3, 2, 3], [3, 2, 4], [3, 2, 5], [3, 2, 6], [3, 3, 1], [3, 3, 2], [3, 3, 3], [3, 3, 4], [3, 3, 5], [3, 4, 1], [3, 4, 2], [3, 4, 3], [3, 4, 4], [3, 4, 5], [3, 5, 1], [3, 5, 2], [3, 5, 3], [3, 5, 4], [3, 6, 1], [3, 6, 2], [3, 6, 3], [3, 7, 1], [3, 7, 2], [3, 8, 1], [3, 9, 1]]

private lemma LC1 : ∀ l ∈ liveL1, boxL l = true :=
  𝒜.mpr                    ⟨X40.down, 𝒜.mpr                    ⟨X41.down, 𝒜.mpr                    ⟨X42.down, 𝒜.mpr                    ⟨X43.down, 𝒜.mpr                    ⟨X44.down, 𝒜.mpr                    ⟨X45.down, 𝒜.mpr                    ⟨X46.down, 𝒜.mpr                    ⟨X47.down, 𝒜.mpr                    ⟨X48.down, 𝒜.mpr                    ⟨X49.down, 𝒜.mpr                    ⟨X50.down, 𝒜.mpr                    ⟨X51.down, 𝒜.mpr                    ⟨X52.down, 𝒜.mpr                    ⟨X53.down, 𝒜.mpr                    ⟨X54.down, 𝒜.mpr                    ⟨X55.down, 𝒜.mpr                    ⟨X56.down, 𝒜.mpr                    ⟨X57.down, 𝒜.mpr                    ⟨X58.down, 𝒜.mpr                    ⟨X59.down, 𝒜.mpr                    ⟨X60.down, 𝒜.mpr                    ⟨X61.down, 𝒜.mpr                    ⟨X62.down, 𝒜.mpr                    ⟨X63.down, 𝒜.mpr                    ⟨X64.down, 𝒜.mpr                    ⟨X65.down, 𝒜.mpr                    ⟨X66.down, 𝒜.mpr                    ⟨X67.down, 𝒜.mpr                    ⟨X68.down, 𝒜.mpr                    ⟨X69.down, 𝒜.mpr                    ⟨X70.down, 𝒜.mpr                    ⟨X71.down, 𝒜.mpr                    ⟨X72.down, 𝒜.mpr                    ⟨X73.down, fun _ h => nomatch h⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

private def allB3 : List (List ℕ) :=
  (𝒩           1 9).flatMap (fun b2 => (𝒩           1 7).map (fun b3 => [3, b2, b3]))

private lemma cover3 : (allB3).filter liveP = liveL1 := by decide +kernel

private lemma boxv3 {b2 b3 : ℕ} (hb2 : 1 ≤ b2) (hb3 : 1 ≤ b3) (hna : SF 3 b2 b3 < 2 * PF 3 b2 b3) (hs : PF 3 b2 b3 * 51666615 < 10 ^ 21) : boxOK 3 b2 b3 = true := by
  have u2 : b2 ≤ 9 := by
    by_contra hc
    have k1 : PF 3 10 1 ≤ PF 3 b2 b3 := by unfold PF; gcongr <;> omega
    have k2 := ckh1 3 10 1
    have k3 := 𝒞                    51666615 k1
    omega
  have u3 : b3 ≤ 7 := by
    by_contra hc
    have k1 : PF 3 1 8 ≤ PF 3 b2 b3 := by unfold PF; gcongr <;> omega
    have k2 := ckh1 3 1 8
    have k3 := 𝒞                    51666615 k1
    omega
  have hm : [3, b2, b3] ∈ allB3 := 𝒰.mpr                ⟨b2, 𝒢.mpr                 ⟨hb2, by omega⟩, 𝒵.mpr            ⟨b3, 𝒢.mpr                 ⟨hb3, by omega⟩, rfl⟩⟩
  have hlv : [3, b2, b3] ∈ liveL1 := by
    rw [← cover3]
    refine 𝒯.mpr               ⟨hm, ?_⟩
    simp only [liveP, decide_eq_true hs, decide_eq_false (𝒸.mpr          hna), 𝒳             , 𝒱            ]
  exact LC1 _ hlv

private def liveL2 : List (List ℕ) :=
  [[4, 1, 1], [4, 1, 2], [4, 1, 3], [4, 1, 4], [4, 1, 5], [4, 1, 6], [4, 1, 7], [4, 2, 1], [4, 2, 2], [4, 2, 3], [4, 2, 4], [4, 2, 5], [4, 2, 6], [4, 3, 1], [4, 3, 2], [4, 3, 3], [4, 3, 4], [4, 3, 5], [4, 4, 1], [4, 4, 2], [4, 4, 3], [4, 4, 4], [4, 5, 1], [4, 5, 2], [4, 5, 3], [4, 6, 1], [4, 6, 2], [4, 7, 1], [4, 7, 2], [4, 8, 1]]

private lemma LC2 : ∀ l ∈ liveL2, boxL l = true :=
  𝒜.mpr                    ⟨X74.down, 𝒜.mpr                    ⟨X75.down, 𝒜.mpr                    ⟨X76.down, 𝒜.mpr                    ⟨X77.down, 𝒜.mpr                    ⟨X78.down, 𝒜.mpr                    ⟨X79.down, 𝒜.mpr                    ⟨X80.down, 𝒜.mpr                    ⟨X81.down, 𝒜.mpr                    ⟨X82.down, 𝒜.mpr                    ⟨X83.down, 𝒜.mpr                    ⟨X84.down, 𝒜.mpr                    ⟨X85.down, 𝒜.mpr                    ⟨X86.down, 𝒜.mpr                    ⟨X87.down, 𝒜.mpr                    ⟨X88.down, 𝒜.mpr                    ⟨X89.down, 𝒜.mpr                    ⟨X90.down, 𝒜.mpr                    ⟨X91.down, 𝒜.mpr                    ⟨X92.down, 𝒜.mpr                    ⟨X93.down, 𝒜.mpr                    ⟨X94.down, 𝒜.mpr                    ⟨X95.down, 𝒜.mpr                    ⟨X96.down, 𝒜.mpr                    ⟨X97.down, 𝒜.mpr                    ⟨X98.down, 𝒜.mpr                    ⟨X99.down, 𝒜.mpr                    ⟨X100.down, 𝒜.mpr                    ⟨X101.down, 𝒜.mpr                    ⟨X102.down, 𝒜.mpr                    ⟨X103.down, fun _ h => nomatch h⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

private def allB4 : List (List ℕ) :=
  (𝒩           1 8).flatMap (fun b2 => (𝒩           1 7).map (fun b3 => [4, b2, b3]))

private lemma cover4 : (allB4).filter liveP = liveL2 := by decide +kernel

private lemma boxv4 {b2 b3 : ℕ} (hb2 : 1 ≤ b2) (hb3 : 1 ≤ b3) (hna : SF 4 b2 b3 < 2 * PF 4 b2 b3) (hs : PF 4 b2 b3 * 51666615 < 10 ^ 21) : boxOK 4 b2 b3 = true := by
  have u2 : b2 ≤ 8 := by
    by_contra hc
    have k1 : PF 4 9 1 ≤ PF 4 b2 b3 := by unfold PF; gcongr <;> omega
    have k2 := ckh1 4 9 1
    have k3 := 𝒞                    51666615 k1
    omega
  have u3 : b3 ≤ 7 := by
    by_contra hc
    have k1 : PF 4 1 8 ≤ PF 4 b2 b3 := by unfold PF; gcongr <;> omega
    have k2 := ckh1 4 1 8
    have k3 := 𝒞                    51666615 k1
    omega
  have hm : [4, b2, b3] ∈ allB4 := 𝒰.mpr                ⟨b2, 𝒢.mpr                 ⟨hb2, by omega⟩, 𝒵.mpr            ⟨b3, 𝒢.mpr                 ⟨hb3, by omega⟩, rfl⟩⟩
  have hlv : [4, b2, b3] ∈ liveL2 := by
    rw [← cover4]
    refine 𝒯.mpr               ⟨hm, ?_⟩
    simp only [liveP, decide_eq_true hs, decide_eq_false (𝒸.mpr          hna), 𝒳             , 𝒱            ]
  exact LC2 _ hlv

private def liveL3 : List (List ℕ) :=
  [[5, 1, 1], [5, 1, 2], [5, 1, 3], [5, 1, 4], [5, 1, 5], [5, 1, 6], [5, 2, 1], [5, 2, 2], [5, 2, 3], [5, 2, 4], [5, 2, 5], [5, 3, 1], [5, 3, 2], [5, 3, 3], [5, 3, 4], [5, 4, 1], [5, 4, 2], [5, 4, 3], [5, 4, 4], [5, 5, 1], [5, 5, 2], [5, 5, 3], [5, 6, 1], [5, 6, 2], [5, 7, 1]]

private lemma LC3 : ∀ l ∈ liveL3, boxL l = true :=
  𝒜.mpr                    ⟨X104.down, 𝒜.mpr                    ⟨X105.down, 𝒜.mpr                    ⟨X106.down, 𝒜.mpr                    ⟨X107.down, 𝒜.mpr                    ⟨X108.down, 𝒜.mpr                    ⟨X109.down, 𝒜.mpr                    ⟨X110.down, 𝒜.mpr                    ⟨X111.down, 𝒜.mpr                    ⟨X112.down, 𝒜.mpr                    ⟨X113.down, 𝒜.mpr                    ⟨X114.down, 𝒜.mpr                    ⟨X115.down, 𝒜.mpr                    ⟨X116.down, 𝒜.mpr                    ⟨X117.down, 𝒜.mpr                    ⟨X118.down, 𝒜.mpr                    ⟨X119.down, 𝒜.mpr                    ⟨X120.down, 𝒜.mpr                    ⟨X121.down, 𝒜.mpr                    ⟨X122.down, 𝒜.mpr                    ⟨X123.down, 𝒜.mpr                    ⟨X124.down, 𝒜.mpr                    ⟨X125.down, 𝒜.mpr                    ⟨X126.down, 𝒜.mpr                    ⟨X127.down, 𝒜.mpr                    ⟨X128.down, fun _ h => nomatch h⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

private def allB5 : List (List ℕ) :=
  (𝒩           1 7).flatMap (fun b2 => (𝒩           1 6).map (fun b3 => [5, b2, b3]))

private lemma cover5 : (allB5).filter liveP = liveL3 := by decide +kernel

private lemma boxv5 {b2 b3 : ℕ} (hb2 : 1 ≤ b2) (hb3 : 1 ≤ b3) (hna : SF 5 b2 b3 < 2 * PF 5 b2 b3) (hs : PF 5 b2 b3 * 51666615 < 10 ^ 21) : boxOK 5 b2 b3 = true := by
  have u2 : b2 ≤ 7 := by
    by_contra hc
    have k1 : PF 5 8 1 ≤ PF 5 b2 b3 := by unfold PF; gcongr <;> omega
    have k2 := ckh1 5 8 1
    have k3 := 𝒞                    51666615 k1
    omega
  have u3 : b3 ≤ 6 := by
    by_contra hc
    have k1 : PF 5 1 7 ≤ PF 5 b2 b3 := by unfold PF; gcongr <;> omega
    have k2 := ckh1 5 1 7
    have k3 := 𝒞                    51666615 k1
    omega
  have hm : [5, b2, b3] ∈ allB5 := 𝒰.mpr                ⟨b2, 𝒢.mpr                 ⟨hb2, by omega⟩, 𝒵.mpr            ⟨b3, 𝒢.mpr                 ⟨hb3, by omega⟩, rfl⟩⟩
  have hlv : [5, b2, b3] ∈ liveL3 := by
    rw [← cover5]
    refine 𝒯.mpr               ⟨hm, ?_⟩
    simp only [liveP, decide_eq_true hs, decide_eq_false (𝒸.mpr          hna), 𝒳             , 𝒱            ]
  exact LC3 _ hlv

private def liveL4 : List (List ℕ) :=
  [[6, 1, 1], [6, 1, 2], [6, 1, 3], [6, 1, 4], [6, 1, 5], [6, 2, 1], [6, 2, 2], [6, 2, 3], [6, 2, 4], [6, 2, 5], [6, 3, 1], [6, 3, 2], [6, 3, 3], [6, 3, 4], [6, 4, 1], [6, 4, 2], [6, 4, 3], [6, 5, 1], [6, 5, 2], [6, 6, 1], [6, 7, 1]]

private lemma LC4 : ∀ l ∈ liveL4, boxL l = true :=
  𝒜.mpr                    ⟨X129.down, 𝒜.mpr                    ⟨X130.down, 𝒜.mpr                    ⟨X131.down, 𝒜.mpr                    ⟨X132.down, 𝒜.mpr                    ⟨X133.down, 𝒜.mpr                    ⟨X134.down, 𝒜.mpr                    ⟨X135.down, 𝒜.mpr                    ⟨X136.down, 𝒜.mpr                    ⟨X137.down, 𝒜.mpr                    ⟨X138.down, 𝒜.mpr                    ⟨X139.down, 𝒜.mpr                    ⟨X140.down, 𝒜.mpr                    ⟨X141.down, 𝒜.mpr                    ⟨X142.down, 𝒜.mpr                    ⟨X143.down, 𝒜.mpr                    ⟨X144.down, 𝒜.mpr                    ⟨X145.down, 𝒜.mpr                    ⟨X146.down, 𝒜.mpr                    ⟨X147.down, 𝒜.mpr                    ⟨X148.down, 𝒜.mpr                    ⟨X149.down, fun _ h => nomatch h⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

private def allB6 : List (List ℕ) :=
  (𝒩           1 7).flatMap (fun b2 => (𝒩           1 5).map (fun b3 => [6, b2, b3]))

private lemma cover6 : (allB6).filter liveP = liveL4 := by decide +kernel

private lemma boxv6 {b2 b3 : ℕ} (hb2 : 1 ≤ b2) (hb3 : 1 ≤ b3) (hna : SF 6 b2 b3 < 2 * PF 6 b2 b3) (hs : PF 6 b2 b3 * 51666615 < 10 ^ 21) : boxOK 6 b2 b3 = true := by
  have u2 : b2 ≤ 7 := by
    by_contra hc
    have k1 : PF 6 8 1 ≤ PF 6 b2 b3 := by unfold PF; gcongr <;> omega
    have k2 := ckh1 6 8 1
    have k3 := 𝒞                    51666615 k1
    omega
  have u3 : b3 ≤ 5 := by
    by_contra hc
    have k1 : PF 6 1 6 ≤ PF 6 b2 b3 := by unfold PF; gcongr <;> omega
    have k2 := ckh1 6 1 6
    have k3 := 𝒞                    51666615 k1
    omega
  have hm : [6, b2, b3] ∈ allB6 := 𝒰.mpr                ⟨b2, 𝒢.mpr                 ⟨hb2, by omega⟩, 𝒵.mpr            ⟨b3, 𝒢.mpr                 ⟨hb3, by omega⟩, rfl⟩⟩
  have hlv : [6, b2, b3] ∈ liveL4 := by
    rw [← cover6]
    refine 𝒯.mpr               ⟨hm, ?_⟩
    simp only [liveP, decide_eq_true hs, decide_eq_false (𝒸.mpr          hna), 𝒳             , 𝒱            ]
  exact LC4 _ hlv

private def liveL5 : List (List ℕ) :=
  [[7, 1, 1], [7, 1, 2], [7, 1, 3], [7, 1, 4], [7, 1, 5], [7, 2, 1], [7, 2, 2], [7, 2, 3], [7, 2, 4], [7, 3, 1], [7, 3, 2], [7, 3, 3], [7, 4, 1], [7, 4, 2], [7, 5, 1], [7, 5, 2], [7, 6, 1]]

private lemma LC5 : ∀ l ∈ liveL5, boxL l = true :=
  𝒜.mpr                    ⟨X150.down, 𝒜.mpr                    ⟨X151.down, 𝒜.mpr                    ⟨X152.down, 𝒜.mpr                    ⟨X153.down, 𝒜.mpr                    ⟨X154.down, 𝒜.mpr                    ⟨X155.down, 𝒜.mpr                    ⟨X156.down, 𝒜.mpr                    ⟨X157.down, 𝒜.mpr                    ⟨X158.down, 𝒜.mpr                    ⟨X159.down, 𝒜.mpr                    ⟨X160.down, 𝒜.mpr                    ⟨X161.down, 𝒜.mpr                    ⟨X162.down, 𝒜.mpr                    ⟨X163.down, 𝒜.mpr                    ⟨X164.down, 𝒜.mpr                    ⟨X165.down, 𝒜.mpr                    ⟨X166.down, fun _ h => nomatch h⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

private def allB7 : List (List ℕ) :=
  (𝒩           1 6).flatMap (fun b2 => (𝒩           1 5).map (fun b3 => [7, b2, b3]))

private lemma cover7 : (allB7).filter liveP = liveL5 := by decide +kernel

private lemma boxv7 {b2 b3 : ℕ} (hb2 : 1 ≤ b2) (hb3 : 1 ≤ b3) (hna : SF 7 b2 b3 < 2 * PF 7 b2 b3) (hs : PF 7 b2 b3 * 51666615 < 10 ^ 21) : boxOK 7 b2 b3 = true := by
  have u2 : b2 ≤ 6 := by
    by_contra hc
    have k1 : PF 7 7 1 ≤ PF 7 b2 b3 := by unfold PF; gcongr <;> omega
    have k2 := ckh1 7 7 1
    have k3 := 𝒞                    51666615 k1
    omega
  have u3 : b3 ≤ 5 := by
    by_contra hc
    have k1 : PF 7 1 6 ≤ PF 7 b2 b3 := by unfold PF; gcongr <;> omega
    have k2 := ckh1 7 1 6
    have k3 := 𝒞                    51666615 k1
    omega
  have hm : [7, b2, b3] ∈ allB7 := 𝒰.mpr                ⟨b2, 𝒢.mpr                 ⟨hb2, by omega⟩, 𝒵.mpr            ⟨b3, 𝒢.mpr                 ⟨hb3, by omega⟩, rfl⟩⟩
  have hlv : [7, b2, b3] ∈ liveL5 := by
    rw [← cover7]
    refine 𝒯.mpr               ⟨hm, ?_⟩
    simp only [liveP, decide_eq_true hs, decide_eq_false (𝒸.mpr          hna), 𝒳             , 𝒱            ]
  exact LC5 _ hlv

private def liveL6 : List (List ℕ) :=
  [[8, 1, 1], [8, 1, 2], [8, 1, 3], [8, 1, 4], [8, 2, 1], [8, 2, 2], [8, 2, 3], [8, 2, 4], [8, 3, 1], [8, 3, 2], [8, 3, 3], [8, 4, 1], [8, 4, 2], [8, 5, 1]]

private lemma LC6 : ∀ l ∈ liveL6, boxL l = true :=
  𝒜.mpr                    ⟨X167.down, 𝒜.mpr                    ⟨X168.down, 𝒜.mpr                    ⟨X169.down, 𝒜.mpr                    ⟨X170.down, 𝒜.mpr                    ⟨X171.down, 𝒜.mpr                    ⟨X172.down, 𝒜.mpr                    ⟨X173.down, 𝒜.mpr                    ⟨X174.down, 𝒜.mpr                    ⟨X175.down, 𝒜.mpr                    ⟨X176.down, 𝒜.mpr                    ⟨X177.down, 𝒜.mpr                    ⟨X178.down, 𝒜.mpr                    ⟨X179.down, 𝒜.mpr                    ⟨X180.down, fun _ h => nomatch h⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

private def allB8 : List (List ℕ) :=
  (𝒩           1 5).flatMap (fun b2 => (𝒩           1 4).map (fun b3 => [8, b2, b3]))

private lemma cover8 : (allB8).filter liveP = liveL6 := by decide +kernel

private lemma boxv8 {b2 b3 : ℕ} (hb2 : 1 ≤ b2) (hb3 : 1 ≤ b3) (hna : SF 8 b2 b3 < 2 * PF 8 b2 b3) (hs : PF 8 b2 b3 * 51666615 < 10 ^ 21) : boxOK 8 b2 b3 = true := by
  have u2 : b2 ≤ 5 := by
    by_contra hc
    have k1 : PF 8 6 1 ≤ PF 8 b2 b3 := by unfold PF; gcongr <;> omega
    have k2 := ckh1 8 6 1
    have k3 := 𝒞                    51666615 k1
    omega
  have u3 : b3 ≤ 4 := by
    by_contra hc
    have k1 : PF 8 1 5 ≤ PF 8 b2 b3 := by unfold PF; gcongr <;> omega
    have k2 := ckh1 8 1 5
    have k3 := 𝒞                    51666615 k1
    omega
  have hm : [8, b2, b3] ∈ allB8 := 𝒰.mpr                ⟨b2, 𝒢.mpr                 ⟨hb2, by omega⟩, 𝒵.mpr            ⟨b3, 𝒢.mpr                 ⟨hb3, by omega⟩, rfl⟩⟩
  have hlv : [8, b2, b3] ∈ liveL6 := by
    rw [← cover8]
    refine 𝒯.mpr               ⟨hm, ?_⟩
    simp only [liveP, decide_eq_true hs, decide_eq_false (𝒸.mpr          hna), 𝒳             , 𝒱            ]
  exact LC6 _ hlv

private def liveL7 : List (List ℕ) :=
  [[9, 1, 1], [9, 1, 2], [9, 1, 3], [9, 1, 4], [9, 2, 1], [9, 2, 2], [9, 2, 3], [9, 3, 1], [9, 3, 2], [9, 4, 1], [9, 5, 1]]

private lemma LC7 : ∀ l ∈ liveL7, boxL l = true :=
  𝒜.mpr                    ⟨X181.down, 𝒜.mpr                    ⟨X182.down, 𝒜.mpr                    ⟨X183.down, 𝒜.mpr                    ⟨X184.down, 𝒜.mpr                    ⟨X185.down, 𝒜.mpr                    ⟨X186.down, 𝒜.mpr                    ⟨X187.down, 𝒜.mpr                    ⟨X188.down, 𝒜.mpr                    ⟨X189.down, 𝒜.mpr                    ⟨X190.down, 𝒜.mpr                    ⟨X191.down, fun _ h => nomatch h⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

private def allB9 : List (List ℕ) :=
  (𝒩           1 5).flatMap (fun b2 => (𝒩           1 4).map (fun b3 => [9, b2, b3]))

private lemma cover9 : (allB9).filter liveP = liveL7 := by decide +kernel

private lemma boxv9 {b2 b3 : ℕ} (hb2 : 1 ≤ b2) (hb3 : 1 ≤ b3) (hna : SF 9 b2 b3 < 2 * PF 9 b2 b3) (hs : PF 9 b2 b3 * 51666615 < 10 ^ 21) : boxOK 9 b2 b3 = true := by
  have u2 : b2 ≤ 5 := by
    by_contra hc
    have k1 : PF 9 6 1 ≤ PF 9 b2 b3 := by unfold PF; gcongr <;> omega
    have k2 := ckh1 9 6 1
    have k3 := 𝒞                    51666615 k1
    omega
  have u3 : b3 ≤ 4 := by
    by_contra hc
    have k1 : PF 9 1 5 ≤ PF 9 b2 b3 := by unfold PF; gcongr <;> omega
    have k2 := ckh1 9 1 5
    have k3 := 𝒞                    51666615 k1
    omega
  have hm : [9, b2, b3] ∈ allB9 := 𝒰.mpr                ⟨b2, 𝒢.mpr                 ⟨hb2, by omega⟩, 𝒵.mpr            ⟨b3, 𝒢.mpr                 ⟨hb3, by omega⟩, rfl⟩⟩
  have hlv : [9, b2, b3] ∈ liveL7 := by
    rw [← cover9]
    refine 𝒯.mpr               ⟨hm, ?_⟩
    simp only [liveP, decide_eq_true hs, decide_eq_false (𝒸.mpr          hna), 𝒳             , 𝒱            ]
  exact LC7 _ hlv

private def liveL8 : List (List ℕ) :=
  [[10, 1, 1], [10, 1, 2], [10, 1, 3], [10, 2, 1], [10, 2, 2], [10, 3, 1], [10, 3, 2], [10, 4, 1]]

private lemma LC8 : ∀ l ∈ liveL8, boxL l = true :=
  𝒜.mpr                    ⟨X192.down, 𝒜.mpr                    ⟨X193.down, 𝒜.mpr                    ⟨X194.down, 𝒜.mpr                    ⟨X195.down, 𝒜.mpr                    ⟨X196.down, 𝒜.mpr                    ⟨X197.down, 𝒜.mpr                    ⟨X198.down, 𝒜.mpr                    ⟨X199.down, fun _ h => nomatch h⟩⟩⟩⟩⟩⟩⟩⟩

private def allB10 : List (List ℕ) :=
  (𝒩           1 4).flatMap (fun b2 => (𝒩           1 3).map (fun b3 => [10, b2, b3]))

private lemma cover10 : (allB10).filter liveP = liveL8 := by decide +kernel

private lemma boxv10 {b2 b3 : ℕ} (hb2 : 1 ≤ b2) (hb3 : 1 ≤ b3) (hna : SF 10 b2 b3 < 2 * PF 10 b2 b3) (hs : PF 10 b2 b3 * 51666615 < 10 ^ 21) : boxOK 10 b2 b3 = true := by
  have u2 : b2 ≤ 4 := by
    by_contra hc
    have k1 : PF 10 5 1 ≤ PF 10 b2 b3 := by unfold PF; gcongr <;> omega
    have k2 := ckh1 10 5 1
    have k3 := 𝒞                    51666615 k1
    omega
  have u3 : b3 ≤ 3 := by
    by_contra hc
    have k1 : PF 10 1 4 ≤ PF 10 b2 b3 := by unfold PF; gcongr <;> omega
    have k2 := ckh1 10 1 4
    have k3 := 𝒞                    51666615 k1
    omega
  have hm : [10, b2, b3] ∈ allB10 := 𝒰.mpr                ⟨b2, 𝒢.mpr                 ⟨hb2, by omega⟩, 𝒵.mpr            ⟨b3, 𝒢.mpr                 ⟨hb3, by omega⟩, rfl⟩⟩
  have hlv : [10, b2, b3] ∈ liveL8 := by
    rw [← cover10]
    refine 𝒯.mpr               ⟨hm, ?_⟩
    simp only [liveP, decide_eq_true hs, decide_eq_false (𝒸.mpr          hna), 𝒳             , 𝒱            ]
  exact LC8 _ hlv

private def liveL9 : List (List ℕ) :=
  [[11, 1, 1], [11, 1, 2], [11, 1, 3], [11, 2, 1], [11, 2, 2], [11, 3, 1]]

private lemma LC9 : ∀ l ∈ liveL9, boxL l = true :=
  𝒜.mpr                    ⟨X200.down, 𝒜.mpr                    ⟨X201.down, 𝒜.mpr                    ⟨X202.down, 𝒜.mpr                    ⟨X203.down, 𝒜.mpr                    ⟨X204.down, 𝒜.mpr                    ⟨X205.down, fun _ h => nomatch h⟩⟩⟩⟩⟩⟩

private def allB11 : List (List ℕ) :=
  (𝒩           1 3).flatMap (fun b2 => (𝒩           1 3).map (fun b3 => [11, b2, b3]))

private lemma cover11 : (allB11).filter liveP = liveL9 := by decide +kernel

private lemma boxv11 {b2 b3 : ℕ} (hb2 : 1 ≤ b2) (hb3 : 1 ≤ b3) (hna : SF 11 b2 b3 < 2 * PF 11 b2 b3) (hs : PF 11 b2 b3 * 51666615 < 10 ^ 21) : boxOK 11 b2 b3 = true := by
  have u2 : b2 ≤ 3 := by
    by_contra hc
    have k1 : PF 11 4 1 ≤ PF 11 b2 b3 := by unfold PF; gcongr <;> omega
    have k2 := ckh1 11 4 1
    have k3 := 𝒞                    51666615 k1
    omega
  have u3 : b3 ≤ 3 := by
    by_contra hc
    have k1 : PF 11 1 4 ≤ PF 11 b2 b3 := by unfold PF; gcongr <;> omega
    have k2 := ckh1 11 1 4
    have k3 := 𝒞                    51666615 k1
    omega
  have hm : [11, b2, b3] ∈ allB11 := 𝒰.mpr                ⟨b2, 𝒢.mpr                 ⟨hb2, by omega⟩, 𝒵.mpr            ⟨b3, 𝒢.mpr                 ⟨hb3, by omega⟩, rfl⟩⟩
  have hlv : [11, b2, b3] ∈ liveL9 := by
    rw [← cover11]
    refine 𝒯.mpr               ⟨hm, ?_⟩
    simp only [liveP, decide_eq_true hs, decide_eq_false (𝒸.mpr          hna), 𝒳             , 𝒱            ]
  exact LC9 _ hlv

private def liveL10 : List (List ℕ) :=
  [[12, 1, 1], [12, 1, 2], [12, 2, 1], [12, 3, 1]]

private lemma LC10 : ∀ l ∈ liveL10, boxL l = true :=
  𝒜.mpr                    ⟨X206.down, 𝒜.mpr                    ⟨X207.down, 𝒜.mpr                    ⟨X208.down, 𝒜.mpr                    ⟨X209.down, fun _ h => nomatch h⟩⟩⟩⟩

private def allB12 : List (List ℕ) :=
  (𝒩           1 3).flatMap (fun b2 => (𝒩           1 2).map (fun b3 => [12, b2, b3]))

private lemma cover12 : (allB12).filter liveP = liveL10 := by decide +kernel

private lemma boxv12 {b2 b3 : ℕ} (hb2 : 1 ≤ b2) (hb3 : 1 ≤ b3) (hna : SF 12 b2 b3 < 2 * PF 12 b2 b3) (hs : PF 12 b2 b3 * 51666615 < 10 ^ 21) : boxOK 12 b2 b3 = true := by
  have u2 : b2 ≤ 3 := by
    by_contra hc
    have k1 : PF 12 4 1 ≤ PF 12 b2 b3 := by unfold PF; gcongr <;> omega
    have k2 := ckh1 12 4 1
    have k3 := 𝒞                    51666615 k1
    omega
  have u3 : b3 ≤ 2 := by
    by_contra hc
    have k1 : PF 12 1 3 ≤ PF 12 b2 b3 := by unfold PF; gcongr <;> omega
    have k2 := ckh1 12 1 3
    have k3 := 𝒞                    51666615 k1
    omega
  have hm : [12, b2, b3] ∈ allB12 := 𝒰.mpr                ⟨b2, 𝒢.mpr                 ⟨hb2, by omega⟩, 𝒵.mpr            ⟨b3, 𝒢.mpr                 ⟨hb3, by omega⟩, rfl⟩⟩
  have hlv : [12, b2, b3] ∈ liveL10 := by
    rw [← cover12]
    refine 𝒯.mpr               ⟨hm, ?_⟩
    simp only [liveP, decide_eq_true hs, decide_eq_false (𝒸.mpr          hna), 𝒳             , 𝒱            ]
  exact LC10 _ hlv

private def liveL11 : List (List ℕ) :=
  [[13, 1, 1], [13, 1, 2], [13, 2, 1]]

private lemma LC11 : ∀ l ∈ liveL11, boxL l = true :=
  𝒜.mpr                    ⟨X210.down, 𝒜.mpr                    ⟨X211.down, 𝒜.mpr                    ⟨X212.down, fun _ h => nomatch h⟩⟩⟩

private def allB13 : List (List ℕ) :=
  (𝒩           1 2).flatMap (fun b2 => (𝒩           1 2).map (fun b3 => [13, b2, b3]))

private lemma cover13 : (allB13).filter liveP = liveL11 := by decide +kernel

private lemma boxv13 {b2 b3 : ℕ} (hb2 : 1 ≤ b2) (hb3 : 1 ≤ b3) (hna : SF 13 b2 b3 < 2 * PF 13 b2 b3) (hs : PF 13 b2 b3 * 51666615 < 10 ^ 21) : boxOK 13 b2 b3 = true := by
  have u2 : b2 ≤ 2 := by
    by_contra hc
    have k1 : PF 13 3 1 ≤ PF 13 b2 b3 := by unfold PF; gcongr <;> omega
    have k2 := ckh1 13 3 1
    have k3 := 𝒞                    51666615 k1
    omega
  have u3 : b3 ≤ 2 := by
    by_contra hc
    have k1 : PF 13 1 3 ≤ PF 13 b2 b3 := by unfold PF; gcongr <;> omega
    have k2 := ckh1 13 1 3
    have k3 := 𝒞                    51666615 k1
    omega
  have hm : [13, b2, b3] ∈ allB13 := 𝒰.mpr                ⟨b2, 𝒢.mpr                 ⟨hb2, by omega⟩, 𝒵.mpr            ⟨b3, 𝒢.mpr                 ⟨hb3, by omega⟩, rfl⟩⟩
  have hlv : [13, b2, b3] ∈ liveL11 := by
    rw [← cover13]
    refine 𝒯.mpr               ⟨hm, ?_⟩
    simp only [liveP, decide_eq_true hs, decide_eq_false (𝒸.mpr          hna), 𝒳             , 𝒱            ]
  exact LC11 _ hlv

private def liveL12 : List (List ℕ) :=
  [[14, 1, 1]]

private lemma LC12 : ∀ l ∈ liveL12, boxL l = true :=
  𝒜.mpr                    ⟨X213.down, fun _ h => nomatch h⟩

private def allB14 : List (List ℕ) :=
  (𝒩           1 1).flatMap (fun b2 => (𝒩           1 1).map (fun b3 => [14, b2, b3]))

private lemma cover14 : (allB14).filter liveP = liveL12 := by decide +kernel

private lemma boxv14 {b2 b3 : ℕ} (hb2 : 1 ≤ b2) (hb3 : 1 ≤ b3) (hna : SF 14 b2 b3 < 2 * PF 14 b2 b3) (hs : PF 14 b2 b3 * 51666615 < 10 ^ 21) : boxOK 14 b2 b3 = true := by
  have u2 : b2 ≤ 1 := by
    by_contra hc
    have k1 : PF 14 2 1 ≤ PF 14 b2 b3 := by unfold PF; gcongr <;> omega
    have k2 := ckh1 14 2 1
    have k3 := 𝒞                    51666615 k1
    omega
  have u3 : b3 ≤ 1 := by
    by_contra hc
    have k1 : PF 14 1 2 ≤ PF 14 b2 b3 := by unfold PF; gcongr <;> omega
    have k2 := ckh1 14 1 2
    have k3 := 𝒞                    51666615 k1
    omega
  have hm : [14, b2, b3] ∈ allB14 := 𝒰.mpr                ⟨b2, 𝒢.mpr                 ⟨hb2, by omega⟩, 𝒵.mpr            ⟨b3, 𝒢.mpr                 ⟨hb3, by omega⟩, rfl⟩⟩
  have hlv : [14, b2, b3] ∈ liveL12 := by
    rw [← cover14]
    refine 𝒯.mpr               ⟨hm, ?_⟩
    simp only [liveP, decide_eq_true hs, decide_eq_false (𝒸.mpr          hna), 𝒳             , 𝒱            ]
  exact LC12 _ hlv

private def liveL13 : List (List ℕ) :=
  [[15, 1, 1]]

private lemma LC13 : ∀ l ∈ liveL13, boxL l = true :=
  𝒜.mpr                    ⟨X214.down, fun _ h => nomatch h⟩

private def allB15 : List (List ℕ) :=
  (𝒩           1 1).flatMap (fun b2 => (𝒩           1 1).map (fun b3 => [15, b2, b3]))

private lemma cover15 : (allB15).filter liveP = liveL13 := by decide +kernel

private lemma boxv15 {b2 b3 : ℕ} (hb2 : 1 ≤ b2) (hb3 : 1 ≤ b3) (hna : SF 15 b2 b3 < 2 * PF 15 b2 b3) (hs : PF 15 b2 b3 * 51666615 < 10 ^ 21) : boxOK 15 b2 b3 = true := by
  have u2 : b2 ≤ 1 := by
    by_contra hc
    have k1 : PF 15 2 1 ≤ PF 15 b2 b3 := by unfold PF; gcongr <;> omega
    have k2 := ckh1 15 2 1
    have k3 := 𝒞                    51666615 k1
    omega
  have u3 : b3 ≤ 1 := by
    by_contra hc
    have k1 : PF 15 1 2 ≤ PF 15 b2 b3 := by unfold PF; gcongr <;> omega
    have k2 := ckh1 15 1 2
    have k3 := 𝒞                    51666615 k1
    omega
  have hm : [15, b2, b3] ∈ allB15 := 𝒰.mpr                ⟨b2, 𝒢.mpr                 ⟨hb2, by omega⟩, 𝒵.mpr            ⟨b3, 𝒢.mpr                 ⟨hb3, by omega⟩, rfl⟩⟩
  have hlv : [15, b2, b3] ∈ liveL13 := by
    rw [← cover15]
    refine 𝒯.mpr               ⟨hm, ?_⟩
    simp only [liveP, decide_eq_true hs, decide_eq_false (𝒸.mpr          hna), 𝒳             , 𝒱            ]
  exact LC13 _ hlv

private lemma box_all {b1 b2 b3 : ℕ} (hb1 : 2 ≤ b1) (hb2 : 1 ≤ b2) (hb3 : 1 ≤ b3) (hs : PF b1 b2 b3 * 51666615 < 10 ^ 21) : boxOK b1 b2 b3 = true := by
  have u1 : b1 ≤ 15 := by
    by_contra hc
    have k1 : PF 16 1 1 ≤ PF b1 b2 b3 := by unfold PF; gcongr <;> omega
    have k2 := ckh1 16 1 1
    have k3 := 𝒞                    51666615 k1
    omega
  rcases 𝓙            (SF b1 b2 b3) (2 * PF b1 b2 b3) with hna | hab
  · interval_cases b1
    exacts [boxv2 hb2 hb3 hna hs, boxv3 hb2 hb3 hna hs, boxv4 hb2 hb3 hna hs, boxv5 hb2 hb3 hna hs, boxv6 hb2 hb3 hna hs, boxv7 hb2 hb3 hna hs, boxv8 hb2 hb3 hna hs, boxv9 hb2 hb3 hna hs, boxv10 hb2 hb3 hna hs, boxv11 hb2 hb3 hna hs, boxv12 hb2 hb3 hna hs, boxv13 hb2 hb3 hna hs, boxv14 hb2 hb3 hna hs, boxv15 hb2 hb3 hna hs]
  · simp only [boxOK, decide_eq_true hab, 𝓗           , 𝔔           ]

private lemma qs_dec {b1 b2 b3 q e : ℕ} (h : qsOK b1 b2 b3 = true) (hq : q.Prime) (hlo : 31 ≤ q) (hodd : q % 2 = 1)
    (he : 0 < e) (hs : PF b1 b2 b3 * q ^ e * RQ q < 10 ^ 21) (hP : 15675 ≤ PF b1 b2 b3) : caseOK b1 b2 b3 q e = true := by
  have k0 : q ≤ q ^ e := 𝒴               he.ne' q
  have hqhi : q ≤ 2291 := by
    by_contra hc
    have k1 : 2292 * RQ 2292 ≤ q * RQ q := 𝒦              (by omega) (RQ_mono (by omega))
    have k3 : 15675 * (q * RQ q) ≤ PF b1 b2 b3 * q ^ e * RQ q := by
      calc 15675 * (q * RQ q) = 15675 * q * RQ q := by ring
        _ ≤ PF b1 b2 b3 * q ^ e * RQ q := 𝒞                    _ (𝒦              hP k0)
    have k4 : 10 ^ 21 ≤ 15675 * (2292 * RQ 2292) := by norm_num [RQ]
    have k5 := 𝒥                   15675 k1
    omega
  have heq : e ≤ 7 := by
    by_contra hc
    have k1 : 31 ^ 8 ≤ q ^ e := (𝒾                   hlo _).trans (𝓂                    (by omega) (by omega))
    have k2 : 15675 * 31 ^ 8 * RQ 31 ≤ PF b1 b2 b3 * q ^ e * RQ q :=
      𝒦              (𝒦              hP k1) (RQ_mono hlo)
    have k4 : 10 ^ 21 ≤ 15675 * 31 ^ 8 * RQ 31 := by norm_num [RQ]
    omega
  have hmem : q ∈ 𝒩           31 1131 2 := 𝔊.mpr               ⟨(q - 31) / 2, by omega, by omega⟩
  have h1 := 𝒹.mp                h q hmem
  have h2 : smallDiv q = false := smallDiv_false hq
  simp only [h2, 𝓔            ] at h1
  exact 𝒹.mp                h1 e (𝒢.mpr                 ⟨by omega, by omega⟩)

private lemma case_dec {b1 b2 b3 q e : ℕ} (h : caseOK b1 b2 b3 q e = true) (hs : PF b1 b2 b3 * q ^ e * RQ q < 10 ^ 21)
    (hc : covB b1 b2 b3 q = false) :
    (6 ≤ Nat.gcd (SF b1 b2 b3 * sigmaPE q e) (2 * (PF b1 b2 b3 * q ^ e)) ∧
      holesOK (Nat.gcd (SF b1 b2 b3 * sigmaPE q e) (2 * (PF b1 b2 b3 * q ^ e))) = true) ∨
    gBB 3 (q + 2) ((10 ^ 21 - 1) / (PF b1 b2 b3 * q ^ e)) (SF b1 b2 b3 * sigmaPE q e) (PF b1 b2 b3 * q ^ e) = true := by
  unfold caseOK at h
  rw [hc, decide_eq_true hs] at h
  simpa only [𝓬            , 𝓔            , 𝒶              , 𝒬               , decide_eq_true_eq] using h

private lemma box_dec {b1 b2 b3 : ℕ} (h : boxOK b1 b2 b3 = true) (hs : PF b1 b2 b3 * 51666615 < 10 ^ 21) :
    2 * PF b1 b2 b3 ≤ SF b1 b2 b3 ∨ (baseOK (PF b1 b2 b3) (SF b1 b2 b3) [(3, 1), (5, b1), (11, b2), (19, b3)] = true ∧ qsOK b1 b2 b3 = true) := by
  unfold boxOK at h
  rw [decide_eq_true hs] at h
  simpa only [𝓬            , 𝓔            , 𝒶              , 𝒬               , decide_eq_true_eq] using h

private lemma mainC {b1 b2 b3 q1 q2 q3 q4 q5 f1 f2 f3 f4 f5 : ℕ} (hb1 : 2 ≤ b1) (hb2 : 1 ≤ b2) (hb3 : 1 ≤ b3)
    (hp1 : q1.Prime) (hp2 : q2.Prime) (hp3 : q3.Prime) (hp4 : q4.Prime) (hp5 : q5.Prime)
    (l1 : 31 ≤ q1) (hc2 : q1 + 2 ≤ q2) (hc3 : q2 + 2 ≤ q3) (hc4 : q3 + 2 ≤ q4) (hc5 : q4 + 2 ≤ q5)
    (hf1 : 0 < f1) (hf2 : 0 < f2) (hf3 : 0 < f3) (hf4 : 0 < f4) (hf5 : 0 < f5)
    (hodd : q1 % 2 = 1) (hcov : covB b1 b2 b3 q1 = false)
    (hlt : PF b1 b2 b3 * q1 ^ f1 * q2 ^ f2 * q3 ^ f3 * q4 ^ f4 * q5 ^ f5 < 10 ^ 21) (hw : (PF b1 b2 b3 * q1 ^ f1 * q2 ^ f2 * q3 ^ f3 * q4 ^ f4 * q5 ^ f5).Weird)
    (hdef : ∀ d ∈ (PF b1 b2 b3 * q1 ^ f1 * q2 ^ f2 * q3 ^ f3 * q4 ^ f4 * q5 ^ f5).properDivisors, d.Deficient) : False := by
  have k1 := 𝒴               hf1.ne' q1
  have z1 := hp1.pos
  have k2 := 𝒴               hf2.ne' q2
  have z2 := hp2.pos
  have l2 : 33 ≤ q2 := by omega
  have k3 := 𝒴               hf3.ne' q3
  have z3 := hp3.pos
  have l3 : 35 ≤ q3 := by omega
  have k4 := 𝒴               hf4.ne' q4
  have z4 := hp4.pos
  have l4 : 37 ≤ q4 := by omega
  have k5 := 𝒴               hf5.ne' q5
  have z5 := hp5.pos
  have l5 : 39 ≤ q5 := by omega
  have hP := P0_le hb1 hb2 hb3
  have hPd := P0_dvd hb1 hb2 hb3
  have hPpos : 0 < PF b1 b2 b3 := by omega
  have s0 : PF b1 b2 b3 * 51666615 < 10 ^ 21 := by
    calc PF b1 b2 b3 * 51666615 = PF b1 b2 b3 * (31 * 33 * 35 * 37 * 39) := by norm_num
      _ ≤ PF b1 b2 b3 * (q1 ^ f1 * q2 ^ f2 * q3 ^ f3 * q4 ^ f4 * q5 ^ f5) := 𝒥                   _ (𝒦              (𝒦              (𝒦              (𝒦              ((show 31 ≤ q1 ^ f1 by omega)) (show 33 ≤ q2 ^ f2 by omega)) (show 35 ≤ q3 ^ f3 by omega)) (show 37 ≤ q4 ^ f4 by omega)) (show 39 ≤ q5 ^ f5 by omega))
      _ = PF b1 b2 b3 * q1 ^ f1 * q2 ^ f2 * q3 ^ f3 * q4 ^ f4 * q5 ^ f5 := by ring
      _ < 10 ^ 21 := hlt
  have s1 : PF b1 b2 b3 * q1 ^ f1 * RQ q1 < 10 ^ 21 := by
    calc PF b1 b2 b3 * q1 ^ f1 * RQ q1 = PF b1 b2 b3 * q1 ^ f1 * ((q1 + 2) * (q1 + 4) * (q1 + 6) * (q1 + 8)) := by rfl
      _ ≤ PF b1 b2 b3 * q1 ^ f1 * (q2 ^ f2 * q3 ^ f3 * q4 ^ f4 * q5 ^ f5) := 𝒥                   _ (𝒦              (𝒦              (𝒦              ((show q1 + 2 ≤ q2 ^ f2 by omega)) (show q1 + 4 ≤ q3 ^ f3 by omega)) (show q1 + 6 ≤ q4 ^ f4 by omega)) (show q1 + 8 ≤ q5 ^ f5 by omega))
      _ = PF b1 b2 b3 * q1 ^ f1 * q2 ^ f2 * q3 ^ f3 * q4 ^ f4 * q5 ^ f5 := by ring
      _ < 10 ^ 21 := hlt
  have sz0 : PF b1 b2 b3 * q1 ^ 5 < 10 ^ 21 := by
    calc PF b1 b2 b3 * q1 ^ 5 = PF b1 b2 b3 * (q1 * q1 * q1 * q1 * q1) := by ring
      _ ≤ PF b1 b2 b3 * (q1 ^ f1 * q2 ^ f2 * q3 ^ f3 * q4 ^ f4 * q5 ^ f5) := 𝒥                   _ (𝒦              (𝒦              (𝒦              (𝒦              ((show q1 ≤ q1 ^ f1 by omega)) (show q1 ≤ q2 ^ f2 by omega)) (show q1 ≤ q3 ^ f3 by omega)) (show q1 ≤ q4 ^ f4 by omega)) (show q1 ≤ q5 ^ f5 by omega))
      _ = PF b1 b2 b3 * q1 ^ f1 * q2 ^ f2 * q3 ^ f3 * q4 ^ f4 * q5 ^ f5 := by ring
      _ < 10 ^ 21 := hlt
  have sz1 : PF b1 b2 b3 * q1 ^ f1 * q2 ^ 4 < 10 ^ 21 := by
    calc PF b1 b2 b3 * q1 ^ f1 * q2 ^ 4 = PF b1 b2 b3 * q1 ^ f1 * (q2 * q2 * q2 * q2) := by ring
      _ ≤ PF b1 b2 b3 * q1 ^ f1 * (q2 ^ f2 * q3 ^ f3 * q4 ^ f4 * q5 ^ f5) := 𝒥                   _ (𝒦              (𝒦              (𝒦              ((show q2 ≤ q2 ^ f2 by omega)) (show q2 ≤ q3 ^ f3 by omega)) (show q2 ≤ q4 ^ f4 by omega)) (show q2 ≤ q5 ^ f5 by omega))
      _ = PF b1 b2 b3 * q1 ^ f1 * q2 ^ f2 * q3 ^ f3 * q4 ^ f4 * q5 ^ f5 := by ring
      _ < 10 ^ 21 := hlt
  have sz2 : PF b1 b2 b3 * q1 ^ f1 * q2 ^ f2 * q3 ^ 3 < 10 ^ 21 := by
    calc PF b1 b2 b3 * q1 ^ f1 * q2 ^ f2 * q3 ^ 3 = PF b1 b2 b3 * q1 ^ f1 * q2 ^ f2 * (q3 * q3 * q3) := by ring
      _ ≤ PF b1 b2 b3 * q1 ^ f1 * q2 ^ f2 * (q3 ^ f3 * q4 ^ f4 * q5 ^ f5) := 𝒥                   _ (𝒦              (𝒦              ((show q3 ≤ q3 ^ f3 by omega)) (show q3 ≤ q4 ^ f4 by omega)) (show q3 ≤ q5 ^ f5 by omega))
      _ = PF b1 b2 b3 * q1 ^ f1 * q2 ^ f2 * q3 ^ f3 * q4 ^ f4 * q5 ^ f5 := by ring
      _ < 10 ^ 21 := hlt
  have sz3 : PF b1 b2 b3 * q1 ^ f1 * q2 ^ f2 * q3 ^ f3 * q4 ^ 2 < 10 ^ 21 := by
    calc PF b1 b2 b3 * q1 ^ f1 * q2 ^ f2 * q3 ^ f3 * q4 ^ 2 = PF b1 b2 b3 * q1 ^ f1 * q2 ^ f2 * q3 ^ f3 * (q4 * q4) := by ring
      _ ≤ PF b1 b2 b3 * q1 ^ f1 * q2 ^ f2 * q3 ^ f3 * (q4 ^ f4 * q5 ^ f5) := 𝒥                   _ (𝒦              ((show q4 ≤ q4 ^ f4 by omega)) (show q4 ≤ q5 ^ f5 by omega))
      _ = PF b1 b2 b3 * q1 ^ f1 * q2 ^ f2 * q3 ^ f3 * q4 ^ f4 * q5 ^ f5 := by ring
      _ < 10 ^ 21 := hlt
  have M1 : 15675 * 31 ≤ PF b1 b2 b3 * q1 ^ f1 := 𝒦              hP (show 31 ≤ q1 ^ f1 by omega)
  have M2 : 15675 * 31 * 33 ≤ PF b1 b2 b3 * q1 ^ f1 * q2 ^ f2 := 𝒦              M1 (show 33 ≤ q2 ^ f2 by omega)
  have M3 : 15675 * 31 * 33 * 35 ≤ PF b1 b2 b3 * q1 ^ f1 * q2 ^ f2 * q3 ^ f3 := 𝒦              M2 (show 35 ≤ q3 ^ f3 by omega)
  have M4 : 15675 * 31 * 33 * 35 * 37 ≤ PF b1 b2 b3 * q1 ^ f1 * q2 ^ f2 * q3 ^ f3 * q4 ^ f4 := 𝒦              M3 (show 37 ≤ q4 ^ f4 by omega)
  have nd1 : ¬ q1 ∣ PF b1 b2 b3 := ndvdPF hp1 (by omega)
  have nd2 : ¬ q2 ∣ PF b1 b2 b3 * q1 ^ f1 := ndvd_mul2 hp2 (ndvdPF hp2 (by omega)) (ndvd_pow hp2 hp1 (by omega))
  have nd3 : ¬ q3 ∣ PF b1 b2 b3 * q1 ^ f1 * q2 ^ f2 := ndvd_mul2 hp3 (ndvd_mul2 hp3 (ndvdPF hp3 (by omega)) (ndvd_pow hp3 hp1 (by omega))) (ndvd_pow hp3 hp2 (by omega))
  have nd4 : ¬ q4 ∣ PF b1 b2 b3 * q1 ^ f1 * q2 ^ f2 * q3 ^ f3 := ndvd_mul2 hp4 (ndvd_mul2 hp4 (ndvd_mul2 hp4 (ndvdPF hp4 (by omega)) (ndvd_pow hp4 hp1 (by omega))) (ndvd_pow hp4 hp2 (by omega))) (ndvd_pow hp4 hp3 (by omega))
  have nd5 : ¬ q5 ∣ PF b1 b2 b3 * q1 ^ f1 * q2 ^ f2 * q3 ^ f3 * q4 ^ f4 := ndvd_mul2 hp5 (ndvd_mul2 hp5 (ndvd_mul2 hp5 (ndvd_mul2 hp5 (ndvdPF hp5 (by omega)) (ndvd_pow hp5 hp1 (by omega))) (ndvd_pow hp5 hp2 (by omega))) (ndvd_pow hp5 hp3 (by omega))) (ndvd_pow hp5 hp4 (by omega))
  have hApos : 0 < PF b1 b2 b3 * q1 ^ f1 * q2 ^ f2 * q3 ^ f3 * q4 ^ f4 := 𝒷           (𝒷           (𝒷           (𝒷           (hPpos) (pow_pos z1 _)) (pow_pos z2 _)) (pow_pos z3 _)) (pow_pos z4 _)
  have hlt2 : PF b1 b2 b3 * q1 ^ f1 * q2 ^ f2 * q3 ^ f3 * q4 ^ f4 * 2 ≤ PF b1 b2 b3 * q1 ^ f1 * q2 ^ f2 * q3 ^ f3 * q4 ^ f4 * q5 ^ f5 := 𝒥                   _ (by omega)
  have hPA : PF b1 b2 b3 ∣ PF b1 b2 b3 * q1 ^ f1 * q2 ^ f2 * q3 ^ f3 * q4 ^ f4 := Dvd.dvd.mul_right (Dvd.dvd.mul_right (Dvd.dvd.mul_right (Dvd.dvd.mul_right (dvd_refl _) _) _) _) _
  rcases box_dec (box_all hb1 hb2 hb3 s0) s0 with hab0 | ⟨hbase, hqs⟩
  · have := 𝓅             hApos hPA
    exact nd_contra hdef (d := PF b1 b2 b3) (Dvd.dvd.mul_right hPA _) (by omega) (by rw [sigPF]; exact hab0)
  obtain ⟨PB, RB⟩ := pp_of_baseOK (sigPF b1 b2 b3) hbase
  have hcase := case_dec (qs_dec hqs hp1 l1 hodd hf1 s1 hP) s1 hcov
  have hσ1 : ∑ d ∈ (PF b1 b2 b3 * q1 ^ f1).divisors, d = SF b1 b2 b3 * sigmaPE q1 f1 := by rw [sig_mul_pow hp1 nd1 f1, sigPF]
  rcases hcase with ⟨hgm, hho⟩ | hbb
  · have g1 : Nat.gcd (SF b1 b2 b3 * sigmaPE q1 f1) (2 * (PF b1 b2 b3 * q1 ^ f1)) ∣ ∑ d ∈ (PF b1 b2 b3 * q1 ^ f1).divisors, d := by
      rw [hσ1]; exact 𝓫                _ _
    have g2 : Nat.gcd (SF b1 b2 b3 * sigmaPE q1 f1) (2 * (PF b1 b2 b3 * q1 ^ f1)) ∣ 2 * (PF b1 b2 b3 * q1 ^ f1) := 𝓧                 _ _
    have G1 := grow (by omega) hPd PB RB hp1 nd1 l1 (size_ok (QB := 2296) sz0 hP (by norm_num) (by norm_num)) f1
    have c1 := carry (e := f2) hp2 nd2 g1 g2
    have G2 := grow (by omega) (Dvd.dvd.mul_right (hPd) _) G1.1 G1.2 hp2 nd2 (by omega)
      (size_ok (QB := 6736) sz1 M1 (by norm_num) (by norm_num)) f2
    have c2 := carry (e := f3) hp3 nd3 c1.1 c1.2
    have G3 := grow (by omega) (Dvd.dvd.mul_right (Dvd.dvd.mul_right (hPd) _) _) G2.1 G2.2 hp3 nd3 (by omega)
      (size_ok (QB := 39656) sz2 M2 (by norm_num) (by norm_num)) f3
    have c3 := carry (e := f4) hp4 nd4 c2.1 c2.2
    have G4 := grow (by omega) (Dvd.dvd.mul_right (Dvd.dvd.mul_right (Dvd.dvd.mul_right (hPd) _) _) _) G3.1 G3.2 hp4 nd4 (by omega)
      (size_ok (QB := 1334826) sz3 M3 (by norm_num) (by norm_num)) f4
    exact hw.2 (finish (by omega) (Dvd.dvd.mul_right (Dvd.dvd.mul_right (Dvd.dvd.mul_right (Dvd.dvd.mul_right (hPd) _) _) _) _) G4.1 G4.2 hp5 nd5 (by omega) hf5 c3.1 c3.2 hgm hho hw.1 hdef)
  · have G1 := grow (by omega) hPd PB RB hp1 nd1 l1 (size_ok (QB := 2296) sz0 hP (by norm_num) (by norm_num)) f1
    have G2 := grow (by omega) (Dvd.dvd.mul_right (hPd) _) G1.1 G1.2 hp2 nd2 (by omega)
      (size_ok (QB := 6736) sz1 M1 (by norm_num) (by norm_num)) f2
    have G3 := grow (by omega) (Dvd.dvd.mul_right (Dvd.dvd.mul_right (hPd) _) _) G2.1 G2.2 hp3 nd3 (by omega)
      (size_ok (QB := 39656) sz2 M2 (by norm_num) (by norm_num)) f3
    have G4 := grow (by omega) (Dvd.dvd.mul_right (Dvd.dvd.mul_right (Dvd.dvd.mul_right (hPd) _) _) _) G3.1 G3.2 hp4 nd4 (by omega)
      (size_ok (QB := 1334826) sz3 M3 (by norm_num) (by norm_num)) f4
    rw [← hσ1] at hbb
    have ht : tailC 3 (q1 + 2) (PF b1 b2 b3 * q1 ^ f1) (PF b1 b2 b3 * q1 ^ f1 * q2 ^ f2 * q3 ^ f3 * q4 ^ f4 * q5 ^ f5) := by
      simp only [tailC]
      exact ⟨q2, f2, hp2, hc2, nd2, hf2, q3, f3, hp3, hc3, nd3, hf3, q4, f4, hp4, hc4, nd4, hf4, q5, f5, rfl, hp5, hc5, nd5, hf5, G4.1, G4.2⟩
    have hNle : PF b1 b2 b3 * q1 ^ f1 * q2 ^ f2 * q3 ^ f3 * q4 ^ f4 * q5 ^ f5 ≤ 10 ^ 21 - 1 := by omega
    exact hw.2 (gBB_sound 3 (q1 + 2) _ _ _ hbb ht (Nat.div_le_div_right hNle)
      (le_trans hP (𝒻                       _ (pow_pos z1 _))) (Dvd.dvd.mul_right hPd _)
      (by omega) (by omega) (by omega) hw.1 hdef)

end Erdos470S199A112

theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H4_R2_H3_R2_H3_R1_H2_R1_H2_R1_H2_R1_H4_R1.H1 := by
  dsimp only [OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H4_R2_H3_R2_H3_R1_H2_R1_H2_R1_H2_R1_H4_R1.H1]
  intro hprem xs ys hm hpw
  obtain ⟨prem0, prem1, prem2, prem3, prem4⟩ := hprem
  obtain ⟨hs, ht, hl⟩ := hm
  rcases xs with _ | ⟨⟨a0, b0⟩, _ | ⟨⟨a1, b1⟩, _ | ⟨⟨a2, b2⟩, _ | ⟨⟨a3, b3⟩, _ | ⟨x4, xs⟩⟩⟩⟩⟩ <;> simp at hs
  obtain ⟨⟨-, rfl, -, hb0⟩, ⟨hpa1, rfl, hb1⟩, ⟨hpa2, rfl, hb2⟩, ⟨hpa3, rfl, hb3⟩⟩ := hs
  subst hb0
  rcases ys with _ | ⟨⟨q1, f1⟩, ys⟩
  · simp at hl
  have ht' := ht
  simp only [𝓑              ] at ht'
  obtain ⟨hc1, h2q1, hp1, hodd1, hf1, hrest⟩ := ht'
  by_cases hcv : Erdos470S199A112.covB b1 b2 b3 q1 = true
  · simp only [Erdos470S199A112.covB, 𝒶              , beq_iff_eq, decide_eq_true_eq] at hcv
    rcases hcv with hx0 | hx0 | hx0 | hx0 | hx0
    · subst hx0
      exact prem0 [(3, 1), (5, b1), (11, b2), (19, b3), (41, f1)] ys ⟨List.Forall₂.cons ⟨by norm_num, rfl, by norm_num, fun _ => rfl⟩ (List.Forall₂.cons ⟨hpa1, rfl, by omega, fun h => absurd h (by decide)⟩ (List.Forall₂.cons ⟨hpa2, rfl, by omega, fun h => absurd h (by decide)⟩ (List.Forall₂.cons ⟨hpa3, rfl, by omega, fun h => absurd h (by decide)⟩ (List.Forall₂.cons ⟨hp1, rfl, show 1 ≤ f1 by omega, fun h => absurd h (by decide)⟩ (List.Forall₂.nil))))), hrest, by simpa using hl⟩ hpw
    · subst hx0
      exact prem1 [(3, 1), (5, b1), (11, b2), (19, b3), (47, f1)] ys ⟨List.Forall₂.cons ⟨by norm_num, rfl, by norm_num, fun _ => rfl⟩ (List.Forall₂.cons ⟨hpa1, rfl, by omega, fun h => absurd h (by decide)⟩ (List.Forall₂.cons ⟨hpa2, rfl, by omega, fun h => absurd h (by decide)⟩ (List.Forall₂.cons ⟨hpa3, rfl, by omega, fun h => absurd h (by decide)⟩ (List.Forall₂.cons ⟨hp1, rfl, show 1 ≤ f1 by omega, fun h => absurd h (by decide)⟩ (List.Forall₂.nil))))), hrest, by simpa using hl⟩ hpw
    · subst hx0
      exact prem2 [(3, 1), (5, b1), (11, b2), (19, b3), (53, f1)] ys ⟨List.Forall₂.cons ⟨by norm_num, rfl, by norm_num, fun _ => rfl⟩ (List.Forall₂.cons ⟨hpa1, rfl, by omega, fun h => absurd h (by decide)⟩ (List.Forall₂.cons ⟨hpa2, rfl, by omega, fun h => absurd h (by decide)⟩ (List.Forall₂.cons ⟨hpa3, rfl, by omega, fun h => absurd h (by decide)⟩ (List.Forall₂.cons ⟨hp1, rfl, show 1 ≤ f1 by omega, fun h => absurd h (by decide)⟩ (List.Forall₂.nil))))), hrest, by simpa using hl⟩ hpw
    · subst hx0
      exact prem3 [(3, 1), (5, b1), (11, b2), (19, b3), (59, f1)] ys ⟨List.Forall₂.cons ⟨by norm_num, rfl, by norm_num, fun _ => rfl⟩ (List.Forall₂.cons ⟨hpa1, rfl, by omega, fun h => absurd h (by decide)⟩ (List.Forall₂.cons ⟨hpa2, rfl, by omega, fun h => absurd h (by decide)⟩ (List.Forall₂.cons ⟨hpa3, rfl, by omega, fun h => absurd h (by decide)⟩ (List.Forall₂.cons ⟨hp1, rfl, show 1 ≤ f1 by omega, fun h => absurd h (by decide)⟩ (List.Forall₂.nil))))), hrest, by simpa using hl⟩ hpw
    · exact prem4 [(3, 1), (5, b1), (11, b2), (19, b3)] ((q1, f1) :: ys) ⟨List.Forall₂.cons ⟨by norm_num, rfl, by norm_num, fun _ => rfl⟩ (List.Forall₂.cons ⟨hpa1, rfl, by omega, fun h => absurd h (by decide)⟩ (List.Forall₂.cons ⟨hpa2, rfl, by omega, fun h => absurd h (by decide)⟩ (List.Forall₂.cons ⟨hpa3, rfl, by omega, fun h => absurd h (by decide)⟩ (List.Forall₂.nil)))),
        by simp only [𝓑              ]; exact ⟨by omega, h2q1, hp1, hodd1, hf1, hrest⟩, hl⟩ hpw
  · have hcv' : Erdos470S199A112.covB b1 b2 b3 q1 = false := by simpa using hcv
    rcases ys with _ | ⟨⟨q2, f2⟩, _ | ⟨⟨q3, f3⟩, _ | ⟨⟨q4, f4⟩, _ | ⟨⟨q5, f5⟩, _ | ⟨y6, ys⟩⟩⟩⟩⟩ <;> simp at hl
    simp only [𝓑              , 𝔐             ] at hrest
    obtain ⟨hc2, -, hp2, -, hf2, hc3, -, hp3, -, hf3, hc4, -, hp4, -, hf4, hc5, -, hp5, -, hf5, -⟩ := hrest
    suffices H : ∀ N : ℕ, N = Erdos470S199A112.PF b1 b2 b3 * q1 ^ f1 * q2 ^ f2 * q3 ^ f3 * q4 ^ f4 * q5 ^ f5 → N < 10 ^ 21 → N.Weird →
        (∀ d ∈ N.properDivisors, d.Deficient) → False by
      exact H _ (by simp only [Erdos470S199A112.PF, 𝔑               , 𝔇              , 𝔏            , 𝔎           ,
        𝔄             , 𝔃            ]; ring)
    rintro N rfl hlt hw hdef
    exact Erdos470S199A112.mainC hb1 hb2 hb3 hp1 hp2 hp3 hp4 hp5 hc1 hc2 hc3 hc4 hc5 hf1 hf2 hf3 hf4 hf5 (Nat.odd_iff.1 hodd1) hcv' hlt hw hdef
