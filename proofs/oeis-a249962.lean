import OMAStatements.S_oeis_a249962
import Mathlib

namespace OMA.Ties249962
open OMA.S_oeis_a249962 Finset PowerSeries

private def lower {W : ℕ} (y : Fin W → ℕ) (v : ℕ) := univ.filter (fun i => y i < v)
private def upto {W : ℕ} (y : Fin W → ℕ) (v : ℕ) := univ.filter (fun i => y i ≤ v)
private def cross {W : ℕ} (y : Fin W → ℕ) (k v : ℕ) := (lower y v).card < k ∧ k < (upto y v).card

/-- A tie at the cut means fewer than k entries are strictly below v and more than k are at most v. -/
private theorem tie_iff {W k v : ℕ} (y : Fin W → ℕ) :
    (∃ S : Finset (Fin W), S.card = k ∧ (∀ i ∈ S, y i ≤ v) ∧ (∃ i ∈ S, y i = v) ∧
      (∀ i ∉ S, v ≤ y i) ∧ (∃ i ∉ S, y i = v)) ↔ cross y k v := by
  unfold cross lower upto
  constructor
  · rintro ⟨S, rfl, h1, ⟨i, hi, ei⟩, h2, ⟨j, hj, ej⟩⟩
    refine ⟨card_lt_card ((ssubset_iff_of_subset fun a ha => ?_).2 ⟨i, hi, by simp [ei]⟩),
      card_lt_card ((ssubset_iff_of_subset fun a ha => ?_).2 ⟨j, by simp [ej], hj⟩)⟩
    · by_contra h
      have := h2 a h
      simp at ha
      omega
    · simpa using h1 a ha
  · rintro ⟨hl, hu⟩
    obtain ⟨S, hls, hsu, rfl⟩ := exists_subsuperset_card_eq (by intro a h; simp at h ⊢; omega) hl.le hu.le
    have h1 (a) (h : y a < v) : a ∈ S := hls (by simpa using h)
    have h2 (a) (h : a ∈ S) : y a ≤ v := by simpa using hsu h
    obtain ⟨i, hi, hi'⟩ := exists_mem_notMem_of_card_lt_card hl
    obtain ⟨j, hj, hj'⟩ := exists_mem_notMem_of_card_lt_card hu
    simp at hi' hj
    refine ⟨S, rfl, h2, ⟨i, hi, ?_⟩, fun a ha => le_of_not_gt fun h => ha (h1 a h), ⟨j, hj', ?_⟩⟩
    · have := h2 i hi
      omega
    · by_contra h
      exact hj' (h1 j (by omega))

private def win {W : ℕ} (f : ℕ → ℕ) (i : ℕ) (t : Fin W) := f (i+t.val)
private theorem lower_sum {W : ℕ} (y : Fin W → ℕ) (v : ℕ) :
    (lower y v).card = ∑ t : Fin W, if y t < v then 1 else 0 := by simp [lower]
private theorem upto_sum {W : ℕ} (y : Fin W → ℕ) (v : ℕ) :
    (upto y v).card = ∑ t : Fin W, if y t ≤ v then 1 else 0 := by simp [upto]

/-- Sliding the window loses at most one of the entries counted at the lower threshold. -/
private theorem compareAdjacent (f : ℕ → ℕ) (i d v w : ℕ) (h : v < w) :
    (upto (win (W:=d+1) f i) v).card ≤ (lower (win (W:=d+1) f (i+1)) w).card + 1 ∧
    (upto (win (W:=d+1) f (i+1)) v).card ≤ (lower (win (W:=d+1) f i) w).card + 1 := by
  have shared : (∑ j : Fin d, if f (i+1+j.val) ≤ v then 1 else 0) ≤
      ∑ j : Fin d, if f (i+1+j.val) < w then 1 else 0 :=
    sum_le_sum fun j _ => by split <;> split <;> omega
  simp only [upto_sum,lower_sum]
  constructor
  · rw [Fin.sum_univ_succ,Fin.sum_univ_castSucc]
    simp only [win,Fin.val_succ,Fin.val_castSucc,Fin.val_zero,Nat.add_zero,
      Nat.succ_add,Nat.add_succ] at shared ⊢
    exact (Nat.add_le_add (b := 1) (ite_le_one le_rfl zero_le_one) shared).trans (by omega)
  · rw [Fin.sum_univ_castSucc,Fin.sum_univ_succ]
    simp only [win,Fin.val_succ,Fin.val_castSucc,Fin.val_zero,Nat.add_zero,
      Nat.succ_add,Nat.add_succ] at shared ⊢
    exact (Nat.add_le_add (d := 1) shared (ite_le_one le_rfl zero_le_one)).trans
      (Nat.succ_le_succ (Nat.le_add_left _ _))

private theorem adjacent {f : ℕ → ℕ} {i d k v w : ℕ}
    (hv : cross (win (W:=d+1) f i) k v) (hw : cross (win (W:=d+1) f (i+1)) k w) :
    v=w := by
  unfold cross at hv hw
  rcases lt_trichotomy v w with h | h | h
  · have := (compareAdjacent f i d v w h).1; omega
  · exact h
  · have := (compareAdjacent f i d w v h).2; omega

private theorem uniqueCut {W : ℕ} {y : Fin W → ℕ} {k v w : ℕ}
    (hv : cross y k v) (hw : cross y k w) : v=w := by
  have cmp (a b : ℕ) (h : a < b) : (upto y a).card ≤ (lower y b).card :=
    card_le_card fun i hi => by simp [upto, lower] at hi ⊢; omega
  unfold cross at hv hw
  rcases lt_trichotomy v w with h | h | h
  · have := cmp _ _ h; omega
  · exact h
  · have := cmp _ _ h; omega


private abbrev Word (n : ℕ) := Fin 7 → Fin (n+1)
private abbrev Tag := Fin 3
private def tag (v x : ℕ) : Tag := if x < v then 0 else if x = v then 1 else 2
private def colors {n : ℕ} (v : Fin (n+1)) (x : Word n) : Fin 7 → Tag :=
  fun i => tag v.val (x i).val

private def bounds (c : Fin 7 → Tag) (i : Fin 2) : Prop :=
  let y (t : Fin 6) := c ⟨i.val+t.val,by omega⟩
  (∑ t, if y t = 0 then 1 else 0 : ℕ) < 2 ∧ 2 < (∑ t, if y t ≠ 2 then 1 else 0 : ℕ)

private def allowed (c : Fin 7 → Tag) := ∃ i, bounds c i
private instance (c : Fin 7 → Tag) : Decidable (allowed c) := by unfold allowed bounds; infer_instance

private theorem colored {n : ℕ} (v : Fin (n+1)) (x : Word n) (i : Fin 2) :
    bounds (colors v x) i ↔ cross (win (W:=6) (get x) i.val) 2 v.val := by
  have hzero (a : ℕ) : tag v.val a = 0 ↔ a < v.val := by
    unfold tag; split <;> (try split) <;> simp_all
  have htwo (a : ℕ) : tag v.val a ≠ 2 ↔ a ≤ v.val := by
    unfold tag; split <;> simp_all <;> omega
  have bound (t : Fin 6) : i.val+t.val < 7 := by omega
  simp only [bounds,colors,cross,lower_sum,upto_sum,win,hzero,htwo,OMA.S_oeis_a249962.get,
    dif_pos (bound _)]


private theorem characterize {n : ℕ} (x : Word n) :
    good x = false ↔ ∃ v : Fin (n+1), allowed (colors v x) := by
  simp only [good,decide_eq_false_iff_not,mem_powersetCard,subset_univ,true_and]
  push Not
  constructor
  · rintro ⟨i,hi,S,hS,v,hv,h⟩
    refine ⟨⟨v,hv⟩,⟨i,hi⟩,(colored _ _ _).mpr ?_⟩
    exact (tie_iff _).mp ⟨S,hS,h⟩
  · rintro ⟨v,i,h⟩
    obtain ⟨S,hS,g⟩ := (tie_iff _).mpr ((colored _ _ _).mp h)
    exact ⟨i.val,i.isLt,S,hS,v.val,v.isLt,g⟩

private theorem uniqueValue {n : ℕ} {x : Word n} {v w : Fin (n+1)}
    (h : allowed (colors v x)) (g : allowed (colors w x)) : v = w := by
  obtain ⟨i,hi⟩ := h
  obtain ⟨j,hj⟩ := g
  have h1 := (colored _ _ _).mp hi
  have h2 := (colored _ _ _).mp hj
  apply Fin.ext
  fin_cases i <;> fin_cases j
  · exact uniqueCut h1 h2
  · exact adjacent h1 h2
  · exact (adjacent h2 h1).symm
  · exact uniqueCut h1 h2


private def weight (l h : ℕ) (c : Tag) := if c = 0 then l else if c = 1 then 1 else h
private theorem weightCard {n : ℕ} (v : Fin (n+1)) (c : Tag) :
    Fintype.card {x : Fin (n+1) // tag v.val x.val = c} = weight v.val (n-v.val) c := by
  have key (c : Tag) (s : Finset (Fin (n+1))) (h : ∀ x : Fin (n+1), tag v.val x.val = c ↔ x ∈ s) :
      #(univ.filter fun x : Fin (n+1) => tag v.val x.val = c) = #s := by
    congr 1
    ext
    simp [h]
  rw [Fintype.card_subtype]
  fin_cases c
  · exact (key 0 (Iio v) fun x => by
      simp only [mem_Iio, Fin.lt_def]; unfold tag; split_ifs <;> simp_all).trans (Fin.card_Iio _)
  · exact (key 1 {v} fun x => by
      simp only [mem_singleton, ← Fin.val_inj]; unfold tag; split_ifs <;> simp_all <;> omega).trans
      (card_singleton _)
  · exact (key 2 (Ioi v) fun x => by
      simp only [mem_Ioi, Fin.lt_def]; unfold tag; split_ifs <;> simp_all <;> omega).trans
      (Fin.card_Ioi _)

private abbrev Paint (n : ℕ) (v : Fin (n+1)) (c : Fin 7 → Tag) :=
  (i : Fin 7) → {x : Fin (n+1) // tag v.val x.val = c i}

private abbrev Shape := {c : Fin 7 → Tag // allowed c}

private def forget {n : ℕ} (z : Σ v : Fin (n+1), Σ c : Shape, Paint n v c.val) :
    {x : Word n // good x = false} :=
  let x := fun i => (z.2.2 i).val
  have hc : colors z.1 x = z.2.1.val := funext (fun i => (z.2.2 i).property)
  ⟨x,(characterize x).mpr ⟨z.1,hc ▸ z.2.1.property⟩⟩

private theorem forget_bij (n : ℕ) : Function.Bijective (@forget n) := by
  constructor
  · rintro ⟨v,⟨c,hc⟩,x⟩ ⟨w,⟨d,hd⟩,y⟩ hh
    have eqxy : (fun i => (x i).val) = (fun i => (y i).val) := congrArg Subtype.val hh
    have colx : colors v (fun i => (x i).val) = c := funext fun i => (x i).property
    have coly : colors w (fun i => (y i).val) = d := funext fun i => (y i).property
    have h1 : allowed (colors v (fun i => (x i).val)) := by rw [colx]; exact hc
    have h2 : allowed (colors w (fun i => (x i).val)) := by rw [eqxy,coly]; exact hd
    have hv : v=w := uniqueValue h1 h2
    subst w
    have hcd : c=d := colx.symm.trans ((congrArg (colors v) eqxy).trans coly)
    subst d
    have : x=y := funext (fun i => Subtype.ext (congrFun eqxy i))
    subst y
    rfl
  · rintro ⟨x,hx⟩
    obtain ⟨v,hv⟩ := (characterize _).mp hx
    exact ⟨⟨v,⟨colors v x,hv⟩,fun i => ⟨x i,rfl⟩⟩,rfl⟩

private def total (l h : ℕ) : ℕ := ∑ c : Shape, ∏ i, weight l h (c.val i)

private theorem badCount (n : ℕ) : ((univ.filter (fun x : Word n => good x = false)).card : ℚ) =
    ∑ j ∈ range (n+1), (total j (n-j) : ℚ) := by
  classical
  have e := Fintype.card_congr (Equiv.ofBijective (fun z => @forget n z) (forget_bij n))
  rw [Fintype.card_subtype] at e
  rw [← e,Fintype.card_sigma,Nat.cast_sum,← Fin.sum_univ_eq_sum_range]
  apply Fintype.sum_congr
  intro v
  simp only [Fintype.card_sigma,Fintype.card_pi,weightCard,total]

private theorem arrayCount (n : ℕ) : (a n : ℚ) = (n+1:ℚ)^7 -
    ∑ j ∈ range (n+1), (total j (n-j) : ℚ) := by
  classical
  have h := card_filter_add_card_filter_not (s := (univ : Finset (Word n))) (fun x => good x = true)
  simp only [Bool.not_eq_true,card_univ,Fintype.card_fun,Fintype.card_fin] at h
  have eqr := congrArg (fun b : ℕ => (b:ℚ)) h
  push_cast at eqr
  rw [← badCount]
  unfold a
  push_cast
  linarith


private def patterns : (m : ℕ) → List (Fin m → Tag)
  | 0 => [Fin.elim0]
  | m+1 => (patterns m).map (Fin.cons 0) ++ (patterns m).map (Fin.cons 1) ++
      (patterns m).map (Fin.cons 2)

private theorem sumPatterns (m : ℕ) (f : (Fin m → Tag) → ℕ) :
    ∑ c, f c = ((patterns m).map f).sum := by
  induction m with
  | zero => simp [patterns,Unique.eq_default (Fin.elim0 : Fin 0 → Tag)]
  | succ m ih =>
    rw [← (Fin.consEquiv (fun _ : Fin (m+1) => Tag)).sum_comp f,Fintype.sum_prod_type]
    simp only [Fin.sum_univ_succ,Finset.univ_eq_empty,Finset.sum_empty,add_zero,
      patterns,List.map_append,List.sum_append,List.map_map]
    rw [← ih,← ih,← ih,add_assoc]
    rfl

private def cnt (c : Fin 7 → Tag) (x : Tag) : ℕ := ∑ i, if c i = x then 1 else 0
private def exps (c : Fin 7 → Tag) : ℕ × ℕ := (cnt c 0,cnt c 2)
private def eval (l h : ℕ) (p : ℕ × ℕ) := l^p.1*h^p.2

private theorem product (c : Fin 7 → Tag) (l h : ℕ) :
    ∏ i, weight l h (c i) = eval l h (exps c) := by
  have w (a : Tag) : weight l h a = l^(if a=0 then 1 else 0 : ℕ)*h^(if a=2 then 1 else 0 : ℕ) := by
    fin_cases a <;> simp [weight]
  simp only [w,prod_mul_distrib,prod_pow_eq_pow_sum,eval,exps,cnt]

private def keys := ((patterns 7).filter (fun c => decide (allowed c))).map exps
private abbrev Hist := List ((ℕ × ℕ) × ℕ)
private def bump (key : ℕ × ℕ) : Hist → Hist
  | [] => [(key,1)]
  | (p,k)::xs => if key=p then (p,k+1)::xs else (p,k)::bump key xs

/-- Each exponent pair records how many positions take a lower or a higher value. -/
private def tally (xs : List (ℕ × ℕ)) : Hist := xs.foldr bump []
private def weighted (l h : ℕ) (xs : Hist) := (xs.map (fun p => p.2*eval l h p.1)).sum

private theorem bumpWeight (key : ℕ × ℕ) (l h : ℕ) (xs : Hist) :
    weighted l h (bump key xs) = eval l h key + weighted l h xs := by
  induction xs with
  | nil => simp [weighted,bump]
  | cons p xs ih =>
    rcases p with ⟨p,k⟩
    by_cases he : key=p
    · subst key
      simp [bump,weighted,Nat.add_mul]
      omega
    · simp [bump,he,weighted] at ih ⊢
      omega

private theorem tallyWeight (l h : ℕ) (xs : List (ℕ × ℕ)) :
    weighted l h (tally xs) = (xs.map (eval l h)).sum := by
  induction xs with
  | nil => rfl
  | cons p xs ih =>
    change weighted l h (bump p (tally xs)) = _
    rw [bumpWeight,ih,List.map_cons,List.sum_cons]

private theorem listFilter (f : (Fin 7 → Tag) → ℕ) (xs : List (Fin 7 → Tag)) :
    (xs.map (fun c => if allowed c then f c else 0)).sum =
      ((xs.filter (fun c => decide (allowed c))).map f).sum := by
  induction xs with
  | nil => rfl
  | cons x xs ih => by_cases h : allowed x <;> simp [h,ih]

private theorem byKeys (l h : ℕ) : total l h = weighted l h (tally keys) := by
  rw [tallyWeight]
  unfold total
  rw [← Finset.sum_subtype (univ.filter allowed) (by simp) (fun c : Fin 7 → Tag => ∏ i, weight l h (c i))]
  simp only [Finset.sum_filter,product,sumPatterns,listFilter]
  simp only [keys,List.map_map,Function.comp_def]

private def table : List ((ℕ × ℕ) × ℕ) :=
  [((0,4),30),
   ((1,4),90),
   ((0,3),35),
   ((1,3),140),
   ((2,3),110),
   ((0,2),21),
   ((1,2),105),
   ((2,2),110),
   ((0,1),7),
   ((1,1),42),
   ((2,1),55),
   ((0,0),1),
   ((1,0),7),
   ((2,0),11)]

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1800000 in
private theorem checkedTable : tally keys = table := by decide +kernel
private def expression (l h : ℕ) : ℕ :=
  90*h^4*l + 30*h^4 + 110*h^3*l^2 + 140*h^3*l + 35*h^3 + 110*h^2*l^2 + 105*h^2*l + 21*h^2 + 55*h*l^2 + 42*h*l + 7*h + 11*l^2 + 7*l + 1

private theorem totalValue (l h : ℕ) : total l h = expression l h := by
  rw [byKeys,checkedTable]
  simp [weighted,table,eval,expression]
  ring

private def H (n t : ℚ) : ℚ :=
  (t*(n*(n*(n*(-180*n - 200) - 8) - 4) + t*(n*(n*(n*(540*n + 1620) + 1410) + 540) + t*(n*(n*(-1000*n - 1780) - 800) + t*(n*(630*n + 420) + t*(-72*n - 40*t + 120) - 55) - 130) + 125) - 8))/12

private def P (n : ℚ) : ℚ :=
  (n*(n*(n*(n*(n*(n*(12*n + 26) + 52) + 65) + 18) - 1) + 8))/12

private theorem partialSum (n b : ℕ) (hb : b ≤ n+1) :
    ∑ j ∈ range b, (total j (n-j) : ℚ) = H n b := by
  induction b with
  | zero => simp only [range_zero,sum_empty,Nat.cast_zero,H,zero_mul,zero_div]
  | succ b ih =>
    rw [sum_range_succ,ih (by omega),totalValue]
    unfold expression H
    push_cast [Nat.cast_sub (show b ≤ n by omega)]
    ring

private theorem value (n : ℕ) : (a n : ℚ) = P n := by
  rw [arrayCount,partialSum n (n+1) le_rfl]
  unfold H P
  push_cast
  ring

private theorem recurrence (n : ℕ) (hn : 9 ≤ n) :
    (a n : ℚ) = 8 * a (n - 1) - 28 * a (n - 2) + 56 * a (n - 3) - 70 * a (n - 4) + 56 * a (n - 5) - 28 * a (n - 6) + 8 * a (n - 7) - a (n - 8) := by
  obtain ⟨m,rfl⟩ : ∃ m, n=m+9 := ⟨n-9,by omega⟩
  simp only [show m+9-1 = m+8 by omega,show m+9-2 = m+7 by omega,show m+9-3 = m+6 by omega,show m+9-4 = m+5 by omega,show m+9-5 = m+4 by omega,show m+9-6 = m+3 by omega,show m+9-7 = m+2 by omega,show m+9-8 = m+1 by omega,value,P]
  push_cast
  ring

private theorem generating :
    PowerSeries.mk (fun n => if n < 1 then 0 else (a n : ℚ)) * ((1 - X) ^ 8 : PowerSeries ℚ) = 5 * X * (1 + X) * (3 + 74 * X + 262 * X ^ 2 + 154 * X ^ 3 + 11 * X ^ 4) := by
  let S := mk (fun n => if n < 1 then 0 else (a n : ℚ))
  change S * _ = _
  have lhs : S*(1-X)^8 = S - (8:ℕ) • (S*X^1) + (28:ℕ) • (S*X^2) - (56:ℕ) • (S*X^3) + (70:ℕ) • (S*X^4) - (56:ℕ) • (S*X^5) + (28:ℕ) • (S*X^6) - (8:ℕ) • (S*X^7) + (S*X^8) := by simp only [nsmul_eq_mul]; ring
  have rhs : (5 * X * (1 + X) * (3 + 74 * X + 262 * X ^ 2 + 154 * X ^ 3 + 11 * X ^ 4) : PowerSeries ℚ) = (15:ℕ) • X^1 + (385:ℕ) • X^2 + (1680:ℕ) • X^3 + (2080:ℕ) • X^4 + (825:ℕ) • X^5 + (55:ℕ) • X^6 := by simp only [nsmul_eq_mul]; ring
  rw [lhs,rhs]
  ext n
  simp only [map_add,map_sub,map_nsmul,coeff_mul_X_pow',coeff_X_pow,S,coeff_mk]
  by_cases h : 9 ≤ n
  · have recn := recurrence n h
    simp only [nsmul_eq_mul,if_pos (show 1 ≤ n by omega),
      if_pos (show 2 ≤ n by omega),
      if_pos (show 3 ≤ n by omega),
      if_pos (show 4 ≤ n by omega),
      if_pos (show 5 ≤ n by omega),
      if_pos (show 6 ≤ n by omega),
      if_pos (show 7 ≤ n by omega),
      if_pos (show 8 ≤ n by omega),
      if_neg (show ¬ n < 1 by omega),
      if_neg (show ¬ n-1 < 1 by omega),
      if_neg (show ¬ n-2 < 1 by omega),
      if_neg (show ¬ n-3 < 1 by omega),
      if_neg (show ¬ n-4 < 1 by omega),
      if_neg (show ¬ n-5 < 1 by omega),
      if_neg (show ¬ n-6 < 1 by omega),
      if_neg (show ¬ n-7 < 1 by omega),
      if_neg (show ¬ n-8 < 1 by omega),
      if_neg (show n ≠ 1 by omega),
      if_neg (show n ≠ 2 by omega),
      if_neg (show n ≠ 3 by omega),
      if_neg (show n ≠ 4 by omega),
      if_neg (show n ≠ 5 by omega),
      if_neg (show n ≠ 6 by omega)]
    norm_num
    linarith
  · interval_cases n <;> norm_num [value,P]

theorem result : type_of% @OMA.S_oeis_a249962.main := ⟨generating,recurrence⟩

end OMA.Ties249962

theorem OMA.solution : type_of% @OMA.S_oeis_a249962.main := OMA.Ties249962.result
