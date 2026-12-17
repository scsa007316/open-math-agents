import OMAStatements.S_oeis_a250375
import Mathlib

namespace OMA.Ties250375
open OMA.S_oeis_a250375 Finset PowerSeries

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


private abbrev Word (n : ℕ) := Fin 8 → Fin (n+1)
private abbrev Tag := Fin 3
private def tag (v x : ℕ) : Tag := if x < v then 0 else if x = v then 1 else 2
private def colors {n : ℕ} (v : Fin (n+1)) (x : Word n) : Fin 8 → Tag :=
  fun i => tag v.val (x i).val

private def bounds (c : Fin 8 → Tag) (i : Fin 2) : Prop :=
  let y (t : Fin 7) := c ⟨i.val+t.val,by omega⟩
  (∑ t, if y t = 0 then 1 else 0 : ℕ) < 3 ∧ 3 < (∑ t, if y t ≠ 2 then 1 else 0 : ℕ)

private def allowed (c : Fin 8 → Tag) := ∀ i, bounds c i
private instance (c : Fin 8 → Tag) : Decidable (allowed c) := by unfold allowed bounds; infer_instance

private theorem colored {n : ℕ} (v : Fin (n+1)) (x : Word n) (i : Fin 2) :
    bounds (colors v x) i ↔ cross (win (W:=7) (get x) i.val) 3 v.val := by
  have hzero (a : ℕ) : tag v.val a = 0 ↔ a < v.val := by
    unfold tag; split <;> (try split) <;> simp_all
  have htwo (a : ℕ) : tag v.val a ≠ 2 ↔ a ≤ v.val := by
    unfold tag; split <;> simp_all <;> omega
  have bound (t : Fin 7) : i.val+t.val < 8 := by omega
  simp only [bounds,colors,cross,lower_sum,upto_sum,win,hzero,htwo,OMA.S_oeis_a250375.get,
    dif_pos (bound _)]

private theorem witnesses {n : ℕ} (x : Word n) :
    good x = true ↔ ∀ i : Fin 2, ∃ v : Fin (n+1), cross (win (W:=7) (get x) i.val) 3 v.val := by
  simp only [good,decide_eq_true_eq,mem_powersetCard,subset_univ,true_and]
  constructor
  · intro h i
    obtain ⟨s,hs,v,hv,g⟩ := h i.val i.isLt
    exact ⟨⟨v,hv⟩,(tie_iff _).mp ⟨s,hs,g⟩⟩
  · intro h i hi
    obtain ⟨v,hv⟩ := h ⟨i,hi⟩
    obtain ⟨s,hs,g⟩ := (tie_iff _).mpr hv
    exact ⟨s,hs,v.val,v.isLt,g⟩

private theorem characterize {n : ℕ} (x : Word n) :
    good x = true ↔ ∃ v : Fin (n+1), allowed (colors v x) := by
  rw [witnesses]
  constructor
  · intro h
    obtain ⟨v,hv⟩ := h 0
    have same : ∀ i : Fin 2, ∀ w : Fin (n+1), cross (win (W:=7) (get x) i.val) 3 w.val → v = w := by
      intro i
      induction i using Fin.induction with
      | zero => intro w hw; exact Fin.ext (uniqueCut hv hw)
      | succ j ih =>
        intro w hw
        obtain ⟨u,hu⟩ := h j.castSucc
        exact (ih u hu).trans (Fin.ext (adjacent hu hw))
    refine ⟨v,fun i => (colored _ _ _).mpr ?_⟩
    obtain ⟨w,hw⟩ := h i
    exact same i w hw ▸ hw
  · rintro ⟨v,h⟩ i
    exact ⟨v,(colored _ _ _).mp (h i)⟩

private theorem uniqueValue {n : ℕ} {x : Word n} {v w : Fin (n+1)}
    (h : allowed (colors v x)) (g : allowed (colors w x)) : v = w :=
  Fin.ext (uniqueCut ((colored _ _ 0).mp (h 0)) ((colored _ _ 0).mp (g 0)))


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

private abbrev Paint (n : ℕ) (v : Fin (n+1)) (c : Fin 8 → Tag) :=
  (i : Fin 8) → {x : Fin (n+1) // tag v.val x.val = c i}

private abbrev Shape := {c : Fin 8 → Tag // allowed c}

private def forget {n : ℕ} (z : Σ v : Fin (n+1), Σ c : Shape, Paint n v c.val) :
    {x : Word n // good x = true} :=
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

private theorem arrayCount (n : ℕ) : (a n : ℚ) =
    ∑ j ∈ range (n+1), (total j (n-j) : ℚ) := by
  classical
  have e := Fintype.card_congr (Equiv.ofBijective (fun z => @forget n z) (forget_bij n))
  rw [Fintype.card_subtype] at e
  unfold a
  push_cast
  rw [← e,Fintype.card_sigma,Nat.cast_sum,← Fin.sum_univ_eq_sum_range]
  apply Fintype.sum_congr
  intro v
  simp only [Fintype.card_sigma,Fintype.card_pi,weightCard,total]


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

private def cnt (c : Fin 8 → Tag) (x : Tag) : ℕ := ∑ i, if c i = x then 1 else 0
private def exps (c : Fin 8 → Tag) : ℕ × ℕ := (cnt c 0,cnt c 2)
private def eval (l h : ℕ) (p : ℕ × ℕ) := l^p.1*h^p.2

private theorem product (c : Fin 8 → Tag) (l h : ℕ) :
    ∏ i, weight l h (c i) = eval l h (exps c) := by
  have w (a : Tag) : weight l h a = l^(if a=0 then 1 else 0 : ℕ)*h^(if a=2 then 1 else 0 : ℕ) := by
    fin_cases a <;> simp [weight]
  simp only [w,prod_mul_distrib,prod_pow_eq_pow_sum,eval,exps,cnt]

private def keys := ((patterns 8).filter (fun c => decide (allowed c))).map exps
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

private theorem listFilter (f : (Fin 8 → Tag) → ℕ) (xs : List (Fin 8 → Tag)) :
    (xs.map (fun c => if allowed c then f c else 0)).sum =
      ((xs.filter (fun c => decide (allowed c))).map f).sum := by
  induction xs with
  | nil => rfl
  | cons x xs ih => by_cases h : allowed x <;> simp [h,ih]

private theorem byKeys (l h : ℕ) : total l h = weighted l h (tally keys) := by
  rw [tallyWeight]
  unfold total
  rw [← Finset.sum_subtype (univ.filter allowed) (by simp) (fun c : Fin 8 → Tag => ∏ i, weight l h (c i))]
  simp only [Finset.sum_filter,product,sumPatterns,listFilter]
  simp only [keys,List.map_map,Function.comp_def]

private def table : List ((ℕ × ℕ) × ℕ) :=
  [((0,4),15),
   ((0,3),56),
   ((1,3),280),
   ((1,4),60),
   ((2,3),560),
   ((2,4),90),
   ((0,2),28),
   ((1,2),168),
   ((2,2),420),
   ((0,1),8),
   ((1,1),56),
   ((2,1),168),
   ((0,0),1),
   ((1,0),8),
   ((2,0),28),
   ((3,3),60),
   ((3,2),60),
   ((3,1),30),
   ((3,0),6)]

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1800000 in
private theorem checkedTable : tally keys = table := by decide +kernel
private def expression (l h : ℕ) : ℕ :=
  90*h^4*l^2 + 60*h^4*l + 15*h^4 + 60*h^3*l^3 + 560*h^3*l^2 + 280*h^3*l + 56*h^3 + 60*h^2*l^3 + 420*h^2*l^2 + 168*h^2*l + 28*h^2 + 30*h*l^3 + 168*h*l^2 + 56*h*l + 8*h + 6*l^3 + 28*l^2 + 8*l + 1

private theorem totalValue (l h : ℕ) : total l h = expression l h := by
  rw [byKeys,checkedTable]
  simp only [weighted,table,eval,expression,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil]
  ring

private def H (n t : ℚ) : ℚ :=
  (t*(n*(n*(-28*n - 1638) - 1512) + t*(n*(n*(n*(-630*n - 5250) - 6300) + 315) + t*(n*(n*(n*(1260*n + 10780) + 26880) + 19110) + t*(n*(n*(-3150*n - 20790) - 31185) + t*(n*(3024*n + 14868) + t*(-1260*n + 180*t - 3710) + 10920) - 10850) + 2590) + 1015) - 103))/42

private def P (n : ℚ) : ℚ :=
  (n*(n*(n*(n*(n*(n*(54*n + 518) + 1365) + 1932) + 1519) + 679) + 233) + 42)/42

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
    PowerSeries.mk (fun n => if n < 1 then 0 else (a n : ℚ)) * ((1 - X) ^ 8 : PowerSeries ℚ) = X * (151 + 1888 * X + 4026 * X ^ 2 + 939 * X ^ 3 - 417 * X ^ 4 - 114 * X ^ 5 + 8 * X ^ 6 - X ^ 7) := by
  let S := mk (fun n => if n < 1 then 0 else (a n : ℚ))
  change S * _ = _
  have lhs : S*(1-X)^8 = S - (8:ℕ) • (S*X^1) + (28:ℕ) • (S*X^2) - (56:ℕ) • (S*X^3) + (70:ℕ) • (S*X^4) - (56:ℕ) • (S*X^5) + (28:ℕ) • (S*X^6) - (8:ℕ) • (S*X^7) + (S*X^8) := by simp only [nsmul_eq_mul]; ring
  have rhs : (X * (151 + 1888 * X + 4026 * X ^ 2 + 939 * X ^ 3 - 417 * X ^ 4 - 114 * X ^ 5 + 8 * X ^ 6 - X ^ 7) : PowerSeries ℚ) = (151:ℕ) • X^1 + (1888:ℕ) • X^2 + (4026:ℕ) • X^3 + (939:ℕ) • X^4 - (417:ℕ) • X^5 - (114:ℕ) • X^6 + (8:ℕ) • X^7 - X^8 := by simp only [nsmul_eq_mul]; ring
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
      if_neg (show n ≠ 6 by omega),
      if_neg (show n ≠ 7 by omega),
      if_neg (show n ≠ 8 by omega)]
    norm_num
    linarith
  · interval_cases n <;> norm_num [value,P]

theorem result : type_of% @OMA.S_oeis_a250375.main := ⟨generating,recurrence⟩

end OMA.Ties250375

theorem OMA.solution : type_of% @OMA.S_oeis_a250375.main := OMA.Ties250375.result
