import OMAReductions.R_mo_314495_R1
set_option maxHeartbeats 1000000 in
section

-- Crux: ∀ (n : ℕ) (s : Orders 3 n), valid s → 9 * (General.rainbows s).card ≤ n ^ 3.

namespace OMA.S_mo_314495

open General Finset

-- The potential is quadratic on each side of the rank threshold 2B/3.
-- The a, b, c counts are majority wins by the omitted order. The d, e, f counts are
-- minority wins by the winning order.
noncomputable section
open scoped Classical

private def R {ι α : Type*} (s : ι → α → ℤ) :=
  {p : ι → α // Function.Injective p ∧ ∀ i j, s i (p j) ≤ s i (p i)}

private instance {ι α : Type*} [Fintype ι] [Fintype α] (s : ι → α → ℤ) :
    Fintype (R s) := by unfold R; infer_instance

private lemma card_R {k n : ℕ} (s : Orders k n) :
    Fintype.card (R s) = (rainbows s).card := by
  let e : R s ≃ ↥(rainbows s) :=
    Equiv.subtypeEquivRight (fun p => by
      change _ ↔ p ∈ rainbows s
      exact (show p ∈ rainbows s ↔ _ by rw [rainbows, mem_filter]; simp only [mem_univ, true_and]; rfl).symm)
  simpa using Fintype.card_congr e

private lemma pivot_mem_cut {k n : ℕ} {s : Orders k n} {p : Fin k → Fin n}
    (hp : pivot s p) (i : Fin k) : p i ∈ cut s p := by
  exact mem_filter.mpr ⟨mem_univ _, fun j => hp j i⟩

private lemma pivot_cut_inj {k n : ℕ} {s : Orders k n} (hs : valid s)
    {p q : Fin k → Fin n} (hp : pivot s p) (hq : pivot s q)
    (he : cut s p = cut s q) : p = q := by
  funext i
  apply hs i
  apply le_antisymm
  · have h := pivot_mem_cut hp i
    rw [he] at h
    exact (mem_filter.mp h).2 i
  · have h := pivot_mem_cut hq i
    rw [← he] at h
    exact (mem_filter.mp h).2 i

private lemma R_le_count {k n : ℕ} {s : Orders k n} (hs : valid s) :
    Fintype.card (R s) ≤ count s := by
  classical
  rw [card_R]
  apply card_le_card_of_injOn (cut s)
  · intro p hp
    exact mem_image.mpr ⟨p, mem_univ _, rfl⟩
  · intro p hp q hq he
    exact pivot_cut_inj hs (mem_filter.mp hp).2.2 (mem_filter.mp hq).2.2 he

-- A nonempty cut is determined by the coordinate maxima of its own points.
private lemma canonical {k n : ℕ} (s : Orders k n) (a : Fin k → Fin n)
    (hne : (cut s a).Nonempty) : ∃ p, pivot s p ∧ cut s p = cut s a := by
  classical
  have h (i : Fin k) := Finset.exists_max_image (cut s a) (s i) hne
  choose p hp hpmax using h
  refine ⟨p, fun i j => hpmax i (p j) (hp j), ?_⟩
  ext x
  simp only [cut, mem_filter, mem_univ, true_and]
  exact ⟨fun hx i => (hx i).trans ((mem_filter.mp (hp i)).2 i),
    fun hx i => hpmax i x (by simpa [cut] using hx)⟩

private lemma collision_bound {k n : ℕ} (hk : 0 < k) :
    ((univ : Finset (Fin k → Fin n)).filter (fun p => ¬ Function.Injective p)).card
      ≤ k ^ 2 * n ^ (k-1) := by
  classical
  obtain ⟨l, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
  let f (t : Fin (l+1) × Fin l × (Fin l → Fin n)) : Fin (l+1) → Fin n :=
    t.1.insertNth (t.2.2 t.2.1) t.2.2
  have hc : ((univ : Finset (Fin (l+1) → Fin n)).filter
      (fun p => ¬ Function.Injective p)) ⊆ univ.image f := by
    intro p hp
    have hp' := (mem_filter.mp hp).2
    unfold Function.Injective at hp'
    push_neg at hp'
    obtain ⟨i, j, hij, hn⟩ := hp'
    obtain ⟨j', rfl⟩ := Fin.exists_succAbove_eq (show j ≠ i from Ne.symm hn)
    exact mem_image.mpr ⟨(i, j', p ∘ i.succAbove), mem_univ _,
      by
        change i.insertNth (p (i.succAbove j')) (p ∘ i.succAbove) = p
        rw [← hij]
        exact Fin.insertNth_self_removeNth i p⟩
  calc
    _ ≤ (univ.image f).card := card_le_card hc
    _ ≤ (univ : Finset (Fin (l+1) × Fin l × (Fin l → Fin n))).card := card_image_le
    _ ≤ _ := by
      simp only [card_univ, Fintype.card_prod, Fintype.card_fin,
        Fintype.card_fun, Nat.succ_eq_add_one, Nat.add_sub_cancel]
      rw [pow_two, Nat.mul_assoc]
      exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (by omega))

private lemma count_le_R_collision {k n : ℕ} {s : Orders k n} {bound : ℕ}
    (hbound : ((univ : Finset (Fin k → Fin n)).filter (fun p => ¬ Function.Injective p)).card ≤ bound) :
    count s ≤ Fintype.card (R s) + bound + 1 := by
  classical
  let bad := (univ : Finset (Fin k → Fin n)).filter (fun p => ¬ Function.Injective p)
  have hsub : univ.image (cut s) ⊆
      insert ∅ ((rainbows s).image (cut s) ∪ bad.image (cut s)) := by
    rintro S hS
    obtain ⟨a, _, rfl⟩ := mem_image.mp hS
    by_cases ha : (cut s a).Nonempty
    · obtain ⟨p, hp, he⟩ := canonical s a ha
      rw [← he]
      apply mem_insert_of_mem
      by_cases hi : Function.Injective p
      · exact mem_union_left _ (mem_image.mpr ⟨p, by simp [rainbows, hi, hp], rfl⟩)
      · exact mem_union_right _ (mem_image.mpr ⟨p, by simp [bad, hi], rfl⟩)
    · rw [not_nonempty_iff_eq_empty.mp ha]
      exact mem_insert_self _ _
  have h := card_le_card hsub
  have hi := card_insert_le ∅ ((rainbows s).image (cut s) ∪ bad.image (cut s))
  have hu := card_union_le ((rainbows s).image (cut s)) (bad.image (cut s))
  have hr : ((rainbows s).image (cut s)).card ≤ (rainbows s).card := card_image_le
  have hb : (bad.image (cut s)).card ≤ bad.card := card_image_le
  have hbc : bad.card ≤ bound := hbound
  rw [card_R]
  unfold count
  omega

private lemma count_le_R {k n : ℕ} {s : Orders k n} (hk : 0 < k) :
    count s ≤ Fintype.card (R s) + k ^ 2 * n ^ (k-1) + 1 :=
  count_le_R_collision (collision_bound hk)

private noncomputable def rankEquiv {α : Type*} [Fintype α] (v : α → ℤ)
    (hv : Function.Injective v) : α ≃ Fin (Fintype.card α) := by
  let S := univ.image v
  have hc : S.card = Fintype.card α := by simp [S, card_image_of_injective _ hv]
  let e : α ≃ ↥S := Equiv.ofBijective (fun x => ⟨v x, mem_image.mpr ⟨x, mem_univ _, rfl⟩⟩)
    ⟨fun _ _ h => hv (congrArg (fun z : {z : ℤ // z ∈ S} => z.val) h), by
      rintro ⟨x, hx⟩
      obtain ⟨y, _, rfl⟩ := mem_image.mp hx
      exact ⟨y, rfl⟩⟩
  exact e.trans (S.orderIsoOfFin hc).symm.toEquiv

private lemma rankEquiv_le {α : Type*} [Fintype α] (v : α → ℤ)
    (hv : Function.Injective v) (x y : α) :
    rankEquiv v hv x ≤ rankEquiv v hv y ↔ v x ≤ v y := by
  unfold rankEquiv
  exact OrderIso.le_iff_le _

private lemma R_norm {k n : ℕ} {s : Orders k n} (hs : valid s) :
    Fintype.card (R s) ≤ templateCount k n := by
  let t : Templates k n := fun i => (rankEquiv (s i) (hs i)).trans (finCongr (Fintype.card_fin n))
  have hle (i : Fin k) (x y : Fin n) : scores t i x ≤ scores t i y ↔ s i x ≤ s i y := by
    unfold scores
    rw [Int.ofNat_le]
    change (rankEquiv (s i) (hs i) x).val ≤ (rankEquiv (s i) (hs i) y).val ↔ _
    exact rankEquiv_le (s i) (hs i) x y
  let e : R s ≃ R (scores t) := Equiv.subtypeEquivRight (by
    intro p
    simp only [hle])
  rw [Fintype.card_congr e, card_R]
  exact le_sup (f := fun t : Templates k n => (rainbows (scores t)).card) (mem_univ t)

private lemma scores_valid {k m : ℕ} (t : Templates k m) : valid (scores t) := by
  intro i x y h
  apply (t i).injective
  apply Fin.ext
  unfold scores at h
  exact_mod_cast h

private lemma best_card (k m : ℕ) :
    Fintype.card (R (scores (bestTemplate k m))) = templateCount k m := by
  rw [card_R]
  exact (maximizingTemplate k m).property

private lemma blocks_lt {k m n : ℕ} (t : Templates k m) (hm : 0 < m)
    (i : Fin k) (x y : Fin n)
    (h : scores t i ⟨x.val % m, Nat.mod_lt _ hm⟩ <
      scores t i ⟨y.val % m, Nat.mod_lt _ hm⟩) :
    blocks t hm n i x < blocks t hm n i y := by
  have hx : (x.val : ℤ) < (n : ℤ) := by exact_mod_cast x.isLt
  have hn : (0 : ℤ) ≤ n := by positivity
  have hy : (0 : ℤ) ≤ y.val := by positivity
  have h' : scores t i ⟨x.val % m, Nat.mod_lt _ hm⟩ + 1 ≤
      scores t i ⟨y.val % m, Nat.mod_lt _ hm⟩ := by omega
  have := mul_le_mul_of_nonneg_left h' hn
  unfold blocks
  linarith

private lemma blocks_valid {k m n : ℕ} (t : Templates k m) (hm : 0 < m) :
    valid (blocks t hm n) := by
  intro i x y h
  rcases lt_trichotomy (scores t i ⟨x.val % m, Nat.mod_lt _ hm⟩)
      (scores t i ⟨y.val % m, Nat.mod_lt _ hm⟩) with hl | he | hg
  · exact ((blocks_lt t hm i x y hl).ne h).elim
  · apply Fin.ext
    unfold blocks at h
    rw [he] at h
    exact_mod_cast (add_left_cancel h)
  · exact ((blocks_lt t hm i y x hg).ne h.symm).elim

private lemma blocks_R {k m n : ℕ} (t : Templates k m) (hm : 0 < m) :
    Fintype.card (R (scores t)) * (n / m)^k ≤ Fintype.card (R (blocks t hm n)) := by
  let lift (x : Fin m) (j : Fin (n/m)) : Fin n :=
    ⟨m * j.val + x.val, by
      calc
        _ < m * j.val + m := Nat.add_lt_add_left x.isLt _
        _ = m * (j.val + 1) := by rw [Nat.mul_succ]
        _ ≤ m * (n/m) := Nat.mul_le_mul_left _ j.isLt
        _ ≤ n := Nat.mul_div_le n m⟩
  have hmod (x : Fin m) (j : Fin (n/m)) : (lift x j).val % m = x.val := by
    simp [lift, Nat.mul_comm m j.val, Nat.mod_eq_of_lt x.isLt]
  have hdiv (x : Fin m) (j : Fin (n/m)) : (lift x j).val / m = j.val := by
    rw [show (lift x j).val = x.val + m * j.val by simp [lift, Nat.add_comm],
      Nat.add_mul_div_left _ _ hm, Nat.div_eq_of_lt x.isLt, zero_add]
  let F (q : R (scores t) × (Fin k → Fin (n/m))) : R (blocks t hm n) :=
    ⟨fun i => lift (q.1.val i) (q.2 i), by
      constructor
      · intro i j h
        apply q.1.property.1
        apply Fin.ext
        simpa only [hmod] using congrArg (fun x : Fin n => x.val % m) h
      · intro i j
        by_cases hij : j = i
        · subst j; exact le_rfl
        · apply (blocks_lt t hm i _ _ _).le
          have hp := q.1.property.2 i j
          have hne : scores t i (q.1.val j) ≠ scores t i (q.1.val i) :=
            fun h => hij (q.1.property.1 (scores_valid t i h))
          simpa only [hmod] using lt_of_le_of_ne hp hne⟩
  have hF : Function.Injective F := by
    intro p q h
    have he (i : Fin k) : lift (p.1.val i) (p.2 i) = lift (q.1.val i) (q.2 i) := congrFun (congrArg Subtype.val h) i
    apply Prod.ext
    · apply Subtype.ext
      funext i
      apply Fin.ext
      simpa only [hmod] using congrArg (fun x : Fin n => x.val % m) (he i)
    · funext i
      apply Fin.ext
      simpa only [hdiv] using congrArg (fun x : Fin n => x.val / m) (he i)
  simpa using Fintype.card_le_of_injective F hF

private lemma density_nonneg (k m : ℕ) : 0 ≤ templateDensity k m := by
  unfold templateDensity
  positivity

private lemma density_le_one (k m : ℕ) : templateDensity k m ≤ 1 := by
  by_cases hm : m = 0 ∧ 0 < k
  · simp [templateDensity, hm.1, Nat.ne_of_gt hm.2, zero_pow]
  have hn : (0 : ℝ) < (m : ℝ)^k := by
    by_cases h : m = 0
    · have hk : k = 0 := by omega
      simp [hk]
    · positivity
  apply (div_le_iff₀ hn).2
  have h := Fintype.card_le_of_injective (fun p : R (scores (bestTemplate k m)) => p.val)
    (fun _ _ he => Subtype.ext he)
  rw [best_card] at h
  simp at h
  simp only [one_mul]
  exact_mod_cast (show templateCount k m ≤ m^k from h)

private lemma coefficient_ge (k m : ℕ) : templateDensity k m ≤ coefficient k :=
  le_csSup ⟨1, by rintro _ ⟨j, rfl⟩; exact density_le_one k j⟩ ⟨m, rfl⟩

private lemma coefficient_le (k : ℕ) {b : ℝ} (h : ∀ m, templateDensity k m ≤ b) :
    coefficient k ≤ b :=
  csSup_le (Set.range_nonempty _) (by rintro _ ⟨j, rfl⟩; exact h j)

private def Rival {α : Type*} (s : Fin 3 → α → ℤ) (x : α) (c : Fin 3) :=
  {y : α // ∀ i, i ≠ c → s i y < s i x}

private instance {α : Type*} [Fintype α] (s : Fin 3 → α → ℤ) (x : α) (c : Fin 3) :
    Fintype (Rival s x c) := by unfold Rival; infer_instance

-- In an antichain, each distinct pair contributes two wins in one direction and one in
-- the other.
-- A rainbow gives six ordered triples. A point beating both other points in two orders
-- gives a disjoint class of triples.
-- Comparable points cannot occur together in a rainbow. The two endpoint weight transfers
-- therefore average back to the original weighted count.
-- Realize each positive weight as a block. Reversing the internal comparison in order
-- zero keeps each block an antichain.
-- Integer scaling removes the quadratic error in the antichain count.
private def sampled {k n m : ℕ} (s : Orders k n) (f : Fin m → Fin n) : Orders k m :=
  fun i x => (m : ℤ) * s i (f x) + x.val

private lemma sampled_lt {k n m : ℕ} (s : Orders k n) (f : Fin m → Fin n)
    (i : Fin k) {x y : Fin m} (h : s i (f x) < s i (f y)) :
    sampled s f i x < sampled s f i y := by
  have hx : (x.val : ℤ) < (m : ℤ) := by exact_mod_cast x.isLt
  have hy : (0 : ℤ) ≤ y.val := by positivity
  have h' : s i (f x) + 1 ≤ s i (f y) := by omega
  have := mul_le_mul_of_nonneg_left h' (Nat.cast_nonneg (α := ℤ) m)
  unfold sampled
  linarith

private lemma sampled_valid {k n m : ℕ} (s : Orders k n) (f : Fin m → Fin n) :
    valid (sampled s f) := by
  intro i x y h
  rcases lt_trichotomy (s i (f x)) (s i (f y)) with hlt | he | hgt
  · exact ((sampled_lt s f i hlt).ne h).elim
  · apply Fin.ext
    unfold sampled at h
    rw [he] at h
    exact_mod_cast (add_left_cancel h)
  · exact ((sampled_lt s f i hgt).ne h.symm).elim

private abbrev InjFn (k m : ℕ) := {p : Fin k → Fin m // Function.Injective p}

-- Insert a rainbow at injective sample positions and record the overwritten values. The
-- original sample can then be recovered.
private lemma sampling {k n m : ℕ} {s : Orders k n} (hn : 0 < n) (hs : valid s) :
    Fintype.card (R s) * Fintype.card (InjFn k m) ≤ templateCount k m * n^k := by
  classical
  let D := (R s × InjFn k m) × (Fin m → Fin n)
  let T := (Σ f : Fin m → Fin n, R (sampled s f)) × (Fin k → Fin n)
  let repl (a : R s) (p : InjFn k m) (f : Fin m → Fin n) (x : Fin m) : Fin n :=
    if h : ∃ i, p.val i = x then a.val h.choose else f x
  have hrepl (a : R s) (p : InjFn k m) (f : Fin m → Fin n) (i : Fin k) :
      repl a p f (p.val i) = a.val i := by
    have h : ∃ j, p.val j = p.val i := ⟨i,rfl⟩
    rw [show repl a p f (p.val i) = a.val h.choose by simp only [repl, dif_pos h]]
    rw [p.property h.choose_spec]
  let F (v : D) : T :=
    ⟨⟨repl v.1.1 v.1.2 v.2, ⟨v.1.2.val, v.1.2.property, by
      intro i j
      by_cases h : j = i
      · subst j; exact le_rfl
      · apply (sampled_lt s _ i _).le
        rw [hrepl, hrepl]
        apply lt_of_le_of_ne (v.1.1.property.2 i j)
        exact fun he => h (v.1.1.property.1 (hs i he))⟩⟩, v.2 ∘ v.1.2.val⟩
  have hinj : Function.Injective F := by
    rintro ⟨⟨a,p⟩,f⟩ ⟨⟨b,q⟩,g⟩ h
    have hpq : p = q := by
      apply Subtype.ext
      exact congrArg (fun v : T => v.1.2.val) h
    subst q
    have hfg : repl a p f = repl b p g := congrArg (fun v : T => v.1.1) h
    have hab : a = b := by
      apply Subtype.ext; funext i
      simpa only [hrepl] using congrFun hfg (p.val i)
    subst b
    have he (x : Fin m) : f x = g x := by
      by_cases hx : ∃ i, p.val i = x
      · obtain ⟨i,rfl⟩ := hx
        exact congrFun (congrArg Prod.snd h) i
      · simpa [repl, hx] using congrFun hfg x
    rw [funext he]
  have h := Fintype.card_le_of_injective F hinj
  have htotal : (∑ f : Fin m → Fin n, Fintype.card (R (sampled s f))) ≤
      n^m * templateCount k m := by
    simpa using sum_le_sum (fun f (_ : f ∈ (univ : Finset (Fin m → Fin n))) =>
      R_norm (sampled_valid s f))
  change Fintype.card D ≤ Fintype.card T at h
  simp only [D, T, Fintype.card_prod, Fintype.card_sigma, Fintype.card_fun,
    Fintype.card_fin] at h
  have hh := h.trans (Nat.mul_le_mul_right (n^k) htotal)
  rw [Nat.mul_assoc (n^m), Nat.mul_comm (n^m)] at hh
  exact Nat.le_of_mul_le_mul_right hh (pow_pos hn _)

private lemma inj_card_add_bad (k m : ℕ) :
    Fintype.card (InjFn k m) +
      ((univ : Finset (Fin k → Fin m)).filter (fun p => ¬ Function.Injective p)).card = m^k := by
  classical
  have h := card_filter_add_card_filter_not
    (s := (univ : Finset (Fin k → Fin m))) (p := fun p => Function.Injective p)
  rw [← Fintype.card_coe] at h
  let e : InjFn k m ≃ ↥((univ : Finset (Fin k → Fin m)).filter Function.Injective) :=
    Equiv.subtypeEquivRight (by intro p; exact (show p ∈ _ ↔ _ from by rw [mem_filter]; simp).symm)
  rwa [← Fintype.card_congr e, card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin] at h

private lemma density_approx {k m : ℕ} (hk : 0 < k) (hm : 0 < m) :
    coefficient k ≤ templateDensity k m + (k : ℝ)^2 / m := by
  apply coefficient_le
  intro n
  by_cases hn : n = 0
  · rw [hn]
    have hz : templateDensity k 0 = 0 := by simp [templateDensity, hk.ne', zero_pow]
    rw [hz]
    exact add_nonneg (density_nonneg _ _) (by positivity)
  have hn' : 0 < n := Nat.pos_of_ne_zero hn
  let r := templateCount k n
  let a := Fintype.card (InjFn k m)
  let b := ((univ : Finset (Fin k → Fin m)).filter (fun p => ¬ Function.Injective p)).card
  have ha : a + b = m^k := inj_card_add_bad k m
  have hb : b ≤ k^2 * m^(k-1) := collision_bound hk
  have hr : r ≤ n^k := by
    have h := density_le_one k n
    have h' := (div_le_iff₀ (show 0 < (n : ℝ)^k by positivity)).mp h
    unfold templateDensity at h'
    exact_mod_cast (show (r : ℝ) ≤ (n : ℝ)^k by simpa using h')
  have hs := sampling (m := m) hn' (scores_valid (bestTemplate k n))
  rw [best_card] at hs
  change r * a ≤ _ at hs
  have hc : r * m^k ≤ templateCount k m * n^k + (k^2 * m^(k-1)) * n^k := by
    rw [← ha, mul_add]
    exact Nat.add_le_add hs ((Nat.mul_le_mul_right b hr).trans (by
      rw [Nat.mul_comm (n^k) b]
      exact Nat.mul_le_mul_right _ hb))
  have hpow : (m : ℝ)^k = (m : ℝ)^(k-1) * m := by
    rw [← pow_succ, show k - 1 + 1 = k by omega]
  have hnR : (0 : ℝ) < (n : ℝ)^k := by positivity
  have hmR : (0 : ℝ) < (m : ℝ)^k := by positivity
  have hm' : (0 : ℝ) < m := by positivity
  unfold templateDensity
  apply (div_le_iff₀ hnR).2
  apply le_of_mul_le_mul_right _ hmR
  have hd := (show ((r : ℝ) * (m : ℝ)^k) ≤
      (templateCount k m : ℝ) * (n : ℝ)^k +
        ((k : ℝ)^2 * (m : ℝ)^(k-1)) * (n : ℝ)^k by exact_mod_cast hc)
  refine hd.trans_eq ?_
  change _ = _
  field_simp
  rw [hpow]
  <;> ring

private lemma general_upper {k n : ℕ} {s : Orders k n} (hk : 0 < k)
    (hn : 0 < n) (hs : valid s) :
    (count s : ℝ) ≤ coefficient k * (n : ℝ)^k +
      ((k : ℝ)^2 + 1) * (n : ℝ)^(k-1) := by
  have h := (count_le_R (s := s) hk).trans (Nat.add_le_add_right
    (Nat.add_le_add_right (R_norm hs) _) _)
  have h' : (count s : ℝ) ≤ (templateCount k n : ℝ) + (k : ℝ)^2 * (n : ℝ)^(k-1) + 1 := by
    exact_mod_cast h
  have hcoef := (div_le_iff₀ (show 0 < (n : ℝ)^k by positivity)).1 (coefficient_ge k n)
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hnp : (1 : ℝ) ≤ (n : ℝ)^(k-1) := one_le_pow₀ hn1
  unfold templateDensity at hcoef
  linarith

-- For three distinct depths, the relative scores depend only on the branches and the
-- order of the depths.
open Filter Topology

private lemma natCast_inf : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop :=
  tendsto_natCast_atTop_atTop

private lemma inv_nat : Tendsto (fun n : ℕ => (n : ℝ)⁻¹) atTop (nhds 0) :=
  tendsto_inv_atTop_zero.comp natCast_inf

private lemma sqrt_inf : Tendsto Nat.sqrt atTop atTop := by
  apply tendsto_atTop.2
  intro b
  filter_upwards [eventually_ge_atTop (b*b)] with n hn
  exact Nat.le_sqrt.mpr hn

private lemma asymptotic_limit (k : ℕ) (hk : 0 < k) :
    Tendsto (fun n : ℕ => (count (asymptoticOrders k n) : ℝ) / (n : ℝ)^k)
      atTop (nhds (coefficient k)) := by
  let m (n : ℕ) := n.sqrt + 1
  let ratio (n : ℕ) : ℝ := (m n : ℝ) * ((n / m n : ℕ) : ℝ) / n
  have hm (n : ℕ) : 0 < m n := Nat.succ_pos _
  have hminf : Tendsto (fun n => (m n : ℝ)) atTop atTop := by
    apply tendsto_atTop.2
    intro b
    filter_upwards [tendsto_atTop.1 (natCast_inf.comp sqrt_inf) b] with n hn
    change b ≤ (n.sqrt : ℝ) at hn
    simp only [m, Nat.cast_add, Nat.cast_one]
    linarith
  have hsmall : Tendsto (fun n : ℕ => (m n : ℝ) / (n : ℝ)) atTop (nhds 0) := by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (by simpa [div_eq_mul_inv] using
        tendsto_const_nhds.mul (tendsto_inv_atTop_zero.comp (natCast_inf.comp sqrt_inf)) :
        Tendsto (fun n : ℕ => 2 / (n.sqrt : ℝ)) atTop (nhds 0))
    · exact Eventually.of_forall fun n => by positivity
    · filter_upwards [eventually_ge_atTop 1] with n hn
      have hs : 1 ≤ n.sqrt := Nat.le_sqrt.mpr (by simpa using hn)
      have hsR : (1 : ℝ) ≤ n.sqrt := by exact_mod_cast hs
      have hsq : (n.sqrt : ℝ) * (n.sqrt : ℝ) ≤ n := by exact_mod_cast Nat.sqrt_le n
      have hnR : (0 : ℝ) < n := by positivity
      have hspos : (0 : ℝ) < n.sqrt := by linarith
      rw [div_le_div_iff₀ hnR hspos]
      simp only [m, Nat.cast_add, Nat.cast_one]
      nlinarith
  have hratio : Tendsto ratio atTop (nhds 1) := by
    have hlow : Tendsto (fun n : ℕ => 1 - (m n : ℝ) / (n : ℝ)) atTop (nhds 1) := by
      simpa using tendsto_const_nhds.sub hsmall
    apply hlow.squeeze' tendsto_const_nhds
    · filter_upwards [eventually_ge_atTop 1] with n hn
      have hnR : (0 : ℝ) < n := by positivity
      have hh : n < m n * (n / m n) + m n := by
        have := Nat.mod_lt n (hm n)
        have := Nat.mod_add_div n (m n)
        omega
      have hhR : (n : ℝ) < (m n : ℝ) * ((n / m n : ℕ) : ℝ) + m n := by exact_mod_cast hh
      unfold ratio
      rw [sub_div' (by positivity : (n : ℝ) ≠ 0), one_mul]
      exact (div_le_div_iff_of_pos_right hnR).2 (by linarith)
    · filter_upwards [eventually_ge_atTop 1] with n hn
      have hnR : (0 : ℝ) < n := by positivity
      exact (div_le_iff₀ hnR).2 (by
        exact_mod_cast (show m n * (n / m n) ≤ 1 * n by simpa using Nat.mul_div_le n (m n)))
  have hdensity : Tendsto (fun n => templateDensity k (m n)) atTop (nhds (coefficient k)) := by
    have hz : Tendsto (fun n => (k : ℝ)^2 / (m n : ℝ)) atTop (nhds 0) := by
      simpa [div_eq_mul_inv] using tendsto_const_nhds.mul (tendsto_inv_atTop_zero.comp hminf)
    have hl : Tendsto (fun n => coefficient k - (k : ℝ)^2 / (m n : ℝ))
        atTop (nhds (coefficient k)) := by simpa using tendsto_const_nhds.sub hz
    apply hl.squeeze tendsto_const_nhds
    · intro n
      linarith [density_approx hk (hm n)]
    · intro n
      exact coefficient_ge k (m n)
  have hlow : Tendsto (fun n => templateDensity k (m n) * (ratio n)^k)
      atTop (nhds (coefficient k)) := by
    simpa using hdensity.mul (hratio.pow k)
  have hhigh : Tendsto (fun n : ℕ => coefficient k + ((k : ℝ)^2 + 1) * (n : ℝ)⁻¹)
      atTop (nhds (coefficient k)) := by
    simpa using tendsto_const_nhds.add (tendsto_const_nhds.mul inv_nat)
  apply hlow.squeeze' hhigh
  · filter_upwards [eventually_ge_atTop 1] with n hn
    have hnR : (0 : ℝ) < n := by positivity
    have hmR : (0 : ℝ) < (m n : ℝ) := by positivity
    have h := (blocks_R (bestTemplate k (m n)) (hm n) (n := n)).trans
      (R_le_count (blocks_valid _ _))
    rw [best_card] at h
    calc
      _ = (templateCount k (m n) : ℝ) * ((n / m n : ℕ) : ℝ)^k / (n : ℝ)^k := by
        unfold templateDensity ratio
        rw [div_pow, mul_pow]
        field_simp
      _ ≤ _ := (div_le_div_iff_of_pos_right (pow_pos hnR _)).2 (by exact_mod_cast h)
  · filter_upwards [eventually_ge_atTop 1] with n hn
    have hnR : (0 : ℝ) < n := by positivity
    have h := general_upper hk (show 0 < n by omega)
      (blocks_valid (bestTemplate k (m n)) (hm n))
    apply (div_le_iff₀ (pow_pos hnR _)).2
    refine h.trans_eq ?_
    rw [show (n : ℝ)^k = (n : ℝ) * (n : ℝ)^(k-1) by
      rw [← pow_succ', show k - 1 + 1 = k by omega]]
    field_simp
    <;> ring

end
end OMA.S_mo_314495

-- Step H4 of mo-314495.R1: the ∀k conjuncts 4–6 of the accepted root's `main` (its last bullet), verbatim.
open OMA.S_mo_314495 OMA.S_mo_314495.General in
theorem OMA.solution : OMA.R_mo_314495_R1.H4 := by
  intro k hk
  refine ⟨?_, ?_, asymptotic_limit k hk⟩
  · intro m n hm
    have hv := blocks_valid (bestTemplate k m) hm (n := n)
    have h := blocks_R (bestTemplate k m) hm (n := n)
    rw [best_card] at h
    exact ⟨hv, h.trans (R_le_count hv)⟩
  · intro n
    exact blocks_valid _ _
