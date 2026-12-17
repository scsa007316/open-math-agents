import OMAReductions.R_arxiv_2008_00561_R1

namespace PathCuts

open Matrix OMA.S_arxiv_2008_00561

variable {n : ℕ}

/-- The vertex set in the first k positions, including all vertices if k ≥ n. -/
def prefixSet (order : Equiv.Perm (Fin n)) (k : ℕ) : Finset (Fin n) :=
  Finset.univ.filter fun v => (order.symm v).val < k

/-- The cut matrix in vertex coordinates, padded by zeros outside its cut block. -/
def cutMat (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (X : Finset (Fin n)) :
    Matrix (Fin n) (Fin n) (ZMod 2) :=
  Matrix.of fun x y => if x ∈ X ∧ y ∉ X ∧ G.Adj x y then 1 else 0

/-- Reindexing by the layout permutation leaves the rank unchanged. -/
theorem cutRank_eq_prefix (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (order : Equiv.Perm (Fin n)) (k : ℕ) :
    cutRank G order k = (cutMat G (prefixSet order k)).rank := by
  classical
  unfold cutRank
  rw [← Matrix.rank_submatrix (cutMat G (prefixSet order k)) order order]
  congr 1
  ext i j
  simp [cutMat, prefixSet, Matrix.submatrix]

theorem rank_add_le (A B : Matrix (Fin n) (Fin n) (ZMod 2)) :
    (A + B).rank ≤ A.rank + B.rank := by
  unfold Matrix.rank
  rw [Matrix.mulVecLin_add]
  exact (Submodule.finrank_mono (LinearMap.range_add_le _ _)).trans
    (Submodule.finrank_add_le_finrank_add_finrank _ _)

section Pivot

open scoped Classical

private theorem local_adj (G : SimpleGraph (Fin n)) (v x y : Fin n) (hne : x ≠ y) :
    (localComplement G v).Adj x y ↔
      (if G.Adj v x ∧ G.Adj v y then ¬ G.Adj x y else G.Adj x y) := by
  classical
  by_cases a : G.Adj v x <;> by_cases b : G.Adj v y <;>
    simp [localComplement, SimpleGraph.fromRel_adj, hne, a, b, G.adj_comm y x]

private theorem local_incident (G : SimpleGraph (Fin n)) (v x : Fin n) :
    (localComplement G v).Adj v x ↔ G.Adj v x := by
  by_cases e : v = x
  · subst x; simp
  · simpa using local_adj G v v x e

/-- Pivoting swaps the incidences at the two endpoints. -/
theorem pivot_incident (G : SimpleGraph (Fin n)) {u v x : Fin n} (uv : G.Adj u v)
    (ux : u ≠ x) (vx : v ≠ x) :
    (localComplement (localComplement (localComplement G u) v) u).Adj u x ↔ G.Adj v x := by
  rw [local_incident,local_adj _ _ _ _ ux]
  rw [(localComplement G u).adj_comm v u,local_incident,local_incident,local_adj _ _ _ _ vx]
  by_cases a : G.Adj u x <;> by_cases b : G.Adj v x <;> simp [uv,a,b]

/-- At two other vertices, an edge is toggled by the determinant of their
two incidence vectors at the pivot endpoints over the binary field. -/
theorem pivot_outside (G : SimpleGraph (Fin n)) {u v x y : Fin n} (uv : G.Adj u v)
    (ux : u ≠ x) (uy : u ≠ y) (vx : v ≠ x) (vy : v ≠ y) (xy : x ≠ y) :
    (localComplement (localComplement (localComplement G u) v) u).Adj x y ↔
      (if (G.Adj u x ∧ G.Adj v y) ↔ ¬ (G.Adj v x ∧ G.Adj u y) then ¬ G.Adj x y else G.Adj x y) := by
  have swap (z : Fin n) (uz : u ≠ z) (vz : v ≠ z) :
      (localComplement (localComplement G u) v).Adj u z ↔ G.Adj v z :=
    (local_incident _ u z).symm.trans (pivot_incident G uv uz vz)
  rw [local_adj _ _ _ _ xy,swap x ux vx,swap y uy vy,local_adj _ _ _ _ xy,
    local_adj _ _ _ _ vx,local_adj _ _ _ _ vy,local_adj _ _ _ _ xy]
  by_cases a : G.Adj u x <;> by_cases b : G.Adj v x <;>
    by_cases c : G.Adj u y <;> by_cases d : G.Adj v y <;> simp [uv,a,b,c,d]

/-- Local complementation commutes with restricting to an induced copy
containing the pivot vertex. Vertices outside the copy may have arbitrary edges. -/
private def liftLocal {m : ℕ} {S : SimpleGraph (Fin m)} {G : SimpleGraph (Fin n)}
    (f : S ↪g G) (v : Fin m) : localComplement S v ↪g localComplement G (f v) where
  toEmbedding := f.toEmbedding
  map_rel_iff' := by
    intro x y
    change (localComplement G (f v)).Adj (f x) (f y) ↔ (localComplement S v).Adj x y
    by_cases h : x = y
    · subst y; simp
    · rw [local_adj _ _ _ _ (f.injective.ne h), local_adj _ _ _ _ h]
      simp only [f.map_adj_iff]

/-- Lift a sequence of edge pivots inside an induced copy to the ambient graph. -/
theorem lift_pivots {m : ℕ} {S T : SimpleGraph (Fin m)} {G : SimpleGraph (Fin n)}
    (f : S ↪g G) (pivots : Relation.ReflTransGen IsPivot S T) :
    ∃ H, Relation.ReflTransGen IsPivot G H ∧ Nonempty (T ↪g H) := by
  induction pivots with
  | refl => exact ⟨G, .refl, ⟨f⟩⟩
  | tail _ step ih =>
    obtain ⟨H, chain, ⟨g⟩⟩ := ih
    obtain ⟨u, v, huv, rfl⟩ := step
    let g₁ := liftLocal g u
    let g₂ := liftLocal g₁ v
    exact ⟨_, chain.tail ⟨g u, g v, g.map_adj_iff.mpr huv, rfl⟩, ⟨liftLocal g₂ u⟩⟩

/-- A path pivot-minor inside an induced subgraph is also one in the ambient graph. -/
theorem hasPath_of_induced {m k : ℕ} {S : SimpleGraph (Fin m)} {G : SimpleGraph (Fin n)}
    (f : S ↪g G) (h : HasPathPivotMinor S k) : HasPathPivotMinor G k := by
  obtain ⟨T, pivots, path, hp⟩ := h
  obtain ⟨H, chain, ⟨g⟩⟩ := lift_pivots f pivots
  exact ⟨H, chain, path.trans g.toEmbedding, fun i j => g.map_adj_iff.trans (hp i j)⟩

/-- Four-cycle with bipartition {0,1} and {2,3}. -/
def square : SimpleGraph (Fin 4) where
  Adj i j := i.val / 2 ≠ j.val / 2
  symm := ⟨fun _ _ h => Ne.symm h⟩
  loopless := ⟨fun _ => not_ne_iff.mpr rfl⟩

instance : DecidableRel square.Adj := fun i j => inferInstanceAs (Decidable (i.val / 2 ≠ j.val / 2))

end Pivot

end PathCuts

namespace LayoutOperations

open Matrix OMA.S_arxiv_2008_00561

/-- Linear rank-width bounded by w, in the coordinates of the catalog target. -/
def WidthAtMost {n : ℕ} (G : SimpleGraph (Fin n)) (w : ℕ) : Prop :=
  ∃ order : Equiv.Perm (Fin n), ∀ k ≤ n, cutRank G order k ≤ w

/-- Complementing changes one cut matrix by the outer product of the
indicator vectors of its two sides. This works also for an empty side. -/
theorem cutRank_le_complement_add_one {n : ℕ} (G : SimpleGraph (Fin n))
    (order : Equiv.Perm (Fin n)) (k : ℕ) : cutRank G order k ≤ cutRank Gᶜ order k + 1 := by
  classical
  let X := PathCuts.prefixSet order k
  let u := fun x : Fin n => if x ∈ X then (1 : ZMod 2) else 0
  let v := fun y : Fin n => if y ∈ X then (0 : ZMod 2) else 1
  have factor : PathCuts.cutMat G X = PathCuts.cutMat Gᶜ X + vecMulVec u v := by
    ext x y
    by_cases hx : x ∈ X <;> by_cases hy : y ∈ X
    all_goals try solve | simp [PathCuts.cutMat,vecMulVec,u,v,hx,hy]
    have ne : x ≠ y := fun e => hy (e ▸ hx)
    by_cases h : G.Adj x y <;> simp [PathCuts.cutMat,vecMulVec,u,v,hx,hy,G.compl_adj,ne,h]
    decide
  rw [PathCuts.cutRank_eq_prefix, PathCuts.cutRank_eq_prefix]
  change (PathCuts.cutMat G X).rank ≤ (PathCuts.cutMat Gᶜ X).rank + 1
  rw [factor]
  exact (PathCuts.rank_add_le _ _).trans (Nat.add_le_add_left (rank_vecMulVec_le _ _) _)

theorem width_of_complement {n w : ℕ} {G : SimpleGraph (Fin n)}
    (known : WidthAtMost Gᶜ w) : WidthAtMost G (w+1) := by
  obtain ⟨order,h⟩ := known
  exact ⟨order,fun k hk => (cutRank_le_complement_add_one G order k).trans (Nat.add_le_add_right (h k hk) 1)⟩

private noncomputable def entries {n : ℕ} (G : SimpleGraph (Fin n)) (o : Equiv.Perm (Fin n))
    (k : ℕ) : Matrix (Fin n) (Fin n) (ZMod 2) := by
  classical
  exact Matrix.of fun i j => if i.val < k ∧ k ≤ j.val ∧ G.Adj (o i) (o j) then 1 else 0

private theorem left_block {a b : ℕ} (A : Matrix (Fin a) (Fin a) (ZMod 2)) :
    (fromBlocks A 0 0 (0 : Matrix (Fin b) (Fin b) (ZMod 2))).rank ≤ A.rank := by
  let P : Matrix (Fin a ⊕ Fin b) (Fin a) (ZMod 2) := fromRows 1 0
  let Q : Matrix (Fin a) (Fin a ⊕ Fin b) (ZMod 2) := fromCols 1 0
  have factor : fromBlocks A 0 0 (0 : Matrix (Fin b) (Fin b) (ZMod 2)) = (P*A)*Q := by
    dsimp only [P,Q]
    rw [fromRows_mul (1 : Matrix (Fin a) (Fin a) (ZMod 2)) 0 A,fromRows_mul_fromCols]
    simp
  rw [factor]
  exact (rank_mul_le_left _ _).trans (rank_mul_le_right _ _)

private theorem right_block {a b : ℕ} (B : Matrix (Fin b) (Fin b) (ZMod 2)) :
    (fromBlocks (0 : Matrix (Fin a) (Fin a) (ZMod 2)) 0 0 B).rank ≤ B.rank := by
  let P : Matrix (Fin a ⊕ Fin b) (Fin b) (ZMod 2) := fromRows 0 1
  let Q : Matrix (Fin b) (Fin a ⊕ Fin b) (ZMod 2) := fromCols 0 1
  have factor : fromBlocks (0 : Matrix (Fin a) (Fin a) (ZMod 2)) 0 0 B = (P*B)*Q := by
    dsimp only [P,Q]
    rw [fromRows_mul (0 : Matrix (Fin a) (Fin b) (ZMod 2)) 1 B,fromRows_mul_fromCols]
    simp
  rw [factor]
  exact (rank_mul_le_left _ _).trans (rank_mul_le_right _ _)

/-- Concatenate layouts of two anticomplete sets. At a prefix cut at most one
of the two diagonal blocks contributes to rank. -/
theorem concatenate {n a b w : ℕ} (G : SimpleGraph (Fin n))
    (e : Fin a ⊕ Fin b ≃ Fin n) (separate : ∀ i j, ¬ G.Adj (e (.inl i)) (e (.inr j)))
    (left : WidthAtMost (G.comap (Function.Embedding.inl.trans e.toEmbedding)) w)
    (right : WidthAtMost (G.comap (Function.Embedding.inr.trans e.toEmbedding)) w) : WidthAtMost G w := by
  classical
  have size : a+b = n := by simpa using Fintype.card_congr e
  subst n
  let L := G.comap (Function.Embedding.inl.trans e.toEmbedding)
  let R := G.comap (Function.Embedding.inr.trans e.toEmbedding)
  obtain ⟨ol,hl⟩ := left
  obtain ⟨or',hr⟩ := right
  let f : Fin a ⊕ Fin b ≃ Fin (a+b) := finSumFinEquiv
  let order := f.symm.trans ((ol.sumCongr or').trans e)
  refine ⟨order, fun k hk => ?_⟩
  let A := entries L ol k
  let B := entries R or' (k-a)
  let M := entries G order k
  change M.rank ≤ w
  have blocks : M.submatrix f f = fromBlocks A 0 0 B := by
    ext i j
    cases i with
    | inl i =>
      cases j with
      | inl j => simp [M,A,entries,L,f,order,Matrix.submatrix]; rfl
      | inr j => simp [M,entries,f,order,Matrix.submatrix,separate]
    | inr i =>
      cases j with
      | inl j =>
        have ne : ¬ G.Adj (e (.inr (or' i))) (e (.inl (ol j))) := fun h => separate _ _ h.symm
        simp [M,entries,f,order,Matrix.submatrix,ne]
      | inr j =>
        have p : a+i.val < k ↔ i.val < k-a := by omega
        have q : k ≤ a+j.val ↔ k-a ≤ j.val := by omega
        simp [M,B,entries,R,f,order,Matrix.submatrix,p,q]
  rw [← rank_submatrix M f f,blocks]
  by_cases side : k ≤ a
  · have zero : B = 0 := by
      ext i j
      simp [B,entries,Nat.sub_eq_zero_of_le side]
    rw [zero]
    exact (left_block A).trans (hl k side)
  · have zero : A = 0 := by
      ext i j
      have h : ¬ k ≤ j.val := by omega
      simp [A,entries,h]
    rw [zero]
    exact (right_block B).trans (hr (k-a) (by omega))

/-- A uniform width bound for the connected members of a hereditary class
extends to all its members with the same bound. -/
theorem of_hereditary_connected {w : ℕ} (P : ∀ {m : ℕ}, SimpleGraph (Fin m) → Prop)
    (closed : ∀ {a b : ℕ} {S : SimpleGraph (Fin a)} {T : SimpleGraph (Fin b)},
      (S ↪g T) → P T → P S)
    (known : ∀ {m : ℕ} (H : SimpleGraph (Fin m)), H.Connected → P H → WidthAtMost H w)
    {n : ℕ} (G : SimpleGraph (Fin n)) (hn : P G) : WidthAtMost G w := by
  classical
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases zero : n = 0
    · subst n
      refine ⟨Equiv.refl _,fun j _ => ?_⟩
      change (entries G _ j).rank ≤ w
      exact (entries G _ j).rank_le_width.trans (Nat.zero_le _)
    have : Nonempty (Fin n) := ⟨⟨0,by omega⟩⟩
    by_cases conn : G.Connected
    · exact known G conn hn
    have split : ∃ u v, ¬ G.Reachable u v := by
      by_contra! h
      exact conn ⟨h⟩
    obtain ⟨u,v,uv⟩ := split
    let X : Set (Fin n) := {x | G.Reachable u x}
    let Y := Xᶜ
    have hu : u ∈ X := SimpleGraph.Reachable.rfl
    have hv : v ∉ X := uv
    have lu : Fintype.card X < n := by
      simpa only [Fintype.card_fin] using (Fintype.card_subtype_lt (p := fun x => x ∈ X) hv)
    have rv : Fintype.card Y < n := by
      have uout : u ∉ Y := fun h => h hu
      simpa only [Fintype.card_fin] using (Fintype.card_subtype_lt (p := fun x => x ∈ Y) uout)
    let l := (Fintype.equivFin X).symm
    let r := (Fintype.equivFin Y).symm
    let e := (l.sumCongr r).trans (Equiv.Set.sumCompl X)
    apply concatenate G e
    · intro i j edge
      change G.Adj (l i).val (r j).val at edge
      exact (r j).property ((show G.Reachable u (l i).val from (l i).property).trans edge.reachable)
    · apply ih _ lu
      exact closed (SimpleGraph.Embedding.comap _ G) hn
    · apply ih _ rv
      exact closed (SimpleGraph.Embedding.comap _ G) hn

end LayoutOperations

namespace CographLayouts

open SimpleGraph OMA.S_arxiv_2008_00561 LayoutOperations

variable {V : Type*}

theorem boundary {G : SimpleGraph V} {x y : V} (reach : G.Reachable x y)
    (P : V → Prop) (start : P x) (stop : ¬ P y) :
    ∃ a b, G.Reachable x a ∧ P a ∧ ¬ P b ∧ G.Adj a b := by
  rw [reachable_iff_reflTransGen] at reach
  induction reach with
  | refl => exact (stop start).elim
  | @tail a b prev edge ih =>
    by_cases pa : P a
    · exact ⟨a,b,(reachable_iff_reflTransGen ..).mpr prev,pa,stop,edge⟩
    · exact ih pa

/-- The alternating threshold graph. On adding a last vertex, the old graph
is complemented and the new vertex is universal. -/
def threshold (m : ℕ) : SimpleGraph (Fin m) :=
  SimpleGraph.fromRel fun i j => (m + max i.val j.val) % 2 = 1

theorem threshold_adj {m : ℕ} (i j : Fin m) :
    (threshold m).Adj i j ↔ i ≠ j ∧ (m + max i.val j.val) % 2 = 1 := by
  simp [threshold,SimpleGraph.fromRel_adj,max_comm j.val i.val]

theorem extend_threshold {m : ℕ} (G : SimpleGraph V) (f : threshold m ↪g Gᶜ) (r : V)
    (out : ∀ i, r ≠ f i ∧ ¬ Gᶜ.Adj r (f i)) : Nonempty (threshold (m+1) ↪g G) := by
  let v : Fin (m+1) → V := Fin.lastCases r f
  have old (i : Fin m) : v i.castSucc = f i := Fin.lastCases_castSucc ..
  have last : v (Fin.last m) = r := Fin.lastCases_last ..
  have inj : Function.Injective v := by
    intro i j
    refine Fin.lastCases ?_ (fun a => ?_) i <;> refine Fin.lastCases ?_ (fun b => ?_) j
    · simp
    · simp [old,last,(out _).1]
    · simp [old,last,Ne.symm (out _).1]
    · simp [old,f.injective.eq_iff]
  have sees (i : Fin m) : G.Adj r (f i) := by
    by_contra miss
    exact (out i).2 ⟨(out i).1,miss⟩
  refine ⟨⟨⟨v,inj⟩,fun {i j} => ?_⟩⟩
  change G.Adj (v i) (v j) ↔ _
  refine Fin.lastCases ?_ (fun a => ?_) i <;> refine Fin.lastCases ?_ (fun b => ?_) j
  · simp
  · simp [last,old,sees,threshold_adj,ne_of_gt (Fin.castSucc_lt_last _)]
    omega
  · simp [last,old,(sees _).symm,threshold_adj,ne_of_lt (Fin.castSucc_lt_last _)]
    omega
  · rw [old,old,threshold_adj]
    have h : Gᶜ.Adj (f a) (f b) ↔ (threshold m).Adj a b := f.map_adj_iff
    rw [G.compl_adj,threshold_adj] at h
    simp only [ne_eq,f.injective.eq_iff,Fin.castSucc_inj,Fin.val_castSucc] at *
    by_cases ne : a = b
    · subst b; simp
    · simp only [ne,not_false_eq_true,true_and] at h ⊢
      have flip (q : ℕ) : (m+1+q)%2 = 1 ↔ ¬ (m+q)%2 = 1 := by omega
      rw [flip,← h,not_not]

end CographLayouts

namespace PrimeQuotients

open SimpleGraph

/-- Every outside vertex sees either the whole set or none of it. -/
def IsModule {V : Type*} (G : SimpleGraph V) (M : Set V) : Prop :=
  ∀ z, z ∉ M → ∀ x ∈ M, ∀ y ∈ M, G.Adj z x ↔ G.Adj z y

def IsPrime {V : Type*} (G : SimpleGraph V) : Prop :=
  ∀ M, IsModule G M → M = Set.univ ∨ M.Subsingleton

theorem module_compl {V : Type*} {G : SimpleGraph V} {M : Set V} (h : IsModule G M) :
    IsModule Gᶜ M := by
  intro z hz x hx y hy
  have zx : z ≠ x := fun e => hz (e ▸ hx)
  have zy : z ≠ y := fun e => hz (e ▸ hy)
  rw [G.compl_adj,G.compl_adj,and_iff_right zx,and_iff_right zy,h z hz x hx y hy]

theorem prime_compl {V : Type*} {G : SimpleGraph V} (h : IsPrime G) : IsPrime Gᶜ := by
  intro M hm
  exact h M (by simpa using module_compl hm)

/-- Representatives and a retraction onto them, with uniform adjacency across fibers. -/
structure Partition {n : ℕ} (G : SimpleGraph (Fin n)) (q : ℕ) where
  rep : Fin q ↪ Fin n
  group : Fin n → Fin q
  section_eq : ∀ i, group (rep i) = i
  between : ∀ x y, group x ≠ group y → (G.Adj x y ↔ G.Adj (rep (group x)) (rep (group y)))

def Partition.compose {n q t : ℕ} {G : SimpleGraph (Fin n)} (P : Partition G q)
    (R : Partition (G.comap P.rep) t) : Partition G t where
  rep := R.rep.trans P.rep
  group := R.group ∘ P.group
  section_eq i := by simp [P.section_eq,R.section_eq]
  between x y ne := (P.between x y (fun e => ne (congrArg R.group e))).trans
    (R.between (P.group x) (P.group y) ne)

/-- Contract a proper module containing two distinct vertices, keeping one of them
as its representative. At least one outside vertex survives the contraction. -/
private theorem contract {n : ℕ} {G : SimpleGraph (Fin n)} {M : Set (Fin n)} (hm : IsModule G M)
    (proper : M ≠ Set.univ) (large : ¬ M.Subsingleton) :
    ∃ q, 2 ≤ q ∧ q < n ∧ Nonempty (Partition G q) := by
  classical
  obtain ⟨r,hr,s,hs,rs⟩ := Set.not_subsingleton_iff.mp large
  obtain ⟨z,hz⟩ : ∃ z, z ∉ M := by
    by_contra! h
    exact proper (Set.eq_univ_of_forall h)
  let U : Set (Fin n) := {v | v ∉ M ∨ v = r}
  let rr : U := ⟨r,Or.inr rfl⟩
  let zz : U := ⟨z,Or.inl hz⟩
  have distinct : zz ≠ rr := by
    intro eq
    have zr : z = r := congrArg Subtype.val eq
    exact hz (zr ▸ hr)
  let : Nontrivial U := ⟨⟨zz,rr,distinct⟩⟩
  have omitted : s ∉ U := fun h => h.elim (fun h => h hs) (fun e => rs e.symm)
  let e := Fintype.equivFin U
  let proj (v : Fin n) : U := if h : v ∈ M then rr else ⟨v,Or.inl h⟩
  have fix (u : U) : proj u.val = u := by
    apply Subtype.ext
    by_cases h : u.val ∈ M
    · simpa [proj,h,rr] using (show u.val = r from u.property.resolve_left (not_not.mpr h)).symm
    · simp [proj,h]
  refine ⟨Fintype.card U,Fintype.one_lt_card,(by simpa using Fintype.card_subtype_lt omitted),
    ⟨⟨e.symm.toEmbedding.trans (.subtype U),fun v => e (proj v),?_,?_⟩⟩⟩
  · intro i
    change e (proj (e.symm i).val) = i
    simp [fix]
  · intro x y ne
    change G.Adj x y ↔ G.Adj (e.symm (e (proj x))).val (e.symm (e (proj y))).val
    simp only [Equiv.symm_apply_apply]
    by_cases hx : x ∈ M <;> by_cases hy : y ∈ M
    · exact (ne (by simp [proj,hx,hy])).elim
    · simpa [proj,hx,hy,rr,G.adj_comm y] using hm y hy x hx r hr
    · simpa [proj,hx,hy,rr] using hm x hx y hy r hr
    · simp [proj,hx,hy]

/-- Every graph with at least two vertices is a substitution into an induced
prime quotient with at least two vertices. -/
theorem exists_prime_partition {n : ℕ} (G : SimpleGraph (Fin n)) (hn : 2 ≤ n) :
    ∃ q, 2 ≤ q ∧ ∃ P : Partition G q, IsPrime (G.comap P.rep) := by
  classical
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases prime : IsPrime G
    · exact ⟨n,hn,⟨.refl _,id,fun _ => rfl,fun _ _ _ => Iff.rfl⟩,prime⟩
    · obtain ⟨M,hm,hp,hl⟩ : ∃ M, IsModule G M ∧ M ≠ Set.univ ∧ ¬ M.Subsingleton := by
        simpa [IsPrime,not_or] using prime
      obtain ⟨q,hq,lt,⟨P⟩⟩ := contract hm hp hl
      obtain ⟨t,ht,R,primeR⟩ := ih q lt (G.comap P.rep) hq
      exact ⟨t,ht,P.compose R,primeR⟩

end PrimeQuotients

namespace SubstitutionLayouts

open Matrix OMA.S_arxiv_2008_00561 LayoutOperations
open scoped Classical

private noncomputable def masked {n m : ℕ} (A : Matrix (Fin m) (Fin m) (ZMod 2))
    (index : Fin n → Fin m) (row col : Fin n → Prop) : Matrix (Fin n) (Fin n) (ZMod 2) :=
  Matrix.of fun x y => if row x ∧ col y then A (index x) (index y) else 0

private theorem masked_rank {n m : ℕ} (A : Matrix (Fin m) (Fin m) (ZMod 2))
    (index : Fin n → Fin m) (row col : Fin n → Prop) : (masked A index row col).rank ≤ A.rank := by
  let L : Matrix (Fin n) (Fin n) (ZMod 2) := diagonal fun x => if row x then 1 else 0
  let R : Matrix (Fin n) (Fin n) (ZMod 2) := diagonal fun y => if col y then 1 else 0
  have eq : masked A index row col = (L * A.submatrix index index) * R := by
    ext x y
    by_cases hx : row x <;> by_cases hy : col y <;>
      simp [masked,L,R,Matrix.mul_diagonal,Matrix.diagonal_mul,Matrix.submatrix,hx,hy]
  rw [eq]
  exact (rank_mul_le_left _ _).trans ((rank_mul_le_right _ _).trans (rank_submatrix_le ..))

private noncomputable def innerCut {n q : ℕ} (G : SimpleGraph (Fin n)) (group : Fin n → Fin q)
    (b : Fin q) (pos : Fin n → ℕ) (j : ℕ) : Matrix (Fin n) (Fin n) (ZMod 2) :=
  Matrix.of fun x y =>
    if group x = b ∧ group y = b ∧ pos x < j ∧ j ≤ pos y ∧ G.Adj x y then 1 else 0

private theorem fiber_order {n q w : ℕ} (G : SimpleGraph (Fin n)) (group : Fin n → Fin q)
    (b : Fin q) (within : ∀ {m : ℕ} (f : Fin m ↪ Fin n), (∀ i, group (f i) = b) →
      WidthAtMost (G.comap f) w) :
    ∃ pos : Fin n → ℕ, (∀ x y, group x = b → group y = b → pos x = pos y → x = y) ∧
      ∀ v, group v = b → (innerCut G group b pos (pos v)).rank ≤ w := by
  let V := {x : Fin n // group x = b}
  let e := Fintype.equivFin V
  let f := e.symm.toEmbedding.trans (Function.Embedding.subtype (fun x => group x = b))
  obtain ⟨o,ho⟩ := within f (fun i => (e.symm i).property)
  let a := e.trans o.symm
  let pos (v : Fin n) : ℕ := if h : group v = b then (a ⟨v,h⟩).val else 0
  refine ⟨pos,?_,?_⟩
  · intro x y hx hy eq
    have same : a ⟨x,hx⟩ = a ⟨y,hy⟩ := Fin.ext (by simpa [pos,hx,hy] using eq)
    exact congrArg Subtype.val (a.injective same)
  · intro v hv
    let idx (x : Fin n) := if hx : group x = b then a ⟨x,hx⟩ else a ⟨v,hv⟩
    let K := G.comap f
    let M : Matrix (Fin (Fintype.card V)) (Fin (Fintype.card V)) (ZMod 2) := Matrix.of fun i j =>
      if i.val < pos v ∧ pos v ≤ j.val ∧ K.Adj (o i) (o j) then 1 else 0
    have rep (x : Fin n) (hx : group x = b) : f (o (a ⟨x,hx⟩)) = x := by
      simp [a,f]
      rfl
    have eq : innerCut G group b pos (pos v) = masked M idx (fun x => group x = b) (fun y => group y = b) := by
      ext x y
      by_cases hx : group x = b <;> by_cases hy : group y = b
      all_goals try solve | simp [innerCut,masked,hx,hy]
      have adj : K.Adj (o (a ⟨x,hx⟩)) (o (a ⟨y,hy⟩)) ↔ G.Adj x y := by
        change G.Adj (f _) (f _) ↔ _
        rw [rep x hx,rep y hy]
      simp [innerCut,masked,M,idx,hx,hy,pos,hv,adj]
    rw [eq]
    exact (masked_rank ..).trans (ho (pos v) (by simp [pos,hv]))

/-- Order the fibers consecutively in quotient order. At a cut through one fiber,
the quotient cut after that fiber accounts for all edges into later fibers.
One rectangle accounts for earlier fibers seeing the unfinished fiber. -/
theorem width_of_substitution {n q p w : ℕ} (G : SimpleGraph (Fin n)) (Q : SimpleGraph (Fin q))
    (group : Fin n → Fin q)
    (between : ∀ x y, group x ≠ group y → (G.Adj x y ↔ Q.Adj (group x) (group y)))
    (quotient : WidthAtMost Q p)
    (within : ∀ b {m : ℕ} (f : Fin m ↪ Fin n), (∀ i, group (f i) = b) → WidthAtMost (G.comap f) w) :
    WidthAtMost G (p+w+1) := by
  classical
  obtain ⟨qo,hq⟩ := quotient
  choose pos unique small using fun b => fiber_order G group b (within b)
  let block (x : Fin n) := qo.symm (group x)
  let key (x : Fin n) := toLex (block x,pos (group x) x)
  have inject : Function.Injective key := by
    intro x y eq
    have eqp := congrArg ofLex eq
    have hg : group x = group y := qo.symm.injective (congrArg Prod.fst eqp)
    have hp : pos (group x) x = pos (group y) y := congrArg Prod.snd eqp
    exact unique _ x y rfl hg.symm (by simpa only [← hg] using hp)
  let o := Tuple.sort key
  have increasing : StrictMono (key ∘ o) :=
    (Tuple.monotone_sort key).strictMono_of_injective (inject.comp o.injective)
  refine ⟨o,fun k _ => ?_⟩
  let X := PathCuts.prefixSet o k
  rw [PathCuts.cutRank_eq_prefix]
  change (PathCuts.cutMat G X).rank ≤ _
  by_cases hk : k < n
  case neg =>
    have zero : PathCuts.cutMat G X = 0 := by
      ext x y
      have hy : y ∈ X := Finset.mem_filter.mpr ⟨Finset.mem_univ _,(o.symm y).isLt.trans_le (Nat.le_of_not_gt hk)⟩
      simp [PathCuts.cutMat,hy]
    simp [zero]
  let mid : Fin n := ⟨k,hk⟩
  let v := o mid
  let b := group v
  have left (x : Fin n) : x ∈ X ↔ key x < key v := by
    change x ∈ (Finset.univ.filter _) ↔ _
    simp only [Finset.mem_filter,Finset.mem_univ,true_and]
    change o.symm x < mid ↔ key x < key (o mid)
    have eq := increasing.lt_iff_lt (a := o.symm x) (b := mid)
    simpa only [Function.comp_apply,Equiv.apply_symm_apply] using eq.symm
  have here (x : Fin n) (hx : group x = b) : x ∈ X ↔ pos b x < pos b v := by
    rw [left,Prod.Lex.toLex_lt_toLex]
    simp [block,hx,b]
  have prior (x : Fin n) (hx : x ∈ X) : block x ≤ block v :=
    (Prod.Lex.toLex_lt_toLex'.mp ((left x).mp hx)).1
  have later (y : Fin n) (hy : y ∉ X) : block v ≤ block y :=
    (Prod.Lex.toLex_le_toLex'.mp (le_of_not_gt (fun e => hy ((left y).mpr e)))).1
  let t := (block v).val + 1
  let Y := PathCuts.prefixSet qo t
  let A := masked (PathCuts.cutMat Q Y) group (fun x => x ∈ X) (fun y => y ∉ X)
  let B := innerCut G group b (pos b) (pos b v)
  let u (x : Fin n) : ZMod 2 := if x ∈ X ∧ Q.Adj (group x) b then 1 else 0
  let z (y : Fin n) : ZMod 2 := if y ∉ X ∧ group y = b then 1 else 0
  let C := vecMulVec u z
  have inY (x : Fin n) : group x ∈ Y ↔ block x ≤ block v := by
    simp [Y,PathCuts.prefixSet,t,block]
  have inner (x y : Fin n) : B x y =
      (if x ∈ X ∧ y ∉ X ∧ group x = b ∧ group y = b ∧ G.Adj x y then 1 else 0) := by
    by_cases hx : group x = b <;> by_cases hy : group y = b
    all_goals try solve | simp [B,innerCut,hx,hy]
    simp [B,innerCut,hx,hy,here x hx,here y hy]
  have eq : PathCuts.cutMat G X = A + B + C := by
    ext x y
    simp only [Matrix.add_apply,inner]
    by_cases hx : x ∈ X <;> by_cases hy : y ∈ X
    all_goals try solve | simp [A,C,masked,PathCuts.cutMat,u,z,vecMulVec,hx,hy]
    have hX := (inY x).mpr (prior x hx)
    by_cases gy : group y = b
    · have hY : group y ∈ Y := (inY y).mpr (by simp [block,gy,b])
      by_cases gx : group x = b
      · simp [A,C,masked,PathCuts.cutMat,u,z,vecMulVec,hx,hy,gx,gy,show b ∈ Y from gy ▸ hY]
      · have diff : group x ≠ group y := fun e => gx (e.trans gy)
        simp [A,C,masked,PathCuts.cutMat,u,z,vecMulVec,hx,hy,gx,gy,show b ∈ Y from gy ▸ hY,between x y diff]
    · have hY : group y ∉ Y := fun h => gy (qo.symm.injective (le_antisymm ((inY y).mp h) (later y hy)))
      have diff : group x ≠ group y := fun e => hY (e ▸ hX)
      simp [A,C,masked,PathCuts.cutMat,u,z,vecMulVec,hx,hy,gy,hX,hY,between x y diff]
  have ha : A.rank ≤ p := by
    apply (masked_rank ..).trans
    rw [← PathCuts.cutRank_eq_prefix]
    exact hq t (block v).isLt
  have hb : B.rank ≤ w := small b v rfl
  have hc : C.rank ≤ 1 := rank_vecMulVec_le _ _
  rw [eq]
  exact (PathCuts.rank_add_le _ C).trans (Nat.add_le_add
    ((PathCuts.rank_add_le A B).trans (Nat.add_le_add ha hb)) hc)

end SubstitutionLayouts

namespace ThresholdPaths

open SimpleGraph OMA.S_arxiv_2008_00561 LayoutOperations CographLayouts

/-- A path on the first p vertices, followed by alternating leaf/center pairs.
Only its last vertex sees the centers. Each center sees all previous tail vertices. -/
private def forward (p x y : ℕ) : Prop :=
  (y < p ∧ x+1 = y) ∨ (p ≤ y ∧ p ≤ x+1 ∧ y%2 ≠ p%2)

private def state (p n : ℕ) : SimpleGraph (Fin n) :=
  SimpleGraph.fromRel fun x y => x < y ∧ forward p x.val y.val

private theorem ordered {p n : ℕ} {x y : Fin n} (lt : x < y) :
    (state p n).Adj x y ↔ forward p x.val y.val := by
  simp [state,SimpleGraph.fromRel_adj,lt,lt.ne,not_lt_of_ge lt.le]

private def skip (p x : ℕ) := if x ≤ p then x else x+1

private theorem monotone_skip (p : ℕ) : StrictMono (skip p) := by
  intro x y h
  simp only [skip]
  split <;> split <;> omega

/-- Pivot on the first tail pair and delete its center. Its leaf becomes a
new endpoint of the path. -/
private theorem peel (p n : ℕ) (room : p+1 < n) :
    ∃ T, IsPivot (state p n) T ∧ Nonempty (state (p+1) (n-1) ↪g T) := by
  let G := state p n
  let u : Fin n := ⟨p,by omega⟩
  let v : Fin n := ⟨p+1,room⟩
  let f : Fin (n-1) ↪ Fin n := ⟨fun x => ⟨skip p x.val,by have := x.isLt; unfold skip; split <;> omega⟩,
    fun {x y} h => Fin.ext ((monotone_skip p).injective (congrArg Fin.val h))⟩
  have uv : G.Adj u v := (ordered (show u < v from Nat.lt_succ_self p)).mpr (by unfold forward; dsimp [u,v]; omega)
  let T := localComplement (localComplement (localComplement G u) v) u
  have fval (x : Fin (n-1)) : (f x).val = skip p x.val := rfl
  have increasing {x y : Fin (n-1)} (lt : x < y) : f x < f y := monotone_skip p lt
  have skips_center (x : Fin (n-1)) : v ≠ f x := by
    intro eq
    have := congrArg Fin.val eq
    simp only [v,fval,skip] at this
    split at this <;> omega
  have retained (x : Fin (n-1)) (h : x.val ≠ p) : u ≠ f x := by
    intro eq
    have := congrArg Fin.val eq
    simp only [u,fval,skip] at this
    split at this <;> omega
  let common (x : Fin (n-1)) := p < x.val ∧ x.val%2 = p%2
  have leaf (x : Fin (n-1)) (h : x.val ≠ p) : G.Adj u (f x) ↔ common x := by
    by_cases small : x.val < p
    · have lt : f x < u := by change skip p x.val < p; simp [skip,small.le,small]
      rw [G.adj_comm,ordered lt]
      simp only [forward,u,common,fval,skip,if_pos small.le]
      omega
    · have big : p < x.val := by omega
      have lt : u < f x := by change p < skip p x.val; simp [skip,not_le.mpr big]; omega
      rw [ordered lt]
      simp only [forward,u,common,fval,skip,if_neg (not_le.mpr big)]
      omega
  have center (x : Fin (n-1)) (h : x.val ≠ p) : G.Adj v (f x) ↔ common x ∨ x.val+1 = p := by
    by_cases small : x.val < p
    · have lt : f x < v := by change skip p x.val < p+1; simp [skip,small.le]
      rw [G.adj_comm,ordered lt]
      simp only [forward,v,common,fval,skip,if_pos small.le]
      omega
    · have big : p < x.val := by omega
      have lt : v < f x := by change p+1 < skip p x.val; simp [skip,not_le.mpr big,big]
      rw [ordered lt]
      simp only [forward,v,common,fval,skip,if_neg (not_le.mpr big)]
      omega
  have compare (x y : Fin (n-1)) (lt : x < y) : T.Adj (f x) (f y) ↔ (state (p+1) (n-1)).Adj x y := by
    rw [ordered lt]
    have xy : x.val < y.val := lt
    by_cases atx : x.val = p
    · have ex : f x = u := Fin.ext (by simp [fval,atx,u,skip])
      rw [ex,PathCuts.pivot_incident G uv (retained y (by omega)) (skips_center y),center y (by omega)]
      unfold common forward
      omega
    by_cases aty : y.val = p
    · have ey : f y = u := Fin.ext (by simp [fval,aty,u,skip])
      rw [ey,T.adj_comm,PathCuts.pivot_incident G uv (retained x atx) (skips_center x),center x atx]
      unfold common forward
      omega
    rw [PathCuts.pivot_outside G uv (retained x atx) (retained y aty) (skips_center x) (skips_center y) (increasing lt).ne,
      leaf x atx,leaf y aty,center x atx,center y aty,ordered (increasing lt)]
    simp only [fval,skip,forward,common]
    split <;> split <;> split <;> omega
  refine ⟨T,⟨u,v,uv,rfl⟩,⟨⟨f,fun {x y} => ?_⟩⟩⟩
  rcases lt_trichotomy x y with lt | rfl | gt
  · exact compare x y lt
  · simp
  · exact (T.adj_comm _ _).trans ((compare y x gt).trans ((state _ _).adj_comm _ _))

/-- Successive pivots turn every remaining pair into one more path vertex. -/
private theorem grow (m p : ℕ) : HasPathPivotMinor (state p (p+2*m)) (p+m) := by
  induction m generalizing p with
  | zero =>
    simp only [Nat.mul_zero,Nat.add_zero]
    refine ⟨_,.refl,Function.Embedding.refl _,fun i j => ?_⟩
    change (state p p).Adj i j ↔ _
    rcases lt_trichotomy i j with lt | rfl | gt
    · rw [ordered lt]; simp [forward,j.isLt]; omega
    · simp
    · rw [(state p p).adj_comm,ordered gt]; simp [forward,i.isLt]; omega
  | succ m ih =>
    obtain ⟨T,step,⟨f⟩⟩ := peel p (p+2*(m+1)) (by omega)
    have h : HasPathPivotMinor (state (p+1) (p+2*(m+1)-1)) (p+(m+1)) := by
      rw [show p+2*(m+1)-1 = p+1+2*m by omega,show p+(m+1) = p+1+m by omega]
      exact ih (p+1)
    obtain ⟨R,steps,witness⟩ := PathCuts.hasPath_of_induced f h
    exact ⟨R,steps.head step,witness⟩

/-- The alternating threshold graph on 2m+1 vertices contains a path on
m+1 vertices as a pivot-minor. -/
theorem threshold_path (m : ℕ) : HasPathPivotMinor (threshold (1+2*m)) (1+m) := by
  have eq : threshold (1+2*m) = state 1 (1+2*m) := by
    ext x y
    have increasing (i j : Fin (1+2*m)) (lt : i < j) : (threshold _).Adj i j ↔ (state 1 _).Adj i j := by
      rw [threshold_adj,ordered lt,max_eq_right (show i.val ≤ j.val from lt.le)]
      unfold forward
      have less : i.val < j.val := lt
      omega
    rcases lt_trichotomy x y with lt | rfl | gt
    · exact increasing x y lt
    · simp
    · exact ((threshold _).adj_comm _ _).trans ((increasing y x gt).trans ((state _ _).adj_comm _ _))
  rw [eq]
  exact grow m 1

end ThresholdPaths

namespace LayoutOperations

open SimpleGraph OMA.S_arxiv_2008_00561

theorem WidthAtMost.mono {n u v : ℕ} {G : SimpleGraph (Fin n)} (h : WidthAtMost G u)
    (le : u ≤ v) : WidthAtMost G v := by
  obtain ⟨o,ho⟩ := h
  exact ⟨o,fun k hk => (ho k hk).trans le⟩

end LayoutOperations

namespace PrimeQuotients

open SimpleGraph OMA.S_arxiv_2008_00561 LayoutOperations CographLayouts

private def PrimeWidth {n : ℕ} (G : SimpleGraph (Fin n)) (p : ℕ) : Prop :=
  ∀ {a : ℕ} (H : SimpleGraph (Fin a)), (H ↪g G) → IsPrime H → WidthAtMost H p

private theorem PrimeWidth.induced {a n p : ℕ} {S : SimpleGraph (Fin a)} {G : SimpleGraph (Fin n)}
    (h : PrimeWidth G p) (f : S ↪g G) : PrimeWidth S p :=
  fun H g prime => h H (g.trans f) prime

/-- In a connected graph every proper fiber has a common neighbor outside it. -/
private theorem outside_fiber {n q : ℕ} {G : SimpleGraph (Fin n)} (P : Partition G q)
    (hq : 2 ≤ q) (conn : G.Connected) (b : Fin q) : ∃ r, P.group r ≠ b ∧
      ∀ x, P.group x = b → G.Adj r x := by
  let : Nontrivial (Fin q) := Fin.nontrivial_iff_two_le.mpr hq
  obtain ⟨c,ne⟩ := exists_ne b
  obtain ⟨x,r,_,hx,hr,edge⟩ := boundary (conn (P.rep b) (P.rep c)) (fun v => P.group v = b)
    (P.section_eq b) (by simpa only [P.section_eq] using ne)
  refine ⟨r,hr,fun y hy => ?_⟩
  have rx := (P.between r x (fun e => hr (e.trans hx))).mp edge.symm
  apply (P.between r y (fun e => hr (e.trans hy))).mpr
  simpa only [hx,hy] using rx

/-- A bound for the prime induced subgraphs in both orientations gives a width
bound for every graph excluding an alternating threshold graph. -/
private theorem threshold_prime_bound (t p : ℕ) {n : ℕ} (G : SimpleGraph (Fin n))
    (prime : PrimeWidth G p) (opp : PrimeWidth Gᶜ p) (ex : IsEmpty (threshold t ↪g G)) :
    WidthAtMost G (t*(p+2)) := by
  induction t generalizing n with
  | zero =>
    exact (ex.false ⟨⟨Fin.elim0,fun {i} => i.elim0⟩,fun {i} => i.elim0⟩).elim
  | succ t ih =>
    apply of_hereditary_connected
      (fun K => PrimeWidth K p ∧ PrimeWidth Kᶜ p ∧ IsEmpty (threshold (t+1) ↪g K)) _ _ G
      ⟨prime,opp,ex⟩
    · intro a b S T f h
      exact ⟨PrimeWidth.induced h.1 f,PrimeWidth.induced h.2.1 (Embedding.complEquiv f),⟨fun g => h.2.2.false (g.trans f)⟩⟩
    · intro m H conn ⟨primeH,oppH,absent⟩
      by_cases small : m ≤ 1
      · refine ⟨Equiv.refl _,fun j _ => ?_⟩
        unfold cutRank
        apply Matrix.rank_le_width _ |>.trans
        simp only [Nat.succ_mul]
        omega
      obtain ⟨q,hq,P,hP⟩ := exists_prime_partition H (by omega)
      have boundQ := primeH _ (Embedding.comap P.rep H) hP
      have fibers (b : Fin q) {a : ℕ} (f : Fin a ↪ Fin m) (fiber : ∀ i, P.group (f i) = b) :
          WidthAtMost (H.comap f) (t*(p+2)+1) := by
        let K := H.comap f
        let g : K ↪g H := Embedding.comap f H
        let g' : Kᶜ ↪g Hᶜ := Embedding.complEquiv g
        obtain ⟨r,out,all⟩ := outside_fiber P hq conn b
        apply width_of_complement
        apply ih Kᶜ (PrimeWidth.induced oppH g') (by rw [compl_compl]; exact PrimeWidth.induced primeH g)
        refine ⟨fun copy => absent.false (extend_threshold H (copy.trans g') r (fun i => ?_)).some⟩
        have edge := all (f (copy i)) (fiber _)
        exact ⟨edge.ne,fun miss => miss.2 edge⟩
      have bound := SubstitutionLayouts.width_of_substitution H (H.comap P.rep) P.group P.between boundQ fibers
      apply bound.mono
      rw [Nat.succ_mul]
      omega

/-- For a fixed positive path order, a uniform width bound p on the prime
induced subgraphs of a host extends to the host. -/
theorem path_bound_of_prime_induced {k p n : ℕ} (pos : 0 < k) (G : SimpleGraph (Fin n))
    (hn : ¬ HasPathPivotMinor G k)
    (h : ∀ {a : ℕ} (H : SimpleGraph (Fin a)), (H ↪g G) → IsPrime H → WidthAtMost H p) :
    WidthAtMost G ((2*k-1)*(p+3)) := by
  have opp : PrimeWidth Gᶜ (p+1) := by
    intro a K f prime
    have g : Kᶜ ↪g G := by simpa only [compl_compl] using Embedding.complEquiv f
    exact width_of_complement (h _ g (prime_compl prime))
  obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero pos.ne'
  have ex : IsEmpty (threshold (1+2*m) ↪g G) := ⟨fun f =>
    hn (by simpa only [Nat.add_comm 1 m] using PathCuts.hasPath_of_induced f (ThresholdPaths.threshold_path m))⟩
  have yes : PrimeWidth G (p+1) := fun H f hp => (h H f hp).mono (Nat.le_succ p)
  convert threshold_prime_bound (1+2*m) (p+1) G yes opp ex using 1
  congr 1
  omega

end PrimeQuotients

theorem OMA.solution : OMA.R_arxiv_2008_00561_R1.H3 := by
  intro k hk p n G ex bound
  apply PrimeQuotients.path_bound_of_prime_induced (by omega) G ex
  intro a K f prime
  exact bound a K f (fun path => ex (PathCuts.hasPath_of_induced f path)) prime
