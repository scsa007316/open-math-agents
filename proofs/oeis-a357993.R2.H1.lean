import OMAReductions.R_oeis_a357993_R2
open Set (InjOn)
open Nat (card_Ioc count exists_eq_succ_of_ne_zero le_of_lt_succ log log_lt_of_lt_pow' log_mono_right nth zero_lt_succ)
open Finset

-- The canonical selector here is the binary-weight recursion used in the
-- OEIS A357961 statement. Its agreement with the rank definition of the
-- present target is proved below in HammingSelectorRule.selector_rule.
namespace DyadicSelector

/-- The Hamming weight of `m` (A000120). -/
def weight (m : ℕ) : ℕ := (Nat.digits 2 m).sum

/-- The next term after the list `l` of previous terms (newest first). -/
noncomputable def next (l : List ℕ) : ℕ :=
  nth (fun m => 0 < m ∧ m ∉ l) (weight (l.headD 0) - 1)

/-- `terms k = [a(k+1), ..., a(1)]`. -/
noncomputable def terms : ℕ → List ℕ
  | 0 => [1]
  | k + 1 => next (terms k) :: terms k

/-- A357961(n) for `n ≥ 1`. -/
noncomputable def a (n : ℕ) : ℕ := (terms (n - 1)).headD 0

end DyadicSelector

namespace HammingFrontier
open DyadicSelector

theorem weight_step {m : ℕ} (hm : 0 < m) : weight m = m % 2 + weight (m / 2) := by
  simp only [weight, Nat.digits_of_two_le_of_pos (by decide : 2 ≤ 2) hm, List.sum_cons]

theorem pow_weight_le (m : ℕ) : 2 ^ weight m ≤ m + 1 := by
  induction m using Nat.strong_induction_on with
  | h m ih =>
    by_cases hm : m = 0
    · simp [hm, weight]
    have h := ih (m / 2) (Nat.div_lt_self (by omega) (by decide))
    rw [weight_step (by omega)]
    rcases (by omega : m % 2 = 0 ∨ m % 2 = 1) with he | ho
    · simp only [he, zero_add]
      omega
    · simp only [ho, pow_add, pow_one]
      omega

theorem weight_pos {m : ℕ} (hm : 0 < m) : 0 < weight m := by
  induction m using Nat.strong_induction_on with
  | h m ih =>
    rw [weight_step hm]
    by_cases he : m % 2 = 0
    · have h := ih (m / 2) (Nat.div_lt_self hm (by decide)) (by omega)
      omega
    · omega

theorem unused_infinite (l : List ℕ) : (Set.ofPred (fun m : ℕ => 0 < m ∧ m ∉ l)).Infinite := by
  classical
  have h : (({0} : Set ℕ) ∪ (↑l.toFinset : Set ℕ)).Finite := (Set.finite_singleton 0).union l.toFinset.finite_toSet
  apply h.infinite_compl.mono
  intro m hm
  simp only [Set.mem_compl_iff, Set.mem_union, Set.mem_singleton_iff, mem_coe,
    List.mem_toFinset, not_or] at hm
  exact ⟨Nat.pos_of_ne_zero hm.1, hm.2⟩

theorem next_mem_unused (l : List ℕ) : 0 < next l ∧ next l ∉ l :=
  Nat.nth_mem_of_infinite (unused_infinite l) _

theorem repeat_length (k : ℕ) : (terms k).length = k + 1 := by
  induction k with
  | zero => rfl
  | succ k ih => simp [terms, ih, Nat.add_assoc]

theorem a_pos (n : ℕ) : 0 < a n := by
  unfold a
  cases n - 1 with
  | zero => decide
  | succ k => exact (next_mem_unused _).1

theorem next_le (l : List ℕ) (hw : 0 < weight (l.headD 0)) : next l ≤ l.length + weight (l.headD 0) := by
  classical
  let p : ℕ → Prop := fun m => 0 < m ∧ m ∉ l
  let B := l.length + weight (l.headD 0) + 1
  have hbad : ((range B).filter (fun x => ¬ p x)) ⊆ (0 :: l).toFinset := by
    intro x hx
    have h := (mem_filter.1 hx).2
    by_cases h0 : x = 0
    · simp [h0]
    · have : x ∈ l := by simpa [p, Nat.pos_of_ne_zero h0] using h
      simp [this]
  have hb := (card_le_card hbad).trans (0 :: l).toFinset_card_le
  have hc := (range B).card_filter_add_card_filter_not p
  rw [card_range] at hc
  simp only [List.length_cons] at hb
  have hn : weight (l.headD 0) - 1 < count p B := by
    rw [Nat.count_eq_card_filter_range]
    change weight (l.headD 0) - 1 < ((range B).filter p).card
    dsimp [B] at *
    omega
  exact le_of_lt_succ (Nat.nth_lt_of_lt_count hn)

theorem a_succ_le {n : ℕ} (hn : 0 < n) : a (n + 1) ≤ n + weight (a n) := by
  obtain ⟨k,rfl⟩ := exists_eq_succ_of_ne_zero hn.ne'
  have hw := weight_pos (a_pos (k + 1))
  change 0 < weight ((terms k).headD 0) at hw
  simpa [a, terms, repeat_length] using next_le (terms k) hw

theorem displacement {n : ℕ} (hn : 0 < n) : a n ≤ n + log 2 n := by
  induction n, hn using Nat.le_induction with
  | base => decide
  | succ n hn ih =>
    have hlog := Nat.log_lt_self 2 (by omega : n ≠ 0)
    have hwt := Nat.le_log_of_pow_le Nat.one_lt_two (pow_weight_le (a n))
    have hmono : log 2 (a n + 1) ≤ log 2 (n * 2) := log_mono_right (by omega)
    rw [Nat.log_mul_base Nat.one_lt_two (by omega)] at hmono
    have hs := a_succ_le (by omega : 0 < n)
    have hmono' : log 2 n ≤ log 2 (n + 1) := log_mono_right (Nat.le_succ n)
    omega

theorem earlier_mem {i j : ℕ} (h : i ≤ j) : a (i + 1) ∈ terms j := by
  induction j with
  | zero =>
    obtain rfl : i = 0 := by omega
    decide
  | succ j ih =>
    by_cases he : i = j + 1
    · subst i; simp [a, terms]
    · exact List.mem_cons_of_mem _ (ih (by omega))

theorem injective_positive : InjOn a (Set.Ioi 0) := by
  have hlt : ∀ i j : ℕ, i < j → a (i + 1) ≠ a (j + 1) := by
    intro i j hij
    obtain ⟨k,rfl⟩ := exists_eq_succ_of_ne_zero (by omega : j ≠ 0)
    have hbefore := earlier_mem (by omega : i ≤ k)
    intro heq
    rw [heq] at hbefore
    exact (next_mem_unused (terms k)).2 hbefore
  intro x hx y hy heq
  obtain ⟨i,rfl⟩ := exists_eq_succ_of_ne_zero (Set.mem_Ioi.1 hx).ne'
  obtain ⟨j,rfl⟩ := exists_eq_succ_of_ne_zero (Set.mem_Ioi.1 hy).ne'
  rcases lt_trichotomy i j with hl | he | hg
  · exact (hlt _ _ hl heq).elim
  · rw [he]
  · exact (hlt _ _ hg heq.symm).elim

/-- Any edge escaping the positive prefix `[1,N]` starts in its last `log₂ N`
positions, so there are at most `log₂ N` outgoing edges. -/
theorem escaping_edges (N : ℕ) :
    ((Finset.Icc 1 N).filter (fun i => N < a i)).card ≤ log 2 N := by
  classical
  have hs : ((Finset.Icc 1 N).filter (fun i => N < a i)) ⊆ Finset.Ioc (N - log 2 N) N := by
    intro i hi
    rcases mem_filter.1 hi with ⟨hi, he⟩
    obtain ⟨hi₁,hi₂⟩ := mem_Icc.1 hi
    have hb := displacement (by omega : 0 < i)
    have hm := log_mono_right (b := 2) hi₂
    exact mem_Ioc.2 ⟨by omega,hi₂⟩
  have hc := card_le_card hs
  rw [card_Ioc] at hc
  omega


end HammingFrontier

namespace HammingFrontier
open DyadicSelector

theorem weight_twice (n : ℕ) : weight (2*n) = weight n := by
  by_cases hn : n = 0
  · simp [hn]
  · rw [weight_step (by omega)]
    simp

theorem weight_twice_add_one (n : ℕ) : weight (2*n + 1) = 1 + weight n := by
  rw [weight_step (by omega)]
  simp [show (2 * n + 1) / 2 = n by omega]

theorem weight_scale (k n : ℕ) : weight (2^k*n) = weight n := by
  induction k with
  | zero => simp
  | succ k ih => simpa [pow_succ', Nat.mul_assoc, weight_twice] using ih

theorem weight_pow (k : ℕ) : weight (2^k) = 1 := by
  simpa [show weight 1 = 1 by decide] using weight_scale k 1

theorem weight_pow_pair {i j : ℕ} (h : i < j) : weight (2^j + 2^i) = 2 := by
  obtain ⟨k,hk⟩ := Nat.exists_eq_add_of_le h
  have hj : j = i + k + 1 := by omega
  rw [hj, pow_succ, pow_add, show 2^i * 2^k * 2 + 2^i = 2^i * (2 * 2^k + 1) by ring,
    weight_scale, weight_twice_add_one, weight_pow]


end HammingFrontier

namespace HammingThinCuts
open HammingFrontier DyadicSelector

theorem weight_high_bit (m x : ℕ) (hx : x < 2^m) : weight (2^m+x) = 1+weight x := by
  induction m generalizing x with
  | zero =>
    obtain rfl : x = 0 := by simpa using hx
    decide
  | succ m ih =>
    rw [pow_succ'] at hx ⊢
    have hq : x/2 < 2^m := by omega
    rcases (by omega : x%2 = 0 ∨ x%2 = 1) with h₀ | h₁
    · have he : x = 2*(x/2) := by omega
      conv_lhs => rw [he,← Nat.mul_add,weight_twice]
      rw [ih _ hq]
      conv_rhs => rw [he,weight_twice]
    · have he : x = 2*(x/2)+1 := by omega
      have he' : 2*2^m+x = 2*(2^m+x/2)+1 := by omega
      rw [he',weight_twice_add_one,ih _ hq]
      conv_rhs => rw [he,weight_twice_add_one]

/-- At time `N`, at most `log₂ N` positive values below the cut have not appeared. -/
theorem holes_bound (N : ℕ) :
    ((Finset.Icc 1 N) \ (Finset.Icc 1 N).image a).card ≤ log 2 N := by
  classical
  let I := Finset.Icc 1 N
  have hinj : InjOn a (I : Set ℕ) :=
    injective_positive.mono (fun i hi => (mem_Icc.1 hi).1)
  have he : I.card = (I.image a).card := (card_image_of_injOn hinj).symm
  have hs : I.image a \ I ⊆ (I.filter (fun i => N < a i)).image a := by
    intro x hx
    obtain ⟨him,hout⟩ := mem_sdiff.1 hx
    obtain ⟨i,hi,rfl⟩ := mem_image.1 him
    have hgt : N < a i := by
      by_contra! h
      exact hout (mem_Icc.2 ⟨a_pos i,h⟩)
    exact mem_image.2 ⟨i,mem_filter.2 ⟨hi,hgt⟩,rfl⟩
  change (I \ I.image a).card ≤ _
  rw [card_sdiff_comm he]
  exact (card_le_card hs).trans (card_image_le.trans (escaping_edges N))

theorem square_lt_dyadic {m : ℕ} (hm : 7 ≤ m) : (m+3)^2 < 2^m := by
  induction m,hm using Nat.le_induction with
  | base => decide
  | succ m hm ih => rw [show 2^(m+1) = 2^m*2 from pow_succ ..]; nlinarith

/-- Beyond `X`, only previously missing values can fall at or below `X`. -/
theorem delayed_count (X L : ℕ) :
    ((Finset.Ioc X (X+L)).filter (fun i => a i ≤ X)).card ≤ log 2 X := by
  classical
  let B := (Finset.Ioc X (X+L)).filter (fun i => a i ≤ X)
  have hinj : InjOn a (B : Set ℕ) := by
    apply injective_positive.mono
    intro i hi
    have hp := (mem_Ioc.1 (mem_filter.1 hi).1).1
    exact Set.mem_Ioi.2 (by omega)
  have hs : B.image a ⊆ (Finset.Icc 1 X) \ (Finset.Icc 1 X).image a := by
    intro x hx
    obtain ⟨i,hi,rfl⟩ := mem_image.1 hx
    obtain ⟨hi',hsmall⟩ := mem_filter.1 hi
    have hil := (mem_Ioc.1 hi').1
    refine mem_sdiff.2 ⟨mem_Icc.2 ⟨a_pos i,hsmall⟩,?_⟩
    rintro hin
    obtain ⟨j,hj,he⟩ := mem_image.1 hin
    obtain ⟨hj₁,hj₂⟩ := mem_Icc.1 hj
    have eq := injective_positive hj₁ (Set.mem_Ioi.2 (by omega : 0 < i)) he
    omega
  change B.card ≤ _
  rw [← card_image_of_injOn hinj]
  exact (card_le_card hs).trans (holes_bound X)

/-- In one of `m+1` consecutive blocks after `2^m`, every output is above `2^m`. -/
theorem fresh_block (m W : ℕ) : ∃ j, j ≤ m ∧
    ∀ i, 2^m+j*W < i → i ≤ 2^m+(j+1)*W → 2^m < a i := by
  classical
  let X := 2^m
  let L := (m+1)*W
  let B := (Finset.Ioc X (X+L)).filter (fun i => a i ≤ X)
  let block := fun i : ℕ => (i-X-1)/W
  have hcard : B.card ≤ m := by simpa [B,X,L,Nat.log_pow Nat.one_lt_two] using delayed_count X L
  have not_sub : ¬ range (m+1) ⊆ B.image block := by
    intro h
    have h' := (card_le_card h).trans card_image_le
    rw [card_range] at h'
    omega
  obtain ⟨j,hj,hfree⟩ := not_subset.1 not_sub
  have hj' := mem_range.1 hj
  refine ⟨j,by omega,?_⟩
  intro i hlo hhi
  change X+j*W < i at hlo
  change i ≤ X+(j+1)*W at hhi
  by_contra! hbad
  have hupper : (j+1)*W ≤ L := Nat.mul_le_mul_right W (by omega)
  exact hfree (mem_image.2 ⟨i,mem_filter.2 ⟨mem_Ioc.2 ⟨by omega,by omega⟩,hbad⟩,
    Nat.div_eq_of_lt_le (by omega) (by omega)⟩)

/-- At every large dyadic scale, some nearby cut has only twice-logarithmic
possible escape positions. The position-wise conclusion is stronger than the
corresponding cardinal bound. -/
theorem thin_cut {m : ℕ} (hm : 7 ≤ m) :
    ∃ N : ℕ, 2^m < N ∧ N ≤ 2^m+(m+1)*(m+2) ∧
      ∀ i : ℕ, 0 < i → i ≤ N → N < a i → N - log 2 ((m+3)^2) < i := by
  let X := 2^m
  let W := m+2
  obtain ⟨j,hj,hfresh⟩ := fresh_block m W
  let N := X+(j+1)*W
  have hN_eq : N = X+j*W+W := by simp [N,Nat.add_mul,Nat.add_assoc]
  have hNW : N ≤ X+(m+1)*W := Nat.add_le_add_left (Nat.mul_le_mul_right W (by omega)) _
  have hsq := square_lt_dyadic hm
  have hwindow : (m+1)*W + m+1 ≤ (m+3)^2 := by dsimp [W]; nlinarith
  have hNpos : X < N := by dsimp [W] at hN_eq; omega
  refine ⟨N,hNpos,hNW,?_⟩
  intro i hip hiN hai
  have hNpow : N < 2^(m+1) := by
    rw [show 2^(m+1)=X+X by simp [X,pow_succ,Nat.mul_two]]
    change (m+3)^2 < X at hsq
    omega
  have hlog : log 2 i ≤ m := by
    have hl := Nat.log_lt_of_lt_pow hip.ne' (hiN.trans_lt hNpow)
    omega
  have hd := displacement hip
  obtain ⟨t,rfl⟩ := exists_eq_succ_of_ne_zero hip.ne'
  have hW : W = m+2 := rfl
  have hlo : X+j*W < t := by omega
  have htN : t ≤ N := by omega
  have hlow : X < a t := hfresh t hlo htN
  have htp : 0 < t := by omega
  have hdispt := displacement htp
  have hlogt : log 2 t ≤ m := (log_mono_right (Nat.le_succ t)).trans hlog
  let u := a t - X
  have hrep : a t = X+u := by dsimp [u]; omega
  have hu : u+1 ≤ (m+3)^2 := by omega
  have hu' : u < 2^m := by omega
  have hw : weight (a t) = 1+weight u := hrep ▸ weight_high_bit m u hu'
  have smallW := Nat.le_log_of_pow_le Nat.one_lt_two (pow_weight_le u)
  have hlogu := log_mono_right (b := 2) hu
  have hstep := a_succ_le htp
  change N < a (t+1) at hai
  omega

theorem thin_escape_count {m : ℕ} (hm : 7 ≤ m) :
    ∃ N : ℕ, 2^m < N ∧ N ≤ 2^m+(m+1)*(m+2) ∧
      ((Finset.Icc 1 N).filter (fun i => N < a i)).card ≤ log 2 ((m+3)^2) := by
  obtain ⟨N,hn,hr,h⟩ := thin_cut hm
  refine ⟨N,hn,hr,?_⟩
  have hs : ((Finset.Icc 1 N).filter (fun i => N < a i)) ⊆ Finset.Ioc (N-log 2 ((m+3)^2)) N := by
    intro i hi
    obtain ⟨hi,he⟩ := mem_filter.1 hi
    obtain ⟨hp,hle⟩ := mem_Icc.1 hi
    exact mem_Ioc.2 ⟨h i hp hle he,hle⟩
  have hc := card_le_card hs
  rw [card_Ioc] at hc
  omega


end HammingThinCuts

namespace HammingInverseBound
open DyadicSelector HammingFrontier HammingThinCuts

noncomputable def Seen (N : ℕ) : Finset ℕ := (Finset.Icc 1 N).image a

theorem mem_terms_seen {k x : ℕ} (h : x ∈ terms k) : x ∈ Seen (k+1) := by
  induction k with
  | zero =>
    have he : x=1 := by simpa [terms] using h
    exact mem_image.2 ⟨1,by simp,by subst x; rfl⟩
  | succ k ih =>
    rcases List.mem_cons.1 h with he | hm
    · exact mem_image.2 ⟨k+2,mem_Icc.2 ⟨by omega,by omega⟩,he.symm⟩
    · obtain ⟨n,hn,he⟩ := mem_image.1 (ih hm)
      obtain ⟨hl,hr⟩ := mem_Icc.1 hn
      exact mem_image.2 ⟨n,mem_Icc.2 ⟨hl,by omega⟩,he⟩

theorem seen_mono {m n : ℕ} (hm : m ≤ n) : Seen m ⊆ Seen n := by
  apply image_subset_image
  intro x hx
  have h := mem_Icc.1 hx
  exact mem_Icc.2 ⟨h.1,h.2.trans hm⟩

theorem bounded_next {T : Finset ℕ} {B U n : ℕ} (hT : T ⊆ Finset.Icc 1 B)
    (hMiss : Disjoint T (Seen U)) (hn : 0 < n) (hnU : n ≤ U) (hw : weight (a n) ≤ T.card) : a (n+1) ≤ B := by
  classical
  obtain ⟨k,rfl⟩ := exists_eq_succ_of_ne_zero hn.ne'
  let p := fun m : ℕ => 0 < m ∧ m ∉ terms k
  have hs : T ⊆ (range (B+1)).filter p := by
    intro x hx
    obtain ⟨hl,hr⟩ := mem_Icc.1 (hT hx)
    refine mem_filter.2 ⟨mem_range.2 (by omega),hl,?_⟩
    intro hm
    exact (disjoint_left.1 hMiss) hx (seen_mono hnU (mem_terms_seen hm))
  have hc : T.card ≤ count p (B+1) := by
    rw [Nat.count_eq_card_filter_range]; exact card_le_card hs
  have hwp := weight_pos (a_pos (k+1))
  change weight (a (k+1)) ≤ T.card at hw
  have hlt : weight (a (k+1)) - 1 < count p (B+1) := by omega
  exact le_of_lt_succ (Nat.nth_lt_of_lt_count hlt)


end HammingInverseBound

namespace HammingLinearInverse
open HammingFrontier HammingThinCuts HammingInverseBound DyadicSelector

noncomputable def oldHoles (A B : ℕ) := Finset.Icc 1 A \ Seen B
noncomputable def holes (A : ℕ) := oldHoles A A
def width (m : ℕ) := log 2 ((m+3)^2)

def ThinAt (m A : ℕ) := 2^m < A ∧ A ≤ 2^m+(m+1)*(m+2) ∧ (holes A).card ≤ width m

theorem holes_le_crossing (N : ℕ) : (holes N).card ≤ ((Finset.Icc 1 N).filter (fun i => N < a i)).card := by
  classical
  let I := Finset.Icc 1 N
  have hinj : InjOn a (I : Set ℕ) := injective_positive.mono (fun i hi => (mem_Icc.1 hi).1)
  have he : I.card = (I.image a).card := (card_image_of_injOn hinj).symm
  have hs : I.image a \ I ⊆ (I.filter (fun i => N < a i)).image a := by
    intro x hx
    obtain ⟨hh,ho⟩ := mem_sdiff.1 hx
    obtain ⟨i,hi,rfl⟩ := mem_image.1 hh
    have hg : N < a i := by
      by_contra! h
      exact ho (mem_Icc.2 ⟨a_pos i,h⟩)
    exact mem_image.2 ⟨i,mem_filter.2 ⟨hi,hg⟩,rfl⟩
  change (I \ I.image a).card ≤ _
  rw [card_sdiff_comm he]
  exact (card_le_card hs).trans card_image_le

theorem exists_thin {m : ℕ} (hm : 7 ≤ m) : ∃ A, ThinAt m A := by
  obtain ⟨A,hl,hu,hc⟩ := thin_escape_count hm
  exact ⟨A,hl,hu,(holes_le_crossing A).trans hc⟩

/-- If more fresh, two-bit-or-lighter candidate values exist than both cuts
have holes together, at most one old value can survive unchosen. -/
theorem thin_transfer {A B : ℕ} (C : Finset ℕ) (hC : C ⊆ Finset.Icc 1 B)
    (hnew : Disjoint C (Seen A)) (hlight : ∀ x ∈ C, weight x ≤ 2)
    (hmany : (holes A).card + (holes B).card < C.card) : (oldHoles A B).card ≤ 1 := by
  classical
  by_contra! htwo
  let T := oldHoles A B
  let J := (Finset.Ioc A B).filter (fun i => a i ∈ C)
  have hT : T ⊆ Finset.Icc 1 A := sdiff_subset
  have hTdis : Disjoint T (Seen B) := sdiff_disjoint
  have counted : C ∩ Seen B ⊆ J.image a := by
    intro x hx
    obtain ⟨hc,hv⟩ := mem_inter.1 hx
    obtain ⟨i,hi,rfl⟩ := mem_image.1 hv
    obtain ⟨hp,hib⟩ := mem_Icc.1 hi
    have ha : A < i := by
      by_contra! h
      exact disjoint_left.1 hnew hc (mem_image.2 ⟨i,mem_Icc.2 ⟨hp,h⟩,rfl⟩)
    exact mem_image.2 ⟨i,mem_filter.2 ⟨mem_Ioc.2 ⟨ha,hib⟩,hc⟩,rfl⟩
  let f := fun n : ℕ => a (n+1)
  have hinj : Function.Injective f := by
    intro i j he
    have h := injective_positive (Set.mem_Ioi.2 (zero_lt_succ i)) (Set.mem_Ioi.2 (zero_lt_succ j)) he
    omega
  have hs : J.image f ⊆ holes A := by
    intro x hx
    obtain ⟨i,hi,rfl⟩ := mem_image.1 hx
    obtain ⟨hidx,hci⟩ := mem_filter.1 hi
    obtain ⟨hai,hib⟩ := mem_Ioc.1 hidx
    have hw := (hlight _ hci).trans (show 2 ≤ T.card from htwo)
    have hv := bounded_next hT hTdis (by omega : 0 < i) hib hw
    apply mem_sdiff.2
    refine ⟨mem_Icc.2 ⟨a_pos _,hv⟩,?_⟩
    intro hold
    obtain ⟨j,hj,he⟩ := mem_image.1 hold
    obtain ⟨hp,hjA⟩ := mem_Icc.1 hj
    have he' := injective_positive hp (Set.mem_Ioi.2 (zero_lt_succ i)) he
    omega
  have hcf := (card_le_card counted).trans card_image_le
  have hhA := card_le_card hs
  rw [card_image_of_injective _ hinj] at hhA
  have hrest : C \ Seen B ⊆ holes B := by
    intro x hx
    obtain ⟨hc,hh⟩ := mem_sdiff.1 hx
    exact mem_sdiff.2 ⟨hC hc,hh⟩
  have hhB := card_le_card hrest
  have hall := card_sdiff_add_card_inter C (Seen B)
  omega


theorem quarter_growth {q : ℕ} (hq : 16 ≤ q) : (4*q+7)^2 < 2^(q+1) := by
  induction q,hq using Nat.le_induction with
  | base => decide
  | succ q hq ih =>
    rw [show 2^(q+1+1)=2^(q+1)*2 from pow_succ ..]
    nlinarith

theorem width_quarter {m : ℕ} (hm : 64 ≤ m) : width (m+1) ≤ m/4 := by
  have hq := quarter_growth (by omega : 16 ≤ m/4)
  have hx : (m+1+3)^2 ≤ (4*(m/4)+7)^2 := Nat.pow_le_pow_left (by omega) 2
  have hl := log_lt_of_lt_pow' (by omega : m/4+1 ≠ 0) (hx.trans_lt hq)
  exact le_of_lt_succ hl

theorem thin_limits {m A : ℕ} (hm : 7 ≤ m) (hA : ThinAt m A) :
    A + log 2 A < 2^(m+1) := by
  obtain ⟨hlo,hhi,_⟩ := hA
  have hs := square_lt_dyadic hm
  have hdiff : (m+1)*(m+2)+m < (m+3)^2 := by nlinarith
  have hAd : A < 2^(m+1) := by rw [pow_succ,Nat.mul_two]; omega
  have hlog := log_lt_of_lt_pow' (by omega : m+1 ≠ 0) hAd
  rw [pow_succ,Nat.mul_two]
  omega

theorem max_before {m A i : ℕ} (hm : 7 ≤ m) (hA : ThinAt m A) (hip : 0 < i) (hia : i ≤ A) :
    a i < 2^m+(m+3)^2 := by
  have h := thin_limits hm hA
  have hAd : A < 2^(m+1) := by omega
  have hlog := log_lt_of_lt_pow' (by omega : m+1 ≠ 0) (hia.trans_lt hAd)
  have hd := displacement hip
  have hsum : (m+1)*(m+2)+m < (m+3)^2 := by nlinarith
  have ha := hA.2.1
  omega


end HammingLinearInverse

namespace HammingShortSweep
open HammingFrontier HammingThinCuts HammingInverseBound HammingLinearInverse DyadicSelector

theorem fresh_after (Y h W : ℕ) (hy : log 2 Y ≤ h) : ∃ j, j ≤ h ∧
    ∀ i, Y+j*W < i → i ≤ Y+(j+1)*W → Y < a i := by
  classical
  let L := (h+1)*W
  let B := (Finset.Ioc Y (Y+L)).filter (fun i => a i ≤ Y)
  let block := fun i : ℕ => (i-Y-1)/W
  have hcard : B.card ≤ h := (delayed_count Y L).trans hy
  have hmiss : ¬ range (h+1) ⊆ B.image block := by
    intro hs
    have h' := (card_le_card hs).trans card_image_le
    rw [card_range] at h'; omega
  obtain ⟨j,hj,hfree⟩ := not_subset.1 hmiss
  have hj' := mem_range.1 hj
  refine ⟨j,by omega,?_⟩
  intro i hlo hhi
  by_contra! he
  have hupper : (j+1)*W ≤ L := Nat.mul_le_mul_right W (by omega)
  have hi : i ∈ B := mem_filter.2 ⟨mem_Ioc.2 ⟨by omega,by omega⟩,he⟩
  have hblock : block i = j := Nat.div_eq_of_lt_le (by omega) (by omega)
  exact hfree (mem_image.2 ⟨i,hi,hblock⟩)

/-- A second thin cut can be placed just beyond a two-bit base `2^m+2^b`.
The width is at most one larger than in the one-bit construction. -/
theorem second_cut {m b : ℕ} (hm : 64 ≤ m) (hb : width m < b) (hbm : b < m) :
    ∃ U : ℕ, 2^m+2^b < U ∧ U ≤ 2^m+2^b+(m+1)*(m+2) ∧ U+log 2 U < 2^(m+1) ∧
      (holes U).card ≤ width m+1 := by
  let X := 2^m
  let Y := X+2^b
  let W := m+2
  have hsq : (m+3)^2 < 2^b := (Nat.lt_pow_succ_log_self Nat.one_lt_two _).trans_le
    (Nat.pow_le_pow_right (by decide) hb)
  have hdub : 2^b+2^b ≤ X := by
    calc 2^b+2^b = 2^(b+1) := by rw [pow_succ,Nat.mul_two]
      _ ≤ X := Nat.pow_le_pow_right (by decide) hbm
  have hY : Y < 2^(m+1) := by rw [pow_succ,Nat.mul_two];dsimp [Y,X] at *;omega
  have hlogY : log 2 Y ≤ m := le_of_lt_succ (log_lt_of_lt_pow' (by omega) hY)
  obtain ⟨j,hj,hfresh⟩ := fresh_after Y m W hlogY
  let U := Y+(j+1)*W
  have hUeq : U = Y+j*W+W := by simp [U,Nat.add_mul,Nat.add_assoc]
  have hUu : U ≤ Y+(m+1)*W := Nat.add_le_add_left (Nat.mul_le_mul_right W (by omega)) _
  have hW : W = m+2 := rfl
  have hwindow : (m+1)*W+m+1 ≤ (m+3)^2 := by dsimp [W];nlinarith
  have hYU : Y < U := by omega
  have hUlim : U+m < 2^(m+1) := by
    rw [pow_succ,Nat.mul_two]
    dsimp [Y,X] at hUu hdub;omega
  have hulog : log 2 U ≤ m := le_of_lt_succ (log_lt_of_lt_pow' (by omega) (show U < 2^(m+1) by omega))
  refine ⟨U,hYU,hUu,by omega,?_⟩
  have hboundary : ∀ i : ℕ, 0 < i → i ≤ U → U < a i → U-(width m+1) < i := by
    intro i hip hiU hai
    have hlogi := (log_mono_right (b:=2) hiU).trans hulog
    have hdi := displacement hip
    obtain ⟨t,rfl⟩ := exists_eq_succ_of_ne_zero hip.ne'
    have hlo : Y+j*W < t := by omega
    have htU : t ≤ U := by omega
    have hsmall := hfresh t hlo htU
    have htp : 0 < t := by omega
    have hdt := displacement htp
    have hlt := (log_mono_right (b:=2) htU).trans hulog
    let z := a t-Y
    have hrep : a t = X+(2^b+z) := by dsimp [Y,z] at *;omega
    have hzb : z+1 ≤ (m+3)^2 := by dsimp [z];omega
    have hzm : 2^b+z < 2^m := by change 2^b+z < X;omega
    have hwb := (weight_high_bit b z (by omega))
    have hwm := weight_high_bit m (2^b+z) hzm
    have hw : weight (a t) = 2+weight z := by rw [hrep];change weight (2^m+(2^b+z)) = _;omega
    have hlogz : log 2 (z+1) ≤ width m := log_mono_right hzb
    have hwt := Nat.le_log_of_pow_le Nat.one_lt_two (pow_weight_le z)
    have hs := a_succ_le htp
    change U < a (t+1) at hai
    omega
  have hs : ((Finset.Icc 1 U).filter (fun i => U < a i)) ⊆ Finset.Ioc (U-(width m+1)) U := by
    intro i hi
    obtain ⟨hi',hg⟩ := mem_filter.1 hi
    obtain ⟨hp,hu⟩ := mem_Icc.1 hi'
    exact mem_Ioc.2 ⟨hboundary i hp hu hg,hu⟩
  have hc := (holes_le_crossing U).trans (card_le_card hs)
  rw [card_Ioc] at hc
  omega

end HammingShortSweep

namespace HammingLocalSweep
open HammingFrontier HammingThinCuts HammingInverseBound HammingLinearInverse HammingShortSweep DyadicSelector

def overhead (m : ℕ) := 16*(m+3)^6+(m+1)*(m+2)

/-- A cut with at most one surviving old value can be reached a polynomial
distance in the exponent past the start of the same dyadic band. -/
theorem local_sweep {m : ℕ} (hm : 64 ≤ m) : ∃ A U : ℕ, ThinAt m A ∧ A < U ∧
    U ≤ 2^m+overhead m ∧ U+log 2 U < 2^(m+1) ∧ (oldHoles A U).card ≤ 1 := by
  classical
  obtain ⟨A,hA⟩ := exists_thin (by omega : 7 ≤ m)
  let b := 3*width m+4
  have hmono : width m ≤ width (m+1) := log_mono_right (Nat.pow_le_pow_left (by omega) 2)
  have hq := width_quarter hm
  have hb : width m < b := by dsimp [b];omega
  have hbm : b < m := by dsimp [b];omega
  obtain ⟨U,hlo,hhi,hmax,hw⟩ := second_cut hm hb hbm
  have hpow : 2^b ≤ 16*(m+3)^6 := by
    have hw' : 2^(width m) ≤ (m+3)^2 := Nat.pow_log_le_self _ (by positivity)
    have hh := Nat.pow_le_pow_left hw' 3
    calc 2^b = 16*(2^(width m))^3 := by dsimp [b];rw [pow_add,Nat.mul_comm 3 _,pow_mul];ring
      _ ≤ 16*((m+3)^2)^3 := Nat.mul_le_mul_left _ hh
      _ = 16*(m+3)^6 := by ring
  have hsquare : (m+3)^2 < 2^b := (Nat.lt_pow_succ_log_self Nat.one_lt_two _).trans_le
    (Nat.pow_le_pow_right (by decide) hb)
  have hmargin : (m+1)*(m+2) ≤ (m+3)^2 := by nlinarith
  have ha := hA.2.1
  refine ⟨A,U,hA,by omega,by dsimp [overhead];omega,hmax,?_⟩
  let C := (Finset.Icc (width m+1) b).image (fun e : ℕ => 2^m+2^e)
  have hinfo : ∀ x ∈ C, 2^m+(m+3)^2 < x ∧ x ≤ U ∧ weight x = 2 := by
    intro x hx
    obtain ⟨e,he,rfl⟩ := mem_image.1 hx
    obtain ⟨hel,heu⟩ := mem_Icc.1 he
    have hap : (m+3)^2 < 2^(width m+1) := Nat.lt_pow_succ_log_self Nat.one_lt_two _
    have he1 := Nat.pow_le_pow_right (by decide : 0<2) hel
    have he2 := Nat.pow_le_pow_right (by decide : 0<2) heu
    exact ⟨by omega,by omega,weight_pow_pair (heu.trans_lt hbm)⟩
  have hsize : C.card = b-width m := by
    rw [show C = (Finset.Icc (width m+1) b).image (fun e : ℕ => 2^m+2^e) by rfl,
      card_image_of_injective,Nat.card_Icc]
    · omega
    · intro i j he
      exact (pow_right_strictMono₀ (by decide : 1 < (2:ℕ))).injective (Nat.add_left_cancel he)
  apply thin_transfer (A:=A) (B:=U) C
  · intro x hx
    have h := hinfo _ hx
    exact mem_Icc.2 ⟨(Nat.zero_le _).trans_lt h.1,h.2.1⟩
  · apply disjoint_left.2
    intro x hc hs
    obtain ⟨i,hi,rfl⟩ := mem_image.1 hs
    obtain ⟨hp,hia⟩ := mem_Icc.1 hi
    have hmax' := max_before (by omega) hA hp hia
    have hlarge := (hinfo _ hc).1
    omega
  · intro x hx; exact (hinfo _ hx).2.2.le
  · have hAw := hA.2.2
    dsimp [b] at hsize
    omega

end HammingLocalSweep

namespace HammingFourInverse
open HammingFrontier HammingThinCuts HammingInverseBound HammingLinearInverse HammingLocalSweep DyadicSelector

theorem clear_paired_sweeps {A B C D v P : ℕ} (hAB : A < B) (_hBC : B < C)
    (hCD : C < D) (hold1 : (oldHoles A B).card ≤ 1) (hold2 : (oldHoles C D).card ≤ 1)
    (hbP : B+log 2 B < P) (hPC : P ≤ C) (hwt : weight P = 1)
    (hv : 0 < v) (hvA : v ≤ A) : v ∈ Seen (D+1) := by
  classical
  by_contra hnever
  have v_missing {t : ℕ} (ht : t ≤ D+1) : v ∉ Seen t := fun h => hnever (seen_mono ht h)
  have hvhole : v ∈ oldHoles A B := mem_sdiff.2 ⟨mem_Icc.2 ⟨hv,hvA⟩,v_missing (by omega)⟩
  have p_missing : P ∉ Seen D := by
    intro hpseen
    obtain ⟨i,hi,he⟩ := mem_image.1 hpseen
    obtain ⟨hip,hiD⟩ := mem_Icc.1 hi
    have hiB : B < i := by
      by_contra! hle
      have hdisp := displacement hip
      have hlog := log_mono_right (b:=2) hle
      omega
    have hsing : ({v} : Finset ℕ) ⊆ Finset.Icc 1 v := by simpa using (show 1 ≤ v from hv)
    have hdis : Disjoint ({v} : Finset ℕ) (Seen D) := by simpa using v_missing (show D ≤ D+1 by omega)
    have hw : weight (a i) ≤ ({v} : Finset ℕ).card := by rw [he,hwt];simp
    have hnext := bounded_next hsing hdis hip hiD hw
    have hnew : a (i+1) ∈ oldHoles A B := by
      apply mem_sdiff.2
      refine ⟨mem_Icc.2 ⟨a_pos _,hnext.trans hvA⟩,?_⟩
      intro hh
      obtain ⟨j,hj,hj'⟩ := mem_image.1 hh
      obtain ⟨hjp,hjB⟩ := mem_Icc.1 hj
      have heq := injective_positive hjp (Set.mem_Ioi.2 (zero_lt_succ i)) hj'
      omega
    have eq := card_le_one.1 hold1 _ hnew _ hvhole
    exact hnever (mem_image.2 ⟨i+1,mem_Icc.2 ⟨by omega,by omega⟩,eq⟩)
  have hvhole' : v ∈ oldHoles C D := mem_sdiff.2 ⟨mem_Icc.2 ⟨hv,by omega⟩,v_missing (by omega)⟩
  have hphole : P ∈ oldHoles C D := mem_sdiff.2 ⟨mem_Icc.2 ⟨by omega,hPC⟩,p_missing⟩
  have he := card_le_one.1 hold2 _ hvhole' _ hphole
  omega

/-- All values through a dyadic power occur by the next dyadic power plus
an explicit polynomial in the exponent. -/
theorem dyadic_short_inverse {m v : ℕ} (hm : 64 ≤ m) (hv : 0 < v) (hvm : v ≤ 2^m) :
    ∃ n : ℕ, 0 < n ∧ n ≤ 2^(m+1)+overhead (m+1)+1 ∧ a n = v := by
  obtain ⟨A,B,hA,hAB,_,hBP,h1⟩ := local_sweep hm
  obtain ⟨C,D,hC,hCD,hD,_,h2⟩ := local_sweep (show 64 ≤ m+1 by omega)
  have hPC := hC.1
  have seen := clear_paired_sweeps hAB (by omega : B<C) hCD h1 h2 hBP hPC.le (weight_pow _) hv (hvm.trans hA.1.le)
  obtain ⟨n,hn,he⟩ := mem_image.1 seen
  obtain ⟨hp,hi⟩ := mem_Icc.1 hn
  exact ⟨n,hp,by omega,he⟩


end HammingFourInverse

namespace HammingRankOne
open HammingFrontier HammingInverseBound DyadicSelector

theorem one_bit {x : ℕ} (hx : weight x = 1) : ∃ e : ℕ, x = 2^e := by
  induction x using Nat.strong_induction_on with
  | h x ih =>
    by_cases hz : x=0
    · subst x;simp [weight] at hx
    have hs := weight_step (show 0 < x by omega)
    have hd := Nat.div_lt_self (show 0 < x by omega) (by decide : 1 < 2)
    by_cases he : x%2=0
    · obtain ⟨e,he'⟩ := ih (x/2) hd (by omega)
      exact ⟨e+1,by rw [pow_succ];omega⟩
    · have hmod := Nat.mod_lt x (by decide : 0 < 2)
      by_cases hdiv : x/2=0
      · exact ⟨0,by norm_num;omega⟩
      · have hp := weight_pos (show 0 < x/2 by omega)
        omega

theorem mem_seen_self {i : ℕ} (hi : 0 < i) : a i ∈ Seen i :=
  mem_image.2 ⟨i,mem_Icc.2 ⟨hi,le_rfl⟩,rfl⟩

theorem fresh_at {B i : ℕ} (hi : B < i) : a i ∉ Seen B := by
  intro hs
  obtain ⟨j,hj,he⟩ := mem_image.1 hs
  obtain ⟨hp,hjB⟩ := mem_Icc.1 hj
  have heq := injective_positive hp (Set.mem_Ioi.2 (by omega : 0 < i)) he
  omega

theorem minimum_witness (B : ℕ) : ∃ t : ℕ, 0 < t ∧ t ≤ B+1 ∧ t ∉ Seen B ∧
    ∀ y : ℕ, 0 < y → y < t → y ∈ Seen B := by
  classical
  have hcard : (Seen B).card ≤ B := card_image_le.trans (by simp)
  have hx : ¬ Finset.Icc 1 (B+1) ⊆ Seen B := by
    intro hs
    have h := (card_le_card hs).trans hcard
    simp at h
  obtain ⟨x,hx,hxn⟩ := not_subset.1 hx
  obtain ⟨hxp,hxu⟩ := mem_Icc.1 hx
  let prop := fun y : ℕ => 0 < y ∧ y ∉ Seen B
  have hex : ∃ y, prop y := ⟨x,hxp,hxn⟩
  obtain ⟨hp,hh⟩ := Nat.find_spec hex
  refine ⟨Nat.find hex,hp,(Nat.find_min' hex ⟨hxp,hxn⟩).trans hxu,hh,?_⟩
  intro y hyp hyt
  by_contra hn
  exact Nat.find_min hex hyt ⟨hyp,hn⟩

/-- When all smaller positive values have already occurred, the next
selection of this value must immediately follow a one-bit output. -/
theorem rank_one_of_min {B i t : ℕ} (hi : 0 < i) (hBi : B ≤ i) (hnext : a (i+1)=t)
    (hmin : ∀ y : ℕ, 0 < y → y < t → y ∈ Seen B) : weight (a i)=1 := by
  classical
  obtain ⟨k,rfl⟩ := exists_eq_succ_of_ne_zero hi.ne'
  let p := fun z : ℕ => 0 < z ∧ z∉terms k
  have hout : nth p (weight (a (k+1))-1) = t := hnext
  have hc := Nat.count_nth_of_infinite (p:=p) (unused_infinite (terms k)) (weight (a (k+1))-1)
  rw [hout,Nat.count_eq_card_filter_range] at hc
  have he : (range t).filter p = ∅ := by
    apply eq_empty_iff_forall_notMem.2
    intro y hy
    obtain ⟨hr,hyp,hnot⟩ := mem_filter.1 hy
    have hseen := hmin y hyp (mem_range.1 hr)
    obtain ⟨j,hj,rfl⟩ := mem_image.1 hseen
    obtain ⟨hjp,hjb⟩ := mem_Icc.1 hj
    obtain ⟨s,rfl⟩ := exists_eq_succ_of_ne_zero (by omega : j ≠ 0)
    exact hnot (earlier_mem (by omega : s ≤ k))
  rw [he,card_empty] at hc
  change weight (a (k+1)) = 1
  have hw := weight_pos (a_pos (k+1))
  omega

end HammingRankOne

namespace HammingDyadicPositions
open HammingFrontier HammingInverseBound HammingLinearInverse HammingLocalSweep HammingFourInverse HammingRankOne DyadicSelector

/-- At late dyadic scales the specific value 2^r appears in a short
polynomial window about its own index. The conjectured linear-sized window
is substantially sharper. -/
theorem next_power_seen {s : ℕ} (hs : 64 ≤ s) : ∃ i : ℕ, 0 < i ∧
    i ≤ 2^(s+2)+overhead (s+2) ∧ a i = 2^(s+2) := by
  classical
  obtain ⟨E,F,hE,hEF,_,hFlim,hFE⟩ := local_sweep hs
  obtain ⟨A,U,hA,hAU,_,hUlim,hUA⟩ := local_sweep (show 64 ≤ s+1 by omega)
  obtain ⟨C,D,hC,hCD,hDu,hDlim,hDC⟩ := local_sweep (show 64 ≤ s+2 by omega)
  let p := 2^(s+1)
  let q := 2^(s+2)
  let r := 2^(s+3)
  change F+log 2 F < p at hFlim
  change U+log 2 U < q at hUlim
  change D+log 2 D < r at hDlim
  have hpA : p < A := hA.1
  have hqC : q < C := hC.1
  have hpow : 8 ≤ p := Nat.pow_le_pow_right (by decide : 0 < 2) (show 3 ≤ s+1 by omega)
  have hulog : 3 ≤ log 2 U := Nat.le_log_of_pow_le Nat.one_lt_two (by omega)
  have small_seen {v : ℕ} (hv : 0 < v) (hvs : v ≤ 2^s) : v ∈ Seen (U+1) :=
    clear_paired_sweeps hEF (by omega : F < A) hAU hFE hUA hFlim hpA.le (weight_pow _) hv (hvs.trans hE.1.le)
  have p_seen : p ∈ Seen (D+1) :=
    clear_paired_sweeps hAU (by omega : U < C) hCD hUA hDC hUlim hqC.le (weight_pow _) (by omega) hpA.le
  have outputs_low {j : ℕ} (hjp : 0 < j) (hjD : j ≤ D) : a j < r := by
    have hd := displacement hjp
    have hl := log_mono_right (b:=2) hjD
    omega
  have return_pow {j : ℕ} (hjp : 0 < j) (hjD : j ≤ D) (hw : weight (a j)=1) :
      a j ≤ 2^s ∨ a j = p ∨ a j = q := by
    obtain ⟨e,he⟩ := one_bit hw
    have hlow := outputs_low hjp hjD
    have hex : e < s+3 := by
      by_contra! h
      have hge : r ≤ 2^e := Nat.pow_le_pow_right (by decide) h
      omega
    rcases (by omega : e ≤ s ∨ e=s+1 ∨ e=s+2) with h | h | h
    · exact Or.inl (he.le.trans (Nat.pow_le_pow_right (by decide) h))
    · exact Or.inr (Or.inl (by simpa [p,h] using he))
    · exact Or.inr (Or.inr (by simpa [q,h] using he))
  have hqD : q ∈ Seen D := by
    by_contra hno
    have hqold : q ∈ oldHoles C D := mem_sdiff.2 ⟨mem_Icc.2 ⟨show 0 < q by dsimp [q];positivity,hqC.le⟩,hno⟩
    have q_excluded {j : ℕ} (hj : 0 < j) (hjD : j ≤ D) : a j ≠ q := by
      intro he
      exact hno (mem_image.2 ⟨j,mem_Icc.2 ⟨hj,hjD⟩,he⟩)
    by_cases hps : p ∈ Seen (U+1)
    · obtain ⟨z,hzp,hzu,hzm,hzmin⟩ := minimum_witness (U+2)
      have hzmD : z∉Seen D := by
        intro hz
        obtain ⟨n,hn,he⟩ := mem_image.1 hz
        obtain ⟨hnp,hnD⟩ := mem_Icc.1 hn
        have hni : U+2 < n := by
          by_contra! h
          exact hzm (mem_image.2 ⟨n,mem_Icc.2 ⟨hnp,h⟩,he⟩)
        obtain ⟨j,rfl⟩ := exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
        have hjp : 0 < j := by omega
        have hw := rank_one_of_min hjp (by omega : U+2 ≤ j) he hzmin
        have hf := fresh_at (by omega : U+1 < j)
        rcases return_pow hjp (by omega) hw with h | h | h
        · exact hf (small_seen (a_pos j) h)
        · exact hf (h ▸ hps)
        · exact q_excluded hjp (by omega) h
      have hzold : z ∈ oldHoles C D := mem_sdiff.2 ⟨mem_Icc.2 ⟨hzp,by omega⟩,hzmD⟩
      have he := card_le_one.1 hDC _ hzold _ hqold
      omega
    · have hpm : p∉Seen U := fun h => hps (seen_mono (by omega) h)
      have hpold : p ∈ oldHoles A U := mem_sdiff.2 ⟨mem_Icc.2 ⟨by omega,hpA.le⟩,hpm⟩
      have hmin : ∀y : ℕ, 0 < y → y < p → y ∈ Seen U := by
        intro y hyp hyp'
        by_contra hn
        have hy : y ∈ oldHoles A U := mem_sdiff.2 ⟨mem_Icc.2 ⟨hyp,by omega⟩,hn⟩
        have he := card_le_one.1 hUA _ hy _ hpold
        omega
      obtain ⟨n,hn,hen⟩ := mem_image.1 p_seen
      obtain ⟨hnp,hnD⟩ := mem_Icc.1 hn
      have hni : U+1 < n := by
        by_contra! h
        exact hps (mem_image.2 ⟨n,mem_Icc.2 ⟨hnp,h⟩,hen⟩)
      obtain ⟨j,rfl⟩ := exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
      have hjp : 0 < j := by omega
      have hw := rank_one_of_min hjp (by omega : U ≤ j) hen hmin
      rcases return_pow hjp (by omega) hw with h | h | h
      · have hl : 2^s < p := Nat.pow_lt_pow_right (by decide) (by omega : s < s+1)
        exact fresh_at (by omega : U < j) (hmin _ (a_pos j) (h.trans_lt hl))
      · have heq := injective_positive (Set.mem_Ioi.2 hjp) (Set.mem_Ioi.2 (zero_lt_succ j)) (h.trans hen.symm)
        omega
      · exact q_excluded hjp (by omega) h
  obtain ⟨i,hi,he⟩ := mem_image.1 hqD
  obtain ⟨hp,hiD⟩ := mem_Icc.1 hi
  exact ⟨i,hp,hiD.trans hDu,he⟩

theorem position_bounds {e : ℕ} (he : 66 ≤ e) : ∃ i : ℕ, 0 < i ∧ 2^e-e ≤ i ∧
    i ≤ 2^e+overhead e ∧ a i=2^e := by
  obtain ⟨s,heq⟩ : ∃s : ℕ, e=s+2 := ⟨e-2,by omega⟩
  subst e
  obtain ⟨i,hp,hi,hai⟩ := next_power_seen (by omega : 64 ≤ s)
  have hlo : 2^(s+2)-(s+2) ≤ i := by
    by_cases h : i ≤ 2^(s+2)
    · have hlog := log_mono_right (b:=2) h
      rw [Nat.log_pow Nat.one_lt_two] at hlog
      have hd := displacement hp
      omega
    · omega
  exact ⟨i,hp,hlo,hi,hai⟩

end HammingDyadicPositions

namespace HammingSelectorRule
open HammingFrontier HammingInverseBound HammingFourInverse HammingLocalSweep HammingDyadicPositions
open DyadicSelector OMA.S_oeis_a357993

theorem selector_rule {n : ℕ} (hn : 0 < n) : Unused a n (a (n+1)) ∧
    unusedBelow a n (a (n+1))+1 = (Nat.digits 2 (a n)).sum := by
  classical
  obtain ⟨k,rfl⟩ := exists_eq_succ_of_ne_zero hn.ne'
  let p := fun z : ℕ => 0 < z ∧ z ∉ terms k
  have hpred : ∀ y, p y ↔ Unused a (k+1) y := by
    intro y
    constructor
    · rintro ⟨hyp,hy⟩
      refine ⟨hyp,?_⟩
      intro j hj he
      obtain ⟨hjp,hjle⟩ := mem_Icc.1 hj
      obtain ⟨i,rfl⟩ := exists_eq_succ_of_ne_zero (by omega : j ≠ 0)
      exact hy (he ▸ earlier_mem (by omega : i ≤ k))
    · rintro ⟨hyp,hy⟩
      refine ⟨hyp,?_⟩
      intro hm
      obtain ⟨i,hi,he⟩ := mem_image.1 (mem_terms_seen hm)
      exact hy i hi he
  have hat : nth p (weight (a (k+1))-1) = a (k+1+1) := rfl
  have hp := Nat.nth_mem_of_infinite (p:=p) (unused_infinite (terms k)) (weight (a (k+1))-1)
  rw [hat] at hp
  refine ⟨(hpred _).1 hp,?_⟩
  have hc := Nat.count_nth_of_infinite (p:=p) (unused_infinite (terms k)) (weight (a (k+1))-1)
  rw [hat,Nat.count_eq_card_filter_range] at hc
  have heq : (range (a (k+1+1))).filter p =
      (range (a (k+1+1))).filter (Unused a (k+1)) :=
    filter_congr (fun y _ => hpred y)
  rw [heq] at hc
  have hw := weight_pos (a_pos (k+1))
  change ((range (a (k+1+1))).filter (Unused a (k+1))).card+1 = weight (a (k+1))
  omega

theorem all_position_bounds (e : ℕ) : ∃ i : ℕ, 0 < i ∧ a i = 2^e ∧
    i ≤ (if 66 ≤ e then 2^e+16*(e+3)^6+(e+1)*(e+2)
         else 2^66+16*(66+3)^6+(66+1)*(66+2)+1) := by
  by_cases he : 66 ≤ e
  · obtain ⟨i,hp,_,hi,hai⟩ := position_bounds he
    exact ⟨i,hp,hai,by simpa [he,overhead,Nat.add_assoc] using hi⟩
  · have hpow : 2^e ≤ 2^65 := Nat.pow_le_pow_right (by decide) (by omega)
    obtain ⟨i,hp,hi,hai⟩ := dyadic_short_inverse (m:=65) (by decide) (by positivity : 0 < 2^e) hpow
    exact ⟨i,hp,hai,by simpa [he,overhead,Nat.add_assoc] using hi⟩

end HammingSelectorRule

theorem OMA.solution : OMA.R_oeis_a357993_R2.H1 := by
  refine ⟨DyadicSelector.a,rfl,fun _ hn => HammingSelectorRule.selector_rule hn,?_⟩
  intro e _
  exact HammingSelectorRule.all_position_bounds e
