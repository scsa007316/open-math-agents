import OMAReductions.R_oeis_a325480_R1_H3_R1
import Mathlib
open Bool (and_eq_true)
open Nat (beq ble blt)
set_option maxRecDepth 100000 in
section


/-!
# A325480, lengths 21 to 39: dense smooth windows below 10389599997

A dense window (at least `π(n)` entries `n`-smooth) contains two smooth entries `x < y ≤ x + 3`
(`SmoothWindow.short_gap_four`). We walk through all `37`-smooth `x ≤ N0 + 38` (a recursion over
the exponents of `2, 3, ..., 37`, cut into chunks checked one after another). At each `x` either
none of `x + 1, x + 2, x + 3` is smooth, or the number `c` of `37`-smooth integers in
`[x - 37, x + 38]` is small: below `8`, or `x` is at most a cutoff depending on `c`. Smoothness
is tested by divisibility of a power of a primorial. Hence a dense window starts below a small
cutoff, and those windows are counted exactly with a sliding window, one check per length.
-/

open Finset OMA.S_oeis_a325480

/-- The product of the primes up to `n` (for `n ≤ 39`). -/
def a325480h32_qb (n : ℕ) : ℕ :=
  if n < 23 then 9699690 else if n < 29 then 223092870 else
    if n < 31 then 6469693230 else if n < 37 then 200560490130 else 7420738134810

def a325480h32_qp (n : ℕ) : ℕ := Nat.pow (a325480h32_qb n) 34

def a325480h32_Q : ℕ := Nat.pow 7420738134810 34

def a325480h32_fb (Q v : ℕ) : ℕ := cond (beq (Nat.mod Q v) 0) 1 0

/-- Number of `t < L` with `Q % (c + t) = 0`. -/
def a325480h32_cnt (Q c L : ℕ) : ℕ :=
  Nat.rec (motive := fun _ => ℕ) 0 (fun k acc => Nat.add acc (a325480h32_fb Q (Nat.add c k))) L

def a325480h32_cut (c : ℕ) : ℕ :=
  if c < 8 then 1099511627776 else if c ≤ 8 then 52000 else
    if c ≤ 10 then 26011 else if c ≤ 11 then 18500 else 11284

def a325480h32_leaf (x : ℕ) : Bool :=
  Bool.or (Bool.and (blt 0 (Nat.mod a325480h32_Q (Nat.add x 1)))
    (Bool.and (blt 0 (Nat.mod a325480h32_Q (Nat.add x 2)))
      (blt 0 (Nat.mod a325480h32_Q (Nat.add x 3)))))
    (ble x (a325480h32_cut (a325480h32_cnt a325480h32_Q (Nat.sub x 37) 76)))

def a325480h32_lp (NB p : ℕ) (g : ℕ → Bool) (f : ℕ) : ℕ → Bool :=
  Nat.rec (motive := fun _ => ℕ → Bool) (fun _ => true)
    (fun _ ih x => cond (ble x NB) (Bool.and (g x) (ih (Nat.mul x p))) true) f

def a325480h32_W (NB : ℕ) (leaf : ℕ → Bool) (ps : List ℕ) : ℕ → Bool :=
  List.rec (motive := fun _ => ℕ → Bool) leaf (fun p _ ih => a325480h32_lp NB p ih 35) ps

def a325480h32_NB : ℕ := 10389600035

def a325480h32_P10 : List ℕ := [5, 7, 11, 13, 17, 19, 23, 29, 31, 37]

/-- Sliding window check: `k` windows starting at `m`, `c` the current count. -/
def a325480h32_sl (Q n pl : ℕ) (ex : ℕ → Bool) (k : ℕ) : ℕ → ℕ → Bool :=
  Nat.rec (motive := fun _ => ℕ → ℕ → Bool) (fun _ _ => true)
    (fun _ ih m c => Bool.and (Bool.or (blt c pl) (ex m))
      (ih (Nat.add m 1) (Nat.sub (Nat.add c (a325480h32_fb Q (Nat.add m n))) (a325480h32_fb Q m)))) k

def a325480h32_exL : List (ℕ × ℕ) := [(27,874), (29,1444), (30,1443), (30,1444), (34,2175),
  (35,2174), (35,2175), (35,2176), (36,2176), (37,2871), (38,2870), (38,2871), (39,2869),
  (39,2870), (39,2871)]

def a325480h32_ex (n m : ℕ) : Bool := decide ((n, m) ∈ a325480h32_exL)

theorem a325480h32_dvd_pow {v Q : ℕ} (hv : v ≠ 0) (hv2 : v < 2 ^ 34) (hQ : Q ≠ 0)
    (h : ∀ p ∈ v.primeFactors, p ∣ Q) : v ∣ Q ^ 34 := by
  rw [← Nat.factorization_le_iff_dvd hv (pow_ne_zero _ hQ)]
  intro p
  rw [Nat.factorization_pow]
  simp only [Finsupp.smul_apply, smul_eq_mul]
  by_cases hp : p ∈ v.primeFactors
  · have hpp := Nat.prime_of_mem_primeFactors hp
    have h1 : 0 < Q.factorization p := hpp.factorization_pos_of_dvd hQ (h p hp)
    have h3 : p ^ v.factorization p ≤ v := Nat.ordProj_le p hv
    have h4 : 2 ^ v.factorization p ≤ p ^ v.factorization p :=
      Nat.pow_le_pow_left hpp.two_le _
    have h5 : v.factorization p < 34 := by
      by_contra hc
      have : 2 ^ 34 ≤ 2 ^ v.factorization p := Nat.pow_le_pow_right (by norm_num) (by omega)
      omega
    nlinarith
  · have : v.factorization p = 0 := by
      by_cases hpp : p.Prime
      · exact Nat.factorization_eq_zero_of_not_dvd
          (fun hd => hp (Nat.mem_primeFactors.2 ⟨hpp, hd, hv⟩))
      · exact Nat.factorization_eq_zero_of_not_prime v hpp
    omega

theorem a325480h32_qb_dvd (n p : ℕ) (hn : n ≤ 39) (hp : p.Prime) (hpn : p ≤ n) :
    p ∣ a325480h32_qb n := by
  have hp2 := hp.two_le
  have hp39 : p ≤ 39 := by omega
  interval_cases p <;> first
    | (norm_num at hp; done)
    | (unfold a325480h32_qb; split_ifs <;> first | omega | decide)

theorem a325480h32_qb_pos (n : ℕ) : a325480h32_qb n ≠ 0 := by
  unfold a325480h32_qb
  split_ifs <;> decide

theorem a325480h32_fb_one (n v : ℕ) (hn : n ≤ 39) (hv : v ≠ 0) (hv2 : v < 2 ^ 34)
    (h : ∀ p ∈ v.primeFactors, p ≤ n) : a325480h32_fb (a325480h32_qp n) v = 1 := by
  have hd := a325480h32_dvd_pow hv hv2 (a325480h32_qb_pos n)
    (fun p hp => a325480h32_qb_dvd n p hn (Nat.prime_of_mem_primeFactors hp) (h p hp))
  have : Nat.mod (a325480h32_qp n) v = 0 := Nat.mod_eq_zero_of_dvd hd
  unfold a325480h32_fb
  rw [this]; rfl

theorem a325480h32_Q_eq : a325480h32_Q = a325480h32_qp 39 := by decide

theorem a325480h32_cnt_succ (Q c L : ℕ) :
    a325480h32_cnt Q c (L + 1) = a325480h32_cnt Q c L + a325480h32_fb Q (c + L) := rfl

theorem a325480h32_fb_le (Q v : ℕ) : a325480h32_fb Q v ≤ 1 := by
  unfold a325480h32_fb; cases beq (Nat.mod Q v) 0 <;> simp

/-- The Boolean count bounds the true count. -/
theorem a325480h32_cnt_ge (P : ℕ → Prop) [DecidablePred P] (Q c : ℕ)
    : ∀ L, (∀ t, t < L → P (c + t) → a325480h32_fb Q (c + t) = 1) →
      ((range L).filter (fun t => P (c + t))).card ≤ a325480h32_cnt Q c L := by
  intro L
  induction L with
  | zero => intro _; simp [a325480h32_cnt]
  | succ L ih =>
    intro hP
    have ih := ih (fun t ht => hP t (by omega))
    rw [range_add_one, filter_insert, a325480h32_cnt_succ]
    split_ifs with h
    · have := hP L (by omega) h
      calc (insert L ((range L).filter (fun t => P (c + t)))).card
          ≤ ((range L).filter (fun t => P (c + t))).card + 1 := card_insert_le _ _
        _ ≤ _ := by omega
    · omega

theorem a325480h32_win_le (P : ℕ → Prop) [DecidablePred P] (m n c L : ℕ) (h1 : c ≤ m)
    (h2 : m + n ≤ c + L) :
    ((range n).filter (fun j => P (m + j))).card ≤ ((range L).filter (fun t => P (c + t))).card := by
  apply card_le_card_of_injOn (fun j => j + (m - c))
  · intro j hj
    simp only [coe_filter, mem_range, Set.mem_setOf_eq] at hj ⊢
    refine ⟨by omega, ?_⟩
    have e : c + (j + (m - c)) = m + j := by omega
    rw [e]; exact hj.2
  · intro a _ b _ hab
    simp only at hab
    omega

theorem a325480h32_slide (Q m : ℕ) : ∀ n, a325480h32_cnt Q (m + 1) n + a325480h32_fb Q m =
    a325480h32_cnt Q m n + a325480h32_fb Q (m + n) := by
  intro n
  induction n with
  | zero => simp [a325480h32_cnt]
  | succ n ih =>
    rw [a325480h32_cnt_succ, a325480h32_cnt_succ]
    have e1 : m + 1 + n = m + (n + 1) := by omega
    rw [e1]
    omega

theorem a325480h32_sl_sound (Q n pl : ℕ) (ex : ℕ → Bool) : ∀ k m c,
    c = a325480h32_cnt Q m n → a325480h32_sl Q n pl ex k m c = true →
    ∀ m', m ≤ m' → m' < m + k → a325480h32_cnt Q m' n < pl ∨ ex m' = true := by
  intro k
  induction k with
  | zero => intro m c _ _ m' h1 h2; omega
  | succ k ih =>
    intro m c hc h m' h1 h2
    have h' : Bool.and (Bool.or (blt c pl) (ex m)) (a325480h32_sl Q n pl ex k (Nat.add m 1)
      (Nat.sub (Nat.add c (a325480h32_fb Q (Nat.add m n))) (a325480h32_fb Q m))) = true := h
    rw [and_eq_true, Bool.or_eq_true] at h'
    rcases Nat.eq_or_lt_of_le h1 with e | e
    · subst e
      rcases h'.1 with h3 | h3
      · left; rw [← hc]; simpa [Nat.blt_eq] using h3
      · right; exact h3
    · have hs := a325480h32_slide Q m n
      refine ih (m + 1) _ ?_ h'.2 m' (by omega) (by omega)
      show c + a325480h32_fb Q (m + n) - a325480h32_fb Q m = _
      omega

theorem a325480h32_lp_sound (NB p : ℕ) (hp0 : 0 < p) (g : ℕ → Bool) : ∀ f x, a325480h32_lp NB p g f x = true →
    ∀ e < f, x * p ^ e ≤ NB → g (x * p ^ e) = true := by
  intro f
  induction f with
  | zero => intro x _ e he; omega
  | succ f ih =>
    intro x h e he hle
    have h' : cond (ble x NB) (Bool.and (g x) (a325480h32_lp NB p g f (Nat.mul x p))) true
      = true := h
    have hx : x ≤ NB := le_trans (Nat.le_mul_of_pos_right x (Nat.pow_pos hp0)) hle
    have hb : ble x NB = true := Nat.ble_eq_true_of_le hx
    rw [hb] at h'
    simp only [cond_true, and_eq_true] at h'
    rcases e with _ | e
    · simpa using h'.1
    · have := ih (x * p) h'.2 e (by omega) (by rw [Nat.pow_succ] at hle; rw [Nat.mul_assoc, Nat.mul_comm p]; simpa [Nat.mul_assoc] using hle)
      rw [Nat.pow_succ, Nat.mul_comm (p ^ e) p, ← Nat.mul_assoc]; exact this

theorem a325480h32_lp_of (NB p : ℕ) (g : ℕ → Bool) : ∀ f x,
    (∀ e < f, x * p ^ e ≤ NB → g (x * p ^ e) = true) → a325480h32_lp NB p g f x = true := by
  intro f
  induction f with
  | zero => intro x _; rfl
  | succ f ih =>
    intro x h
    show cond (ble x NB) (Bool.and (g x) (a325480h32_lp NB p g f (Nat.mul x p))) true = true
    by_cases hx : x ≤ NB
    · rw [Nat.ble_eq_true_of_le hx]
      simp only [cond_true, and_eq_true]
      refine ⟨by simpa using h 0 (by omega) (by simpa using hx), ih (x * p) ?_⟩
      intro e he hle
      have := h (e + 1) (by omega) (by rw [Nat.pow_succ, Nat.mul_comm (p ^ e) p, ← Nat.mul_assoc]; exact hle)
      rw [Nat.pow_succ, Nat.mul_comm (p ^ e) p, ← Nat.mul_assoc] at this; exact this
    · cases hb : ble x NB
      · rfl
      · exact absurd (Nat.le_of_ble_eq_true hb) hx

theorem a325480h32_W_sound (NB : ℕ) (hNB : NB < 2 ^ 35) (leaf : ℕ → Bool) : ∀ (ps : List ℕ),
    (∀ p ∈ ps, p.Prime) → ∀ x, 0 < x → a325480h32_W NB leaf ps x = true →
    ∀ w, w ≠ 0 → (∀ q ∈ w.primeFactors, q ∈ ps) → x * w ≤ NB → leaf (x * w) = true := by
  intro ps
  induction ps with
  | nil =>
    intro _ x _ h w hw hq _
    have : w.primeFactors = ∅ := by
      ext q; simp only [notMem_empty, iff_false]; intro hq'; simpa using hq q hq'
    rcases Nat.primeFactors_eq_empty.mp this with h0 | h1
    · exact absurd h0 hw
    · subst h1; rw [Nat.mul_one]; exact h
  | cons p ps ih =>
    intro hpr x hx h w hw hq hle
    have hp : p.Prime := hpr p (by simp)
    have h' : a325480h32_lp NB p (a325480h32_W NB leaf ps) 35 x = true := h
    set e := w.factorization p
    set w' := w / p ^ e
    have hw1 : p ^ e * w' = w := Nat.ordProj_mul_ordCompl_eq_self w p
    have hw'pos : 0 < w' := Nat.ordCompl_pos p hw
    have hpe : p ^ e ≤ w := Nat.ordProj_le p hw
    have hxw : w ≤ x * w := Nat.le_mul_of_pos_left w hx
    have he : e < 35 := by
      by_contra hc
      have h2 : 2 ^ 35 ≤ 2 ^ e := Nat.pow_le_pow_right (by norm_num) (by omega)
      have h3 : 2 ^ e ≤ p ^ e := Nat.pow_le_pow_left hp.two_le _
      omega
    have hle2 : x * p ^ e ≤ NB := by
      have : x * p ^ e ≤ x * p ^ e * w' := Nat.le_mul_of_pos_right _ hw'pos
      calc x * p ^ e ≤ x * p ^ e * w' := this
        _ = x * w := by rw [← hw1, Nat.mul_assoc]
        _ ≤ NB := hle
    have hW := a325480h32_lp_sound NB p hp.pos _ 35 x h' e he hle2
    have hndvd : ¬ p ∣ w' := Nat.not_dvd_ordCompl hp hw
    have := ih (fun q hq => hpr q (by simp [hq])) (x * p ^ e)
      (Nat.mul_pos hx (Nat.pow_pos hp.pos)) hW w' (by omega) (by
        intro q hq'
        have hqw : q ∈ w.primeFactors :=
          Nat.primeFactors_mono (Nat.ordCompl_dvd w p) hw hq'
        rcases List.mem_cons.1 (hq q hqw) with e1 | e1
        · subst e1; exact absurd (Nat.dvd_of_mem_primeFactors hq') hndvd
        · exact e1) (by rw [Nat.mul_assoc, hw1]; exact hle)
    rw [Nat.mul_assoc, hw1] at this
    exact this

theorem a325480h32_cut_anti (c d : ℕ) (h : c ≤ d) (h8 : 8 ≤ c) :
    a325480h32_cut d ≤ a325480h32_cut c := by
  unfold a325480h32_cut
  split_ifs <;> omega

theorem a325480h32_fb_mod (Q v : ℕ) (h : a325480h32_fb Q v = 1) : Q % v = 0 := by
  unfold a325480h32_fb at h
  cases hb : beq (Nat.mod Q v) 0
  · rw [hb] at h; exact absurd h (by decide)
  · exact Nat.eq_of_beq_eq_true hb

theorem a325480h32_leaf_spec (x : ℕ) (h : a325480h32_leaf x = true)
    (hor : a325480h32_Q % (x + 1) = 0 ∨ a325480h32_Q % (x + 2) = 0 ∨ a325480h32_Q % (x + 3) = 0) :
    x ≤ a325480h32_cut (a325480h32_cnt a325480h32_Q (x - 37) 76) := by
  unfold a325480h32_leaf at h
  have hz : blt 0 0 = false := rfl
  rcases hor with e | e | e
  · have e' : Nat.mod a325480h32_Q (Nat.add x 1) = 0 := e
    rw [e', hz] at h
    simp only [Bool.false_and, Bool.false_or] at h
    exact Nat.le_of_ble_eq_true h
  · have e' : Nat.mod a325480h32_Q (Nat.add x 2) = 0 := e
    rw [e', hz] at h
    simp only [Bool.false_and, Bool.and_false, Bool.false_or] at h
    exact Nat.le_of_ble_eq_true h
  · have e' : Nat.mod a325480h32_Q (Nat.add x 3) = 0 := e
    rw [e', hz] at h
    simp only [Bool.false_and, Bool.and_false, Bool.false_or] at h
    exact Nat.le_of_ble_eq_true h

theorem a325480h32_w37 {n v : ℕ} (hn : n ≤ 39) (h : ∀ p ∈ v.primeFactors, p ≤ n) :
    ∀ p ∈ v.primeFactors, p ≤ 37 := by
  intro p hp
  have hh := h p hp
  have hpp := Nat.prime_of_mem_primeFactors hp
  by_contra ng
  have : p = 38 ∨ p = 39 := by omega
  rcases this with rfl | rfl <;> norm_num at hpp

theorem a325480h32_main_n (i T Mn pl : ℕ) (h1 : 21 ≤ i + 3) (h2 : i + 3 ≤ 39)
    (hpl : pl ≤ (i + 3).primeCounting) (hpl2 : (i + 3 + 3) / 4 < pl) (hpl8 : 8 ≤ pl)
    (hcut : a325480h32_cut pl ≤ Mn) (hT : 37 ≤ T)
    (hG : ∀ m', T < m' → m' ≤ Mn →
      a325480h32_cnt (a325480h32_qp (i + 3)) m' (i + 3) < pl ∨ a325480h32_ex (i + 3) m' = true)
    (hTop : ∀ z, 0 < z → z ≤ a325480h32_NB → (∀ p ∈ z.primeFactors, p ≤ 37) →
      a325480h32_leaf z = true)
    (m : ℕ) (hm0 : 0 < m) (hmN : m ≤ 10389599997) (hTm : T < m)
    (hden : (i + 3).primeCounting ≤
      ((range (i + 3)).filter (fun j => (∀ p ∈ (m + j).primeFactors, p ≤ (i + 3)))).card) :
    (i + 3, m) ∈ a325480h32_exL := by
  by_cases hM : m ≤ Mn
  · rcases hG m hTm hM with h | h
    · exfalso
      have hle := a325480h32_cnt_ge (fun v => ∀ p ∈ v.primeFactors, p ≤ (i + 3))
        (a325480h32_qp (i + 3)) m (i + 3) (fun t ht hP =>
          a325480h32_fb_one (i + 3) (m + t) h2 (by omega) (by omega) hP)
      omega
    · exact of_decide_eq_true h
  · exfalso
    obtain ⟨a, ha, b, hb, hab, hgap⟩ := SmoothWindow.short_gap_four
      (A := (range (i + 3)).filter (fun j => (∀ p ∈ (m + j).primeFactors, p ≤ (i + 3))))
      (filter_subset _ _) (by omega)
    rw [mem_filter, mem_range] at ha hb
    have hx37 := a325480h32_w37 h2 ha.2
    have hy37 := a325480h32_w37 h2 hb.2
    have hleaf := hTop (m + a) (by omega) (by unfold a325480h32_NB; omega) hx37
    have hQy : a325480h32_Q % (m + b) = 0 := by
      rw [a325480h32_Q_eq]
      exact a325480h32_fb_mod _ _ (a325480h32_fb_one 39 (m + b) le_rfl (by omega) (by omega)
        (fun p hp => le_trans (hy37 p hp) (by norm_num)))
    have hor : a325480h32_Q % (m + a + 1) = 0 ∨ a325480h32_Q % (m + a + 2) = 0 ∨
        a325480h32_Q % (m + a + 3) = 0 := by
      rcases (show b = a + 1 ∨ b = a + 2 ∨ b = a + 3 by omega) with e | e | e <;> subst e
      · left; rw [Nat.add_assoc]; exact hQy
      · right; left; rw [Nat.add_assoc]; exact hQy
      · right; right; rw [Nat.add_assoc]; exact hQy
    have hx := a325480h32_leaf_spec (m + a) hleaf hor
    have c1 : ((range (i + 3)).filter (fun j => (∀ p ∈ (m + j).primeFactors, p ≤ (i + 3)))).card
        ≤ ((range (i + 3)).filter (fun j => (∀ p ∈ (m + j).primeFactors, p ≤ 37))).card := by
      apply card_le_card
      intro j hj
      rw [mem_filter] at hj ⊢
      exact ⟨hj.1, a325480h32_w37 h2 hj.2⟩
    have c2 := a325480h32_win_le (fun v => ∀ p ∈ v.primeFactors, p ≤ 37) m (i + 3) (m + a - 37) 76
      (by omega) (by omega)
    have c3 := a325480h32_cnt_ge (fun v => ∀ p ∈ v.primeFactors, p ≤ 37) a325480h32_Q (m + a - 37) 76
      (fun t ht hP => by
        rw [a325480h32_Q_eq]
        exact a325480h32_fb_one 39 _ (by norm_num) (by omega) (by omega)
          (fun p hp => le_trans (hP p hp) (by norm_num)))
    have hcc := a325480h32_cut_anti pl (a325480h32_cnt a325480h32_Q (m + a - 37) 76)
      (by omega) hpl8
    omega
theorem ckm1 (ν1 : _) (ν3 : _) (ν7 : _) (ν9 : _) (h : 1 * 2 ^ ν1 * 3 ^ ν3 ≤ a325480h32_NB →
    a325480h32_W a325480h32_NB a325480h32_leaf a325480h32_P10 (1 * 2 ^ ν7 * 3 ^ ν9) = true := by
    decide +kernel) :
    1 * 2 ^ ν1 * 3 ^ ν3 ≤ a325480h32_NB →
    a325480h32_W a325480h32_NB a325480h32_leaf a325480h32_P10 (1 * 2 ^ ν7 * 3 ^ ν9) = true := h

def a325480h32_cB0_0 := ckm1 0 0 0 0

def a325480h32_cB0_1 := ckm1 0 1 0 1

def a325480h32_cB0_2 := ckm1 0 2 0 2

def a325480h32_cB0_3 := ckm1 0 3 0 3

def a325480h32_cB0_4 := ckm1 0 4 0 4

def a325480h32_cB0_5 := ckm1 0 5 0 5

def a325480h32_cB0_6 := ckm1 0 6 0 6

def a325480h32_cB0_7 := ckm1 0 7 0 7

def a325480h32_cB0_8 := ckm1 0 8 0 8

def a325480h32_cB0_9 := ckm1 0 9 0 9

def a325480h32_cB0_10 := ckm1 0 10 0 10

def a325480h32_cB0_11 := ckm1 0 11 0 11

def a325480h32_cB0_12 := ckm1 0 12 0 12

def a325480h32_cB0_13 := ckm1 0 13 0 13

def a325480h32_cB0_14 := ckm1 0 14 0 14

def a325480h32_cB0_15 := ckm1 0 15 0 15

def a325480h32_cB0_16 := ckm1 0 16 0 16

def a325480h32_cB0_17 := ckm1 0 17 0 17

def a325480h32_cB0_18 := ckm1 0 18 0 18

def a325480h32_cB0_19 := ckm1 0 19 0 19

def a325480h32_cB0_20 := ckm1 0 20 0 20

def a325480h32_cB0_21 := ckm1 0 21 0 21

def a325480h32_cB0_22 := ckm1 0 22 0 22

def a325480h32_cB0_23 := ckm1 0 23 0 23

def a325480h32_cB0_24 := ckm1 0 24 0 24

def a325480h32_cB0_25 := ckm1 0 25 0 25

def a325480h32_cB0_26 := ckm1 0 26 0 26

def a325480h32_cB0_27 := ckm1 0 27 0 27

def a325480h32_cB0_28 := ckm1 0 28 0 28

def a325480h32_cB0_29 := ckm1 0 29 0 29

def a325480h32_cB0_30 := ckm1 0 30 0 30

def a325480h32_cB0_31 := ckm1 0 31 0 31

def a325480h32_cB0_32 := ckm1 0 32 0 32

def a325480h32_cB0_33 := ckm1 0 33 0 33

def a325480h32_cB0_34 := ckm1 0 34 0 34

def a325480h32_cB1_0 := ckm1 1 0 1 0

def a325480h32_cB1_1 := ckm1 1 1 1 1

def a325480h32_cB1_2 := ckm1 1 2 1 2

def a325480h32_cB1_3 := ckm1 1 3 1 3

def a325480h32_cB1_4 := ckm1 1 4 1 4

def a325480h32_cB1_5 := ckm1 1 5 1 5

def a325480h32_cB1_6 := ckm1 1 6 1 6

def a325480h32_cB1_7 := ckm1 1 7 1 7

def a325480h32_cB1_8 := ckm1 1 8 1 8

def a325480h32_cB1_9 := ckm1 1 9 1 9

def a325480h32_cB1_10 := ckm1 1 10 1 10

def a325480h32_cB1_11 := ckm1 1 11 1 11

def a325480h32_cB1_12 := ckm1 1 12 1 12

def a325480h32_cB1_13 := ckm1 1 13 1 13

def a325480h32_cB1_14 := ckm1 1 14 1 14

def a325480h32_cB1_15 := ckm1 1 15 1 15

def a325480h32_cB1_16 := ckm1 1 16 1 16

def a325480h32_cB1_17 := ckm1 1 17 1 17

def a325480h32_cB1_18 := ckm1 1 18 1 18

def a325480h32_cB1_19 := ckm1 1 19 1 19

def a325480h32_cB1_20 := ckm1 1 20 1 20

def a325480h32_cB1_21 := ckm1 1 21 1 21

def a325480h32_cB1_22 := ckm1 1 22 1 22

def a325480h32_cB1_23 := ckm1 1 23 1 23

def a325480h32_cB1_24 := ckm1 1 24 1 24

def a325480h32_cB1_25 := ckm1 1 25 1 25

def a325480h32_cB1_26 := ckm1 1 26 1 26

def a325480h32_cB1_27 := ckm1 1 27 1 27

def a325480h32_cB1_28 := ckm1 1 28 1 28

def a325480h32_cB1_29 := ckm1 1 29 1 29

def a325480h32_cB1_30 := ckm1 1 30 1 30

def a325480h32_cB1_31 := ckm1 1 31 1 31

def a325480h32_cB1_32 := ckm1 1 32 1 32

def a325480h32_cB1_33 := ckm1 1 33 1 33

def a325480h32_cB1_34 := ckm1 1 34 1 34

def a325480h32_cB2_0 := ckm1 2 0 2 0

def a325480h32_cB2_1 := ckm1 2 1 2 1

def a325480h32_cB2_2 := ckm1 2 2 2 2

def a325480h32_cB2_3 := ckm1 2 3 2 3

def a325480h32_cB2_4 := ckm1 2 4 2 4

def a325480h32_cB2_5 := ckm1 2 5 2 5

def a325480h32_cB2_6 := ckm1 2 6 2 6

def a325480h32_cB2_7 := ckm1 2 7 2 7

def a325480h32_cB2_8 := ckm1 2 8 2 8

def a325480h32_cB2_9 := ckm1 2 9 2 9

def a325480h32_cB2_10 := ckm1 2 10 2 10

def a325480h32_cB2_11 := ckm1 2 11 2 11

def a325480h32_cB2_12 := ckm1 2 12 2 12

def a325480h32_cB2_13 := ckm1 2 13 2 13

def a325480h32_cB2_14 := ckm1 2 14 2 14

def a325480h32_cB2_15 := ckm1 2 15 2 15

def a325480h32_cB2_16 := ckm1 2 16 2 16

def a325480h32_cB2_17 := ckm1 2 17 2 17

def a325480h32_cB2_18 := ckm1 2 18 2 18

def a325480h32_cB2_19 := ckm1 2 19 2 19

def a325480h32_cB2_20 := ckm1 2 20 2 20

def a325480h32_cB2_21 := ckm1 2 21 2 21

def a325480h32_cB2_22 := ckm1 2 22 2 22

def a325480h32_cB2_23 := ckm1 2 23 2 23

def a325480h32_cB2_24 := ckm1 2 24 2 24

def a325480h32_cB2_25 := ckm1 2 25 2 25

def a325480h32_cB2_26 := ckm1 2 26 2 26

def a325480h32_cB2_27 := ckm1 2 27 2 27

def a325480h32_cB2_28 := ckm1 2 28 2 28

def a325480h32_cB2_29 := ckm1 2 29 2 29

def a325480h32_cB2_30 := ckm1 2 30 2 30

def a325480h32_cB2_31 := ckm1 2 31 2 31

def a325480h32_cB2_32 := ckm1 2 32 2 32

def a325480h32_cB2_33 := ckm1 2 33 2 33

def a325480h32_cB2_34 := ckm1 2 34 2 34

def a325480h32_cB3_0 := ckm1 3 0 3 0

def a325480h32_cB3_1 := ckm1 3 1 3 1

def a325480h32_cB3_2 := ckm1 3 2 3 2

def a325480h32_cB3_3 := ckm1 3 3 3 3

def a325480h32_cB3_4 := ckm1 3 4 3 4

def a325480h32_cB3_5 := ckm1 3 5 3 5

def a325480h32_cB3_6 := ckm1 3 6 3 6

def a325480h32_cB3_7 := ckm1 3 7 3 7

def a325480h32_cB3_8 := ckm1 3 8 3 8

def a325480h32_cB3_9 := ckm1 3 9 3 9

def a325480h32_cB3_10 := ckm1 3 10 3 10

def a325480h32_cB3_11 := ckm1 3 11 3 11

def a325480h32_cB3_12 := ckm1 3 12 3 12

def a325480h32_cB3_13 := ckm1 3 13 3 13

def a325480h32_cB3_14 := ckm1 3 14 3 14

def a325480h32_cB3_15 := ckm1 3 15 3 15

def a325480h32_cB3_16 := ckm1 3 16 3 16

def a325480h32_cB3_17 := ckm1 3 17 3 17

def a325480h32_cB3_18 := ckm1 3 18 3 18

def a325480h32_cB3_19 := ckm1 3 19 3 19

def a325480h32_cB3_20 := ckm1 3 20 3 20

def a325480h32_cB3_21 := ckm1 3 21 3 21

def a325480h32_cB3_22 := ckm1 3 22 3 22

def a325480h32_cB3_23 := ckm1 3 23 3 23

def a325480h32_cB3_24 := ckm1 3 24 3 24

def a325480h32_cB3_25 := ckm1 3 25 3 25

def a325480h32_cB3_26 := ckm1 3 26 3 26

def a325480h32_cB3_27 := ckm1 3 27 3 27

def a325480h32_cB3_28 := ckm1 3 28 3 28

def a325480h32_cB3_29 := ckm1 3 29 3 29

def a325480h32_cB3_30 := ckm1 3 30 3 30

def a325480h32_cB3_31 := ckm1 3 31 3 31

def a325480h32_cB3_32 := ckm1 3 32 3 32

def a325480h32_cB3_33 := ckm1 3 33 3 33

def a325480h32_cB3_34 := ckm1 3 34 3 34

def a325480h32_cB4_0 := ckm1 4 0 4 0

def a325480h32_cB4_1 := ckm1 4 1 4 1

def a325480h32_cB4_2 := ckm1 4 2 4 2

def a325480h32_cB4_3 := ckm1 4 3 4 3

def a325480h32_cB4_4 := ckm1 4 4 4 4

def a325480h32_cB4_5 := ckm1 4 5 4 5

def a325480h32_cB4_6 := ckm1 4 6 4 6

def a325480h32_cB4_7 := ckm1 4 7 4 7

def a325480h32_cB4_8 := ckm1 4 8 4 8

def a325480h32_cB4_9 := ckm1 4 9 4 9

def a325480h32_cB4_10 := ckm1 4 10 4 10

def a325480h32_cB4_11 := ckm1 4 11 4 11

def a325480h32_cB4_12 := ckm1 4 12 4 12

def a325480h32_cB4_13 := ckm1 4 13 4 13

def a325480h32_cB4_14 := ckm1 4 14 4 14

def a325480h32_cB4_15 := ckm1 4 15 4 15

def a325480h32_cB4_16 := ckm1 4 16 4 16

def a325480h32_cB4_17 := ckm1 4 17 4 17

def a325480h32_cB4_18 := ckm1 4 18 4 18

def a325480h32_cB4_19 := ckm1 4 19 4 19

def a325480h32_cB4_20 := ckm1 4 20 4 20

def a325480h32_cB4_21 := ckm1 4 21 4 21

def a325480h32_cB4_22 := ckm1 4 22 4 22

def a325480h32_cB4_23 := ckm1 4 23 4 23

def a325480h32_cB4_24 := ckm1 4 24 4 24

def a325480h32_cB4_25 := ckm1 4 25 4 25

def a325480h32_cB4_26 := ckm1 4 26 4 26

def a325480h32_cB4_27 := ckm1 4 27 4 27

def a325480h32_cB4_28 := ckm1 4 28 4 28

def a325480h32_cB4_29 := ckm1 4 29 4 29

def a325480h32_cB4_30 := ckm1 4 30 4 30

def a325480h32_cB4_31 := ckm1 4 31 4 31

def a325480h32_cB4_32 := ckm1 4 32 4 32

def a325480h32_cB4_33 := ckm1 4 33 4 33

def a325480h32_cB4_34 := ckm1 4 34 4 34

theorem ckm2 (ν3 : _) (ν8 : _) (h : ∀ b < 35, 1 * 2 ^ ν3 * 3 ^ b ≤ a325480h32_NB →
    a325480h32_W a325480h32_NB a325480h32_leaf a325480h32_P10 (1 * 2 ^ ν8 * 3 ^ b) = true := by
    decide +kernel) :
    ∀ b < 35, 1 * 2 ^ ν3 * 3 ^ b ≤ a325480h32_NB →
    a325480h32_W a325480h32_NB a325480h32_leaf a325480h32_P10 (1 * 2 ^ ν8 * 3 ^ b) = true := h

def a325480h32_cA5 := ckm2 5 5

def a325480h32_cA6 := ckm2 6 6

def a325480h32_cA7 := ckm2 7 7

def a325480h32_cA8 := ckm2 8 8

def a325480h32_cA9 := ckm2 9 9

def a325480h32_cA10 := ckm2 10 10

def a325480h32_cA11 := ckm2 11 11

def a325480h32_cA12 := ckm2 12 12

def a325480h32_cA13 := ckm2 13 13

def a325480h32_cA14 := ckm2 14 14

def a325480h32_cA15 := ckm2 15 15

def a325480h32_cA16 := ckm2 16 16

def a325480h32_cA17 := ckm2 17 17

def a325480h32_cA18 := ckm2 18 18

def a325480h32_cA19 := ckm2 19 19

def a325480h32_cA20 := ckm2 20 20

def a325480h32_cA21 := ckm2 21 21

def a325480h32_cA22 := ckm2 22 22

def a325480h32_cA23 := ckm2 23 23

def a325480h32_cA24 := ckm2 24 24

def a325480h32_cA25 := ckm2 25 25

def a325480h32_cA26 := ckm2 26 26

def a325480h32_cA27 := ckm2 27 27

def a325480h32_cA28 := ckm2 28 28

def a325480h32_cA29 := ckm2 29 29

def a325480h32_cA30 := ckm2 30 30

def a325480h32_cA31 := ckm2 31 31

def a325480h32_cA32 := ckm2 32 32

def a325480h32_cA33 := ckm2 33 33

def a325480h32_cA34 := ckm2 34 34

theorem a325480h32_chunks : ∀ a < 35, ∀ b < 35, 1 * 2 ^ a * 3 ^ b ≤ a325480h32_NB →
    a325480h32_W a325480h32_NB a325480h32_leaf a325480h32_P10 (1 * 2 ^ a * 3 ^ b) = true := by
  intro a ha
  interval_cases a
  · intro b hb
    interval_cases b
    exacts [a325480h32_cB0_0, a325480h32_cB0_1, a325480h32_cB0_2, a325480h32_cB0_3, a325480h32_cB0_4, a325480h32_cB0_5, a325480h32_cB0_6, a325480h32_cB0_7, a325480h32_cB0_8, a325480h32_cB0_9, a325480h32_cB0_10, a325480h32_cB0_11, a325480h32_cB0_12, a325480h32_cB0_13, a325480h32_cB0_14, a325480h32_cB0_15, a325480h32_cB0_16, a325480h32_cB0_17, a325480h32_cB0_18, a325480h32_cB0_19, a325480h32_cB0_20, a325480h32_cB0_21, a325480h32_cB0_22, a325480h32_cB0_23, a325480h32_cB0_24, a325480h32_cB0_25, a325480h32_cB0_26, a325480h32_cB0_27, a325480h32_cB0_28, a325480h32_cB0_29, a325480h32_cB0_30, a325480h32_cB0_31, a325480h32_cB0_32, a325480h32_cB0_33, a325480h32_cB0_34]
  · intro b hb
    interval_cases b
    exacts [a325480h32_cB1_0, a325480h32_cB1_1, a325480h32_cB1_2, a325480h32_cB1_3, a325480h32_cB1_4, a325480h32_cB1_5, a325480h32_cB1_6, a325480h32_cB1_7, a325480h32_cB1_8, a325480h32_cB1_9, a325480h32_cB1_10, a325480h32_cB1_11, a325480h32_cB1_12, a325480h32_cB1_13, a325480h32_cB1_14, a325480h32_cB1_15, a325480h32_cB1_16, a325480h32_cB1_17, a325480h32_cB1_18, a325480h32_cB1_19, a325480h32_cB1_20, a325480h32_cB1_21, a325480h32_cB1_22, a325480h32_cB1_23, a325480h32_cB1_24, a325480h32_cB1_25, a325480h32_cB1_26, a325480h32_cB1_27, a325480h32_cB1_28, a325480h32_cB1_29, a325480h32_cB1_30, a325480h32_cB1_31, a325480h32_cB1_32, a325480h32_cB1_33, a325480h32_cB1_34]
  · intro b hb
    interval_cases b
    exacts [a325480h32_cB2_0, a325480h32_cB2_1, a325480h32_cB2_2, a325480h32_cB2_3, a325480h32_cB2_4, a325480h32_cB2_5, a325480h32_cB2_6, a325480h32_cB2_7, a325480h32_cB2_8, a325480h32_cB2_9, a325480h32_cB2_10, a325480h32_cB2_11, a325480h32_cB2_12, a325480h32_cB2_13, a325480h32_cB2_14, a325480h32_cB2_15, a325480h32_cB2_16, a325480h32_cB2_17, a325480h32_cB2_18, a325480h32_cB2_19, a325480h32_cB2_20, a325480h32_cB2_21, a325480h32_cB2_22, a325480h32_cB2_23, a325480h32_cB2_24, a325480h32_cB2_25, a325480h32_cB2_26, a325480h32_cB2_27, a325480h32_cB2_28, a325480h32_cB2_29, a325480h32_cB2_30, a325480h32_cB2_31, a325480h32_cB2_32, a325480h32_cB2_33, a325480h32_cB2_34]
  · intro b hb
    interval_cases b
    exacts [a325480h32_cB3_0, a325480h32_cB3_1, a325480h32_cB3_2, a325480h32_cB3_3, a325480h32_cB3_4, a325480h32_cB3_5, a325480h32_cB3_6, a325480h32_cB3_7, a325480h32_cB3_8, a325480h32_cB3_9, a325480h32_cB3_10, a325480h32_cB3_11, a325480h32_cB3_12, a325480h32_cB3_13, a325480h32_cB3_14, a325480h32_cB3_15, a325480h32_cB3_16, a325480h32_cB3_17, a325480h32_cB3_18, a325480h32_cB3_19, a325480h32_cB3_20, a325480h32_cB3_21, a325480h32_cB3_22, a325480h32_cB3_23, a325480h32_cB3_24, a325480h32_cB3_25, a325480h32_cB3_26, a325480h32_cB3_27, a325480h32_cB3_28, a325480h32_cB3_29, a325480h32_cB3_30, a325480h32_cB3_31, a325480h32_cB3_32, a325480h32_cB3_33, a325480h32_cB3_34]
  · intro b hb
    interval_cases b
    exacts [a325480h32_cB4_0, a325480h32_cB4_1, a325480h32_cB4_2, a325480h32_cB4_3, a325480h32_cB4_4, a325480h32_cB4_5, a325480h32_cB4_6, a325480h32_cB4_7, a325480h32_cB4_8, a325480h32_cB4_9, a325480h32_cB4_10, a325480h32_cB4_11, a325480h32_cB4_12, a325480h32_cB4_13, a325480h32_cB4_14, a325480h32_cB4_15, a325480h32_cB4_16, a325480h32_cB4_17, a325480h32_cB4_18, a325480h32_cB4_19, a325480h32_cB4_20, a325480h32_cB4_21, a325480h32_cB4_22, a325480h32_cB4_23, a325480h32_cB4_24, a325480h32_cB4_25, a325480h32_cB4_26, a325480h32_cB4_27, a325480h32_cB4_28, a325480h32_cB4_29, a325480h32_cB4_30, a325480h32_cB4_31, a325480h32_cB4_32, a325480h32_cB4_33, a325480h32_cB4_34]
  exacts [a325480h32_cA5, a325480h32_cA6, a325480h32_cA7, a325480h32_cA8, a325480h32_cA9, a325480h32_cA10, a325480h32_cA11, a325480h32_cA12, a325480h32_cA13, a325480h32_cA14, a325480h32_cA15, a325480h32_cA16, a325480h32_cA17, a325480h32_cA18, a325480h32_cA19, a325480h32_cA20, a325480h32_cA21, a325480h32_cA22, a325480h32_cA23, a325480h32_cA24, a325480h32_cA25, a325480h32_cA26, a325480h32_cA27, a325480h32_cA28, a325480h32_cA29, a325480h32_cA30, a325480h32_cA31, a325480h32_cA32, a325480h32_cA33, a325480h32_cA34]

theorem a325480h32_top : ∀ z, 0 < z → z ≤ a325480h32_NB → (∀ p ∈ z.primeFactors, p ≤ 37) →
    a325480h32_leaf z = true := by
  have hW : a325480h32_W a325480h32_NB a325480h32_leaf (2 :: 3 :: a325480h32_P10) 1 = true := by
    show a325480h32_lp a325480h32_NB 2 (a325480h32_W a325480h32_NB a325480h32_leaf
      (3 :: a325480h32_P10)) 35 1 = true
    apply a325480h32_lp_of
    intro a ha _
    show a325480h32_lp a325480h32_NB 3 (a325480h32_W a325480h32_NB a325480h32_leaf
      a325480h32_P10) 35 (1 * 2 ^ a) = true
    apply a325480h32_lp_of
    intro b hb hle
    exact a325480h32_chunks a ha b hb hle
  intro z hz hzN hz37
  have := a325480h32_W_sound a325480h32_NB (by unfold a325480h32_NB; norm_num) a325480h32_leaf
    (2 :: 3 :: a325480h32_P10) (by
      intro p hp
      simp only [a325480h32_P10, List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num)
    1 (by norm_num) hW z (by omega) (by
      intro q hq
      have hqp := Nat.prime_of_mem_primeFactors hq
      have h37 := hz37 q hq
      have h2 := hqp.two_le
      simp only [a325480h32_P10, List.mem_cons, List.not_mem_nil, or_false]
      interval_cases q <;> first | (norm_num at hqp; done) | simp) (by omega)
  simpa using this

theorem ckd1 (ν0 : _) (ν2 : _) (ν4 : _) (ν5 : _) (ν7 : _) (ν8 : _) (ν9 : _) (ν11 : _) (ν12 : _) (h : a325480h32_sl (a325480h32_qp (ν0 + 3)) (ν2 + 3) ν4 (a325480h32_ex (ν5 + 3)) ν7 ν8
    (a325480h32_cnt (a325480h32_qp (ν9 + 3)) ν11 (ν12 + 3)) = true := by decide +kernel) :
    a325480h32_sl (a325480h32_qp (ν0 + 3)) (ν2 + 3) ν4 (a325480h32_ex (ν5 + 3)) ν7 ν8
    (a325480h32_cnt (a325480h32_qp (ν9 + 3)) ν11 (ν12 + 3)) = true := h

def a325480h32_g21_495 := ckd1 18 18 8 18 26000 495 18 495 18

def a325480h32_g21_26495 := ckd1 18 18 8 18 25506 26495 18 26495 18

theorem a325480h32_G21 : ∀ m', 494 < m' → m' ≤ 52000 →
    a325480h32_cnt (a325480h32_qp (18 + 3)) m' (18 + 3) < 8 ∨ a325480h32_ex (18 + 3) m' = true := by
  intro m' h1 h2
  rcases Nat.lt_or_ge m' 26495 with h3 | h3
  · exact a325480h32_sl_sound _ _ _ _ 26000 495 _ rfl a325480h32_g21_495 m' (by omega) (by omega)
  exact a325480h32_sl_sound _ _ _ _ 25506 26495 _ rfl a325480h32_g21_26495 m' (by omega) (by omega)

def a325480h32_g22_715 := ckd1 19 19 8 19 26000 715 19 715 19

def a325480h32_g22_26715 := ckd1 19 19 8 19 25286 26715 19 26715 19

theorem a325480h32_G22 : ∀ m', 714 < m' → m' ≤ 52000 →
    a325480h32_cnt (a325480h32_qp (19 + 3)) m' (19 + 3) < 8 ∨ a325480h32_ex (19 + 3) m' = true := by
  intro m' h1 h2
  rcases Nat.lt_or_ge m' 26715 with h3 | h3
  · exact a325480h32_sl_sound _ _ _ _ 26000 715 _ rfl a325480h32_g22_715 m' (by omega) (by omega)
  exact a325480h32_sl_sound _ _ _ _ 25286 26715 _ rfl a325480h32_g22_26715 m' (by omega) (by omega)

def a325480h32_g23_715 := ckd1 20 20 9 20 25297 715 20 715 20

theorem a325480h32_G23 : ∀ m', 714 < m' → m' ≤ 26011 →
    a325480h32_cnt (a325480h32_qp (20 + 3)) m' (20 + 3) < 9 ∨ a325480h32_ex (20 + 3) m' = true := by
  intro m' h1 h2
  exact a325480h32_sl_sound _ _ _ _ 25297 715 _ rfl a325480h32_g23_715 m' (by omega) (by omega)

def a325480h32_g24_715 := ckd1 21 21 9 21 25297 715 21 715 21

theorem a325480h32_G24 : ∀ m', 714 < m' → m' ≤ 26011 →
    a325480h32_cnt (a325480h32_qp (21 + 3)) m' (21 + 3) < 9 ∨ a325480h32_ex (21 + 3) m' = true := by
  intro m' h1 h2
  exact a325480h32_sl_sound _ _ _ _ 25297 715 _ rfl a325480h32_g24_715 m' (by omega) (by omega)

def a325480h32_g25_715 := ckd1 22 22 9 22 25297 715 22 715 22

theorem a325480h32_G25 : ∀ m', 714 < m' → m' ≤ 26011 →
    a325480h32_cnt (a325480h32_qp (22 + 3)) m' (22 + 3) < 9 ∨ a325480h32_ex (22 + 3) m' = true := by
  intro m' h1 h2
  exact a325480h32_sl_sound _ _ _ _ 25297 715 _ rfl a325480h32_g25_715 m' (by omega) (by omega)

def a325480h32_g26_826 := ckd1 23 23 9 23 25186 826 23 826 23

theorem a325480h32_G26 : ∀ m', 825 < m' → m' ≤ 26011 →
    a325480h32_cnt (a325480h32_qp (23 + 3)) m' (23 + 3) < 9 ∨ a325480h32_ex (23 + 3) m' = true := by
  intro m' h1 h2
  exact a325480h32_sl_sound _ _ _ _ 25186 826 _ rfl a325480h32_g26_826 m' (by omega) (by omega)

def a325480h32_g27_833 := ckd1 24 24 9 24 25179 833 24 833 24

theorem a325480h32_G27 : ∀ m', 832 < m' → m' ≤ 26011 →
    a325480h32_cnt (a325480h32_qp (24 + 3)) m' (24 + 3) < 9 ∨ a325480h32_ex (24 + 3) m' = true := by
  intro m' h1 h2
  exact a325480h32_sl_sound _ _ _ _ 25179 833 _ rfl a325480h32_g27_833 m' (by omega) (by omega)

def a325480h32_g28_1079 := ckd1 25 25 9 25 24933 1079 25 1079 25

theorem a325480h32_G28 : ∀ m', 1078 < m' → m' ≤ 26011 →
    a325480h32_cnt (a325480h32_qp (25 + 3)) m' (25 + 3) < 9 ∨ a325480h32_ex (25 + 3) m' = true := by
  intro m' h1 h2
  exact a325480h32_sl_sound _ _ _ _ 24933 1079 _ rfl a325480h32_g28_1079 m' (by omega) (by omega)

def a325480h32_g29_1079 := ckd1 26 26 10 26 24933 1079 26 1079 26

theorem a325480h32_G29 : ∀ m', 1078 < m' → m' ≤ 26011 →
    a325480h32_cnt (a325480h32_qp (26 + 3)) m' (26 + 3) < 10 ∨ a325480h32_ex (26 + 3) m' = true := by
  intro m' h1 h2
  exact a325480h32_sl_sound _ _ _ _ 24933 1079 _ rfl a325480h32_g29_1079 m' (by omega) (by omega)

def a325480h32_g30_1079 := ckd1 27 27 10 27 24933 1079 27 1079 27

theorem a325480h32_G30 : ∀ m', 1078 < m' → m' ≤ 26011 →
    a325480h32_cnt (a325480h32_qp (27 + 3)) m' (27 + 3) < 10 ∨ a325480h32_ex (27 + 3) m' = true := by
  intro m' h1 h2
  exact a325480h32_sl_sound _ _ _ _ 24933 1079 _ rfl a325480h32_g30_1079 m' (by omega) (by omega)

def a325480h32_g31_1079 := ckd1 28 28 11 28 17422 1079 28 1079 28

theorem a325480h32_G31 : ∀ m', 1078 < m' → m' ≤ 18500 →
    a325480h32_cnt (a325480h32_qp (28 + 3)) m' (28 + 3) < 11 ∨ a325480h32_ex (28 + 3) m' = true := by
  intro m' h1 h2
  exact a325480h32_sl_sound _ _ _ _ 17422 1079 _ rfl a325480h32_g31_1079 m' (by omega) (by omega)

def a325480h32_g32_1426 := ckd1 29 29 11 29 17075 1426 29 1426 29

theorem a325480h32_G32 : ∀ m', 1425 < m' → m' ≤ 18500 →
    a325480h32_cnt (a325480h32_qp (29 + 3)) m' (29 + 3) < 11 ∨ a325480h32_ex (29 + 3) m' = true := by
  intro m' h1 h2
  exact a325480h32_sl_sound _ _ _ _ 17075 1426 _ rfl a325480h32_g32_1426 m' (by omega) (by omega)

def a325480h32_g33_1441 := ckd1 30 30 11 30 17060 1441 30 1441 30

theorem a325480h32_G33 : ∀ m', 1440 < m' → m' ≤ 18500 →
    a325480h32_cnt (a325480h32_qp (30 + 3)) m' (30 + 3) < 11 ∨ a325480h32_ex (30 + 3) m' = true := by
  intro m' h1 h2
  exact a325480h32_sl_sound _ _ _ _ 17060 1441 _ rfl a325480h32_g33_1441 m' (by omega) (by omega)

def a325480h32_g34_1441 := ckd1 31 31 11 31 17060 1441 31 1441 31

theorem a325480h32_G34 : ∀ m', 1440 < m' → m' ≤ 18500 →
    a325480h32_cnt (a325480h32_qp (31 + 3)) m' (31 + 3) < 11 ∨ a325480h32_ex (31 + 3) m' = true := by
  intro m' h1 h2
  exact a325480h32_sl_sound _ _ _ _ 17060 1441 _ rfl a325480h32_g34_1441 m' (by omega) (by omega)

def a325480h32_g35_1857 := ckd1 32 32 11 32 16644 1857 32 1857 32

theorem a325480h32_G35 : ∀ m', 1856 < m' → m' ≤ 18500 →
    a325480h32_cnt (a325480h32_qp (32 + 3)) m' (32 + 3) < 11 ∨ a325480h32_ex (32 + 3) m' = true := by
  intro m' h1 h2
  exact a325480h32_sl_sound _ _ _ _ 16644 1857 _ rfl a325480h32_g35_1857 m' (by omega) (by omega)

def a325480h32_g36_2176 := ckd1 33 33 11 33 16325 2176 33 2176 33

theorem a325480h32_G36 : ∀ m', 2175 < m' → m' ≤ 18500 →
    a325480h32_cnt (a325480h32_qp (33 + 3)) m' (33 + 3) < 11 ∨ a325480h32_ex (33 + 3) m' = true := by
  intro m' h1 h2
  exact a325480h32_sl_sound _ _ _ _ 16325 2176 _ rfl a325480h32_g36_2176 m' (by omega) (by omega)

def a325480h32_g37_2176 := ckd1 34 34 12 34 9109 2176 34 2176 34

theorem a325480h32_G37 : ∀ m', 2175 < m' → m' ≤ 11284 →
    a325480h32_cnt (a325480h32_qp (34 + 3)) m' (34 + 3) < 12 ∨ a325480h32_ex (34 + 3) m' = true := by
  intro m' h1 h2
  exact a325480h32_sl_sound _ _ _ _ 9109 2176 _ rfl a325480h32_g37_2176 m' (by omega) (by omega)

def a325480h32_g38_2176 := ckd1 35 35 12 35 9109 2176 35 2176 35

theorem a325480h32_G38 : ∀ m', 2175 < m' → m' ≤ 11284 →
    a325480h32_cnt (a325480h32_qp (35 + 3)) m' (35 + 3) < 12 ∨ a325480h32_ex (35 + 3) m' = true := by
  intro m' h1 h2
  exact a325480h32_sl_sound _ _ _ _ 9109 2176 _ rfl a325480h32_g38_2176 m' (by omega) (by omega)

def a325480h32_g39_2176 := ckd1 36 36 12 36 9109 2176 36 2176 36

theorem a325480h32_G39 : ∀ m', 2175 < m' → m' ≤ 11284 →
    a325480h32_cnt (a325480h32_qp (36 + 3)) m' (36 + 3) < 12 ∨ a325480h32_ex (36 + 3) m' = true := by
  intro m' h1 h2
  exact a325480h32_sl_sound _ _ _ _ 9109 2176 _ rfl a325480h32_g39_2176 m' (by omega) (by omega)

theorem OMA.solution : OMA.R_oeis_a325480_R1_H3_R1.H2 := by
  intro i m hi1 hi2 hm0 hmN hT hden
  interval_cases i
  · exact a325480h32_main_n 18 494 52000 8 (by norm_num) (by norm_num) (by decide) (by norm_num)
      (by norm_num) (by unfold a325480h32_cut; norm_num) (by norm_num) a325480h32_G21 a325480h32_top
      m hm0 hmN hT hden
  · exact a325480h32_main_n 19 714 52000 8 (by norm_num) (by norm_num) (by decide) (by norm_num)
      (by norm_num) (by unfold a325480h32_cut; norm_num) (by norm_num) a325480h32_G22 a325480h32_top
      m hm0 hmN hT hden
  · exact a325480h32_main_n 20 714 26011 9 (by norm_num) (by norm_num) (by decide) (by norm_num)
      (by norm_num) (by unfold a325480h32_cut; norm_num) (by norm_num) a325480h32_G23 a325480h32_top
      m hm0 hmN hT hden
  · exact a325480h32_main_n 21 714 26011 9 (by norm_num) (by norm_num) (by decide) (by norm_num)
      (by norm_num) (by unfold a325480h32_cut; norm_num) (by norm_num) a325480h32_G24 a325480h32_top
      m hm0 hmN hT hden
  · exact a325480h32_main_n 22 714 26011 9 (by norm_num) (by norm_num) (by decide) (by norm_num)
      (by norm_num) (by unfold a325480h32_cut; norm_num) (by norm_num) a325480h32_G25 a325480h32_top
      m hm0 hmN hT hden
  · exact a325480h32_main_n 23 825 26011 9 (by norm_num) (by norm_num) (by decide) (by norm_num)
      (by norm_num) (by unfold a325480h32_cut; norm_num) (by norm_num) a325480h32_G26 a325480h32_top
      m hm0 hmN hT hden
  · exact a325480h32_main_n 24 832 26011 9 (by norm_num) (by norm_num) (by decide) (by norm_num)
      (by norm_num) (by unfold a325480h32_cut; norm_num) (by norm_num) a325480h32_G27 a325480h32_top
      m hm0 hmN hT hden
  · exact a325480h32_main_n 25 1078 26011 9 (by norm_num) (by norm_num) (by decide) (by norm_num)
      (by norm_num) (by unfold a325480h32_cut; norm_num) (by norm_num) a325480h32_G28 a325480h32_top
      m hm0 hmN hT hden
  · exact a325480h32_main_n 26 1078 26011 10 (by norm_num) (by norm_num) (by decide) (by norm_num)
      (by norm_num) (by unfold a325480h32_cut; norm_num) (by norm_num) a325480h32_G29 a325480h32_top
      m hm0 hmN hT hden
  · exact a325480h32_main_n 27 1078 26011 10 (by norm_num) (by norm_num) (by decide) (by norm_num)
      (by norm_num) (by unfold a325480h32_cut; norm_num) (by norm_num) a325480h32_G30 a325480h32_top
      m hm0 hmN hT hden
  · exact a325480h32_main_n 28 1078 18500 11 (by norm_num) (by norm_num) (by decide) (by norm_num)
      (by norm_num) (by unfold a325480h32_cut; norm_num) (by norm_num) a325480h32_G31 a325480h32_top
      m hm0 hmN hT hden
  · exact a325480h32_main_n 29 1425 18500 11 (by norm_num) (by norm_num) (by decide) (by norm_num)
      (by norm_num) (by unfold a325480h32_cut; norm_num) (by norm_num) a325480h32_G32 a325480h32_top
      m hm0 hmN hT hden
  · exact a325480h32_main_n 30 1440 18500 11 (by norm_num) (by norm_num) (by decide) (by norm_num)
      (by norm_num) (by unfold a325480h32_cut; norm_num) (by norm_num) a325480h32_G33 a325480h32_top
      m hm0 hmN hT hden
  · exact a325480h32_main_n 31 1440 18500 11 (by norm_num) (by norm_num) (by decide) (by norm_num)
      (by norm_num) (by unfold a325480h32_cut; norm_num) (by norm_num) a325480h32_G34 a325480h32_top
      m hm0 hmN hT hden
  · exact a325480h32_main_n 32 1856 18500 11 (by norm_num) (by norm_num) (by decide) (by norm_num)
      (by norm_num) (by unfold a325480h32_cut; norm_num) (by norm_num) a325480h32_G35 a325480h32_top
      m hm0 hmN hT hden
  · exact a325480h32_main_n 33 2175 18500 11 (by norm_num) (by norm_num) (by decide) (by norm_num)
      (by norm_num) (by unfold a325480h32_cut; norm_num) (by norm_num) a325480h32_G36 a325480h32_top
      m hm0 hmN hT hden
  · exact a325480h32_main_n 34 2175 11284 12 (by norm_num) (by norm_num) (by decide) (by norm_num)
      (by norm_num) (by unfold a325480h32_cut; norm_num) (by norm_num) a325480h32_G37 a325480h32_top
      m hm0 hmN hT hden
  · exact a325480h32_main_n 35 2175 11284 12 (by norm_num) (by norm_num) (by decide) (by norm_num)
      (by norm_num) (by unfold a325480h32_cut; norm_num) (by norm_num) a325480h32_G38 a325480h32_top
      m hm0 hmN hT hden
  · exact a325480h32_main_n 36 2175 11284 12 (by norm_num) (by norm_num) (by decide) (by norm_num)
      (by norm_num) (by unfold a325480h32_cut; norm_num) (by norm_num) a325480h32_G39 a325480h32_top
      m hm0 hmN hT hden

end
