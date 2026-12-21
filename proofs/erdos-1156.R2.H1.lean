import OMAReductions.R_erdos_1156_R2
set_option maxHeartbeats 1000000 in
section
-- Step H1 of reductions/erdos-1156.R2.lean: L18 and L19 of the compiled proof.
namespace OMA.S_erdos_1156
open Filter Classical
noncomputable section
abbrev Graph (n : ℕ) := SimpleGraph (Fin n)
def powN (n : ℕ) (x : ℝ) := (n : ℝ) ^ x
def cutoff : ℕ := (fun m : ℕ => 2 ^ m)^[5] 10000
def err (n : ℕ) : ℝ := min (1/100) (1 / Real.log n)
def L (n : ℕ) : ℝ := Real.log n / Real.log 2
def g (n : ℕ) : ℝ := 2 * L n - 2 * Real.log (L n) / Real.log 2 - 2
def Win (n k : ℕ) : Prop :=
  2 ≤ k ∧ k ≤ n ∧ |(n : ℝ) / k - g n| ≤ 1 / Real.sqrt (L n)
def Base (n k : ℕ) : Prop := Win n (k+1)
variable {n : ℕ}
def num {α : Type} (s : Finset α) (P : α → Prop) : ℝ :=
  ((s.filter P).card : ℝ)
def mass {α : Type} (s : Finset α) (P : α → Prop) : ℝ :=
  num s P / s.card
def fiber {β : Type} (Y : Graph n → β) (b : β) :=
  Finset.univ.filter fun G => Y G = b
abbrev Block (n : ℕ) := Finset (Fin n)
abbrev Fam (n : ℕ) := Finset (Block n)
abbrev Item (n : ℕ) := Fam n × Fam n
def indep (G : Graph n) (U : Block n) : Prop :=
  ∀ u ∈ U, ∀ v ∈ U, ¬ G.Adj u v
def family (a : ℕ) (G : Graph n) : Fam n :=
  Finset.univ.filter fun U => U.card = a ∧ indep G U
def Y (a : ℕ) (G : Graph n) : ℝ := (family a G).card
def unionV (P : Fam n) : Block n := P.biUnion id
def leftV (P : Fam n) : Block n := Finset.univ \ unionV P
def disj (P : Fam n) : Prop := (P : Set (Block n)).Pairwise Disjoint
def d (a : ℕ) : ℝ := Nat.choose a 2
def nu (M a : ℕ) : ℝ := (Nat.choose M a : ℝ) * (2 : ℝ) ^ (-d a)
def pwr (a : ℕ) : ℝ := (2 : ℝ) ^ a
def fibers (a : ℕ) (H : Fam n) := fiber (family a) H
def Sparse (n A : ℕ) (x : ℝ) : Prop :=
  |(A : ℝ) - g n| ≤ 5 ∧ nu n A = powN n x ∧ 504/1000 ≤ x ∧ x ≤ 996/1000
def Dense (n b : ℕ) (y : ℝ) : Prop :=
  |(b : ℝ) - g n| ≤ 5 ∧ nu n b = powN n (1+y) ∧ -1/100 ≤ y ∧ y ≤ 51/100
theorem L12_aux7 (hn : cutoff ≤ n) : 2^200 ≤ L n ∧ 1 < n := by
  let f (x : ℕ) := 2^x
  have H (m : ℕ) : 10000 ≤ f^[m] 10000 := by
    induction m with
    | zero => exact le_rfl
    | succ m ih =>
      rw [Function.iterate_succ_apply']
      exact ih.trans (Nat.lt_two_pow_self (n := _) |>.le)
  have hm : 200 ≤ f^[3] 10000 := le_trans (by norm_num : 200 ≤ (10000:ℕ)) (H 3)
  have he : 2^(2^200) ≤ n := by
    refine le_trans ?_ hn
    change f (f 200) ≤ f^[5] 10000
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    exact Nat.pow_le_pow_right (by norm_num) (Nat.pow_le_pow_right (by norm_num) hm)
  have hn' : 1 < n := lt_of_lt_of_le (by norm_num : 1 < (10000:ℕ)) ((H 5).trans hn)
  refine ⟨?_, hn'⟩
  have hr : (2:ℝ)^(2^200 : ℕ) ≤ n := by exact_mod_cast he
  have hl := Real.log_le_log (by positivity) hr
  rw [Real.log_pow, Nat.cast_pow, Nat.cast_ofNat] at hl
  exact (le_div_iff₀ (Real.log_pos (by norm_num : (1:ℝ) < 2))).mpr hl
theorem L13_aux1 (hn : cutoff ≤ n) :
    10^20 ≤ Real.sqrt (L n) ∧ 10^40 ≤ L n ∧
    0 ≤ Real.log (L n) ∧ (Real.log (L n) + 10)^2 ≤ 1000 * Real.sqrt (L n) ∧
    Real.log (L n) + 10 ≤ Real.sqrt (L n) / 10^6 ∧
    Real.log n = L n * Real.log 2 ∧ (L n)^12 ≤ (n:ℝ) ∧ L n ≤ g n ∧ g n ≤ 2*L n-2 := by
  have hl : 10^40 ≤ L n := le_trans (by norm_num) (L12_aux7 hn).1
  have h1 : (1:ℝ) < n := by exact_mod_cast (L12_aux7 hn).2
  clear hn
  have hp : 0 < L n := by linarith
  have hq := Real.sqrt_pos_of_pos hp
  have hs := Real.sq_sqrt hp.le
  have hr : 10^20 ≤ Real.sqrt (L n) := by nlinarith
  have hy := Real.log_nonneg (show 1 ≤ L n by linarith)
  have hs' := Real.log_sqrt hp.le
  have hb := Real.pow_div_factorial_le_exp (Real.log (Real.sqrt (L n)))
    (Real.log_nonneg (by linarith)) 2
  rw [Real.exp_log hq, hs'] at hb
  norm_num at hb
  have hy2 : (Real.log (L n) + 10)^2 ≤ 1000 * Real.sqrt (L n) := by
    nlinarith [sq_nonneg (Real.log (L n) - 10)]
  have hy' : Real.log (L n) + 10 ≤ Real.sqrt (L n) / 10^6 := by
    nlinarith [mul_le_mul_of_nonneg_right hr hq.le]
  have he : Real.log n = L n * Real.log 2 := by
    unfold L
    rw [div_mul_cancel₀ _ (Real.log_pos (by norm_num : (1:ℝ) < 2)).ne']
  have ha := Real.log_two_gt_d9
  have h0 : 0 < Real.log 2 := by linarith
  have hh : Real.sqrt (L n) ≤ L n := by nlinarith
  refine ⟨hr, hl, hy, hy2, hy', he, ?_, ?_, ?_⟩
  · apply (Real.log_le_log_iff (by positivity) (by linarith)).mp
    rw [Real.log_pow, he]
    norm_num
    nlinarith
  · unfold g
    have h : 2 * Real.log (L n) / Real.log 2 ≤ L n - 2 := by
      rw [div_le_iff₀ h0]
      nlinarith
    linarith
  · unfold g
    linarith [div_nonneg (show 0 ≤ 2 * Real.log (L n) by positivity) h0.le]
theorem L14_aux5 (m : ℕ) : (m.choose 2 : ℝ) = (m:ℝ)*((m:ℝ)-1)/2 := by
  induction m with
  | zero => norm_num
  | succ m ih =>
    rw [Nat.choose_succ_succ, Nat.choose_one_right, Nat.cast_add, ih, Nat.cast_succ]
    ring
theorem L14_aux8 (m : ℕ) (hm : 1 ≤ m) :
    (m:ℝ) * Real.log m - m ≤ Real.log m.factorial ∧
    Real.log m.factorial ≤ (m:ℝ) * Real.log m - m + 1 + Real.log m := by
  induction m, hm using Nat.le_induction with
  | base => norm_num
  | succ m hm ih =>
    have h : (0:ℝ) < m := by exact_mod_cast hm
    have hp : (0:ℝ) < m.factorial := by exact_mod_cast Nat.factorial_pos m
    have hc : (0:ℝ) < m+1 := by positivity
    have h1 := Real.log_le_sub_one_of_pos (div_pos hc h)
    have h2 := Real.one_sub_inv_le_log_of_pos (div_pos hc h)
    rw [Real.log_div hc.ne' h.ne'] at h1 h2
    rw [inv_div] at h2
    have h3 := mul_le_mul_of_nonneg_left h1 h.le
    have h4 := mul_le_mul_of_nonneg_left h2 hc.le
    rw [mul_sub _ (_ / _) _, mul_div_cancel₀ _ h.ne'] at h3
    rw [mul_sub, mul_div_cancel₀ _ hc.ne'] at h4
    rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_succ, Real.log_mul hc.ne' hp.ne']
    constructor <;> linarith
theorem L14_aux10 (hn : cutoff ≤ n) :
    (L n)^3 ≤ (n:ℝ) ∧ 100 ≤ Real.log n ∧ Real.log n ≤ L n ∧
      Real.exp (-(L n)) ≤ err n / 2 := by
  obtain ⟨_,hl,_,_,_,he,hN,_,_⟩ := L13_aux1 hn
  clear hn
  have hl' : 1 ≤ L n := by linarith
  have h1 : 100 ≤ Real.log n := by rw [he]; nlinarith [Real.log_two_gt_d9]
  have h2 : Real.log n ≤ L n := by rw [he]; nlinarith [Real.log_two_lt_d9]
  have h3 := Real.pow_div_factorial_le_exp (L n) (by linarith) 2
  norm_num at h3
  refine ⟨(pow_le_pow_right₀ hl' (by norm_num : 3 ≤ (12:ℕ))).trans hN, h1, h2, ?_⟩
  have hm := one_div_le_one_div_of_le (by norm_num : (0:ℝ) < 100) h1
  rw [err, min_eq_right hm, Real.exp_neg, ← one_div, div_div]
  apply one_div_le_one_div_of_le (by positivity)
  nlinarith
def alpha (n : ℕ) : ℝ :=
  g n + (2 / Real.log 2 - 1/2) * (Real.log (L n) / Real.log 2) / L n +
    1 + 2 / Real.log 2
def expAt (n a : ℕ) := Real.log (nu n a) / Real.log n
def Scale (n a : ℕ) : Prop :=
  1 < n ∧ 1 ≤ a ∧ (a : ℝ) ≤ alpha n ∧ alpha n < (a : ℝ) + 1 ∧ |(a : ℝ) - g n| ≤ 4 ∧
  |expAt n a - (alpha n - a)| ≤ 1/1000 ∧
  |expAt n (a-1) - expAt n a - 1| ≤ 1/1000 ∧
  0 < nu n a ∧ 0 < nu n (a-1)
theorem L18_aux1 (n m : ℕ) (hm : 1 ≤ m) (h : (m:ℝ)^2 + m ≤ n) :
    0 < nu n m ∧
    let x := (m:ℝ)*(Real.log n - Real.log m + 1 - Real.log 2 * (m-1:ℝ)/2)
    x - (2 + Real.log m) ≤ Real.log (nu n m) ∧ Real.log (nu n m) ≤ x := by
  have hm0 : (0:ℝ) < m := by exact_mod_cast hm
  have hn0 : (0:ℝ) < n := by nlinarith
  have hmn : m ≤ n := by exact_mod_cast (show (m:ℝ) ≤ n by nlinarith)
  have hm' : 0 < (m.factorial:ℝ) := by exact_mod_cast Nat.factorial_pos m
  have hc : 0 < (n.choose m:ℝ) := by exact_mod_cast Nat.choose_pos hmn
  have h1 : ((m.factorial:ℝ) * (n.choose m:ℝ)) ≤ (n:ℝ)^m := by
    exact_mod_cast (Nat.descFactorial_eq_factorial_mul_choose n m ▸
      Nat.descFactorial_le_pow n m : m.factorial * n.choose m ≤ n^m)
  have h2 : ((n:ℝ)+1-m)^m ≤ (m.factorial:ℝ) * (n.choose m:ℝ) := by
    have h2 := Nat.pow_sub_le_descFactorial n m
    rw [Nat.descFactorial_eq_factorial_mul_choose] at h2
    have h2' := Nat.cast_le (α := ℝ) |>.mpr h2
    rw [Nat.cast_pow, Nat.cast_sub (by omega), Nat.cast_add, Nat.cast_one, Nat.cast_mul] at h2'
    exact h2'
  have h3 : 0 < (n:ℝ)+1-m := by nlinarith
  have h4 := Real.log_le_log (mul_pos hm' hc) h1
  have h5 := Real.log_le_log (pow_pos h3 _) h2
  rw [Real.log_mul hm'.ne' hc.ne', Real.log_pow] at h4 h5
  have h6 : (m:ℝ)*Real.log n - 1 ≤ m * Real.log ((n:ℝ)+1-m) := by
    have hx := Real.log_le_sub_one_of_pos (div_pos hn0 h3)
    rw [Real.log_div hn0.ne' h3.ne', div_sub_one h3.ne'] at hx
    have hy : (m:ℝ)*(((n:ℝ) - (n+1-m))/(n+1-m)) ≤ 1 := by
      rw [← mul_div_assoc, div_le_iff₀ h3]
      nlinarith
    linarith only [hy,mul_le_mul_of_nonneg_left hx hm0.le]
  have hu : 0 < nu n m := by unfold nu; positivity
  refine ⟨hu, ?_⟩
  intro x
  rw [nu, Real.log_mul hc.ne' (by positivity), Real.log_rpow (by norm_num), d, L14_aux5]
  obtain ⟨hf,hf'⟩ := L14_aux8 m hm
  unfold x
  constructor <;> linarith only [h4,h5,h6,hf,hf']
theorem L18_aux2 (hn : cutoff ≤ n) {m : ℕ} (hm : |(m:ℝ)-g n| ≤ 6) :
    1 ≤ m ∧ (m:ℝ)^2 + m ≤ n ∧ m ≤ 2 * L n ∧
    2 * L n - (m:ℝ) ≤ 4 * Real.log (L n) + 8 := by
  obtain ⟨_,hl,hy,_,_,_,_,hg,_⟩ := L13_aux1 hn
  have hn3 := (L14_aux10 hn).1
  clear hn
  have hp : 0 < L n := by linarith
  have ha := Real.log_two_gt_d9
  have ha0 : 0 < Real.log 2 := by linarith
  have h1 := Real.log_le_log (by norm_num : (0:ℝ) < 2^6)
    (show (2:ℝ)^6 ≤ L n by linarith)
  rw [Real.log_pow] at h1
  norm_num at h1
  have h2 : 12 ≤ 2 * Real.log (L n) / Real.log 2 := (le_div_iff₀ ha0).mpr (by linarith)
  have h3 : 2 * Real.log (L n) / Real.log 2 ≤ 4 * Real.log (L n) :=
    (div_le_iff₀ ha0).mpr (by nlinarith)
  rw [abs_le] at hm
  have hm' : (1:ℝ) ≤ m := by linarith only [hm.1,hl,hg]
  have h4 : (m:ℝ) ≤ 2 * L n := by unfold g at hm; linarith
  refine ⟨by exact_mod_cast hm', ?_, h4, ?_⟩
  · have h5 := mul_le_mul_of_nonneg_right (show 6 ≤ L n by linarith) (sq_nonneg (L n))
    have h6 := pow_le_pow_left₀ (Nat.cast_nonneg (α := ℝ) m) h4 2
    nlinarith only [h5,h6,h4,hl,hn3]
  · unfold g at hm
    linarith only [hm.1,h3]
theorem L18_aux3 (hn : cutoff ≤ n) {m : ℕ} (hm : |(m:ℝ)-g n| ≤ 6) :
    0 < nu n m ∧ |expAt n m - (g n + 1 + 2/Real.log 2 - m)| ≤ 1/10000 := by
  obtain ⟨hm1,hm2,hm3,hm4⟩ := L18_aux2 hn hm
  obtain ⟨hu,hx,hx'⟩ := L18_aux1 n m hm1 hm2
  obtain ⟨hr,hl,hy,_,hy',he,_,_,_⟩ := L13_aux1 hn
  have hn0 := (L14_aux10 hn).2.1
  clear hn
  let a := Real.log 2
  let y := Real.log (L n)
  let R := g n + 1 + 2/a - m
  have hp : 0 < L n := by linarith
  have ha : 0.69 ≤ a := by unfold a; linarith [Real.log_two_gt_d9]
  have ha' : a ≤ 0.70 := by unfold a; linarith [Real.log_two_lt_d9]
  have ha0 : 0 < a := by linarith
  have hm0 : (0:ℝ) < m := by exact_mod_cast hm1
  have hss := Real.sq_sqrt hp.le
  have hs : Real.sqrt (L n) ≤ L n := by nlinarith only [hr,hss]
  have hN : L n * 0.69 ≤ Real.log n := by rw [he]; exact mul_le_mul_of_nonneg_left ha hp.le
  have hN0 : 0 < Real.log n := by linarith
  have hm' := Real.log_le_log hm0 hm3
  rw [Real.log_mul (by norm_num) hp.ne'] at hm'
  have hd := Real.log_le_sub_one_of_pos (show 0 < 2*L n/(m:ℝ) by positivity)
  rw [Real.log_div (by positivity) hm0.ne', Real.log_mul (by norm_num) hp.ne'] at hd
  have hd' := mul_le_mul_of_nonneg_left hd hm0.le
  rw [mul_sub _ (_ / _) _, mul_div_cancel₀ _ hm0.ne'] at hd'
  have hR : a*R = 2*Real.log n - 2*(a+y) + 2 - a*((m:ℝ)-1) := by
    change Real.log n = L n * a at he
    rw [he]
    change a*(2*L n-2*y/a-2+1+2/a-m) = _
    field_simp
    ring
  have hR' : -10 ≤ a*R ∧ a*R ≤ 10 := by
    rw [abs_le] at hm
    have h0 : a*R = a*(g n + 1 - m)+2 := by
      unfold R
      field_simp
      ring
    rw [h0]
    constructor <;> nlinarith only [ha,ha',hm.1,hm.2]
  have hbal : Real.log n * R - (m:ℝ)/2*(a*R) = (2*L n-m)/2*(a*R) := by
    rw [he]
    unfold a
    ring
  have hb : 0 ≤ 2*L n-(m:ℝ) := by linarith only [hm3]
  have hB1 := mul_le_mul_of_nonneg_left hR'.1 hb
  have hB2 := mul_le_mul_of_nonneg_left hR'.2 hb
  have herr : 30*(y+10) ≤ (1/10000)*Real.log n := by
    unfold y
    linarith only [hy',hs,hN,hl]
  refine ⟨hu, ?_⟩
  change |Real.log (nu n m)/Real.log n - R| ≤ _
  rw [abs_le]
  have ht := congrArg (fun z : ℝ => (m:ℝ)*z) hR
  have ht' := mul_le_mul_of_nonneg_left hm' hm0.le
  simp only [a,y] at ht hB1 hB2 hbal herr ha'
  constructor
  · rw [le_sub_iff_add_le, le_div_iff₀ hN0]
    linarith only [hx,ht,ht',hB2,hbal,herr,hm4,hy,hm',ha']
  · rw [sub_le_iff_le_add, div_le_iff₀ hN0]
    linarith only [hx',ht,hd',hB1,hbal,herr,hm4,hy]
theorem L18_aux4 (hn : cutoff ≤ n) :
    let r := g n + 1 + 2/Real.log 2
    r ≤ alpha n ∧ alpha n ≤ r + 1/10000 ∧
    g n + 1 ≤ alpha n ∧ alpha n ≤ g n + 4 := by
  intro r
  obtain ⟨hr,hl,hy,_,hy',_,_,_,_⟩ := L13_aux1 hn
  clear hn
  have hp : 0 < L n := by linarith
  have ha : 0.69 ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
  have ha' : Real.log 2 ≤ 0.70 := by linarith [Real.log_two_lt_d9]
  have ha0 : 0 < Real.log 2 := by linarith
  have hss := Real.sq_sqrt hp.le
  have hs : Real.sqrt (L n) ≤ L n := by nlinarith only [hr,hss]
  have h1 : 1 ≤ 2/Real.log 2 := (le_div_iff₀ ha0).mpr (by linarith)
  have h2 : 2/Real.log 2 ≤ 2.9 := (div_le_iff₀ ha0).mpr (by linarith)
  have h3 : Real.log (L n)/Real.log 2 ≤ 2*Real.log (L n) :=
    (div_le_iff₀ ha0).mpr (by nlinarith only [ha,hy])
  have h4 : 0 ≤ Real.log (L n)/Real.log 2 := by positivity
  let e := (2 / Real.log 2 - 1/2) * (Real.log (L n) / Real.log 2) / L n
  have he : alpha n = r + e := by unfold alpha r e; ring
  have hlo : 0 ≤ e := div_nonneg (mul_nonneg (by linarith) h4) hp.le
  have hhi : e ≤ 1/10000 := by
    unfold e
    apply (div_le_iff₀ hp).mpr
    have h := mul_le_mul_of_nonneg_right (show 2 / Real.log 2 - 1/2 ≤ 3 by linarith) h4
    linarith only [h, h3, hy', hs, hl]
  unfold r at *
  exact ⟨by linarith, by linarith, by linarith, by linarith⟩
theorem L18 (hn : cutoff ≤ n) : Scale n ⌊alpha n⌋₊ := by
  let m := ⌊alpha n⌋₊
  have hn' := (L12_aux7 hn).2
  have hl := (L13_aux1 hn).2.1
  have hg := (L13_aux1 hn).2.2.2.2.2.2.2.1
  obtain ⟨hlow,hhigh,hl',hh'⟩ := L18_aux4 hn
  have ha : 1 ≤ alpha n := by linarith only [hl,hg,hl']
  have hm : 1 ≤ m := Nat.le_floor (by simpa using ha)
  have hlo : (m:ℝ) ≤ alpha n := Nat.floor_le (by linarith only [ha])
  have hhi : alpha n < (m:ℝ) + 1 := Nat.lt_floor_add_one _
  have hmg : |(m:ℝ) - g n| ≤ 4 := by
    rw [abs_le]
    constructor <;> linarith only [hl',hh',hlo,hhi]
  obtain ⟨hu,hx⟩ := L18_aux3 hn (hmg.trans (by norm_num : (4:ℝ) ≤ 6))
  have hmg' : |((m-1 : ℕ):ℝ) - g n| ≤ 6 := by
    rw [Nat.cast_sub hm, Nat.cast_one, abs_le]
    rw [abs_le] at hmg
    constructor <;> linarith only [hmg.1, hmg.2]
  obtain ⟨hv,hy⟩ := L18_aux3 hn hmg'
  refine ⟨hn',hm,hlo,hhi,hmg,?_,?_,hu,hv⟩
  · rw [abs_le] at hx ⊢
    constructor <;> linarith only [hx.1,hx.2,hlow,hhigh]
  · rw [abs_le] at hx hy ⊢
    rw [Nat.cast_sub hm, Nat.cast_one] at hy
    change -(1/1000:ℝ) ≤ expAt n (m-1) - expAt n m - 1 ∧
      expAt n (m-1) - expAt n m - 1 ≤ 1/1000
    constructor <;> linarith only [hx.1,hx.2,hy.1,hy.2]
theorem L19 {a : ℕ} (ha : Scale n a) :
    Sparse n a (expAt n a) ∨ Dense n a (expAt n a - 1) ∨
      Dense n (a-1) (expAt n (a-1) - 1) := by
  obtain ⟨hn,ha,hlo,hhi,hg,hx,hy,hu,hv⟩ := ha
  have hn' : 1 < (n : ℝ) := by exact_mod_cast hn
  have e (i : ℕ) (h : 0 < nu n i) : nu n i = powN n (expAt n i) := by
    unfold powN expAt
    rw [Real.rpow_def_of_pos (by linarith : (0 : ℝ) < n), mul_div_cancel₀ _ (Real.log_pos hn').ne',
      Real.exp_log h]
  have he (i : ℕ) (h : 0 < nu n i) : nu n i = powN n (1+(expAt n i - 1)) := by
    rw [show 1+(expAt n i - 1) = expAt n i by ring]
    exact e i h
  rw [abs_le] at hg hx hy
  by_cases hc : expAt n a < 504/1000
  · right; right
    refine ⟨?_, he _ hv, by linarith, by linarith⟩
    rw [Nat.cast_sub ha, Nat.cast_one, abs_le]
    constructor <;> linarith
  by_cases hd : expAt n a ≤ 996/1000
  · exact Or.inl ⟨by rw [abs_le]; constructor <;> linarith, e _ hu, le_of_not_gt hc, hd⟩
  right; left
  exact ⟨by rw [abs_le]; constructor <;> linarith, he _ hu, by linarith, by linarith⟩
def wt (z : ℝ) (i : ℕ) : ℝ := z^i * (2 : ℝ)^(-d i) / i.factorial
def Hpoly (c : ℕ) (z : ℝ) := ∑ i ∈ Finset.Icc 1 c, wt z i
def distSize (c : ℕ) (z : ℝ) (i : ℕ) := wt z i / Hpoly c z
def Saddle (M K c : ℕ) (z : ℝ) : Prop :=
  0 < z ∧ (∑ i ∈ Finset.Icc 1 c, (i : ℝ)*distSize c z i) = (M : ℝ)/K
def zeta (M K c : ℕ) := Classical.epsilon (Saddle M K c)
def S (M K c : ℕ) : ℝ :=
  let z := zeta M K c
  M * Real.log M - M - K * Real.log K + K + K * Real.log (Hpoly c z) - M * Real.log z
def topCount (M K c : ℕ) : ℝ := K * distSize c (zeta M K c) c
def Dscore (n M K c : ℕ) := S M K c - (topCount M K c)^2 / (2*nu n c)
abbrev Profile := ℕ → ℕ
def edgesIn (c : ℕ) (r : Profile) : ℝ :=
  ∑ i ∈ Finset.Icc 1 c, (r i : ℝ) * d i
def multiplicity (M c : ℕ) (r : Profile) : ℝ :=
  M.factorial / (∏ i ∈ Finset.Icc 1 c, (i.factorial : ℝ) ^ (r i) * (r i).factorial)
def Rounded (n M K c : ℕ) (r : Profile) : Prop :=
  (∑ i ∈ Finset.Icc 1 c, r i) = K ∧ (∑ i ∈ Finset.Icc 1 c, i * r i) = M ∧
  (∀ i ∈ Finset.Icc 1 c, 0 < r i → |(i : ℝ) - (M : ℝ)/K| ≤ 10 * Real.sqrt (L n)) ∧
  (∀ i ∈ Finset.Icc 1 c, i ≠ M/K → i ≠ M/K+1 →
    r i = ⌊K * distSize c (zeta M K c) i⌋₊) ∧
  (∑ i ∈ Finset.Icc 1 c, |(r i : ℝ) - K * distSize c (zeta M K c) i|) ≤ (L n)^4
def Params (n M K c : ℕ) : Prop :=
  85*n ≤ 100*M ∧ M ≤ n ∧ 0 < K ∧
  |(M : ℝ)/K - g n| ≤ 1 ∧ 13/10 ≤ (c : ℝ) - M/(K : ℝ) ∧ (c : ℝ) - M/(K : ℝ) ≤ 3
def ProfileOK (n M K c : ℕ) (r : Profile) : Prop :=
  Rounded n M K c r ∧
  |Real.log (multiplicity M c r) - edgesIn c r * Real.log 2 - S M K c| ≤ (L n)^8
structure Trial (n : ℕ) where
  C : Finset (Item n)
  term : Item n → Graph n → ℝ
  raw : Item n → ℝ
  norm : ℝ
  near : Item n → Item n → Prop
  farCost : Item n → Item n → ℝ
  nearCost : Item n → Item n → ℝ
  loss : ℝ
  cap : ℝ
def pairs (U : Block n) := U.powersetCard 2
def inside (P : Fam n) := P.biUnion pairs
def component (H : Fam n) (U : Block n) : Fam n :=
  H.filter fun V => Relation.ReflTransGen
    (fun X Y => X ∈ H ∧ Y ∈ H ∧ ¬ Disjoint X Y) U V
def regular (n A : ℕ) (H : Fam n) : Prop :=
  (H.card : ℝ) ≤ 2*nu n A ∧
  (∀ U ∈ H, U.card = A ∧ (component H U).card ≤ 1100) ∧
  ∀ U ∈ H, ∀ V ∈ H, U ≠ V → (U ∩ V).card ≤ 1
def typical (n A : ℕ) (H : Fam n) : Prop :=
  regular n A H ∧ num H (fun U => 1 < (component H U).card) ≤
    nu n A * powN n (-2/1000)
def matchings (H : Fam n) (j : ℕ) := H.powerset.filter fun P => P.card = j ∧ disj P
def maxSet (H : Fam n) : Finset ℕ :=
  (Finset.range (H.card + 1)).filter fun j => (matchings H j).Nonempty
def value (A k : ℕ) (H : Fam n) (j : ℕ) : ℝ :=
  Dscore n (n-A*j) (k-j) (A-1) + Real.log (matchings H j).card
def sparseD (A k : ℕ) (H : Fam n) : ℝ :=
  if h : (maxSet H).Nonempty then (maxSet H).sup' h (value A k H) else 0
def thinT (n : ℕ) := powN n (1/4)
variable {A b k : ℕ} {x y : ℝ}
structure ThinSetup (n A k : ℕ) (H : Fam n) (j : ℕ) (r : Profile) : Prop where
  hk : Base n k
  ht : typical n A H
  he : (fibers A H).Nonempty
  hj : j ∈ maxSet H
  high : thinT n ≤ value A k H j
  best : value A k H j = sparseD A k H
  unused : ((H.card - j : ℕ) : ℝ) ≤ 2*nu n A * powN n (-1/750)
  profile : ProfileOK n (n-A*j) (k-j) (A-1) r
variable {H : Fam n} {j : ℕ} {r : Profile}
structure Row where
  rho : ℕ
  lam : ℕ
  u : ℕ
  off : ℕ
def row (y : ℝ) : Row :=
  if y ≤ 75/1000 then ⟨54,167,0,0⟩ else
  if y ≤ 16/100 then ⟨77,238,4300,2724⟩ else
  if y ≤ 25/100 then ⟨89,276,4000,2634⟩ else
  if y ≤ 33/100 then ⟨102,317,3730,2554⟩ else
  if y ≤ 40/100 then ⟨118,369,3540,2484⟩ else
  if y ≤ 46/100 then ⟨128,402,3350,2424⟩ else ⟨140,442,3200,2374⟩
def rho (y : ℝ) := ((row y).rho : ℝ)/1000
def lam (y : ℝ) := ((row y).lam : ℝ)/1000
def pad (y : ℝ) := rho y + 2/1000
def available (b : ℕ) (H : Fam n) := H ∪
  (Finset.univ.filter fun U : Block n => U.card = b+1 ∧ U.powersetCard b ⊆ H)
def packs (b : ℕ) (H : Fam n) (p : ℝ) :=
  (available b H).powerset.filter fun P => disj P ∧ ((unionV P).card : ℝ) ≤ p*n
def logWt (b k : ℕ) (P : Fam n) := S (leftV P).card (k-P.card) (b-1)
def ZZ (b k : ℕ) (H : Fam n) (p : ℝ) :=
  ∑ P ∈ packs b H p, Real.exp (logWt b k P)
def bigT (n : ℕ) := powN n (21/100)
def tests (b : ℕ) (H : Fam n) := (Finset.univ : Block n).powersetCard b \ H
def free (H : Fam n) (U : Block n) := pairs U \ inside H
def exceptional (b : ℕ) (H : Fam n) :=
  (tests b H).filter fun U => 2 ≤ (pairs U ∩ inside H).card
def fair (F : Fam n) := 1 / pwr F.card
def RegularB (b : ℕ) (y : ℝ) (H : Fam n) : Prop :=
  (∀ v : Fin n, num (inside H) (fun e => v ∈ e) ≤ powN n (max 0 y + 1/10000)) ∧
  (H.card : ℝ) ≤ powN n (1+y+1/10000) ∧
  (∑ U ∈ exceptional b H, fair (free H U)) ≤ powN n (56/100)
def bias (b : ℕ) (H : Fam n) (e : Block n) :=
  2*mass (fibers b H) (fun G => indep G e) - 1
def goodPack (b : ℕ) (H P : Fam n) : Prop :=
  (-(powN n (109/100)) ≤ ∑ e ∈ pairs (leftV P), bias b H e) ∧
  num H (fun U => 68*b ≤ 100*(U \ leftV P).card ∧ ∀ V ∈ P, ¬ U ⊆ V) ≤ powN n (6/100)
def chosen (b _k : ℕ) (y : ℝ) (H : Fam n) :=
  (packs b H (pad y)).filter (goodPack b H)
def HalfGood (b k : ℕ) (y : ℝ) (H : Fam n) : Prop :=
  ZZ b k H (pad y)/2 ≤ ∑ P ∈ chosen b k y H, Real.exp (logWt b k P)
def Good (b k : ℕ) (y : ℝ) (H : Fam n) : Prop :=
  RegularB b y H ∧ ((available b H \ H).card : ℝ) ≤ powN n (53/100) ∧ HalfGood b k y H
def retained (b k : ℕ) (y : ℝ) (H : Fam n) (M K : ℕ) :=
  (chosen b k y H).filter fun P => (leftV P).card = M ∧ P.card + K = k
structure Batch (n b k : ℕ) (y : ℝ) (H : Fam n) (M K : ℕ) (r : Profile) : Prop where
  hk : Base n k
  he : (fibers b H).Nonempty
  hg : Good b k y H
  ne : (retained b k y H M K).Nonempty
  params : Params n M K (b-1)
  score : bigT n - 4*Real.log n ≤ Real.log (retained b k y H M K).card + S M K (b-1)
  prof : ProfileOK n M K (b-1) r
variable {M K : ℕ}
end
end OMA.S_erdos_1156
theorem OMA.solution : OMA.R_erdos_1156_R2.H1 := by
  intro n hn
  rcases OMA.S_erdos_1156.L19 (OMA.S_erdos_1156.L18 hn) with h | h | h
  · exact Or.inl ⟨_, _, h⟩
  · exact Or.inr ⟨_, _, h⟩
  · exact Or.inr ⟨_, _, h⟩
