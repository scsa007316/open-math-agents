import OMAReductions.R_Erdos542_erdos_542_variants_one_add_little_o_R2_H2_R1_H2_R1
open Filter (atTop)
open Nat (mod_lt)
open Real


/-!
# Certificates for the bounded-cutoff Erdős 542 window (step R2.H2)

`sum_le_charge`) and #909280/#909289 (residue-dependent weight tables).

New here: the quotient band `n/m = t` is bounded with a sliding window instead of a
subdivision `Q`, so the certificate condition becomes one inequality
`∑_t (∑_s c t s) * log ((t+1)/t) ≤ B` with `K - 1` logarithms, and no large kernel sum.
-/

namespace WindowCertQ
open Finset

/-- Transfer with sub-bands `z = ⌊Q n/m⌋`: the multiples `j a` of `a` have index `⌊z_a/j⌋`.
Generalizes 's lemma (note #909295), which is the case `Q = 1`. -/
theorem sum_le_charge_Q {n K B Q : ℕ} (hB : 0 < B) (hQ : 0 < Q) (A : Finset ℕ)
    (hA : A ⊆ Icc 1 n) (sep : (A : Set ℕ).Pairwise fun a b => n < a.lcm b)
    (cut : ∀ a ∈ A, n < K*a)
    (c : ℕ → ℕ → ℝ) (hc : ∀ t s, 0 ≤ c t s)
    (cover : ∀ z, Q ≤ z → z < Q*K → ∀ s < B,
      1 ≤ ∑ j ∈ Icc 1 (z/Q), c (z/j) (s*j%B) / j) :
    ∑ a ∈ A, (1:ℝ)/a ≤ ∑ m ∈ Icc 1 n, c ((Q*n)/m) (m%B) / m := by
  classical
  let M (a : ℕ) := (Icc 1 (n/a)).image (fun j => a*j)
  have bounds {a} (ha : a ∈ A) : 0<a ∧ a≤n := mem_Icc.1 (hA ha)
  have sub {a} (ha : a ∈ A) : M a ⊆ Icc 1 n := by
    intro m hm
    obtain ⟨j,hj,rfl⟩ := mem_image.1 hm
    have hj' := mem_Icc.1 hj
    exact mem_Icc.2 ⟨Nat.mul_pos (bounds ha).1 hj'.1, by
      simpa [mul_comm] using (Nat.le_div_iff_mul_le (bounds ha).1).1 hj'.2⟩
  have disj : (A : Set ℕ).PairwiseDisjoint M := by
    intro a ha b hb hab
    apply disjoint_left.2
    intro m hm hn'
    obtain ⟨j,_,hj⟩ := mem_image.1 hm
    obtain ⟨k,_,hk⟩ := mem_image.1 hn'
    have hd := Nat.lcm_dvd (show a ∣ m from ⟨j,hj.symm⟩) (show b ∣ m from ⟨k,hk.symm⟩)
    have hm' := mem_Icc.1 (sub ha hm)
    exact (not_lt_of_ge hm'.2) ((sep ha hb hab).trans_le (Nat.le_of_dvd hm'.1 hd))
  calc
    _ ≤ ∑ a ∈ A, ∑ m ∈ M a, c ((Q*n)/m) (m%B) / m := by
      apply sum_le_sum
      intro a ha
      have pa := (bounds ha).1
      have hz1 : Q ≤ Q*n/a := (Nat.le_div_iff_mul_le pa).2
        (Nat.mul_le_mul_left Q (bounds ha).2)
      have hz2 : Q*n/a < Q*K := (Nat.div_lt_iff_lt_mul pa).2 (by
        have := cut a ha
        calc Q*n < Q*(K*a) := Nat.mul_lt_mul_of_pos_left this hQ
          _ = Q*K*a := by ring)
      have h := cover (Q*n/a) hz1 hz2 (a%B) (mod_lt _ hB)
      have hq : Q*n/a/Q = n/a := by
        rw [Nat.div_div_eq_div_mul, mul_comm a Q, Nat.mul_div_mul_left n a hQ]
      rw [hq] at h
      rw [sum_image (fun j _ k _ hj => Nat.eq_of_mul_eq_mul_left pa hj)]
      apply (div_le_iff₀ (by exact_mod_cast pa : (0:ℝ) < a)).2
      rw [sum_mul]
      refine h.trans_eq (sum_congr rfl ?_)
      intro j hj
      rw [Nat.div_div_eq_div_mul, Nat.mod_mul_mod, Nat.cast_mul]
      have pj := (mem_Icc.1 hj).1
      have haR : (a : ℝ) ≠ 0 := by positivity
      have hjR : (j : ℝ) ≠ 0 := by positivity
      field_simp
    _ = ∑ m ∈ A.biUnion M, c ((Q*n)/m) (m%B)/m := (sum_biUnion disj).symm
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg (fun m hm => by
      obtain ⟨a,ha,hm⟩ := mem_biUnion.1 hm
      exact sub ha hm) (fun _ _ _ => div_nonneg (hc ..) (Nat.cast_nonneg _))

/-- `B` consecutive integers meet every residue class mod `B` at most once. -/
lemma sum_Ico_mod_le {B k : ℕ} (f : ℕ → ℝ) (hf : ∀ s, 0 ≤ f s) (F : Finset ℕ)
    (hF : F ⊆ Ico k (k+B)) :
    ∑ m ∈ F, f (m%B) ≤ ∑ s ∈ range B, f s := by
  classical
  have inj : Set.InjOn (· % B) (F : Set ℕ) := by
    intro x hx y hy hxy
    have hx' := mem_Ico.1 (hF hx)
    have hy' := mem_Ico.1 (hF hy)
    simp only at hxy
    rcases le_total x y with h | h
    · have hd : B ∣ y - x := (Nat.modEq_iff_dvd' h).1 hxy
      have : y - x = 0 := Nat.eq_zero_of_dvd_of_lt hd (by omega)
      omega
    · have hd : B ∣ x - y := (Nat.modEq_iff_dvd' h).1 hxy.symm
      have : x - y = 0 := Nat.eq_zero_of_dvd_of_lt hd (by omega)
      omega
  rw [← sum_image inj]
  apply sum_le_sum_of_subset_of_nonneg
  · intro s hs
    obtain ⟨m, hm, rfl⟩ := mem_image.1 hs
    have hk := mem_Ico.1 (hF hm)
    exact mem_range.2 (mod_lt _ (by omega))
  · intro s _ _; exact hf s

/-- Sliding window: a residue-weighted reciprocal sum over integers in `(L, R]`, all `≥ B`,
is at most `(∑_s w s)/B` times the harmonic sum over `(L-B, R]`. -/
theorem window_bound {B L R : ℕ} (hB : 0 < B) (hL : B ≤ L) (w : ℕ → ℝ) (hw : ∀ s, 0 ≤ w s)
    (F : Finset ℕ) (hF : F ⊆ Ioc L R) :
    ∑ m ∈ F, w (m%B) / m ≤
      (∑ s ∈ range B, w s) / B * ∑ k ∈ Ioc (L-B) R, (1:ℝ)/k := by
  classical
  have hBR : (0:ℝ) < B := mod_cast hB
  -- pointwise: 1/m ≤ (1/B) ∑_{k ∈ (m-B, m]} 1/k
  have point (m : ℕ) (hm : m ∈ F) :
      w (m%B) / m ≤ ∑ k ∈ Ioc (m-B) m, w (m%B) / B * (1/(k:ℝ)) := by
    have hm' := mem_Ioc.1 (hF hm)
    have mpos : (0:ℝ) < m := by exact_mod_cast (show 0 < m by omega)
    have each : ∀ k ∈ Ioc (m-B) m, w (m%B) / B * (1/(m:ℝ)) ≤ w (m%B) / B * (1/(k:ℝ)) := by
      intro k hk
      have hk' := mem_Ioc.1 hk
      have kpos : (0:ℝ) < k := by exact_mod_cast (show 0 < k by omega)
      apply mul_le_mul_of_nonneg_left _ (div_nonneg (hw _) hBR.le)
      exact one_div_le_one_div_of_le kpos (by exact_mod_cast hk'.2)
    have hcard : (Ioc (m-B) m).card = B := by
      rw [Nat.card_Ioc]; omega
    calc w (m%B) / m = ∑ k ∈ Ioc (m-B) m, w (m%B) / B * (1/(m:ℝ)) := by
          rw [sum_const, hcard, nsmul_eq_mul]; field_simp
      _ ≤ _ := sum_le_sum each
  calc ∑ m ∈ F, w (m%B) / m
      ≤ ∑ m ∈ F, ∑ k ∈ Ioc (m-B) m, w (m%B) / B * (1/(k:ℝ)) := sum_le_sum point
    _ = ∑ m ∈ F, ∑ k ∈ Ioc (L-B) R,
          if k ∈ Ioc (m-B) m then w (m%B) / B * (1/(k:ℝ)) else 0 := by
        apply sum_congr rfl
        intro m hm
        have hm' := mem_Ioc.1 (hF hm)
        rw [← sum_filter]
        apply sum_congr _ (fun _ _ => rfl)
        ext k
        simp only [mem_filter, mem_Ioc]
        constructor
        · intro h; exact ⟨⟨by omega, by omega⟩, h⟩
        · intro h; exact h.2
    _ = ∑ k ∈ Ioc (L-B) R, ∑ m ∈ F,
          if k ∈ Ioc (m-B) m then w (m%B) / B * (1/(k:ℝ)) else 0 := sum_comm
    _ = ∑ k ∈ Ioc (L-B) R, (∑ m ∈ F.filter (fun m => k ∈ Ioc (m-B) m), w (m%B)) / B
          * (1/(k:ℝ)) := by
        apply sum_congr rfl
        intro k _
        rw [sum_filter, sum_div, sum_mul]
        apply sum_congr rfl
        intro m _
        split_ifs <;> simp
    _ ≤ ∑ k ∈ Ioc (L-B) R, (∑ s ∈ range B, w s) / B * (1/(k:ℝ)) := by
        apply sum_le_sum
        intro k hk
        have kpos : (0:ℝ) < k := by
          have := (mem_Ioc.1 hk).1; exact_mod_cast (show 0 < k by omega)
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        apply div_le_div_of_nonneg_right _ hBR.le
        apply sum_Ico_mod_le w hw
        intro m hm
        have h := (mem_filter.1 hm).2
        have h' := mem_Ioc.1 h
        exact mem_Ico.2 ⟨h'.2, by omega⟩
    _ = _ := by rw [mul_sum]


/-- Harmonic tail against the logarithm (as in 's reduction PR #125687). -/
lemma harmonic_le_log {a b : ℕ} (ha : 1 ≤ a) (hab : a ≤ b) :
    ∑ k ∈ Ioc a b, (1:ℝ)/k ≤ log b - log a := by
  induction b, hab using Nat.le_induction with
  | base => simp
  | succ b hab ih =>
    rw [sum_Ioc_succ_top hab]
    have hb : (0:ℝ) < b := by exact_mod_cast (show 0 < b by omega)
    have h := log_le_sub_one_of_pos (show (0:ℝ) < (b:ℝ)/((b:ℝ)+1) by positivity)
    rw [log_div hb.ne' (by positivity)] at h
    have e : (b:ℝ)/((b:ℝ)+1) - 1 = -(1/((b:ℝ)+1)) := by field_simp; ring
    push_cast
    linarith

/-- Integers with quotient `N/m = t ≥ 1` lie in `(N/(t+1), N/t]`. -/
lemma band_sub' {N t m : ℕ} (hm : 1 ≤ m) (ht : 1 ≤ t) (h : N/m = t) :
    m ∈ Ioc (N/(t+1)) (N/t) := by
  subst h
  refine mem_Ioc.2 ⟨?_, ?_⟩
  · apply (Nat.div_lt_iff_lt_mul (Nat.succ_pos _)).2
    have := Nat.lt_mul_div_succ N (show 0 < m by omega)
    simpa [mul_comm] using this
  · apply (Nat.le_div_iff_mul_le (by omega)).2
    rw [mul_comm]; exact Nat.div_mul_le_self N m

/-- The band's logarithmic length, with an explicit error. -/
lemma log_gap {n t B : ℕ} (ht : 1 ≤ t) (hn : 2*(B+1)*(t+1) ≤ n) :
    log ((n/t : ℕ) : ℝ) - log ((n/(t+1) - B : ℕ) : ℝ) ≤
      log (((t:ℝ)+1)/t) + 2*((B:ℝ)+1)*((t:ℝ)+1)/n := by
  have tR : (1:ℝ) ≤ t := mod_cast ht
  have nR : (2*((B:ℝ)+1)*((t:ℝ)+1)) ≤ n := mod_cast hn
  have npos : (0:ℝ) < n := by nlinarith
  set ε : ℝ := ((B:ℝ)+1)*((t:ℝ)+1)/n with hε
  have εpos : 0 < ε := by positivity
  have εhalf : ε ≤ 1/2 := by
    rw [hε, div_le_iff₀ npos]; linarith
  -- x = n/t (floor), y = n/(t+1) - B (floor)
  have hq : B + 1 ≤ n/(t+1) := by
    apply (Nat.le_div_iff_mul_le (by omega)).2; nlinarith
  have hxle : (((n/t : ℕ)) : ℝ) ≤ (n:ℝ)/t := Nat.cast_div_le
  have hxpos : (0:ℝ) < ((n/t : ℕ) : ℝ) := by
    have : 1 ≤ n/t := (Nat.le_div_iff_mul_le (by omega)).2 (by nlinarith)
    exact_mod_cast (show 0 < n/t by omega)
  have hqlow : (n:ℝ)/((t:ℝ)+1) - 1 ≤ ((n/(t+1) : ℕ) : ℝ) := by
    have h := Nat.lt_mul_div_succ n (show 0 < t+1 by omega)
    have h' : (n:ℝ) < ((t:ℝ)+1) * (((n/(t+1) : ℕ) : ℝ) + 1) := mod_cast h
    rw [div_sub_one (by positivity), div_le_iff₀ (by positivity)]
    linarith
  have hy : (n:ℝ)/((t:ℝ)+1) * (1-ε) ≤ ((n/(t+1) - B : ℕ) : ℝ) := by
    rw [Nat.cast_sub (by omega)]
    have e : (n:ℝ)/((t:ℝ)+1) * (1-ε) = (n:ℝ)/((t:ℝ)+1) - 1 - B := by
      rw [hε]; field_simp; ring
    rw [e]; linarith
  have hlow_pos : (0:ℝ) < (n:ℝ)/((t:ℝ)+1) * (1-ε) := by
    apply mul_pos (by positivity); linarith
  have hypos := hlow_pos.trans_le hy
  have ratio : ((n/t : ℕ) : ℝ) / ((n/(t+1) - B : ℕ) : ℝ) ≤ ((t:ℝ)+1)/t * (1/(1-ε)) := by
    calc ((n/t : ℕ) : ℝ) / ((n/(t+1) - B : ℕ) : ℝ)
        ≤ ((n:ℝ)/t) / ((n:ℝ)/((t:ℝ)+1) * (1-ε)) :=
          div_le_div₀ (by positivity) hxle hlow_pos hy
      _ = _ := by
          have : (1:ℝ) - ε ≠ 0 := by linarith
          field_simp
  have l1 : log (1/(1-ε)) ≤ 2*ε := by
    have h := log_le_sub_one_of_pos (show (0:ℝ) < 1/(1-ε) by
      apply div_pos one_pos; linarith)
    have hne : (1:ℝ)-ε ≠ 0 := by linarith
    have e : 1/(1-ε) - 1 = ε/(1-ε) := by field_simp; ring
    have e2 : ε/(1-ε) ≤ 2*ε := by
      rw [div_le_iff₀ (by linarith)]; nlinarith
    linarith
  calc log ((n/t : ℕ) : ℝ) - log ((n/(t+1) - B : ℕ) : ℝ)
      = log (((n/t : ℕ) : ℝ) / ((n/(t+1) - B : ℕ) : ℝ)) :=
        (log_div hxpos.ne' hypos.ne').symm
    _ ≤ log (((t:ℝ)+1)/t * (1/(1-ε))) :=
        log_le_log (div_pos hxpos hypos) ratio
    _ = log (((t:ℝ)+1)/t) + log (1/(1-ε)) :=
        log_mul (by positivity) (by
          apply ne_of_gt; apply div_pos one_pos; linarith)
    _ ≤ _ := by
        have : 2*ε = 2*((B:ℝ)+1)*((t:ℝ)+1)/n := by rw [hε]; ring
        linarith

/-- **Certificate theorem with sub-bands.** A table `c z s` (`Q ≤ z < Q K`, `s < B`) whose local
covers `∑_{j ≤ z/Q} c (z/j) (s j mod B) / j` are `≥ 1` and whose logarithmic mass
`∑_z (∑_s c z s) log ((z+1)/z)` is `≤ B` proves the cutoff-`K` window bound `1 + o(1)`. -/
theorem window_of_certificate_Q {K B Q : ℕ} (hB : 0 < B) (hQ : 0 < Q)
    (c : ℕ → ℕ → ℝ) (hc : ∀ t s, 0 ≤ c t s)
    (cover : ∀ z, Q ≤ z → z < Q*K → ∀ s < B,
      1 ≤ ∑ j ∈ Icc 1 (z/Q), c (z/j) (s*j%B) / j)
    (hlog : ∑ z ∈ Ico Q (Q*K), (∑ s ∈ range B, c z s) * log (((z:ℝ)+1)/z) ≤ B) :
    ∀ η : ℝ, 0 < η → ∀ᶠ n : ℕ in atTop, ∀ A : Finset ℕ, A ⊆ Icc 1 n →
      (A : Set ℕ).Pairwise (fun a b => n < a.lcm b) → (∀ a ∈ A, n < K*a) →
      ∑ a ∈ A, (1:ℝ)/a ≤ 1 + η := by
  intro η hη
  classical
  set c' : ℕ → ℕ → ℝ := fun t s => if Q ≤ t ∧ t < Q*K then c t s else 0 with hc'
  have hc'0 : ∀ t s, 0 ≤ c' t s := by
    intro t s; simp only [hc']; split_ifs
    · exact hc t s
    · exact le_rfl
  have cover' : ∀ z, Q ≤ z → z < Q*K → ∀ s < B,
      1 ≤ ∑ j ∈ Icc 1 (z/Q), c' (z/j) (s*j%B) / j := by
    intro z hz hzK s hs
    refine (cover z hz hzK s hs).trans_eq (sum_congr rfl ?_)
    intro j hj
    have hj' := mem_Icc.1 hj
    have hjQ : j*Q ≤ z := (Nat.le_div_iff_mul_le hQ).1 hj'.2
    have h1 : Q ≤ z/j := (Nat.le_div_iff_mul_le (by omega)).2 (by linarith)
    have h2 : z/j < Q*K := lt_of_le_of_lt (Nat.div_le_self z j) hzK
    simp [hc', h1, h2]
  set S : ℕ → ℝ := fun t => ∑ s ∈ range B, c t s with hS
  have hS0 : ∀ t, 0 ≤ S t := fun t => sum_nonneg (fun s _ => hc t s)
  set E : ℝ := ∑ z ∈ Ico Q (Q*K), S z / B * (2*((B:ℝ)+1)*((z:ℝ)+1)) with hE
  obtain ⟨N0, hN0⟩ := exists_nat_gt (E/η)
  refine Filter.eventually_atTop.2 ⟨max N0 (2*(B+1)*(Q*K+1)) + 1, ?_⟩
  intro n hn A hA sep cut
  have hnK : 2*(B+1)*(Q*K+1) ≤ n := by
    have := le_max_right N0 (2*(B+1)*(Q*K+1)); omega
  have hnN : N0 ≤ n := by
    have := le_max_left N0 (2*(B+1)*(Q*K+1)); omega
  have hnQ : n ≤ Q*n := Nat.le_mul_of_pos_left n hQ
  have npos : (0:ℝ) < ((Q*n : ℕ) : ℝ) := by exact_mod_cast Nat.mul_pos hQ (show 0 < n by omega)
  have BR : (0:ℝ) < B := mod_cast hB
  have step1 := sum_le_charge_Q hB hQ A hA sep cut c' hc'0 cover'
  have step2 : ∑ m ∈ Icc 1 n, c' ((Q*n)/m) (m%B) / m =
      ∑ z ∈ Ico Q (Q*K), ∑ m ∈ (Icc 1 n).filter (fun m => (Q*n)/m = z), c z (m%B) / m := by
    rw [← sum_fiberwise_of_maps_to (g := fun m => (Q*n)/m) (t := range (Q*n+1))
      (fun m _ => mem_range.2 (Nat.lt_succ_of_le (Nat.div_le_self (Q*n) m)))]
    symm
    calc ∑ z ∈ Ico Q (Q*K), ∑ m ∈ (Icc 1 n).filter (fun m => (Q*n)/m = z), c z (m%B) / m
        = ∑ z ∈ Ico Q (Q*K), ∑ m ∈ (Icc 1 n).filter (fun m => (Q*n)/m = z),
            c' ((Q*n)/m) (m%B) / m := by
          apply sum_congr rfl
          intro z hz
          have hz' := mem_Ico.1 hz
          apply sum_congr rfl
          intro m hm
          rw [(mem_filter.1 hm).2]
          simp [hc', hz'.1, hz'.2]
      _ = _ := by
          apply sum_subset
          · intro z hz
            have := mem_Ico.1 hz
            exact mem_range.2 (by nlinarith)
          · intro z _ hz
            apply sum_eq_zero
            intro m hm
            rw [(mem_filter.1 hm).2]
            have : ¬ (Q ≤ z ∧ z < Q*K) := fun h => hz (mem_Ico.2 h)
            simp [hc', this]
  have step3 : ∀ z ∈ Ico Q (Q*K),
      ∑ m ∈ (Icc 1 n).filter (fun m => (Q*n)/m = z), c z (m%B) / m ≤
        S z / B * (log (((z:ℝ)+1)/z) + 2*((B:ℝ)+1)*((z:ℝ)+1)/((Q*n : ℕ) : ℝ)) := by
    intro z hz
    have hz' := mem_Ico.1 hz
    have hz1 : 1 ≤ z := le_trans hQ hz'.1
    have hnt : 2*(B+1)*(z+1) ≤ Q*n := le_trans (le_trans (by
      apply Nat.mul_le_mul_left; omega) hnK) hnQ
    have hq : B + 1 ≤ (Q*n)/(z+1) := by
      apply (Nat.le_div_iff_mul_le (by omega)).2; nlinarith
    have hw := window_bound hB (L := (Q*n)/(z+1)) (R := (Q*n)/z) (by omega) (c z) (hc z) ((Icc 1 n).filter (fun m => (Q*n)/m = z))
      (fun m hm => band_sub' (mem_Icc.1 (mem_filter.1 hm).1).1 hz1 (mem_filter.1 hm).2)
    have hab : (Q*n)/(z+1) - B ≤ (Q*n)/z :=
      le_trans (Nat.sub_le _ _) (Nat.div_le_div_left (by omega) (by omega))
    have hh := harmonic_le_log (a := (Q*n)/(z+1) - B) (b := (Q*n)/z) (by omega) hab
    have hg := log_gap (B := B) hz1 hnt
    calc _ ≤ S z / B * ∑ k ∈ Ioc ((Q*n)/(z+1) - B) ((Q*n)/z), (1:ℝ)/k := hw
      _ ≤ S z / B * (log (((Q*n)/z : ℕ) : ℝ) - log (((Q*n)/(z+1) - B : ℕ) : ℝ)) :=
          mul_le_mul_of_nonneg_left hh (div_nonneg (hS0 z) BR.le)
      _ ≤ _ := mul_le_mul_of_nonneg_left hg (div_nonneg (hS0 z) BR.le)
  have split : ∑ z ∈ Ico Q (Q*K), S z / B *
        (log (((z:ℝ)+1)/z) + 2*((B:ℝ)+1)*((z:ℝ)+1)/((Q*n : ℕ) : ℝ))
      = (∑ z ∈ Ico Q (Q*K), S z * log (((z:ℝ)+1)/z)) / B + E / ((Q*n : ℕ) : ℝ) := by
    rw [hE, sum_div, sum_div, ← sum_add_distrib]
    apply sum_congr rfl
    intro z _
    field_simp
  have main : (∑ z ∈ Ico Q (Q*K), S z * log (((z:ℝ)+1)/z)) / B ≤ 1 := by
    rw [div_le_one BR]; exact hlog
  have err : E / ((Q*n : ℕ) : ℝ) ≤ η := by
    have h1 : E / η < ((Q*n : ℕ) : ℝ) :=
      lt_of_lt_of_le hN0 (by exact_mod_cast (le_trans hnN hnQ))
    rw [div_lt_iff₀ hη] at h1
    rw [div_le_iff₀ npos]; linarith
  calc ∑ a ∈ A, (1:ℝ)/a ≤ ∑ m ∈ Icc 1 n, c' ((Q*n)/m) (m%B) / m := step1
    _ = _ := step2
    _ ≤ _ := sum_le_sum step3
    _ = _ := split
    _ ≤ 1 + η := by linarith

end WindowCertQ




namespace Cert300
open Finset

inductive Tr where
  | lf (v : List ℕ)
  | nd (l r : Tr)

/-- Binary lookup: the root splits indices by parity. -/
def Tr.get : Tr → ℕ → List ℕ
  | .lf v, _ => v
  | .nd l r, i => if i % 2 = 0 then Tr.get l (i/2) else Tr.get r (i/2)

def G (s : ℕ) : ℕ :=
  match Nat.gcd s 6 with
  | 1 => 0 | 2 => 1 | 3 => 2 | _ => 3

def table : Tr := (.nd (.nd (.nd (.nd (.nd (.nd (.nd (.nd (.nd (.nd (.lf [1000000002, 2000000003, 1414285716, 2000000003]) (.lf [2847201, 0, 0, 0])) (.lf [9984955, 0, 0, 0])) (.nd (.lf [28499912, 0, 0, 0]) (.lf [6267605, 0, 0, 0]))) (.nd (.nd (.nd (.lf [10692053, 0, 0, 0]) (.lf [627205, 0, 0, 0])) (.lf [19693448, 0, 0, 0])) (.nd (.lf [24991272, 0, 0, 0]) (.lf [19841681, 0, 0, 0])))) (.nd (.nd (.nd (.nd (.lf [27709383, 0, 0, 0]) (.lf [3928626, 0, 0, 0])) (.lf [21880830, 0, 0, 0])) (.nd (.lf [10501956, 0, 0, 0]) (.lf [9551924, 0, 0, 0]))) (.nd (.nd (.lf [32665653, 0, 0, 0]) (.lf [4193943, 0, 0, 0])) (.nd (.lf [0, 0, 0, 0]) (.lf [5965732, 0, 0, 0]))))) (.nd (.nd (.nd (.nd (.nd (.lf [0, 0, 0, 0]) (.lf [8602449, 0, 0, 0])) (.lf [6998697, 0, 0, 0])) (.nd (.lf [5437995, 0, 0, 0]) (.lf [0, 0, 0, 0]))) (.nd (.nd (.nd (.lf [22370020, 0, 0, 0]) (.lf [1132568, 0, 0, 0])) (.lf [7326848, 0, 0, 0])) (.nd (.lf [15242112, 0, 0, 0]) (.lf [7677714, 0, 0, 0])))) (.nd (.nd (.nd (.nd (.lf [56428572, 0, 0, 0]) (.lf [0, 0, 0, 0])) (.lf [8546904, 0, 0, 0])) (.nd (.lf [0, 0, 0, 0]) (.lf [16354061, 0, 0, 0]))) (.nd (.nd (.lf [28221129, 0, 0, 0]) (.lf [1687522, 0, 0, 0])) (.nd (.lf [17858971, 0, 0, 0]) (.lf [7513206, 0, 0, 0])))))) (.nd (.nd (.nd (.nd (.nd (.nd (.lf [0, 0, 0, 0]) (.lf [9260076, 0, 0, 0])) (.lf [8125127, 0, 0, 0])) (.nd (.lf [21415577, 0, 0, 0]) (.lf [1191463, 0, 0, 0]))) (.nd (.nd (.nd (.lf [22038042, 0, 0, 0]) (.lf [0, 0, 0, 0])) (.lf [13860507, 0, 0, 0])) (.nd (.lf [22990065, 0, 0, 0]) (.lf [11969560, 0, 0, 0])))) (.nd (.nd (.nd (.nd (.lf [24680978, 0, 0, 0]) (.lf [1668037, 0, 0, 0])) (.lf [12709502, 0, 0, 0])) (.nd (.lf [9609211, 0, 0, 0]) (.lf [3860207, 0, 0, 0]))) (.nd (.nd (.lf [13797728, 0, 0, 0]) (.lf [0, 0, 0, 0])) (.nd (.lf [4859322, 0, 0, 0]) (.lf [4428292, 0, 0, 0]))))) (.nd (.nd (.nd (.nd (.nd (.lf [23834499, 0, 0, 0]) (.lf [4884976, 0, 0, 0])) (.lf [4553271, 0, 0, 0])) (.nd (.lf [15982213, 0, 0, 0]) (.lf [7766921, 0, 0, 0]))) (.nd (.nd (.lf [22394630, 0, 0, 0]) (.lf [1546502, 0, 0, 0])) (.nd (.lf [1725312, 0, 0, 0]) (.lf [11223814, 0, 0, 0])))) (.nd (.nd (.nd (.nd (.lf [11680276, 0, 0, 0]) (.lf [0, 0, 0, 0])) (.lf [8869173, 0, 0, 0])) (.nd (.lf [18654594, 0, 0, 0]) (.lf [22978657, 0, 0, 0]))) (.nd (.nd (.lf [10600035, 0, 0, 0]) (.lf [8797650, 0, 0, 0])) (.nd (.lf [17858971, 0, 0, 0]) (.lf [6738252, 0, 0, 0]))))))) (.nd (.nd (.nd (.nd (.nd (.nd (.nd (.lf [28571429, 28571429, 0, 0]) (.lf [7483399, 0, 0, 0])) (.lf [2351367, 0, 0, 0])) (.nd (.lf [16604842, 0, 0, 0]) (.lf [6267605, 0, 0, 0]))) (.nd (.nd (.nd (.lf [34501577, 0, 0, 0]) (.lf [627205, 0, 0, 0])) (.lf [13860507, 0, 0, 0])) (.nd (.lf [28271696, 0, 0, 0]) (.lf [15436395, 0, 0, 0])))) (.nd (.nd (.nd (.nd (.lf [0, 0, 0, 0]) (.lf [4534686, 0, 0, 0])) (.lf [21880830, 0, 0, 0])) (.nd (.lf [0, 0, 0, 0]) (.lf [3860207, 0, 0, 0]))) (.nd (.nd (.lf [32665653, 0, 0, 0]) (.lf [0, 0, 0, 0])) (.nd (.lf [0, 0, 0, 0]) (.lf [4428292, 0, 0, 0]))))) (.nd (.nd (.nd (.nd (.nd (.lf [0, 0, 0, 0]) (.lf [8602449, 0, 0, 0])) (.lf [1253728, 0, 0, 0])) (.nd (.lf [5437995, 0, 0, 0]) (.lf [2696024, 0, 0, 0]))) (.nd (.nd (.nd (.lf [1693571, 0, 0, 0]) (.lf [4477050, 0, 0, 0])) (.lf [7326848, 0, 0, 0])) (.nd (.lf [5896317, 0, 0, 0]) (.lf [11223814, 0, 0, 0])))) (.nd (.nd (.nd (.nd (.lf [42591606, 0, 0, 0]) (.lf [0, 0, 0, 0])) (.lf [13923249, 0, 0, 0])) (.nd (.lf [18654594, 0, 0, 0]) (.lf [16354061, 0, 0, 0]))) (.nd (.nd (.lf [11271976, 0, 0, 0]) (.lf [7104528, 0, 0, 0])) (.nd (.lf [17858971, 0, 0, 0]) (.lf [3529142, 0, 0, 0])))))) (.nd (.nd (.nd (.nd (.nd (.nd (.lf [0, 0, 0, 0]) (.lf [5457795, 0, 0, 0])) (.lf [14297967, 0, 0, 0])) (.nd (.lf [7331070, 0, 0, 0]) (.lf [0, 0, 0, 0]))) (.nd (.nd (.nd (.lf [28307883, 0, 0, 0]) (.lf [39094, 0, 0, 0])) (.lf [7872483, 0, 0, 0])) (.nd (.lf [15242112, 0, 0, 0]) (.lf [11969560, 0, 0, 0])))) (.nd (.nd (.nd (.nd (.lf [0, 0, 0, 0]) (.lf [1668037, 0, 0, 0])) (.lf [6086986, 0, 0, 0])) (.nd (.lf [9609211, 0, 0, 0]) (.lf [7736176, 0, 0, 0]))) (.nd (.nd (.lf [26435415, 0, 0, 0]) (.lf [0, 0, 0, 0])) (.nd (.lf [13262683, 0, 0, 0]) (.lf [7513206, 0, 0, 0]))))) (.nd (.nd (.nd (.nd (.nd (.lf [86532912, 0, 0, 0]) (.lf [3928626, 0, 0, 0])) (.lf [10230926, 0, 0, 0])) (.nd (.lf [5888088, 0, 0, 0]) (.lf [7766921, 0, 0, 0]))) (.nd (.nd (.lf [1118034, 0, 0, 0]) (.lf [3648308, 0, 0, 0])) (.nd (.lf [1725312, 0, 0, 0]) (.lf [7039713, 0, 0, 0])))) (.nd (.nd (.nd (.nd (.lf [10692053, 0, 0, 0]) (.lf [0, 0, 0, 0])) (.lf [8869173, 0, 0, 0])) (.nd (.lf [19526741, 0, 0, 0]) (.lf [19395253, 0, 0, 0]))) (.nd (.nd (.lf [15679400, 0, 0, 0]) (.lf [3562047, 0, 0, 0])) (.nd (.lf [9984955, 0, 0, 0]) (.lf [6738252, 0, 0, 0])))))))) (.nd (.nd (.nd (.nd (.nd (.nd (.nd (.nd (.lf [0, 0, 221428572, 7142858]) (.lf [3622395, 0, 0, 0])) (.lf [9984955, 0, 0, 0])) (.nd (.lf [31530215, 0, 0, 0]) (.lf [6267605, 0, 0, 0]))) (.nd (.nd (.nd (.lf [10692053, 0, 0, 0]) (.lf [627205, 0, 0, 0])) (.lf [19995477, 0, 0, 0])) (.nd (.lf [24991272, 0, 0, 0]) (.lf [19841681, 0, 0, 0])))) (.nd (.nd (.nd (.nd (.lf [29534779, 0, 0, 0]) (.lf [3928626, 0, 0, 0])) (.lf [21880830, 0, 0, 0])) (.nd (.lf [10501956, 0, 0, 0]) (.lf [8599543, 0, 0, 0]))) (.nd (.nd (.lf [25285896, 0, 0, 0]) (.lf [4193943, 0, 0, 0])) (.nd (.lf [0, 0, 0, 0]) (.lf [5965732, 0, 0, 0]))))) (.nd (.nd (.nd (.nd (.nd (.lf [73809524, 0, 0, 0]) (.lf [8602449, 0, 0, 0])) (.lf [8447972, 0, 0, 0])) (.nd (.lf [5437995, 0, 0, 0]) (.lf [0, 0, 0, 0]))) (.nd (.nd (.nd (.lf [24949385, 0, 0, 0]) (.lf [1132568, 0, 0, 0])) (.lf [7326848, 0, 0, 0])) (.nd (.lf [15242112, 0, 0, 0]) (.lf [7677714, 0, 0, 0])))) (.nd (.nd (.nd (.nd (.lf [56428572, 0, 0, 0]) (.lf [0, 0, 0, 0])) (.lf [8546904, 0, 0, 0])) (.nd (.lf [7665583, 0, 0, 0]) (.lf [16354061, 0, 0, 0]))) (.nd (.nd (.lf [28221129, 0, 0, 0]) (.lf [2762791, 0, 0, 0])) (.nd (.lf [17858971, 0, 0, 0]) (.lf [7513206, 0, 0, 0])))))) (.nd (.nd (.nd (.nd (.nd (.nd (.lf [128571429, 0, 45714286, 0]) (.lf [9260076, 0, 0, 0])) (.lf [8125127, 0, 0, 0])) (.nd (.lf [21415577, 0, 0, 0]) (.lf [1191463, 0, 0, 0]))) (.nd (.nd (.nd (.lf [13378720, 0, 0, 0]) (.lf [0, 0, 0, 0])) (.lf [13860507, 0, 0, 0])) (.nd (.lf [24950850, 0, 0, 0]) (.lf [11969560, 0, 0, 0])))) (.nd (.nd (.nd (.nd (.lf [29046058, 0, 0, 0]) (.lf [1668037, 0, 0, 0])) (.lf [12709502, 0, 0, 0])) (.nd (.lf [9609211, 0, 0, 0]) (.lf [3860207, 0, 0, 0]))) (.nd (.nd (.lf [14703813, 0, 0, 0]) (.lf [0, 0, 0, 0])) (.nd (.lf [4859322, 0, 0, 0]) (.lf [5241300, 0, 0, 0]))))) (.nd (.nd (.nd (.nd (.nd (.lf [30977357, 0, 0, 0]) (.lf [7618663, 0, 0, 0])) (.lf [4553271, 0, 0, 0])) (.nd (.lf [18546316, 0, 0, 0]) (.lf [7766921, 0, 0, 0]))) (.nd (.nd (.lf [22394630, 0, 0, 0]) (.lf [2695927, 0, 0, 0])) (.nd (.lf [1725312, 0, 0, 0]) (.lf [11223814, 0, 0, 0])))) (.nd (.nd (.nd (.nd (.lf [42950118, 0, 0, 0]) (.lf [0, 0, 0, 0])) (.lf [8869173, 0, 0, 0])) (.nd (.lf [18654594, 0, 0, 0]) (.lf [23879557, 0, 0, 0]))) (.nd (.nd (.lf [10600035, 0, 0, 0]) (.lf [8797650, 0, 0, 0])) (.nd (.lf [17858971, 0, 0, 0]) (.lf [6738252, 0, 0, 0]))))))) (.nd (.nd (.nd (.nd (.nd (.nd (.nd (.lf [28571429, 0, 25000001, 0]) (.lf [9260076, 0, 0, 0])) (.lf [3905873, 0, 0, 0])) (.nd (.lf [21415577, 0, 0, 0]) (.lf [6267605, 0, 0, 0]))) (.nd (.nd (.nd (.lf [49065069, 0, 0, 0]) (.lf [627205, 0, 0, 0])) (.lf [13860507, 0, 0, 0])) (.nd (.lf [32891056, 0, 0, 0]) (.lf [16336372, 0, 0, 0])))) (.nd (.nd (.nd (.nd (.lf [13807962, 0, 0, 0]) (.lf [5278146, 0, 0, 0])) (.lf [21880830, 0, 0, 0])) (.nd (.lf [0, 0, 0, 0]) (.lf [3860207, 0, 0, 0]))) (.nd (.nd (.lf [32665653, 0, 0, 0]) (.lf [2707880, 0, 0, 0])) (.nd (.lf [0, 0, 0, 0]) (.lf [4428292, 0, 0, 0]))))) (.nd (.nd (.nd (.nd (.nd (.lf [100757576, 0, 18809524, 0]) (.lf [8602449, 0, 0, 0])) (.lf [4553271, 0, 0, 0])) (.nd (.lf [5437995, 0, 0, 0]) (.lf [3701881, 0, 0, 0]))) (.nd (.nd (.lf [3876111, 0, 0, 0]) (.lf [7326848, 0, 0, 0])) (.nd (.lf [10899624, 0, 0, 0]) (.lf [11223814, 0, 0, 0])))) (.nd (.nd (.nd (.nd (.lf [46163035, 0, 0, 0]) (.lf [0, 0, 0, 0])) (.lf [15238600, 0, 0, 0])) (.nd (.lf [18654594, 0, 0, 0]) (.lf [18453770, 0, 0, 0]))) (.nd (.nd (.lf [26993477, 0, 0, 0]) (.lf [7104528, 0, 0, 0])) (.nd (.lf [17858971, 0, 0, 0]) (.lf [3529142, 0, 0, 0])))))) (.nd (.nd (.nd (.nd (.nd (.nd (.lf [43296612, 0, 0, 0]) (.lf [5457795, 0, 0, 0])) (.lf [14297967, 0, 0, 0])) (.nd (.lf [19136625, 0, 0, 0]) (.lf [0, 0, 0, 0]))) (.nd (.nd (.nd (.lf [46760264, 0, 0, 0]) (.lf [39094, 0, 0, 0])) (.lf [7326848, 0, 0, 0])) (.nd (.lf [15242112, 0, 0, 0]) (.lf [11969560, 0, 0, 0])))) (.nd (.nd (.nd (.nd (.lf [63095239, 0, 0, 0]) (.lf [1668037, 0, 0, 0])) (.lf [6086986, 0, 0, 0])) (.nd (.lf [10700480, 0, 0, 0]) (.lf [11745766, 0, 0, 0]))) (.nd (.nd (.lf [28221129, 0, 0, 0]) (.lf [0, 0, 0, 0])) (.nd (.lf [19413477, 0, 0, 0]) (.lf [7513206, 0, 0, 0]))))) (.nd (.nd (.nd (.nd (.nd (.lf [86532912, 0, 0, 0]) (.lf [3928626, 0, 0, 0])) (.lf [16133704, 0, 0, 0])) (.nd (.lf [15114278, 0, 0, 0]) (.lf [7766921, 0, 0, 0]))) (.nd (.nd (.lf [32665653, 0, 0, 0]) (.lf [4193943, 0, 0, 0])) (.nd (.lf [2618170, 0, 0, 0]) (.lf [10115110, 0, 0, 0])))) (.nd (.nd (.nd (.nd (.lf [850783, 0, 0, 0]) (.lf [627205, 0, 0, 0])) (.lf [13482268, 0, 0, 0])) (.nd (.lf [35300551, 0, 0, 0]) (.lf [19841681, 0, 0, 0]))) (.nd (.nd (.lf [15679400, 0, 0, 0]) (.lf [11448952, 0, 0, 0])) (.nd (.lf [9984955, 0, 0, 0]) (.lf [6738252, 0, 0, 0]))))))))) (.nd (.nd (.nd (.nd (.nd (.nd (.nd (.nd (.nd (.lf [1000000002, 1000000002, 1000000002, 1057142859]) (.lf [2847201, 0, 0, 0])) (.lf [9984955, 0, 0, 0])) (.nd (.lf [28499912, 0, 0, 0]) (.lf [6267605, 0, 0, 0]))) (.nd (.nd (.nd (.lf [10692053, 0, 0, 0]) (.lf [627205, 0, 0, 0])) (.lf [19693448, 0, 0, 0])) (.nd (.lf [24991272, 0, 0, 0]) (.lf [19841681, 0, 0, 0])))) (.nd (.nd (.nd (.nd (.lf [27709383, 0, 0, 0]) (.lf [3928626, 0, 0, 0])) (.lf [21880830, 0, 0, 0])) (.nd (.lf [10501956, 0, 0, 0]) (.lf [9551924, 0, 0, 0]))) (.nd (.nd (.lf [25285896, 0, 0, 0]) (.lf [4193943, 0, 0, 0])) (.nd (.lf [0, 0, 0, 0]) (.lf [5965732, 0, 0, 0]))))) (.nd (.nd (.nd (.nd (.nd (.lf [0, 0, 0, 0]) (.lf [8602449, 0, 0, 0])) (.lf [6998697, 0, 0, 0])) (.nd (.lf [5437995, 0, 0, 0]) (.lf [0, 0, 0, 0]))) (.nd (.nd (.nd (.lf [22370020, 0, 0, 0]) (.lf [1132568, 0, 0, 0])) (.lf [7326848, 0, 0, 0])) (.nd (.lf [15242112, 0, 0, 0]) (.lf [7677714, 0, 0, 0])))) (.nd (.nd (.nd (.nd (.lf [56428572, 0, 0, 0]) (.lf [0, 0, 0, 0])) (.lf [8546904, 0, 0, 0])) (.nd (.lf [0, 0, 0, 0]) (.lf [16354061, 0, 0, 0]))) (.nd (.nd (.lf [28221129, 0, 0, 0]) (.lf [1687522, 0, 0, 0])) (.nd (.lf [17858971, 0, 0, 0]) (.lf [7513206, 0, 0, 0])))))) (.nd (.nd (.nd (.nd (.nd (.nd (.lf [0, 0, 0, 0]) (.lf [9260076, 0, 0, 0])) (.lf [8125127, 0, 0, 0])) (.nd (.lf [21415577, 0, 0, 0]) (.lf [1191463, 0, 0, 0]))) (.nd (.nd (.nd (.lf [13378720, 0, 0, 0]) (.lf [0, 0, 0, 0])) (.lf [13860507, 0, 0, 0])) (.nd (.lf [22990065, 0, 0, 0]) (.lf [11969560, 0, 0, 0])))) (.nd (.nd (.nd (.nd (.lf [24680978, 0, 0, 0]) (.lf [1668037, 0, 0, 0])) (.lf [12709502, 0, 0, 0])) (.nd (.lf [9609211, 0, 0, 0]) (.lf [3860207, 0, 0, 0]))) (.nd (.nd (.lf [13797728, 0, 0, 0]) (.lf [0, 0, 0, 0])) (.nd (.lf [4859322, 0, 0, 0]) (.lf [4428292, 0, 0, 0]))))) (.nd (.nd (.nd (.nd (.nd (.lf [23834499, 0, 0, 0]) (.lf [4884976, 0, 0, 0])) (.lf [4553271, 0, 0, 0])) (.nd (.lf [15982213, 0, 0, 0]) (.lf [7766921, 0, 0, 0]))) (.nd (.nd (.lf [22394630, 0, 0, 0]) (.lf [1546502, 0, 0, 0])) (.nd (.lf [1725312, 0, 0, 0]) (.lf [11223814, 0, 0, 0])))) (.nd (.nd (.nd (.nd (.lf [11680276, 0, 0, 0]) (.lf [0, 0, 0, 0])) (.lf [8869173, 0, 0, 0])) (.nd (.lf [18654594, 0, 0, 0]) (.lf [22978657, 0, 0, 0]))) (.nd (.nd (.lf [10600035, 0, 0, 0]) (.lf [8797650, 0, 0, 0])) (.nd (.lf [17858971, 0, 0, 0]) (.lf [6738252, 0, 0, 0]))))))) (.nd (.nd (.nd (.nd (.nd (.nd (.nd (.lf [28571429, 0, 0, 0]) (.lf [7483399, 0, 0, 0])) (.lf [2351367, 0, 0, 0])) (.nd (.lf [21415577, 0, 0, 0]) (.lf [6267605, 0, 0, 0]))) (.nd (.nd (.nd (.lf [34501577, 0, 0, 0]) (.lf [627205, 0, 0, 0])) (.lf [13860507, 0, 0, 0])) (.nd (.lf [28271696, 0, 0, 0]) (.lf [15436395, 0, 0, 0])))) (.nd (.nd (.nd (.nd (.lf [0, 0, 0, 0]) (.lf [4534686, 0, 0, 0])) (.lf [21880830, 0, 0, 0])) (.nd (.lf [0, 0, 0, 0]) (.lf [3860207, 0, 0, 0]))) (.nd (.nd (.lf [32665653, 0, 0, 0]) (.lf [0, 0, 0, 0])) (.nd (.lf [0, 0, 0, 0]) (.lf [4428292, 0, 0, 0]))))) (.nd (.nd (.nd (.nd (.nd (.lf [0, 0, 0, 0]) (.lf [8602449, 0, 0, 0])) (.lf [1253728, 0, 0, 0])) (.nd (.lf [5437995, 0, 0, 0]) (.lf [2696024, 0, 0, 0]))) (.nd (.nd (.nd (.lf [1693571, 0, 0, 0]) (.lf [4477050, 0, 0, 0])) (.lf [7326848, 0, 0, 0])) (.nd (.lf [5896317, 0, 0, 0]) (.lf [11223814, 0, 0, 0])))) (.nd (.nd (.nd (.nd (.lf [42591606, 0, 0, 0]) (.lf [0, 0, 0, 0])) (.lf [13923249, 0, 0, 0])) (.nd (.lf [18654594, 0, 0, 0]) (.lf [16354061, 0, 0, 0]))) (.nd (.nd (.lf [11271976, 0, 0, 0]) (.lf [7104528, 0, 0, 0])) (.nd (.lf [17858971, 0, 0, 0]) (.lf [3529142, 0, 0, 0])))))) (.nd (.nd (.nd (.nd (.nd (.nd (.lf [43296612, 0, 0, 0]) (.lf [5457795, 0, 0, 0])) (.lf [14297967, 0, 0, 0])) (.nd (.lf [7331070, 0, 0, 0]) (.lf [0, 0, 0, 0]))) (.nd (.nd (.nd (.lf [28307883, 0, 0, 0]) (.lf [39094, 0, 0, 0])) (.lf [7872483, 0, 0, 0])) (.nd (.lf [15242112, 0, 0, 0]) (.lf [11969560, 0, 0, 0])))) (.nd (.nd (.nd (.nd (.lf [0, 0, 0, 0]) (.lf [1668037, 0, 0, 0])) (.lf [6086986, 0, 0, 0])) (.nd (.lf [9609211, 0, 0, 0]) (.lf [7736176, 0, 0, 0]))) (.nd (.nd (.lf [26435415, 0, 0, 0]) (.lf [0, 0, 0, 0])) (.nd (.lf [13262683, 0, 0, 0]) (.lf [7513206, 0, 0, 0]))))) (.nd (.nd (.nd (.nd (.nd (.lf [86532912, 0, 0, 0]) (.lf [3928626, 0, 0, 0])) (.lf [10230926, 0, 0, 0])) (.nd (.lf [5888088, 0, 0, 0]) (.lf [7766921, 0, 0, 0]))) (.nd (.nd (.lf [1118034, 0, 0, 0]) (.lf [3648308, 0, 0, 0])) (.nd (.lf [1725312, 0, 0, 0]) (.lf [7039713, 0, 0, 0])))) (.nd (.nd (.nd (.nd (.lf [850783, 0, 0, 0]) (.lf [0, 0, 0, 0])) (.lf [8869173, 0, 0, 0])) (.nd (.lf [19526741, 0, 0, 0]) (.lf [19395253, 0, 0, 0]))) (.nd (.nd (.lf [15679400, 0, 0, 0]) (.lf [3562047, 0, 0, 0])) (.nd (.lf [9984955, 0, 0, 0]) (.lf [6738252, 0, 0, 0])))))))) (.nd (.nd (.nd (.nd (.nd (.nd (.nd (.nd (.lf [0, 0, 91538738, 0]) (.lf [3622395, 0, 0, 0])) (.lf [9984955, 0, 0, 0])) (.nd (.lf [31530215, 0, 0, 0]) (.lf [6267605, 0, 0, 0]))) (.nd (.nd (.nd (.lf [10692053, 0, 0, 0]) (.lf [627205, 0, 0, 0])) (.lf [19995477, 0, 0, 0])) (.nd (.lf [24991272, 0, 0, 0]) (.lf [19841681, 0, 0, 0])))) (.nd (.nd (.nd (.nd (.lf [29534779, 0, 0, 0]) (.lf [3928626, 0, 0, 0])) (.lf [21880830, 0, 0, 0])) (.nd (.lf [10501956, 0, 0, 0]) (.lf [8599543, 0, 0, 0]))) (.nd (.nd (.lf [25285896, 0, 0, 0]) (.lf [4193943, 0, 0, 0])) (.nd (.lf [0, 0, 0, 0]) (.lf [5965732, 0, 0, 0]))))) (.nd (.nd (.nd (.nd (.nd (.lf [73809524, 8730159, 29523810, 0]) (.lf [8602449, 0, 0, 0])) (.lf [8447972, 0, 0, 0])) (.nd (.lf [5437995, 0, 0, 0]) (.lf [0, 0, 0, 0]))) (.nd (.nd (.nd (.lf [24949385, 0, 0, 0]) (.lf [1132568, 0, 0, 0])) (.lf [7326848, 0, 0, 0])) (.nd (.lf [15242112, 0, 0, 0]) (.lf [7677714, 0, 0, 0])))) (.nd (.nd (.nd (.nd (.lf [56428572, 0, 0, 0]) (.lf [0, 0, 0, 0])) (.lf [8546904, 0, 0, 0])) (.nd (.lf [7665583, 0, 0, 0]) (.lf [16354061, 0, 0, 0]))) (.nd (.nd (.lf [28221129, 0, 0, 0]) (.lf [2762791, 0, 0, 0])) (.nd (.lf [17858971, 0, 0, 0]) (.lf [7513206, 0, 0, 0])))))) (.nd (.nd (.nd (.nd (.nd (.nd (.lf [128571429, 0, 45714286, 0]) (.lf [9260076, 0, 0, 0])) (.lf [8125127, 0, 0, 0])) (.nd (.lf [21415577, 0, 0, 0]) (.lf [1191463, 0, 0, 0]))) (.nd (.nd (.nd (.lf [13378720, 0, 0, 0]) (.lf [0, 0, 0, 0])) (.lf [13860507, 0, 0, 0])) (.nd (.lf [24950850, 0, 0, 0]) (.lf [11969560, 0, 0, 0])))) (.nd (.nd (.nd (.nd (.lf [43478261, 0, 0, 0]) (.lf [1668037, 0, 0, 0])) (.lf [12709502, 0, 0, 0])) (.nd (.lf [9609211, 0, 0, 0]) (.lf [3860207, 0, 0, 0]))) (.nd (.nd (.lf [14703813, 0, 0, 0]) (.lf [0, 0, 0, 0])) (.nd (.lf [4859322, 0, 0, 0]) (.lf [5241300, 0, 0, 0]))))) (.nd (.nd (.nd (.nd (.nd (.lf [30977357, 0, 0, 0]) (.lf [7618663, 0, 0, 0])) (.lf [4553271, 0, 0, 0])) (.nd (.lf [18546316, 0, 0, 0]) (.lf [7766921, 0, 0, 0]))) (.nd (.nd (.lf [22394630, 0, 0, 0]) (.lf [2695927, 0, 0, 0])) (.nd (.lf [1725312, 0, 0, 0]) (.lf [11223814, 0, 0, 0])))) (.nd (.nd (.nd (.nd (.lf [42950118, 0, 0, 0]) (.lf [0, 0, 0, 0])) (.lf [8869173, 0, 0, 0])) (.nd (.lf [15374171, 0, 0, 0]) (.lf [23879557, 0, 0, 0]))) (.nd (.nd (.lf [10600035, 0, 0, 0]) (.lf [8797650, 0, 0, 0])) (.nd (.lf [17858971, 0, 0, 0]) (.lf [6738252, 0, 0, 0]))))))) (.nd (.nd (.nd (.nd (.nd (.nd (.nd (.lf [166666667, 147619048, 163095239, 144047620]) (.lf [9260076, 0, 0, 0])) (.lf [3905873, 0, 0, 0])) (.nd (.lf [21415577, 0, 0, 0]) (.lf [6267605, 0, 0, 0]))) (.nd (.nd (.nd (.lf [49065069, 0, 0, 0]) (.lf [627205, 0, 0, 0])) (.lf [13860507, 0, 0, 0])) (.nd (.lf [32891056, 0, 0, 0]) (.lf [16336372, 0, 0, 0])))) (.nd (.nd (.nd (.nd (.lf [13807962, 0, 0, 0]) (.lf [5278146, 0, 0, 0])) (.lf [19420912, 0, 0, 0])) (.nd (.lf [0, 0, 0, 0]) (.lf [3860207, 0, 0, 0]))) (.nd (.nd (.lf [32665653, 0, 0, 0]) (.lf [2707880, 0, 0, 0])) (.nd (.lf [0, 0, 0, 0]) (.lf [4428292, 0, 0, 0]))))) (.nd (.nd (.nd (.nd (.nd (.lf [100757576, 0, 44787491, 0]) (.lf [8602449, 0, 0, 0])) (.lf [4553271, 0, 0, 0])) (.nd (.lf [5437995, 0, 0, 0]) (.lf [3701881, 0, 0, 0]))) (.nd (.nd (.lf [3876111, 0, 0, 0]) (.lf [7326848, 0, 0, 0])) (.nd (.lf [10899624, 0, 0, 0]) (.lf [11223814, 0, 0, 0])))) (.nd (.nd (.nd (.nd (.lf [46163035, 0, 0, 0]) (.lf [0, 0, 0, 0])) (.lf [15238600, 0, 0, 0])) (.nd (.lf [18654594, 0, 0, 0]) (.lf [18453770, 0, 0, 0]))) (.nd (.nd (.lf [26993477, 0, 0, 0]) (.lf [7104528, 0, 0, 0])) (.nd (.lf [17858971, 0, 0, 0]) (.lf [3529142, 0, 0, 0])))))) (.nd (.nd (.nd (.nd (.nd (.nd (.lf [43296612, 0, 0, 0]) (.lf [5457795, 0, 0, 0])) (.lf [14297967, 0, 0, 0])) (.nd (.lf [19136625, 0, 0, 0]) (.lf [0, 0, 0, 0]))) (.nd (.nd (.nd (.lf [46760264, 0, 0, 0]) (.lf [39094, 0, 0, 0])) (.lf [7326848, 0, 0, 0])) (.nd (.lf [15242112, 0, 0, 0]) (.lf [11969560, 0, 0, 0])))) (.nd (.nd (.nd (.nd (.lf [63095239, 0, 0, 0]) (.lf [1668037, 0, 0, 0])) (.lf [6086986, 0, 0, 0])) (.nd (.lf [10700480, 0, 0, 0]) (.lf [11745766, 0, 0, 0]))) (.nd (.nd (.lf [28221129, 0, 0, 0]) (.lf [0, 0, 0, 0])) (.nd (.lf [19413477, 0, 0, 0]) (.lf [7513206, 0, 0, 0]))))) (.nd (.nd (.nd (.nd (.nd (.lf [86532912, 0, 22139270, 0]) (.lf [3928626, 0, 0, 0])) (.lf [16133704, 0, 0, 0])) (.nd (.lf [15114278, 0, 0, 0]) (.lf [7766921, 0, 0, 0]))) (.nd (.nd (.lf [32665653, 0, 0, 0]) (.lf [4193943, 0, 0, 0])) (.nd (.lf [0, 0, 0, 0]) (.lf [10115110, 0, 0, 0])))) (.nd (.nd (.nd (.nd (.lf [850783, 0, 0, 0]) (.lf [627205, 0, 0, 0])) (.lf [13482268, 0, 0, 0])) (.nd (.lf [35300551, 0, 0, 0]) (.lf [19841681, 0, 0, 0]))) (.nd (.nd (.lf [15679400, 0, 0, 0]) (.lf [11448952, 0, 0, 0])) (.nd (.lf [9984955, 0, 0, 0]) (.lf [6738252, 0, 0, 0]))))))))))

def Ct (z s : ℕ) : ℕ := (table.get (z - 2)).getD (G s) 0

/-- lcm(1, …, 299). -/
def L : ℕ := 9014716836799586623329573573945377845159029877980505339167320652785333649613624539473353602148614605570705738411136004478202144000

end Cert300



namespace Cert300
open Finset

/-- A rational upper bound for `log ((z+1)/z)`: 20 terms of `-log (1 - x)`, `x = 1/(z+1)`,
plus the geometric tail. -/
def u (z : ℕ) : ℚ :=
  ∑ i ∈ range 20, (1/((z:ℚ)+1))^(i+1)/(i+1) + (1/((z:ℚ)+1))^21/(1 - 1/((z:ℚ)+1))

theorem log_le_u {z : ℕ} (hz : 1 ≤ z) : log (((z:ℝ)+1)/z) ≤ (u z : ℝ) := by
  have tR : (1:ℝ) ≤ z := mod_cast hz
  set x : ℝ := 1/((z:ℝ)+1) with hx
  have x0 : 0 < x := by positivity
  have x1 : x < 1 := by rw [hx, div_lt_one (by positivity)]; linarith
  have hax : |x| = x := abs_of_pos x0
  have h := abs_log_sub_add_sum_range_le (show |x| < 1 by rw [hax]; exact x1) 20
  rw [hax] at h
  have e1 : 1 - x = (z:ℝ)/((z:ℝ)+1) := by rw [hx]; field_simp; ring
  have e2 : log (1 - x) = - log (((z:ℝ)+1)/z) := by
    rw [e1, ← log_inv, inv_div]
  rw [e2] at h
  have h' := (abs_le.1 h).1
  have hu : (u z : ℝ) = ∑ i ∈ range 20, x^(i+1)/(i+1) + x^21/(1 - x) := by
    simp only [u, hx]; push_cast; ring
  rw [hu]
  linarith

set_option maxRecDepth 1000000 in
theorem log_mass_q : ∑ z ∈ Ico 2 600, ∑ s ∈ range 6, (Ct z s : ℚ) * u z ≤ 6 * 1000000000 := by
  decide +kernel

end Cert300


namespace Cert300
open Finset

theorem cover_lift {Lb m : ℕ} {f : ℕ → ℕ} (hdiv : Lb ∣ L) (hj : ∀ j ∈ Icc 1 m, j ∣ Lb)
    (h : 1000000000 * Lb ≤ ∑ j ∈ Icc 1 m, f j * (Lb/j)) :
    1000000000 * L ≤ ∑ j ∈ Icc 1 m, f j * (L/j) := by
  obtain ⟨c, hc⟩ := hdiv
  have e : ∀ j ∈ Icc 1 m, f j * (L/j) = c * (f j * (Lb/j)) := by
    intro j hjm
    obtain ⟨d, hd⟩ := hj j hjm
    have hjpos : 0 < j := (mem_Icc.1 hjm).1
    rw [hc, hd, Nat.mul_assoc j d c, Nat.mul_div_cancel_left _ hjpos, Nat.mul_div_cancel_left _ hjpos]
    ring
  rw [sum_congr rfl e, ← mul_sum, hc]
  calc 1000000000 * (Lb * c) = c * (1000000000 * Lb) := by ring
    _ ≤ c * ∑ j ∈ Icc 1 m, f j * (Lb/j) := Nat.mul_le_mul_left c h

theorem ckd1 (ν0 : _) (ν1 : _) (ν4 : _) (ν8 : _) (h : ∀ z ∈ Ico ν0 ν1, ∀ s ∈ range 6,
    1000000000 * ν4 ≤ ∑ j ∈ Icc 1 (z/2), Ct (z/j) (s*j%6) * (ν8/j) := by decide +kernel) :
    ∀ z ∈ Ico ν0 ν1, ∀ s ∈ range 6,
    1000000000 * ν4 ≤ ∑ j ∈ Icc 1 (z/2), Ct (z/j) (s*j%6) * (ν8/j) := h

set_option maxRecDepth 1000000 in
def cover_loc_0 := ckd1 2 25 27720 27720

theorem ckd2 (ν1 : _) (ν2 : _) (h : ∀ j ∈ Icc 1 ν1, j ∣ ν2 := by decide +kernel) :
    ∀ j ∈ Icc 1 ν1, j ∣ ν2 := h

def dvd_loc_0 := ckd2 12 27720

theorem cover_nat_0 : ∀ z ∈ Ico 2 25, ∀ s ∈ range 6,
    1000000000 * L ≤ ∑ j ∈ Icc 1 (z/2), Ct (z/j) (s*j%6) * (L/j) := by
  intro z hz s hs
  have hz' := mem_Ico.1 hz
  exact cover_lift (Lb := 27720) (by decide +kernel)
    (fun j hj => dvd_loc_0 j (mem_Icc.2 ⟨(mem_Icc.1 hj).1, by have := (mem_Icc.1 hj).2; omega⟩))
    (cover_loc_0 z hz s hs)

set_option maxRecDepth 1000000 in
def cover_loc_1 := ckd1 25 50 5354228880 5354228880

def dvd_loc_1 := ckd2 24 5354228880

theorem cover_nat_1 : ∀ z ∈ Ico 25 50, ∀ s ∈ range 6,
    1000000000 * L ≤ ∑ j ∈ Icc 1 (z/2), Ct (z/j) (s*j%6) * (L/j) := by
  intro z hz s hs
  have hz' := mem_Ico.1 hz
  exact cover_lift (Lb := 5354228880) (by decide +kernel)
    (fun j hj => dvd_loc_1 j (mem_Icc.2 ⟨(mem_Icc.1 hj).1, by have := (mem_Icc.1 hj).2; omega⟩))
    (cover_loc_1 z hz s hs)

set_option maxRecDepth 1000000 in
def cover_loc_2 := ckd1 50 75 5342931457063200 5342931457063200

def dvd_loc_2 := ckd2 37 5342931457063200

theorem cover_nat_2 : ∀ z ∈ Ico 50 75, ∀ s ∈ range 6,
    1000000000 * L ≤ ∑ j ∈ Icc 1 (z/2), Ct (z/j) (s*j%6) * (L/j) := by
  intro z hz s hs
  have hz' := mem_Ico.1 hz
  exact cover_lift (Lb := 5342931457063200) (by decide +kernel)
    (fun j hj => dvd_loc_2 j (mem_Icc.2 ⟨(mem_Icc.1 hj).1, by have := (mem_Icc.1 hj).2; omega⟩))
    (cover_loc_2 z hz s hs)

set_option maxRecDepth 1000000 in
def cover_loc_3 := ckd1 75 100 3099044504245996706400 3099044504245996706400

def dvd_loc_3 := ckd2 49 3099044504245996706400

theorem cover_nat_3 : ∀ z ∈ Ico 75 100, ∀ s ∈ range 6,
    1000000000 * L ≤ ∑ j ∈ Icc 1 (z/2), Ct (z/j) (s*j%6) * (L/j) := by
  intro z hz s hs
  have hz' := mem_Ico.1 hz
  exact cover_lift (Lb := 3099044504245996706400) (by decide +kernel)
    (fun j hj => dvd_loc_3 j (mem_Icc.2 ⟨(mem_Icc.1 hj).1, by have := (mem_Icc.1 hj).2; omega⟩))
    (cover_loc_3 z hz s hs)

set_option maxRecDepth 1000000 in
def cover_loc_4 := ckd1 100 125 591133442051411133755680800 591133442051411133755680800

def dvd_loc_4 := ckd2 62 591133442051411133755680800

theorem cover_nat_4 : ∀ z ∈ Ico 100 125, ∀ s ∈ range 6,
    1000000000 * L ≤ ∑ j ∈ Icc 1 (z/2), Ct (z/j) (s*j%6) * (L/j) := by
  intro z hz s hs
  have hz' := mem_Ico.1 hz
  exact cover_lift (Lb := 591133442051411133755680800) (by decide +kernel)
    (fun j hj => dvd_loc_4 j (mem_Icc.2 ⟨(mem_Icc.1 hj).1, by have := (mem_Icc.1 hj).2; omega⟩))
    (cover_loc_4 z hz s hs)

set_option maxRecDepth 1000000 in
def cover_loc_5 := ckd1 125 150 410555180440430163438262940577600 410555180440430163438262940577600

def dvd_loc_5 := ckd2 74 410555180440430163438262940577600

theorem cover_nat_5 : ∀ z ∈ Ico 125 150, ∀ s ∈ range 6,
    1000000000 * L ≤ ∑ j ∈ Icc 1 (z/2), Ct (z/j) (s*j%6) * (L/j) := by
  intro z hz s hs
  have hz' := mem_Ico.1 hz
  exact cover_lift (Lb := 410555180440430163438262940577600) (by decide +kernel)
    (fun j hj => dvd_loc_5 j (mem_Icc.2 ⟨(mem_Icc.1 hj).1, by have := (mem_Icc.1 hj).2; omega⟩))
    (cover_loc_5 z hz s hs)

set_option maxRecDepth 1000000 in
def cover_loc_6 := ckd1 150 175 8076030954443701744994070304101969600 8076030954443701744994070304101969600

def dvd_loc_6 := ckd2 87 8076030954443701744994070304101969600

theorem cover_nat_6 : ∀ z ∈ Ico 150 175, ∀ s ∈ range 6,
    1000000000 * L ≤ ∑ j ∈ Icc 1 (z/2), Ct (z/j) (s*j%6) * (L/j) := by
  intro z hz s hs
  have hz' := mem_Ico.1 hz
  exact cover_lift (Lb := 8076030954443701744994070304101969600) (by decide +kernel)
    (fun j hj => dvd_loc_6 j (mem_Icc.2 ⟨(mem_Icc.1 hj).1, by have := (mem_Icc.1 hj).2; omega⟩))
    (cover_loc_6 z hz s hs)

set_option maxRecDepth 1000000 in
def cover_loc_7 := ckd1 175 200 69720375229712477164533808935312303556800 69720375229712477164533808935312303556800

def dvd_loc_7 := ckd2 99 69720375229712477164533808935312303556800

theorem cover_nat_7 : ∀ z ∈ Ico 175 200, ∀ s ∈ range 6,
    1000000000 * L ≤ ∑ j ∈ Icc 1 (z/2), Ct (z/j) (s*j%6) * (L/j) := by
  intro z hz s hs
  have hz' := mem_Ico.1 hz
  exact cover_lift (Lb := 69720375229712477164533808935312303556800) (by decide +kernel)
    (fun j hj => dvd_loc_7 j (mem_Icc.2 ⟨(mem_Icc.1 hj).1, by have := (mem_Icc.1 hj).2; omega⟩))
    (cover_loc_7 z hz s hs)

set_option maxRecDepth 1000000 in
def cover_loc_8 := ckd1 200 225 8459186303771933270031071135011330564571916235200 8459186303771933270031071135011330564571916235200

def dvd_loc_8 := ckd2 112 8459186303771933270031071135011330564571916235200

theorem cover_nat_8 : ∀ z ∈ Ico 200 225, ∀ s ∈ range 6,
    1000000000 * L ≤ ∑ j ∈ Icc 1 (z/2), Ct (z/j) (s*j%6) * (L/j) := by
  intro z hz s hs
  have hz' := mem_Ico.1 hz
  exact cover_lift (Lb := 8459186303771933270031071135011330564571916235200) (by decide +kernel)
    (fun j hj => dvd_loc_8 j (mem_Icc.2 ⟨(mem_Icc.1 hj).1, by have := (mem_Icc.1 hj).2; omega⟩))
    (cover_loc_8 z hz s hs)

set_option maxRecDepth 1000000 in
def cover_loc_9 := ckd1 225 250 10514768575588513054648621420819083891762891880353600 10514768575588513054648621420819083891762891880353600

def dvd_loc_9 := ckd2 124 10514768575588513054648621420819083891762891880353600

theorem cover_nat_9 : ∀ z ∈ Ico 225 250, ∀ s ∈ range 6,
    1000000000 * L ≤ ∑ j ∈ Icc 1 (z/2), Ct (z/j) (s*j%6) * (L/j) := by
  intro z hz s hs
  have hz' := mem_Ico.1 hz
  exact cover_lift (Lb := 10514768575588513054648621420819083891762891880353600) (by decide +kernel)
    (fun j hj => dvd_loc_9 j (mem_Icc.2 ⟨(mem_Icc.1 hj).1, by have := (mem_Icc.1 hj).2; omega⟩))
    (cover_loc_9 z hz s hs)

set_option maxRecDepth 1000000 in
def cover_loc_10 := ckd1 250 275 239659860565130545615559086972088925228945148132416695184000 239659860565130545615559086972088925228945148132416695184000

def dvd_loc_10 := ckd2 137 239659860565130545615559086972088925228945148132416695184000

theorem cover_nat_10 : ∀ z ∈ Ico 250 275, ∀ s ∈ range 6,
    1000000000 * L ≤ ∑ j ∈ Icc 1 (z/2), Ct (z/j) (s*j%6) * (L/j) := by
  intro z hz s hs
  have hz' := mem_Ico.1 hz
  exact cover_lift (Lb := 239659860565130545615559086972088925228945148132416695184000) (by decide +kernel)
    (fun j hj => dvd_loc_10 j (mem_Icc.2 ⟨(mem_Icc.1 hj).1, by have := (mem_Icc.1 hj).2; omega⟩))
    (cover_loc_10 z hz s hs)

set_option maxRecDepth 1000000 in
def cover_loc_11 := ckd1 275 300 4963595372164418730243844250278933730416682962970482173955824000 4963595372164418730243844250278933730416682962970482173955824000

def dvd_loc_11 := ckd2 149 4963595372164418730243844250278933730416682962970482173955824000

theorem cover_nat_11 : ∀ z ∈ Ico 275 300, ∀ s ∈ range 6,
    1000000000 * L ≤ ∑ j ∈ Icc 1 (z/2), Ct (z/j) (s*j%6) * (L/j) := by
  intro z hz s hs
  have hz' := mem_Ico.1 hz
  exact cover_lift (Lb := 4963595372164418730243844250278933730416682962970482173955824000) (by decide +kernel)
    (fun j hj => dvd_loc_11 j (mem_Icc.2 ⟨(mem_Icc.1 hj).1, by have := (mem_Icc.1 hj).2; omega⟩))
    (cover_loc_11 z hz s hs)

set_option maxRecDepth 1000000 in
def cover_loc_12 := ckd1 300 325 117671955487901874837890815641362681946988303003141220897970719568000 117671955487901874837890815641362681946988303003141220897970719568000

def dvd_loc_12 := ckd2 162 117671955487901874837890815641362681946988303003141220897970719568000

theorem cover_nat_12 : ∀ z ∈ Ico 300 325, ∀ s ∈ range 6,
    1000000000 * L ≤ ∑ j ∈ Icc 1 (z/2), Ct (z/j) (s*j%6) * (L/j) := by
  intro z hz s hs
  have hz' := mem_Ico.1 hz
  exact cover_lift (Lb := 117671955487901874837890815641362681946988303003141220897970719568000) (by decide +kernel)
    (fun j hj => dvd_loc_12 j (mem_Icc.2 ⟨(mem_Icc.1 hj).1, by have := (mem_Icc.1 hj).2; omega⟩))
    (cover_loc_12 z hz s hs)

set_option maxRecDepth 1000000 in
def cover_loc_13 := ckd1 325 350 7203880527456061926730046032397876988312400372513092634469173493103827472000 7203880527456061926730046032397876988312400372513092634469173493103827472000

def dvd_loc_13 := ckd2 174 7203880527456061926730046032397876988312400372513092634469173493103827472000

theorem cover_nat_13 : ∀ z ∈ Ico 325 350, ∀ s ∈ range 6,
    1000000000 * L ≤ ∑ j ∈ Icc 1 (z/2), Ct (z/j) (s*j%6) * (L/j) := by
  intro z hz s hs
  have hz' := mem_Ico.1 hz
  exact cover_lift (Lb := 7203880527456061926730046032397876988312400372513092634469173493103827472000) (by decide +kernel)
    (fun j hj => dvd_loc_13 j (mem_Icc.2 ⟨(mem_Icc.1 hj).1, by have := (mem_Icc.1 hj).2; omega⟩))
    (cover_loc_13 z hz s hs)

set_option maxRecDepth 1000000 in
def cover_loc_14 := ckd1 350 375 233398525209048950364126761403658816544333459669051688264166752003070906265328000 233398525209048950364126761403658816544333459669051688264166752003070906265328000

def dvd_loc_14 := ckd2 187 233398525209048950364126761403658816544333459669051688264166752003070906265328000

theorem cover_nat_14 : ∀ z ∈ Ico 350 375, ∀ s ∈ range 6,
    1000000000 * L ≤ ∑ j ∈ Icc 1 (z/2), Ct (z/j) (s*j%6) * (L/j) := by
  intro z hz s hs
  have hz' := mem_Ico.1 hz
  exact cover_lift (Lb := 233398525209048950364126761403658816544333459669051688264166752003070906265328000) (by decide +kernel)
    (fun j hj => dvd_loc_14 j (mem_Icc.2 ⟨(mem_Icc.1 hj).1, by have := (mem_Icc.1 hj).2; omega⟩))
    (cover_loc_14 z hz s hs)

set_option maxRecDepth 1000000 in
def cover_loc_15 := ckd1 375 400 337293588832926264639465766794841407432394382785157234228847021917234018060677390066992000 337293588832926264639465766794841407432394382785157234228847021917234018060677390066992000

def dvd_loc_15 := ckd2 199 337293588832926264639465766794841407432394382785157234228847021917234018060677390066992000

theorem cover_nat_15 : ∀ z ∈ Ico 375 400, ∀ s ∈ range 6,
    1000000000 * L ≤ ∑ j ∈ Icc 1 (z/2), Ct (z/j) (s*j%6) * (L/j) := by
  intro z hz s hs
  have hz' := mem_Ico.1 hz
  exact cover_lift (Lb := 337293588832926264639465766794841407432394382785157234228847021917234018060677390066992000) (by decide +kernel)
    (fun j hj => dvd_loc_15 j (mem_Icc.2 ⟨(mem_Icc.1 hj).1, by have := (mem_Icc.1 hj).2; omega⟩))
    (cover_loc_15 z hz s hs)

set_option maxRecDepth 1000000 in
def cover_loc_16 := ckd1 400 425 71168947243747441838927276793711536968235214767668176422286721624536377810802929304135312000 71168947243747441838927276793711536968235214767668176422286721624536377810802929304135312000

def dvd_loc_16 := ckd2 212 71168947243747441838927276793711536968235214767668176422286721624536377810802929304135312000

theorem cover_nat_16 : ∀ z ∈ Ico 400 425, ∀ s ∈ range 6,
    1000000000 * L ≤ ∑ j ∈ Icc 1 (z/2), Ct (z/j) (s*j%6) * (L/j) := by
  intro z hz s hs
  have hz' := mem_Ico.1 hz
  exact cover_lift (Lb := 71168947243747441838927276793711536968235214767668176422286721624536377810802929304135312000) (by decide +kernel)
    (fun j hj => dvd_loc_16 j (mem_Icc.2 ⟨(mem_Icc.1 hj).1, by have := (mem_Icc.1 hj).2; omega⟩))
    (cover_loc_16 z hz s hs)

set_option maxRecDepth 1000000 in
def cover_loc_17 := ckd1 425 450 15870675235355679530080782724997672743916452893190003342169938922271612251809053234822174576000 15870675235355679530080782724997672743916452893190003342169938922271612251809053234822174576000

def dvd_loc_17 := ckd2 224 15870675235355679530080782724997672743916452893190003342169938922271612251809053234822174576000

theorem cover_nat_17 : ∀ z ∈ Ico 425 450, ∀ s ∈ range 6,
    1000000000 * L ≤ ∑ j ∈ Icc 1 (z/2), Ct (z/j) (s*j%6) * (L/j) := by
  intro z hz s hs
  have hz' := mem_Ico.1 hz
  exact cover_lift (Lb := 15870675235355679530080782724997672743916452893190003342169938922271612251809053234822174576000) (by decide +kernel)
    (fun j hj => dvd_loc_17 j (mem_Icc.2 ⟨(mem_Icc.1 hj).1, by have := (mem_Icc.1 hj).2; omega⟩))
    (cover_loc_17 z hz s hs)

set_option maxRecDepth 1000000 in
def cover_loc_18 := ckd1 450 475 192226237406962169339840113515698087183553090183980154890492644854171736186789073333242336529320464000 192226237406962169339840113515698087183553090183980154890492644854171736186789073333242336529320464000

def dvd_loc_18 := ckd2 237 192226237406962169339840113515698087183553090183980154890492644854171736186789073333242336529320464000

theorem cover_nat_18 : ∀ z ∈ Ico 450 475, ∀ s ∈ range 6,
    1000000000 * L ≤ ∑ j ∈ Icc 1 (z/2), Ct (z/j) (s*j%6) * (L/j) := by
  intro z hz s hs
  have hz' := mem_Ico.1 hz
  exact cover_lift (Lb := 192226237406962169339840113515698087183553090183980154890492644854171736186789073333242336529320464000) (by decide +kernel)
    (fun j hj => dvd_loc_18 j (mem_Icc.2 ⟨(mem_Icc.1 hj).1, by have := (mem_Icc.1 hj).2; omega⟩))
    (cover_loc_18 z hz s hs)

set_option maxRecDepth 1000000 in
def cover_loc_19 := ckd1 475 500 33216117145210841975416352095172082371056423324521218824612457552866313497868591504764276025256988217808000 33216117145210841975416352095172082371056423324521218824612457552866313497868591504764276025256988217808000

def dvd_loc_19 := ckd2 249 33216117145210841975416352095172082371056423324521218824612457552866313497868591504764276025256988217808000

theorem cover_nat_19 : ∀ z ∈ Ico 475 500, ∀ s ∈ range 6,
    1000000000 * L ≤ ∑ j ∈ Icc 1 (z/2), Ct (z/j) (s*j%6) * (L/j) := by
  intro z hz s hs
  have hz' := mem_Ico.1 hz
  exact cover_lift (Lb := 33216117145210841975416352095172082371056423324521218824612457552866313497868591504764276025256988217808000) (by decide +kernel)
    (fun j hj => dvd_loc_19 j (mem_Icc.2 ⟨(mem_Icc.1 hj).1, by have := (mem_Icc.1 hj).2; omega⟩))
    (cover_loc_19 z hz s hs)

set_option maxRecDepth 1000000 in
def cover_loc_20 := ckd1 500 525 4285344137372231566616365249206531035019473398789780525438551598725494569614018464395658307122505077932281312000 4285344137372231566616365249206531035019473398789780525438551598725494569614018464395658307122505077932281312000

def dvd_loc_20 := ckd2 262 4285344137372231566616365249206531035019473398789780525438551598725494569614018464395658307122505077932281312000

theorem cover_nat_20 : ∀ z ∈ Ico 500 525, ∀ s ∈ range 6,
    1000000000 * L ≤ ∑ j ∈ Icc 1 (z/2), Ct (z/j) (s*j%6) * (L/j) := by
  intro z hz s hs
  have hz' := mem_Ico.1 hz
  exact cover_lift (Lb := 4285344137372231566616365249206531035019473398789780525438551598725494569614018464395658307122505077932281312000) (by decide +kernel)
    (fun j hj => dvd_loc_20 j (mem_Icc.2 ⟨(mem_Icc.1 hj).1, by have := (mem_Icc.1 hj).2; omega⟩))
    (cover_loc_20 z hz s hs)

set_option maxRecDepth 1000000 in
def cover_loc_21 := ckd1 525 550 82160490497088455260363565909401516257455647511472943367797527897813824929766883325462501966832879888836753720597344000 82160490497088455260363565909401516257455647511472943367797527897813824929766883325462501966832879888836753720597344000

def dvd_loc_21 := ckd2 274 82160490497088455260363565909401516257455647511472943367797527897813824929766883325462501966832879888836753720597344000

theorem cover_nat_21 : ∀ z ∈ Ico 525 550, ∀ s ∈ range 6,
    1000000000 * L ≤ ∑ j ∈ Icc 1 (z/2), Ct (z/j) (s*j%6) * (L/j) := by
  intro z hz s hs
  have hz' := mem_Ico.1 hz
  exact cover_lift (Lb := 82160490497088455260363565909401516257455647511472943367797527897813824929766883325462501966832879888836753720597344000) (by decide +kernel)
    (fun j hj => dvd_loc_21 j (mem_Icc.2 ⟨(mem_Icc.1 hj).1, by have := (mem_Icc.1 hj).2; omega⟩))
    (cover_loc_21 z hz s hs)

set_option maxRecDepth 1000000 in
def cover_loc_22 := ckd1 550 575 1809820685966590368064560042952294287323635791604197016496149498651944117569488965965339008662640956749790351016088336574624000 1809820685966590368064560042952294287323635791604197016496149498651944117569488965965339008662640956749790351016088336574624000

def dvd_loc_22 := ckd2 287 1809820685966590368064560042952294287323635791604197016496149498651944117569488965965339008662640956749790351016088336574624000

theorem cover_nat_22 : ∀ z ∈ Ico 550 575, ∀ s ∈ range 6,
    1000000000 * L ≤ ∑ j ∈ Icc 1 (z/2), Ct (z/j) (s*j%6) * (L/j) := by
  intro z hz s hs
  have hz' := mem_Ico.1 hz
  exact cover_lift (Lb := 1809820685966590368064560042952294287323635791604197016496149498651944117569488965965339008662640956749790351016088336574624000) (by decide +kernel)
    (fun j hj => dvd_loc_22 j (mem_Icc.2 ⟨(mem_Icc.1 hj).1, by have := (mem_Icc.1 hj).2; omega⟩))
    (cover_loc_22 z hz s hs)

set_option maxRecDepth 1000000 in
def cover_loc_23 := ckd1 575 600 9014716836799586623329573573945377845159029877980505339167320652785333649613624539473353602148614605570705738411136004478202144000 9014716836799586623329573573945377845159029877980505339167320652785333649613624539473353602148614605570705738411136004478202144000

def dvd_loc_23 := ckd2 299 9014716836799586623329573573945377845159029877980505339167320652785333649613624539473353602148614605570705738411136004478202144000

theorem cover_nat_23 : ∀ z ∈ Ico 575 600, ∀ s ∈ range 6,
    1000000000 * L ≤ ∑ j ∈ Icc 1 (z/2), Ct (z/j) (s*j%6) * (L/j) := by
  intro z hz s hs
  have hz' := mem_Ico.1 hz
  exact cover_lift (Lb := 9014716836799586623329573573945377845159029877980505339167320652785333649613624539473353602148614605570705738411136004478202144000) (by decide +kernel)
    (fun j hj => dvd_loc_23 j (mem_Icc.2 ⟨(mem_Icc.1 hj).1, by have := (mem_Icc.1 hj).2; omega⟩))
    (cover_loc_23 z hz s hs)

theorem L_dvd : ∀ j ∈ Icc 1 299, j ∣ L := by decide +kernel

theorem cover_nat : ∀ z ∈ Ico 2 600, ∀ s ∈ range 6,
    1000000000 * L ≤ ∑ j ∈ Icc 1 (z/2), Ct (z/j) (s*j%6) * (L/j) := by
  intro z hz
  have h := mem_Ico.1 hz
  if h0 : z < 25 then exact cover_nat_0 z (mem_Ico.2 ⟨by omega, h0⟩) else
  if h1 : z < 50 then exact cover_nat_1 z (mem_Ico.2 ⟨by omega, h1⟩) else
  if h2 : z < 75 then exact cover_nat_2 z (mem_Ico.2 ⟨by omega, h2⟩) else
  if h3 : z < 100 then exact cover_nat_3 z (mem_Ico.2 ⟨by omega, h3⟩) else
  if h4 : z < 125 then exact cover_nat_4 z (mem_Ico.2 ⟨by omega, h4⟩) else
  if h5 : z < 150 then exact cover_nat_5 z (mem_Ico.2 ⟨by omega, h5⟩) else
  if h6 : z < 175 then exact cover_nat_6 z (mem_Ico.2 ⟨by omega, h6⟩) else
  if h7 : z < 200 then exact cover_nat_7 z (mem_Ico.2 ⟨by omega, h7⟩) else
  if h8 : z < 225 then exact cover_nat_8 z (mem_Ico.2 ⟨by omega, h8⟩) else
  if h9 : z < 250 then exact cover_nat_9 z (mem_Ico.2 ⟨by omega, h9⟩) else
  if h10 : z < 275 then exact cover_nat_10 z (mem_Ico.2 ⟨by omega, h10⟩) else
  if h11 : z < 300 then exact cover_nat_11 z (mem_Ico.2 ⟨by omega, h11⟩) else
  if h12 : z < 325 then exact cover_nat_12 z (mem_Ico.2 ⟨by omega, h12⟩) else
  if h13 : z < 350 then exact cover_nat_13 z (mem_Ico.2 ⟨by omega, h13⟩) else
  if h14 : z < 375 then exact cover_nat_14 z (mem_Ico.2 ⟨by omega, h14⟩) else
  if h15 : z < 400 then exact cover_nat_15 z (mem_Ico.2 ⟨by omega, h15⟩) else
  if h16 : z < 425 then exact cover_nat_16 z (mem_Ico.2 ⟨by omega, h16⟩) else
  if h17 : z < 450 then exact cover_nat_17 z (mem_Ico.2 ⟨by omega, h17⟩) else
  if h18 : z < 475 then exact cover_nat_18 z (mem_Ico.2 ⟨by omega, h18⟩) else
  if h19 : z < 500 then exact cover_nat_19 z (mem_Ico.2 ⟨by omega, h19⟩) else
  if h20 : z < 525 then exact cover_nat_20 z (mem_Ico.2 ⟨by omega, h20⟩) else
  if h21 : z < 550 then exact cover_nat_21 z (mem_Ico.2 ⟨by omega, h21⟩) else
  if h22 : z < 575 then exact cover_nat_22 z (mem_Ico.2 ⟨by omega, h22⟩) else
  if h23 : z < 600 then exact cover_nat_23 z (mem_Ico.2 ⟨by omega, h23⟩) else
  omega

theorem cover_real : ∀ z, 2 ≤ z → z < 2*300 → ∀ s < 6,
    1 ≤ ∑ j ∈ Icc 1 (z/2), ((Ct (z/j) (s*j%6) : ℝ) / 1000000000) / j := by
  intro z hz hzK s hs
  have hn := cover_nat z (mem_Ico.2 ⟨hz, by simpa using hzK⟩) s (mem_range.2 hs)
  have Lpos : (0:ℝ) < L := by norm_num [L]
  have e : ∑ j ∈ Icc 1 (z/2), ((Ct (z/j) (s*j%6) : ℝ) / 1000000000) / j =
      ((∑ j ∈ Icc 1 (z/2), Ct (z/j) (s*j%6) * (L/j) : ℕ) : ℝ) / (1000000000 * L) := by
    push_cast
    rw [sum_div]
    apply sum_congr rfl
    intro j hj
    have hj' := mem_Icc.1 hj
    have hzQ : z/2 ≤ 299 := by omega
    have hd := L_dvd j (mem_Icc.2 ⟨hj'.1, by omega⟩)
    rw [Nat.cast_div hd (by exact_mod_cast (show j ≠ 0 by omega))]
    have : (j:ℝ) ≠ 0 := by exact_mod_cast (show j ≠ 0 by omega)
    field_simp
  rw [e, le_div_iff₀ (by positivity), one_mul]
  exact_mod_cast hn

theorem log_mass_real :
    ∑ z ∈ Ico 2 (2*300), (∑ s ∈ range 6, (Ct z s : ℝ) / 1000000000) * log (((z:ℝ)+1)/z)
      ≤ ((6:ℕ):ℝ) := by
  have hq : (∑ z ∈ Ico 2 600, ∑ s ∈ range 6, (Ct z s : ℝ) * (u z : ℝ)) ≤ 6 * 1000000000 := by
    have := log_mass_q
    exact_mod_cast this
  have hI : Ico 2 (2*300) = Ico 2 600 := by norm_num
  rw [hI]
  calc ∑ z ∈ Ico 2 600, (∑ s ∈ range 6, (Ct z s : ℝ) / 1000000000) * log (((z:ℝ)+1)/z)
      ≤ ∑ z ∈ Ico 2 600, (∑ s ∈ range 6, (Ct z s : ℝ) / 1000000000) * (u z : ℝ) := by
        apply sum_le_sum
        intro z hz
        apply mul_le_mul_of_nonneg_left (log_le_u (by have := (mem_Ico.1 hz).1; omega))
        exact sum_nonneg (fun s _ => by positivity)
    _ = (∑ z ∈ Ico 2 600, ∑ s ∈ range 6, (Ct z s : ℝ) * (u z : ℝ)) / 1000000000 := by
        rw [sum_div]
        apply sum_congr rfl
        intro z _
        rw [sum_mul, sum_div]
        apply sum_congr rfl
        intro s _
        ring
    _ ≤ ((6:ℕ):ℝ) := by
        rw [div_le_iff₀ (by norm_num)]; push_cast; linarith

/-- **Cutoff `K ≤ 300`, kernel-checked.** -/
theorem window_le_300 : ∀ K : ℕ, K ≤ 300 → ∀ η : ℝ, 0 < η → ∀ᶠ n : ℕ in atTop,
    ∀ A : Finset ℕ, A ⊆ Icc 1 n → (A : Set ℕ).Pairwise (fun a b => n < a.lcm b) →
      (∀ a ∈ A, n < K*a) → ∑ a ∈ A, (1:ℝ)/a ≤ 1 + η := by
  intro K hK η hη
  have h := WindowCertQ.window_of_certificate_Q (K := 300) (B := 6) (Q := 2) (by norm_num) (by norm_num)
    (fun z s => (Ct z s : ℝ) / 1000000000) (fun z s => by positivity) cover_real log_mass_real η hη
  filter_upwards [h] with n hn A hA sep cut
  exact hn A hA sep (fun a ha => lt_of_lt_of_le (cut a ha) (Nat.mul_le_mul_right a hK))

end Cert300



theorem OMA.solution : OMA.R_Erdos542_erdos_542_variants_one_add_little_o_R2_H2_R1_H2_R1.H1 := by
  intro K _hKlo hKhi η hη
  filter_upwards [Cert300.window_le_300 K (by omega) η hη] with n hn A hA cut
  exact hn A hA.1 hA.2 cut
