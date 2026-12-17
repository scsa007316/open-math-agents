import OMAStatements.S_mo_462055
import Mathlib
open Real
open Finset

open Matrix Filter Topology OMA.S_mo_462055
open scoped MatrixOrder

lemma lsq {n : ℕ} (x y : Fin n → ℝ) :
    ∑ l, (x l - y l) ^ 2 = ∑ l, x l ^ 2 + ∑ l, y l ^ 2 - 2 * ∑ l, x l * y l := by
  have : ∀ l, (x l - y l) ^ 2 = x l ^ 2 + y l ^ 2 - 2 * (x l * y l) := fun l => by ring
  simp only [this, sum_sub_distrib, sum_add_distrib, ← Finset.mul_sum]

lemma q1 {n : ℕ} (x : Fin n → Fin n → ℝ) (k : ℕ) (v : Fin n → ℝ) :
    0 ≤ ∑ i, ∑ j, v i * v j * (∑ l, x i l * x j l) ^ k := by
  induction k generalizing v with
  | zero => simp only [pow_zero, mul_one, ← sum_mul_sum]; exact mul_self_nonneg _
  | succ k ih =>
    have : ∑ i, ∑ j, v i * v j * (∑ l, x i l * x j l) ^ (k + 1) =
        ∑ l, ∑ i, ∑ j, (v i * x i l) * (v j * x j l) * (∑ r, x i r * x j r) ^ k := by
      simp only [pow_succ, Finset.mul_sum]
      rw [sum_congr rfl fun i _ => Finset.sum_comm, Finset.sum_comm]
      congr! 3 with l _ i _ j _
      ring
    rw [this]
    exact sum_nonneg fun l _ => ih _

lemma q2 {n : ℕ} (x : Fin n → Fin n → ℝ) {t : ℝ} (ht : 0 ≤ t) (v : Fin n → ℝ) :
    0 ≤ ∑ i, ∑ j, v i * v j * exp (2 * t * ∑ l, x i l * x j l) := by
  refine HasSum.nonneg (fun k => ?_) (hasSum_sum fun i _ => hasSum_sum fun j _ =>
    (by rw [exp_eq_exp_ℝ]; exact NormedSpace.expSeries_div_hasSum_exp (2 * t * ∑ l, x i l * x j l) :
      HasSum _ (exp (2 * t * ∑ l, x i l * x j l))).mul_left (v i * v j))
  have : ∑ i, ∑ j, v i * v j * ((2 * t * ∑ l, x i l * x j l) ^ k / (k.factorial : ℝ)) =
      (2 * t) ^ k / k.factorial * ∑ i, ∑ j, v i * v j * (∑ l, x i l * x j l) ^ k := by
    rw [Finset.mul_sum]
    refine sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]
    exact sum_congr rfl fun j _ => by ring
  simp only [this]
  exact mul_nonneg (by positivity) (q1 x k v)

lemma g1 {n : ℕ} {C : Matrix (Fin n) (Fin n) ℝ} (hG : Gaussian C) :
    C.IsSymm ∧ (∀ i, C i i = 1) ∧ (∀ i j, 0 < C i j) ∧ ∀ t : ℝ, 0 < t → (pw C t).PosSemidef := by
  obtain ⟨x, hx⟩ := hG
  have hs : C.IsSymm := by
    ext i j
    simp only [transpose_apply, hx]
    congr! 3 with l _
    ring
  refine ⟨hs, fun i => by simp [hx], fun i j => (hx i j) ▸ exp_pos _, fun t ht => ?_⟩
  rw [posSemidef_iff_dotProduct_mulVec]
  refine ⟨by ext i j; simp [pw, hs.apply], fun v => ?_⟩
  have hsq i j := lsq (x i) (x j)
  rw [show star v ⬝ᵥ pw C t *ᵥ v = ∑ i, ∑ j, v i * exp (-t * ∑ l, x i l ^ 2) *
      (v j * exp (-t * ∑ l, x j l ^ 2)) * exp (2 * t * ∑ l, x i l * x j l) from ?_]
  · exact q2 x ht.le (fun i => v i * exp (-t * ∑ l, x i l ^ 2))
  simp only [dotProduct, mulVec, Pi.star_apply, star_trivial]
  refine sum_congr rfl fun i _ => ?_
  rw [Finset.mul_sum]
  refine sum_congr rfl fun j _ => ?_
  simp only [pw, of_apply, hx]
  rw [hsq, ← exp_mul]
  generalize ∑ l, x i l ^ 2 = A
  generalize ∑ l, x j l ^ 2 = B
  generalize ∑ l, x i l * x j l = G
  rw [show -(A + B - 2 * G) * t = -t * A + -t * B + 2 * t * G by ring, exp_add, exp_add]
  ring

lemma nl {n : ℕ} {C : Matrix (Fin n) (Fin n) ℝ} (hpos : ∀ i j, 0 < C i j)
    (hpsd : ∀ t : ℝ, 0 < t → (pw C t).PosSemidef) (v : Fin n → ℝ) (hv : ∑ i, v i = 0) :
    0 ≤ ∑ i, ∑ j, v i * v j * log (C i j) := by
  have hd : HasDerivAt (fun t : ℝ => ∑ i, ∑ j, v i * v j * exp (log (C i j) * t))
      (∑ i, ∑ j, v i * v j * log (C i j)) 0 := by
    simpa using HasDerivAt.fun_sum fun i _ => HasDerivAt.fun_sum fun j _ =>
      (((hasDerivAt_id (0 : ℝ)).const_mul (log (C i j))).exp.const_mul (v i * v j))
  refine ge_of_tendsto hd.tendsto_slope_zero_right ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  have := ((posSemidef_iff_dotProduct_mulVec).1 (hpsd t ht)).2 v
  simp only [zero_add, smul_eq_mul, mul_zero, exp_zero, mul_one, ← sum_mul_sum, hv, zero_mul,
    sum_const_zero, sub_zero]
  refine mul_nonneg (inv_nonneg.2 ht.le) (le_of_le_of_eq this ?_)
  simp only [dotProduct, mulVec, pw, of_apply, rpow_def_of_pos (hpos _ _), Pi.star_apply, star_trivial, Finset.mul_sum]
  exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring

lemma ap {n : ℕ} {C : Matrix (Fin n) (Fin n) ℝ} (hs : C.IsSymm) (hd : ∀ i, C i i = 1)
    (hpos : ∀ i j, 0 < C i j) (hpsd : ∀ t : ℝ, 0 < t → (pw C t).PosSemidef) (a : Fin n) :
    (anch C a).PosSemidef := by
  have hL i j : log (C j i) = log (C i j) := by rw [hs.apply]
  rw [posSemidef_iff_dotProduct_mulVec]
  refine ⟨by ext i j; simp [anch, hL j i, hL a i, hL j a]; ring, fun w => ?_⟩
  have := nl hpos hpsd (fun i => w i - if i = a then ∑ k, w k else 0) (by simp [sum_sub_distrib])
  simp only [dotProduct, mulVec, anch, of_apply, Pi.star_apply, star_trivial] 
  simp [sub_mul, mul_sub, sum_sub_distrib, mul_ite, ite_mul, hd, Finset.mul_sum, Finset.sum_mul] at this ⊢
  rw [Finset.sum_comm (f := fun x i => w i * w x * log (C a x))] at this
  have e : ∀ x i, w x * ((log (C x i) - log (C x a) - log (C a i)) / 2 * w i) =
      (w x * w i * log (C x i) - w x * w i * log (C x a) - w x * w i * log (C a i)) / 2 :=
    fun _ _ => by ring
  simp only [e, sum_sub_distrib, ← sum_div]
  linarith

lemma ig {n : ℕ} {C : Matrix (Fin n) (Fin n) ℝ} (hs : C.IsSymm) (hd : ∀ i, C i i = 1)
    (hpos : ∀ i j, 0 < C i j) (hpsd : ∀ t : ℝ, 0 < t → (pw C t).PosSemidef) : Gaussian C := by
  rcases n.eq_zero_or_pos with rfl | hn
  · exact ⟨fun i => i.elim0, fun i => i.elim0⟩
  have hB := ap hs hd hpos hpsd ⟨0, hn⟩
  obtain ⟨X, hX, -, hXX⟩ := CFC.exists_sqrt_of_isSelfAdjoint_of_quasispectrumRestricts hB.isHermitian
    (QuasispectrumRestricts.nnreal_of_nonneg hB.nonneg)
  have h : Xᴴ * X = anch C ⟨0, hn⟩ := by rw [show Xᴴ = X from hX.star_eq]; exact hXX
  have hg p q : ∑ l, X l p * X l q = anch C ⟨0, hn⟩ p q := by
    simpa [mul_apply, conjTranspose_apply] using congr_fun (congr_fun h p) q
  refine ⟨fun i l => X l i, fun i j => ?_⟩
  show C i j = exp (-∑ l, (X l i - X l j) ^ 2)
  rw [lsq (X · i) (X · j)]
  simp only [sq, hg]
  simp [anch, hd, hs.apply]
  conv_lhs => rw [← exp_log (hpos i j)]
  congr 1
  ring

theorem OMA.solution : type_of% @OMA.S_mo_462055.main := fun C =>
  ⟨g1, fun ⟨hs, hd, hp, h⟩ => ig hs hd hp h⟩
