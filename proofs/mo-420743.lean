import OMAStatements.S_mo_420743
open OMA.S_mo_420743 (IsPolytopeFacet IsUniformPolytope IsCircumcenter IsHemipolytope minkowskiInner IsHyperbolicIsometry kleinBall kleinAct IsFacetSupport hypTile hypTileInterior hypFacet TilesHyperbolicSpace)

namespace Mathoverflow420743

/-- Interior hyperbolic dihedral angle between two facet hyperplanes `<u_1, x> = s * d_1` and
`<u_2, x> = s * d_2` whose unit outward normals satisfy `<u_1, u_2> = c`. -/
noncomputable def hypDihedralAngle (s d1 d2 c : ℝ) : ℝ :=
  Real.arccos
    ((s ^ 2 * d1 * d2 - c) /
      (Real.sqrt (1 - s ^ 2 * d1 ^ 2) * Real.sqrt (1 - s ^ 2 * d2 ^ 2)))

/-- Vertex `(i, j)` of the uniform `(p, q)`-duoprism in `R^4` of common Euclidean edge length `2`.
-/
noncomputable def duoprismVertex (p q : ℕ) (i : Fin p) (j : Fin q) :
    EuclideanSpace ℝ (Fin 4) :=
  WithLp.toLp 2 fun k : Fin 4 =>
    match k.1 with
    | 0 => (Real.sin (Real.pi / (p : ℝ)))⁻¹ * Real.cos (2 * Real.pi * (i.1 : ℝ) / (p : ℝ))
    | 1 => (Real.sin (Real.pi / (p : ℝ)))⁻¹ * Real.sin (2 * Real.pi * (i.1 : ℝ) / (p : ℝ))
    | 2 => (Real.sin (Real.pi / (q : ℝ)))⁻¹ * Real.cos (2 * Real.pi * (j.1 : ℝ) / (q : ℝ))
    | _ => (Real.sin (Real.pi / (q : ℝ)))⁻¹ * Real.sin (2 * Real.pi * (j.1 : ℝ) / (q : ℝ))

/-- Finite vertex set of the uniform `(p, q)`-duoprism in `R^4` of edge length `2`. -/
noncomputable def duoprism (p q : ℕ) : Finset (EuclideanSpace ℝ (Fin 4)) :=
  (Set.finite_range (fun ij : Fin p × Fin q => duoprismVertex p q ij.1 ij.2)).toFinset

private abbrev Euc (n : ℕ) : Type := EuclideanSpace ℝ (Fin n)
private abbrev Lor (n : ℕ) : Type := ℝ × EuclideanSpace ℝ (Fin n)
private abbrev LorMap (n : ℕ) : Type := Lor n →ₗ[ℝ] Lor n
open Real
open Real (pi)
open Finset (mem_filter mem_insert_of_mem mem_univ mem_erase mem_insert_self sum_congr
  card_image_of_injective card_pos mem_product card_le_card sum_insert sum_sub_distrib
  card_le_three mem_singleton_self card_insert_le induction_on sum_le_sum sum_nonneg sum_lt_sum
  sum_const_zero inf'_le card_pair mem_union sum_union disjoint_left sum_const card_univ
  card_image_of_injOn filter_true filter_false card_empty subset_univ sum_pair coe_subset univ
  mem_image mem_singleton sum_ite_eq sum_ite_eq' sum_add_distrib mem_image_of_mem sum_image
  smul_sum lt_inf'_iff sum_eq_zero add_sum_erase card_filter_add_card_filter_not mem_insert
  card_le_one eq_empty_of_forall_notMem nonempty_iff_ne_empty)
open Submodule (span_le finrank_mono finrank_add_finrank_orthogonal eq_top_of_finrank_eq
  span_induction smul_mem mem_orthogonal mem_top add_mem eq_of_le_of_finrank_eq mem_span_singleton
  span_singleton_le_iff_mem finrank_le mem_span_singleton_self span finrank_sup_add_finrank_inf_eq
  finrank_map_le mem_orthogonal_singleton_iff_inner_left mem_sup_right mem_sup_left)
open EuclideanSpace (single inner_single_left norm_sq_eq inner_single_right)
open WithLp (toLp)
open Module (finrank)
open AffineSubspace (vsub_mem_direction direction_le)
open LinearMap (comp_apply comp_id finrank_range_of_inj congr_fun coe_mk ker_eq_bot)
open Matrix (cons_val_zero cons_val_one cons_val_fin_one)
open Fin (lastCases sum_univ_two elim0 snoc_castSucc snoc_last val_ne_of_ne last snoc ext_iff)
open Metric (ball_subset_closedBall mem_ball closedBall mem_closedBall)
open Fintype (card_fin card_prod card_subtype card_congr card_bool)
open Nat (add_mod_right mod_self zero_le le_of_not_lt cast_ofNat cast_lt cast_sub cast_zero
  cast_one add_le_add_right cast_pos cast_add cast_mul)
open Prod (snd smul_fst smul_snd snd_add fst_add fst_sub fst)
private abbrev FQ {n : ℕ} (V : Finset (Euc n)) (c u : Euc n) (d : ℝ) : Prop :=
  IsFacetSupport V c u d
private abbrev HY (n : ℕ) (g : LorMap n) : Prop := IsHyperbolicIsometry n g
private abbrev PF {n : ℕ} (V F : Finset (Euc n)) : Prop := IsPolytopeFacet V F
private abbrev UP (n : ℕ) (V : Finset (Euc n)) : Prop := IsUniformPolytope n V
private abbrev KB (n : ℕ) : Set (Euc n) := kleinBall n
private abbrev HF {n : ℕ} (V : Finset (Euc n)) (c : Euc n) (s : ℝ) (u : Euc n) (d : ℝ) :
    Set (Euc n) := hypFacet V c s u d
private noncomputable abbrev DP (p q : ℕ) : Finset (Euc 4) := duoprism p q
private abbrev CC {n : ℕ} := @IsCircumcenter n
private abbrev HP {n : ℕ} := @IsHemipolytope n
private abbrev TI {n : ℕ} := @hypTileInterior n
private abbrev HT {n : ℕ} := @hypTile n
private abbrev TH := TilesHyperbolicSpace
private noncomputable abbrev DV (p q : ℕ) (i : Fin p) (j : Fin q) : Euc 4 := duoprismVertex p q i j
private lemma isr {n : ℕ} (x y : Euc n) (r : ℝ) :
    inner ℝ x (r • y) = r * inner ℝ x y := inner_smul_right x y r
private lemma isl {n : ℕ} (x y : Euc n) (r : ℝ) :
    inner ℝ (r • x) y = starRingEnd ℝ r * inner ℝ x y := inner_smul_left x y r
private lemma iar {n : ℕ} (x y z : Euc n) :
    inner ℝ x (y + z) = inner ℝ x y + inner ℝ x z := inner_add_right x y z
private lemma ial {n : ℕ} (x y z : Euc n) :
    inner ℝ (x + y) z = inner ℝ x z + inner ℝ y z := inner_add_left x y z
private lemma sbr {n : ℕ} (x y z : Euc n) :
    inner ℝ x (y - z) = inner ℝ x y - inner ℝ x z := inner_sub_right x y z
private lemma sbl {n : ℕ} (x y z : Euc n) :
    inner ℝ (x - y) z = inner ℝ x z - inner ℝ y z := inner_sub_left x y z
private lemma izl {n : ℕ} (x : Euc n) : inner ℝ 0 x = 0 := inner_zero_left x
private lemma izr {n : ℕ} (x : Euc n) : inner ℝ x 0 = 0 := inner_zero_right x
private lemma ric {n : ℕ} (x y : Euc n) : inner ℝ y x = inner ℝ x y := real_inner_comm x y
private lemma ris {n : ℕ} (x : Euc n) : inner ℝ x x = ‖x‖ ^ 2 := real_inner_self_eq_norm_sq x
private lemma mll {a b c : ℝ} (h : b ≤ c) (ha : 0 ≤ a) : a * b ≤ a * c :=
  mul_le_mul_of_nonneg_left h ha
private lemma mlr {a b c : ℝ} (h : a ≤ b) (hc : 0 ≤ c) : a * c ≤ b * c :=
  mul_le_mul_of_nonneg_right h hc
private lemma mtl {a b c : ℝ} (h : b < c) (ha : 0 < a) : a * b < a * c :=
  mul_lt_mul_of_pos_left h ha
private lemma mtr {a b c : ℝ} (hc : 0 < c) (h : a < b := by dsimp [s2]; linarith) : a * c < b * c :=
  mul_lt_mul_of_pos_right h hc
private lemma ic0 {a : ℝ} (h : a ≠ 0) : a⁻¹ * a = 1 := inv_mul_cancel₀ h
private lemma mc0 {a : ℝ} (h : a ≠ 0) : a * a⁻¹ = 1 := mul_inv_cancel₀ h
private lemma dc0 (a : ℝ) {b : ℝ} (h : b ≠ 0) : a / b * b = a := div_mul_cancel₀ a h
private lemma clt {x y : ℝ} (hx : 0 ≤ x) (hy : y ≤ pi) (h : x < y) :
    cos y < cos x := cos_lt_cos_of_nonneg_of_le_pi hx hy h
private lemma spp {x : ℝ} (h0 : 0 < x) (h1 : x < pi := by linarith only [s5, tz, (nH (K - 1)).2, pE]) : 0 < sin x := sin_pos_of_pos_of_lt_pi h0 h1
private lemma rna (r : ℝ) : ‖r‖ = |r| := norm_eq_abs r
private lemma nsm {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E] (r : ℝ) (x : E) :
    ‖r • x‖ = ‖r‖ * ‖x‖ := norm_smul r x
private lemma fmp {α : Type*} {s : Finset α} {p : α → Prop} [DecidablePred p] {a : α}
    (h : a ∈ s.filter p) : a ∈ s ∧ p a := mem_filter.mp h
private lemma fmr {α : Type*} {s : Finset α} {p : α → Prop} [DecidablePred p] {a : α}
    (h : a ∈ s ∧ p a) : a ∈ s.filter p := mem_filter.mpr h
private lemma fip {α β : Type*} [DecidableEq β] {f : α → β} {s : Finset α} {b : β}
    (h : b ∈ s.image f) : ∃ a ∈ s, f a = b := mem_image.mp h
private lemma fir {α β : Type*} [DecidableEq β] {f : α → β} {s : Finset α} {b : β}
    (h : ∃ a ∈ s, f a = b) : b ∈ s.image f := mem_image.mpr h
private lemma vmd {n : ℕ} {p1 p2 : Euc n} {s : AffineSubspace ℝ (Euc n)}
    (h1 : p1 ∈ s) (h2 : p2 ∈ s) : p1 -ᵥ p2 ∈ s.direction := vsub_mem_direction h1 h2
private lemma sas {n : ℕ} (s : Set (Euc n)) {x : Euc n} (h : x ∈ s) :
    x ∈ affineSpan ℝ s := subset_affineSpan ℝ s h
private lemma das {n : ℕ} (s : Set (Euc n)) :
    (affineSpan ℝ s).direction = vectorSpan ℝ s := direction_affineSpan ℝ s
private lemma fmo {E : Type*} [AddCommGroup E] [Module ℝ E] [Module.Finite ℝ E]
    {S T : Submodule ℝ E} (h : S ≤ T) : finrank ℝ S ≤ finrank ℝ T := finrank_mono h
private lemma fao {n : ℕ} (S : Submodule ℝ (Euc n)) :
    finrank ℝ S + finrank ℝ ↥Sᗮ = finrank ℝ (Euc n) := finrank_add_finrank_orthogonal S
private lemma fef {n : ℕ} : finrank ℝ (Euc n) = n := finrank_euclideanSpace_fin
private lemma ctv (r : ℝ) : (starRingEnd ℝ) r = r := rfl
private lemma nrs {n : ℕ} (x y : Euc n) :
    ‖x - y‖ ^ 2 = ‖x‖ ^ 2 - 2 * inner ℝ x y + ‖y‖ ^ 2 := norm_sub_sq_real x y
private lemma ril {n : ℕ} (x y : Euc n) : inner ℝ x y ≤ ‖x‖ * ‖y‖ := real_inner_le_norm x y
private lemma sqp {a : ℝ} (h : 0 < a) : 0 < a ^ 2 := sq_pos_of_pos h
private lemma s0n (a : ℝ) : 0 ≤ a ^ 2 := sq_nonneg a
private lemma n0n {E : Type*} [SeminormedAddCommGroup E] (x : E) : 0 ≤ ‖x‖ := norm_nonneg x
private lemma sp0 {x : ℝ} (h : 0 < x) : 0 < √x := sqrt_pos.mpr h
private lemma sn0 (x : ℝ) : 0 ≤ √x := sqrt_nonneg x
private lemma dno {E : Type*} [SeminormedAddCommGroup E] (x y : E) :
    dist x y = ‖x - y‖ := dist_eq_norm x y
private lemma dzr {E : Type*} [SeminormedAddCommGroup E] (x : E) :
    dist x 0 = ‖x‖ := dist_zero_right x
private lemma nml (a : ℕ) {b : ℕ} (h : 0 < b) : a % b < b := Nat.mod_lt a h
private lemma nme {a b : ℕ} (h : a < b := by omega) : a % b = a := Nat.mod_eq_of_lt h
private lemma pps : 0 < pi := pi_pos
private lemma p2p : 0 < 2 * pi := mul_pos two_pos pps
private lemma sqs {x : ℝ} (h : 0 ≤ x) : √x ^ 2 = x := sq_sqrt h
private lemma mss {x : ℝ} (h : 0 ≤ x) : √x * √x = x := mul_self_sqrt h
private lemma miv {α : Type*} [Fintype α] (x : α) : x ∈ univ := mem_univ x
private lemma fio {α : Type*} [DecidableEq α] {a b : α} {s : Finset α} (h : a ∈ s) :
    a ∈ insert b s := mem_insert_of_mem h
private lemma fis {α : Type*} [DecidableEq α] (a : α) (s : Finset α) :
    a ∈ insert a s := mem_insert_self a s
private lemma fmi {α : Type*} [DecidableEq α] {a b : α} {s : Finset α} :
    a ∈ insert b s ↔ a = b ∨ a ∈ s := mem_insert
private lemma fu2 {M : Type*} [AddCommMonoid M] (f : Fin 2 → M) :
    ∑ i, f i = f 0 + f 1 := sum_univ_two f
private lemma dnl {a b c : ℝ} : 0 ≤ a → 0 < c → c ≤ b → a / b ≤ a / c := div_le_div_of_nonneg_left
private lemma dnr {a b c : ℝ} : a ≤ b → 0 ≤ c → a / c ≤ b / c := div_le_div_of_nonneg_right
private lemma dvn {a b : ℝ} : 0 ≤ a → 0 ≤ b → 0 ≤ a / b := div_nonneg
private lemma ssq (x : ℝ) : sin x ^ 2 + cos x ^ 2 = 1 := sin_sq_add_cos_sq x
private lemma csq (x : ℝ) : cos x ^ 2 + sin x ^ 2 = 1 := cos_sq_add_sin_sq x
private lemma cng (x : ℝ) : cos (-x) = cos x := cos_neg x
private lemma cga {α β : Type*} {a1 a2 : α} (f : α → β) (h : a1 = a2) : f a1 = f a2 := congr_arg f h
private lemma sms {M : Type*} [MulAction ℝ M] (a b : ℝ) (x : M) :
    a • b • x = (a * b) • x := smul_smul a b x
private lemma ap0 {a : ℝ} (h : 0 < a) : |a| = a := abs_of_pos h
private lemma an0 {a : ℝ} (h : 0 ≤ a) : |a| = a := abs_of_nonneg h
private lemma ivp {a : ℝ} (h : 0 < a) : 0 < a⁻¹ := inv_pos.mpr h
private lemma ivn {a : ℝ} (h : 0 ≤ a) : 0 ≤ a⁻¹ := inv_nonneg.mpr h
private lemma dvp {a b : ℝ} (ha : 0 < a) (hb : 0 < b) : 0 < a / b := div_pos ha hb
private lemma mrc {a b c : ℝ} (h0 : b ≠ 0) (h : a * b = c * b) : a = c := mul_right_cancel₀ h0 h
private lemma mlc {a b c : ℝ} (h0 : a ≠ 0) (h : a * b = a * c) : b = c := mul_left_cancel₀ h0 h
private lemma clc {x y : ℝ} : 0 ≤ x → y ≤ pi → x ≤ y → cos y ≤ cos x :=
  cos_le_cos_of_nonneg_of_le_pi
private lemma ala {x y : ℝ} : -1 ≤ x → x < y → y ≤ 1 → arccos y < arccos x := arccos_lt_arccos
private lemma fex {n : ℕ} {a b : Fin n} : a.1 = b.1 → a = b := Fin.ext
private lemma f2e {x y : Euc 2} (a : x.ofLp 0 = y.ofLp 0) (b : x.ofLp 1 = y.ofLp 1) : x = y := by
  ext ⟨_ | _ | _, _⟩ <;> [exact a; exact b; omega]
private lemma f4e {x y : Euc 4} (a : x.ofLp 0 = y.ofLp 0) (b : x.ofLp 1 = y.ofLp 1)
    (c : x.ofLp 2 = y.ofLp 2) (d : x.ofLp 3 = y.ofLp 3) : x = y := by
  ext ⟨_ | _ | _ | _ | _, _⟩ <;> [exact a; exact b; exact c; exact d; omega]
private lemma p03 : (0 : ℝ) < 3 := by linarith only [(two_pos : (0 : ℝ) < 2)]
private lemma p04 : (0 : ℝ) < 4 := by linarith only [p03]
private lemma p05 : (0 : ℝ) < 5 := by linarith only [p04]
private lemma p06 : (0 : ℝ) < 6 := by linarith only [p05]
private lemma un0 {n : ℕ} {u : Euc n} (h : ‖u‖ = 1) : u ≠ 0 :=
  fun z => zero_ne_one (norm_zero (E := Euc n) ▸ z ▸ h)
private lemma me0 {n : ℕ} : minkowskiInner ((1 : ℝ), (0 : Euc n)) (1, 0) = -1 := by
  simp only [minkowskiInner, izr, neg_mul, one_mul, add_zero]
private lemma elc {n : ℕ} {x y : Euc n} (h : ∀ i, x.ofLp i = y.ofLp i) : x = y := by
  ext i; exact h i
private lemma llc {n : ℕ} {x y : Lor n} (a : x.1 = y.1)
    (b : ∀ i, x.2.ofLp i = y.2.ofLp i) : x = y := Prod.ext a (elc b)
private lemma dll {a b c : ℝ} : 0 < a → 0 < c → c < b → a / b < a / c := div_lt_div_of_pos_left
private lemma dlr {a b c : ℝ} : a < b → 0 < c → a / c < b / c := div_lt_div_of_pos_right
private lemma k5 {n : ℕ} (x y : Lor n) : minkowskiInner x y = minkowskiInner y x := by
  simp only [minkowskiInner, ric]; ring
private lemma k6 {n : ℕ} (x : Lor n) : minkowskiInner x x = -x.1 ^ 2 + ‖x.2‖ ^ 2 := by
  simp only [minkowskiInner, ris]; ring
private lemma k7 {n : ℕ} (x y z : Lor n) :
    minkowskiInner (x + y) z = minkowskiInner x z + minkowskiInner y z := by
  simp only [minkowskiInner, fst_add, snd_add, ial]; ring
private lemma k8 {n : ℕ} (x y z : Lor n) :
    minkowskiInner x (y + z) = minkowskiInner x y + minkowskiInner x z := by rw [k5, k7, k5 y, k5 z]
private lemma k9 {n : ℕ} (r : ℝ) (x y : Lor n) :
    minkowskiInner (r • x) y = r * minkowskiInner x y := by
  simp only [minkowskiInner, smul_fst, smul_snd, smul_eq_mul, isl, ctv]; ring
private lemma kA {n : ℕ} (r : ℝ) (x y : Lor n) :
    minkowskiInner x (r • y) = r * minkowskiInner x y := by rw [k5, k9, k5]
private lemma kB {n : ℕ} (x y z : Lor n) :
    minkowskiInner (x - y) z = minkowskiInner x z - minkowskiInner y z := by
  simp only [sub_eq_add_neg, show -y = (-1 : ℝ) • y from (neg_one_smul ℝ y).symm, k7, k9]; ring
private lemma kC {n : ℕ} (x y z : Lor n) :
    minkowskiInner x (y - z) = minkowskiInner x y - minkowskiInner x z := by rw [k5, kB, k5 y, k5 z]
private lemma kE {n : ℕ} {x : Euc n} : x ∈ KB n ↔ ‖x‖ < 1 := by
  simp [kleinBall, mem_ball, dist_zero_right]
private lemma kF {n : ℕ} {x y : Lor n} (hx : minkowskiInner x x < 0) (xt : 0 < x.1)
    (hy : minkowskiInner y y < 0) (pZ : 0 < y.1) :
    minkowskiInner x y ≤ -√(-minkowskiInner x x) * √(-minkowskiInner y y) := by
  rw [k6] at hx hy; have hnx : ‖x.2‖ ^ 2 < x.1 ^ 2 := by linarith only [hx]
  have hny : ‖y.2‖ ^ 2 < y.1 ^ 2 := by linarith only [hy]
  have nZ : inner ℝ x.2 y.2 ≤ ‖x.2‖ * ‖y.2‖ := ril x.2 y.2
  have ha : 0 ≤ x.1 * y.1 - ‖x.2‖ * ‖y.2‖ := by
    have h1 : ‖x.2‖ < x.1 := (sq_lt_sq₀ (n0n x.2) xt.le).mp hnx
    have h2 : ‖y.2‖ < y.1 := (sq_lt_sq₀ (n0n y.2) pZ.le).mp hny
    exact sub_nonneg.mpr (mul_le_mul h1.le h2.le (n0n y.2) xt.le)
  have x9 : √(x.1 ^ 2 - ‖x.2‖ ^ 2) * √(y.1 ^ 2 - ‖y.2‖ ^ 2) ≤ x.1 * y.1 - ‖x.2‖ * ‖y.2‖ := by
    rw [← sqrt_mul (sub_nonneg.mpr hnx.le)]; refine sqrt_le_iff.mpr ⟨ha, ?_⟩
    exact le_of_sub_nonneg (le_of_le_of_eq (s0n (x.1 * ‖y.2‖ - y.1 * ‖x.2‖)) (by ring))
  have rE : -minkowskiInner x x = x.1 ^ 2 - ‖x.2‖ ^ 2 := by rw [k6]; ring
  have c7 : -minkowskiInner y y = y.1 ^ 2 - ‖y.2‖ ^ 2 := by rw [k6]; ring
  rw [rE, c7]; simp only [minkowskiInner]; linarith
private lemma kG {n : ℕ} {g : LorMap n} (hg : HY n g) : Function.Injective g := by
  rw [← ker_eq_bot, Submodule.eq_bot_iff]; intro x hx
  have h0 : ∀ y : Lor n, minkowskiInner x y = 0 := fun y => by
    rw [← hg.1 x y, hx]; dsimp [minkowskiInner]; rw [izl]; ring
  have ht : x.1 = 0 := by
    have := h0 (1, 0)
    simp only [minkowskiInner, mul_one, izr, add_zero, neg_eq_zero] at this; exact this
  have hs : x.2 = 0 := by
    have := h0 (0, x.2)
    simp only [minkowskiInner, mul_zero, zero_add, inner_self_eq_zero] at this; exact this
  exact Prod.ext ht hs
private lemma kH {n : ℕ} {g : LorMap n} (hg : HY n g)
    {x : Lor n} (hx : minkowskiInner x x < 0) (xt : 0 < x.1) :
    0 < (g x).1 := by
  have eJ : minkowskiInner (g (1, 0)) (g (1, 0)) < 0 := by rw [hg.1, me0]; exact neg_one_lt_zero
  have fr : minkowskiInner (g x) (g x) < 0 := by rw [hg.1]; exact hx
  have yy : minkowskiInner x (1, 0) = -x.1 := by dsimp [minkowskiInner]; rw [izr]; ring
  have vI : minkowskiInner (g x) (g (1, 0)) < 0 := by rw [hg.1, yy]; linarith
  by_contra xJ
  have hle' : (g x).1 ≤ 0 := not_lt.mp xJ; have rR : (g x).1 ≠ 0 := by
    intro hz; rw [k6, hz] at fr; linarith only [fr, s0n ‖(g x).2‖]
  have xE : (g x).1 < 0 := lt_of_le_of_ne hle' rR; have bO : minkowskiInner (-g x) (-g x) < 0 := by
    simpa [k6] using fr
  have qc0 := kF bO (show 0 < (-g x).1 from neg_pos.mpr xE) eJ hg.2
  have xD : 0 < √(-minkowskiInner (-g x) (-g x)) *
      √(-minkowskiInner (g (1, 0)) (g (1, 0))) :=
    mul_pos (sp0 (by linarith)) (sp0 (by linarith))
  have cF : minkowskiInner (-g x) (g (1, 0)) = -minkowskiInner (g x) (g (1, 0)) := by
    simp only [minkowskiInner, Prod.fst_neg, Prod.snd_neg, inner_neg_left]; ring
  linarith
private lemma kI (n : ℕ) : HY n LinearMap.id := ⟨fun _ _ => rfl, zero_lt_one⟩
private lemma kJ {n : ℕ} {g1 g2 : LorMap n} (h1 : HY n g1) (h2 : HY n g2) : HY n (g1.comp g2) := by
  refine ⟨fun x y => by simp [h1.1, h2.1], ?_⟩
  have he : minkowskiInner ((1 : ℝ), (0 : Euc n)) (1, 0) < 0 := by rw [me0]; exact neg_one_lt_zero
  exact kH h1 (by rw [h2.1]; exact he) h2.2
private noncomputable def kK {n : ℕ} {g : LorMap n} (hg : HY n g) : Lor n ≃ₗ[ℝ] Lor n :=
  LinearEquiv.ofBijective g ⟨kG hg, LinearMap.injective_iff_surjective.mp (kG hg)⟩
private noncomputable def kL {n : ℕ} {g : LorMap n} (hg : HY n g) : LorMap n :=
  (kK hg).symm.toLinearMap
private lemma kM {n : ℕ} {g : LorMap n} (hg : HY n g) : (kL hg).comp g = LinearMap.id :=
  LinearMap.ext fun x => (kK hg).symm_apply_apply x
private lemma kN {n : ℕ} {g : LorMap n} (hg : HY n g) : g.comp (kL hg) = LinearMap.id :=
  LinearMap.ext fun x => (kK hg).apply_symm_apply x
private lemma kO {n : ℕ} {g : LorMap n} (hg : HY n g) : HY n (kL hg) := by
  have kj : ∀ x y, minkowskiInner (kL hg x) (kL hg y) = minkowskiInner x y := by
    intro x y; have h1 := hg.1 (kL hg x) (kL hg y)
    have hx : g (kL hg x) = x := (kK hg).apply_symm_apply x
    have hy : g (kL hg y) = y := (kK hg).apply_symm_apply y; rw [hx, hy] at h1; exact h1.symm
  refine ⟨kj, ?_⟩
  set z := kL hg (1, 0); have rW : g z = (1, 0) := (kK hg).apply_symm_apply (1, 0)
  have x9 : minkowskiInner (g z) (g (1, 0)) = -(g (1, 0)).1 := by
    rw [rW]; dsimp [minkowskiInner]; rw [izl]; ring
  rw [hg.1] at x9; have qhq : minkowskiInner z (1, 0) < 0 := by linarith only [x9, hg.2]
  simp only [minkowskiInner, mul_one, izr, add_zero, Left.neg_neg_iff] at qhq; exact qhq
private lemma kP {n : ℕ} {x : Euc n} (hx : x ∈ KB n) : minkowskiInner ((1 : ℝ), x) (1, x) < 0 := by
  rw [k6]; linarith only [(sq_lt_one_iff₀ (n0n x)).mpr (kE.mp hx)]
private lemma kQ {n : ℕ} {g : LorMap n} (hg : HY n g)
    {x : Euc n} (hx : x ∈ KB n) : 0 < (g (1, x)).1 :=
  kH hg (kP hx) zero_lt_one
private lemma kR {n : ℕ} {g : LorMap n} (hg : HY n g)
    {x : Euc n} (hx : x ∈ KB n) : kleinAct g x ∈ KB n := by
  have ht : 0 < (g (1, x)).1 := kQ hg hx; have hm : minkowskiInner (g (1, x)) (g (1, x)) < 0 := by
    rw [hg.1]; exact kP hx
  rw [k6] at hm; rw [kE, kleinAct, nsm, rna, abs_inv, ap0 ht]
  have xE : ‖(g (1, x)).2‖ < (g (1, x)).1 := (sq_lt_sq₀ (n0n _) ht.le).mp (by linarith)
  rw [inv_mul_lt_iff₀ ht]; linarith
private lemma kS {n : ℕ} {g : LorMap n} {x : Euc n} (ht : (g (1, x)).1 ≠ 0) :
    ((1 : ℝ), kleinAct g x) = ((g (1, x)).1)⁻¹ • g (1, x) := by
  exact Prod.ext (ic0 ht).symm rfl
private lemma kT {n : ℕ} (x : Euc n) : kleinAct LinearMap.id x = x := by
  rw [kleinAct]; change (1 : ℝ)⁻¹ • x = x; rw [inv_one, one_smul]
private lemma kU {n : ℕ} (g1 g2 : LorMap n) (x : Euc n) (ht2 : (g2 (1, x)).1 ≠ 0) :
    kleinAct (g1.comp g2) x = kleinAct g1 (kleinAct g2 x) := by
  set a : ℝ := (g2 (1, x)).1; have h1 : g1 (1, kleinAct g2 x) = a⁻¹ • g1 (g2 (1, x)) := by
    rw [kS ht2, map_smul]
  rw [kleinAct, kleinAct, comp_apply, h1, smul_fst, smul_snd, smul_eq_mul, sms]
  congr 1
  rw [mul_inv_rev, inv_inv, mul_inv_cancel_right₀ ht2]
private lemma kV {n : ℕ} {g1 g2 : LorMap n} (h2 : HY n g2) {x : Euc n} (hx : x ∈ KB n) :
    kleinAct (g1.comp g2) x = kleinAct g1 (kleinAct g2 x) :=
  kU g1 g2 x (kQ h2 hx).ne'
private lemma kW {n : ℕ} {g : LorMap n} (hg : HY n g) {x : Euc n} (hx : x ∈ KB n) :
    kleinAct (kL hg) (kleinAct g x) = x := by
  rw [← kV hg hx, kM hg, kT]
private lemma kX {n : ℕ} {g : LorMap n} (hg : HY n g) {x : Euc n} (hx : x ∈ KB n) :
    kleinAct g (kleinAct (kL hg) x) = x := by
  rw [← kV (kO hg) hx, kN hg, kT]
private noncomputable def kY {n : ℕ} (N : Lor n) : LorMap n where
  toFun x := x - (2 * minkowskiInner x N / minkowskiInner N N) • N
  map_add' x y := by
    rw [k7]; have h : (2 * (minkowskiInner x N + minkowskiInner y N) / minkowskiInner N N) =
        (2 * minkowskiInner x N / minkowskiInner N N) +
        (2 * minkowskiInner y N / minkowskiInner N N) := by ring
    rw [h, add_smul]; abel
  map_smul' r x := by
    rw [k9, RingHom.id_apply, smul_sub, sms]
    congr 2
    ring
private lemma kZ {n : ℕ} (N x : Lor n) :
    kY N x = x - (2 * minkowskiInner x N / minkowskiInner N N) • N := rfl
private lemma l3 {n : ℕ} {N : Lor n} (hN : 0 < minkowskiInner N N) (x y : Lor n) :
    minkowskiInner (kY N x) (kY N y) = minkowskiInner x y := by
  have xF := hN.ne'; simp only [kZ, kB, kC, k9, kA]; rw [k5 N y]
  refine mrc xF ?_; simp only [sub_mul, mul_assoc, dc0 _ xF]; ring
private lemma l4 {n : ℕ} {N : Lor n} (hN : 0 < minkowskiInner N N) : HY n (kY N) := by
  refine ⟨l3 hN, ?_⟩
  have xF : minkowskiInner N N ≠ 0 := hN.ne'
  have hm : minkowskiInner ((1 : ℝ), (0 : Euc n)) N = -N.1 := by rw [minkowskiInner, izl]; ring
  have rz : (kY N (1, 0)).1 = (minkowskiInner N N + 2 * N.1 ^ 2) / minkowskiInner N N := by
    simp only [kZ, fst_sub, smul_fst, smul_eq_mul, hm]
    rw [eq_div_iff xF, sub_mul, mul_right_comm, dc0 _ xF]; ring
  rw [rz]; exact dvp (by linarith only [hN, s0n N.1]) hN
private noncomputable def l6 {n : ℕ} (z : Lor n) : LorMap n := kY (z - (1, 0))
private lemma l7 {n : ℕ} {z : Lor n} (hz : minkowskiInner z z = -1) (tq : 0 < z.1) :
    ∃ h : LorMap n, HY n h ∧ h z = (1, 0) := by
  by_cases xG : z = (1, 0)
  · exact ⟨LinearMap.id, kI n, by simp [xG]⟩
  · have vQ : 1 ≤ z.1 := by
      rw [k6] at hz; exact (one_le_sq_iff₀ tq.le).mp (by linarith only [hz, s0n ‖z.2‖])
    have xm : 1 < z.1 := by
      refine lt_of_le_of_ne vQ (fun h1 => xG ?_)
      rw [k6, ← h1] at hz; have hn : ‖z.2‖ = 0 := sq_eq_zero_iff.mp (by linarith only [hz])
      exact Prod.ext h1.symm (norm_eq_zero.mp hn)
    set N : Lor n := z - (1, 0); have hNN : minkowskiInner N N = 2 * (z.1 - 1) := by
      rw [show N = z - (1, 0) from rfl, kB, kC, kC, hz]
      have h1 : minkowskiInner z (1, 0) = -z.1 := by dsimp [minkowskiInner]; rw [izr]; ring
      have h2 : minkowskiInner ((1 : ℝ), (0 : Euc n)) z = -z.1 := by rw [k5]; exact h1
      have h3 : minkowskiInner ((1 : ℝ), (0 : Euc n)) (1, 0) = -1 := me0; linarith
    have xD : 0 < minkowskiInner N N := by linarith
    refine ⟨l6 z, l4 xD, ?_⟩
    have hzN : minkowskiInner z N = z.1 - 1 := by
      rw [show N = z - (1, 0) from rfl, kC, hz]
      have h1 : minkowskiInner z (1, 0) = -z.1 := by dsimp [minkowskiInner]; rw [izr]; ring
      linarith
    rw [l6, kZ, hzN, hNN]; have xF : z.1 - 1 ≠ 0 := by linarith
    have hq : 2 * (z.1 - 1) / (2 * (z.1 - 1)) = 1 := div_self (mul_ne_zero two_ne_zero xF)
    rw [hq, one_smul]; exact sub_sub_cancel z (1, 0)
private lemma m3 {x y : ℝ} (h : x ^ 2 < y ^ 2) (hy : 0 ≤ y) : x < y := by
  by_contra xe
  exact not_le.mpr h (pow_le_pow_left₀ hy (not_lt.mp xe) 2)
private lemma m4 {n : ℕ} (u x : Euc n) :
    x ∈ (span ℝ ({u} : Set (Euc n)))ᗮ ↔ inner ℝ u x = 0 := by
  rw [mem_orthogonal_singleton_iff_inner_left, ric]
private lemma m6 {n : ℕ} {u x y : Euc n} (h : inner ℝ u (x - y) = 0) :
    x -ᵥ y ∈ (↑(span ℝ ({u} : Set (Euc n)))ᗮ : Set (Euc n)) :=
  (m4 u (x - y)).mpr h
private lemma m7 {n : ℕ} {S : Set (Euc n)} {u c : Euc n} {d : ℝ}
    (hS : ∀ v ∈ S, inner ℝ u (v - c) = d) :
    (affineSpan ℝ S).direction ≤ (span ℝ ({u} : Set (Euc n)))ᗮ := by
  rw [das, vectorSpan, span_le]; rintro _ ⟨x, hx, y, hy, rfl⟩; simp only [SetLike.mem_coe, m4]
  have hsub : x -ᵥ y = (x - c) - (y - c) := by rw [vsub_eq_sub, sub_sub_sub_cancel_right]
  rw [hsub, sbr, hS x hx, hS y hy, sub_self]
private lemma m8 {n : ℕ} {u : Euc n} (hu : u ≠ 0) :
    finrank ℝ (↥(span ℝ ({u} : Set (Euc n)))ᗮ) = n - 1 := by
  have gD := fao (span ℝ ({u} : Set (Euc n))); rw [finrank_span_singleton hu, fef] at gD; omega
private lemma m9 {n : ℕ} {F : Finset (Euc n)} {v0 : Euc n}
    (xD : 0 < finrank ℝ (affineSpan ℝ (F : Set (Euc n))).direction := by omega) :
    ∃ v1 ∈ F, v1 ≠ v0 := by
  by_contra wa
  have rh : (affineSpan ℝ (F : Set (Euc n))).direction = ⊥ := by
    rw [eq_bot_iff, das, vectorSpan, span_le]; rintro _ ⟨x, hx, y, hy, rfl⟩
    have xt : x = v0 := by_contra fun h => wa ⟨x, hx, h⟩
    have pZ : y = v0 := by_contra fun h => wa ⟨y, hy, h⟩
    simp [xt, pZ]
  rw [rh, finrank_bot] at xD; omega
private lemma mA {n : ℕ} {F : Finset (Euc n)}
    (xD : 0 < finrank ℝ (affineSpan ℝ (F : Set (Euc n))).direction := by omega) :
    F.Nonempty := by
  obtain ⟨v1, xs, _⟩ := m9 (v0 := 0) xD; exact ⟨v1, xs⟩
private lemma mH (x y : Euc 2) : inner ℝ x y = x.ofLp 0 * y.ofLp 0 + x.ofLp 1 * y.ofLp 1 := by
  rw [PiLp.inner_apply, fu2]; simp only [RCLike.inner_apply, ctv]; ring
private lemma mR {n : ℕ} {z v : Lor n}
    (hz : minkowskiInner z z < 0) (xI : minkowskiInner z v = 0) (hv : v ≠ 0) :
    0 < minkowskiInner v v := by
  have pT : z.1 ≠ 0 := by intro h0; rw [k6, h0] at hz; linarith only [hz, s0n ‖z.2‖]
  let gc : ℝ := if 0 < z.1 then 1 else -1
  have sK : gc ^ 2 = 1 := by dsimp [gc]; split_ifs <;> norm_num
  let r : ℝ := √(-minkowskiInner z z); have hr : 0 < r := sp0 (neg_pos.mpr hz)
  let z0 : Lor n := (gc * r⁻¹) • z; have pV : minkowskiInner z0 z0 = -1 := by
    rw [k9, kA]; have yJ : r ^ 2 = -minkowskiInner z z := sqs (neg_pos.mpr hz).le
    calc (gc * r⁻¹) * ((gc * r⁻¹) * minkowskiInner z z)
        = gc ^ 2 * (r ^ 2)⁻¹ * minkowskiInner z z := by ring
      _ = 1 * (-minkowskiInner z z)⁻¹ * minkowskiInner z z := by rw [sK, yJ]
      _ = -1 := by rw [one_mul, inv_neg, neg_mul, ic0 hz.ne]
  have qcr : 0 < z0.1 := by
    change 0 < gc * r⁻¹ * z.1; dsimp [gc]; split_ifs with hp
    · exact mul_pos (mul_pos one_pos (ivp hr)) hp
    · have hn : z.1 < 0 := lt_of_le_of_ne (not_lt.mp hp) pT
      have : (-1) * r⁻¹ * z.1 = r⁻¹ * (-z.1) := by ring
      rw [this]; exact mul_pos (ivp hr) (neg_pos.mpr hn)
  obtain ⟨hb, aT, yC⟩ := l7 pV qcr; let w : Lor n := hb v; have vv : w.1 = 0 := by
    have hm : minkowskiInner (hb z0) w = minkowskiInner z0 v := aT.1 z0 v
    rw [yC] at hm; dsimp only [z0] at hm; rw [k9, xI, mul_zero] at hm
    simp only [minkowskiInner, izl] at hm; linarith
  have qcs : w.2 ≠ 0 := fun h2 => hv (kG aT (by rw [map_zero]; exact Prod.ext vv h2))
  have kj : minkowskiInner w w = minkowskiInner v v := aT.1 v v; rw [← kj, k6, vv]
  have hp : 0 < ‖w.2‖ ^ 2 := sqp (norm_pos_iff.mpr qcs); linarith
private noncomputable def mS {n : ℕ} (x0 : Euc n) (v : Lor n) : Euc n := v.2 - v.1 • x0
private lemma mT {n : ℕ} (x0 : Euc n) (v : Lor n) (t : ℝ) :
    ((1 : ℝ), x0 + t • mS x0 v) = (1 - t * v.1) • ((1 : ℝ), x0) + t • v := by
  ext1
  · simp
  · simp only [mS, smul_snd, snd_add]; refine elc fun _ => by dsimp; ring
private lemma mU {n : ℕ} {x0 : Euc n} {v N : Lor n} (hN : minkowskiInner N (1, x0) = 0) (t : ℝ) :
    minkowskiInner N (1, x0 + t • mS x0 v) = t * minkowskiInner N v := by
  rw [mT, k8, kA, kA, hN, mul_zero, zero_add]
private lemma mV {n m : ℕ} {x0 : Euc n} (xt : x0 ∈ KB n)
    (xi : Euc n) (A : Finset (Fin m)) (L : Fin m → Lor n)
    (vI : ∀ l ∈ A, minkowskiInner (L l) (1, x0) < 0) :
    ∃ eps : ℝ, 0 < eps ∧ ∀ t : ℝ, |t| < eps → x0 + t • xi ∈ KB n ∧
      ∀ l ∈ A, minkowskiInner (L l) (1, x0 + t • xi) < 0 := by
  classical
  have x7 : ‖x0‖ < 1 := kE.mp xt; let e0 := (1 - ‖x0‖) / (‖xi‖ + 1)
  have nW : 0 < e0 := dvp (sub_pos.mpr x7) (by linarith only [n0n xi])
  let el : Fin m → ℝ := fun l =>
    (-minkowskiInner (L l) (1, x0)) / (|minkowskiInner (L l) (0, xi)| + 1)
  let S : Finset ℝ := insert e0 (A.image el); have rn : S.Nonempty := Finset.insert_nonempty e0 _
  refine ⟨S.inf' rn id, ?_, ?_⟩
  · rw [lt_inf'_iff]
    intro r hr; rcases fmi.mp hr with rfl | xY
    · exact nW
    · rcases fip xY with ⟨l, hl, rfl⟩
      exact dvp (neg_pos.mpr (vI l hl)) (add_pos_of_nonneg_of_pos (abs_nonneg _) one_pos)
  · intro t ht
    have p8 : |t| < e0 := lt_of_lt_of_le ht (inf'_le id (fis e0 _))
    refine ⟨kE.mpr ?_, fun l hl => ?_⟩
    · have h1 : |t| * (‖xi‖ + 1) < 1 - ‖x0‖ := (lt_div_iff₀ (by linarith only [n0n xi])).mp p8
      have h2 : ‖x0 + t • xi‖ ≤ ‖x0‖ + |t| * ‖xi‖ := by
        calc ‖x0 + t • xi‖ ≤ ‖x0‖ + ‖t • xi‖ := norm_add_le _ _
          _ = ‖x0‖ + |t| * ‖xi‖ := by rw [nsm, rna]
      linarith [abs_nonneg t]
    · have p7 : |t| < el l := lt_of_lt_of_le ht (inf'_le id (fio (mem_image_of_mem el hl)))
      have h1 : |t| * (|minkowskiInner (L l) (0, xi)| + 1) < -minkowskiInner (L l) (1, x0) :=
        (lt_div_iff₀ (add_pos_of_nonneg_of_pos (abs_nonneg _) one_pos)).mp p7
      have sG : ((1 : ℝ), x0 + t • xi) = ((1 : ℝ), x0) + t • ((0 : ℝ), xi) := by ext1 <;> simp
      rw [sG, k8, kA]
      have hbd : t * minkowskiInner (L l) (0, xi) ≤ |t| * |minkowskiInner (L l) (0, xi)| := by
        rw [← abs_mul]; exact le_abs_self _
      linarith [abs_nonneg t]
private lemma mW {n d : ℕ} {x0 : Euc n} (xt : x0 ∈ KB n) (B : Fin d → Lor n) {U W : Lor n}
    (hUU : minkowskiInner U U = 1) (hWW : minkowskiInner W W = 1)
    (hUx : minkowskiInner U (1, x0) = 0) (hWx : minkowskiInner W (1, x0) = 0)
    (hBW : ∀ p, minkowskiInner (B p) W = 0) (hBU : ∀ p, minkowskiInner (B p) U = 0)
    (eC : ∀ v : Lor n, minkowskiInner v (1, x0) = 0 →
      (∀ p, minkowskiInner (B p) v = 0) → minkowskiInner U v = 0 → minkowskiInner W v = 0) :
    W = U ∨ W = -U := by
  let c : ℝ := minkowskiInner U W; let v : Lor n := W - c • U
  have nJ : minkowskiInner v (1, x0) = 0 := by rw [kB, k9, hWx, hUx]; ring
  have hvB : ∀ p, minkowskiInner (B p) v = 0 := fun p => by
    rw [kC, kA, hBW p, hBU p]; ring
  have hvU : minkowskiInner U v = 0 := by dsimp [v, c]; rw [kC, kA, hUU]; ring
  have hvW : minkowskiInner W v = 0 := eC v nJ hvB hvU; have fV : minkowskiInner v v = 0 := by
    change minkowskiInner (W - c • U) v = 0; rw [kB, k9, hvW, hvU]; ring
  have xW : v = 0 := by
    by_contra xF
    have yE : minkowskiInner ((1 : ℝ), x0) (1, x0) < 0 := kP xt
    have pa : minkowskiInner ((1 : ℝ), x0) v = 0 := by rw [k5]; exact nJ
    exact (mR yE pa xF).ne' fV
  have rl : W = c • U := sub_eq_zero.mp xW; have qT : c ^ 2 = 1 := by
    have h1 := hWW; rw [rl, k9, kA, hUU] at h1; linarith
  rcases sq_eq_one_iff.mp qT with yf | hcm1
  · left; rw [rl, yf, one_smul]
  · right; rw [rl, hcm1, neg_one_smul]
private def mX {n : ℕ} (s : ℝ) (f : Euc n × ℝ) : Lor n := (s * f.2, f.1)
private noncomputable def mY {n : ℕ} (s : ℝ) (f : Euc n × ℝ) : Lor n :=
  (√(1 - s ^ 2 * f.2 ^ 2))⁻¹ • mX s f
private noncomputable def mZ {n : ℕ} (s : ℝ) (fa fb : Euc n × ℝ) : Lor n :=
  let c := minkowskiInner (mY s fa) (mY s fb)
  (√(1 - c ^ 2))⁻¹ • (mY s fb - c • mY s fa)
private def u4 {n m : ℕ} (V : Finset (Euc n)) (c : Euc n) (s : ℝ) (F : Fin m → Euc n × ℝ) : Prop :=
  0 < s ∧ Function.Injective F ∧ (∀ k, ‖(F k).1‖ = 1 ∧ 0 < (F k).2 ∧ s * (F k).2 < 1) ∧
  (∀ u d, FQ V c u d ↔ ∃ k, F k = (u, d)) ∧
  (∀ a b l : Fin m, b ≠ a → l ≠ a → l ≠ b → (∃ x ∈ KB n, inner ℝ (F a).1 x = s * (F a).2 ∧
      inner ℝ (F b).1 x = s * (F b).2 ∧ inner ℝ (F l).1 x = s * (F l).2) →
    ∀ α β : ℝ, mX s (F l) ≠ α • mX s (F a) + β • mX s (F b))
private def u5 {n m : ℕ} (s : ℝ) (F : Fin m → Euc n × ℝ) (a : Fin m) : Prop :=
  ∃ x ∈ KB n, inner ℝ (F a).1 x = s * (F a).2 ∧ ∀ l, l ≠ a → inner ℝ (F l).1 x < s * (F l).2
private def u6 {n m : ℕ} (s : ℝ) (F : Fin m → Euc n × ℝ) (a b : Fin m) : Prop :=
  b ≠ a ∧ ∃ x ∈ KB n, inner ℝ (F a).1 x = s * (F a).2 ∧ inner ℝ (F b).1 x = s * (F b).2 ∧
    ∀ l, l ≠ a → l ≠ b → inner ℝ (F l).1 x < s * (F l).2
private lemma u7 {n : ℕ} {s : ℝ} (hs : 0 < s) {f : Euc n × ℝ}
    (hf : ‖f.1‖ = 1 ∧ 0 < f.2 ∧ s * f.2 < 1) :
    0 < 1 - s ^ 2 * f.2 ^ 2 ∧ 0 < √(1 - s ^ 2 * f.2 ^ 2) ∧
    minkowskiInner (mY s f) (mY s f) = 1 ∧ (∀ x : Euc n, minkowskiInner (mY s f) (1, x) =
      (√(1 - s ^ 2 * f.2 ^ 2))⁻¹ * (inner ℝ f.1 x - s * f.2)) := by
  have sM : 0 < s * f.2 := mul_pos hs hf.2.1; have h1 : 0 < 1 - s ^ 2 * f.2 ^ 2 := by
    rw [← mul_pow]; exact sub_pos.mpr ((sq_lt_one_iff₀ sM.le).mpr hf.2.2)
  have h2 : 0 < √(1 - s ^ 2 * f.2 ^ 2) := sp0 h1; refine ⟨h1, h2, ?_, fun x => ?_⟩
  · rw [mY, k9, kA, mX, k6, hf.1]
    have xd : √(1 - s ^ 2 * f.2 ^ 2) ^ 2 = 1 - s ^ 2 * f.2 ^ 2 := sqs h1.le
    have q7 : -(s * f.2) ^ 2 + 1 ^ 2 = 1 - s ^ 2 * f.2 ^ 2 := by ring
    rw [q7, ← mul_assoc, ← mul_inv, ← sq, xd, ic0 h1.ne']
  · rw [mY, k9, mX, minkowskiInner]; dsimp only; ring
private lemma u8 {n : ℕ} {s : ℝ} (hs : 0 < s) {f : Euc n × ℝ}
    (hf : ‖f.1‖ = 1 ∧ 0 < f.2 ∧ s * f.2 < 1) (x : Euc n) :
    (minkowskiInner (mY s f) (1, x) ≤ 0 ↔ inner ℝ f.1 x ≤ s * f.2) ∧
    (minkowskiInner (mY s f) (1, x) < 0 ↔ inner ℝ f.1 x < s * f.2) ∧
    (minkowskiInner (mY s f) (1, x) = 0 ↔ inner ℝ f.1 x = s * f.2) := by
  obtain ⟨_, y8, _, q7⟩ := u7 hs hf; have hi : 0 < (√(1 - s ^ 2 * f.2 ^ 2))⁻¹ := ivp y8
  rw [q7 x]; refine ⟨⟨fun h => sub_nonpos.mp (nonpos_of_mul_nonpos_right h hi),
      fun h => mul_nonpos_of_nonneg_of_nonpos hi.le (sub_nonpos.mpr h)⟩,
    ⟨fun h => sub_neg.mp (neg_of_mul_neg_right h hi.le),
      fun h => mul_neg_of_pos_of_neg hi (sub_neg.mpr h)⟩,
    ⟨fun h => ?_, fun h => by rw [sub_eq_zero.mpr h, mul_zero]⟩⟩
  · rcases mul_eq_zero.mp h with h0 | h0
    · exact absurd h0 hi.ne'
    · exact sub_eq_zero.mp h0
private lemma u9 {n : ℕ} {s : ℝ} {f1 f2 : Euc n × ℝ} : minkowskiInner (mY s f1) (mY s f2) =
      (inner ℝ f1.1 f2.1 - s ^ 2 * f1.2 * f2.2) /
        (√(1 - s ^ 2 * f1.2 ^ 2) * √(1 - s ^ 2 * f2.2 ^ 2)) := by
  rw [mY, mY, k9, kA, mX, mX]; simp only [minkowskiInner, div_eq_mul_inv, mul_inv]; ring
private lemma uA {n : ℕ} {s : ℝ} {f1 f2 : Euc n × ℝ} :
    hypDihedralAngle s f1.2 f2.2 (inner ℝ f1.1 f2.1) =
      arccos (-minkowskiInner (mY s f1) (mY s f2)) := by
  rw [hypDihedralAngle, u9, ← neg_div]; congr 2; ring
private lemma uB {n m : ℕ} {V : Finset (Euc n)} {c : Euc n} {s : ℝ}
    {F : Fin m → Euc n × ℝ} (xH : u4 V c s F) (x : Euc n) :
    (x ∈ HT V c s ↔ x ∈ KB n ∧ ∀ k, minkowskiInner (mY s (F k)) (1, x) ≤ 0) ∧
    (x ∈ TI V c s ↔ x ∈ KB n ∧ ∀ k, minkowskiInner (mY s (F k)) (1, x) < 0) ∧
    (∀ a, x ∈ HF V c s (F a).1 (F a).2 ↔ x ∈ KB n ∧ minkowskiInner (mY s (F a)) (1, x) = 0 ∧
      ∀ k, minkowskiInner (mY s (F k)) (1, x) ≤ 0) := by
  rcases xH with ⟨hs, _, hF, vK, _⟩
  refine ⟨?_, ?_, fun a => ?_⟩
  · constructor
    · rintro ⟨hx, wa⟩
      exact ⟨hx, fun k => (u8 hs (hF k) x).1.mpr (wa _ _ ((vK _ _).mpr ⟨k, rfl⟩))⟩
    · rintro ⟨hx, wa⟩
      refine ⟨hx, fun u d hud => ?_⟩
      obtain ⟨k, hk⟩ := (vK u d).mp hud; have h1 := (u8 hs (hF k) x).1.mp (wa k); rwa [hk] at h1
  · constructor
    · rintro ⟨hx, wa⟩
      exact ⟨hx, fun k => (u8 hs (hF k) x).2.1.mpr (wa _ _ ((vK _ _).mpr ⟨k, rfl⟩))⟩
    · rintro ⟨hx, wa⟩
      refine ⟨hx, fun u d hud => ?_⟩
      obtain ⟨k, hk⟩ := (vK u d).mp hud; have h1 := (u8 hs (hF k) x).2.1.mp (wa k); rwa [hk] at h1
  · constructor
    · rintro ⟨⟨hx, wa⟩, xG⟩
      exact ⟨hx, (u8 hs (hF a) x).2.2.mpr xG,
        fun k => (u8 hs (hF k) x).1.mpr (wa _ _ ((vK _ _).mpr ⟨k, rfl⟩))⟩
    · rintro ⟨hx, xG, wa⟩
      refine ⟨⟨hx, fun u d hud => ?_⟩, (u8 hs (hF a) x).2.2.mp xG⟩
      obtain ⟨k, hk⟩ := (vK u d).mp hud; have h1 := (u8 hs (hF k) x).1.mp (wa k); rwa [hk] at h1
private lemma uC {n : ℕ} {h : LorMap n} (hh : HY n h)
    {x : Euc n} (hx : x ∈ KB n) (N : Lor n) :
    minkowskiInner (h N) (1, kleinAct h x) = ((h (1, x)).1)⁻¹ * minkowskiInner N (1, x) := by
  have ht : 0 < (h (1, x)).1 := kQ hh hx; rw [kS ht.ne', kA, hh.1 N (1, x)]
private lemma uD {n : ℕ} {s : ℝ} (hs : 0 < s) {f1 f2 : Euc n × ℝ}
    (xp : ‖f1.1‖ = 1 ∧ 0 < f1.2 ∧ s * f1.2 < 1)
    (xx : ‖f2.1‖ = 1 ∧ 0 < f2.2 ∧ s * f2.2 < 1)
    (xG : mY s f1 = mY s f2) : f1 = f2 := by
  obtain ⟨_, c6, _, _⟩ := u7 hs xp; obtain ⟨_, qM, _, _⟩ := u7 hs xx
  have h1 : (√(1 - s ^ 2 * f1.2 ^ 2))⁻¹ * (s * f1.2) =
      (√(1 - s ^ 2 * f2.2 ^ 2))⁻¹ * (s * f2.2) := cga fst xG
  have h2 : (√(1 - s ^ 2 * f1.2 ^ 2))⁻¹ • f1.1 = (√(1 - s ^ 2 * f2.2 ^ 2))⁻¹ • f2.1 := cga snd xG
  have hn := cga norm h2
  rw [nsm, nsm, xp.1, xx.1, mul_one, mul_one, rna, rna, ap0 (ivp c6), ap0 (ivp qM)] at hn
  have hu : f1.1 = f2.1 := smul_right_injective (Euc n) (ivp qM).ne' (by rwa [hn] at h2)
  rw [hn] at h1; have hd : f1.2 = f2.2 := by
    have := mlc (ivp qM).ne' h1; exact mlc (neg_ne_zero.mpr hs.ne') (by linarith only [this])
  exact Prod.ext hu hd
private lemma uE {n m : ℕ} {V : Finset (Euc n)} {c : Euc n} {s : ℝ}
    {F : Fin m → Euc n × ℝ} (xH : u4 V c s F) {a b : Fin m} (hba : b ≠ a)
    {x : Euc n} (hx : x ∈ KB n)
    (xl : inner ℝ (F a).1 x = s * (F a).2) (xa : inner ℝ (F b).1 x = s * (F b).2) :
    let xo := minkowskiInner (mY s (F a)) (mY s (F b))
    let yX := hypDihedralAngle s (F a).2 (F b).2 (inner ℝ (F a).1 (F b).1)
    0 < 1 - xo ^ 2 ∧ minkowskiInner (mZ s (F a) (F b)) (mZ s (F a) (F b)) = 1 ∧
    minkowskiInner (mY s (F a)) (mZ s (F a) (F b)) = 0 ∧
    minkowskiInner (mZ s (F a) (F b)) (1, x) = 0 ∧
    mY s (F b) = xo • mY s (F a) + √(1 - xo ^ 2) • mZ s (F a) (F b) ∧ 0 < yX ∧ yX < pi ∧
    cos yX = -xo ∧ sin yX = √(1 - xo ^ 2) := by
  rcases xH with ⟨hs, gJ, hF, _, _⟩
  intro xo yX; obtain ⟨_, _, hUa, _⟩ := u7 hs (hF a); obtain ⟨_, _, hUb, _⟩ := u7 hs (hF b)
  have y5 : minkowskiInner (mY s (F a)) (1, x) = 0 := (u8 hs (hF a) x).2.2.mpr xl
  have qF : minkowskiInner (mY s (F b)) (1, x) = 0 := (u8 hs (hF b) x).2.2.mpr xa
  let v : Lor n := mY s (F b) - xo • mY s (F a); have fV : minkowskiInner v v = 1 - xo ^ 2 := by
    dsimp only [v]; simp only [kB, kC, k9, kA, hUa, hUb, k5 (mY s (F b)) (mY s (F a))]
    dsimp only [xo]; ring
  have cU : v ≠ 0 := by
    intro h0; have xG : mY s (F b) = xo • mY s (F a) := sub_eq_zero.mp h0
    have h1 := hUb; rw [xG, k9, kA, hUa] at h1; have qT : xo ^ 2 = 1 := by linarith only [h1]
    rcases sq_eq_one_iff.mp qT with yf | hcm1
    · rw [yf, one_smul] at xG
      exact hba (gJ (uD hs (hF b) (hF a) xG))
    · rw [hcm1, neg_one_smul] at xG
      have h0a : minkowskiInner (mY s (F a)) (1, 0) < 0 := (u8 hs (hF a) 0).2.1.mpr
          (by rw [izr]; exact mul_pos hs (hF a).2.1)
      have f3 : minkowskiInner (mY s (F b)) (1, 0) < 0 := (u8 hs (hF b) 0).2.1.mpr
          (by rw [izr]; exact mul_pos hs (hF b).2.1)
      rw [xG, (neg_one_smul ℝ _).symm, k9] at f3; linarith
  have nd : 0 < 1 - xo ^ 2 := by rw [← fV]; refine mR (kP hx) ?_ cU; rw [k5, kB, k9, qF, y5]; ring
  have y8 : 0 < √(1 - xo ^ 2) := sp0 nd
  have xd : √(1 - xo ^ 2) ^ 2 = 1 - xo ^ 2 := sqs nd.le
  have qdc : xo < 1 := m3 (by linarith only [nd]) zero_le_one; have qdd : -1 < xo := by
    have : (-xo) < 1 := m3 (by linarith only [nd]) zero_le_one; linarith only [this]
  have fK : yX = arccos (-xo) := uA; refine ⟨nd, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · change minkowskiInner ((√(1 - xo ^ 2))⁻¹ • v) ((√(1 - xo ^ 2))⁻¹ • v) = 1
    rw [k9, kA, fV, ← mul_assoc, ← mul_inv, ← sq, xd, ic0 nd.ne']
  · change minkowskiInner (mY s (F a)) ((√(1 - xo ^ 2))⁻¹ • v) = 0
    rw [kA]; dsimp [v, xo]; rw [kC, kA, hUa]; ring
  · change minkowskiInner ((√(1 - xo ^ 2))⁻¹ • v) (1, x) = 0
    rw [k9, kB, k9, qF, y5]; ring
  · change mY s (F b) = xo • mY s (F a) + √(1 - xo ^ 2) • ((√(1 - xo ^ 2))⁻¹ • v)
    rw [sms, mc0 y8.ne', one_smul]; dsimp [v]; abel
  · rw [fK]; exact arccos_pos.mpr (neg_lt.mp qdd)
  · rw [fK]; exact arccos_lt_pi.mpr (neg_lt_neg qdc)
  · rw [fK]; exact cos_arccos (neg_le_neg qdc.le) (neg_le.mp qdd.le)
  · rw [fK, sin_arccos]; congr 1; ring
private lemma uF {n : ℕ} {s : ℝ} (fa fb1 fb2 : Euc n × ℝ) :
    let c1 := minkowskiInner (mY s fa) (mY s fb1); let c2 := minkowskiInner (mY s fa) (mY s fb2)
    let c12 := minkowskiInner (mY s fb1) (mY s fb2)
    minkowskiInner (mY s fa) (mY s fa) = 1 → minkowskiInner (mZ s fa fb1) (mZ s fa fb2) =
      (c12 - c1 * c2) / (√(1 - c1 ^ 2) * √(1 - c2 ^ 2)) := by
  intro c1 c2 c12 hUa; change minkowskiInner ((√(1 - c1 ^ 2))⁻¹ • (mY s fb1 - c1 • mY s fa))
    ((√(1 - c2 ^ 2))⁻¹ • (mY s fb2 - c2 • mY s fa)) = _
  have yg : minkowskiInner (mY s fb1) (mY s fb2) = c12 := rfl
  have h1 : minkowskiInner (mY s fa) (mY s fb1) = c1 := rfl
  have h2 : minkowskiInner (mY s fa) (mY s fb2) = c2 := rfl
  have h1' : minkowskiInner (mY s fb1) (mY s fa) = c1 := k5 _ _
  simp only [k9, kA, kB, kC, hUa, yg, h1', h2, div_eq_mul_inv, mul_inv]; ring
private lemma uG {n m : ℕ} {V : Finset (Euc n)} {c : Euc n} {s : ℝ}
    {F : Fin m → Euc n × ℝ} (xH : u4 V c s F) {a b : Fin m}
    (hw : u6 s F a b) : u5 s F a := by
  classical
  obtain ⟨hba, x, hx, xl, xa, qR⟩ := hw
  obtain ⟨_, hRR, hUR, hRx, aA, _, _, _, qK⟩ := uE xH hba hx xl xa
  rcases xH with ⟨hs, _, hF, _, _⟩
  let R := mZ s (F a) (F b); let A : Finset (Fin m) := univ.filter (fun l => l ≠ a ∧ l ≠ b)
  have vI : ∀ l ∈ A, minkowskiInner (mY s (F l)) (1, x) < 0 := fun l hl =>
    (u8 hs (hF l) x).2.1.mpr (qR l (fmp hl).2.1 (fmp hl).2.2)
  obtain ⟨eps, s7, yQ⟩ := mV hx (mS x R) A (fun l => mY s (F l)) vI; let t : ℝ := -(eps / 2)
  have qct : |t| < eps := by rw [abs_neg, ap0 (half_pos s7)]; exact half_lt_self s7
  obtain ⟨hy, hyl⟩ := yQ t qct
  have y5 : minkowskiInner (mY s (F a)) (1, x) = 0 := (u8 hs (hF a) x).2.2.mpr xl
  have gF : minkowskiInner (mY s (F a)) (1, x + t • mS x R) = 0 := by rw [mU y5, hUR, mul_zero]
  refine ⟨x + t • mS x R, hy, (u8 hs (hF a) _).2.2.mp gF, fun l hla => ?_⟩
  by_cases gV : l = b
  · subst l
    refine (u8 hs (hF b) _).2.1.mp ?_
    rw [aA, k7, k9, k9, gF, mul_zero, zero_add, mU hRx, hRR, mul_one]
    have y8 : 0 < √(1 - minkowskiInner (mY s (F a)) (mY s (F b)) ^ 2) := by
      have : 0 < 1 - minkowskiInner (mY s (F a)) (mY s (F b)) ^ 2 := by
        by_contra fe
        have : √(1 - minkowskiInner (mY s (F a)) (mY s (F b)) ^ 2) = 0 :=
          sqrt_eq_zero_of_nonpos (not_lt.mp fe)
        rw [this, zero_smul, add_zero] at aA; have h0 := cga (fun z => minkowskiInner z R) aA
        rw [k9, hUR, mul_zero] at h0; dsimp [R, mZ] at h0; linarith [hRR]
      exact sp0 this
    exact mul_neg_of_pos_of_neg y8 (neg_neg_of_pos (half_pos s7))
  · exact (u8 hs (hF l) _).2.1.mp (hyl l (fmr ⟨miv l, hla, gV⟩))
private lemma uH {n m : ℕ} {V : Finset (Euc n)} {c : Euc n} {s : ℝ}
    {F : Fin m → Euc n × ℝ} (xH : u4 V c s F) {h : LorMap n}
    (hh : HY n h) {a a' : Fin m} (n8 : u5 s F a)
    (x6 : kleinAct h '' HF V c s (F a).1 (F a).2 = HF V c s (F a').1 (F a').2) :
    (h (mY s (F a)) = mY s (F a') ∨ h (mY s (F a)) = -mY s (F a')) ∧
    (Disjoint (kleinAct h '' TI V c s) (TI V c s) →
      h (mY s (F a)) = -mY s (F a')) := by
  classical
  obtain ⟨x, hx, xl, qR⟩ := n8; have qY' := xH; rcases xH with ⟨hs, _, hF, _, _⟩
  obtain ⟨_, _, hUa, _⟩ := u7 hs (hF a); obtain ⟨_, _, hUa', _⟩ := u7 hs (hF a')
  have y5 : minkowskiInner (mY s (F a)) (1, x) = 0 := (u8 hs (hF a) x).2.2.mpr xl
  have pI : x ∈ HF V c s (F a).1 (F a).2 := ((uB qY' x).2.2 a).mpr ⟨hx, y5, fun k => by
      by_cases x3 : k = a
      · subst k; exact le_of_eq y5
      · exact le_of_lt ((u8 hs (hF k) x).2.1.mpr (qR k x3))⟩
  let y : Euc n := kleinAct h x; have fJ : y ∈ HF V c s (F a').1 (F a').2 := x6 ▸ ⟨x, pI, rfl⟩
  obtain ⟨hy, hUa'y, _⟩ := ((uB qY' y).2.2 a').mp fJ
  have qbi : minkowskiInner (h (mY s (F a))) (1, y) = 0 := by rw [uC hh hx, y5, mul_zero]
  have ya : mY s (F a') = h (mY s (F a)) ∨ mY s (F a') = -h (mY s (F a)) := by
    refine mW hy elim0 ((hh.1 _ _).trans hUa) hUa' qbi hUa'y
      (fun p => elim0 p) (fun p => elim0 p) ?_
    intro v hvy _ hUv; let nD := kL hh; have dE : HY n nD := kO hh; let w : Lor n := nD v
    have rr : minkowskiInner (mY s (F a)) w = 0 := by
      have vl : h w = v := by change (h.comp nD) v = v; rw [kN hh]; rfl
      rw [← hh.1, vl]; exact hUv
    let A : Finset (Fin m) := univ.erase a
    obtain ⟨eps, s7, yQ⟩ := mV hx (mS x w) A (fun l => mY s (F l)) (fun l hl =>
        (u8 hs (hF l) x).2.1.mpr (qR l (mem_erase.mp hl).1))
    let t : ℝ := eps / 2; have x8 : |t| < eps := (ap0 (half_pos s7)).trans_lt (half_lt_self s7)
    obtain ⟨yE, xE⟩ := yQ t x8; have gQ : minkowskiInner (mY s (F a)) (1, x + t • mS x w) = 0 := by
      rw [mU y5, rr, mul_zero]
    have pH : x + t • mS x w ∈ HF V c s (F a).1 (F a).2 :=
      ((uB qY' _).2.2 a).mpr ⟨yE, gQ, fun k => by
        by_cases x3 : k = a
        · subst k; exact le_of_eq gQ
        · exact le_of_lt (xE k (mem_erase.mpr ⟨x3, miv k⟩))⟩
    have pG : kleinAct h (x + t • mS x w) ∈ HF V c s (F a').1 (F a').2 := x6 ▸ ⟨_, pH, rfl⟩
    have h0 := (((uB qY' _).2.2 a').mp pG).2.1; have vl : h w = v := by
      change (h.comp nD) v = v; rw [kN hh]; rfl
    have bb := mT x w t; have yC : h (1, x + t • mS x w) = (1 - t * w.1) • h (1, x) + t • v := by
      rw [bb, map_add, map_smul, map_smul, vl]
    have yM : 0 < (h (1, x + t • mS x w)).1 := kQ hh yE; have gI : 0 < (h (1, x)).1 := kQ hh hx
    rw [kS yM.ne', kA] at h0; have h0' := (mul_eq_zero.mp h0).resolve_left (inv_ne_zero yM.ne')
    rw [yC, k8, kA, kA] at h0'; have qcu : minkowskiInner (mY s (F a')) (h (1, x)) = 0 := by
      have h1 := hUa'y; dsimp [y] at h1
      rw [kS gI.ne', kA] at h1; exact (mul_eq_zero.mp h1).resolve_left (inv_ne_zero gI.ne')
    rw [qcu, mul_zero, zero_add] at h0'; have htv : t * minkowskiInner (mY s (F a')) v = 0 := h0'
    exact (mul_eq_zero.mp htv).resolve_left (half_pos s7).ne'
  have hpm' : h (mY s (F a)) = mY s (F a') ∨ h (mY s (F a)) = -mY s (F a') := by
    rcases ya with h1 | h1
    · left; exact h1.symm
    · right; rw [h1, neg_neg]
  refine ⟨hpm', fun xX => ?_⟩
  rcases hpm' with xD | hneg'
  · exfalso
    have qcv : ∀ l, l ≠ a' → minkowskiInner (mY s (F l)) (1, y) < 0 := by
      intro l hla'; have xJ := (((uB qY' y).2.2 a').mp fJ).2.2 l
      rcases lt_or_eq_of_le xJ with xE | xG
      · exact xE
      · exfalso
        obtain ⟨_, _, hUl, _⟩ := u7 hs (hF l)
        have sz : mY s (F l) = h (mY s (F a)) ∨ mY s (F l) = -h (mY s (F a)) := by
          refine mW hy elim0 ((hh.1 _ _).trans hUa) hUl qbi xG
            (fun p => elim0 p) (fun p => elim0 p) ?_
          intro v _ _ hUv; let w : Lor n := kL hh v; have vl : h w = v := by
            change (h.comp (kL hh)) v = v; rw [kN hh]; rfl
          have rr : minkowskiInner (mY s (F a)) w = 0 := by rw [← hh.1, vl]; exact hUv
          obtain ⟨eps, s7, yQ⟩ := mV hx (mS x w) (univ.erase a) (fun j => mY s (F j)) (fun j hj =>
              (u8 hs (hF j) x).2.1.mpr (qR j (mem_erase.mp hj).1))
          have gp : ∀ t : ℝ, |t| < eps → t * minkowskiInner (mY s (F l)) v ≤ 0 := by
            intro t n7; obtain ⟨yE, xE⟩ := yQ t n7
            have gQ : minkowskiInner (mY s (F a)) (1, x + t • mS x w) = 0 := by
              rw [mU y5, rr, mul_zero]
            have gf : x + t • mS x w ∈ HF V c s (F a).1 (F a).2 :=
              ((uB qY' _).2.2 a).mpr ⟨yE, gQ, fun k => by
                by_cases x3 : k = a
                · subst k; exact le_of_eq gQ
                · exact le_of_lt (xE k (mem_erase.mpr ⟨x3, miv k⟩))⟩
            have cK : kleinAct h (x + t • mS x w) ∈
                HF V c s (F a').1 (F a').2 := x6 ▸ ⟨_, gf, rfl⟩
            have hle' := (((uB qY' _).2.2 a').mp cK).2.2 l
            have yM : 0 < (h (1, x + t • mS x w)).1 := kQ hh yE
            have gI : 0 < (h (1, x)).1 := kQ hh hx; rw [kS yM.ne', kA] at hle'
            have qQ := nonpos_of_mul_nonpos_right hle' (ivp yM)
            rw [mT, map_add, map_smul, map_smul, vl, k8, kA, kA] at qQ
            have dd : minkowskiInner (mY s (F l)) (h (1, x)) = 0 := by
              have h1 := xG; dsimp [y] at h1; rw [kS gI.ne', kA] at h1
              exact (mul_eq_zero.mp h1).resolve_left (inv_ne_zero gI.ne')
            rwa [dd, mul_zero, zero_add] at qQ
          have vM : 0 < eps / 2 := half_pos s7
          have yH : |eps / 2| < eps := by rw [ap0 vM]; exact half_lt_self s7
          have gZ : |-(eps / 2)| < eps := by rw [abs_neg, ap0 vM]; exact half_lt_self s7
          have h1 := nonpos_of_mul_nonpos_right (gp (eps / 2) yH) vM
          by_contra h; linarith only [gp _ gZ, mtl (lt_of_le_of_ne h1 h) vM]
        rcases sz with vU | vU
        · rw [xD] at vU
          exact hla' (qY'.2.1 (uD hs (hF l) (hF a') vU))
        · rw [xD] at vU
          have h0a : minkowskiInner (mY s (F a')) (1, 0) < 0 := (u8 hs (hF a') 0).2.1.mpr
              (by rw [izr]; exact mul_pos hs (hF a').2.1)
          have h0l : minkowskiInner (mY s (F l)) (1, 0) < 0 := (u8 hs (hF l) 0).2.1.mpr
              (by rw [izr]; exact mul_pos hs (hF l).2.1)
          rw [vU, (neg_one_smul ℝ _).symm, k9] at h0l; linarith
    let U := mY s (F a); obtain ⟨eps1, aQ, oW⟩ := mV hx (mS x U)
      (univ.erase a) (fun l => mY s (F l)) (fun l hl =>
        (u8 hs (hF l) x).2.1.mpr (qR l (mem_erase.mp hl).1))
    let L' : Fin m → Lor n := fun l => kL hh (mY s (F l))
    have qcw : ∀ l ∈ univ.erase a', minkowskiInner (L' l) (1, x) < 0 := by
      intro l hl; have gI : 0 < (h (1, x)).1 := kQ hh hx; have h1 := qcv l (mem_erase.mp hl).1
      have hhl : h (L' l) = mY s (F l) := by change (h.comp (kL hh)) _ = _; rw [kN hh]; rfl
      rw [← hhl, uC hh hx] at h1; exact neg_of_mul_neg_right h1 (ivp gI).le
    obtain ⟨eps2, tZ, oX⟩ := mV hx (mS x U) (univ.erase a') L' qcw
    let t : ℝ := -(min eps1 eps2 / 2); have q3 : 0 < min eps1 eps2 := lt_min aQ tZ
    have sA : |t| < eps1 := by
      rw [abs_neg, ap0 (half_pos q3)]; exact (half_lt_self q3).trans_le (min_le_left _ _)
    have p9 : |t| < eps2 := by
      rw [abs_neg, ap0 (half_pos q3)]; exact (half_lt_self q3).trans_le (min_le_right _ _)
    obtain ⟨yE, hlt1⟩ := oW t sA; obtain ⟨_, hlt2⟩ := oX t p9
    have dZ : minkowskiInner U (1, x + t • mS x U) < 0 := by
      rw [mU y5, hUa, mul_one]; exact neg_neg_of_pos (half_pos q3)
    have qcx : x + t • mS x U ∈ TI V c s := (uB qY' _).2.1.mpr ⟨yE, fun k => by
        by_cases x3 : k = a
        · subst k; exact dZ
        · exact hlt1 k (mem_erase.mpr ⟨x3, miv k⟩)⟩
    have qcy : kleinAct h (x + t • mS x U) ∈ TI V c s := by
      refine (uB qY' _).2.1.mpr ⟨kR hh yE, fun k => ?_⟩
      have yM : 0 < (h (1, x + t • mS x U)).1 := kQ hh yE; by_cases hka' : k = a'
      · subst k; rw [← xD, uC hh yE]
        exact mul_neg_of_pos_of_neg (ivp yM) dZ
      · have hhk : h (L' k) = mY s (F k) := by
          change (h.comp (kL hh)) _ = _; rw [kN hh]; rfl
        rw [← hhk, uC hh yE]
        exact mul_neg_of_pos_of_neg (ivp yM) (hlt2 k (mem_erase.mpr ⟨hka', miv k⟩))
    exact Set.disjoint_left.mp xX ⟨_, qcx, rfl⟩ qcy
  · exact hneg'
private lemma uI {n m : ℕ} {V : Finset (Euc n)} {c : Euc n} {s : ℝ}
    {F : Fin m → Euc n × ℝ} (xH : u4 V c s F) {a b1 b2 : Fin m}
    (ri : b1 ≠ a) (v6 : b2 ≠ a) {x : Euc n} (hx : x ∈ KB n)
    (xl : inner ℝ (F a).1 x = s * (F a).2)
    (cb : inner ℝ (F b1).1 x = s * (F b1).2) (cY : inner ℝ (F b2).1 x = s * (F b2).2)
    (gu : mZ s (F a) (F b1) = mZ s (F a) (F b2)) : b1 = b2 := by
  by_contra xF
  obtain ⟨yf, _, _, _, hUb1, _, _, _, _⟩ := uE xH ri hx xl cb
  obtain ⟨v5, _, _, _, hUb2, _, _, _, _⟩ := uE xH v6 hx xl cY; rcases xH with ⟨hs, _, hF, _, hsimp⟩
  have c6 : 0 < √(1 - minkowskiInner (mY s (F a)) (mY s (F b1)) ^ 2) := sp0 yf
  have qM : 0 < √(1 - minkowskiInner (mY s (F a)) (mY s (F b2)) ^ 2) := sp0 v5
  have hR : mZ s (F a) (F b1) = (√(1 - minkowskiInner (mY s (F a)) (mY s (F b1)) ^ 2))⁻¹ •
        (mY s (F b1) - minkowskiInner (mY s (F a)) (mY s (F b1)) • mY s (F a)) := rfl
  rw [← gu, hR] at hUb2; obtain ⟨_, n_a, _, _⟩ := u7 hs (hF a)
  obtain ⟨_, n_1, _, _⟩ := u7 hs (hF b1); obtain ⟨_, n_2, _, _⟩ := u7 hs (hF b2)
  set ra := √(1 - s ^ 2 * (F a).2 ^ 2); set r1 := √(1 - s ^ 2 * (F b1).2 ^ 2)
  set r2 := √(1 - s ^ 2 * (F b2).2 ^ 2)
  set q := √(1 - minkowskiInner (mY s (F a)) (mY s (F b2)) ^ 2) *
    (√(1 - minkowskiInner (mY s (F a)) (mY s (F b1)) ^ 2))⁻¹
  set ca1 := minkowskiInner (mY s (F a)) (mY s (F b1))
  set ca2 := minkowskiInner (mY s (F a)) (mY s (F b2))
  have nU : mX s (F b2) = r2 • mY s (F b2) := by
    change _ = r2 • (r2⁻¹ • mX s (F b2)); rw [sms, mc0 n_2.ne', one_smul]
  have tT : mX s (F b2) = (r2 * (ca2 - q * ca1) * ra⁻¹) • mX s (F a) +
      (r2 * q * r1⁻¹) • mX s (F b1) := by
    rw [nU, hUb2]
    change r2 • (ca2 • (ra⁻¹ • mX s (F a)) + √(1 - ca2 ^ 2) • ((√(1 - ca1 ^ 2))⁻¹ •
        (r1⁻¹ • mX s (F b1) - ca1 • (ra⁻¹ • mX s (F a))))) = _
    ext1
    · simp only [smul_fst, fst_add, fst_sub]; dsimp only [q]; ring
    · simp only [smul_snd, snd_add, Prod.snd_sub, smul_add, smul_sub, sms]
      refine elc fun _ => by dsimp; ring
  exact hsimp a b1 b2 ri v6 (Ne.symm xF) ⟨x, hx, xl, cb, cY⟩ _ _ tT
private lemma uJ {n m : ℕ} {V : Finset (Euc n)} {c : Euc n} {s : ℝ}
    {F : Fin m → Euc n × ℝ} (xH : u4 V c s F) {h : LorMap n}
    (hh : HY n h) {a a' b b' : Fin m} (hba : b ≠ a) (hb'a' : b' ≠ a')
    {x : Euc n} (hx : x ∈ KB n)
    (xl : inner ℝ (F a).1 x = s * (F a).2) (xa : inner ℝ (F b).1 x = s * (F b).2)
    (hya' : inner ℝ (F a').1 (kleinAct h x) = s * (F a').2)
    (hyb' : inner ℝ (F b').1 (kleinAct h x) = s * (F b').2)
    (hR : h (mZ s (F a) (F b)) = mZ s (F a') (F b'))
    (x6 : kleinAct h '' HF V c s (F a).1 (F a).2 = HF V c s (F a').1 (F a').2) :
    kleinAct h '' (HF V c s (F a).1 (F a).2 ∩ HF V c s (F b).1 (F b).2) =
      HF V c s (F a').1 (F a').2 ∩ HF V c s (F b').1 (F b').2 := by
  obtain ⟨dH, _, _, _, aA, _, _, _, _⟩ := uE xH hba hx xl xa
  obtain ⟨hcb', _, _, _, hUb'_eq, _, _, _, _⟩ := uE xH hb'a' (kR hh hx) hya' hyb'
  have hs := xH.1; have hF := xH.2.2.1
  ext z; constructor
  · rintro ⟨q, ⟨g5, hqb⟩, rfl⟩
    have hza' : kleinAct h q ∈ HF V c s (F a').1 (F a').2 := x6 ▸ ⟨q, g5, rfl⟩
    refine ⟨hza', hza'.1, (u8 hs (hF b') _).2.2.mp ?_⟩
    have rI := (((uB xH q).2.2 a).mp g5).2.1; have bD := (((uB xH q).2.2 b).mp hqb).2.1
    rw [aA, k7, k9, k9, rI, mul_zero, zero_add] at bD
    have hqR := (mul_eq_zero.mp bD).resolve_left (sp0 dH).ne'
    have hzUa' := (((uB xH _).2.2 a').mp hza').2.1; rw [hUb'_eq, k7, k9, k9,
      hzUa', mul_zero, zero_add, ← hR, uC hh g5.1.1, hqR, mul_zero, mul_zero]
  · rintro ⟨hza', hzb'⟩
    have g5 : kleinAct (kL hh) z ∈ HF V c s (F a).1 (F a).2 := by
      have hz' := hza'; rw [← x6] at hz'; rcases hz' with ⟨q, hq, rfl⟩; rwa [kW hh hq.1.1]
    refine ⟨kleinAct (kL hh) z, ⟨g5, g5.1, (u8 hs (hF b) _).2.2.mp ?_⟩, kX hh hza'.1.1⟩
    have hzUa' := (((uB xH z).2.2 a').mp hza').2.1; have hzUb' := (((uB xH z).2.2 b').mp hzb').2.1
    rw [hUb'_eq, k7, k9, k9, hzUa', mul_zero, zero_add] at hzUb'
    have hzR' := (mul_eq_zero.mp hzUb').resolve_left (sp0 hcb').ne'
    have rI := (((uB xH _).2.2 a).mp g5).2.1
    have kg : kL hh (mZ s (F a') (F b')) = mZ s (F a) (F b) := by
      rw [← hR]; change ((kL hh).comp h) _ = _; rw [kM hh]; rfl
    rw [aA, k7, k9, k9, rI, mul_zero, zero_add, ← kg, uC (kO hh) hza'.1.1,
      hzR', mul_zero, mul_zero]
private lemma uK {n m : ℕ} {V : Finset (Euc n)} {c : Euc n} {s : ℝ}
    {F : Fin m → Euc n × ℝ} (xH : u4 V c s F) {h : LorMap n}
    (hh : HY n h) {a a' b : Fin m} (hba : b ≠ a) {x : Euc n}
    (hx : x ∈ KB n) (xl : inner ℝ (F a).1 x = s * (F a).2)
    (xa : inner ℝ (F b).1 x = s * (F b).2)
    (qR : ∀ l, l ≠ a → l ≠ b → inner ℝ (F l).1 x < s * (F l).2)
    (x6 : kleinAct h '' HF V c s (F a).1 (F a).2 = HF V c s (F a').1 (F a').2) :
    ∃ b' : Fin m, b' ≠ a' ∧ inner ℝ (F a').1 (kleinAct h x) = s * (F a').2 ∧
      inner ℝ (F b').1 (kleinAct h x) = s * (F b').2 ∧
      (∀ l, l ≠ a' → l ≠ b' → inner ℝ (F l).1 (kleinAct h x) < s * (F l).2) ∧
      h (mZ s (F a) (F b)) = mZ s (F a') (F b') ∧
      kleinAct h '' (HF V c s (F a).1 (F a).2 ∩ HF V c s (F b).1 (F b).2) =
        HF V c s (F a').1 (F a').2 ∩ HF V c s (F b').1 (F b').2 := by
  classical
  have n8 : u5 s F a := uG xH ⟨hba, x, hx, xl, xa, qR⟩; have dc := (uH xH hh n8 x6).1
  obtain ⟨_, hRR, hUR, hRx, aA, _, _, _, _⟩ := uE xH hba hx xl xa; have qY' := xH
  rcases xH with ⟨hs, _, hF, _, _⟩
  obtain ⟨_, _, hUa, _⟩ := u7 hs (hF a); obtain ⟨_, _, hUa', _⟩ := u7 hs (hF a')
  have y5 : minkowskiInner (mY s (F a)) (1, x) = 0 := (u8 hs (hF a) x).2.2.mpr xl
  have qF : minkowskiInner (mY s (F b)) (1, x) = 0 := (u8 hs (hF b) x).2.2.mpr xa
  have pI : x ∈ HF V c s (F a).1 (F a).2 := ((uB qY' x).2.2 a).mpr ⟨hx, y5, fun k => by
      by_cases x3 : k = a
      · subst k; exact le_of_eq y5
      · by_cases vz : k = b
        · subst k; exact le_of_eq qF
        · exact le_of_lt ((u8 hs (hF k) x).2.1.mpr (qR k x3 vz))⟩
  let y : Euc n := kleinAct h x; have fJ : y ∈ HF V c s (F a').1 (F a').2 := x6 ▸ ⟨x, pI, rfl⟩
  obtain ⟨hy, hUa'y, oE⟩ := ((uB qY' y).2.2 a').mp fJ
  have hya' : inner ℝ (F a').1 y = s * (F a').2 := (u8 hs (hF a') y).2.2.mp hUa'y
  let R : Lor n := mZ s (F a) (F b); let hR : Lor n := h R
  have qbj : minkowskiInner hR hR = 1 := (hh.1 R R).trans hRR
  have jR : minkowskiInner hR (1, y) = 0 := by rw [uC hh hx, hRx, mul_zero]
  have qbk' : minkowskiInner (mY s (F a')) hR = 0 := by
    rcases dc with hp | hn
    · rw [← hp]; exact (hh.1 _ _).trans hUR
    · have : mY s (F a') = (-1 : ℝ) • h (mY s (F a)) := by rw [neg_one_smul, hn, neg_neg]
      rw [this, k9, (hh.1 _ _).trans hUR, mul_zero]
  have qcz : ∀ z ∈ HF V c s (F a').1 (F a').2, kleinAct (kL hh) z ∈ HF V c s (F a).1 (F a).2 := by
    intro z hz; rw [← x6] at hz; rcases hz with ⟨x1, x7, rfl⟩
    rwa [kW hh x7.1.1]
  have hex_b' : ∃ b' : Fin m, b' ≠ a' ∧ inner ℝ (F b').1 y = s * (F b').2 := by
    by_contra iY
    have qcA : ∀ l ∈ univ.erase a', minkowskiInner (mY s (F l)) (1, y) < 0 := fun l hl => by
      have hla' := (mem_erase.mp hl).1; rcases lt_or_eq_of_le (oE l) with xE | xG
      · exact xE
      · exact absurd ⟨l, hla', (u8 hs (hF l) y).2.2.mp xG⟩ iY
    obtain ⟨eps, s7, yQ⟩ := mV hy (mS y hR) (univ.erase a') (fun l => mY s (F l)) qcA
    let t : ℝ := eps / 2; have n7 : |t| < eps := (ap0 (half_pos s7)).trans_lt (half_lt_self s7)
    obtain ⟨hyt, xE⟩ := yQ t n7
    have hyta' : minkowskiInner (mY s (F a')) (1, y + t • mS y hR) = 0 := by
      rw [mU hUa'y, qbk', mul_zero]
    have pG : y + t • mS y hR ∈ HF V c s (F a').1 (F a').2 :=
      ((uB qY' _).2.2 a').mpr ⟨hyt, hyta', fun k => by
        by_cases x3 : k = a'
        · subst k; exact le_of_eq hyta'
        · exact le_of_lt (xE k (mem_erase.mpr ⟨x3, miv k⟩))⟩
    have pH := qcz _ pG; obtain ⟨yE, gQ, hxtle⟩ := ((uB qY' _).2.2 a).mp pH
    have qbl := hxtle b; rw [aA, k7, k9, k9, gQ, mul_zero, zero_add] at qbl
    have y8 : 0 < √(1 - minkowskiInner (mY s (F a)) (mY s (F b)) ^ 2) :=
      sp0 (uE qY' hba hx xl xa).1
    have tX : minkowskiInner R (1, kleinAct (kL hh) (y + t • mS y hR)) ≤ 0 :=
      nonpos_of_mul_nonpos_right qbl y8
    have kg : kL hh hR = R := by change ((kL hh).comp h) R = R; rw [kM hh]; rfl
    rw [← kg, uC (kO hh) hyt, mU jR, qbj, mul_one] at tX
    have yM : 0 < (kL hh (1, y + t • mS y hR)).1 := kQ (kO hh) hyt
    have h0 : 0 < t := half_pos s7; linarith [mul_pos (ivp yM) h0]
  have qbm : ∀ l : Fin m, l ≠ a' → inner ℝ (F l).1 y = s * (F l).2 → mZ s (F a') (F l) = hR := by
    intro l hla' hyl
    obtain ⟨hcl, iF, hUa'Rl, oJ, o7, _, _, _, _⟩ := uE qY' hla' hy hya' hyl
    have ya : mZ s (F a') (F l) = hR ∨ mZ s (F a') (F l) = -hR := by
      refine mW hy (fun _ : Fin 1 => mY s (F a')) qbj iF
        jR oJ (fun _ => hUa'Rl) (fun _ => qbk') ?_
      intro v _ hBv hRv; let w : Lor n := kL hh v; have vl : h w = v := by
        change (h.comp (kL hh)) v = v; rw [kN hh]; rfl
      have rr : minkowskiInner (mY s (F a)) w = 0 := by
        rw [← hh.1, vl]; rcases dc with hp | hn
        · rw [hp]; exact hBv 0
        · rw [hn, (neg_one_smul ℝ _).symm, k9, hBv 0, mul_zero]
      have hRw : minkowskiInner R w = 0 := by rw [← hh.1, vl]; exact hRv
      have tC : minkowskiInner (mY s (F b)) w = 0 := by rw [aA, k7, k9, k9, rr, hRw]; ring
      let A : Finset (Fin m) := univ.filter (fun j => j ≠ a ∧ j ≠ b)
      obtain ⟨eps, s7, yQ⟩ := mV hx (mS x w) A (fun j => mY s (F j)) (fun j hj =>
          (u8 hs (hF j) x).2.1.mpr (qR j (fmp hj).2.1 (fmp hj).2.2))
      have gp : ∀ t : ℝ, |t| < eps → t * minkowskiInner (mZ s (F a') (F l)) v ≤ 0 := by
        intro t n7; obtain ⟨yE, xE⟩ := yQ t n7
        have gQ : minkowskiInner (mY s (F a)) (1, x + t • mS x w) = 0 := by rw [mU y5, rr, mul_zero]
        have jX : minkowskiInner (mY s (F b)) (1, x + t • mS x w) = 0 := by
          rw [mU qF, tC, mul_zero]
        have gf : x + t • mS x w ∈ HF V c s (F a).1 (F a).2 :=
          ((uB qY' _).2.2 a).mpr ⟨yE, gQ, fun k => by
            by_cases x3 : k = a
            · subst k; exact le_of_eq gQ
            · by_cases vz : k = b
              · subst k; exact le_of_eq jX
              · exact le_of_lt (xE k (fmr ⟨miv k, x3, vz⟩))⟩
        have cK : kleinAct h (x + t • mS x w) ∈ HF V c s (F a').1 (F a').2 := x6 ▸ ⟨_, gf, rfl⟩
        obtain ⟨_, hyfa', hyfl⟩ := ((uB qY' _).2.2 a').mp cK; have hle' := hyfl l
        rw [o7, k7, k9, k9, hyfa', mul_zero, zero_add] at hle'
        have qY := nonpos_of_mul_nonpos_right hle' (sp0 hcl)
        have yM : 0 < (h (1, x + t • mS x w)).1 := kQ hh yE
        have gI : 0 < (h (1, x)).1 := kQ hh hx; rw [kS yM.ne', kA] at qY
        have dm := nonpos_of_mul_nonpos_right qY (ivp yM)
        rw [mT, map_add, map_smul, map_smul, vl, k8, kA, kA] at dm
        have dl : minkowskiInner (mZ s (F a') (F l)) (h (1, x)) = 0 := by
          have h1 := oJ; dsimp [y] at h1
          rw [kS gI.ne', kA] at h1; exact (mul_eq_zero.mp h1).resolve_left (inv_ne_zero gI.ne')
        rwa [dl, mul_zero, zero_add] at dm
      have vM : 0 < eps / 2 := half_pos s7
      have yH : |eps / 2| < eps := by rw [ap0 vM]; exact half_lt_self s7
      have gZ : |-(eps / 2)| < eps := by rw [abs_neg, ap0 vM]; exact half_lt_self s7
      have h1 := nonpos_of_mul_nonpos_right (gp (eps / 2) yH) vM
      have h2' : 0 ≤ (eps / 2) * minkowskiInner (mZ s (F a') (F l)) v := by
        linarith only [gp (-(eps / 2)) gZ]
      linarith only [h1, nonneg_of_mul_nonneg_right h2' vM]
    rcases ya with xD | hneg'
    · exact xD
    · exfalso
      let A : Finset (Fin m) := univ.filter (fun j => j ≠ a ∧ j ≠ b)
      obtain ⟨eps, s7, yQ⟩ := mV hx (mS x R) A (fun j => mY s (F j)) (fun j hj =>
          (u8 hs (hF j) x).2.1.mpr (qR j (fmp hj).2.1 (fmp hj).2.2))
      let t : ℝ := -(eps / 2)
      have n7 : |t| < eps := by rw [abs_neg, ap0 (half_pos s7)]; exact half_lt_self s7
      obtain ⟨yE, xE⟩ := yQ t n7
      have gQ : minkowskiInner (mY s (F a)) (1, x + t • mS x R) = 0 := by rw [mU y5, hUR, mul_zero]
      have jX : minkowskiInner (mY s (F b)) (1, x + t • mS x R) < 0 := by
        rw [aA, k7, k9, k9, gQ, mul_zero, zero_add, mU hRx, hRR, mul_one]
        exact mul_neg_of_pos_of_neg (sp0 (uE qY' hba hx xl xa).1) (neg_neg_of_pos (half_pos s7))
      have gf : x + t • mS x R ∈ HF V c s (F a).1 (F a).2 :=
        ((uB qY' _).2.2 a).mpr ⟨yE, gQ, fun k => by
          by_cases x3 : k = a
          · subst k; exact le_of_eq gQ
          · by_cases vz : k = b
            · subst k; exact le_of_lt jX
            · exact le_of_lt (xE k (fmr ⟨miv k, x3, vz⟩))⟩
      have cK : kleinAct h (x + t • mS x R) ∈ HF V c s (F a').1 (F a').2 := x6 ▸ ⟨_, gf, rfl⟩
      obtain ⟨_, hyfa', hyfl⟩ := ((uB qY' _).2.2 a').mp cK; have hle' := hyfl l
      rw [o7, k7, k9, k9, hyfa', mul_zero, zero_add] at hle'
      have qY := nonpos_of_mul_nonpos_right hle' (sp0 hcl)
      have bP : -hR = (-1 : ℝ) • h R := (neg_one_smul ℝ (h R)).symm
      rw [hneg', bP, k9, uC hh yE, mU hRx, hRR, mul_one] at qY
      have yM : 0 < (h (1, x + t • mS x R)).1 := kQ hh yE
      have hpos' : 0 < (-1 : ℝ) * (((h (1, x + t • mS x R)).1)⁻¹ * t) := by
        have : (-1 : ℝ) * (((h (1, x + t • mS x R)).1)⁻¹ * t) =
            ((h (1, x + t • mS x R)).1)⁻¹ * (eps / 2) := by dsimp [t]; ring
        rw [this]; exact mul_pos (ivp yM) (half_pos s7)
      linarith
  obtain ⟨b', hb'a', hyb'⟩ := hex_b'; have hRb' : mZ s (F a') (F b') = hR := qbm b' hb'a' hyb'
  have qcB : ∀ l, l ≠ a' → l ≠ b' → inner ℝ (F l).1 y < s * (F l).2 := by
    intro l hla' hlb'; rcases lt_or_eq_of_le ((u8 hs (hF l) y).1.mp (oE l)) with xE | xG
    · exact xE
    · exact absurd (uI qY' hla' hb'a' hy hya' xG hyb' ((qbm l hla' xG).trans hRb'.symm)) hlb'
  exact ⟨b', hb'a', hya', hyb', qcB, hRb'.symm, uJ qY' hh hba hb'a' hx xl xa hya' hyb' hRb'.symm x6⟩
private lemma uL {n m : ℕ} {V : Finset (Euc n)} {c : Euc n} {s : ℝ}
    {F : Fin m → Euc n × ℝ} (xH : u4 V c s F) {h : LorMap n}
    (hh : HY n h) {a a' : Fin m}
    (x6 : kleinAct h '' HF V c s (F a).1 (F a).2 = HF V c s (F a').1 (F a').2) :
    ∃ e : {b : Fin m // u6 s F a b} ≃ {b' : Fin m // u6 s F a' b'},
      ∀ b, h (mZ s (F a) (F b.1)) = mZ s (F a') (F (e b).1) ∧
        kleinAct h '' (HF V c s (F a).1 (F a).2 ∩ HF V c s (F b.1).1 (F b.1).2) =
          HF V c s (F a').1 (F a').2 ∩ HF V c s (F (e b).1).1 (F (e b).1).2 := by
  have qcC : kleinAct (kL hh) '' HF V c s (F a').1 (F a').2 = HF V c s (F a).1 (F a).2 := by
    rw [← x6]; ext x; constructor
    · rintro ⟨_, ⟨q, hq, rfl⟩, rfl⟩; rwa [kW hh hq.1.1]
    · intro hx; exact ⟨kleinAct h x, ⟨x, hx, rfl⟩, kW hh hx.1.1⟩
  have rX : ∀ b : {b : Fin m // u6 s F a b}, ∃ b' : {b' : Fin m // u6 s F a' b'},
        h (mZ s (F a) (F b.1)) = mZ s (F a') (F b'.1) ∧
        kleinAct h '' (HF V c s (F a).1 (F a).2 ∩ HF V c s (F b.1).1 (F b.1).2) =
          HF V c s (F a').1 (F a').2 ∩ HF V c s (F b'.1).1 (F b'.1).2 := by
    rintro ⟨b, hba, x, hx, xl, xa, qR⟩
    obtain ⟨b', hb'a', hya', hyb', hyr, hR, hI⟩ := uK xH hh hba hx xl xa qR x6
    exact ⟨⟨b', hb'a', kleinAct h x, kR hh hx, hya', hyb', hyr⟩, hR, hI⟩
  have dP : ∀ b' : {b' : Fin m // u6 s F a' b'}, ∃ b : {b : Fin m // u6 s F a b},
        kL hh (mZ s (F a') (F b'.1)) = mZ s (F a) (F b.1) := by
    rintro ⟨b', hb'a', y, hy, hya', hyb', hyr⟩
    obtain ⟨b, hba, xl, xa, hxr, hR, _⟩ := uK xH (kO hh) hb'a' hy hya' hyb' hyr qcC
    exact ⟨⟨b, hba, kleinAct (kL hh) y, kR (kO hh) hy, xl, xa, hxr⟩, hR⟩
  classical
  have qL : ∀ (u v : Fin m) (g : LorMap n), (∀ w : {w : Fin m // u6 s F u w},
        ∃ w' : {w' : Fin m // u6 s F v w'}, g (mZ s (F u) (F w.1)) = mZ s (F v) (F w'.1)) →
      ∀ w : {w : Fin m // u6 s F u w},
        {w' : Fin m // u6 s F v w' ∧ g (mZ s (F u) (F w.1)) = mZ s (F v) (F w')} := by
    intro u v g nV w; let S := univ.filter (fun w' : Fin m =>
      u6 s F v w' ∧ g (mZ s (F u) (F w.1)) = mZ s (F v) (F w'))
    have xF : S.Nonempty := by obtain ⟨w', hgw⟩ := nV w; exact ⟨w'.1, fmr ⟨miv _, w'.2, hgw⟩⟩
    exact ⟨S.min' xF, (fmp (Finset.min'_mem S xF)).2⟩
  let gr : {b // u6 s F a b} → {b' // u6 s F a' b'} := fun b =>
    let r := qL a a' h (fun w => let ⟨w', hw', _⟩ := rX w; ⟨w', hw'⟩) b
    ⟨r.1, r.2.1⟩
  have fI : ∀ b, h (mZ s (F a) (F b.1)) = mZ s (F a') (F (gr b).1) := fun b =>
    (qL a a' h (fun w => let ⟨w', hw', _⟩ := rX w; ⟨w', hw'⟩) b).2.2
  let gE : {b' // u6 s F a' b'} → {b // u6 s F a b} := fun b' =>
    let r := qL a' a (kL hh) dP b'
    ⟨r.1, r.2.1⟩
  have qbn : ∀ b', kL hh (mZ s (F a') (F b'.1)) = mZ s (F a) (F (gE b').1) := fun b' =>
    (qL a' a (kL hh) dP b').2.2
  have nq : ∀ (u : Fin m) (w1 w2 : Fin m), u6 s F u w1 → u6 s F u w2 →
      mZ s (F u) (F w1) = mZ s (F u) (F w2) → w1 = w2 := by
    intro u w1 w2 ⟨hw1u, x1, x7, hx1u, hx1w, _⟩ ⟨hw2u, x2, gy, hx2u, hx2w, _⟩ xG
    obtain ⟨_, _, _, _, hUw1, _, _, _, _⟩ := uE xH hw1u x7 hx1u hx1w
    obtain ⟨_, _, _, _, hUw2, _, _, _, _⟩ := uE xH hw2u gy hx2u hx2w
    have cQ : inner ℝ (F w2).1 x1 = s * (F w2).2 := by
      refine (u8 xH.1 (xH.2.2.1 w2) x1).2.2.mp ?_
      rw [hUw2, ← xG, k7, k9, k9, (u8 xH.1 (xH.2.2.1 u) x1).2.2.mpr hx1u,
        (uE xH hw1u x7 hx1u hx1w).2.2.2.1]; ring
    exact uI xH hw1u hw2u x7 hx1u hx1w cQ xG
  refine ⟨{
    toFun := gr
    invFun := gE
    left_inv := fun b => Subtype.ext (nq a (gE (gr b)).1 b.1 (gE (gr b)).2 b.2 (by
      rw [← qbn (gr b), ← fI b]; change ((kL hh).comp h) _ = _; rw [kM hh]; rfl))
    right_inv := fun b' => Subtype.ext (nq a' (gr (gE b')).1 b'.1 (gr (gE b')).2 b'.2 (by
      rw [← fI (gE b'), ← qbn b']; change (h.comp (kL hh)) _ = _; rw [kN hh]; rfl))
  }, fun b => ⟨fI b, ?_⟩⟩
  obtain ⟨b1, hb1R, hb1I⟩ := rX b
  have xG : (gr b).1 = b1.1 := nq a' (gr b).1 b1.1 (gr b).2 b1.2 ((fI b).symm.trans hb1R)
  change _ = _ ∩ HF V c s (F (gr b).1).1 (F (gr b).1).2; rwa [xG]
private lemma uM {n m : ℕ} {V : Finset (Euc n)} {c : Euc n} {s : ℝ}
    {F : Fin m → Euc n × ℝ} (xH : u4 V c s F) {gi : LorMap n}
    (gW : HY n gi) {a b : Fin m} (hba : b ≠ a)
    {p x0 : Euc n} (hp : p ∈ KB n) (fm : kleinAct gi p = x0)
    (hpa : inner ℝ (F a).1 p = s * (F a).2) (hpb : inner ℝ (F b).1 p = s * (F b).2)
    (qR : ∀ l, l ≠ a → l ≠ b → inner ℝ (F l).1 p < s * (F l).2)
    {v : Lor n} (hva : minkowskiInner (gi (mY s (F a))) v < 0)
    (hvb : minkowskiInner (gi (mY s (F b))) v < 0) :
    ∃ eps : ℝ, 0 < eps ∧ ∀ t : ℝ, 0 < t → t < eps →
      x0 + t • mS x0 v ∈ kleinAct gi '' TI V c s := by
  classical
  have xt : x0 ∈ KB n := fm ▸ kR gW hp; have gI : 0 < (gi (1, p)).1 := kQ gW hp
  let A : Finset (Fin m) := univ.filter (fun l => l ≠ a ∧ l ≠ b)
  have vI : ∀ l ∈ A, minkowskiInner (gi (mY s (F l))) (1, x0) < 0 := by
    intro l hl; rw [← fm, uC gW hp]
    exact mul_neg_of_pos_of_neg (ivp gI) ((u8 xH.1 (xH.2.2.1 l) p).2.1.mpr
        (qR l (fmp hl).2.1 (fmp hl).2.2))
  obtain ⟨eps, s7, yQ⟩ := mV xt (mS x0 v) A (fun l => gi (mY s (F l))) vI
  have dg : minkowskiInner (gi (mY s (F a))) (1, x0) = 0 := by
    rw [← fm, uC gW hp, (u8 xH.1 (xH.2.2.1 a) p).2.2.mpr hpa, mul_zero]
  have f8 : minkowskiInner (gi (mY s (F b))) (1, x0) = 0 := by
    rw [← fm, uC gW hp, (u8 xH.1 (xH.2.2.1 b) p).2.2.mpr hpb, mul_zero]
  refine ⟨eps, s7, fun t nO hte => ?_⟩
  obtain ⟨hyt, xE⟩ := yQ t (by rwa [ap0 nO]); let q := kleinAct (kL gW) (x0 + t • mS x0 v)
  refine ⟨q, (uB xH q).2.1.mpr ⟨kR (kO gW) hyt, fun k => ?_⟩, kX gW hyt⟩
  have qcD : kL gW (gi (mY s (F k))) = mY s (F k) := by
    change ((kL gW).comp gi) _ = _; rw [kM gW]; rfl
  have yM : 0 < (kL gW (1, x0 + t • mS x0 v)).1 := kQ (kO gW) hyt
  rw [← qcD, uC (kO gW) hyt]; refine mul_neg_of_pos_of_neg (ivp yM) ?_; by_cases x3 : k = a
  · subst k; rw [mU dg]; exact mul_neg_of_pos_of_neg nO hva
  · by_cases vz : k = b
    · subst k; rw [mU f8]; exact mul_neg_of_pos_of_neg nO hvb
    · have _ := hba
      exact xE k (fmr ⟨miv k, x3, vz⟩)
private noncomputable def uN {n m : ℕ} (s : ℝ) (F : Fin m → Euc n × ℝ) (a b : Fin m) : ℝ :=
  hypDihedralAngle s (F a).2 (F b).2 (inner ℝ (F a).1 (F b).1)
private noncomputable def uO {n : ℕ} (e1 e2 : Lor n) (phi : ℝ) : Lor n :=
  cos phi • e1 + sin phi • e2
private lemma uP {n : ℕ} {e1 e2 : Lor n}
    (h1 : minkowskiInner e1 e1 = 1) (h2 : minkowskiInner e2 e2 = 1)
    (yg : minkowskiInner e1 e2 = 0) (xT xP : ℝ) :
    minkowskiInner (uO e1 e2 xT) (uO e1 e2 xP) = cos (xT - xP) := by
  dsimp [uO]; simp only [k7, k8, k9, kA, h1, h2, yg, k5 e2 e1, cos_sub]; ring
private structure RS {n m : ℕ} (ι : Type*) (s : ℝ) (F : Fin m → Euc n × ℝ)
    (g : ι → LorMap n) (x0 : Euc n) (e1 e2 : Lor n) where
  idx : ι
  fa : Fin m
  fb : Fin m
  pt : Euc n
  ang : ℝ
  hba : fb ≠ fa
  hpt : pt ∈ KB n
  vS : kleinAct (g idx) pt = x0
  hpa : inner ℝ (F fa).1 pt = s * (F fa).2
  hpb : inner ℝ (F fb).1 pt = s * (F fb).2
  qR : ∀ l, l ≠ fa → l ≠ fb → inner ℝ (F l).1 pt < s * (F l).2
  hR : g idx (mZ s (F fa) (F fb)) = -uO e1 e2 ang
  hU : g idx (mY s (F fa)) = -uO e1 e2 (ang + pi / 2)
private lemma uQ {n m : ℕ} {V : Finset (Euc n)} {c : Euc n} {s : ℝ}
    {F : Fin m → Euc n × ℝ} (xH : u4 V c s F)
    {ι : Type*} {g : ι → LorMap n} (hg : ∀ i, HY n (g i))
    (xX : Pairwise fun i j => Disjoint (kleinAct (g i) '' TI V c s)
        (kleinAct (g j) '' TI V c s))
    (kf : ∀ (i : ι) (k : Fin m), ∃ (j : ι) (k' : Fin m), j ≠ i ∧
        kleinAct (g i) '' HF V c s (F k).1 (F k).2 = kleinAct (g j) '' HF V c s (F k').1 (F k').2)
    (i0 i1 : ι) (a0 b0 a1 : Fin m) (vg : u6 s F a0 b0) (rV : i1 ≠ i0)
    (qcE : kleinAct (g i0) '' HF V c s (F a0).1 (F a0).2 =
      kleinAct (g i1) '' HF V c s (F a1).1 (F a1).2) :
    ∃ (K : ℕ) (hK : 2 ≤ K) (fa fb : Fin (K + 1) → Fin m) (yu : Fin K → LorMap n),
      fa 0 = a0 ∧ fb 0 = b0 ∧ fa ⟨1, by omega⟩ = a1 ∧ (∀ r, u6 s F (fa r) (fb r)) ∧
      (∀ r : Fin K, HY n (yu r) ∧ (let u := if r.1 = 0 then fa r.castSucc else fb r.castSucc
         let w := if r.1 = 0 then fb r.castSucc else fa r.castSucc
         kleinAct (yu r) '' HF V c s (F u).1 (F u).2 =
           HF V c s (F (fa r.succ)).1 (F (fa r.succ)).2 ∧
         (yu r (mY s (F u)) = -mY s (F (fa r.succ))) ∧
         yu r (mZ s (F u) (F w)) = mZ s (F (fa r.succ)) (F (fb r.succ)) ∧
         kleinAct (yu r) '' (HF V c s (F u).1 (F u).2 ∩ HF V c s (F w).1 (F w).2) =
           HF V c s (F (fa r.succ)).1 (F (fa r.succ)).2 ∩
             HF V c s (F (fb r.succ)).1 (F (fb r.succ)).2)) ∧
      yu ⟨0, by omega⟩ = (kL (hg i1)).comp (g i0) ∧ (∃ oP : LorMap n, HY n oP ∧
        kleinAct oP '' HF V c s (F (fb (last K))).1 (F (fb (last K))).2 =
          HF V c s (F b0).1 (F b0).2) ∧
      ∑ r : Fin (K + 1), uN s F (fa r) (fb r) = 2 * pi := by
  classical
  obtain ⟨a8, p0, xK, aW, aR, sQ⟩ := vg
  let x0 : Euc n := kleinAct (g i0) p0; let e1 : Lor n := -g i0 (mZ s (F a0) (F b0))
  let e2 : Lor n := g i0 (mY s (F a0))
  obtain ⟨_, hR0sq, hUR0, _, aG, sN, sL, eV, eY⟩ := uE xH a8 xK aW aR
  obtain ⟨_, _, oZ, _⟩ := u7 xH.1 (xH.2.2.1 a0)
  have nt : ∀ u v : Lor n, minkowskiInner (-u) v = -minkowskiInner u v := fun u v => by
    rw [(neg_one_smul ℝ u).symm, k9]; ring
  have yN : minkowskiInner e1 e1 = 1 := by dsimp [e1]; rw [nt, k5, nt, neg_neg, (hg i0).1, hR0sq]
  have vA : minkowskiInner e2 e2 = 1 := ((hg i0).1 _ _).trans oZ
  have gP : minkowskiInner e1 e2 = 0 := by dsimp [e1, e2]; rw [nt, (hg i0).1, k5, hUR0, neg_zero]
  have cC : ∀ (i j : ι) (u v : Fin m), j ≠ i → kleinAct (g i) '' HF V c s (F u).1 (F u).2 =
        kleinAct (g j) '' HF V c s (F v).1 (F v).2 →
      let h := (kL (hg j)).comp (g i)
      HY n h ∧ kleinAct h '' HF V c s (F u).1 (F u).2 = HF V c s (F v).1 (F v).2 ∧
      Disjoint (kleinAct h '' TI V c s) (TI V c s) := by
    intro i j u v rU xG h; refine ⟨kJ (kO (hg j)) (hg i), ?_, ?_⟩
    · ext q; constructor
      · rintro ⟨z, hz, rfl⟩
        have h1 : kleinAct (g i) z ∈ kleinAct (g j) '' HF V c s (F v).1 (F v).2 := xG ▸ ⟨z, hz, rfl⟩
        rcases h1 with ⟨w, hw, cR⟩
        rw [kV (hg i) hz.1.1, ← cR, kW (hg j) hw.1.1]; exact hw
      · intro hq
        have h1 : kleinAct (g j) q ∈ kleinAct (g i) '' HF V c s (F u).1 (F u).2 :=
          xG.symm ▸ ⟨q, hq, rfl⟩
        rcases h1 with ⟨z, hz, hzq⟩
        refine ⟨z, hz, ?_⟩
        rw [kV (hg i) hz.1.1, hzq, kW (hg j) hq.1.1]
    · rw [Set.disjoint_left]
      rintro _ ⟨z, hz, rfl⟩ hq; have h1 : kleinAct (g i) z = kleinAct (g j) (kleinAct h z) := by
        rw [kV (hg i) hz.1, kX (hg j) (kR (hg i) hz.1)]
      exact Set.disjoint_left.mp (xX rU.symm) ⟨z, hz, rfl⟩ ⟨kleinAct h z, hq, h1.symm⟩
  have yI : ∀ st : RS ι s F g x0 e1 e2, let th := uN s F st.fa st.fb
      g st.idx (mY s (F st.fb)) = uO e1 e2 (st.ang + th + pi / 2) ∧
      g st.idx (mZ s (F st.fb) (F st.fa)) = -uO e1 e2 (st.ang + th) := by
    intro st th; obtain ⟨_, _, _, _, hUb, hthp, hthl, ru, qK⟩ := uE xH st.hba st.hpt st.hpa st.hpb
    set xo := minkowskiInner (mY s (F st.fa)) (mY s (F st.fb))
    have jV : xo = -cos th := by dsimp only [th, uN]; linarith only [ru]
    have np : √(1 - xo ^ 2) = sin th := qK.symm; have qbo : 0 < sin th := spp hthp hthl
    have h1 : g st.idx (mY s (F st.fb)) = uO e1 e2 (st.ang + th + pi / 2) := by
      rw [hUb, map_add, map_smul, map_smul, st.hU, st.hR, np, jV]; dsimp [uO]
      rw [cos_add (st.ang + th), sin_add (st.ang + th), cos_add st.ang,
        sin_add st.ang, cos_add st.ang, sin_add st.ang, cos_pi_div_two, sin_pi_div_two]
      refine llc (by dsimp; ring) fun _ => by dsimp; ring
    refine ⟨h1, ?_⟩
    have ex : minkowskiInner (mY s (F st.fb)) (mY s (F st.fa)) = xo := k5 _ _
    have tN : mZ s (F st.fb) (F st.fa) =
        (sin th)⁻¹ • (mY s (F st.fa) - (-cos th) • mY s (F st.fb)) := by
      change (√(1 - minkowskiInner (mY s (F st.fb)) (mY s (F st.fa)) ^ 2))⁻¹ • _ = _
      rw [ex, np, jV]
    have qcF : (sin th)⁻¹ * (sin st.ang - cos th * sin (st.ang + th)) = -cos (st.ang + th) := by
      refine (inv_mul_eq_iff_eq_mul₀ qbo.ne').mpr ?_
      rw [sin_add, cos_add]; linear_combination -(sin st.ang) * (ssq th)
    have qcG : (sin th)⁻¹ * (-cos st.ang + cos th * cos (st.ang + th)) = -sin (st.ang + th) := by
      refine (inv_mul_eq_iff_eq_mul₀ qbo.ne').mpr ?_
      rw [sin_add, cos_add]; linear_combination (cos st.ang) * (ssq th)
    have yW : -uO e1 e2 (st.ang + pi / 2) = sin st.ang • e1 + (-cos st.ang) • e2 := by
      dsimp [uO]; rw [cos_add, sin_add, cos_pi_div_two, sin_pi_div_two]
      refine llc (by dsimp; ring) fun _ => by dsimp; ring
    have yG : uO e1 e2 (st.ang + th + pi / 2) =
        (-sin (st.ang + th)) • e1 + cos (st.ang + th) • e2 := by
      dsimp [uO]; rw [cos_add_pi_div_two, sin_add_pi_div_two]
    rw [tN, map_smul, map_sub, map_smul, st.hU, h1, yW, yG]
    have cA : (sin th)⁻¹ • (sin st.ang • e1 + (-cos st.ang) • e2 -
        (-cos th) • ((-sin (st.ang + th)) • e1 + cos (st.ang + th) • e2)) =
        ((sin th)⁻¹ * (sin st.ang - cos th * sin (st.ang + th))) • e1 +
        ((sin th)⁻¹ * (-cos st.ang + cos th * cos (st.ang + th))) • e2 := by
                refine llc (by dsimp; ring) fun _ => by dsimp; ring
    rw [cA, qcF, qcG]; dsimp only [uO]; refine llc (by dsimp; ring) fun _ => by dsimp; ring
  obtain ⟨hh0, o5, iG⟩ := cC i0 i1 a0 a1 rV qcE
  let h0 : LorMap n := (kL (hg i1)).comp (g i0)
  have hU0 : h0 (mY s (F a0)) = -mY s (F a1) := (uH xH hh0 (uG xH
      ⟨a8, p0, xK, aW, aR, sQ⟩) o5).2 iG
  obtain ⟨b1, hb1a1, hp1a, hp1b, oN, hR01, hI01⟩ := uK xH hh0 a8 xK aW aR sQ o5
  have fH : ∀ (i j : ι) (z : Lor n), g j (((kL (hg j)).comp (g i)) z) = g i z := fun i j z => by
    change ((g j).comp (kL (hg j))) (g i z) = g i z; rw [kN (hg j)]; rfl
  let f4 : RS ι s F g x0 e1 e2 := {
    idx := i1, fa := a1, fb := b1, pt := kleinAct h0 p0, ang := 0
    hba := hb1a1
    hpt := kR hh0 xK
    vS := by
      change kleinAct (g i1) (kleinAct ((kL (hg i1)).comp (g i0)) p0) = x0
      rw [kV (hg i0) xK, kX (hg i1) (kR (hg i0) xK)]
    hpa := hp1a, hpb := hp1b, qR := oN
    hR := by
      rw [← hR01, fH]; dsimp only [uO, e1]
      rw [cos_zero, sin_zero, one_smul, zero_smul, add_zero, neg_neg]
    hU := by
      have : mY s (F a1) = -h0 (mY s (F a0)) := by rw [hU0, neg_neg]
      rw [this, map_neg, fH]; dsimp [uO, e2]
      rw [zero_add, cos_pi_div_two, sin_pi_div_two, zero_smul, one_smul, zero_add]
  }
  have xQ0 : ∀ st : RS ι s F g x0 e1 e2, ∃ p : RS ι s F g x0 e1 e2 × LorMap n,
        let h := p.2; let st' := p.1
        st'.ang = st.ang + uN s F st.fa st.fb ∧ HY n h ∧
        kleinAct h '' HF V c s (F st.fb).1 (F st.fb).2 = HF V c s (F st'.fa).1 (F st'.fa).2 ∧
        h (mY s (F st.fb)) = -mY s (F st'.fa) ∧
        h (mZ s (F st.fb) (F st.fa)) = mZ s (F st'.fa) (F st'.fb) ∧
        kleinAct h '' (HF V c s (F st.fb).1 (F st.fb).2 ∩ HF V c s (F st.fa).1 (F st.fa).2) =
          HF V c s (F st'.fa).1 (F st'.fa).2 ∩ HF V c s (F st'.fb).1 (F st'.fb).2 := fun st => by
    have nV := kf st.idx st.fb; let j := Classical.indefiniteDescription _ nV
    let k' := Classical.indefiniteDescription _ j.2; obtain ⟨rU, qR⟩ := k'.2
    obtain ⟨hh, x6, ee⟩ := cC st.idx j.1 st.fb k'.1 rU qR
    let h : LorMap n := (kL (hg j.1)).comp (g st.idx)
    have qR' : ∀ l, l ≠ st.fb → l ≠ st.fa → inner ℝ (F l).1 st.pt < s * (F l).2 :=
      fun l h1 h2 => st.qR l h2 h1
    have hU' : h (mY s (F st.fb)) = -mY s (F k'.1) := (uH xH hh (uG xH
        ⟨st.hba.symm, st.pt, st.hpt, st.hpb, st.hpa, qR'⟩) x6).2 ee
    have nr := uK xH hh st.hba.symm st.hpt st.hpb st.hpa qR' x6
    let b' := Classical.indefiniteDescription _ nr
    obtain ⟨hb'k, hpa', hpb', hr', hR', hI'⟩ := b'.2; obtain ⟨iP, iZ⟩ := yI st
    refine ⟨(⟨j.1, k'.1, b'.1, kleinAct h st.pt, st.ang + uN s F st.fa st.fb,
      hb'k, kR hh st.hpt, ?_, hpa', hpb', hr', ?_, ?_⟩, h), rfl, hh, x6, hU', hR', hI'⟩
    · change kleinAct (g j.1) (kleinAct ((kL (hg j.1)).comp (g st.idx)) st.pt) = x0
      rw [kV (hg st.idx) st.hpt, kX (hg j.1) (kR (hg st.idx) st.hpt), st.vS]
    · rw [← hR', fH, iZ]
    · have : mY s (F k'.1) = -h (mY s (F st.fb)) := by rw [hU', neg_neg]
      rw [this, map_neg, fH, iP]
  choose xQ hxQ using xQ0
  let xA : ℕ → RS ι s F g x0 e1 e2 := fun r => Nat.rec f4 (fun _ prev => (xQ prev).1) r
  have cJ : ∀ r, (xA (r + 1)).ang = (xA r).ang + uN s F (xA r).fa (xA r).fb :=
    fun r => (hxQ (xA r)).1
  have qcH : ∀ r, (xA r).ang = ∑ j ∈ Finset.range r, uN s F (xA j).fa (xA j).fb := by
    intro r; induction r with
    | zero => simp [xA, f4]
    | succ r ih => rw [Finset.sum_range_succ, ← ih, cJ]
  let yK := (univ ×ˢ univ).filter (fun ab : Fin m × Fin m => u6 s F ab.1 ab.2)
  have qcI : yK.Nonempty := ⟨(a0, b0), fmr ⟨mem_product.mpr ⟨miv _, miv _⟩,
      a8, p0, xK, aW, aR, sQ⟩⟩
  let rp : ℝ := yK.inf' qcI (fun ab => uN s F ab.1 ab.2)
  have qcJ : 0 < rp := by
    rw [lt_inf'_iff]; intro ab hab; obtain ⟨hba, q, hq, g5, hqb, _⟩ := (fmp hab).2
    exact (uE xH hba hq g5 hqb).2.2.2.2.2.1
  have qcK : ∀ r : ℕ, (r : ℝ) * rp ≤ (xA r).ang := by
    intro r; induction r with
    | zero => simp [xA, f4]
    | succ r ih =>
      rw [cJ, Nat.cast_succ, add_mul, one_mul]
      have xY : ((xA r).fa, (xA r).fb) ∈ yK := fmr ⟨mem_product.mpr ⟨miv _, miv _⟩,
          (xA r).hba, (xA r).pt, (xA r).hpt, (xA r).hpa, (xA r).hpb, (xA r).qR⟩
      linarith [inf'_le (f := fun ab : Fin m × Fin m => uN s F ab.1 ab.2) xY]
  have nH : ∀ r, 0 < uN s F (xA r).fa (xA r).fb ∧ uN s F (xA r).fa (xA r).fb < pi := fun r => by
    have hp := uE xH (xA r).hba (xA r).hpt (xA r).hpa (xA r).hpb
    exact ⟨hp.2.2.2.2.2.1, hp.2.2.2.2.2.2.1⟩
  let xC : ℝ := 2 * pi - uN s F a0 b0; have qgz : ∃ K : ℕ, xC ≤ (xA K).ang := by
    obtain ⟨K, hK⟩ := exists_nat_gt (xC / rp)
    exact ⟨K, le_trans (le_of_lt ((div_lt_iff₀ qcJ).mp hK)) (qcK K)⟩
  obtain ⟨K, ww, qz⟩ := Nat.findX qgz; have qcL : 2 ≤ K := by
    by_contra xE
    have h01 : K = 0 ∨ K = 1 := by omega
    rcases h01 with h0 | h1
    · rw [h0] at ww; change xC ≤ 0 at ww
      dsimp [xC, uN] at ww; linarith only [ww, sL, pps]
    · rw [h1, show (1 : ℕ) = 0 + 1 from rfl, cJ 0] at ww
      have d3 : (xA 0).ang = 0 := rfl; have mi := (nH 0).2
      rw [d3, zero_add] at ww; dsimp only [xC, uN] at ww mi; linarith only [ww, mi, sL]
  have pF : (xA (K - 1)).ang < xC := lt_of_not_ge (qz _ (by omega)); have pE : (xA K).ang =
      (xA (K - 1)).ang + uN s F (xA (K - 1)).fa (xA (K - 1)).fb := by
    have hk : K - 1 + 1 = K := by omega
    rw [← cJ (K - 1), hk]
  clear cJ qcJ qcK qgz qz; have jW : (xA K).ang = xC := by
    refine le_antisymm ?_ ww
    by_contra xm
    have hgt' : xC < (xA K).ang := lt_of_le_of_ne ww (fun he => xm (le_of_eq he.symm))
    let st := xA (K - 1); have qbp : ∀ phi : ℝ, st.ang < phi → phi < (xA K).ang →
        ∃ eps : ℝ, 0 < eps ∧ ∀ t : ℝ, 0 < t → t < eps → x0 + t • mS x0 (uO e1 e2 phi) ∈
            kleinAct (g st.idx) '' TI V c s := by
      intro phi s5 tz; refine uM xH (hg st.idx) st.hba st.hpt st.vS st.hpa st.hpb st.qR ?_ ?_
      · rw [st.hU, nt, uP yN vA gP]
        have xG : st.ang + pi / 2 - phi = pi / 2 - (phi - st.ang) := by ring
        rw [xG, cos_pi_div_two_sub]
        exact neg_neg_of_pos (spp (sub_pos.mpr s5)
          )
      · rw [(yI st).1, uP yN vA gP]
        have xG : st.ang + uN s F st.fa st.fb + pi / 2 - phi =
            pi / 2 - (phi - (xA K).ang) := by rw [pE]; ring
        rw [xG, cos_pi_div_two_sub, show phi - (xA K).ang = -((xA K).ang - phi) by ring, sin_neg]
        exact neg_neg_of_pos (spp (sub_pos.mpr tz)
          )
    let lo : ℝ := max st.ang xC; let hi : ℝ := min (xA K).ang (2 * pi)
    have qbq : xC < 2 * pi := by dsimp [xC, uN]; linarith only [sN]
    have qde : lo < hi := lt_min
      (max_lt (pF.trans hgt') hgt') (max_lt (pF.trans qbq) qbq)
    let xr : ℝ := (lo + hi) / 2; have jO : lo < xr := by dsimp [xr]; linarith only [qde]
    have jQ : xr < hi := by dsimp [xr]; linarith only [qde]
    obtain ⟨eps1, aQ, hray1⟩ := qbp xr
      (lt_of_le_of_lt (le_max_left _ _) jO) (lt_of_lt_of_le jQ (min_le_left _ _))
    have fG : xC < xr := lt_of_le_of_lt (le_max_right _ _) jO
    have qdf : xr < 2 * pi := lt_of_lt_of_le jQ (min_le_right _ _)
    obtain ⟨eps0, o4, hray0⟩ := uM xH (hg i0) a8 xK rfl
      aW aR sQ (v := uO e1 e2 xr)
      (by
        have rm : g i0 (mY s (F a0)) = uO e1 e2 (pi / 2) := by
          dsimp only [uO, e2]; rw [cos_pi_div_two, sin_pi_div_two, zero_smul, one_smul, zero_add]
        rw [rm, uP yN vA gP, cos_pi_div_two_sub,
          show xr = (xr - 2 * pi) + 2 * pi by ring, sin_add_two_pi,
          show xr - 2 * pi = -(2 * pi - xr) by ring, sin_neg]
        exact neg_neg_of_pos (spp (sub_pos.mpr qdf)
           (by dsimp [xC, uN] at fG; linarith only [fG, sL])))
      (by
        have qX : g i0 (mY s (F b0)) = -uO e1 e2 (pi / 2 - uN s F a0 b0) := by
          have nl : g i0 (mZ s (F a0) (F b0)) = -e1 := by dsimp [e1]; rw [neg_neg]
          have rO : g i0 (mY s (F a0)) = e2 := rfl
          have cw : √(1 - minkowskiInner (mY s (F a0)) (mY s (F b0)) ^ 2) =
              sin (uN s F a0 b0) := eY.symm
          have hc : minkowskiInner (mY s (F a0)) (mY s (F b0)) =
              -cos (uN s F a0 b0) := by dsimp [uN]; linarith only [eV]
          rw [aG, map_add, map_smul, map_smul, rO, nl, cw, hc]; dsimp [uO, uN]
          rw [cos_pi_div_two_sub, sin_pi_div_two_sub]
          refine llc (by dsimp; ring) fun _ => by dsimp; ring
        rw [qX, nt, uP yN vA gP, show pi / 2 - uN s F a0 b0 - xr =
            pi / 2 - ((xr - xC) + 2 * pi) by dsimp [xC]; ring,
          cos_pi_div_two_sub, sin_add_two_pi]
        exact neg_neg_of_pos (spp (sub_pos.mpr fG)
           (by dsimp [xC, uN] at fG ⊢; linarith only [qdf, sL])))
    have qcM : st.idx = i0 := by
      by_contra xF
      let t := min eps1 eps0 / 2; have nN : 0 < t := half_pos (lt_min aQ o4)
      exact Set.disjoint_left.mp (xX xF)
        (hray1 t nN (by dsimp [t]; linarith only [aQ, o4, min_le_left eps1 eps0]))
        (hray0 t nN (by dsimp [t]; linarith only [aQ, o4, min_le_right eps1 eps0]))
    obtain ⟨eps2, tZ, iV⟩ := qbp xC pF hgt'
    have xY := iV (eps2 / 2) (half_pos tZ) (half_lt_self tZ); rw [qcM] at xY
    rcases xY with ⟨q, oD, hq_eq⟩
    have qcN : minkowskiInner (mY s (F b0)) (1, q) < 0 := ((uB xH q).2.1.mp oD).2 b0
    have f8 : minkowskiInner (g i0 (mY s (F b0))) (1, x0) = 0 := by
      dsimp [x0]; rw [uC (hg i0) xK, (u8 xH.1 (xH.2.2.1 b0) p0).2.2.mpr aR, mul_zero]
    have de : minkowskiInner (g i0 (mY s (F b0))) (uO e1 e2 xC) = 0 := by
      have nl : g i0 (mZ s (F a0) (F b0)) = -e1 := by dsimp [e1]; rw [neg_neg]
      have rO : g i0 (mY s (F a0)) = e2 := rfl
      have cw : √(1 - minkowskiInner (mY s (F a0)) (mY s (F b0)) ^ 2) =
          sin (uN s F a0 b0) := eY.symm
      have hc : minkowskiInner (mY s (F a0)) (mY s (F b0)) =
          -cos (uN s F a0 b0) := by dsimp [uN]; linarith only [eV]
      rw [aG, map_add, map_smul, map_smul, rO, nl, cw, hc]; dsimp [uO, xC, uN]
      have hct : cos (2 * pi - hypDihedralAngle s (F a0).2 (F b0).2 (inner ℝ (F a0).1 (F b0).1)) =
          cos (hypDihedralAngle s (F a0).2 (F b0).2 (inner ℝ (F a0).1 (F b0).1)) := by
        rw [← cng, show -(2 * pi - hypDihedralAngle s (F a0).2 (F b0).2
          (inner ℝ (F a0).1 (F b0).1)) = hypDihedralAngle s (F a0).2 (F b0).2
          (inner ℝ (F a0).1 (F b0).1) - 2 * pi by ring, cos_sub_two_pi]
      have hst' : sin (2 * pi - hypDihedralAngle s (F a0).2 (F b0).2 (inner ℝ (F a0).1 (F b0).1)) =
          -sin (hypDihedralAngle s (F a0).2 (F b0).2 (inner ℝ (F a0).1 (F b0).1)) := by
        rw [← neg_neg (sin _), ← sin_neg, show -(2 * pi - hypDihedralAngle s (F a0).2 (F b0).2
            (inner ℝ (F a0).1 (F b0).1)) = hypDihedralAngle s (F a0).2 (F b0).2
            (inner ℝ (F a0).1 (F b0).1) - 2 * pi by ring, sin_sub_two_pi]
      rw [hct, hst', k7, k8, k8, k9, k9, kA, kA, kA, kA]
      simp only [(neg_one_smul ℝ e1).symm, k9, yN, vA, gP, k5 e2 e1]; ring
    have h0 : minkowskiInner (g i0 (mY s (F b0)))
        (1, x0 + (eps2 / 2) • mS x0 (uO e1 e2 xC)) = 0 := by
      rw [mU f8, de, mul_zero]
    rw [← hq_eq, uC (hg i0) oD.1] at h0
    linarith only [h0, mul_neg_of_pos_of_neg (ivp (kQ (hg i0) oD.1)) qcN]
  let fa : Fin (K + 1) → Fin m := fun r => if r.1 = 0 then a0 else (xA (r.1 - 1)).fa
  let fb : Fin (K + 1) → Fin m := fun r => if r.1 = 0 then b0 else (xA (r.1 - 1)).fb
  let yu : Fin K → LorMap n := fun r => if r.1 = 0 then h0 else (xQ (xA (r.1 - 1))).2
  refine ⟨K, qcL, fa, fb, yu, rfl, rfl, rfl, ?_, ?_, rfl, ?_, ?_⟩
  · intro r
    by_cases yV : r.1 = 0
    · simp only [fa, fb, yV, ↓reduceIte]; exact ⟨a8, p0, xK, aW, aR, sQ⟩
    · simp only [fa, fb, yV, ↓reduceIte]
      let st := xA (r.1 - 1); exact ⟨st.hba, st.pt, st.hpt, st.hpa, st.hpb, st.qR⟩
  · intro r
    by_cases yV : r.1 = 0
    · have sZ : (r.castSucc).1 = 0 := yV
      have tt : (r.succ).1 = 1 := by simp [yV]
      simp only [yu, fa, fb, yV, sZ, tt, ↓reduceIte, one_ne_zero, Nat.sub_self]
      exact ⟨hh0, o5, hU0, hR01, hI01⟩
    · have sZ : (r.castSucc).1 = r.1 := rfl
      have tt : (r.succ).1 = r.1 + 1 := rfl; have qcO : r.1 + 1 ≠ 0 := by omega
      have ct : r.1 + 1 - 1 = r.1 - 1 + 1 := by omega
      simp only [yu, fa, fb, yV, sZ, tt, qcO, ↓reduceIte, ct]; have nR := hxQ (xA (r.1 - 1))
      exact ⟨nR.2.1, nR.2.2.1, nR.2.2.2.1, nR.2.2.2.2.1, nR.2.2.2.2.2⟩
  · have dn : K ≠ 0 := by omega
    have hKeq' : (xA K).ang = xC := jW; have nR := hxQ (xA (K - 1))
    have sE : xA K = (xQ (xA (K - 1))).1 := by
      conv_lhs => rw [show K = (K - 1) + 1 by omega]
    let xZ : ℝ := xC + min (uN s F (xA K).fa (xA K).fb) (uN s F a0 b0) / 2; have vb : 0 < xZ - xC :=
      by dsimp [xZ]; rw [add_sub_cancel_left]; exact half_pos (lt_min (nH K).1 sN)
    obtain ⟨e1', he1', hr1'⟩ := uM xH (hg (xA K).idx) (xA K).hba
      (xA K).hpt (xA K).vS (xA K).hpa (xA K).hpb (xA K).qR
      (v := uO e1 e2 xZ)
      (by
        rw [(xA K).hU, nt, uP yN vA gP, hKeq', show xC + pi / 2 - xZ = pi / 2 - (xZ - xC) by ring,
          cos_pi_div_two_sub]
        exact neg_neg_of_pos (spp vb (by
          have hm := min_le_left (uN s F (xA K).fa (xA K).fb) (uN s F a0 b0)
          have hb := (nH K).2; dsimp only [xZ]; linarith only [(nH K).1, hm, hb])))
      (by
        rw [(yI (xA K)).1, uP yN vA gP, hKeq', show xC + uN s F (xA K).fa (xA K).fb + pi / 2 - xZ =
            (uN s F (xA K).fa (xA K).fb - (xZ - xC)) + pi / 2 by ring,
          cos_add_pi_div_two]
        exact neg_neg_of_pos (spp (by
          have hm := min_le_left (uN s F (xA K).fa (xA K).fb) (uN s F a0 b0)
          have hb := (nH K).1; dsimp only [xZ]; linarith only [hm, hb]) (by
          have hb := (nH K).2; linarith only [vb, hb])))
    have qX : g i0 (mY s (F b0)) = -uO e1 e2 (pi / 2 - uN s F a0 b0) := by
      have nl : g i0 (mZ s (F a0) (F b0)) = -e1 := by dsimp [e1]; rw [neg_neg]
      have cw : √(1 - minkowskiInner (mY s (F a0)) (mY s (F b0)) ^ 2) =
          sin (uN s F a0 b0) := eY.symm
      have hc : minkowskiInner (mY s (F a0)) (mY s (F b0)) =
          -cos (uN s F a0 b0) := by dsimp [uN]; linarith only [eV]
      rw [aG, map_add, map_smul, map_smul, show g i0 (mY s (F a0)) = e2 from rfl, nl, cw, hc]
      dsimp only [uO, uN]; rw [cos_pi_div_two_sub, sin_pi_div_two_sub]
      refine llc (by dsimp; ring) fun _ => by dsimp; ring
    obtain ⟨e0', he0', hr0'⟩ := uM xH (hg i0) a8 xK rfl aW aR sQ (v := uO e1 e2 xZ) (by
        have rm : g i0 (mY s (F a0)) = uO e1 e2 (pi / 2) := by
          dsimp only [uO, e2]; rw [cos_pi_div_two, sin_pi_div_two, zero_smul, one_smul, zero_add]
        rw [rm, uP yN vA gP, cos_pi_div_two_sub,
          show xZ = (xZ - 2 * pi) + 2 * pi by ring, sin_add_two_pi,
          show xZ - 2 * pi = -(2 * pi - xZ) by ring, sin_neg]
        exact neg_neg_of_pos (spp (by
          have hm := min_le_right (uN s F (xA K).fa (xA K).fb) (uN s F a0 b0)
          dsimp [xZ, xC, uN] at hm ⊢; linarith only [hm, sN]) (by
          dsimp [xC, uN] at vb; linarith only [vb, sL])))
      (by
        rw [qX, nt, uP yN vA gP, show pi / 2 - uN s F a0 b0 - xZ =
            pi / 2 - ((xZ - xC) + 2 * pi) by dsimp [xC]; ring,
          cos_pi_div_two_sub, sin_add_two_pi]
        exact neg_neg_of_pos (spp vb (by
          have hm := min_le_right (uN s F (xA K).fa (xA K).fb) (uN s F a0 b0)
          dsimp [xZ, xC, uN] at hm vb ⊢; linarith only [hm, sN, sL])))
    have bi : (xA K).idx = i0 := by
      by_contra xF
      let t := min e1' e0' / 2; exact Set.disjoint_left.mp (xX xF)
        (hr1' t (half_pos (lt_min he1' he0'))
          ((half_lt_self (lt_min he1' he0')).trans_le (min_le_left _ _)))
        (hr0' t (half_pos (lt_min he1' he0'))
          ((half_lt_self (lt_min he1' he0')).trans_le (min_le_right _ _)))
    have bJ : g i0 (mY s (F (xA K).fa)) = g i0 (mY s (F b0)) := by
      rw [qX, ← bi, (xA K).hU, hKeq']; dsimp [uO, xC, uN]
      have h1 : 2 * pi - hypDihedralAngle s (F a0).2 (F b0).2 (inner ℝ (F a0).1 (F b0).1) +
          pi / 2 = (pi / 2 - hypDihedralAngle s (F a0).2 (F b0).2
          (inner ℝ (F a0).1 (F b0).1)) + 2 * pi := by ring
      rw [h1, cos_add_two_pi, sin_add_two_pi]
    have eM : (xA K).fa = b0 := xH.2.1 (uD xH.1 (xH.2.2.1 _) (xH.2.2.1 _) (kG (hg i0) bJ))
    refine ⟨(xQ (xA (K - 1))).2, nR.2.1, ?_⟩
    simp only [fb, Fin.val_last, dn, ↓reduceIte]; rw [nR.2.2.1, ← sE, eM]
  · rw [Fin.sum_univ_succ]
    simp only [fa, fb, Fin.val_zero, ↓reduceIte, Fin.val_succ, Nat.succ_ne_zero, Nat.add_sub_cancel]
    have qcP : ∑ x : Fin K, uN s F (xA x.1).fa (xA x.1).fb =
        ∑ j ∈ Finset.range K, uN s F (xA j).fa (xA j).fb := Fin.sum_univ_eq_sum_range
      (fun j => uN s F (xA j).fa (xA j).fb) K
    rw [qcP, ← qcH K, jW]; dsimp [xC]; ring

private lemma uR {n : ℕ} {V : Finset (Euc n)}
    (xL : finrank ℝ (affineSpan ℝ (V : Set (Euc n))).direction = n)
    (vW : CC V 0) {c : Euc n} (hc : CC V c) : c = 0 := by
  obtain ⟨R0, _, yz⟩ := vW; obtain ⟨R1, _, xc⟩ := hc
  have cG : ∀ v ∈ V, 2 * inner ℝ c v = R0 ^ 2 + ‖c‖ ^ 2 - R1 ^ 2 := fun v hv => by
    have h0 : ‖v‖ ^ 2 = R0 ^ 2 := by simpa [dist_eq_norm] using cga (· ^ 2) (yz v hv)
    have h1 : ‖v - c‖ ^ 2 = R1 ^ 2 := by simpa [dist_eq_norm] using cga (· ^ 2) (xc v hv)
    rw [nrs, ric] at h1; linarith
  have yI : (affineSpan ℝ (V : Set (Euc n))).direction = ⊤ :=
    eq_top_of_finrank_eq (xL.trans (fef).symm)
  have xI : (affineSpan ℝ (V : Set (Euc n))).direction ≤ (span ℝ ({c} : Set (Euc n)))ᗮ := by
    rw [das, vectorSpan, span_le]; rintro _ ⟨x, hx, y, hy, rfl⟩
    exact m6 (by rw [sbr]; linarith only [cG x hx, cG y hy])
  exact inner_self_eq_zero.mp ((m4 c c).mp (xI (yI ▸ mem_top)))
private lemma uS {k : ℕ} {V : Finset (Euc (k + 2))}
    (xL : finrank ℝ (affineSpan ℝ (V : Set (Euc (k + 2)))).direction = k + 2)
    (vW : CC V 0) (xD : ∀ u d, FQ V 0 u d → 0 < d) :
    ¬ HP V := by
  rintro ⟨c, hc, F, ⟨u, d, hu, xJ, hF, hFd⟩, hcmem⟩; obtain rfl : c = 0 := uR xL vW hc
  have hd : 0 < d := xD u d ⟨F, hu, fun v hv => by simpa only [sub_zero] using xJ v hv,
        fun v => by simpa only [sub_zero] using hF v, hFd⟩
  obtain ⟨v0, xW⟩ := mA (F := F) (by linarith)
  have be := m7 (c := (0 : Euc (k + 2))) (S := (F : Set (Euc (k + 2))))
    (u := u) (d := d) (fun v hv => by simpa only [sub_zero] using ((hF v).mp hv).2)
  have h0 : inner ℝ u (0 - v0) = 0 := (m4 u _).mp (be (vmd hcmem (sas _ xW)))
  rw [zero_sub, inner_neg_right, ((hF v0).mp xW).2] at h0; linarith only [h0, hd]
private lemma uT {m n : ℕ} {L : Euc m →ₗ[ℝ] Euc n} (hL : Function.Injective L)
    (S : Submodule ℝ (Euc m)) : finrank ℝ (S.map L) = finrank ℝ S := by
  rw [← LinearMap.range_domRestrict]; exact finrank_range_of_inj fun a b h => Subtype.ext (hL h)
private lemma uU {n : ℕ} {V : Finset (Euc n)} (gK : ∀ i : Fin n, (single i (1 : ℝ) : Euc n) ∈
      (affineSpan ℝ (V : Set (Euc n))).direction) :
    finrank ℝ (affineSpan ℝ (V : Set (Euc n))).direction = n := by
  have yI : (affineSpan ℝ (V : Set (Euc n))).direction = ⊤ := by
    rw [eq_top_iff]; intro x _; rw [show x = ∑ i : Fin n, x.ofLp i • (single i (1 : ℝ) : Euc n) by
      ext i; rw [WithLp.ofLp_sum]; simp [Pi.single_apply]]
    exact Submodule.sum_mem _ fun i _ => smul_mem _ _ (gK i)
  rw [yI, finrank_top, fef]
private lemma uV {n : ℕ} {x y : Euc n} (yR : x ≠ y) :
    finrank ℝ (affineSpan ℝ (({x, y} : Finset (Euc n)) : Set (Euc n))).direction = 1 := by
  let D := (affineSpan ℝ (({x, y} : Finset (Euc n)) : Set (Euc n))).direction
  have xG : D = span ℝ ({y - x} : Set (Euc n)) := by
    apply le_antisymm
    · dsimp [D]; rw [das, vectorSpan, span_le]
      rintro _ ⟨a, ha, b, hb, rfl⟩
      simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
        Set.mem_singleton_iff] at ha hb
      change a - b ∈ span ℝ ({y - x} : Set (Euc n))
      rcases ha with ha | ha <;> rcases hb with hb | hb <;> rw [ha, hb]
      · simp
      · rw [show x - y = (-1 : ℝ) • (y - x) by rw [neg_one_smul, neg_sub]]
        exact smul_mem _ _ (mem_span_singleton_self _)
      · exact mem_span_singleton_self _
      · simp
    · rw [span_le, Set.singleton_subset_iff]
      exact vmd (sas _ (fio (mem_singleton_self _))) (sas _ (fis _ _))
  change finrank ℝ D = 1; rw [xG, finrank_span_singleton (sub_ne_zero.mpr yR.symm)]
private lemma uW {m n : ℕ} (L : Euc m →ₗᵢ[ℝ] Euc n) (t : Euc n) :
    ∃ f : Euc m →ᵃⁱ[ℝ] Euc n, ∀ x, f x = L x + t :=
  ⟨{ toAffineMap := { toFun := fun x => L x + t, linear := L.toLinearMap,
                      map_vadd' := fun _ _ => by simp [vadd_eq_add, add_assoc] }
     norm_map := L.norm_map }, fun _ => rfl⟩
private def uX : ∀ (n : ℕ), Finset (Euc n) → Prop
  | 0, V => V.card = 1
  | 1, V => V.card = 2 ∧ ∀ x ∈ V, ∀ y ∈ V, x ≠ y → dist x y = 2
  | k + 2, V => V.Nonempty ∧ finrank ℝ (affineSpan ℝ (V : Set (Euc (k + 2)))).direction = k + 2 ∧
    (∀ v ∈ V, ∀ w ∈ V, ∃ e : Euc (k + 2) ≃ᵃⁱ[ℝ] Euc (k + 2), (∀ x, x ∈ V ↔ e x ∈ V) ∧ e v = w) ∧
    (∀ F : Finset (Euc (k + 2)), PF V F →
      ∃ (f : Euc (k + 1) →ᵃⁱ[ℝ] Euc (k + 2)) (F' : Finset (Euc (k + 1))),
        (F : Set (Euc (k + 2))) = f '' (F' : Set (Euc (k + 1))) ∧ uX (k + 1) F') ∧
    (k = 0 → ∀ F : Finset (Euc (k + 2)), PF V F → ∀ x ∈ F, ∀ y ∈ F, x ≠ y → dist x y = 2)
private lemma uY : ∀ {n : ℕ} {V : Finset (Euc n)}, uX n V → UP n V
  | 0, _, h => h
  | 1, _, h => h.1
  | _ + 2, _, ⟨h1, h2, h3, h4, h5⟩ => ⟨h1, h2, h3, fun F hF =>
      let ⟨f, F', hi, hu⟩ := h4 F hF; ⟨f, F', hi, uY hu⟩, fun hk => ⟨2, two_pos, h5 hk⟩⟩
private lemma uZ {n : ℕ} {x y : Euc n} (hd : dist x y = 2) :
    ∃ (f : Euc 1 →ᵃⁱ[ℝ] Euc n) (F' : Finset (Euc 1)),
      (({x, y} : Finset (Euc n)) : Set (Euc n)) = f '' (F' : Set (Euc 1)) ∧ uX 1 F' := by
  let ga : Euc n := (2 : ℝ)⁻¹ • (y - x); have xc : ‖ga‖ = 1 := by
    rw [nsm, ← dno, dist_comm, hd, rna]; linarith only
  let L : Euc 1 →ₗᵢ[ℝ] Euc n :=
    { toLinearMap := { toFun := fun z => z.ofLp 0 • ga, map_add' := fun _ _ => by simp [add_smul],
                       map_smul' := fun _ _ => by simp [smul_smul] }
      norm_map' := fun z => by
        change ‖z.ofLp 0 • ga‖ = ‖z‖
        rw [nsm, xc, mul_one, EuclideanSpace.norm_eq, Fin.sum_univ_one]
        simp [sqrt_sq_eq_abs] }
  obtain ⟨f, hf⟩ := uW L x; let z0 : Euc 1 := 0; let z2 : Euc 1 := single 0 2
  have xF : z0 ≠ z2 := fun h => by
    have := cga (fun w : Euc 1 => w.ofLp 0) h; simp [z0, z2] at this
  refine ⟨f, {z0, z2}, ?_, card_pair xF, fun a ha b hb hab => ?_⟩
  · ext w; simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
      Set.mem_singleton_iff, Set.mem_image, hf, L]
    have gx : (z2.ofLp 0) • ga + x = y := by
      have : z2.ofLp 0 = 2 := by simp [z2]
      rw [this]; dsimp only [ga]; rw [sms, show (2 : ℝ) * 2⁻¹ = 1 by ring, one_smul]; abel
    exact ⟨by rintro (rfl | rfl); exacts [⟨z0, Or.inl rfl, by simp [z0]⟩, ⟨z2, Or.inr rfl, gx⟩],
      by rintro ⟨_, rfl | rfl, rfl⟩; exacts [Or.inl (by simp [z0]), Or.inr gx]⟩
  · simp only [fmi, mem_singleton] at ha hb
    rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;>
      first | exact absurd rfl hab | simp [z0, z2, dist_eq_norm]
private lemma w3 {n : ℕ} {V : Finset (Euc n)} (e : Euc n ≃ᵃⁱ[ℝ] Euc n)
    (nD : ∀ x, e (e x) = x) (yC : ∀ x ∈ V, e x ∈ V) (x : Euc n) :
    x ∈ V ↔ e x ∈ V :=
  ⟨yC x, fun hx => nD x ▸ yC (e x) hx⟩
private lemma w4 {n1 n2 n : ℕ} {A : Finset (Euc n1)} {B : Finset (Euc n2)}
    {F : Finset (Euc n)} (l1 : Euc n1 →ₗ[ℝ] Euc n) (l2 : Euc n2 →ₗ[ℝ] Euc n)
    (hsub : ∀ v ∈ F, ∃ a ∈ A, ∃ b ∈ B, v = l1 a + l2 b) :
    finrank ℝ (affineSpan ℝ (F : Set (Euc n))).direction ≤
      finrank ℝ (affineSpan ℝ (A : Set (Euc n1))).direction +
      finrank ℝ (affineSpan ℝ (B : Set (Euc n2))).direction := by
  let DA := (affineSpan ℝ (A : Set (Euc n1))).direction
  let DB := (affineSpan ℝ (B : Set (Euc n2))).direction
  have xJ : (affineSpan ℝ (F : Set (Euc n))).direction ≤ DA.map l1 ⊔ DB.map l2 := by
    rw [das, vectorSpan, span_le]; rintro _ ⟨x, hx, y, hy, rfl⟩
    obtain ⟨a1, yH, b1, ri, rfl⟩ := hsub x hx; obtain ⟨a2, gZ, b2, v6, rfl⟩ := hsub y hy
    change (l1 a1 + l2 b1) - (l1 a2 + l2 b2) ∈ DA.map l1 ⊔ DB.map l2
    rw [show (l1 a1 + l2 b1) - (l1 a2 + l2 b2) =
      l1 (a1 - a2) + l2 (b1 - b2) by simp [map_sub]; abel]
    exact Submodule.add_mem_sup ⟨a1 - a2, vmd (sas _ yH) (sas _ gZ), rfl⟩
      ⟨b1 - b2, vmd (sas _ ri) (sas _ v6), rfl⟩
  have h1 := fmo xJ; have h2 := finrank_sup_add_finrank_inf_eq (DA.map l1) (DB.map l2)
  have h3 := finrank_map_le l1 DA; have h4 := finrank_map_le l2 DB; linarith
private noncomputable def w5 (p : ℕ) : ℝ := (tan (pi / (p : ℝ)))⁻¹
private noncomputable def w6 (t : ℝ) : Euc 2 := toLp 2 ![cos t, sin t]
private lemma w7 (t : ℝ) : ‖w6 t‖ = 1 := by
  rw [EuclideanSpace.norm_eq, fu2]
  simp only [w6, rna, sq_abs, cons_val_zero, cons_val_one, csq, sqrt_one]
private lemma w8 (t1 t2 : ℝ) : inner ℝ (w6 t1) (w6 t2) = cos (t1 - t2) := by
  rw [mH, cos_sub]; dsimp only [w6, cons_val_zero, cons_val_one]
private lemma w9 {p : ℕ} (hp : 3 ≤ p := by omega) : 0 < (p : ℝ) ∧ 0 < pi / (p : ℝ) ∧ pi / (p : ℝ) < pi / 2 ∧
    0 < sin (pi / (p : ℝ)) ∧ 0 < cos (pi / (p : ℝ)) ∧
    w5 p = cos (pi / (p : ℝ)) / sin (pi / (p : ℝ)) ∧ 0 < w5 p ∧
    1 + w5 p ^ 2 = (sin (pi / (p : ℝ)))⁻¹ ^ 2 ∧
    w5 p ^ 2 = (1 + cos (2 * pi / (p : ℝ))) / (1 - cos (2 * pi / (p : ℝ))) ∧
    cos (2 * pi / (p : ℝ)) < 1 := by
  have yb : (3 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp
  have xK : 0 < (p : ℝ) := by linarith only [yb]
  have yO : 0 < pi / (p : ℝ) := dvp pps xK; have gZ : pi / (p : ℝ) < pi / 2 := by
    rw [div_lt_div_iff₀ xK two_pos]
    linarith only [mtl (show (2 : ℝ) < p by linarith only [yb]) pps]
  set sp := sin (pi / (p : ℝ)); set cp := cos (pi / (p : ℝ))
  have xM : 0 < sp := spp yO (by linarith only [gZ, pps])
  have vo : 0 < cp := cos_pos_of_mem_Ioo ⟨by linarith only [yO, pps], gZ⟩
  have nX : w5 p = cp / sp := by rw [w5, tan_eq_sin_div_cos, inv_div]
  have sO : sp ^ 2 + cp ^ 2 = 1 := ssq _; have v5 : cos (2 * pi / (p : ℝ)) = cp ^ 2 - sp ^ 2 := by
    rw [show 2 * pi / (p : ℝ) = 2 * (pi / (p : ℝ)) by ring, cos_two_mul]; linarith
  refine ⟨xK, yO, gZ, xM, vo, nX, nX.symm ▸ dvp vo xM, ?_, ?_,
    by rw [v5]; linarith only [csq (pi / (p : ℝ)), sqp xM]⟩
  · rw [nX, div_pow, inv_pow, one_add_div (pow_ne_zero 2 xM.ne'), ssq, one_div]
  · rw [nX, v5, div_pow,
      show 1 + (cp ^ 2 - sp ^ 2) = 2 * cp ^ 2 by linarith only [csq (pi / (p : ℝ))],
      show 1 - (cp ^ 2 - sp ^ 2) = 2 * sp ^ 2 by linarith only [csq (pi / (p : ℝ))],
      mul_div_mul_left _ _ two_ne_zero]
private lemma wA {p q : ℕ} (hp : 3 ≤ p) (rK : p < q) : w5 p < w5 q := by
  obtain ⟨xK, _, hap2, _, _, _, _, _, _, _⟩ := w9 hp
  obtain ⟨_, haq0, haq2, _, _, _, _, _, _, _⟩ := w9 (show 3 ≤ q by omega)
  exact inv_strictAnti₀ (tan_pos_of_pos_of_lt_pi_div_two haq0 haq2)
    (strictMonoOn_tan ⟨by linarith, haq2⟩ ⟨by linarith, hap2⟩
      (dll pps xK (by exact_mod_cast rK)))
private lemma wB {a t : ℝ} (ha : 0 ≤ a) (h1 : a < t) (h2 : t < 2 * pi - a := by rw [fx]; exact dlr (mtr pps (by linarith)) xK) : cos t < cos a := by
  rcases le_or_gt t pi with nN | nN
  · exact strictAntiOn_cos ⟨ha, by linarith⟩ ⟨by linarith, nN⟩ h1
  · rw [← cng t, ← cos_add_two_pi (-t), show -t + 2 * pi = 2 * pi - t by
      ring]
    exact strictAntiOn_cos ⟨ha, by linarith⟩ ⟨by linarith, by linarith⟩ (by linarith)
private lemma wC {p : ℕ} {i j : Fin p}
    (h : w6 (2 * pi * (i.1 : ℝ) / (p : ℝ)) = w6 (2 * pi * (j.1 : ℝ) / (p : ℝ))) (hp : 1 ≤ p := by omega) :
    i = j := by
  by_contra xF
  have xK : 0 < (p : ℝ) := by exact_mod_cast (show 0 < p by omega)
  have h1 := w8 (2 * pi * (i.1 : ℝ) / (p : ℝ)) (2 * pi * (j.1 : ℝ) / (p : ℝ))
  rw [h, ris, w7, one_pow] at h1; let d : ℝ := |((i.1 : ℝ) - (j.1 : ℝ))| * (2 * pi / (p : ℝ))
  have ev : cos d = 1 := by
    dsimp [d]; rcases le_or_gt (j.1 : ℝ) (i.1 : ℝ) with hij | hij
    · rw [an0 (sub_nonneg.mpr hij), show ((i.1 : ℝ) - (j.1 : ℝ)) *
        (2 * pi / (p : ℝ)) = 2 * pi * (i.1 : ℝ) / (p : ℝ) -
        2 * pi * (j.1 : ℝ) / (p : ℝ) by ring]; exact h1.symm
    · rw [abs_of_neg (sub_neg.mpr hij), ← cng, show -(-((i.1 : ℝ) - (j.1 : ℝ)) *
        (2 * pi / (p : ℝ))) = 2 * pi * (i.1 : ℝ) / (p : ℝ) -
        2 * pi * (j.1 : ℝ) / (p : ℝ) by ring]; exact h1.symm
  have ed : 1 ≤ |((i.1 : ℝ) - (j.1 : ℝ))| := by
    rcases lt_or_gt_of_ne (val_ne_of_ne xF) with xE | xm
    · rw [abs_of_neg (sub_neg.mpr (by exact_mod_cast xE))]
      have : (i.1 : ℝ) + 1 ≤ (j.1 : ℝ) := by exact_mod_cast xE
      linarith only [this]
    · rw [an0 (sub_nonneg.mpr (by exact_mod_cast xm.le))]
      have : (j.1 : ℝ) + 1 ≤ (i.1 : ℝ) := by exact_mod_cast xm
      linarith only [this]
  have eg : |((i.1 : ℝ) - (j.1 : ℝ))| < (p : ℝ) := abs_lt.mpr
    ⟨by linarith only [show (j.1 : ℝ) < p by exact_mod_cast j.2, i.1.cast_nonneg (α := ℝ)],
     by linarith only [show (i.1 : ℝ) < p by exact_mod_cast i.2, j.1.cast_nonneg (α := ℝ)]⟩
  have xE := wB le_rfl (show 0 < d from mul_pos (one_pos.trans_le ed) (dvp p2p xK)) (by dsimp [d]; rw [sub_zero, mul_div_assoc', div_lt_iff₀ xK]; linarith only [mtr p2p eg])
  rw [cos_zero, ev] at xE; exact xE.false
private lemma wD {u : Euc 2} (hu : ‖u‖ = 1) : ∃ t : ℝ, u = w6 t := by
  have xd : u.ofLp 0 ^ 2 + u.ofLp 1 ^ 2 = 1 := by
    have := cga (· ^ 2) hu; rw [norm_sq_eq, fu2] at this; simpa [sq_abs] using this
  have xJ : -1 ≤ u.ofLp 0 ∧ u.ofLp 0 ≤ 1 := abs_le.mp
    ((sq_le_one_iff₀ (abs_nonneg _)).mp (by rw [sq_abs]; linarith [s0n (u.ofLp 1)]))
  let t0 := arccos (u.ofLp 0); have fX : sin t0 ^ 2 = u.ofLp 1 ^ 2 := by
    have h1 := ssq t0; rw [cos_arccos xJ.1 xJ.2] at h1; linarith
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp fX with hs | hs
  · exact ⟨t0, f2e (cos_arccos xJ.1 xJ.2).symm hs.symm⟩
  · exact ⟨-t0, f2e ((cng t0).trans (cos_arccos xJ.1 xJ.2)).symm
      (by change u.ofLp 1 = sin (-t0); rw [sin_neg, hs, neg_neg])⟩
private noncomputable def wE (p : ℕ) (i : Fin p) : Euc 2 :=
  (sin (pi / (p : ℝ)))⁻¹ • w6 (2 * pi * (i.1 : ℝ) / (p : ℝ))
private noncomputable def wF (p : ℕ) : Finset (Euc 2) := (Set.finite_range (wE p)).toFinset
private lemma wFm {p : ℕ} (k : Fin p) : wE p k ∈ wF p :=
  (Set.finite_range _).mem_toFinset.mpr ⟨k, rfl⟩
private noncomputable def wG (p : ℕ) (i : Fin p) : Euc 2 := w6 ((2 * (i.1 : ℝ) + 1) * pi / (p : ℝ))
private lemma wH {p : ℕ} (hp : 3 ≤ p) : Function.Injective (wG p) := by
  intro i j h; refine wC ?_; have h1 := cga (fun w => inner ℝ w (w6 (pi / (p : ℝ)))) h
  have h2 := cga (fun w => inner ℝ w (w6 (pi / (p : ℝ) + pi / 2))) h; simp only [wG, w8] at h1 h2
  apply f2e
  · simp only [w6]
    rwa [show (2 * (i.1 : ℝ) + 1) * pi / (p : ℝ) - pi / (p : ℝ) =
      2 * pi * (i.1 : ℝ) / (p : ℝ) by ring, show (2 * (j.1 : ℝ) + 1) * pi / (p : ℝ) - pi / (p : ℝ) =
      2 * pi * (j.1 : ℝ) / (p : ℝ) by ring] at h1
  · simp only [w6]
    have hs : ∀ a : ℝ, cos ((2 * a + 1) * pi / (p : ℝ) -
        (pi / (p : ℝ) + pi / 2)) = sin (2 * pi * a / (p : ℝ)) := fun a => by
      rw [← cng, show -((2 * a + 1) * pi / (p : ℝ) -
        (pi / (p : ℝ) + pi / 2)) = pi / 2 - 2 * pi * a / (p : ℝ) by ring, cos_pi_div_two_sub]
    rwa [hs, hs] at h2
private lemma wI {p : ℕ} (hp : 3 ≤ p) (i k : Fin p) : inner ℝ (wG p i) (wE p k) ≤ w5 p ∧
    (inner ℝ (wG p i) (wE p k) = w5 p ↔ k = i ∨ k.1 = (i.1 + 1) % p) := by
  obtain ⟨xK, yO, _, xM, _, nX, _, _, _, _⟩ := w9 hp; rw [wG, wE, isr, w8, nX,
    show cos (pi / (p : ℝ)) / sin (pi / (p : ℝ)) =
      (sin (pi / (p : ℝ)))⁻¹ * cos (pi / (p : ℝ)) by ring]
  let m : ℤ := (i.1 : ℤ) - (k.1 : ℤ)
  rw [show (2 * (i.1 : ℝ) + 1) * pi / (p : ℝ) - 2 * pi * (k.1 : ℝ) / (p : ℝ) =
    (2 * (m : ℝ) + 1) * pi / (p : ℝ) by dsimp [m]; push_cast; ring]
  have dI : (m = 0 ∨ m = -1 ∨ m = (p : ℤ) - 1) ∨
      (1 ≤ m ∧ m ≤ (p : ℤ) - 2) ∨ (-(p : ℤ) + 1 ≤ m ∧ m ≤ -2) := by omega
  have vD : cos ((2 * (m : ℝ) + 1) * pi / (p : ℝ)) ≤ cos (pi / (p : ℝ)) ∧
      (cos ((2 * (m : ℝ) + 1) * pi / (p : ℝ)) = cos (pi / (p : ℝ)) ↔
        m = 0 ∨ m = -1 ∨ m = (p : ℤ) - 1) := by
    have fx : 2 * pi - pi / (p : ℝ) = (2 * (p : ℝ) - 1) * pi / (p : ℝ) := by
      rw [eq_div_iff xK.ne', sub_mul, dc0 _ xK.ne']; ring
    rcases dI with (h | h | h) | ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [h]; simp
    · rw [h]; push_cast; rw [show (2 * (-1 : ℝ) + 1) * pi / (p : ℝ) = -(pi / (p : ℝ))
        by ring, cng]; exact ⟨le_rfl, iff_of_true rfl (Or.inr (Or.inl trivial))⟩
    · rw [h]; push_cast; rw [show (2 * ((p : ℝ) - 1) + 1) * pi / (p : ℝ) =
        -(pi / (p : ℝ)) + 2 * pi by
          rw [div_eq_iff xK.ne', ← neg_div, add_mul (-pi / _), dc0 _ xK.ne']; ring,
        cos_add_two_pi, cng]; exact ⟨le_rfl, iff_of_true rfl (Or.inr (Or.inr rfl))⟩
    · have g8 : (1 : ℝ) ≤ m := by exact_mod_cast h1
      have vT : (m : ℝ) ≤ (p : ℝ) - 2 := by
        simpa using (show (m : ℝ) ≤ ((p : ℤ) - 2 : ℤ) by exact_mod_cast h2)
      have xE : cos ((2 * (m : ℝ) + 1) * pi / (p : ℝ)) < cos (pi / (p : ℝ)) := wB yO.le (dlr
          (by simpa only [one_mul] using
            mtr pps (show (1 : ℝ) < 2 * m + 1 by linarith only [g8])) xK)
      exact ⟨xE.le, fun he => absurd he xE.ne, by omega⟩
    · have g8 : -(p : ℝ) + 1 ≤ m := by
        simpa using (show (-(p : ℤ) + 1 : ℤ) ≤ (m : ℝ) by exact_mod_cast h1)
      have vT : (m : ℝ) ≤ -2 := by exact_mod_cast h2
      have xE : cos (-(2 * (m : ℝ) + 1) * pi / (p : ℝ)) < cos (pi / (p : ℝ)) := wB yO.le (dlr
          (by simpa using mtr pps (show (1 : ℝ) < -(2 * m + 1) by linarith)) xK)
      rw [← cng, show -((2 * (m : ℝ) + 1) * pi / (p : ℝ)) =
        -(2 * (m : ℝ) + 1) * pi / (p : ℝ) by ring]
      exact ⟨xE.le, fun he => absurd he xE.ne, by omega⟩
  have qcQ : (m = 0 ∨ m = -1 ∨ m = (p : ℤ) - 1) ↔ k = i ∨ k.1 = (i.1 + 1) % p := by
    refine ⟨?_, ?_⟩
    · rintro (h | h | h)
      · exact Or.inl (fex (by omega))
      · exact Or.inr (by
                         have yk : k.1 = i.1 + 1 := by omega
                         rw [← yk, nme k.2])
      · exact Or.inr (by rw [show i.1 + 1 = p by omega, mod_self]; omega)
    · rintro (rfl | hm)
      · exact Or.inl (by dsimp [m]; omega)
      · by_cases xE : i.1 + 1 < p
        · rw [nme xE] at hm; exact Or.inr (Or.inl (by dsimp [m]; omega))
        · rw [show i.1 + 1 = p by omega, mod_self] at hm
          exact Or.inr (Or.inr (by dsimp [m]; omega))
  exact ⟨mll vD.1 (ivp xM).le, (mul_right_inj' (inv_ne_zero xM.ne')).trans (vD.2.trans qcQ)⟩
private lemma wJ {p : ℕ} (hp : 3 ≤ p) (i : Fin p) :
    dist (wE p i) (wE p ⟨(i.1 + 1) % p, nml _ i.pos⟩) = 2 := by
  obtain ⟨xK, _, _, xM, _, _, _, _, _, _⟩ := w9 hp
  let i1 : Fin p := ⟨(i.1 + 1) % p, nml _ i.pos⟩; have ev : cos (2 * pi * (i.1 : ℝ) / (p : ℝ) -
      2 * pi * (i1.1 : ℝ) / (p : ℝ)) = cos (2 * pi / (p : ℝ)) := by
    by_cases xE : i.1 + 1 < p
    · have hi : (i1.1 : ℝ) = (i.1 : ℝ) + 1 := by
        dsimp [i1]; rw [nme xE]; push_cast; rfl
      rw [hi, ← cng]; congr 1; ring
    · have fq : i.1 + 1 = p := by omega
      have hi : (i1.1 : ℝ) = 0 := by dsimp [i1]; rw [fq, mod_self, cast_zero]
      have hir : (i.1 : ℝ) = (p : ℝ) - 1 := by exact eq_sub_of_add_eq (by exact_mod_cast fq)
      rw [hi, hir, show 2 * pi * ((p : ℝ) - 1) / (p : ℝ) - 2 * pi * 0 / (p : ℝ) =
        -(2 * pi / (p : ℝ)) + 2 * pi by
      refine mrc xK.ne' ?_; simp only [sub_mul, add_mul, neg_mul, dc0 _ xK.ne']; ring,
        cos_add_two_pi, cng]
  refine (sq_eq_sq₀ dist_nonneg two_pos.le).mp ?_
  rw [dno, wE, wE, ← smul_sub, nsm, rna, abs_inv, ap0 xM, mul_pow, nrs, w7, w7, w8, ev,
    show 2 * pi / (p : ℝ) = 2 * (pi / (p : ℝ)) by ring, cos_two_mul', cos_sq']
  rw [inv_pow, inv_mul_eq_div, div_eq_iff (pow_ne_zero 2 xM.ne')]; ring
private noncomputable def wK (t : ℝ) : Euc 2 ≃ₗᵢ[ℝ] Euc 2 :=
  { toLinearEquiv := LinearEquiv.ofInvolutive
      { toFun := fun x => toLp 2 ![cos t * x.ofLp 0 + sin t * x.ofLp 1,
            sin t * x.ofLp 0 - cos t * x.ofLp 1]
        map_add' := fun _ _ => by apply f2e <;> dsimp only [Fin.isValue, cons_val_zero,
          cons_val_one, PiLp.add_apply] <;> ring
        map_smul' := fun _ _ => by apply f2e <;> dsimp only [Fin.isValue, cons_val_zero,
          cons_val_one, PiLp.smul_apply, smul_eq_mul, RingHom.id_apply] <;> ring }
      (fun x => by
        apply f2e <;> dsimp only [coe_mk, AddHom.coe_mk, Fin.isValue, cons_val_zero,
          cons_val_one]
        · linear_combination x.ofLp 0 * csq t
        · linear_combination x.ofLp 1 * csq t)
    norm_map' := fun x => (sq_eq_sq₀ (n0n _) (n0n _)).mp (by
      simp only [norm_sq_eq, fu2, rna, sq_abs]; change (cos t * x.ofLp 0 + sin t * x.ofLp 1) ^ 2 +
        (sin t * x.ofLp 0 - cos t * x.ofLp 1) ^ 2 = x.ofLp 0 ^ 2 + x.ofLp 1 ^ 2
      linear_combination (x.ofLp 0 ^ 2 + x.ofLp 1 ^ 2) * csq t) }
private lemma wL (t s : ℝ) : wK t (w6 s) = w6 (t - s) := by
  apply f2e <;> [exact (cos_sub t s).symm; exact (sin_sub t s).symm]
private lemma wM {p : ℕ} (hp : 1 ≤ p) (m : ℕ) (k : Fin p) :
    let k' : Fin p := ⟨(m + p - k.1) % p, nml _ k.pos⟩
    wK (2 * pi * (m : ℝ) / (p : ℝ)) (w6 (2 * pi * (k.1 : ℝ) / (p : ℝ))) =
      w6 (2 * pi * (k'.1 : ℝ) / (p : ℝ)) := by
  intro k'; have xK : 0 < (p : ℝ) := by exact_mod_cast (show 0 < p by omega)
  rw [wL]; let q : ℤ := 1 - (((m + p - k.1) / p : ℕ) : ℤ)
  have hq : ((k'.1 : ℕ) : ℤ) = (m : ℤ) - (k.1 : ℤ) + q * (p : ℤ) := by
    have ec : p * ((m + p - k.1) / p) + k'.1 = m + p - k.1 := Nat.div_add_mod (m + p - k.1) p
    have h1' : ((m + p - k.1 : ℕ) : ℤ) = (m : ℤ) + (p : ℤ) - (k.1 : ℤ) := by
      rw [cast_sub (by omega), cast_add]
    have h2' : ((p * ((m + p - k.1) / p) + k'.1 : ℕ) : ℤ) = ((m + p - k.1 : ℕ) : ℤ) :=
      cga Nat.cast ec
    push_cast at h2'; dsimp [q]; linarith
  have v9 : 2 * pi * (k'.1 : ℝ) / (p : ℝ) =
      2 * pi * (m : ℝ) / (p : ℝ) - 2 * pi * (k.1 : ℝ) / (p : ℝ) + (q : ℝ) * (2 * pi) := by
    have sd : (k'.1 : ℝ) = (m : ℝ) - (k.1 : ℝ) + (q : ℝ) * (p : ℝ) := by exact_mod_cast hq
    rw [sd]; refine mrc xK.ne' ?_; simp only [add_mul, sub_mul, dc0 _ xK.ne']; ring
  rw [v9]; apply f2e
  · exact (cos_add_int_mul_two_pi _ q).symm
  · exact (sin_add_int_mul_two_pi _ q).symm
private lemma wN {p : ℕ} (hp : 3 ≤ p) {u : Euc 2} (hu : ‖u‖ = 1) {d : ℝ}
    (xJ : ∀ k : Fin p, inner ℝ u (wE p k) ≤ d)
    {k1 k2 : Fin p} (xF : k1 ≠ k2)
    (h1 : inner ℝ u (wE p k1) = d) (h2 : inner ℝ u (wE p k2) = d) :
    ∃ i : Fin p, u = wG p i ∧ d = w5 p := by
  obtain ⟨xK, _, _, xM, _, _, _, _, _, _⟩ := w9 hp; obtain ⟨t, rfl⟩ := wD hu
  let a1 : ℝ := 2 * pi * (k1.1 : ℝ) / (p : ℝ); let a2 : ℝ := 2 * pi * (k2.1 : ℝ) / (p : ℝ)
  let n0 : ℤ := Int.floor ((t - a1 + pi) / (2 * pi)); let r : ℝ := t - a1 - (n0 : ℝ) * (2 * pi)
  have bI : 0 < 2 * pi := p2p; have hr_lo : -pi ≤ r := by
    have := Int.floor_le ((t - a1 + pi) / (2 * pi))
    rw [le_div_iff₀ bI] at this; dsimp only [r, n0]; linarith only [this]
  have bB : r < pi := by
    have := Int.lt_floor_add_one ((t - a1 + pi) / (2 * pi))
    rw [div_lt_iff₀ bI] at this; dsimp only [r, n0]; linarith only [this]
  have fS : ∀ k : Fin p, cos (r - 2 * pi * ((k.1 : ℝ) - (k1.1 : ℝ)) / (p : ℝ)) =
      cos (t - 2 * pi * (k.1 : ℝ) / (p : ℝ)) := fun k => by
    have he : t - 2 * pi * (k.1 : ℝ) / (p : ℝ) =
        (r - 2 * pi * ((k.1 : ℝ) - (k1.1 : ℝ)) / (p : ℝ)) + (n0 : ℝ) * (2 * pi) := by
      dsimp [r, a1]; ring
    rw [he, cos_add_int_mul_two_pi]
  have jP : ∀ k : Fin p,
      cos (r - 2 * pi * ((k.1 : ℝ) - (k1.1 : ℝ)) / (p : ℝ)) ≤ cos r := fun k => by
    rw [fS, show cos r = cos (t - a1) by
      simpa [sub_self] using fS k1]
    have hk := xJ k; rw [← h1] at hk
    simp only [wE, isr, w8] at hk; exact le_of_mul_le_mul_left hk (ivp xM)
  have eT : cos (r - 2 * pi * ((k2.1 : ℝ) - (k1.1 : ℝ)) / (p : ℝ)) = cos r := by
    rw [fS, show cos r = cos (t - a1) by simpa [sub_self] using fS k1]
    have he := h2.trans h1.symm; simp only [wE, isr, w8] at he; exact mlc (inv_ne_zero xM.ne') he
  let kp : Fin p := ⟨(k1.1 + 1) % p, nml _ k1.pos⟩
  let km : Fin p := ⟨(k1.1 + p - 1) % p, nml _ k1.pos⟩
  have vo : cos (r - 2 * pi / (p : ℝ)) ≤ cos r := by
    have h := jP kp; by_cases xE : k1.1 + 1 < p
    · have : (kp.1 : ℝ) = (k1.1 : ℝ) + 1 := by dsimp [kp]; rw [nme xE]; push_cast; rfl
      rwa [this, show 2 * pi * ((k1.1 : ℝ) + 1 - (k1.1 : ℝ)) / (p : ℝ) =
        2 * pi / (p : ℝ) by ring] at h
    · have hkp : (kp.1 : ℝ) = 0 := by
        dsimp [kp]; rw [show k1.1 + 1 = p by omega, mod_self, cast_zero]
      have yk : (k1.1 : ℝ) = (p : ℝ) - 1 := by
        linarith only [show (k1.1 : ℝ) + 1 = p by exact_mod_cast (show k1.1 + 1 = p by omega)]
      rwa [hkp, yk, show r - 2 * pi * (0 - ((p : ℝ) - 1)) / (p : ℝ) =
        (r - 2 * pi / (p : ℝ)) + 2 * pi by
          refine mrc xK.ne' ?_; simp only [sub_mul, add_mul, dc0 _ xK.ne']; ring,
        cos_add_two_pi] at h
  have vD : cos (r + 2 * pi / (p : ℝ)) ≤ cos r := by
    have h := jP km; by_cases h0 : k1.1 = 0
    · have vV : (km.1 : ℝ) = (p : ℝ) - 1 := by
        dsimp [km]; rw [h0, zero_add, nme, cast_sub (by omega), cast_one]
      have yk : (k1.1 : ℝ) = 0 := by rw [h0, cast_zero]
      rwa [vV, yk, show r - 2 * pi * ((p : ℝ) - 1 - 0) / (p : ℝ) =
        (r + 2 * pi / (p : ℝ)) - 2 * pi by
          refine mrc xK.ne' ?_; simp only [sub_mul, add_mul, dc0 _ xK.ne']; ring,
        cos_sub_two_pi] at h
    · have vV : (km.1 : ℝ) = (k1.1 : ℝ) - 1 := by
        have : km.1 = k1.1 - 1 := by
          dsimp [km]; rw [show k1.1 + p - 1 = (k1.1 - 1) + p by omega, add_mod_right,
            nme]
        rw [this, cast_sub (by omega), cast_one]
      rwa [vV, show r - 2 * pi * ((k1.1 : ℝ) - 1 - (k1.1 : ℝ)) / (p : ℝ) =
        r + 2 * pi / (p : ℝ) by ring] at h
  have yb : (3 : ℝ) ≤ p := by exact_mod_cast hp
  have c8 : r ≤ pi / (p : ℝ) := by
    by_contra xm
    have hr' : pi / (p : ℝ) < r := lt_of_not_ge xm
    have dw : 2 * pi / (p : ℝ) = 2 * (pi / (p : ℝ)) := by ring
    have ha : |r - 2 * pi / (p : ℝ)| < r := abs_lt.mpr
        ⟨by linarith only [dw, hr'], by linarith only [dw, dvp pps xK]⟩
    have hc := strictAntiOn_cos ⟨abs_nonneg _, by linarith⟩ ⟨by linarith, bB.le⟩ ha
    rw [cos_abs] at hc; linarith
  have bA : -(pi / (p : ℝ)) ≤ r := by
    by_contra xE
    have hr' : r < -(pi / (p : ℝ)) := lt_of_not_ge xE
    have dw : 2 * pi / (p : ℝ) = 2 * (pi / (p : ℝ)) := by ring
    have ha : |r + 2 * pi / (p : ℝ)| < -r := abs_lt.mpr
        ⟨by linarith only [dw, dvp pps xK], by linarith only [dw, hr']⟩
    have qP := strictAntiOn_cos ⟨abs_nonneg _, by linarith⟩ ⟨by linarith, by linarith⟩ ha
    rw [cos_abs, cng] at qP; linarith
  have te : r = pi / (p : ℝ) ∨ r = -(pi / (p : ℝ)) := by
    by_contra i8
    have hr_s1 : r < pi / (p : ℝ) := lt_of_le_of_ne c8 (fun h => i8 (Or.inl h))
    have hr_s2 : -(pi / (p : ℝ)) < r := lt_of_le_of_ne bA (fun h => i8 (Or.inr h.symm))
    let m : ℕ := (k2.1 + p - k1.1) % p; have g8 : 1 ≤ m := by
      by_contra h0; have g9 : m = 0 := by omega
      have ef : p ∣ k2.1 + p - k1.1 := Nat.dvd_of_mod_eq_zero g9; exact xF (fex (by
        rcases ef with ⟨c, hc⟩
        have yf : c = 1 := by
          rcases c with _ | _ | c
          · simp at hc; omega
          · rfl
          · have fx : p + p ≤ p * (c + 1 + 1) := by
              rw [← Nat.mul_two]; exact Nat.mul_le_mul_left p (by omega)
            have := k1.2; have := k2.2; omega
        rw [yf, mul_one] at hc; omega))
    have bY : m ≤ p - 1 := by
      have := nml (k2.1 + p - k1.1) (show 0 < p by omega); omega
    have sr : (1 : ℝ) ≤ m := by exact_mod_cast g8
    have bT : (m : ℝ) ≤ (p : ℝ) - 1 := by
      simpa [cast_sub (show 1 ≤ p by omega)] using
        (show (m : ℝ) ≤ ((p - 1 : ℕ) : ℝ) by exact_mod_cast bY)
    have et : cos (2 * pi * (m : ℝ) / (p : ℝ) - r) = cos r := by
      rw [← eT, ← cng (2 * pi * (m : ℝ) / (p : ℝ) - r)]
      let q : ℤ := 1 - (((k2.1 + p - k1.1) / p : ℕ) : ℤ)
      have hq : (m : ℤ) = (k2.1 : ℤ) - (k1.1 : ℤ) + q * (p : ℤ) := by
        have ec : p * ((k2.1 + p - k1.1) / p) + m = k2.1 + p - k1.1 :=
          Nat.div_add_mod (k2.1 + p - k1.1) p
        have h1' : ((k2.1 + p - k1.1 : ℕ) : ℤ) = (k2.1 : ℤ) + (p : ℤ) - (k1.1 : ℤ) := by
          rw [cast_sub (by omega), cast_add]
        have h2' : ((p * ((k2.1 + p - k1.1) / p) + m : ℕ) : ℤ) =
            ((k2.1 + p - k1.1 : ℕ) : ℤ) := cga Nat.cast ec
        push_cast at h2'; dsimp [q]; linarith
      have sd : (m : ℝ) = (k2.1 : ℝ) - (k1.1 : ℝ) + (q : ℝ) * (p : ℝ) := by exact_mod_cast hq
      rw [show -(2 * pi * (m : ℝ) / (p : ℝ) - r) =
        (r - 2 * pi * ((k2.1 : ℝ) - (k1.1 : ℝ)) / (p : ℝ)) + (-q : ℤ) * (2 * pi) by
          rw [sd]; push_cast; refine mrc xK.ne' ?_;
            simp only [sub_mul, add_mul, neg_mul, dc0 _ xK.ne']; ring,
      cos_add_int_mul_two_pi]
    have qP := wB (abs_nonneg r) (by
          rcases le_total 0 r with yV | yV
          · rw [an0 yV]; rw [lt_sub_iff_add_lt]
            calc r + r < 2 * (pi / (p : ℝ)) := by linarith
              _ ≤ 2 * pi * (m : ℝ) / (p : ℝ) := by
                rw [show 2 * (pi / (p : ℝ)) = 2 * pi * 1 / (p : ℝ) by ring]
                exact dnr (mll sr p2p.le) xK.le
          · rw [abs_of_nonpos yV]
            linarith only [yV, dvp (mul_pos p2p (cast_pos.mpr (by omega : 0 < m))) xK]) (by
          rcases le_total 0 r with yV | yV
          · rw [an0 yV]
            have : 2 * pi * (m : ℝ) / (p : ℝ) ≤ 2 * pi - 2 * (pi / (p : ℝ)) := by
              rw [show 2 * pi - 2 * (pi / (p : ℝ)) = 2 * pi * ((p : ℝ) - 1) / (p : ℝ) by
          refine mrc xK.ne' ?_; simp only [sub_mul, mul_div_assoc', dc0 _ xK.ne']; ring]
              exact dnr (mll bT p2p.le) xK.le
            linarith [dvp pps xK]
          · rw [abs_of_nonpos yV]
            have : 2 * pi * (m : ℝ) / (p : ℝ) ≤ 2 * pi - 2 * (pi / (p : ℝ)) := by
              rw [show 2 * pi - 2 * (pi / (p : ℝ)) = 2 * pi * ((p : ℝ) - 1) / (p : ℝ) by
          refine mrc xK.ne' ?_; simp only [sub_mul, mul_div_assoc', dc0 _ xK.ne']; ring]
              exact dnr (mll bT p2p.le) xK.le
            linarith)
    rw [cos_abs, et] at qP; exact qP.false
  have ti : ∀ x : ℝ, ∀ z : ℤ, w6 (x + (z : ℝ) * (2 * pi)) = w6 x := fun x z => by
    exact f2e (cos_add_int_mul_two_pi _ _) (sin_add_int_mul_two_pi _ _)
  rcases te with hrp | hrm
  · refine ⟨k1, ?_, ?_⟩
    · have ht : t = (2 * (k1.1 : ℝ) + 1) * pi / (p : ℝ) + (n0 : ℝ) * (2 * pi) := by
        dsimp only [r, a1] at hrp; rw [show (2 * (k1.1 : ℝ) + 1) * pi / (p : ℝ) =
          2 * pi * (k1.1 : ℝ) / (p : ℝ) + pi / (p : ℝ) by ring]; linarith only [hrp]
      rw [ht, ti]; rfl
    · have vN : w6 t = wG p k1 := by
        rw [show t = (2 * (k1.1 : ℝ) + 1) * pi / (p : ℝ) + (n0 : ℝ) * (2 * pi) by
          dsimp only [r, a1] at hrp; rw [show (2 * (k1.1 : ℝ) + 1) * pi / (p : ℝ) =
            2 * pi * (k1.1 : ℝ) / (p : ℝ) + pi / (p : ℝ) by ring]; linarith only [hrp],
          ti]; rfl
      rw [← h1, vN]; exact (wI hp k1 k1).2.mpr (Or.inl rfl)
  · refine ⟨km, ?_, ?_⟩
    · by_cases h0 : k1.1 = 0
      · have vV : (km.1 : ℝ) = (p : ℝ) - 1 := by
          dsimp [km]; rw [h0, zero_add, nme, cast_sub (by omega), cast_one]
        have tR : a1 = 0 := by dsimp only [a1]; rw [h0, cast_zero, mul_zero, zero_div]
        have ht : t = (2 * (km.1 : ℝ) + 1) * pi / (p : ℝ) + (((n0 - 1 : ℤ) : ℝ)) * (2 * pi) := by
          rw [vV, Int.cast_sub, Int.cast_one]; dsimp only [r] at hrm; rw [tR, sub_zero] at hrm
          rw [show (2 * ((p : ℝ) - 1) + 1) * pi / (p : ℝ) = 2 * pi - pi / (p : ℝ) by
            rw [div_eq_iff xK.ne', sub_mul, div_mul_cancel₀ _ xK.ne']; ring]; linarith only [hrm]
        rw [ht, ti]; rfl
      · have vV : (km.1 : ℝ) = (k1.1 : ℝ) - 1 := by
          have : km.1 = k1.1 - 1 := by
            dsimp [km]; rw [show k1.1 + p - 1 = (k1.1 - 1) + p by omega, add_mod_right,
              nme]
          rw [this, cast_sub (by omega), cast_one]
        have ht : t = (2 * (km.1 : ℝ) + 1) * pi / (p : ℝ) + (n0 : ℝ) * (2 * pi) := by
          rw [vV]; dsimp only [r, a1] at hrm
          rw [show (2 * ((k1.1 : ℝ) - 1) + 1) * pi / (p : ℝ) =
            2 * pi * (k1.1 : ℝ) / (p : ℝ) - pi / (p : ℝ) by ring]; linarith only [hrm]
        rw [ht, ti]; rfl
    · have vN : w6 t = wG p km := by
        by_cases h0 : k1.1 = 0
        · have vV : (km.1 : ℝ) = (p : ℝ) - 1 := by
            dsimp [km]; rw [h0, zero_add, nme, cast_sub (by omega), cast_one]
          rw [show t = (2 * (km.1 : ℝ) + 1) * pi / (p : ℝ) + (((n0 - 1 : ℤ) : ℝ)) * (2 * pi) by
              rw [vV, Int.cast_sub, Int.cast_one]; dsimp only [r, a1] at hrm
              rw [h0, cast_zero, mul_zero, zero_div, sub_zero] at hrm
              rw [show (2 * ((p : ℝ) - 1) + 1) * pi / (p : ℝ) = 2 * pi - pi / (p : ℝ) by
                rw [div_eq_iff xK.ne', sub_mul, div_mul_cancel₀ _ xK.ne']; ring]
              linarith only [hrm], ti]; rfl
        · have vV : (km.1 : ℝ) = (k1.1 : ℝ) - 1 := by
            have : km.1 = k1.1 - 1 := by
              dsimp [km]; rw [show k1.1 + p - 1 = (k1.1 - 1) + p by omega, add_mod_right,
                nme]
            rw [this, cast_sub (by omega)]; simp
          rw [show t = (2 * (km.1 : ℝ) + 1) * pi / (p : ℝ) + (n0 : ℝ) * (2 * pi) by
            rw [vV]; dsimp [r, a1] at hrm; rw [show (2 * ((k1.1 : ℝ) - 1) + 1) * pi / (p : ℝ) =
              2 * pi * (k1.1 : ℝ) / (p : ℝ) - pi / (p : ℝ) by ring]; linarith,
            ti]; rfl
      rw [← h1, vN]; refine (wI hp km k1).2.mpr (Or.inr ?_); dsimp [km]; by_cases h0 : k1.1 = 0
      · rw [h0, zero_add, nme (show p - 1 < p by omega), show p - 1 + 1 = p by omega, mod_self]
      · rw [show k1.1 + p - 1 = (k1.1 - 1) + p by omega, add_mod_right,
          nme (show k1.1 - 1 < p by omega), show k1.1 - 1 + 1 = k1.1 by omega, nme k1.2]
private lemma wO {p : ℕ} (hp : 3 ≤ p) : uX 2 (wF p) ∧ CC (wF p) 0 ∧
    (∀ u d, FQ (wF p) 0 u d ↔ ∃ i : Fin p, u = wG p i ∧ d = w5 p) := by
  classical
  obtain ⟨xK, _, _, xM, _, _, _, _, _, _⟩ := w9 hp
  have xY : ∀ v, v ∈ wF p ↔ ∃ k : Fin p, wE p k = v := fun _ => by
    rw [wF, Set.Finite.mem_toFinset, Set.mem_range]
  have gJ : Function.Injective (wE p) := fun _ _ h =>
    wC (smul_right_injective _ (inv_ne_zero xM.ne') h)
  have fR : ∀ i : Fin p,
      let Fi : Finset (Euc 2) := {wE p i, wE p ⟨(i.1 + 1) % p, nml _ i.pos⟩}
      FQ (wF p) 0 (wG p i) (w5 p) ∧ (∀ v, (v ∈ wF p ∧ inner ℝ (wG p i) v = w5 p) ↔ v ∈ Fi) := by
    intro i Fi; let i1 : Fin p := ⟨(i.1 + 1) % p, nml _ i.pos⟩
    have vK : ∀ v, (v ∈ wF p ∧ inner ℝ (wG p i) v = w5 p) ↔ v ∈ Fi := fun v => by
      simp only [Fi, fmi, mem_singleton]; exact ⟨fun ⟨hv, he⟩ => by
          obtain ⟨k, rfl⟩ := (xY v).mp hv
          exact ((wI hp i k).2.mp he).imp (cga _) (fun hm => cga _ (fex hm)),
        by rintro (rfl | rfl)
           · exact ⟨(xY _).mpr ⟨i, rfl⟩, (wI hp i i).2.mpr (Or.inl rfl)⟩
           · exact ⟨(xY _).mpr ⟨i1, rfl⟩, (wI hp i i1).2.mpr (Or.inr rfl)⟩⟩
    have xF : wE p i ≠ wE p i1 := fun he => by
      have := wJ hp i; rw [← he, dist_self] at this; exact two_ne_zero this.symm
    exact ⟨⟨Fi, w7 _, fun v hv => by
      obtain ⟨k, rfl⟩ := (xY v).mp hv; rw [sub_zero]; exact (wI hp i k).1,
      fun v => by simpa using (vK v).symm, by rw [uV xF]⟩, vK⟩
  have gC : ∀ u d, FQ (wF p) 0 u d ↔ ∃ i : Fin p, u = wG p i ∧ d = w5 p := fun u d =>
    ⟨fun ⟨F, hu, xJ, hF, hFd⟩ => by
      obtain ⟨x, hx⟩ := mA (F := F) (by linarith only [hFd])
      obtain ⟨y, hy, hyx⟩ := m9 (F := F) (v0 := x) (by linarith only [hFd])
      obtain ⟨k1, rfl⟩ := (xY x).mp ((hF x).mp hx).1; obtain ⟨k2, rfl⟩ := (xY y).mp ((hF y).mp hy).1
      exact wN hp hu (fun k => by simpa only [sub_zero] using xJ _ ((xY _).mpr ⟨k, rfl⟩))
        (fun h => hyx (cga _ h.symm))
        (by simpa only [sub_zero] using ((hF _).mp hx).2)
        (by simpa only [sub_zero] using ((hF _).mp hy).2),
     fun ⟨i, hi, hd⟩ => hi ▸ hd ▸ (fR i).1⟩
  have xL : finrank ℝ (affineSpan ℝ (wF p : Set (Euc 2))).direction = 2 := by
    have xJ : finrank ℝ (affineSpan ℝ (wF p : Set (Euc 2))).direction ≤ 2 := by
      exact (finrank_le _).trans_eq fef
    by_contra vL
    have h1 : finrank ℝ (affineSpan ℝ (wF p : Set (Euc 2))).direction ≤ 1 := by omega
    obtain ⟨w, hw, hwo⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
      (mt (Submodule.orthogonal_eq_bot_iff
        (K := (affineSpan ℝ (wF p : Set (Euc 2))).direction)).mp fun yI =>
        vL (by rw [yI, finrank_top, fef]))
    let u : Euc 2 := ‖w‖⁻¹ • w; have gj : ‖u‖ = 1 := by
      rw [nsm, rna, abs_inv, abs_norm, ic0 (norm_ne_zero_iff.mpr hwo)]
    have hc : ∀ k : Fin p, inner ℝ u (wE p k) = inner ℝ u (wE p ⟨0, by omega⟩) := fun k => by
        have hm := vmd (sas (wF p : Set (Euc 2)) ((xY _).mpr ⟨k, rfl⟩))
          (sas _ ((xY _).mpr ⟨⟨0, by omega⟩, rfl⟩))
        have h0 : inner ℝ w (wE p k - wE p ⟨0, by omega⟩) = 0 :=
          by rw [ric]; exact (mem_orthogonal _ w).mp hw _ hm
        have : inner ℝ u (wE p k - wE p ⟨0, by omega⟩) = 0 := by rw [isl, h0, mul_zero]
        rwa [sbr, sub_eq_zero] at this
    obtain ⟨i, hi, hd⟩ := wN hp gj (fun k => (hc k).le)
      (show (⟨0, by omega⟩ : Fin p) ≠ ⟨1, by omega⟩ by simp) (hc _) (hc _)
    have wa : ∀ k : Fin p, k = i ∨ k.1 = (i.1 + 1) % p := fun k =>
      (wI hp i k).2.mp (by rw [← hi, ← hd, hc k])
    rcases wa ⟨0, by omega⟩ with h0 | h0 <;> rcases wa ⟨1, by omega⟩ with h1' | h1' <;>
      rcases wa ⟨2, by omega⟩ with h2 | h2 <;>
      simp only [ext_iff] at h0 h1' h2 <;> omega
  refine ⟨⟨⟨wE p ⟨0, by omega⟩, (xY _).mpr ⟨_, rfl⟩⟩, xL, ?_, ?_, ?_⟩,
    ⟨(sin (pi / (p : ℝ)))⁻¹, ivp xM, fun v hv => by
      obtain ⟨k, rfl⟩ := (xY v).mp hv; rw [dzr, wE, nsm, w7, mul_one, rna, abs_inv, ap0 xM]⟩, gC⟩
  · intro v hv w hw
    obtain ⟨kv, rfl⟩ := (xY v).mp hv; obtain ⟨kw, rfl⟩ := (xY w).mp hw
    let e := (wK (2 * pi * ((kv.1 + kw.1 : ℕ) : ℝ) / (p : ℝ))).toAffineIsometryEquiv
    refine ⟨e, w3 e (fun x => (wK _).symm_apply_apply x) fun x hx => ?_, ?_⟩
    · obtain ⟨k, rfl⟩ := (xY x).mp hx
      refine (xY _).mpr ⟨⟨(kv.1 + kw.1 + p - k.1) % p, nml _ kv.pos⟩, ?_⟩
      have sY := wM (by omega) (kv.1 + kw.1) k; change _ = wK _ ((sin (pi / (p : ℝ)))⁻¹ • _)
      rw [(wK _).map_smul, sY]; rfl
    · have sY := wM (by omega) (kv.1 + kw.1) kv
      change wK _ ((sin (pi / (p : ℝ)))⁻¹ • _) = wE p kw; rw [(wK _).map_smul, sY, wE]; congr 1
      have : (kv.1 + kw.1 + p - kv.1) % p = kw.1 := by
        rw [show kv.1 + kw.1 + p - kv.1 = kw.1 + p by omega, add_mod_right, nme kw.2]
      simp [this]
  · intro F ⟨u, d, hu, xJ, hF, hFd⟩
    obtain ⟨i, rfl, rfl⟩ := (gC u d).mp ⟨F, hu, fun v hv => by simpa only [sub_zero] using xJ v hv,
        fun v => by simpa only [sub_zero] using hF v, hFd⟩
    have hFi : F = {wE p i, wE p ⟨(i.1 + 1) % p, nml _ i.pos⟩} := by
      ext v; exact (hF v).trans ((fR i).2 v)
    rw [hFi]; exact uZ (wJ hp i)
  · intro _ F ⟨u, d, hu, xJ, hF, hFd⟩ x hx y hy yR
    obtain ⟨i, rfl, rfl⟩ := (gC u d).mp ⟨F, hu, fun v hv => by simpa only [sub_zero] using xJ v hv,
        fun v => by simpa only [sub_zero] using hF v, hFd⟩
    have hx' := ((fR i).2 x).mp ((hF x).mp hx); have hy' := ((fR i).2 y).mp ((hF y).mp hy)
    simp only [fmi, mem_singleton] at hx' hy'
    rcases hx' with rfl | rfl <;> rcases hy' with rfl | rfl
    · exact absurd rfl yR
    · exact wJ hp i
    · rw [dist_comm]; exact wJ hp i
    · exact absurd rfl yR
private noncomputable def wP (b : Bool) : ℝ := if b then 1 else -1
private lemma wPm (b : Bool) : wP b * wP b = 1 := by
  cases b <;> [change (-1 : ℝ) * -1 = 1; change (1 : ℝ) * 1 = 1] <;> ring
private lemma wPs (b : Bool) : wP b ^ 2 = 1 := by rw [sq, wPm]
private lemma wPn {a b : Bool} (h : a ≠ b) : wP a * wP b = -1 := by
  cases a <;> cases b <;> first | exact (h rfl).elim | exact mul_one (-1) | exact one_mul (-1)
private lemma wPi {a b : Bool} (h : wP a * wP b = 1) : a = b := by
  by_contra hn; linarith only [h, wPn hn]
private noncomputable def wQ {n : ℕ} (v : Euc n) (t : ℝ) : Euc (n + 1) := toLp 2 (snoc v.ofLp t)
private lemma wQa {n : ℕ} (u v : Euc n) (a b : ℝ) : wQ (u + v) (a + b) = wQ u a + wQ v b := by
  ext r; refine lastCases ?_ (fun _ => ?_) r <;>
    simp only [wQ, PiLp.add_apply, snoc_last, snoc_castSucc]
private lemma wQb {n : ℕ} (u v : Euc n) (a b : ℝ) : wQ (u - v) (a - b) = wQ u a - wQ v b := by
  ext r; refine lastCases ?_ (fun _ => ?_) r <;>
    simp only [wQ, PiLp.sub_apply, snoc_last, snoc_castSucc]
private lemma wQs {n : ℕ} (c : ℝ) (u : Euc n) (a : ℝ) : wQ (c • u) (c * a) = c • wQ u a := by
  ext r; refine lastCases ?_ (fun _ => ?_) r <;>
    simp only [wQ, PiLp.smul_apply, snoc_last, snoc_castSucc, smul_eq_mul]
private lemma wQz {n : ℕ} : wQ (0 : Euc n) 0 = 0 := by
  ext r; refine lastCases ?_ (fun _ => ?_) r <;>
    simp only [wQ, PiLp.zero_apply, snoc_last, snoc_castSucc]
private lemma wQh {n : ℕ} (u : Euc (n + 1)) :
    u = wQ (toLp 2 fun j : Fin n => u.ofLp j.castSucc) (u.ofLp (last n)) := by
  ext r; refine lastCases ?_ (fun _ => ?_) r <;> simp only [wQ, snoc_last, snoc_castSucc]
private lemma wR {n : ℕ} (v1 v2 : Euc n) (t1 t2 : ℝ) :
    inner ℝ (wQ v1 t1) (wQ v2 t2) = inner ℝ v1 v2 + t1 * t2 := by
  simp [wQ, PiLp.inner_apply, Fin.sum_univ_castSucc, mul_comm]
private lemma wS {n : ℕ} (v : Euc n) (t : ℝ) : ‖wQ v t‖ ^ 2 = ‖v‖ ^ 2 + t ^ 2 := by
  rw [← ris, wR, ris, sq t]
private noncomputable def wT {n : ℕ} : Euc n →ₗᵢ[ℝ] Euc (n + 1) :=
  { toLinearMap :=
      { toFun := fun v => wQ v 0
        map_add' := fun x y => by simpa only [add_zero] using wQa x y 0 0
        map_smul' := fun c x => by simpa only [mul_zero, RingHom.id_apply] using wQs c x 0 },
    norm_map' := fun v => (sq_eq_sq₀ (n0n _) (n0n _)).mp
      (by change ‖wQ v 0‖ ^ 2 = ‖v‖ ^ 2; rw [wS]; ring) }
private noncomputable def wU {n : ℕ} (V : Finset (Euc n)) : Finset (Euc (n + 1)) :=
  V.biUnion fun v => {wQ v 1, wQ v (-1)}
private lemma wV {n : ℕ} {V : Finset (Euc n)} {w : Euc (n + 1)} :
    w ∈ wU V ↔ ∃ v ∈ V, ∃ b : Bool, w = wQ v (wP b) := by
  simp [wU, wP, Bool.exists_bool, or_comm]
private lemma wW {m : ℕ} {V : Finset (Euc (m + 2))}
    (y4 : finrank ℝ (affineSpan ℝ (V : Set (Euc (m + 2)))).direction = m + 2)
    (u : Euc (m + 3)) (d : ℝ) :
    FQ (wU V) 0 u d ↔ (∃ u0 d0, FQ V 0 u0 d0 ∧ u = wQ u0 0 ∧ d = d0) ∨
      (∃ b : Bool, u = wQ 0 (wP b) ∧ d = 1) := by
  classical
  constructor
  · rintro ⟨F, hu, xJ, hF, hFd⟩
    let uh : Euc (m + 2) := toLp 2 fun j : Fin (m + 2) => u.ofLp j.castSucc
    let ut : ℝ := u.ofLp (last (m + 2)); have vN : u = wQ uh ut := wQh u
    have jF : ‖uh‖ ^ 2 + ut ^ 2 = 1 := by have := cga (· ^ 2) hu; rwa [vN, wS, one_pow] at this
    by_cases hut : ut = 0
    · left
      have cZ : ‖uh‖ = 1 := (sq_eq_one_iff.mp (by rw [hut] at jF; linarith only [jF])).resolve_right
        (by linarith only [n0n uh])
      let F0 := V.filter (fun v => inner ℝ uh (v - 0) = d)
      refine ⟨uh, d, ⟨F0, cZ, fun v hv => by
        simpa [vN, wR, hut] using xJ _ (wV.mpr ⟨v, hv, true, rfl⟩),
        fun _ => mem_filter, ?_⟩, by rw [vN, hut], rfl⟩
      have yc := fmo (m7 (S := (F0 : Set (Euc (m + 2))))
        (u := uh) (c := 0) (d := d) (fun _ hv => (fmp hv).2))
      rw [m8 (un0 cZ)] at yc; let l2 : Euc 1 →ₗ[ℝ] Euc (m + 3) :=
        { toFun := fun b => wQ 0 (b.ofLp 0), map_add' := fun x y => by
            simpa only [add_zero, PiLp.add_apply] using wQa 0 0 (x.ofLp 0) (y.ofLp 0),
          map_smul' := fun c x => by
            simpa only [smul_zero, RingHom.id_apply, PiLp.smul_apply, smul_eq_mul]
              using wQs c 0 (x.ofLp 0) }
      let B : Finset (Euc 1) := {single 0 1, single 0 (-1)}
      have hs := w4 (A := F0) (B := B) (F := F) wT.toLinearMap l2 fun w hw => by
        obtain ⟨hwP, xG⟩ := (hF w).mp hw; obtain ⟨a, ha, b, rfl⟩ := wV.mp hwP
        simp only [sub_zero, vN, wR, hut, zero_mul, add_zero] at xG
        refine ⟨a, fmr ⟨ha, by simpa⟩, single 0 (wP b),
          by cases b <;> simp only [B, wP, ↓reduceIte, Bool.false_eq_true, fmi,
            Finset.mem_singleton, true_or, or_true], ?_⟩
        change _ = wQ a 0 + wQ 0 _
        rw [← wQa, add_zero, zero_add, PiLp.single_apply, if_pos rfl]
      have hB1 : finrank ℝ (affineSpan ℝ (B : Set (Euc 1))).direction ≤ 1 :=
        (finrank_le _).trans_eq fef
      refine cga (· + 1) (le_antisymm yc (Nat.le_of_add_le_add_right (b := 1) ?_))
      exact (Nat.succ.inj hFd).symm.trans_le (hs.trans (add_le_add le_rfl hB1))
    · right
      let s0 : Bool := if 0 < ut then true else false
      have rN : ∀ w ∈ F, ∃ v ∈ V, w = wQ v (wP s0) ∧ inner ℝ uh v = d - ut * wP s0 := fun w hw => by
        obtain ⟨hwP, xG⟩ := (hF w).mp hw; obtain ⟨v, hv, b, rfl⟩ := wV.mp hwP
        rw [sub_zero, vN, wR] at xG; have hb : b = s0 := by
          by_contra vk
          have h2 := xJ _ (wV.mpr ⟨v, hv, s0, rfl⟩)
          rw [sub_zero, vN, wR] at h2; dsimp [s0, wP] at vk xG h2
          by_cases hp : 0 < ut <;> cases b <;> simp [hp] at vk xG h2
          · linarith
          · linarith [lt_of_le_of_ne (not_lt.mp hp) hut]
        subst hb; exact ⟨v, hv, rfl, by linarith⟩
      have n3 : uh = 0 := by
        by_contra hne'
        have hsub : (affineSpan ℝ (F : Set (Euc (m + 3)))).direction ≤
            (span ℝ ({wQ uh 0, wQ 0 1} : Set (Euc (m + 3))))ᗮ := by
          rw [das, vectorSpan, span_le]; rintro _ ⟨x, hx, y, hy, rfl⟩
          obtain ⟨vx, _, rfl, hix⟩ := rN x hx; obtain ⟨vy, _, rfl, hiy⟩ := rN y hy
          rw [SetLike.mem_coe, mem_orthogonal]; intro z hz
          rcases Submodule.mem_span_pair.mp hz with ⟨a, b, rfl⟩
          have hd' : wQ vx (wP s0) - wQ vy (wP s0) = wQ (vx - vy) 0 :=
            (sub_self (wP s0) ▸ wQb vx vy (wP s0) (wP s0)).symm
          change inner ℝ _ (wQ vx (wP s0) - wQ vy (wP s0)) = 0
          rw [hd', ial, isl, isl, wR, wR, sbr, hix, hiy, izl]; ring
        have nS : LinearIndependent ℝ ![wQ uh 0, wQ (0 : Euc (m + 2)) 1] := by
          rw [Fintype.linearIndependent_iff]; intro g hg r; rw [fu2] at hg; have h1 : g 1 = 0 := by
            simpa [wQ] using cga (fun z : Euc (m + 3) => z.ofLp (last (m + 2))) hg
          rw [h1, zero_smul, add_zero] at hg; have h0 : g 0 = 0 := by
            by_contra h0; exact hne' (by
              have := smul_right_injective _ h0 (hg.trans (smul_zero (g 0)).symm)
              ext j; simpa [wQ] using cga (fun z : Euc (m + 3) => z.ofLp j.castSucc) this)
          rcases r with ⟨_ | _ | _, _⟩ <;> [assumption; assumption; omega]
        have gD := fao (span ℝ (Set.range ![wQ uh 0, wQ (0 : Euc (m + 2)) 1]))
        have sW : Set.range ![wQ uh 0, wQ (0 : Euc (m + 2)) 1] =
            ({wQ uh 0, wQ 0 1} : Set (Euc (m + 3))) := by
          ext z; constructor
          · rintro ⟨⟨_ | _ | _, _⟩, rfl⟩ <;> first | omega | simp
          · rintro (rfl | rfl); exacts [⟨0, rfl⟩, ⟨1, rfl⟩]
        rw [finrank_span_eq_card nS, card_fin, fef, sW] at gD; linarith [fmo hsub]
      rw [n3, norm_zero] at jF; have qbs : ut = wP s0 := by
        dsimp [s0, wP]
        rcases sq_eq_one_iff.mp (by linarith only [jF] : ut ^ 2 = 1) with h1 | h1 <;>
          rw [h1] <;> norm_num
      obtain ⟨w, hw⟩ := mA (F := F) (by linarith only [hFd]); obtain ⟨_, _, _, hi⟩ := rN w hw
      rw [n3, izl, qbs] at hi; exact ⟨s0, by rw [vN, n3, qbs], by
          have := wPm s0; linarith⟩
  · rintro (⟨u0, _, ⟨F0, yS, gt, hF0, hF0d⟩, rfl, rfl⟩ | ⟨b, rfl, rfl⟩)
    · have nL : ‖wQ u0 0‖ = 1 := (sq_eq_one_iff.mp (by rw [wS, yS]; ring)).resolve_right
          (by linarith only [n0n (wQ u0 0)])
      refine ⟨wU F0, nL, fun w hw => by
          obtain ⟨v, hv, _, rfl⟩ := wV.mp hw; simpa [wR] using gt v hv,
        fun w => by
          simp only [wV, sub_zero]; exact ⟨fun ⟨v, hv, s, hw⟩ => ⟨⟨v, ((hF0 v).mp hv).1, s, hw⟩, by
              rw [hw, wR, zero_mul, add_zero]; simpa only [sub_zero] using ((hF0 v).mp hv).2⟩,
            fun ⟨⟨v, hv, s, hw⟩, he⟩ => ⟨v, (hF0 v).mpr ⟨hv, by
              simpa [hw, wR] using he⟩, s, hw⟩⟩, ?_⟩
      obtain ⟨v0, xW⟩ := mA (F := F0) (by linarith)
      have yc := fmo (m7 (S := (wU F0 : Set (Euc (m + 3)))) (u := wQ u0 0) (c := 0) (d := d)
        (fun w hw => by
          obtain ⟨v, hv, _, rfl⟩ := wV.mp hw; simpa [wR] using ((hF0 v).mp hv).2))
      rw [m8 (un0 nL)] at yc
      let D0 := (affineSpan ℝ (F0 : Set (Euc (m + 2)))).direction; let el : Euc (m + 3) := wQ 0 2
      have hsub : D0.map wT.toLinearMap ⊔ span ℝ {el} ≤
          (affineSpan ℝ (wU F0 : Set (Euc (m + 3)))).direction := sup_le
        (by
            rintro _ ⟨z, hz, rfl⟩; dsimp [D0] at hz; rw [das] at hz
            refine span_induction (fun _ ⟨x, hx, y, hy, he⟩ => by
              rw [← he]; have := vmd (sas (wU F0 : Set (Euc (m + 3))) (wV.mpr ⟨x, hx, true, rfl⟩))
                (sas _ (wV.mpr ⟨y, hy, true, rfl⟩))
              dsimp only; rwa [vsub_eq_sub, show wQ x (wP true) - wQ y (wP true) = wT (x - y) by
                change _ = wQ (x - y) 0; rw [← wQb, sub_self]] at this)
              (by rw [map_zero]; exact Submodule.zero_mem _)
              (fun _ _ _ _ a b => by rw [map_add]; exact add_mem _ a b)
              (fun t _ _ h1 => by rw [map_smul]; exact smul_mem _ t h1) hz)
        (by
            rw [span_le, Set.singleton_subset_iff]
            have := vmd (sas (wU F0 : Set (Euc (m + 3))) (wV.mpr ⟨v0, xW, true, rfl⟩))
              (sas _ (wV.mpr ⟨v0, xW, false, rfl⟩))
            have heq' : el = wQ v0 (wP true) -ᵥ wQ v0 (wP false) := by
              ext r; refine lastCases ?_ (fun _ => ?_) r <;> simp [el, wQ, wP]
              norm_num
            rw [heq']; exact this)
      have ee : Disjoint (D0.map wT.toLinearMap) (span ℝ {el}) := by
        rw [Submodule.disjoint_def]; rintro _ ⟨z, _, rfl⟩ xM
        obtain ⟨t, ht⟩ := mem_span_singleton.mp xM; have nO : t = 0 := by
          have := cga (fun w : Euc (m + 3) => w.ofLp (last (m + 2))) ht
          simpa [wT, el, wQ] using this
        rw [← ht, nO, zero_smul]
      have h1 := fmo hsub
      have h2 := finrank_sup_add_finrank_inf_eq (D0.map wT.toLinearMap) (span ℝ {el})
      rw [ee.eq_bot, finrank_bot, add_zero, uT wT.injective, finrank_span_singleton (fun hz => by
          have := cga (fun w : Euc (m + 3) => w.ofLp (last (m + 2))) hz
          simp [el, wQ] at this)] at h2
      have h3 := (h2.trans (cga (· + 1) (Nat.succ.inj hF0d))).symm.trans_le h1
      exact cga (· + 1) (le_antisymm yc h3)
    · let Fb := V.image (fun v => wQ v (wP b))
      have fW : wP b ^ 2 = 1 := wPs b; have nL : ‖wQ (0 : Euc (m + 2)) (wP b)‖ = 1 :=
        (sq_eq_one_iff.mp (by rw [wS, norm_zero, fW]; ring)).resolve_right
          (by linarith only [n0n (wQ (0 : Euc (m + 2)) (wP b))])
      refine ⟨Fb, nL, fun w hw => by
          obtain ⟨_, _, s, rfl⟩ := wV.mp hw; rw [sub_zero, wR, izl, zero_add]
          exact if h : b = s then h ▸ (wPm b).le else by linarith only [wPn h],
        fun w => by
          simp only [Fb, mem_image, wV, sub_zero]
          exact ⟨fun ⟨v, hv, hw⟩ => ⟨⟨v, hv, b, hw.symm⟩, by
              rw [← hw, wR, izl, zero_add, ← sq, fW]⟩,
            fun ⟨⟨v, hv, s, hw⟩, he⟩ => ⟨v, hv, by
              rw [hw, wR, izl, zero_add] at he; have : s = b := (wPi he).symm; rw [hw, this]⟩⟩, ?_⟩
      have ni : (affineSpan ℝ (Fb : Set (Euc (m + 3)))).direction =
          (affineSpan ℝ (V : Set (Euc (m + 2)))).direction.map wT.toLinearMap := by
        apply le_antisymm
        · rw [das, vectorSpan, span_le]
          rintro _ ⟨_, hx, _, hy, rfl⟩; rcases fip hx with ⟨vx, nJ, rfl⟩
          rcases fip hy with ⟨vy, hvy, rfl⟩
          exact ⟨vx - vy, vmd (sas _ nJ) (sas _ hvy), by
            dsimp [vsub_eq_sub]; change wQ _ 0 = _; rw [← wQb, sub_self]⟩
        · rintro _ ⟨z, hz, rfl⟩; rw [das] at hz
          refine span_induction (fun _ ⟨vx, nJ, vy, hvy, he⟩ => by
            rw [← he]; have := vmd (sas (Fb : Set (Euc (m + 3))) (mem_image_of_mem _ nJ))
              (sas _ (mem_image_of_mem _ hvy))
            dsimp only; rwa [vsub_eq_sub, show wQ vx (wP b) - wQ vy (wP b) = wT (vx - vy) by
              change _ = wQ (vx - vy) 0; rw [← wQb, sub_self]] at this)
            (by rw [map_zero]; exact Submodule.zero_mem _)
            (fun _ _ _ _ a b => by rw [map_add]; exact add_mem _ a b)
            (fun t _ _ h1 => by rw [map_smul]; exact smul_mem _ t h1) hz
      rw [ni, uT wT.injective, y4]
private lemma wX {n1 n2 : ℕ} (f : Euc n1 →ᵃⁱ[ℝ] Euc n2) (S : Set (Euc n1)) :
    (affineSpan ℝ (f '' S)).direction =
      (affineSpan ℝ S).direction.map f.linearIsometry.toLinearMap := by
  rw [das, das, vectorSpan, vectorSpan, Submodule.map_span]
  congr 1; ext z; simp only [Set.mem_image, Set.mem_vsub]
  constructor
  · rintro ⟨_, ⟨a, ha, rfl⟩, _, ⟨b, hb, rfl⟩, rfl⟩
    exact ⟨a -ᵥ b, ⟨a, ha, b, hb, rfl⟩, f.toAffineMap.linearMap_vsub a b⟩
  · rintro ⟨_, ⟨a, ha, b, hb, rfl⟩, rfl⟩
    exact ⟨f a, ⟨a, ha, rfl⟩, f b, ⟨b, hb, rfl⟩, (f.toAffineMap.linearMap_vsub a b).symm⟩
private lemma wY {a b : ℝ} (hb : 0 ≤ b) (h : a ^ 2 < b ^ 2) : a < b := m3 h hb
private lemma wZ : ∀ {n : ℕ} {V W : Finset (Euc n)} (e : Euc n ≃ᵃⁱ[ℝ] Euc n),
    (W : Set (Euc n)) = e '' (V : Set (Euc n)) → uX n V → uX n W
  | 0, V, W, e, hw, hV => by
      have : W = V.image e := Finset.coe_injective (by rw [Finset.coe_image, hw])
      change W.card = 1; rw [this, card_image_of_injective V e.injective]; exact hV
  | 1, V, W, e, hw, ⟨hc, hd⟩ => by
      have hW : W = V.image e := Finset.coe_injective (by rw [Finset.coe_image, hw])
      refine ⟨by rw [hW, card_image_of_injective V e.injective]; exact hc, fun x hx y hy yR => ?_⟩
      rw [hW] at hx hy; rcases fip hx with ⟨a, ha, rfl⟩
      rcases fip hy with ⟨b, hb, rfl⟩
      rw [e.dist_map]; exact hd a ha b hb (fun h => yR (cga e h))
  | k + 2, V, W, e, hw, ⟨⟨v0, xW⟩, xL, gz, gC, y9⟩ => by
      have xY : ∀ x, x ∈ W ↔ e.symm x ∈ V := fun x => by
        rw [← Finset.mem_coe, hw]; exact
          ⟨fun ⟨v, hv, he⟩ => by rw [← he, e.symm_apply_apply]; exact hv,
           fun hx => ⟨e.symm x, hx, e.apply_symm_apply x⟩⟩
      have cC : ∀ F, PF W F → ∃ F0, PF V F0 ∧ (F : Set _) = e '' (F0 : Set _) := by
        classical
        intro F ⟨u, d, hu, xJ, hF, hFd⟩; let u0 := e.linearIsometryEquiv.symm u
        let d0 := d - inner ℝ u (e 0)
        have gu : ∀ v, inner ℝ u (e v) = inner ℝ u0 v + inner ℝ u (e 0) := fun v => by
          rw [show e v = e.linearIsometryEquiv v + e 0 by simpa [vadd_eq_add] using e.map_vadd 0 v,
            iar]; congr 1
          rw [← e.linearIsometryEquiv.inner_map_map u0 v, e.linearIsometryEquiv.apply_symm_apply]
        let F0 := V.filter (fun v => inner ℝ u0 v = d0)
        have xh : (F : Set _) = e '' (F0 : Set _) := by
          ext x; simp only [SetLike.mem_coe, hF, Set.mem_image, mem_filter, F0]
          exact ⟨fun ⟨hx, he⟩ => ⟨e.symm x, ⟨(xY x).mp hx, by
              have := gu (e.symm x); rw [e.apply_symm_apply] at this; dsimp [d0]; linarith⟩,
              e.apply_symm_apply x⟩,
            fun ⟨v, ⟨hv, he⟩, hx⟩ => ⟨hx ▸ (xY (e v)).mpr ((e.symm_apply_apply v).symm ▸ hv), by
              subst hx; rw [gu]; dsimp [d0] at he; linarith⟩⟩
        have ni : (affineSpan ℝ (F : Set (Euc (k + 2)))).direction =
            (affineSpan ℝ (F0 : Set (Euc (k + 2)))).direction.map
              e.toAffineIsometry.linearIsometry.toLinearMap := by
          rw [xh]; exact wX e.toAffineIsometry _
        exact ⟨F0, ⟨u0, d0, by rw [LinearIsometryEquiv.norm_map]; exact hu, fun v hv => by
            have := xJ (e v) ((xY (e v)).mpr ((e.symm_apply_apply v).symm ▸ hv)); rw [gu] at this
            linarith,
          fun _ => mem_filter,
          by rwa [ni, uT e.toAffineIsometry.linearIsometry.injective] at hFd⟩, xh⟩
      refine ⟨⟨e v0, (xY (e v0)).mpr ((e.symm_apply_apply v0).symm ▸ xW)⟩, ?_, ?_, ?_, ?_⟩
      · have ni : (affineSpan ℝ (W : Set (Euc (k + 2)))).direction =
            (affineSpan ℝ (V : Set (Euc (k + 2)))).direction.map
              e.toAffineIsometry.linearIsometry.toLinearMap := by
          rw [hw]; exact wX e.toAffineIsometry _
        rw [ni, uT e.toAffineIsometry.linearIsometry.injective, xL]
      · intro x hx y hy
        obtain ⟨g, hgV, t3⟩ := gz _ ((xY x).mp hx) _ ((xY y).mp hy)
        refine ⟨(e.symm.trans g).trans e, fun z => by
          rw [xY, xY]; simpa using hgV (e.symm z), by simp [t3]⟩
      · intro F hF; obtain ⟨F0, hF0, xh⟩ := cC F hF
        obtain ⟨f, F', hf, hu⟩ := gC F0 hF0
        exact ⟨e.toAffineIsometry.comp f, F', by rw [xh, hf, ← Set.image_comp]; rfl, hu⟩
      · intro hk F hF x hx y hy yR
        obtain ⟨F0, hF0, xh⟩ := cC F hF
        have hx' : x ∈ e '' (F0 : Set (Euc (k + 2))) := xh ▸ Finset.mem_coe.mpr hx
        have hy' : y ∈ e '' (F0 : Set (Euc (k + 2))) := xh ▸ Finset.mem_coe.mpr hy
        rcases hx' with ⟨a, ha, rfl⟩; rcases hy' with ⟨b, hb, rfl⟩
        rw [e.dist_map]; exact y9 hk F0 hF0 a ha b hb (fun h => yR (cga e h))
private noncomputable def z3 {n : ℕ} (e : Euc n ≃ᵃⁱ[ℝ] Euc n) (fl : Bool) :
    Euc (n + 1) ≃ᵃⁱ[ℝ] Euc (n + 1) :=
  let pK : Euc (n + 1) → Euc n := fun x => toLp 2 fun j : Fin n => x.ofLp j.castSucc
  let vO : (Euc n ≃ₗᵢ[ℝ] Euc n) → Euc (n + 1) →ₗ[ℝ] Euc (n + 1) := fun A =>
    { toFun := fun x => wQ (A (pK x)) (wP fl * x.ofLp (last n))
      map_add' := fun x y => by
        ext r; refine lastCases ?_ (fun j => ?_) r
        · simp [wQ]; ring
        · simp only [wQ, PiLp.add_apply, snoc_castSucc]
          change (A (pK x + pK y)).ofLp j = _; rw [map_add]; rfl
      map_smul' := fun t x => by
        ext r; refine lastCases ?_ (fun j => ?_) r
        · simp [wQ]; ring
        · simp only [wQ, PiLp.smul_apply, snoc_castSucc, RingHom.id_apply]
          change (A (t • pK x)).ofLp j = _; rw [map_smul]; rfl }
  have nU : wP fl ^ 2 = 1 := wPs fl; let Leq : Euc (n + 1) ≃ₗᵢ[ℝ] Euc (n + 1) :=
    { toLinearEquiv := LinearEquiv.ofLinearMap (vO e.linearIsometryEquiv)
        (vO e.linearIsometryEquiv.symm)
        (by
            ext x r; refine lastCases ?_ (fun j => ?_) r
            · simp only [comp_apply, vO, coe_mk, AddHom.coe_mk, wQ,
                snoc_last]; linear_combination x.ofLp (last n) * nU
            · simp only [comp_apply, vO, coe_mk, AddHom.coe_mk, wQ, snoc_castSucc]
              exact cga (fun z : Euc n => z.ofLp j)
                ((cga e.linearIsometryEquiv (show pK (wQ _ _) =
                  e.linearIsometryEquiv.symm (pK x) by ext i; simp [pK, wQ])).trans
                  (e.linearIsometryEquiv.apply_symm_apply (pK x))))
        (by
            ext x r; refine lastCases ?_ (fun j => ?_) r
            · simp only [comp_apply, vO, coe_mk, AddHom.coe_mk, wQ,
                snoc_last]; linear_combination x.ofLp (last n) * nU
            · simp only [comp_apply, vO, coe_mk, AddHom.coe_mk, wQ, snoc_castSucc]
              exact cga (fun z : Euc n => z.ofLp j)
                ((cga e.linearIsometryEquiv.symm (show pK (wQ _ _) =
                  e.linearIsometryEquiv (pK x) by ext i; simp [pK, wQ])).trans
                  (e.linearIsometryEquiv.symm_apply_apply (pK x))))
      norm_map' := fun x => (sq_eq_sq₀ (n0n _) (n0n _)).mp (by
        have hx : x = wQ (pK x) (x.ofLp (last n)) := wQh x
        conv_rhs => rw [hx]
        change ‖wQ _ _‖ ^ 2 = _; rw [wS, wS, LinearIsometryEquiv.norm_map, mul_pow, nU, one_mul]) }
  Leq.toAffineIsometryEquiv.trans (AffineIsometryEquiv.vaddConst ℝ (wQ (e 0) 0))
private lemma z4 {n : ℕ} (e : Euc n ≃ᵃⁱ[ℝ] Euc n) (fl : Bool) (v : Euc n) (t : ℝ) :
    z3 e fl (wQ v t) = wQ (e v) (wP fl * t) := by
  have bp : e v = e.linearIsometryEquiv v + e 0 := by simpa [vadd_eq_add] using e.map_vadd 0 v
  ext r; refine lastCases ?_ (fun j => ?_) r
  · simp [z3, wQ, vadd_eq_add]
  · simp [z3, wQ, vadd_eq_add, bp]
private lemma z5 : ∀ {k : ℕ} {V : Finset (Euc (k + 1))}, uX (k + 1) V → uX (k + 2) (wU V) := by
  intro k; induction k with
  | zero =>
    intro V ⟨xg, gM⟩; obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.mp xg
    have ei : |b.ofLp 0 - a.ofLp 0| = 2 := by
      have := gM b (fio (mem_singleton_self b)) a (fis a _) hab.symm
      rw [dno, EuclideanSpace.norm_eq, Fin.sum_univ_one] at this
      simp only [PiLp.sub_apply, rna, sq_abs, sqrt_sq_eq_abs] at this; exact this
    let gc : ℝ := (2 : ℝ)⁻¹ * (b.ofLp 0 - a.ofLp 0); have fX : gc ^ 2 = 1 := by
      dsimp only [gc]; rw [mul_pow, ← sq_abs (b.ofLp 0 - a.ofLp 0), ei]; ring
    let yL : ℝ := (2 : ℝ)⁻¹ * (a.ofLp 0 + b.ofLp 0)
    let e := (wK (pi / 4)).toAffineIsometryEquiv.trans
      (AffineIsometryEquiv.vaddConst ℝ (toLp 2 ![yL, 0]))
    refine wZ e ?_ (wO (Nat.le_add_left 3 1)).1
    have h4 : ∀ i : Fin 4, e (wE 4 i) = toLp 2 ![yL + (if i.1 = 0 ∨ i.1 = 1 then 1 else -1),
                        if i.1 = 0 ∨ i.1 = 3 then 1 else -1] := by
      intro i; have xM : (sin (pi / ((4 : ℕ) : ℝ)))⁻¹ = √2 := by
        simp only [cast_ofNat]; rw [sin_pi_div_four, inv_div]
        exact (div_eq_iff (sp0 two_pos).ne').mpr (mss two_pos.le).symm
      change wK (pi / 4) (wE 4 i) + toLp 2 ![yL, 0] = _
      rw [wE, xM, map_smul, wL]; simp only [cast_ofNat]; have y8 : √2 * (√2 / 2) = 1 := by
        rw [mul_div_assoc', mss two_pos.le, div_self two_ne_zero]
      have c0 : √2 * cos (pi / 4 - 2 * pi * 0 / 4) = 1 := by simp [y8]
      have s0 : √2 * sin (pi / 4 - 2 * pi * 0 / 4) = 1 := by simp [y8]
      have c1 : √2 * cos (pi / 4 - 2 * pi * 1 / 4) = 1 := by
        rw [show pi / 4 - 2 * pi * 1 / 4 = -(pi / 4) by ring, cng, cos_pi_div_four, y8]
      have s1 : √2 * sin (pi / 4 - 2 * pi * 1 / 4) = -1 := by
        rw [show pi / 4 - 2 * pi * 1 / 4 = -(pi / 4) by ring, sin_neg, sin_pi_div_four, mul_neg, y8]
      have c2 : √2 * cos (pi / 4 - 2 * pi * 2 / 4) = -1 := by
        rw [show pi / 4 - 2 * pi * 2 / 4 = -(pi - pi / 4) by ring,
          cng, cos_pi_sub, cos_pi_div_four, mul_neg, y8]
      have s2 : √2 * sin (pi / 4 - 2 * pi * 2 / 4) = -1 := by
        rw [show pi / 4 - 2 * pi * 2 / 4 = -(pi - pi / 4) by ring,
          sin_neg, sin_pi_sub, sin_pi_div_four, mul_neg, y8]
      have c3 : √2 * cos (pi / 4 - 2 * pi * 3 / 4) = -1 := by
        rw [show pi / 4 - 2 * pi * 3 / 4 = -(pi / 4 + pi) by ring,
          cng, cos_add_pi, cos_pi_div_four, mul_neg, y8]
      have s3 : √2 * sin (pi / 4 - 2 * pi * 3 / 4) = 1 := by
        rw [show pi / 4 - 2 * pi * 3 / 4 = -(pi / 4 + pi) by ring,
          sin_neg, sin_add_pi, neg_neg, sin_pi_div_four, y8]
      rcases i with ⟨_ | _ | _ | _ | _, _⟩ <;>
        [exact f2e (by simpa [w6, add_comm] using c0) (by simpa [w6] using s0);
         exact f2e (by simpa [w6, add_comm] using c1) (by simpa [w6] using s1);
         exact f2e (by simpa [w6, add_comm] using c2) (by simpa [w6] using s2);
         exact f2e (by simpa [w6, add_comm] using c3) (by simpa [w6] using s3); omega]
    have hpm' : (a.ofLp 0 = yL - 1 ∧ b.ofLp 0 = yL + 1) ∨
        (a.ofLp 0 = yL + 1 ∧ b.ofLp 0 = yL - 1) := by
      rcases sq_eq_one_iff.mp fX with h1 | h1
      · left; dsimp [yL, gc] at h1 ⊢; constructor <;> linarith
      · right; dsimp [yL, gc] at h1 ⊢; constructor <;> linarith
    ext w; simp only [SetLike.mem_coe, wV, fmi, mem_singleton,
      Set.mem_image, wF, Set.Finite.mem_toFinset, Set.mem_range]
    constructor
    · rintro ⟨v, rfl | rfl, bl, rfl⟩
      · rcases hpm' with ⟨ha, _⟩ | ⟨ha, _⟩ <;> cases bl
        · refine ⟨_, ⟨2, rfl⟩, ?_⟩; rw [h4 2]
          exact f2e (sub_eq_add_neg yL 1 ▸ ha.symm) rfl
        · refine ⟨_, ⟨3, rfl⟩, ?_⟩; rw [h4 3]
          exact f2e (sub_eq_add_neg yL 1 ▸ ha.symm) rfl
        · exact ⟨_, ⟨1, rfl⟩, (h4 1).trans (f2e ha.symm rfl)⟩
        · exact ⟨_, ⟨0, rfl⟩, (h4 0).trans (f2e ha.symm rfl)⟩
      · rcases hpm' with ⟨_, hb⟩ | ⟨_, hb⟩ <;> cases bl
        · exact ⟨_, ⟨1, rfl⟩, (h4 1).trans (f2e hb.symm rfl)⟩
        · exact ⟨_, ⟨0, rfl⟩, (h4 0).trans (f2e hb.symm rfl)⟩
        · exact ⟨_, ⟨2, rfl⟩, (h4 2).trans (f2e (sub_eq_add_neg yL 1 ▸ hb.symm) rfl)⟩
        · exact ⟨_, ⟨3, rfl⟩, (h4 3).trans (f2e (sub_eq_add_neg yL 1 ▸ hb.symm) rfl)⟩
    · rintro ⟨_, ⟨i, rfl⟩, rfl⟩; rw [h4 i]
      rcases hpm' with ⟨ha, hb⟩ | ⟨ha, hb⟩ <;> rcases i with ⟨_ | _ | _ | _ | _, _⟩
      · exact ⟨b, Or.inr rfl, true, f2e hb.symm rfl⟩
      · exact ⟨b, Or.inr rfl, false, f2e hb.symm rfl⟩
      · exact ⟨a, Or.inl rfl, false, f2e (sub_eq_add_neg yL 1 ▸ ha.symm) rfl⟩
      · exact ⟨a, Or.inl rfl, true, f2e (sub_eq_add_neg yL 1 ▸ ha.symm) rfl⟩
      · omega
      · exact ⟨a, Or.inl rfl, true, f2e ha.symm rfl⟩
      · exact ⟨a, Or.inl rfl, false, f2e ha.symm rfl⟩
      · exact ⟨b, Or.inr rfl, false, f2e (sub_eq_add_neg yL 1 ▸ hb.symm) rfl⟩
      · exact ⟨b, Or.inr rfl, true, f2e (sub_eq_add_neg yL 1 ▸ hb.symm) rfl⟩
      · omega
  | succ m ih =>
    intro V hVu; rcases hVu with ⟨⟨v0, xW⟩, y4, hVtr, i7, hVk0⟩
    refine ⟨⟨wQ v0 1, wV.mpr ⟨v0, xW, true, rfl⟩⟩, uU ?_, ?_, ?_, fun h => by cases h⟩
    · intro i; refine lastCases ?_ ?_ i
      · have xY := smul_mem (affineSpan ℝ (wU V : Set (Euc (m + 3)))).direction (2 : ℝ)⁻¹ (vmd
            (sas (wU V : Set (Euc (m + 3))) (wV.mpr ⟨v0, xW, true, rfl⟩))
            (sas (wU V : Set (Euc (m + 3))) (wV.mpr ⟨v0, xW, false, rfl⟩)))
        convert xY using 1; ext r; refine lastCases ?_ (fun _ => ?_) r
        · simp [wQ, wP]; ring
        · simp [wQ]
      · intro j
        have yI : (affineSpan ℝ (V : Set (Euc (m + 2)))).direction = ⊤ :=
          eq_top_of_finrank_eq (y4.trans (fef).symm)
        have hj : (single j (1 : ℝ) : Euc (m + 2)) ∈ vectorSpan ℝ (V : Set (Euc (m + 2))) := by
          rw [← das, yI]; trivial
        have hm : ∀ v ∈ vectorSpan ℝ (V : Set (Euc (m + 2))),
            wQ v 0 ∈ (affineSpan ℝ (wU V : Set (Euc (m + 3)))).direction := by
          intro v hv; refine span_induction ?_ ?_ ?_ ?_ hv
          · rintro _ ⟨x, hx, y, hy, he⟩; rw [← he]
            convert vmd (sas (wU V : Set _) (wV.mpr ⟨x, hx, true, rfl⟩))
              (sas _ (wV.mpr ⟨y, hy, true, rfl⟩)) using 1
            exact sub_self (wP true) ▸ wQb x y (wP true) (wP true)
          · rw [wQz]; exact Submodule.zero_mem _
          · intro x y _ _ h1 h2; convert add_mem _ h1 h2 using 1
            rw [← wQa, add_zero]
          · intro t x _ h1; convert smul_mem _ t h1 using 1
            rw [← wQs, mul_zero]
        convert hm _ hj using 1; ext r; refine lastCases ?_ (fun _ => ?_) r
        · simp only [wQ, snoc_last, PiLp.single_apply, (Fin.castSucc_ne_last j).symm, ↓reduceIte]
        · simp only [wQ, snoc_castSucc, PiLp.single_apply, Fin.castSucc_inj]
    · intro x hx y hy
      obtain ⟨vx, nJ, sx, rfl⟩ := wV.mp hx; obtain ⟨vy, hvy, sy, rfl⟩ := wV.mp hy
      obtain ⟨e, heV, bp⟩ := hVtr vx nJ vy hvy; let fl : Bool := sx == sy
      have pD : ∀ b, wP fl * wP b = wP (fl == b) := fun b => by
        exact if h : fl = b then by rw [h, wPm, beq_self_eq_true]; rfl
          else by rw [wPn h, beq_false_of_ne h]; rfl
      refine ⟨z3 e fl, fun w => ⟨fun hw => ?_, fun hw => ?_⟩, ?_⟩
      · obtain ⟨v, hv, b, rfl⟩ := wV.mp hw
        rw [z4, pD]; exact wV.mpr ⟨e v, (heV v).mp hv, _, rfl⟩
      · obtain ⟨v, hv, b, xG⟩ := wV.mp hw
        let wh : Euc (m + 2) := toLp 2 fun j : Fin (m + 2) => w.ofLp j.castSucc
        have hw' : w = wQ wh (w.ofLp (last (m + 2))) := wQh w; rw [hw', z4] at xG
        have h1 : e wh = v := by
          ext j; simpa [wQ] using cga (fun z : Euc (m + 3) => z.ofLp j.castSucc) xG
        have h2 : w.ofLp (last (m + 2)) = wP (fl == b) := by
          have hl := cga (fun z : Euc (m + 3) => z.ofLp (last (m + 2))) xG
          simp only [wQ, snoc_last] at hl
          have : wP fl * (wP fl * w.ofLp (last (m + 2))) = wP fl * wP b := cga (wP fl * ·) hl
          have xd : wP fl * wP fl = 1 := wPm fl
          rw [← mul_assoc, xd, one_mul, pD] at this; exact this
        rw [hw', h2]; exact wV.mpr ⟨wh, (heV wh).mpr (h1 ▸ hv), _, rfl⟩
      · rw [z4, bp, pD]; congr 2; dsimp [fl]; cases sx <;> cases sy <;> rfl
    · intro F ⟨u, d, hu, xJ, hF, hFd⟩
      have t5 : FQ (wU V) 0 u d := ⟨F, hu, fun v hv => by simpa only [sub_zero] using xJ v hv,
        fun v => by simpa only [sub_zero] using hF v, hFd⟩
      rcases (wW y4 u d).mp t5 with
        ⟨u0, d0, ⟨F0, yS, gt, hF0, hF0d⟩, rfl, yz⟩ | ⟨b, rfl, rfl⟩
      · subst yz
        obtain ⟨f0, F0', xh, hF0u⟩ := i7 F0 ⟨u0, d, yS,
          fun v hv => by simpa only [sub_zero] using gt v hv,
            fun v => by simpa only [sub_zero] using hF0 v, hF0d⟩
        let L : Euc (m + 2) →ₗᵢ[ℝ] Euc (m + 3) :=
          { toLinearMap :=
              { toFun := fun x => wQ (f0.linearIsometry
                  (toLp 2 fun j : Fin (m + 1) => x.ofLp j.castSucc))
                  (x.ofLp (last (m + 1)))
                map_add' := fun x1 x2 => by
                  ext r; refine lastCases ?_ (fun j => ?_) r
                  · simp [wQ]
                  · simp only [wQ, PiLp.add_apply, snoc_castSucc]
                    exact cga (fun z : Euc (m + 2) => z.ofLp j) (f0.linearIsometry.map_add
                      (toLp 2 fun i => x1.ofLp i.castSucc)
                      (toLp 2 fun i => x2.ofLp i.castSucc))
                map_smul' := fun t x1 => by
                  ext r; refine lastCases ?_ (fun j => ?_) r
                  · simp [wQ]
                  · simp only [wQ, PiLp.smul_apply, snoc_castSucc, RingHom.id_apply]
                    exact cga (fun z : Euc (m + 2) => z.ofLp j) (f0.linearIsometry.map_smul t
                      (toLp 2 fun i => x1.ofLp i.castSucc)) },
            norm_map' := fun x => (sq_eq_sq₀ (n0n _) (n0n _)).mp (by
              have hx : x = wQ (toLp 2 fun j : Fin (m + 1) => x.ofLp j.castSucc)
                  (x.ofLp (last (m + 1))) := wQh x
              conv_rhs => rw [hx]
              change ‖wQ _ _‖ ^ 2 = _; rw [wS, wS, LinearIsometry.norm_map]) }
        obtain ⟨f, hf⟩ := uW L (wQ (f0 0) 0)
        have ye : ∀ z t, f (wQ z t) = wQ (f0 z) t := fun z t => by
          have hz : f0 z = f0.linearIsometry z + f0 0 := by
            simpa [vadd_eq_add] using f0.map_vadd 0 z
          ext r; refine lastCases ?_ (fun j => ?_) r
          · simp [hf, L, wQ]
          · simp [hf, L, wQ, hz]
        refine ⟨f, wU F0', ?_, ih hF0u⟩
        ext w; simp only [SetLike.mem_coe, hF, Set.mem_image, wV]; constructor
        · rintro ⟨⟨v, hv, s, rfl⟩, he⟩
          rw [wR, zero_mul, add_zero] at he
          have gh : v ∈ (F0 : Set _) := (hF0 v).mpr ⟨hv, by rwa [sub_zero]⟩
          rcases (xh ▸ gh) with ⟨z, hz, rfl⟩
          exact ⟨wQ z (wP s), ⟨z, hz, s, rfl⟩, ye z _⟩
        · rintro ⟨_, ⟨z, hz, s, rfl⟩, rfl⟩; rw [ye]
          have gh : f0 z ∈ F0 := Finset.mem_coe.mp (xh ▸ ⟨z, hz, rfl⟩)
          exact ⟨⟨f0 z, ((hF0 _).mp gh).1, s, rfl⟩, by
            rw [wR, zero_mul, add_zero]; simpa only [sub_zero] using ((hF0 _).mp gh).2⟩
      · obtain ⟨f, hf⟩ := uW wT (wQ 0 (wP b))
        refine ⟨f, V, ?_, ⟨⟨v0, xW⟩, y4, hVtr, i7, hVk0⟩⟩
        ext w; simp only [SetLike.mem_coe, hF, Set.mem_image, wV, hf]; constructor
        · rintro ⟨⟨v, hv, s, rfl⟩, he⟩
          rw [wR, izl, zero_add] at he; have hs : s = b := (wPi he).symm
          exact ⟨v, hv, by subst hs; change wQ v 0 + _ = _; rw [← wQa, add_zero, zero_add]⟩
        · rintro ⟨v, hv, rfl⟩
          have xG : wT v + wQ 0 (wP b) = wQ v (wP b) := by
            change wQ v 0 + _ = _; rw [← wQa, add_zero, zero_add]
          rw [xG]; exact ⟨⟨v, hv, b, rfl⟩, by
            rw [wR, izl, zero_add, wPm]⟩
private noncomputable def z6 (x y : Euc 2) : Euc 4 :=
  toLp 2 ![x.ofLp 0, x.ofLp 1, y.ofLp 0, y.ofLp 1]
private lemma z7 (x1 y1 x2 y2 : Euc 2) :
    inner ℝ (z6 x1 y1) (z6 x2 y2) = inner ℝ x1 x2 + inner ℝ y1 y2 := by
  simp [PiLp.inner_apply, z6, Fin.sum_univ_four, sum_univ_two]; ring
private lemma z8 (x y : Euc 2) : ‖z6 x y‖ ^ 2 = ‖x‖ ^ 2 + ‖y‖ ^ 2 := by simp only [← ris, z7]
private lemma z9 (z : Euc 4) :
    z = z6 (toLp 2 ![z.ofLp 0, z.ofLp 1]) (toLp 2 ![z.ofLp 2, z.ofLp 3]) := by
  apply f4e <;> rfl
private lemma zA (p q : ℕ) (i : Fin p) (j : Fin q) : DV p q i j = z6 (wE p i) (wE q j) := by
  exact f4e rfl rfl rfl rfl
private lemma zB {p q : ℕ} {w : Euc 4} :
    w ∈ DP p q ↔ ∃ (i : Fin p) (j : Fin q), DV p q i j = w := by
  simp [duoprism, Prod.exists]
private noncomputable def zC (e1 e2 : Euc 2 ≃ₗᵢ[ℝ] Euc 2) : Euc 4 ≃ₗᵢ[ℝ] Euc 4 :=
  let vO : (Euc 2 ≃ₗᵢ[ℝ] Euc 2) → (Euc 2 ≃ₗᵢ[ℝ] Euc 2) → Euc 4 →ₗ[ℝ] Euc 4 := fun A B =>
    { toFun := fun z => z6 (A (toLp 2 ![z.ofLp 0, z.ofLp 1])) (B (toLp 2 ![z.ofLp 2, z.ofLp 3]))
      map_add' := fun x y => by
        have h1 : (toLp 2 ![(x + y).ofLp 0, (x + y).ofLp 1] : Euc 2) =
          toLp 2 ![x.ofLp 0, x.ofLp 1] + toLp 2 ![y.ofLp 0, y.ofLp 1] := by
          apply f2e <;> rfl
        have h2 : (toLp 2 ![(x + y).ofLp 2, (x + y).ofLp 3] : Euc 2) =
          toLp 2 ![x.ofLp 2, x.ofLp 3] + toLp 2 ![y.ofLp 2, y.ofLp 3] := by
          apply f2e <;> rfl
        rw [h1, h2, map_add, map_add]; apply f4e <;> rfl
      map_smul' := fun t x => by
        have h1 : (toLp 2 ![(t • x).ofLp 0, (t • x).ofLp 1] : Euc 2) =
          t • toLp 2 ![x.ofLp 0, x.ofLp 1] := by apply f2e <;> rfl
        have h2 : (toLp 2 ![(t • x).ofLp 2, (t • x).ofLp 3] : Euc 2) =
          t • toLp 2 ![x.ofLp 2, x.ofLp 3] := by apply f2e <;> rfl
        rw [h1, h2, map_smul, map_smul]; apply f4e <;> rfl }
  { toLinearEquiv := LinearEquiv.ofLinearMap (vO e1 e2) (vO e1.symm e2.symm) (by
          ext z k; simp only [comp_apply, vO, coe_mk, AddHom.coe_mk]
          have h1 : (toLp 2 ![(e1.symm (toLp 2 ![z.ofLp 0, z.ofLp 1])).ofLp 0,
              (e1.symm (toLp 2 ![z.ofLp 0, z.ofLp 1])).ofLp 1] : Euc 2) =
              e1.symm (toLp 2 ![z.ofLp 0, z.ofLp 1]) := by apply f2e <;> rfl
          have h2 : (toLp 2 ![(e2.symm (toLp 2 ![z.ofLp 2, z.ofLp 3])).ofLp 0,
              (e2.symm (toLp 2 ![z.ofLp 2, z.ofLp 3])).ofLp 1] : Euc 2) =
              e2.symm (toLp 2 ![z.ofLp 2, z.ofLp 3]) := by apply f2e <;> rfl
          rcases k with ⟨_ | _ | _ | _ | _, _⟩ <;> first | omega | simp [z6, h1, h2])
      (by
          ext z k; simp only [comp_apply, vO, coe_mk, AddHom.coe_mk]
          have h1 : (toLp 2 ![(e1 (toLp 2 ![z.ofLp 0, z.ofLp 1])).ofLp 0,
              (e1 (toLp 2 ![z.ofLp 0, z.ofLp 1])).ofLp 1] : Euc 2) =
              e1 (toLp 2 ![z.ofLp 0, z.ofLp 1]) := by apply f2e <;> rfl
          have h2 : (toLp 2 ![(e2 (toLp 2 ![z.ofLp 2, z.ofLp 3])).ofLp 0,
              (e2 (toLp 2 ![z.ofLp 2, z.ofLp 3])).ofLp 1] : Euc 2) =
              e2 (toLp 2 ![z.ofLp 2, z.ofLp 3]) := by apply f2e <;> rfl
          rcases k with ⟨_ | _ | _ | _ | _, _⟩ <;> first | omega | simp [z6, h1, h2])
    norm_map' := fun z => (sq_eq_sq₀ (n0n _) (n0n _)).mp (by
      change ‖z6 _ _‖ ^ 2 = _
      conv_rhs => rw [z9 z]
      rw [z8, z8, e1.norm_map, e2.norm_map]) }
private lemma zD {p q : ℕ} (hp : 3 ≤ p) (sw : Bool) (i : Fin p) : ∃ f : Euc 3 →ᵃⁱ[ℝ] Euc 4,
      ({w ∈ if sw then DP q p else DP p q |
          inner ℝ (if sw then z6 0 (wG p i) else z6 (wG p i) 0) w =
            w5 p} : Set (Euc 4)) = f '' (wU (wF q) : Set (Euc 3)) := by
  let i1 : Fin p := ⟨(i.1 + 1) % p, nml _ i.pos⟩; let a := wE p i; let b := wE p i1
  let yL : Euc 2 := (2 : ℝ)⁻¹ • (a + b); let ga : Euc 2 := (2 : ℝ)⁻¹ • (b - a)
  have rb : ‖ga‖ = 1 := by rw [nsm, rna, ap0 (ivp two_pos), ← dno, dist_comm, wJ hp i]; ring
  let mk : Euc 2 → ℝ → Euc 4 := fun y t => if sw then z6 y (t • ga) else z6 (t • ga) y
  let L : Euc 3 →ₗᵢ[ℝ] Euc 4 :=
    { toLinearMap :=
        { toFun := fun z => mk (toLp 2 ![z.ofLp 0, z.ofLp 1]) (z.ofLp 2)
          map_add' := fun x y => by
            cases sw <;> apply f4e <;> first | rfl | exact add_mul (x.ofLp 2) (y.ofLp 2) _
          map_smul' := fun t x => by
            cases sw <;> apply f4e <;> first | rfl | exact mul_assoc t (x.ofLp 2) _ },
      norm_map' := fun z => (sq_eq_sq₀ (n0n _) (n0n _)).mp (by
        have htd : ‖z.ofLp 2 • ga‖ ^ 2 = z.ofLp 2 ^ 2 := by rw [nsm, rb, mul_one, rna, sq_abs]
        let y : Euc 2 := toLp 2 ![z.ofLp 0, z.ofLp 1]
        have hy : ‖y‖ ^ 2 = z.ofLp 0 ^ 2 + z.ofLp 1 ^ 2 := by
          simp only [y, norm_sq_eq, fu2, rna, sq_abs, cons_val_zero, cons_val_one]
        have hz : ‖z‖ ^ 2 = z.ofLp 0 ^ 2 + z.ofLp 1 ^ 2 + z.ofLp 2 ^ 2 := by
          simp only [norm_sq_eq, Fin.sum_univ_three, rna, sq_abs]
        cases sw
        · change ‖z6 (z.ofLp 2 • ga) y‖ ^ 2 = ‖z‖ ^ 2
          rw [z8, htd, hy, hz]; ring
        · change ‖z6 y (z.ofLp 2 • ga)‖ ^ 2 = ‖z‖ ^ 2
          rw [z8, htd, hy, hz]) }
  obtain ⟨f, hf⟩ := uW L (if sw then z6 0 yL else z6 yL 0)
  have ya : ∀ bl : Bool, yL + wP bl • ga = if bl then b else a := fun bl => by
    cases bl <;> ext j <;> [simp only [yL, ga, wP, PiLp.add_apply, PiLp.sub_apply,
      PiLp.smul_apply, smul_eq_mul, Bool.false_eq_true, ↓reduceIte];
      simp only [yL, ga, wP,
      PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, ↓reduceIte]] <;> ring
  have ye : ∀ y (bl : Bool), f (wQ y (wP bl)) =
      if sw then z6 y (if bl then b else a) else z6 (if bl then b else a) y :=
    fun y bl => by
      rw [hf, ← ya bl]
      cases sw <;> apply f4e <;> first | exact add_zero _ | exact add_comm _ _
  refine ⟨f, Set.ext fun w => ⟨fun ⟨hw, he⟩ => ?_, fun ⟨_, hz, hzw⟩ => ?_⟩⟩
  · cases sw <;> simp only [Bool.false_eq_true, ↓reduceIte, zB] at hw he ⊢
    · rcases hw with ⟨k, l, rfl⟩
      rw [zA, z7, izl, add_zero] at he; rcases (wI hp i k).2.mp he with rfl | yk
      · exact ⟨wQ (wE q l) (wP false), wV.mpr ⟨_, (wFm _), false, rfl⟩,
          (ye _ false).trans (zA p q k l).symm⟩
      · exact ⟨wQ (wE q l) (wP true), wV.mpr ⟨_, (wFm _), true, rfl⟩, (ye _ true).trans
          (by change z6 (wE p i1) _ = _; rw [show i1 = k from (fex yk).symm, zA])⟩
    · rcases hw with ⟨l, k, rfl⟩
      rw [zA, z7, izl, zero_add] at he; rcases (wI hp i k).2.mp he with rfl | yk
      · exact ⟨wQ (wE q l) (wP false), wV.mpr ⟨_, (wFm _), false, rfl⟩,
          (ye _ false).trans (zA q p l k).symm⟩
      · exact ⟨wQ (wE q l) (wP true), wV.mpr ⟨_, (wFm _), true, rfl⟩, (ye _ true).trans
          (by change z6 _ (wE p i1) = _; rw [show i1 = k from (fex yk).symm, zA])⟩
  · subst hzw; obtain ⟨y, hy, bl, rfl⟩ := wV.mp hz
    obtain ⟨l, rfl⟩ : ∃ l : Fin q,
      wE q l = y := Set.mem_range.mp ((Set.Finite.mem_toFinset _).mp hy)
    have fv : inner ℝ (wG p i) a = w5 p := (wI hp i i).2.mpr (Or.inl rfl)
    have hbe : inner ℝ (wG p i) b = w5 p := (wI hp i i1).2.mpr (Or.inr rfl)
    rw [ye]; cases sw <;> cases bl
    · exact ⟨zB.mpr ⟨i, l, zA _ _ _ _⟩, (z7 (wG p i) 0 a _).trans (by rw [izl, add_zero, fv])⟩
    · exact ⟨zB.mpr ⟨i1, l, zA _ _ _ _⟩, (z7 (wG p i) 0 b _).trans (by rw [izl, add_zero, hbe])⟩
    · exact ⟨zB.mpr ⟨l, i, zA _ _ _ _⟩, (z7 0 (wG p i) _ a).trans (by rw [izl, zero_add, fv])⟩
    · exact ⟨zB.mpr ⟨l, i1, zA _ _ _ _⟩, (z7 0 (wG p i) _ b).trans (by rw [izl, zero_add, hbe])⟩
private noncomputable def z6a : Euc 2 →ₗ[ℝ] Euc 4 :=
  { toFun := fun x => z6 x 0
    map_add' := fun _ _ => f4e rfl rfl (add_zero 0).symm (add_zero 0).symm
    map_smul' := fun _ _ => f4e rfl rfl (mul_zero _).symm (mul_zero _).symm }
private noncomputable def z6b : Euc 2 →ₗ[ℝ] Euc 4 :=
  { toFun := fun y => z6 0 y
    map_add' := fun _ _ => f4e (add_zero 0).symm (add_zero 0).symm rfl rfl
    map_smul' := fun _ _ => f4e (mul_zero _).symm (mul_zero _).symm rfl rfl }
private lemma zEg {p q : ℕ} (hp : 3 ≤ p) (hq : 3 ≤ q) (u : Euc 4) (d : ℝ) :
    FQ (DP p q) 0 u d ↔ (∃ i : Fin p, u = z6 (wG p i) 0 ∧ d = w5 p) ∨
      (∃ j : Fin q, u = z6 0 (wG q j) ∧ d = w5 q) := by
  have iT := (wO hp).2.2; have iU := (wO hq).2.2
  constructor
  · rintro ⟨F, hu, xJ, hF, hFd⟩
    let u1 : Euc 2 := toLp 2 ![u.ofLp 0, u.ofLp 1]; let u2 : Euc 2 := toLp 2 ![u.ofLp 2, u.ofLp 3]
    have n4 : u = z6 u1 u2 := z9 u; have hn : ‖u1‖ ^ 2 + ‖u2‖ ^ 2 = 1 := by
      have := cga (· ^ 2) hu; rwa [n4, z8, one_pow] at this
    obtain ⟨w0, vg⟩ := mA (F := F) (by linarith only [hFd]); have hw0' := (hF w0).mp vg
    obtain ⟨i0, j0, rfl⟩ := zB.mp hw0'.1; have nW := hw0'.2
    simp only [sub_zero, n4, zA, z7] at nW
    set d1 := inner ℝ u1 (wE p i0); set d2 := inner ℝ u2 (wE q j0)
    have qI : ∀ i, inner ℝ u1 (wE p i) ≤ d1 := fun i => by
      have := xJ _ (zB.mpr ⟨i, j0, rfl⟩); simp only [sub_zero, n4, zA, z7] at this; linarith
    have nh : ∀ j, inner ℝ u2 (wE q j) ≤ d2 := fun j => by
      have := xJ _ (zB.mpr ⟨i0, j, rfl⟩); simp only [sub_zero, n4, zA, z7] at this; linarith
    let F1 := (wF p).filter (fun x => inner ℝ u1 x = d1)
    let F2 := (wF q).filter (fun y => inner ℝ u2 y = d2)
    have xS := w4 (A := F1) (B := F2) (F := F) z6a z6b fun w hw => by
      obtain ⟨hwV, hwe⟩ := (hF w).mp hw; obtain ⟨i, j, rfl⟩ := zB.mp hwV
      simp only [sub_zero, n4, zA, z7] at hwe
      exact ⟨wE p i, fmr ⟨wFm _, by linarith [qI i, nh j]⟩, wE q j,
        fmr ⟨wFm _, by linarith [qI i, nh j]⟩,
        by rw [zA]; exact (f4e (add_zero _).symm (add_zero _).symm
             (zero_add _).symm (zero_add _).symm)⟩
    have fY : ∀ {r : ℕ} (hr : 3 ≤ r) (v : Euc 2) (dr : ℝ) (k0 : Fin r), v ≠ 0 →
        inner ℝ v (wE r k0) = dr → (∀ k, inner ℝ v (wE r k) ≤ dr) → finrank ℝ
          (affineSpan ℝ (((wF r).filter fun x => inner ℝ v x = dr) : Set (Euc 2))).direction
          ≤ 1 := fun {r} hr v dr k0 gG h0 hle' => by
      have hnv : 0 < ‖v‖ := norm_pos_iff.mpr gG; have g7 : ‖‖v‖⁻¹ • v‖ = 1 := by
        rw [nsm, rna, abs_inv, abs_norm, ic0 hnv.ne']
      set S := (wF r).filter fun x => inner ℝ v x = dr
      by_cases h1 : ∃ k1 : Fin r, k1 ≠ k0 ∧ inner ℝ v (wE r k1) = dr
      · rcases h1 with ⟨k1, yk, yN⟩
        obtain ⟨i, hi, hd⟩ := wN hr g7 (d := ‖v‖⁻¹ * dr) (fun k =>
            by simp only [isl, ctv]; exact mll (hle' k) (ivn hnv.le))
          yk.symm (by simp only [isl, ctv, h0])
          (by simp only [isl, ctv, yN])
        let i1 : Fin r := ⟨(i.1 + 1) % r, nml _ i.pos⟩
        refine (fmo (direction_le (affineSpan_mono ℝ (s₂ := ({wE r i, wE r i1} : Set (Euc 2)))
            fun x hx => ?_))).trans ?_
        · obtain ⟨hxP, hxe⟩ := fmp hx
          obtain ⟨k, rfl⟩ : ∃ k,
            wE r k = x := Set.mem_range.mp ((Set.Finite.mem_toFinset _).mp hxP)
          have : inner ℝ (wG r i) (wE r k) = w5 r := by rw [← hi, ← hd, isl, ctv, hxe]
          rcases (wI hr i k).2.mp this with rfl | hk'
          · exact Or.inl rfl
          · exact Or.inr (cga (wE r) (fex hk'))
        · by_cases he : wE r i = wE r i1
          · rw [he, Set.pair_eq_singleton, das, vectorSpan_singleton, finrank_bot]; omega
          · have yW := uV he
            rw [Finset.coe_pair] at yW; exact yW.le
      · have hsub : (S : Set (Euc 2)) ⊆ {wE r k0} := fun x hx => by
          obtain ⟨hxP, hxe⟩ := fmp hx
          obtain ⟨k, rfl⟩ : ∃ k,
            wE r k = x := Set.mem_range.mp ((Set.Finite.mem_toFinset _).mp hxP)
          by_cases hk : k = k0
          · exact hk ▸ rfl
          · exact absurd ⟨k, hk, hxe⟩ h1
        exact (fmo (direction_le (affineSpan_mono ℝ hsub))).trans
          (by rw [das, vectorSpan_singleton, finrank_bot]; omega)
    by_cases xu : u2 = 0
    · have cg : ‖u1‖ = 1 := (sq_eq_one_iff.mp (by simpa [xu] using hn)).resolve_right
        (by linarith only [n0n u1])
      have fB : d2 = 0 := by simp [d2, xu]
      have xx : finrank ℝ (affineSpan ℝ (F2 : Set (Euc 2))).direction ≤ 2 :=
        (finrank_le _).trans_eq (fef)
      have xp := fY hp u1 d1 i0 (fun h => by simp [h] at cg) rfl qI
      obtain ⟨i, hi, xc⟩ := (iT u1 d1).mp ⟨F1, cg, fun x hx => by
        obtain ⟨k, rfl⟩ := Set.mem_range.mp ((Set.Finite.mem_toFinset _).mp hx)
        simpa only [sub_zero] using qI k,
        fun _ => by simp only [F1, mem_filter, sub_zero], by linarith⟩
      exact Or.inl ⟨i, by rw [n4, hi, xu], by linarith⟩
    · by_cases gj : u1 = 0
      · have pz : ‖u2‖ = 1 := (sq_eq_one_iff.mp (by simpa [gj] using hn)).resolve_right
          (by linarith only [n0n u2])
        have hd1z : d1 = 0 := by dsimp only [d1]; rw [gj, izl]
        have xp : finrank ℝ (affineSpan ℝ (F1 : Set (Euc 2))).direction ≤ 2 :=
          (finrank_le _).trans_eq (fef)
        have xx := fY hq u2 d2 j0 xu rfl nh
        obtain ⟨j, hj, gM⟩ := (iU u2 d2).mp ⟨F2, pz, fun y hy => by
          obtain ⟨k, rfl⟩ := Set.mem_range.mp ((Set.Finite.mem_toFinset _).mp hy)
          simpa only [sub_zero] using nh k,
          fun _ => by simp only [F2, mem_filter, sub_zero], by linarith⟩
        exact Or.inr ⟨j, by rw [n4, gj, hj], by linarith⟩
      · linarith [fY hp u1 d1 i0 gj rfl qI, fY hq u2 d2 j0 xu rfl nh]
  · have gp : ∀ (sw : Bool) (r1 r2 : ℕ) (gl : 3 ≤ r1) (yU : 3 ≤ r2) (i : Fin r1)
        (hV : (if sw then DP r2 r1 else DP r1 r2) = DP p q),
        FQ (DP p q) 0 (if sw then z6 0 (wG r1 i) else z6 (wG r1 i) 0)
          (w5 r1) := fun sw r1 r2 gl yU i hV => by
      obtain ⟨f, xh⟩ := zD (q := r2) gl sw i; rw [hV] at xh
      set u0 : Euc 4 := if sw then z6 0 (wG r1 i) else z6 (wG r1 i) 0
      let F := (DP p q).filter (fun w => inner ℝ u0 w = w5 r1)
      have hFc : (F : Set (Euc 4)) = f '' (wU (wF r2) : Set (Euc 3)) := by
        rw [← xh]; ext w; simp [F]
      have ni : (affineSpan ℝ (F : Set (Euc 4))).direction =
          (affineSpan ℝ (wU (wF r2) : Set (Euc 3))).direction.map
            f.linearIsometry.toLinearMap := hFc ▸ wX f _
      have fc := (z5 (wO yU).1).2.1; refine ⟨F, (sq_eq_one_iff.mp (by
          cases sw <;>
          simp [u0, z8, wG, w7])).resolve_right
          (by linarith only [n0n u0]),
        fun w hw => ?_, fun w => by simp [F], by rw [ni, uT f.linearIsometry.injective, fc]⟩
      rw [← hV] at hw; cases sw <;> simp only [u0, Bool.false_eq_true, ↓reduceIte,
        zB, sub_zero] at hw ⊢
      · obtain ⟨k, l, rfl⟩ := hw
        rw [zA, z7, izl, add_zero]; exact (wI gl i k).1
      · obtain ⟨l, k, rfl⟩ := hw
        rw [zA, z7, izl, zero_add]; exact (wI gl i k).1
    rintro (⟨i, rfl, rfl⟩ | ⟨j, rfl, rfl⟩)
    · exact gp false p q hp hq i rfl
    · exact gp true q p hq hp j rfl
private lemma zE {p q : ℕ} (hp : 3 ≤ p) (hq : 3 ≤ q) : (DP p q).card = p * q ∧ uX 4 (DP p q) ∧
    CC (DP p q) 0 ∧ ¬ HP (DP p q) ∧
    (∀ u d, FQ (DP p q) 0 u d ↔ (∃ i : Fin p, u = z6 (wG p i) 0 ∧ d = w5 p) ∨
      (∃ j : Fin q, u = z6 0 (wG q j) ∧ d = w5 q)) := by
  classical
  obtain ⟨_, _, _, xM, _, _, yP, _, _, _⟩ := w9 hp
  obtain ⟨_, _, _, xd, _, _, ys, _, _, _⟩ := w9 hq; obtain ⟨nQ, _, _⟩ := wO hp
  obtain ⟨tu, _, _⟩ := wO hq; have qcR : Function.Injective (wE p) := fun _ _ h =>
    wC (smul_right_injective _ (inv_ne_zero xM.ne') h)
  have qcS : Function.Injective (wE q) := fun _ _ h =>
    wC (smul_right_injective _ (inv_ne_zero xd.ne') h)
  have xg : (DP p q).card = p * q := by
    have xG : DP p q = univ.image (fun ij : Fin p × Fin q => DV p q ij.1 ij.2) := by
      ext w; simp [zB]
    rw [xG, card_image_of_injective _ fun a b h => by
      simp only [zA] at h; refine Prod.ext (qcR (by
                    apply f2e
                    · exact cga (fun z : Euc 4 => z.ofLp 0) h
                    · exact cga (fun z : Euc 4 => z.ofLp 1) h))
        (qcS (by
                    apply f2e
                    · exact cga (fun z : Euc 4 => z.ofLp 2) h
                    · exact cga (fun z : Euc 4 => z.ofLp 3) h)),
      card_univ, card_prod, card_fin, card_fin]
  have vW : CC (DP p q) 0 := by
    refine ⟨√((sin (pi / (p : ℝ)))⁻¹ ^ 2 +
      (sin (pi / (q : ℝ)))⁻¹ ^ 2), sp0 (add_pos (sqp (ivp xM)) (sqp (ivp xd))), fun w hw => ?_⟩
    obtain ⟨i, j, rfl⟩ := zB.mp hw
    rw [dzr, ← sqrt_sq (n0n _), zA, z8]; simp [wE, norm_smul, w7, norm_eq_abs, sq_abs]
  have gC := zEg (p := p) (q := q) hp hq
  have xL : finrank ℝ (affineSpan ℝ (DP p q : Set (Euc 4))).direction = 4 := by
    have h1 : ∀ z ∈ (affineSpan ℝ (wF p : Set (Euc 2))).direction,
        z6a z ∈ (affineSpan ℝ (DP p q : Set (Euc 4))).direction := fun z hz => by
      rw [das] at hz; refine span_induction (fun _ ⟨a, ha, b, hb, he⟩ => ?_)
        (z6a.map_zero.symm ▸ Submodule.zero_mem _)
        (fun _ _ _ _ a b => (z6a.map_add _ _).symm ▸ add_mem _ a b)
        (fun t _ _ h1 => by rw [map_smul]; exact smul_mem _ t h1) hz
      obtain ⟨i1, rfl⟩ : ∃ i, wE p i = a := Set.mem_range.mp ((Set.Finite.mem_toFinset _).mp ha)
      obtain ⟨i2, rfl⟩ : ∃ i, wE p i = b := Set.mem_range.mp ((Set.Finite.mem_toFinset _).mp hb)
      rw [← he]; convert vmd (sas (DP p q : Set (Euc 4)) (zB.mpr ⟨i1, ⟨0, by omega⟩, rfl⟩))
        (sas _ (zB.mpr ⟨i2, ⟨0, by omega⟩, rfl⟩)) using 1
      rw [zA, zA]; exact f4e rfl rfl (sub_self _).symm (sub_self _).symm
    have h2 : ∀ z ∈ (affineSpan ℝ (wF q : Set (Euc 2))).direction,
        z6b z ∈ (affineSpan ℝ (DP p q : Set (Euc 4))).direction := fun z hz => by
      rw [das] at hz; refine span_induction (fun _ ⟨a, ha, b, hb, he⟩ => ?_)
        (z6b.map_zero.symm ▸ Submodule.zero_mem _)
        (fun _ _ _ _ a b => (z6b.map_add _ _).symm ▸ add_mem _ a b)
        (fun t _ _ h1 => by rw [map_smul]; exact smul_mem _ t h1) hz
      obtain ⟨j1, rfl⟩ : ∃ j, wE q j = a := Set.mem_range.mp ((Set.Finite.mem_toFinset _).mp ha)
      obtain ⟨j2, rfl⟩ : ∃ j, wE q j = b := Set.mem_range.mp ((Set.Finite.mem_toFinset _).mp hb)
      rw [← he]; convert vmd (sas (DP p q : Set (Euc 4)) (zB.mpr ⟨⟨0, by omega⟩, j1, rfl⟩))
        (sas _ (zB.mpr ⟨⟨0, by omega⟩, j2, rfl⟩)) using 1
      rw [zA, zA]; exact f4e (sub_self _).symm (sub_self _).symm rfl rfl
    have nN := eq_top_of_finrank_eq (nQ.2.1.trans (fef).symm)
    have htq := eq_top_of_finrank_eq (tu.2.1.trans (fef).symm); refine uU fun k => ?_
    rcases k with ⟨_ | _ | _ | _ | _, _⟩
    · convert h1 (single 0 1) (nN.symm ▸ mem_top) using 1
      exact f4e rfl rfl rfl rfl
    · convert h1 (single 1 1) (nN.symm ▸ mem_top) using 1
      exact f4e rfl rfl rfl rfl
    · convert h2 (single 0 1) (htq.symm ▸ mem_top) using 1
      exact f4e rfl rfl rfl rfl
    · convert h2 (single 1 1) (htq.symm ▸ mem_top) using 1; exact f4e rfl rfl rfl rfl
    · omega
  have xN : uX 4 (DP p q) := by
    refine ⟨⟨_, zB.mpr ⟨⟨0, by omega⟩, ⟨0, by omega⟩, rfl⟩⟩, xL, ?_, ?_, fun h => by cases h⟩
    · intro x hx y hy
      obtain ⟨i1, j1, rfl⟩ := zB.mp hx; obtain ⟨i2, j2, rfl⟩ := zB.mp hy
      have ss : ∀ (e1 e2 : Euc 2 ≃ₗᵢ[ℝ] Euc 2), (∀ v, e1 (e1 v) = v) → (∀ v, e2 (e2 v) = v) →
          (∀ i, ∃ i', e1 (wE p i) = wE p i') → (∀ j, ∃ j', e2 (wE q j) = wE q j') →
          e1 (wE p i1) = wE p i2 → e2 (wE q j1) = wE q j2 →
          ∃ e : Euc 4 ≃ᵃⁱ[ℝ] Euc 4, (∀ w, w ∈ DP p q ↔ e w ∈ DP p q) ∧
            e (DV p q i1 j1) = DV p q i2 j2 :=
        fun e1 e2 iv1 iv2 cl1 cl2 m1 m2 => by
          let e := (zC e1 e2).toAffineIsometryEquiv
          have vS : ∀ i j, e (DV p q i j) = z6 (e1 (wE p i)) (e2 (wE q j)) := fun i j => by
            rw [zA]; exact congr_arg₂ z6 (cga e1 (by apply f2e <;> rfl))
              (cga e2 (by apply f2e <;> rfl))
          refine ⟨e, w3 e (fun z => by
              have hz : ∀ w, e w = z6 (e1 (toLp 2 ![w.ofLp 0, w.ofLp 1]))
                  (e2 (toLp 2 ![w.ofLp 2, w.ofLp 3])) := fun _ => rfl
              have yG : ∀ v : Euc 2, (toLp 2 ![v.ofLp 0, v.ofLp 1] : Euc 2) = v :=
                fun v => by apply f2e <;> rfl
              rw [hz, hz]; exact (congr_arg₂ z6 ((cga e1 (yG _)).trans (iv1 _))
                ((cga e2 (yG _)).trans (iv2 _))).trans (z9 z).symm)
            (fun w hw => by
              obtain ⟨i, j, rfl⟩ := zB.mp hw; obtain ⟨i', hi'⟩ := cl1 i; obtain ⟨j', hj'⟩ := cl2 j
              rw [vS, hi', hj']; exact zB.mpr ⟨i', j', zA p q i' j'⟩),
            by rw [vS, m1, m2, ← zA]⟩
      refine ss (wK (2 * pi * ((i1.1 + i2.1 : ℕ) : ℝ) / (p : ℝ)))
        (wK (2 * pi * ((j1.1 + j2.1 : ℕ) : ℝ) / (q : ℝ)))
        (fun v => (wK _).symm_apply_apply v) (fun v => (wK _).symm_apply_apply v)
        (fun i => ⟨_, by
          have h := wM (show 1 ≤ p by omega) (i1.1 + i2.1) i
          simp only [wE, map_smul]; rw [h]⟩)
        (fun j => ⟨_, by
          have h := wM (show 1 ≤ q by omega) (j1.1 + j2.1) j
          simp only [wE, map_smul]; rw [h]⟩) ?_ ?_
      · have h := wM (show 1 ≤ p by omega) (i1.1 + i2.1) i1
        have hm : (i1.1 + i2.1 + p - i1.1) % p = i2.1 := by
          rw [show i1.1 + i2.1 + p - i1.1 = i2.1 + p by omega, add_mod_right, nme i2.2]
        simp only [wE, map_smul]; rw [h]; simp only [hm]
      · have h := wM (show 1 ≤ q by omega) (j1.1 + j2.1) j1
        have hm : (j1.1 + j2.1 + q - j1.1) % q = j2.1 := by
          rw [show j1.1 + j2.1 + q - j1.1 = j2.1 + q by omega, add_mod_right, nme j2.2]
        simp only [wE, map_smul]; rw [h]; simp only [hm]
    · intro F ⟨u, d, hu, xJ, hF, hFd⟩
      rcases (gC u d).mp ⟨F, hu, fun v hv => by simpa only [sub_zero] using xJ v hv,
        fun v => by simpa only [sub_zero] using hF v, hFd⟩ with ⟨i, rfl, rfl⟩ | ⟨j, rfl, rfl⟩
      · obtain ⟨f, xh⟩ := zD (q := q) hp false i
        exact ⟨f, wU (wF q), by rw [← xh]; ext w; exact hF w, z5 tu⟩
      · obtain ⟨f, xh⟩ := zD (q := p) hq true j
        exact ⟨f, wU (wF p), by rw [← xh]; ext w; exact hF w, z5 nQ⟩
  exact ⟨xg, xN, vW, uS xL vW fun u d h => by
    rcases (gC u d).mp h with ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩
    exacts [(w9 hp).2.2.2.2.2.2.1, (w9 hq).2.2.2.2.2.2.1], gC⟩
private noncomputable def zF : ∀ (m : ℕ), Finset (Euc 4) → Finset (Euc (4 + m))
  | 0, V => V
  | m + 1, V => wU (zF m V)
private noncomputable def zG : ∀ (m : ℕ), Euc 4 → Euc (4 + m)
  | 0, v => v
  | m + 1, v => wQ (zG m v) 0
private lemma zH : ∀ (m : ℕ) (v : Euc 4) (k : Fin (4 + m)),
    (zG m v).ofLp k = if hk : k.1 < 4 then v.ofLp ⟨k.1, hk⟩ else 0
  | 0, v, k => by rw [dif_pos k.2]; rfl
  | m + 1, v, k => by
    refine lastCases ?_ (fun j => ?_) k
    · have : ¬ 4 + m < 4 := by omega
      simp [zG, wQ, this]
    · simp only [zG, wQ, snoc_castSucc]; rw [zH m v j]; rfl
private lemma zI (m : ℕ) (v w : Euc 4) : inner ℝ (zG m v) (zG m w) = inner ℝ v w := by
  induction m with
  | zero => rfl
  | succ m ih => simp [zG, wR, ih]
private lemma zJ (m : ℕ) (v : Euc 4) : ‖zG m v‖ = ‖v‖ := (sq_eq_sq₀ (n0n _) (n0n _)).mp (by
    simp only [← ris, zI])
private noncomputable def zK (p q m : ℕ) (k : Fin (p + q + 2 * m)) : Euc (4 + m) × ℝ :=
  if h1 : k.1 < p then (zG m (z6 (wG p ⟨k.1, h1⟩) 0), w5 p)
  else if _ : k.1 < p + q then (zG m (z6 0 (wG q ⟨k.1 - p, by omega⟩)), w5 q)
  else
    let t := k.1 - (p + q)
    (single ⟨4 + t / 2, by omega⟩ (wP (t % 2 == 1)), 1)
private lemma zL {p q : ℕ} (hp : 3 ≤ p) (hq : 3 ≤ q) (m : ℕ) : uX (4 + m) (zF m (DP p q)) ∧
    CC (zF m (DP p q)) 0 ∧ ¬ HP (zF m (DP p q)) ∧
    (∀ u d, FQ (zF m (DP p q)) 0 u d ↔ ∃ k, zK p q m k = (u, d)) := by
  obtain ⟨_, eZ, bx, _, hdf⟩ := zE hp hq
  have bX : ∀ r : ℕ, uX (4 + r) (zF r (DP p q)) ∧ CC (zF r (DP p q)) 0 ∧
      (∀ u d, FQ (zF r (DP p q)) 0 u d ↔ (∃ i : Fin p, u = zG r (z6 (wG p i) 0) ∧ d = w5 p) ∨
        (∃ l : Fin q, u = zG r (z6 0 (wG q l)) ∧ d = w5 q) ∨
        (∃ (j : Fin r) (b : Bool), u = single ⟨4 + j.1, by omega⟩ (wP b) ∧ d = 1)) := by
    intro r; induction r with
    | zero =>
      exact ⟨eZ, bx, fun u d => by dsimp [zF]; rw [hdf u d]; simp [zG]⟩
    | succ r ih =>
      obtain ⟨hu, ⟨R, _, hRd⟩, hf⟩ := ih; refine ⟨match r, hu with
        | 0, h0 => z5 h0 | r' + 1, h1 => z5 (k := 4 + r') h1,
        ⟨√(R ^ 2 + 1), sp0 (add_pos_of_nonneg_of_pos (s0n R) one_pos), fun w hw => ?_⟩,
        fun u d => ?_⟩
      · obtain ⟨v, hv, b, rfl⟩ := wV.mp hw
        have hvd : ‖v‖ = R := dzr v ▸ hRd v hv; rw [dzr, ← sqrt_sq (n0n _), wS, hvd, wPs]
      · have g6 : FQ (zF (r + 1) (DP p q)) 0 u d ↔ (∃ u0 d0, FQ (zF r (DP p q)) 0 u0 d0 ∧
              u = wQ u0 0 ∧ d = d0) ∨ (∃ b : Bool, u = wQ 0 (wP b) ∧ d = 1) := by
          exact match r, hu with
            | 0, yS => wW yS.2.1 u d
            | 1, gj => wW gj.2.1 u d
            | r'' + 2, xu => wW (m := 4 + r'') xu.2.1 u d
        rw [g6]; have xM : ∀ (j : Fin r) (b : Bool),
            wQ (single ⟨4 + j.1, by omega⟩ (wP b) : Euc (4 + r)) 0 =
              (single ⟨4 + j.1, by omega⟩ (wP b) : Euc (4 + (r + 1))) := by
          intro j b; ext t; refine lastCases ?_ (fun i => ?_) t
          · have xF : (last (4 + r)).1 ≠ 4 + j.1 := by
              have h1 : (last (4 + r)).1 = 4 + r := rfl; have h2 : j.1 < r := j.2; omega
            simp only [wQ, snoc_last, PiLp.single_apply, ext_iff, xF, ↓reduceIte]
          · simp only [wQ, snoc_castSucc, PiLp.single_apply, ext_iff, Fin.val_castSucc]
        have hsl : ∀ b : Bool, (wQ (0 : Euc (4 + r)) (wP b) : Euc (4 + (r + 1))) =
            single ⟨4 + r, Nat.add_lt_add_left (Nat.lt_succ_self r) 4⟩ (wP b) := fun b => by
          ext t; refine lastCases ?_ (fun i => ?_) t
          · simp only [wQ, snoc_last, PiLp.single_apply, ext_iff, Fin.val_last]
            exact (if_pos rfl).symm
          · simp only [wQ, snoc_castSucc, PiLp.zero_apply, PiLp.single_apply, ext_iff,
            Fin.val_castSucc]
            rw [if_neg (show i.1 ≠ 4 + r by have hi : i.1 < 4 + r := i.2; omega)]
        constructor
        · rintro (⟨u0, d0, h0, rfl, yz⟩ | ⟨b, rfl, rfl⟩)
          · subst yz; rcases (hf u0 d).mp h0 with ⟨i, rfl, rfl⟩ | ⟨l, rfl, rfl⟩ | ⟨j, b, rfl, rfl⟩
            · exact Or.inl ⟨i, rfl, rfl⟩
            · exact Or.inr (Or.inl ⟨l, rfl, rfl⟩)
            · exact Or.inr (Or.inr ⟨j.castSucc, b, xM j b, rfl⟩)
          · exact Or.inr (Or.inr ⟨last r, b, hsl b, rfl⟩)
        · rintro (⟨i, rfl, rfl⟩ | ⟨l, rfl, rfl⟩ | ⟨j, b, rfl, rfl⟩)
          · exact Or.inl ⟨_, _, (hf _ _).mpr (Or.inl ⟨i, rfl, rfl⟩), rfl, rfl⟩
          · exact Or.inl ⟨_, _, (hf _ _).mpr (Or.inr (Or.inl ⟨l, rfl, rfl⟩)), rfl, rfl⟩
          · refine lastCases ?_ (fun j0 => ?_) j
            · exact Or.inr ⟨b, (hsl b).symm, rfl⟩
            · exact Or.inl ⟨_, _, (hf _ _).mpr (Or.inr (Or.inr ⟨j0, b, rfl, rfl⟩)),
                (xM j0 b).symm, rfl⟩
  obtain ⟨hu, hc, hf⟩ := bX m; have xj : ∀ u d, FQ (zF m (DP p q)) 0 u d ↔
      ∃ k, zK p q m k = (u, d) := fun u d => (hf u d).trans ⟨fun h => by
      rcases h with ⟨i, rfl, rfl⟩ | ⟨l, rfl, rfl⟩ | ⟨j, b, rfl, rfl⟩
      · exact ⟨⟨i.1, by omega⟩, by simp [zK, i.2]⟩
      · refine ⟨⟨p + l.1, by omega⟩, ?_⟩
        simp [zK, show ¬ p + l.1 < p by omega, show p + l.1 < p + q by omega]
      · let nf : ℕ := if b then 1 else 0
        refine ⟨⟨p + q + (2 * j.1 + nf), by cases b <;> dsimp [nf] <;> omega⟩, ?_⟩
        have h1 : ¬ p + q + (2 * j.1 + nf) < p := by omega
        have h2 : ¬ p + q + (2 * j.1 + nf) < p + q := by omega
        have h3 : (2 * j.1 + nf) / 2 = j.1 := by cases b <;> dsimp [nf] <;> omega
        have vT : ((2 * j.1 + nf) % 2 == 1) = b := by dsimp [nf]; cases b <;> simp [Nat.add_mod]
        simp only [zK, h1, h2, ↓reduceDIte, Nat.add_sub_cancel_left, h3, vT],
    fun ⟨k, hk⟩ => by
      dsimp [zK] at hk; split_ifs at hk with h1 h2
      · obtain ⟨rfl, rfl⟩ := Prod.mk.inj hk; exact Or.inl ⟨⟨k.1, h1⟩, rfl, rfl⟩
      · obtain ⟨rfl, rfl⟩ := Prod.mk.inj hk
        exact Or.inr (Or.inl ⟨⟨k.1 - p, by omega⟩, rfl, rfl⟩)
      · obtain ⟨rfl, rfl⟩ := Prod.mk.inj hk
        exact Or.inr (Or.inr ⟨⟨(k.1 - (p + q)) / 2, by omega⟩, (k.1 - (p + q)) % 2 == 1, rfl, rfl⟩)⟩
  have wr : (∀ u d, FQ (zF m (DP p q)) 0 u d → 0 < d) →
      ¬ HP (zF m (DP p q)) := fun xD => by
    exact match m, hu, hc, xD with
      | 0, h0, c0, p0 => uS h0.2.1 c0 p0
      | 1, h1, c1, p1 => uS h1.2.1 c1 p1
      | m'' + 2, h2, c2, p2 => uS (k := 4 + m'') h2.2.1 c2 p2
  refine ⟨hu, hc, wr fun u d h => ?_, xj⟩
  rcases (hf u d).mp h with ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, _, _, rfl⟩
  · exact (w9 hp).2.2.2.2.2.2.1
  · exact (w9 hq).2.2.2.2.2.2.1
  · exact one_pos
private lemma zM : cos (2 * pi / 5) = (√5 - 1) / 4 := by
  set c := cos (2 * pi / 5); have h1 : cos (4 * pi / 5) = 2 * c ^ 2 - 1 := by
    rw [show 4 * pi / 5 = 2 * (2 * pi / 5) by ring, cos_two_mul]
  have h2 : cos (6 * pi / 5) = 4 * c ^ 3 - 3 * c := by
    rw [show 6 * pi / 5 = 3 * (2 * pi / 5) by ring, cos_three_mul]
  have xG : cos (6 * pi / 5) = cos (4 * pi / 5) := by
    rw [← cng (4 * pi / 5), show 6 * pi / 5 = -(4 * pi / 5) + 2 * pi by ring, cos_add_two_pi]
  have qdg : 0 < c := cos_pos_of_mem_Ioo ⟨by linarith only [pps], by linarith only [pps]⟩
  have dK : c < 1 := (w9 (by omega : 3 ≤ 5)).2.2.2.2.2.2.2.2.2
  have hq : 4 * c ^ 2 + 2 * c - 1 = 0 :=
    (mul_eq_zero.mp (show (c - 1) * (4 * c ^ 2 + 2 * c - 1) = 0 by linarith)).resolve_left
      (by linarith)
  have hs : (2 * c + 1 / 2) ^ 2 = (√5 / 2) ^ 2 := by
    rw [div_pow, sqs p05.le]; linarith only [hq]
  linarith [(sq_eq_sq₀ (by linarith) (half_pos (sp0 p05)).le).mp hs]
private lemma zN : 623 / 1000 < cos (2 * pi / 7) ∧ cos (2 * pi / 7) < 5 / 8 ∧
    w5 7 ^ 2 < 13 / 3 ∧ 19 < w5 14 ^ 2 ∧ w5 7 ^ 2 ≤ (2 * cos (2 * pi / 7) - 1) * w5 14 ^ 2 := by
  set c := cos (2 * pi / 7); have dG : 1 / 2 < c := by
    exact cos_pi_div_three ▸ clt (by linarith only [pps]) (by linarith only [pps])
      (by linarith only [pps])
  have dK : c < 1 := (w9 (Nat.le_add_left 3 4)).2.2.2.2.2.2.2.2.2
  have h8 : cos (8 * pi / 7) = 8 * c ^ 4 - 8 * c ^ 2 + 1 := by
    have : cos (4 * pi / 7) = 2 * c ^ 2 - 1 := by
      rw [show 4 * pi / 7 = 2 * (2 * pi / 7) by ring, cos_two_mul]
    rw [show 8 * pi / 7 = 2 * (4 * pi / 7) by ring, cos_two_mul, this]; ring
  have h6 : cos (6 * pi / 7) = 4 * c ^ 3 - 3 * c := by
    rw [show 6 * pi / 7 = 3 * (2 * pi / 7) by ring, cos_three_mul]
  have xG : cos (8 * pi / 7) = cos (6 * pi / 7) := by
    rw [← cng (6 * pi / 7), show 8 * pi / 7 = -(6 * pi / 7) + 2 * pi by ring, cos_add_two_pi]
  have b9 : 8 * c ^ 3 + 4 * c ^ 2 - 4 * c - 1 = 0 := (mul_eq_zero.mp
    (show (c - 1) * (8 * c ^ 3 + 4 * c ^ 2 - 4 * c - 1) = 0 by linarith)).resolve_left (by linarith)
  have s5 : 623 / 1000 < c := by
    by_contra h; set q := 8 * c ^ 2 + 1123 / 125 * c + 199629 / 125000
    have : (c - 623 / 1000) * q = 631133 / 125000000 := by dsimp [q]; linear_combination b9
    linarith [mul_nonpos_of_nonpos_of_nonneg (by linarith : c - 623 / 1000 ≤ 0)
      (show 0 ≤ q by dsimp only [q]; linarith only [dG, s0n c])]
  have tz : c < 5 / 8 := not_le.mp fun h => (mul_nonneg (sub_nonneg.mpr h)
    (show 0 ≤ 8 * c ^ 2 + 9 * c + 13 / 8 by linarith only [dG, s0n c])).not_gt
    ((show (c - 5 / 8) * _ = -1 / 64 by linear_combination b9).trans_lt (by linarith only))
  have b8 : w5 7 ^ 2 < 13 / 3 := by rw [(w9 (p := 7)).2.2.2.2.2.2.2.2.1, cast_ofNat,
                                       div_lt_iff₀ (by linarith)]; linarith
  set fd := cos (2 * pi / 14); have qdh : 2 * fd ^ 2 - 1 = c := by
    rw [← cos_two_mul, show 2 * (2 * pi / 14) = 2 * pi / 7 by ring]
  have qcT : 0 < fd := cos_pos_of_mem_Ioo ⟨by linarith only [pps], by linarith only [pps]⟩
  have qdi : 9 / 10 < fd := wY qcT.le (by linarith); have qdj : fd < 1 := by
    simpa only [fd, cast_ofNat] using (w9 (p := 14)).2.2.2.2.2.2.2.2.2
  have rx : 19 < w5 14 ^ 2 := by rw [(w9 (p := 14)).2.2.2.2.2.2.2.2.1, cast_ofNat,
                                     lt_div_iff₀ (by linarith)]; linarith
  refine ⟨s5, tz, b8, rx, by linarith [mul_le_mul (show 6 / 25 ≤ 2 * c - 1 by linarith) rx.le
                                    (by norm_num) (by linarith)]⟩
private lemma zO {p : ℕ} (hp : 3 ≤ p) {i1 i2 : Fin p} (xF : i2 ≠ i1)
    (rS : i2.1 ≠ (i1.1 + 1) % p) (fo : i1.1 ≠ (i2.1 + 1) % p) {x : Euc 2} {r : ℝ}
    (hr : 0 < r) (h1 : inner ℝ (wG p i1) x = r)
    (h2 : inner ℝ (wG p i2) x = r) :
    ∃ k : Fin p, k ≠ i1 ∧ k ≠ i2 ∧ r < inner ℝ (wG p k) x := by
  have pS : ∀ a b : Fin p, let d := (b.1 + p - a.1) % p
      2 ≤ d → 2 * d ≤ p → inner ℝ (wG p a) x = r → inner ℝ (wG p b) x = r →
      ∃ k : Fin p, k ≠ a ∧ k ≠ b ∧ r < inner ℝ (wG p k) x := by
    intro a b d gM hdle ha hb; let k : Fin p := ⟨(a.1 + 1) % p, nml _ a.pos⟩
    have x3 : k ≠ a := fun h => by
      have := cga Fin.val h; dsimp [k] at this; by_cases xE : a.1 + 1 < p
      · rw [nme xE] at this; omega
      · rw [show a.1 + 1 = p by omega, mod_self] at this; omega
    have vz : k ≠ b := fun h => by
      have yk : b.1 = (a.1 + 1) % p := h ▸ rfl; have : d = 1 := by
        dsimp [d]; rw [yk]; by_cases xE : a.1 + 1 < p
        · rw [nme xE, show a.1 + 1 + p - a.1 = 1 + p by omega, add_mod_right, nme]
        · rw [show a.1 + 1 = p by omega, mod_self, zero_add,
            show p - a.1 = 1 by omega, nme]
      omega
    refine ⟨k, x3, vz, ?_⟩
    have xK : (0 : ℝ) < (p : ℝ) := by exact_mod_cast (show 0 < p by omega)
    let t0 := (2 * (a.1 : ℝ) + 1) * pi / (p : ℝ); let α := 2 * pi / (p : ℝ)
    let β := 2 * ((d - 1 : ℕ) : ℝ) * pi / (p : ℝ); have sm : wG p k = w6 (t0 + α) := by
      rw [wG]; by_cases xE : a.1 + 1 < p
      · simp only [k, nme xE, cast_add, cast_one]
        congr 1; dsimp only [t0, α]; ring
      · have hap : a.1 + 1 = p := by omega
        simp only [k, hap, mod_self, cast_zero]; have : t0 + α = pi / (p : ℝ) + 2 * pi := by
          dsimp [t0, α]; have h' : (a.1 : ℝ) + 1 = (p : ℝ) := by exact_mod_cast hap
          refine mrc xK.ne' ?_; simp only [add_mul, dc0 _ xK.ne']; rw [← h']; ring
        dsimp only [w6]; rw [this, cos_add_two_pi, sin_add_two_pi, mul_zero, zero_add, one_mul]
    have vk : wG p b = w6 (t0 + α + β) := by
      rw [wG]; have xc : ((d - 1 : ℕ) : ℝ) = (d : ℝ) - 1 := by
        rw [cast_sub (show 1 ≤ d by omega), cast_one]
      by_cases xJ : a.1 ≤ b.1
      · have bx : (b.1 : ℝ) = (a.1 : ℝ) + (d : ℝ) := by
          dsimp [d]; rw [show b.1 + p - a.1 = (b.1 - a.1) + p by omega, add_mod_right,
            nme, cast_sub xJ]; ring
        congr 1; dsimp only [t0, α, β]; rw [xc, bx]; ring
      · have bx : (b.1 : ℝ) = (a.1 : ℝ) + (d : ℝ) - (p : ℝ) := by
          dsimp [d]; rw [nme, cast_sub (by omega), cast_add]; ring
        have : (2 * (b.1 : ℝ) + 1) * pi / (p : ℝ) = (t0 + α + β) - 2 * pi := by
          dsimp only [t0, α, β]; rw [xc, bx]; refine mrc xK.ne' ?_;
            simp only [sub_mul, add_mul, dc0 _ xK.ne']; ring
        rw [this]; exact f2e (cos_sub_two_pi _) (sin_sub_two_pi _)
    have hα0 : 0 < α := dvp p2p xK
    have hβ0 : 0 < β := dvp (mul_pos (mul_pos two_pos (cast_pos.mpr (by omega))) pps) xK
    have sJ : α + β ≤ pi := by
      have xc : ((d - 1 : ℕ) : ℝ) = (d : ℝ) - 1 := by
        rw [cast_sub (show 1 ≤ d by omega), cast_one]
      rw [show α + β = 2 * (d : ℝ) * pi / (p : ℝ) by dsimp only [α, β]; rw [xc]; ring,
        div_le_iff₀ xK]
      have : 2 * (d : ℝ) ≤ (p : ℝ) := by exact_mod_cast hdle
      linarith only [mlr this pps.le]
    rcases eq_or_lt_of_le sJ with hpi | xE
    · exfalso; rw [vk, add_assoc, hpi, show w6 (t0 + pi) = -w6 t0 by
        exact f2e (cos_add_pi _) (sin_add_pi _), inner_neg_left] at hb
      change inner ℝ (w6 t0) x = r at ha; linarith
    · have cA : sin (α + β) • w6 (t0 + α) = sin β • w6 t0 + sin α • w6 (t0 + α + β) := by
        have yf : cos t0 = cos ((t0 + α) - α) := by congr 1; ring
        have yM : sin t0 = sin ((t0 + α) - α) := by congr 1; ring
        apply f2e <;> simp only [w6, Fin.isValue, PiLp.add_apply, PiLp.smul_apply,
            smul_eq_mul, cons_val_zero, cons_val_one, cons_val_fin_one]
        · rw [yf, cos_sub, cos_add (t0 + α) β, sin_add α β]; ring
        · rw [yM, sin_sub, sin_add (t0 + α) β, sin_add α β]; ring
      have xM : 0 < sin (α + β) := spp (by linarith) xE
      have hsa : 0 < sin α := spp hα0 (by linarith); have fW : 0 < sin β := spp hβ0 (by linarith)
      have dJ : cos α < 1 := cos_zero ▸ clt le_rfl (by linarith) hα0
      have dH : cos β < 1 := cos_zero ▸ clt le_rfl (by linarith) hβ0
      have xm : sin (α + β) < sin β + sin α := by
        rw [sin_add]; linarith only [mtl dH hsa, mtl dJ fW]
      have bo : sin (α + β) * inner ℝ (wG p k) x = (sin β + sin α) * r := by
        rw [sm, ← real_inner_smul_left, cA, ial, isl, isl]
        change sin β * inner ℝ (wG p a) x + sin α * inner ℝ (w6 (t0 + α + β)) x = _
        rw [ha, ← vk, hb]; ring
      exact lt_of_mul_lt_mul_left (bo.symm ▸ mtr (by assumption) xm) xM.le
  let d := (i2.1 + p - i1.1) % p; have b7 : 2 ≤ d ∧ d ≤ p - 2 := by
    have hltp : d < p := nml _ (by omega); have h0 : d ≠ 0 := fun h => xF (fex (by
      rcases Nat.dvd_of_mod_eq_zero h with ⟨t, ht⟩
      have gH : t = 1 := by
        rcases t with _ | _ | t
        · simp at ht; omega
        · rfl
        · have fx : 2 * p ≤ (t + 2) * p := Nat.mul_le_mul_right p (by omega)
          have yA := i1.2; have yr := i2.2; have xS : i2.1 + p - i1.1 = p * (t + 2) := ht
          rw [Nat.mul_comm] at xS; omega
      rw [gH, mul_one] at ht; omega))
    have h1' : d ≠ 1 := fun h => rS (by
      dsimp [d] at h; by_cases xE : i1.1 + 1 < p <;> by_cases xJ : i1.1 ≤ i2.1
      · rw [nme xE]; rw [show i2.1 + p - i1.1 = (i2.1 - i1.1) + p by omega,
          add_mod_right, nme] at h; omega
      · rw [nme xE]; rw [nme] at h; omega
      · rw [show i1.1 + 1 = p by omega, mod_self]; omega
      · rw [show i1.1 + 1 = p by omega, mod_self]; rw [nme] at h; omega)
    have yW : d ≠ p - 1 := fun h => fo (by
      dsimp [d] at h; by_cases xE : i2.1 + 1 < p <;> by_cases xJ : i1.1 ≤ i2.1
      · rw [nme xE]; rw [show i2.1 + p - i1.1 = (i2.1 - i1.1) + p by omega,
          add_mod_right, nme] at h; omega
      · rw [nme xE]; rw [nme] at h; omega
      · rw [show i2.1 + 1 = p by omega, mod_self]
        rw [show i2.1 + p - i1.1 = (i2.1 - i1.1) + p by omega, add_mod_right,
          nme] at h; omega
      · omega)
    omega
  by_cases h2d : 2 * d ≤ p
  · exact pS i1 i2 b7.1 h2d h1 h2
  · have gs : (i1.1 + p - i2.1) % p = p - d := by
      dsimp [d]; by_cases xJ : i1.1 < i2.1
      · rw [show i2.1 + p - i1.1 = (i2.1 - i1.1) + p by omega, add_mod_right,
          nme, nme]; omega
      · have xm : i2.1 < i1.1 := by omega
        have g8 : (i2.1 + p - i1.1) % p = i2.1 + p - i1.1 := nme
        have vT : (i1.1 + p - i2.1) % p = i1.1 - i2.1 := by
          rw [show i1.1 + p - i2.1 = (i1.1 - i2.1) + p by omega, add_mod_right, nme]
        rw [g8, vT]; omega
    obtain ⟨k, hk2, yk, tw⟩ := pS i2 i1 (by omega) (by omega) h2 h1; exact ⟨k, yk, hk2, tw⟩
private lemma zP {u1 u2 u3 x : Euc 2} (h1 : ‖u1‖ = 1) (h2 : ‖u2‖ = 1)
    (h3 : ‖u3‖ = 1) {r : ℝ} (hr : 0 < r) (yA : inner ℝ u1 x = r) (yr : inner ℝ u2 x = r)
    (eG : inner ℝ u3 x = r) : u1 = u2 ∨ u1 = u3 ∨ u2 = u3 := by
  by_contra h; rcases not_or.mp h with ⟨yg, h'⟩; rcases not_or.mp h' with ⟨h13, h23⟩
  have hxs : 0 < x.ofLp 0 ^ 2 + x.ofLp 1 ^ 2 := by
    by_contra h0; have s0 := s0n (x.ofLp 0); have s1 := s0n (x.ofLp 1)
    have xt : x = 0 := f2e (sq_eq_zero_iff.mp (by linarith)) (sq_eq_zero_iff.mp (by linarith))
    rw [xt, izr] at yA; linarith
  let v : Euc 2 := toLp 2 ![-x.ofLp 1, x.ofLp 0]; have yh : ∀ u : Euc 2, ‖u‖ = 1 → inner ℝ u x = r →
      (inner ℝ u v) ^ 2 = x.ofLp 0 ^ 2 + x.ofLp 1 ^ 2 - r ^ 2 := fun u hu hiu => by
    have eF : u.ofLp 0 ^ 2 + u.ofLp 1 ^ 2 = 1 := by
      have := cga (· ^ 2) hu; simpa [EuclideanSpace.norm_eq, sum_univ_two,
        sq_sqrt (add_nonneg (sq_nonneg _) (sq_nonneg _))] using this
    have eB : (inner ℝ u x) ^ 2 + (inner ℝ u v) ^ 2 =
        (u.ofLp 0 ^ 2 + u.ofLp 1 ^ 2) * (x.ofLp 0 ^ 2 + x.ofLp 1 ^ 2) := by
      simp [v, inner, sum_univ_two]; ring
    rw [hiu, eF, one_mul] at eB; linarith
  have pB : ∀ a b : Euc 2, inner ℝ a x = r → inner ℝ b x = r →
      inner ℝ a v = inner ℝ b v → a = b := fun a b ha hb hab => by
    simp only [v, PiLp.inner_apply, fu2, RCLike.inner_apply, ctv,
      cons_val_zero, cons_val_one, cons_val_fin_one] at ha hb hab
    apply f2e
    · exact sub_eq_zero.mp ((mul_eq_zero.mp (show (a.ofLp 0 - b.ofLp 0) *
        (x.ofLp 0 ^ 2 + x.ofLp 1 ^ 2) = 0 by
          linear_combination x.ofLp 0 * (ha - hb) - x.ofLp 1 * hab)).resolve_right hxs.ne')
    · exact sub_eq_zero.mp ((mul_eq_zero.mp (show (a.ofLp 1 - b.ofLp 1) *
        (x.ofLp 0 ^ 2 + x.ofLp 1 ^ 2) = 0 by
          linear_combination x.ofLp 1 * (ha - hb) + x.ofLp 0 * hab)).resolve_right hxs.ne')
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp ((yh u1 h1 yA).trans (yh u2 h2 yr).symm) with he | he
  · exact yg (pB u1 u2 yA yr he)
  · rcases sq_eq_sq_iff_eq_or_eq_neg.mp ((yh u1 h1 yA).trans (yh u3 h3 eG).symm) with
      he' | he'
    · exact h13 (pB u1 u3 yA eG he')
    · exact h23 (pB u2 u3 yr eG (by linarith))
private def zQ {p q m : ℕ} (i : Fin p) : Fin (p + q + 2 * m) := ⟨i.1, by omega⟩
private def zR {p q m : ℕ} (l : Fin q) : Fin (p + q + 2 * m) := ⟨p + l.1, by omega⟩
private def zS {p q m : ℕ} (j : Fin m) (b : Bool) : Fin (p + q + 2 * m) :=
  ⟨p + q + (2 * j.1 + if b then 1 else 0), by cases b <;> dsimp <;> omega⟩
private def zT (r : ℕ) (a b : Fin r) : Prop := b.1 = (a.1 + 1) % r ∨ a.1 = (b.1 + 1) % r
private lemma zU (p q m : ℕ) : (∀ i, zK p q m (zQ i) = (zG m (z6 (wG p i) 0), w5 p)) ∧
    (∀ l, zK p q m (zR l) = (zG m (z6 0 (wG q l)), w5 q)) ∧
    (∀ j b, zK p q m (zS j b) = (single ⟨4 + j.1, by omega⟩ (wP b), 1)) ∧
    (∀ k : Fin (p + q + 2 * m), (∃ i, k = zQ i) ∨ (∃ l, k = zR l) ∨ (∃ j b, k = zS j b)) ∧
    (∀ (v : Euc 4) (j : Fin m) (b : Bool),
      inner ℝ (zG m v) (single ⟨4 + j.1, by omega⟩ (wP b)) = 0) :=
  ⟨fun i => by simp [zK, zQ, i.2],
   fun l => by simp [zK, zR, show ¬ p + l.1 < p by omega, show p + l.1 < p + q by omega],
   fun j b => by
    have h1 : ¬ (zS (p := p) (q := q) j b).1 < p := by dsimp [zS]; omega
    have h2 : ¬ (zS (p := p) (q := q) j b).1 < p + q := by dsimp [zS]; omega
    have hs : (zS (p := p) (q := q) j b).1 - (p + q) = 2 * j.1 + if b then 1 else 0 := by
      dsimp [zS]; omega
    have vT : ((2 * j.1 + if b then 1 else 0) % 2 == 1) = b := by cases b <;> simp [Nat.add_mod]
    have h3 : (2 * j.1 + if b then 1 else 0) / 2 = j.1 := by cases b <;> dsimp <;> omega
    simp only [zK, h1, h2, ↓reduceDIte, hs, h3, vT],
   fun k => by
    by_cases h1 : k.1 < p
    · exact Or.inl ⟨⟨k.1, h1⟩, rfl⟩
    · by_cases h2 : k.1 < p + q
      · exact Or.inr (Or.inl ⟨⟨k.1 - p, by omega⟩, fex (by dsimp [zR]; omega)⟩)
      · let t := k.1 - (p + q)
        exact Or.inr (Or.inr ⟨⟨t / 2, by omega⟩, t % 2 == 1,
          fex (by dsimp [zS]; by_cases ho : t % 2 = 1 <;> simp [ho] <;> omega)⟩),
   fun v j b => by rw [inner_single_right, zH]; simp⟩
private lemma zV {r : ℕ} (hr : 3 ≤ r) : (∀ a b : Fin r, (a.1 + 1) % r = (b.1 + 1) % r → a = b) ∧
    (∀ (l : Fin r) (t : ℕ), t < r → inner ℝ (wG r l) (wG r ⟨(l.1 + t) % r, nml _ l.pos⟩) =
        cos (2 * pi * (t : ℝ) / (r : ℝ))) ∧
    (∀ a b : Fin r, zT r a b → inner ℝ (wG r a) (wG r b) = cos (2 * pi / (r : ℝ))) ∧
    (∀ k a b : Fin r, zT r k a → zT r k b → a ≠ b → inner ℝ (wG r a) (wG r b) =
        2 * cos (2 * pi / (r : ℝ)) ^ 2 - 1) ∧
    (∀ i : Fin r, let im : Fin r := ⟨(i.1 + r - 1) % r, nml _ i.pos⟩
      (im.1 + 1) % r = i.1 ∧ (⟨(i.1 + 1) % r, nml _ i.pos⟩ : Fin r) ≠ im ∧
      ∀ k : Fin r, zT r i k ↔ k = ⟨(i.1 + 1) % r, nml _ i.pos⟩ ∨ k = im) := by
  have re : ∀ a b : Fin r, (a.1 + 1) % r = (b.1 + 1) % r → a = b := fun a b h => fex (by
    by_cases h1 : a.1 + 1 < r <;> by_cases h2 : b.1 + 1 < r
    · rw [nme h1, nme h2] at h; omega
    · rw [nme h1, show b.1 + 1 = r by omega, mod_self] at h; omega
    · rw [show a.1 + 1 = r by omega, mod_self, nme h2] at h; omega
    · omega)
  have ru : ∀ (l : Fin r) (t : ℕ), t < r →
      inner ℝ (wG r l) (wG r ⟨(l.1 + t) % r, nml _ l.pos⟩) =
        cos (2 * pi * (t : ℝ) / (r : ℝ)) := fun l t _ => by
    have yV : (0 : ℝ) < (r : ℝ) := by exact_mod_cast (show 0 < r by omega)
    rw [wG, wG, w8]; by_cases xE : l.1 + t < r
    · simp only [nme xE, cast_add]
      rw [show (2 * (l.1 : ℝ) + 1) * pi / (r : ℝ) - (2 * ((l.1 : ℝ) + (t : ℝ)) + 1) * pi / (r : ℝ) =
        -(2 * pi * (t : ℝ) / (r : ℝ)) by ring, cng]
    · have hm : (l.1 + t) % r = l.1 + t - r := by
        have h1 : l.1 + t = (l.1 + t - r) + r := by omega
        have h2 : l.1 + t - r < r := by omega
        conv_lhs => rw [h1]
        rw [add_mod_right, nme h2]
      simp only [hm, cast_sub (show r ≤ l.1 + t by omega), cast_add]
      rw [
        show (2 * (l.1 : ℝ) + 1) * pi / (r : ℝ) -
          (2 * ((l.1 : ℝ) + (t : ℝ) - (r : ℝ)) + 1) * pi / (r : ℝ) =
          -(2 * pi * (t : ℝ) / (r : ℝ)) + 2 * pi by
            have h0 : (r : ℝ) ≠ 0 := (cast_pos.mpr (by omega : 0 < r)).ne'
            refine mrc h0 ?_; simp only [sub_mul, add_mul, neg_mul, dc0 _ h0]; ring,
        cos_add_two_pi, cng]
  have na : ∀ a b, zT r a b → inner ℝ (wG r a) (wG r b) = cos (2 * pi / (r : ℝ)) :=
    fun a b h => h.elim (fun h1 => by
        simpa [show (⟨(a.1 + 1) % r, Nat.mod_lt _ (by omega)⟩ : Fin r) = b from fex h1.symm]
          using ru a 1 (by omega))
      fun h2 => by
        rw [ric]
        simpa [show (⟨(b.1 + 1) % r, Nat.mod_lt _ (by omega)⟩ : Fin r) = a from fex h2.symm]
          using ru b 1 (by omega)
  refine ⟨re, ru, na, fun k a b h1 h2 xF => ?_, fun i => ?_⟩
  · have yG : ∀ x y z : Fin r, y.1 = (x.1 + 1) % r → x.1 = (z.1 + 1) % r →
        inner ℝ (wG r z) (wG r y) = 2 * cos (2 * pi / (r : ℝ)) ^ 2 - 1 := fun x y z hy hz => by
      rw [show y = ⟨(z.1 + 2) % r, nml _ z.pos⟩ from
          fex (by rw [hy, hz, Nat.mod_add_mod]), ru z 2 (by omega), cast_ofNat,
        show 2 * pi * 2 / (r : ℝ) = 2 * (2 * pi / (r : ℝ)) by ring, cos_two_mul]
    rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2
    · exact absurd (fex (h1.trans h2.symm)) xF
    · rw [ric]; exact yG k a b h1 h2
    · exact yG k b a h2 h1
    · exact absurd (re a b (h1.symm.trans h2)) xF
  · intro im
    have h1 : (im.1 + 1) % r = i.1 := by
      dsimp [im]; by_cases h0 : i.1 = 0
      · have xE : r - 1 < r := by omega
        rw [h0, zero_add, nme xE, show r - 1 + 1 = r by omega, mod_self]
      · have xE : i.1 - 1 < r := by omega
        rw [show i.1 + r - 1 = (i.1 - 1) + r by omega, add_mod_right,
          nme xE, show i.1 - 1 + 1 = i.1 by omega, nme i.2]
    refine ⟨h1, fun he => ?_, fun k => ⟨fun h => h.elim (fun h2 => Or.inl (fex h2))
        fun h2 => Or.inr (re k im (h2.symm.trans h1.symm)),
       fun h => h.elim (fun h2 => Or.inl (by rw [h2])) fun h2 => Or.inr (by rw [h2, h1])⟩⟩
    have := cga (fun z : Fin r => (z.1 + 1) % r) he; simp only [h1, Nat.mod_add_mod] at this
    by_cases xE : i.1 + 2 < r
    · rw [nme xE] at this; omega
    · rw [show i.1 + 1 + 1 = (i.1 + 2 - r) + r by omega, add_mod_right,
        nme] at this; omega
private noncomputable def zW (m : ℕ) (isB : Bool) : Euc (4 + m) →ₗ[ℝ] Euc 2 :=
  let o : ℕ := if isB then 2 else 0
  { toFun := fun z => toLp 2 ![z.ofLp ⟨o, by dsimp [o]; cases isB <;> dsimp <;> omega⟩,
                                      z.ofLp ⟨o + 1, by dsimp [o]; cases isB <;> dsimp <;> omega⟩]
    map_add' := fun _ _ => by apply f2e <;> rfl
    map_smul' := fun _ _ => by apply f2e <;> rfl }
private lemma zX {p q m : ℕ} (x : Euc (4 + m)) :
    (∀ i, inner ℝ (wG p i) (zW m false x) = inner ℝ (zK p q m (zQ i)).1 x) ∧
    (∀ l, inner ℝ (wG q l) (zW m true x) = inner ℝ (zK p q m (zR l)).1 x) := by
  obtain ⟨hFA, hFB, _, _, _⟩ := zU p q m; have xS : ∀ (o : ℕ) (ho : o + 1 < 4) (v : Euc 4),
      (∀ k : Fin 4, k.1 ≠ o → k.1 ≠ o + 1 → v.ofLp k = 0) →
      inner ℝ (zG m v) x = v.ofLp ⟨o, by omega⟩ * x.ofLp ⟨o, by omega⟩ +
        v.ofLp ⟨o + 1, by omega⟩ * x.ofLp ⟨o + 1, by omega⟩ := fun o ho v hv => by
    rw [PiLp.inner_apply]; rw [← add_sum_erase _ _ (miv (⟨o, by omega⟩ : Fin (4 + m))),
      ← add_sum_erase _ _ (mem_erase.mpr
        ⟨by simp [ext_iff], miv (⟨o + 1, by omega⟩ : Fin (4 + m))⟩),
      sum_eq_zero fun k hk => by
        simp only [mem_erase] at hk; rw [zH]; split_ifs with h4
        · simp [hv ⟨k.1, h4⟩ (fun h => hk.2.1 (fex h)) (fun h => hk.1 (fex h))]
        · simp]
    simp [zH, show o < 4 by omega, ho]; ring
  refine ⟨fun i => ?_, fun l => ?_⟩
  · rw [hFA, xS 0 (by omega) _ fun k h0 h1 => by
      rcases k with ⟨_ | _ | _ | _ | _, _⟩ <;>
        [exact (h0 rfl).elim; exact (h1 rfl).elim; rfl; rfl; omega]]
    simp [zW, z6, inner, sum_univ_two]; ring
  · rw [hFB, xS 2 (by omega) _ fun k h2 h3 => by
      rcases k with ⟨_ | _ | _ | _ | _, _⟩ <;>
        [rfl; rfl; exact (h2 rfl).elim; exact (h3 rfl).elim; omega]]
    simp [zW, z6, inner, sum_univ_two]; ring
private lemma zY {p q m : ℕ} (hp : 3 ≤ p) (hq : 3 ≤ q) {s : ℝ} (hs : 0 < s)
    (vi : ∀ k, s * (zK p q m k).2 < 1) :
    u4 (zF m (DP p q)) 0 s (zK p q m) := by
  obtain ⟨hFA, hFB, hFC, sD, hos⟩ := zU p q m; have yP := (w9 hp).2.2.2.2.2.2.1
  have ys := (w9 hq).2.2.2.2.2.2.1
  have fc : ∀ k, ‖(zK p q m k).1‖ = 1 ∧ 0 < (zK p q m k).2 ∧ s * (zK p q m k).2 < 1 := fun k => by
      rcases sD k with ⟨i, rfl⟩ | ⟨l, rfl⟩ | ⟨j, b, rfl⟩
      · have rS : ‖z6 (wG p i) 0‖ = 1 := (sq_eq_one_iff.mp (by
          simp [z8, wG, w7])).resolve_right
          (by linarith only [n0n (z6 (wG p i) 0)])
        exact ⟨by rw [hFA, zJ, rS], by rw [hFA]; exact yP, vi _⟩
      · have fo : ‖z6 0 (wG q l)‖ = 1 := (sq_eq_one_iff.mp (by
          simp [z8, wG, w7])).resolve_right
          (by linarith only [n0n (z6 0 (wG q l))])
        exact ⟨by rw [hFB, zJ, fo], by rw [hFB]; exact ys, vi _⟩
      · rw [hFC]; exact ⟨by rw [PiLp.norm_single, rna]; rcases sq_eq_one_iff.mp (wPs b)
          with h | h <;> simp only [h, abs_neg, abs_one], one_pos, hFC j b ▸ vi _⟩
  refine ⟨hs, fun k1 k2 he => ?_, fc, (zL hp hq m).2.2.2,
    fun a b l hba hla gV ⟨x, _, xl, xa, ym⟩ α β tT => ?_⟩
  · have hu := cga fst he
    have h1 : inner ℝ (zK p q m k1).1 (zK p q m k2).1 = 1 := by rw [← hu, ris, (fc k1).1, one_pow]
    rcases sD k1 with ⟨i1, rfl⟩ | ⟨l1, rfl⟩ | ⟨j1, b1, rfl⟩ <;>
      rcases sD k2 with ⟨i2, rfl⟩ | ⟨l2, rfl⟩ | ⟨j2, b2, rfl⟩ <;>
      simp only [hFA, hFB, hFC, zI, z7, izl, izr, add_zero, hos] at h1
    · exact cga zQ (wH hp (by
        ext r; have hr := cga (fun z : Euc 2 => z.ofLp r) (cga (zW m false) hu)
        rcases r with ⟨_ | _ | _, _⟩ <;> first | omega | simpa [zW, hFA, zH, z6] using hr))
    · exact (zero_ne_one h1).elim
    · exact (zero_ne_one h1).elim
    · exact (zero_ne_one h1).elim
    · exact cga zR (wH hq (by
        ext r; have hr := cga (fun z : Euc 2 => z.ofLp r) (cga (zW m true) hu)
        rcases r with ⟨_ | _ | _, _⟩ <;> first | omega | simpa [zW, hFB, zH, z6] using hr))
    · exact (zero_ne_one h1).elim
    · rw [ric, hos] at h1; exact (zero_ne_one h1).elim
    · rw [ric, hos] at h1; exact (zero_ne_one h1).elim
    · simp only [inner_single_right, PiLp.single_apply, ext_iff] at h1
      split_ifs at h1 with hj
      · rw [show j1 = j2 from fex (by omega), wPi h1]
      · rw [map_zero, mul_zero] at h1; exact (zero_ne_one h1).elim
  · have hu : (zK p q m l).1 = α • (zK p q m a).1 + β • (zK p q m b).1 := cga snd tT
    have qbt : ∀ (isB : Bool) {r : ℕ} (hr : 3 ≤ r) (mk : Fin r → Fin (p + q + 2 * m))
        (dr : ℝ) (ea : 0 < dr) (gp : Function.Injective mk)
        (ya : ∀ i, zW m isB (zK p q m (mk i)).1 = wG r i)
        (xK : ∀ k, (∀ i, k ≠ mk i) → zW m isB (zK p q m k).1 = 0)
        (yy : ∀ i, inner ℝ (wG r i) (zW m isB x) = inner ℝ (zK p q m (mk i)).1 x)
        (hd : ∀ i, (zK p q m (mk i)).2 = dr) (il : Fin r), l = mk il → False := by
      intro isB r hr mk dr ea _ ya xK yy hd il hlm; subst hlm
      have he := cga (zW m isB) hu; rw [map_add, map_smul, map_smul, ya] at he
      have h1d : ∀ {u0 u1 : Euc 2} {t : ℝ}, inner ℝ u0 (zW m isB x) = s * dr →
          inner ℝ u1 (zW m isB x) = s * dr → ‖u0‖ = 1 → ‖u1‖ = 1 → u0 = t • u1 → u0 = u1 := by
        intro u0 u1 t h0 h1 n0 n1 h; rcases sq_eq_one_iff.mp (show t ^ 2 = 1 by
          have ht : ‖u0‖ ^ 2 = ‖t • u1‖ ^ 2 := cga (fun z : Euc 2 => ‖z‖ ^ 2) h
          rw [n0, nsm, n1, mul_one, rna, sq_abs, one_pow] at ht; exact ht.symm) with rfl | rfl
        · exact (one_smul ℝ u1).symm ▸ h
        · have := cga (fun z => inner ℝ z (zW m isB x)) h
          rw [h0, neg_one_smul, inner_neg_left, h1] at this; linarith only [this, mul_pos hs ea]
      have gk : inner ℝ (wG r il) (zW m isB x) = s * dr := (yy il).trans (hd il ▸ ym)
      by_cases ha' : ∃ i, a = mk i <;> by_cases hb' : ∃ i, b = mk i
      · rcases ha' with ⟨ia, rfl⟩; rcases hb' with ⟨ib, rfl⟩
        rcases zP (w7 _) (w7 _) (w7 _) (mul_pos hs ea)
          ((yy ia).trans (hd ia ▸ xl)) ((yy ib).trans (hd ib ▸ xa)) gk with h | h | h
        · exact hba (cga mk (wH hr h.symm))
        · exact hla (cga mk (wH hr h.symm))
        · exact gV (cga mk (wH hr h.symm))
      · rcases ha' with ⟨ia, rfl⟩
        rw [ya, xK b fun i h => hb' ⟨i, h⟩, smul_zero, add_zero] at he
        exact hla (cga mk (wH hr (h1d gk ((yy ia).trans (hd ia ▸ xl)) (w7 _) (w7 _) he)))
      · rcases hb' with ⟨ib, rfl⟩
        rw [xK a fun i h => ha' ⟨i, h⟩, smul_zero, zero_add, ya] at he
        exact gV (cga mk (wH hr (h1d gk ((yy ib).trans (hd ib ▸ xa)) (w7 _) (w7 _) he)))
      · rw [xK a fun i h => ha' ⟨i, h⟩, xK b fun i h => hb' ⟨i, h⟩, smul_zero, smul_zero,
          add_zero] at he
        have := cga norm he; simp [wG, w7] at this
    have z0 : ∀ x y, zW m false (zG m (z6 x y)) = x ∧ zW m true (zG m (z6 x y)) = y := fun x y =>
      ⟨f2e (by change (zG m _).ofLp _ = _; rw [zH, dif_pos (by dsimp; omega)]; rfl)
         (by change (zG m _).ofLp _ = _; rw [zH, dif_pos (by dsimp; omega)]; rfl),
       f2e (by change (zG m _).ofLp _ = _; rw [zH, dif_pos (by dsimp; omega)]; rfl)
         (by change (zG m _).ofLp _ = _; rw [zH, dif_pos (by dsimp; omega)]; rfl)⟩
    rcases sD l with ⟨il, hl⟩ | ⟨ll, hl⟩ | ⟨jl, bl, rfl⟩
    · exact qbt false hp zQ (w5 p) yP (fun _ _ h => fex (cga (·.1) h))
        (fun i => by rw [hFA]; exact (z0 _ _).1)
        (fun k hk => by
          rcases sD k with ⟨i, rfl⟩ | ⟨_, rfl⟩ | ⟨_, _, rfl⟩
          · exact absurd rfl (hk i)
          · rw [hFB]; exact (z0 _ _).1
          · rw [hFC]; apply f2e <;> (simp only [zW, coe_mk, AddHom.coe_mk,
                Fin.isValue, cons_val_zero, cons_val_one, cons_val_fin_one,
                PiLp.single_apply, ext_iff, PiLp.zero_apply]; exact if_neg (by dsimp; omega)))
        (zX x).1 (fun i => cga Prod.snd (hFA i)) il hl
    · exact qbt true hq zR (w5 q) ys (fun _ _ h => fex (add_left_cancel (cga (·.1) h)))
        (fun i => by rw [hFB]; exact (z0 _ _).2)
        (fun k hk => by
          rcases sD k with ⟨_, rfl⟩ | ⟨i, rfl⟩ | ⟨_, _, rfl⟩
          · rw [hFA]; exact (z0 _ _).2
          · exact absurd rfl (hk i)
          · rw [hFC]; apply f2e <;> (simp only [zW, coe_mk, AddHom.coe_mk,
                Fin.isValue, cons_val_zero, cons_val_one, cons_val_fin_one,
                PiLp.single_apply, ext_iff, PiLp.zero_apply]; exact if_neg (by dsimp; omega)))
        (zX x).2 (fun i => cga Prod.snd (hFB i)) ll hl
    · let idx : Fin (4 + m) := ⟨4 + jl.1, by omega⟩
      rw [hFC, inner_single_left] at ym; by_cases haC : a = zS jl (!bl)
      · rw [haC, hFC, inner_single_left] at xl
        cases bl <;> simp only [wP, Bool.not_true, Bool.not_false, Bool.false_eq_true,
          ↓reduceIte, ctv] at ym xl <;> linarith only [hs, ym, xl]
      · by_cases hbC : b = zS jl (!bl)
        · rw [hbC, hFC, inner_single_left] at xa
          cases bl <;> simp only [wP, Bool.not_true, Bool.not_false, Bool.false_eq_true,
            ↓reduceIte, ctv] at ym xa <;> linarith only [hs, ym, xa]
        · have vW : ∀ k, k ≠ zS jl bl → k ≠ zS jl (!bl) → (zK p q m k).1.ofLp idx = 0 :=
            fun k h1 h2 => by
              rcases sD k with ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨j', b', rfl⟩
              · simp [hFA, zH, idx]
              · simp [hFB, zH, idx]
              · have : j' ≠ jl := fun h => by
                  subst h; cases bl <;> cases b' <;> first | exact h1 rfl | exact h2 rfl
                rw [hFC]; simp only [PiLp.single_apply, idx, ext_iff, ite_eq_right_iff]
                intro; omega
          have h0 := cga (fun z : Euc (4 + m) => z.ofLp idx) hu
          rw [PiLp.add_apply, PiLp.smul_apply, PiLp.smul_apply, smul_eq_mul, smul_eq_mul,
            vW a hla.symm haC, vW b gV.symm hbC, mul_zero, mul_zero, add_zero, hFC] at h0
          cases bl <;> simp [idx, wP] at h0
private lemma zZa {p q m : ℕ} (hp : 3 ≤ p) (hq : 3 ≤ q) {s : ℝ}
    (xH : u4 (zF m (DP p q)) 0 s (zK p q m))
    (yB : s ^ 2 * (1 + w5 p ^ 2) < 1) (xu : 2 * s ^ 2 < 1) :
    (∀ i1 i2, u6 s (zK p q m) (zQ i1) (zQ i2) ↔ zT p i1 i2) ∧
    (∀ l1 l2, u6 s (zK p q m) (zR l1) (zR l2) ↔ zT q l1 l2 ∧ s ^ 2 * (1 + w5 q ^ 2) < 1) ∧
    (∀ i l, u6 s (zK p q m) (zQ i) (zR l) ↔ s ^ 2 * (w5 p ^ 2 + w5 q ^ 2) < 1) ∧
    (∀ i j b, u6 s (zK p q m) (zQ i) (zS j b)) ∧
    (∀ l j b, u6 s (zK p q m) (zR l) (zS j b) ↔ s ^ 2 * (1 + w5 q ^ 2) < 1) ∧
    (∀ j1 b1 j2 b2, u6 s (zK p q m) (zS j1 b1) (zS j2 b2) ↔ j2 ≠ j1) := by
  classical
  set F := zK p q m; set u := s ^ 2; have hs := xH.1; obtain ⟨hFA, hFB, hFC, sD, hos⟩ := zU p q m
  have yP := (w9 hp).2.2.2.2.2.2.1; have ys := (w9 hq).2.2.2.2.2.2.1
  have xI : ∀ a b : Fin (p + q + 2 * m), b ≠ a → inner ℝ (F a).1 (F b).1 = 0 → (∀ l, l ≠ a → l ≠ b →
        inner ℝ (F l).1 ((s * (F a).2) • (F a).1 + (s * (F b).2) • (F b).1) < s * (F l).2) →
      (u6 s F a b ↔ u * ((F a).2 ^ 2 + (F b).2 ^ 2) < 1) := fun a b hba ho xE => by
    have bR := (xH.2.2.1 a).1; have vk := (xH.2.2.1 b).1
    let x0 := (s * (F a).2) • (F a).1 + (s * (F b).2) • (F b).1
    have dS : inner ℝ (F b).1 (F a).1 = 0 := by rw [ric, ho]
    have haa : inner ℝ (F a).1 (F a).1 = 1 := by rw [ris, bR, one_pow]
    have hbb : inner ℝ (F b).1 (F b).1 = 1 := by rw [ris, vk, one_pow]
    have xt : ‖x0‖ ^ 2 = u * ((F a).2 ^ 2 + (F b).2 ^ 2) := by
      rw [← ris]; dsimp only [x0, u]; rw [ial, iar, iar]
      simp only [isl, isr, ctv, haa, hbb, ho, dS]; ring
    refine ⟨fun ⟨_, x, hx, xl, xa, _⟩ => ?_, fun h => ⟨hba, x0, by
         rw [kE]; exact wY zero_le_one (by linarith),
      by dsimp only [x0]; rw [iar, isr, isr, haa, ho]; ring,
      by dsimp only [x0]; rw [iar, isr, isr, dS, hbb]; ring, xE⟩⟩
    have x7 : ‖x‖ < 1 := by simpa [kleinBall] using hx
    have h0 : 0 ≤ ‖x - x0‖ ^ 2 := s0n _; rw [← ris, sbl, sbr, sbr, ric x0 x, ris, ris, xt] at h0
    have : inner ℝ x0 x = u * ((F a).2 ^ 2 + (F b).2 ^ 2) := by
      simp [x0, inner_add_left, inner_smul_left, xl, xa, u]; ring
    linarith [pow_lt_one₀ (n0n x) x7 two_ne_zero]
  have qA : ∀ {r : ℕ} (hr : 3 ≤ r) (i k : Fin r), k ≠ i →
      inner ℝ (wG r k) (wG r i) < 1 := fun {r} hr i k hki =>
    lt_of_le_of_ne (by simpa [wG, w7] using ril (wG r k) (wG r i)) fun he => hki (wH
      hr (sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp (by
        have hii : inner ℝ (wG r i) (wG r k) = 1 := by rw [ric, he]
        have yk : inner ℝ (wG r k) (wG r k) = 1 := by rw [ris, wG, w7, one_pow]
        have yA : inner ℝ (wG r i) (wG r i) = 1 := by rw [ris, wG, w7, one_pow]
        rw [← ris, sbl, sbr, sbr, yk, yA, he, hii]; ring)))))
  have rj : ∀ {r : ℕ} (hr : 3 ≤ r) (a b : Fin r), zT r a b → ∃ v : Fin r, b ≠ a ∧
      (∀ k, k ≠ a → k ≠ b → inner ℝ (wG r k) (wE r v) < w5 r) ∧
      ‖wE r v‖ ^ 2 = 1 + w5 r ^ 2 ∧ inner ℝ (wG r a) (wE r v) = w5 r ∧
      inner ℝ (wG r b) (wE r v) = w5 r := fun {r} hr a b h => by
    have h1 : ∀ x y : Fin r, y.1 = (x.1 + 1) % r → y ≠ x ∧
        (∀ k, k ≠ x → k ≠ y → inner ℝ (wG r k) (wE r y) < w5 r) ∧ ‖wE r y‖ ^ 2 = 1 + w5 r ^ 2 ∧
        inner ℝ (wG r x) (wE r y) = w5 r ∧ inner ℝ (wG r y) (wE r y) = w5 r := fun x y yR =>
      ⟨fun he => by
        subst he; by_cases xE : y.1 + 1 < r
        · rw [nme xE] at yR; omega
        · rw [show y.1 + 1 = r by omega, mod_self] at yR; omega,
       fun k hkx hky => lt_of_le_of_ne (wI hr k y).1 fun he =>
        ((wI hr k y).2.mp he).elim hky.symm fun h' => hkx ((zV hr).1 k x (h'.symm.trans yR)),
       by rw [wE, nsm, w7, mul_one, rna, sq_abs, (w9 hr).2.2.2.2.2.2.2.1],
       (wI hr x y).2.mpr (Or.inr yR), (wI hr y y).2.mpr (Or.inl rfl)⟩
    exact h.elim (fun h' => ⟨b, h1 a b h'⟩) fun h' =>
      let ⟨ne, lt, nv, hx, hy⟩ := h1 b a h'
      ⟨a, ne.symm, fun k ha hb => lt k hb ha, nv, hy, hx⟩
  have hAA : ∀ i1 i2, u6 s F (zQ i1) (zQ i2) ↔ zT p i1 i2 := fun i1 i2 => by
    refine ⟨fun ⟨xF, x, _, h1, h2, hr⟩ => ?_, fun ha => ?_⟩
    · by_contra bR; rcases not_or.mp bR with ⟨n1, n2⟩
      obtain ⟨k, k1, k2, xm⟩ := zO hp (fun h => xF (cga zQ h)) n1 n2
        (mul_pos hs yP) (((zX (q := q) x).1 i1).trans (by
          dsimp [F] at h1; rwa [show (zK p q m (zQ
          i1)).2 = w5 p by rw [hFA]] at h1))
        (((zX (q := q) x).1 i2).trans (by
          dsimp [F] at h2; rwa [show (zK p q m (zQ i2)).2 = w5 p by
          rw [hFA]] at h2))
      have xE := hr (zQ k) (fun h => k1 (fex (cga (·.1) h)))
        (fun h => k2 (fex (cga (·.1) h)))
      rw [← (zX (q := q) x).1 k] at xE; simp only [F, hFA] at xE; linarith
    · obtain ⟨v, xF, xE, gG, h1, h2⟩ := rj hp i1 i2 ha
      refine ⟨fun h => xF (fex (cga (·.1) h)), s • zG m (z6 (wE p v) 0),
        ?_, by simp only [F, hFA, isr, zI, z7, h1, izr, add_zero, mul_comm s],
        by simp only [F, hFA, isr, zI, z7, h2, izr, add_zero, mul_comm s], fun l l1 l2 => ?_⟩
      · rw [kE]
        refine wY zero_le_one ?_
        rw [nsm, zJ, mul_pow, z8, norm_zero, rna, sq_abs, gG]; simpa using yB
      · rcases sD l with ⟨k, rfl⟩ | ⟨_, rfl⟩ | ⟨_, _, rfl⟩
        · simp only [F, hFA, isr, zI, z7, izl, add_zero]
          exact mtl (xE k (fun h => l1 (cga zQ h)) (fun h => l2 (cga zQ h))) hs
        · simp only [F, hFB, isr, zI, z7, izl, izr, add_zero, mul_zero]; exact mul_pos hs ys
        · rw [show F _ = _ from hFC _ _, isr, ric, hos, mul_zero, mul_one]; exact hs
  have hBB : ∀ l1 l2, u6 s F (zR l1) (zR l2) ↔
      zT q l1 l2 ∧ u * (1 + w5 q ^ 2) < 1 := fun l1 l2 => by
    refine ⟨fun ⟨xF, x, hx, h1, h2, hr⟩ => ?_, fun ⟨ha, gv⟩ => ?_⟩
    · have ha : zT q l1 l2 := by
        by_contra bR; rcases not_or.mp bR with ⟨n1, n2⟩
        obtain ⟨k, k1, k2, _⟩ := zO hq (fun h => xF (cga zR h)) n1 n2
          (mul_pos hs ys) (((zX (p := p) x).2 l1).trans (by
            dsimp [F] at h1; rwa [show (zK p q m
            (zR l1)).2 = w5 q by rw [hFB]] at h1))
          (((zX (p := p) x).2 l2).trans (by
            dsimp [F] at h2; rwa [show (zK p q m (zR l2)).2 = w5 q
            by rw [hFB]] at h2))
        have xE := hr (zR k) (fun h => k1 (fex (add_left_cancel (cga (·.1) h))))
          (fun h => k2 (fex (add_left_cancel (cga (·.1) h))))
        rw [← (zX (p := p) x).2 k] at xE; simp only [F, hFB] at xE; linarith
      refine ⟨ha, ?_⟩
      set cq := cos (2 * pi / (q : ℝ)); have nA := (w9 hq).2.2.2.2.2.2.2.2.1
      have f7 : cq < 1 := (w9 hq).2.2.2.2.2.2.2.2.2
      have cy : ‖wG q l1 + wG q l2‖ ^ 2 = 2 * (1 + cq) := by
        have yg : inner ℝ (wG q l1) (wG q l2) = cq := (zV hq).2.2.1 l1 l2 ha
        have nb : inner ℝ (wG q l2) (wG q l1) = cq := by rw [ric, yg]
        have h11 : inner ℝ (wG q l1) (wG q l1) = 1 := by rw [ris, wG, w7, one_pow]
        have h22 : inner ℝ (wG q l2) (wG q l2) = 1 := by rw [ris, wG, w7, one_pow]
        rw [← ris, ial, iar, iar, h11, h22, yg, nb]; ring
      have nZ := ril (wG q l1 + wG q l2) (zW m true x)
      have vU : inner ℝ (wG q l1) (zW m true x) = s * w5 q := ((zX (p := p) x).2 l1).trans
          (by dsimp only [F] at h1; rwa [show (zK p q m (zR l1)).2 = w5 q by rw [hFB]] at h1)
      have fp : inner ℝ (wG q l2) (zW m true x) = s * w5 q := ((zX (p := p) x).2 l2).trans
          (by dsimp only [F] at h2; rwa [show (zK p q m (zR l2)).2 = w5 q by rw [hFB]] at h2)
      rw [ial, vU, fp] at nZ; have c4 : 0 < s * w5 q := mul_pos hs ys
      have hsq' : (s * w5 q + s * w5 q) ^ 2 ≤ ‖wG q l1 + wG q l2‖ ^ 2 * ‖zW m true x‖ ^ 2 := by
        rw [← mul_pow]; exact pow_le_pow_left₀ (add_pos c4 c4).le nZ 2
      rw [cy] at hsq'; have gO : w5 q ^ 2 * (1 - cq) = 1 + cq := by
        rw [nA, dc0 _ (sub_pos.mpr (w9 hq).2.2.2.2.2.2.2.2.2).ne']
      have gu : (s * w5 q + s * w5 q) ^ 2 = 2 * (1 + cq) * (u * (1 + w5 q ^ 2)) :=
        mrc (sub_pos.mpr (w9 hq).2.2.2.2.2.2.2.2.2).ne'
          (by dsimp [u]; linear_combination 2 * s ^ 2 * (1 - cq) * gO)
      have rd : 0 < 1 + cq := by
        rw [← gO]; exact mul_pos (sqp ys) (sub_pos.mpr (w9 hq).2.2.2.2.2.2.2.2.2)
      have xJ : ‖zW m true x‖ ^ 2 ≤ ‖x‖ ^ 2 := by
        rw [EuclideanSpace.norm_eq, sqs (sum_nonneg fun _ _ => s0n _),
          EuclideanSpace.norm_eq, sqs (sum_nonneg fun _ _ => s0n _)]
        simp only [zW, fu2, rna, sq_abs]; have := Finset.sum_le_sum_of_subset_of_nonneg
          (subset_univ ({⟨2, by omega⟩, ⟨3, by omega⟩} : Finset (Fin (4 + m))))
          fun (k : Fin (4 + m)) _ _ => s0n (x.ofLp k)
        rwa [sum_pair (by simp [ext_iff])] at this
      have x7 : ‖x‖ < 1 := kE.mp hx; have gy : ‖x‖ ^ 2 < 1 := pow_lt_one₀ (n0n x) x7 (by omega)
      have x4 : 2 * (1 + cq) * (u * (1 + w5 q ^ 2)) < 2 * (1 + cq) * 1 :=
        calc 2 * (1 + cq) * (u * (1 + w5 q ^ 2)) = (s * w5 q + s * w5 q) ^ 2 := gu.symm
          _ ≤ 2 * (1 + cq) * ‖zW m true x‖ ^ 2 := hsq'
          _ ≤ 2 * (1 + cq) * ‖x‖ ^ 2 := mll xJ (by linarith only [rd])
          _ < 2 * (1 + cq) * 1 := mtl gy (by linarith only [rd])
      exact lt_of_mul_lt_mul_left x4 (by linarith only [rd])
    · obtain ⟨v, xF, xE, gG, h1, h2⟩ := rj hq l1 l2 ha
      refine ⟨fun h => xF (fex (add_left_cancel (cga (·.1) h))), s • zG m (z6 0 (wE q v)), ?_,
        by simp only [F, hFB, isr, zI, z7, h1, izl, zero_add, mul_comm s],
        by simp only [F, hFB, isr, zI, z7, h2, izl, zero_add, mul_comm s], fun l l1' l2' => ?_⟩
      · rw [kE]
        refine wY zero_le_one ?_
        rw [nsm, zJ, mul_pow, z8, norm_zero, rna, sq_abs, gG]; simp [u] at gv ⊢; linarith
      · rcases sD l with ⟨_, rfl⟩ | ⟨l', rfl⟩ | ⟨_, _, rfl⟩
        · simp only [F, hFA, isr, zI, z7, izl, izr, add_zero, mul_zero]; exact mul_pos hs yP
        · simp only [F, hFB, isr, zI, z7, izl, zero_add]
          exact mtl (xE l' (fun h => l1' (cga zR h)) (fun h => l2' (cga zR h))) hs
        · rw [show F _ = _ from hFC _ _, isr, ric, hos, mul_zero]; linarith only [hs]
  have qD : ∀ (j j' : Fin m) (b b' : Bool), (j' = j → b' ≠ b) →
      inner ℝ (F (zS j' b')).1 ((s * (F (zS j b)).2) • (F (zS j b)).1) < s := fun j j' b b' hn => by
    rw [isr]; simp only [F, hFC, mul_one, inner_single_left, PiLp.single_apply, ext_iff]
    by_cases hj : j' = j
    · subst hj; rw [if_pos rfl, ctv, wPn (hn rfl)]; linarith only [hs]
    · rw [if_neg (by intro h; exact hj (fex (by omega))), mul_zero]; linarith only [hs]
  have mh : ∀ i l, u6 s F (zQ i) (zR l) ↔ u * (w5 p ^ 2 + w5 q ^ 2) < 1 := fun i l => by
    convert xI (zQ i) (zR l) (fun h => by have := cga (·.1) h; dsimp [zQ, zR] at this; omega)
      (by simp only [F, hFA, hFB, zI, z7, izl, izr, add_zero]) (fun k ka kb => by
        rcases sD k with ⟨i', rfl⟩ | ⟨l', rfl⟩ | ⟨_, _, rfl⟩
        · simp only [F, hFA, hFB, iar, isr, zI, z7, izl, izr, add_zero, mul_zero]
          linarith only [mtl (qA hp i i' fun h => ka (cga zQ h)) (mul_pos hs yP)]
        · simp only [F, hFA, hFB, iar, isr, zI, z7, izl, izr, zero_add, mul_zero]
          linarith only [mtl (qA hq l l' fun h => kb (cga zR h)) (mul_pos hs ys)]
        · rw [iar, isr, isr]
          simp only [F, hFA, hFB, hFC, mul_one]; rw [ric, hos, ric, hos];
            linarith only [hs]) using 2
    simp only [F, hFA, hFB]
  have mg : ∀ i j b, u6 s F (zQ i) (zS j b) := fun i j b =>
    (xI (zQ i) (zS j b) (by simp [zQ, zS, ext_iff]; omega)
      (by dsimp only [F]; rw [hFA, hFC]; exact hos _ _ _) fun k ka kb => by
        rcases sD k with ⟨i', rfl⟩ | ⟨_, rfl⟩ | ⟨j', b', rfl⟩
        · simp only [F, hFA, hFC, iar, isr, zI, z7, izl, add_zero, hos, mul_zero]
          linarith only [mtl (qA hp i i' fun h => ka (cga zQ h)) (mul_pos hs yP)]
        · simp only [F, hFA, hFB, hFC, iar, isr, zI, z7, izl, izr, hos, add_zero, mul_zero]
          exact mul_pos hs ys
        · rw [iar, isr]
          have h0 : inner ℝ (F (zS j' b')).1 (F (zQ i)).1 = 0 := by
            simp only [F, hFA, hFC]; rw [ric]; exact hos _ _ _
          have hc := qD j j' b b' fun h1 h2 => kb (by rw [h1, h2])
          have xc : (F (zS j' b')).2 = 1 := cga Prod.snd (hFC j' b')
          rw [h0, xc]; linarith).mpr (by simp only [F, hFA, hFC, one_pow, add_comm]; exact yB)
  have mf : ∀ l j b, u6 s F (zR l) (zS j b) ↔ u * (1 + w5 q ^ 2) < 1 := fun l j b => by
    convert xI (zR l) (zS j b) (by simp [zR, zS, ext_iff]; omega)
      (by dsimp only [F]; rw [hFB, hFC]; exact hos _ _ _) (fun k ka kb => by
        rcases sD k with ⟨_, rfl⟩ | ⟨l', rfl⟩ | ⟨j', b', rfl⟩
        · simp only [F, hFA, hFB, hFC, iar, isr, zI, z7, izl, izr, hos, add_zero, mul_zero]
          exact mul_pos hs yP
        · simp only [F, hFB, hFC, iar, isr, zI, z7, izl, zero_add, hos, mul_zero]
          linarith only [mtl (qA hq l l' fun h => ka (cga zR h)) (mul_pos hs ys)]
        · rw [iar, isr]
          have h0 : inner ℝ (F (zS j' b')).1 (F (zR l)).1 = 0 := by
            simp only [F, hFB, hFC]; rw [ric]; exact hos _ _ _
          have hc := qD j j' b b' fun h1 h2 => kb (by rw [h1, h2])
          have xc : (F (zS j' b')).2 = 1 := cga Prod.snd (hFC j' b')
          rw [h0, xc]; linarith only [hc]) using 2
    simp only [F, hFB, hFC, one_pow, add_comm]
  have hCC : ∀ j1 b1 j2 b2, u6 s F (zS j1 b1) (zS j2 b2) ↔ j2 ≠ j1 := fun j1 b1 j2 b2 => by
      by_cases hj : j2 = j1
      · subst hj; simp only [ne_eq, not_true_eq_false, iff_false]
        rintro ⟨xF, _, _, h1, h2, _⟩; have hb : b2 ≠ b1 := fun h => xF (h ▸ rfl)
        simp only [F, hFC, inner_single_left] at h1 h2
        cases b1 <;> cases b2 <;> first | exact (hb rfl).elim |
          (simp only [wP, Bool.false_eq_true, ↓reduceIte, ctv] at h1 h2
           linarith only [hs, h1, h2])
      · simp only [ne_eq, hj, not_false_eq_true, iff_true]
        refine (xI (zS j1 b1) (zS j2 b2) (fun h => hj (fex (by
            dsimp [zS] at h; cases b1 <;> cases b2 <;> simp at h <;>
            omega)))
          (by
              simp only [F, hFC, inner_single_left, PiLp.single_apply, ext_iff]
              rw [if_neg (by intro h; exact hj (fex (by omega)))]; ring)
          fun k ka kb => ?_).mpr (by simp only [F, hFC, one_pow]; linarith only [xu])
        rcases sD k with ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨j', b', rfl⟩
        · simp only [F, hFA, hFC, iar, isr, hos, mul_zero, add_zero]; exact mul_pos hs yP
        · simp only [F, hFB, hFC, iar, isr, hos, mul_zero, add_zero]; exact mul_pos hs ys
        · rw [iar]
          by_cases h1 : j' = j1
          · subst h1; have hc := qD j' j' b1 b' fun _ h => ka (h ▸ rfl)
            have h0 : inner ℝ (F (zS j' b')).1 ((s * (F (zS j2 b2)).2) • (F (zS j2 b2)).1) = 0 := by
              rw [isr]; simp only [F, hFC, inner_single_left, PiLp.single_apply, ext_iff]
              rw [if_neg (by intro h; exact hj (fex (by omega)))]; ring
            have xc : (F (zS j' b')).2 = 1 := cga Prod.snd (hFC j' b')
            rw [h0, add_zero, xc, mul_one]; exact hc
          · have hc := qD j2 j' b2 b' fun h2 h => kb (by rw [h2, h])
            have h0 : inner ℝ (F (zS j' b')).1 ((s * (F (zS j1 b1)).2) • (F (zS j1 b1)).1) = 0 := by
              rw [isr]; simp only [F, hFC, inner_single_left, PiLp.single_apply, ext_iff]
              rw [if_neg (by intro h; exact h1 (fex (by omega)))]; ring
            have xc : (F (zS j' b')).2 = 1 := cga Prod.snd (hFC j' b')
            rw [h0, zero_add, xc, mul_one]; exact hc
  exact ⟨hAA, hBB, mh, mg, mf, hCC⟩
private lemma zZ {p q m : ℕ} (hp : 3 ≤ p) (hq : 3 ≤ q) {s : ℝ}
    (xH : u4 (zF m (DP p q)) 0 s (zK p q m))
    (yB : s ^ 2 * (1 + w5 p ^ 2) < 1) (xu : 2 * s ^ 2 < 1)
    [∀ a, DecidablePred (u6 s (zK p q m) a)] :
    let F := zK p q m; let u := s ^ 2; let xV (a : Fin (p + q + 2 * m)) := univ.filter (u6 s F a)
    (∀ i1 i2, u6 s F (zQ i1) (zQ i2) ↔ zT p i1 i2) ∧
    (∀ l1 l2, u6 s F (zR l1) (zR l2) ↔ zT q l1 l2 ∧ u * (1 + w5 q ^ 2) < 1) ∧
    (∀ i l, u6 s F (zQ i) (zR l) ↔ u * (w5 p ^ 2 + w5 q ^ 2) < 1) ∧
    (∀ i j b, u6 s F (zQ i) (zS j b)) ∧ (∀ l j b, u6 s F (zR l) (zS j b) ↔ u * (1 + w5 q ^ 2) < 1) ∧
    (∀ j1 b1 j2 b2, u6 s F (zS j1 b1) (zS j2 b2) ↔ j2 ≠ j1) ∧
    (∀ i, (xV (zQ i)).card = 2 * m + 2 + if u * (w5 p ^ 2 + w5 q ^ 2) < 1 then q else 0) ∧
    (∀ l, (xV (zR l)).card = (if u * (w5 p ^ 2 + w5 q ^ 2) < 1 then p else 0) +
      (if u * (1 + w5 q ^ 2) < 1 then 2 * m + 2 else 0)) ∧
    (∀ j b, (xV (zS j b)).card = 2 * m + p - 2 + if u * (1 + w5 q ^ 2) < 1 then q else 0) := by
  intro F u xV; classical
  obtain ⟨_, _, _, sD, _⟩ := zU p q m
  obtain ⟨hAA, hBB, mh, mg, mf, hCC⟩ := zZa hp hq xH yB xu
  dsimp only [F, u] at xV ⊢
  have gs : ∀ a b, u6 s F a b ↔ u6 s F b a := fun a b =>
    ⟨fun ⟨ne, x, hx, ha, hb, hr⟩ => ⟨ne.symm, x, hx, hb, ha, fun l h1 h2 => hr l h2 h1⟩,
     fun ⟨ne, x, hx, ha, hb, hr⟩ => ⟨ne.symm, x, hx, hb, ha, fun l h1 h2 => hr l h2 h1⟩⟩
  have qbu : ∀ {r : ℕ} (hr : 3 ≤ r) (i : Fin r) [DecidablePred (zT r i)],
      (univ.filter (zT r i)).card = 2 := fun {r} hr i _ => by
    obtain ⟨_, xF, vK⟩ := (zV hr).2.2.2.2 i; let a1 : Fin r := ⟨(i.1 + 1) % r, nml _ i.pos⟩
    let a2 : Fin r := ⟨(i.1 + r - 1) % r, nml _ i.pos⟩
    rw [show univ.filter (zT r i) = {a1, a2} by ext k; simp [a1, a2, vK k], card_pair xF]
  have xM : ∀ (k0 : Fin (p + q + 2 * m)), (xV k0).card =
      (univ.filter (fun i : Fin p => u6 s F k0 (zQ i))).card +
      (univ.filter (fun l : Fin q => u6 s F k0 (zR l))).card +
      (univ.filter (fun jb : Fin m × Bool => u6 s F k0 (zS jb.1 jb.2))).card := by
    intro k0; let SA := (univ.filter fun i : Fin p => u6 s F k0 (zQ i)).image (zQ (q := q) (m := m))
    let SB := (univ.filter fun l : Fin q => u6 s F k0 (zR l)).image (zR (p := p) (m := m))
    let SC := (univ.filter (fun jb : Fin m × Bool =>
      u6 s F k0 (zS jb.1 jb.2))).image fun jb => zS (p := p) (q := q) jb.1 jb.2
    have nL : xV k0 = SA ∪ SB ∪ SC := by
      dsimp only [xV]
      ext k; simp only [SA, SB, SC, mem_filter, miv, true_and, mem_union, mem_image, Prod.exists]
      exact ⟨fun hk => (sD k).elim (fun ⟨i, h⟩ => Or.inl (Or.inl ⟨i, h ▸ hk, h.symm⟩))
          fun h => h.elim (fun ⟨l, h⟩ => Or.inl (Or.inr ⟨l, h ▸ hk, h.symm⟩))
            fun ⟨j, b, h⟩ => Or.inr ⟨j, b, h ▸ hk, h.symm⟩,
        fun hk => by rcases hk with (⟨_, h, rfl⟩ | ⟨_, h, rfl⟩) | ⟨_, _, h, rfl⟩ <;> exact h⟩
    rw [nL, Finset.card_union_of_disjoint (disjoint_left.mpr fun _ ab hc => by
        simp only [SA, SB, SC, mem_union, mem_image,
          Prod.exists, Bool.exists_bool, zQ, zR, zS, ext_iff, ↓reduceIte] at ab hc
        rcases ab with ⟨_, _, _⟩ | ⟨_, _, _⟩ <;> rcases hc with ⟨_, ⟨_, _⟩ | ⟨_, _⟩⟩ <;> omega),
      Finset.card_union_of_disjoint (disjoint_left.mpr fun _ ha hb => by
        simp [SA, SB, zQ, zR, ext_iff] at ha hb; omega),
      card_image_of_injective _ (fun _ _ h => fex (cga (·.1) h)),
      card_image_of_injective _ (fun _ _ h => fex (add_left_cancel (cga (·.1) h))),
      card_image_of_injective _ (fun ⟨j1, b1⟩ ⟨j2, b2⟩ h => by
        simp only [zS, ext_iff] at h
        cases b1 <;> cases b2 <;> dsimp at h <;>
          [congr 1; omega; omega; congr 1] <;> exact fex (by omega))]
  have rf : (univ : Finset (Fin m × Bool)).card = 2 * m := by
    rw [card_univ, card_prod, card_fin, card_bool]; ring
  refine ⟨hAA, hBB, mh, mg, mf, hCC, fun i => ?_, fun l => ?_, fun j b => ?_⟩
  · rw [xM (zQ i)]; simp only [F, hAA, qbu hp i, mh, mg, filter_true, rf]
    by_cases h1 : s ^ 2 * (w5 p ^ 2 + w5 q ^ 2) < 1
    · simp only [h1, ↓reduceIte, filter_true, card_univ, card_fin]; omega
    · simp only [h1, ↓reduceIte, filter_false, card_empty]; omega
  · rw [xM (zR l)]; simp only [gs (zR l) (zQ _), F, mh, hBB, mf]
    have c1 : (univ.filter fun _ : Fin p => s ^ 2 * (w5 p ^ 2 + w5 q ^ 2) < 1).card =
        if s ^ 2 * (w5 p ^ 2 + w5 q ^ 2) < 1 then p else 0 := by
      split_ifs with h <;> [simp only [h, filter_true, card_univ, card_fin];
        simp only [h, filter_false, card_empty]]
    have c2 : (univ.filter fun _ : Fin m × Bool => s ^ 2 * (1 + w5 q ^ 2) < 1).card =
        if s ^ 2 * (1 + w5 q ^ 2) < 1 then 2 * m else 0 := by
      split_ifs with h <;> [simp only [h, filter_true, rf]; simp only [h, filter_false, card_empty]]
    rw [c1, c2]; by_cases h2 : s ^ 2 * (1 + w5 q ^ 2) < 1
    · simp only [h2, and_true, qbu hq l, ↓reduceIte]; omega
    · simp only [h2, and_false, filter_false, card_empty, ↓reduceIte, add_zero]
  · have g8 : 1 ≤ m := lt_of_le_of_lt (zero_le _) j.2
    rw [xM (zS j b)]; simp only [gs (zS j b) (zQ _), gs (zS j b) (zR _), F, mg, mf, hCC,
      filter_true, card_univ, card_fin]
    have ew : (univ.filter (fun jb : Fin m × Bool => jb.1 ≠ j)).card = 2 * m - 2 := by
      have eL := card_filter_add_card_filter_not
        (s := (univ : Finset (Fin m × Bool))) (fun jb => jb.1 ≠ j)
      rw [show univ.filter (fun jb : Fin m × Bool => ¬ jb.1 ≠ j) = {(j, true), (j, false)}
        by ext ⟨_, b'⟩; cases b' <;> simp, card_pair (by intro e; cases e), rf] at eL; omega
    by_cases h2 : s ^ 2 * (1 + w5 q ^ 2) < 1
    · simp only [h2, ↓reduceIte, filter_true, card_univ, card_fin, ew]; omega
    · simp only [h2, ↓reduceIte, filter_false, card_empty, ew]; omega
private lemma j4 {n : ℕ} {s : ℝ} (hs : 0 < s) (fa f1 f2 : Euc n × ℝ)
    (ha : ‖fa.1‖ = 1 ∧ 0 < fa.2 ∧ s * fa.2 < 1) :
    let u := s ^ 2
    (∀ {r : ℕ} (_hr : 3 ≤ r), fa.2 = w5 r → f1.2 = w5 r → f2.2 = w5 r → u * (1 + w5 r ^ 2) < 1 →
      inner ℝ fa.1 f1.1 = cos (2 * pi / (r : ℝ)) → inner ℝ fa.1 f2.1 = cos (2 * pi / (r : ℝ)) →
      inner ℝ f1.1 f2.1 = 2 * cos (2 * pi / (r : ℝ)) ^ 2 - 1 →
      minkowskiInner (mZ s fa f1) (mZ s fa f2) =
        (-1 - u + u * w5 r ^ 2) / (1 - u * (1 + w5 r ^ 2))) ∧
    (u * (fa.2 ^ 2 + f1.2 ^ 2) < 1 → f2.2 = f1.2 → inner ℝ fa.1 f1.1 = 0 → inner ℝ fa.1 f2.1 = 0 →
      minkowskiInner (mZ s fa f1) (mZ s fa f2) =
        (inner ℝ f1.1 f2.1 * (1 - u * fa.2 ^ 2) - u * f1.2 ^ 2) /
          (1 - u * (fa.2 ^ 2 + f1.2 ^ 2))) := by
  intro u; have nE := uF (s := s) fa f1 f2 (u7 hs ha).2.2.1; simp only [u9] at nE
  refine ⟨fun {r} hr vn h1 h2 hud e1 e2 e12 => ?_, fun hud nb e1 e2 => ?_⟩
  · set d := w5 r; set cr := cos (2 * pi / (r : ℝ))
    have er : cr < 1 := (w9 hr).2.2.2.2.2.2.2.2.2; have tU : 0 < 1 - cr := sub_pos.mpr er
    have yz : 0 < d := (w9 hr).2.2.2.2.2.2.1; have gO : d ^ 2 * (1 - cr) = 1 + cr := by
      rw [(w9 hr).2.2.2.2.2.2.2.2.1, dc0 _ tU.ne']
    have yS : 0 < u := sqp hs; have yY : 0 < 1 - u * d ^ 2 := by linarith only [hud, yS]
    have h1u1' : 0 < 1 - u * (1 + d ^ 2) := sub_pos.mpr hud
    have yf : 1 - ((cr - u * d ^ 2) / (1 - u * d ^ 2)) ^ 2 =
        (1 - cr) ^ 2 * d ^ 2 * (1 - u * (1 + d ^ 2)) / (1 - u * d ^ 2) ^ 2 := by
      rw [div_pow, one_sub_div (pow_ne_zero 2 yY.ne')]; congr 1
      linear_combination -(1 - cr) * (1 - u * d ^ 2) * gO
    have e7 := yf ▸ dvn (mul_nonneg (mul_nonneg (s0n _) (s0n _)) h1u1'.le) (s0n _)
    rw [nE, vn, h1, h2, e1, e2, e12]; change _ = (-1 - u + u * d ^ 2) / (1 - u * (1 + d ^ 2))
    simp only [show s ^ 2 = u from rfl, ← sq (√(1 - u * d ^ 2)), sqs yY.le,
      show u * d * d = u * d ^ 2 by ring]
    rw [mss e7, yf]; field_simp; linear_combination (1 - cr) * (1 - u * d ^ 2) * gO
  · set da := fa.2; set d1 := f1.2
    have vX : 0 < 1 - u * da ^ 2 := by linarith only [hud, mll (s0n d1) (sqp hs).le]
    have v7 : 0 < 1 - u * d1 ^ 2 := by linarith only [hud, mll (s0n da) (sqp hs).le]
    have dy : 0 < 1 - u * (da ^ 2 + d1 ^ 2) := sub_pos.mpr hud
    set rt := √(1 - u * da ^ 2) * √(1 - u * d1 ^ 2)
    have sV : 0 < rt := mul_pos (sp0 vX) (sp0 v7); have nZ : 1 - (-(u * da * d1) / rt) ^ 2 =
        (1 - u * (da ^ 2 + d1 ^ 2)) / ((1 - u * da ^ 2) * (1 - u * d1 ^ 2)) := by
      dsimp only [rt]; rw [div_pow, mul_pow (√_), sqs vX.le, sqs v7.le,
        one_sub_div (mul_pos vX v7).ne']; congr 1; ring
    have dA := nZ ▸ (dvp dy (mul_pos vX v7)).le
    rw [nE, nb, e1, e2]; have dz : ∀ z : ℝ, 0 - z = -z := zero_sub
    simp only [dz]; dsimp only [u, da, d1, rt] at vX v7 dy sV nZ dA ⊢
    rw [mss v7.le, mss dA, nZ, ← sq (-(s ^ 2 * fa.2 * f1.2) /
        (√(1 - s ^ 2 * fa.2 ^ 2) * √(1 - s ^ 2 * f1.2 ^ 2))),
      div_pow, mul_pow (√_), sqs vX.le, sqs v7.le]
    field_simp; ring
private lemma j5 {p : ℕ} (yb : 3 ≤ p) {u : ℝ} (yt : 0 < u)
    (yB : u * (1 + w5 p ^ 2) < 1) {cp c1 c2 : ℝ}
    (vo : cp = cos (2 * pi / (p : ℝ)))
    (yf : c1 = (cp - u * w5 p ^ 2) / (1 - u * w5 p ^ 2))
    (v5 : c2 = -(u * w5 p) / (√(1 - u * w5 p ^ 2) * √(1 - u))) :
    -u / (1 - u * (1 + w5 p ^ 2)) ≤ (c2 - c1 * c2) / (√(1 - c1 ^ 2) * √(1 - c2 ^ 2)) := by
  subst vo yf v5; set cp := cos (2 * pi / (p : ℝ))
  set c1 := (cp - u * w5 p ^ 2) / (1 - u * w5 p ^ 2)
  set c2 := -(u * w5 p) / (√(1 - u * w5 p ^ 2) * √(1 - u))
  obtain ⟨_, _, _, _, _, _, yP, _, aJ, vH⟩ := w9 yb
  have gO : w5 p ^ 2 * (1 - cp) = 1 + cp := by rw [aJ, dc0 _ (sub_pos.mpr vH).ne']
  have yY : 0 < 1 - u * w5 p ^ 2 := by linarith only [yB, yt]
  have vE : 0 < 1 - u := by linarith only [yB, mul_pos yt (sqp yP)]
  have hnhemi : 0 < 1 - u * (1 + w5 p ^ 2) := sub_pos.mpr yB
  have vZ : 0 < 1 + cp - 2 * u * w5 p ^ 2 := by
    have : 2 * w5 p ^ 2 = (1 + w5 p ^ 2) * (1 + cp) := by linear_combination gO
    have : u * (2 * w5 p ^ 2) < 1 * (1 + cp) := by
      rw [this, ← mul_assoc, ← gO]; exact mtr (mul_pos (sqp yP) (sub_pos.mpr vH)) yB
    linarith only [this]
  have dx : 0 < 1 - c1 := sub_pos.mpr ((div_lt_one yY).mpr (by linarith only [vH]))
  have vF : 0 < 1 + c1 := by
    have : 1 + c1 = (1 + cp - 2 * u * w5 p ^ 2) / (1 - u * w5 p ^ 2) := by
      dsimp only [c1]; rw [one_add_div yY.ne']; congr 1; ring
    rw [this]; exact dvp vZ yY
  have dL : 1 - c2 ^ 2 = (1 - u * (1 + w5 p ^ 2)) / ((1 - u * w5 p ^ 2) * (1 - u)) := by
    dsimp only [c2]; rw [div_pow, mul_pow (√_), sqs yY.le,
      sqs vE.le, one_sub_div (mul_pos yY vE).ne']; congr 1; ring
  have dM : 0 < 1 - c2 ^ 2 := dL ▸ dvp hnhemi (mul_pos yY vE)
  have q7 : (c2 - c1 * c2) / (√(1 - c1 ^ 2) * √(1 - c2 ^ 2)) =
      c2 / √(1 - c2 ^ 2) * √((1 - c1) / (1 + c1)) := by
    rw [show 1 - c1 ^ 2 = (1 - c1) * (1 + c1) by ring, sqrt_mul dx.le,
      sqrt_div dx.le, show c2 - c1 * c2 = c2 * (1 - c1) by ring]
    have r1 : √(1 - c1) ≠ 0 := (sp0 dx).ne'; have r2 : √(1 + c1) ≠ 0 := (sp0 vF).ne'
    have rc : √(1 - c2 ^ 2) ≠ 0 := (sp0 dM).ne'
    rw [div_mul_div_comm, div_eq_div_iff (mul_ne_zero (mul_ne_zero r1 r2) rc)
      (mul_ne_zero rc r2)]; linear_combination -c2 * √(1 - c2 ^ 2) * √(1 + c1) * sqs dx.le
  rw [q7]; set lhs := c2 / √(1 - c2 ^ 2) * √((1 - c1) / (1 + c1))
  set f5 := -u / (1 - u * (1 + w5 p ^ 2))
  have hrn : f5 < 0 := div_neg_of_neg_of_pos (neg_lt_zero.mpr yt) hnhemi
  have hsq' : lhs ^ 2 ≤ f5 ^ 2 := by
    have vj : (1 - c1) / (1 + c1) = (1 - cp) / (1 + cp - 2 * u * w5 p ^ 2) := by
      dsimp only [c1]; rw [one_sub_div yY.ne', one_add_div yY.ne',
        div_div_div_cancel_right₀ yY.ne']; congr 1 <;> ring
    have bE : c2 ^ 2 / (1 - c2 ^ 2) = u ^ 2 * w5 p ^ 2 / (1 - u * (1 + w5 p ^ 2)) := by
      rw [dL]; dsimp only [c2]; rw [div_pow, mul_pow (√_), sqs yY.le,
        sqs vE.le, div_div_div_cancel_right₀ (mul_pos yY vE).ne', neg_sq, mul_pow]
    dsimp only [lhs, f5]; rw [mul_pow, div_pow, sqs dM.le,
      sqs (dvn dx.le vF.le), vj, bE, div_mul_div_comm, div_pow,
      div_le_div_iff₀ (mul_pos hnhemi vZ) (sqp hnhemi)]
    exact le_of_eq (by
      linear_combination u ^ 2 * (1 - u * (1 + w5 p ^ 2)) * (1 - u * w5 p ^ 2) * gO)
  have dV := (abs_le.mp (sq_le_sq.mp hsq')).1; rw [abs_of_neg hrn] at dV; linarith only [dV]
private lemma j60 {p q m : ℕ} (hp : 7 ≤ p) (hq : 3 ≤ q)
    (yD : w5 p ^ 2 ≤ (2 * cos (2 * pi / (p : ℝ)) - 1) * w5 q ^ 2)
    {s : ℝ} (xH : u4 (zF m (DP p q)) 0 s (zK p q m)) :
    1 / 2 < cos (2 * pi / (p : ℝ)) ∧ s ^ 2 * w5 q ^ 2 < 1 ∧
    s ^ 2 * w5 p ^ 2 < 2 * cos (2 * pi / (p : ℝ)) - 1 ∧
    s ^ 2 * (1 + w5 p ^ 2) < 1 ∧ 1 < w5 p ∧ 2 * s ^ 2 < 1 ∧ w5 p < w5 q ∧ p < q := by
  have hs := xH.1; set u := s ^ 2; set cp := cos (2 * pi / (p : ℝ)); have nG : 1 / 2 < cp := by
    rw [← cos_pi_div_three]; have hp7' : (7 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp
    exact clt (dvn p2p.le (by linarith only [hp7'])) (by linarith only [pps])
      (by rw [show pi / 3 = 2 * pi / 6 by ring]; exact dll p2p p06 (by linarith only [hp7']))
  obtain ⟨_, _, _, _, _, _, _, _, aJ, vH⟩ := w9 (by omega : 3 ≤ p)
  have ys := (w9 hq).2.2.2.2.2.2.1; have yt : 0 < u := sqp hs; have nn : 1 < w5 p :=
    (show w5 4 = 1 by simp only [w5, cast_ofNat, tan_pi_div_four, inv_one]) ▸
      wA (by omega) (by omega)
  have ng : u * w5 q ^ 2 < 1 := by
    have := (xH.2.2.1 (zR ⟨0, by omega⟩)).2.2
    rw [show (zK p q m _).2 = w5 q by simp only [(zU p q m).2.1]] at this
    simpa only [u, mul_pow] using pow_lt_one₀ (mul_nonneg hs.le ys.le) this two_ne_zero
  have tV : u * w5 p ^ 2 < 2 * cp - 1 := (mll yD yt.le).trans_lt
    (by change u * ((2 * cp - 1) * w5 q ^ 2) < _; rw [← mul_assoc, mul_comm u, mul_assoc]
        exact (mtl ng (by linarith only [nG])).trans_eq (mul_one _))
  have gO : w5 p ^ 2 * (1 - cp) = 1 + cp := by rw [aJ, dc0 _ (sub_pos.mpr vH).ne']
  have yB : u * (1 + w5 p ^ 2) < 1 := lt_of_mul_lt_mul_right (a := 1 + cp)
    (by rw [one_mul, mul_assoc, show (1 + w5 p ^ 2) * (1 + cp) = 2 * w5 p ^ 2 by
          linear_combination -gO]; linarith only [tV, vH]) (by linarith only [nG])
  have xu : 2 * u < 1 := by
    have := (lt_mul_iff_one_lt_right yt).mpr (one_lt_pow₀ nn two_ne_zero); linarith only [this, yB]
  have tJ : w5 p < w5 q := wY ys.le (yD.trans_lt (by linarith only [mtl vH (sqp ys)]))
  refine ⟨nG, ng, tV, yB, nn, xu, tJ, not_le.mp fun h => ?_⟩
  rcases eq_or_lt_of_le h with rfl | xE
  exacts [lt_irrefl _ tJ, (wA hq xE).not_gt tJ]
private lemma j6a {p q m : ℕ} (hp : 7 ≤ p) (hq : 3 ≤ q)
    (yD : w5 p ^ 2 ≤ (2 * cos (2 * pi / (p : ℝ)) - 1) * w5 q ^ 2) {s : ℝ}
    (xH : u4 (zF m (DP p q)) 0 s (zK p q m)) {h : LorMap (4 + m)} (hh : HY (4 + m) h)
    {a a' : Fin (p + q + 2 * m)}
    (x6 : kleinAct h '' HF (zF m (DP p q)) 0 s (zK p q m a).1 (zK p q m a).2 =
      HF (zF m (DP p q)) 0 s (zK p q m a').1 (zK p q m a').2) :
    ((∃ i, a = zQ i) → ∃ i', a' = zQ i') ∧ ((∃ j b, a = zS j b) → ∃ j' b', a' = zS j' b') := by
  classical
  set F := zK p q m; have hs := xH.1; set u := s ^ 2
  set cp := cos (2 * pi / (p : ℝ)); set cq := cos (2 * pi / (q : ℝ))
  obtain ⟨hFA, hFB, hFC, sD, hos⟩ := zU p q m; have yb : 3 ≤ p := by omega
  obtain ⟨nG, ng, tV, yB, nn, xu, tJ, rK⟩ := j60 hp hq yD xH
  obtain ⟨_, _, _, _, _, _, yP, _, aJ, vH⟩ := w9 yb
  obtain ⟨nP, _, _, _, _, _, ys, _, _, _⟩ := w9 hq; have yt : 0 < u := sqp hs
  obtain ⟨vJ, oR, aN, hwAC, hwBC, oA, hcA, hcB, rf⟩ := zZ yb hq xH yB xu
  have gs : ∀ x y, u6 s F x y ↔ u6 s F y x := fun x y =>
    ⟨fun ⟨ne, z, hz, h1, h2, hr⟩ => ⟨ne.symm, z, hz, h2, h1, fun l a1 a2 => hr l a2 a1⟩,
     fun ⟨ne, z, hz, h1, h2, hr⟩ => ⟨ne.symm, z, hz, h2, h1, fun l a1 a2 => hr l a2 a1⟩⟩
  let xV (k : Fin (p + q + 2 * m)) := univ.filter (u6 s F k)
  let Wv (d : ℝ) := (-1 - u + u * d ^ 2) / (1 - u * (1 + d ^ 2))
  let Zv (d : ℝ) := -u / (1 - u * (1 + d ^ 2))
  have rC := fun x y1 y2 => j4 hs (F x) (F y1) (F y2) (xH.2.2.1 x)
  have nE : ∀ x y1 y2, minkowskiInner (mZ s (F x) (F y1)) (mZ s (F x) (F y2)) =
      let c1 := minkowskiInner (mY s (F x)) (mY s (F y1))
      let c2 := minkowskiInner (mY s (F x)) (mY s (F y2))
      (minkowskiInner (mY s (F y1)) (mY s (F y2)) - c1 * c2) /
        (√(1 - c1 ^ 2) * √(1 - c2 ^ 2)) := fun x y1 y2 =>
    uF (F x) (F y1) (F y2) (u7 hs (xH.2.2.1 x)).2.2.1
  obtain ⟨e, he⟩ := uL xH hh x6; have y3 : (xV a).card = (xV a').card := by
    rw [show (xV a).card = _ from (card_subtype _).symm,
      show (xV a').card = _ from (card_subtype _).symm]; exact card_congr e
  have sC : (∃ i, a = zQ i) → ∃ i', a' = zQ i' := fun ⟨i, ha⟩ => by
    rcases sD a' with ⟨i', rfl⟩ | ⟨l, rfl⟩ | ⟨j, b, rfl⟩
    · exact ⟨i', rfl⟩
    · exfalso; subst ha; change (xV (zQ i)).card = (xV (zR l)).card at y3
      rw [hcA, hcB] at y3; by_cases h1 : u * (w5 p ^ 2 + w5 q ^ 2) < 1
      · have fy : u * (1 + w5 q ^ 2) < 1 := by
          have : 1 < w5 p ^ 2 := by simpa using pow_lt_pow_left₀ nn zero_le_one (by
            omega : 2 ≠ 0)
          linarith only [h1, mtl this yt]
        rw [if_pos h1, if_pos h1, if_pos fy] at y3; omega
      · by_cases h2 : u * (1 + w5 q ^ 2) < 1
        · let lp : Fin q := ⟨(l.1 + 1) % q, nml _ l.pos⟩
          let lm : Fin q := ⟨(l.1 + q - 1) % q, nml _ l.pos⟩
          obtain ⟨hlm1, ya, _⟩ := (zV hq).2.2.2.2 l
          let b1 := e.symm ⟨zR lp, (oR l lp).mpr ⟨Or.inl rfl, h2⟩⟩
          let b2 := e.symm ⟨zR lm, (oR l lm).mpr ⟨Or.inr hlm1.symm, h2⟩⟩
          have dQ : b1.1 ≠ b2.1 := fun h0 => ya (fex (by
            have := cga (fun z => z.1.1) ((e.apply_symm_apply _).symm.trans
              ((cga e (Subtype.ext h0)).trans (e.apply_symm_apply _)))
            dsimp [zR] at this; omega))
          have cR : Wv (w5 p) ≤ Zv (w5 p) :=
            (div_le_div_iff_of_pos_right (sub_pos.mpr yB)).mpr (by linarith only [tV, vH])
          have xe : Wv (w5 p) ≤ minkowskiInner (mZ s (F (zQ i)) (F b1.1))
              (mZ s (F (zQ i)) (F b2.1)) := by
            have bV : ∀ i', zT p i i' → ∀ j' s', Zv (w5 p) ≤
                minkowskiInner (mZ s (F (zQ i)) (F (zQ i')))
                  (mZ s (F (zQ i)) (F (zS j' s'))) := fun i' hadj j' s' => by
              have yY : 0 < 1 - u * w5 p ^ 2 := by linarith only [yB, yt]
              rw [nE]; simp only [u9, F, hFA, hFC, zI, z7,
                izl, add_zero, hos, (zV yb).2.2.1 i i' hadj, zero_sub,
                mul_one, one_pow, show s ^ 2 = u from rfl, show u * w5 p * w5 p = u * w5 p ^ 2 by
                ring, mss yY.le]
              exact j5 yb yt yB rfl rfl rfl
            rcases sD b1.1 with ⟨i1, yA⟩ | ⟨l1, vU⟩ | ⟨j1, s1, bg⟩ <;>
              rcases sD b2.1 with ⟨i2, yr⟩ | ⟨l2, fp⟩ | ⟨j2, s2, hj2⟩
            · have a1 := (vJ i i1).mp (yA ▸ b1.2); have a2 := (vJ i i2).mp (yr ▸ b2.2)
              have fE : i1 ≠ i2 := fun h0 => dQ (by rw [yA, yr, h0])
              have sU := (rC (zQ i) (zQ i1) (zQ i2)).1 yb (cga snd (hFA i)) (cga snd (hFA i1))
                (cga snd (hFA i2)) yB
                (by
                    simp only [F, hFA, zI, z7, izl, add_zero]; exact (zV yb).2.2.1 i i1 a1)
                (by
                    simp only [F, hFA, zI, z7, izl, add_zero]; exact (zV yb).2.2.1 i i2 a2)
                (by
                    simp only [F, hFA, zI, z7, izl, add_zero]
                    exact (zV yb).2.2.2.1 i i1 i2 a1 a2 fE)
              rw [yA, yr, sU]
            · exact absurd ((aN i l2).mp (fp ▸ b2.2)) h1
            · rw [yA, hj2]; exact cR.trans (bV i1 ((vJ i i1).mp (yA ▸ b1.2)) j2 s2)
            · exact absurd ((aN i l1).mp (vU ▸ b1.2)) h1
            · exact absurd ((aN i l1).mp (vU ▸ b1.2)) h1
            · exact absurd ((aN i l1).mp (vU ▸ b1.2)) h1
            · rw [bg, yr, k5]
              exact cR.trans (bV i2 ((vJ i i2).mp (yr ▸ b2.2)) j1 s1)
            · exact absurd ((aN i l2).mp (fp ▸ b2.2)) h1
            · have sS := (rC (zQ i) (zS j1 s1) (zS j2 s2)).2
                (by simp only [F, hFA, hFC, one_pow, add_comm]; exact yB) (by simp only [F, hFC])
                (by simp only [F, hFA, hFC]; exact hos _ _ _)
                (by simp only [F, hFA, hFC]; exact hos _ _ _)
              rw [bg, hj2, sS]; simp only [F, hFA, hFC, one_pow, mul_one, add_comm (w5 p ^ 2) 1]
              by_cases hj : j1 = j2
              · subst hj; have cy : s1 ≠ s2 := fun h0 => dQ (by rw [bg, hj2, h0])
                have : inner ℝ (single ⟨4 + j1.1, by omega⟩ (wP s1) : Euc (4 + m))
                    (single ⟨4 + j1.1, by omega⟩ (wP s2)) = -1 := by
                  rw [inner_single_left, PiLp.single_apply, if_pos rfl]
                  rw [ctv]; exact wPn cy
                rw [this]; exact le_of_eq (by dsimp only [Wv, u]; ring)
              · have h0i : inner ℝ (single ⟨4 + j1.1, by omega⟩ (wP s1) : Euc (4 + m))
                    (single ⟨4 + j2.1, by omega⟩ (wP s2)) = 0 := by
                  rw [inner_single_left]; simp only [PiLp.single_apply, ext_iff]
                  rw [if_neg (by intro h0; exact hj (fex (by omega)))]; ring
                rw [h0i, zero_mul, zero_sub]; exact cR
          have sT := (rC (zR l) (zR lp) (zR lm)).1 hq (cga snd (hFB l)) (cga snd (hFB lp))
            (cga snd (hFB lm)) h2
            (by
                simp only [F, hFB, zI, z7, izl, zero_add]; exact (zV hq).2.2.1 l lp (Or.inl rfl))
            (by
                simp only [F, hFB, zI, z7, izl, zero_add]
                exact (zV hq).2.2.1 l lm (Or.inr hlm1.symm))
            (by
                simp only [F, hFB, zI, z7, izl, zero_add]
                exact (zV hq).2.2.2.1 l lp lm (Or.inl rfl) (Or.inr hlm1.symm) ya)
          rw [← hh.1, (he b1).1, (he b2).1, e.apply_symm_apply, e.apply_symm_apply, sT] at xe
          have xE := dll (mul_pos two_pos yt) (show 0 < 1 - u * (1 + w5 q ^ 2) by linarith)
            (show 1 - u * (1 + w5 q ^ 2) < 1 - u * (1 + w5 p ^ 2) by
              have : w5 p ^ 2 < w5 q ^ 2 := pow_lt_pow_left₀ tJ yP.le (by omega)
              linarith only [mtl this yt])
          have h1q' : 1 - u * (1 + w5 q ^ 2) ≠ 0 := by linarith
          have h1p' : 1 - u * (1 + w5 p ^ 2) ≠ 0 := (sub_pos.mpr yB).ne'
          have ts : Wv (w5 q) = -1 - 2 * u / (1 - u * (1 + w5 q ^ 2)) := by
            dsimp only [Wv]; rw [div_eq_iff h1q', sub_mul, dc0 _ h1q']; ring
          have hwp : Wv (w5 p) = -1 - 2 * u / (1 - u * (1 + w5 p ^ 2)) := by
            dsimp only [Wv]; rw [div_eq_iff h1p', sub_mul, dc0 _ h1p']; ring
          change Wv (w5 p) ≤ Wv (w5 q) at xe; linarith only [xe, ts, hwp, xE]
        · rw [if_neg h1, if_neg h1, if_neg h2] at y3; omega
    · exfalso; subst ha; have g8 : 1 ≤ m := lt_of_le_of_lt (zero_le _) j.2
      change (xV (zQ i)).card = (xV (zS j b)).card at y3; rw [hcA, rf] at y3
      split_ifs at y3
      all_goals omega
  clear nG; have sB : (∃ j b, a = zS j b) → ∃ j' b', a' = zS j' b' := fun ⟨j, b, ha⟩ => by
    have g8 : 1 ≤ m := lt_of_le_of_lt (zero_le _) j.2
    have yg : 1 < w5 p ^ 2 := one_lt_pow₀ nn (by omega)
    rcases sD a' with ⟨i', rfl⟩ | ⟨l', rfl⟩ | ⟨j', b', rfl⟩
    · exfalso; subst ha; change (xV (zS j b)).card = (xV (zQ i')).card at y3
      rw [rf, hcA] at y3
      split_ifs at y3 <;> omega
    · exfalso; subst ha; change (xV (zS j b)).card = (xV (zR l')).card at y3
      rw [rf, hcB] at y3
      split_ifs at y3 with vj <;> first | omega | linarith [mtl yg yt]
    · exact ⟨j', b', rfl⟩
  exact ⟨sC, sB⟩
private lemma j6v {p q m : ℕ} (hq : 3 ≤ q) {s : ℝ} (hs : 0 < s)
    (xH : u4 (zF m (DP p q)) 0 s (zK p q m))
    [∀ a, DecidablePred (u6 s (zK p q m) a)]
    (x : Fin (p + q + 2 * m)) (l : Fin q) (N : ℕ) (hNq : 2 * N ≤ q)
    (hud : s ^ 2 * (((zK p q m) x).2 ^ 2 + w5 q ^ 2) < 1)
    (wa : ∀ l', inner ℝ ((zK p q m) x).1 ((zK p q m) (zR l')).1 = 0 ∧
      u6 s (zK p q m) x (zR l')) :
    N ≤ (((univ.filter (u6 s (zK p q m) x)).erase (zR l)).image fun w' =>
      minkowskiInner (mZ s ((zK p q m) x) ((zK p q m) (zR l)))
        (mZ s ((zK p q m) x) ((zK p q m) w'))).card := by
  let F := zK p q m; let u := s ^ 2; obtain ⟨_, hFB, _, _, _⟩ := zU p q m
  have nP := (w9 hq).1; have ys := (w9 hq).2.2.2.2.2.2.1; have yt := sqp hs
  let gfn : Fin N → ℝ := fun t =>
    (cos (2 * pi * ((t.1 + 1 : ℕ) : ℝ) / (q : ℝ)) * (1 - u * (F x).2 ^ 2) -
      u * w5 q ^ 2) / (1 - u * ((F x).2 ^ 2 + w5 q ^ 2))
  refine le_trans (b := (univ.image gfn).card) ?_ (card_le_card fun val hv => by
    obtain ⟨t, -, rfl⟩ := fip hv; let lt : Fin q := ⟨(l.1 + (t.1 + 1)) % q, nml _ l.pos⟩
    refine fir ⟨zR lt, mem_erase.mpr ⟨fun h0 => by
        have hv' : lt.1 = l.1 := by simp [zR] at h0; omega
        dsimp [lt] at hv'
        by_cases xE : l.1 + (t.1 + 1) < q
        · rw [nme xE] at hv'; omega
        · rw [show l.1 + (t.1 + 1) = (l.1 + (t.1 + 1) - q) + q by omega, add_mod_right,
            nme] at hv'; omega,
       fmr ⟨miv _, (wa lt).2⟩⟩, ?_⟩
    have kd : (F (zR l)).2 = w5 q := cga snd (hFB l)
    have qcU : (F (zR lt)).2 = w5 q := cga snd (hFB lt)
    rw [(j4 hs (F x) (F (zR l)) (F (zR lt)) (xH.2.2.1 x)).2
      (kd.symm ▸ hud) (qcU.trans kd.symm) (wa l).1 (wa lt).1, kd]
    have yy : inner ℝ (F (zR l)).1 (F (zR lt)).1 =
        cos (2 * pi * ((t.1 + 1 : ℕ) : ℝ) / (q : ℝ)) := by
      simp only [F, hFB, zI, z7, izl, zero_add]; exact (zV hq).2.1 l (t.1 + 1) (by omega)
    rw [yy])
  rw [card_image_of_injective _ fun t1 t2 h0 => by
    by_contra xF
    have hd : 0 < 1 - u * ((F x).2 ^ 2 + w5 q ^ 2) := sub_pos.mpr hud
    have yH : 0 < 1 - u * (F x).2 ^ 2 := by linarith only [hud, mul_pos yt (sqp ys)]
    dsimp [gfn] at h0; have h0' := mrc hd.ne' ((div_eq_div_iff hd.ne' hd.ne').mp h0)
    have hce' := mrc yH.ne'
      (show cos (2 * pi * ((t1.1 + 1 : ℕ) : ℝ) / (q : ℝ)) * (1 - u * (F x).2 ^ 2) =
        cos (2 * pi * ((t2.1 + 1 : ℕ) : ℝ) / (q : ℝ)) * (1 - u * (F x).2 ^ 2) by
        linarith only [h0'])
    have bU : ∀ a1 b1 : Fin N, a1.1 < b1.1 → cos (2 * pi * ((b1.1 + 1 : ℕ) : ℝ) / (q : ℝ)) <
        cos (2 * pi * ((a1.1 + 1 : ℕ) : ℝ) / (q : ℝ)) := fun a1 b1 xE =>
      clt (dvn (mul_nonneg p2p.le (Nat.cast_nonneg _)) nP.le) ((div_le_iff₀ nP).mpr (by
          have v6 : 2 * ((b1.1 + 1 : ℕ) : ℝ) ≤ (q : ℝ) := by
            exact_mod_cast (show 2 * (b1.1 + 1) ≤ q by have := b1.2; omega)
          linarith only [mll v6 pps.le]))
        (dlr (mtl (cast_lt.mpr (by omega)) (p2p)) nP)
    exact (lt_or_gt_of_ne (val_ne_of_ne xF)).elim
      (fun h1 => (bU t1 t2 h1).ne' hce') (fun h1 => (bU t2 t1 h1).ne hce'),
    card_univ, card_fin]
private lemma j6 {p q m : ℕ} (hp : 7 ≤ p) (hq : 3 ≤ q) (yD : w5 p ^ 2 ≤
    (2 * cos (2 * pi / (p : ℝ)) - 1) * w5 q ^ 2)
    (hm : m = 0 ∨ (p = 7 ∧ q = 14)) {s : ℝ}
    (xH : u4 (zF m (DP p q)) 0 s (zK p q m))
    {h : LorMap (4 + m)} (hh : HY (4 + m) h)
    {a a' : Fin (p + q + 2 * m)}
    (x6 : kleinAct h '' HF (zF m (DP p q)) 0 s (zK p q m a).1 (zK p q m a).2 =
      HF (zF m (DP p q)) 0 s (zK p q m a').1 (zK p q m a').2) :
    ((∃ i, a = zQ i) → ∃ i', a' = zQ i') ∧ ((∃ j b, a = zS j b) → ∃ j' b', a' = zS j' b') ∧
    (∀ b b', u6 s (zK p q m) a b → u6 s (zK p q m) a' b' →
      h (mZ s (zK p q m a) (zK p q m b)) = mZ s (zK p q m a') (zK p q m b') →
      ((∃ i, a = zQ i) → (∀ l, b ≠ zR l) → ∀ l', b' ≠ zR l') ∧
      ((∃ j bl, a = zS j bl) → (∃ i, b = zQ i) → ∃ i', b' = zQ i')) := by
  classical
  set F := zK p q m; have hs := xH.1; set u := s ^ 2
  set cp := cos (2 * pi / (p : ℝ)); set cq := cos (2 * pi / (q : ℝ))
  obtain ⟨hFA, hFB, hFC, sD, hos⟩ := zU p q m; have yb : 3 ≤ p := by omega
  obtain ⟨nG, ng, tV, yB, nn, xu, tJ, rK⟩ := j60 hp hq yD xH
  obtain ⟨_, _, _, _, _, _, yP, _, aJ, vH⟩ := w9 yb
  obtain ⟨nP, _, _, _, _, _, ys, _, _, _⟩ := w9 hq; have yt : 0 < u := sqp hs
  obtain ⟨vJ, oR, aN, hwAC, hwBC, oA, hcA, hcB, rf⟩ := zZ yb hq xH yB xu
  have gs : ∀ x y, u6 s F x y ↔ u6 s F y x := fun x y =>
    ⟨fun ⟨ne, z, hz, h1, h2, hr⟩ => ⟨ne.symm, z, hz, h2, h1, fun l a1 a2 => hr l a2 a1⟩,
     fun ⟨ne, z, hz, h1, h2, hr⟩ => ⟨ne.symm, z, hz, h2, h1, fun l a1 a2 => hr l a2 a1⟩⟩
  let xV (k : Fin (p + q + 2 * m)) := univ.filter (u6 s F k)
  have rC := fun x y1 y2 => j4 hs (F x) (F y1) (F y2) (xH.2.2.1 x)
  have nE : ∀ x y1 y2, minkowskiInner (mZ s (F x) (F y1)) (mZ s (F x) (F y2)) =
      let c1 := minkowskiInner (mY s (F x)) (mY s (F y1))
      let c2 := minkowskiInner (mY s (F x)) (mY s (F y2))
      (minkowskiInner (mY s (F y1)) (mY s (F y2)) - c1 * c2) /
        (√(1 - c1 ^ 2) * √(1 - c2 ^ 2)) := fun x y1 y2 =>
    uF (F x) (F y1) (F y2) (u7 hs (xH.2.2.1 x)).2.2.1
  obtain ⟨e, he⟩ := uL xH hh x6; let gb (x w : Fin (p + q + 2 * m)) : Finset ℝ :=
    ((xV x).erase w).image fun w' => minkowskiInner (mZ s (F x) (F w)) (mZ s (F x) (F w'))
  have gV : ∀ x (l : Fin q) N, 2 * N ≤ q → u * ((F x).2 ^ 2 + w5 q ^ 2) < 1 →
      _ → N ≤ (gb x (zR l)).card := @j6v p q m hq s hs xH _
  obtain ⟨sC, sB⟩ := j6a hp hq yD xH hh x6; refine ⟨sC, sB, fun b b' hwb hwb' gu => ?_⟩
  have ko : gb a b = gb a' b' := by
    have heb : (e ⟨b, hwb⟩).1 = b' := by
      set b1 := (e ⟨b, hwb⟩).1
      have hre : mZ s (F a') (F b1) = mZ s (F a') (F b') := (he ⟨b, hwb⟩).1.symm.trans gu
      by_contra xF
      rcases (e ⟨b, hwb⟩).2 with ⟨vX, x1, x7, h1x, v7, iE⟩
      rcases hwb' with ⟨h2a, x2, gy, h2x, h2b, _⟩
      obtain ⟨_, _, _, hr1x, _⟩ := uE xH vX x7 h1x v7
      obtain ⟨_, _, _, _, xu, _⟩ := uE xH h2a gy h2x h2b
      have hux : minkowskiInner (mY s (F b')) (1, x1) = 0 := by
        rw [xu, ← hre, k7, k9, k9, (u8 hs (xH.2.2.1 a') x1).2.2.mpr h1x, hr1x]; ring
      exact (iE b' h2a (Ne.symm xF)).ne ((u8 hs (xH.2.2.1 b') x1).2.2.mp hux)
    ext val; simp only [gb, xV, mem_image, mem_erase, mem_filter, mem_univ, true_and]
    exact ⟨fun ⟨w', ⟨xF, hw'⟩, hv⟩ => ⟨(e ⟨w', hw'⟩).1,
        ⟨fun h0 => xF (cga Subtype.val (e.injective (Subtype.ext (h0.trans heb.symm)))),
         (e ⟨w', hw'⟩).2⟩, by rw [← hv, ← gu, ← (he ⟨w', hw'⟩).1, hh.1]⟩,
      fun ⟨w', ⟨xF, hw'⟩, hv⟩ => ⟨(e.symm ⟨w', hw'⟩).1, ⟨fun h0 => xF ((cga Subtype.val
          ((e.apply_symm_apply ⟨w', hw'⟩).symm.trans (cga e (Subtype.ext h0)))).trans
              heb), (e.symm ⟨w', hw'⟩).2⟩,
        by rw [← hv, ← gu, ← hh.1, (he _).1, e.apply_symm_apply]⟩⟩
  clear tJ nn; have tY : ∀ x w w1 w2, (F w1).2 = (F w2).2 →
      inner ℝ (F x).1 (F w1).1 = inner ℝ (F x).1 (F w2).1 →
      inner ℝ (F w).1 (F w1).1 = inner ℝ (F w).1 (F w2).1 →
      minkowskiInner (mZ s (F x) (F w)) (mZ s (F x) (F w1)) =
        minkowskiInner (mZ s (F x) (F w)) (mZ s (F x) (F w2)) :=
    fun x w w1 w2 h1 h2 h3 => by rw [nE, nE]; simp only [u9, h1, h2, h3]
  have nB : ∀ i0 l0, inner ℝ (F (zQ i0)).1 (F (zR l0)).1 = 0 := fun i0 l0 => by
    simp only [F, hFA, hFB, zI, z7, izl, izr, add_zero]
  have vY : ∀ i0 j0 b0, inner ℝ (F (zQ i0)).1 (F (zS j0 b0)).1 = 0 := fun i0 j0 b0 => by
    simp only [F, hFA, hFC]; exact hos _ j0 b0
  have nC : ∀ j0 b0 i0, inner ℝ (F (zS j0 b0)).1 (F (zQ i0)).1 = 0 := fun j0 b0 i0 => by
    rw [ric]; exact vY i0 j0 b0
  have nj : ∀ j0 b0 l0, inner ℝ (F (zS j0 b0)).1 (F (zR l0)).1 = 0 := fun j0 b0 l0 => by
    simp only [F, hFC, hFB]; rw [ric]; exact hos _ j0 b0
  have tS : ∀ j1 b1 j2 b2, j1 ≠ j2 →
      inner ℝ (F (zS j1 b1)).1 (F (zS j2 b2)).1 = 0 := fun j1 b1 j2 b2 xF => by
    simp only [F, hFC, inner_single_left, PiLp.single_apply, ext_iff]
    rw [if_neg (fun h0 => xF (fex (by omega))), mul_zero]
  have gY : ∀ i0, (F (zQ i0)).2 = w5 p := fun i0 => by simp only [F, hFA]
  have ft : ∀ l0, (F (zR l0)).2 = w5 q := fun l0 => by simp only [F, hFB]
  have gL : ∀ j0 b0, (F (zS j0 b0)).2 = 1 := fun j0 b0 => by simp only [F, hFC]
  refine ⟨fun ⟨i, ha⟩ vk l' hb' => ?_, fun ⟨j, bl, ha⟩ ⟨i, hb⟩ => ?_⟩
  · obtain ⟨i', ha'⟩ := sC ⟨i, ha⟩; subst ha ha' hb'
    have px := (aN i' l').mp hwb'; let ip : Fin p := ⟨(i.1 + 1) % p, nml _ i.pos⟩
    let im : Fin p := ⟨(i.1 + p - 1) % p, nml _ i.pos⟩
    let rfn w2 := minkowskiInner (mZ s (F (zQ i)) (F b)) (mZ s (F (zQ i)) (F w2))
    have ro : ∀ l2, rfn (zR l2) = rfn (zR ⟨0, by omega⟩) := fun l2 =>
      tY _ _ _ _ ((ft l2).trans (ft _).symm) ((nB i l2).trans (nB i _).symm) (by
        rcases sD b with ⟨i1, rfl⟩ | ⟨l1, rfl⟩ | ⟨j1, b1, rfl⟩
        · rw [nB, nB]
        · exact absurd rfl (vk l1)
        · rw [nj, nj])
    have nM : (gb (zQ i) b).card ≤ if m = 0 then 3 else 4 := by
      by_cases g9 : m = 0
      · rw [if_pos g9]
        refine (card_le_card (t := {rfn (zQ ip), rfn (zQ im), rfn (zR ⟨0, by omega⟩)})
          fun _ hv => ?_).trans card_le_three
        obtain ⟨w2, hw2, rfl⟩ := fip hv; rcases sD w2 with ⟨i2, rfl⟩ | ⟨l2, rfl⟩ | ⟨j2, _, _⟩
        · rcases (((zV yb).2.2.2.2 i).2.2 i2).mp
            ((vJ i i2).mp (fmp (mem_erase.mp hw2).2).2) with rfl | rfl
          · exact fis _ _
          · exact fio (fis _ _)
        · change rfn (zR l2) ∈ _; rw [ro l2]
          exact fio (fio (mem_singleton_self _))
        · exact elim0 (g9 ▸ j2)
      · rw [if_neg g9]; let c0 : Fin (p + q + 2 * m) := zS ⟨0, by omega⟩ true
        by_cases hC : ∃ j1 b1, b = zS j1 b1
        · rcases hC with ⟨j1, b1, rfl⟩
          let Wv (d : ℝ) := (-1 - u + u * d ^ 2) / (1 - u * (1 + d ^ 2))
          let Zv (d : ℝ) := -u / (1 - u * (1 + d ^ 2))
          refine (card_le_card (t := {rfn (zQ ip), Wv (w5 p), Zv (w5 p), rfn (zR ⟨0, by omega⟩)})
            fun _ hv => ?_).trans ((card_insert_le _ _).trans (add_le_add_right card_le_three 1))
          obtain ⟨w2, hw2, rfl⟩ := fip hv; obtain ⟨vL, q8⟩ := mem_erase.mp hw2
          have hsw2' := (fmp q8).2; rcases sD w2 with ⟨i2, rfl⟩ | ⟨l2, rfl⟩ | ⟨j2, b2, rfl⟩
          · change rfn (zQ i2) ∈ _
            have hiA : ∀ ix, zT p i ix → inner ℝ (F (zQ i)).1 (F (zQ ix)).1 = cp := fun ix hix => by
                simp only [F, hFA, zI, z7, izl, add_zero]; exact (zV yb).2.2.1 i ix hix
            rw [show rfn (zQ i2) = rfn (zQ ip) from tY _ _ (zQ i2) (zQ ip)
              ((gY i2).trans (gY ip).symm)
              ((hiA i2 ((vJ i i2).mp hsw2')).trans (hiA ip (Or.inl rfl)).symm)
              ((nC j1 b1 i2).trans (nC j1 b1 ip).symm)]
            exact fis _ _
          · change rfn (zR l2) ∈ _; rw [ro l2]
            exact fio (fio (fio (mem_singleton_self _)))
          · rw [(rC _ _ _).2 (by rwa [gY, gL, one_pow, add_comm]) (by rw [gL, gL])
              (vY i j1 b1) (vY i j2 b2), gY, gL, one_pow, mul_one, add_comm (w5 p ^ 2) 1]
            by_cases hj : j1 = j2
            · subst hj; have cy : b1 ≠ b2 := fun h0 => vL (by rw [h0])
              have : inner ℝ (F (zS j1 b1)).1 (F (zS j1 b2)).1 = -1 := by
                simp only [F, hFC, inner_single_left, PiLp.single_apply, ↓reduceIte, ctv]
                exact wPn fun h0 => cy (h0 ▸ rfl)
              rw [this]; exact fio (fmi.mpr (Or.inl (by dsimp only [Wv]; ring)))
            · rw [tS j1 b1 j2 b2 hj]
              exact fio (fio (fmi.mpr (Or.inl (by dsimp only [Zv, u]; ring))))
        · refine (card_le_card (t := {rfn (zQ ip), rfn (zQ im), rfn c0, rfn (zR ⟨0, by omega⟩)})
            fun _ hv => ?_).trans ((card_insert_le _ _).trans (add_le_add_right card_le_three 1))
          obtain ⟨w2, hw2, rfl⟩ := fip hv; have hsw2' := (fmp (mem_erase.mp hw2).2).2
          rcases sD b with ⟨i1, rfl⟩ | ⟨l1, rfl⟩ | ⟨j1, b1, rfl⟩
          · rcases sD w2 with ⟨i2, rfl⟩ | ⟨l2, rfl⟩ | ⟨j2, b2, rfl⟩
            · rcases (((zV yb).2.2.2.2 i).2.2 i2).mp ((vJ i i2).mp hsw2') with
                rfl | rfl
              · exact fis _ _
              · exact fio (fis _ _)
            · change rfn (zR l2) ∈ _; rw [ro l2]
              exact fio (fio (fio (mem_singleton_self _)))
            · change rfn (zS j2 b2) ∈ _
              rw [show rfn (zS j2 b2) = rfn c0 from tY _ _ (zS j2 b2) c0
                ((gL _ _).trans (gL _ _).symm) ((vY _ _ _).trans (vY _ _ _).symm)
                ((vY _ _ _).trans (vY _ _ _).symm)]
              exact fio (fio (fis _ _))
          · exact absurd rfl (vk l1)
          · exact absurd ⟨j1, b1, rfl⟩ hC
    rw [ko] at nM; have hB0 : ∀ l, inner ℝ (F (zQ i')).1 (F (zR l)).1 = 0 ∧
        u6 s F (zQ i') (zR l) := fun l => ⟨nB i' l, (aN i' l).mpr px⟩
    rcases hm with g9 | ⟨_, hq14⟩
    · have := gV (zQ i') l' 4 (by omega) (by rwa [gY]) hB0
      rw [if_pos g9] at nM; omega
    · have := gV (zQ i') l' 5 (by omega) (by rwa [gY]) hB0
      split_ifs at nM <;> omega
  · obtain ⟨j', bl', ha'⟩ := sB ⟨j, bl, ha⟩; subst ha ha' hb
    clear sC sB; rcases hm with g9 | ⟨yp, hq14⟩
    · exact elim0 (g9 ▸ j)
    · rcases sD b' with ⟨i', rfl⟩ | ⟨l', rfl⟩ | ⟨j2, b2, rfl⟩
      · exact ⟨i', rfl⟩
      · exfalso
        have gv := (hwBC l' j' bl').mp ((gs _ _).mp hwb')
        have h7 := gV (zS j' bl') l' 7 (by omega) (by rw [gL, one_pow]; exact gv) fun l =>
          ⟨nj j' bl' l, (gs _ _).mpr ((hwBC l j' bl').mpr gv)⟩
        let fA (t : ℕ) := (cos (2 * pi * (t : ℝ) / (p : ℝ)) * (1 - u) - u * w5 p ^ 2) /
          (1 - u * (1 + w5 p ^ 2))
        let vB := minkowskiInner (mZ s (F (zS j bl)) (F (zQ i)))
          (mZ s (F (zS j bl)) (F (zR ⟨0, by omega⟩)))
        let vC := if h : 2 ≤ m then minkowskiInner (mZ s (F (zS j bl)) (F (zQ i))) (mZ s
          (F (zS j bl)) (F (zS ⟨if j.1 = 0 then 1 else 0, by split_ifs <;> omega⟩ true))) else 0
        have hsub : gb (zS j bl) (zQ i) ⊆ {fA 1, fA 2, fA 3, vB, vC} := fun _ hv => by
          obtain ⟨w2, hw2, rfl⟩ := fip hv; obtain ⟨vL, q8⟩ := mem_erase.mp hw2
          rcases sD w2 with ⟨i2, rfl⟩ | ⟨l2, rfl⟩ | ⟨j3, b3, rfl⟩
          · let t := (i2.1 + p - i.1) % p
            have hti : i2 = ⟨(i.1 + t) % p, nml _ i.pos⟩ := fex (by
              dsimp only [t]; have hi : i.1 < p := i.2; have hj : i2.1 < p := i2.2
              by_cases xJ : i.1 ≤ i2.1
              · rw [show i2.1 + p - i.1 = (i2.1 - i.1) + p by omega, add_mod_right,
                  nme (by omega : i2.1 - i.1 < p), Nat.add_sub_cancel' xJ, nme hj]
              · rw [nme (by omega : i2.1 + p - i.1 < p), show i.1 + (i2.1 + p - i.1) = i2.1 + p
                  by omega, add_mod_right, nme hj])
            have gH : 1 ≤ t ∧ t ≤ 6 := ⟨by
              by_contra h0; exact vL (cga zQ (by
                simp [hti, show t = 0 by omega, Nat.mod_eq_of_lt i.2])),
              by have := nml (i2.1 + p - i.1) (show 0 < p by omega); omega⟩
            rw [(rC _ _ _).2 (by rwa [gL, gY, one_pow]) (by rw [gY, gY]) (nC j bl i)
              (nC j bl i2), gL, gY, one_pow, hti, show inner ℝ (F (zQ i)).1
                (F (zQ ⟨(i.1 + t) % p, nml _ i.pos⟩)).1 = cos (2 * pi * (t : ℝ) / (p : ℝ)) by
                simp only [F, hFA, zI, z7, izl, add_zero]
                exact (zV yb).2.1 i t (by omega), mul_one]
            have cl : ∀ k ≤ 7, fA (7 - k) = fA k := fun k hk => by
              dsimp only [fA]; congr 3; rw [yp, cast_sub hk]; simp only [cast_ofNat]
              rw [show 2 * pi * (7 - (k : ℝ)) / 7 = -(2 * pi * (k : ℝ) / 7) + 2 * pi
                by ring, cos_add_two_pi, cng]
            change fA t ∈ _
            rcases (show t = 1 ∨ t = 2 ∨ t = 3 ∨ t = 4 ∨ t = 5 ∨ t = 6 by omega) with h | h | h |
              h | h | h <;> rw [h] <;> [skip; skip; skip; rw [cl 3 (by omega)]; rw [cl 2
              (by omega)]; rw [cl 1 (by omega)]] <;> simp only [fmi, true_or, or_true]
          · rw [tY _ _ (zR l2) (zR ⟨0, by omega⟩) (by rw [ft, ft])
              (by rw [nj, nj]) (by rw [nB, nB])]; simp [vB]
          · have hj3 := ((oA j bl j3 b3).mp (fmp q8).2).symm
            have vT : 2 ≤ m := by have := j.2; have := j3.2; have := val_ne_of_ne hj3; omega
            have rR : j ≠ ⟨if j.1 = 0 then 1 else 0, by split_ifs <;> omega⟩ := fun h => by
              have := cga Fin.val h; dsimp at this; split_ifs at this <;> omega
            simp only [vC, dif_pos vT, fmi, mem_singleton]
            exact Or.inr (Or.inr (Or.inr (Or.inr (tY _ _ _ _ (by rw [gL, gL])
              ((tS _ _ _ _ hj3).trans (tS _ _ _ _ rR).symm) (by rw [vY, vY])))))
        have := (card_le_card hsub).trans ((card_insert_le _ _).trans
          (add_le_add_right ((card_insert_le _ _).trans (add_le_add_right card_le_three 1)) 1))
        rw [ko] at this; omega
      · clear gV tY nB vY; exfalso
        obtain ⟨hc7, -, b8, rx, -⟩ := zN; let i1 : Fin p := ⟨(i.1 + 1) % p, nml _ i.pos⟩
        have nl : zQ (q := q) (m := m) i1 ≠ zQ i := fun h0 => by
          have := cga Fin.val h0; dsimp only [zQ, i1] at this; have _ := i.2; subst yp; omega
        have xD : 0 < minkowskiInner (mZ s (F (zS j bl)) (F (zQ i)))
            (mZ s (F (zS j bl)) (F (zQ i1))) := by
          rw [(rC _ _ _).2 (by rwa [gL, gY, one_pow]) ((gY _).trans (gY _).symm)
            (nC j bl i) (nC j bl i1), gL, gY, one_pow]
          have yy : inner ℝ (F (zQ i)).1 (F (zQ i1)).1 = cp := by
            simp only [F, hFA, zI, z7, izl, add_zero]; exact (zV yb).2.2.1 i i1 (Or.inl rfl)
          rw [yy]; refine dvp ?_ (by linarith only [yB, yt])
          subst yp hq14; simp only [cp, cast_ofNat] at *
          linarith [mtr (by linarith : 0 < 1 - u) hc7, mtl b8 yt, mtl rx yt, ng]
        obtain ⟨w2, hw2, hveq⟩ := fip (ko.le (fir ⟨zQ i1, mem_erase.mpr ⟨nl,
            fmr ⟨miv _, (gs _ _).mpr (hwAC i1 j bl)⟩⟩, rfl⟩))
        obtain ⟨vL, q8⟩ := mem_erase.mp hw2; have hsw2' := (fmp q8).2
        have ho1 := tS j' bl' j2 b2 ((oA j' bl' j2 b2).mp hwb').symm
        have ho2 : inner ℝ (F (zS j' bl')).1 (F w2).1 = 0 := by
          rcases sD w2 with ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨j3, b3, rfl⟩
          · exact nC _ _ _
          · exact nj _ _ _
          · exact tS _ _ _ _ ((oA j' bl' j3 b3).mp hsw2').symm
        have gP : inner ℝ (F (zS j2 b2)).1 (F w2).1 ≤ 0 := by
          rcases sD w2 with ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨j3, b3, rfl⟩
          · exact (nC _ _ _).le
          · exact (nj _ _ _).le
          · by_cases hj : j3 = j2
            · subst hj; have hbn : b3 ≠ b2 := fun h0 => vL (by rw [h0])
              simp only [F, hFC, inner_single_left, PiLp.single_apply, ↓reduceIte, ctv]
              linarith only [wPn hbn.symm]
            · exact (tS _ _ _ _ (Ne.symm hj)).le
        have vE : 0 < 1 - u := (by linarith only [yt, xu]); have en := (xH.2.2.1 w2).2
        have q6 := (u7 hs (xH.2.2.1 w2)).1; have pv := mul_pos yt en.1
        have gl : 0 < 1 - minkowskiInner (mY s (F (zS j' bl'))) (mY s (F (zS j2 b2))) ^ 2 := by
          rcases hwb' with ⟨ne', z, hz, z1, z2, _⟩; exact (uE xH ne' hz z1 z2).1
        have yU : 0 < 1 - minkowskiInner (mY s (F (zS j' bl'))) (mY s (F w2)) ^ 2 := by
          rcases hsw2' with ⟨ne', z, hz, z1, z2, _⟩; exact (uE xH ne' hz z1 z2).1
        have vI : minkowskiInner (mZ s (F (zS j' bl')) (F (zS j2 b2)))
            (mZ s (F (zS j' bl')) (F w2)) < 0 := by
          rw [nE]; refine div_neg_of_neg_of_pos ?_ (mul_pos (sp0 gl) (sp0 yU))
          simp only [u9, ho1, ho2, gL j' bl', gL j2 b2, show s ^ 2 = u from rfl,
            zero_sub, one_pow, mul_one, ← sq (√(1 - u)), sqs vE.le]
          refine lt_of_eq_of_lt (b := (inner ℝ (F (zS j2 b2)).1 (F w2).1 * (1 - u) -
              u * (F w2).2) / ((1 - u) * √(1 - u) * √(1 - u * (F w2).2 ^ 2)))
            (by
              field_simp [vE.ne', (sp0 vE).ne', (sp0 q6).ne']; ring)
            (div_neg_of_neg_of_pos
              (by linarith only [pv, mlr gP vE.le])
              (mul_pos (mul_pos vE (sp0 vE)) (sp0 q6)))
        linarith only [vI, xD, hveq]
private lemma j7 {p q m : ℕ} (hp : 7 ≤ p) (hq : 3 ≤ q)
    (yD : w5 p ^ 2 ≤ (2 * cos (2 * pi / (p : ℝ)) - 1) * w5 q ^ 2)
    (hm : m = 0 ∨ (p = 7 ∧ q = 14)) :
    ¬ TH (4 + m) (zF m (DP p q)) := by
  classical
  rintro ⟨c, s, ι, g, hc, hs, gC, hg, hcov, -, xX, kf⟩
  obtain ⟨hed, vW, -, xj⟩ := zL (by omega : 3 ≤ p) hq m
  have qcV : finrank ℝ (affineSpan ℝ (zF m (DP p q) : Set (Euc (4 + m)))).direction = 4 + m :=
    match m, hed with | 0, h0 => h0.2.1 | 1, h1 => h1.2.1 | _ + 2, h2 => h2.2.1
  obtain rfl : c = 0 := uR qcV vW hc
  set F := zK p q m; set u := s ^ 2; set cp := cos (2 * pi / (p : ℝ))
  obtain ⟨hFA, hFB, hFC, sD, hos⟩ := zU p q m; have xH : u4 (zF m (DP p q)) 0 s F :=
    zY (by omega) hq hs fun k => (gC _ _ ((xj _ _).mpr ⟨k, rfl⟩)).1
  obtain ⟨nG, ng, tV, yB, nn, xu, -, -⟩ := j60 hp hq yD xH
  obtain ⟨_, _, _, _, _, _, yP, _, -, vH⟩ := w9 (by omega : 3 ≤ p); have yS : 0 < u := sqp hs
  have vJ := (zZ (by omega) hq xH yB xu).1; have gs : ∀ x y, u6 s F x y ↔ u6 s F y x := fun x y =>
    ⟨fun ⟨ne, z, hz, h1, h2, hr⟩ => ⟨ne.symm, z, hz, h2, h1, fun l a1 a2 => hr l a2 a1⟩,
     fun ⟨ne, z, hz, h1, h2, hr⟩ => ⟨ne.symm, z, hz, h2, h1, fun l a1 a2 => hr l a2 a1⟩⟩
  obtain ⟨i0, -⟩ := hcov 0 (by rw [kleinBall, mem_ball, dist_self]; exact one_pos)
  let a0 : Fin (p + q + 2 * m) := zQ ⟨0, by omega⟩; let b0 : Fin (p + q + 2 * m) := zQ ⟨1, by omega⟩
  have hglue' : ∀ (i : ι) k, ∃ j k', j ≠ i ∧
      kleinAct (g i) '' HF (zF m (DP p q)) 0 s (F k).1 (F k).2 =
        kleinAct (g j) '' HF (zF m (DP p q)) 0 s (F k').1 (F k').2 :=
    fun i k => by
      obtain ⟨j, u', d', rU, hf', xG⟩ := kf i _ _ ((xj _ _).mpr ⟨k, rfl⟩)
      obtain ⟨k', hk'⟩ := (xj u' d').mp hf'; exact ⟨j, k', rU, by rwa [hk']⟩
  obtain ⟨i1, a1, rV, hgl0⟩ := hglue' i0 a0
  obtain ⟨K, hK, fa, fb, yu, hfa0, hfb0, -, nr, yQ, -, ⟨oP, i9, iQ⟩, xS⟩ :=
    uQ xH hg (fun _ _ h => xX _ _ h) hglue' i0 i1 a0 b0 a1
      ((vJ _ _).mpr (Or.inl (by dsimp; rw [nme (show 1 < p by omega)]))) rV hgl0
  let yj (k : Fin (p + q + 2 * m)) := ∃ i, k = zQ i
  let gw (k : Fin (p + q + 2 * m)) := ∃ j b, k = zS j b
  have vc : ∀ k, ¬ (yj k ∧ gw k) := fun _ ⟨⟨_, h1⟩, ⟨_, b, h2⟩⟩ => by
    rw [h1] at h2; have := cga (·.1) h2; cases b <;> dsimp [zQ, zS] at this <;> omega
  have gz : ∀ (r : Fin K) u0 w0, u6 s F u0 w0 →
      kleinAct (yu r) '' HF (zF m (DP p q)) 0 s (F u0).1 (F u0).2 =
        HF (zF m (DP p q)) 0 s (F (fa r.succ)).1 (F (fa r.succ)).2 →
      yu r (mZ s (F u0) (F w0)) = mZ s (F (fa r.succ)) (F (fb r.succ)) →
      ((yj u0 ∧ (yj w0 ∨ gw w0)) → yj (fa r.succ) ∧ (yj (fb r.succ) ∨ gw (fb r.succ))) ∧
      ((gw u0 ∧ yj w0) → gw (fa r.succ) ∧ yj (fb r.succ)) := fun r u0 w0 vR xh gk => by
    obtain ⟨pA, pC, pw⟩ := j6 hp hq yD hm xH (yQ r).1 xh
    obtain ⟨pwA, pwC⟩ := pw w0 (fb r.succ) vR (nr r.succ) gk
    refine ⟨fun ⟨hu, hw⟩ => ⟨pA hu, ?_⟩, fun ⟨hu, hw⟩ => ⟨pC hu, pwC hu hw⟩⟩
    rcases sD (fb r.succ) with h1 | ⟨lb, gV⟩ | h3
    · exact Or.inl h1
    · exact absurd gV (pwA hu (fun l hl => hw.elim
        (fun ⟨_, h⟩ => by rw [hl] at h; have := cga (·.1) h; dsimp [zQ, zR] at this; omega)
        (fun ⟨_, b, h⟩ => by rw [hl] at h; cases b <;> simp [zR, zS, ext_iff] at h <;> omega))
        lb)
    · exact Or.inr h3
  have n9 : ∀ r : Fin (K + 1), (yj (fa r) ∧ yj (fb r)) ∨
      (yj (fa r) ∧ gw (fb r)) ∨ (gw (fa r) ∧ yj (fb r)) := by
    intro ⟨rv, hrv⟩; induction rv with
    | zero => exact Or.inl ⟨⟨_, hfa0⟩, ⟨_, hfb0⟩⟩
    | succ rv ih =>
      let r : Fin K := ⟨rv, by omega⟩; obtain ⟨-, xh, -, gk, -⟩ := yQ r; by_cases h0 : rv = 0
      · subst h0; simp only [r, ↓reduceIte] at xh gk
        obtain ⟨ha, hb | hc⟩ := (gz r _ _ (nr 0) xh gk).1 ⟨⟨_, hfa0⟩, Or.inl ⟨_, hfb0⟩⟩
        · exact Or.inl ⟨ha, hb⟩
        · exact Or.inr (Or.inl ⟨ha, hc⟩)
      · simp only [r, h0, ↓reduceIte] at xh gk
        have s' := gz r _ _ ((gs _ _).mp (nr r.castSucc)) xh gk
        rcases ih (by omega) with ⟨ha, hb⟩ | ⟨ha, hb⟩ | ⟨ha, hb⟩
        · exact (s'.1 ⟨hb, Or.inl ha⟩).2.elim (fun h => Or.inl ⟨(s'.1 ⟨hb, Or.inl ha⟩).1, h⟩)
            (fun h => Or.inr (Or.inl ⟨(s'.1 ⟨hb, Or.inl ha⟩).1, h⟩))
        · exact Or.inr (Or.inr (s'.2 ⟨hb, ha⟩))
        · exact (s'.1 ⟨hb, Or.inr ha⟩).2.elim (fun h => Or.inl ⟨(s'.1 ⟨hb, Or.inr ha⟩).1, h⟩)
            (fun h => Or.inr (Or.inl ⟨(s'.1 ⟨hb, Or.inr ha⟩).1, h⟩))
  let gB := arccos ((u * w5 p ^ 2 - cp) / (1 - u * w5 p ^ 2))
  let gA := arccos (u * w5 p / (√(1 - u * w5 p ^ 2) * √(1 - u)))
  have bu : ∀ r, yj (fa r) → yj (fb r) → uN s F (fa r) (fb r) = gB := by
    rintro r ⟨i1, h1⟩ ⟨i2, h2⟩
    have ha := (vJ i1 i2).mp (h1 ▸ h2 ▸ nr r); rw [uN, hypDihedralAngle, h1, h2]
    simp only [F, hFA, zI, z7, izl, add_zero,
      (zV (by omega)).2.2.1 i1 i2 ha, u, gB, cp, ← sq (√_),
      sqs (show 0 ≤ 1 - s ^ 2 * w5 p ^ 2 by linarith only [yS, yB]),
      show s ^ 2 * w5 p * w5 p = s ^ 2 * w5 p ^ 2 by ring]
  have bt : ∀ r, (yj (fa r) ∧ gw (fb r)) ∨ (gw (fa r) ∧ yj (fb r)) → uN s F (fa r) (fb r) = gA := by
    rintro r (⟨⟨i, hi⟩, ⟨j, b, hj⟩⟩ | ⟨⟨j, b, hj⟩, ⟨i, hi⟩⟩)
    · rw [uN, hypDihedralAngle, hi, hj]; simp [F, hFA, hFC, hos, gA, u]
    · rw [uN, hypDihedralAngle, hi, hj]
      have h0 : inner ℝ (F (zS j b)).1 (F (zQ i)).1 = 0 := by
        simp only [F, hFA, hFC]; rw [ric]; exact hos _ _ _
      rw [h0]; simp only [F, hFA, hFC, one_pow, mul_one, sub_zero, gA, u]
      rw [mul_comm (√(1 - s ^ 2))]
  have qG : 2 * pi / 3 < gB := by
    rw [← show arccos (-1 / 2) = 2 * pi / 3 by
      rw [show (-1 : ℝ) / 2 = cos (2 * pi / 3) by
        rw [show 2 * pi / 3 = pi - pi / 3 by ring, cos_pi_sub, cos_pi_div_three]; ring]
      exact arccos_cos (by linarith only [pps]) (by linarith only [pps])]
    have yY : 0 < 1 - u * w5 p ^ 2 := by linarith only [yS, yB]
    exact ala ((le_div_iff₀ yY).mpr (by linarith)) ((div_lt_iff₀ yY).mpr (by linarith))
      (by norm_num)
  rcases hm with g9 | ⟨yp, hq14⟩
  · have wa : ∀ r, uN s F (fa r) (fb r) = gB := fun r =>
      (n9 r).elim (fun h => bu r h.1 h.2) fun h =>
        h.elim (fun ⟨_, j, _, _⟩ => elim0 (g9 ▸ j)) (fun ⟨⟨j, _, _⟩, _⟩ => elim0 (g9 ▸ j))
    simp only [wa, sum_const, card_univ, card_fin, nsmul_eq_mul] at xS; linarith [mul_lt_mul'
      (Nat.ofNat_le_cast.mpr (by omega : 3 ≤ _)) qG (by linarith [pps]) (cast_pos.mpr K.succ_pos)]
  · clear qcV nn vJ; let pJ := univ.filter fun r : Fin (K + 1) => yj (fa r) ∧ yj (fb r)
    let pU := univ.filter fun r : Fin (K + 1) => yj (fa r) ∧ gw (fb r)
    let SCA := univ.filter fun r : Fin (K + 1) => gw (fa r) ∧ yj (fb r)
    have rQ : ¬ gw (fb (last K)) := fun hc => vc b0 ⟨⟨_, rfl⟩,
      (j6 hp hq yD (Or.inr ⟨yp, hq14⟩) xH i9 iQ).2.1 hc⟩
    have eu : SCA.card = pU.card := by
      have xh : SCA = pU.image (fun r => if h : r.1 < K then ⟨r.1 + 1, by omega⟩ else r) := by
        ext r; simp only [SCA, pU, mem_filter, mem_univ, true_and, mem_image]
        refine ⟨fun dJ => ?_, fun ⟨r0, na, hr⟩ => ?_⟩
        · have yV : r.1 ≠ 0 := fun h0 => vc (fa 0)
            ⟨⟨_, hfa0⟩, (show r = 0 from fex h0) ▸ dJ.1⟩
          let pr : Fin K := ⟨r.1 - 1, by omega⟩
          have tt : pr.succ = r := fex (by dsimp [pr]; omega)
          refine ⟨pr.castSucc, ?_, by simp [pr, show r.1 - 1 < K by omega, ext_iff]; omega⟩
          obtain ⟨tz, xh, -⟩ := yQ pr; rcases n9 pr.castSucc with ⟨ha, hb⟩ | na | ⟨hc', hb⟩
          · exfalso; by_cases xK : pr.1 = 0 <;> simp only [xK, ↓reduceIte] at xh <;>
              exact vc _ ⟨(j6 hp hq yD (Or.inr ⟨yp, hq14⟩) xH tz xh).1
                (by assumption), tt ▸ dJ.1⟩
          · exact na
          · exfalso
            have xK : pr.1 ≠ 0 := fun h0 => vc (fa 0)
              ⟨⟨_, hfa0⟩, (show pr.castSucc = 0 from fex h0) ▸ hc'⟩
            simp only [xK, ↓reduceIte] at xh
            exact vc _ ⟨(j6 hp hq yD (Or.inr ⟨yp, hq14⟩) xH tz xh).1 hb, tt ▸ dJ.1⟩
        · subst hr
          have xE : r0.1 < K := by
            by_contra h; exact rQ
              ((show r0 = last K from fex (by have := r0.2; dsimp; omega)) ▸ na.2)
          have yV : r0.1 ≠ 0 := fun h0 => vc (fb 0)
            ⟨⟨_, hfb0⟩, (show r0 = 0 from fex h0) ▸ na.2⟩
          simp only [xE]; let pr : Fin K := ⟨r0.1, xE⟩
          obtain ⟨-, xh, -, gk, -⟩ := yQ pr; simp only [pr, yV, ↓reduceIte] at xh gk
          exact (gz pr _ _ ((gs _ _).mp (nr pr.castSucc)) xh gk).2 ⟨na.2, na.1⟩
      rw [xh, card_image_of_injOn fun r1 h1 r2 h2 he => by
        have l1 : r1.1 < K := by
          by_contra h
          exact rQ ((show r1 = last K from fex (by have := r1.2; dsimp; omega)) ▸
            (fmp h1).2.2)
        have l2 : r2.1 < K := by
          by_contra h
          exact rQ ((show r2 = last K from fex (by have := r2.2; dsimp; omega)) ▸
            (fmp h2).2.2)
        simp only [dif_pos l1, dif_pos l2, ext_iff] at he; exact fex (by omega)]
    have xM : (pJ.card : ℝ) * gB + 2 * (pU.card : ℝ) * gA = 2 * pi := by
      have d1 : Disjoint pJ pU := disjoint_left.mpr fun r h1 h2 => vc _ ⟨(fmp h1).2.2, (fmp h2).2.2⟩
      have d2 : Disjoint (pJ ∪ pU) SCA := disjoint_left.mpr fun r yg h3 =>
        (mem_union.mp yg).elim (fun h1 => vc _ ⟨(fmp h1).2.1, (fmp h3).2.1⟩)
          (fun h2 => vc _ ⟨(fmp h2).2.1, (fmp h3).2.1⟩)
      rw [show (univ : Finset (Fin (K + 1))) = pJ ∪ pU ∪ SCA by
          ext r; simp only [mem_univ, mem_union, pJ, pU, SCA, mem_filter, true_and, true_iff]
          exact (n9 r).elim (Or.inl ∘ Or.inl) fun h => h.elim (Or.inl ∘ Or.inr) Or.inr,
        sum_union d2, sum_union d1, sum_congr rfl (fun r hr => bu r (fmp hr).2.1 (fmp hr).2.2),
        sum_congr rfl (fun r hr => bt r (Or.inl (fmp hr).2)),
        sum_congr rfl (fun r hr => bt r (Or.inr (fmp hr).2))] at xS
      simp only [sum_const, nsmul_eq_mul] at xS; rw [eu] at xS; linarith only [xS]
    have yk : 1 ≤ pJ.card := card_pos.mpr ⟨0, fmr ⟨miv _, ⟨_, hfa0⟩, ⟨_, hfb0⟩⟩⟩
    have qdk : gB < 5 * pi / 7 := by
      rw [← show arccos (-cp) = 5 * pi / 7 by
        rw [show -cp = cos (5 * pi / 7) by
          dsimp [cp]; rw [yp]; simp only [cast_ofNat]
          rw [show 5 * pi / 7 = pi - 2 * pi / 7 by ring, cos_pi_sub]]
        exact arccos_cos (by linarith only [pps]) (by linarith only [pps])]
      have t9 : 0 < u * w5 p ^ 2 := mul_pos yS (sqp yP)
      have yY : 0 < 1 - u * w5 p ^ 2 := by linarith only [yS, yB]
      exact ala (by linarith only [cos_le_one (2 * pi / (p : ℝ))])
        ((lt_div_iff₀ yY).mpr (by linarith only [t9, mtl vH t9]))
        ((div_le_one yY).mpr (by linarith only [tV, vH]))
    have t9 : 0 < u * w5 p ^ 2 := mul_pos yS (sqp yP)
    have h1u0' : 0 < 1 - u * w5 p ^ 2 := (by linarith only [yS, yB])
    have rq : 0 < 1 - u := by linarith only [t9, yB]
    have hd' := mul_pos (sp0 h1u0') (sp0 rq); have hn' := mul_pos yS yP
    have bW : gA < pi / 2 := arccos_zero ▸ ala (by linarith only) (dvp hn' hd')
        ((div_le_one hd').mpr ((sq_le_sq₀ hn'.le hd'.le).mp (by
          rw [mul_pow (√_), sqs h1u0'.le, sqs rq.le]; linarith only [yB])))
    have kx : 9 * pi / 20 < gA := by
      obtain ⟨-, -, b8, rx, -⟩ := zN; have p3 : u < 1 / 19 := by
        have hq' : 19 < w5 q ^ 2 := hq14 ▸ rx; have := mtl hq' yS; linarith only [this, ng]
      have tD : u * w5 p / (√(1 - u * w5 p ^ 2) * √(1 - u)) < 3 / 20 := by
        have hp' : w5 p ^ 2 < 13 / 3 := yp ▸ b8
        have hd := mul_pos (sp0 h1u0') (sp0 rq); rw [div_lt_iff₀ hd]; refine wY (by linarith) ?_
        rw [mul_pow, mul_pow (3 / 20 : ℝ), mul_pow (√_), sqs h1u0'.le, sqs rq.le]
        have h1 : u ^ 2 * w5 p ^ 2 < (13 / 3) * u ^ 2 := by
          have := mtl hp' (sqp yS); linarith only [this]
        have h2 : (1 - (13 / 3) * u) * (1 - u) ≤ (1 - u * w5 p ^ 2) * (1 - u) :=
          mlr (by linarith only [mtl hp' yS]) rq.le
        have h3 : (13 / 3) * u ^ 2 < (3 / 20) ^ 2 * ((1 - (13 / 3) * u) * (1 - u)) := by
          linarith only [pow_lt_pow_left₀ p3 yS.le two_ne_zero, p3]
        linarith only [h1, h2, h3]
      have qK : (3 : ℝ) / 20 < cos (9 * pi / 20) := by
        rw [show 9 * pi / 20 = pi / 2 - pi / 20 by ring, cos_pi_div_two_sub]
        have q5 : sin (pi / 10) = (√5 - 1) / 4 := by
          rw [show pi / 10 = pi / 2 - 2 * pi / 5 by ring, sin_pi_div_two_sub, zM]
        have eh : sin (pi / 10) ≤ 2 * sin (pi / 20) := by
          rw [show pi / 10 = 2 * (pi / 20) by ring, sin_two_mul]
          have jI : 0 < sin (pi / 20) := spp (by linarith only [pps]) (by linarith only [pps])
          linarith only [jI, mll (cos_le_one (pi / 20)) jI.le]
        have yT : (11 / 5 : ℝ) < √5 := wY (sn0 5) (by rw [sqs p05.le]; linarith only)
        linarith only [q5, eh, yT]
      rw [← arccos_cos (x := 9 * pi / 20) (by linarith only [pps]) (by linarith only [pps])]
      have dT : 0 ≤ u * w5 p / (√(1 - u * w5 p ^ 2) * √(1 - u)) :=
        (dvp (mul_pos yS yP) (mul_pos (sp0 h1u0') (sp0 rq))).le
      exact ala (by linarith only [dT]) (tD.trans qK) (cos_le_one _)
    clear xH nG ng yS yB xu gs vc gz; have d9 : 0 < gB := by linarith only [pps, qG]
    have du : 0 < gA := by linarith only [pps, kx]
    rcases (show pU.card = 0 ∨ pU.card = 1 ∨ 2 ≤ pU.card by omega) with k2 | k2 | k2
    · rw [k2] at xM; simp only [cast_zero, mul_zero, zero_mul, add_zero] at xM
      rcases (show pJ.card ≤ 2 ∨ 3 ≤ pJ.card by omega) with k1 | k1
      · have xJ : (pJ.card : ℝ) ≤ 2 := by exact_mod_cast k1
        linarith only [xM, qdk, mlr xJ d9.le, pps]
      · have xe : (3 : ℝ) ≤ pJ.card := by exact_mod_cast k1
        linarith only [xM, qG, mlr xe d9.le, pps]
    · rw [k2] at xM; simp only [cast_one, mul_one] at xM
      rcases (show pJ.card = 1 ∨ 2 ≤ pJ.card by omega) with k1 | k1
      · rw [k1] at xM; simp only [cast_one, one_mul] at xM; linarith only [xM, qdk, bW, pps]
      · have xe : (2 : ℝ) ≤ pJ.card := by exact_mod_cast k1
        linarith only [xM, qG, kx, mlr xe d9.le, pps]
    · have h1' : (1 : ℝ) ≤ pJ.card := by exact_mod_cast yk
      have h2' : (2 : ℝ) ≤ pU.card := by exact_mod_cast k2
      linarith only [xM, qG, kx, mlr h1' d9.le, mlr h2' du.le, pps]

/-- For every `p >= 7` and `q >= 3` with
`cot(pi / p)^2 <= (2 * cos(2 * pi / p) - 1) * cot(pi / q)^2`, the uniform `(p, q)`-duoprism has
`p * q` vertices, is a convex uniform `4`-polytope, is not a hemipolytope, and admits no
monohedral tiling of `H^4` (compact, paracompact, or noncompact); for every `p >= 7` this holds
for infinitely many `q`, including the `98`-vertex witness `(p, q) = (7, 14)`. -/
theorem duoprism_uniform_nonhemi_and_no_hyperbolic_tiling :
    (∀ p q : ℕ, 7 ≤ p → 3 ≤ q →
      (Real.tan (Real.pi / (p : ℝ)))⁻¹ ^ 2 ≤
        (2 * Real.cos (2 * Real.pi / (p : ℝ)) - 1) * (Real.tan (Real.pi / (q : ℝ)))⁻¹ ^ 2 →
      (duoprism p q).card = p * q ∧
      IsUniformPolytope 4 (duoprism p q) ∧
      ¬ IsHemipolytope (duoprism p q) ∧
      ¬ TilesHyperbolicSpace 4 (duoprism p q)) ∧
    (∀ p : ℕ, 7 ≤ p →
      Set.Infinite {q : ℕ | 3 ≤ q ∧
        IsUniformPolytope 4 (duoprism p q) ∧
        ¬ IsHemipolytope (duoprism p q) ∧
        ¬ TilesHyperbolicSpace 4 (duoprism p q)}) ∧
    ((duoprism 7 14).card = 98 ∧
      IsUniformPolytope 4 (duoprism 7 14) ∧
      ¬ IsHemipolytope (duoprism 7 14) ∧
      ¬ TilesHyperbolicSpace 4 (duoprism 7 14)) := by
  have wv : ∀ p q : ℕ, 7 ≤ p → 3 ≤ q → w5 p ^ 2 ≤ (2 * cos (2 * pi / (p : ℝ)) - 1) * w5 q ^ 2 →
      (DP p q).card = p * q ∧ UP 4 (DP p q) ∧
      ¬ HP (DP p q) ∧ ¬ TH 4 (DP p q) :=
    fun p q hp hq jn => by
      obtain ⟨wp, a6, -, wr, -⟩ := zE (show 3 ≤ p by omega) hq
      exact ⟨wp, uY a6, wr, j7 (m := 0) hp hq jn (Or.inl rfl)⟩
  refine ⟨wv, ?_, ?_⟩
  · intro p hp; refine Set.infinite_of_not_bddAbove fun ⟨M, hM⟩ => ?_
    have hcp : 0 < 2 * cos (2 * pi / (p : ℝ)) - 1 := by
      have bK : 1 / 2 < cos (2 * pi / (p : ℝ)) := by
        rw [← cos_pi_div_three]; have zs : (7 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp
        exact clt (dvn p2p.le (by linarith only [zs])) (by linarith only [pps]) (by
              rw [show pi / 3 = 2 * pi / 6 by ring]
              exact dll p2p p06 (by linarith only [zs]))
      linarith only [bK]
    obtain ⟨N, hN⟩ := exists_nat_gt (max (M : ℝ) (4 * w5 p / √(2 * cos (2 * pi / (p : ℝ)) - 1)))
    have rF : ∀ k : ℕ, sin (pi / ((6 * 2 ^ k : ℕ) : ℝ)) ≤ (2 / 3 : ℝ) ^ k := by
      intro k; induction k with
      | zero => simp [sin_pi_div_six]; norm_num
      | succ k ih =>
        set t := pi / ((6 * 2 ^ (k + 1) : ℕ) : ℝ)
        have ht0 : 0 < t := dvp pps (cast_pos.mpr (Nat.mul_pos (by omega) (Nat.two_pow_pos _)))
        have ht6 : t ≤ pi / 6 := dnl pps.le p06
          (by
            exact_mod_cast (show 6 ≤ 6 * 2 ^ (k + 1) by
            have := Nat.one_le_two_pow (n := k + 1); omega))
        have hc : (3 / 4 : ℝ) ≤ cos t := le_trans (by
              rw [cos_pi_div_six]
              linarith only [show (3 / 2 : ℝ) < √3 from
                wY (sn0 3) (by rw [sqs p03.le]; linarith only)])
          (clc ht0.le (by linarith only [pps, ht6]) ht6)
        have hd : sin (pi / ((6 * 2 ^ k : ℕ) : ℝ)) = 2 * sin t * cos t := by
          rw [← sin_two_mul]; congr 1; dsimp [t]; push_cast; ring
        have hst : 0 < sin t := spp ht0 (by linarith only [pps, ht6]); rw [hd] at ih
        have := mll hc (mul_pos two_pos hst).le
        rw [pow_succ]; linarith only [ih, this]
    have r6 : ∀ k : ℕ, (k : ℝ) / 2 ≤ (3 / 2 : ℝ) ^ k := fun k => by
      induction k with
      | zero => simp only [CharP.cast_eq_zero, zero_div, pow_zero, zero_le_one]
      | succ k ih =>
        have h1 : (1 : ℝ) ≤ (3 / 2 : ℝ) ^ k := one_le_pow₀ (by linarith only)
        rw [pow_succ]; push_cast; linarith only [ih, h1]
    let q : ℕ := 6 * 2 ^ N; have h2N : 1 ≤ 2 ^ N := Nat.one_le_two_pow
    have mr : 3 ≤ q := by dsimp [q]; omega
    have hqM : M < q := by
      have : M < N := by exact_mod_cast lt_of_le_of_lt (le_max_left _ _) hN
      have : N < 2 ^ N := Nat.lt_two_pow_self; dsimp [q]; omega
    obtain ⟨_, _, _, wj, _, oC, _, _, _, _⟩ := w9 mr
    have hcg : 1 / 2 ≤ cos (pi / (q : ℝ)) := by
      rw [← cos_pi_div_three]
      exact clc (dvn pps.le q.cast_nonneg) (by linarith only [pps])
        (dnl pps.le p03 (by exact_mod_cast mr))
    have hdg : (N : ℝ) / 4 ≤ w5 q := by
      rw [oC, le_div_iff₀ wj]
      have h1 := mll (rF N) (pow_nonneg (by linarith only : (0 : ℝ) ≤ 3 / 2) N)
      rw [← mul_pow, show (3 / 2 : ℝ) * (2 / 3) = 1 by ring, one_pow] at h1
      linarith only [h1, hcg, mlr (r6 N) wj.le]
    have h1 : w5 p ≤ √(2 * cos (2 * pi / (p : ℝ)) - 1) * w5 q := by
      have hB := (div_lt_iff₀ (sp0 hcp)).mp (lt_of_le_of_lt (le_max_right _ _) hN)
      linarith only [hB, mll hdg (sn0 (2 * cos (2 * pi / (p : ℝ)) - 1))]
    have jn : w5 p ^ 2 ≤ (2 * cos (2 * pi / (p : ℝ)) - 1) * w5 q ^ 2 := by
      have z := (w9 (p := p)).2.2.2.2.2.2.1.le; have := mul_le_mul h1 h1 z (z.trans h1)
      rwa [← sq, mul_mul_mul_comm, mss hcp.le, ← sq] at this
    obtain ⟨-, hu, wr, wy⟩ := wv p q hp mr jn
    exact not_lt_of_ge (hM ⟨mr, hu, wr, wy⟩) hqM
  · obtain ⟨hc, hu, wr, wy⟩ := wv 7 14 (by omega) (by omega) zN.2.2.2.2
    exact ⟨by norm_num at hc; exact hc, hu, wr, wy⟩

end Mathoverflow420743

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_420743.main) :=
fun h =>
  Mathoverflow420743.duoprism_uniform_nonhemi_and_no_hyperbolic_tiling.2.2.2.2.2
    (h 4 (Nat.le_add_left 2 2) (Mathoverflow420743.duoprism 7 14)
      Mathoverflow420743.duoprism_uniform_nonhemi_and_no_hyperbolic_tiling.2.2.2.1
      Mathoverflow420743.duoprism_uniform_nonhemi_and_no_hyperbolic_tiling.2.2.2.2.1)
