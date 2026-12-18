import OMAReductions.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H3_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1
import Mathlib
set_option maxHeartbeats 30000000 in
section
set_option maxRecDepth 60000 in
section

noncomputable section
open Set MeasureTheory Polynomial
open scoped ENNReal
namespace EHP
end EHP

noncomputable section

open scoped BigOperators

namespace EHP

/-- Integer derivatives at zero, in the order `(sin, cos)`. -/
def trigZeroCoeff : ℕ → ℤ × ℤ
  | 0 => (0, 1)
  | n + 1 => ((trigZeroCoeff n).2, -(trigZeroCoeff n).1)

theorem trigZeroCoeff_spec (n : ℕ) :
    iteratedDeriv n Real.sin 0 = ((trigZeroCoeff n).1 : ℝ) ∧
    iteratedDeriv n Real.cos 0 = ((trigZeroCoeff n).2 : ℝ) := by
  induction n with
  | zero => simp [trigZeroCoeff]
  | succ n ih =>
    simp only [Real.iteratedDeriv_add_one_sin, Real.iteratedDeriv_add_one_cos,
      Pi.neg_apply, trigZeroCoeff, Int.cast_neg]
    exact ⟨ih.2, congrArg Neg.neg ih.1⟩

def sinTaylor (n : ℕ) (x : ℝ) : ℝ :=
  ∑ k ∈ Finset.range (n + 1), ((trigZeroCoeff k).1 : ℝ) * x ^ k / (k.factorial : ℝ)

/-- A Taylor bound with the factorial of the first omitted degree. -/
theorem taylor_at_zero_bound (f : ℝ → ℝ) (n : ℕ) (x : ℝ)
    (hf : ContDiff ℝ ⊤ f) (hb : ∀ y, |iteratedDeriv (n + 1) f y|  ≤  1) :
    |f x - ∑ k ∈ Finset.range (n + 1),
      iteratedDeriv k f 0 * x ^ k / (k.factorial : ℝ)|  ≤ 
        |x| ^ (n + 1) / ((n + 1).factorial : ℝ) := by
  by_cases hx : x = 0
  · subst x
    have hz : (∑ k ∈ Finset.range (n + 1),
        iteratedDeriv k f 0 * (0 : ℝ) ^ k / (k.factorial : ℝ)) = f 0 := by
      rw [Finset.sum_eq_single 0]
      · simp
      · intro k hk hk0
        simp [zero_pow hk0]
      · simp
    rw [hz]
    simp
  have hneq : (0 : ℝ)  ≠  x := Ne.symm hx
  have hT := taylor_mean_remainder_lagrange_iteratedDeriv (n := n) hneq
    ((hf.of_le (by simp)).contDiffOn)
  obtain ⟨y, _, hy⟩ := hT
  have hpoly : taylorWithinEval f n (Set.uIcc 0 x) 0 x =
      ∑ k ∈ Finset.range (n + 1),
        iteratedDeriv k f 0 * x ^ k / (k.factorial : ℝ) := by
    rw [taylor_within_apply]
    apply Finset.sum_congr rfl
    intro k hk
    rw [iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_uIcc hneq)
      ((hf.of_le (by simp)).contDiffAt) (Set.left_mem_uIcc)]
    simp only [sub_zero, smul_eq_mul]
    ring
  rw [hpoly, sub_zero] at hy
  rw [hy, abs_div, abs_mul, abs_pow,
    abs_of_nonneg (Nat.cast_nonneg (n + 1).factorial : (0 : ℝ)  ≤  _)]
  exact div_le_div_of_nonneg_right (mul_le_of_le_one_left (by positivity) (hb y))
    (Nat.cast_nonneg _)

theorem sinTaylor_error (n : ℕ) (x : ℝ) :
    |Real.sin x - sinTaylor n x|  ≤  |x| ^ (n + 1) / ((n + 1).factorial : ℝ) := by
  simpa only [sinTaylor, (trigZeroCoeff_spec _).1] using
    taylor_at_zero_bound Real.sin n x Real.contDiff_sin
      (Real.abs_iteratedDeriv_sin_le_one (n + 1))

end EHP

namespace EHP.Certificates

/-- Closed real interval with integer endpoints. Products are exact at
the four vertices, so no rounding convention is needed. -/
structure IntSpan where
  lo : ℤ
  hi : ℤ
  deriving Inhabited

namespace IntSpan

def Contains (I : IntSpan) (x : ℝ) : Prop := (I.lo:ℝ)  ≤  x ∧ x  ≤  (I.hi:ℝ)
def point (a : ℤ) : IntSpan := ⟨a,a⟩
def add (I J : IntSpan) : IntSpan := ⟨I.lo+J.lo,I.hi+J.hi⟩
def sub (I J : IntSpan) : IntSpan := ⟨I.lo-J.hi,I.hi-J.lo⟩
def neg (I : IntSpan) : IntSpan := ⟨-I.hi,-I.lo⟩
def scale (n : ℕ) (I : IntSpan) : IntSpan := ⟨(n:ℤ)*I.lo,(n:ℤ)*I.hi⟩
def mul (I J : IntSpan) : IntSpan :=
  let a := I.lo*J.lo
  let b := I.lo*J.hi
  let c := I.hi*J.lo
  let d := I.hi*J.hi
  ⟨min (min a b) (min c d),max (max a b) (max c d)⟩
def absLo (I : IntSpan) : ℤ := max 0 (max I.lo (-I.hi))
def absHi (I : IntSpan) : ℤ := max (-I.lo) I.hi
def square (I : IntSpan) : IntSpan := ⟨I.absLo^2,I.absHi^2⟩

theorem add_mem {I J : IntSpan} {x y : ℝ} (hx : I.Contains x) (hy : J.Contains y) :
    (I.add J).Contains (x+y) := by
  simpa only [Contains,add,Int.cast_add] using ⟨add_le_add hx.1 hy.1,add_le_add hx.2 hy.2⟩

theorem sub_mem {I J : IntSpan} {x y : ℝ} (hx : I.Contains x) (hy : J.Contains y) :
    (I.sub J).Contains (x-y) := by
  simpa only [Contains,sub,Int.cast_sub] using ⟨sub_le_sub hx.1 hy.2,sub_le_sub hx.2 hy.1⟩

theorem neg_mem {I : IntSpan} {x : ℝ} (hx : I.Contains x) :
    I.neg.Contains (-x) := by
  simpa only [Contains,neg,Int.cast_neg] using ⟨neg_le_neg hx.2,neg_le_neg hx.1⟩

theorem scale_mem (n : ℕ) {I : IntSpan} {x : ℝ} (hx : I.Contains x) :
    (scale n I).Contains ((n:ℝ)*x) := by
  simpa only [Contains,scale,Int.cast_mul,Int.cast_natCast] using
    ⟨mul_le_mul_of_nonneg_left hx.1 (Nat.cast_nonneg n : (0:ℝ) ≤ n),
     mul_le_mul_of_nonneg_left hx.2 (Nat.cast_nonneg n : (0:ℝ) ≤ n)⟩

private theorem between_mul {u v t L U : ℝ} (k : ℝ) (hu : u ≤ t) (hv : t ≤ v)
    (hl : L ≤ u*k ∧ L ≤ v*k) (hh : u*k ≤ U ∧ v*k ≤ U) : L ≤ t*k ∧ t*k ≤ U := by
  by_cases h : 0 ≤ k
  · exact ⟨hl.1.trans (mul_le_mul_of_nonneg_right hu h),
      (mul_le_mul_of_nonneg_right hv h).trans hh.2⟩
  · exact ⟨hl.2.trans (mul_le_mul_of_nonpos_right hv (le_of_not_ge h)),
      (mul_le_mul_of_nonpos_right hu (le_of_not_ge h)).trans hh.1⟩

theorem mul_mem {I J : IntSpan} {x y : ℝ} (hx : I.Contains x) (hy : J.Contains y) :
    (I.mul J).Contains (x*y) := by
  let L := ((I.mul J).lo:ℝ)
  let U := ((I.mul J).hi:ℝ)
  have hcorn : (L ≤ (I.lo:ℝ)*J.lo ∧ L ≤ (I.lo:ℝ)*J.hi) ∧
      (L ≤ (I.hi:ℝ)*J.lo ∧ L ≤ (I.hi:ℝ)*J.hi) ∧
      ((I.lo:ℝ)*J.lo ≤ U ∧ (I.lo:ℝ)*J.hi ≤ U) ∧
      ((I.hi:ℝ)*J.lo ≤ U ∧ (I.hi:ℝ)*J.hi ≤ U) := by
    dsimp [L,U,mul]
    push_cast
    simp [min_le_iff,le_max_iff]
  have l := between_mul (I.lo:ℝ) hy.1 hy.2 (by simpa only [mul_comm] using hcorn.1)
    (by simpa only [mul_comm] using hcorn.2.2.1)
  have r := between_mul (I.hi:ℝ) hy.1 hy.2 (by simpa only [mul_comm] using hcorn.2.1)
    (by simpa only [mul_comm] using hcorn.2.2.2)
  rw [mul_comm y] at l r
  exact between_mul y hx.1 hx.2 ⟨l.1,r.1⟩ ⟨l.2,r.2⟩

theorem square_mem {I : IntSpan} {x : ℝ} (hx : I.Contains x) :
    I.square.Contains (x^2) := by
  have hl : (I.absLo:ℝ) ≤ |x| := by
    simp only [absLo,Int.cast_max,Int.cast_zero,Int.cast_neg,max_le_iff]
    exact ⟨abs_nonneg _,hx.1.trans (le_abs_self _),(neg_le_neg hx.2).trans (neg_le_abs _)⟩
  have hu : |x| ≤ (I.absHi:ℝ) := by
    simp only [absHi,Int.cast_max,Int.cast_neg]
    exact abs_le.mpr ⟨(neg_le_neg (le_max_left (-(I.lo:ℝ)) (I.hi:ℝ))).trans
      (by simpa using hx.1),hx.2.trans (le_max_right _ _)⟩
  have h₀ : (0:ℝ) ≤ (I.absLo:ℝ) := by exact_mod_cast (le_max_left 0 (max I.lo (-I.hi)))
  constructor
  · simpa only [square,Int.cast_pow,sq_abs] using (pow_le_pow_left₀ h₀ hl 2)
  · simpa only [square,Int.cast_pow,sq_abs] using (pow_le_pow_left₀ (abs_nonneg x) hu 2)

end IntSpan

/-- Both coordinates have the same implicit scale, supplied by the caller. -/
structure IntRectangle where
  re : IntSpan
  im : IntSpan
  deriving Inhabited

namespace IntRectangle

def Contains (I : IntRectangle) (z : ℂ) : Prop := I.re.Contains z.re ∧ I.im.Contains z.im
def add (I J : IntRectangle) : IntRectangle := ⟨I.re.add J.re,I.im.add J.im⟩
def sub (I J : IntRectangle) : IntRectangle := ⟨I.re.sub J.re,I.im.sub J.im⟩
def neg (I : IntRectangle) : IntRectangle := ⟨I.re.neg,I.im.neg⟩
def scale (n : ℕ) (I : IntRectangle) : IntRectangle := ⟨.scale n I.re,.scale n I.im⟩
def mul (I J : IntRectangle) : IntRectangle :=
  ⟨(I.re.mul J.re).sub (I.im.mul J.im),(I.re.mul J.im).add (I.im.mul J.re)⟩
def square (I : IntRectangle) : IntRectangle :=
  ⟨I.re.square.sub I.im.square,.scale 2 (I.re.mul I.im)⟩
theorem add_mem {I J : IntRectangle} {z w : ℂ} (hz : I.Contains z) (hw : J.Contains w) :
    (I.add J).Contains (z+w) := ⟨IntSpan.add_mem hz.1 hw.1,IntSpan.add_mem hz.2 hw.2⟩

theorem sub_mem {I J : IntRectangle} {z w : ℂ} (hz : I.Contains z) (hw : J.Contains w) :
    (I.sub J).Contains (z-w) := ⟨IntSpan.sub_mem hz.1 hw.1,IntSpan.sub_mem hz.2 hw.2⟩

theorem neg_mem {I : IntRectangle} {z : ℂ} (hz : I.Contains z) :
    I.neg.Contains (-z) := ⟨IntSpan.neg_mem hz.1,IntSpan.neg_mem hz.2⟩

theorem scale_mem (n : ℕ) {I : IntRectangle} {z : ℂ} (hz : I.Contains z) :
    (scale n I).Contains ((n:ℂ)*z) := by
  simpa only [Contains,scale,Complex.mul_re,Complex.mul_im,Complex.natCast_re,
    Complex.natCast_im,zero_mul,sub_zero,zero_add,add_zero] using
    And.intro (IntSpan.scale_mem n hz.1) (IntSpan.scale_mem n hz.2)

theorem mul_mem {I J : IntRectangle} {z w : ℂ} (hz : I.Contains z) (hw : J.Contains w) :
    (I.mul J).Contains (z*w) := by
  simp only [Contains,mul,Complex.mul_re,Complex.mul_im]
  exact ⟨IntSpan.sub_mem (IntSpan.mul_mem hz.1 hw.1) (IntSpan.mul_mem hz.2 hw.2),
    IntSpan.add_mem (IntSpan.mul_mem hz.1 hw.2) (IntSpan.mul_mem hz.2 hw.1)⟩

theorem square_mem {I : IntRectangle} {z : ℂ} (hz : I.Contains z) :
    I.square.Contains (z^2) := by
  have hr := IntSpan.sub_mem (IntSpan.square_mem hz.1) (IntSpan.square_mem hz.2)
  have hi := IntSpan.scale_mem 2 (IntSpan.mul_mem hz.1 hz.2)
  simp only [Contains,square,pow_two,Complex.mul_re,Complex.mul_im]
  constructor
  · simpa only [sq] using hr
  · rw [show z.re*z.im+z.im*z.re=2*(z.re*z.im) by ring]
    exact hi

end IntRectangle
end EHP.Certificates

namespace EHP.Certificates.QuinticSineGrid

noncomputable def angle (k : ℕ) : ℝ := k*Real.pi/512

/-- Numerator of the degree-eleven Taylor polynomial of sine at 355k/57856,
with common denominator 11! · 57856¹¹. -/
def numerator (k : ℕ) : ℤ :=
  let x : ℤ := 355*k
  let d : ℤ := 57856
  x*(39916800*d^10 - 6652800*x^2*d^8 + 332640*x^4*d^6 -
      7920*x^6*d^4 + 110*x^8*d^2 - x^10)

def denominator : ℤ := 39916800*57856^11

def quarterCheck (a : ℕ → ℤ) (k : ℕ) : Bool :=
  decide (|denominator * a k - 65536*numerator k|  ≤  denominator)

private theorem taylor_numerator (k : ℕ) :
    (denominator:ℝ) * EHP.sinTaylor 12 (355*(k:ℝ)/57856) = (numerator k:ℝ) := by
  simp only [numerator,denominator,Int.cast_mul,Int.cast_add,Int.cast_sub,Int.cast_natCast,Int.cast_pow]
  norm_num [EHP.sinTaylor, Finset.sum_range_succ,EHP.trigZeroCoeff,Nat.factorial]
  ring

private theorem quarter_correct (a : ℕ → ℤ) (k : ℕ) (hk : k ≤ 256) (hc : quarterCheck a k=true) :
    |65536 * Real.sin (angle k) - (a k:ℝ)|  ≤  2 := by
  let x := 355*(k:ℝ)/57856
  have hk₀ : (0:ℝ)  ≤  k := Nat.cast_nonneg k
  have hk₁ : (k:ℝ)  ≤  256 := by exact_mod_cast hk
  have hdist : |angle k - x|  ≤  1/1000000 := by
    have hπ : |Real.pi-355/113|  ≤  1/1000000 := by
      rw [abs_le]; constructor <;> linarith only [Real.pi_gt_d6,Real.pi_lt_d6]
    have hform : angle k - x = ((k:ℝ)/512) * (Real.pi-355/113) := by dsimp [angle,x]; ring
    rw [hform,abs_mul,abs_of_nonneg (by positivity : 0 ≤ (k:ℝ)/512)]
    calc
      _  ≤  (k:ℝ)/512*(1/1000000) := mul_le_mul_of_nonneg_left hπ (by positivity)
      _  ≤  _ := by linarith only [hk₁]
  have hnear := (Real.abs_sin_sub_sin_le (angle k) x).trans hdist
  have hx : |x|  ≤  2 := by
    rw [abs_of_nonneg (by dsimp [x]; positivity)]
    dsimp [x]; linarith only [hk₁]
  have hT := EHP.sinTaylor_error 12 x
  have htail : |Real.sin x-EHP.sinTaylor 12 x|  ≤  (1/100000:ℝ) := by
    refine hT.trans ?_
    have hb := pow_le_pow_left₀ (abs_nonneg x) hx 13
    norm_num [Nat.factorial] at hb ⊢
    linarith only [hb]
  have hnum : |denominator*a k - 65536*numerator k|  ≤  denominator := of_decide_eq_true hc
  have hr : |(denominator:ℝ)*(a k:ℝ)-65536*(numerator k:ℝ)|  ≤  (denominator:ℝ) := by
    exact_mod_cast hnum
  rw [←taylor_numerator k] at hr
  change |(denominator:ℝ)*(a k:ℝ)-65536*((denominator:ℝ)*EHP.sinTaylor 12 x)|  ≤  _ at hr
  have hpos : 0 < (denominator:ℝ) := by norm_num [denominator]
  have hfactor : (denominator:ℝ)*(a k:ℝ)-65536*((denominator:ℝ)*EHP.sinTaylor 12 x) =
      (denominator:ℝ)*((a k:ℝ)-65536*EHP.sinTaylor 12 x) := by ring
  rw [hfactor,abs_mul,abs_of_pos hpos] at hr
  have herr : |(a k:ℝ)-65536*EHP.sinTaylor 12 x|  ≤  1 :=
    le_of_mul_le_mul_left (by simpa only [mul_one] using hr :
      (denominator:ℝ) * |(a k:ℝ)-65536*EHP.sinTaylor 12 x|  ≤  (denominator:ℝ)*1) hpos
  rcases abs_le.mp hnear with ⟨ha,hb⟩
  rcases abs_le.mp htail with ⟨hc,hd⟩
  rcases abs_le.mp herr with ⟨he,hf⟩
  rw [abs_le]
  constructor <;> linarith only [ha,hb,hc,hd,he,hf]

def sample (a : ℕ → ℤ) (k : ℕ) : ℤ :=
  let r := k % 1024
  if r ≤ 256 then a r else if r ≤ 512 then a (512-r)
  else if r ≤ 768 then -a (r-512) else -a (1024-r)

private theorem sin_mod_angle (k : ℕ) :
    Real.sin (angle k)=Real.sin (angle (k%1024)) := by
  have hk : (k : ℝ)=(k%1024 : ℕ)+1024*(k/1024 : ℕ) := by
    exact_mod_cast (Nat.mod_add_div k 1024).symm
  have he : angle k=angle (k%1024)+((k/1024:ℕ):ℝ)*(2*Real.pi) := by
    unfold angle
    conv_lhs => rw [hk]
    ring
  rw [he,Real.sin_add_nat_mul_two_pi]

theorem sample_correct (a : ℕ → ℤ) (hv : (List.range 257).all (quarterCheck a)=true) (k : ℕ) :
    |65536*Real.sin (angle k)-(sample a k:ℝ)|  ≤  2 := by
  have hQ (j : ℕ) (hj : j ≤ 256) := quarter_correct a j hj
    (List.all_eq_true.mp hv j (List.mem_range.mpr (by omega)))
  let r := k%1024
  have hr : r<1024 := Nat.mod_lt k (by decide)
  rw [sin_mod_angle]
  change |65536*Real.sin (angle r)-((if r ≤ 256 then a r else if r ≤ 512 then a (512-r)
    else if r ≤ 768 then -a (r-512) else -a (1024-r):ℤ):ℝ)| ≤ 2
  split_ifs with h₁ h₂ h₃
  · exact hQ r h₁
  · have H := hQ (512-r) (by omega)
    have he : angle (512-r)=Real.pi-angle r := by
      unfold angle; rw [Nat.cast_sub h₂]; norm_num; ring
    simpa only [he,Real.sin_pi_sub] using H
  · have hn : 512 ≤ r := by omega
    have H := hQ (r-512) (by omega)
    have he : angle r=angle (r-512)+Real.pi := by
      unfold angle; rw [Nat.cast_sub hn]; norm_num; ring
    rw [he,Real.sin_add_pi,Int.cast_neg,show
      65536*(-Real.sin (angle (r-512)))- -(a (r-512):ℝ) =
      -(65536*Real.sin (angle (r-512))-(a (r-512):ℝ)) by ring,abs_neg]
    exact H
  · have hn : r ≤ 1024 := hr.le
    have H := hQ (1024-r) (by omega)
    have he : angle r=2*Real.pi-angle (1024-r) := by
      unfold angle; rw [Nat.cast_sub hn]; norm_num; ring
    rw [he,Real.sin_two_pi_sub,Int.cast_neg,show
      65536*(-Real.sin (angle (1024-r)))- -(a (1024-r):ℝ) =
      -(65536*Real.sin (angle (1024-r))-(a (1024-r):ℝ)) by ring,abs_neg]
    exact H

def span (a : ℕ → ℤ) (k : ℕ) : IntSpan := ⟨sample a k - 2,sample a k + 2⟩

end EHP.Certificates.QuinticSineGrid

namespace EHP.Certificates.QuinticPaired

structure Band where
  lo : ℕ
  hi : ℕ
  deriving Inhabited

structure Column where
  slopeEnd : ℕ
  bands : List Band
  deriving Inhabited

structure Cubic where
  a : ℤ
  b : ℤ
  c : ℤ
  d : ℤ

def Cubic.eval (p : Cubic) (t : ℤ) : ℤ := p.a+t*(p.b+t*(p.c+t*p.d))
def Cubic.deriv (p : Cubic) (t : ℤ) : ℤ := p.b+t*(2*p.c+3*p.d*t)

/-- The four Bernstein coefficients multiplied by three. The polynomial's
argument is the square of the height in grid units. -/
def Cubic.positive (p : Cubic) (w : Band) : Bool :=
  let l : ℤ := (w.lo:ℤ)^2
  let r : ℤ := (w.hi:ℤ)^2
  let v := 3*p.eval l
  let u := 3*p.eval r
  decide (0<v ∧ 0<v+(r-l)*p.deriv l ∧ 0<u-(r-l)*p.deriv r ∧ 0<u)

structure Vertex where
  poly : Cubic
  slopeLo : ℤ

def scale : ℤ := 27*65536^4*60000

def vertex (samples : ℕ→ℤ) (i k : ℕ) : Vertex :=
  let y := QuinticSineGrid.span samples (5*k+2*i)
  let j := QuinticSineGrid.span samples (3*k+2*i)
  let z := QuinticSineGrid.span samples (2*k)
  let c := QuinticSineGrid.span samples (2*k+256)
  let j₂ := j.square
  let a₀ := 4*60000*(y.mul (j.mul j₂)).lo-12*27*65536^4
  let a₁ := 9*65536^2*60000*(3*z.square.lo-4*j₂.hi)-30*27*65536^4
  let a₂ := 4*27*65536^3*60000*c.lo-5*27*65536^4
  ⟨⟨a₀*512^6,a₁*512^4,a₂*512^2,-4*scale⟩,(y.mul j).lo⟩

def vertices (samples : ℕ→ℤ) (i k : ℕ) : List Vertex :=
  [vertex samples i k,vertex samples (i+1) k,vertex samples i (k+1),vertex samples (i+1) (k+1)]

def Vertex.slopeCheck (v : Vertex) (m : ℕ) : Bool :=
  decide (7500*65536^2*(m:ℤ)^2 < 512^2*(2500*v.slopeLo-65536^2))

def bandsCheck (vs : List Vertex) (prev : ℕ) : List Band → Bool
  | [] => true
  | w :: ws =>
    decide (prev ≤ w.lo ∧ w.lo<w.hi) && vs.all (fun v=>v.poly.positive w) && bandsCheck vs w.hi ws

def columnCheck (samples : ℕ→ℤ) (i k : ℕ) (c : Column) : Bool :=
  let vs := vertices samples i k
  (c.slopeEnd==0 || vs.all (fun v=>v.slopeCheck c.slopeEnd)) && bandsCheck vs 0 c.bands

def blockCheck (samples : ℕ→ℤ) (i k : ℕ) : List Column → Bool
  | [] => true
  | c :: cs => columnCheck samples i k c && blockCheck samples i (k+1) cs

def bandUnits (ws : List Band) := (ws.map (fun w=>w.hi-w.lo)).sum
def columnUnits (c : Column) := c.slopeEnd + bandUnits c.bands
def blockUnits (cs : List Column) := (cs.map columnUnits).sum

/-- Each leaf checks adjacent angular columns; joins concatenate contiguous
segments and add their independently certified amounts of area. -/
inductive Segment (samples : ℕ→ℤ) (i : ℕ) : ℕ→ℕ→ℕ→Prop where
  | checked (k n u : ℕ) (cs : List Column) (ok : blockCheck samples i k cs=true)
      (endpoint : k+cs.length=n) (width : blockUnits cs=u) : Segment samples i k n u
  | join {k m n u v : ℕ} : Segment samples i k m u → Segment samples i m n v →
      Segment samples i k n (u+v)

end EHP.Certificates.QuinticPaired

open Set
namespace EHP.Certificates

/-- Integer coefficients of the height polynomial. Its fifth coefficient
vanishes identically. -/
structure HeightSextic where
  a : ℤ
  b : ℤ
  c : ℤ
  d : ℤ
  e : ℤ
  g : ℤ

namespace HeightSextic

def value {R : Type*} [Ring R] (p : HeightSextic) (t : R) : R :=
  p.a + t*(p.b + t*(p.c + t*(p.d + t*(p.e + t^2*p.g))))

def first {R : Type*} [Ring R] (p : HeightSextic) (t : R) : R :=
  p.b + t*(2*p.c + t*(3*p.d + t*(4*p.e + 6*t^2*p.g)))

def second {R : Type*} [Ring R] (p : HeightSextic) (t : R) : R :=
  2*p.c + t*(6*p.d + t*(12*p.e + 30*t^2*p.g))

def third {R : Type*} [Ring R] (p : HeightSextic) (t : R) : R :=
  6*p.d + t*(24*p.e + 120*t^2*p.g)

/-- The seven Bernstein coefficients on [l,u], multiplied by 120. The
last three are evaluated at the right endpoint. -/
structure Controls (R : Type*) where
  b₀ : R
  b₁ : R
  b₂ : R
  b₃ : R
  b₄ : R
  b₅ : R
  b₆ : R

def controls {R : Type*} [Ring R] (p : HeightSextic) (l u : R) : Controls R :=
  let w := u-l
  let L := 120*p.value l
  let U := 120*p.value u
  let dL := w*p.first l
  let dU := w*p.first u
  let sL := w^2*p.second l
  let sU := w^2*p.second u
  ⟨L, L+20*dL, L+40*dL+4*sL, L+60*dL+12*sL+w^3*p.third l,
    U-40*dU+4*sU, U-20*dU, U⟩

def Controls.Positive {R : Type*} [Zero R] [LT R] (B : Controls R) : Prop :=
  0<B.b₀ ∧ 0<B.b₁ ∧ 0<B.b₂ ∧ 0<B.b₃ ∧ 0<B.b₄ ∧ 0<B.b₅ ∧ 0<B.b₆

instance {R : Type*} [Zero R] [LT R] [DecidableLT R] (B : Controls R) : Decidable B.Positive :=
  inferInstanceAs (Decidable (_ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _))

def positive (p : HeightSextic) (w : QuinticPaired.Band) : Bool :=
  decide ((p.controls (w.lo:ℤ) w.hi).Positive)

private theorem expansion (p : HeightSextic) (l u x : ℝ) :
    let B := p.controls l u
    120*(u-l)^6*p.value x =
      B.b₀*(u-x)^6 + 6*B.b₁*(u-x)^5*(x-l) + 15*B.b₂*(u-x)^4*(x-l)^2 +
      20*B.b₃*(u-x)^3*(x-l)^3 + 15*B.b₄*(u-x)^2*(x-l)^4 +
      6*B.b₅*(u-x)*(x-l)^5 + B.b₆*(x-l)^6 := by
  dsimp only [controls,value,first,second,third]
  push_cast
  ring

theorem positive_sound {p : HeightSextic} {w : QuinticPaired.Band}
    (hw : w.lo<w.hi) (hc : p.positive w=true) {x : ℝ}
    (hx : x ∈ Icc (w.lo:ℝ) w.hi) : 0 < p.value x := by
  have hz : (p.controls (w.lo:ℤ) w.hi).Positive := of_decide_eq_true hc
  have hr : (p.controls (w.lo:ℝ) w.hi).Positive := by
    dsimp only [Controls.Positive,controls,value,first,second,third] at hz ⊢
    exact_mod_cast hz
  obtain ⟨h₀,h₁,h₂,h₃,h₄,h₅,h₆⟩ := hr
  have hL := sub_nonneg.mpr hx.1
  have hU := sub_nonneg.mpr hx.2
  have hwidth : (w.lo:ℝ)<w.hi := by exact_mod_cast hw
  have H := expansion p (w.lo:ℝ) w.hi x
  dsimp only at H
  have pos : 0 < 120*((w.hi:ℝ)-w.lo)^6*p.value x := by
    rw [H]
    rcases lt_or_ge x (w.hi:ℝ) with h|h
    · have hU' := sub_pos.mpr h
      positivity
    · have hL' := sub_pos.mpr (hwidth.trans_le h)
      positivity
  exact pos_of_mul_pos_right pos (by positivity)

end HeightSextic
end EHP.Certificates

namespace EHP.Certificates.QuinticPaired

def packedQuarter : ℕ → ℕ
  | 0 => 0xbc3857d828cc12d508a203ec81c420c8f057f025b00fb40648025b00c9003240000
  | 1 => 0x18330bb6c5aa02bc4151b8a2a84e3a25901201089cc41ca1f560ee3870dc354e1917
  | 2 => 0x246711d348b9444472161904f87f723e331e568ec98733e38171b470d41466f631f1
  | 3 => 0x304197c38bb305c222d55164c4af70563e2a6194d1ca394504d27679354097a04a50
  | 4 => 0x3ba51d794e900731938d89c124ddbe6d7436041aa6cd25a67bd332699370c6d461f7
  | 5 => 0x467522e69149088f543d0a192d09e8839c41212039cff167e2e3e681edc0f41e78ad
  | 6 => 0x5097a7fd93d789d7f4e2126c093384987f4b9e257d929609368490f2434d1f0e8e39
  | 7 => 0x59f3acb216350b08557b0ab8ed5a28abeb55602a65150cca7365302a9349473aa267
  | 8 => 0x6271b0f8985bcc1d860682ff1d7d78bdae5e502ee3d74f8b9685c292dce96c40b504
  | 9 => 0x69fd34c61a466d14d683233de99d1acd9f665732eed958ec9d1646c31f798dc4c5e4
  | 10 => 0x708338119bf06debe6efb374b5b8c2db946d62367c9b23cd8486bb835a55ab72d4db
  | 11 => 0x75f43ad2dd556ea0974b2ba2fdd02ce76b735f3983dcabce4aa71fa38cf1c504e1c5
  | 12 => 0x7a423d02de722f314794a3c84de31ef10978403bfd5ded0eed877233b6c9da38ec83
  | 13 => 0x7d62be9cdf43cf9c77cb73e449f168f8537bf8bde2dee48f6ba7b26bd779eadaf4fa
  | 14 => 0x7f4dbf9c1fc86fe137ef03f6adfae8fd3a7e7f3f2fdf8fcfc3b7dfabeeb1f6c2fb14
  | 15 => 0x7fff3ffedffe8ffec7ff0bff4dff86ffb17fce3fe11fed4ff4e7f97bfc39fdd4fec4
  | 16 => 0xffff
  | _ => 0

def quarter (k : ℕ) : ℤ :=
  (((packedQuarter (k/16)) >>> (17*(k%16))) % 131072 : ℕ)

theorem quarter_valid : (List.range 257).all (QuinticSineGrid.quarterCheck quarter) = true := by
  decide +kernel

end EHP.Certificates.QuinticPaired

namespace EHP.Certificates.QuinticQuarter

open QuinticPaired (Band bandUnits quarter)

/-- Integer enclosure for 65536 times the sine between consecutive grid
points in the first quadrant. -/
def cell (i : ℕ) : IntSpan :=
  ⟨max 0 (quarter (4*i)-2), min 65536 (quarter (4*(i+1))+2)⟩

/-- Each of the two alternatives for the maximum in the four-height test
is checked after multiplying the expression by 432 · 65536^6. -/
def score (r y x : IntSpan) (pos first : Bool) (w : Band) : ℤ :=
  let S : ℤ := 65536
  let l : ℤ := 128*(w.lo:ℤ)
  let u : ℤ := 128*(w.hi:ℤ)
  let a := u*r.hi*y.hi*S^3
  let b := u^4*S^2
  let odd := if pos then 1728*S*r.lo*x.lo*l^3 else -(1728*S*r.hi*x.hi*u^3)
  432*S^2*(r.lo*y.lo)^2 - y.hi*S^5 -
    108*(if first then 2*a+2*b else a+4*b) - 36*S^4*u^2 - 1728*u^6 + odd

def bandsCheck (r y x : IntSpan) (pos : Bool) (prev : ℕ) : List Band → Bool
  | [] => true
  | w :: ws => decide (prev  ≤  w.lo ∧ w.lo < w.hi ∧
      0 < score r y x pos true w ∧ 0 < score r y x pos false w) &&
      bandsCheck r y x pos w.hi ws

structure Column where
  sinPos : List Band
  sinNeg : List Band
  cosPos : List Band
  cosNeg : List Band

def columnUnits (c : Column) : ℕ :=
  (bandUnits c.sinPos + bandUnits c.sinNeg) + (bandUnits c.cosPos + bandUnits c.cosNeg)

def columnCheck (i j quota : ℕ) (c : Column) : Bool :=
  let r := cell i
  let y := cell j
  let x := cell (63-j)
  bandsCheck r y x true 0 c.sinPos && bandsCheck r y x false 0 c.sinNeg &&
    bandsCheck r x y true 0 c.cosPos && bandsCheck r x y false 0 c.cosNeg &&
    decide (quota  ≤  columnUnits c)

def rowCheck (i quota j : ℕ) : List Column → Bool
  | [] => true
  | c :: cs => columnCheck i j quota c && rowCheck i quota (j+1) cs

/-- The same lower bound in height ticks applies to all 32 angle cells. -/
inductive Row (i quota : ℕ) : Prop where
  | checked (cs : List Column) (size : cs.length = 32) (ok : rowCheck i quota 0 cs = true)

end EHP.Certificates.QuinticQuarter

namespace EHP.Certificates.QuinticHalf
open QuinticPaired (Band bandUnits quarter)

/-- Endpoints of a subbox in the angular coordinate and two Cartesian
coefficient coordinates. The latter are in units of 1/32, centered at 16. -/
structure Box where
  yl : ℕ
  yu : ℕ
  sl : ℕ
  su : ℕ
  kl : ℕ
  ku : ℕ
  deriving Inhabited

def root : Box := ⟨0,32,0,32,0,32⟩
def grid (i : ℕ) : ℤ := 2048*(i:ℤ)-32768
def coordSpan (l u : ℕ) : IntSpan := ⟨grid l,grid u⟩
def arcSpan (l u : ℕ) : IntSpan :=
  ⟨max 0 (quarter (4*l)-2), min 65536 (quarter (4*u)+2)⟩

/-- Lower coefficients of the sextic in ticks t = 512h. The common
positive multiplier for the value of the discriminant is 27·65536⁷·512⁶. -/
def poly (y x s k r : IntSpan) : HeightSextic :=
  let S : ℤ := 65536
  let j := (y.mul k).sub (x.mul s)
  let j₂ := j.square
  let A := 27*S^3*(r.mul y).square.lo + 4*(y.mul (j.mul j₂)).lo
  let B := 54*S^4*((r.mul y).mul s).lo
  let C := 27*S^5*s.square.lo-36*S^3*j₂.hi
  let D := 108*S^5*(r.mul x).lo
  let E := 108*S^6*k.lo
  ⟨A*512^6,B*512^5,C*512^4,D*512^3,E*512^2,-108*S^7⟩

def bandCheck (p : HeightSextic) (prev : ℕ) : List Band → Bool
  | [] => true
  | w :: ws => decide (prev  ≤  w.lo ∧ w.lo < w.hi) && p.positive w && bandCheck p w.hi ws

structure Witness where
  firstPos : List Band
  firstNeg : List Band
  secondPos : List Band
  secondNeg : List Band

def Witness.units (v : Witness) : ℕ :=
  (bandUnits v.firstPos + bandUnits v.firstNeg) + (bandUnits v.secondPos + bandUnits v.secondNeg)

def leafCheck (i quota : ℕ) (b : Box) (v : Witness) : Bool :=
  let r := QuinticQuarter.cell i
  let y := arcSpan b.yl b.yu
  let x := arcSpan (64-b.yu) (64-b.yl)
  let s := coordSpan b.sl b.su
  let k := coordSpan b.kl b.ku
  decide (b.yl  ≤  b.yu ∧ b.yu  ≤  32 ∧ quota  ≤  v.units) &&
    bandCheck (poly y x s k r) 0 v.firstPos &&
    bandCheck (poly y x s k r.neg) 0 v.firstNeg &&
    bandCheck (poly x y s k.neg r) 0 v.secondPos &&
    bandCheck (poly x y s k.neg r.neg) 0 v.secondNeg

inductive Tree where
  | leaf (v : Witness)
  | angle (cut : ℕ) (left right : Tree)
  | realPart (cut : ℕ) (left right : Tree)
  | imagPart (cut : ℕ) (left right : Tree)

def Tree.check (i quota : ℕ) (b : Box) : Tree → Bool
  | .leaf v => leafCheck i quota b v
  | .angle m p q => p.check i quota {b with yu:=m} && q.check i quota {b with yl:=m}
  | .realPart m p q => p.check i quota {b with ku:=m} && q.check i quota {b with kl:=m}
  | .imagPart m p q => p.check i quota {b with su:=m} && q.check i quota {b with sl:=m}

def Covered (i quota : ℕ) (b : Box) : Prop := ∃ tree : Tree, tree.check i quota b = true

end EHP.Certificates.QuinticHalf

noncomputable section
open MeasureTheory Set
open scoped ENNReal

namespace EHP

end EHP

noncomputable section
open MeasureTheory Set
open scoped ENNReal

namespace EHP

/-- The part of the cubic slice test that survives at zero constant term.
It is a cubic polynomial in the square of the height. -/
def cubicEvenSlice (n α f θ h : ℝ) : ℝ :=
  4/27*Real.sin (n*θ+α)*(f*Real.sin ((n-2)*θ+α))^3 +
  h^2*((f*Real.sin (2*θ))^2-4/3*(f*Real.sin ((n-2)*θ+α))^2) +
  4*h^4*f*Real.cos (2*θ)-4*h^6

end EHP

noncomputable section
open Set MeasureTheory
open scoped ENNReal

namespace EHP

/-- The term which changes sign when the height is reflected, after factoring
out the constant coefficient of the real cubic slice. -/
def cubicOddFactor (n α f θ h : ℝ) : ℝ :=
  2*h*f*Real.sin (2*θ)*Real.sin (n*θ+α) + 4*h^3*Real.cos (n*θ+α)

end EHP

noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace EHP

/-- The width of a quintic slice as a function of the magnitude of its
constant coefficient. The two terms count opposite heights. -/
def quinticMagnitudeWidth (α f θ r : ℝ) : ℝ≥0∞ :=
  ∫⁻ h in Ioi (0 : ℝ),
    let E := cubicEvenSlice 5 α f θ h
    let y := Real.sin (5*θ+α)
    let b := |cubicOddFactor 5 α f θ h|
    (if 0 < E + r^2*y^2 + r*b then (1:ℝ≥0∞) else 0) +
    (if 0 < E + r^2*y^2 - r*b then (1:ℝ≥0∞) else 0)

/-- Directions separated by a right angle have the same absolute constant
coefficient. A single radial variable therefore controls both widths. -/
def quinticPairedWidth (α f θ r : ℝ) : ℝ≥0∞ :=
  quinticMagnitudeWidth α f θ r + quinticMagnitudeWidth α f (θ+Real.pi/2) r

end EHP

noncomputable section
open Set
namespace EHP.Certificates.QuinticQuarter

open QuinticPaired (quarter quarter_valid)

def edge (i : ℕ) : ℝ := (i:ℝ)*(Real.pi/128)

theorem edge_mono : Monotone edge := by
  intro i j hij
  have h : (i:ℝ)  ≤  j := by exact_mod_cast hij
  exact mul_le_mul_of_nonneg_right h (by positivity)

theorem edge_zero : edge 0 = 0 := by simp [edge]
theorem edge_last : edge 64 = Real.pi/2 := by unfold edge; norm_num; ring

theorem edge_quadrant (i : ℕ) (hi : i  ≤  64) : edge i ∈ Icc (0:ℝ) (Real.pi/2) := by
  exact ⟨edge_zero ▸ edge_mono (Nat.zero_le i), edge_last ▸ edge_mono hi⟩

theorem endpoint_approx (i : ℕ) (hi : i  ≤  64) :
    |65536*Real.sin (edge i) - (quarter (4*i):ℝ)|  ≤  2 := by
  have H := QuinticSineGrid.sample_correct quarter quarter_valid (4*i)
  have hk : 4*i ≤ 256 := by omega
  have hmod : 4*i%1024=4*i := Nat.mod_eq_of_lt (by omega)
  have he : QuinticSineGrid.angle (4*i)=edge i := by
    simp only [QuinticSineGrid.angle,edge,Nat.cast_mul,Nat.cast_ofNat]
    ring
  simpa only [he,QuinticSineGrid.sample,hmod,if_pos hk] using H

theorem cell_contains (i : ℕ) (hi : i < 64) (r : ℝ) (hr : r ∈ Icc (0:ℝ) 1)
    (hb : r ∈ Icc (Real.sin (edge i)) (Real.sin (edge (i+1)))) :
    (cell i).Contains (65536*r) := by
  have hl := (abs_le.mp (endpoint_approx i hi.le)).1
  have hu := (abs_le.mp (endpoint_approx (i+1) hi)).2
  simp only [cell,IntSpan.Contains,Int.cast_max,Int.cast_min,Int.cast_zero,Int.cast_sub,
    Int.cast_add,Int.cast_ofNat,max_le_iff,le_min_iff]
  exact ⟨⟨by linarith only [hr.1], by linarith only [hl,hb.1]⟩,
    ⟨by linarith only [hr.2], by linarith only [hu,hb.2]⟩⟩

/-- A direction has a representative in the first eighth of a turn, up to
interchanging the absolute sine and cosine. The endpoint cases are included. -/
theorem phase_octant (ψ : ℝ) :
    ∃ t ∈ Icc (0:ℝ) (Real.pi/4),
      (Real.sin t = |Real.sin ψ| ∧ Real.cos t = |Real.cos ψ|) ∨
      (Real.sin t = |Real.cos ψ| ∧ Real.cos t = |Real.sin ψ|) := by
  let t := Real.arcsin |Real.sin ψ|
  have ht0 : 0 ≤ t := Real.arcsin_nonneg.mpr (abs_nonneg _)
  have ht1 : t ≤ Real.pi/2 := Real.arcsin_le_pi_div_two _
  have hs : Real.sin t = |Real.sin ψ| := Real.sin_arcsin (by linarith only [abs_nonneg (Real.sin ψ)])
    (Real.abs_sin_le_one ψ)
  have hc : Real.cos t = |Real.cos ψ| := by
    apply (sq_eq_sq₀ (Real.cos_arcsin_nonneg _) (abs_nonneg _)).mp
    have he := Real.sin_sq_add_cos_sq t
    rw [hs,sq_abs] at he
    rw [sq_abs]
    linarith only [he,Real.sin_sq_add_cos_sq ψ]
  by_cases hsmall : t  ≤  Real.pi/4
  · exact ⟨t,⟨ht0,hsmall⟩,Or.inl ⟨hs,hc⟩⟩
  · exact ⟨Real.pi/2-t,⟨by linarith only [ht1],by linarith only [hsmall]⟩,
      Or.inr ⟨(Real.sin_pi_div_two_sub t).trans hc,(Real.cos_pi_div_two_sub t).trans hs⟩⟩

end EHP.Certificates.QuinticQuarter

noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Interval Classical
namespace EHP.Certificates.QuinticQuarter

def sineBin (i : ℕ) : Set ℝ := Ioc (Real.sin (edge i)) (Real.sin (edge (i+1)))

end EHP.Certificates.QuinticQuarter

noncomputable section
open Set MeasureTheory
open scoped ENNReal Classical
namespace EHP
open Certificates.QuinticQuarter (edge sineBin)

end EHP

noncomputable section

open MeasureTheory Set
open scoped ENNReal

namespace EHP

/-- In these coordinates the first coefficient has real and imaginary
parts k and s. The height polynomial has no trigonometric functions. -/
def quinticCartesianTest (y x s k r h : ℝ) : ℝ :=
  let j := y*k-x*s
  (r*y)^2 + 4/27*y*j^3 + h^2*(s^2-4/3*j^2) + 4*k*h^4 - 4*h^6 +
    r*(2*h*y*s+4*h^3*x)

def quinticCartesianWidth (y x s k r : ℝ) : ℝ≥0∞ :=
  ∫⁻ h in Ioi (0:ℝ),
    (if 0 < quinticCartesianTest y x s k r h then (1:ℝ≥0∞) else 0) +
    (if 0 < quinticCartesianTest y x s k r (-h) then 1 else 0)

private theorem width_neg_first (y x s k r : ℝ) :
    quinticCartesianWidth (-y) x s k r = quinticCartesianWidth y x (-s) k r := by
  have H (h : ℝ) : quinticCartesianTest (-y) x s k r h = quinticCartesianTest y x (-s) k r h := by
    unfold quinticCartesianTest; ring
  simp only [quinticCartesianWidth,H]

private theorem width_neg_second (y x s k r : ℝ) :
    quinticCartesianWidth y (-x) s k r = quinticCartesianWidth y x (-s) k r := by
  have H (h : ℝ) : quinticCartesianTest y (-x) s k r h = quinticCartesianTest y x (-s) k r (-h) := by
    unfold quinticCartesianTest; ring
  unfold quinticCartesianWidth
  apply lintegral_congr
  intro h
  rw [H,H,neg_neg,add_comm]

theorem quintic_magnitude_width_cartesian (α f θ r : ℝ) :
    quinticMagnitudeWidth α f θ r = quinticCartesianWidth (Real.sin (5*θ+α)) (Real.cos (5*θ+α))
      (f*Real.sin (2*θ)) (f*Real.cos (2*θ)) r := by
  let y := Real.sin (5*θ+α)
  let x := Real.cos (5*θ+α)
  let s := f*Real.sin (2*θ)
  let k := f*Real.cos (2*θ)
  have hj : y*k-x*s = f*Real.sin ((5-2)*θ+α) := by
    rw [show (5-2)*θ+α=(5*θ+α)-2*θ by ring,Real.sin_sub]
    dsimp [y,x,s,k]; ring
  have H (h : ℝ) : quinticCartesianTest y x s k r h =
      cubicEvenSlice 5 α f θ h + r^2*y^2 + r*cubicOddFactor 5 α f θ h := by
    dsimp only [quinticCartesianTest]
    rw [hj]
    dsimp [y,x,s,k,cubicEvenSlice,cubicOddFactor]; ring
  have E (h : ℝ) : cubicEvenSlice 5 α f θ (-h) = cubicEvenSlice 5 α f θ h := by
    unfold cubicEvenSlice; ring
  have O (h : ℝ) : cubicOddFactor 5 α f θ (-h) = -cubicOddFactor 5 α f θ h := by
    unfold cubicOddFactor; ring
  change _ = quinticCartesianWidth y x s k r
  unfold quinticMagnitudeWidth quinticCartesianWidth
  apply lintegral_congr
  intro h
  dsimp only
  rw [H,H,E,O,mul_neg,← sub_eq_add_neg]
  rcases le_total 0 (cubicOddFactor 5 α f θ h) with hb|hb
  · rw [abs_of_nonneg hb]
  · rw [abs_of_nonpos hb,mul_neg,←sub_eq_add_neg,sub_neg_eq_add,add_comm]

/-- After pairing the directions, swapping the absolute sine and cosine
has the sole effect of changing the sign of k. A common variable s serves
both directions, also when a trigonometric coordinate vanishes. -/
theorem quintic_paired_width_disk (α f θ r : ℝ) :
    let y := |Real.sin (5*θ+α)|
    let x := |Real.cos (5*θ+α)|
    ∃ s k : ℝ, s^2+k^2 = f^2 ∧
      quinticPairedWidth α f θ r =
        quinticCartesianWidth y x s k r + quinticCartesianWidth x y s (-k) r := by
  dsimp only
  let u := Real.sin (5*θ+α)
  let v := Real.cos (5*θ+α)
  let S := f*Real.sin (2*θ)
  let K := f*Real.cos (2*θ)
  have disk : S^2+K^2=f^2 := by
    dsimp [S,K]; rw [mul_pow,mul_pow,← mul_add,Real.sin_sq_add_cos_sq,mul_one]
  have pair : quinticPairedWidth α f θ r =
      quinticCartesianWidth u v S K r + quinticCartesianWidth v u S (-K) r := by
    rw [quinticPairedWidth,quintic_magnitude_width_cartesian,quintic_magnitude_width_cartesian,
      show 5*(θ+Real.pi/2)+α=(5*θ+α+Real.pi/2)+2*Real.pi by ring,
      show 2*(θ+Real.pi/2)=2*θ+Real.pi by ring,Real.sin_add_two_pi,Real.cos_add_two_pi,
      Real.sin_add_pi_div_two,Real.cos_add_pi_div_two,Real.sin_add_pi,Real.cos_add_pi,
      mul_neg,mul_neg,width_neg_second,neg_neg]
  change ∃ s k : ℝ, _ ∧ quinticPairedWidth α f θ r =
    quinticCartesianWidth |u| |v| s k r + quinticCartesianWidth |v| |u| s (-k) r
  by_cases hu : 0 ≤ u <;> by_cases hv : 0 ≤ v
  · exact ⟨S,K,disk,by simpa only [abs_of_nonneg hu,abs_of_nonneg hv] using pair⟩
  · refine ⟨-S,K,by simpa only [neg_sq] using disk,?_⟩
    rw [pair,abs_of_nonneg hu,abs_of_neg (lt_of_not_ge hv),width_neg_second,width_neg_first,neg_neg]
  · refine ⟨-S,K,by simpa only [neg_sq] using disk,?_⟩
    rw [pair,abs_of_neg (lt_of_not_ge hu),abs_of_nonneg hv,width_neg_first,width_neg_second,neg_neg]
  · refine ⟨S,K,disk,?_⟩
    rw [pair,abs_of_neg (lt_of_not_ge hu),abs_of_neg (lt_of_not_ge hv)]
    simp only [width_neg_first,width_neg_second,neg_neg]

end EHP

noncomputable section
open MeasureTheory Set
open scoped ENNReal

namespace EHP

/-- A lower test on the positive height axis for a first coefficient of
size at most one quarter. The argument x carries the sign of the cubic term. -/
def quinticQuarterTest (r y x h : ℝ) : ℝ :=
  let A := 2*h*r*y
  let B := 4*h^4
  (r*y)^2 - y/432 - max (A+B/2) (A/2+B)/4 - h^2/12 + 4*r*x*h^3 - 4*h^6

end EHP

noncomputable section
open Set
namespace EHP.Certificates.QuinticQuarter

open QuinticPaired (Band)

def height (k : ℕ) : ℝ := k / 512

private def branch (pos first : Bool) (r₀ r₁ y₀ y₁ x₀ x₁ l u : ℝ) : ℝ :=
  let A := 2*u*r₁*y₁
  let B := 4*u^4
  (r₀*y₀)^2 - y₁/432 - (if first then A+B/2 else A/2+B)/4 - u^2/12 +
    (if pos then 4*r₀*x₀*l^3 else -(4*r₁*x₁*u^3)) - 4*u^6

private theorem score_cast (r y x : IntSpan) (pos first : Bool) (w : Band) :
    ((score r y x pos first w : ℤ) : ℝ) =
    432*65536^6*branch pos first ((r.lo:ℝ)/65536) ((r.hi:ℝ)/65536)
      ((y.lo:ℝ)/65536) ((y.hi:ℝ)/65536) ((x.lo:ℝ)/65536) ((x.hi:ℝ)/65536)
      (height w.lo) (height w.hi) := by
  cases pos <;> cases first <;> simp [score,branch,height] <;> ring

private theorem branch_pos (r y x : IntSpan) (pos first : Bool) (w : Band)
    (hc : 0 < score r y x pos first w) :
    0 < branch pos first ((r.lo:ℝ)/65536) ((r.hi:ℝ)/65536)
      ((y.lo:ℝ)/65536) ((y.hi:ℝ)/65536) ((x.lo:ℝ)/65536) ((x.hi:ℝ)/65536)
      (height w.lo) (height w.hi) := by
  have h : 0 < ((score r y x pos first w : ℤ) : ℝ) := by exact_mod_cast hc
  rw [score_cast] at h
  exact (mul_pos_iff_of_pos_left (by norm_num : (0:ℝ)<432*65536^6)).mp h

private theorem branch_mono (pos first : Bool) (r₀ r r₁ y₀ y y₁ x₀ x x₁ l h u : ℝ)
    (hr : r ∈ Icc r₀ r₁) (hy : y ∈ Icc y₀ y₁) (hx : x ∈ Icc x₀ x₁) (hh : h ∈ Icc l u)
    (hr₀ : 0  ≤  r₀) (hy₀ : 0  ≤  y₀) (hx₀ : 0  ≤  x₀) (hl : 0  ≤  l) :
    branch pos first r₀ r₁ y₀ y₁ x₀ x₁ l u  ≤  branch pos first r r y y x x h h := by
  have hr' := hr₀.trans hr.1
  have hy' := hy₀.trans hy.1
  have hx' := hx₀.trans hx.1
  have hh' := hl.trans hh.1
  have hr₁ := hr'.trans hr.2
  have hy₁ := hy'.trans hy.2
  have hx₁ := hx'.trans hx.2
  have hu := hh'.trans hh.2
  have hbase : (r₀*y₀)^2  ≤  (r*y)^2 := by gcongr <;> first | positivity | exact hr.1 | exact hy.1
  have hA : 2*h*r*y  ≤  2*u*r₁*y₁ := by gcongr <;> first | positivity | exact hh.2 | exact hr.2 | exact hy.2
  have hB : h^4  ≤  u^4 := pow_le_pow_left₀ hh' hh.2 _
  have h₂ : h^2  ≤  u^2 := pow_le_pow_left₀ hh' hh.2 _
  have h₆ : h^6  ≤  u^6 := pow_le_pow_left₀ hh' hh.2 _
  have hpos : 4*r₀*x₀*l^3  ≤  4*r*x*h^3 := by gcongr <;> first | positivity | exact hr.1 | exact hx.1 | exact hh.1
  have hneg : 4*r*x*h^3  ≤  4*r₁*x₁*u^3 := by gcongr <;> first | positivity | exact hr.2 | exact hx.2 | exact hh.2
  cases pos <;> cases first <;> simp only [branch,Bool.false_eq_true,ite_false,ite_true] <;>
    linarith only [hbase,hy.2,hA,hB,h₂,h₆,hpos,hneg]

private theorem normalized_mem {s : IntSpan} {v : ℝ} (hs : s.Contains (65536*v)) :
    v ∈ Icc ((s.lo:ℝ)/65536) ((s.hi:ℝ)/65536) := by
  constructor <;> linarith only [hs.1,hs.2]

/-- An accepted integer band is contained in the region where the continuous
test is strictly positive, including both endpoints. -/
theorem band_positive (sr sy sx : IntSpan) (pos : Bool) (w : Band)
    (h₁ : 0 < score sr sy sx pos true w) (h₂ : 0 < score sr sy sx pos false w)
    (r y x h : ℝ) (hr : sr.Contains (65536*r)) (hy : sy.Contains (65536*y))
    (hx : sx.Contains (65536*x)) (hh : h ∈ Icc (height w.lo) (height w.hi))
    (hr₀ : 0  ≤  sr.lo) (hy₀ : 0  ≤  sy.lo) (hx₀ : 0  ≤  sx.lo) :
    0 < quinticQuarterTest r y (if pos then x else -x) h := by
  have H (first : Bool) (hc : 0 < score sr sy sx pos first w) :
      0 < branch pos first r r y y x x h h :=
    (branch_pos sr sy sx pos first w hc).trans_le
      (branch_mono pos first _ _ _ _ _ _ _ _ _ _ _ _ (normalized_mem hr) (normalized_mem hy)
        (normalized_mem hx) hh (by positivity) (by positivity) (by positivity) (by unfold height; positivity))
  let A := 2*h*r*y
  let B := 4*h^4
  change 0 < (r*y)^2-y/432-max (A+B/2) (A/2+B)/4-h^2/12+
    4*r*(if pos then x else -x)*h^3-4*h^6
  rcases le_total (A+B/2) (A/2+B) with hab|hab
  · rw [max_eq_right hab]
    have hc := H false h₂
    cases pos <;> simp only [branch,A,B,Bool.false_eq_true,ite_false,ite_true] at hc ⊢ <;> linarith only [hc]
  · rw [max_eq_left hab]
    have hc := H true h₁
    cases pos <;> simp only [branch,A,B,Bool.false_eq_true,ite_false,ite_true] at hc ⊢ <;> linarith only [hc]

end EHP.Certificates.QuinticQuarter

noncomputable section
open Set
namespace EHP.Certificates.QuinticHalf
open QuinticPaired (Band)
open QuinticQuarter (height)

/-- The integer sextic is a lower bound on the entire coefficient box for
every nonnegative height. Both signs of the radial coordinate are allowed. -/
theorem poly_lower {Y X S K R : IntSpan} {y x s k r h : ℝ}
    (hy : Y.Contains (65536*y)) (hx : X.Contains (65536*x))
    (hs : S.Contains (65536*s)) (hk : K.Contains (65536*k))
    (hr : R.Contains (65536*r)) (hh : 0  ≤  h) :
    (poly Y X S K R).value (512*h)  ≤ 
      512^6*(27*65536^7)*quinticCartesianTest y x s k r h := by
  let J := (Y.mul K).sub (X.mul S)
  let j := y*k-x*s
  have hj : J.Contains (65536^2*j) := by
    have e : (65536:ℝ)^2*j = (65536*y)*(65536*k)-(65536*x)*(65536*s) := by
      dsimp only [j]; ring
    rw [e]
    exact IntSpan.sub_mem (IntSpan.mul_mem hy hk) (IntSpan.mul_mem hx hs)
  let A : ℤ := 27*65536^3*(R.mul Y).square.lo + 4*(Y.mul (J.mul J.square)).lo
  let B : ℤ := 54*65536^4*((R.mul Y).mul S).lo
  let C : ℤ := 27*65536^5*S.square.lo-36*65536^3*J.square.hi
  let D : ℤ := 108*65536^5*(R.mul X).lo
  let E : ℤ := 108*65536^6*K.lo
  have ha : (A:ℝ)  ≤  27*65536^7*((r*y)^2+4/27*y*j^3) := by
    dsimp only [A]
    push_cast
    linarith only [(IntSpan.square_mem (IntSpan.mul_mem hr hy)).1,
      (IntSpan.mul_mem hy (IntSpan.mul_mem hj (IntSpan.square_mem hj))).1]
  have hb : (B:ℝ)  ≤  27*65536^7*(2*r*y*s) := by
    dsimp only [B]; push_cast
    linarith only [(IntSpan.mul_mem (IntSpan.mul_mem hr hy) hs).1]
  have hc : (C:ℝ)  ≤  27*65536^7*(s^2-4/3*j^2) := by
    dsimp only [C]; push_cast
    linarith only [(IntSpan.square_mem hs).1,(IntSpan.square_mem hj).2]
  have hd : (D:ℝ)  ≤  27*65536^7*(4*r*x) := by
    dsimp only [D]; push_cast
    linarith only [(IntSpan.mul_mem hr hx).1]
  have he : (E:ℝ)  ≤  27*65536^7*(4*k) := by
    dsimp only [E]; push_cast
    linarith only [hk.1]
  change (HeightSextic.mk (A*512^6) (B*512^5) (C*512^4) (D*512^3)
    (E*512^2) (-108*65536^7)).value _  ≤  _
  dsimp only [HeightSextic.value,quinticCartesianTest]
  change _  ≤  512^6*(27*65536^7)*((r*y)^2+4/27*y*j^3 + h^2*(s^2-4/3*j^2) +
    4*k*h^4 - 4*h^6 + r*(2*h*y*s+4*h^3*x))
  push_cast
  linarith only [ha, mul_le_mul_of_nonneg_right hb hh,
    mul_le_mul_of_nonneg_right hc (sq_nonneg h),
    mul_le_mul_of_nonneg_right hd (pow_nonneg hh 3),
    mul_le_mul_of_nonneg_right he (pow_nonneg hh 4)]

theorem band_positive {Y X S K R : IntSpan} {y x s k r h : ℝ}
    (hy : Y.Contains (65536*y)) (hx : X.Contains (65536*x))
    (hs : S.Contains (65536*s)) (hk : K.Contains (65536*k))
    (hr : R.Contains (65536*r)) {w : Band} (hw : w.lo < w.hi)
    (hc : (poly Y X S K R).positive w = true)
    (hh : h ∈ Icc (height w.lo) (height w.hi)) :
    0 < quinticCartesianTest y x s k r h := by
  have hl : (w.lo:ℝ)/512  ≤  h := hh.1
  have hu : h  ≤  (w.hi:ℝ)/512 := hh.2
  have ht : 512*h ∈ Icc (w.lo:ℝ) w.hi :=
    ⟨by linarith only [hl],by linarith only [hu]⟩
  have hpos := (HeightSextic.positive_sound hw hc ht).trans_le
    (poly_lower hy hx hs hk hr (le_trans (by positivity) hl))
  exact pos_of_mul_pos_right hpos (by norm_num)

end EHP.Certificates.QuinticHalf

noncomputable section
open MeasureTheory Set
open scoped ENNReal
namespace EHP.Certificates.QuinticHalf
open QuinticPaired (Band bandUnits)
open QuinticQuarter (height)

private def channel (y x s k r : ℝ) : ℝ≥0∞ :=
  ∫⁻ h in Ioi (0:ℝ), if 0 < quinticCartesianTest y x s k r h then (1:ℝ≥0∞) else 0

private theorem width_channels (y x s k r : ℝ) :
    quinticCartesianWidth y x s k r = channel y x s k r + channel y x s k (-r) := by
  have hn (h : ℝ) : quinticCartesianTest y x s k r (-h) =
      quinticCartesianTest y x s k (-r) h := by unfold quinticCartesianTest; ring
  have hcont : Continuous (fun h => quinticCartesianTest y x s k r h) := by
    unfold quinticCartesianTest; fun_prop
  unfold quinticCartesianWidth channel
  simp only [hn]
  apply lintegral_add_left
  exact Measurable.ite (measurableSet_lt measurable_const hcont.measurable) measurable_const measurable_const

private theorem height_mono : Monotone height := by
  intro i j h; unfold height; gcongr

private theorem height_mass_add (a b : ℕ) :
    ENNReal.ofReal (height (a+b)) = ENNReal.ofReal (height a) + ENNReal.ofReal (height b) := by
  rw [show height (a+b)=height a+height b by simp only [height,Nat.cast_add,add_div],
    ENNReal.ofReal_add (by unfold height; positivity) (by unfold height; positivity)]

private theorem bands_lower {Y X S K R : IntSpan} {y x s k r : ℝ}
    (hy : Y.Contains (65536*y)) (hx : X.Contains (65536*x))
    (hs : S.Contains (65536*s)) (hk : K.Contains (65536*k)) (hr : R.Contains (65536*r))
    (ws : List Band) (prev : ℕ) (hc : bandCheck (poly Y X S K R) prev ws = true) :
    ENNReal.ofReal (height (bandUnits ws))  ≤  ∫⁻ h in Ioi (height prev),
      if 0 < quinticCartesianTest y x s k r h then (1:ℝ≥0∞) else 0 := by
  induction ws generalizing prev with
  | nil => simp [bandUnits,height]
  | cons w tail ih =>
    have ok : (prev  ≤  w.lo ∧ w.lo < w.hi) ∧ (poly Y X S K R).positive w = true ∧
        bandCheck (poly Y X S K R) w.hi tail = true := by
      simpa only [bandCheck,Bool.and_eq_true,decide_eq_true_eq,and_assoc] using hc
    obtain ⟨⟨hp,hw⟩,hpos,hnext⟩ := ok
    let G := fun h : ℝ => if 0 < quinticCartesianTest y x s k r h then (1:ℝ≥0∞) else 0
    have here : ENNReal.ofReal (height w.hi - height w.lo)  ≤  ∫⁻ h in Ioc (height w.lo) (height w.hi), G h := by
      rw [←Real.volume_Ioc]
      calc
        _ = ∫⁻ h in Ioc (height w.lo) (height w.hi), (1:ℝ≥0∞) := by simp
        _  ≤  _ := by
          apply setLIntegral_mono' measurableSet_Ioc
          intro h hh
          simp only [G,if_pos (band_positive hy hx hs hk hr hw hpos (Ioc_subset_Icc_self hh)),le_refl]
    change ENNReal.ofReal (height ((w.hi-w.lo)+bandUnits tail))  ≤  ∫⁻ h in Ioi (height prev), G h
    rw [height_mass_add,show height (w.hi-w.lo) = height w.hi-height w.lo by
      simp only [height,Nat.cast_sub hw.le,sub_div] ]
    have H := add_le_add here (ih w.hi hnext)
    change _  ≤  (∫⁻ h in Ioc (height w.lo) (height w.hi), G h) + (∫⁻ h in Ioi (height w.hi), G h) at H
    rw [←lintegral_union measurableSet_Ioi Ioc_disjoint_Ioi_same,
      Ioc_union_Ioi_eq_Ioi (height_mono hw.le)] at H
    exact H.trans (lintegral_mono_set (fun h hh => (height_mono hp).trans_lt hh))

private theorem channel_lower {Y X S K R : IntSpan} {y x s k r : ℝ}
    (hy : Y.Contains (65536*y)) (hx : X.Contains (65536*x))
    (hs : S.Contains (65536*s)) (hk : K.Contains (65536*k)) (hr : R.Contains (65536*r))
    {ws : List Band} (hc : bandCheck (poly Y X S K R) 0 ws = true) :
    ENNReal.ofReal (height (bandUnits ws))  ≤  channel y x s k r := by
  simpa only [channel,show height 0 = 0 by norm_num [height] ] using bands_lower hy hx hs hk hr ws 0 hc

/-- Four disjoint lists of height intervals give a lower bound for the sum
of the two widths. The Cartesian and radial enclosures may be arbitrary. -/
theorem four_channel_lower {Y X S K R : IntSpan} {y x s k r : ℝ}
    (v : Witness) (hy : Y.Contains (65536*y)) (hx : X.Contains (65536*x))
    (hs : S.Contains (65536*s)) (hk : K.Contains (65536*k)) (hr : R.Contains (65536*r))
    (h₁ : bandCheck (poly Y X S K R) 0 v.firstPos = true)
    (h₂ : bandCheck (poly Y X S K R.neg) 0 v.firstNeg = true)
    (h₃ : bandCheck (poly X Y S K.neg R) 0 v.secondPos = true)
    (h₄ : bandCheck (poly X Y S K.neg R.neg) 0 v.secondNeg = true) :
    ENNReal.ofReal (height v.units)  ≤  quinticCartesianWidth y x s k r +
      quinticCartesianWidth x y s (-k) r := by
  have hnr : R.neg.Contains (65536*(-r)) := by simpa only [mul_neg] using IntSpan.neg_mem hr
  have hnk : K.neg.Contains (65536*(-k)) := by simpa only [mul_neg] using IntSpan.neg_mem hk
  have H := add_le_add
    (add_le_add (channel_lower hy hx hs hk hr h₁) (channel_lower hy hx hs hk hnr h₂))
    (add_le_add (channel_lower hx hy hs hnk hr h₃) (channel_lower hx hy hs hnk hnr h₄))
  simpa only [Witness.units,height_mass_add,width_channels] using H

theorem leaf_lower {i q : ℕ} {b : Box} {v : Witness} (hc : leafCheck i q b v = true)
    {y x s k r : ℝ}
    (hy : (arcSpan b.yl b.yu).Contains (65536*y))
    (hx : (arcSpan (64-b.yu) (64-b.yl)).Contains (65536*x))
    (hs : (coordSpan b.sl b.su).Contains (65536*s))
    (hk : (coordSpan b.kl b.ku).Contains (65536*k))
    (hr : (QuinticQuarter.cell i).Contains (65536*r)) :
    ENNReal.ofReal (height q)  ≤  quinticCartesianWidth y x s k r + quinticCartesianWidth x y s (-k) r := by
  simp only [leafCheck,Bool.and_eq_true,decide_eq_true_eq,and_assoc] at hc
  obtain ⟨_,_,hq,h₁,h₂,h₃,h₄⟩ := hc
  exact (ENNReal.ofReal_le_ofReal (height_mono hq)).trans
    (four_channel_lower v hy hx hs hk hr h₁ h₂ h₃ h₄)

end EHP.Certificates.QuinticHalf

noncomputable section
open Set
open scoped ENNReal
namespace EHP.Certificates.QuinticHalf
open QuinticQuarter (height edge edge_zero edge_quadrant endpoint_approx)

def coord (i : ℕ) : ℝ := (grid i:ℝ)/65536

def Box.Contains (b : Box) (t s k : ℝ) : Prop :=
  t ∈ Icc (edge b.yl) (edge b.yu) ∧ s ∈ Icc (coord b.sl) (coord b.su) ∧
  k ∈ Icc (coord b.kl) (coord b.ku)

private theorem coord_contains {l u : ℕ} {s : ℝ} (h : s ∈ Icc (coord l) (coord u)) :
    (coordSpan l u).Contains (65536*s) := by
  obtain ⟨h₀,h₁⟩ := h
  dsimp only [coord] at h₀ h₁
  exact ⟨by dsimp [coordSpan]; linarith only [h₀],by dsimp [coordSpan]; linarith only [h₁]⟩

private theorem arc_contains (l u : ℕ) (hlu : l ≤ u) (hu : u ≤ 64) (t : ℝ)
    (ht : t∈Icc (edge l) (edge u)) : (arcSpan l u).Contains (65536*Real.sin t) := by
  have h0 := (edge_quadrant l (hlu.trans hu)).1
  have h1 := (edge_quadrant u hu).2
  have ht0 := h0.trans ht.1
  have ht1 := ht.2.trans h1
  have hb₀ := Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith only [h0,Real.pi_pos]) ht1 ht.1
  have hb₁ := Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith only [ht0,Real.pi_pos]) h1 ht.2
  have hsin := Real.sin_nonneg_of_mem_Icc ⟨ht0,by linarith only [ht1,Real.pi_pos]⟩
  have hl := (abs_le.mp (endpoint_approx l (hlu.trans hu))).1
  have hh := (abs_le.mp (endpoint_approx u hu)).2
  simp only [arcSpan,IntSpan.Contains,Int.cast_max,Int.cast_min,Int.cast_zero,Int.cast_sub,
    Int.cast_add,Int.cast_ofNat,max_le_iff,le_min_iff]
  exact ⟨⟨by linarith only [hsin],by linarith only [hl,hb₀]⟩,
    ⟨by linarith only [Real.sin_le_one t],by linarith only [hh,hb₁]⟩⟩

private theorem edge_complement (i : ℕ) (hi : i ≤ 64) : edge (64-i)=Real.pi/2-edge i := by
  simp only [edge,Nat.cast_sub hi,Nat.cast_ofNat]
  ring

theorem Tree.width_lower {i q : ℕ} (tree : Tree) {b : Box} (ok : tree.check i q b=true)
    {t s k r : ℝ} (point : b.Contains t s k) (hr : (QuinticQuarter.cell i).Contains (65536*r)) :
    ENNReal.ofReal (height q)  ≤  quinticCartesianWidth (Real.sin t) (Real.cos t) s k r +
      quinticCartesianWidth (Real.cos t) (Real.sin t) s (-k) r := by
  induction tree generalizing b with
  | leaf v =>
    change leafCheck i q b v=true at ok
    have bounds := ok
    simp only [leafCheck,Bool.and_eq_true,decide_eq_true_eq,and_assoc] at bounds
    have hlo : b.yl ≤ b.yu := bounds.1
    have hup : b.yu ≤ 64 := by have := bounds.2.1; omega
    obtain ⟨ht,hs,hk⟩ := point
    apply leaf_lower ok (arc_contains _ _ hlo hup t ht) _ (coord_contains hs) (coord_contains hk) hr
    rw [←Real.sin_pi_div_two_sub t]
    apply arc_contains _ _ (by omega) (by omega)
    rw [edge_complement _ hup,edge_complement _ (hlo.trans hup)]
    exact ⟨sub_le_sub_left ht.2 _,sub_le_sub_left ht.1 _⟩
  | angle m lo hi ih₀ ih₁ =>
    simp only [Tree.check,Bool.and_eq_true] at ok
    obtain ⟨ht,hs,hk⟩ := point
    rcases le_total t (edge m) with hm|hm
    · exact ih₀ ok.1 ⟨⟨ht.1,hm⟩,hs,hk⟩
    · exact ih₁ ok.2 ⟨⟨hm,ht.2⟩,hs,hk⟩
  | imagPart m lo hi ih₀ ih₁ =>
    simp only [Tree.check,Bool.and_eq_true] at ok
    obtain ⟨ht,hs,hk⟩ := point
    rcases le_total s (coord m) with hm|hm
    · exact ih₀ ok.1 ⟨ht,⟨hs.1,hm⟩,hk⟩
    · exact ih₁ ok.2 ⟨ht,⟨hm,hs.2⟩,hk⟩
  | realPart m lo hi ih₀ ih₁ =>
    simp only [Tree.check,Bool.and_eq_true] at ok
    obtain ⟨ht,hs,hk⟩ := point
    rcases le_total k (coord m) with hm|hm
    · exact ih₀ ok.1 ⟨ht,hs,⟨hk.1,hm⟩⟩
    · exact ih₁ ok.2 ⟨ht,hs,⟨hm,hk.2⟩⟩

private theorem root_contains {t s k : ℝ} (ht : t ∈ Icc (0:ℝ) (Real.pi/4))
    (hs : |s| ≤ 1/2) (hk : |k| ≤ 1/2) : root.Contains t s k := by
  have e : edge 32=Real.pi/4 := by unfold edge; norm_num; ring
  simpa only [root,Box.Contains,Set.mem_Icc,edge_zero,e,show coord 0 = -(1/2:ℝ) by norm_num [coord,grid],
    show coord 32 = (1/2:ℝ) by norm_num [coord,grid] ] using
    And.intro ht (And.intro (abs_le.mp hs) (abs_le.mp hk))

/-- Fold any direction into the first octant. Interchanging its coordinates
reverses k in the certificate and preserves the coefficient square. -/
theorem Covered.paired_width {i q : ℕ} (row : Covered i q root) (hi : i<64)
    (α θ f r : ℝ) (hf : f ∈ Icc (0:ℝ) (1/2)) (hr : r ∈ Icc (0:ℝ) 1)
    (hb : r ∈ Icc (Real.sin (edge i)) (Real.sin (edge (i+1)))) :
    ENNReal.ofReal (height q)  ≤  quinticPairedWidth α f θ r := by
  obtain ⟨tree,ok⟩ := row
  obtain ⟨s,k,H,he⟩ := quintic_paired_width_disk α f θ r
  obtain ⟨t,ht,ht'⟩ := QuinticQuarter.phase_octant (5*θ+α)
  have hs : |s| ≤ 1/2 := (le_trans ((sq_le_sq₀ (abs_nonneg s) hf.1).mp (by
    rw [sq_abs]; linarith only [H,sq_nonneg k])) hf.2)
  have hk : |k| ≤ 1/2 := (le_trans ((sq_le_sq₀ (abs_nonneg k) hf.1).mp (by
    rw [sq_abs]; linarith only [H,sq_nonneg s])) hf.2)
  have rad := QuinticQuarter.cell_contains i hi r hr hb
  rw [he]
  rcases ht' with ⟨hy,hx⟩ | ⟨hy,hx⟩
  · simpa only [hy,hx] using tree.width_lower ok (root_contains ht hs hk) rad
  · have hnk : |-k| ≤ 1/2 := by simpa only [abs_neg] using hk
    rw [add_comm]
    simpa only [hy,hx,neg_neg] using tree.width_lower ok (root_contains ht hs hnk) rad

end EHP.Certificates.QuinticHalf

noncomputable section
open Set MeasureTheory
open scoped ENNReal
namespace EHP.Certificates.QuinticHalf
open QuinticQuarter (height)

end EHP.Certificates.QuinticHalf

namespace EHP.Certificates.QuinticHalf

def units : ℕ → ℕ
  | 0 => 0
  | 1 => 0
  | 2 => 0
  | 3 => 39
  | 4 => 109
  | 5 => 224
  | 6 => 284
  | 7 => 334
  | 8 => 369
  | 9 => 399
  | 10 => 429
  | 11 => 454
  | 12 => 474
  | 13 => 489
  | 14 => 514
  | 15 => 529
  | 16 => 579
  | 17 => 609
  | 18 => 644
  | 19 => 684
  | 20 => 739
  | 21 => 779
  | 22 => 804
  | 23 => 834
  | 24 => 854
  | 25 => 874
  | 26 => 894
  | 27 => 909
  | 28 => 929
  | 29 => 949
  | 30 => 959
  | 31 => 974
  | 32 => 989
  | 33 => 999
  | 34 => 1014
  | 35 => 1019
  | 36 => 1034
  | 37 => 1039
  | 38 => 1049
  | 39 => 1054
  | 40 => 1064
  | 41 => 1069
  | 42 => 1079
  | 43 => 1084
  | 44 => 1094
  | 45 => 1094
  | 46 => 1099
  | 47 => 1114
  | 48 => 1119
  | 49 => 1119
  | 50 => 1124
  | 51 => 1134
  | 52 => 1134
  | 53 => 1134
  | 54 => 1134
  | 55 => 1144
  | 56 => 1149
  | 57 => 1149
  | 58 => 1149
  | 59 => 1149
  | 60 => 1149
  | 61 => 1149
  | 62 => 1149
  | 63 => 1149
  | _ => 0

end EHP.Certificates.QuinticHalf

namespace EHP.Certificates.QuinticHalf

def tree008 : Tree :=
(.angle 16
(.realPart 16
(.imagPart 16
(.imagPart 8
(.angle 8
(.realPart 8
(.realPart 4
(.angle 4
(.leaf ⟨[],[],[⟨0,86⟩],[⟨0,288⟩]⟩)
(.leaf ⟨[],[⟨0,30⟩],[⟨0,83⟩],[⟨0,256⟩]⟩))
(.angle 4
(.imagPart 4
(.leaf ⟨[],[],[⟨0,88⟩],[⟨0,314⟩]⟩)
(.leaf ⟨[],[],[⟨0,107⟩],[⟨0,288⟩]⟩))
(.leaf ⟨[],[⟨0,29⟩],[⟨0,80⟩],[⟨0,263⟩]⟩)))
(.imagPart 4
(.realPart 12
(.leaf ⟨[],[],[⟨0,85⟩],[⟨0,289⟩]⟩)
(.leaf ⟨[],[],[⟨0,90⟩],[⟨0,281⟩]⟩))
(.realPart 12
(.leaf ⟨[],[],[⟨0,106⟩],[⟨0,265⟩]⟩)
(.leaf ⟨[],[],[⟨0,114⟩],[⟨0,257⟩]⟩))))
(.realPart 8
(.imagPart 4
(.angle 12
(.leaf ⟨[],[⟨0,73⟩],[⟨0,75⟩],[⟨0,237⟩]⟩)
(.leaf ⟨[],[⟨0,97⟩],[⟨0,72⟩],[⟨0,212⟩]⟩))
(.realPart 4
(.leaf ⟨[⟨0,11⟩],[⟨0,71⟩],[⟨0,90⟩],[⟨0,207⟩]⟩)
(.leaf ⟨[],[⟨0,69⟩],[⟨0,89⟩],[⟨0,224⟩]⟩)))
(.imagPart 4
(.leaf ⟨[],[⟨0,69⟩],[⟨0,72⟩],[⟨0,235⟩]⟩)
(.leaf ⟨[],[⟨0,64⟩],[⟨0,91⟩],[⟨0,214⟩]⟩))))
(.realPart 8
(.angle 8
(.realPart 4
(.imagPart 12
(.realPart 2
(.leaf ⟨[],[],[⟨0,133⟩],[⟨0,257⟩]⟩)
(.leaf ⟨[],[],[⟨0,135⟩],[⟨0,259⟩]⟩))
(.angle 4
(.leaf ⟨[],[],[⟨0,174⟩],[⟨0,219⟩]⟩)
(.leaf ⟨[],[],[⟨0,174⟩],[⟨0,197⟩]⟩)))
(.imagPart 12
(.angle 4
(.leaf ⟨[],[],[⟨0,137⟩],[⟨0,260⟩]⟩)
(.leaf ⟨[],[],[⟨0,134⟩],[⟨0,241⟩]⟩))
(.leaf ⟨[],[],[⟨0,182⟩],[⟨0,210⟩]⟩)))
(.imagPart 12
(.angle 12
(.leaf ⟨[⟨0,22⟩],[⟨0,62⟩],[⟨0,107⟩],[⟨0,180⟩]⟩)
(.leaf ⟨[⟨0,39⟩],[⟨0,81⟩],[⟨0,103⟩],[⟨0,166⟩]⟩))
(.angle 12
(.leaf ⟨[⟨0,50⟩],[⟨0,50⟩],[⟨0,144⟩],[⟨0,157⟩]⟩)
(.leaf ⟨[⟨0,74⟩],[⟨0,63⟩],[⟨0,142⟩],[⟨0,147⟩]⟩))))
(.imagPart 12
(.angle 8
(.angle 4
(.leaf ⟨[],[],[⟨0,139⟩],[⟨0,231⟩]⟩)
(.leaf ⟨[],[⟨0,37⟩],[⟨0,137⟩],[⟨0,219⟩]⟩))
(.leaf ⟨[],[⟨0,60⟩],[⟨0,122⟩],[⟨0,193⟩]⟩))
(.angle 8
(.leaf ⟨[],[],[⟨0,174⟩],[⟨0,195⟩]⟩)
(.leaf ⟨[⟨94,180⟩],[],[⟨0,176⟩],[⟨0,173⟩]⟩)))))
(.realPart 8
(.imagPart 24
(.realPart 4
(.realPart 2
(.imagPart 20
(.leaf ⟨[],[],[⟨0,261⟩],[⟨0,140⟩]⟩)
(.leaf ⟨[],[],[⟨0,298⟩],[⟨0,106⟩]⟩))
(.imagPart 20
(.leaf ⟨[],[],[⟨0,262⟩],[⟨0,145⟩]⟩)
(.leaf ⟨[],[],[⟨0,295⟩],[⟨0,108⟩]⟩)))
(.imagPart 20
(.leaf ⟨[],[],[⟨0,236⟩],[⟨0,143⟩]⟩)
(.leaf ⟨[],[],[⟨0,270⟩],[⟨0,109⟩]⟩)))
(.realPart 4
(.leaf ⟨[],[],[⟨0,305⟩],[⟨0,65⟩]⟩)
(.imagPart 28
(.leaf ⟨[],[],[⟨0,299⟩],[⟨0,87⟩]⟩)
(.leaf ⟨[],[],[⟨0,325⟩],[⟨0,72⟩]⟩))))
(.imagPart 24
(.realPart 12
(.imagPart 20
(.leaf ⟨[],[],[⟨0,234⟩],[⟨0,155⟩]⟩)
(.leaf ⟨[],[],[⟨0,262⟩],[⟨0,118⟩]⟩))
(.leaf ⟨[⟨142,180⟩],[],[⟨0,224⟩],[⟨0,121⟩]⟩))
(.imagPart 28
(.angle 8
(.leaf ⟨[],[],[⟨0,266⟩],[⟨0,103⟩]⟩)
(.leaf ⟨[],[],[⟨0,281⟩],[⟨0,94⟩]⟩))
(.angle 8
(.leaf ⟨[],[],[⟨0,291⟩],[⟨0,85⟩]⟩)
(.leaf ⟨[],[],[⟨0,304⟩],[⟨0,77⟩]⟩))))))
(.imagPart 16
(.realPart 24
(.imagPart 8
(.angle 8
(.imagPart 4
(.angle 4
(.realPart 20
(.leaf ⟨[],[],[⟨0,95⟩],[⟨0,274⟩]⟩)
(.leaf ⟨[⟨194,250⟩],[],[⟨0,84⟩],[⟨0,249⟩]⟩))
(.leaf ⟨[],[⟨0,42⟩],[⟨0,86⟩],[⟨0,246⟩]⟩))
(.angle 4
(.leaf ⟨[⟨158,229⟩],[],[⟨0,101⟩],[⟨0,225⟩]⟩)
(.leaf ⟨[⟨0,8⟩],[⟨0,37⟩],[⟨0,104⟩],[⟨0,221⟩]⟩)))
(.imagPart 4
(.leaf ⟨[],[⟨0,61⟩],[⟨0,80⟩],[⟨0,234⟩]⟩)
(.leaf ⟨[⟨0,13⟩],[⟨0,56⟩],[⟨0,99⟩],[⟨0,209⟩]⟩)))
(.angle 8
(.leaf ⟨[⟨148,240⟩],[],[⟨0,120⟩],[⟨0,171⟩]⟩)
(.realPart 20
(.leaf ⟨[⟨0,16⟩],[⟨0,44⟩],[⟨0,139⟩],[⟨0,179⟩]⟩)
(.leaf ⟨[⟨188,257⟩],[⟨0,41⟩],[⟨0,117⟩],[⟨0,158⟩]⟩))))
(.imagPart 8
(.angle 8
(.imagPart 4
(.angle 4
(.realPart 28
(.leaf ⟨[⟨165,316⟩],[],[],[⟨0,220⟩]⟩)
(.leaf ⟨[⟨153,363⟩],[],[],[⟨0,184⟩]⟩))
(.imagPart 2
(.leaf ⟨[⟨215,284⟩],[⟨0,49⟩],[⟨0,51⟩],[⟨0,203⟩]⟩)
(.leaf ⟨[⟨182,308⟩],[⟨0,46⟩],[⟨0,54⟩],[⟨0,188⟩]⟩)))
(.realPart 28
(.leaf ⟨[⟨164,320⟩],[],[⟨0,77⟩],[⟨0,189⟩]⟩)
(.leaf ⟨[⟨157,363⟩],[],[⟨0,48⟩],[⟨0,151⟩]⟩)))
(.imagPart 4
(.angle 12
(.imagPart 2
(.realPart 28
(.leaf ⟨[],[⟨0,79⟩],[⟨0,79⟩],[⟨0,232⟩]⟩)
(.leaf ⟨[⟨224,322⟩],[⟨0,76⟩],[],[⟨0,206⟩]⟩))
(.realPart 28
(.leaf ⟨[⟨210,289⟩],[],[⟨0,85⟩],[⟨0,219⟩]⟩)
(.leaf ⟨[⟨196,341⟩],[⟨0,72⟩],[],[⟨0,191⟩]⟩)))
(.imagPart 2
(.leaf ⟨[⟨0,36⟩],[⟨0,90⟩],[⟨0,65⟩],[⟨0,207⟩]⟩)
(.leaf ⟨[⟨0,34⟩],[⟨0,86⟩],[⟨0,68⟩],[⟨0,193⟩]⟩)))
(.realPart 28
(.angle 12
(.leaf ⟨[⟨199,297⟩],[],[⟨0,87⟩],[⟨0,192⟩]⟩)
(.leaf ⟨[⟨0,29⟩],[⟨0,77⟩],[⟨0,89⟩],[⟨0,190⟩]⟩))
(.angle 12
(.leaf ⟨[⟨187,346⟩],[],[⟨0,61⟩],[⟨0,161⟩]⟩)
(.leaf ⟨[⟨226,318⟩],[⟨0,73⟩],[⟨0,66⟩],[⟨0,163⟩]⟩)))))
(.angle 8
(.realPart 28
(.leaf ⟨[⟨124,339⟩],[],[⟨0,95⟩],[⟨0,142⟩]⟩)
(.leaf ⟨[⟨121,378⟩],[],[⟨0,60⟩],[⟨0,102⟩]⟩))
(.realPart 28
(.leaf ⟨[⟨177,309⟩],[⟨0,38⟩],[⟨0,90⟩],[⟨0,131⟩]⟩)
(.leaf ⟨[⟨0,15⟩,⟨175,351⟩],[⟨0,35⟩],[⟨0,55⟩],[⟨0,94⟩]⟩)))))
(.imagPart 24
(.realPart 24
(.leaf ⟨[⟨85,264⟩],[],[⟨0,155⟩],[⟨0,88⟩]⟩)
(.angle 8
(.leaf ⟨[⟨65,355⟩],[],[⟨0,83⟩],[]⟩)
(.leaf ⟨[⟨0,208⟩,⟨208,356⟩],[],[⟨0,42⟩],[]⟩)))
(.realPart 24
(.imagPart 28
(.leaf ⟨[⟨134,243⟩],[],[⟨0,199⟩],[⟨0,63⟩]⟩)
(.angle 8
(.imagPart 30
(.leaf ⟨[⟨116,259⟩],[],[⟨0,243⟩],[]⟩)
(.leaf ⟨[⟨143,244⟩],[],[⟨0,254⟩],[⟨0,70⟩]⟩))
(.leaf ⟨[⟨119,240⟩],[],[⟨0,228⟩],[⟨0,45⟩]⟩)))
(.angle 8
(.imagPart 28
(.leaf ⟨[⟨95,348⟩],[],[⟨0,128⟩],[]⟩)
(.angle 4
(.leaf ⟨[⟨121,336⟩],[],[⟨0,173⟩],[]⟩)
(.leaf ⟨[⟨91,345⟩],[],[⟨0,156⟩],[]⟩)))
(.realPart 28
(.leaf ⟨[⟨107,332⟩],[],[⟨0,135⟩],[⟨0,15⟩]⟩)
(.angle 12
(.leaf ⟨[⟨67,382⟩],[],[⟨17,78⟩],[]⟩)
(.leaf ⟨[⟨0,388⟩],[],[],[]⟩))))))))
(.imagPart 16
(.realPart 16
(.imagPart 8
(.angle 24
(.imagPart 4
(.realPart 8
(.angle 20
(.leaf ⟨[],[⟨0,118⟩],[⟨0,69⟩],[⟨0,191⟩]⟩)
(.leaf ⟨[],[⟨0,137⟩],[⟨0,66⟩],[⟨0,173⟩]⟩))
(.leaf ⟨[],[⟨0,112⟩],[⟨0,61⟩],[⟨0,199⟩]⟩))
(.realPart 8
(.angle 20
(.leaf ⟨[⟨0,36⟩],[⟨0,109⟩],[⟨0,79⟩],[⟨0,171⟩]⟩)
(.leaf ⟨[⟨0,48⟩],[⟨0,125⟩],[⟨0,75⟩],[⟨0,156⟩]⟩))
(.leaf ⟨[⟨0,30⟩],[⟨0,105⟩],[⟨0,77⟩],[⟨0,182⟩]⟩)))
(.imagPart 4
(.realPart 8
(.leaf ⟨[⟨0,37⟩],[⟨0,153⟩],[⟨0,52⟩],[⟨0,133⟩]⟩)
(.leaf ⟨[⟨0,37⟩],[⟨0,149⟩],[⟨0,49⟩],[⟨0,163⟩]⟩))
(.realPart 8
(.leaf ⟨[⟨0,51⟩],[⟨0,139⟩],[⟨0,59⟩],[⟨0,124⟩]⟩)
(.leaf ⟨[⟨0,50⟩],[⟨0,138⟩],[⟨0,62⟩],[⟨0,152⟩]⟩))))
(.angle 24
(.imagPart 12
(.angle 20
(.realPart 8
(.leaf ⟨[⟨0,59⟩],[⟨0,98⟩],[⟨0,98⟩],[⟨0,153⟩]⟩)
(.leaf ⟨[],[⟨0,97⟩],[⟨0,123⟩],[⟨0,181⟩]⟩))
(.leaf ⟨[⟨0,65⟩],[⟨0,104⟩],[⟨0,84⟩],[⟨0,129⟩]⟩))
(.angle 20
(.leaf ⟨[⟨0,82⟩],[⟨0,72⟩],[⟨0,122⟩],[⟨0,127⟩]⟩)
(.leaf ⟨[⟨0,86⟩],[⟨0,79⟩],[⟨0,119⟩],[⟨0,120⟩]⟩)))
(.imagPart 12
(.angle 28
(.leaf ⟨[⟨0,78⟩],[⟨0,116⟩],[⟨0,79⟩],[⟨0,120⟩]⟩)
(.leaf ⟨[⟨0,81⟩],[⟨0,121⟩],[⟨0,73⟩],[⟨0,112⟩]⟩))
(.angle 28
(.leaf ⟨[⟨0,88⟩],[⟨0,85⟩],[⟨0,116⟩],[⟨0,113⟩]⟩)
(.leaf ⟨[⟨0,88⟩],[⟨0,89⟩],[⟨0,112⟩],[⟨0,106⟩]⟩)))))
(.imagPart 8
(.angle 24
(.imagPart 4
(.angle 20
(.imagPart 2
(.leaf ⟨[],[⟨0,94⟩],[⟨0,69⟩],[⟨0,207⟩]⟩)
(.leaf ⟨[⟨0,34⟩],[⟨0,91⟩],[⟨0,73⟩],[⟨0,193⟩]⟩))
(.leaf ⟨[⟨0,34⟩],[⟨0,93⟩],[⟨0,64⟩],[⟨0,190⟩]⟩))
(.angle 20
(.imagPart 6
(.leaf ⟨[⟨0,35⟩],[⟨0,88⟩],[⟨0,76⟩],[⟨0,178⟩]⟩)
(.angle 18
(.leaf ⟨[⟨0,41⟩],[⟨0,89⟩],[⟨0,84⟩],[⟨0,167⟩]⟩)
(.leaf ⟨[⟨0,45⟩],[⟨0,94⟩],[⟨0,87⟩],[⟨0,167⟩]⟩)))
(.imagPart 6
(.leaf ⟨[⟨0,41⟩],[⟨0,99⟩],[⟨0,80⟩],[⟨0,177⟩]⟩)
(.leaf ⟨[⟨0,45⟩],[⟨0,96⟩],[⟨0,84⟩],[⟨0,162⟩]⟩))))
(.imagPart 4
(.realPart 24
(.leaf ⟨[⟨0,38⟩],[⟨0,129⟩],[⟨0,53⟩],[⟨0,182⟩]⟩)
(.leaf ⟨[⟨0,42⟩],[⟨0,108⟩],[⟨0,53⟩],[⟨0,179⟩]⟩))
(.angle 28
(.leaf ⟨[⟨0,44⟩],[⟨0,98⟩],[⟨0,73⟩],[⟨0,160⟩]⟩)
(.leaf ⟨[⟨0,50⟩],[⟨0,108⟩],[⟨0,69⟩],[⟨0,152⟩]⟩))))
(.angle 24
(.realPart 24
(.imagPart 12
(.leaf ⟨[],[⟨0,86⟩],[⟨0,121⟩],[⟨0,170⟩]⟩)
(.leaf ⟨[⟨104,231⟩],[],[⟨0,153⟩],[⟨0,143⟩]⟩))
(.imagPart 12
(.realPart 28
(.angle 20
(.leaf ⟨[⟨180,299⟩],[],[⟨0,106⟩],[⟨0,158⟩]⟩)
(.leaf ⟨[⟨0,60⟩],[⟨0,101⟩],[⟨0,107⟩],[⟨0,153⟩]⟩))
(.leaf ⟨[⟨0,40⟩,⟨232,305⟩],[⟨0,75⟩],[⟨0,66⟩],[⟨0,122⟩]⟩))
(.leaf ⟨[⟨149,303⟩],[⟨0,70⟩],[⟨0,72⟩],[⟨0,88⟩]⟩)))
(.imagPart 12
(.angle 28
(.imagPart 10
(.leaf ⟨[⟨0,60⟩],[⟨0,104⟩],[⟨0,91⟩],[⟨0,144⟩]⟩)
(.leaf ⟨[⟨0,74⟩],[⟨0,101⟩],[⟨0,95⟩],[⟨0,128⟩]⟩))
(.leaf ⟨[⟨0,66⟩],[⟨0,103⟩],[⟨0,81⟩],[⟨0,126⟩]⟩))
(.angle 28
(.leaf ⟨[⟨0,101⟩],[⟨0,91⟩],[⟨0,86⟩],[⟨0,94⟩]⟩)
(.leaf ⟨[⟨0,107⟩],[⟨0,99⟩],[⟨0,87⟩],[⟨0,92⟩]⟩))))))
(.realPart 16
(.imagPart 24
(.realPart 8
(.realPart 4
(.angle 24
(.leaf ⟨[],[],[⟨0,304⟩],[⟨0,87⟩]⟩)
(.leaf ⟨[],[],[⟨0,336⟩],[⟨0,73⟩]⟩))
(.angle 24
(.leaf ⟨[],[],[⟨0,290⟩],[⟨0,94⟩]⟩)
(.leaf ⟨[],[],[⟨0,313⟩],[⟨0,79⟩]⟩)))
(.angle 24
(.leaf ⟨[⟨0,54⟩],[],[⟨0,237⟩],[⟨0,97⟩]⟩)
(.leaf ⟨[⟨0,106⟩],[],[⟨0,250⟩],[⟨0,80⟩]⟩)))
(.realPart 8
(.angle 24
(.leaf ⟨[],[],[⟨0,327⟩],[⟨0,58⟩]⟩)
(.leaf ⟨[],[],[⟨0,348⟩],[⟨0,46⟩]⟩))
(.angle 24
(.imagPart 28
(.angle 20
(.leaf ⟨[⟨27,123⟩],[],[⟨0,293⟩],[]⟩)
(.leaf ⟨[⟨1,149⟩],[],[⟨0,293⟩],[]⟩))
(.imagPart 30
(.leaf ⟨[],[],[⟨0,306⟩],[⟨0,70⟩]⟩)
(.leaf ⟨[],[],[⟨0,313⟩],[⟨0,60⟩]⟩)))
(.realPart 12
(.imagPart 28
(.leaf ⟨[⟨5,134⟩],[],[⟨0,325⟩],[]⟩)
(.leaf ⟨[],[],[⟨0,336⟩],[⟨0,46⟩]⟩))
(.leaf ⟨[⟨20,131⟩],[],[⟨0,268⟩],[]⟩)))))
(.realPart 24
(.imagPart 24
(.leaf ⟨[⟨0,245⟩],[],[⟨0,109⟩],[⟨0,40⟩]⟩)
(.angle 24
(.imagPart 28
(.leaf ⟨[⟨0,273⟩],[],[⟨0,195⟩],[]⟩)
(.leaf ⟨[⟨26,266⟩],[],[⟨0,206⟩],[]⟩))
(.imagPart 28
(.leaf ⟨[⟨0,280⟩],[],[⟨0,173⟩],[]⟩)
(.leaf ⟨[⟨0,283⟩],[],[⟨15,167⟩],[]⟩))))
(.imagPart 24
(.angle 24
(.leaf ⟨[⟨0,340⟩],[⟨0,33⟩],[],[]⟩)
(.leaf ⟨[⟨0,316⟩],[⟨0,54⟩],[],[]⟩))
(.imagPart 28
(.angle 24
(.leaf ⟨[⟨0,361⟩],[⟨0,23⟩],[],[]⟩)
(.leaf ⟨[⟨0,363⟩],[⟨0,47⟩],[],[]⟩))
(.angle 24
(.realPart 28
(.leaf ⟨[⟨0,362⟩],[],[⟨38,116⟩],[]⟩)
(.leaf ⟨[⟨0,401⟩],[],[],[]⟩))
(.leaf ⟨[⟨0,369⟩],[],[],[]⟩))))))))

theorem row008 : Covered 8 369 root :=
  ⟨tree008,by decide +kernel⟩

end EHP.Certificates.QuinticHalf

namespace EHP.Certificates.QuinticHalf

def tree009 : Tree :=
(.angle 16
(.realPart 16
(.imagPart 16
(.imagPart 8
(.angle 8
(.realPart 8
(.realPart 4
(.angle 4
(.imagPart 4
(.leaf ⟨[],[],[⟨0,99⟩],[⟨0,329⟩]⟩)
(.leaf ⟨[],[],[⟨0,117⟩],[⟨0,302⟩]⟩))
(.imagPart 4
(.leaf ⟨[],[],[⟨0,97⟩],[⟨0,307⟩]⟩)
(.leaf ⟨[],[⟨0,44⟩],[⟨0,114⟩],[⟨0,278⟩]⟩)))
(.angle 4
(.imagPart 4
(.leaf ⟨[],[],[⟨0,99⟩],[⟨0,321⟩]⟩)
(.leaf ⟨[],[],[⟨0,121⟩],[⟨0,297⟩]⟩))
(.leaf ⟨[⟨0,5⟩],[⟨0,32⟩],[⟨0,91⟩],[⟨0,273⟩]⟩)))
(.imagPart 4
(.angle 4
(.realPart 12
(.leaf ⟨[],[],[⟨0,103⟩],[⟨0,311⟩]⟩)
(.leaf ⟨[],[],[⟨0,108⟩],[⟨0,298⟩]⟩))
(.leaf ⟨[],[⟨0,46⟩],[⟨0,97⟩],[⟨0,275⟩]⟩))
(.angle 4
(.realPart 12
(.leaf ⟨[],[],[⟨0,128⟩],[⟨0,288⟩]⟩)
(.leaf ⟨[],[],[⟨0,135⟩],[⟨0,276⟩]⟩))
(.leaf ⟨[],[⟨0,42⟩],[⟨0,119⟩],[⟨0,252⟩]⟩))))
(.realPart 8
(.imagPart 4
(.angle 12
(.leaf ⟨[],[⟨0,76⟩],[⟨0,83⟩],[⟨0,249⟩]⟩)
(.leaf ⟨[],[⟨0,101⟩],[⟨0,80⟩],[⟨0,226⟩]⟩))
(.angle 12
(.leaf ⟨[⟨0,17⟩],[⟨0,71⟩],[⟨0,98⟩],[⟨0,222⟩]⟩)
(.leaf ⟨[⟨0,29⟩],[⟨0,94⟩],[⟨0,94⟩],[⟨0,202⟩]⟩)))
(.imagPart 4
(.leaf ⟨[],[⟨0,72⟩],[⟨0,83⟩],[⟨0,244⟩]⟩)
(.leaf ⟨[⟨0,13⟩],[⟨0,68⟩],[⟨0,104⟩],[⟨0,223⟩]⟩))))
(.angle 8
(.realPart 8
(.imagPart 12
(.realPart 4
(.realPart 2
(.leaf ⟨[],[],[⟨0,148⟩],[⟨0,270⟩]⟩)
(.leaf ⟨[],[],[⟨0,151⟩],[⟨0,270⟩]⟩))
(.angle 4
(.leaf ⟨[],[],[⟨0,155⟩],[⟨0,270⟩]⟩)
(.leaf ⟨[],[],[⟨0,153⟩],[⟨0,252⟩]⟩)))
(.angle 4
(.leaf ⟨[⟨60,159⟩],[],[⟨0,165⟩],[⟨0,199⟩]⟩)
(.leaf ⟨[⟨69,151⟩],[],[⟨0,165⟩],[⟨0,185⟩]⟩)))
(.angle 4
(.leaf ⟨[⟨117,184⟩],[],[⟨0,151⟩],[⟨0,215⟩]⟩)
(.imagPart 12
(.leaf ⟨[],[⟨0,39⟩],[⟨0,153⟩],[⟨0,229⟩]⟩)
(.leaf ⟨[],[],[⟨0,197⟩],[⟨0,206⟩]⟩))))
(.imagPart 12
(.realPart 8
(.angle 12
(.leaf ⟨[⟨0,25⟩],[⟨0,65⟩],[⟨0,121⟩],[⟨0,196⟩]⟩)
(.leaf ⟨[⟨0,46⟩],[⟨0,85⟩],[⟨0,117⟩],[⟨0,180⟩]⟩))
(.leaf ⟨[],[⟨0,64⟩],[⟨0,139⟩],[⟨0,203⟩]⟩))
(.angle 12
(.leaf ⟨[⟨0,104⟩],[],[⟨0,143⟩],[⟨0,153⟩]⟩)
(.leaf ⟨[⟨0,104⟩],[⟨0,67⟩],[⟨0,142⟩],[⟨0,146⟩]⟩)))))
(.realPart 8
(.imagPart 24
(.realPart 4
(.imagPart 20
(.angle 8
(.leaf ⟨[],[],[⟨0,255⟩],[⟨0,172⟩]⟩)
(.leaf ⟨[],[],[⟨0,284⟩],[⟨0,147⟩]⟩))
(.angle 8
(.leaf ⟨[],[],[⟨0,291⟩],[⟨0,133⟩]⟩)
(.leaf ⟨[],[],[⟨0,319⟩],[⟨0,118⟩]⟩)))
(.imagPart 20
(.leaf ⟨[],[],[⟨0,249⟩],[⟨0,157⟩]⟩)
(.leaf ⟨[],[],[⟨0,280⟩],[⟨0,122⟩]⟩)))
(.realPart 4
(.angle 8
(.leaf ⟨[],[],[⟨0,320⟩],[⟨0,87⟩]⟩)
(.leaf ⟨[],[],[⟨0,347⟩],[⟨0,78⟩]⟩))
(.imagPart 28
(.leaf ⟨[],[],[⟨0,307⟩],[⟨0,98⟩]⟩)
(.leaf ⟨[],[],[⟨0,331⟩],[⟨0,81⟩]⟩))))
(.imagPart 24
(.realPart 12
(.imagPart 20
(.leaf ⟨[],[],[⟨0,245⟩],[⟨0,167⟩]⟩)
(.leaf ⟨[],[],[⟨0,271⟩],[⟨0,131⟩]⟩))
(.leaf ⟨[⟨117,215⟩],[],[⟨0,233⟩],[⟨0,133⟩]⟩))
(.imagPart 28
(.angle 8
(.realPart 12
(.leaf ⟨[],[],[⟨0,299⟩],[⟨0,121⟩]⟩)
(.leaf ⟨[],[],[⟨0,284⟩],[⟨0,125⟩]⟩))
(.realPart 12
(.leaf ⟨[],[],[⟨0,315⟩],[⟨0,109⟩]⟩)
(.leaf ⟨[⟨88,213⟩],[],[⟨0,293⟩],[]⟩)))
(.angle 8
(.realPart 12
(.leaf ⟨[],[],[⟨0,322⟩],[⟨0,99⟩]⟩)
(.leaf ⟨[],[],[⟨0,306⟩],[⟨0,103⟩]⟩))
(.leaf ⟨[],[],[⟨0,312⟩],[⟨0,87⟩]⟩))))))
(.imagPart 16
(.realPart 24
(.imagPart 8
(.angle 8
(.imagPart 4
(.angle 4
(.imagPart 2
(.leaf ⟨[⟨177,230⟩],[],[⟨0,100⟩],[⟨0,269⟩]⟩)
(.leaf ⟨[⟨143,256⟩],[],[⟨0,109⟩],[⟨0,257⟩]⟩))
(.leaf ⟨[⟨0,11⟩],[⟨0,44⟩],[⟨0,99⟩],[⟨0,254⟩]⟩))
(.imagPart 6
(.leaf ⟨[⟨183,232⟩],[],[⟨0,116⟩],[⟨0,239⟩]⟩)
(.leaf ⟨[⟨145,260⟩],[],[⟨0,127⟩],[⟨0,228⟩]⟩)))
(.imagPart 4
(.leaf ⟨[⟨0,15⟩],[⟨0,65⟩],[⟨0,91⟩],[⟨0,241⟩]⟩)
(.leaf ⟨[⟨0,14⟩],[⟨0,60⟩],[⟨0,112⟩],[⟨0,217⟩]⟩)))
(.angle 8
(.leaf ⟨[⟨136,262⟩],[],[⟨0,134⟩],[⟨0,182⟩]⟩)
(.realPart 20
(.leaf ⟨[⟨195,216⟩],[⟨0,48⟩],[⟨0,155⟩],[⟨0,188⟩]⟩)
(.leaf ⟨[⟨172,280⟩],[],[⟨0,132⟩],[⟨0,168⟩]⟩))))
(.imagPart 8
(.angle 8
(.imagPart 4
(.realPart 28
(.angle 4
(.leaf ⟨[⟨156,331⟩],[],[],[⟨0,230⟩]⟩)
(.leaf ⟨[⟨207,302⟩],[],[⟨0,83⟩],[⟨0,229⟩]⟩))
(.leaf ⟨[⟨195,352⟩],[],[⟨0,53⟩],[⟨0,192⟩]⟩))
(.angle 4
(.leaf ⟨[⟨123,347⟩],[],[⟨0,66⟩],[⟨0,172⟩]⟩)
(.leaf ⟨[⟨165,328⟩],[],[⟨0,71⟩],[⟨0,173⟩]⟩)))
(.imagPart 4
(.angle 12
(.realPart 28
(.leaf ⟨[⟨0,23⟩],[⟨0,68⟩],[⟨0,86⟩],[⟨0,228⟩]⟩)
(.leaf ⟨[⟨241,319⟩],[⟨0,66⟩],[⟨0,67⟩],[⟨0,202⟩]⟩))
(.imagPart 2
(.leaf ⟨[⟨0,37⟩],[⟨0,95⟩],[⟨0,77⟩],[⟨0,216⟩]⟩)
(.leaf ⟨[⟨0,36⟩],[⟨0,91⟩],[⟨0,81⟩],[⟨0,202⟩]⟩)))
(.realPart 28
(.angle 12
(.leaf ⟨[⟨187,315⟩],[],[⟨0,100⟩],[⟨0,202⟩]⟩)
(.leaf ⟨[⟨231,280⟩],[⟨0,82⟩],[⟨0,103⟩],[⟨0,199⟩]⟩))
(.leaf ⟨[⟨0,16⟩,⟨227,329⟩],[⟨0,54⟩],[⟨0,70⟩],[⟨0,167⟩]⟩))))
(.angle 8
(.leaf ⟨[⟨127,347⟩],[],[⟨0,78⟩],[⟨0,120⟩]⟩)
(.realPart 28
(.leaf ⟨[⟨168,324⟩],[],[⟨0,105⟩],[⟨0,143⟩]⟩)
(.leaf ⟨[⟨168,363⟩],[⟨0,38⟩],[⟨0,72⟩],[⟨0,111⟩]⟩)))))
(.imagPart 24
(.realPart 24
(.leaf ⟨[⟨79,279⟩],[],[⟨0,169⟩],[⟨0,101⟩]⟩)
(.angle 8
(.leaf ⟨[⟨61,365⟩],[],[⟨0,106⟩],[]⟩)
(.leaf ⟨[⟨0,312⟩,⟨312,365⟩],[],[⟨0,79⟩],[]⟩)))
(.realPart 24
(.imagPart 28
(.leaf ⟨[⟨121,263⟩],[],[⟨0,211⟩],[⟨0,75⟩]⟩)
(.angle 8
(.leaf ⟨[⟨160,240⟩],[],[⟨0,251⟩],[⟨0,80⟩]⟩)
(.leaf ⟨[⟨97,263⟩],[],[⟨0,241⟩],[]⟩)))
(.imagPart 28
(.angle 8
(.leaf ⟨[⟨89,358⟩],[],[⟨0,150⟩],[]⟩)
(.leaf ⟨[⟨1,366⟩],[],[⟨0,112⟩],[]⟩))
(.angle 8
(.leaf ⟨[⟨125,346⟩],[],[⟨0,171⟩],[⟨0,28⟩]⟩)
(.leaf ⟨[⟨54,360⟩],[],[⟨20,118⟩],[]⟩)))))))
(.imagPart 16
(.realPart 16
(.imagPart 8
(.angle 24
(.imagPart 4
(.realPart 8
(.angle 20
(.leaf ⟨[],[⟨0,123⟩],[⟨0,76⟩],[⟨0,204⟩]⟩)
(.leaf ⟨[],[⟨0,142⟩],[⟨0,73⟩],[⟨0,185⟩]⟩))
(.leaf ⟨[⟨0,26⟩],[⟨0,117⟩],[⟨0,69⟩],[⟨0,208⟩]⟩))
(.realPart 8
(.angle 20
(.leaf ⟨[⟨0,42⟩],[⟨0,113⟩],[⟨0,89⟩],[⟨0,185⟩]⟩)
(.leaf ⟨[⟨0,56⟩],[⟨0,130⟩],[⟨0,84⟩],[⟨0,169⟩]⟩))
(.leaf ⟨[⟨0,34⟩],[⟨0,110⟩],[⟨0,88⟩],[⟨0,192⟩]⟩)))
(.imagPart 4
(.realPart 8
(.leaf ⟨[⟨0,43⟩],[⟨0,158⟩],[⟨0,57⟩],[⟨0,144⟩]⟩)
(.leaf ⟨[⟨0,43⟩],[⟨0,155⟩],[⟨0,56⟩],[⟨0,172⟩]⟩))
(.realPart 8
(.leaf ⟨[⟨0,60⟩],[⟨0,144⟩],[⟨0,65⟩],[⟨0,134⟩]⟩)
(.leaf ⟨[⟨0,58⟩],[⟨0,144⟩],[⟨0,70⟩],[⟨0,161⟩]⟩))))
(.angle 24
(.imagPart 12
(.angle 20
(.leaf ⟨[⟨0,59⟩],[⟨0,95⟩],[⟨0,102⟩],[⟨0,150⟩]⟩)
(.leaf ⟨[⟨0,77⟩],[⟨0,110⟩],[⟨0,96⟩],[⟨0,140⟩]⟩))
(.angle 20
(.leaf ⟨[⟨0,104⟩],[⟨0,78⟩],[⟨0,140⟩],[⟨0,138⟩]⟩)
(.leaf ⟨[⟨0,105⟩],[⟨0,86⟩],[⟨0,138⟩],[⟨0,131⟩]⟩)))
(.imagPart 12
(.angle 28
(.leaf ⟨[⟨0,92⟩],[⟨0,122⟩],[⟨0,90⟩],[⟨0,131⟩]⟩)
(.leaf ⟨[⟨0,95⟩],[⟨0,129⟩],[⟨0,84⟩],[⟨0,122⟩]⟩))
(.angle 28
(.leaf ⟨[⟨0,106⟩],[⟨0,93⟩],[⟨0,135⟩],[⟨0,123⟩]⟩)
(.leaf ⟨[⟨0,106⟩],[⟨0,99⟩],[⟨0,133⟩],[⟨0,116⟩]⟩)))))
(.imagPart 8
(.angle 24
(.imagPart 4
(.angle 20
(.imagPart 2
(.leaf ⟨[⟨0,36⟩],[⟨0,100⟩],[⟨0,81⟩],[⟨0,215⟩]⟩)
(.leaf ⟨[⟨0,37⟩],[⟨0,97⟩],[⟨0,85⟩],[⟨0,201⟩]⟩))
(.leaf ⟨[⟨0,38⟩],[⟨0,100⟩],[⟨0,75⟩],[⟨0,197⟩]⟩))
(.angle 20
(.imagPart 6
(.leaf ⟨[⟨0,38⟩],[⟨0,94⟩],[⟨0,90⟩],[⟨0,187⟩]⟩)
(.leaf ⟨[⟨0,42⟩],[⟨0,91⟩],[⟨0,95⟩],[⟨0,173⟩]⟩))
(.imagPart 6
(.leaf ⟨[⟨0,46⟩],[⟨0,106⟩],[⟨0,93⟩],[⟨0,185⟩]⟩)
(.leaf ⟨[⟨0,51⟩],[⟨0,104⟩],[⟨0,98⟩],[⟨0,171⟩]⟩))))
(.imagPart 4
(.realPart 24
(.leaf ⟨[⟨0,42⟩],[⟨0,137⟩],[⟨0,61⟩],[⟨0,189⟩]⟩)
(.leaf ⟨[⟨0,46⟩],[⟨0,116⟩],[⟨0,62⟩],[⟨0,185⟩]⟩))
(.angle 28
(.leaf ⟨[⟨0,50⟩],[⟨0,107⟩],[⟨0,86⟩],[⟨0,167⟩]⟩)
(.leaf ⟨[⟨0,57⟩],[⟨0,118⟩],[⟨0,80⟩],[⟨0,159⟩]⟩))))
(.angle 24
(.imagPart 12
(.angle 20
(.realPart 24
(.leaf ⟨[],[⟨0,95⟩],[⟨0,149⟩],[⟨0,187⟩]⟩)
(.leaf ⟨[⟨0,50⟩,⟨209,286⟩],[⟨0,84⟩],[⟨0,92⟩],[⟨0,143⟩]⟩))
(.imagPart 10
(.leaf ⟨[⟨0,60⟩],[⟨0,101⟩],[⟨0,104⟩],[⟨0,156⟩]⟩)
(.leaf ⟨[⟨0,76⟩],[⟨0,99⟩],[⟨0,109⟩],[⟨0,141⟩]⟩)))
(.realPart 24
(.leaf ⟨[⟨104,251⟩],[],[⟨0,169⟩],[⟨0,152⟩]⟩)
(.leaf ⟨[⟨0,81⟩,⟨128,318⟩],[],[⟨0,92⟩],[⟨0,103⟩]⟩)))
(.imagPart 12
(.angle 28
(.leaf ⟨[⟨0,68⟩],[⟨0,102⟩],[⟨0,96⟩],[⟨0,138⟩]⟩)
(.leaf ⟨[⟨0,76⟩],[⟨0,112⟩],[⟨0,96⟩],[⟨0,134⟩]⟩))
(.realPart 24
(.leaf ⟨[⟨0,223⟩],[],[⟨0,170⟩],[⟨0,135⟩]⟩)
(.leaf ⟨[⟨0,119⟩],[⟨0,98⟩],[⟨0,89⟩],[⟨0,95⟩]⟩))))))
(.realPart 16
(.imagPart 24
(.realPart 8
(.realPart 4
(.angle 24
(.leaf ⟨[],[],[⟨0,316⟩],[⟨0,97⟩]⟩)
(.leaf ⟨[],[],[⟨0,346⟩],[⟨0,82⟩]⟩))
(.angle 24
(.leaf ⟨[],[],[⟨0,301⟩],[⟨0,105⟩]⟩)
(.leaf ⟨[],[],[⟨0,323⟩],[⟨0,88⟩]⟩)))
(.angle 24
(.leaf ⟨[⟨0,92⟩],[],[⟨0,250⟩],[⟨0,107⟩]⟩)
(.leaf ⟨[⟨0,136⟩],[],[⟨0,263⟩],[]⟩)))
(.realPart 8
(.angle 24
(.leaf ⟨[],[],[⟨0,336⟩],[⟨0,66⟩]⟩)
(.leaf ⟨[],[],[⟨0,356⟩],[⟨0,53⟩]⟩))
(.angle 24
(.imagPart 28
(.leaf ⟨[⟨57,97⟩],[],[⟨0,296⟩],[⟨0,88⟩]⟩)
(.realPart 12
(.leaf ⟨[],[],[⟨0,345⟩],[⟨0,75⟩]⟩)
(.leaf ⟨[⟨62,203⟩],[],[⟨0,311⟩],[]⟩)))
(.imagPart 28
(.leaf ⟨[⟨0,169⟩],[],[⟨0,296⟩],[]⟩)
(.leaf ⟨[⟨60,129⟩],[],[⟨0,306⟩],[⟨0,45⟩]⟩)))))
(.imagPart 24
(.realPart 24
(.leaf ⟨[⟨0,259⟩],[],[⟨0,132⟩],[⟨0,52⟩]⟩)
(.realPart 28
(.leaf ⟨[⟨0,338⟩],[⟨0,32⟩],[⟨0,57⟩],[]⟩)
(.angle 24
(.leaf ⟨[⟨0,388⟩],[],[⟨0,44⟩],[]⟩)
(.leaf ⟨[⟨0,370⟩],[⟨0,64⟩],[],[]⟩))))
(.realPart 24
(.angle 24
(.leaf ⟨[⟨16,244⟩],[],[⟨0,186⟩],[]⟩)
(.leaf ⟨[⟨0,267⟩],[],[⟨0,137⟩],[]⟩))
(.angle 24
(.realPart 28
(.leaf ⟨[⟨0,356⟩],[],[⟨1,101⟩],[]⟩)
(.leaf ⟨[⟨0,398⟩],[⟨0,16⟩],[],[]⟩))
(.leaf ⟨[⟨0,363⟩],[⟨0,36⟩],[],[]⟩)))))))

theorem row009 : Covered 9 399 root :=
  ⟨tree009,by decide +kernel⟩

end EHP.Certificates.QuinticHalf

namespace EHP.Certificates.QuinticHalf

def tree010 : Tree :=
(.angle 16
(.imagPart 16
(.realPart 16
(.imagPart 8
(.angle 8
(.realPart 8
(.realPart 4
(.angle 4
(.imagPart 4
(.leaf ⟨[],[],[⟨0,109⟩],[⟨0,336⟩]⟩)
(.leaf ⟨[],[],[⟨0,129⟩],[⟨0,311⟩]⟩))
(.imagPart 4
(.leaf ⟨[],[⟨0,50⟩],[⟨0,106⟩],[⟨0,315⟩]⟩)
(.leaf ⟨[],[⟨0,46⟩],[⟨0,126⟩],[⟨0,288⟩]⟩)))
(.angle 4
(.imagPart 4
(.leaf ⟨[],[],[⟨0,111⟩],[⟨0,328⟩]⟩)
(.leaf ⟨[],[],[⟨0,135⟩],[⟨0,304⟩]⟩))
(.imagPart 4
(.leaf ⟨[],[⟨0,50⟩],[⟨0,107⟩],[⟨0,310⟩]⟩)
(.leaf ⟨[],[⟨0,46⟩],[⟨0,131⟩],[⟨0,287⟩]⟩))))
(.imagPart 4
(.angle 4
(.realPart 12
(.leaf ⟨[],[],[⟨0,116⟩],[⟨0,317⟩]⟩)
(.imagPart 2
(.leaf ⟨[],[],[⟨0,128⟩],[⟨0,316⟩]⟩)
(.leaf ⟨[],[],[⟨0,141⟩],[⟨0,305⟩]⟩)))
(.leaf ⟨[],[⟨0,48⟩],[⟨0,108⟩],[⟨0,283⟩]⟩))
(.angle 4
(.imagPart 6
(.leaf ⟨[⟨133,192⟩],[],[⟨0,142⟩],[⟨0,285⟩]⟩)
(.leaf ⟨[],[],[⟨0,157⟩],[⟨0,274⟩]⟩))
(.leaf ⟨[],[⟨0,44⟩],[⟨0,133⟩],[⟨0,261⟩]⟩))))
(.realPart 8
(.imagPart 4
(.angle 12
(.leaf ⟨[],[⟨0,79⟩],[⟨0,92⟩],[⟨0,261⟩]⟩)
(.leaf ⟨[],[⟨0,105⟩],[⟨0,88⟩],[⟨0,238⟩]⟩))
(.angle 12
(.leaf ⟨[⟨0,19⟩],[⟨0,74⟩],[⟨0,109⟩],[⟨0,235⟩]⟩)
(.leaf ⟨[⟨0,33⟩],[⟨0,97⟩],[⟨0,104⟩],[⟨0,215⟩]⟩)))
(.imagPart 4
(.leaf ⟨[⟨0,13⟩],[⟨0,76⟩],[⟨0,93⟩],[⟨0,252⟩]⟩)
(.leaf ⟨[⟨0,14⟩],[⟨0,71⟩],[⟨0,116⟩],[⟨0,232⟩]⟩))))
(.angle 8
(.imagPart 12
(.realPart 8
(.realPart 4
(.angle 4
(.leaf ⟨[],[],[⟨0,161⟩],[⟨0,283⟩]⟩)
(.leaf ⟨[],[⟨0,43⟩],[⟨0,158⟩],[⟨0,260⟩]⟩))
(.angle 4
(.leaf ⟨[],[],[⟨0,173⟩],[⟨0,280⟩]⟩)
(.leaf ⟨[],[],[⟨0,172⟩],[⟨0,262⟩]⟩)))
(.leaf ⟨[⟨140,192⟩],[],[⟨0,162⟩],[⟨0,238⟩]⟩))
(.angle 4
(.leaf ⟨[⟨57,176⟩],[],[⟨0,159⟩],[⟨0,183⟩]⟩)
(.leaf ⟨[⟨68,165⟩],[],[⟨0,159⟩],[⟨0,174⟩]⟩)))
(.imagPart 12
(.realPart 8
(.angle 12
(.leaf ⟨[⟨0,29⟩],[⟨0,68⟩],[⟨0,136⟩],[⟨0,209⟩]⟩)
(.leaf ⟨[⟨0,54⟩],[⟨0,88⟩],[⟨0,131⟩],[⟨0,193⟩]⟩))
(.leaf ⟨[],[⟨0,67⟩],[⟨0,155⟩],[⟨0,212⟩]⟩))
(.angle 12
(.leaf ⟨[⟨0,130⟩],[],[⟨0,159⟩],[⟨0,165⟩]⟩)
(.leaf ⟨[⟨0,133⟩],[],[⟨0,158⟩],[⟨0,157⟩]⟩)))))
(.realPart 24
(.imagPart 8
(.angle 8
(.imagPart 4
(.angle 4
(.imagPart 2
(.leaf ⟨[⟨157,259⟩],[],[⟨0,112⟩],[⟨0,276⟩]⟩)
(.leaf ⟨[⟨133,274⟩],[],[⟨0,121⟩],[⟨0,265⟩]⟩))
(.imagPart 2
(.leaf ⟨[],[⟨0,56⟩],[⟨0,116⟩],[⟨0,273⟩]⟩)
(.leaf ⟨[],[⟨0,54⟩],[⟨0,125⟩],[⟨0,261⟩]⟩)))
(.realPart 20
(.leaf ⟨[⟨170,254⟩],[],[⟨0,140⟩],[⟨0,259⟩]⟩)
(.leaf ⟨[⟨158,304⟩],[],[⟨0,124⟩],[⟨0,236⟩]⟩)))
(.imagPart 4
(.leaf ⟨[⟨0,15⟩],[⟨0,68⟩],[⟨0,103⟩],[⟨0,247⟩]⟩)
(.leaf ⟨[⟨0,16⟩],[⟨0,64⟩],[⟨0,125⟩],[⟨0,224⟩]⟩)))
(.realPart 20
(.angle 8
(.leaf ⟨[⟨121,284⟩],[],[⟨0,167⟩],[⟨0,214⟩]⟩)
(.leaf ⟨[⟨169,250⟩],[],[⟨0,169⟩],[⟨0,196⟩]⟩))
(.leaf ⟨[⟨175,292⟩],[],[⟨0,136⟩],[⟨0,177⟩]⟩)))
(.imagPart 8
(.angle 8
(.imagPart 4
(.realPart 28
(.leaf ⟨[⟨200,318⟩],[],[⟨0,88⟩],[⟨0,233⟩]⟩)
(.leaf ⟨[⟨188,365⟩],[],[⟨0,66⟩],[⟨0,203⟩]⟩))
(.leaf ⟨[⟨161,340⟩],[],[⟨0,78⟩],[⟨0,179⟩]⟩))
(.imagPart 4
(.angle 12
(.realPart 28
(.imagPart 2
(.leaf ⟨[⟨215,306⟩],[],[⟨0,103⟩],[⟨0,247⟩]⟩)
(.leaf ⟨[⟨186,325⟩],[],[⟨0,111⟩],[⟨0,235⟩]⟩))
(.leaf ⟨[⟨226,339⟩],[⟨0,69⟩],[⟨0,79⟩],[⟨0,211⟩]⟩))
(.imagPart 2
(.leaf ⟨[⟨0,38⟩],[⟨0,99⟩],[⟨0,89⟩],[⟨0,223⟩]⟩)
(.leaf ⟨[⟨0,37⟩],[⟨0,95⟩],[⟨0,94⟩],[⟨0,210⟩]⟩)))
(.realPart 28
(.leaf ⟨[⟨231,293⟩],[⟨0,61⟩],[⟨0,106⟩],[⟨0,203⟩]⟩)
(.leaf ⟨[⟨216,345⟩],[⟨0,57⟩],[⟨0,83⟩],[⟨0,177⟩]⟩))))
(.angle 8
(.leaf ⟨[⟨122,358⟩],[],[⟨0,94⟩],[⟨0,135⟩]⟩)
(.realPart 28
(.leaf ⟨[⟨161,336⟩],[],[⟨0,119⟩],[⟨0,154⟩]⟩)
(.leaf ⟨[⟨162,373⟩],[⟨0,42⟩],[⟨0,88⟩],[⟨0,125⟩]⟩))))))
(.realPart 16
(.realPart 8
(.imagPart 24
(.realPart 4
(.angle 8
(.realPart 2
(.leaf ⟨[],[],[⟨0,295⟩],[⟨0,154⟩]⟩)
(.leaf ⟨[],[],[⟨0,291⟩],[⟨0,158⟩]⟩))
(.imagPart 20
(.leaf ⟨[],[],[⟨0,297⟩],[⟨0,160⟩]⟩)
(.leaf ⟨[],[],[⟨0,328⟩],[⟨0,130⟩]⟩)))
(.imagPart 20
(.leaf ⟨[],[],[⟨0,260⟩],[⟨0,170⟩]⟩)
(.angle 8
(.leaf ⟨[],[],[⟨0,294⟩],[⟨0,157⟩]⟩)
(.leaf ⟨[],[],[⟨0,315⟩],[⟨0,139⟩]⟩))))
(.realPart 4
(.angle 8
(.imagPart 28
(.leaf ⟨[],[],[⟨0,328⟩],[⟨0,119⟩]⟩)
(.leaf ⟨[],[],[⟨0,353⟩],[⟨0,100⟩]⟩))
(.leaf ⟨[],[],[⟨0,354⟩],[⟨0,86⟩]⟩))
(.imagPart 28
(.angle 8
(.leaf ⟨[],[],[⟨0,318⟩],[⟨0,126⟩]⟩)
(.leaf ⟨[],[],[⟨0,339⟩],[⟨0,115⟩]⟩))
(.angle 8
(.leaf ⟨[],[],[⟨0,341⟩],[⟨0,105⟩]⟩)
(.leaf ⟨[],[],[⟨0,361⟩],[⟨0,97⟩]⟩)))))
(.imagPart 24
(.realPart 12
(.imagPart 20
(.leaf ⟨[],[],[⟨0,254⟩],[⟨0,178⟩]⟩)
(.angle 8
(.leaf ⟨[],[],[⟨0,283⟩],[⟨0,166⟩]⟩)
(.leaf ⟨[⟨1,197⟩],[],[⟨0,300⟩],[]⟩)))
(.leaf ⟨[⟨104,236⟩],[],[⟨0,242⟩],[⟨0,143⟩]⟩))
(.imagPart 28
(.angle 8
(.angle 4
(.leaf ⟨[⟨131,176⟩],[],[⟨0,284⟩],[⟨0,136⟩]⟩)
(.leaf ⟨[⟨116,175⟩],[],[⟨0,293⟩],[⟨0,131⟩]⟩))
(.angle 12
(.leaf ⟨[⟨63,181⟩],[],[⟨0,300⟩],[⟨0,126⟩]⟩)
(.leaf ⟨[⟨6,189⟩],[],[⟨0,307⟩],[]⟩)))
(.angle 8
(.imagPart 30
(.angle 4
(.leaf ⟨[],[],[⟨0,307⟩],[⟨0,129⟩]⟩)
(.leaf ⟨[],[],[⟨0,315⟩],[⟨0,125⟩]⟩))
(.leaf ⟨[],[],[⟨0,317⟩],[⟨0,112⟩]⟩))
(.imagPart 30
(.leaf ⟨[],[],[⟨0,320⟩],[⟨0,111⟩]⟩)
(.leaf ⟨[],[],[⟨0,329⟩],[⟨0,100⟩]⟩))))))
(.imagPart 24
(.realPart 24
(.leaf ⟨[⟨74,292⟩],[],[⟨0,182⟩],[⟨0,112⟩]⟩)
(.leaf ⟨[⟨68,369⟩],[],[⟨0,95⟩],[⟨0,51⟩]⟩))
(.realPart 24
(.imagPart 28
(.leaf ⟨[⟨113,279⟩],[],[⟨0,222⟩],[⟨0,87⟩]⟩)
(.angle 8
(.leaf ⟨[⟨142,265⟩],[],[⟨0,260⟩],[⟨0,91⟩]⟩)
(.leaf ⟨[⟨80,280⟩],[],[⟨0,252⟩],[]⟩)))
(.angle 8
(.imagPart 28
(.leaf ⟨[⟨85,368⟩],[],[⟨0,167⟩],[]⟩)
(.leaf ⟨[⟨118,357⟩],[],[⟨0,187⟩],[⟨0,43⟩]⟩))
(.imagPart 28
(.leaf ⟨[⟨0,375⟩],[],[⟨0,139⟩],[]⟩)
(.leaf ⟨[⟨42,370⟩],[],[⟨0,150⟩],[]⟩)))))))
(.imagPart 16
(.realPart 16
(.imagPart 8
(.angle 24
(.imagPart 4
(.realPart 8
(.angle 20
(.leaf ⟨[⟨0,35⟩],[⟨0,127⟩],[⟨0,84⟩],[⟨0,216⟩]⟩)
(.leaf ⟨[⟨0,47⟩],[⟨0,146⟩],[⟨0,79⟩],[⟨0,197⟩]⟩))
(.leaf ⟨[⟨0,29⟩],[⟨0,122⟩],[⟨0,78⟩],[⟨0,217⟩]⟩))
(.realPart 8
(.angle 20
(.leaf ⟨[⟨0,48⟩],[⟨0,117⟩],[⟨0,99⟩],[⟨0,197⟩]⟩)
(.leaf ⟨[⟨0,64⟩],[⟨0,134⟩],[⟨0,93⟩],[⟨0,180⟩]⟩))
(.leaf ⟨[⟨0,38⟩],[⟨0,114⟩],[⟨0,99⟩],[⟨0,201⟩]⟩)))
(.imagPart 4
(.realPart 8
(.angle 28
(.leaf ⟨[⟨0,58⟩],[⟨0,163⟩],[⟨0,74⟩],[⟨0,179⟩]⟩)
(.leaf ⟨[⟨0,69⟩],[⟨0,178⟩],[⟨0,69⟩],[⟨0,162⟩]⟩))
(.leaf ⟨[⟨0,48⟩],[⟨0,160⟩],[⟨0,62⟩],[⟨0,180⟩]⟩))
(.angle 28
(.leaf ⟨[⟨0,68⟩],[⟨0,139⟩],[⟨0,78⟩],[⟨0,149⟩]⟩)
(.leaf ⟨[⟨0,80⟩],[⟨0,152⟩],[⟨0,71⟩],[⟨0,138⟩]⟩))))
(.angle 24
(.imagPart 12
(.angle 20
(.leaf ⟨[⟨0,70⟩],[⟨0,100⟩],[⟨0,115⟩],[⟨0,161⟩]⟩)
(.leaf ⟨[⟨0,91⟩],[⟨0,115⟩],[⟨0,109⟩],[⟨0,151⟩]⟩))
(.leaf ⟨[⟨0,84⟩],[⟨0,77⟩],[⟨0,143⟩],[⟨0,138⟩]⟩))
(.imagPart 12
(.angle 28
(.leaf ⟨[⟨0,107⟩],[⟨0,127⟩],[⟨0,102⟩],[⟨0,141⟩]⟩)
(.leaf ⟨[⟨0,110⟩],[⟨0,135⟩],[⟨0,95⟩],[⟨0,131⟩]⟩))
(.leaf ⟨[⟨0,100⟩],[⟨0,94⟩],[⟨0,134⟩],[⟨0,120⟩]⟩))))
(.imagPart 8
(.angle 24
(.imagPart 4
(.angle 20
(.imagPart 2
(.leaf ⟨[⟨0,39⟩],[⟨0,106⟩],[⟨0,93⟩],[⟨0,221⟩]⟩)
(.leaf ⟨[⟨0,40⟩],[⟨0,103⟩],[⟨0,98⟩],[⟨0,208⟩]⟩))
(.leaf ⟨[⟨0,41⟩],[⟨0,107⟩],[⟨0,86⟩],[⟨0,204⟩]⟩))
(.angle 20
(.imagPart 6
(.leaf ⟨[⟨0,42⟩],[⟨0,100⟩],[⟨0,103⟩],[⟨0,195⟩]⟩)
(.leaf ⟨[⟨0,47⟩],[⟨0,97⟩],[⟨0,109⟩],[⟨0,181⟩]⟩))
(.imagPart 6
(.leaf ⟨[⟨0,51⟩],[⟨0,113⟩],[⟨0,106⟩],[⟨0,192⟩]⟩)
(.leaf ⟨[⟨0,57⟩],[⟨0,110⟩],[⟨0,112⟩],[⟨0,178⟩]⟩))))
(.imagPart 4
(.realPart 24
(.leaf ⟨[⟨0,47⟩],[⟨0,144⟩],[⟨0,69⟩],[⟨0,194⟩]⟩)
(.leaf ⟨[⟨0,49⟩],[⟨0,124⟩],[⟨0,70⟩],[⟨0,190⟩]⟩))
(.angle 28
(.leaf ⟨[⟨0,56⟩],[⟨0,114⟩],[⟨0,98⟩],[⟨0,174⟩]⟩)
(.leaf ⟨[⟨0,64⟩],[⟨0,126⟩],[⟨0,92⟩],[⟨0,165⟩]⟩))))
(.angle 24
(.imagPart 12
(.angle 20
(.realPart 24
(.leaf ⟨[],[⟨0,100⟩],[⟨0,163⟩],[⟨0,195⟩]⟩)
(.leaf ⟨[⟨189,307⟩],[⟨0,90⟩],[⟨0,107⟩],[⟨0,153⟩]⟩))
(.imagPart 10
(.leaf ⟨[⟨0,68⟩],[⟨0,108⟩],[⟨0,118⟩],[⟨0,165⟩]⟩)
(.leaf ⟨[⟨0,90⟩],[⟨0,105⟩],[⟨0,125⟩],[⟨0,150⟩]⟩)))
(.realPart 24
(.leaf ⟨[⟨0,266⟩],[],[⟨0,183⟩],[]⟩)
(.leaf ⟨[⟨104,330⟩],[],[⟨0,109⟩],[⟨0,115⟩]⟩)))
(.imagPart 12
(.angle 28
(.leaf ⟨[⟨0,77⟩],[⟨0,110⟩],[⟨0,110⟩],[⟨0,146⟩]⟩)
(.leaf ⟨[⟨0,87⟩],[⟨0,120⟩],[⟨0,111⟩],[⟨0,141⟩]⟩))
(.leaf ⟨[⟨0,120⟩],[⟨0,101⟩],[⟨0,106⟩],[⟨0,106⟩]⟩)))))
(.realPart 16
(.imagPart 24
(.realPart 8
(.realPart 4
(.angle 24
(.leaf ⟨[],[],[⟨0,327⟩],[⟨0,107⟩]⟩)
(.leaf ⟨[],[],[⟨0,355⟩],[⟨0,90⟩]⟩))
(.angle 24
(.leaf ⟨[⟨0,47⟩],[],[⟨0,311⟩],[⟨0,115⟩]⟩)
(.leaf ⟨[⟨0,90⟩],[],[⟨0,332⟩],[⟨0,96⟩]⟩)))
(.angle 24
(.leaf ⟨[⟨0,141⟩],[],[⟨0,261⟩],[⟨0,117⟩]⟩)
(.leaf ⟨[⟨0,162⟩],[],[⟨0,274⟩],[]⟩)))
(.realPart 8
(.angle 24
(.imagPart 28
(.leaf ⟨[],[],[⟨0,345⟩],[⟨0,94⟩]⟩)
(.leaf ⟨[],[],[⟨0,369⟩],[⟨0,79⟩]⟩))
(.imagPart 28
(.leaf ⟨[],[],[⟨0,364⟩],[⟨0,78⟩]⟩)
(.leaf ⟨[],[],[⟨0,384⟩],[⟨0,66⟩]⟩)))
(.angle 24
(.imagPart 28
(.leaf ⟨[⟨10,164⟩],[],[⟨0,305⟩],[]⟩)
(.angle 20
(.leaf ⟨[⟨58,157⟩],[],[⟨0,326⟩],[⟨0,89⟩]⟩)
(.leaf ⟨[⟨21,185⟩],[],[⟨0,326⟩],[]⟩)))
(.imagPart 28
(.leaf ⟨[⟨0,193⟩],[],[⟨0,306⟩],[]⟩)
(.leaf ⟨[⟨21,175⟩],[],[⟨0,315⟩],[]⟩)))))
(.imagPart 24
(.angle 24
(.leaf ⟨[⟨0,281⟩],[⟨0,41⟩],[⟨0,78⟩],[⟨0,35⟩]⟩)
(.realPart 24
(.leaf ⟨[⟨0,284⟩],[],[⟨0,177⟩],[]⟩)
(.leaf ⟨[⟨0,338⟩],[⟨0,68⟩],[⟨0,48⟩],[]⟩)))
(.realPart 24
(.angle 24
(.leaf ⟨[⟨0,265⟩],[],[⟨0,204⟩],[]⟩)
(.leaf ⟨[⟨0,282⟩],[],[⟨0,167⟩],[]⟩))
(.angle 24
(.realPart 28
(.leaf ⟨[⟨0,366⟩],[],[⟨0,136⟩],[]⟩)
(.angle 20
(.leaf ⟨[⟨0,409⟩],[],[⟨3,90⟩],[]⟩)
(.leaf ⟨[⟨0,412⟩],[⟨0,38⟩],[],[]⟩)))
(.imagPart 28
(.leaf ⟨[⟨0,378⟩],[⟨0,60⟩],[],[]⟩)
(.realPart 28
(.leaf ⟨[⟨0,385⟩],[],[⟨35,122⟩],[]⟩)
(.leaf ⟨[⟨0,419⟩],[⟨0,47⟩],[],[]⟩)))))))))

theorem row010 : Covered 10 429 root :=
  ⟨tree010,by decide +kernel⟩

end EHP.Certificates.QuinticHalf

namespace EHP.Certificates.QuinticHalf

def tree011 : Tree :=
(.angle 16
(.imagPart 16
(.realPart 16
(.imagPart 8
(.angle 8
(.realPart 8
(.angle 4
(.realPart 4
(.imagPart 4
(.leaf ⟨[],[],[⟨0,119⟩],[⟨0,343⟩]⟩)
(.leaf ⟨[],[],[⟨0,142⟩],[⟨0,319⟩]⟩))
(.imagPart 4
(.leaf ⟨[],[],[⟨0,122⟩],[⟨0,334⟩]⟩)
(.leaf ⟨[],[],[⟨0,149⟩],[⟨0,312⟩]⟩)))
(.imagPart 4
(.leaf ⟨[⟨0,8⟩],[⟨0,51⟩],[⟨0,106⟩],[⟨0,292⟩]⟩)
(.realPart 4
(.leaf ⟨[],[⟨0,48⟩],[⟨0,138⟩],[⟨0,297⟩]⟩)
(.leaf ⟨[],[⟨0,48⟩],[⟨0,145⟩],[⟨0,294⟩]⟩))))
(.imagPart 4
(.angle 4
(.imagPart 2
(.angle 2
(.leaf ⟨[⟨140,191⟩],[],[⟨0,133⟩],[⟨0,319⟩]⟩)
(.leaf ⟨[],[⟨0,41⟩],[⟨0,132⟩],[⟨0,314⟩]⟩))
(.leaf ⟨[⟨157,187⟩],[],[⟨0,142⟩],[⟨0,303⟩]⟩))
(.leaf ⟨[],[⟨0,50⟩],[⟨0,120⟩],[⟨0,290⟩]⟩))
(.angle 4
(.leaf ⟨[⟨154,186⟩],[],[⟨0,150⟩],[⟨0,281⟩]⟩)
(.leaf ⟨[],[⟨0,46⟩],[⟨0,147⟩],[⟨0,268⟩]⟩))))
(.realPart 8
(.imagPart 4
(.angle 12
(.leaf ⟨[⟨0,17⟩],[⟨0,82⟩],[⟨0,101⟩],[⟨0,270⟩]⟩)
(.leaf ⟨[⟨0,27⟩],[⟨0,108⟩],[⟨0,97⟩],[⟨0,248⟩]⟩))
(.angle 12
(.leaf ⟨[⟨0,21⟩],[⟨0,77⟩],[⟨0,120⟩],[⟨0,246⟩]⟩)
(.leaf ⟨[⟨0,37⟩],[⟨0,101⟩],[⟨0,115⟩],[⟨0,226⟩]⟩)))
(.imagPart 4
(.leaf ⟨[⟨0,14⟩],[⟨0,79⟩],[⟨0,103⟩],[⟨0,259⟩]⟩)
(.leaf ⟨[⟨0,16⟩],[⟨0,74⟩],[⟨0,129⟩],[⟨0,239⟩]⟩))))
(.angle 8
(.realPart 8
(.imagPart 12
(.realPart 4
(.angle 4
(.leaf ⟨[],[],[⟨0,178⟩],[⟨0,293⟩]⟩)
(.leaf ⟨[],[⟨0,45⟩],[⟨0,176⟩],[⟨0,271⟩]⟩))
(.angle 4
(.leaf ⟨[],[],[⟨0,190⟩],[⟨0,288⟩]⟩)
(.leaf ⟨[],[],[⟨0,191⟩],[⟨0,271⟩]⟩)))
(.leaf ⟨[⟨81,178⟩],[],[⟨0,192⟩],[⟨0,212⟩]⟩))
(.leaf ⟨[⟨140,205⟩],[],[⟨0,172⟩],[⟨0,222⟩]⟩))
(.imagPart 12
(.realPart 8
(.angle 12
(.leaf ⟨[⟨0,33⟩],[⟨0,70⟩],[⟨0,152⟩],[⟨0,222⟩]⟩)
(.leaf ⟨[⟨0,64⟩],[⟨0,91⟩],[⟨0,147⟩],[⟨0,205⟩]⟩))
(.leaf ⟨[],[⟨0,69⟩],[⟨0,170⟩],[⟨0,220⟩]⟩))
(.angle 12
(.leaf ⟨[⟨0,170⟩],[],[⟨0,174⟩],[⟨0,177⟩]⟩)
(.leaf ⟨[⟨0,156⟩],[],[⟨0,174⟩],[⟨0,168⟩]⟩)))))
(.realPart 24
(.imagPart 8
(.angle 8
(.imagPart 4
(.angle 4
(.leaf ⟨[⟨176,254⟩],[],[⟨0,119⟩],[⟨0,273⟩]⟩)
(.realPart 20
(.leaf ⟨[],[⟨0,51⟩],[⟨0,133⟩],[⟨0,288⟩]⟩)
(.leaf ⟨[⟨201,284⟩],[],[⟨0,122⟩],[⟨0,268⟩]⟩)))
(.leaf ⟨[⟨174,262⟩],[],[⟨0,136⟩],[⟨0,244⟩]⟩))
(.imagPart 4
(.leaf ⟨[⟨0,16⟩],[⟨0,71⟩],[⟨0,114⟩],[⟨0,253⟩]⟩)
(.imagPart 6
(.leaf ⟨[],[⟨0,77⟩],[⟨0,144⟩],[⟨0,243⟩]⟩)
(.leaf ⟨[],[⟨0,74⟩],[⟨0,156⟩],[⟨0,231⟩]⟩))))
(.angle 8
(.leaf ⟨[⟨123,293⟩],[],[⟨0,159⟩],[⟨0,201⟩]⟩)
(.leaf ⟨[⟨186,247⟩],[⟨0,51⟩],[⟨0,158⟩],[⟨0,186⟩]⟩)))
(.imagPart 8
(.angle 8
(.imagPart 4
(.angle 4
(.leaf ⟨[⟨148,353⟩],[],[⟨0,80⟩],[⟨0,219⟩]⟩)
(.leaf ⟨[⟨200,325⟩],[⟨0,44⟩],[⟨0,86⟩],[⟨0,220⟩]⟩))
(.leaf ⟨[⟨156,352⟩],[],[⟨0,91⟩],[⟨0,190⟩]⟩))
(.imagPart 4
(.angle 12
(.realPart 28
(.leaf ⟨[⟨234,300⟩],[⟨0,74⟩],[⟨0,109⟩],[⟨0,242⟩]⟩)
(.leaf ⟨[⟨216,353⟩],[⟨0,72⟩],[⟨0,91⟩],[⟨0,219⟩]⟩))
(.realPart 28
(.leaf ⟨[⟨0,35⟩],[⟨0,97⟩],[⟨0,111⟩],[⟨0,238⟩]⟩)
(.leaf ⟨[⟨0,37⟩,⟨276,304⟩],[⟨0,93⟩],[⟨0,95⟩],[⟨0,218⟩]⟩)))
(.realPart 28
(.leaf ⟨[⟨215,314⟩],[⟨0,64⟩],[⟨0,118⟩],[⟨0,211⟩]⟩)
(.leaf ⟨[⟨208,357⟩],[⟨0,60⟩],[⟨0,95⟩],[⟨0,187⟩]⟩))))
(.angle 8
(.leaf ⟨[⟨119,368⟩],[],[⟨0,108⟩],[⟨0,148⟩]⟩)
(.leaf ⟨[⟨0,21⟩,⟨173,336⟩],[⟨0,45⟩],[⟨0,103⟩],[⟨0,137⟩]⟩)))))
(.realPart 16
(.realPart 8
(.imagPart 24
(.realPart 4
(.angle 8
(.realPart 2
(.leaf ⟨[],[],[⟨0,304⟩],[⟨0,168⟩]⟩)
(.leaf ⟨[],[],[⟨0,300⟩],[⟨0,172⟩]⟩))
(.imagPart 20
(.leaf ⟨[],[],[⟨0,308⟩],[⟨0,173⟩]⟩)
(.leaf ⟨[],[],[⟨0,337⟩],[⟨0,141⟩]⟩)))
(.imagPart 20
(.leaf ⟨[⟨97,176⟩],[],[⟨0,270⟩],[⟨0,181⟩]⟩)
(.angle 8
(.leaf ⟨[],[],[⟨0,302⟩],[⟨0,171⟩]⟩)
(.leaf ⟨[],[],[⟨0,323⟩],[⟨0,151⟩]⟩))))
(.realPart 4
(.angle 8
(.imagPart 28
(.leaf ⟨[],[],[⟨0,336⟩],[⟨0,131⟩]⟩)
(.leaf ⟨[],[],[⟨0,359⟩],[⟨0,110⟩]⟩))
(.leaf ⟨[],[],[⟨0,361⟩],[⟨0,95⟩]⟩))
(.imagPart 28
(.angle 8
(.leaf ⟨[],[],[⟨0,325⟩],[⟨0,139⟩]⟩)
(.leaf ⟨[],[],[⟨0,346⟩],[⟨0,125⟩]⟩))
(.angle 8
(.leaf ⟨[],[],[⟨0,347⟩],[⟨0,116⟩]⟩)
(.leaf ⟨[],[],[⟨0,367⟩],[⟨0,106⟩]⟩)))))
(.imagPart 24
(.angle 8
(.leaf ⟨[⟨88,222⟩],[],[⟨0,245⟩],[⟨0,165⟩]⟩)
(.leaf ⟨[⟨93,190⟩],[],[⟨0,258⟩],[⟨0,146⟩]⟩))
(.imagPart 28
(.realPart 12
(.angle 8
(.leaf ⟨[],[],[⟨0,313⟩],[⟨0,146⟩]⟩)
(.leaf ⟨[],[],[⟨0,329⟩],[⟨0,131⟩]⟩))
(.leaf ⟨[⟨159,216⟩],[],[⟨0,293⟩],[⟨0,128⟩]⟩))
(.angle 8
(.realPart 12
(.leaf ⟨[],[],[⟨0,334⟩],[⟨0,122⟩]⟩)
(.imagPart 30
(.leaf ⟨[],[],[⟨0,319⟩],[⟨0,142⟩]⟩)
(.leaf ⟨[],[],[⟨0,329⟩],[⟨0,131⟩]⟩)))
(.realPart 12
(.leaf ⟨[],[],[⟨0,350⟩],[⟨0,110⟩]⟩)
(.leaf ⟨[⟨120,224⟩],[],[⟨0,326⟩],[⟨0,106⟩]⟩))))))
(.imagPart 24
(.realPart 24
(.leaf ⟨[⟨70,304⟩],[],[⟨0,193⟩],[⟨0,123⟩]⟩)
(.leaf ⟨[⟨65,377⟩],[],[⟨0,114⟩],[⟨0,68⟩]⟩))
(.imagPart 28
(.angle 8
(.leaf ⟨[⟨89,302⟩],[],[⟨0,181⟩],[⟨0,73⟩]⟩)
(.leaf ⟨[⟨3,306⟩],[],[⟨0,159⟩],[]⟩))
(.realPart 24
(.angle 8
(.leaf ⟨[⟨130,283⟩],[],[⟨0,268⟩],[⟨0,101⟩]⟩)
(.leaf ⟨[⟨65,295⟩],[],[⟨0,262⟩],[]⟩))
(.angle 8
(.leaf ⟨[⟨113,368⟩],[],[⟨0,200⟩],[]⟩)
(.leaf ⟨[⟨32,379⟩],[],[⟨0,171⟩],[]⟩)))))))
(.realPart 16
(.imagPart 16
(.imagPart 8
(.angle 24
(.imagPart 4
(.realPart 8
(.angle 20
(.leaf ⟨[⟨0,39⟩],[⟨0,130⟩],[⟨0,92⟩],[⟨0,227⟩]⟩)
(.leaf ⟨[⟨0,52⟩],[⟨0,150⟩],[⟨0,87⟩],[⟨0,207⟩]⟩))
(.leaf ⟨[⟨0,32⟩],[⟨0,126⟩],[⟨0,86⟩],[⟨0,224⟩]⟩))
(.angle 20
(.realPart 8
(.leaf ⟨[⟨0,54⟩],[⟨0,121⟩],[⟨0,109⟩],[⟨0,208⟩]⟩)
(.leaf ⟨[],[⟨0,119⟩],[⟨0,129⟩],[⟨0,225⟩]⟩))
(.leaf ⟨[⟨0,63⟩],[⟨0,129⟩],[⟨0,94⟩],[⟨0,172⟩]⟩)))
(.imagPart 4
(.angle 28
(.realPart 8
(.leaf ⟨[⟨0,65⟩],[⟨0,168⟩],[⟨0,81⟩],[⟨0,188⟩]⟩)
(.leaf ⟨[],[⟨0,166⟩],[⟨0,84⟩],[⟨0,209⟩]⟩))
(.leaf ⟨[⟨0,68⟩],[⟨0,170⟩],[⟨0,65⟩],[⟨0,154⟩]⟩))
(.angle 28
(.leaf ⟨[⟨0,78⟩],[⟨0,144⟩],[⟨0,87⟩],[⟨0,159⟩]⟩)
(.leaf ⟨[⟨0,91⟩],[⟨0,158⟩],[⟨0,79⟩],[⟨0,146⟩]⟩))))
(.angle 24
(.imagPart 12
(.angle 20
(.leaf ⟨[⟨0,82⟩],[⟨0,104⟩],[⟨0,128⟩],[⟨0,171⟩]⟩)
(.leaf ⟨[⟨0,107⟩],[⟨0,119⟩],[⟨0,122⟩],[⟨0,160⟩]⟩))
(.leaf ⟨[⟨0,103⟩],[⟨0,82⟩],[⟨0,160⟩],[⟨0,147⟩]⟩))
(.imagPart 12
(.leaf ⟨[⟨0,97⟩],[⟨0,128⟩],[⟨0,97⟩],[⟨0,135⟩]⟩)
(.leaf ⟨[⟨0,116⟩],[⟨0,101⟩],[⟨0,153⟩],[⟨0,128⟩]⟩))))
(.realPart 8
(.imagPart 24
(.angle 24
(.angle 20
(.leaf ⟨[⟨0,65⟩],[],[⟨0,297⟩],[⟨0,125⟩]⟩)
(.leaf ⟨[⟨0,77⟩],[],[⟨0,311⟩],[⟨0,118⟩]⟩))
(.leaf ⟨[⟨0,49⟩],[],[⟨0,322⟩],[⟨0,96⟩]⟩))
(.angle 24
(.imagPart 28
(.leaf ⟨[],[],[⟨0,353⟩],[⟨0,103⟩]⟩)
(.leaf ⟨[],[],[⟨0,375⟩],[⟨0,87⟩]⟩))
(.imagPart 28
(.leaf ⟨[],[],[⟨0,371⟩],[⟨0,86⟩]⟩)
(.leaf ⟨[],[],[⟨0,391⟩],[⟨0,72⟩]⟩))))
(.imagPart 24
(.leaf ⟨[⟨0,81⟩],[⟨0,15⟩],[⟨0,260⟩],[⟨0,98⟩]⟩)
(.angle 24
(.realPart 12
(.imagPart 28
(.leaf ⟨[⟨0,194⟩],[],[⟨0,343⟩],[]⟩)
(.angle 20
(.leaf ⟨[⟨26,195⟩],[],[⟨0,363⟩],[]⟩)
(.leaf ⟨[⟨2,210⟩],[],[⟨0,365⟩],[]⟩)))
(.leaf ⟨[⟨27,184⟩],[],[⟨0,307⟩],[]⟩))
(.leaf ⟨[⟨0,129⟩],[],[⟨0,303⟩],[⟨0,58⟩]⟩)))))
(.imagPart 16
(.imagPart 8
(.angle 24
(.imagPart 4
(.angle 20
(.imagPart 2
(.leaf ⟨[⟨0,41⟩],[⟨0,111⟩],[⟨0,104⟩],[⟨0,228⟩]⟩)
(.leaf ⟨[⟨0,43⟩],[⟨0,108⟩],[⟨0,110⟩],[⟨0,215⟩]⟩))
(.leaf ⟨[⟨0,45⟩],[⟨0,113⟩],[⟨0,97⟩],[⟨0,210⟩]⟩))
(.angle 20
(.imagPart 6
(.leaf ⟨[⟨0,46⟩],[⟨0,105⟩],[⟨0,116⟩],[⟨0,202⟩]⟩)
(.leaf ⟨[⟨0,52⟩],[⟨0,102⟩],[⟨0,122⟩],[⟨0,189⟩]⟩))
(.leaf ⟨[⟨0,53⟩],[⟨0,109⟩],[⟨0,110⟩],[⟨0,185⟩]⟩)))
(.imagPart 4
(.angle 28
(.leaf ⟨[⟨0,52⟩],[⟨0,127⟩],[⟨0,87⟩],[⟨0,197⟩]⟩)
(.leaf ⟨[⟨0,59⟩],[⟨0,141⟩],[⟨0,77⟩],[⟨0,184⟩]⟩))
(.angle 28
(.leaf ⟨[⟨0,63⟩],[⟨0,121⟩],[⟨0,110⟩],[⟨0,180⟩]⟩)
(.leaf ⟨[⟨0,71⟩],[⟨0,134⟩],[⟨0,104⟩],[⟨0,171⟩]⟩))))
(.angle 24
(.imagPart 12
(.angle 20
(.realPart 24
(.leaf ⟨[],[⟨0,105⟩],[⟨0,177⟩],[⟨0,202⟩]⟩)
(.leaf ⟨[⟨174,323⟩],[⟨0,96⟩],[⟨0,121⟩],[⟨0,163⟩]⟩))
(.leaf ⟨[⟨0,75⟩],[⟨0,104⟩],[⟨0,123⟩],[⟨0,159⟩]⟩))
(.leaf ⟨[⟨0,104⟩,⟨156,221⟩],[⟨0,84⟩],[⟨0,125⟩],[⟨0,126⟩]⟩))
(.imagPart 12
(.angle 28
(.leaf ⟨[⟨0,87⟩],[⟨0,117⟩],[⟨0,124⟩],[⟨0,154⟩]⟩)
(.leaf ⟨[⟨0,98⟩],[⟨0,128⟩],[⟨0,125⟩],[⟨0,148⟩]⟩))
(.leaf ⟨[⟨0,145⟩],[⟨0,108⟩],[⟨0,122⟩],[⟨0,115⟩]⟩))))
(.imagPart 24
(.angle 24
(.leaf ⟨[⟨0,293⟩],[⟨0,46⟩],[⟨0,102⟩],[⟨0,51⟩]⟩)
(.realPart 24
(.leaf ⟨[⟨0,294⟩],[],[⟨0,194⟩],[]⟩)
(.leaf ⟨[⟨0,347⟩],[⟨0,74⟩],[⟨0,78⟩],[]⟩)))
(.realPart 24
(.angle 24
(.leaf ⟨[⟨0,281⟩],[],[⟨0,219⟩],[]⟩)
(.leaf ⟨[⟨0,294⟩],[],[⟨0,190⟩],[]⟩))
(.angle 24
(.angle 20
(.leaf ⟨[⟨0,380⟩],[],[⟨0,126⟩],[]⟩)
(.leaf ⟨[⟨0,383⟩],[],[⟨0,96⟩],[]⟩))
(.realPart 28
(.leaf ⟨[⟨0,379⟩],[],[⟨5,97⟩],[]⟩)
(.leaf ⟨[⟨0,414⟩],[⟨0,50⟩],[],[]⟩))))))))

theorem row011 : Covered 11 454 root :=
  ⟨tree011,by decide +kernel⟩

end EHP.Certificates.QuinticHalf

open Set MeasureTheory EHP EHP.Certificates.QuinticHalf
open scoped ENNReal
theorem OMA.solution : OMA.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H3_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1.H3 := by
  intro i hlo hhi α θ f r hf hr hb
  have hb' : r ∈ Icc (Real.sin (EHP.Certificates.QuinticQuarter.edge i)) (Real.sin (EHP.Certificates.QuinticQuarter.edge (i+1))) := by simpa [EHP.Certificates.QuinticQuarter.edge] using hb
  have heven (θ h : ℝ) : cubicEvenSlice 5 α f θ h =
      4/27*f^3*Real.sin (5*θ+α)*Real.sin (3*θ+α)^3 +
        h^2*f^2*(Real.sin (2*θ)^2-4/3*Real.sin (3*θ+α)^2) +
        4*h^4*f*Real.cos (2*θ)-4*h^6 := by
    unfold cubicEvenSlice
    norm_num
    ring
  have row : Covered i (units i) root := by
    interval_cases i
    · exact row008
    · exact row009
    · exact row010
    · exact row011
  have h := row.paired_width (show i < 64 by omega) α θ f r hf hr hb'
  interval_cases i <;> norm_num [EHP.Certificates.QuinticHalf.units, EHP.Certificates.QuinticQuarter.height, quinticPairedWidth, quinticMagnitudeWidth, heven, cubicOddFactor] at h ⊢ <;> exact h
