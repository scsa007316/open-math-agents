import OMAReductions.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H3_R1_H2_R1_H3_R1_H3_R1_H1_R1
import Mathlib
set_option maxHeartbeats 6000000 in
section
set_option maxRecDepth 4096 in
section

noncomputable section
open Set MeasureTheory Polynomial
open scoped ENNReal
namespace EHP
def cubicPhaseTest (n α β f g θ h : ℝ) : ℝ :=
  g ^ 2 * Real.sin (n * θ + α) ^ 2 * Real.sin ((n - 3) * θ + α + β) ^ 2 +
  4 / 27 * f ^ 3 * Real.sin (n * θ + α) * Real.sin ((n - 2) * θ + α) ^ 3 +
  2 * h * f * g * Real.sin (2 * θ) * Real.sin (n * θ + α) * Real.sin ((n - 3) * θ + α + β) +
  h ^ 2 * f ^ 2 * (Real.sin (2 * θ) ^ 2 - 4 / 3 * Real.sin ((n - 2) * θ + α) ^ 2) +
  4 * h ^ 3 * g * Real.cos (n * θ + α) * Real.sin ((n - 3) * θ + α + β) +
  4 * h ^ 4 * f * Real.cos (2 * θ) - 4 * h ^ 6

def quinticPhaseArea (α β f g : ℝ) : ℝ≥0∞ :=
  ∫⁻ θ in Icc (0:ℝ) Real.pi, ∫⁻ h : ℝ, if 0<cubicPhaseTest 5 α β f g θ h then (1:ℝ≥0∞) else 0

theorem lintegral_Icc_translate (f : ℝ → ℝ≥0∞) (a b c : ℝ) :
    (∫⁻ x in Icc a b, f (x+c)) = ∫⁻ x in Icc (a+c) (b+c), f x := by
  have hm (x : ℝ) : x+c ∈ Icc (a+c) (b+c) ↔ x ∈ Icc a b := by
    simp only [mem_Icc, add_le_add_iff_right]
  calc
    _ = ∫⁻ x : ℝ, (Icc (a+c) (b+c)).indicator f (x+c) := by
      rw [← lintegral_indicator measurableSet_Icc]
      apply lintegral_congr
      intro x
      simp only [Set.indicator_apply,hm]
    _ = ∫⁻ x : ℝ, (Icc (a+c) (b+c)).indicator f x :=
      lintegral_add_right_eq_self (μ:=volume) _ c
    _ = _ := lintegral_indicator measurableSet_Icc _

theorem lintegral_Icc_double (f : ℝ → ℝ≥0∞) (T : ℝ) (hT : 0  ≤  T) :
    (∫⁻ x in Icc (0:ℝ) (2*T), f x) =
      (∫⁻ x in Icc (0:ℝ) T, f x) +
      ∫⁻ x in Icc (0:ℝ) T, f (x+T) := by
  have hs : (∫⁻ x in Ioc (0:ℝ) (2*T), f x) =
      (∫⁻ x in Ioc (0:ℝ) T, f x) + ∫⁻ x in Ioc T (2*T), f x := by
    rw [← Ioc_union_Ioc_eq_Ioc hT (by linarith : T  ≤  2*T),
      lintegral_union measurableSet_Ioc (Ioc_disjoint_Ioc_of_le le_rfl)]
  have ht := lintegral_Icc_translate f 0 T T
  rw [zero_add,show T+T=2*T by ring] at ht
  rw [ht]
  simpa only [Measure.restrict_congr_set Ioc_ae_eq_Icc] using hs

theorem lintegral_Ioi_comp_neg (f : ℝ → ℝ≥0∞) :
    (∫⁻ h in Ioi (0:ℝ), f (-h)) = ∫⁻ h in Iio (0:ℝ), f h := by
  calc
    _ = ∫⁻ h : ℝ, (Iio (0:ℝ)).indicator f (-h) := by
      rw [← lintegral_indicator measurableSet_Ioi]
      apply lintegral_congr
      intro h
      simp only [Set.indicator_apply,mem_Ioi,mem_Iio,neg_lt_zero]
    _ = ∫⁻ h : ℝ, (Iio (0:ℝ)).indicator f h :=
      lintegral_neg_eq_self (μ:=volume) _
    _ = _ := lintegral_indicator measurableSet_Iio _

theorem lintegral_Ioi_add_comp_neg (f : ℝ → ℝ≥0∞) :
    (∫⁻ h in Ioi (0:ℝ), f h) + (∫⁻ h in Ioi (0:ℝ), f (-h)) =
      ∫⁻ h : ℝ, f h := by
  rw [lintegral_Ioi_comp_neg,Measure.restrict_congr_set Iio_ae_eq_Iic]
  simpa only [compl_Ioi] using lintegral_add_compl f (A:=Ioi (0:ℝ)) measurableSet_Ioi

theorem exists_closed_strip_cell (N : ℕ) (hN : 0 < N) (a x : ℝ) (hx : 0  ≤  x)
    (ht : x  ≤  (N:ℝ)*a) :
    ∃ i < N, (i:ℝ)*a  ≤  x ∧ x  ≤  (i+1:ℕ)*a := by
  induction N with
  | zero => omega
  | succ n ih =>
    by_cases hn : (n:ℝ)*a  ≤  x
    · exact ⟨n, Nat.lt_succ_self _, hn, ht⟩
    · have hn0 : 0 < n := by
        apply Nat.pos_of_ne_zero
        intro hz
        exact hn (by simpa only [hz,Nat.cast_zero,zero_mul] using hx)
      obtain ⟨i,hi,hh⟩ := ih hn0 (le_of_not_ge hn)
      exact ⟨i, Nat.lt_succ_of_lt hi, hh⟩

end EHP

noncomputable section

open scoped BigOperators

namespace EHP

end EHP

namespace EHP.Certificates

/-- Closed real interval with integer endpoints. Products are exact at
the four vertices, so no rounding convention is needed. -/
structure IntSpan where
  lo : ℤ
  hi : ℤ
  deriving Inhabited

namespace IntSpan

def add (I J : IntSpan) : IntSpan := ⟨I.lo+J.lo,I.hi+J.hi⟩
def sub (I J : IntSpan) : IntSpan := ⟨I.lo-J.hi,I.hi-J.lo⟩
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

end IntSpan

/-- Both coordinates have the same implicit scale, supplied by the caller. -/
structure IntRectangle where
  re : IntSpan
  im : IntSpan
  deriving Inhabited

namespace IntRectangle

def add (I J : IntRectangle) : IntRectangle := ⟨I.re.add J.re,I.im.add J.im⟩
def sub (I J : IntRectangle) : IntRectangle := ⟨I.re.sub J.re,I.im.sub J.im⟩
def scale (n : ℕ) (I : IntRectangle) : IntRectangle := ⟨.scale n I.re,.scale n I.im⟩
def mul (I J : IntRectangle) : IntRectangle :=
  ⟨(I.re.mul J.re).sub (I.im.mul J.im),(I.re.mul J.im).add (I.im.mul J.re)⟩
def square (I : IntRectangle) : IntRectangle :=
  ⟨I.re.square.sub I.im.square,.scale 2 (I.re.mul I.im)⟩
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

def sample (a : ℕ → ℤ) (k : ℕ) : ℤ :=
  let r := k % 1024
  if r ≤ 256 then a r else if r ≤ 512 then a (512-r)
  else if r ≤ 768 then -a (r-512) else -a (1024-r)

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

structure Witness where
  firstPos : List Band
  firstNeg : List Band
  secondPos : List Band
  secondNeg : List Band

def Witness.units (v : Witness) : ℕ :=
  (bandUnits v.firstPos + bandUnits v.firstNeg) + (bandUnits v.secondPos + bandUnits v.secondNeg)

inductive Tree where
  | leaf (v : Witness)
  | angle (cut : ℕ) (left right : Tree)
  | realPart (cut : ℕ) (left right : Tree)
  | imagPart (cut : ℕ) (left right : Tree)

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

/-- At opposite heights the two signs depend on the constant coefficient
only through its absolute value. This identity also holds when either
discriminant vanishes. -/
theorem cubic_opposite_sign_counts (n α β f g θ h : ℝ) :
    let E := cubicEvenSlice n α f θ h
    let y := Real.sin (n*θ+α)
    let C := |g*Real.sin ((n-3)*θ+α+β)|
    let B := |cubicOddFactor n α f θ h|
    (if 0<cubicPhaseTest n α β f g θ h then (1:ℝ≥0∞) else 0) +
      (if 0<cubicPhaseTest n α β f g θ (-h) then 1 else 0) =
    (if 0<E+C^2*y^2+C*B then 1 else 0) + (if 0<E+C^2*y^2-C*B then 1 else 0) := by
  dsimp only
  let c := g*Real.sin ((n-3)*θ+α+β)
  let y := Real.sin (n*θ+α)
  let B := cubicOddFactor n α f θ h
  let W := cubicEvenSlice n α f θ h + c^2*y^2
  have hplus : cubicPhaseTest n α β f g θ h = W+c*B := by
    dsimp [W,c,y,B,cubicEvenSlice,cubicOddFactor,cubicPhaseTest]; ring
  have hminus : cubicPhaseTest n α β f g θ (-h) = W-c*B := by
    dsimp [W,c,y,B,cubicEvenSlice,cubicOddFactor,cubicPhaseTest]; ring
  rw [hplus,hminus,sq_abs,←abs_mul]
  change _ = (if 0<W+|c*B| then 1 else 0) + (if 0<W-|c*B| then 1 else 0)
  rcases le_total 0 (c*B) with hs|hs
  · rw [abs_of_nonneg hs]
  · rw [abs_of_nonpos hs,←sub_eq_add_neg,sub_neg_eq_add,add_comm]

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

theorem quintic_slice_eq_magnitude_width_scaled (α β f g θ : ℝ) :
    (∫⁻ h : ℝ, if 0 < cubicPhaseTest 5 α β f g θ h then (1:ℝ≥0∞) else 0) =
      quinticMagnitudeWidth α f θ |g*Real.sin (2*θ+(α+β))| := by
  let F (h : ℝ) : ℝ≥0∞ := if 0 < cubicPhaseTest 5 α β f g θ h then 1 else 0
  have hc : Continuous (fun h => cubicPhaseTest 5 α β f g θ h) := by unfold cubicPhaseTest; fun_prop
  have hm : Measurable F :=
    Measurable.ite (isOpen_lt continuous_const hc).measurableSet measurable_const measurable_const
  change (∫⁻ h, F h) = _
  rw [← lintegral_Ioi_add_comp_neg F, ← lintegral_add_left hm]
  apply lintegral_congr
  intro h
  simpa only [F,show (5:ℝ)-3=2 by norm_num, add_assoc] using
    cubic_opposite_sign_counts 5 α β f g θ h

theorem quintic_slice_eq_magnitude_width (α β f θ : ℝ) :
    (∫⁻ h : ℝ, if 0 < cubicPhaseTest 5 α β f 1 θ h then (1:ℝ≥0∞) else 0) =
      quinticMagnitudeWidth α f θ |Real.sin (2*θ+(α+β))| := by
  simpa only [one_mul] using quintic_slice_eq_magnitude_width_scaled α β f 1 θ

/-- Directions separated by a right angle have the same absolute constant
coefficient. A single radial variable therefore controls both widths. -/
def quinticPairedWidth (α f θ r : ℝ) : ℝ≥0∞ :=
  quinticMagnitudeWidth α f θ r + quinticMagnitudeWidth α f (θ+Real.pi/2) r

theorem quintic_phase_area_eq_paired_width (α β f : ℝ) :
    quinticPhaseArea α β f 1 =
      ∫⁻ θ in Icc (0:ℝ) (Real.pi/2),
        quinticPairedWidth α f θ |Real.sin (2*θ+(α+β))| := by
  let W (θ : ℝ) := ∫⁻ h : ℝ, if 0 < cubicPhaseTest 5 α β f 1 θ h then (1:ℝ≥0∞) else 0
  have hc : Continuous (fun t : ℝ × ℝ => cubicPhaseTest 5 α β f 1 t.1 t.2) := by
    unfold cubicPhaseTest; fun_prop
  have hm : Measurable W := (Measurable.ite (isOpen_lt continuous_const hc).measurableSet
    (measurable_const (a := (1:ℝ≥0∞))) (measurable_const (a := (0:ℝ≥0∞)))).lintegral_prod_right
  change (∫⁻ θ in Icc (0:ℝ) Real.pi, W θ) = _
  conv_lhs => rw [show Real.pi=2*(Real.pi/2) by ring, lintegral_Icc_double _ _ (by positivity),
    ← lintegral_add_left hm]
  apply lintegral_congr
  intro θ
  simp only [W,quinticPairedWidth,quintic_slice_eq_magnitude_width,
    show 2*(θ+Real.pi/2)+(α+β)=(2*θ+(α+β))+Real.pi by ring,Real.sin_add_pi,abs_neg]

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

end EHP.Certificates.QuinticQuarter

noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Interval Classical
namespace EHP.Certificates.QuinticQuarter

def sineBin (i : ℕ) : Set ℝ := Ioc (Real.sin (edge i)) (Real.sin (edge (i+1)))

theorem bin_disjoint {i j : ℕ} (hi : i < 64) (hj : j < 64) (hne : i  ≠  j) :
    Disjoint (sineBin i) (sineBin j) := by
  have step {a b : ℕ} (hab : a < b) (hb : b < 64) :
      Real.sin (edge (a+1))  ≤  Real.sin (edge b) := by
    apply Real.monotoneOn_sin _ _ (edge_mono hab)
    · have e := edge_quadrant (a+1) (Nat.le_trans hab hb.le)
      exact ⟨by linarith only [e.1,Real.pi_pos],e.2⟩
    · have e := edge_quadrant b hb.le
      exact ⟨by linarith only [e.1,Real.pi_pos],e.2⟩
  rcases lt_or_gt_of_ne hne with h|h
  · exact Ioc_disjoint_Ioc_of_le (step h hj)
  · exact (Ioc_disjoint_Ioc_of_le (step h hi)).symm

private def binProbe (i : ℕ) (v : ℝ) : ℝ := if |Real.sin v| ∈ sineBin i then 1 else 0

private theorem probe_int (i : ℕ) {g : ℝ → ℝ} (hg : Continuous g) (a b : ℝ) :
    IntervalIntegrable (fun t => binProbe i (g t)) volume a b := by
  have hset : MeasurableSet {t | |Real.sin (g t)| ∈ sineBin i} :=
    measurableSet_Ioc.preimage ((Real.continuous_sin.comp hg).abs.measurable)
  apply (intervalIntegrable_const (c := (1:ℝ))).mono_fun'
    (Measurable.ite hset measurable_const measurable_const).aestronglyMeasurable
  apply Eventually.of_forall
  intro t
  by_cases h : |Real.sin (g t)| ∈ sineBin i <;> simp [binProbe,h]

private theorem probe_quadrant (i : ℕ) (hi : i < 64) :
    (∫ t in (0:ℝ)..(Real.pi/2), binProbe i t) = Real.pi/128 := by
  let J := Ioc (edge i) (edge (i+1))
  have hp : 0  ≤  Real.pi/2 := by positivity
  have hlow := edge_quadrant i hi.le
  have hupp := edge_quadrant (i+1) hi
  have hsub : J ⊆ Ioc (0:ℝ) (Real.pi/2) := fun t h => ⟨hlow.1.trans_lt h.1,h.2.trans hupp.2⟩
  have hsin (t : ℝ) (h : t ∈ Icc (0:ℝ) (Real.pi/2)) :
      |Real.sin t| ∈ sineBin i ↔ t ∈ J := by
    have inRange {x : ℝ} (hx : x ∈ Icc (0:ℝ) (Real.pi/2)) :
        x ∈ Icc (-(Real.pi/2)) (Real.pi/2) := ⟨(neg_nonpos.mpr hp).trans hx.1,hx.2⟩
    rw [abs_of_nonneg (Real.sin_nonneg_of_mem_Icc ⟨h.1,by linarith only [h.2,Real.pi_pos]⟩)]
    exact and_congr (Real.strictMonoOn_sin.lt_iff_lt (inRange hlow) (inRange h))
      (Real.strictMonoOn_sin.le_iff_le (inRange h) (inRange hupp))
  have he : EqOn (binProbe i) (J.indicator (fun _ => (1:ℝ))) (uIcc 0 (Real.pi/2)) := by
    intro t ht
    rw [uIcc_of_le hp] at ht
    simp only [binProbe,Set.indicator_apply,hsin t ht]
  rw [intervalIntegral.integral_congr he,intervalIntegral.integral_of_le hp,
    setIntegral_indicator (show MeasurableSet J from measurableSet_Ioc),inter_eq_right.mpr hsub,
    setIntegral_const,Real.volume_real_Ioc_of_le (edge_mono (Nat.le_succ i)),smul_eq_mul,mul_one]
  simp only [edge,Nat.cast_add_one]
  ring

/-- The angular mass of a radial sine bin is independent of the phase shift.
Half-open bins partition the nonzero radial values without double counting. -/
theorem bin_lintegral (i : ℕ) (hi : i < 64) (δ : ℝ) :
    (∫⁻ θ in Icc (0:ℝ) (Real.pi/2),
      if |Real.sin (2*θ+δ)| ∈ sineBin i then (1:ℝ≥0∞) else 0) = ENNReal.ofReal (Real.pi/128) := by
  let F := binProbe i
  have hp : Function.Periodic F Real.pi := by intro t; simp [F,binProbe,Real.sin_add_pi]
  have hsym (t : ℝ) : F (Real.pi-t)=F t := by simp [F,binProbe,Real.sin_pi_sub]
  have hiF (a b : ℝ) : IntervalIntegrable F volume a b := probe_int i continuous_id a b
  have hshift := hp.intervalIntegral_add_eq δ 0
  simp only [zero_add] at hshift
  have href := intervalIntegral.integral_comp_sub_left (a:=0) (b:=Real.pi/2) F Real.pi
  simp only [hsym,show Real.pi-Real.pi/2=Real.pi/2 by ring,sub_zero] at href
  have hq : (∫ θ in (0:ℝ)..(Real.pi/2), F θ) = Real.pi/128 := probe_quadrant i hi
  have hmain : (∫ θ in (0:ℝ)..(Real.pi/2), F (2*θ+δ)) = Real.pi/128 := by
    rw [intervalIntegral.integral_comp_mul_add F (by norm_num : (2:ℝ) ≠ 0),
      mul_zero,zero_add,show 2*(Real.pi/2)+δ=δ+Real.pi by ring,hshift,
      ←intervalIntegral.integral_add_adjacent_intervals (hiF 0 (Real.pi/2)) (hiF (Real.pi/2) Real.pi),
      ←href,hq,smul_eq_mul]
    ring
  have hH := probe_int i (by fun_prop : Continuous (fun θ : ℝ => 2*θ+δ)) 0 (Real.pi/2)
  have hI := (intervalIntegrable_iff_integrableOn_Icc_of_le (μ:=volume)
    (by positivity : 0  ≤  Real.pi/2)).mp hH
  have hnon (θ : ℝ) : 0  ≤  F (2*θ+δ) := by unfold F binProbe; split <;> norm_num
  have hconvert := ofReal_integral_eq_lintegral_ofReal hI (Eventually.of_forall hnon)
  rw [integral_Icc_eq_integral_Ioc,←intervalIntegral.integral_of_le (by positivity : 0 ≤ Real.pi/2)] at hconvert
  change ENNReal.ofReal (∫ θ in (0:ℝ)..(Real.pi/2), F (2*θ+δ)) = _ at hconvert
  rw [hmain] at hconvert
  rw [hconvert]
  apply lintegral_congr
  intro θ
  by_cases h : |Real.sin (2*θ+δ)| ∈ sineBin i <;> simp [binProbe,h]

end EHP.Certificates.QuinticQuarter

noncomputable section
open Set MeasureTheory
open scoped ENNReal Classical
namespace EHP
open Certificates.QuinticQuarter (edge sineBin)

/-- The closed cells include both 0 and 1. The integration itself uses
the disjoint half-open cells of the same mesh. -/
theorem quintic_radius_in_closed_bin (r : ℝ) (hr : r ∈ Icc (0:ℝ) 1) :
    ∃ i < 64, r ∈ Icc (Real.sin (edge i)) (Real.sin (edge (i+1))) := by
  let t := Real.arcsin r
  have ht₀ : 0  ≤  t := Real.arcsin_nonneg.mpr hr.1
  have ht₁ : t  ≤  Real.pi/2 := Real.arcsin_le_pi_div_two _
  have ht : Real.sin t = r := Real.sin_arcsin (by linarith only [hr.1]) hr.2
  obtain ⟨i,hi,hl,hu⟩ := exists_closed_strip_cell 64 (by decide) (Real.pi/128) t ht₀
    (by norm_num only [Nat.cast_ofNat]; linarith only [ht₁])
  have hl₀ := (Certificates.QuinticQuarter.edge_quadrant i hi.le).1
  have hu₁ := (Certificates.QuinticQuarter.edge_quadrant (i+1) hi).2
  refine ⟨i,hi,?_⟩
  rw [←ht]
  exact ⟨Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith only [hl₀,Real.pi_pos]) ht₁ hl,
    Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith only [ht₀,Real.pi_pos]) hu₁ hu⟩

/-- Separate a lower bound for the paired width into an angular term and
a list of radial weights. Each radial cell has the same angular mass
for every second phase. The constant on the right permits signed lower
weights after shifting them by a common amount. -/
theorem quintic_radial_weights_lower (α β f : ℝ) (U : ℝ → ℝ≥0∞)
    (v : ℕ → ℝ≥0∞) (offset : ℝ≥0∞) (hU : Measurable U)
    (hrow : ∀ t ∈ Icc (0:ℝ) (Real.pi/2), ∀ i < 64, ∀ r ∈ Icc (0:ℝ) 1,
      r ∈ Icc (Real.sin (edge i)) (Real.sin (edge (i+1))) →
      U t + v i  ≤  quinticPairedWidth α f t r + offset) :
    (∫⁻ t in Icc (0:ℝ) (Real.pi/2), U t) +
      (∑ i ∈ Finset.range 64, v i) * ENNReal.ofReal (Real.pi/128)  ≤ 
    quinticPhaseArea α β f 1 + offset * ENNReal.ofReal (Real.pi/2) := by
  let J := Icc (0:ℝ) (Real.pi/2)
  let r (t : ℝ) := |Real.sin (2*t+(α+β))|
  let hit (i : ℕ) (t : ℝ) : ℝ≥0∞ := if r t ∈ sineBin i then 1 else 0
  have hr (t : ℝ) : r t ∈ Icc (0:ℝ) 1 := ⟨abs_nonneg _,Real.abs_sin_le_one _⟩
  have hhit (i : ℕ) : Measurable (hit i) := by
    have hc : Continuous r := by dsimp [r]; fun_prop
    exact Measurable.ite (measurableSet_Ioc.preimage hc.measurable) measurable_const measurable_const
  have hpoint (t : ℝ) (ht : t ∈ J) :
      U t + ∑ i ∈ Finset.range 64, v i * hit i t  ≤  quinticPairedWidth α f t (r t) + offset := by
    by_cases h : ∃ i ∈ Finset.range 64, r t ∈ sineBin i
    · obtain ⟨i,hi,hm⟩ := h
      have hi' := Finset.mem_range.mp hi
      rw [Finset.sum_eq_single i, show hit i t=1 from if_pos hm, mul_one]
      · exact hrow t ht i hi' _ (hr t) (Ioc_subset_Icc_self hm)
      · intro j hj hji
        have hno : r t ∉ sineBin j := fun hmem => Set.disjoint_left.mp
          (Certificates.QuinticQuarter.bin_disjoint (Finset.mem_range.mp hj) hi' hji) hmem hm
        rw [show hit j t=0 from if_neg hno,mul_zero]
      · exact fun hn => (hn hi).elim
    · have hz (i : ℕ) (hi : i ∈ Finset.range 64) : v i * hit i t = 0 := by
        rw [show hit i t=0 from if_neg (fun hc => h ⟨i,hi,hc⟩),mul_zero]
      rw [Finset.sum_eq_zero hz,add_zero]
      obtain ⟨i,hi,hm⟩ := quintic_radius_in_closed_bin (r t) (hr t)
      exact (le_self_add).trans (hrow t ht i hi _ (hr t) hm)
  let μ : Measure ℝ := volume.restrict J
  have hv (i : ℕ) (hi : i ∈ Finset.range 64) :
      (∫⁻ t, v i * hit i t ∂μ) = v i * ENNReal.ofReal (Real.pi/128) := by
    rw [lintegral_const_mul _ (hhit i)]
    exact congrArg (v i * ·) (Certificates.QuinticQuarter.bin_lintegral i
      (Finset.mem_range.mp hi) (α+β))
  have H : (∫⁻ t, U t + ∑ i ∈ Finset.range 64, v i * hit i t ∂μ)  ≤ 
      ∫⁻ t, quinticPairedWidth α f t (r t) + offset ∂μ :=
    setLIntegral_mono' measurableSet_Icc hpoint
  rw [lintegral_add_left hU, lintegral_finsetSum (μ:=μ) (f:=fun i t => v i * hit i t)
    (Finset.range 64) (fun i _ => measurable_const.mul (hhit i)),Finset.sum_congr rfl hv,
    ← Finset.sum_mul,lintegral_add_right _ measurable_const,lintegral_const] at H
  have hμ : μ univ = ENNReal.ofReal (Real.pi/2) := by
    rw [Measure.restrict_apply_univ,Real.volume_Icc,sub_zero]
  rw [hμ] at H
  simpa only [quintic_phase_area_eq_paired_width] using H

end EHP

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

theorem total_units : ∑ i ∈ Finset.range 64, units i = 52789 := by
  decide +kernel

end EHP.Certificates.QuinticHalf

open Set MeasureTheory EHP EHP.Certificates.QuinticHalf
open scoped ENNReal
theorem OMA.solution : OMA.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H3_R1_H2_R1_H3_R1_H3_R1_H1_R1.H2 := by
  intro H α ha β hb f hf hfu
  have heven (θ h : ℝ) : cubicEvenSlice 5 α f θ h =
      4/27*f^3*Real.sin (5*θ+α)*Real.sin (3*θ+α)^3 +
        h^2*f^2*(Real.sin (2*θ)^2-4/3*Real.sin (3*θ+α)^2) +
        4*h^4*f*Real.cos (2*θ)-4*h^6 := by
    unfold cubicEvenSlice
    norm_num
    ring
  let mass (i : ℕ) := ENNReal.ofReal (((units i : ℕ):ℝ)/512)
  have hw := quintic_radial_weights_lower α β f (fun _ => 0) mass 0 measurable_const (by
    intro t ht i hi r hr hb
    have H' := H i (by omega) hi α t f r ⟨hf,hfu⟩ hr (by simpa [EHP.Certificates.QuinticQuarter.edge] using hb)
    simp only [zero_add,add_zero,mass]
    have E : units i = (fun i : ℕ => ([0,0,0,39,109,224,284,334,369,399,429,454,474,489,514,529,579,609,644,684,739,779,804,834,854,874,894,909,929,949,959,974,989,999,1014,1019,1034,1039,1049,1054,1064,1069,1079,1084,1094,1094,1099,1114,1119,1119,1124,1134,1134,1134,1134,1144,1149,1149,1149,1149,1149,1149,1149,1149] : List ℕ)[i]!) i := by interval_cases i <;> decide
    simpa [E,quinticPairedWidth,quinticMagnitudeWidth,heven,cubicOddFactor] using H')
  simp only [lintegral_zero,zero_add,zero_mul,add_zero] at hw
  have he : (∑ i ∈ Finset.range 64, mass i) = ENNReal.ofReal ((52789:ℝ)/512) := by
    simp only [mass,Nat.cast_sum]
    rw [←ENNReal.ofReal_sum_of_nonneg (fun i _ => by positivity),←Finset.sum_div,←Nat.cast_sum,total_units]
    norm_num
  rw [he,←ENNReal.ofReal_mul (by positivity)] at hw
  have hlt : ENNReal.ofReal (36/17) < ENNReal.ofReal ((52789:ℝ)/512*(Real.pi/128)) := by
    apply (ENNReal.ofReal_lt_ofReal_iff_of_nonneg (by norm_num)).mpr
    linarith only [Real.pi_gt_d2]
  have hh := hlt.trans_le hw
  norm_num [quinticPhaseArea,cubicPhaseTest] at hh ⊢
  exact hh
