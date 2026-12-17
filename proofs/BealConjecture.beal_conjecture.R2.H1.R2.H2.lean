import OMAReductions.R_BealConjecture_beal_conjecture_R2_H1_R2
import Mathlib

namespace BealLayers.PadicMotion
open Polynomial

variable {p:ℕ} [Fact p.Prime]

/-- The Hensel neighborhood on one marked power layer, including points
where the residue characteristic divides the exponent. -/
theorem lift_power_layer (a t:ℤ_[p]) (r:ℕ)
    (close : ‖a^r-t‖ < ‖(r:ℤ_[p])*a^(r-1)‖^2) :
    ∃! x:ℤ_[p], x^r=t ∧ ‖x-a‖ < ‖(r:ℤ_[p])*a^(r-1)‖ := by
  let F : (ℤ_[p])[X] := X^r-C t
  have ev (x:ℤ_[p]) : F.aeval x=x^r-t := by simp [F]
  have der (x:ℤ_[p]) : F.derivative.aeval x=(r:ℤ_[p])*x^(r-1) := by
    simp [F,Polynomial.derivative_X_pow]
  obtain ⟨x,h,dist,_,unique⟩ := hensels_lemma (F:=F) (a:=a) (by rwa [ev,der])
  refine ⟨x,⟨sub_eq_zero.mp ((ev x).symm.trans h),by rwa [der] at dist⟩,?_⟩
  rintro y ⟨e,d⟩
  exact unique y (by rw [ev,e,sub_self]) (by rwa [der])

end BealLayers.PadicMotion

/- Positive integer powers detected on the finite prime support of their value. -/

namespace BealLayers.LocalGlobal

variable {q : ℕ} [hq : Fact q.Prime]

private theorem contact_nat_val (n : ℕ) : (n:ℤ_[q]).valuation=n.factorization q := by
  apply Int.ofNat_inj.mp
  rw [←PadicInt.valuation_coe,PadicInt.coe_natCast,Padic.valuation_natCast,
    Nat.factorization_def n hq.out]

/-- Inside the strict Hensel ball the derivative determines the exact
norm of a power difference. The quadratic remainder is strictly smaller. -/
theorem power_contact_norm (z c : ℤ_[q]) (r : ℕ)
    (small : ‖z-c‖<‖(r:ℤ_[q])*c^(r-1)‖) :
    ‖z^r-c^r‖=‖(r:ℤ_[q])*c^(r-1)‖*‖z-c‖ := by
  let h := z-c
  let D := (r:ℤ_[q])*c^(r-1)
  obtain ⟨t,ht⟩ := (Polynomial.X^r : Polynomial ℤ_[q]).binomExpansion c h
  have form : z^r-c^r=(D+t*h)*h := by
    simp only [Polynomial.eval_pow,Polynomial.eval_X,Polynomial.derivative_X_pow,
      Polynomial.eval_mul,Polynomial.eval_C] at ht
    rw [show c+h=z by dsimp [h]; abel] at ht
    dsimp only [D]
    linear_combination ht
  have tiny : ‖t*h‖<‖D‖ := by
    rw [norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) (PadicInt.norm_le_one _)).trans_lt small
  rw [form,norm_mul,PadicInt.norm_add_eq_max_of_ne (ne_of_gt tiny),max_eq_left tiny.le]

/-- If q divides the first input and the valuation of its summand exceeds
twice the valuation of the output exponent, the other summand has a unique
local root in the Hensel ball at C. Its separation from C is exact. -/
theorem mixed_input_contact {A B C i j r : ℕ} (ap : 0<A) (rp : 0<r)
    (ac : A.Coprime C) (qa : q∣A) (eq : A^i+B^j=C^r)
    (margin : 2*r.factorization q < i*A.factorization q) :
    ∃! z : ℤ_[q], z^r=(B:ℤ_[q])^j ∧
      z≠(C:ℤ_[q]) ∧ (z-(C:ℤ_[q])).valuation+r.factorization q=i*A.factorization q := by
  have rn : (r:ℤ_[q])≠0 := by exact_mod_cast rp.ne'
  have an : (A:ℤ_[q])≠0 := by exact_mod_cast ap.ne'
  have qc : ¬q∣C := fun h => (Nat.not_coprime_of_dvd_of_dvd hq.out.one_lt qa h) ac
  have cunit : ‖(C:ℤ_[q])‖=1 := PadicInt.norm_natCast_eq_one_iff.mpr
    (hq.out.coprime_iff_not_dvd.mpr qc)
  have eqz : (A:ℤ_[q])^i+(B:ℤ_[q])^j=(C:ℤ_[q])^r := by exact_mod_cast eq
  have diff : (C:ℤ_[q])^r-(B:ℤ_[q])^j=(A:ℤ_[q])^i := by linear_combination -eqz
  have der : ‖(r:ℤ_[q])*(C:ℤ_[q])^(r-1)‖=‖(r:ℤ_[q])‖ := by simp [norm_mul,norm_pow,cunit]
  have base : 1<(q:ℝ) := by exact_mod_cast hq.out.one_lt
  have normnat {a : ℕ} (nz : (a:ℤ_[q])≠0) :
      ‖(a:ℤ_[q])‖=(q:ℝ)^(-(a.factorization q:ℤ)) := by
    rw [PadicInt.norm_eq_zpow_neg_valuation nz,contact_nat_val]
  have valpow : ‖(A:ℤ_[q])^i‖=(q:ℝ)^(-(i*A.factorization q:ℕ):ℤ) := by
    rw [PadicInt.norm_eq_zpow_neg_valuation (pow_ne_zero _ an),PadicInt.valuation_pow,contact_nat_val]
  have close : ‖(C:ℤ_[q])^r-(B:ℤ_[q])^j‖<‖(r:ℤ_[q])*(C:ℤ_[q])^(r-1)‖^2 := by
    rw [diff,der,valpow,normnat rn,←zpow_natCast,←zpow_mul]
    apply (zpow_lt_zpow_iff_right₀ base).mpr
    omega
  obtain ⟨z,⟨root,small⟩,unique⟩ := BealLayers.PadicMotion.lift_power_layer _ _ _ close
  have nz : z≠(C:ℤ_[q]) := by
    rintro rfl
    rw [root,sub_self] at diff
    exact pow_ne_zero _ an diff.symm
  have precise : (z-(C:ℤ_[q])).valuation+r.factorization q=i*A.factorization q := by
    have n := power_contact_norm z C r small
    rw [root,norm_sub_rev ((B:ℤ_[q])^j) ((C:ℤ_[q])^r),diff,der,valpow,normnat rn,
      PadicInt.norm_eq_zpow_neg_valuation (sub_ne_zero.mpr nz),←zpow_add₀ (ne_of_gt (lt_trans zero_lt_one base))] at n
    have exponent := (zpow_right_inj₀ (zero_lt_one.trans base) (ne_of_gt base)).mp n
    omega
  refine ⟨z,⟨root,nz,precise⟩,?_⟩
  rintro w ⟨wr,wn,wv⟩
  apply unique w ⟨wr,?_⟩
  rw [der,normnat rn,PadicInt.norm_eq_zpow_neg_valuation (sub_ne_zero.mpr wn)]
  apply (zpow_lt_zpow_iff_right₀ base).mpr
  omega

/-- With prime output exponent the strict margin holds at every prime of
the first input as soon as its exponent is at least three. -/
theorem mixed_prime_input_contact {A B C i j r : ℕ} (ap : 0 < A) (ig : 3 ≤ i)
    (rr : r.Prime) (ac : A.Coprime C) (qa : q∣A) (eq : A^i+B^j=C^r) :
    ∃! z : ℤ_[q], z^r=(B:ℤ_[q])^j ∧ z ≠ (C : ℤ_[q]) ∧
      (z-(C:ℤ_[q])).valuation+r.factorization q=i*A.factorization q := by
  apply mixed_input_contact ap rr.pos ac qa eq
  have aq := hq.out.factorization_pos_of_dvd ap.ne' qa
  have low : r.factorization q≤1 := by
    by_cases h : r=q
    · subst r; simp [hq.out.factorization_self]
    · rw [Nat.factorization_eq_zero_of_not_dvd (fun d => h (((Nat.prime_dvd_prime_iff_eq hq.out rr).mp d).symm))]
      omega
  nlinarith [Nat.mul_le_mul ig aq]

end BealLayers.LocalGlobal

namespace BealLayers.CommonOrders
open Finset

def chordFactor (a b:ℤ) (p:ℕ) := ∑ i ∈ range p, a^i*b^(p-1-i)

theorem chord_factorization (a b:ℤ) (p:ℕ) :
    chordFactor a b p*(a-b)=a^p-b^p := geom_sum₂_mul a b p

private theorem prime_chord_factor {a b:ℤ} {p:ℕ} (pP:p.Prime) (po:Odd p)
    (co:IsCoprime a b) (big:p<(chordFactor a b p).natAbs) :
    ∃ q:ℕ, q.Prime ∧ (q:ℤ)∣chordFactor a b p ∧ ¬(q:ℤ)∣a-b := by
  let F := chordFactor a b p
  have unitA {q:ℕ} (qq:q.Prime) (d:(q:ℤ)∣a-b) : ¬(q:ℤ)∣a := by
    intro da
    have db : (q:ℤ)∣b := (dvd_sub_right da).mp d
    exact (Nat.prime_iff_prime_int.mp qq).not_unit (co.isRelPrime da db)
  have only {q:ℕ} (qq:q.Prime) (d:(q:ℤ)∣a-b) (f:(q:ℤ)∣F) : q=p := by
    by_contra ne
    have np : ¬(q:ℤ)∣(p:ℤ) := by exact_mod_cast (fun (h:q∣p) => ne ((Nat.prime_dvd_prime_iff_eq qq pP).mp h))
    exact not_dvd_geom_sum₂ (Nat.prime_iff_prime_int.mp qq) d (unitA qq d) np f
  by_contra! fail
  have linear {q:ℕ} (qq:q.Prime) (d:q∣F.natAbs) : (q:ℤ)∣a-b :=
    fail q qq (Int.natAbs_dvd_natAbs.mp (by simpa using d))
  obtain ⟨q,qq,dq⟩ := Nat.exists_prime_and_dvd (show F.natAbs≠1 by have := pP.one_lt; change p<F.natAbs at big; omega)
  have dqp := only qq (linear qq dq) (Int.natAbs_dvd_natAbs.mp (by simpa using dq))
  subst q
  have dib := linear qq dq
  obtain ⟨k,ek⟩ := dq
  have loop : k≠1 := by intro one; rw [one,mul_one] at ek; exact (Nat.ne_of_lt big) ek.symm
  obtain ⟨r,rr,dr⟩ := Nat.exists_prime_and_dvd loop
  have rad : r∣F.natAbs := ek ▸ dvd_mul_of_dvd_right dr _
  have rs := only rr (linear rr rad) (Int.natAbs_dvd_natAbs.mp (by simpa using rad))
  subst r
  have f2 : (p:ℤ)^2∣F := Int.natAbs_dvd_natAbs.mp (by
    rw [Int.natAbs_pow,Int.natAbs_natCast,ek,pow_two]
    exact Nat.mul_dvd_mul_left p dr)
  obtain ⟨l,el⟩ := dib
  have ab : a=b+p*l := by linarith
  have e := odd_sq_dvd_geom_sum₂_sub b l po
  rw [←ab] at e
  have fp : (p:ℤ)^2∣(p:ℤ)*b^(p-1) := (dvd_sub_right f2).mp e
  rw [sq] at fp
  have pb := (Nat.prime_iff_prime_int.mp pP).dvd_of_dvd_pow
    ((mul_dvd_mul_iff_left (by exact_mod_cast pP.ne_zero : (p:ℤ)≠0)).mp fp)
  exact unitA pP ⟨l,el⟩ (ab ▸ dvd_add pb (dvd_mul_right ..))

theorem primitive_order_from_factor {x y:ℤ} {p k:ℕ} (pP:p.Prime) (po:Odd p)
    (co:IsCoprime x y) (big:p<(chordFactor (x^(p^k)) (y^(p^k)) p).natAbs) :
    ∃ q:ℕ, q.Prime ∧ (q:ℤ)∣x^(p^(k+1))-y^(p^(k+1)) ∧
      ¬(q:ℤ)∣y ∧ orderOf ((x:ZMod q)*(y:ZMod q)⁻¹)=p^(k+1) ∧ 2*p^(k+1)∣q-1 := by
  let a:=x^(p^k)
  let b:=y^(p^k)
  obtain ⟨q,qq,f,nz⟩ := prime_chord_factor pP po ((co.pow_left (m:=p^k)).pow_right (n:=p^k)) big
  letI : Fact q.Prime := ⟨qq⟩
  letI : Fact p.Prime := ⟨pP⟩
  have e : (q:ℤ)∣a^p-b^p := (chord_factorization a b p) ▸ dvd_mul_of_dvd_left f _
  have eq : (q:ℤ)∣x^(p^(k+1))-y^(p^(k+1)) := by simpa [a,b,pow_succ p k,pow_mul] using e
  have red := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr eq
  push_cast at red
  have no : ¬(q:ℤ)∣y := by
    intro d
    have zz := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr d
    rw [zz,zero_pow (pow_ne_zero _ pP.ne_zero),sub_zero] at red
    have xd : (q:ℤ)∣x := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp (eq_zero_of_pow_eq_zero red)
    exact (Nat.prime_iff_prime_int.mp qq).not_unit (co.isRelPrime xd d)
  have ny : (y:ZMod q)≠0 := mt (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp no
  let r := (x:ZMod q)/(y:ZMod q)
  have fin : r^(p^(k+1))=1 := (div_pow ..).trans ((div_eq_one_iff_eq (pow_ne_zero _ ny)).mpr (sub_eq_zero.mp red))
  have non : r^(p^k)≠1 := by
    intro h
    have same := (div_eq_one_iff_eq (pow_ne_zero _ ny)).mp ((div_pow ..).symm.trans h)
    apply nz
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp
    push_cast
    exact sub_eq_zero.mpr same
  have order := orderOf_eq_prime_pow non fin
  have rn : r≠0 := by intro z; rw [z,zero_pow (pow_ne_zero _ pP.ne_zero)] at fin; exact zero_ne_one fin
  have dv : p^(k+1)∣q-1 := order ▸ orderOf_dvd_of_pow_eq_one (ZMod.pow_card_sub_one_eq_one rn)
  have q2 : q≠2 := by rintro rfl; have h := Nat.dvd_one.mp dv; simp [pP.ne_one,Nat.succ_ne_zero] at h
  have tq : 2∣q-1 := by obtain ⟨j,hj⟩ := qq.odd_of_ne_two q2; exact ⟨j,by omega⟩
  exact ⟨q,qq,eq,no,by simpa only [r,div_eq_mul_inv] using order,
    ((Nat.prime_two.coprime_iff_not_dvd.mpr po.not_two_dvd_nat).pow_right _).mul_dvd_of_dvd_of_dvd tq dv⟩

end BealLayers.CommonOrders

namespace BealLayers.ChordSupport

open BealLayers.CommonOrders

/-- At each odd prime step the chord acquires a prime outside its old support. -/
theorem fresh_chord_prime {z x p : ℕ} (hx : 0 < x) (hlt : x < z)
    (hc : z.Coprime x) (hp : p.Prime) (ho : Odd p) :
    ∃ q : ℕ, q.Prime ∧ q ∣ z^p - x^p ∧ ¬ q ∣ z-x ∧ 2*p ∣ q-1 := by
  have hz : 0 < z := by omega
  have hg := Finset.sum_lt_sum (s := Finset.range p) (f := fun _ => (1:ℕ))
    (g := fun i => z^i * x^(p-1-i))
    (fun i _ => Nat.mul_pos (Nat.pow_pos hz) (Nat.pow_pos hx))
    (show ∃ i ∈ Finset.range p, 1 < z^i*x^(p-1-i) from by
      refine ⟨1, Finset.mem_range.mpr hp.one_lt, ?_⟩
      have h : 0 < x^(p-1-1) := by positivity
      rw [pow_one]
      nlinarith)
  have hg' : p < ∑ i ∈ Finset.range p, z^i * x^(p-1-i) := by simpa using hg
  have habs : (chordFactor (z:ℤ) (x:ℤ) p).natAbs =
      ∑ i ∈ Finset.range p, z^i * x^(p-1-i) := by
    unfold chordFactor
    norm_cast
  have big : p < (chordFactor ((z:ℤ)^(p^0)) ((x:ℤ)^(p^0)) p).natAbs := by
    simpa only [pow_zero,pow_one,habs] using hg'
  obtain ⟨q,qq,div,unit,order,cong⟩ := primitive_order_from_factor hp ho (hc.cast (R:=ℤ)) big
  simp only [Nat.zero_add,pow_one,Int.cast_natCast] at div unit order cong
  have le := Nat.pow_le_pow_left hlt.le p
  have qdiv : q ∣ z^p-x^p := by
    rw [← Int.natCast_dvd_natCast,Int.natCast_sub le]
    exact_mod_cast div
  refine ⟨q,qq,qdiv,?_,cong⟩
  intro old
  let : Fact q.Prime := ⟨qq⟩
  have equal := (ZMod.natCast_eq_zero_iff (z-x) q).mpr old
  rw [Nat.cast_sub hlt.le,sub_eq_zero] at equal
  have nx : (x:ZMod q) ≠ 0 := by
    intro zero
    have qx := (ZMod.natCast_eq_zero_iff x q).mp zero
    exact unit (by exact_mod_cast qx)
  rw [equal,mul_inv_cancel₀ nx,orderOf_one] at order
  exact hp.ne_one order.symm

end BealLayers.ChordSupport

namespace BealLayers.LocalGlobal

private theorem power_gap_height {C D r : ℕ} (dp : 0 < D) (dc : D < C) (rg : 2 ≤ r) :
    r*(C-D) < C^r-D^r := by
  have cp : 0 < C := by omega
  have gain := Finset.sum_lt_sum (s := Finset.range r) (f := fun _ => (1:ℕ))
    (g := fun j => C^j*D^(r-1-j))
    (fun j _ => Nat.mul_pos (pow_pos cp _) (pow_pos dp _))
    (show ∃ j ∈ Finset.range r, 1 < C^j*D^(r-1-j) from by
      refine ⟨1,Finset.mem_range.mpr (by omega),?_⟩
      rw [pow_one]
      have := pow_pos dp (r-1-1)
      nlinarith)
  simp only [Finset.sum_const, Finset.card_range, smul_eq_mul,mul_one] at gain
  rw [←geom_sum₂_mul_of_ge dc.le r]
  exact Nat.mul_lt_mul_of_pos_right gain (by omega)

/-- The product of the required local contact moduli already separates
every positive ordinary root of the other input from C. -/
theorem mixed_contact_no_integer_residue {A B C i j r : ℕ} (ap : 0 < A)
    (rg : 2 ≤ r) (eq : A^i+B^j=C^r) :
    ¬ ∃ D : ℕ, 0 < D ∧ D^r=B^j ∧ ∀ q ∈ A.primeFactors,
      D ≡ C [MOD q^(i*A.factorization q-r.factorization q)] := by
  rintro ⟨D,dp,root,res⟩
  have ai := pow_pos ap i
  have small : D^r < C^r := by omega
  have dc : D < C := lt_of_not_ge fun h => small.not_ge (Nat.pow_le_pow_left h r)
  have diff : C^r-D^r=A^i := by omega
  have rp : 0 < r := by omega
  have gap := Nat.sub_pos_of_lt dc
  have div : A^i ∣ r*(C-D) := (Nat.factorization_le_iff_dvd ai.ne' (Nat.mul_pos rp gap).ne').mp (by
    intro q
    rw [Nat.factorization_pow,Finsupp.smul_apply,smul_eq_mul]
    by_cases hit : q ∈ A.primeFactors
    · have qq := Nat.prime_of_mem_primeFactors hit
      have h := (qq.pow_dvd_iff_le_factorization gap.ne').mp
        ((Nat.modEq_iff_dvd' dc.le).mp (res q hit))
      rw [Nat.factorization_mul rp.ne' gap.ne',Finsupp.add_apply]
      omega
    · have zero : A.factorization q=0 := Finsupp.notMem_support_iff.mp (by simpa using hit)
      simp [zero])
  have upper := power_gap_height dp dc rg
  rw [diff] at upper
  exact upper.not_ge (Nat.le_of_dvd (Nat.mul_pos rp gap) div)

/-- For odd prime output degree, if the other summand has an ordinary
root, one input prime already separates that root from C modulo q. -/
theorem mixed_integer_root_fresh_chord {A B C D i j r : ℕ} (ap : 0 < A)
    (dp : 0 < D) (rr : r.Prime) (od : Odd r) (ac : A.Coprime C)
    (eq : A^i+B^j=C^r) (root : D^r=B^j) :
    ∃ q ∈ A.primeFactors, 2*r ∣ q-1 ∧ ¬ D ≡ C [MOD q] := by
  have ai := pow_pos ap i
  have small : D^r < C^r := by omega
  have dc : D < C := lt_of_not_ge fun h => small.not_ge (Nat.pow_le_pow_left h r)
  have diff : C^r-D^r=A^i := by omega
  have cd : C.Coprime D := by
    by_contra h
    obtain ⟨q,qq,qc,qd⟩ := Nat.Prime.not_coprime_iff_dvd.mp h
    have qa : q ∣ A^i := diff ▸ Nat.dvd_sub (qc.trans (dvd_pow_self C rr.ne_zero))
      (qd.trans (dvd_pow_self D rr.ne_zero))
    exact (Nat.not_coprime_of_dvd_of_dvd qq.one_lt (qq.dvd_of_dvd_pow qa) qc) ac
  obtain ⟨q,qq,hit,old,per⟩ := BealLayers.ChordSupport.fresh_chord_prime dp dc cd rr od
  rw [diff] at hit
  exact ⟨q,qq.mem_primeFactors (qq.dvd_of_dvd_pow hit) ap.ne',per,
    fun h => old ((Nat.modEq_iff_dvd' dc.le).mp h)⟩

end BealLayers.LocalGlobal

namespace BealLayers.LocalGlobal

private theorem digits_at_contact {q C : ℕ} [Fact q.Prime] {z : ℤ_[q]}
    (nz : z ≠ (C : ℤ_[q])) (k : ℕ) :
    PadicInt.toZModPow k z = (C : ZMod (q^k)) ↔ k ≤ (z-(C:ℤ_[q])).valuation := by
  rw [← map_natCast (PadicInt.toZModPow k), ← sub_eq_zero, ← map_sub,
    ← RingHom.mem_ker, PadicInt.ker_toZModPow]
  exact PadicInt.mem_span_pow_iff_le_valuation _ (sub_ne_zero.mpr nz) _

/-- The local root at C has precisely the stated common initial digits
with C. The next digit separates them. -/
theorem mixed_input_exact_digits {q A B C i j r : ℕ} [Fact q.Prime] (ap : 0 < A)
    (rp : 0 < r) (ac : A.Coprime C) (qa : q ∣ A) (eq : A^i+B^j=C^r)
    (margin : 2*r.factorization q < i*A.factorization q) :
    ∃! z : ℤ_[q], z^r=(B:ℤ_[q])^j ∧ ∀ k : ℕ,
      (PadicInt.toZModPow k z = (C : ZMod (q^k)) ↔ k ≤ i*A.factorization q-r.factorization q) := by
  obtain ⟨z,⟨root,nz,depth⟩,uniq⟩ := mixed_input_contact ap rp ac qa eq margin
  refine ⟨z,⟨root,fun k => (digits_at_contact nz k).trans (by omega)⟩,?_⟩
  rintro w ⟨wr,wd⟩
  have wn : w ≠ (C : ℤ_[q]) := by
    rintro rfl
    have bad := (wd (i*A.factorization q-r.factorization q+1)).mp (map_natCast _ _)
    omega
  have cut := fun k => ((digits_at_contact wn k).symm.trans (wd k))
  have h₁ := (cut (w-(C:ℤ_[q])).valuation).mp le_rfl
  have h₂ := (cut (i*A.factorization q-r.factorization q)).mpr le_rfl
  exact uniq w ⟨wr,wn,by omega⟩

end BealLayers.LocalGlobal

namespace BealLayers.RootGluing

private theorem compatible_powers_injective {K : Type*} [CommGroupWithZero K] {a b : K}
    {j r : ℕ} (rp : 0<r) (co : j.Coprime r) (hr : a^r=b^r) (hj : a^j=b^j) :
    a=b := by
  by_cases zero : b=0
  · rw [zero,zero_pow rp.ne'] at hr
    exact (pow_eq_zero_iff rp.ne').mp hr |>.trans zero.symm
  · apply (div_eq_one_iff_eq zero).mp
    apply (pow_eq_one_iff_of_coprime co).mp
    exact ⟨by rw [div_pow,hj,div_self (pow_ne_zero _ zero)],
      by rw [div_pow,hr,div_self (pow_ne_zero _ zero)]⟩

/-- Compatible coprime powers in the p-adic integers have a unique common
base. The field Bézout root is integral since its positive r-th power is. -/
theorem padic_coprime_untwist {q j r : ℕ} [Fact q.Prime] {b z : ℤ_[q]}
    (rp : 0<r) (eq : z^r=b^j) (co : j.Coprime r := by decide) :
    ∃! w : ℤ_[q], w^r=b ∧ w^j=z := by
  have e : (b:ℚ_[q])^j=(z:ℚ_[q])^r := congrArg (fun x:ℤ_[q] => (x:ℚ_[q])) eq.symm
  obtain ⟨t,bp,zp⟩ := (pow_eq_pow_iff_of_coprime co).mp e
  have small : ‖t‖≤1 := by
    apply (pow_le_pow_iff_left₀ (norm_nonneg t) zero_le_one rp.ne').mp
    simpa only [←norm_pow,←bp,one_pow] using (b.property : ‖(b:ℚ_[q])‖≤1)
  let w : ℤ_[q] := ⟨t,small⟩
  have wr : w^r=b := Subtype.ext bp.symm
  have wj : w^j=z := Subtype.ext zp.symm
  refine ⟨w,⟨wr,wj⟩,?_⟩
  rintro v ⟨vr,vj⟩
  apply Subtype.ext
  exact compatible_powers_injective rp co
    (congrArg (fun x:ℤ_[q] => (x:ℚ_[q])) (vr.trans wr.symm))
    (congrArg (fun x:ℤ_[q] => (x:ℚ_[q])) (vj.trans wj.symm))

end BealLayers.RootGluing

namespace BealLayers.LocalGlobal

open BealLayers.RootGluing

private theorem untwist_contact_predicate {q j r : ℕ} [Fact q.Prime] {b : ℤ_[q]}
    (P : ℤ_[q] → Prop) (rp : 0<r) (co : j.Coprime r)
    (contact : ∃! z : ℤ_[q], z^r=b^j ∧ P z) :
    ∃! w : ℤ_[q], w^r=b ∧ P (w^j) := by
  obtain ⟨z,⟨zp,zpP⟩,hz⟩ := contact
  obtain ⟨w,⟨wr,wj⟩,hw⟩ := padic_coprime_untwist rp zp co
  refine ⟨w,⟨wr,wj ▸ zpP⟩,?_⟩
  rintro v ⟨vr,vp⟩
  exact hw v ⟨vr,hz (v^j) ⟨by rw [pow_right_comm,vr],vp⟩⟩

/-- With prime output exponent, contact and its unique untwisting hold
at every prime of the first input. -/
theorem mixed_prime_input_untwisted_contact {q A B C i j r : ℕ} [Fact q.Prime]
    (ap : 0<A) (ig : 3 ≤ i) (rr : r.Prime) (co : j.Coprime r) (ac : A.Coprime C)
    (qa : q∣A) (eq : A^i+B^j=C^r) :
    ∃! w : ℤ_[q], w^r=(B:ℤ_[q]) ∧ w^j ≠ (C:ℤ_[q]) ∧
      (w^j-(C:ℤ_[q])).valuation+r.factorization q=i*A.factorization q := by
  exact untwist_contact_predicate _ rr.pos co (mixed_prime_input_contact ap ig rr ac qa eq)

end BealLayers.LocalGlobal

theorem OMA.solution : OMA.R_BealConjecture_beal_conjecture_R2_H1_R2.H2 := by
  classical
  intro A B C ap bp cp ac eq
  have bc : B.Coprime C := by
    apply Nat.coprime_of_dvd'
    intro q qq qb qc
    have div : q∣C^11-B^5 := Nat.dvd_sub
      (dvd_pow qc (by decide : 11≠0)) (dvd_pow qb (by decide : 5≠0))
    rw [←eq,Nat.add_sub_cancel] at div
    exact ((Nat.not_coprime_of_dvd_of_dvd qq.one_lt (qq.dvd_of_dvd_pow div) qc) ac).elim
  have rev : B^5+A^3=C^11 := (Nat.add_comm _ _).trans eq
  have orderle {q:ℕ} (qq:q.Prime) : (11:ℕ).factorization q≤1 := by
    by_cases h : q=11
    · subst q; simp [(by decide : Nat.Prime 11).factorization_self]
    · rw [Nat.factorization_eq_zero_of_not_dvd (fun d => h ((Nat.prime_dvd_prime_iff_eq qq
        (by decide : Nat.Prime 11)).mp d))]
      omega
  constructor
  · refine ⟨?_,BealLayers.LocalGlobal.mixed_contact_no_integer_residue ap (by decide : 2≤11) eq,?_⟩
    · intro q hit hq
      have qa := Nat.dvd_of_mem_primeFactors hit
      have ord := hq.out.factorization_pos_of_dvd ap.ne' qa
      have low := orderle hq.out
      exact ⟨BealLayers.LocalGlobal.mixed_input_exact_digits ap (by decide : 0<11) ac qa eq (by omega),
        BealLayers.LocalGlobal.mixed_prime_input_untwisted_contact ap (by decide : 3≤3)
          (by decide : Nat.Prime 11) (by decide : Nat.Coprime 5 11) ac qa eq⟩
    · intro D dp root
      exact BealLayers.LocalGlobal.mixed_integer_root_fresh_chord ap dp
        (by decide : Nat.Prime 11) (by decide : Odd 11) ac eq root
  · refine ⟨?_,BealLayers.LocalGlobal.mixed_contact_no_integer_residue bp (by decide : 2≤11) rev,?_⟩
    · intro q hit hq
      have qb := Nat.dvd_of_mem_primeFactors hit
      have ord := hq.out.factorization_pos_of_dvd bp.ne' qb
      have low := orderle hq.out
      exact ⟨BealLayers.LocalGlobal.mixed_input_exact_digits bp (by decide : 0<11) bc qb rev (by omega),
        BealLayers.LocalGlobal.mixed_prime_input_untwisted_contact bp (by decide : 3≤5)
          (by decide : Nat.Prime 11) (by decide : Nat.Coprime 3 11) bc qb rev⟩
    · intro D dp root
      exact BealLayers.LocalGlobal.mixed_integer_root_fresh_chord bp dp
        (by decide : Nat.Prime 11) (by decide : Odd 11) bc rev root
