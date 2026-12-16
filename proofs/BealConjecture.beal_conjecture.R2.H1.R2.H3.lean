import OMAReductions.R_BealConjecture_beal_conjecture_R2_H1_R2
import Mathlib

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

/- Positive integer powers detected on the finite prime support of their value. -/

namespace BealLayers.LocalGlobal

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

/-- If the other summand has an ordinary root, a prime-power first base
forces the output root and the other root to be consecutive. -/
theorem mixed_prime_power_integer_root_gap {A B C D i j r p a : ℕ} (pp : p.Prime)
    (shape : A=p^a) (dp : 0<D) (rr : r.Prime) (od : Odd r) (ac : A.Coprime C)
    (eq : A^i+B^j=C^r) (root : D^r=B^j) : C=D+1 := by
  have ap : 0<A := shape ▸ pow_pos pp.pos _
  obtain ⟨q,hit,_,fresh⟩ := mixed_integer_root_fresh_chord ap dp rr od ac eq root
  have qq := Nat.prime_of_mem_primeFactors hit
  have qA := Nat.dvd_of_mem_primeFactors hit
  obtain rfl := (Nat.prime_dvd_prime_iff_eq qq pp).mp (qq.dvd_of_dvd_pow (shape ▸ qA : q∣p^a))
  have ai := pow_pos ap i
  have high : D^r<C^r := by omega
  have dc : D<C := lt_of_not_ge (fun h => high.not_ge (Nat.pow_le_pow_left h r))
  have diff : C^r-D^r=A^i := by omega
  have gap : C-D∣A^i := by
    rw [←diff,←geom_sum₂_mul_of_ge dc.le r]
    exact dvd_mul_left _ _
  have unit : C-D=1 := by
    by_contra bad
    obtain ⟨s,ss,sd⟩ := Nat.exists_prime_and_dvd bad
    have sa := ss.dvd_of_dvd_pow (sd.trans gap)
    have same := (Nat.prime_dvd_prime_iff_eq ss qq).mp (ss.dvd_of_dvd_pow (shape ▸ sa : s∣q^a))
    exact fresh ((Nat.modEq_iff_dvd' dc.le).mpr (same ▸ sd))
  omega

/-- Two positive summand roots cannot both lie one below the output
root of an odd-prime-degree equation on prime-power bases. -/
theorem mixed_prime_power_root_pair_impossible {A B C X Y i j r : ℕ}
    (pa : IsPrimePow A) (pb : IsPrimePow B) (ac : A.Coprime C) (bc : B.Coprime C)
    (xp : 0<X) (yp : 0<Y) (rr : r.Prime) (od : Odd r)
    (rx : X^r=A^i) (ry : Y^r=B^j) : A^i+B^j≠C^r := by
  intro eq
  obtain ⟨p,a,pp,_,pA⟩ := (isPrimePow_nat_iff A).mp pa
  obtain ⟨q,b,qq,_,qB⟩ := (isPrimePow_nat_iff B).mp pb
  have cy := mixed_prime_power_integer_root_gap pp pA.symm yp rr od ac eq ry
  have cx := mixed_prime_power_integer_root_gap qq qB.symm xp rr od bc ((Nat.add_comm _ _).trans eq) rx
  have equalRoots : Y=X := by omega
  have twice : X^r+X^r=C^r := by simpa only [←rx,←ry,equalRoots] using eq
  have cop : X.Coprime C := by rw [cx,Nat.coprime_self_add_right]; simp
  have xd : X∣C^r := twice ▸ dvd_add (dvd_pow_self _ rr.ne_zero) (dvd_pow_self _ rr.ne_zero)
  have one := Nat.eq_one_of_dvd_coprimes (cop.pow_right r) dvd_rfl xd
  rw [one,one_pow,show C=2 by omega] at twice
  have large := Nat.pow_le_pow_right (by decide : 0<2) rr.two_le
  omega

/-- Pairwise coprimality with the output follows from primitive positive
input powers, so the two-root obstruction only needs primitive inputs. -/
theorem mixed_prime_power_base_roots_impossible {A B C X Y i j r : ℕ}
    (pa : IsPrimePow A) (pb : IsPrimePow B) (ix : 0 < i) (jy : 0 < j) (ab : A.Coprime B)
    (xp : 0<X) (yp : 0<Y) (rr : r.Prime) (od : Odd r)
    (rx : X^r=A^i) (ry : Y^r=B^j) : A^i+B^j≠C^r := by
  intro eq
  have cop {a b c m n : ℕ} (co : a.Coprime b) (mp : 0 < m) (power : a^m+b^n=c^r) : a.Coprime c := by
    by_contra bad
    obtain ⟨q,qq,da,dc⟩ := Nat.Prime.not_coprime_iff_dvd.mp bad
    have left := da.trans (dvd_pow_self a mp.ne')
    have both : q∣a^m+b^n := power ▸ dc.trans (dvd_pow_self c rr.ne_zero)
    exact (Nat.not_coprime_of_dvd_of_dvd qq.one_lt da (qq.dvd_of_dvd_pow ((Nat.dvd_add_right left).mp both))) co
  exact mixed_prime_power_root_pair_impossible pa pb (cop ab ix eq)
    (cop ab.symm jy ((Nat.add_comm _ _).trans eq)) xp yp rr od rx ry eq

end BealLayers.LocalGlobal

namespace BealLayers.LocalGlobal

/-- A prime-power residue class cannot become an r-th power by raising
to any exponent prime to the prime r. -/
private theorem nonresidue_forces_exponent {K : Type*} [Field K] {a c : K} {m r : ℕ}
    (rr : r.Prime) (bad : ¬∃ x : K, x^r=a) (eq : a^m=c^r) : r∣m := by
  by_contra no
  have co := (rr.coprime_iff_not_dvd.mpr no).symm
  obtain ⟨x,h,_⟩ := (pow_eq_pow_iff_of_coprime co).mp eq
  exact bad ⟨x,h.symm⟩

/-- Reducing a two-prime sum on its opposite supports simultaneously
forces both exponents to contain the output prime exponent. -/
theorem two_prime_power_nonresidues_force_exponents {p q m n C r : ℕ}
    (pp : p.Prime) (qq : q.Prime) (rr : r.Prime) (mp : 0 < m) (np : 0 < n)
    (qnr : ¬∃ x : ZMod p, x^r=(q:ZMod p)) (pnr : ¬∃ x : ZMod q, x^r=(p:ZMod q))
    (eq : p^m+q^n=C^r) : r∣m ∧ r∣n := by
  let : Fact p.Prime := ⟨pp⟩
  let : Fact q.Prime := ⟨qq⟩
  constructor
  · apply nonresidue_forces_exponent rr pnr (c:=(C:ZMod q))
    simpa only [Nat.cast_add,Nat.cast_pow,ZMod.natCast_self,zero_pow np.ne',add_zero] using
      congrArg (fun x:ℕ => (x:ZMod q)) eq
  · apply nonresidue_forces_exponent rr qnr (c:=(C:ZMod p))
    simpa only [Nat.cast_add,Nat.cast_pow,ZMod.natCast_self,zero_pow mp.ne',zero_add] using
      congrArg (fun x:ℕ => (x:ZMod p)) eq

end BealLayers.LocalGlobal

namespace BealLayers.LocalGlobal

/-- If the two prime bases are mutual power nonresidues, no positive
input exponents can make their sum a power of the specified odd prime degree. -/
theorem mutual_nonresidue_prime_powers_excluded {p q m n C r : ℕ}
    (pp : p.Prime) (qq : q.Prime) (rr : r.Prime) (od : Odd r)
    (mp : 0 < m) (np : 0 < n) (qnr : ¬ ∃ x : ZMod p, x^r=(q:ZMod p))
    (pnr : ¬ ∃ x : ZMod q, x^r=(p:ZMod q)) : p^m+q^n ≠ C^r := by
  intro eq
  obtain ⟨⟨a,ma⟩,⟨b,nb⟩⟩ := two_prime_power_nonresidues_force_exponents pp qq rr mp np qnr pnr eq
  have ne : p ≠ q := by
    rintro rfl
    exact qnr ⟨0,by simp [rr.ne_zero]⟩
  have isp {s : ℕ} (sp : s.Prime) : IsPrimePow s :=
    (isPrimePow_nat_iff s).mpr ⟨s,1,sp,by decide,pow_one s⟩
  exact mixed_prime_power_base_roots_impossible (isp pp) (isp qq) mp np
    (pp.coprime_iff_not_dvd.mpr (fun h => ne ((Nat.prime_dvd_prime_iff_eq pp qq).mp h)))
    (pow_pos pp.pos a) (pow_pos qq.pos b) rr od
    (by rw [←pow_mul,ma,Nat.mul_comm a r]) (by rw [←pow_mul,nb,Nat.mul_comm b r]) eq

/-- This exclusion also applies to any output degree divisible by the
specified odd prime. -/
theorem mutual_nonresidue_prime_powers_exclude_multiple {p q m n C r e : ℕ}
    (pp : p.Prime) (qq : q.Prime) (rr : r.Prime) (od : Odd r)
    (mp : 0 < m) (np : 0 < n) (qnr : ¬ ∃ x : ZMod p, x^r=(q:ZMod p))
    (pnr : ¬ ∃ x : ZMod q, x^r=(p:ZMod q)) (re : r ∣ e) : p^m+q^n ≠ C^e := by
  obtain ⟨k,rfl⟩ := re
  rw [Nat.mul_comm r k,pow_mul]
  exact mutual_nonresidue_prime_powers_excluded pp qq rr od mp np qnr pnr

end BealLayers.LocalGlobal

theorem OMA.solution : OMA.R_BealConjecture_beal_conjecture_R2_H1_R2.H3 := by
  intro p q m n C r e pp qq rr odd mp np qnr pnr re
  exact BealLayers.LocalGlobal.mutual_nonresidue_prime_powers_exclude_multiple pp qq rr odd mp np qnr pnr re
