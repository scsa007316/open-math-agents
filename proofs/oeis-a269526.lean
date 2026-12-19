import OMAStatements.S_oeis_a269526
import Mathlib
open Bool (or_eq_true)
open Nat (mul_succ testBit_or)
open PowerSeries (coeff)
/- Jones's A269526, in the zero-based A274528 convention. The general
periodicity argument specializes the forbidden-sequence theorem of Dress,
Flammenkamp and Pink, with later proofs by Landman and Askgaard. The final
column certificate disproves Conjecture 26 of Dekking, Shallit and Sloane,
Queens in Exile (2020). -/
set_option maxRecDepth 10000 in
set_option maxHeartbeats 800000 in
section
namespace QueenMath
open OMA.S_oeis_a269526

private theorem mex_exists (s : Finset ℕ) : ∃ x : ℕ, x∉s := by
  refine ⟨s.sup id+1, ?_⟩
  intro h
  have hh : s.sup id+1 ≤ s.sup id := Finset.le_sup (f:=id) h
  omega

theorem mex_eq_iff (s : Finset ℕ) (x : ℕ) :
    mex s=x ↔ x∉s ∧ ∀ y<x,y∈s := by
  change sInf {n : ℕ | n∉s}=x ↔ _
  constructor
  · rintro rfl
    refine ⟨Nat.sInf_mem (mex_exists s), ?_⟩
    intro y hy
    by_contra hn
    exact (Nat.not_le_of_lt hy) (Nat.sInf_le (s:={n : ℕ | n∉s}) hn)
  · rintro ⟨hn,hl⟩
    apply Nat.le_antisymm (Nat.sInf_le (s:={n : ℕ | n∉s}) hn)
    apply Nat.le_of_not_gt
    exact fun hh => (Nat.sInf_mem (s:={n : ℕ | n∉s}) (mex_exists s)) (hl _ hh)

theorem law_T : Law T := by
  intro c r
  rw [T]
  congr 1
  congr 1
  · unfold used
    apply Finset.image_congr
    intro i hi
    simp [Finset.mem_range.1 hi]
  · unfold external
    apply Finset.biUnion_congr rfl
    intro j hj
    simp [Finset.mem_range.1 hj]

end QueenMath

namespace QueenMath
open OMA.S_oeis_a269526

def shift (d : ℕ) (s : Finset ℕ) := s.image (·+d)
def pad (d : ℕ) (s : Finset ℕ) := Finset.range d ∪ shift d s

theorem external_shift_of (F : ℕ → ℕ → ℕ) (c r d : ℕ) (hr : c ≤ r)
    (hf : ∀ j<c, ∀ t ≥ r-(c-j), F j (t+d)=F j t+d) :
    external F c (r+d)=shift d (external F c r) := by
  classical
  ext x
  simp only [external,shift,Finset.mem_biUnion, Finset.mem_range, Finset.mem_image]
  constructor
  · rintro ⟨j,hj,hx⟩
    have hle : c-j ≤ r := by omega
    have hle' : c-j ≤ r+d := by omega
    rw [if_pos hle'] at hx
    simp only [Finset.mem_union,Finset.mem_insert,Finset.mem_singleton] at hx
    have hh : ∀ t ≥ r-(c-j), F j (t+d)=F j t+d := hf j hj
    have ha : r+d+(c-j)=(r+(c-j))+d := by omega
    have hb : r+d-(c-j)=(r-(c-j))+d := by omega
    rw [ha,hb,hh r (by omega),hh (r+(c-j)) (by omega),hh _ le_rfl] at hx
    rcases hx with (hx | hx) | hx
    · exact ⟨_,⟨j,hj,by simp [hle]⟩,hx.symm⟩
    · exact ⟨_,⟨j,hj,by simp [hle]⟩,hx.symm⟩
    · exact ⟨_,⟨j,hj,by simp [hle]⟩,hx.symm⟩
  · rintro ⟨y,⟨j,hj,hy⟩,rfl⟩
    refine ⟨j,hj,?_⟩
    have hle : c-j ≤ r := by omega
    have hle' : c-j ≤ r+d := by omega
    have hh : ∀ t ≥ r-(c-j), F j (t+d)=F j t+d := hf j hj
    rw [if_pos hle] at hy
    rw [if_pos hle',show r+d+(c-j)=(r+(c-j))+d by omega,
      show r+d-(c-j)=(r-(c-j))+d by omega,hh r (by omega),hh (r+(c-j)) (by omega),hh _ le_rfl]
    simp only [Finset.mem_union,Finset.mem_insert,Finset.mem_singleton] at *
    rcases hy with (rfl | rfl) | rfl <;> tauto

private lemma mex_pad (d : ℕ) (s : Finset ℕ) : mex (pad d s)=mex s+d := by
  have hs := (mex_eq_iff s (mex s)).1 rfl
  apply (mex_eq_iff _ _).2
  constructor
  · simp [pad,shift,hs.1]
  · intro x hx
    by_cases hxd : x<d
    · exact Finset.mem_union_left _ (Finset.mem_range.2 hxd)
    · exact Finset.mem_union_right _ (Finset.mem_image.2 ⟨x-d,hs.2 _ (by omega),by omega⟩)

private lemma used_succ (F : ℕ → ℕ → ℕ) (c r : ℕ) :
    used F c (r+1)=insert (F c r) (used F c r) := by simp [used,Finset.range_add_one]

theorem propagate {F : ℕ → ℕ → ℕ} (h : Law F) (c R d : ℕ)
    (hu : used F c (R+d)=pad d (used F c R))
    (he : ∀ r ≥ R, external F c (r+d)=shift d (external F c r)) :
    ∀ r ≥ R, F c (r+d)=F c r+d := by
  have step (r : ℕ) (hr : R ≤ r) (hu' : used F c (r+d)=pad d (used F c r)) :
      F c (r+d)=F c r+d := by
    rw [h c (r+d),h c r,hu',he r hr,←mex_pad]
    congr 1
    simp [pad,shift,Finset.image_union,Finset.union_assoc]
  intro r hr
  apply step r hr
  induction r,hr using Nat.le_induction with
  | base => exact hu
  | succ r hr ih =>
    rw [show r+1+d=r+d+1 by omega,used_succ,used_succ,step r hr ih,ih]
    simp [pad,shift,Finset.union_insert]
end QueenMath

namespace QueenMath
open OMA.S_oeis_a269526

private lemma fresh {F} (h : Law F) (c r : ℕ) :
    F c r ∉ used F c r ∪ external F c r :=
  ((mex_eq_iff _ _).1 (h c r).symm).1

private lemma mex_le_of_free {F} (h : Law F) (c r x : ℕ)
    (hx : x ∉ used F c r ∪ external F c r) : F c r ≤ x := by
  by_contra! hn
  exact hx (((mex_eq_iff _ _).1 (h c r).symm).2 _ hn)

private lemma used_inj {F} (h : Law F) (c : ℕ) : Function.Injective (F c) := by
  intro i j hij
  by_contra hn
  rcases lt_or_gt_of_ne hn with hlt | hgt
  · exact fresh h c j (Finset.mem_union_left _ (Finset.mem_image.2
      ⟨i,Finset.mem_range.2 hlt,hij⟩))
  · exact fresh h c i (Finset.mem_union_left _ (Finset.mem_image.2
      ⟨j,Finset.mem_range.2 hgt,hij.symm⟩))

private lemma used_card {F} (h : Law F) (c r : ℕ) : (used F c r).card=r := by
  simp [used,Finset.card_image_of_injective _ (used_inj h c)]

private lemma ext_card (F : ℕ → ℕ → ℕ) (c r : ℕ) : (external F c r).card ≤ 3*c := by
  unfold external
  apply Finset.card_biUnion_le.trans
  calc
    _ ≤ ∑ _j ∈ Finset.range c, 3 := by
      apply Finset.sum_le_sum
      intro j hj
      apply (Finset.card_union_le _ _).trans
      have h2 : ({F j r,F j (r+(c-j))} : Finset ℕ).card ≤ 2 := Finset.card_le_two
      split <;> simp <;> omega
    _ = _ := by simp [Nat.mul_comm]

private lemma upper {F} (h : Law F) (c r : ℕ) : F c r ≤ r+3*c := by
  have hs := (mex_eq_iff _ _).1 (h c r).symm
  have hh : Finset.range (F c r) ⊆ used F c r ∪ external F c r :=
    fun x hx => hs.2 x (Finset.mem_range.1 hx)
  have hz := (Finset.card_le_card hh).trans (Finset.card_union_le _ _)
  rw [Finset.card_range,used_card h] at hz
  have hce := ext_card F c r
  omega

private lemma extent {F} (h : Law F) (c r x : ℕ) (hx : x∈used F c r) : x<r+3*c := by
  obtain ⟨i,hi,rfl⟩ := Finset.mem_image.1 hx
  have hi' := Finset.mem_range.1 hi
  have := upper h c i
  omega

private lemma missing {F} (h : Law F) (c B : ℕ)
    (he : ∀ t x, x ∈ external F c t → t ≤ x+B)
    (r x : ℕ) (hx : x∉used F c r) : r ≤ x+B+1+3*c := by
  have bound : used F c r ⊆ Finset.range (x+B+1+3*c) := by
    intro y hmem
    obtain ⟨t,ht,rfl⟩ := Finset.mem_image.1 hmem
    have htr := Finset.mem_range.1 ht
    apply Finset.mem_range.2
    by_cases hsmall : t ≤ x+B
    · have := upper h c t; omega
    · have hfree : x ∉ used F c t ∪ external F c t := by
        intro hi
        rcases Finset.mem_union.1 hi with hu | hext
        · obtain ⟨i,hi,heq⟩ := Finset.mem_image.1 hu
          exact hx (Finset.mem_image.2 ⟨i,Finset.mem_range.2 ((Finset.mem_range.1 hi).trans htr),heq⟩)
        · exact hsmall (he _ _ hext)
      have := mex_le_of_free h c t x hfree
      omega
  simpa only [used_card h,Finset.card_range] using Finset.card_le_card bound

private lemma earlier_bounds {F : ℕ → ℕ → ℕ} (c B : ℕ)
    (hf : ∀ j<c, ∀ t, t ≤ F j t+B) :
    ∀ r x, x∈external F c r → r ≤ x+(B+c) := by
  intro r x hx
  obtain ⟨j,hj,hjmem⟩ := Finset.mem_biUnion.1 hx
  have h := hf j (Finset.mem_range.1 hj)
  rcases Finset.mem_union.1 hjmem with hs | hs
  · simp only [Finset.mem_insert,Finset.mem_singleton] at hs
    rcases hs with rfl | rfl
    · have := h r; omega
    · have := h (r+(c-j)); omega
  · split at hs
    · have hx := Finset.mem_singleton.1 hs
      have := h (r-(c-j)); omega
    · simp at hs
end QueenMath

namespace QueenMath
open OMA.S_oeis_a269526

private def mask (F : ℕ → ℕ → ℕ) (c K r : ℕ) (i : Fin (2*K+1)) : Bool :=
  decide ((r-K+i.val) ∈ used F c r)

private lemma mask_collision (F : ℕ → ℕ → ℕ) (c K R P : ℕ) :
    ∃ a b : ℕ, a<b ∧ mask F c K (R+P*a)=mask F c K (R+P*b) := by
  obtain ⟨a,b,hab,he⟩ := Finite.exists_ne_map_eq_of_infinite (fun n : ℕ => mask F c K (R+P*n))
  rcases lt_or_gt_of_ne hab with h | h
  · exact ⟨a,b,h,he⟩
  · exact ⟨b,a,h,he.symm⟩

private lemma masks_translate {F} (h : Law F) (c K r d : ℕ)
    (hr : K ≤ r) (hK : 3*c ≤ K)
    (full : ∀ t x, x+K<t → x∈used F c t)
    (hm : mask F c K r=mask F c K (r+d)) :
    used F c (r+d)=pad d (used F c r) := by
  ext x
  by_cases hxd : x<d
  · exact iff_of_true (full _ _ (by omega))
      (Finset.mem_union_left _ (Finset.mem_range.2 hxd))
  · obtain ⟨y,hy⟩ := Nat.exists_eq_add_of_le (by omega : d ≤ x)
    have he : x=y+d := by omega
    rw [he]
    have hpad : y+d∈pad d (used F c r) ↔ y∈used F c r := by simp [pad,shift]
    rw [hpad]
    by_cases hlow : y+K<r
    · exact iff_of_true (full _ _ (by omega)) (full _ _ hlow)
    by_cases hhigh : r+3*c ≤ y
    · exact iff_of_false (fun hmem => by have := extent h c (r+d) _ hmem; omega)
        (fun hmem => by have := extent h c r _ hmem; omega)
    let i : Fin (2*K+1) := ⟨y-(r-K),by omega⟩
    have heq := congrFun hm i
    have h1 : r-K+i.val=y := by dsimp [i]; omega
    have h2 : r+d-K+i.val=y+d := by dsimp [i]; omega
    simpa only [mask,h1,h2,decide_eq_decide] using heq.symm

private lemma iterate_shift (f : ℕ → ℕ) (R P : ℕ) (h : ∀ r ≥ R,f (r+P)=f r+P)
    (m r : ℕ) (hr : R ≤ r) : f (r+P*m)=f r+P*m := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [mul_succ,←Nat.add_assoc,h _ (by omega),ih]
    omega

private def Coherent (F : ℕ → ℕ → ℕ) (c : ℕ) : Prop :=
  ∃ R P B : ℕ, 0<P ∧ ∀ j<c,
    (∀ r ≥ R, F j (r+P)=F j r+P) ∧ (∀ r, r ≤ F j r+B)

private lemma coherent {F} (h : Law F) (c : ℕ) : Coherent F c := by
  induction c with
  | zero => exact ⟨0,1,0,by decide, by omega⟩
  | succ c ih =>
    obtain ⟨R,P,B,hP,hold⟩ := ih
    let K := (B+c)+1+3*c
    let start := R+c+K
    have he := earlier_bounds c B (fun j hj => (hold j hj).2)
    have hfull (t x : ℕ) (hl : x+K<t) : x∈used F c t := by
      by_contra hn
      have := missing h c _ he t x hn
      dsimp [K] at hl
      omega
    obtain ⟨a,b,hab,hm⟩ := mask_collision F c K start P
    let s := start+P*a
    let d := P*(b-a)
    have hd : 0<d := Nat.mul_pos hP (by omega)
    have hx : s+d=start+P*b := by
      dsimp [s,d]
      rw [Nat.add_assoc,←Nat.mul_add]; congr 2; omega
    have hm' : mask F c K s=mask F c K (s+d) := hx ▸ hm
    have hsK : K ≤ s := by dsimp [s,start]; omega
    have hsR : R+c ≤ s := by dsimp [s,start]; omega
    have hmask := masks_translate h c K s d hsK (by dsimp [K]; omega) hfull hm'
    have hext (r : ℕ) (hr : s≤r) : external F c (r+d)=shift d (external F c r) := by
      apply external_shift_of F c r d (by omega)
      intro j hj t ht
      exact iterate_shift _ R P (hold j hj).1 (b-a) t (by omega)
    have hcol := propagate h c s d hmask hext
    refine ⟨s,d,B+K,hd,?_⟩
    intro j hj
    rcases Nat.eq_or_lt_of_le (by omega : j ≤ c) with rfl | hjc
    · refine ⟨hcol,?_⟩
      intro r
      have hfr : F j r ∉ used F j r := fun hu => fresh h _ _ (Finset.mem_union_left _ hu)
      have hn := missing h j _ he r (F j r) hfr
      dsimp [K]
      omega
    · refine ⟨?_,?_⟩
      · intro r hr
        exact iterate_shift _ R P (hold j hjc).1 (b-a) r (by omega)
      · intro r
        have := (hold j hjc).2 r
        omega

theorem all_periodic {F} (h : Law F) (c : ℕ) : AddPeriodic (F c) := by
  obtain ⟨R,P,B,hP,he⟩ := coherent h (c+1)
  exact ⟨R,P,hP,(he c (by omega)).1⟩

end QueenMath

namespace QueenMath
open OMA.S_oeis_a269526

private lemma iterate_diff (f : ℕ → ℕ) (R : ℕ) (C : ℤ)
    (h : ∀ r ≥ R,(f (r+16):ℤ)=(f r:ℤ)+C) (m r : ℕ) (hr : R ≤ r) :
    (f (r+16*m):ℤ)=(f r:ℤ)+m*C := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [mul_succ,←Nat.add_assoc,h _ (by omega),ih]
    push_cast; ring

theorem no_increment {f : ℕ → ℕ} (hp : AddPeriodic f)
    (hno : ¬∃ R : ℕ, ∀ r ≥ R,f (r+16)=f r+16) :
    ¬∃ (R : ℕ) (C : ℤ), ∀ r ≥ R,(f (r+16):ℤ)=(f r:ℤ)+C := by
  rintro ⟨R,C,h⟩
  obtain ⟨S,P,hP,hs⟩ := hp
  let r := max S R
  have h1 := iterate_diff f R C h P r (le_max_right _ _)
  have h2 : f (r+16*P)=f r+16*P := by
    simpa only [Nat.mul_comm P 16] using iterate_shift f S P hs 16 r (le_max_left _ _)
  rw [h2] at h1
  push_cast at h1
  have hP' : (P:ℤ)≠0 := by exact_mod_cast (Nat.ne_of_gt hP)
  have hC : C=16 := by
    have hz : (P:ℤ)*(C-16)=0 := by linarith
    exact sub_eq_zero.1 ((mul_eq_zero.1 hz).resolve_left hP')
  subst C
  apply hno
  exact ⟨R,fun r hr => by exact_mod_cast h r hr⟩

/-- The prescribed denominator forces an eventually constant 16-step difference. -/
theorem no_denominator {f : ℕ → ℕ}
    (hno : ¬∃ (R : ℕ) (C : ℤ), ∀ r ≥ R,(f (r+16):ℤ)=(f r:ℤ)+C) :
    ¬∃ q : Polynomial ℚ, PowerSeries.mk (fun r => (f r:ℚ)) *
      (1-PowerSeries.X) * (1-PowerSeries.X^16) = (q:PowerSeries ℚ) := by
  rintro ⟨q,hq⟩
  let A := PowerSeries.mk fun r => (f r:ℚ)
  let B := A*(1-PowerSeries.X)
  change B*(1-PowerSeries.X^16) = _ at hq
  have cb (n : ℕ) : coeff (n+1) B = (f (n+1):ℚ)-f n := by
    simp [B,A,mul_sub,PowerSeries.coeff_succ_mul_X]
  have step (n : ℕ) (hn : q.natDegree ≤ n) :
      (f (n+17):ℤ)-f (n+1)=(f (n+16):ℤ)-f n := by
    have he := congrArg (coeff (n+1+16)) hq
    simp only [mul_sub,mul_one,map_sub,Polynomial.coeff_coe,PowerSeries.coeff_mul_X_pow,
      Polynomial.coeff_eq_zero_of_natDegree_lt (by omega : q.natDegree<n+1+16)] at he
    rw [show n+1+16=(n+16)+1 by omega,cb,cb] at he
    have hrat : (f (n+17):ℚ)-f (n+1)=(f (n+16):ℚ)-f n := by
      change (f (n+17):ℚ)-f (n+16)-((f (n+1):ℚ)-f n)=0 at he
      linarith
    exact_mod_cast hrat
  apply hno
  refine ⟨q.natDegree,(f (q.natDegree+16):ℤ)-f q.natDegree,?_⟩
  intro r hr
  induction r,hr using Nat.le_induction with
  | base => omega
  | succ n hn ih =>
    rw [show n+1+16=n+17 by omega]
    have := step n hn
    omega
end QueenMath

namespace QueenMath
open OMA.S_oeis_a269526

theorem one_based_differences (k : ℕ) :
    ∃ R P : ℕ, 0<P ∧ ∀ n ≥ R, (A (n+P+1) k:ℤ)-A (n+P) k =
      (A (n+1) k:ℤ)-A n k := by
  obtain ⟨R,P,hP,h⟩ := all_periodic law_T (k-1)
  refine ⟨R+1,P,hP,?_⟩
  intro n hn
  have h1 := h n (by omega)
  have h2 := h (n-1) (by omega)
  unfold A
  rw [show n+P+1-1=n+P by omega,show n+P-1=(n-1)+P by omega,
    show n+1-1=n by omega,h1,h2]
  push_cast
  ring
end QueenMath

namespace QueenCertificate
-- Each byte is a proposed cell value, in order from the lowest byte.
def columnBytes : ℕ → ℕ
  | 0 => 0xe0dfdedddcdbdad9d8d7d6d5d4d3d2d1d0cfcecdcccbcac9c8c7c6c5c4c3c2c1c0bfbebdbcbbbab9b8b7b6b5b4b3b2b1b0afaeadacabaaa9a8a7a6a5a4a3a2a1a09f9e9d9c9b9a999897969594939291908f8e8d8c8b8a898887868584838281807f7e7d7c7b7a797877767574737271706f6e6d6c6b6a696867666564636261605f5e5d5c5b5a595857565554535251504f4e4d4c4b4a494847464544434241403f3e3d3c3b3a393837363534333231302f2e2d2c2b2a292827262524232221201f1e1d1c1b1a191817161514131211100f0e0d0c0b0a09080706050403020100
  | 1 => 0xdddcdfded9d8dbdad5d4d7d6d1d0d3d2cdcccfcec9c8cbcac5c4c7c6c1c0c3c2bdbcbfbeb9b8bbbab5b4b7b6b1b0b3b2adacafaea9a8abaaa5a4a7a6a1a0a3a29d9c9f9e99989b9a95949796919093928d8c8f8e89888b8a85848786818083827d7c7f7e79787b7a75747776717073726d6c6f6e69686b6a65646766616063625d5c5f5e59585b5a55545756515053524d4c4f4e49484b4a45444746414043423d3c3f3e39383b3a35343736313033322d2c2f2e29282b2a25242726212023221d1c1f1e19181b1a15141716111013120d0c0f0e09080b0a0504070601000302
  | 2 => 0xe1d9dbdadddcd7d6d3d8d0d2d5d4cfced1c9cbcacdccc7c6c3c8c0c2c5c4bfbec1b9bbbabdbcb7b6b3b8b0b2b5b4afaeb1a9abaaadaca7a6a3a8a0a2a5a49f9ea1999b9a9d9c97969398909295948f8e91898b8a8d8c87868388808285847f7e81797b7a7d7c77767378707275746f6e71696b6a6d6c67666368606265645f5e61595b5a5d5c57565358505255544f4e51494b4a4d4c47464348404245443f3e41393b3a3d3c37363338303235342f2e31292b2a2d2c27262328202225241f1e21191b1a1d1c17161318101215140f0e11090b0a0d0c070603080002050401
  | 3 => 0xdcddd7dbdad9d8d5d6d3d4ced2d1d0cfcccdc7cbcac9c8c5c6c3c4bec2c1c0bfbcbdb7bbbab9b8b5b6b3b4aeb2b1b0afacada7abaaa9a8a5a6a3a49ea2a1a09f9c9d979b9a9998959693948e9291908f8c8d878b8a8988858683847e8281807f7c7d777b7a7978757673746e7271706f6c6d676b6a6968656663645e6261605f5c5d575b5a5958555653544e5251504f4c4d474b4a4948454643443e4241403f3c3d373b3a3938353633342e3231302f2c2d272b2a2928252623241e2221201f1c1d171b1a1918151613140e1211100f0c0d070b0a090802060304010005
  | 4 => 0xdfd8dcd3d6dad9d4d7d5d1d0ced2cdcbcfc8ccc3c6cac9c4c7c5c1c0bec2bdbbbfb8bcb3b6bab9b4b7b5b1b0aeb2adabafa8aca3a6aaa9a4a7a5a1a09ea29d9b9f989c93969a9994979591908e928d8b8f888c83868a8984878581807e827d7b7f787c73767a7974777571706e726d6b6f686c63666a6964676561605e625d5b5f585c53565a5954575551504e524d4b4f484c43464a4944474541403e423d3b3f383c33363a3934373531302e322d2b2f282c23262a2924272521201e221d1b1f181c13161a1914171511100e0c0d0b1206090f020a05040100080703
  | 5 => 0xe2dedddfd4d7dcd1d0cbc9d3c8d5cac6d2cecdcfc4c7ccc1c0bbb9c3b8c5bab6c2bebdbfb4b7bcb1b0aba9b3a8b5aaa6b2aeadafa4a7aca1a09b99a398a59a96a29e9d9f94979c91908b899388958a86928e8d8f84878c81807b798378857a76827e7d7f74777c71706b697368756a66726e6d6f64676c61605b596358655a56625e5d5f54575c51504b495348554a46524e4d4f44474c41403b394338453a36423e3d3f34373c31302f2b3328352a29322e2d2423272c212026191d18251a16221e151f1b171c110c0f0b1413120a10080e0100030d090507060204
  | 6 => 0xe3d2e0d9d1ddcbcfd4cad5c7d6cec8ccd3c2d0c9c1cdbbbfc4bac5b7c6beb8bcc3b2c0b9b1bdabafb4aab5a7b6aea8acb3a2b0a9a1ad9b9fa49aa597a69e989ca392a099919d8b8f948a9587968e888c93829089818d7b7f847a8577867e787c83728079717d6b6f746a7567766e686c73627069616d5b5f645a6557665e585c63546059525d4b4f4a485551564e444c53425049414d3b3f3a3845374746343c433240392f3e3d2b2a2835313626242c33273029222e2d1f1b1a2521161e181c231220190f131d0b140a1517060e110100100d0c07030208040509
  | 7 => 0xd8d5e1cbd3d2ddd7cfd6ccc9d0cacec4c8c5d1bbc3c2cdc7bfc6bcb9c0babeb4b8b5c1abb3b2bdb7afb6aca9b0aaaea4a8a5b19ba3a2ada79fa69c99a09a9e949895a18b93929d978f968c89908a8e848885917b83828d877f867c79807a7e747875816b73727d776f766c69706a6e646865715b63626d675f665c59605a5e525855614b534a5d574f564c5450484e494745513b43424d3d3f463c44403a3e39373541383332362d2f2c2634302a2e22242531202b1b1d271f292823131a21171415111c10121e0d1916180901000c07040502080f0e06030b0a
  | 8 => 0xcedbd8e0d5d6d3ccdad9c4d1c2cdc7bfbecbc8d0c5c6c3bccac9b4c1b2bdb7afaebbb8c0b5b6b3acbab9a4b1a2ada79f9eaba8b0a5a6a39caaa994a1929d978f8e9b98a09596938c9a998491828d877f7e8b88908586777c8a897481727d75836f7b78806a76676c7a796471626d65735f6b68705a6e665c69616358595d57604f5b4a52555e564c54495347424d513f3e4b4850454e463c44394338323d412f313b3a40352c332e34362927372d25301f2b28221a26231e1c2a1b171911241d12211820151016070903000205041413060b0a01080f0e0d0c
  | 9 => 0xccdacbc8d8ded5cdc9c2d2c1d7cfc6d3d4cabbbcc7cec5bdb9c0b1b0c3bfb6adc4baabacb8beb5a4a9a8b2a1b7afa6b3b4aa9b9ca7aea59d99a0a291a39f96908c9a8b88989e958d8982928197867b93948a7a7c878f8e7d79807170837f856d846a6b6c787e756469687277737666746e5a5b5c676f655d596062615f5651635e494d4c585455444b505257534f46404e4a3d3a474345343b374831353f36303e41423c2e262924392b3238332f212d1b2a232c271c252819202214151f1e0d131a0a18171d0304020b12011606080c0e11000905100f07
  | _ => 0
def V (c r : ℕ) := (columnBytes c >>> (8*r)) % 256
def start : ℕ → ℕ
  | 0 => 64
  | 1 => 65
  | 2 => 66
  | 3 => 67
  | 4 => 68
  | 5 => 69
  | 6 => 90
  | 7 => 91
  | 8 => 131
  | 9 => 139
  | _ => 0
end QueenCertificate

namespace QueenCertificate
open OMA.S_oeis_a269526
open Finset

def mask : List ℕ → ℕ
  | [] => 0
  | a::l => 2^a ||| mask l

private theorem mask_mem (l : List ℕ) (y : ℕ) :
    (mask l).testBit y = true ↔ y ∈ l := by
  induction l with
  | nil => simp [mask]
  | cons a l ih => simp only [mask, testBit_or, or_eq_true, Nat.testBit_two_pow, decide_eq_true_eq, ih, List.mem_cons]; tauto

def neighbors (c r : ℕ) : List ℕ :=
  (List.range c).flatMap fun j => [V j r, V j (r+(c-j))] ++
    (if c-j≤r then [V j (r-(c-j))] else [])

private theorem mem_neighbors (c r y : ℕ) : y∈neighbors c r ↔ y∈external V c r := by
  simp only [neighbors, external, List.mem_flatMap, List.mem_range, mem_biUnion,
    Finset.mem_range, List.mem_append, List.mem_cons, List.not_mem_nil, or_false,
    Finset.mem_union, mem_insert, mem_singleton]
  apply exists_congr
  intro j
  split_ifs <;> simp

def umask (c : ℕ) : ℕ → ℕ
  | 0 => 0
  | r+1 => umask c r ||| 2^(V c r)

theorem bit_used (c r y : ℕ) : (umask c r).testBit y=true ↔ y∈used V c r := by
  induction r with
  | zero => simp [umask, used]
  | succ r ih =>
    simp only [umask, testBit_or, or_eq_true, ih, Nat.testBit_two_pow, decide_eq_true_eq]
    simp only [used, range_add_one, image_insert, mem_insert]; tauto

def testCell (c r : ℕ) : Bool :=
  let x := V c r
  let s := umask c r ||| mask (neighbors c r)
  !s.testBit x && ((s &&& (2^x-1)) == (2^x-1))

theorem cell_ok (c r : ℕ) (h : testCell c r = true) :
    V c r = mex (used V c r ∪ external V c r) := by
  let s := umask c r ||| mask (neighbors c r)
  let x := V c r
  have hc : (!s.testBit x && ((s &&& (2^x-1)) == (2^x-1))) = true := h
  obtain ⟨no,low⟩ := Bool.and_eq_true_iff.1 hc
  have hl : (s &&& (2^x-1)) = 2^x-1 := eq_of_beq low
  have bits (y : ℕ) : s.testBit y = true ↔ y∈used V c r ∪ external V c r := by
    simp [s, bit_used, mask_mem, mem_neighbors]
  symm
  apply (QueenMath.mex_eq_iff _ _).2
  constructor
  · intro hx
    have := (bits x).2 hx
    simp [this] at no
  · intro y hy
    apply (bits _).1
    have e := congrArg (fun z : ℕ => z.testBit y) hl
    exact (by simpa using e : y<x → s.testBit y=true) hy

theorem agreement {F : ℕ → ℕ → ℕ} (hf : Law F) (c r : ℕ)
    (h : ∀ a<10, ∀ b<225-a, testCell a b=true) (hc : c<10) (hr : r<225-c) :
    F c r = V c r := by
  rw [hf, cell_ok c r (h c hc r hr)]
  congr 1
  congr 1
  · unfold used
    apply image_congr
    intro i hi
    exact agreement hf c i h hc (by have := mem_range.1 hi; omega)
  · unfold external
    apply biUnion_congr rfl
    intro j hj
    have hlt := mem_range.1 hj
    have lower (t : ℕ) (ht : t ≤ r+(c-j)) : F j t=V j t :=
      agreement hf j t h (by omega) (by omega)
    simp only [lower r (by omega), lower _ le_rfl, lower (r-(c-j)) (by omega)]
termination_by (c,r)
decreasing_by all_goals first | exact Prod.Lex.left _ _ hlt | apply Prod.Lex.right; simpa using hi

end QueenCertificate

namespace QueenCertificate

-- The input is a witness. A block replays only the indicated moves.
def checkRun (c : ℕ) : ℕ → ℕ → ℕ → Bool
  | 0, _, _ => true
  | len+1, r, u =>
    let x := V c r
    let s := u ||| mask (neighbors c r)
    (!s.testBit x && ((s &&& (2^x-1)) == (2^x-1))) &&
      checkRun c len (r+1) (u ||| 2^x)

private theorem run_sound (c len r : ℕ) (h : checkRun c len r (umask c r)=true) :
    ∀ i : ℕ, (r ≤ i) → (i < r+len) → testCell c i=true := by
  induction len generalizing r with
  | zero => omega
  | succ len ih =>
    obtain ⟨h0,hs⟩ := Bool.and_eq_true_iff.1 h
    intro i lo hi
    by_cases he : i=r
    · subst i; exact h0
    · exact ih (r+1) hs i (by omega) (by omega)
theorem finiteTests (c : ℕ) (hc : c<10) (r : ℕ) (hr : r<225-c) : testCell c r=true := by
  refine run_sound c (225-c) 0 ?_ r (by omega) (by omega)
  interval_cases c <;> decide +kernel
theorem edge (c : ℕ) (hc : c<10) :
    umask c (start c+64) = (2^64-1) ||| (umask c (start c) <<< 64) := by
  interval_cases c <;> decide +kernel
theorem starts_ok (c : ℕ) (hc : c<10) : c ≤ start c ∧ start c+64 ≤ 225-c ∧
    ∀ j<c, start j+(c-j) ≤ start c := by
  constructor
  · interval_cases c <;> decide +kernel
  constructor
  · interval_cases c <;> decide +kernel
  intro j hj
  interval_cases c <;> interval_cases j <;> decide +kernel
end QueenCertificate

namespace QueenCertificate
open Finset OMA.S_oeis_a269526 QueenMath

private theorem match_used {F : ℕ → ℕ → ℕ} (h : Law F) {c r : ℕ} (hc : c<10) (hr : r≤225-c) :
    used F c r=used V c r := by
  apply image_congr
  intro j hj
  exact agreement h _ _ finiteTests hc (by have := mem_range.1 hj; omega)

private theorem padded {F : ℕ → ℕ → ℕ} (h : Law F) {c : ℕ} (hc : c<10) :
    used F c (start c+64) = pad 64 (used F c (start c)) := by
  have ub := (starts_ok c hc).2.1
  rw [match_used h hc ub, match_used h hc (by omega)]
  ext y
  have bits := congrArg (fun m : ℕ => m.testBit y) (edge c hc)
  have e : (umask c (start c+64)).testBit y=true ↔
      y<64 ∨ 64≤y ∧ (umask c (start c)).testBit (y-64)=true := by
    simp only [bits,testBit_or,Nat.testBit_two_pow_sub_one,Nat.testBit_shiftLeft,
      or_eq_true,Bool.and_eq_true,decide_eq_true_eq,ge_iff_le]
  rw [← bit_used, e, bit_used]
  simp only [pad,shift,mem_union,mem_range,mem_image]
  constructor
  · rintro (l|⟨lo,mem⟩)
    · exact Or.inl l
    · exact Or.inr ⟨y-64,mem,by omega⟩
  · rintro (l|⟨i,mem,eq⟩)
    · exact Or.inl l
    · exact Or.inr ⟨by omega,by simpa [←eq] using mem⟩

theorem translates {F : ℕ → ℕ → ℕ} (h : Law F) (c : ℕ) (hc : c<10) :
    ∀ r≥start c,F c (r+64)=F c r+64 := by
  induction c using Nat.strong_induction_on with
  | h c ih =>
    apply propagate h c (start c) 64 (padded h hc)
    intro r hr
    obtain ⟨sc,_,prior⟩ := starts_ok c hc
    apply external_shift_of _ _ _ _ (by omega)
    intro j hj t ht
    have := prior j hj
    exact ih j hj (by omega) t (by omega)

theorem counter {F : ℕ → ℕ → ℕ} (h : Law F) :
    ¬ ∃ R : ℕ, ∀ r≥R,F 9 (r+16)=F 9 r+16 := by
  have a : F 9 139 = 151 := (agreement h 9 139 finiteTests (by decide) (by decide)).trans (by decide +kernel)
  have b : F 9 155 = 163 := (agreement h 9 155 finiteTests (by decide) (by decide)).trans (by decide +kernel)
  have high : start 9 = 139 := by decide +kernel
  have step (q : ℕ) (hq : 139≤q) (k : ℕ) : F 9 (q+64*k)=F 9 q+64*k := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [mul_succ, ← Nat.add_assoc, translates h 9 (by decide) _ (by rw [high]; omega), ih]
      omega
  rintro ⟨R,hr⟩
  have x := hr (139+64*R) (by omega)
  rw [show 139+64*R+16=155+64*R by omega, step _ (by decide) R, step _ (by decide) R, a, b] at x
  omega
end QueenCertificate

namespace QueenApplication
open OMA.S_oeis_a269526 QueenCertificate

private lemma table_entry (c r : ℕ) (hc : c<10) (hr : r<225-c) : T c r=V c r :=
  agreement QueenMath.law_T c r finiteTests hc hr

theorem short_onset : ((A 7 4:ℤ)-A 6 4 = -4 ∧ (A 71 4:ℤ)-A 70 4 = -1) := by
  have a : T 3 5=6 := (table_entry 3 5 (by decide) (by decide)).trans (by decide +kernel)
  have b : T 3 6=2 := (table_entry 3 6 (by decide) (by decide)).trans (by decide +kernel)
  have c : T 3 69=70 := (table_entry 3 69 (by decide) (by decide)).trans (by decide +kernel)
  have d : T 3 70=69 := (table_entry 3 70 (by decide) (by decide)).trans (by decide +kernel)
  change (((T 3 6+1:ℕ):ℤ)-(T 3 5+1:ℕ) = -4 ∧
    ((T 3 70+1:ℕ):ℤ)-(T 3 69+1:ℕ) = -1)
  rw [a,b,c,d]
  decide
end QueenApplication

open OMA.S_oeis_a269526 in
theorem OMA.solution : type_of% @OMA.S_oeis_a269526.main := by
  have hp := QueenMath.all_periodic QueenMath.law_T
  have hc := QueenCertificate.counter QueenMath.law_T
  have hi := QueenMath.no_increment (hp 9) hc
  have hr : QueenCertificate.start 9=139 := by decide +kernel
  have h64 (r : ℕ) (h : 139≤r) := QueenCertificate.translates QueenMath.law_T 9 (by decide) r (by rwa [hr])
  exact ⟨hp,fun k _ => QueenMath.one_based_differences k,QueenApplication.short_onset,
    h64,hc,hi,QueenMath.no_denominator hi⟩
end
