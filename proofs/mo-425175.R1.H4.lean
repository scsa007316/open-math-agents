import OMAReductions.R_mo_425175_R1
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/6d3511cf19dec993b246ec85d630b848815c0e27/proofs/mo-425175.lean (via LTS Wiki)
import Mathlib.Init
set_option maxHeartbeats 1000000 in
section
open OMA.S_mo_425175
abbrev Ze:=@heq_of_eq
abbrev Zq:=@eq_of_heq
abbrev Zc:=@congrArg
abbrev Zt:=@HEq.trans
abbrev Zr:=@HEq.rfl
abbrev Z3:=Strict3CatData
abbrev Zi:=IsStrict3Cat
abbrev Z2:=Strict2Functor
abbrev Zf:=Strict3Functor
abbrev Zh:=AdjHom2
abbrev Zo:=AdjObj
abbrev ZG:=@dif_neg
abbrev ZH:=@dif_pos
abbrev ZI:=@if_neg
abbrev ZJ:=@if_pos
abbrev ZM:=@Nat.le_antisymm
abbrev ZA:=Strict2Functor adjLData
abbrev ZB:=Strict3Functor adjLData
abbrev ZC:=@adjLData.Hom3
abbrev ZD:=@IsStrict3Cat.comp1_assoc
abbrev ZE:=@Strict2Functor.map2_hcomp
abbrev ZF:=@Strict2Functor.map2_vcomp
abbrev ZN:=@IsStrict3Cat.hcomp2_assoc
abbrev ZO:=@IsStrict3Cat.hcomp2_vcomp2
abbrev ZQ:=@IsStrict3Cat.vcomp2_id_left
abbrev ZS:=@Strict2Functor.map1_comp
abbrev ZT:=@IsStrict3Cat.mcomp3_id_left
abbrev ZU:=@IsStrict3Cat.vcomp3_assoc
abbrev ZW:=@IsStrict3Cat.vcomp3_id3
abbrev ZX:=@IsStrict3Cat.hcomp3_vcomp3
abbrev ZY:=@IsStrict3Cat.vcomp2_id_right
abbrev ZZ:=@IsStrict3Cat.mcomp3_id_right
abbrev Z0:=@IsStrict3Cat.vcomp3_mcomp3
abbrev Z1:=@IsStrict3Cat.vcomp3_id2_left
abbrev Z7:=@IsStrict3Cat.hcomp3_id3
abbrev Z8:=@IsStrict3Cat.vcomp3_id2_right
abbrev Z9:=@IsStrict3Cat.mcomp3_assoc
abbrev V3 {K:Z3}{A B:K.Obj}{f g h:K.Hom1 A B}{a b:K.Hom2 g h}{c d:K.Hom2 f g}(x:K.Hom3 a b)(y:K.Hom3 c d):=K.vcomp3 x y
abbrev H3 {K:Z3}{A B C:K.Obj}{f1 f2:K.Hom1 B C}{g1 g2:K.Hom1 A B}{a1 a2:K.Hom2 f1 f2}{b1 b2:K.Hom2 g1 g2}(x:K.Hom3 a1 a2)(y:K.Hom3 b1 b2):=K.hcomp3 x y
abbrev Fx:=@Fin.ext
abbrev dp:=@dif_pos
abbrev dn:=@dif_neg
abbrev ip:=@if_pos
abbrev ig:=@if_neg
abbrev eG:=@adjEtaG
abbrev gE:=@adjGEps
abbrev fE:=@adjFEta
abbrev eF:=@adjEpsF
abbrev mC:=mndLCoData
abbrev mD:=mndLData
abbrev a3:=@adjLData.id3
abbrev aH:=@adjLData.hcomp3
abbrev aV:=@adjLData.vcomp3
abbrev aM:=@adjLData.mcomp3
abbrev zl:=@Nat.zero_le
abbrev H2 {K:Z3}{A B C:K.Obj}{f1 f2:K.Hom1 B C}{g1 g2:K.Hom1 A B}(a:K.Hom2 f1 f2)(b:K.Hom2 g1 g2):=K.hcomp2 a b
abbrev V2 {K:Z3}{A B:K.Obj}{f g h:K.Hom1 A B}(a:K.Hom2 g h)(b:K.Hom2 f g):=K.vcomp2 a b
abbrev I2 {K:Z3}{A B:K.Obj}(f:K.Hom1 A B):=K.id2 f
abbrev C1 {K:Z3}{A B C:K.Obj}(f:K.Hom1 B C)(g:K.Hom1 A B):=K.comp1 f g
abbrev nr:=@Nat.le_refl
abbrev fe:=@False.elim
abbrev pu:=PUnit.unit
namespace OMA.P0
open OMA.S_mo_425175
lemma Q0 {x y:Zo}{m n:Nat}{α β:Zh x y m n}(h:∀ i:Fin (ordSize x y m),(α.1 i).1=(β.1 i).1):α=β:=by cases α;cases β;congr;funext i;exact Fx (h i)
lemma Rh {x y:Zo}{m₁ m₂ n₁ n₂:Nat}(hm:m₁=m₂)(hn:n₁=n₂){α:Zh x y m₁ n₁}{β:Zh x y m₂ n₂}(h:∀(i:Fin (ordSize x y m₁)) (j:Fin (ordSize x y m₂)),i.1=j.1→(α.1 i).1=(β.1 j).1):HEq α β:=by subst hm;subst hn;exact Ze (Q0 (fun i=>h i i rfl))
lemma RZ {x y:Zo}{m₁ m₂ n₁ n₂:Nat}(hm:m₁=m₂)(hn:n₁=n₂){α₁ β₁:Zh x y m₁ n₁}{α₂ β₂:Zh x y m₂ n₂}(hα:HEq α₁ α₂)(hβ:HEq β₁ β₂)(θ₁:ZC α₁ β₁)(θ₂:ZC α₂ β₂):HEq θ₁ θ₂:=by subst hm;subst hn;cases Zq hα;cases Zq hβ;cases θ₁;cases θ₂;exact Zr
lemma QQ (z:Zo)(n:Nat):0<ordSize .one z n:=by cases z<;>dsimp[ordSize]<;>omega
lemma Re (x z:Zo)(m n:Nat):ordSize x z (adjComp1 x .zero z m n)=ordSize .zero z m+ordSize x .zero n:=by cases x<;>cases z<;>dsimp[ordSize,adjComp1]<;>omega
lemma Ra (x z:Zo)(m n:Nat):ordSize x z (adjComp1 x .one z m n)=ordSize .one z m+ordSize x .one n-1:=by cases x<;>cases z<;>dsimp[ordSize,adjComp1]<;>omega
lemma Qu {x z:Zo}{m₁ n₁ m₂ n₂:Nat}(α:Zh .zero z m₁ n₁)(β:Zh x .zero m₂ n₂)(i:Fin (ordSize x z (adjComp1 x .zero z m₁ m₂))):((adjHcomp2 α β).1 i).1=if h:i.1<ordSize .zero z m₁ then (α.1 ⟨i.1,h⟩).1 else ordSize .zero z n₁+(β.1 ⟨i.1-ordSize .zero z m₁,by have:=i.2;have:=Re x z m₁ m₂;omega⟩).1:=by dsimp only[adjHcomp2];split<;>rfl
lemma QL {x z:Zo}{m₁ n₁ m₂ n₂:Nat}(α:Zh .one z m₁ n₁)(β:Zh x .one m₂ n₂)(i:Fin (ordSize x z (adjComp1 x .one z m₁ m₂))):((adjHcomp2 α β).1 i).1=if h:i.1<ordSize .one z m₁ then (α.1 ⟨i.1,h⟩).1 else (ordSize .one z n₁-1)+(β.1 ⟨i.1-(ordSize .one z m₁-1),by have:=i.2;have:=Ra x z m₁ m₂;have:=QQ z m₁;omega⟩).1:=by dsimp only[adjHcomp2];split<;>rfl
def Qo (x y:Zo)(m:Nat):Zh x y m m where
 toFun:=fun i=>i
 mono:=fun _ _ h=>h
 presBot:=fun _=>rfl
 presTop:=fun _=>rfl
lemma QC {n m:Nat}(g:Fin n→Fin m)(i:Nat):countLt g i≤n:=by
 induction n with
|zero=>exact nr 0
|succ n' ih=>
  dsimp only[countLt];have:=ih (fun k=>g ⟨k.1,by omega⟩);split<;>omega
lemma Qg {n m:Nat}(g:Fin n→Fin m)(hg:∀ a b:Fin n,a.1≤b.1→(g a).1≤(g b).1)(i:Nat)(j:Fin n):countLt g i≤j.1↔i≤(g j).1:=by
 induction n with
|zero=>exact Fin.elim0 j
|succ n' ih=>
  dsimp only[countLt];let g':Fin n'→Fin m:=fun k=>g ⟨k.1,by omega⟩
  have hg':∀ a b:Fin n',a.1≤b.1→(g' a).1≤(g' b).1:=
   fun a b hab=>hg ⟨a.1,by omega⟩ ⟨b.1,by omega⟩ hab
  by_cases c:j.1<n'
  · have d:=ih g' hg' ⟨j.1,c⟩
    have e:(g j).1≤(g ⟨n',by omega⟩).1:=hg j ⟨n',by omega⟩ (by dsimp only;omega);have l:g' ⟨j.1,c⟩=g j:=rfl;rw[l] at d;change countLt g' i+(if (g ⟨n',by omega⟩).1< i then 1 else 0)≤j.1↔i≤(g j).1
    constructor;{intro h;exact d.mp (by dsimp only;split at h<;>omega)};{intro h;have o:¬ ((g ⟨n',by omega⟩).1< i):=(by omega);rw[ZI o];have:=d.mpr h;dsimp only at this;omega}
  · have p:j=⟨n',by omega⟩:=Fx (by dsimp only;omega)
    rw[p];have q:=QC g' i;change countLt g' i+(if (g ⟨n',by omega⟩).1< i then 1 else 0)≤n'↔i≤(g ⟨n',by omega⟩).1
    constructor
    · intro h
      by_cases r:(g ⟨n',by omega⟩).1< i
      · rw[ZJ r] at h
        have s:∀(k:Nat) (f:Fin k→Fin m),
          (∀ t:Fin k,(f t).1< i)→countLt f i=k:=by
         intro k;induction k with
        |zero=>intro _ _;rfl
        |succ k' ihk=>
          intro f hf;dsimp only[countLt]
          rw[ihk (fun t=>f ⟨t.1,by omega⟩) (fun t=>hf ⟨t.1,by omega⟩),
            ZJ (hf ⟨k',by omega⟩)]
        have u:countLt g' i=n':=s n' g' (fun t=>by
         have:=hg ⟨t.1,by omega⟩ ⟨n',by omega⟩ (by dsimp only;omega)
         dsimp only[g'];omega)
        omega
      · omega
    · intro h;have o:¬ ((g ⟨n',by omega⟩).1< i):=(by omega);rw[ZI o];omega
lemma QG {n:Nat}(a b:Nat)(ha:a≤n)(hb:b≤n)(h:∀ j:Fin n,a≤j.1↔b≤j.1):a=b:=by
 apply ZM
 · by_cases c:b<a
   · have:=(h ⟨b,by omega⟩).mpr (nr b);dsimp only at this;omega
   · omega
 · by_cases c:a<b
   · have:=(h ⟨a,by omega⟩).mp (nr a);dsimp only at this;omega
   · omega
lemma Tf (m:Nat):comndMap2 (mndLCoData.id2 (A:=pu) (B:=pu) m) =
   adjLData.id2 (A:=.one) (B:=.one) m:=by
 apply Q0;intro i;dsimp only[comndMap2,joyalDualFun,adjLData,mndLCoData,mndLData];apply QG _ i.1 (QC _ _) (by have:=i.2;dsimp[ordSize] at this;omega);intro j;exact Qg (fun k:Fin m=>k) (fun _ _ h=>h) i.1 j
lemma So {m n p:Nat}(α:Zh .zero .zero p n)(β:Zh .zero .zero n m):comndMap2 (mndLCoData.vcomp2 (A:=pu) (B:=pu) α β) =
   adjLData.vcomp2 (comndMap2 α) (comndMap2 β):=by
 apply Q0;intro i;dsimp only[comndMap2,joyalDualFun,adjLData,mndLCoData,mndLData,adjVcomp2];apply QG _ _ (QC _ _) (QC _ _);intro j;have c:=Qg (fun k:Fin p=>β.1 (α.1 k)) (fun a b h=>β.mono _ _ (α.mono a b h)) i.1 j
 have d:=Qg α.1 α.mono (countLt β.1 i.1) j
 have e:=Qg β.1 β.mono i.1 (α.1 j)
 exact c.trans (e.symm.trans d.symm)
lemma Sp {m₁ n₁ m₂ n₂:Nat}(α:Zh .zero .zero n₁ m₁)(β:Zh .zero .zero n₂ m₂):HEq (comndMap2 (mndLCoData.hcomp2 (A:=pu) (B:=pu) (C:=pu) α β))
    (adjHcomp2 (comndMap2 α) (comndMap2 β)):=by
 apply Rh rfl rfl;intro i j hij;have a:i=j:=Fx hij;subst a;change countLt (adjHcomp2 α β).1 i.1=((adjHcomp2 (comndMap2 α) (comndMap2 β)).1 i).1;by_cases b:i.1<ordSize .one .one m₁
 · rw[QL (comndMap2 α) (comndMap2 β) i,ZH b]
   dsimp only[comndMap2,joyalDualFun];apply QG (n:=n₁+n₂) _ _ (QC _ _) (Nat.le_trans (QC _ _) (by omega));intro k;have c:=Qg (n:=n₁+n₂) (m:=m₁+m₂) (adjHcomp2 α β).1 (adjHcomp2 α β).mono i.1 k
   refine c.trans ?_;by_cases d:k.1<n₁
   · have e:((adjHcomp2 α β).1 k).1=(α.1 ⟨k.1,d⟩).1:=by
      rw[Qu α β k];exact ZH d
     rw[e];exact(Qg α.1 α.mono i.1 ⟨k.1,d⟩).symm
   · have e:((adjHcomp2 α β).1 k).1 =
       m₁+(β.1 ⟨k.1-n₁,by change k.1-n₁<n₂;have:=k.2;omega⟩).1:=by
      rw[Qu α β k];exact ZG d
     rw[e];have f:countLt α.1 i.1≤n₁:=QC _ _;dsimp only[ordSize] at b
     exact ⟨fun _=>Nat.le_trans f (Nat.le_of_not_lt d),
        fun _=>by omega⟩
 · rw[QL (comndMap2 α) (comndMap2 β) i,ZG b]
   dsimp only[comndMap2,joyalDualFun,ordSize] at b ⊢;change countLt (adjHcomp2 α β).1 i.1=n₁+countLt β.1 (i.1-m₁);have g:countLt β.1 (i.1-m₁)≤n₂:=QC _ _;apply QG (n:=n₁+n₂) _ _ (QC _ _) (by omega);intro k;have c:=Qg (n:=n₁+n₂) (m:=m₁+m₂) (adjHcomp2 α β).1 (adjHcomp2 α β).mono i.1 k
   refine c.trans ?_;by_cases d:k.1<n₁
   · have e:((adjHcomp2 α β).1 k).1=(α.1 ⟨k.1,d⟩).1:=by
      rw[Qu α β k];exact ZH d
     rw[e];have l:(α.1 ⟨k.1,d⟩).1<m₁:=(α.1 ⟨k.1,d⟩).2;exact ⟨fun h=>fe (by omega),fun h=>fe (by omega)⟩
   · have e:((adjHcomp2 α β).1 k).1 =
       m₁+(β.1 ⟨k.1-n₁,by change k.1-n₁<n₂;have:=k.2;omega⟩).1:=by
      rw[Qu α β k];exact ZG d
     rw[e];have o:=Qg β.1 β.mono (i.1-m₁) ⟨k.1-n₁,by change k.1-n₁<n₂;have:=k.2;omega⟩
     dsimp only at o;constructor;{intro h;have p:i.1-m₁≤(β.1 ⟨k.1-n₁,by change k.1-n₁<n₂;have:=k.2;omega⟩).1:=(by omega);have q:=o.mpr p;omega};{intro h;have p:countLt β.1 (i.1-m₁)≤k.1-n₁:=(by omega);have q:=o.mp p;omega}
def comndEmbed2:Z2 mndLCoData adjLData where
 mapObj:=fun _=>.one
 map1:=fun n=>n
 map1_id:=fun _=>rfl
 map1_comp:=fun _ _=>rfl
 map2:=fun α=>comndMap2 α
 map2_id:=fun m=>Tf m
 map2_vcomp:=fun α β=>So α β
 map2_hcomp:=fun α β=>Sp α β
def UD {m n:Nat} {α β:mndLCoData.Hom2 (A:=pu) (B:=pu) m n} (θ:mndLCoData.Hom3 (A:=pu) (B:=pu) α β) :
  ZC (A:=.one) (B:=.one) (comndMap2 α) (comndMap2 β):=
 ⟨fun i=>by
  dsimp only[comndMap2,joyalDualFun]
  have hle:∀(k:Nat) (f g:Fin k→Fin m),
    (∀ t,(g t).1≤(f t).1)→countLt f i.1≤countLt g i.1:=by
   intro k;induction k with
  |zero=>intro _ _ _;exact nr 0
  |succ k' ih=>
    intro f g hfg;dsimp only[countLt];have a:=ih (fun t=>f ⟨t.1,by omega⟩) (fun t=>g ⟨t.1,by omega⟩) (fun t=>hfg ⟨t.1,by omega⟩);have b:=hfg ⟨k',by omega⟩;split<;>split<;>omega
  exact hle n α.1 β.1 θ.down⟩
def comndEmbed3:Zf mndLCoData adjLData where
 toStrict2Functor:=comndEmbed2
 map3:=fun θ=>UD θ
 map3_id:=fun _=>rfl
 map3_mcomp:=fun _ _=>rfl
 map3_vcomp:=fun _ _=>RZ rfl rfl (Ze (So _ _)) (Ze (So _ _)) _ _
 map3_hcomp:=fun _ _=>RZ rfl rfl (Sp _ _) (Sp _ _) _ _
def RY {K:Z3}{A B:K.Obj}{f₁ f₂ g₁ g₂:K.Hom1 A B}{α₁ β₁:K.Hom2 f₁ g₁}{α₂ β₂:K.Hom2 f₂ g₂}(hf:f₁=f₂)(hg:g₁=g₂)(hα:HEq α₁ α₂)(hβ:HEq β₁ β₂)(θ:K.Hom3 α₁ β₁):K.Hom3 α₂ β₂:=by cases hf;cases hg;cases Zq hα;cases Zq hβ;exact θ
lemma Ro {K:Z3}{A B:K.Obj}{f₁ f₂ g₁ g₂:K.Hom1 A B}{α₁ β₁:K.Hom2 f₁ g₁}{α₂ β₂:K.Hom2 f₂ g₂}(hf:f₁=f₂)(hg:g₁=g₂)(hα:HEq α₁ α₂)(hβ:HEq β₁ β₂)(θ:K.Hom3 α₁ β₁):HEq (RY hf hg hα hβ θ) θ:=by cases hf;cases hg;cases Zq hα;cases Zq hβ;exact Zr
lemma QE {K:Z3}{A B:K.Obj}{f₁ f₂ g₁ g₂ h₁ h₂:K.Hom1 A B}(hf:f₁=f₂)(hg:g₁=g₂)(hh:h₁=h₂){α₁:K.Hom2 g₁ h₁}{α₂:K.Hom2 g₂ h₂}{β₁:K.Hom2 f₁ g₁}{β₂:K.Hom2 f₂ g₂}(hα:HEq α₁ α₂)(hβ:HEq β₁ β₂):HEq (V2 α₁ β₁) (V2 α₂ β₂):=by cases hf;cases hg;cases hh;cases Zq hα;cases Zq hβ;exact Zr
lemma Q4 {K:Z3}{A B C:K.Obj}{f₁ f₁' f₂ f₂':K.Hom1 B C}{g₁ g₁' g₂ g₂':K.Hom1 A B}(hf₁:f₁=f₁')(hf₂:f₂=f₂')(hg₁:g₁=g₁')(hg₂:g₂=g₂'){α:K.Hom2 f₁ f₂}{α':K.Hom2 f₁' f₂'}{β:K.Hom2 g₁ g₂}{β':K.Hom2 g₁' g₂'}(hα:HEq α α')(hβ:HEq β β'):HEq (H2 α β) (H2 α' β'):=by cases hf₁;cases hf₂;cases hg₁;cases hg₂;cases Zq hα;cases Zq hβ;exact Zr
lemma QB {K:Z3}{A B:K.Obj}{f₁ f₂ g₁ g₂:K.Hom1 A B}(hf:f₁=f₂)(hg:g₁=g₂){α₁:K.Hom2 f₁ g₁}{α₂:K.Hom2 f₂ g₂}(hα:HEq α₁ α₂):HEq (K.id3 α₁) (K.id3 α₂):=by cases hf;cases hg;cases Zq hα;exact Zr
lemma Ri {K:Z3}{A B:K.Obj}{f₁ f₂ g₁ g₂:K.Hom1 A B}(hf:f₁=f₂)(hg:g₁=g₂){α₁ β₁ γ₁:K.Hom2 f₁ g₁}{α₂ β₂ γ₂:K.Hom2 f₂ g₂}(hα:HEq α₁ α₂)(hβ:HEq β₁ β₂)(hγ:HEq γ₁ γ₂){θ₁:K.Hom3 β₁ γ₁}{θ₂:K.Hom3 β₂ γ₂}{φ₁:K.Hom3 α₁ β₁}{φ₂:K.Hom3 α₂ β₂}(hθ:HEq θ₁ θ₂)(hφ:HEq φ₁ φ₂):HEq (K.mcomp3 θ₁ φ₁) (K.mcomp3 θ₂ φ₂):=by cases hf;cases hg;cases Zq hα;cases Zq hβ;cases Zq hγ;cases Zq hθ;cases Zq hφ;exact Zr
lemma Qd {K:Z3}{A B:K.Obj}{f₁ f₂ g₁ g₂ h₁ h₂:K.Hom1 A B}(hf:f₁=f₂)(hg:g₁=g₂)(hh:h₁=h₂){α₁ β₁:K.Hom2 g₁ h₁}{α₂ β₂:K.Hom2 g₂ h₂}{γ₁ δ₁:K.Hom2 f₁ g₁}{γ₂ δ₂:K.Hom2 f₂ g₂}(hα:HEq α₁ α₂)(hβ:HEq β₁ β₂)(hγ:HEq γ₁ γ₂)(hδ:HEq δ₁ δ₂){θ₁:K.Hom3 α₁ β₁}{θ₂:K.Hom3 α₂ β₂}{φ₁:K.Hom3 γ₁ δ₁}{φ₂:K.Hom3 γ₂ δ₂}(hθ:HEq θ₁ θ₂)(hφ:HEq φ₁ φ₂):HEq (V3 θ₁ φ₁) (V3 θ₂ φ₂):=by cases hf;cases hg;cases hh;cases Zq hα;cases Zq hβ;cases Zq hγ;cases Zq hδ;cases Zq hθ;cases Zq hφ;exact Zr
lemma Qw {K:Z3}{A B C:K.Obj}{f₁ f₁' f₂ f₂':K.Hom1 B C}{g₁ g₁' g₂ g₂':K.Hom1 A B}(hf₁:f₁=f₁')(hf₂:f₂=f₂')(hg₁:g₁=g₁')(hg₂:g₂=g₂'){α₁ α₂:K.Hom2 f₁ f₂}{α₁' α₂':K.Hom2 f₁' f₂'}{β₁ β₂:K.Hom2 g₁ g₂}{β₁' β₂':K.Hom2 g₁' g₂'}(hα₁:HEq α₁ α₁')(hα₂:HEq α₂ α₂')(hβ₁:HEq β₁ β₁')(hβ₂:HEq β₂ β₂'){θ:K.Hom3 α₁ α₂}{θ':K.Hom3 α₁' α₂'}{φ:K.Hom3 β₁ β₂}{φ':K.Hom3 β₁' β₂'}(hθ:HEq θ θ')(hφ:HEq φ φ'):HEq (H3 θ φ) (H3 θ' φ'):=by cases hf₁;cases hf₂;cases hg₁;cases hg₂;cases Zq hα₁;cases Zq hα₂;cases Zq hβ₁;cases Zq hβ₂;cases Zq hθ;cases Zq hφ;exact Zr
lemma UA {C D:Z3}(F:Zf C D){A B:C.Obj}{f₁ f₂ g₁ g₂:C.Hom1 A B}(hf:f₁=f₂)(hg:g₁=g₂){α₁ β₁:C.Hom2 f₁ g₁}{α₂ β₂:C.Hom2 f₂ g₂}(hα:HEq α₁ α₂)(hβ:HEq β₁ β₂){θ₁:C.Hom3 α₁ β₁}{θ₂:C.Hom3 α₂ β₂}(hθ:HEq θ₁ θ₂):HEq (F.map3 θ₁) (F.map3 θ₂):=by cases hf;cases hg;cases Zq hα;cases Zq hβ;cases Zq hθ;exact Zr
lemma TW {C D:Z3}{F₁ F₂:Z2 C D}(a:∀ A,F₁.mapObj A=F₂.mapObj A)(h1:∀{A B} (f:C.Hom1 A B),HEq (F₁.map1 f) (F₂.map1 f))(h2:∀{A B} {f g:C.Hom1 A B} (α:C.Hom2 f g),HEq (F₁.map2 α) (F₂.map2 α)):F₁=F₂:=by
 cases F₁ with
|mk o₁ m1₁ i1₁ c1₁ m2₁ i2₁ v2₁ h2₁=>
  cases F₂ with
 |mk o₂ m1₂ i1₂ c1₂ m2₂ i2₂ v2₂ h2₂=>
   have b:=funext a;subst b;have c:@m1₁=@m1₂:=(by funext A B f;exact Zq (h1 f));subst c;have d:@m2₁=@m2₂:=(by funext A B f g α;exact Zq (h2 α));subst d;rfl
def mndEmbed3:Zf mndLData adjLData where
 toStrict2Functor:=mndEmbed2
 map3:=fun θ=>θ
 map3_id:=fun _=>rfl
 map3_mcomp:=fun _ _=>rfl
 map3_vcomp:=fun _ _=>Zr
 map3_hcomp:=fun _ _=>Zr
def comp3Functor {C D E:Z3}(G:Zf D E)(F:Zf C D):Zf C E where
 toStrict2Functor:=comp2Functor G.toStrict2Functor F.toStrict2Functor
 map3:=fun θ=>G.map3 (F.map3 θ)
 map3_id:=fun α=>by rw[F.map3_id,G.map3_id];rfl
 map3_mcomp:=fun θ φ=>by rw[F.map3_mcomp,G.map3_mcomp];rfl
 map3_vcomp:=fun θ φ=>
  Zt (UA G rfl rfl (Ze (F.map2_vcomp _ _)) (Ze (F.map2_vcomp _ _)) (F.map3_vcomp θ φ)) (G.map3_vcomp _ _)
 map3_hcomp:=fun θ φ=>
  Zt (UA G (F.map1_comp _ _) (F.map1_comp _ _) (F.map2_hcomp _ _) (F.map2_hcomp _ _) (F.map3_hcomp θ φ)) (G.map3_hcomp _ _)
structure Sb (K:Z3) where
 A:K.Obj
 T:K.Hom1 A A
 eta:K.Hom2 (K.id1 A) T
 mu:K.Hom2 (K.comp1 T T) T
 unit_left:HEq (K.vcomp2 mu (K.hcomp2 eta (K.id2 T))) (K.id2 T)
 unit_right:HEq (K.vcomp2 mu (K.hcomp2 (K.id2 T) eta)) (K.id2 T)
 assoc:∀(α:K.Hom2 (K.comp1 (K.comp1 T T) T) (K.comp1 T T)),
  HEq α (K.hcomp2 (K.id2 T) mu) →
  HEq (K.vcomp2 mu (K.hcomp2 mu (K.id2 T))) (K.vcomp2 mu α)
def Qe:Zh .zero .zero 2 1 where
 toFun:=fun _=>⟨0,by dsimp[ordSize];omega⟩
 mono:=fun _ _ _=>nr 0
 presBot:=fun h=>nomatch h
 presTop:=fun h=>nomatch h
end OMA.P0
namespace OMA.S4
open OMA.S_mo_425175
lemma Q0 {x y:Zo}{m n:Nat}{α β:Zh x y m n}(h:∀ i:Fin (ordSize x y m),(α.1 i).1=(β.1 i).1):α=β:=by
 cases α with
|mk f₁ m₁ b₁ t₁=>
  cases β with
 |mk f₂ m₂ b₂ t₂=>
   have a:f₁=f₂:=funext (fun i=>Fx (h i));subst a;rfl
def Qe:Zh .zero .zero 2 1 where
 toFun:=fun _=>⟨0,by dsimp[ordSize];omega⟩
 mono:=fun _ _ _=>nr 0
 presBot:=fun h=>nomatch h
 presTop:=fun h=>nomatch h
def RY {K:Z3}{A B:K.Obj}{f g:K.Hom1 A B}{α₁ α₂ β₁ β₂:K.Hom2 f g}(hα:α₁=α₂)(hβ:β₁=β₂)(θ:K.Hom3 α₁ β₁):K.Hom3 α₂ β₂:=hα ▸ hβ ▸ θ
lemma Ro {K:Z3}{A B:K.Obj}{f g:K.Hom1 A B}{α₁ α₂ β₁ β₂:K.Hom2 f g}(hα:α₁=α₂)(hβ:β₁=β₂)(θ:K.Hom3 α₁ β₁):HEq (RY hα hβ θ) θ:=by cases hα;cases hβ;exact Zr
lemma QB {K:Z3}{A B:K.Obj}{f₁ f₂ g₁ g₂:K.Hom1 A B}(hf:f₁=f₂)(hg:g₁=g₂){α₁:K.Hom2 f₁ g₁}{α₂:K.Hom2 f₂ g₂}(hα:HEq α₁ α₂):HEq (K.id3 α₁) (K.id3 α₂):=by cases hf;cases hg;cases Zq hα;exact Zr
lemma Ri {K:Z3}{A B:K.Obj}{f₁ f₂ g₁ g₂:K.Hom1 A B}(hf:f₁=f₂)(hg:g₁=g₂){α₁ β₁ γ₁:K.Hom2 f₁ g₁}{α₂ β₂ γ₂:K.Hom2 f₂ g₂}(hα:HEq α₁ α₂)(hβ:HEq β₁ β₂)(hγ:HEq γ₁ γ₂){θ₁:K.Hom3 β₁ γ₁}{θ₂:K.Hom3 β₂ γ₂}{φ₁:K.Hom3 α₁ β₁}{φ₂:K.Hom3 α₂ β₂}(hθ:HEq θ₁ θ₂)(hφ:HEq φ₁ φ₂):HEq (K.mcomp3 θ₁ φ₁) (K.mcomp3 θ₂ φ₂):=by cases hf;cases hg;cases Zq hα;cases Zq hβ;cases Zq hγ;cases Zq hθ;cases Zq hφ;exact Zr
lemma Qd {K:Z3}{A B:K.Obj}{f₁ f₂ g₁ g₂ h₁ h₂:K.Hom1 A B}(hf:f₁=f₂)(hg:g₁=g₂)(hh:h₁=h₂){α₁ α₂:K.Hom2 g₁ h₁}{α₁' α₂':K.Hom2 g₂ h₂}{β₁ β₂:K.Hom2 f₁ g₁}{β₁' β₂':K.Hom2 f₂ g₂}(hα₁:HEq α₁ α₁')(hα₂:HEq α₂ α₂')(hβ₁:HEq β₁ β₁')(hβ₂:HEq β₂ β₂'){θ₁:K.Hom3 α₁ α₂}{θ₂:K.Hom3 α₁' α₂'}{φ₁:K.Hom3 β₁ β₂}{φ₂:K.Hom3 β₁' β₂'}(hθ:HEq θ₁ θ₂)(hφ:HEq φ₁ φ₂):HEq (V3 θ₁ φ₁) (V3 θ₂ φ₂):=by cases hf;cases hg;cases hh;cases Zq hα₁;cases Zq hα₂;cases Zq hβ₁;cases Zq hβ₂;cases Zq hθ;cases Zq hφ;exact Zr
lemma Qw {K:Z3}{A B C:K.Obj}{f₁ f₁' f₂ f₂':K.Hom1 B C}{g₁ g₁' g₂ g₂':K.Hom1 A B}(hf₁:f₁=f₁')(hf₂:f₂=f₂')(hg₁:g₁=g₁')(hg₂:g₂=g₂'){α₁ α₂:K.Hom2 f₁ f₂}{α₁' α₂':K.Hom2 f₁' f₂'}{β₁ β₂:K.Hom2 g₁ g₂}{β₁' β₂':K.Hom2 g₁' g₂'}(hα₁:HEq α₁ α₁')(hα₂:HEq α₂ α₂')(hβ₁:HEq β₁ β₁')(hβ₂:HEq β₂ β₂'){θ₁:K.Hom3 α₁ α₂}{θ₂:K.Hom3 α₁' α₂'}{φ₁:K.Hom3 β₁ β₂}{φ₂:K.Hom3 β₁' β₂'}(hθ:HEq θ₁ θ₂)(hφ:HEq φ₁ φ₂):HEq (H3 θ₁ φ₁) (H3 θ₂ φ₂):=by cases hf₁;cases hf₂;cases hg₁;cases hg₂;cases Zq hα₁;cases Zq hα₂;cases Zq hβ₁;cases Zq hβ₂;cases Zq hθ;cases Zq hφ;exact Zr
def Qo {x y:Zo}(m:Nat):Zh x y m m:=adjLData.id2 (A:=x) (B:=y) m
abbrev Zx (x y:Zo) (m:Nat):=Qo (x:=x) (y:=y) m
abbrev p1 {K:Z3} (P:ZA K)
  {x y:Zo} (m:Nat):K.Hom1 (P.mapObj x) (P.mapObj y):=
 P.map1 (A:=x) (B:=y) m
abbrev Zy {K:Z3} (F:ZA K) (x y:Zo) (m:Nat):=p1 F (x:=x) (y:=y) m
abbrev p2 {K:Z3} (P:ZA K)
  {x y:Zo} {m n:Nat} (α:Zh x y m n) :
  K.Hom2 (Zy P x y m) (Zy P x y n):=
 P.map2 (A:=x) (B:=y) α
abbrev I3 {K:Z3} (F:ZA K) {x y:Zo} {m n:Nat} (α:Zh x y m n):=K.id3 (p2 F α)
abbrev Ix {K:Z3} (F:ZA K) (x y:Zo) (m:Nat):=K.id3 (p2 F (Zx x y m))
abbrev M3 {K:Z3} (F:ZA K) {x y:Zo} {m n:Nat} (α β:Zh x y m n):=K.Hom3 (p2 F α) (p2 F β)
abbrev Px {K:Z3} (F:ZA K) (x y:Zo) (m:Nat):=p2 F (Zx x y m)
lemma Q6 {K:Z3}(F:ZA K){x y:Zo}{m n p:Nat}(α:Zh x y n p)(β:Zh x y m n){γ:Zh x y m p}(h:adjVcomp2 α β=γ):V2 (p2 F α) (p2 F β)=p2 F γ:=(ZF F α β).symm.trans (Zc (p2 F) h)
lemma QX {K:Z3}(H:Zi K)(F:ZA K){x y:Zo}{m n p:Nat}(α:Zh x y n p)(β:Zh x y m n):HEq (I3 F (adjVcomp2 α β)) (K.vcomp3 (I3 F α) (I3 F β)):=by rw[ZW H];exact QB rfl rfl (Ze (ZF F α β))
lemma QH {K:Z3}(H:Zi K)(F:ZA K){x y z:Zo}{m₁ n₁ m₂ n₂:Nat}(α:Zh y z m₁ n₁)(β:Zh x y m₂ n₂):HEq (I3 F (adjHcomp2 α β)) (K.hcomp3 (I3 F α) (I3 F β)):=by rw[Z7 H];exact QB (ZS F (A:=x) (B:=y) (C':=z) m₁ m₂) (ZS F (A:=x) (B:=y) (C':=z) n₁ n₂) (ZE F α β)
def RQ {K:Z3}(F:ZA K){x y:Zo}{m n p:Nat}{α₁ α₂:Zh x y n p}{β₁ β₂:Zh x y m n}{γ₁ γ₂:Zh x y m p}(h₁:adjVcomp2 α₁ β₁=γ₁)(h₂:adjVcomp2 α₂ β₂=γ₂)(θ:M3 F α₁ α₂)(φ:M3 F β₁ β₂):M3 F γ₁ γ₂:=RY (Q6 F α₁ β₁ h₁) (Q6 F α₂ β₂ h₂) (V3 θ φ)
lemma Rp {K:Z3}(F:ZA K){x y:Zo}{m n p:Nat}{α₁ α₂:Zh x y n p}{β₁ β₂:Zh x y m n}{γ₁ γ₂:Zh x y m p}(h₁:adjVcomp2 α₁ β₁=γ₁)(h₂:adjVcomp2 α₂ β₂=γ₂)(θ:M3 F α₁ α₂)(φ:M3 F β₁ β₂):HEq (RQ F h₁ h₂ θ φ) (V3 θ φ):=Ro _ _ _
def Ss {K:Z3}{A B:K.Obj}{f₁ f₂ g₁ g₂:K.Hom1 A B}(hf:f₁=f₂)(hg:g₁=g₂){α₁ β₁:K.Hom2 f₁ g₁}{α₂ β₂:K.Hom2 f₂ g₂}(hα:HEq α₁ α₂)(hβ:HEq β₁ β₂)(θ:K.Hom3 α₁ β₁):K.Hom3 α₂ β₂:=by cases hf;cases hg;cases Zq hα;cases Zq hβ;exact θ
lemma SN {K:Z3}{A B:K.Obj}{f₁ f₂ g₁ g₂:K.Hom1 A B}(hf:f₁=f₂)(hg:g₁=g₂){α₁ β₁:K.Hom2 f₁ g₁}{α₂ β₂:K.Hom2 f₂ g₂}(hα:HEq α₁ α₂)(hβ:HEq β₁ β₂)(θ:K.Hom3 α₁ β₁):HEq (Ss hf hg hα hβ θ) θ:=by cases hf;cases hg;cases Zq hα;cases Zq hβ;exact Zr
def Q9 {K:Z3}(F:ZA K){x y z:Zo}{m₁ n₁ m₂ n₂:Nat}{α₁ α₂:Zh y z m₁ n₁}{β₁ β₂:Zh x y m₂ n₂}(θ:M3 F α₁ α₂)(φ:M3 F β₁ β₂):M3 F (adjHcomp2 α₁ β₁) (adjHcomp2 α₂ β₂):=Ss (ZS F (A:=x) (B:=y) (C':=z) m₁ m₂).symm (ZS F (A:=x) (B:=y) (C':=z) n₁ n₂).symm (ZE F α₁ β₁).symm (ZE F α₂ β₂).symm (H3 θ φ)
lemma R6 {K:Z3}(F:ZA K){x y z:Zo}{m₁ n₁ m₂ n₂:Nat}{α₁ α₂:Zh y z m₁ n₁}{β₁ β₂:Zh x y m₂ n₂}(θ:M3 F α₁ α₂)(φ:M3 F β₁ β₂):HEq (Q9 F θ φ) (H3 θ φ):=SN _ _ _ _ _
def Q1:Zh .zero .zero 1 2:=adjHcomp2 (Zx .zero .zero 1) adjEta
def Q2:Zh .zero .zero 1 2:=adjHcomp2 adjEta (Zx .zero .zero 1)
def QZ:Zh .zero .zero 2 3:=adjHcomp2 (Zx .zero .zero 2) adjEta
def R8:Zh .zero .zero 2 3:=adjHcomp2 adjEta (Zx .zero .zero 2)
def Rq:Zh .zero .zero 2 3:=adjHcomp2 Q1 (Zx .zero .zero 1)
def Rk:Zh .zero .zero 3 2:=adjHcomp2 (Zx .zero .zero 1) Qe
def Rl:Zh .zero .zero 3 2:=adjHcomp2 Qe (Zx .zero .zero 1)
structure QN {K:Z3} (Phi:ZA K) where
 w:M3 Phi (adjVcomp2 Q1 Qe) (Zx .zero .zero 2)
 tri_bot:HEq (V3 w (I3 Phi Q1)) (I3 Phi Q1)
 tri_top:HEq (V3 (I3 Phi Qe) w) (I3 Phi Qe)
structure Ta {K:Z3} (Phi:ZA K) where
 u:M3 Phi (Zx .zero .zero 2) (adjVcomp2 Q2 Qe)
 tri_top:HEq (V3 (I3 Phi Qe) u) (I3 Phi Qe)
 tri_bot:HEq (V3 u (I3 Phi Q2)) (I3 Phi Q2)
lemma Ty {K:Z3}(H:Zi K)(F:ZA K)(W₁ W₂:QN F):W₁.w=W₂.w:=by
 let p:=adjVcomp2 Q1 Qe;let id2:=Zx .zero .zero 2
 have a:adjVcomp2 p p=p:=Q0 (by intro i;fin_cases i<;>rfl)
 have b:adjVcomp2 p id2=p:=Q0 (by intro i;fin_cases i<;>rfl)
 have c:adjVcomp2 id2 p=p:=Q0 (by intro i;fin_cases i<;>rfl)
 have d:adjVcomp2 id2 id2=id2:=Q0 (by intro i;fin_cases i<;>rfl)
 have e:adjVcomp2 Qe p=Qe:=Q0 (by intro i;fin_cases i<;>rfl)
 have f:adjVcomp2 Qe id2=Qe:=Q0 (by intro i;fin_cases i<;>rfl)
 have g:adjVcomp2 p Q1=Q1:=Q0 (by intro i;fin_cases i<;>rfl)
 have h:adjVcomp2 id2 Q1=Q1:=Q0 (by intro i;fin_cases i<;>rfl)
 have i:p2 F id2=K.id2 (Zy F .zero .zero 2):=F.map2_id (A:=.zero) (B:=.zero) (2:Nat)
 have j:HEq (V3 W₁.w W₂.w) W₁.w:=by
  have k:V3 W₁.w W₂.w =
    K.mcomp3 (V3 W₁.w (I3 F id2)) (V3 (I3 F p) W₂.w):=by
   rw[← Z0 H,ZZ H,ZT H]
  have l:HEq (V3 W₁.w (I3 F id2)) W₁.w:=Zt (Qd rfl rfl rfl Zr Zr (Ze i) (Ze i) Zr (QB rfl rfl (Ze i))) (Z8 H W₁.w)
  have m:HEq (V3 (I3 F p) W₂.w) (I3 F p):=by
   have n:=ZF F Q1 Qe;have o:HEq (V3 (I3 F p) W₂.w) (V3 (V3 (I3 F Q1) (I3 F Qe)) W₂.w):=Qd rfl rfl rfl (Ze n) (Ze n) Zr Zr (QX H F Q1 Qe) Zr;have q:=ZU H (I3 F Q1) (I3 F Qe) W₂.w
   have r:HEq (V3 (I3 F Q1) (V3 (I3 F Qe) W₂.w)) (V3 (I3 F Q1) (I3 F Qe)):=Qd rfl rfl rfl Zr Zr (Ze (Q6 F Qe p e)) (Ze (Q6 F Qe id2 f))
     Zr W₂.tri_top
   exact Zt o (Zt q (Zt r (QX H F Q1 Qe).symm))
  rw[k];have s:=Ri rfl rfl (Ze (Q6 F p p a)) (Ze (Q6 F p id2 b)) (Ze (Q6 F id2 id2 d)) l m;exact Zt s (Ze (ZZ H W₁.w))
 have t:HEq (V3 W₁.w W₂.w) W₂.w:=by
  have k:V3 W₁.w W₂.w =
    K.mcomp3 (V3 (I3 F id2) W₂.w) (V3 W₁.w (I3 F p)):=by
   rw[← Z0 H,ZT H,ZZ H]
  have l:HEq (V3 (I3 F id2) W₂.w) W₂.w:=Zt (Qd rfl rfl rfl (Ze i) (Ze i) Zr Zr (QB rfl rfl (Ze i)) Zr) (Z1 H W₂.w)
  have m:HEq (V3 W₁.w (I3 F p)) (I3 F p):=by
   have n:=ZF F Q1 Qe
   have o:HEq (V3 W₁.w (I3 F p)) (V3 W₁.w (V3 (I3 F Q1) (I3 F Qe))):=Qd rfl rfl rfl Zr Zr (Ze n) (Ze n)
     Zr (QX H F Q1 Qe)
   have q:=(ZU H W₁.w (I3 F Q1) (I3 F Qe)).symm
   have r:HEq (V3 (V3 W₁.w (I3 F Q1)) (I3 F Qe)) (V3 (I3 F Q1) (I3 F Qe)):=Qd rfl rfl rfl (Ze (Q6 F p Q1 g)) (Ze (Q6 F id2 Q1 h))
     Zr Zr W₁.tri_bot Zr
   exact Zt o (Zt q (Zt r (QX H F Q1 Qe).symm))
  rw[k];have s:=Ri rfl rfl (Ze (Q6 F p p a)) (Ze (Q6 F id2 p c)) (Ze (Q6 F id2 id2 d)) l m;exact Zt s (Ze (ZZ H W₂.w))
 exact Zq (Zt j.symm t)
lemma TY {K:Z3}(H:Zi K)(F:ZA K)(U₁ U₂:Ta F):U₁.u=U₂.u:=by
 let q:=adjVcomp2 Q2 Qe;let id2:=Zx .zero .zero 2
 have a:adjVcomp2 q q=q:=Q0 (by intro i;fin_cases i<;>rfl)
 have b:adjVcomp2 q id2=q:=Q0 (by intro i;fin_cases i<;>rfl)
 have c:adjVcomp2 id2 q=q:=Q0 (by intro i;fin_cases i<;>rfl)
 have d:adjVcomp2 id2 id2=id2:=Q0 (by intro i;fin_cases i<;>rfl)
 have e:adjVcomp2 Qe q=Qe:=Q0 (by intro i;fin_cases i<;>rfl)
 have f:adjVcomp2 Qe id2=Qe:=Q0 (by intro i;fin_cases i<;>rfl)
 have g:adjVcomp2 q Q2=Q2:=Q0 (by intro i;fin_cases i<;>rfl)
 have h:adjVcomp2 id2 Q2=Q2:=Q0 (by intro i;fin_cases i<;>rfl)
 have i:p2 F id2=K.id2 (Zy F .zero .zero 2):=F.map2_id (A:=.zero) (B:=.zero) (2:Nat)
 have j:HEq (V3 U₁.u U₂.u) U₁.u:=by
  have k:V3 U₁.u U₂.u =
    K.mcomp3 (V3 (I3 F q) U₂.u) (V3 U₁.u (I3 F id2)):=by
   rw[← Z0 H,ZT H,ZZ H]
  have l:HEq (V3 U₁.u (I3 F id2)) U₁.u:=Zt (Qd rfl rfl rfl Zr Zr (Ze i) (Ze i) Zr (QB rfl rfl (Ze i))) (Z8 H U₁.u)
  have m:HEq (V3 (I3 F q) U₂.u) (I3 F q):=by
   have n:=ZF F Q2 Qe;have o:HEq (V3 (I3 F q) U₂.u) (V3 (V3 (I3 F Q2) (I3 F Qe)) U₂.u):=Qd rfl rfl rfl (Ze n) (Ze n) Zr Zr (QX H F Q2 Qe) Zr;have p:=ZU H (I3 F Q2) (I3 F Qe) U₂.u
   have r:HEq (V3 (I3 F Q2) (V3 (I3 F Qe) U₂.u)) (V3 (I3 F Q2) (I3 F Qe)):=Qd rfl rfl rfl Zr Zr (Ze (Q6 F Qe id2 f)) (Ze (Q6 F Qe q e))
     Zr U₂.tri_top
   exact Zt o (Zt p (Zt r (QX H F Q2 Qe).symm))
  rw[k];have s:=Ri rfl rfl (Ze (Q6 F id2 id2 d)) (Ze (Q6 F q id2 b)) (Ze (Q6 F q q a)) m l;exact Zt s (Ze (ZT H U₁.u))
 have t:HEq (V3 U₁.u U₂.u) U₂.u:=by
  have k:V3 U₁.u U₂.u =
    K.mcomp3 (V3 U₁.u (I3 F q)) (V3 (I3 F id2) U₂.u):=by
   rw[← Z0 H,ZZ H,ZT H]
  have l:HEq (V3 (I3 F id2) U₂.u) U₂.u:=Zt (Qd rfl rfl rfl (Ze i) (Ze i) Zr Zr (QB rfl rfl (Ze i)) Zr) (Z1 H U₂.u)
  have m:HEq (V3 U₁.u (I3 F q)) (I3 F q):=by
   have n:=ZF F Q2 Qe
   have o:HEq (V3 U₁.u (I3 F q)) (V3 U₁.u (V3 (I3 F Q2) (I3 F Qe))):=Qd rfl rfl rfl Zr Zr (Ze n) (Ze n)
     Zr (QX H F Q2 Qe)
   have p:=(ZU H U₁.u (I3 F Q2) (I3 F Qe)).symm
   have r:HEq (V3 (V3 U₁.u (I3 F Q2)) (I3 F Qe)) (V3 (I3 F Q2) (I3 F Qe)):=Qd rfl rfl rfl (Ze (Q6 F id2 Q2 h)) (Ze (Q6 F q Q2 g))
     Zr Zr U₁.tri_bot Zr
   exact Zt o (Zt p (Zt r (QX H F Q2 Qe).symm))
  rw[k];have s:=Ri rfl rfl (Ze (Q6 F id2 id2 d)) (Ze (Q6 F id2 q c)) (Ze (Q6 F q q a)) m l;exact Zt s (Ze (ZT H U₂.u))
 exact Zq (Zt j.symm t)
def Qm {K:Z3}(F:ZA K)(W:QN F):M3 F Q1 Q2:=
 RQ F (Q0 (by intro|⟨0,_⟩=>rfl))
  (Q0 (by intro|⟨0,_⟩=>rfl))
  W.w (I3 F Q2)
lemma Tj {K:Z3}(H:Zi K)(F:ZA K)(W:QN F):HEq (V3 (I3 F Qe) (Qm F W)) (Ix F .zero .zero 1):=by
 let p:=adjVcomp2 Q1 Qe;let id2:=Zx .zero .zero 2
 have a:HEq (V3 (I3 F Qe) (Qm F W)) (V3 (I3 F Qe) (V3 W.w (I3 F Q2))):=
  Qd rfl rfl rfl Zr Zr (Ze (Q6 F p Q2 (Q0 (by intro|⟨0,_⟩=>rfl))).symm)
   (Ze (Q6 F id2 Q2 (Q0 (by intro|⟨0,_⟩=>rfl))).symm)
   Zr (Rp F _ _ W.w (I3 F Q2))
 have b:=(ZU H (I3 F Qe) W.w (I3 F Q2)).symm
 have c:HEq (V3 (V3 (I3 F Qe) W.w) (I3 F Q2)) (V3 (I3 F Qe) (I3 F Q2)):=
  Qd rfl rfl rfl (Ze (Q6 F Qe p (Q0 (by intro|⟨0,_⟩=>rfl|⟨1,_⟩=>rfl))))
   (Ze (Q6 F Qe id2 (Q0 (by intro|⟨0,_⟩=>rfl|⟨1,_⟩=>rfl))))
   Zr Zr W.tri_top Zr
 have d:HEq (V3 (I3 F Qe) (I3 F Q2))
   (Ix F .zero .zero 1):=by
  dsimp only[V3];rw[ZW H]
  exact QB rfl rfl (Ze (Q6 F Qe Q2 (Q0 (by intro|⟨0,_⟩=>rfl))))
 exact Zt a (Zt b (Zt c d))
lemma Tc {K:Z3}(H:Zi K)(F:ZA K)(W:QN F):HEq (V3 (Qm F W) (I3 F adjEta)) (I3 F (adjVcomp2 Q1 adjEta)):=by
 let p:=adjVcomp2 Q1 Qe;let id2:=Zx .zero .zero 2
 have a:HEq (V3 (Qm F W) (I3 F adjEta)) (V3 (V3 W.w (I3 F Q2)) (I3 F adjEta)):=
  Qd rfl rfl rfl (Ze (Q6 F p Q2 (Q0 (by intro|⟨0,_⟩=>rfl))).symm)
   (Ze (Q6 F id2 Q2 (Q0 (by intro|⟨0,_⟩=>rfl))).symm)
   Zr Zr (Rp F _ _ W.w (I3 F Q2)) Zr
 have b:=ZU H W.w (I3 F Q2) (I3 F adjEta);have c:adjVcomp2 Q2 adjEta=adjVcomp2 Q1 adjEta:=Q0 (fun i=>Fin.elim0 i)
 have d:HEq (V3 W.w (V3 (I3 F Q2) (I3 F adjEta)))
   (V3 W.w (V3 (I3 F Q1) (I3 F adjEta))):=by
  have e:=(Q6 F Q2 adjEta c).trans (ZF F Q1 adjEta);have hstep:HEq (V3 (I3 F Q2) (I3 F adjEta)) (V3 (I3 F Q1) (I3 F adjEta)):=Zt (Ze (ZW H _ _)) (Zt (QB rfl rfl (Ze e)) (Ze (ZW H _ _)).symm);exact Qd rfl rfl rfl Zr Zr (Ze e) (Ze e) Zr hstep
 have f:=(ZU H W.w (I3 F Q1) (I3 F adjEta)).symm
 have g:HEq (V3 (V3 W.w (I3 F Q1)) (I3 F adjEta)) (V3 (I3 F Q1) (I3 F adjEta)):=
  Qd rfl rfl rfl (Ze (Q6 F p Q1 (Q0 (by intro|⟨0,_⟩=>rfl))))
   (Ze (Q6 F id2 Q1 (Q0 (by intro|⟨0,_⟩=>rfl))))
   Zr Zr W.tri_bot Zr
 exact Zt a (Zt b (Zt d (Zt f (Zt g (QX H F Q1 adjEta).symm))))
lemma Ur {K:Z3}(H:Zi K)(F:ZA K)(W:QN F):let δ:=Qm F W
  let s0:Zh .zero .zero 1 3:=adjVcomp2 QZ Q1
  let s1:Zh .zero .zero 1 3:=adjVcomp2 QZ Q2
  let s2:Zh .zero .zero 1 3:=adjVcomp2 R8 Q2
  let step01:M3 F s0 s1:=RQ F rfl rfl (I3 F QZ) δ
  let step12:M3 F s1 s2:=
   RQ F (Q0 (by intro|⟨0,_⟩=>rfl)) rfl
    (I3 F R8) δ
  let step02:M3 F s0 s2:=
   RQ F (Q0 (by intro|⟨0,_⟩=>rfl))
    (Q0 (by intro|⟨0,_⟩=>rfl))
    (I3 F Rq) δ
  K.mcomp3 step12 step01=step02:=by
 intro δ s0 s1 s2 step01 step12 step02
 let Tδ:M3 F QZ Rq:=
  RY (Zc (p2 F) (Q0 (by intro|⟨0,_⟩=>rfl|⟨1,_⟩=>rfl)))
   (Zc (p2 F) (Q0 (by intro|⟨0,_⟩=>rfl|⟨1,_⟩=>rfl)))
   (Q9 F (Ix F .zero .zero 1) δ)
 have hTδ_et:HEq (V3 Tδ (I3 F Q2)) step12:=by
  have a:HEq (V3 Tδ (I3 F Q2))
    (H3 (I3 F adjEta) δ):=by
   have b:HEq (V3 Tδ (I3 F Q2)) (V3 (H3 (Ix F .zero .zero 1) δ) (H3 (I3 F adjEta) (Ix F .zero .zero 1))):=
    Qd (ZS F (A:=.zero) (B:=.zero) (C':=.zero) (0:Nat) (1:Nat)) (ZS F (A:=.zero) (B:=.zero) (C':=.zero) (1:Nat) (1:Nat)) (ZS F (A:=.zero) (B:=.zero) (C':=.zero) (1:Nat) (2:Nat)) (Zt (Ze (Zc (p2 F) (Q0 (by intro|⟨0,_⟩=>rfl|⟨1,_⟩=>rfl))))
      (ZE F (Zx .zero .zero 1) Q1)) (Zt (Ze (Zc (p2 F) (Q0 (by intro|⟨0,_⟩=>rfl|⟨1,_⟩=>rfl))))
      (ZE F (Zx .zero .zero 1) Q2)) (ZE F adjEta (Zx .zero .zero 1)) (ZE F adjEta (Zx .zero .zero 1)) (Zt (Ro _ _ _) (R6 F _ _)) (QH H F adjEta (Zx .zero .zero 1))
   have c:=(ZX H (Ix F .zero .zero 1) (I3 F adjEta) δ (Ix F .zero .zero 1)).symm;have hid1:Px F .zero .zero 1=K.id2 (Zy F .zero .zero 1):=F.map2_id (A:=.zero) (B:=.zero) (1:Nat);have d:HEq (V3 (Ix F .zero .zero 1) (I3 F adjEta)) (I3 F adjEta):=Zt (Ze (ZW H _ _)) (QB rfl rfl (Ze (Q6 F (Qo 1) adjEta (Q0 (fun i=>Fin.elim0 i)))));have e:HEq (V3 δ (Ix F .zero .zero 1)) δ:=Zt (Qd rfl rfl rfl Zr Zr (Ze hid1) (Ze hid1) Zr (QB rfl rfl (Ze hid1))) (Z8 H δ)
   have j:HEq (H3 (V3 (Ix F .zero .zero 1) (I3 F adjEta)) (V3 δ (Ix F .zero .zero 1))) (H3 (I3 F adjEta) δ):=
    Qw rfl rfl rfl rfl (Ze (Q6 F (Qo 1) adjEta (Q0 (fun i=>Fin.elim0 i)))) (Ze (Q6 F (Qo 1) adjEta (Q0 (fun i=>Fin.elim0 i)))) (Ze (Q6 F Q1 (Qo 1) (Q0 (by intro|⟨0,_⟩=>rfl))))
     (Ze (Q6 F Q2 (Qo 1) (Q0 (by intro|⟨0,_⟩=>rfl))))
     d e
   exact Zt b (Zt c j)
  have k:HEq step12 (H3 (I3 F adjEta) δ):=by
   have b:HEq step12 (V3 (I3 F R8) δ):=Rp F _ _ _ _
   have c:HEq (V3 (I3 F R8) δ) (V3 (H3 (I3 F adjEta) (Ix F .zero .zero 2)) (H3 (Ix F .zero .zero 0) δ)):=by
    have l:Zy F .zero .zero 0=K.id1 (F.mapObj .zero):=F.map1_id .zero
    have m:HEq (Px F .zero .zero 0) (K.id2 (K.id1 (F.mapObj .zero))):=
     Zt (Ze (F.map2_id (A:=.zero) (B:=.zero) (0:Nat))) ((fun {f g:K.Hom1 (F.mapObj .zero) (F.mapObj .zero)} (h:f=g)=>(by cases h;exact Zr:HEq (K.id2 f) (K.id2 g))) l)
    have hid0:=QB l l m;have n:HEq δ (H3 (Ix F .zero .zero 0) δ):=Zt (H.hcomp3_id1_left δ).symm (Qw l.symm l.symm rfl rfl m.symm m.symm Zr Zr hid0.symm Zr)
    exact Qd (ZS F (A:=.zero) (B:=.zero) (C':=.zero) (0:Nat) (1:Nat)) (ZS F (A:=.zero) (B:=.zero) (C':=.zero) (0:Nat) (2:Nat)) (ZS F (A:=.zero) (B:=.zero) (C':=.zero) (1:Nat) (2:Nat)) (ZE F adjEta (Zx .zero .zero 2)) (ZE F adjEta (Zx .zero .zero 2)) (Zt (Ze (Zc (p2 F) (Q0 (by intro|⟨0,_⟩=>rfl))))
      (ZE F (Zx .zero .zero 0) Q1)) (Zt (Ze (Zc (p2 F) (Q0 (by intro|⟨0,_⟩=>rfl))))
      (ZE F (Zx .zero .zero 0) Q2)) (QH H F adjEta (Zx .zero .zero 2)) n
   have j:=(ZX H (I3 F adjEta) (Ix F .zero .zero 0) (Ix F .zero .zero 2) δ).symm;have o:Px F .zero .zero 2=K.id2 (Zy F .zero .zero 2):=F.map2_id (A:=.zero) (B:=.zero) (2:Nat);have p:HEq (V3 (I3 F adjEta) (Ix F .zero .zero 0)) (I3 F adjEta):=Zt (Ze (ZW H _ _)) (QB rfl rfl (Ze (Q6 F adjEta (Qo 0) (Q0 (fun i=>Fin.elim0 i)))));have q:HEq (V3 (Ix F .zero .zero 2) δ) δ:=Zt (Qd rfl rfl rfl (Ze o) (Ze o) Zr Zr (QB rfl rfl (Ze o)) Zr) (Z1 H δ)
   have n:HEq (H3 (V3 (I3 F adjEta) (Ix F .zero .zero 0)) (V3 (Ix F .zero .zero 2) δ)) (H3 (I3 F adjEta) δ):=
    Qw rfl rfl rfl rfl (Ze (Q6 F adjEta (Qo 0) (Q0 (fun i=>Fin.elim0 i)))) (Ze (Q6 F adjEta (Qo 0) (Q0 (fun i=>Fin.elim0 i)))) (Ze (Q6 F (Qo 2) Q1 (Q0 (by intro|⟨0,_⟩=>rfl))))
     (Ze (Q6 F (Qo 2) Q2 (Q0 (by intro|⟨0,_⟩=>rfl))))
     p q
   exact Zt b (Zt c (Zt j n))
  exact Zt a k.symm
 have hTδ_te:HEq (V3 Tδ (I3 F Q1)) (I3 F s0):=by
  have b:HEq (V3 Tδ (I3 F Q1)) (V3 (H3 (Ix F .zero .zero 1) δ) (H3 (Ix F .zero .zero 1) (I3 F adjEta))):=
   Qd (ZS F (A:=.zero) (B:=.zero) (C':=.zero) (1:Nat) (0:Nat)) (ZS F (A:=.zero) (B:=.zero) (C':=.zero) (1:Nat) (1:Nat)) (ZS F (A:=.zero) (B:=.zero) (C':=.zero) (1:Nat) (2:Nat)) (Zt (Ze (Zc (p2 F) (Q0 (by intro|⟨0,_⟩=>rfl|⟨1,_⟩=>rfl))))
     (ZE F (Zx .zero .zero 1) Q1)) (Zt (Ze (Zc (p2 F) (Q0 (by intro|⟨0,_⟩=>rfl|⟨1,_⟩=>rfl))))
     (ZE F (Zx .zero .zero 1) Q2)) (ZE F (Zx .zero .zero 1) adjEta) (ZE F (Zx .zero .zero 1) adjEta) (Zt (Ro _ _ _) (R6 F _ _)) (QH H F (Zx .zero .zero 1) adjEta)
  have c:=(ZX H (Ix F .zero .zero 1) (Ix F .zero .zero 1) δ (I3 F adjEta)).symm
  have d:HEq (V3 (Ix F .zero .zero 1) (Ix F .zero .zero 1))
    (Ix F .zero .zero 1):=by
   dsimp only[V3];rw[ZW H]
   exact QB rfl rfl (Ze (Q6 F (Qo 1) (Qo 1) (Q0 (by intro|⟨0,_⟩=>rfl))))
  have j:HEq (H3 (V3 (Ix F .zero .zero 1) (Ix F .zero .zero 1)) (V3 δ (I3 F adjEta))) (H3 (Ix F .zero .zero 1) (I3 F (adjVcomp2 Q1 adjEta))):=
   Qw rfl rfl rfl rfl (Ze (Q6 F (Qo 1) (Qo 1) (Q0 (by intro|⟨0,_⟩=>rfl))))
    (Ze (Q6 F (Qo 1) (Qo 1) (Q0 (by intro|⟨0,_⟩=>rfl))))
    (Ze (Q6 F Q1 adjEta rfl)) (Ze (Q6 F Q2 adjEta (Q0 (fun i=>Fin.elim0 i))))
    d (Tc H F W)
  have n:HEq (H3 (Ix F .zero .zero 1) (I3 F (adjVcomp2 Q1 adjEta))) (I3 F s0):=
   Zt (QH H F (Zx .zero .zero 1) (adjVcomp2 Q1 adjEta)).symm (QB rfl rfl (Ze (Zc (p2 F) (Q0 (by intro|⟨0,_⟩=>rfl)))))
  exact Zt b (Zt c (Zt j n))
 have r:HEq (V3 Tδ δ) (K.mcomp3 step12 step01):=by
  have s:V3 Tδ δ=K.mcomp3 (V3 Tδ (I3 F Q2))
        (V3 (I3 F QZ) δ):=by
   rw[← Z0 H,ZZ H,ZT H]
  rw[s]
  exact Ri rfl rfl (Ze (Q6 F QZ Q1 rfl)) (Ze (Q6 F QZ Q2 rfl)) (Ze (Q6 F Rq Q2 (Q0 (by intro|⟨0,_⟩=>rfl))))
   hTδ_et (Rp F _ _ _ _).symm
 have t:HEq (V3 Tδ δ) step02:=by
  have s:V3 Tδ δ=K.mcomp3 (V3 (I3 F Rq) δ)
        (V3 Tδ (I3 F Q1)):=by
   rw[← Z0 H,ZT H,ZZ H]
  rw[s]
  have u:HEq (K.mcomp3 (V3 (I3 F Rq) δ) (V3 Tδ (I3 F Q1))) (K.mcomp3 step02 (I3 F s0)):=
   Ri rfl rfl (Ze (Q6 F QZ Q1 rfl)) (Ze (Q6 F Rq Q1 (Q0 (by intro|⟨0,_⟩=>rfl))))
    (Ze (Q6 F Rq Q2 (Q0 (by intro|⟨0,_⟩=>rfl))))
    (Rp F _ _ _ _).symm hTδ_te
  exact Zt u (Ze (ZZ H step02))
 exact Zq (Zt r.symm t)
def UE {K:Z3}(H:Zi K)(F:ZA K)(W:QN F):Ta F:=
 let δ:=Qm F W
 let δT:K.Hom3 (p2 F (adjHcomp2 Q1 (Zx .zero .zero 1))) (p2 F (adjHcomp2 Q2 (Zx .zero .zero 1))):=Q9 F δ (Ix F .zero .zero 1)
 let uVal:K.Hom3 (Px F .zero .zero 2) (p2 F (adjVcomp2 Q2 Qe)):=
   RQ F (Q0 (by intro|⟨0,_⟩=>rfl|⟨1,_⟩=>rfl))
     (Q0 (by intro|⟨0,_⟩=>rfl|⟨1,_⟩=>rfl))
     (I3 F Rk) δT
 { u:=uVal
   tri_top:=by
     have a:HEq (V3 (I3 F Qe) uVal) (V3 (I3 F Qe) (V3 (I3 F Rk) δT)):=
       Qd rfl rfl rfl Zr Zr (Ze (Q6 F Rk _ (Q0 (by intro|⟨0,_⟩=>rfl|⟨1,_⟩=>rfl))).symm)
         (Ze (Q6 F Rk _ (Q0 (by intro|⟨0,_⟩=>rfl|⟨1,_⟩=>rfl))).symm)
         Zr (Rp F _ _ _ _)
     have b:=(ZU H (I3 F Qe) (I3 F Rk) δT).symm
     have c:adjVcomp2 Qe Rk=adjVcomp2 Qe Rl:=Q0 (by intro i;fin_cases i<;>rfl)
     have d:=(Q6 F Qe Rk c).trans (ZF F Qe Rl);have hstep:HEq (V3 (I3 F Qe) (I3 F Rk)) (V3 (I3 F Qe) (I3 F Rl)):=Zt (Ze (ZW H _ _)) (Zt (QB rfl rfl (Ze d)) (Ze (ZW H _ _)).symm);have e:HEq (V3 (V3 (I3 F Qe) (I3 F Rk)) δT) (V3 (V3 (I3 F Qe) (I3 F Rl)) δT):=Qd rfl rfl rfl (Ze d) (Ze d) Zr Zr hstep Zr;have f:=ZU H (I3 F Qe) (I3 F Rl) δT
     have g:HEq (V3 (I3 F Rl) δT) (Ix F .zero .zero 2):=by
       have h:HEq (V3 (I3 F Rl) δT) (V3 (H3 (I3 F Qe) (Ix F .zero .zero 1)) (H3 δ (Ix F .zero .zero 1))):=Qd (ZS F (A:=.zero) (B:=.zero) (C':=.zero) (1:Nat) (1:Nat)) (ZS F (A:=.zero) (B:=.zero) (C':=.zero) (2:Nat) (1:Nat)) (ZS F (A:=.zero) (B:=.zero) (C':=.zero) (1:Nat) (1:Nat)) (ZE F Qe (Qo 1)) (ZE F Qe (Qo 1)) (ZE F Q1 (Qo 1)) (ZE F Q2 (Qo 1)) (QH H F Qe (Qo 1)) (R6 F _ _);have j:=(ZX H (I3 F Qe) δ (Ix F .zero .zero 1) (Ix F .zero .zero 1)).symm
       have k:HEq (V3 (Ix F .zero .zero 1) (Ix F .zero .zero 1)) (Ix F .zero .zero 1):=
         Zt (Ze (ZW H _ _)) (QB rfl rfl (Ze (Q6 F (Qo 1) (Qo 1) (Q0 (by intro|⟨0,_⟩=>rfl)))))
       have l:HEq (H3 (V3 (I3 F Qe) δ) (V3 (Ix F .zero .zero 1) (Ix F .zero .zero 1))) (H3 (Ix F .zero .zero 1) (Ix F .zero .zero 1)):=
         Qw rfl rfl rfl rfl (Ze (Q6 F Qe Q1 (Q0 (by intro|⟨0,_⟩=>rfl))))
           (Ze (Q6 F Qe Q2 (Q0 (by intro|⟨0,_⟩=>rfl))))
           (Ze (Q6 F (Qo 1) (Qo 1) (Q0 (by intro|⟨0,_⟩=>rfl))))
           (Ze (Q6 F (Qo 1) (Qo 1) (Q0 (by intro|⟨0,_⟩=>rfl))))
           (Tj H F W) k
       have m:HEq (H3 (Ix F .zero .zero 1) (Ix F .zero .zero 1)) (Ix F .zero .zero 2):=
         Zt (QH H F (Zx .zero .zero 1) (Zx .zero .zero 1)).symm (QB rfl rfl (Ze (Zc (p2 F) (Q0 (by intro|⟨0,_⟩=>rfl|⟨1,_⟩=>rfl)))))
       exact Zt h (Zt j (Zt l m))
     have n:HEq (V3 (I3 F Qe) (V3 (I3 F Rl) δT)) (V3 (I3 F Qe) (Ix F .zero .zero 2)):=
       Qd rfl rfl rfl Zr Zr (Ze (Q6 F Rl _ (Q0 (by intro|⟨0,_⟩=>rfl|⟨1,_⟩=>rfl))))
         (Ze (Q6 F Rl _ (Q0 (by intro|⟨0,_⟩=>rfl|⟨1,_⟩=>rfl))))
         Zr g
     have o:HEq (V3 (I3 F Qe) (Ix F .zero .zero 2)) (I3 F Qe):=
       Zt (Ze (ZW H _ _)) (QB rfl rfl (Ze (Q6 F Qe (Qo 2) (Q0 (by intro|⟨0,_⟩=>rfl|⟨1,_⟩=>rfl)))))
     exact Zt a (Zt b (Zt e (Zt f (Zt n o))))
   tri_bot:=by
     have a:HEq (V3 uVal (I3 F Q2)) (V3 (V3 (I3 F Rk) δT) (I3 F Q2)):=
       Qd rfl rfl rfl (Ze (Q6 F Rk _ (Q0 (by intro|⟨0,_⟩=>rfl|⟨1,_⟩=>rfl))).symm)
         (Ze (Q6 F Rk _ (Q0 (by intro|⟨0,_⟩=>rfl|⟨1,_⟩=>rfl))).symm)
         Zr Zr (Rp F _ _ _ _) Zr
     have b:=ZU H (I3 F Rk) δT (I3 F Q2)
     have p:HEq (V3 δT (I3 F Q2))
         (I3 F (adjHcomp2 (adjVcomp2 Q1 adjEta) (Zx .zero .zero 1))):=by
       have h:HEq (V3 δT (I3 F Q2)) (V3 (H3 δ (Ix F .zero .zero 1)) (H3 (I3 F adjEta) (Ix F .zero .zero 1))):=Qd (ZS F (A:=.zero) (B:=.zero) (C':=.zero) (0:Nat) (1:Nat)) (ZS F (A:=.zero) (B:=.zero) (C':=.zero) (1:Nat) (1:Nat)) (ZS F (A:=.zero) (B:=.zero) (C':=.zero) (2:Nat) (1:Nat)) (ZE F Q1 (Qo 1)) (ZE F Q2 (Qo 1)) (ZE F adjEta (Qo 1)) (ZE F adjEta (Qo 1)) (R6 F _ _) (QH H F adjEta (Qo 1));have j:=(ZX H δ (I3 F adjEta) (Ix F .zero .zero 1) (Ix F .zero .zero 1)).symm
       have k:HEq (V3 (Ix F .zero .zero 1) (Ix F .zero .zero 1)) (Ix F .zero .zero 1):=
         Zt (Ze (ZW H _ _)) (QB rfl rfl (Ze (Q6 F (Qo 1) (Qo 1) (Q0 (by intro|⟨0,_⟩=>rfl)))))
       have l:HEq (H3 (V3 δ (I3 F adjEta)) (V3 (Ix F .zero .zero 1) (Ix F .zero .zero 1))) (H3 (I3 F (adjVcomp2 Q1 adjEta)) (Ix F .zero .zero 1)):=
         Qw rfl rfl rfl rfl (Ze (Q6 F Q1 adjEta rfl)) (Ze (Q6 F Q2 adjEta (Q0 (fun i=>Fin.elim0 i)))) (Ze (Q6 F (Qo 1) (Qo 1) (Q0 (by intro|⟨0,_⟩=>rfl))))
           (Ze (Q6 F (Qo 1) (Qo 1) (Q0 (by intro|⟨0,_⟩=>rfl))))
           (Tc H F W) k
       exact Zt h (Zt j (Zt l (QH H F _ _).symm))
     have e:HEq (V3 (I3 F Rk) (V3 δT (I3 F Q2))) (V3 (I3 F Rk) (I3 F (adjHcomp2 (adjVcomp2 Q1 adjEta) (Zx .zero .zero 1)))):=
       Qd rfl rfl rfl Zr Zr (Ze (Q6 F _ Q2 (Q0 (by intro|⟨0,_⟩=>rfl))))
         (Ze (Q6 F _ Q2 (Q0 (by intro|⟨0,_⟩=>rfl))))
         Zr p
     have f:HEq (V3 (I3 F Rk) (I3 F (adjHcomp2 (adjVcomp2 Q1 adjEta) (Zx .zero .zero 1)))) (I3 F Q2):=
       Zt (Ze (ZW H _ _)) (QB rfl rfl (Ze (Q6 F Rk _ (Q0 (by intro|⟨0,_⟩=>rfl)))))
     exact Zt a (Zt b (Zt e f)) }
lemma TK {K:Z3}(H:Zi K)(F:ZA K)(W:QN F):HEq (K.mcomp3 (UE H F W).u W.w) (V3 (Qm F W) (I3 F Qe)):=by
 let U:=UE H F W;let p:=adjVcomp2 Q1 Qe;let q:=adjVcomp2 Q2 Qe;let id2:=Zx .zero .zero 2;have a:p2 F id2=K.id2 (Zy F .zero .zero 2):=F.map2_id (A:=.zero) (B:=.zero) (2:Nat)
 have b:HEq (V3 U.u W.w) (K.mcomp3 U.u W.w):=by
  have c:V3 U.u W.w =
    K.mcomp3 (V3 U.u (I3 F id2)) (V3 (I3 F id2) W.w):=by
   rw[← Z0 H,ZZ H,ZT H]
  have d:HEq (V3 U.u (I3 F id2)) U.u:=Zt (Qd rfl rfl rfl Zr Zr (Ze a) (Ze a) Zr (QB rfl rfl (Ze a))) (Z8 H U.u);have e:HEq (V3 (I3 F id2) W.w) W.w:=Zt (Qd rfl rfl rfl (Ze a) (Ze a) Zr Zr (QB rfl rfl (Ze a)) Zr) (Z1 H W.w);rw[c]
  exact Ri rfl rfl (Ze (Q6 F id2 p (Q0 (by intro|⟨0,_⟩=>rfl|⟨1,_⟩=>rfl))))
   (Ze (Q6 F id2 id2 (Q0 (by intro|⟨0,_⟩=>rfl|⟨1,_⟩=>rfl))))
   (Ze (Q6 F q id2 (Q0 (by intro|⟨0,_⟩=>rfl|⟨1,_⟩=>rfl))))
   d e
 have f:HEq (V3 U.u (I3 F Q1)) (Qm F W):=by
  have g:HEq (V3 U.u (Qm F W)) (Qm F W):=by
   have c:V3 U.u (Qm F W)=K.mcomp3 (V3 U.u (I3 F Q2))
         (V3 (I3 F id2) (Qm F W)):=by
    rw[← Z0 H,ZZ H,ZT H]
   have e:HEq (V3 (I3 F id2) (Qm F W)) (Qm F W):=Zt (Qd rfl rfl rfl (Ze a) (Ze a) Zr Zr (QB rfl rfl (Ze a)) Zr) (Z1 H (Qm F W));rw[c]
   have h:HEq (K.mcomp3 (V3 U.u (I3 F Q2)) (V3 (I3 F id2) (Qm F W))) (K.mcomp3 (I3 F Q2) (Qm F W)):=
    Ri rfl rfl (Ze (Q6 F id2 Q1 (Q0 (by intro|⟨0,_⟩=>rfl))))
     (Ze (Q6 F id2 Q2 (Q0 (by intro|⟨0,_⟩=>rfl))))
     (Ze (Q6 F q Q2 (Q0 (by intro|⟨0,_⟩=>rfl))))
     U.tri_bot e
   exact Zt h (Ze (ZT H (Qm F W)))
  have j:HEq (V3 U.u (Qm F W)) (V3 U.u (I3 F Q1)):=by
   have c:V3 U.u (Qm F W)=K.mcomp3 (V3 (I3 F q) (Qm F W))
         (V3 U.u (I3 F Q1)):=by
    rw[← Z0 H,ZT H,ZZ H]
   have d:HEq (V3 (I3 F q) (Qm F W)) (I3 F Q2):=by
    have k:=ZF F Q2 Qe;have l:HEq (V3 (I3 F q) (Qm F W)) (V3 (V3 (I3 F Q2) (I3 F Qe)) (Qm F W)):=Qd rfl rfl rfl (Ze k) (Ze k) Zr Zr (QX H F Q2 Qe) Zr;have m:=ZU H (I3 F Q2) (I3 F Qe) (Qm F W)
    have n:HEq (V3 (I3 F Q2) (V3 (I3 F Qe) (Qm F W))) (V3 (I3 F Q2) (Ix F .zero .zero 1)):=
     Qd rfl rfl rfl Zr Zr (Ze (Q6 F Qe Q1 (Q0 (by intro|⟨0,_⟩=>rfl))))
      (Ze (Q6 F Qe Q2 (Q0 (by intro|⟨0,_⟩=>rfl))))
      Zr (Tj H F W)
    have o:HEq (V3 (I3 F Q2) (Ix F .zero .zero 1)) (I3 F Q2):=
     Zt (Ze (ZW H _ _)) (QB rfl rfl (Ze (Q6 F Q2 (Qo 1) (Q0 (by intro|⟨0,_⟩=>rfl)))))
    exact Zt l (Zt m (Zt n o))
   rw[c]
   have h:HEq (K.mcomp3 (V3 (I3 F q) (Qm F W)) (V3 U.u (I3 F Q1))) (K.mcomp3 (K.id3 (K.vcomp2 (p2 F q) (p2 F Q1))) (V3 U.u (I3 F Q1))):=
    Ri rfl rfl Zr Zr (Ze ((Q6 F q Q2 (Q0 (by intro|⟨0,_⟩=>rfl))).trans
      (Q6 F q Q1 (Q0 (by intro|⟨0,_⟩=>rfl))).symm))
     (Zt d (QB rfl rfl (Ze (Q6 F q Q1 (Q0 (by intro|⟨0,_⟩=>rfl))).symm)))
     Zr
   exact Zt h (Ze (ZT H _))
  exact Zt j.symm g
 have r:HEq (V3 U.u W.w) (V3 (Qm F W) (I3 F Qe)):=by
  have c:V3 U.u W.w =
    K.mcomp3 (V3 (I3 F q) W.w) (V3 U.u (I3 F p)):=by
   rw[← Z0 H,ZT H,ZZ H]
  have d:HEq (V3 (I3 F q) W.w) (I3 F q):=by
   have k:=ZF F Q2 Qe;have l:HEq (V3 (I3 F q) W.w) (V3 (V3 (I3 F Q2) (I3 F Qe)) W.w):=Qd rfl rfl rfl (Ze k) (Ze k) Zr Zr (QX H F Q2 Qe) Zr;have m:=ZU H (I3 F Q2) (I3 F Qe) W.w
   have n:HEq (V3 (I3 F Q2) (V3 (I3 F Qe) W.w)) (V3 (I3 F Q2) (I3 F Qe)):=
    Qd rfl rfl rfl Zr Zr (Ze (Q6 F Qe p (Q0 (by intro|⟨0,_⟩=>rfl|⟨1,_⟩=>rfl))))
     (Ze (Q6 F Qe id2 (Q0 (by intro|⟨0,_⟩=>rfl|⟨1,_⟩=>rfl))))
     Zr W.tri_top
   exact Zt l (Zt m (Zt n (QX H F Q2 Qe).symm))
  have e:HEq (V3 U.u (I3 F p)) (V3 (Qm F W) (I3 F Qe)):=by
   have s:=ZF F Q1 Qe
   have l:HEq (V3 U.u (I3 F p)) (V3 U.u (V3 (I3 F Q1) (I3 F Qe))):=Qd rfl rfl rfl Zr Zr (Ze s) (Ze s)
     Zr (QX H F Q1 Qe)
   have m:=(ZU H U.u (I3 F Q1) (I3 F Qe)).symm
   have n:HEq (V3 (V3 U.u (I3 F Q1)) (I3 F Qe)) (V3 (Qm F W) (I3 F Qe)):=
    Qd rfl rfl rfl (Ze (Q6 F id2 Q1 (Q0 (by intro|⟨0,_⟩=>rfl))))
     (Ze (Q6 F q Q1 (Q0 (by intro|⟨0,_⟩=>rfl))))
     Zr Zr f Zr
   exact Zt l (Zt m n)
  rw[c]
  have h:HEq (K.mcomp3 (V3 (I3 F q) W.w) (V3 U.u (I3 F p))) (K.mcomp3 (K.id3 (K.vcomp2 (p2 F Q2) (p2 F Qe))) (V3 (Qm F W) (I3 F Qe))):=
   Ri rfl rfl (Ze ((Q6 F id2 p (Q0 (by intro|⟨0,_⟩=>rfl|⟨1,_⟩=>rfl))).trans
     (ZF F Q1 Qe))) (Ze ((Q6 F q p (Q0 (by intro|⟨0,_⟩=>rfl|⟨1,_⟩=>rfl))).trans
     (ZF F Q2 Qe))) (Ze ((Q6 F q id2 (Q0 (by intro|⟨0,_⟩=>rfl|⟨1,_⟩=>rfl))).trans
     (ZF F Q2 Qe))) (Zt d (QB rfl rfl (Ze (ZF F Q2 Qe))))
    e
  exact Zt h (Ze (ZT H _))
 exact Zt b.symm r
def UH {K:Z3}(H:Zi K)(F:ZA K)(U:Ta F):QN F:=
 let δ:M3 F Q1 Q2:=
   RQ F (Q0 (by intro|⟨0,_⟩=>rfl))
     (Q0 (by intro|⟨0,_⟩=>rfl))
     U.u (I3 F Q1)
 let hδ_mu:HEq (V3 (I3 F Qe) δ) (Ix F .zero .zero 1):=by
   let q:=adjVcomp2 Q2 Qe;let id2:=Zx .zero .zero 2
   have a:HEq (V3 (I3 F Qe) δ) (V3 (I3 F Qe) (V3 U.u (I3 F Q1))):=
     Qd rfl rfl rfl Zr Zr (Ze (Q6 F id2 Q1 (Q0 (by intro|⟨0,_⟩=>rfl))).symm)
       (Ze (Q6 F q Q1 (Q0 (by intro|⟨0,_⟩=>rfl))).symm)
       Zr (Rp F _ _ U.u (I3 F Q1))
   have b:=(ZU H (I3 F Qe) U.u (I3 F Q1)).symm
   have c:HEq (V3 (V3 (I3 F Qe) U.u) (I3 F Q1)) (V3 (I3 F Qe) (I3 F Q1)):=
     Qd rfl rfl rfl (Ze (Q6 F Qe id2 (Q0 (by intro|⟨0,_⟩=>rfl|⟨1,_⟩=>rfl))))
       (Ze (Q6 F Qe q (Q0 (by intro|⟨0,_⟩=>rfl|⟨1,_⟩=>rfl))))
       Zr Zr U.tri_top Zr
   have d:HEq (V3 (I3 F Qe) (I3 F Q1)) (Ix F .zero .zero 1):=
     Zt (Ze (ZW H _ _)) (QB rfl rfl (Ze (Q6 F Qe Q1 (Q0 (by intro|⟨0,_⟩=>rfl)))))
   exact Zt a (Zt b (Zt c d))
 let hδ_eta:HEq (V3 δ (I3 F adjEta)) (I3 F (adjVcomp2 Q2 adjEta)):=by
   let q:=adjVcomp2 Q2 Qe;let id2:=Zx .zero .zero 2
   have a:HEq (V3 δ (I3 F adjEta)) (V3 (V3 U.u (I3 F Q1)) (I3 F adjEta)):=
     Qd rfl rfl rfl (Ze (Q6 F id2 Q1 (Q0 (by intro|⟨0,_⟩=>rfl))).symm)
       (Ze (Q6 F q Q1 (Q0 (by intro|⟨0,_⟩=>rfl))).symm)
       Zr Zr (Rp F _ _ U.u (I3 F Q1)) Zr
   have b:=ZU H U.u (I3 F Q1) (I3 F adjEta);have e:K.vcomp2 (p2 F Q1) (p2 F adjEta)=K.vcomp2 (p2 F Q2) (p2 F adjEta):=(Q6 F Q1 adjEta (Q0 (fun i=>Fin.elim0 i))).trans (ZF F Q2 adjEta);have hstep:HEq (V3 (I3 F Q1) (I3 F adjEta)) (V3 (I3 F Q2) (I3 F adjEta)):=Zt (Ze (ZW H _ _)) (Zt (QB rfl rfl (Ze e)) (Ze (ZW H _ _)).symm);have c:HEq (V3 U.u (V3 (I3 F Q1) (I3 F adjEta))) (V3 U.u (V3 (I3 F Q2) (I3 F adjEta))):=Qd rfl rfl rfl Zr Zr (Ze e) (Ze e) Zr hstep;have d:=(ZU H U.u (I3 F Q2) (I3 F adjEta)).symm
   have f:HEq (V3 (V3 U.u (I3 F Q2)) (I3 F adjEta)) (V3 (I3 F Q2) (I3 F adjEta)):=
     Qd rfl rfl rfl (Ze (Q6 F id2 Q2 (Q0 (by intro|⟨0,_⟩=>rfl))))
       (Ze (Q6 F q Q2 (Q0 (by intro|⟨0,_⟩=>rfl))))
       Zr Zr U.tri_bot Zr
   exact Zt a (Zt b (Zt c (Zt d (Zt f (QX H F Q2 adjEta).symm))))
 let Tδ:K.Hom3 (p2 F (adjHcomp2 (Zx .zero .zero 1) Q1)) (p2 F (adjHcomp2 (Zx .zero .zero 1) Q2)):=Q9 F (Ix F .zero .zero 1) δ
 let g:M3 F (adjVcomp2 Q1 Qe) (Zx .zero .zero 2):=
   RQ F (Q0 (by intro|⟨0,_⟩=>rfl|⟨1,_⟩=>rfl))
     (Q0 (by intro|⟨0,_⟩=>rfl|⟨1,_⟩=>rfl))
     (I3 F Rl) Tδ
 { w:=g
   tri_bot:=by
     have a:HEq (V3 g (I3 F Q1)) (V3 (V3 (I3 F Rl) Tδ) (I3 F Q1)):=
       Qd rfl rfl rfl (Ze (Q6 F Rl _ (Q0 (by intro|⟨0,_⟩=>rfl|⟨1,_⟩=>rfl))).symm)
         (Ze (Q6 F Rl _ (Q0 (by intro|⟨0,_⟩=>rfl|⟨1,_⟩=>rfl))).symm)
         Zr Zr (Rp F _ _ _ _) Zr
     have b:=ZU H (I3 F Rl) Tδ (I3 F Q1)
     have h:HEq (V3 Tδ (I3 F Q1))
         (I3 F (adjHcomp2 (Zx .zero .zero 1) (adjVcomp2 Q2 adjEta))):=by
       have j:HEq (V3 Tδ (I3 F Q1)) (V3 (H3 (Ix F .zero .zero 1) δ) (H3 (Ix F .zero .zero 1) (I3 F adjEta))):=Qd (ZS F (A:=.zero) (B:=.zero) (C':=.zero) (1:Nat) (0:Nat)) (ZS F (A:=.zero) (B:=.zero) (C':=.zero) (1:Nat) (1:Nat)) (ZS F (A:=.zero) (B:=.zero) (C':=.zero) (1:Nat) (2:Nat)) (ZE F (Qo 1) Q1) (ZE F (Qo 1) Q2) (ZE F (Qo 1) adjEta) (ZE F (Qo 1) adjEta) (R6 F _ _) (QH H F (Qo 1) adjEta);have k:=(ZX H (Ix F .zero .zero 1) (Ix F .zero .zero 1) δ (I3 F adjEta)).symm
       have l:HEq (V3 (Ix F .zero .zero 1) (Ix F .zero .zero 1)) (Ix F .zero .zero 1):=
         Zt (Ze (ZW H _ _)) (QB rfl rfl (Ze (Q6 F (Qo 1) (Qo 1) (Q0 (by intro|⟨0,_⟩=>rfl)))))
       have m:HEq (H3 (V3 (Ix F .zero .zero 1) (Ix F .zero .zero 1)) (V3 δ (I3 F adjEta))) (H3 (Ix F .zero .zero 1) (I3 F (adjVcomp2 Q2 adjEta))):=
         Qw rfl rfl rfl rfl (Ze (Q6 F (Qo 1) (Qo 1) (Q0 (by intro|⟨0,_⟩=>rfl))))
           (Ze (Q6 F (Qo 1) (Qo 1) (Q0 (by intro|⟨0,_⟩=>rfl))))
           (Ze (Q6 F Q1 adjEta (Q0 (fun i=>Fin.elim0 i)))) (Ze (Q6 F Q2 adjEta rfl))
           l hδ_eta
       exact Zt j (Zt k (Zt m (QH H F _ _).symm))
     have c:HEq (V3 (I3 F Rl) (V3 Tδ (I3 F Q1))) (V3 (I3 F Rl) (I3 F (adjHcomp2 (Zx .zero .zero 1) (adjVcomp2 Q2 adjEta)))):=
       Qd rfl rfl rfl Zr Zr (Ze (Q6 F _ Q1 (Q0 (by intro|⟨0,_⟩=>rfl))))
         (Ze (Q6 F _ Q1 (Q0 (by intro|⟨0,_⟩=>rfl))))
         Zr h
     have d:HEq (V3 (I3 F Rl) (I3 F (adjHcomp2 (Zx .zero .zero 1) (adjVcomp2 Q2 adjEta)))) (I3 F Q1):=
       Zt (Ze (ZW H _ _)) (QB rfl rfl (Ze (Q6 F Rl _ (Q0 (by intro|⟨0,_⟩=>rfl)))))
     exact Zt a (Zt b (Zt c d))
   tri_top:=by
     have a:HEq (V3 (I3 F Qe) g) (V3 (I3 F Qe) (V3 (I3 F Rl) Tδ)):=
       Qd rfl rfl rfl Zr Zr (Ze (Q6 F Rl _ (Q0 (by intro|⟨0,_⟩=>rfl|⟨1,_⟩=>rfl))).symm)
         (Ze (Q6 F Rl _ (Q0 (by intro|⟨0,_⟩=>rfl|⟨1,_⟩=>rfl))).symm)
         Zr (Rp F _ _ _ _)
     have b:=(ZU H (I3 F Qe) (I3 F Rl) Tδ).symm
     have n:adjVcomp2 Qe Rl=adjVcomp2 Qe Rk:=Q0 (by intro i;fin_cases i<;>rfl)
     have e:=(Q6 F Qe Rl n).trans (ZF F Qe Rk);have hstep:HEq (V3 (I3 F Qe) (I3 F Rl)) (V3 (I3 F Qe) (I3 F Rk)):=Zt (Ze (ZW H _ _)) (Zt (QB rfl rfl (Ze e)) (Ze (ZW H _ _)).symm);have c:HEq (V3 (V3 (I3 F Qe) (I3 F Rl)) Tδ) (V3 (V3 (I3 F Qe) (I3 F Rk)) Tδ):=Qd rfl rfl rfl (Ze e) (Ze e) Zr Zr hstep Zr;have d:=ZU H (I3 F Qe) (I3 F Rk) Tδ
     have o:HEq (V3 (I3 F Rk) Tδ) (Ix F .zero .zero 2):=by
       have j:HEq (V3 (I3 F Rk) Tδ) (V3 (H3 (Ix F .zero .zero 1) (I3 F Qe)) (H3 (Ix F .zero .zero 1) δ)):=Qd (ZS F (A:=.zero) (B:=.zero) (C':=.zero) (1:Nat) (1:Nat)) (ZS F (A:=.zero) (B:=.zero) (C':=.zero) (1:Nat) (2:Nat)) (ZS F (A:=.zero) (B:=.zero) (C':=.zero) (1:Nat) (1:Nat)) (ZE F (Qo 1) Qe) (ZE F (Qo 1) Qe) (ZE F (Qo 1) Q1) (ZE F (Qo 1) Q2) (QH H F (Qo 1) Qe) (R6 F _ _);have k:=(ZX H (Ix F .zero .zero 1) (Ix F .zero .zero 1) (I3 F Qe) δ).symm
       have l:HEq (V3 (Ix F .zero .zero 1) (Ix F .zero .zero 1)) (Ix F .zero .zero 1):=
         Zt (Ze (ZW H _ _)) (QB rfl rfl (Ze (Q6 F (Qo 1) (Qo 1) (Q0 (by intro|⟨0,_⟩=>rfl)))))
       have m:HEq (H3 (V3 (Ix F .zero .zero 1) (Ix F .zero .zero 1)) (V3 (I3 F Qe) δ)) (H3 (Ix F .zero .zero 1) (Ix F .zero .zero 1)):=
         Qw rfl rfl rfl rfl (Ze (Q6 F (Qo 1) (Qo 1) (Q0 (by intro|⟨0,_⟩=>rfl))))
           (Ze (Q6 F (Qo 1) (Qo 1) (Q0 (by intro|⟨0,_⟩=>rfl))))
           (Ze (Q6 F Qe Q1 (Q0 (by intro|⟨0,_⟩=>rfl))))
           (Ze (Q6 F Qe Q2 (Q0 (by intro|⟨0,_⟩=>rfl))))
           l hδ_mu
       have p:HEq (H3 (Ix F .zero .zero 1) (Ix F .zero .zero 1)) (Ix F .zero .zero 2):=
         Zt (QH H F (Zx .zero .zero 1) (Zx .zero .zero 1)).symm (QB rfl rfl (Ze (Zc (p2 F) (Q0 (by intro|⟨0,_⟩=>rfl|⟨1,_⟩=>rfl)))))
       exact Zt j (Zt k (Zt m p))
     have f:HEq (V3 (I3 F Qe) (V3 (I3 F Rk) Tδ)) (V3 (I3 F Qe) (Ix F .zero .zero 2)):=
       Qd rfl rfl rfl Zr Zr (Ze (Q6 F Rk _ (Q0 (by intro|⟨0,_⟩=>rfl|⟨1,_⟩=>rfl))))
         (Ze (Q6 F Rk _ (Q0 (by intro|⟨0,_⟩=>rfl|⟨1,_⟩=>rfl))))
         Zr o
     have r:HEq (V3 (I3 F Qe) (Ix F .zero .zero 2)) (I3 F Qe):=
       Zt (Ze (ZW H _ _)) (QB rfl rfl (Ze (Q6 F Qe (Qo 2) (Q0 (by intro|⟨0,_⟩=>rfl|⟨1,_⟩=>rfl)))))
     exact Zt a (Zt b (Zt c (Zt d (Zt f r)))) }
lemma UF {K:Z3}(H:Zi K)(F:ZA K)(he:HasFEtaRetractAdjoint F):Nonempty (QN F):=by
 rcases he with ⟨e,he_bot,he_top⟩;let e':M3 F (adjVcomp2 fE eF) (Zx .zero .one 1):=RY (ZF F fE eF).symm (F.map2_id (A:=.zero) (B:=.one) (1:Nat)).symm e;let a:=Zx .one .zero 0
 let b:M3 F (adjVcomp2 Q1 Qe) (Zx .zero .zero 2):=
  RY (Zc (p2 F) (Q0 (by intro|⟨0,_⟩=>rfl|⟨1,_⟩=>rfl)))
   (Zc (p2 F) (Q0 (by intro|⟨0,_⟩=>rfl|⟨1,_⟩=>rfl)))
   (Q9 F (I3 F a) e')
 refine ⟨⟨b,?_,?_⟩⟩
 ·
   have c:HEq (V3 b (I3 F Q1)) (V3 (H3 (I3 F a) e) (H3 (I3 F a) (I3 F fE))):=
    Qd (ZS F (A:=.zero) (B:=.one) (C':=.zero) (0:Nat) (0:Nat)) (ZS F (A:=.zero) (B:=.one) (C':=.zero) (0:Nat) (1:Nat)) (ZS F (A:=.zero) (B:=.one) (C':=.zero) (0:Nat) (1:Nat)) (Zt (Ze (Zc (p2 F) (Q0 (by intro|⟨0,_⟩=>rfl|⟨1,_⟩=>rfl))))
      (Zt (ZE F a (adjVcomp2 fE eF)) (Ze (Zc (H2 (p2 F a)) (ZF F fE eF))))) (Zt (Ze (Zc (p2 F) (Q0 (by intro|⟨0,_⟩=>rfl|⟨1,_⟩=>rfl))))
      (Zt (ZE F a (Qo 1)) (Ze (Zc (H2 (p2 F a)) (F.map2_id (A:=.zero) (B:=.one) (1:Nat)))))) (Zt (Ze (Zc (p2 F) (Q0 (by intro|⟨0,_⟩=>rfl))))
      (ZE F a fE)) (Zt (Ze (Zc (p2 F) (Q0 (by intro|⟨0,_⟩=>rfl))))
      (ZE F a fE)) (Zt (Ro _ _ _) (Zt (R6 F _ _) (Qw rfl rfl rfl rfl Zr Zr (Ze (ZF F fE eF)) (Ze (F.map2_id (A:=.zero) (B:=.one) (1:Nat)))
       Zr (Ro _ _ _)))) (Zt (QB rfl rfl (Ze (Zc (p2 F) (Q0 (by intro|⟨0,_⟩=>rfl)))))
      (QH H F a fE))
   have d:=(ZX H (I3 F a) (I3 F a) e (I3 F fE)).symm
   have f:HEq (V3 (I3 F a) (I3 F a)) (I3 F a):=
    Zt (Ze (ZW H _ _)) (QB rfl rfl (Ze (Q6 F a a (Q0 (by intro|⟨0,_⟩=>rfl)))))
   have g:HEq (H3 (V3 (I3 F a) (I3 F a)) (V3 e (I3 F fE))) (H3 (I3 F a) (I3 F fE)):=
    Qw rfl rfl rfl rfl (Ze (Q6 F a a (Q0 (by intro|⟨0,_⟩=>rfl))))
     (Ze (Q6 F a a (Q0 (by intro|⟨0,_⟩=>rfl))))
     (Ze ((Zc (fun x=>V2 x (p2 F fE)) (ZF F fE eF).symm).trans (Q6 F (adjVcomp2 fE eF) fE (Q0 (by intro|⟨0,_⟩=>rfl)))))
     (Ze (ZQ H (p2 F fE)))
     f he_bot
   have h:HEq (H3 (I3 F a) (I3 F fE)) (I3 F Q1):=
    Zt (QH H F a fE).symm (QB rfl rfl (Ze (Zc (p2 F) (Q0 (by intro|⟨0,_⟩=>rfl)))))
   exact Zt c (Zt d (Zt g h))
 ·
   have c:HEq (V3 (I3 F Qe) b) (V3 (H3 (I3 F a) (I3 F eF)) (H3 (I3 F a) e)):=
    Qd (ZS F (A:=.zero) (B:=.one) (C':=.zero) (0:Nat) (1:Nat)) (ZS F (A:=.zero) (B:=.one) (C':=.zero) (0:Nat) (1:Nat)) (ZS F (A:=.zero) (B:=.one) (C':=.zero) (0:Nat) (0:Nat)) (Zt (Ze (Zc (p2 F) (Q0 (by intro|⟨0,_⟩=>rfl|⟨1,_⟩=>rfl))))
      (ZE F a eF)) (Zt (Ze (Zc (p2 F) (Q0 (by intro|⟨0,_⟩=>rfl|⟨1,_⟩=>rfl))))
      (ZE F a eF)) (Zt (Ze (Zc (p2 F) (Q0 (by intro|⟨0,_⟩=>rfl|⟨1,_⟩=>rfl))))
      (Zt (ZE F a (adjVcomp2 fE eF)) (Ze (Zc (H2 (p2 F a)) (ZF F fE eF))))) (Zt (Ze (Zc (p2 F) (Q0 (by intro|⟨0,_⟩=>rfl|⟨1,_⟩=>rfl))))
      (Zt (ZE F a (Qo 1)) (Ze (Zc (H2 (p2 F a)) (F.map2_id (A:=.zero) (B:=.one) (1:Nat)))))) (Zt (QB rfl rfl (Ze (Zc (p2 F) (Q0 (by intro|⟨0,_⟩=>rfl|⟨1,_⟩=>rfl)))))
      (QH H F a eF)) (Zt (Ro _ _ _) (Zt (R6 F _ _) (Qw rfl rfl rfl rfl Zr Zr (Ze (ZF F fE eF)) (Ze (F.map2_id (A:=.zero) (B:=.one) (1:Nat))) Zr (Ro _ _ _))))
   have d:=(ZX H (I3 F a) (I3 F a) (I3 F eF) e).symm
   have f:HEq (V3 (I3 F a) (I3 F a)) (I3 F a):=
    Zt (Ze (ZW H _ _)) (QB rfl rfl (Ze (Q6 F a a (Q0 (by intro|⟨0,_⟩=>rfl)))))
   have g:HEq (H3 (V3 (I3 F a) (I3 F a)) (V3 (I3 F eF) e)) (H3 (I3 F a) (I3 F eF)):=
    Qw rfl rfl rfl rfl (Ze (Q6 F a a (Q0 (by intro|⟨0,_⟩=>rfl))))
     (Ze (Q6 F a a (Q0 (by intro|⟨0,_⟩=>rfl))))
     (Ze ((Zc (V2 (p2 F eF)) (ZF F fE eF).symm).trans (Q6 F eF (adjVcomp2 fE eF) (Q0 (by intro|⟨0,_⟩=>rfl|⟨1,_⟩=>rfl)))))
     (Ze (ZY H (p2 F eF)))
     f he_top
   have h:HEq (H3 (I3 F a) (I3 F eF)) (I3 F Qe):=
    Zt (QH H F a eF).symm (QB rfl rfl (Ze (Zc (p2 F) (Q0 (by intro|⟨0,_⟩=>rfl|⟨1,_⟩=>rfl)))))
   exact Zt c (Zt d (Zt g h))
lemma UG {K:Z3}(H:Zi K)(F:ZA K)(hh:HasGEpsCoretractAdjoint F):Nonempty (Ta F):=by
 rcases hh with ⟨h,hh_top,hh_bot⟩;let h':M3 F (Zx .one .zero 1) (adjVcomp2 eG gE):=RY (F.map2_id (A:=.one) (B:=.zero) (1:Nat)).symm (ZF F eG gE).symm h;let a:=Zx .zero .one 0
 let b:M3 F (Zx .zero .zero 2) (adjVcomp2 Q2 Qe):=
  RY (Zc (p2 F) (Q0 (by intro|⟨0,_⟩=>rfl|⟨1,_⟩=>rfl)))
   (Zc (p2 F) (Q0 (by intro|⟨0,_⟩=>rfl|⟨1,_⟩=>rfl)))
   (Q9 F h' (I3 F a))
 refine ⟨⟨b,?_,?_⟩⟩
 ·
   have c:HEq (V3 (I3 F Qe) b) (V3 (H3 (I3 F gE) (I3 F a)) (H3 h (I3 F a))):=
    Qd (ZS F (A:=.zero) (B:=.one) (C':=.zero) (1:Nat) (0:Nat)) (ZS F (A:=.zero) (B:=.one) (C':=.zero) (1:Nat) (0:Nat)) (ZS F (A:=.zero) (B:=.one) (C':=.zero) (0:Nat) (0:Nat)) (Zt (Ze (Zc (p2 F) (Q0 (by intro|⟨0,_⟩=>rfl|⟨1,_⟩=>rfl))))
      (ZE F gE a)) (Zt (Ze (Zc (p2 F) (Q0 (by intro|⟨0,_⟩=>rfl|⟨1,_⟩=>rfl))))
      (ZE F gE a)) (Zt (Ze (Zc (p2 F) (Q0 (by intro|⟨0,_⟩=>rfl|⟨1,_⟩=>rfl))))
      (Zt (ZE F (Qo 1) a) (Ze (Zc (fun x=>H2 x (p2 F a)) (F.map2_id (A:=.one) (B:=.zero) (1:Nat)))))) (Zt (Ze (Zc (p2 F) (Q0 (by intro|⟨0,_⟩=>rfl|⟨1,_⟩=>rfl))))
      (Zt (ZE F (adjVcomp2 eG gE) a) (Ze (Zc (fun x=>H2 x (p2 F a)) (ZF F eG gE))))) (Zt (QB rfl rfl (Ze (Zc (p2 F) (Q0 (by intro|⟨0,_⟩=>rfl|⟨1,_⟩=>rfl)))))
      (QH H F gE a)) (Zt (Ro _ _ _) (Zt (R6 F _ _) (Qw rfl rfl rfl rfl (Ze (F.map2_id (A:=.one) (B:=.zero) (1:Nat))) (Ze (ZF F eG gE)) Zr Zr (Ro _ _ _) Zr)))
   have d:=(ZX H (I3 F gE) h (I3 F a) (I3 F a)).symm
   have e:HEq (V3 (I3 F a) (I3 F a)) (I3 F a):=
    Zt (Ze (ZW H _ _)) (QB rfl rfl (Ze (Q6 F a a (Q0 (by intro|⟨0,_⟩=>rfl)))))
   have f:HEq (H3 (V3 (I3 F gE) h) (V3 (I3 F a) (I3 F a))) (H3 (I3 F gE) (I3 F a)):=
    Qw rfl rfl rfl rfl (Ze (ZY H (p2 F gE))) (Ze ((Zc (V2 (p2 F gE)) (ZF F eG gE).symm).trans (Q6 F gE (adjVcomp2 eG gE) (Q0 (by intro|⟨0,_⟩=>rfl|⟨1,_⟩=>rfl)))))
     (Ze (Q6 F a a (Q0 (by intro|⟨0,_⟩=>rfl))))
     (Ze (Q6 F a a (Q0 (by intro|⟨0,_⟩=>rfl))))
     hh_top e
   have g:HEq (H3 (I3 F gE) (I3 F a)) (I3 F Qe):=
    Zt (QH H F gE a).symm (QB rfl rfl (Ze (Zc (p2 F) (Q0 (by intro|⟨0,_⟩=>rfl|⟨1,_⟩=>rfl)))))
   exact Zt c (Zt d (Zt f g))
 ·
   have c:HEq (V3 b (I3 F Q2)) (V3 (H3 h (I3 F a)) (H3 (I3 F eG) (I3 F a))):=
    Qd (ZS F (A:=.zero) (B:=.one) (C':=.zero) (0:Nat) (0:Nat)) (ZS F (A:=.zero) (B:=.one) (C':=.zero) (1:Nat) (0:Nat)) (ZS F (A:=.zero) (B:=.one) (C':=.zero) (1:Nat) (0:Nat)) (Zt (Ze (Zc (p2 F) (Q0 (by intro|⟨0,_⟩=>rfl|⟨1,_⟩=>rfl))))
      (Zt (ZE F (Qo 1) a) (Ze (Zc (fun x=>H2 x (p2 F a)) (F.map2_id (A:=.one) (B:=.zero) (1:Nat)))))) (Zt (Ze (Zc (p2 F) (Q0 (by intro|⟨0,_⟩=>rfl|⟨1,_⟩=>rfl))))
      (Zt (ZE F (adjVcomp2 eG gE) a) (Ze (Zc (fun x=>H2 x (p2 F a)) (ZF F eG gE))))) (Zt (Ze (Zc (p2 F) (Q0 (by intro|⟨0,_⟩=>rfl))))
      (ZE F eG a)) (Zt (Ze (Zc (p2 F) (Q0 (by intro|⟨0,_⟩=>rfl))))
      (ZE F eG a)) (Zt (Ro _ _ _) (Zt (R6 F _ _) (Qw rfl rfl rfl rfl (Ze (F.map2_id (A:=.one) (B:=.zero) (1:Nat))) (Ze (ZF F eG gE))
       Zr Zr (Ro _ _ _) Zr))) (Zt (QB rfl rfl (Ze (Zc (p2 F) (Q0 (by intro|⟨0,_⟩=>rfl)))))
      (QH H F eG a))
   have d:=(ZX H h (I3 F eG) (I3 F a) (I3 F a)).symm
   have e:HEq (V3 (I3 F a) (I3 F a)) (I3 F a):=
    Zt (Ze (ZW H _ _)) (QB rfl rfl (Ze (Q6 F a a (Q0 (by intro|⟨0,_⟩=>rfl)))))
   have f:HEq (H3 (V3 h (I3 F eG)) (V3 (I3 F a) (I3 F a))) (H3 (I3 F eG) (I3 F a)):=
    Qw rfl rfl rfl rfl (Ze (ZQ H (p2 F eG))) (Ze ((Zc (fun x=>V2 x (p2 F eG)) (ZF F eG gE).symm).trans (Q6 F (adjVcomp2 eG gE) eG (Q0 (by intro|⟨0,_⟩=>rfl)))))
     (Ze (Q6 F a a (Q0 (by intro|⟨0,_⟩=>rfl))))
     (Ze (Q6 F a a (Q0 (by intro|⟨0,_⟩=>rfl))))
     hh_bot e
   have g:HEq (H3 (I3 F eG) (I3 F a)) (I3 F Q2):=
    Zt (QH H F eG a).symm (QB rfl rfl (Ze (Zc (p2 F) (Q0 (by intro|⟨0,_⟩=>rfl)))))
   exact Zt c (Zt d (Zt f g))
def Qq {x y:Zo}{m₁ m₂ n₁ n₂:Nat}(hm:m₁=m₂)(hn:n₁=n₂)(α:Zh x y m₁ n₁):Zh x y m₂ n₂:=by cases hm;cases hn;exact α
lemma Qb {K:Z3}(F:ZA K){x y:Zo}{m₁ m₂ n₁ n₂:Nat}(hm:m₁=m₂)(hn:n₁=n₂)(α:Zh x y m₁ n₁):HEq (p2 F (Qq hm hn α)) (p2 F α):=by cases hm;cases hn;exact Zr
lemma Qi {x y:Zo}{m₁ m₂ n₁ n₂:Nat}(hm:m₁=m₂)(hn:n₁=n₂)(α:Zh x y m₁ n₁)(i:Fin (ordSize x y m₂))(j:Fin (ordSize x y m₁))(a:i.1=j.1):((Qq hm hn α).1 i).1=(α.1 j).1:=by cases hm;cases hn;exact Zc (fun u=>(α.1 u).1) (Fx a)
structure QW {x y:Zo} {m n:Nat} (α:Zh x y m n) (p:Nat):Prop where
 hp_lt:p<ordSize x y m
 hp_bot:y=.one→0<p
 hp_top:x=.one→p+1<ordSize x y m
 hp_val:(α.1 ⟨p,hp_lt⟩).1+1<ordSize x y n
 hp_mono:∀ j:Fin (ordSize x y m),p<j.1→(α.1 ⟨p,hp_lt⟩).1+1≤(α.1 j).1
def Q5 {x y:Zo}{m n:Nat}(α:Zh x y m n)(p:Nat)(h:QW α p):Zh x y m n where
 toFun:=fun i=>
  if i.1=p then ⟨(α.1 ⟨p,h.hp_lt⟩).1+1,h.hp_val⟩
  else α.1 i
 mono:=fun i j hij=>by
  by_cases hi:i.1=p<;>by_cases hj:j.1=p
  · rw[ZJ hi,ZJ hj]
  · rw[ZJ hi,ZI hj];exact h.hp_mono j (by omega)
  · rw[ZI hi,ZJ hj]
    have h1:=α.mono i ⟨p,h.hp_lt⟩ (by dsimp only;omega)
    dsimp only;omega
  · rw[ZI hi,ZI hj];exact α.mono i j hij
 presBot:=fun hy=>by
  have h0:¬ (0=p):=(by have:=h.hp_bot hy;omega)
  rw[ZI h0];exact α.presBot hy
 presTop:=fun hx=>by
  have a:¬ (ordSize x y m-1=p):=(by have:=h.hp_top hx;omega)
  rw[ZI a];exact α.presTop hx
def QR (y:Zo)(p:Nat):Nat:=
 match y with|.zero=>p|.one=>p-1
def QP (x y:Zo)(m p:Nat):Nat:=
 match x with|.zero=>ordSize x y m-1-p|.one=>ordSize x y m-2-p
lemma RC (y:Zo)(p:Nat)(a:y=.one→0<p):ordSize .zero y (QR y p)=p:=by
 cases y with
|zero=>rfl
|one=>dsimp only[ordSize,QR];have:=a rfl;omega
lemma Qy (x y:Zo)(m p:Nat)(a:p<ordSize x y m)(b:y=.one→0<p)(c:x=.one→p+1<ordSize x y m):adjComp1 x .zero y (QR y p) (adjComp1 x .zero .zero 1 (QP x y m p))=m:=by cases x<;>cases y<;>dsimp only[adjComp1,ordSize,QR,QP] at a b c ⊢;{omega};{have:=b rfl;omega};{have:=c rfl;omega};{have:=b rfl;have:=c rfl;omega}
lemma Qv (x y:Zo)(m p:Nat)(a:p<ordSize x y m)(b:y=.one→0<p)(c:x=.one→p+1<ordSize x y m):adjComp1 x .zero y (QR y p) (adjComp1 x .zero .zero 2 (QP x y m p))=m+1:=by cases x<;>cases y<;>dsimp only[adjComp1,ordSize,QR,QP] at a b c ⊢;{omega};{have:=b rfl;omega};{have:=c rfl;omega};{have:=b rfl;have:=c rfl;omega}
def Rg {x y:Zo}{m n:Nat}(α:Zh x y m n)(p:Nat)(h:QW α p):Zh x y (m+1) n where
 toFun:=fun j=>
   if hj1:j.1<p then α.1 ⟨j.1,by have:=h.hp_lt;omega⟩
   else if hj2:j.1=p then α.1 ⟨p,h.hp_lt⟩
   else if hj3:j.1=p+1 then ⟨(α.1 ⟨p,h.hp_lt⟩).1+1,h.hp_val⟩
   else α.1 ⟨j.1-1,by
     have hj:=j.2;cases x<;>cases y<;>dsimp only[ordSize] at hj ⊢<;>omega⟩
 mono:=fun i j hij=>by
   have hsm:ordSize x y (m+1)=ordSize x y m+1:=(by cases x<;>cases y<;>rfl)
   by_cases a:i.1<p<;>by_cases hj1:j.1<p
   · rw[ZH a,ZH hj1];exact α.mono _ _ hij
   · rw[ZH a,ZG hj1]
     by_cases hj2:j.1=p
     · rw[dp hj2];exact α.mono _ _ (by dsimp only;omega)
     · rw[ZG hj2]
       by_cases hj3:j.1=p+1;{rw[dp hj3];have:=α.mono ⟨i.1,by have:=h.hp_lt;omega⟩ ⟨p,h.hp_lt⟩ (by dsimp only;omega);dsimp only;omega};{rw[dn hj3];exact α.mono _ _ (by dsimp only;omega)}
   · omega
   · rw[ZG a,ZG hj1]
     by_cases b:i.1=p<;>by_cases hj2:j.1=p
     · rw[ZH b,ZH hj2]
     · rw[ZH b,ZG hj2]
       by_cases hj3:j.1=p+1;{rw[dp hj3];dsimp only;omega};{rw[dn hj3];exact α.mono _ _ (by dsimp only;omega)}
     · omega
     · rw[ZG b,ZG hj2]
       by_cases c:i.1=p+1<;>by_cases hj3:j.1=p+1;{rw[ZH c,ZH hj3]};{rw[dp c,dn hj3];exact h.hp_mono _ (by dsimp only;omega)};{omega};{rw[dn c,dn hj3];exact α.mono _ _ (by dsimp only;omega)}
 presBot:=fun hy=>by
   have d:0<p:=h.hp_bot hy;rw[ZH d];exact α.presBot hy
 presTop:=fun hx=>by
   have hsm:ordSize x y (m+1)=ordSize x y m+1:=(by cases x<;>cases y<;>rfl)
   have e:=h.hp_top hx;have f:¬ (ordSize x y (m+1)-1<p):=(by omega)
   have g:¬ (ordSize x y (m+1)-1=p):=(by omega)
   have k:¬ (ordSize x y (m+1)-1=p+1):=(by omega)
   rw[ZG f,ZG g,ZG k]
   have l:(⟨ordSize x y (m+1)-1-1,by omega⟩:Fin (ordSize x y m)) =
       ⟨ordSize x y m-1,by omega⟩:=Fx (by dsimp only;omega)
   rw[l];exact α.presTop hx
def QA {x y:Zo}(m p:Nat)(a:p<ordSize x y m)(b:y=.one→0<p)(c:x=.one→p+1<ordSize x y m)(f:Zh .zero .zero 1 2):Zh x y m (m+1):=Qq (Qy x y m p a b c) (Qv x y m p a b c) (adjHcomp2 (Zx .zero y (QR y p)) (adjHcomp2 f (Zx x .zero (QP x y m p))))
lemma Rc {x y:Zo}(m p:Nat)(a:p<ordSize x y m)(b:y=.one→0<p)(c:x=.one→p+1<ordSize x y m)(f:Zh .zero .zero 1 2)(i:Fin (ordSize x y m)):((QA m p a b c f).1 i).1=if i.1<p then i.1 else if i.1=p then p+(f.toFun ⟨0,by dsimp[ordSize];omega⟩).1 else i.1+1:=by
 let L:=QR y p;let R:=QP x y m p;have d:=Qy x y m p a b c;have e:ordSize .zero y L=p:=RC y p b
 have g:=Qi d (Qv x y m p a b c) (adjHcomp2 (Zx .zero y L) (adjHcomp2 f (Zx x .zero R)))
  i ⟨i.1,by rw[d];exact i.2⟩ rfl
 rw[QA,g];dsimp only[adjHcomp2,Qo,adjLData,Zx];by_cases h:i.1<p
 · have h':i.1<ordSize .zero y L:=by rw[e];exact h
   rw[ZH h',ZJ h]
 · have h':¬ (i.1<ordSize .zero y L):=by rw[e];exact h
   rw[dn h',ig h];dsimp only;by_cases j:i.1=p
   · have k:i.1-ordSize .zero y L<ordSize .zero .zero 1:=by rw[e];dsimp only[ordSize];omega
     rw[ZH k,ZJ j]
     have l:(⟨i.1-ordSize .zero y L,k⟩:Fin (ordSize .zero .zero 1)) =
       ⟨0,by dsimp only[ordSize];omega⟩:=Fx (by dsimp only;omega)
     have n:(f.1 ⟨i.1-ordSize .zero y L,k⟩).1=(f.toFun ⟨0,by dsimp only[ordSize];omega⟩).1:=Zc (fun u=>(f.toFun u).1) l
     dsimp only at n ⊢;rw[n,e]
   · have k:¬ (i.1-ordSize .zero y L<ordSize .zero .zero 1):=by rw[e];dsimp only[ordSize];omega
     rw[ZG k,ZI j];have o:ordSize .zero .zero 1=1:=rfl;have q:ordSize .zero .zero 2=2:=rfl;dsimp only;rw[e,o,q];omega
lemma Rn {x y:Zo}{m n:Nat}(α:Zh x y m n)(p:Nat)(h:QW α p):adjVcomp2 (Rg α p h) (QA m p h.hp_lt h.hp_bot h.hp_top Q1)=α:=by
 apply Q0;intro i;dsimp only[adjVcomp2];have a:=Rc m p h.hp_lt h.hp_bot h.hp_top Q1 i;have b:(Q1.toFun ⟨0,by dsimp[ordSize];omega⟩).1=0:=rfl
 rw[b] at a;dsimp only[Rg];by_cases c:i.1<p;{rw[ZJ c] at a;have d:((QA m p h.hp_lt h.hp_bot h.hp_top Q1).1 i).1<p:=(by omega);rw[ZH d];exact Zc (fun u=>(α.toFun u).1) (Fx (by dsimp only;omega))};{rw[ZI c] at a;by_cases e:i.1=p;{rw[ZJ e] at a;have f:¬ (((QA m p h.hp_lt h.hp_bot h.hp_top Q1).1 i).1<p):=(by omega);have g:((QA m p h.hp_lt h.hp_bot h.hp_top Q1).1 i).1=p:=(by omega);rw[ZG f,ZH g];exact Zc (fun u=>(α.toFun u).1) (Fx (by dsimp only;omega))};{rw[ZI e] at a;have f:¬ (((QA m p h.hp_lt h.hp_bot h.hp_top Q1).1 i).1<p):=(by omega);have g:¬ (((QA m p h.hp_lt h.hp_bot h.hp_top Q1).1 i).1=p):=(by omega);have j:¬ (((QA m p h.hp_lt h.hp_bot h.hp_top Q1).1 i).1=p+1):=(by omega);rw[ZG f,ZG g,ZG j];exact Zc (fun u=>(α.toFun u).1) (Fx (by dsimp only;omega))}}
lemma Rt {x y:Zo}{m n:Nat}(α:Zh x y m n)(p:Nat)(h:QW α p):adjVcomp2 (Rg α p h) (QA m p h.hp_lt h.hp_bot h.hp_top Q2)=Q5 α p h:=by
 apply Q0;intro i;dsimp only[adjVcomp2,Q5];have a:=Rc m p h.hp_lt h.hp_bot h.hp_top Q2 i;have b:(Q2.toFun ⟨0,by dsimp[ordSize];omega⟩).1=1:=rfl
 rw[b] at a;dsimp only[Rg];by_cases c:i.1<p;{rw[ZJ c] at a;have d:((QA m p h.hp_lt h.hp_bot h.hp_top Q2).1 i).1<p:=(by omega);rw[ZH d,ZI (by omega)];exact Zc (fun u=>(α.toFun u).1) (Fx (by dsimp only;omega))};{rw[ZI c] at a;by_cases e:i.1=p;{rw[ZJ e] at a;have f:¬ (((QA m p h.hp_lt h.hp_bot h.hp_top Q2).1 i).1<p):=(by omega);have g:¬ (((QA m p h.hp_lt h.hp_bot h.hp_top Q2).1 i).1=p):=(by omega);have j:((QA m p h.hp_lt h.hp_bot h.hp_top Q2).1 i).1=p+1:=(by omega);rw[ZG f,ZG g,ZH j,ZJ e]};{rw[ZI e] at a;have f:¬ (((QA m p h.hp_lt h.hp_bot h.hp_top Q2).1 i).1<p):=(by omega);have g:¬ (((QA m p h.hp_lt h.hp_bot h.hp_top Q2).1 i).1=p):=(by omega);have j:¬ (((QA m p h.hp_lt h.hp_bot h.hp_top Q2).1 i).1=p+1):=(by omega);rw[ZG f,ZG g,ZG j,ZI e];exact Zc (fun u=>(α.toFun u).1) (Fx (by dsimp only;omega))}}
def Sk:(k:Nat)→(Fin k→Nat)→(Fin k→Nat)→Nat
|0,_,_=>0
|k+1,f,g=>Sk k (fun i=>f ⟨i.1,by omega⟩) (fun i=>g ⟨i.1,by omega⟩) +
   (g ⟨k,by omega⟩-f ⟨k,by omega⟩)
def QM {x y:Zo}{m n:Nat}(α β:Zh x y m n):Nat:=Sk (ordSize x y m) (fun i=>(α.1 i).1) (fun i=>(β.1 i).1)
lemma Rw {k:Nat}{f g:Fin k→Nat}(a:∀ i,f i≤g i):Sk k f g=0↔∀ i,f i=g i:=by
 induction k with
|zero=>exact ⟨fun _ i=>Fin.elim0 i,fun _=>rfl⟩
|succ k ih=>
  dsimp only[Sk];constructor;{intro h i;have b:Sk k (fun j=>f ⟨j.1,by omega⟩) (fun j=>g ⟨j.1,by omega⟩)=0:=(by omega);have c:g ⟨k,by omega⟩-f ⟨k,by omega⟩=0:=(by omega);by_cases d:i.1<k;{exact(ih (fun j=>a ⟨j.1,by omega⟩)).mp b ⟨i.1,d⟩};{have e:i=⟨k,by omega⟩:=Fx (by dsimp only;omega);rw[e];have:=a ⟨k,by omega⟩;omega}};{intro h;have b:=(ih (fun j=>a ⟨j.1,by omega⟩)).mpr (fun j=>h ⟨j.1,by omega⟩);have c:=h ⟨k,by omega⟩;omega}
lemma SD {k:Nat}{f g:Fin k→Nat}(p:Nat)(hp:p<k)(a:∀ i,f i≤g i)(b:f ⟨p,hp⟩<g ⟨p,hp⟩):Sk k (fun i=>if i.1=p then f ⟨p,hp⟩+1 else f i) g+1=Sk k f g:=by
 induction k with
|zero=>omega
|succ k ih=>
  dsimp only[Sk];by_cases c:p=k
  · subst c
    have d:Sk p (fun j:Fin p=>if j.1=p then f ⟨p,hp⟩+1 else f ⟨j.1,by omega⟩) (fun j=>g ⟨j.1,by omega⟩) =
      Sk p (fun j=>f ⟨j.1,by omega⟩) (fun j=>g ⟨j.1,by omega⟩):=by
     congr 1;funext j;exact ZI (by omega)
    rw[d,ZJ rfl];omega
  · have c':p<k:=by omega
    rw[ZI (by omega)];have e:=ih c' (fun j=>a ⟨j.1,by omega⟩) b;have h:f ⟨p,by omega⟩=f ⟨p,hp⟩:=rfl;dsimp only at e ⊢;rw[h] at e;omega
def RI:(k:Nat)→(Fin k→Nat)→(Fin k→Nat)→Nat
|0,_,_=>0
|k+1,f,g=>
  if f ⟨k,by omega⟩<g ⟨k,by omega⟩ then k
  else RI k (fun i=>f ⟨i.1,by omega⟩) (fun i=>g ⟨i.1,by omega⟩)
lemma Td {k:Nat}{f g:Fin k→Nat}(a:∀ i,f i≤g i)(b:0<Sk k f g):let p:=RI k f g
  ∃ (hp:p<k),f ⟨p,hp⟩<g ⟨p,hp⟩∧∀ j:Fin k,p<j.1→f j=g j:=by
 induction k with
|zero=>dsimp only[Sk] at b;omega
|succ k ih=>
  dsimp only[RI];by_cases c:f ⟨k,by omega⟩<g ⟨k,by omega⟩;{rw[ZJ c];exact ⟨by omega,c,fun j hj=>by omega⟩};{rw[ZI c];have b':0<Sk k (fun i=>f ⟨i.1,by omega⟩) (fun i=>g ⟨i.1,by omega⟩):=(by dsimp only[Sk] at b;have:=a ⟨k,by omega⟩;omega);rcases ih (fun i=>a ⟨i.1,by omega⟩) b' with ⟨hp,hflt,hmax⟩;refine ⟨by omega,hflt,fun j hj=>?_⟩;by_cases d:j.1<k;{exact hmax ⟨j.1,d⟩ hj};{have e:j=⟨k,by omega⟩:=Fx (by dsimp only;omega);rw[e];have:=a ⟨k,by omega⟩;omega}}
lemma QU {x y:Zo} {m n:Nat} {α β:Zh x y m n} (θ:ZC (A:=x) (B:=y) α β) (hpos:0<QM α β) :
  ∃ (hc:QW α (RI (ordSize x y m) (fun i=>(α.1 i).1) (fun i=>(β.1 i).1))),(∀ i:Fin (ordSize x y m),((Q5 α (RI (ordSize x y m) (fun i=>(α.1 i).1) (fun i=>(β.1 i).1)) hc).1 i).1≤(β.1 i).1) ∧
   QM (Q5 α (RI (ordSize x y m) (fun i=>(α.1 i).1) (fun i=>(β.1 i).1)) hc) β+1 =
    QM α β:=by
 rcases Td θ.down hpos with ⟨hp,hlt,hmax⟩;generalize hp_def:RI (ordSize x y m) (fun i=>(α.1 i).1) (fun i=>(β.1 i).1)=p at hp hlt hmax ⊢;have a:y=.one→0<p:=(by intro hy;have b:=α.presBot hy;have c:=β.presBot hy;by_cases d:p=0;{have e:(⟨p,hp⟩:Fin (ordSize x y m))=⟨0,by omega⟩:=Fx d;rw[e] at hlt;omega};{omega});have f:x=.one→p+1<ordSize x y m:=(by intro hx;have b:=α.presTop hx;have c:=β.presTop hx;by_cases g:p=ordSize x y m-1;{have e:(⟨p,hp⟩:Fin (ordSize x y m))=⟨ordSize x y m-1,by omega⟩:=Fx g;rw[e] at hlt;omega};{omega});have h:(α.1 ⟨p,hp⟩).1+1<ordSize x y n:=(by have:=(β.1 ⟨p,hp⟩).2;omega)
 have k:∀ j:Fin (ordSize x y m),p<j.1→(α.1 ⟨p,hp⟩).1+1≤(α.1 j).1:=by
  intro j hj;have l:=hmax j hj;have o:=β.mono ⟨p,hp⟩ j (by dsimp only;omega)
  omega
 let hc:QW α p:=⟨hp,a,f,h,k⟩;refine ⟨hc,?_,?_⟩
 · intro i;dsimp only[Q5];by_cases q:i.1=p;{rw[ip q];have e:i=⟨p,hp⟩:=Fx q;rw[e];dsimp only;omega};{rw[ZI q];exact θ.down i}
 · have hstep:=SD p hp θ.down hlt
   have l:(fun i:Fin (ordSize x y m)=>((Q5 α p hc).1 i).1) =
     (fun i:Fin (ordSize x y m)=>if i.1=p then (α.1 ⟨p,hp⟩).1+1 else (α.1 i).1):=by
    funext i;dsimp only[Q5];split<;>rfl
   dsimp only[QM];rw[l];exact hstep
def Rr {K:Z3}(F:ZA K)(W:QN F){x y:Zo}{m n:Nat}(α:Zh x y m n)(p:Nat)(h:QW α p):M3 F α (Q5 α p h):=
 let L:=QR y p
 let R:=QP x y m p
 let raw3:=Q9 F (Ix F .zero y L) (Q9 F (Qm F W) (Ix F x .zero R))
 let whisk3:K.Hom3 (p2 F (QA m p h.hp_lt h.hp_bot h.hp_top Q1)) (p2 F (QA m p h.hp_lt h.hp_bot h.hp_top Q2)):=Ss (Zc (Zy F x y) (Qy x y m p h.hp_lt h.hp_bot h.hp_top)) (Zc (Zy F x y) (Qv x y m p h.hp_lt h.hp_bot h.hp_top)) (Qb F (Qy x y m p h.hp_lt h.hp_bot h.hp_top) (Qv x y m p h.hp_lt h.hp_bot h.hp_top) _).symm (Qb F (Qy x y m p h.hp_lt h.hp_bot h.hp_top) (Qv x y m p h.hp_lt h.hp_bot h.hp_top) _).symm
   raw3
 RQ F (Rn α p h) (Rt α p h) (I3 F (Rg α p h)) whisk3
def S2 {K:Z3}(F:ZA K)(W:QN F):(d:Nat)→{x y:Zo}→{m n:Nat}→{α β:Zh x y m n}→ZC (A:=x) (B:=y) α β→QM α β=d→M3 F α β
|0,_,_,_,_,α,β,θ,hd=>
  have hαβ:α=β:=Q0 ((Rw θ.down).mp hd)
  RY rfl (Zc (p2 F) hαβ) (I3 F α)
|d+1,x,y,m,n,α,β,θ,hd=>
  have hpos:0<QM α β:=(by omega)
  let p:=RI (ordSize x y m) (fun i=>(α.1 i).1) (fun i=>(β.1 i).1)
  have a:QW α p:=(QU θ hpos).elim (fun a _=>a)
  have b:∀ i,((Q5 α p a).1 i).1≤(β.1 i).1:=(QU θ hpos).elim (fun _ h=>h.1)
  have c:QM (Q5 α p a) β=d:=(by have h:QM (Q5 α p a) β+1=QM α β:=(QU θ hpos).elim (fun _ h=>h.2);omega)
  K.mcomp3 (S2 F W d ⟨b⟩ c) (Rr F W α p a)
def Qh {K:Z3} (F:ZA K) (W:QN F) {x y:Zo} {m n:Nat} {α β:Zh x y m n} (θ:ZC (A:=x) (B:=y) α β):M3 F α β:=S2 F W (QM α β) θ rfl
lemma RD {K:Z3} (F:ZA K) (W:QN F) {d₁ d₂:Nat} {x y:Zo} {m n:Nat} {α β:Zh x y m n} (θ:ZC (A:=x) (B:=y) α β) (h₁:QM α β=d₁) (h₂:QM α β=d₂) :
  S2 F W d₁ θ h₁=S2 F W d₂ θ h₂:=by
 have a:d₁=d₂:=h₁.symm.trans h₂;subst a;rfl
lemma Uz {x y:Zo}{m n:Nat}(α:Zh x y m n):QM α α=0:=(Rw (fun _=>nr _)).mpr (fun _=>rfl)
lemma Rm {K:Z3}(F:ZA K)(W:QN F){x y:Zo}{m n:Nat}(α:Zh x y m n):Qh F W (a3 (A:=x) (B:=y) α)=I3 F α:=by unfold Qh;rw[RD F W _ rfl (Uz α)];rfl
lemma RR {K:Z3}(H:Zi K)(F:ZA K){x y z:Zo}{m₁ m₂ n₁ n₂:Nat}(α:Zh y z m₁ m₂)(β:Zh x y n₁ n₂):HEq (I3 F (adjHcomp2 α β)) (K.hcomp3 (I3 F α) (I3 F β)):=by rw[Z7 H];exact QB (ZS F m₁ n₁) (ZS F m₂ n₂) (ZE F α β)
lemma SI (x y:Zo)(m p q:Nat)(a:p<q)(hq:q<ordSize x y m)(b:y=.one→0<p)(c:x=.one→q+1<ordSize x y m):adjComp1 x .zero y (QR y p) (adjComp1 x .zero .zero 1 (adjComp1 x .zero .zero (q-p-1) (adjComp1 x .zero .zero 1 (QP x y m q))))=m:=by cases x<;>cases y<;>dsimp only[adjComp1,ordSize,QR,QP] at hq b c ⊢;{omega};{have:=b rfl;omega};{have:=c rfl;omega};{have:=b rfl;have:=c rfl;omega}
lemma Rv (x y:Zo)(m p q:Nat)(a:p<q)(hq:q<ordSize x y m)(b:y=.one→0<p)(c:x=.one→q+1<ordSize x y m):adjComp1 x .zero y (QR y p) (adjComp1 x .zero .zero 2 (adjComp1 x .zero .zero (q-p-1) (adjComp1 x .zero .zero 2 (QP x y m q))))=m+2:=by cases x<;>cases y<;>dsimp only[adjComp1,ordSize,QR,QP] at hq b c ⊢;{omega};{have:=b rfl;omega};{have:=c rfl;omega};{have:=b rfl;have:=c rfl;omega}
def RW {x y:Zo}{m n:Nat}(α:Zh x y m n)(p q:Nat)(a:p<q)(b:QW α p)(c:QW α q)(j:Fin (ordSize x y (m+2))):Fin (ordSize x y n):=
 if h1:j.1<p then α.1 ⟨j.1,by have:=b.hp_lt;omega⟩
 else if h2:j.1=p then α.1 ⟨p,b.hp_lt⟩
 else if h3:j.1=p+1 then ⟨(α.1 ⟨p,b.hp_lt⟩).1+1,b.hp_val⟩
 else if h4:j.1≤q then α.1 ⟨j.1-1,by have:=c.hp_lt;omega⟩
 else if h5:j.1=q+1 then α.1 ⟨q,c.hp_lt⟩
 else if h6:j.1=q+2 then ⟨(α.1 ⟨q,c.hp_lt⟩).1+1,c.hp_val⟩
 else α.1 ⟨j.1-2,by
   have hj:=j.2;cases x<;>cases y<;>dsimp only[ordSize] at hj ⊢<;>omega⟩
lemma U8 {x y:Zo}{m n:Nat}(α:Zh x y m n)(p q:Nat)(a:p<q)(b:QW α p)(c:QW α q)(k:Nat)(hk:k+1<ordSize x y (m+2)):(RW α p q a b c ⟨k,by omega⟩).1≤(RW α p q a b c ⟨k+1,hk⟩).1:=by
 have d:ordSize x y (m+2)=ordSize x y m+2:=(by cases x<;>cases y<;>rfl);have e:(α.1 ⟨p,b.hp_lt⟩).1+1≤(α.1 ⟨q,c.hp_lt⟩).1:=b.hp_mono ⟨q,c.hp_lt⟩ a
 dsimp only[RW];by_cases f:k<p
 · rw[ZH f];by_cases f':k+1<p;{rw[dp f'];exact α.mono _ _ (by dsimp only;omega)};{rw[dn f',dp (by omega)];exact α.mono _ _ (by dsimp only;omega)}
 · rw[ZG f]
   by_cases g:k=p
   · rw[ZH g,ZG (by omega),ZG (by omega),ZH (by omega)];dsimp only;omega
   · rw[ZG g]
     by_cases h:k=p+1
     · rw[ZH h,ZG (by omega),ZG (by omega),ZG (by omega)];by_cases i':k+1≤q;{rw[dp i'];exact b.hp_mono _ (by dsimp only;omega)};{rw[ZG i',ZH (by omega)];exact e}
     · rw[ZG h]
       by_cases i:k≤q
       · rw[ZH i,ZG (by omega),ZG (by omega),ZG (by omega)];by_cases i':k+1≤q;{rw[dp i'];exact α.mono _ _ (by dsimp only;omega)};{rw[dn i',dp (by omega)];exact α.mono _ _ (by dsimp only;omega)}
       · rw[ZG i]
         by_cases j:k=q+1
         · rw[ZH j,ZG (by omega),ZG (by omega),ZG (by omega),
             ZG (by omega),ZG (by omega),ZH (by omega)]
           dsimp only;omega
         · rw[ZG j]
           by_cases l:k=q+2
           · rw[ZH l,ZG (by omega),ZG (by omega),ZG (by omega),
               ZG (by omega),ZG (by omega),ZG (by omega)]
             exact c.hp_mono _ (by dsimp only;omega)
           · rw[ZG l,ZG (by omega),ZG (by omega),ZG (by omega),
               ZG (by omega),ZG (by omega),ZG (by omega)]
             exact α.mono _ _ (by dsimp only;omega)
def Tz {x y:Zo}{m n:Nat}(α:Zh x y m n)(p q:Nat)(b:p<q)(c:QW α p)(e:QW α q):Zh x y (m+2) n where
 toFun:=RW α p q b c e
 mono:=fun i j hij=>by
  have haux:∀(d:Nat) (a:Nat) (ha:a+d<ordSize x y (m+2)),(RW α p q b c e ⟨a,by omega⟩).1 ≤
     (RW α p q b c e ⟨a+d,ha⟩).1:=by
   intro d;induction d with
  |zero=>intro a _;exact nr _
  |succ d ih=>
    intro a ha;exact Nat.le_trans (ih a (by omega)) (U8 α p q b c e (a+d) ha)
  have h:=haux (j.1-i.1) i.1 (by have:=j.2;omega);have f:(⟨i.1,by omega⟩:Fin (ordSize x y (m+2)))=i:=Fx rfl
  have g:(⟨i.1+(j.1-i.1),by have:=j.2;omega⟩:Fin (ordSize x y (m+2)))=j:=
   Fx (by dsimp only;omega)
  rw[f,g] at h;exact h
 presBot:=fun hy=>by
  have k:0<p:=c.hp_bot hy;dsimp only[RW];rw[dp k];exact α.presBot hy
 presTop:=fun hx=>by
  have l:ordSize x y (m+2)=ordSize x y m+2:=(by cases x<;>cases y<;>rfl);have o:=e.hp_top hx;dsimp only[RW]
  rw[ZG (by omega),ZG (by omega),ZG (by omega),ZG (by omega),
    ZG (by omega),ZG (by omega)]
  have r:(⟨ordSize x y (m+2)-1-2,by omega⟩:Fin (ordSize x y m)) =
    ⟨ordSize x y m-1,by omega⟩:=Fx (by dsimp only;omega)
  rw[r];exact α.presTop hx
lemma Q8 {K:Z3}(F:ZA K){x y z:Zo}(f g:Nat):Zy F x z (adjComp1 x y z f g)=C1 (Zy F y z f) (Zy F x y g):=@Strict2Functor.map1_comp adjLData K F x y z f g
lemma Q4 {K:Z3}{A B C:K.Obj}{f₁ f₂ g₁ g₂:K.Hom1 B C}{h₁ h₂ k₁ k₂:K.Hom1 A B}{u₁:K.Hom2 f₁ g₁}{u₂:K.Hom2 f₂ g₂}{v₁:K.Hom2 h₁ k₁}{v₂:K.Hom2 h₂ k₂}(hf:f₁=f₂)(hg:g₁=g₂)(hh:h₁=h₂)(hk:k₁=k₂)(hu:HEq u₁ u₂)(hv:HEq v₁ v₂):HEq (H2 u₁ v₁) (H2 u₂ v₂):=by subst hf;subst hg;subst hh;subst hk;cases hu;cases hv;exact Zr
lemma QE {K:Z3}{A B:K.Obj}{f₁ f₂ g₁ g₂ h₁ h₂:K.Hom1 A B}{u₁:K.Hom2 g₁ h₁}{u₂:K.Hom2 g₂ h₂}{v₁:K.Hom2 f₁ g₁}{v₂:K.Hom2 f₂ g₂}(hf:f₁=f₂)(hg:g₁=g₂)(hh:h₁=h₂)(hu:HEq u₁ u₂)(hv:HEq v₁ v₂):HEq (V2 u₁ v₁) (V2 u₂ v₂):=by subst hf;subst hg;subst hh;cases hu;cases hv;exact Zr
lemma R5 {K:Z3}(F:ZA K){a b c d:Zo}{f₁ g₁ f₂ g₂ f₃ g₃:Nat}{u₁ v₁:Zh c d f₁ g₁}{u₂ v₂:Zh b c f₂ g₂}{u₃ v₃:Zh a b f₃ g₃}(t₁:M3 F u₁ v₁)(t₂:M3 F u₂ v₂)(t₃:M3 F u₃ v₃):HEq (Q9 F t₁ (Q9 F t₂ t₃)) (H3 t₁ (H3 t₂ t₃)):=Zt (R6 F t₁ (Q9 F t₂ t₃)) (Qw rfl rfl (ZS F f₂ f₃) (ZS F g₂ g₃) Zr Zr (ZE F u₂ u₃) (ZE F v₂ v₃) Zr (R6 F t₂ t₃))
lemma U9 {K:Z3}(F:ZA K){a b c d e:Zo}{f₁ g₁ f₂ g₂ f₃ g₃ f₄ g₄:Nat}{u₁ v₁:Zh d e f₁ g₁}{u₂ v₂:Zh c d f₂ g₂}{u₃ v₃:Zh b c f₃ g₃}{u₄ v₄:Zh a b f₄ g₄}(t₁:M3 F u₁ v₁)(t₂:M3 F u₂ v₂)(t₃:M3 F u₃ v₃)(t₄:M3 F u₄ v₄):HEq (Q9 F t₁ (Q9 F t₂ (Q9 F t₃ t₄))) (H3 t₁ (H3 t₂ (H3 t₃ t₄))):=by
 have f:=R5 F t₂ t₃ t₄
 have g:Zy F a d (adjComp1 a c d f₂ (adjComp1 a b c f₃ f₄)) =
   K.comp1 (Zy F c d f₂) (K.comp1 (Zy F b c f₃) (Zy F a b f₄)):=by
  rw[Q8,Q8]
 have h:Zy F a d (adjComp1 a c d g₂ (adjComp1 a b c g₃ g₄)) =
   K.comp1 (Zy F c d g₂) (K.comp1 (Zy F b c g₃) (Zy F a b g₄)):=by
  rw[Q8,Q8]
 have i:HEq (p2 F (adjHcomp2 u₂ (adjHcomp2 u₃ u₄))) (K.hcomp2 (p2 F u₂) (K.hcomp2 (p2 F u₃) (p2 F u₄))):=Zt (ZE F u₂ (adjHcomp2 u₃ u₄)) (Q4 rfl rfl (ZS F f₃ f₄) (ZS F g₃ g₄) Zr (ZE F u₃ u₄));have j:HEq (p2 F (adjHcomp2 v₂ (adjHcomp2 v₃ v₄))) (K.hcomp2 (p2 F v₂) (K.hcomp2 (p2 F v₃) (p2 F v₄))):=Zt (ZE F v₂ (adjHcomp2 v₃ v₄)) (Q4 rfl rfl (ZS F f₃ f₄) (ZS F g₃ g₄) Zr (ZE F v₃ v₄));exact Zt (R6 F t₁ _) (Qw rfl rfl g h Zr Zr i j Zr f)
lemma SZ {K:Z3}(F:ZA K){a b c d e z:Zo}{f₁ g₁ f₂ g₂ f₃ g₃ f₄ g₄ f₅ g₅:Nat}{u₁ v₁:Zh e z f₁ g₁}{u₂ v₂:Zh d e f₂ g₂}{u₃ v₃:Zh c d f₃ g₃}{u₄ v₄:Zh b c f₄ g₄}{u₅ v₅:Zh a b f₅ g₅}(t₁:M3 F u₁ v₁)(t₂:M3 F u₂ v₂)(t₃:M3 F u₃ v₃)(t₄:M3 F u₄ v₄)(t₅:M3 F u₅ v₅):HEq (Q9 F t₁ (Q9 F t₂ (Q9 F t₃ (Q9 F t₄ t₅)))) (H3 t₁ (H3 t₂ (H3 t₃ (H3 t₄ t₅)))):=by
 have f:=U9 F t₂ t₃ t₄ t₅
 have g:Zy F a d (adjComp1 a c d f₃ (adjComp1 a b c f₄ f₅)) =
   K.comp1 (Zy F c d f₃) (K.comp1 (Zy F b c f₄) (Zy F a b f₅)):=by
  rw[Q8,Q8]
 have h:Zy F a d (adjComp1 a c d g₃ (adjComp1 a b c g₄ g₅)) =
   K.comp1 (Zy F c d g₃) (K.comp1 (Zy F b c g₄) (Zy F a b g₅)):=by
  rw[Q8,Q8]
 have i:Zy F a e (adjComp1 a d e f₂ (adjComp1 a c d f₃ (adjComp1 a b c f₄ f₅))) =
   K.comp1 (Zy F d e f₂) (K.comp1 (Zy F c d f₃) (K.comp1 (Zy F b c f₄) (Zy F a b f₅))):=by
  rw[Q8,g]
 have j:Zy F a e (adjComp1 a d e g₂ (adjComp1 a c d g₃ (adjComp1 a b c g₄ g₅))) =
   K.comp1 (Zy F d e g₂) (K.comp1 (Zy F c d g₃) (K.comp1 (Zy F b c g₄) (Zy F a b g₅))):=by
  rw[Q8,h]
 have k:HEq (p2 F (adjHcomp2 u₃ (adjHcomp2 u₄ u₅))) (K.hcomp2 (p2 F u₃) (K.hcomp2 (p2 F u₄) (p2 F u₅))):=Zt (ZE F u₃ (adjHcomp2 u₄ u₅)) (Q4 rfl rfl (ZS F f₄ f₅) (ZS F g₄ g₅) Zr (ZE F u₄ u₅));have l:HEq (p2 F (adjHcomp2 v₃ (adjHcomp2 v₄ v₅))) (K.hcomp2 (p2 F v₃) (K.hcomp2 (p2 F v₄) (p2 F v₅))):=Zt (ZE F v₃ (adjHcomp2 v₄ v₅)) (Q4 rfl rfl (ZS F f₄ f₅) (ZS F g₄ g₅) Zr (ZE F v₄ v₅));have m:HEq (p2 F (adjHcomp2 u₂ (adjHcomp2 u₃ (adjHcomp2 u₄ u₅)))) (K.hcomp2 (p2 F u₂) (K.hcomp2 (p2 F u₃) (K.hcomp2 (p2 F u₄) (p2 F u₅)))):=Zt (ZE F u₂ _) (Q4 rfl rfl g h Zr k);have n:HEq (p2 F (adjHcomp2 v₂ (adjHcomp2 v₃ (adjHcomp2 v₄ v₅)))) (K.hcomp2 (p2 F v₂) (K.hcomp2 (p2 F v₃) (K.hcomp2 (p2 F v₄) (p2 F v₅)))):=Zt (ZE F v₂ _) (Q4 rfl rfl g h Zr l);exact Zt (R6 F t₁ _) (Qw rfl rfl i j Zr Zr m n Zr f)
lemma Tq {K:Z3} (H:Zi K) (F:ZA K) (W:QN F) {x y:Zo} {m n:Nat} (α:Zh x y m n) (p q:Nat) (a:p<q) (b:QW α p) (hq:q<ordSize x y m) (c:x=.one→q+1<ordSize x y m) (f₂:Zh .zero .zero 1 2) (g:Zh x y (m+2) n) (hg:∀(j:Fin (ordSize x y (m+1))),(g.1 ⟨if j.1<q+1 then j.1 else if j.1=q+1 then q+1+(f₂.toFun ⟨0,by dsimp[ordSize];omega⟩).1 else j.1+1,by have hj:=j.2;have hf:=(f₂.toFun ⟨0,by dsimp[ordSize];omega⟩).2;have hq':=hq;cases x<;>cases y<;>dsimp only[ordSize] at hj hf hq' ⊢<;>split<;>(try split)<;>omega⟩).1=((Rg α p b).1 j).1) :
   let L:=QR y p
   let M:=q-p-1
   let R:=QP x y m q
   let g':=Qq (Rv x y m p q a hq b.hp_bot c).symm rfl g
   HEq (V3 (I3 F g') (Q9 F (Ix F .zero y L) (Q9 F (Qm F W) (Q9 F (Ix F .zero .zero M) (Q9 F (I3 F f₂) (Ix F x .zero R))))))
       (Rr F W α p b):=by
 intro L M R g';let d:=QP x y m p;have e:adjComp1 x .zero .zero M (adjComp1 x .zero .zero 1 R)=d:=by cases x<;>cases y<;>(try specialize c rfl)<;>dsimp only[adjComp1,ordSize,d,M,R,QP] at hq c ⊢<;>omega
 let f:Zh x .zero (adjComp1 x .zero .zero M (adjComp1 x .zero .zero 1 R)) (adjComp1 x .zero .zero M (adjComp1 x .zero .zero 2 R)):=adjHcomp2 (Zx .zero .zero M) (adjHcomp2 f₂ (Zx x .zero R));let S:Zh x y (adjComp1 x .zero y L (adjComp1 x .zero .zero 2 (adjComp1 x .zero .zero M (adjComp1 x .zero .zero 1 R)))) (adjComp1 x .zero y L (adjComp1 x .zero .zero 2 (adjComp1 x .zero .zero M (adjComp1 x .zero .zero 2 R)))):=adjHcomp2 (Zx .zero y L) (adjHcomp2 (Zx .zero .zero 2) f);have i:=SZ F (Ix F .zero y L) (Qm F W) (Ix F .zero .zero M) (I3 F f₂) (Ix F x .zero R)
 have k:HEq (H3 (Ix F .zero .zero M) (H3 (I3 F f₂) (Ix F x .zero R)))
                     (I3 F f):=by
   have l:=(RR H F f₂ (Zx x .zero R)).symm;have o:=(RR H F (Zx .zero .zero M) (adjHcomp2 f₂ (Zx x .zero R))).symm;exact Zt (Qw rfl rfl (Q8 F (x:=x) (y:=.zero) (z:=.zero) 1 R).symm (Q8 F (x:=x) (y:=.zero) (z:=.zero) 2 R).symm Zr Zr (ZE F f₂ (Qo R)).symm (ZE F f₂ (Qo R)).symm Zr l) o
 have r:HEq (I3 F f) (V3 (I3 F f) (Ix F x .zero (adjComp1 x .zero .zero M (adjComp1 x .zero .zero 1 R)))):=(by have h:=(Z8 H (I3 F f)).symm;have s:K.id2 (p1 F (adjComp1 x .zero .zero M (adjComp1 x .zero .zero 1 R)))=Px F x .zero (adjComp1 x .zero .zero M (adjComp1 x .zero .zero 1 R)):=(F.map2_id _).symm;rw[s] at h;exact h)
 have t:HEq (Qm F W)
     (V3 (Ix F .zero .zero 2) (Qm F W)):=by
   have h:=(Z1 H (Qm F W)).symm;have s:K.id2 (Zy F .zero .zero 2)=Px F .zero .zero 2:=(F.map2_id _).symm;rw[s] at h;exact h
 have v:HEq (Ix F .zero y L) (V3 (Ix F .zero y L) (Ix F .zero y L)):=(by have h:=(Z1 H (Ix F .zero y L)).symm;have s:K.id2 (Zy F .zero y L)=Px F .zero y L:=(F.map2_id _).symm;rw[s] at h;exact h)
 have w:K.comp1 (Zy F .zero .zero M) (K.comp1 (Zy F .zero .zero 1) (Zy F x .zero R)) =
     Zy F x .zero (adjComp1 x .zero .zero M (adjComp1 x .zero .zero 1 R)):=by rw[Q8,Q8]
 have A:K.comp1 (Zy F .zero .zero M) (K.comp1 (Zy F .zero .zero 2) (Zy F x .zero R)) =
     Zy F x .zero (adjComp1 x .zero .zero M (adjComp1 x .zero .zero 2 R)):=by rw[Q8,Q8]
 have B:HEq (K.hcomp2 (Px F .zero .zero M) (K.hcomp2 (p2 F f₂) (Px F x .zero R))) (p2 F f):=Zt (Q4 rfl rfl (Q8 F (x:=x) (y:=.zero) (z:=.zero) 1 R).symm (Q8 F (x:=x) (y:=.zero) (z:=.zero) 2 R).symm Zr (ZE F f₂ (Qo R)).symm) (ZE F (Qo M) (adjHcomp2 f₂ (Qo R))).symm
 have C:HEq (p2 F f)
     (K.vcomp2 (p2 F f) (Px F x .zero (adjComp1 x .zero .zero M (adjComp1 x .zero .zero 1 R)))):=by
   have h:=(ZY H (p2 F f)).symm;have D:K.id2 (p1 F (adjComp1 x .zero .zero M (adjComp1 x .zero .zero 1 R)))=Px F x .zero (adjComp1 x .zero .zero M (adjComp1 x .zero .zero 1 R)):=(F.map2_id _).symm;rw[D] at h;exact Ze h
 have E:∀(u:Zh .zero .zero 1 2),
     HEq (p2 F u) (K.vcomp2 (Px F .zero .zero 2) (p2 F u)):=fun u=>by
   have h:=(ZQ H (p2 F u)).symm;have D:K.id2 (Zy F .zero .zero 2)=Px F .zero .zero 2:=(F.map2_id _).symm;rw[D] at h;exact Ze h
 have G :
     HEq (H3 (Qm F W) (H3 (Ix F .zero .zero M) (H3 (I3 F f₂) (Ix F x .zero R)))) (V3 (I3 F (adjHcomp2 (Zx .zero .zero 2) f)) (Q9 F (Qm F W) (Ix F x .zero (adjComp1 x .zero .zero M (adjComp1 x .zero .zero 1 R))))):=by
   have l:=Qw rfl rfl w A (E Q1) (E Q2) (Zt B C) (Zt B C) t (Zt k r);have o:=ZX H (Ix F .zero .zero 2) (Qm F W) (I3 F f) (Ix F x .zero (adjComp1 x .zero .zero M (adjComp1 x .zero .zero 1 R)));have I:=(RR H F (Zx .zero .zero 2) f).symm;have J:=(R6 F (Qm F W) (Ix F x .zero (adjComp1 x .zero .zero M (adjComp1 x .zero .zero 1 R)))).symm;exact Zt l (Zt o (Qd (Q8 F (x:=x) (y:=.zero) (z:=.zero) 1 _).symm (Q8 F (x:=x) (y:=.zero) (z:=.zero) 2 _).symm (Q8 F (x:=x) (y:=.zero) (z:=.zero) 2 _).symm (ZE F _ _).symm (ZE F _ _).symm (ZE F _ _).symm (ZE F _ _).symm I J))
 have N:HEq (Px F .zero y L)
     (K.vcomp2 (Px F .zero y L) (Px F .zero y L)):=by
   have h:=(ZQ H (Px F .zero y L)).symm;have D:K.id2 (Zy F .zero y L)=Px F .zero y L:=(F.map2_id _).symm;rw[D] at h;exact Ze h
 have O:K.comp1 (Zy F .zero .zero 1) (K.comp1 (Zy F .zero .zero M) (K.comp1 (Zy F .zero .zero 1) (Zy F x .zero R))) =
     Zy F x .zero (adjComp1 x .zero .zero 1 (adjComp1 x .zero .zero M (adjComp1 x .zero .zero 1 R))):=by
   rw[Q8,w]
 have P:K.comp1 (Zy F .zero .zero 2) (K.comp1 (Zy F .zero .zero M) (K.comp1 (Zy F .zero .zero 2) (Zy F x .zero R))) =
     Zy F x .zero (adjComp1 x .zero .zero 2 (adjComp1 x .zero .zero M (adjComp1 x .zero .zero 2 R))):=by
   rw[Q8,A]
 have T:∀(u:Zh .zero .zero 1 2),
     HEq (K.hcomp2 (p2 F u) (K.hcomp2 (Px F .zero .zero M) (K.hcomp2 (p2 F f₂) (Px F x .zero R)))) (K.vcomp2 (p2 F (adjHcomp2 (Zx .zero .zero 2) f)) (p2 F (adjHcomp2 u (Zx x .zero (adjComp1 x .zero .zero M (adjComp1 x .zero .zero 1 R)))))):=fun u=>by
   have l:=Q4 rfl rfl w A (E u) (Zt B C);have o:=ZO H (Px F .zero .zero 2) (p2 F u) (p2 F f) (Px F x .zero (adjComp1 x .zero .zero M (adjComp1 x .zero .zero 1 R)));exact Zt l (Zt (Ze o) (QE (Q8 F (x:=x) (y:=.zero) (z:=.zero) 1 _).symm (Q8 F (x:=x) (y:=.zero) (z:=.zero) 2 _).symm (Q8 F (x:=x) (y:=.zero) (z:=.zero) 2 _).symm (ZE F _ _).symm (ZE F _ _).symm))
 have U :
     HEq (H3 (Ix F .zero y L) (H3 (Qm F W) (H3 (Ix F .zero .zero M) (H3 (I3 F f₂) (Ix F x .zero R))))) (V3 (I3 F S) (Q9 F (Ix F .zero y L) (Q9 F (Qm F W) (Ix F x .zero (adjComp1 x .zero .zero M (adjComp1 x .zero .zero 1 R)))))):=by
   have l:=Qw rfl rfl O P N N (T Q1) (T Q2) v G;have o:=ZX H (Ix F .zero y L) (Ix F .zero y L) (I3 F (adjHcomp2 (Zx .zero .zero 2) f)) (Q9 F (Qm F W) (Ix F x .zero (adjComp1 x .zero .zero M (adjComp1 x .zero .zero 1 R))));have I:=(RR H F (Zx .zero y L) (adjHcomp2 (Zx .zero .zero 2) f)).symm;have J:=(R6 F (Ix F .zero y L) (Q9 F (Qm F W) (Ix F x .zero (adjComp1 x .zero .zero M (adjComp1 x .zero .zero 1 R))))).symm;exact Zt l (Zt o (Qd (ZS F L _).symm (ZS F L _).symm (ZS F L _).symm (ZE F _ _).symm (ZE F _ _).symm (ZE F _ _).symm (ZE F _ _).symm I J))
 have V :
     HEq (V3 (I3 F g') (V3 (I3 F S) (Q9 F (Ix F .zero y L) (Q9 F (Qm F W) (Ix F x .zero (adjComp1 x .zero .zero M (adjComp1 x .zero .zero 1 R))))))) (V3 (I3 F (adjVcomp2 g' S)) (Q9 F (Ix F .zero y L) (Q9 F (Qm F W) (Ix F x .zero (adjComp1 x .zero .zero M (adjComp1 x .zero .zero 1 R)))))):=by
   have l:=(ZU H (I3 F g') (I3 F S) (Q9 F (Ix F .zero y L) (Q9 F (Qm F W) (Ix F x .zero (adjComp1 x .zero .zero M (adjComp1 x .zero .zero 1 R)))))).symm;have o:HEq (K.vcomp3 (I3 F g') (I3 F S)) (I3 F (adjVcomp2 g' S)):=(by rw[ZW H];exact QB rfl rfl (Ze (ZF F g' S).symm));exact Zt l (Qd rfl rfl rfl (Ze (ZF F g' S).symm) (Ze (ZF F g' S).symm) Zr Zr o Zr)
 have X:adjComp1 x .zero y L
     (adjComp1 x .zero .zero 2 (adjComp1 x .zero .zero M (adjComp1 x .zero .zero 1 R)))=m+1:=by
   rw[e];exact Qv x y m p b.hp_lt b.hp_bot b.hp_top
 have Y:Qq X rfl (adjVcomp2 g' S)=Rg α p b:=by
   apply Q0;intro j;have v0:=Qi X rfl (adjVcomp2 g' S) j ⟨j.1,by rw[X];exact j.2⟩ rfl;rw[v0];dsimp only[adjVcomp2,g'];have v1:=Rv x y m p q a hq b.hp_bot c
   have v2:=Qi v1.symm rfl g (S.1 ⟨j.1,by rw[X];exact j.2⟩)
     ⟨(S.1 ⟨j.1,by rw[X];exact j.2⟩).1,by rw[← v1];exact(S.1 _).2⟩ rfl
   rw[v2]
   have v3:(S.1 ⟨j.1,by rw[X];exact j.2⟩).1 =
       if j.1<q+1 then j.1
       else if j.1=q+1 then q+1+(f₂.toFun ⟨0,by dsimp[ordSize];omega⟩).1
       else j.1+1:=by
     have v4:ordSize .zero y L=p:=RC y p b.hp_bot;have v5:ordSize .zero .zero 2=2:=rfl;have v6:ordSize .zero .zero M=q-p-1:=rfl;have v7:ordSize .zero .zero 1=1:=rfl;dsimp only[S,f,adjHcomp2,Qo,adjLData,Zx];by_cases v8:j.1<p
     · have v8':j.1<ordSize .zero y L:=by rw[v4];exact v8
       rw[ZH v8',ZJ (by omega)]
     · have v8':¬ (j.1<ordSize .zero y L):=by rw[v4];exact v8
       rw[dn v8'];dsimp only;by_cases v9:j.1<p+2
       · have v9':j.1-ordSize .zero y L<ordSize .zero .zero 2:=by rw[v4,v5];omega
         rw[ZH v9',ZJ (by omega)];dsimp only;rw[v4];omega
       · have v9':¬ (j.1-ordSize .zero y L<ordSize .zero .zero 2):=by rw[v4,v5];omega
         rw[dn v9'];dsimp only;by_cases va:j.1<q+1
         · have va':j.1-ordSize .zero y L-ordSize .zero .zero 2<ordSize .zero .zero M:=by
             rw[v4,v5,v6];omega
           rw[ZH va',ZJ va];dsimp only;rw[v4,v5];omega
         · have va':¬ (j.1-ordSize .zero y L-ordSize .zero .zero 2<ordSize .zero .zero M):=by
             rw[v4,v5,v6];omega
           rw[dn va',ig va];dsimp only;by_cases vb:j.1=q+1
           · have vb':j.1-ordSize .zero y L-ordSize .zero .zero 2-ordSize .zero .zero M <
                 ordSize .zero .zero 1:=by rw[v4,v5,v6,v7];omega
             rw[ZH vb',ZJ vb]
             have vc:(⟨j.1-ordSize .zero y L-ordSize .zero .zero 2-ordSize .zero .zero M,vb'⟩ :
                 Fin (ordSize .zero .zero 1))=⟨0,by dsimp[ordSize];omega⟩:=
               Fx (by dsimp only;rw[v4,v5,v6];omega)
             have vd:=Zc (fun u=>(f₂.1 u).1) vc;dsimp only at vd ⊢;rw[vd];omega
           · have vb':¬ (j.1-ordSize .zero y L-ordSize .zero .zero 2-ordSize .zero .zero M <
                 ordSize .zero .zero 1):=by rw[v4,v5,v6,v7];omega
             rw[ZG vb',ZI vb];dsimp only;rw[v4,v5,v6,v7];omega
   have vc:(⟨(S.1 ⟨j.1,by rw[X];exact j.2⟩).1,by rw[← v1];exact(S.1 _).2⟩ :
       Fin (ordSize x y (m+2))) =
       ⟨if j.1<q+1 then j.1
        else if j.1=q+1 then q+1+(f₂.toFun ⟨0,by dsimp[ordSize];omega⟩).1
        else j.1+1,by
         have hj:=j.2;have hf:=(f₂.toFun ⟨0,by dsimp[ordSize];omega⟩).2
         have hq':=hq
         cases x<;>cases y<;>dsimp only[ordSize] at hj hf hq' ⊢<;>split<;>(try split)<;>omega⟩:=
     Fx v3
   rw[vc];exact hg j
 have ve:HEq (I3 F (adjVcomp2 g' S)) (I3 F (Rg α p b)):=(by have l:=(Qb F X rfl (adjVcomp2 g' S)).symm;have o:HEq (p2 F (Qq X rfl (adjVcomp2 g' S))) (p2 F (Rg α p b)):=(by rw[Y]);exact QB (Zc (p1 F) X) rfl (Zt l o))
 have vf :
     HEq (Q9 F (Ix F .zero y L) (Q9 F (Qm F W) (Ix F x .zero (adjComp1 x .zero .zero M (adjComp1 x .zero .zero 1 R))))) (Ss (Zc (Zy F x y) (Qy x y m p b.hp_lt b.hp_bot b.hp_top)) (Zc (Zy F x y) (Qv x y m p b.hp_lt b.hp_bot b.hp_top)) (Qb F (Qy x y m p b.hp_lt b.hp_bot b.hp_top) (Qv x y m p b.hp_lt b.hp_bot b.hp_top) _).symm (Qb F (Qy x y m p b.hp_lt b.hp_bot b.hp_top) (Qv x y m p b.hp_lt b.hp_bot b.hp_top) _).symm (Q9 F (Ix F .zero y L) (Q9 F (Qm F W) (Ix F x .zero d)))):=by
   have l:∀{r₁ r₂:Nat} (hr:r₁=r₂),
       HEq (Q9 F (Ix F .zero y L) (Q9 F (Qm F W) (Ix F x .zero r₁))) (Q9 F (Ix F .zero y L) (Q9 F (Qm F W) (Ix F x .zero r₂))):=by
     intro r₁ r₂ hr;cases hr;exact Zr
   exact Zt (l e) (SN _ _ _ _ _).symm
 have vg:=Rp F (Rn α p b) (Rt α p b) (I3 F (Rg α p b)) (Ss (Zc (Zy F x y) (Qy x y m p b.hp_lt b.hp_bot b.hp_top)) (Zc (Zy F x y) (Qv x y m p b.hp_lt b.hp_bot b.hp_top)) (Qb F (Qy x y m p b.hp_lt b.hp_bot b.hp_top) (Qv x y m p b.hp_lt b.hp_bot b.hp_top) _).symm (Qb F (Qy x y m p b.hp_lt b.hp_bot b.hp_top) (Qv x y m p b.hp_lt b.hp_bot b.hp_top) _).symm (Q9 F (Ix F .zero y L) (Q9 F (Qm F W) (Ix F x .zero d))))
 have vh:Zy F x y (adjComp1 x .zero y L (adjComp1 x .zero .zero 1 (adjComp1 x .zero .zero M (adjComp1 x .zero .zero 1 R)))) =
     Zy F x y m:=Zc (Zy F x y) (by rw[e];exact Qy x y m p b.hp_lt b.hp_bot b.hp_top)
 have vi:=Zc (Zy F x y) X
 have vj:∀(u:Zh .zero .zero 1 2),
     HEq (p2 F (adjHcomp2 (Zx .zero y L) (adjHcomp2 u (Zx x .zero (adjComp1 x .zero .zero M (adjComp1 x .zero .zero 1 R)))))) (p2 F (Qq (Qy x y m p b.hp_lt b.hp_bot b.hp_top) (Qv x y m p b.hp_lt b.hp_bot b.hp_top) (adjHcomp2 (Zx .zero y L) (adjHcomp2 u (Zx x .zero d))))):=fun u=>by
   have l:∀{r₁ r₂:Nat} (hr:r₁=r₂),
       HEq (p2 F (adjHcomp2 (Zx .zero y L) (adjHcomp2 u (Zx x .zero r₁))))
           (p2 F (adjHcomp2 (Zx .zero y L) (adjHcomp2 u (Zx x .zero r₂)))):=by
     intro r₁ r₂ hr;cases hr;exact Zr
   exact Zt (l e) (Qb F _ _ _).symm
 have vk:HEq (p2 F (adjVcomp2 g' S)) (p2 F (Rg α p b)):=(by have l:=(Qb F X rfl (adjVcomp2 g' S)).symm;have o:HEq (p2 F (Qq X rfl (adjVcomp2 g' S))) (p2 F (Rg α p b)):=(by rw[Y]);exact Zt l o)
 have vl:∀(u:Zh .zero .zero 1 2),
     HEq (p2 F (adjHcomp2 (Zx .zero y L) (adjHcomp2 u (adjHcomp2 (Zx .zero .zero M) (adjHcomp2 f₂ (Zx x .zero R)))))) (K.vcomp2 (p2 F S) (p2 F (adjHcomp2 (Zx .zero y L) (adjHcomp2 u (Zx x .zero (adjComp1 x .zero .zero M (adjComp1 x .zero .zero 1 R))))))):=fun u=>by
   have ha:HEq (p2 F (adjHcomp2 (Zx .zero y L) (adjHcomp2 u (adjHcomp2 (Zx .zero .zero M) (adjHcomp2 f₂ (Zx x .zero R)))))) (K.hcomp2 (Px F .zero y L) (K.hcomp2 (p2 F u) (K.hcomp2 (Px F .zero .zero M) (K.hcomp2 (p2 F f₂) (Px F x .zero R))))):=(by have vn:=Zt (ZE F (Zx .zero .zero M) (adjHcomp2 f₂ (Zx x .zero R))) (Q4 rfl rfl (Q8 F (x:=x) (y:=.zero) (z:=.zero) 1 R) (Q8 F (x:=x) (y:=.zero) (z:=.zero) 2 R) Zr (ZE F f₂ (Zx x .zero R)));have vo:=Zt (ZE F u _) (Q4 rfl rfl w.symm A.symm Zr vn);exact Zt (ZE F (Qo L) _) (Q4 rfl rfl O.symm P.symm Zr vo));have hb:=Q4 rfl rfl O P N (T u);have hc:=Ze (ZO H (Px F .zero y L) (Px F .zero y L) (p2 F (adjHcomp2 (Zx .zero .zero 2) f)) (p2 F (adjHcomp2 u (Zx x .zero (adjComp1 x .zero .zero M (adjComp1 x .zero .zero 1 R))))));exact Zt ha (Zt hb (Zt hc (QE (ZS F L _).symm (ZS F L _).symm (ZS F L _).symm (ZE F _ _).symm (ZE F _ _).symm)))
 exact Zt (Qd rfl rfl rfl Zr Zr (vl Q1) (vl Q2) Zr (Zt i U)) (Zt V (Zt (Qd vh vi rfl vk vk (vj Q1) (vj Q2) ve vf) vg.symm))
lemma Tk {K:Z3} (H:Zi K) (F:ZA K) (W:QN F) {x y:Zo} {m n:Nat} (α:Zh x y m n) (p q:Nat) (a:p<q) (b:QW α q) (c:y=.one→0<p) (f₁:Zh .zero .zero 1 2) (g:Zh x y (m+2) n) (hg:∀(j:Fin (ordSize x y (m+1))),(g.1 ⟨if j.1<p then j.1 else if j.1=p then p+(f₁.toFun ⟨0,by dsimp[ordSize];omega⟩).1 else j.1+1,by have hj:=j.2;have hf:=(f₁.toFun ⟨0,by dsimp[ordSize];omega⟩).2;have hq':=b.hp_lt;cases x<;>cases y<;>dsimp only[ordSize] at hj hf hq' ⊢<;>split<;>(try split)<;>omega⟩).1=((Rg α q b).1 j).1) :
   let L:=QR y p
   let M:=q-p-1
   let R:=QP x y m q
   let g':=Qq (Rv x y m p q a b.hp_lt c b.hp_top).symm rfl g
   HEq (V3 (I3 F g') (Q9 F (Ix F .zero y L) (Q9 F (I3 F f₁) (Q9 F (Ix F .zero .zero M) (Q9 F (Qm F W) (Ix F x .zero R))))))
       (Rr F W α q b):=by
 intro L M R g';let d:=QR y q;have e:adjComp1 .zero .zero y L (adjComp1 .zero .zero .zero 1 M)=d:=(by cases y<;>dsimp only[adjComp1,ordSize,d,L,M,QR] at c ⊢;{omega};{have:=c rfl;omega});let f:Zh .zero y (adjComp1 .zero .zero y L (adjComp1 .zero .zero .zero 1 M)) (adjComp1 .zero .zero y L (adjComp1 .zero .zero .zero 2 M)):=adjHcomp2 (Zx .zero y L) (adjHcomp2 f₁ (Zx .zero .zero M));let S:Zh x y (adjComp1 x .zero y (adjComp1 .zero .zero y L (adjComp1 .zero .zero .zero 1 M)) (adjComp1 x .zero .zero 2 R)) (adjComp1 x .zero y (adjComp1 .zero .zero y L (adjComp1 .zero .zero .zero 2 M)) (adjComp1 x .zero .zero 2 R)):=adjHcomp2 f (Zx x .zero (adjComp1 x .zero .zero 2 R));have i:=SZ F (Ix F .zero y L) (I3 F f₁) (Ix F .zero .zero M) (Qm F W) (Ix F x .zero R)
 have k:K.comp1 (Zy F .zero y L) (K.comp1 (Zy F .zero .zero 1) (Zy F .zero .zero M)) =
     Zy F .zero y (adjComp1 .zero .zero y L (adjComp1 .zero .zero .zero 1 M)):=by rw[Q8,Q8]
 have l:K.comp1 (Zy F .zero y L) (K.comp1 (Zy F .zero .zero 2) (Zy F .zero .zero M)) =
     Zy F .zero y (adjComp1 .zero .zero y L (adjComp1 .zero .zero .zero 2 M)):=by rw[Q8,Q8]
 have o:HEq (K.hcomp2 (Px F .zero y L) (K.hcomp2 (p2 F f₁) (Px F .zero .zero M))) (p2 F f):=Zt (Q4 rfl rfl (Q8 F (x:=.zero) (y:=.zero) (z:=.zero) 1 M).symm (Q8 F (x:=.zero) (y:=.zero) (z:=.zero) 2 M).symm Zr (ZE F f₁ (Qo M)).symm) (ZE F (Qo L) (adjHcomp2 f₁ (Qo M))).symm
 have r :
     HEq (H3 (Ix F .zero y L) (H3 (I3 F f₁) (H3 (Ix F .zero .zero M) (H3 (Qm F W) (Ix F x .zero R))))) (H3 (I3 F f) (Q9 F (Qm F W) (Ix F x .zero R))):=by
   have s:=(H.hcomp3_assoc (I3 F f₁) (Ix F .zero .zero M) (H3 (Qm F W) (Ix F x .zero R))).symm
   have t :
       HEq (H3 (Ix F .zero y L) (H3 (I3 F f₁) (H3 (Ix F .zero .zero M) (H3 (Qm F W) (Ix F x .zero R))))) (H3 (Ix F .zero y L) (H3 (H3 (I3 F f₁) (Ix F .zero .zero M)) (H3 (Qm F W) (Ix F x .zero R)))):=
     Qw rfl rfl (ZD H _ _ _).symm (ZD H _ _ _).symm Zr Zr (ZN H (p2 F f₁) (p2 F (Qo M)) (K.hcomp2 (p2 F Q1) (p2 F (Qo R)))).symm (ZN H (p2 F f₁) (p2 F (Qo M)) (K.hcomp2 (p2 F Q2) (p2 F (Qo R)))).symm Zr s
   have v:=(H.hcomp3_assoc (Ix F .zero y L) (H3 (I3 F f₁) (Ix F .zero .zero M)) (H3 (Qm F W) (Ix F x .zero R))).symm
   have w:HEq (H3 (Ix F .zero y L) (H3 (I3 F f₁) (Ix F .zero .zero M)))
                    (I3 F f):=by
     have A:=(RR H F f₁ (Zx .zero .zero M)).symm;have B:=(RR H F (Zx .zero y L) (adjHcomp2 f₁ (Zx .zero .zero M))).symm;exact Zt (Qw rfl rfl (Q8 F (x:=.zero) (y:=.zero) (z:=.zero) 1 M).symm (Q8 F (x:=.zero) (y:=.zero) (z:=.zero) 2 M).symm Zr Zr (ZE F f₁ (Qo M)).symm (ZE F f₁ (Qo M)).symm Zr A) B
   have C:=(R6 F (Qm F W) (Ix F x .zero R)).symm;exact Zt t (Zt v (Qw k l (Q8 F (x:=x) (y:=.zero) (z:=.zero) 1 R).symm (Q8 F (x:=x) (y:=.zero) (z:=.zero) 2 R).symm o o (ZE F Q1 (Qo R)).symm (ZE F Q2 (Qo R)).symm w C))
 have D:HEq (I3 F f) (V3 (I3 F f) (Ix F .zero y (adjComp1 .zero .zero y L (adjComp1 .zero .zero .zero 1 M)))):=(by have h:=(Z8 H (I3 F f)).symm;have E:K.id2 (p1 F (adjComp1 .zero .zero y L (adjComp1 .zero .zero .zero 1 M)))=Px F .zero y (adjComp1 .zero .zero y L (adjComp1 .zero .zero .zero 1 M)):=(F.map2_id _).symm;rw[E] at h;exact h);have G:HEq (Q9 F (Qm F W) (Ix F x .zero R)) (V3 (Ix F x .zero (adjComp1 x .zero .zero 2 R)) (Q9 F (Qm F W) (Ix F x .zero R))):=(by have h:=(Z1 H (Q9 F (Qm F W) (Ix F x .zero R))).symm;have E:K.id2 (p1 F (adjComp1 x .zero .zero 2 R))=Px F x .zero (adjComp1 x .zero .zero 2 R):=(F.map2_id _).symm;rw[E] at h;exact h)
 have I:HEq (p2 F f)
     (K.vcomp2 (p2 F f) (Px F .zero y (adjComp1 .zero .zero y L (adjComp1 .zero .zero .zero 1 M)))):=by
   have h:=(ZY H (p2 F f)).symm;have J:K.id2 (p1 F (adjComp1 .zero .zero y L (adjComp1 .zero .zero .zero 1 M)))=Px F .zero y (adjComp1 .zero .zero y L (adjComp1 .zero .zero .zero 1 M)):=(F.map2_id _).symm;rw[J] at h;exact Ze h
 have N:∀(u:Zh .zero .zero 1 2),
     HEq (p2 F (adjHcomp2 u (Zx x .zero R))) (K.vcomp2 (Px F x .zero (adjComp1 x .zero .zero 2 R)) (p2 F (adjHcomp2 u (Zx x .zero R)))):=fun u=>by
   have h:=(ZQ H (p2 F (adjHcomp2 u (Zx x .zero R)))).symm;have J:K.id2 (p1 F (adjComp1 x .zero .zero 2 R))=Px F x .zero (adjComp1 x .zero .zero 2 R):=(F.map2_id _).symm;rw[J] at h;exact Ze h
 have O :
     HEq (H3 (I3 F f) (Q9 F (Qm F W) (Ix F x .zero R))) (V3 (I3 F S) (Q9 F (Ix F .zero y (adjComp1 .zero .zero y L (adjComp1 .zero .zero .zero 1 M))) (Q9 F (Qm F W) (Ix F x .zero R)))):=by
   have A:=Qw rfl rfl rfl rfl I I (N Q1) (N Q2) D G;have B:=ZX H (I3 F f) (Ix F .zero y (adjComp1 .zero .zero y L (adjComp1 .zero .zero .zero 1 M))) (Ix F x .zero (adjComp1 x .zero .zero 2 R)) (Q9 F (Qm F W) (Ix F x .zero R));have P:=(RR H F f (Zx x .zero (adjComp1 x .zero .zero 2 R))).symm;have T:=(R6 F (Ix F .zero y (adjComp1 .zero .zero y L (adjComp1 .zero .zero .zero 1 M))) (Q9 F (Qm F W) (Ix F x .zero R))).symm;exact Zt A (Zt B (Qd (ZS F _ _).symm (ZS F _ _).symm (ZS F _ _).symm (ZE F _ _).symm (ZE F _ _).symm (ZE F _ _).symm (ZE F _ _).symm P T))
 have U:adjComp1 x .zero y (adjComp1 .zero .zero y L (adjComp1 .zero .zero .zero 2 M))
     (adjComp1 x .zero .zero 2 R)=m+2:=by
   cases x<;>cases y<;>dsimp only[adjComp1,ordSize,L,M,R,QR,QP] at c ⊢;{have V:=b.hp_lt;dsimp only[ordSize] at V;omega};{have X:=c rfl;have V:=b.hp_lt;dsimp only[ordSize] at V;omega};{have Y:=b.hp_top rfl;dsimp only[ordSize] at Y;omega};{have X:=c rfl;have Y:=b.hp_top rfl;dsimp only[ordSize] at Y;omega}
 let g'':=Qq U.symm rfl g;have v0:HEq (I3 F g') (I3 F g''):=(by have A:=Qb F (Rv x y m p q a b.hp_lt c b.hp_top).symm rfl g;have B:=Qb F U.symm rfl g;exact QB (Zc (Zy F x y) ((Rv x y m p q a b.hp_lt c b.hp_top).trans U.symm)) rfl (Zt A B.symm))
 have v1 :
     HEq (V3 (I3 F g'') (V3 (I3 F S) (Q9 F (Ix F .zero y (adjComp1 .zero .zero y L (adjComp1 .zero .zero .zero 1 M))) (Q9 F (Qm F W) (Ix F x .zero R))))) (V3 (I3 F (adjVcomp2 g'' S)) (Q9 F (Ix F .zero y (adjComp1 .zero .zero y L (adjComp1 .zero .zero .zero 1 M))) (Q9 F (Qm F W) (Ix F x .zero R)))):=by
   have A:=(ZU H (I3 F g'') (I3 F S) (Q9 F (Ix F .zero y (adjComp1 .zero .zero y L (adjComp1 .zero .zero .zero 1 M))) (Q9 F (Qm F W) (Ix F x .zero R)))).symm;have B:HEq (K.vcomp3 (I3 F g'') (I3 F S)) (I3 F (adjVcomp2 g'' S)):=(by rw[ZW H];exact QB rfl rfl (Ze (ZF F g'' S).symm));exact Zt A (Qd rfl rfl rfl (Ze (ZF F g'' S).symm) (Ze (ZF F g'' S).symm) Zr Zr B Zr)
 have v2:adjComp1 x .zero y (adjComp1 .zero .zero y L (adjComp1 .zero .zero .zero 1 M))
     (adjComp1 x .zero .zero 2 R)=m+1:=by
   rw[e];exact Qv x y m q b.hp_lt b.hp_bot b.hp_top
 have v3:Qq v2 rfl (adjVcomp2 g'' S)=Rg α q b:=by
   apply Q0;intro j;have v4:=Qi v2 rfl (adjVcomp2 g'' S) j ⟨j.1,by rw[v2];exact j.2⟩ rfl;rw[v4];dsimp only[adjVcomp2,g'']
   have v5:=Qi U.symm rfl g (S.1 ⟨j.1,by rw[v2];exact j.2⟩)
     ⟨(S.1 ⟨j.1,by rw[v2];exact j.2⟩).1,by rw[← U];exact(S.1 _).2⟩ rfl
   rw[v5]
   have v6:(S.1 ⟨j.1,by rw[v2];exact j.2⟩).1 =
       if j.1<p then j.1
       else if j.1=p then p+(f₁.toFun ⟨0,by dsimp[ordSize];omega⟩).1
       else j.1+1:=by
     have v7:ordSize .zero y L=p:=RC y p c;have v8:ordSize .zero .zero 1=1:=rfl;have v9:ordSize .zero .zero 2=2:=rfl;have va:ordSize .zero .zero M=q-p-1:=rfl;have vb:ordSize .zero y (adjComp1 .zero .zero y L (adjComp1 .zero .zero .zero 1 M))=q:=(by rw[e];exact RC y q b.hp_bot);have vc:ordSize .zero y (adjComp1 .zero .zero y L (adjComp1 .zero .zero .zero 2 M))=q+1:=(by cases y<;>dsimp only[ordSize,adjComp1,L,M,QR] at c ⊢;{omega};{have:=c rfl;omega});dsimp only[S,f,adjHcomp2,Qo,adjLData,Zx];by_cases vd:j.1<q
     · have vd':j.1<ordSize .zero y (adjComp1 .zero .zero y L (adjComp1 .zero .zero .zero 1 M)):=by
         rw[vb];exact vd
       rw[dp vd'];dsimp only;by_cases ve:j.1<p
       · have ve':j.1<ordSize .zero y L:=by rw[v7];exact ve
         rw[ZH ve',ZJ ve]
       · have ve':¬ (j.1<ordSize .zero y L):=by rw[v7];exact ve
         rw[dn ve',ig ve];dsimp only;by_cases vf:j.1=p
         · have h0:j.1-ordSize .zero y L<ordSize .zero .zero 1:=by rw[v7,v8];omega
           rw[ZH h0,ZJ vf]
           have vh:(⟨j.1-ordSize .zero y L,h0⟩:Fin (ordSize .zero .zero 1)) =
               ⟨0,by dsimp[ordSize];omega⟩:=Fx (by dsimp only;rw[v7];omega)
           have vi:=Zc (fun u=>(f₁.1 u).1) vh;dsimp only at vi ⊢;rw[vi,v7]
         · have h0:¬ (j.1-ordSize .zero y L<ordSize .zero .zero 1):=by rw[v7,v8];omega
           rw[ZG h0,ZI vf];dsimp only;rw[v7,v8,v9];omega
     · have vd':¬ (j.1<ordSize .zero y (adjComp1 .zero .zero y L (adjComp1 .zero .zero .zero 1 M))):=by
         rw[vb];exact vd
       rw[ZG vd',ZI (by omega),ZI (by omega)];dsimp only;rw[vb,vc];omega
   have vh:(⟨(S.1 ⟨j.1,by rw[v2];exact j.2⟩).1,by rw[← U];exact(S.1 _).2⟩ :
       Fin (ordSize x y (m+2))) =
       ⟨if j.1<p then j.1
        else if j.1=p then p+(f₁.toFun ⟨0,by dsimp[ordSize];omega⟩).1
        else j.1+1,by
         have hj:=j.2;have hf:=(f₁.toFun ⟨0,by dsimp[ordSize];omega⟩).2
         have hq':=b.hp_lt
         cases x<;>cases y<;>dsimp only[ordSize] at hj hf hq' ⊢<;>split<;>(try split)<;>omega⟩:=
     Fx v6
   rw[vh];exact hg j
 have vj:HEq (I3 F (adjVcomp2 g'' S)) (I3 F (Rg α q b)):=(by have A:=(Qb F v2 rfl (adjVcomp2 g'' S)).symm;have B:HEq (p2 F (Qq v2 rfl (adjVcomp2 g'' S))) (p2 F (Rg α q b)):=(by rw[v3]);exact QB (Zc (p1 F) v2) rfl (Zt A B))
 have vk :
     HEq (Q9 F (Ix F .zero y (adjComp1 .zero .zero y L (adjComp1 .zero .zero .zero 1 M))) (Q9 F (Qm F W) (Ix F x .zero R))) (Ss (Zc (Zy F x y) (Qy x y m q b.hp_lt b.hp_bot b.hp_top)) (Zc (Zy F x y) (Qv x y m q b.hp_lt b.hp_bot b.hp_top)) (Qb F (Qy x y m q b.hp_lt b.hp_bot b.hp_top) (Qv x y m q b.hp_lt b.hp_bot b.hp_top) _).symm (Qb F (Qy x y m q b.hp_lt b.hp_bot b.hp_top) (Qv x y m q b.hp_lt b.hp_bot b.hp_top) _).symm (Q9 F (Ix F .zero y d) (Q9 F (Qm F W) (Ix F x .zero R)))):=by
   have A:∀{l₁ l₂:Nat} (hl:l₁=l₂),
       HEq (Q9 F (Ix F .zero y l₁) (Q9 F (Qm F W) (Ix F x .zero R))) (Q9 F (Ix F .zero y l₂) (Q9 F (Qm F W) (Ix F x .zero R))):=by
     intro l₁ l₂ hl;cases hl;exact Zr
   exact Zt (A e) (SN _ _ _ _ _).symm
 have vl:=Rp F (Rn α q b) (Rt α q b) (I3 F (Rg α q b)) (Ss (Zc (Zy F x y) (Qy x y m q b.hp_lt b.hp_bot b.hp_top)) (Zc (Zy F x y) (Qv x y m q b.hp_lt b.hp_bot b.hp_top)) (Qb F (Qy x y m q b.hp_lt b.hp_bot b.hp_top) (Qv x y m q b.hp_lt b.hp_bot b.hp_top) _).symm (Qb F (Qy x y m q b.hp_lt b.hp_bot b.hp_top) (Qv x y m q b.hp_lt b.hp_bot b.hp_top) _).symm (Q9 F (Ix F .zero y d) (Q9 F (Qm F W) (Ix F x .zero R))))
 have vm:Zy F x y (adjComp1 x .zero y (adjComp1 .zero .zero y L (adjComp1 .zero .zero .zero 1 M)) (adjComp1 x .zero .zero 1 R)) =
     Zy F x y m:=Zc (Zy F x y) (by rw[e];exact Qy x y m q b.hp_lt b.hp_bot b.hp_top)
 have vn:=Zc (Zy F x y) v2;have vo:HEq (p2 F g') (p2 F g''):=Zt (Qb F _ rfl g) (Qb F _ rfl g).symm;have vp:HEq (p2 F (adjVcomp2 g'' S)) (p2 F (Rg α q b)):=(by have A:=(Qb F v2 rfl (adjVcomp2 g'' S)).symm;have B:HEq (p2 F (Qq v2 rfl (adjVcomp2 g'' S))) (p2 F (Rg α q b)):=(by rw[v3]);exact Zt A B)
 have vq:∀(u:Zh .zero .zero 1 2),
     HEq (p2 F (adjHcomp2 (Zx .zero y (adjComp1 .zero .zero y L (adjComp1 .zero .zero .zero 1 M))) (adjHcomp2 u (Zx x .zero R)))) (p2 F (Qq (Qy x y m q b.hp_lt b.hp_bot b.hp_top) (Qv x y m q b.hp_lt b.hp_bot b.hp_top) (adjHcomp2 (Zx .zero y d) (adjHcomp2 u (Zx x .zero R))))):=fun u=>by
   have A:∀{l₁ l₂:Nat} (hl:l₁=l₂),
       HEq (p2 F (adjHcomp2 (Zx .zero y l₁) (adjHcomp2 u (Zx x .zero R))))
           (p2 F (adjHcomp2 (Zx .zero y l₂) (adjHcomp2 u (Zx x .zero R)))):=by
     intro l₁ l₂ hl;cases hl;exact Zr
   exact Zt (A e) (Qb F _ _ _).symm
 have vr:∀(u:Zh .zero .zero 1 2),
     HEq (p2 F (adjHcomp2 (Zx .zero y L) (adjHcomp2 f₁ (adjHcomp2 (Zx .zero .zero M) (adjHcomp2 u (Zx x .zero R)))))) (K.vcomp2 (p2 F S) (p2 F (adjHcomp2 (Zx .zero y (adjComp1 .zero .zero y L (adjComp1 .zero .zero .zero 1 M))) (adjHcomp2 u (Zx x .zero R))))):=fun u=>by
   have vs:Zy F x .zero (adjComp1 x .zero .zero M (adjComp1 x .zero .zero 1 R)) =
       K.comp1 (Zy F .zero .zero M) (K.comp1 (Zy F .zero .zero 1) (Zy F x .zero R)):=by
     rw[Q8,Q8]
   have vt:Zy F x .zero (adjComp1 x .zero .zero M (adjComp1 x .zero .zero 2 R)) =
       K.comp1 (Zy F .zero .zero M) (K.comp1 (Zy F .zero .zero 2) (Zy F x .zero R)):=by
     rw[Q8,Q8]
   have vu:Zy F x .zero (adjComp1 x .zero .zero 1 (adjComp1 x .zero .zero M (adjComp1 x .zero .zero 1 R))) =
       K.comp1 (Zy F .zero .zero 1) (K.comp1 (Zy F .zero .zero M) (K.comp1 (Zy F .zero .zero 1) (Zy F x .zero R))):=by
     rw[Q8,Q8,Q8]
   have vv:Zy F x .zero (adjComp1 x .zero .zero 2 (adjComp1 x .zero .zero M (adjComp1 x .zero .zero 2 R))) =
       K.comp1 (Zy F .zero .zero 2) (K.comp1 (Zy F .zero .zero M) (K.comp1 (Zy F .zero .zero 2) (Zy F x .zero R))):=by
     rw[Q8,Q8,Q8]
   have T:=Zt (ZE F (Zx .zero .zero M) (adjHcomp2 u (Zx x .zero R))) (Q4 rfl rfl (Q8 F (x:=x) (y:=.zero) (z:=.zero) 1 R) (Q8 F (x:=x) (y:=.zero) (z:=.zero) 2 R) Zr (ZE F u (Zx x .zero R)));have P:=Zt (ZE F f₁ (adjHcomp2 (Zx .zero .zero M) (adjHcomp2 u (Zx x .zero R)))) (Q4 rfl rfl vs vt Zr T);have ha:=Zt (ZE F (Zx .zero y L) (adjHcomp2 f₁ (adjHcomp2 (Zx .zero .zero M) (adjHcomp2 u (Zx x .zero R))))) (Q4 rfl rfl vu vv Zr P);have vx:=Q4 rfl rfl (ZD H _ _ _).symm (ZD H _ _ _).symm (Zr:HEq (Px F .zero y L) (Px F .zero y L)) (ZN H (p2 F f₁) (Px F .zero .zero M) (K.hcomp2 (p2 F u) (Px F x .zero R))).symm;have vy:=(ZN H (Px F .zero y L) (K.hcomp2 (p2 F f₁) (Px F .zero .zero M)) (K.hcomp2 (p2 F u) (Px F x .zero R))).symm
   have vz:=Q4 k l (Q8 F (x:=x) (y:=.zero) (z:=.zero) 1 R).symm (Q8 F (x:=x) (y:=.zero) (z:=.zero) 2 R).symm
     o (ZE F u (Zx x .zero R)).symm
   have vA:=Q4 rfl rfl rfl rfl I (N u);have vB:=Ze (ZO H (p2 F f) (Px F .zero y (adjComp1 .zero .zero y L (adjComp1 .zero .zero .zero 1 M))) (Px F x .zero (adjComp1 x .zero .zero 2 R)) (p2 F (adjHcomp2 u (Zx x .zero R))));have vC:=QE (Q8 F (x:=x) (y:=.zero) (z:=y) (adjComp1 .zero .zero y L (adjComp1 .zero .zero .zero 1 M)) (adjComp1 x .zero .zero 1 R)).symm (Q8 F (x:=x) (y:=.zero) (z:=y) (adjComp1 .zero .zero y L (adjComp1 .zero .zero .zero 1 M)) (adjComp1 x .zero .zero 2 R)).symm (Q8 F (x:=x) (y:=.zero) (z:=y) (adjComp1 .zero .zero y L (adjComp1 .zero .zero .zero 2 M)) (adjComp1 x .zero .zero 2 R)).symm (ZE F f (Zx x .zero (adjComp1 x .zero .zero 2 R))).symm (ZE F (Zx .zero y (adjComp1 .zero .zero y L (adjComp1 .zero .zero .zero 1 M))) (adjHcomp2 u (Zx x .zero R))).symm;exact Zt ha (Zt vx (Zt vy (Zt vz (Zt vA (Zt vB vC)))))
 have vD:Zy F x y (adjComp1 x .zero y L (adjComp1 x .zero .zero 1 (adjComp1 x .zero .zero M (adjComp1 x .zero .zero 1 R))))=Zy F x y (adjComp1 x .zero y (adjComp1 .zero .zero y L (adjComp1 .zero .zero .zero 1 M)) (adjComp1 x .zero .zero 1 R)):=
   Zc (Zy F x y) (by rw[SI x y m p q a b.hp_lt c b.hp_top,e,Qy x y m q b.hp_lt b.hp_bot b.hp_top])
 have vE:Zy F x y (adjComp1 x .zero y L (adjComp1 x .zero .zero 2 (adjComp1 x .zero .zero M (adjComp1 x .zero .zero 2 R))))=Zy F x y (adjComp1 x .zero y (adjComp1 .zero .zero y L (adjComp1 .zero .zero .zero 2 M)) (adjComp1 x .zero .zero 2 R)):=
   Zc (Zy F x y) (by rw[Rv x y m p q a b.hp_lt c b.hp_top,U])
 exact Zt (Qd vD vE rfl vo vo (vr Q1) (vr Q2) v0 (Zt i (Zt r O))) (Zt v1 (Zt (Qd vm vn rfl vp vp (vq Q1) (vq Q2) vj vk) vl.symm))
lemma Rf {x z:Zo}{m₁ n₁ m₂ n₂:Nat}(β:Zh .zero z m₂ n₂)(α:Zh x .zero m₁ n₁)(j:Fin (ordSize x z (adjComp1 x .zero z m₂ m₁)))(h:j.1<ordSize .zero z m₂ := by rw[v0];exact e):((adjHcomp2 β α).1 j).1=(β.1 ⟨j.1,h⟩).1:=by dsimp only[adjHcomp2];rw[dp h]
lemma Rb {x z:Zo}{m₁ n₁ m₂ n₂:Nat}(β:Zh .zero z m₂ n₂)(α:Zh x .zero m₁ n₁)(j:Fin (ordSize x z (adjComp1 x .zero z m₂ m₁)))(h:¬ (j.1<ordSize .zero z m₂) := by rw[v0];exact e):((adjHcomp2 β α).1 j).1=ordSize .zero z n₂+(α.1 ⟨j.1-ordSize .zero z m₂,by have:=j.2;cases x<;>cases z<;>dsimp[ordSize,adjComp1] at this h ⊢<;>omega⟩).1:=by dsimp only[adjHcomp2];rw[dn h]
lemma Su {x y:Zo}{m n:Nat}(α:Zh x y m n)(p:Nat)(hc:QW α p)(j:Fin (ordSize x y m))(hj:j.1=p):((Q5 α p hc).1 j).1=(α.1 ⟨p,hc.hp_lt⟩).1+1:=by dsimp only[Q5];rw[ip hj]
lemma R3 {x y:Zo}{m n:Nat}(α:Zh x y m n)(p:Nat)(hc:QW α p)(j:Fin (ordSize x y m))(hj:j.1≠p := by omega):((Q5 α p hc).1 j).1=(α.1 j).1:=by dsimp only[Q5];rw[ig hj]
lemma Uj {x y:Zo}(L M R p q:Nat)(a:ordSize .zero y L=p)(b:ordSize .zero .zero M=q-p-1)(c:p<q)(u₁ u₂:Zh .zero .zero 1 2)(j:Fin (ordSize x y (adjComp1 x .zero y L (adjComp1 x .zero .zero 1 (adjComp1 x .zero .zero M (adjComp1 x .zero .zero 1 R)))))):((adjHcomp2 (Zx .zero y L) (adjHcomp2 u₁ (adjHcomp2 (Zx .zero .zero M) (adjHcomp2 u₂ (Zx x .zero R))))).1 j).1=if j.1<p then j.1 else if j.1=p then p+(u₁.toFun ⟨0,by dsimp[ordSize];omega⟩).1 else if j.1<q then j.1+1 else if j.1=q then q+1+(u₂.toFun ⟨0,by dsimp[ordSize];omega⟩).1 else j.1+2:=by
 have d:ordSize .zero .zero 1=1:=rfl;have e:ordSize .zero .zero 2=2:=rfl;by_cases f:j.1<p
 · rw[Rf _ _ j (by rw[a];exact f),ZJ f];rfl
 · rw[Rb _ _ j (by rw[a];exact f),ZI f]
   by_cases g:j.1=p
   · have h:j.1-ordSize .zero y L<ordSize .zero .zero 1:=by rw[a,d];omega
     rw[Rf _ _ _ h,ZJ g]
     have i:(⟨j.1-ordSize .zero y L,h⟩:Fin (ordSize .zero .zero 1))=⟨0,by dsimp[ordSize];omega⟩:=
      Fx (by dsimp only;rw[a];omega)
     rw[Zc (fun u=>(u₁.1 u).1) i];omega
   · have k:¬ (j.1-ordSize .zero y L<ordSize .zero .zero 1):=by rw[a,d];omega
     rw[Rb _ _ _ k,ZI g];by_cases l:j.1<q
     · have m:j.1-ordSize .zero y L-ordSize .zero .zero 1<ordSize .zero .zero M:=by
        rw[a,d,b];omega
       rw[Rf _ _ _ m,ip l];dsimp only[adjLData,Qo,Zx];omega
     · have n:¬ (j.1-ordSize .zero y L-ordSize .zero .zero 1<ordSize .zero .zero M):=by
        rw[a,d,b];omega
       rw[Rb _ _ _ n,ZI l];by_cases o:j.1=q
       · have r:j.1-ordSize .zero y L-ordSize .zero .zero 1-ordSize .zero .zero M<ordSize .zero .zero 1:=by
          rw[a,d,b];omega
         rw[Rf _ _ _ r,ZJ o]
         have i:(⟨j.1-ordSize .zero y L-ordSize .zero .zero 1-ordSize .zero .zero M,r⟩ :
           Fin (ordSize .zero .zero 1))=⟨0,by dsimp[ordSize];omega⟩:=
          Fx (by dsimp only;rw[a,d,b];omega)
         rw[Zc (fun u=>(u₂.1 u).1) i];omega
       · have s:¬ (j.1-ordSize .zero y L-ordSize .zero .zero 1-ordSize .zero .zero M<ordSize .zero .zero 1):=by
          rw[a,d,b];omega
         rw[Rb _ _ _ s,ig o];dsimp only[adjLData,Qo,Zx];omega
lemma S3 {K:Z3} (F:ZA K) {x y:Zo} {m n:Nat} (α:Zh x y m n) (p q:Nat) (a:p<q) (b:QW α p) (c:QW α q) (u₁ u₂:Zh .zero .zero 1 2) (β:Zh x y m n) (hβ:∀ j:Fin (ordSize x y m),((Tz α p q a b c).1 ⟨if j.1<p then j.1 else if j.1=p then p+(u₁.toFun ⟨0,by dsimp[ordSize];omega⟩).1 else if j.1<q then j.1+1 else if j.1=q then q+1+(u₂.toFun ⟨0,by dsimp[ordSize];omega⟩).1 else j.1+2,by have hj:=j.2;have h1:=(u₁.toFun ⟨0,by dsimp[ordSize];omega⟩).2;have h2:=(u₂.toFun ⟨0,by dsimp[ordSize];omega⟩).2;have hqp:=c.hp_lt;have hpp:=b.hp_lt;cases x<;>cases y<;>dsimp[ordSize] at hj h1 h2 hqp hpp ⊢<;>split<;>(try omega)<;>split<;>(try omega)<;>split<;>(try omega)<;>split<;>omega⟩).1=(β.1 j).1) :
  HEq (K.vcomp2 (p2 F (Qq (Rv x y m p q a c.hp_lt b.hp_bot c.hp_top).symm rfl (Tz α p q a b c))) (p2 F (adjHcomp2 (Zx .zero y (QR y p)) (adjHcomp2 u₁ (adjHcomp2 (Zx .zero .zero (q-p-1)) (adjHcomp2 u₂ (Zx x .zero (QP x y m q))))))))
   (p2 F β):=by
 let L:=QR y p;let M:=q-p-1;let R:=QP x y m q;let g:=Tz α p q a b c;let g':=Qq (Rv x y m p q a c.hp_lt b.hp_bot c.hp_top).symm rfl g;have d:=SI x y m p q a c.hp_lt b.hp_bot c.hp_top;have h1:=(ZF F g' (adjHcomp2 (Zx .zero y L) (adjHcomp2 u₁ (adjHcomp2 (Zx .zero .zero M) (adjHcomp2 u₂ (Zx x .zero R)))))).symm;have h2:=Zt (Ze h1) (Qb F d rfl (adjVcomp2 g' (adjHcomp2 (Zx .zero y L) (adjHcomp2 u₁ (adjHcomp2 (Zx .zero .zero M) (adjHcomp2 u₂ (Zx x .zero R))))))).symm
 have e:Qq d rfl (adjVcomp2 g' (adjHcomp2 (Zx .zero y L) (adjHcomp2 u₁ (adjHcomp2 (Zx .zero .zero M) (adjHcomp2 u₂ (Zx x .zero R))))))=β:=by
  apply Q0;intro j;have f:ordSize .zero y L=p:=by cases y<;>dsimp only[ordSize,L,QR]<;>(try have:=b.hp_bot rfl)<;>omega
  have h:ordSize .zero .zero M=q-p-1:=rfl;let S:=adjHcomp2 (Zx .zero y L) (adjHcomp2 u₁ (adjHcomp2 (Zx .zero .zero M) (adjHcomp2 u₂ (Zx x .zero R))));change ((Qq d rfl (adjVcomp2 g' S)).1 j).1=(β.1 j).1;rw[Qi d rfl (adjVcomp2 g' S) j ⟨j.1,by rw[d];exact j.2⟩ rfl];dsimp only[adjVcomp2]
  have i:=Uj (x:=x) (y:=y) L M R p q f h a u₁ u₂
   ⟨j.1,by rw[d];exact j.2⟩
  have k:S.1 ⟨j.1,by rw[d];exact j.2⟩ =
    ⟨if j.1<p then j.1
    else if j.1=p then p+(u₁.toFun ⟨0,by dsimp[ordSize];omega⟩).1
    else if j.1<q then j.1+1
    else if j.1=q then q+1+(u₂.toFun ⟨0,by dsimp[ordSize];omega⟩).1
    else j.1+2,by rw[← i];exact(S.1 _).2⟩:=Fx i
  rw[Zc (fun u=>(g'.1 u).1) k];dsimp only[g'];exact(Qi (Rv x y m p q a c.hp_lt b.hp_bot c.hp_top).symm rfl g _ _ rfl).trans (hβ j)
 exact Zt h2 (by rw[e])
lemma Uv {K:Z3}(H:Zi K)(F:ZA K)(W:QN F){x y:Zo}{m n:Nat}(α:Zh x y m n)(p q:Nat)(a:p<q)(b:QW α p)(c:QW α q)(c':QW (Q5 α p b) q)(b':QW (Q5 α q c) p):HEq (K.mcomp3 (Rr F W (Q5 α p b) q c') (Rr F W α p b)) (K.mcomp3 (Rr F W (Q5 α q c) p b') (Rr F W α q c)):=by
 let L:=QR y p;let M:=q-p-1;let R:=QP x y m q;let g:=Tz α p q a b c;let g':=Qq (Rv x y m p q a c.hp_lt b.hp_bot c.hp_top).symm rfl g;let f:=Ix F .zero y L;let h:=Ix F .zero .zero M;let l:=Ix F x .zero R;let D:=Qm F W;let o:=I3 F Q1;let r:=I3 F Q2
 have s :
   K.mcomp3 (H3 f (H3 r (H3 h (H3 D l)))) (H3 f (H3 D (H3 h (H3 o l)))) =
   K.mcomp3 (H3 f (H3 D (H3 h (H3 r l))))
    (H3 f (H3 o (H3 h (H3 D l)))):=by
  rw[← H.hcomp3_mcomp3,← H.hcomp3_mcomp3,← H.hcomp3_mcomp3,← H.hcomp3_mcomp3];rw[← H.hcomp3_mcomp3,← H.hcomp3_mcomp3,← H.hcomp3_mcomp3,← H.hcomp3_mcomp3];rw[ZT H,ZT H,ZT H,ZT H,ZZ H]
 have v:∀{f₁ f₂ f₃ f₄:Zh .zero .zero 1 2} (t₁:M3 F f₁ f₂) (t₂:M3 F f₃ f₄),
   HEq (Q9 F f (Q9 F t₁ (Q9 F h (Q9 F t₂ l)))) (H3 f (H3 t₁ (H3 h (H3 t₂ l)))):=
  fun t₁ t₂=>SZ F f t₁ h t₂ l
 have w:Zy F x y (adjComp1 x .zero y L (adjComp1 x .zero .zero 1 (adjComp1 x .zero .zero M (adjComp1 x .zero .zero 1 R)))) =
   K.comp1 (Zy F .zero y L) (K.comp1 (Zy F .zero .zero 1) (K.comp1 (Zy F .zero .zero M) (K.comp1 (Zy F .zero .zero 1) (Zy F x .zero R)))):=by
  rw[Q8,Q8,Q8,Q8]
 have A:Zy F x y (adjComp1 x .zero y L (adjComp1 x .zero .zero 2 (adjComp1 x .zero .zero M (adjComp1 x .zero .zero 2 R)))) =
   K.comp1 (Zy F .zero y L) (K.comp1 (Zy F .zero .zero 2) (K.comp1 (Zy F .zero .zero M) (K.comp1 (Zy F .zero .zero 2) (Zy F x .zero R)))):=by
  rw[Q8,Q8,Q8,Q8]
 have B:∀(u₁ u₂:Zh .zero .zero 1 2),
   HEq (p2 F (adjHcomp2 (Zx .zero y L) (adjHcomp2 u₁ (adjHcomp2 (Zx .zero .zero M) (adjHcomp2 u₂ (Zx x .zero R)))))) (K.hcomp2 (Px F .zero y L) (K.hcomp2 (p2 F u₁) (K.hcomp2 (Px F .zero .zero M) (K.hcomp2 (p2 F u₂) (Px F x .zero R))))):=fun u₁ u₂=>by
  have C:Zy F x .zero (adjComp1 x .zero .zero M (adjComp1 x .zero .zero 1 R)) =
    K.comp1 (Zy F .zero .zero M) (K.comp1 (Zy F .zero .zero 1) (Zy F x .zero R)):=by
   rw[Q8,Q8]
  have E:Zy F x .zero (adjComp1 x .zero .zero M (adjComp1 x .zero .zero 2 R)) =
    K.comp1 (Zy F .zero .zero M) (K.comp1 (Zy F .zero .zero 2) (Zy F x .zero R)):=by
   rw[Q8,Q8]
  have G:Zy F x .zero (adjComp1 x .zero .zero 1 (adjComp1 x .zero .zero M (adjComp1 x .zero .zero 1 R))) =
    K.comp1 (Zy F .zero .zero 1) (K.comp1 (Zy F .zero .zero M) (K.comp1 (Zy F .zero .zero 1) (Zy F x .zero R))):=by
   rw[Q8,Q8,Q8]
  have I:Zy F x .zero (adjComp1 x .zero .zero 2 (adjComp1 x .zero .zero M (adjComp1 x .zero .zero 2 R))) =
    K.comp1 (Zy F .zero .zero 2) (K.comp1 (Zy F .zero .zero M) (K.comp1 (Zy F .zero .zero 2) (Zy F x .zero R))):=by
   rw[Q8,Q8,Q8]
  have J:=Zt (ZE F (Zx .zero .zero M) (adjHcomp2 u₂ (Zx x .zero R))) (Q4 rfl rfl (Q8 F (x:=x) (y:=.zero) (z:=.zero) 1 R) (Q8 F (x:=x) (y:=.zero) (z:=.zero) 2 R) Zr (ZE F u₂ (Zx x .zero R)));have N:=Zt (ZE F u₁ (adjHcomp2 (Zx .zero .zero M) (adjHcomp2 u₂ (Zx x .zero R)))) (Q4 rfl rfl C E Zr J);exact Zt (ZE F (Zx .zero y L) (adjHcomp2 u₁ (adjHcomp2 (Zx .zero .zero M) (adjHcomp2 u₂ (Zx x .zero R))))) (Q4 rfl rfl G I Zr N)
 have O :
   K.mcomp3 (Q9 F f (Q9 F r (Q9 F h (Q9 F D l)))) (Q9 F f (Q9 F D (Q9 F h (Q9 F o l)))) =
   K.mcomp3 (Q9 F f (Q9 F D (Q9 F h (Q9 F r l))))
    (Q9 F f (Q9 F o (Q9 F h (Q9 F D l)))):=by
  have P:=Ri w A (B Q1 Q1) (B Q2 Q1) (B Q2 Q2) (v r D) (v D o);have S:=Ri w A (B Q1 Q1) (B Q1 Q2) (B Q2 Q2) (v D r) (v o D);exact Zq (Zt P (Zt (Ze s) S.symm))
 have T :
   K.mcomp3 (V3 (I3 F g') (Q9 F f (Q9 F r (Q9 F h (Q9 F D l))))) (V3 (I3 F g') (Q9 F f (Q9 F D (Q9 F h (Q9 F o l))))) =
   K.mcomp3 (V3 (I3 F g') (Q9 F f (Q9 F D (Q9 F h (Q9 F r l)))))
    (V3 (I3 F g') (Q9 F f (Q9 F o (Q9 F h (Q9 F D l))))):=by
  rw[← Z0 H,← Z0 H,ZT H,O]
 have U:ordSize x y (m+2)=ordSize x y m+2:=(by cases x<;>cases y<;>rfl)
 have V:∀(k:Fin (ordSize x y (m+2))) (t:Nat) (_ht:k.1=t),(g.1 k).1 =
    if h1:t<p then (α.1 ⟨t,by have:=b.hp_lt;omega⟩).1
    else if h2:t=p then (α.1 ⟨p,b.hp_lt⟩).1
    else if N:t=p+1 then (α.1 ⟨p,b.hp_lt⟩).1+1
    else if J:t≤q then (α.1 ⟨t-1,by have:=c.hp_lt;omega⟩).1
    else if h5:t=q+1 then (α.1 ⟨q,c.hp_lt⟩).1
    else if h6:t=q+2 then (α.1 ⟨q,c.hp_lt⟩).1+1
    else (α.1 ⟨t-2,by have:=k.2;omega⟩).1:=by
  intro ⟨k,hk⟩ t ht;subst ht;dsimp only[g,Tz,RW];split<;>(try split)<;>(try split)<;>(try split)<;>(try split)<;>(try split)<;>rfl
 have X:(Q1.toFun ⟨0,by dsimp[ordSize];omega⟩).1=0:=rfl
 have Y:(Q2.toFun ⟨0,by dsimp[ordSize];omega⟩).1=1:=rfl
 have v0:HEq (V3 (I3 F g') (Q9 F f (Q9 F D (Q9 F h (Q9 F o l)))))
        (Rr F W α p b):=by
  refine Tq H F W α p q a b c.hp_lt c.hp_top Q1 g (fun j=>?_);dsimp only[Rg];by_cases h1:j.1<p
  · rw[V _ j.1 (by dsimp only;rw[ip (by omega)]),dp h1,dp h1]
  · by_cases h2:j.1=p
    · rw[V _ j.1 (by dsimp only;rw[ip (by omega)]),dn h1,dp h2,dn h1,dp h2]
    · by_cases N:j.1=p+1
      · rw[V _ j.1 (by dsimp only;rw[ip (by omega)]),dn h1,dn h2,dp N,
          ZG h1,ZG h2,ZH N]
      · by_cases J:j.1≤q
        · rw[V _ j.1 (by dsimp only;rw[ip (by omega)]),dn h1,dn h2,dn N,dp J,
            ZG h1,ZG h2,ZG N]
        · by_cases h5:j.1=q+1
          · rw[V _ (q+1) (by dsimp only;rw[ig (by omega),ip h5,X]),
              ZG (by omega),ZG (by omega),ZG (by omega),ZG (by omega),ZH rfl,
              ZG h1,ZG h2,ZG N]
            exact Zc (fun u=>(α.toFun u).1) (Fx (by dsimp only;omega))
          · rw[V _ (j.1+1) (by dsimp only;rw[ig (by omega),ig h5]),
              ZG (by omega),ZG (by omega),ZG (by omega),ZG (by omega),
              ZG (by omega),ZG (by omega),ZG h1,ZG h2,ZG N]
            exact Zc (fun u=>(α.toFun u).1) (Fx (by dsimp only;omega))
 have v4:HEq (V3 (I3 F g') (Q9 F f (Q9 F r (Q9 F h (Q9 F D l)))))
        (Rr F W (Q5 α p b) q c'):=by
  refine Tk H F W (Q5 α p b) p q a c' b.hp_bot Q2 g (fun j=>?_);dsimp only[Rg,Q5];by_cases h1:j.1<p
  · rw[V _ j.1 (by dsimp only;rw[ip h1]),dp h1,dp (by omega)];split<;>omega
  · by_cases h2:j.1=p
    · rw[V _ (p+1) (by dsimp only;rw[ig h1,ip h2,Y]),
        ZG (by omega),ZG (by omega),ZH rfl,ZH (by omega)]
      split<;>rfl
    · by_cases N:j.1<q
      · rw[V _ (j.1+1) (by dsimp only;rw[ig h1,ig h2]),
          ZG (by omega),ZG (by omega),ZG (by omega),ZH (by omega),ZH N]
        split<;>first|omega|exact Zc (fun u=>(α.toFun u).1) (Fx (by dsimp only;omega))
      · by_cases J:j.1=q
        · rw[V _ (q+1) (by dsimp only;rw[ig h1,ig h2];omega),
            ZG (by omega),ZG (by omega),ZG (by omega),ZG (by omega),ZH rfl,
            ZG N,ZH J]
          split<;>omega
        · by_cases h5:j.1=q+1
          · rw[V _ (q+2) (by dsimp only;rw[ig h1,ig h2];omega),
              ZG (by omega),ZG (by omega),ZG (by omega),ZG (by omega),
              ZG (by omega),ZH rfl,ZG N,ZG J,ZH h5]
            dsimp only;split<;>omega
          · rw[V _ (j.1+1) (by dsimp only;rw[ig h1,ig h2]),
              ZG (by omega),ZG (by omega),ZG (by omega),ZG (by omega),
              ZG (by omega),ZG (by omega),ZG N,ZG J,ZG h5]
            split<;>first|omega|exact Zc (fun u=>(α.toFun u).1) (Fx (by dsimp only;omega))
 have v5:HEq (V3 (I3 F g') (Q9 F f (Q9 F o (Q9 F h (Q9 F D l)))))
        (Rr F W α q c):=by
  refine Tk H F W α p q a c b.hp_bot Q1 g (fun j=>?_);dsimp only[Rg];by_cases h1:j.1<p
  · rw[V _ j.1 (by dsimp only;rw[ip h1]),dp h1,dp (by omega)]
  · by_cases h2:j.1=p
    · rw[V _ p (by dsimp only;rw[ig h1,ip h2,X];omega),
        ZG (by omega),ZH rfl,ZH (by omega)]
      exact Zc (fun u=>(α.toFun u).1) (Fx (by dsimp only;omega))
    · by_cases N:j.1<q
      · rw[V _ (j.1+1) (by dsimp only;rw[ig h1,ig h2]),
          ZG (by omega),ZG (by omega),ZG (by omega),ZH (by omega),ZH N]
        exact Zc (fun u=>(α.toFun u).1) (Fx (by dsimp only;omega))
      · by_cases J:j.1=q
        · rw[V _ (q+1) (by dsimp only;rw[ig h1,ig h2];omega),
            ZG (by omega),ZG (by omega),ZG (by omega),ZG (by omega),ZH rfl,
            ZG N,ZH J]
        · by_cases h5:j.1=q+1
          · rw[V _ (q+2) (by dsimp only;rw[ig h1,ig h2];omega),
              ZG (by omega),ZG (by omega),ZG (by omega),ZG (by omega),
              ZG (by omega),ZH rfl,ZG N,ZG J,ZH h5]
          · rw[V _ (j.1+1) (by dsimp only;rw[ig h1,ig h2]),
              ZG (by omega),ZG (by omega),ZG (by omega),ZG (by omega),
              ZG (by omega),ZG (by omega),ZG N,ZG J,ZG h5]
            exact Zc (fun u=>(α.toFun u).1) (Fx (by dsimp only;omega))
 have v6:HEq (V3 (I3 F g') (Q9 F f (Q9 F D (Q9 F h (Q9 F r l)))))
        (Rr F W (Q5 α q c) p b'):=by
  refine Tq H F W (Q5 α q c) p q a b' c.hp_lt c.hp_top Q2 g (fun j=>?_);dsimp only[Rg,Q5];by_cases h1:j.1<p
  · rw[V _ j.1 (by dsimp only;rw[ip (by omega)]),dp h1,dp h1];split<;>omega
  · by_cases h2:j.1=p
    · rw[V _ j.1 (by dsimp only;rw[ip (by omega)]),dn h1,dp h2,dn h1,dp h2];split<;>omega
    · by_cases N:j.1=p+1
      · rw[V _ j.1 (by dsimp only;rw[ip (by omega)]),dn h1,dn h2,dp N,
          ZG h1,ZG h2,ZH N]
        dsimp only;split<;>omega
      · by_cases J:j.1≤q
        · rw[V _ j.1 (by dsimp only;rw[ip (by omega)]),dn h1,dn h2,dn N,dp J,
            ZG h1,ZG h2,ZG N]
          split<;>omega
        · by_cases h5:j.1=q+1
          · rw[V _ (q+2) (by dsimp only;rw[ig (by omega),ip h5,Y]),
              ZG (by omega),ZG (by omega),ZG (by omega),ZG (by omega),
              ZG (by omega),ZH rfl,ZG h1,ZG h2,ZG N]
            split<;>first|rfl|omega
          · rw[V _ (j.1+1) (by dsimp only;rw[ig (by omega),ig h5]),
              ZG (by omega),ZG (by omega),ZG (by omega),ZG (by omega),
              ZG (by omega),ZG (by omega),ZG h1,ZG h2,ZG N]
            split<;>first|omega|exact Zc (fun u=>(α.toFun u).1) (Fx (by dsimp only;omega))
 have v7:=SI x y m p q a c.hp_lt b.hp_bot c.hp_top;have v8:=Zc (Zy F x y) v7
 have v9:=S3 F α p q a b c Q1 Q1 α (fun j=>by
  by_cases h1:j.1<p
  · rw[V _ j.1 (by dsimp only;rw[ip h1]),dp h1]
  · by_cases h2:j.1=p
    · rw[V _ p (by dsimp only;rw[ig h1,ip h2,X];omega),dn (by omega),dp rfl];exact Zc (fun u=>(α.1 u).1) (Fx h2.symm)
    · by_cases N:j.1<q
      · rw[V _ (j.1+1) (by dsimp only;rw[ig h1,ig h2,ip N]),
          ZG (by omega),ZG (by omega),ZG (by omega),ZH (by omega)]
        exact Zc (fun u=>(α.toFun u).1) (Fx (by dsimp only;omega))
      · by_cases J:j.1=q
        · rw[V _ (q+1) (by dsimp only;rw[ig h1,ig h2,ig N,ip J,X]),
            ZG (by omega),ZG (by omega),ZG (by omega),ZG (by omega),ZH rfl]
          exact Zc (fun u=>(α.1 u).1) (Fx J.symm)
        · rw[V _ (j.1+2) (by dsimp only;rw[ig h1,ig h2,ig N,ig J]),
            ZG (by omega),ZG (by omega),ZG (by omega),ZG (by omega),ZG (by omega),ZG (by omega)]
          exact Zc (fun u=>(α.toFun u).1) (Fx (by dsimp only;omega)))
 have va:=S3 F α p q a b c Q2 Q1 (Q5 α p b) (fun j=>by
  by_cases h1:j.1<p
  · rw[R3 α p b j,V _ j.1 (by dsimp only;rw[ip h1]),dp h1]
  · by_cases h2:j.1=p
    · rw[Su α p b j h2,V _ (p+1) (by dsimp only;rw[ig h1,ip h2,Y]),
        ZG (by omega),ZG (by omega),ZH rfl]
    · by_cases N:j.1<q
      · rw[R3 α p b j h2,V _ (j.1+1) (by dsimp only;rw[ig h1,ig h2,ip N]),
          ZG (by omega),ZG (by omega),ZG (by omega),ZH (by omega)]
        exact Zc (fun u=>(α.toFun u).1) (Fx (by dsimp only;omega))
      · by_cases J:j.1=q
        · rw[R3 α p b j h2,V _ (q+1) (by dsimp only;rw[ig h1,ig h2,ig N,ip J,X]),
            ZG (by omega),ZG (by omega),ZG (by omega),ZG (by omega),ZH rfl]
          exact Zc (fun u=>(α.1 u).1) (Fx J.symm)
        · rw[R3 α p b j h2,V _ (j.1+2) (by dsimp only;rw[ig h1,ig h2,ig N,ig J]),
            ZG (by omega),ZG (by omega),ZG (by omega),ZG (by omega),ZG (by omega),ZG (by omega)]
          exact Zc (fun u=>(α.toFun u).1) (Fx (by dsimp only;omega)))
 have vb:=S3 F α p q a b c Q1 Q2 (Q5 α q c) (fun j=>by
  by_cases h1:j.1<p
  · rw[R3 α q c j,V _ j.1 (by dsimp only;rw[ip h1]),dp h1]
  · by_cases h2:j.1=p
    · rw[R3 α q c j,V _ p (by dsimp only;rw[ig h1,ip h2,X];omega),
        ZG (by omega),ZH rfl]
      exact Zc (fun u=>(α.1 u).1) (Fx h2.symm)
    · by_cases N:j.1<q
      · rw[R3 α q c j,V _ (j.1+1) (by dsimp only;rw[ig h1,ig h2,ip N]),
          ZG (by omega),ZG (by omega),ZG (by omega),ZH (by omega)]
        exact Zc (fun u=>(α.toFun u).1) (Fx (by dsimp only;omega))
      · by_cases J:j.1=q
        · rw[Su α q c j J,V _ (q+2) (by dsimp only;rw[ig h1,ig h2,ig N,ip J,Y]),
            ZG (by omega),ZG (by omega),ZG (by omega),ZG (by omega),ZG (by omega),ZH rfl]
        · rw[R3 α q c j J,V _ (j.1+2) (by dsimp only;rw[ig h1,ig h2,ig N,ig J]),
            ZG (by omega),ZG (by omega),ZG (by omega),ZG (by omega),ZG (by omega),ZG (by omega)]
          exact Zc (fun u=>(α.toFun u).1) (Fx (by dsimp only;omega)))
 have vc:=S3 F α p q a b c Q2 Q2 (Q5 (Q5 α p b) q c') (fun j=>by
  by_cases h1:j.1<p
  · rw[R3 _ q c' j,R3 α p b j,
      V _ j.1 (by dsimp only;rw[ip h1]),dp h1]
  · by_cases h2:j.1=p
    · rw[R3 _ q c' j,Su α p b j h2,
        V _ (p+1) (by dsimp only;rw[ig h1,ip h2,Y]),
        ZG (by omega),ZG (by omega),ZH rfl]
    · by_cases N:j.1<q
      · rw[R3 _ q c' j,R3 α p b j h2,
          V _ (j.1+1) (by dsimp only;rw[ig h1,ig h2,ip N]),
          ZG (by omega),ZG (by omega),ZG (by omega),ZH (by omega)]
        exact Zc (fun u=>(α.toFun u).1) (Fx (by dsimp only;omega))
      · by_cases J:j.1=q
        · rw[Su _ q c' j J,R3 α p b ⟨q,c'.hp_lt⟩ (by dsimp only;omega),
            V _ (q+2) (by dsimp only;rw[ig h1,ig h2,ig N,ip J,Y]),
            ZG (by omega),ZG (by omega),ZG (by omega),ZG (by omega),ZG (by omega),ZH rfl]
        · rw[R3 _ q c' j J,R3 α p b j h2,
            V _ (j.1+2) (by dsimp only;rw[ig h1,ig h2,ig N,ig J]),
            ZG (by omega),ZG (by omega),ZG (by omega),ZG (by omega),ZG (by omega),ZG (by omega)]
          exact Zc (fun u=>(α.toFun u).1) (Fx (by dsimp only;omega)))
 have vc':HEq (K.vcomp2 (p2 F g') (p2 F (adjHcomp2 (Zx .zero y L) (adjHcomp2 Q2 (adjHcomp2 (Zx .zero .zero M) (adjHcomp2 Q2 (Zx x .zero R)))))))
   (p2 F (Q5 (Q5 α q c) p b')):=by
  have vd:Q5 (Q5 α p b) q c'=Q5 (Q5 α q c) p b':=(by apply Q0;intro i;dsimp only[Q5];by_cases ve:i.1=q<;>by_cases vf:i.1=p;{omega};{rw[ip ve,ig vf,ip ve];dsimp only;rw[ig (by omega)]};{rw[ig ve,ip vf,ip vf];dsimp only;rw[ig (by omega)]};{rw[ZI ve,ZI vf,ZI vf,ZI ve]});exact Zt vc (by rw[vd])
 have vg:=Ri v8 rfl v9 va vc v4 v0;have vh:=Ri v8 rfl v9 vb vc' v6 v5;exact Zt vg.symm (Zt (Ze T) vh)
lemma Uk {x y:Zo}{m n:Nat}(α:Zh x y m n)(p q:Nat)(a:p≠q)(b:QW α p)(c:QW α q)(c':QW (Q5 α p b) q)(b':QW (Q5 α q c) p):Q5 (Q5 α p b) q c'=Q5 (Q5 α q c) p b':=by apply Q0;intro i;dsimp only[Q5];by_cases f:i.1=q<;>by_cases g:i.1=p;{omega};{rw[ip f,ig g,ip f];dsimp only;rw[ig (by omega)]};{rw[ig f,ip g,ip g];dsimp only;rw[ig (by omega)]};{rw[ZI f,ZI g,ZI g,ZI f]}
lemma Uw {K:Z3} (F:ZA K) (W:QN F) {x y:Zo} {m n:Nat} {α₁ α₂ β:Zh x y m n} (hα:α₁=α₂) (θ₁:ZC (A:=x) (B:=y) α₁ β) (θ₂:ZC (A:=x) (B:=y) α₂ β) :
  HEq (Qh F W θ₁) (Qh F W θ₂):=by
 cases hα;cases θ₁;cases θ₂;exact Zr
lemma Tr {K:Z3} (F:ZA K) (W:QN F) {x y:Zo} {m n:Nat} {α β:Zh x y m n} {p₁ p₂:Nat} (hp:p₁=p₂) (hc₁:QW α p₁) (hc₂:QW α p₂) (t₁:ZC (A:=x) (B:=y) (Q5 α p₁ hc₁) β) (t₂:ZC (A:=x) (B:=y) (Q5 α p₂ hc₂) β) :
  K.mcomp3 (Qh F W t₁) (Rr F W α p₁ hc₁) =
   K.mcomp3 (Qh F W t₂) (Rr F W α p₂ hc₂):=by
 cases hp;cases t₁;cases t₂;rfl
lemma Sg {K:Z3} (F:ZA K) (W:QN F) {x y:Zo} {m n:Nat} {α β:Zh x y m n} (θ:ZC (A:=x) (B:=y) α β) (hpos:0<QM α β) :
  let q:=RI (ordSize x y m) (fun i=>(α.1 i).1) (fun i=>(β.1 i).1)
  let hc_q:QW α q:=(QU θ hpos).elim (fun hc _=>hc)
  let hle_q:∀ i,((Q5 α q hc_q).1 i).1≤(β.1 i).1:=(QU θ hpos).elim (fun _ h=>h.1)
  Qh F W θ=K.mcomp3 (Qh F W (⟨hle_q⟩:ZC (A:=x) (B:=y) (Q5 α q hc_q) β))
       (Rr F W α q hc_q):=by
 intro q hc_q hle_q;cases hd:QM α β with
|zero=>omega
|succ k=>
  unfold Qh;rw[RD F W θ rfl hd];change K.mcomp3 (S2 F W k ⟨hle_q⟩ _) (Rr F W α q hc_q)=_;exact Zc (fun z=>K.mcomp3 z _) (RD F W ⟨hle_q⟩ _ rfl)
lemma Sy {K:Z3}(H:Zi K)(F:ZA K)(W:QN F):∀(d:Nat) {x y:Zo} {m n:Nat} {α β:Zh x y m n} (θ:ZC (A:=x) (B:=y) α β) (_:QM α β=d+1) (p:Nat) (hc_p:QW α p) (Y3:ZC (A:=x) (B:=y) (Q5 α p hc_p) β),
   Qh F W θ=K.mcomp3 (Qh F W Y3) (Rr F W α p hc_p):=by
 intro d;induction d with
|zero=>
  intro x y m n α β θ hd p hc_p Y3;have a:(α.1 ⟨p,hc_p.hp_lt⟩).1<(β.1 ⟨p,hc_p.hp_lt⟩).1:=by have b:=Y3.down ⟨p,hc_p.hp_lt⟩;dsimp only[Q5] at b;rw[ip rfl] at b;dsimp only at b;omega
  have c:QM (Q5 α p hc_p) β=0:=by
   have hstep:=SD p hc_p.hp_lt θ.down a
   have e:(fun i:Fin (ordSize x y m)=>((Q5 α p hc_p).1 i).1) =
     (fun i:Fin (ordSize x y m)=>if i.1=p then (α.1 ⟨p,hc_p.hp_lt⟩).1+1 else (α.1 i).1):=by
    funext i;dsimp only[Q5];split<;>rfl
   dsimp only[QM] at hd ⊢;rw[e];omega
  have hβ_eq:Q5 α p hc_p=β:=Q0 ((Rw Y3.down).mp c);have g:0<QM α β:=(by omega);rcases Td θ.down g with ⟨hq_lt,hq_flt,_⟩;let q:=RI (ordSize x y m) (fun i=>(α.1 i).1) (fun i=>(β.1 i).1);change (α.1 ⟨q,hq_lt⟩).1<(β.1 ⟨q,hq_lt⟩).1 at hq_flt;have k:QW α q:=(QU θ g).elim (fun hc _=>hc);have l:∀ i,((Q5 α q k).1 i).1≤(β.1 i).1:=(QU θ g).elim (fun _ h=>h.1);have o:p=q:=(by by_cases e:p=q;{exact e};{have b:(β.1 ⟨q,hq_lt⟩).1=((Q5 α p hc_p).1 ⟨q,hq_lt⟩).1:=Zc (fun f:Zh x y m n=>(f.1 ⟨q,hq_lt⟩).1) hβ_eq.symm;dsimp only[Q5] at b;rw[ZI (fun h=>e h.symm)] at b;omega});have r:=Sg F W θ g;rw[r];exact Tr F W o.symm k hc_p ⟨l⟩ Y3
|succ d ih=>
  intro x y m n α β θ hd p hc_p Y3;have g:0<QM α β:=by omega
  rcases Td θ.down g with ⟨hq_lt,hq_flt,hq_max⟩;let q:=RI (ordSize x y m) (fun i=>(α.1 i).1) (fun i=>(β.1 i).1);change (α.1 ⟨q,hq_lt⟩).1<(β.1 ⟨q,hq_lt⟩).1 at hq_flt;have k:QW α q:=(QU θ g).elim (fun hc _=>hc);have l:∀ i,((Q5 α q k).1 i).1≤(β.1 i).1:=(QU θ g).elim (fun _ h=>h.1);have s:QM (Q5 α q k) β=d+1:=by have h:QM (Q5 α q k) β+1=QM α β:=(QU θ g).elim (fun _ h=>h.2);omega
  have a:(α.1 ⟨p,hc_p.hp_lt⟩).1<(β.1 ⟨p,hc_p.hp_lt⟩).1:=(by have b:=Y3.down ⟨p,hc_p.hp_lt⟩;dsimp only[Q5] at b;rw[ip rfl] at b;dsimp only at b;omega)
  have c:QM (Q5 α p hc_p) β=d+1:=by
   have hstep:=SD p hc_p.hp_lt θ.down a
   have e:(fun i:Fin (ordSize x y m)=>((Q5 α p hc_p).1 i).1) =
     (fun i:Fin (ordSize x y m)=>if i.1=p then (α.1 ⟨p,hc_p.hp_lt⟩).1+1 else (α.1 i).1):=by
    funext i;dsimp only[Q5];split<;>rfl
   dsimp only[QM] at hd ⊢;rw[e];omega
  have r:=Sg F W θ g;rw[r];by_cases o:p=q
  · exact Tr F W o.symm k hc_p ⟨l⟩ Y3
  · have t:p<q:=by
     by_cases u:p<q
     · exact u
     · have v:q<p:=by omega
       have e:=hq_max ⟨p,hc_p.hp_lt⟩ v;omega
    have k':QW (Q5 α p hc_p) q:=⟨k.hp_lt,k.hp_bot,k.hp_top,
     by dsimp only[Q5];rw[ig (by omega)];exact k.hp_val,
     fun j hj=>by
      dsimp only[Q5];rw[ZI (by omega),ZI (by omega)]
      exact k.hp_mono j hj⟩
    have hc_p':QW (Q5 α q k) p:=⟨hc_p.hp_lt,hc_p.hp_bot,hc_p.hp_top,
     by dsimp only[Q5];rw[ig (by omega)];exact hc_p.hp_val,
     fun j hj=>by
      dsimp only[Q5];rw[ZI (by omega)];by_cases w:j.1=q
      · rw[ZJ w];have b:=hc_p.hp_mono ⟨q,k.hp_lt⟩ t;dsimp only;omega
      · rw[ZI w];exact hc_p.hp_mono j hj⟩
    have z:Q5 (Q5 α p hc_p) q k'=Q5 (Q5 α q k) p hc_p':=Uk α p q o hc_p k k' hc_p'
    let θ_pq:ZC (A:=x) (B:=y) (Q5 (Q5 α p hc_p) q k') β:=
     ⟨fun i=>by
      dsimp only[Q5];by_cases C:i.1=q
      · rw[ip C];dsimp only;rw[ig (by omega)];have D:i=⟨q,k.hp_lt⟩:=Fx C;rw[D];omega
      · rw[ZI C];exact Y3.down i⟩
    let θ_qp:ZC (A:=x) (B:=y) (Q5 (Q5 α q k) p hc_p') β:=
     ⟨fun i=>by
      have:=θ_pq.down i
      rw[z] at this;exact this⟩
    have b:=ih (⟨l⟩:ZC (A:=x) (B:=y) (Q5 α q k) β) s p hc_p' θ_qp;have E:=ih Y3 c q k' θ_pq;rw[b,E,Z9 H,Z9 H];have G:=Uv H F W α p q t hc_p k k' hc_p';have I:HEq (Qh F W θ_qp) (Qh F W θ_pq):=Uw F W z.symm θ_qp θ_pq;exact Zq (Ri rfl rfl Zr (by rw[z]) Zr I G.symm)
lemma RM {K:Z3} (H:Zi K) (F:ZA K) (W:QN F) {x y:Zo} {m n:Nat} {α β γ:Zh x y m n} (θ₁:ZC (A:=x) (B:=y) β γ) (θ₂:ZC (A:=x) (B:=y) α β) :
  Qh F W (aM (A:=x) (B:=y) θ₁ θ₂) =
   K.mcomp3 (Qh F W θ₁) (Qh F W θ₂):=by
 suffices h:∀(d:Nat) {α β:Zh x y m n} (θ₁:ZC (A:=x) (B:=y) β γ) (θ₂:ZC (A:=x) (B:=y) α β),
   QM α β=d →
   Qh F W (aM (A:=x) (B:=y) θ₁ θ₂)=K.mcomp3 (Qh F W θ₁) (Qh F W θ₂) from h (QM α β) θ₁ θ₂ rfl
 intro d;induction d with
|zero=>
  intro α β θ₁ θ₂ hd;have hαβ:α=β:=Q0 ((Rw θ₂.down).mp hd);cases hαβ;have a:Qh F W θ₂=I3 F α:=Rm F W α;rw[a,ZZ H];cases θ₁;cases θ₂;rfl
|succ d ih=>
  intro α β θ₁ θ₂ hd;have b:0<QM α β:=by omega
  let p:=RI (ordSize x y m) (fun i=>(α.1 i).1) (fun i=>(β.1 i).1);have c:QW α p:=(QU θ₂ b).elim (fun c _=>c);have e:∀ i,((Q5 α p c).1 i).1≤(β.1 i).1:=(QU θ₂ b).elim (fun _ h=>h.1);have f:QM (Q5 α p c) β=d:=(by have h:QM (Q5 α p c) β+1=QM α β:=(QU θ₂ b).elim (fun _ h=>h.2);omega);let θ₂_rest:ZC (A:=x) (B:=y) (Q5 α p c) β:=⟨e⟩;have g:(α.1 ⟨p,c.hp_lt⟩).1<(γ.1 ⟨p,c.hp_lt⟩).1:=(by have j:=e ⟨p,c.hp_lt⟩;dsimp only[Q5] at j;rw[ip rfl] at j;dsimp only at j;have a:=θ₁.down ⟨p,c.hp_lt⟩;omega)
  have hdist_αγ:QM (Q5 α p c) γ+1=QM α γ:=by
   have hstep:=SD p c.hp_lt (aM (A:=x) (B:=y) θ₁ θ₂).down g
   have k:(fun i:Fin (ordSize x y m)=>((Q5 α p c).1 i).1) =
     (fun i:Fin (ordSize x y m)=>if i.1=p then (α.1 ⟨p,c.hp_lt⟩).1+1 else (α.1 i).1):=by
    funext i;dsimp only[Q5];split<;>rfl
   dsimp only[QM];rw[k];exact hstep
  have j:=Sy H F W (QM (Q5 α p c) γ) (adjLData.mcomp3 (A:=x) (B:=y) θ₁ θ₂) hdist_αγ.symm p c (adjLData.mcomp3 (A:=x) (B:=y) θ₁ θ₂_rest);have a:Qh F W θ₂=K.mcomp3 (Qh F W θ₂_rest) (Rr F W α p c):=(by unfold Qh;rw[RD F W θ₂ rfl hd];dsimp only[S2];rw[RD F W θ₂_rest _ rfl]);rw[j,a,ih θ₁ θ₂_rest f,Z9 H]
def Qt (y z:Zo)(m₁:Nat):Nat:=
 match y with
|.zero=>ordSize .zero z m₁
|.one=>ordSize .one z m₁-1
lemma R7 {x y:Zo}{m n:Nat}(α:Zh x y m n)(p:Nat)(hc:QW α p):∀ i,(α.1 i).1≤((Q5 α p hc).1 i).1:=by intro i;dsimp only[Q5];by_cases h:i.1=p;{rw[ip h];dsimp only;have a:i=⟨p,hc.hp_lt⟩:=Fx h;rw[a];omega};{rw[ZI h]}
lemma RO {K:Z3}(F:ZA K)(W:QN F){x y:Zo}{m n:Nat}(α:Zh x y m n)(p:Nat)(hc:QW α p):let L:=QR y p
  let R:=QP x y m p
  let g':=Qq (Qv x y m p hc.hp_lt hc.hp_bot hc.hp_top).symm rfl (Rg α p hc)
  let S:=Q9 F (Ix F .zero y L) (Q9 F (Qm F W) (Ix F x .zero R))
  HEq (Rr F W α p hc) (V3 (I3 F g') S):=by
 intro L R g' S;have a:=Qy x y m p hc.hp_lt hc.hp_bot hc.hp_top;have b:=Qv x y m p hc.hp_lt hc.hp_bot hc.hp_top;have c:HEq (Rr F W α p hc) (V3 (I3 F (Rg α p hc)) (Ss (Zc (Zy F x y) a) (Zc (Zy F x y) b) (Qb F a b _).symm (Qb F a b _).symm S)):=Rp F (Rn α p hc) (Rt α p hc) _ _
 have d:=Qd (Zc (Zy F x y) a.symm) (Zc (Zy F x y) b.symm)
  rfl (Qb F b.symm rfl (Rg α p hc)).symm (Qb F b.symm rfl (Rg α p hc)).symm (Qb F a b _) (Qb F a b _) (QB (Zc (Zy F x y) b.symm) rfl (Qb F b.symm rfl (Rg α p hc)).symm) (SN (Zc (Zy F x y) a) (Zc (Zy F x y) b) (Qb F a b _).symm (Qb F a b _).symm S)
 exact Zt c d
lemma St {K:Z3} (H:Zi K) (F:ZA K) (W:QN F) {x y:Zo} {m n:Nat} (α β:Zh x y m n) (p:Nat) (hc:QW α p) (hβ:Q5 α p hc=β) (θ:ZC (A:=x) (B:=y) α β) :
  HEq (Qh F W θ) (Rr F W α p hc):=by
 cases hβ
 have a:QM α (Q5 α p hc)=1:=by
  have b:(α.1 ⟨p,hc.hp_lt⟩).1<((Q5 α p hc).1 ⟨p,hc.hp_lt⟩).1:=(by dsimp only[Q5];rw[ip rfl];dsimp only;omega);have hstep:=SD p hc.hp_lt (R7 α p hc) b
  have c:(fun i:Fin (ordSize x y m)=>((Q5 α p hc).1 i).1) =
    (fun i:Fin (ordSize x y m)=>if i.1=p then (α.1 ⟨p,hc.hp_lt⟩).1+1 else (α.1 i).1):=by
   funext i;dsimp only[Q5];split<;>rfl
  dsimp only[QM];rw[← c] at hstep;have d:Sk (ordSize x y m) (fun i=>((Q5 α p hc).1 i).1) (fun i=>((Q5 α p hc).1 i).1)=0:=(Rw (fun _=>nr _)).mpr (fun _=>rfl);omega
 have h:=Sy H F W 0 θ a p hc (a3 (A:=x) (B:=y) (Q5 α p hc));rw[h,Rm,ZT H]
lemma QJ {x y z:Zo}{m₁ n₁ m₂ n₂:Nat}(γ:Zh y z m₁ n₁)(α:Zh x y m₂ n₂)(j:Fin (ordSize x z (adjComp1 x y z m₁ m₂)))(hj:j.1<ordSize y z m₁):((adjHcomp2 γ α).1 j).1=(γ.1 ⟨j.1,hj⟩).1:=by
 cases y with
|zero=>dsimp only[adjHcomp2];rw[dp hj]
|one=>dsimp only[adjHcomp2];rw[dp hj]
lemma QD {x y z:Zo}{m₁ n₁ m₂ n₂:Nat}(γ:Zh y z m₁ n₁)(α:Zh x y m₂ n₂)(j:Fin (ordSize x z (adjComp1 x y z m₁ m₂)))(hj:Qt y z m₁≤j.1 := by dsimp only[p'];omega):((adjHcomp2 γ α).1 j).1=Qt y z n₁+(α.1 ⟨j.1-Qt y z m₁,by have h2:=j.2;cases x<;>cases y<;>cases z<;>dsimp[ordSize,adjComp1,Qt] at h2 hj ⊢<;>omega⟩).1:=by
 cases y with
|zero=>
   dsimp only[adjHcomp2,Qt] at hj ⊢;have a:¬ (j.1<ordSize .zero z m₁):=by omega
   rw[ZG a]
|one=>
   dsimp only[adjHcomp2,Qt] at hj ⊢;by_cases b:j.1<ordSize .one z m₁
   · rw[dp b];dsimp only
     have c:j.1=ordSize .one z m₁-1:=(by omega)
     have d:(⟨j.1,b⟩:Fin (ordSize .one z m₁))=⟨ordSize .one z m₁-1,by cases z<;>dsimp[ordSize]<;>omega⟩:=
       Fx c
     rw[Zc (fun u=>(γ.1 u).1) d,γ.presTop rfl]
     have e:(⟨j.1-(ordSize .one z m₁-1),by
         have h2:=j.2;cases x<;>cases z<;>dsimp[ordSize,adjComp1] at h2 hj ⊢<;>omega⟩ :
         Fin (ordSize x .one m₂))=⟨0,by cases x<;>dsimp[ordSize]<;>omega⟩:=
       Fx (by dsimp only;omega)
     rw[Zc (fun u=>(α.1 u).1) e,α.presBot rfl];omega
   · rw[ZG b]
lemma SP {x y z:Zo}(m₁ m₂:Nat):adjHcomp2 (Zx y z m₁) (Zx x y m₂)=Zx x z (adjComp1 x y z m₁ m₂):=by
 apply Q0;intro j;by_cases a:j.1<ordSize y z m₁
 · rw[QJ _ _ j a];rfl
 · have b:Qt y z m₁≤j.1:=by cases y<;>cases z<;>dsimp[ordSize,Qt] at a ⊢<;>omega
   rw[QD _ _ j b];dsimp only[adjLData,Qo,Zx];omega
lemma Ud {K:Z3}(H:Zi K)(F:ZA K)(W:QN F){x y z:Zo}{m₁ n₁ m₂ n₂:Nat}(γ:Zh y z m₁ n₁)(α:Zh x y m₂ n₂)(p:Nat)(hc:QW α p)(hc':QW (adjHcomp2 γ α) (Qt y z m₁+p)):HEq (H3 (I3 F γ) (Rr F W α p hc)) (Rr F W (adjHcomp2 γ α) (Qt y z m₁+p) hc'):=by
 let p':=Qt y z m₁+p;let L:=QR y p;let R:=QP x y m₂ p;let g:=Rg α p hc;have Y7:=Qy x y m₂ p hc.hp_lt hc.hp_bot hc.hp_top;have Y8:=Qv x y m₂ p hc.hp_lt hc.hp_bot hc.hp_top;let g':Zh x y (adjComp1 x .zero y L (adjComp1 x .zero .zero 2 R)) n₂:=Qq Y8.symm rfl g;let δ:=Qm F W;let b:=Ix F .zero y L;let c:=Ix F x .zero R;let S:=Q9 F b (Q9 F δ c);have hγ_id:adjVcomp2 γ (Zx y z m₁)=γ:=Q0 (fun _=>rfl);have Y9:K.vcomp2 (p2 F γ) (Px F y z m₁)=p2 F γ:=(by have h:=(ZF F γ (Zx y z m₁)).symm;exact h.trans (Zc (p2 F) hγ_id));have hγ_split:HEq (I3 F γ) (V3 (I3 F γ) (Ix F y z m₁)):=Zt (QB rfl rfl (Ze Y9.symm)) (Ze (ZW H (p2 F γ) (Px F y z m₁)).symm)
 have W6:HEq (p2 F α)
     (K.vcomp2 (p2 F g') (p2 F (adjHcomp2 (Zx .zero y L) (adjHcomp2 Q1 (Zx x .zero R))))):=by
   have d:=(ZF F g' (adjHcomp2 (Zx .zero y L) (adjHcomp2 Q1 (Zx x .zero R)))).symm
   have e:HEq (p2 F (adjVcomp2 g' (adjHcomp2 (Zx .zero y L) (adjHcomp2 Q1 (Zx x .zero R)))))
       (p2 F α):=by
     have f:=Qb F Y7 rfl (adjVcomp2 g' (adjHcomp2 (Zx .zero y L) (adjHcomp2 Q1 (Zx x .zero R))));have i:Qq Y7 rfl (adjVcomp2 g' (adjHcomp2 (Zx .zero y L) (adjHcomp2 Q1 (Zx x .zero R))))=α:=(by rw[← Rn α p hc];apply Q0;intro j;rw[Qi Y7 rfl _ j ⟨j.1,by rw[Y7];exact j.2⟩ rfl];dsimp only[adjVcomp2,g',QA];exact Qi Y8.symm rfl g _ _ (Qi Y7 Y8 _ j ⟨j.1,by rw[Y7];exact j.2⟩ rfl).symm);rw[i] at f;exact f.symm
   exact Zt e.symm (Ze d.symm)
 have hv_cod_α:HEq (p2 F (Q5 α p hc))
     (K.vcomp2 (p2 F g') (p2 F (adjHcomp2 (Zx .zero y L) (adjHcomp2 Q2 (Zx x .zero R))))):=by
   have d:=(ZF F g' (adjHcomp2 (Zx .zero y L) (adjHcomp2 Q2 (Zx x .zero R)))).symm
   have e:HEq (p2 F (adjVcomp2 g' (adjHcomp2 (Zx .zero y L) (adjHcomp2 Q2 (Zx x .zero R)))))
       (p2 F (Q5 α p hc)):=by
     have f:=Qb F Y7 rfl (adjVcomp2 g' (adjHcomp2 (Zx .zero y L) (adjHcomp2 Q2 (Zx x .zero R))));have i:Qq Y7 rfl (adjVcomp2 g' (adjHcomp2 (Zx .zero y L) (adjHcomp2 Q2 (Zx x .zero R))))=Q5 α p hc:=(by rw[← Rt α p hc];apply Q0;intro j;rw[Qi Y7 rfl _ j ⟨j.1,by rw[Y7];exact j.2⟩ rfl];dsimp only[adjVcomp2,g',QA];exact Qi Y8.symm rfl g _ _ (Qi Y7 Y8 _ j ⟨j.1,by rw[Y7];exact j.2⟩ rfl).symm);rw[i] at f;exact f.symm
   exact Zt e.symm (Ze d.symm)
 have k:HEq (H3 (I3 F γ) (Rr F W α p hc)) (V3 (H3 (I3 F γ) (I3 F g')) (H3 (Ix F y z m₁) S)):=by
   have l:HEq (H3 (I3 F γ) (Rr F W α p hc)) (H3 (V3 (I3 F γ) (Ix F y z m₁)) (V3 (I3 F g') S)):=Qw rfl rfl (Zc (p1 F) Y7.symm) rfl (Ze Y9.symm) (Ze Y9.symm)
       W6 hv_cod_α hγ_split (RO F W α p hc)
   exact Zt l (ZX H (I3 F γ) (Ix F y z m₁) (I3 F g') S)
 let L':=QR z p';let R':=QP x z (adjComp1 x y z m₁ m₂) p';have m:adjComp1 .zero y z m₁ L=L':=(by cases y<;>cases z<;>dsimp[adjComp1,L,L',QR,p',Qt,ordSize]<;>(try have:=hc.hp_bot rfl)<;>omega);have n:R=R':=(by cases x<;>cases y<;>cases z<;>dsimp[adjComp1,R,R',QP,p',Qt,ordSize]<;>omega);have o:=Qv x z (adjComp1 x y z m₁ m₂) p' hc'.hp_lt hc'.hp_bot hc'.hp_top;let g_big':Zh x z (adjComp1 x .zero z L' (adjComp1 x .zero .zero 2 R')) (adjComp1 x y z n₁ n₂):=Qq o.symm rfl (Rg (adjHcomp2 γ α) p' hc')
 have q:adjComp1 x y z m₁ (adjComp1 x .zero y L (adjComp1 x .zero .zero 2 R)) =
     adjComp1 x .zero z L' (adjComp1 x .zero .zero 2 R'):=by
   have r:=m;have s:=n;cases x<;>cases y<;>cases z<;>dsimp[adjComp1,L,L',R,R',QR,QP,p',Qt,ordSize] at r s ⊢<;>(try have:=hc.hp_bot rfl)<;>omega
 have t:Qq q rfl (adjHcomp2 γ g')=g_big':=by
   apply Q0;intro j;rw[Qi q rfl (adjHcomp2 γ g') j ⟨j.1,by rw[q];exact j.2⟩ rfl];dsimp only[g_big']
   rw[Qi o.symm rfl (Rg (adjHcomp2 γ α) p' hc') j
     ⟨j.1,by rw[← o];exact j.2⟩ rfl]
   dsimp only[Rg];have w:j.1<ordSize x z (adjComp1 x y z m₁ m₂+1):=by rw[← o];exact j.2
   by_cases A:j.1<Qt y z m₁
   · have B:j.1<ordSize y z m₁:=by cases y<;>cases z<;>dsimp[ordSize,Qt] at A ⊢<;>omega
     rw[QJ γ g' _ B,dp (by dsimp only[p'];omega),
         QJ γ α _ B]
   · have C:Qt y z m₁≤j.1:=by omega
     rw[QD γ g' _ C];dsimp only[g'];have D:j.1-Qt y z m₁<ordSize x y (m₂+1):=by cases x<;>cases y<;>cases z<;>dsimp[ordSize,adjComp1,Qt] at w C ⊢<;>omega
     rw[Qi Y8.symm rfl g _ ⟨j.1-Qt y z m₁,D⟩ rfl];dsimp only[g,Rg];by_cases d:j.1<p'
     · rw[dp d,dp (by dsimp only[p'] at d;omega),QD γ α _ C]
     · by_cases e:j.1=p'
       · rw[dn d,dp e,dn (by dsimp only[p'] at e;omega),
             dp (by dsimp only[p'] at e;omega)]
         rw[QD γ α ⟨p',hc'.hp_lt⟩]
         have E:(⟨p'-Qt y z m₁,by
             have:=hc.hp_lt;cases x<;>cases y<;>cases z<;>dsimp[ordSize,adjComp1,p',Qt] at this ⊢<;>omega⟩ :
             Fin (ordSize x y m₂))=⟨p,hc.hp_lt⟩:=Fx (by dsimp only[p'];omega)
         rw[E]
       · by_cases f:j.1=p'+1
         · rw[ZG d,ZG e,ZH f,
               dn (by dsimp only[p'] at f;omega),dn (by dsimp only[p'] at f;omega),
               dp (by dsimp only[p'] at f;omega)]
           dsimp only;have G:=QD γ α ⟨p',hc'.hp_lt⟩
           have E:(⟨p'-Qt y z m₁,by
               have:=hc.hp_lt;cases x<;>cases y<;>cases z<;>dsimp[ordSize,adjComp1,p',Qt] at this ⊢<;>omega⟩ :
               Fin (ordSize x y m₂))=⟨p,hc.hp_lt⟩:=Fx (by dsimp only[p'];omega)
           rw[E] at G;omega
         · rw[ZG d,ZG e,ZG f,
               dn (by dsimp only[p'] at d e f;omega),
               dn (by dsimp only[p'] at d e f;omega),
               dn (by dsimp only[p'] at d e f;omega)]
           have I:j.1-1<ordSize x z (adjComp1 x y z m₁ m₂):=(by cases x<;>cases y<;>cases z<;>dsimp[ordSize,adjComp1] at w ⊢<;>omega);rw[QD γ α ⟨j.1-1,I⟩ (by dsimp only[p'] at d e f ⊢;omega)];exact Zc (fun u=>Qt y z n₁+(α.toFun u).1) (Fx (by dsimp only;omega))
 have J:HEq (H3 (I3 F γ) (I3 F g')) (I3 F g_big'):=(by have d:=Ze (Z7 H (p2 F γ) (p2 F g'));have e:HEq (K.id3 (K.hcomp2 (p2 F γ) (p2 F g'))) (I3 F (adjHcomp2 γ g')):=QB (Q8 F _ _).symm (Q8 F _ _).symm (ZE F γ g').symm;have f:HEq (I3 F (adjHcomp2 γ g')) (I3 F g_big'):=(by rw[← t];exact QB (Zc (p1 F) q) rfl (Qb F q rfl (adjHcomp2 γ g')).symm);exact Zt d (Zt e f));let b':=Ix F .zero z L';let c':=Ix F x .zero R';let M:=Q9 F b' (Q9 F δ c')
 have N:HEq (H3 (Ix F y z m₁) S) M:=by
   have O:p1 F (adjComp1 x .zero y L (adjComp1 x .zero .zero 1 R))=K.comp1 (Zy F .zero y L) (K.comp1 (Zy F .zero .zero 1) (Zy F x .zero R)):=(Q8 F _ _).trans (Zc (K.comp1 _) (Q8 F _ _));have P:p1 F (adjComp1 x .zero y L (adjComp1 x .zero .zero 2 R))=K.comp1 (Zy F .zero y L) (K.comp1 (Zy F .zero .zero 2) (Zy F x .zero R)):=(Q8 F _ _).trans (Zc (K.comp1 _) (Q8 F _ _))
   have d:HEq (H3 (Ix F y z m₁) S) (H3 (Ix F y z m₁) (H3 b (H3 δ c))):=Qw rfl rfl O P Zr Zr (Zt (ZE F _ _) (Q4 rfl rfl (Q8 F _ _) (Q8 F _ _) Zr (ZE F _ _))) (Zt (ZE F _ _) (Q4 rfl rfl (Q8 F _ _) (Q8 F _ _) Zr (ZE F _ _)))
       Zr (R5 F b δ c)
   have e:=(H.hcomp3_assoc (Ix F y z m₁) b (H3 δ c)).symm
   have T:HEq (K.hcomp2 (Px F y z m₁) (Px F .zero y L))
       (Px F .zero z L'):=by
     have l:HEq (K.hcomp2 (Px F y z m₁) (Px F .zero y L)) (p2 F (adjHcomp2 (Zx y z m₁) (Zx .zero y L))):=(ZE F (Zx y z m₁) (Zx .zero y L)).symm;rw[SP,m] at l;exact l
   have f:HEq (H3 (Ix F y z m₁) b) b':=Zt (Ze (Z7 H (Px F y z m₁) (Px F .zero y L))) (QB ((Q8 F _ _).symm.trans (Zc (p1 F) m)) ((Q8 F _ _).symm.trans (Zc (p1 F) m)) T);have U:HEq (Px F x .zero R) (Px F x .zero R'):=(by rw[n]);have i:HEq c c':=(by dsimp only[c,c'];rw[n])
   have V:HEq (H3 δ c) (H3 δ c'):=Qw rfl rfl (Zc (p1 F) n) (Zc (p1 F) n)
       Zr Zr U U Zr i
   have X:HEq (H3 (H3 (Ix F y z m₁) b) (H3 δ c)) (H3 b' (H3 δ c')):=Qw ((Q8 F _ _).symm.trans (Zc (p1 F) m)) ((Q8 F _ _).symm.trans (Zc (p1 F) m)) (Zc (K.comp1 _) (Zc (p1 F) n)) (Zc (K.comp1 _) (Zc (p1 F) n))
       T T (Q4 rfl rfl (Zc (p1 F) n) (Zc (p1 F) n) Zr U) (Q4 rfl rfl (Zc (p1 F) n) (Zc (p1 F) n) Zr U)
       f V
   exact Zt d (Zt e (Zt X (R5 F b' δ c').symm))
 have Y:adjComp1 x y z m₁ (adjComp1 x .zero y L (adjComp1 x .zero .zero 1 R)) =
     adjComp1 x .zero z L' (adjComp1 x .zero .zero 1 R'):=by
   have r:=m;have s:=n;cases x<;>cases y<;>cases z<;>dsimp[adjComp1,L,L',R,R',QR,QP,p',Qt,ordSize] at r s ⊢<;>(try have:=hc.hp_bot rfl)<;>omega
 have v0:HEq (K.hcomp2 (p2 F γ) (p2 F g')) (p2 F g_big'):=(by have d:=(ZE F γ g').symm;have e:HEq (p2 F (adjHcomp2 γ g')) (p2 F g_big'):=(by rw[← t];exact(Qb F q rfl (adjHcomp2 γ g')).symm);exact Zt d e)
 have v1:∀(u:Zh .zero .zero 1 2),
     HEq (K.hcomp2 (Px F y z m₁) (p2 F (adjHcomp2 (Zx .zero y L) (adjHcomp2 u (Zx x .zero R)))))
         (p2 F (adjHcomp2 (Zx .zero z L') (adjHcomp2 u (Zx x .zero R')))):=by
   intro u;have d:=(ZE F (Zx y z m₁) (adjHcomp2 (Zx .zero y L) (adjHcomp2 u (Zx x .zero R)))).symm
   have e:Qq Y q (adjHcomp2 (Zx y z m₁) (adjHcomp2 (Zx .zero y L) (adjHcomp2 u (Zx x .zero R)))) =
       adjHcomp2 (Zx .zero z L') (adjHcomp2 u (Zx x .zero R')):=by
     apply Q0;intro j;rw[Qi Y q _ j ⟨j.1,by rw[Y];exact j.2⟩ rfl];have v2:ordSize .zero y L=p:=by cases y<;>dsimp[ordSize,L,QR]<;>(try have:=hc.hp_bot rfl)<;>omega
     have r'_sz:ordSize .zero z L'=p':=(by cases z<;>dsimp[ordSize,L',QR,p']<;>(try have:=hc'.hp_bot rfl)<;>omega);have v4:ordSize .zero .zero 1=1:=rfl;have v5:ordSize .zero .zero 2=2:=rfl;by_cases d:j.1<Qt y z m₁
     · have v6:j.1<ordSize y z m₁:=by cases y<;>cases z<;>dsimp[ordSize,Qt] at d ⊢<;>omega
       rw[QJ _ _ _ v6,Rf _ _ j (by rw[r'_sz];dsimp only[p'];omega)];rfl
     · have C:Qt y z m₁≤j.1:=by omega
       rw[QD _ _ _ C];by_cases e:j.1<p'
       · rw[Rf _ _ _ (by dsimp only;rw[v2];dsimp only[p'] at e;omega),
             Rf _ _ j (by rw[r'_sz];exact e)];dsimp only[adjLData,Qo,Zx];omega
       · rw[Rb _ _ _ (by dsimp only;rw[v2];dsimp only[p'] at e;omega),
             Rb _ _ j (by rw[r'_sz];exact e)]
         by_cases f:j.1=p'
         · have v7:j.1-Qt y z m₁-ordSize .zero y L<ordSize .zero .zero 1:=by
             rw[v2,v4];dsimp only[p'] at f;omega
           have v8:j.1-ordSize .zero z L'<ordSize .zero .zero 1:=(by rw[r'_sz,v4];omega);rw[Rf _ _ _ v7,Rf _ _ _ v8]
           have l:(⟨j.1-Qt y z m₁-ordSize .zero y L,v7⟩:Fin (ordSize .zero .zero 1))=⟨j.1-ordSize .zero z L',v8⟩:=
             Fx (by dsimp only;rw[v2,r'_sz];dsimp only[p'] at f ⊢;omega)
           rw[Zc (fun v=>(u.toFun v).1) l];dsimp only;omega
         · have v9:¬ (j.1-Qt y z m₁-ordSize .zero y L<ordSize .zero .zero 1):=by
             rw[v2,v4];dsimp only[p'] at e f;omega
           have va:¬ (j.1-ordSize .zero z L'<ordSize .zero .zero 1):=(by rw[r'_sz,v4];omega);rw[Rb _ _ _ v9,Rb _ _ _ va];dsimp only[adjLData,Qo,Zx];omega
   exact Zt d (Zt (Qb F Y q _).symm (Ze (Zc (p2 F) e)))
 exact Zt k (Zt (Qd ((Q8 F _ _).symm.trans (Zc (p1 F) Y)) ((Q8 F _ _).symm.trans (Zc (p1 F) q)) (Q8 F _ _).symm v0 v0 (v1 Q1) (v1 Q2) J N) (RO F W (adjHcomp2 γ α) p' hc').symm)
lemma Tb {K:Z3} (H:Zi K) (F:ZA K) (W:QN F) {x y z:Zo} {m₁ n₁ m₂ n₂:Nat} (γ:Zh y z m₁ n₁) {α β:Zh x y m₂ n₂} (θ:ZC (A:=x) (B:=y) α β) :
   HEq (Qh F W (aH (A:=x) (B:=y) (C:=z) (a3 (A:=y) (B:=z) γ) θ))
       (H3 (I3 F γ) (Qh F W θ)):=by
 suffices h:∀(d:Nat) {α:Zh x y m₂ n₂} (θ:ZC (A:=x) (B:=y) α β),
     QM α β=d →
     HEq (Qh F W (aH (A:=x) (B:=y) (C:=z) (a3 (A:=y) (B:=z) γ) θ)) (H3 (I3 F γ) (Qh F W θ)) from h (QM α β) θ rfl
 intro d;induction d with
|zero=>
   intro α θ hd;have hαβ:α=β:=Q0 ((Rw θ.down).mp hd);cases hαβ;have a:Qh F W θ=I3 F β:=Rm F W β;have b:Qh F W (adjLData.hcomp3 (A:=x) (B:=y) (C:=z) (a3 (A:=y) (B:=z) γ) θ)=I3 F (adjHcomp2 γ β):=Rm F W (adjHcomp2 γ β);rw[a,b];exact Zt (QB (Q8 F _ _) (Q8 F _ _) (ZE F γ β)) (Ze (Z7 H (p2 F γ) (p2 F β)).symm)
|succ d ih=>
   intro α θ hd;have c:0<QM α β:=by omega
   let p:=RI (ordSize x y m₂) (fun i=>(α.1 i).1) (fun i=>(β.1 i).1);have e:QW α p:=(QU θ c).elim (fun e _=>e);have f:∀ i,((Q5 α p e).1 i).1≤(β.1 i).1:=(QU θ c).elim (fun _ h=>h.1);have g:QM (Q5 α p e) β=d:=(by have h:QM (Q5 α p e) β+1=QM α β:=(QU θ c).elim (fun _ h=>h.2);omega);let Y3:ZC (A:=x) (B:=y) (Q5 α p e) β:=⟨f⟩;let Y5:ZC (A:=x) (B:=y) α (Q5 α p e):=⟨R7 α p e⟩;let ψ₁:ZC (A:=x) (B:=z) (adjHcomp2 γ (Q5 α p e)) (adjHcomp2 γ β):=adjLData.hcomp3 (A:=x) (B:=y) (C:=z) (adjLData.id3 (A:=y) (B:=z) γ) Y3;let ψ₂:ZC (A:=x) (B:=z) (adjHcomp2 γ α) (adjHcomp2 γ (Q5 α p e)):=adjLData.hcomp3 (A:=x) (B:=y) (C:=z) (adjLData.id3 (A:=y) (B:=z) γ) Y5;have k:adjLData.hcomp3 (A:=x) (B:=y) (C:=z) (adjLData.id3 (A:=y) (B:=z) γ) θ=adjLData.mcomp3 (A:=x) (B:=z) ψ₁ ψ₂:=rfl;have l:Qh F W θ=K.mcomp3 (Qh F W Y3) (Rr F W α p e):=(by unfold Qh;rw[RD F W θ rfl hd];dsimp only[S2];rw[RD F W Y3 _ rfl]);let p':=Qt y z m₁+p;have m:ordSize x z (adjComp1 x y z m₁ m₂)=Qt y z m₁+ordSize x y m₂:=(by cases x<;>cases y<;>cases z<;>dsimp[ordSize,adjComp1,Qt]<;>omega);have n:ordSize x z (adjComp1 x y z n₁ n₂)=Qt y z n₁+ordSize x y n₂:=(by cases x<;>cases y<;>cases z<;>dsimp[ordSize,adjComp1,Qt]<;>omega)
   have e':QW (adjHcomp2 γ α) p':=by
     refine ⟨by have:=e.hp_lt;omega,?_,?_,?_,?_⟩
     · intro hz;cases hz;cases y
       · dsimp only[p',Qt,ordSize];omega
       · have:=e.hp_bot rfl;dsimp only[p',Qt,ordSize];omega
     · intro hx;cases hx;have:=e.hp_top rfl;omega
     · rw[QD γ α ⟨p',by have:=e.hp_lt;omega⟩]
       have o:(⟨p'-Qt y z m₁,by
           have:=e.hp_lt;cases x<;>cases y<;>cases z<;>dsimp[ordSize,adjComp1,p',Qt] at this ⊢<;>omega⟩ :
           Fin (ordSize x y m₂))=⟨p,e.hp_lt⟩:=Fx (by dsimp only[p'];omega)
       rw[o];have:=e.hp_val;omega
     · intro j hj
       have q:Qt y z m₁≤j.1:=(by dsimp only[p'] at hj;omega)
       rw[QD γ α j q,
           QD γ α ⟨p',by have:=e.hp_lt;omega⟩]
       have o:(⟨p'-Qt y z m₁,by
           have:=e.hp_lt;cases x<;>cases y<;>cases z<;>dsimp[ordSize,adjComp1,p',Qt] at this ⊢<;>omega⟩ :
           Fin (ordSize x y m₂))=⟨p,e.hp_lt⟩:=Fx (by dsimp only[p'];omega)
       rw[o];have r:p<j.1-Qt y z m₁:=by dsimp only[p'] at hj;omega
       have s:=e.hp_mono ⟨j.1-Qt y z m₁,by
         have:=j.2;cases x<;>cases y<;>cases z<;>dsimp[ordSize,adjComp1,Qt] at this q ⊢<;>omega⟩ r
       omega
   have t:Q5 (adjHcomp2 γ α) p' e'=adjHcomp2 γ (Q5 α p e):=by
     apply Q0;intro j;by_cases u:j.1<Qt y z m₁
     · have v:j.1<ordSize y z m₁:=by cases y<;>cases z<;>dsimp[ordSize,Qt] at u ⊢<;>omega
       rw[QJ γ (Q5 α p e) j v];dsimp only[Q5];rw[ig (by dsimp only[p'];omega),QJ γ α j v]
     · have w:Qt y z m₁≤j.1:=by omega
       rw[QD γ (Q5 α p e) j w];dsimp only[Q5];by_cases D:j.1=p'
       · rw[ip D,ip (by dsimp only[p'] at D;omega)]
         dsimp only;have E:=QD γ α ⟨p',by have:=e.hp_lt;omega⟩
         have o:(⟨p'-Qt y z m₁,by
             have:=e.hp_lt;cases x<;>cases y<;>cases z<;>dsimp[ordSize,adjComp1,p',Qt] at this ⊢<;>omega⟩ :
             Fin (ordSize x y m₂))=⟨p,e.hp_lt⟩:=Fx (by dsimp only[p'];omega)
         rw[o] at E;omega
       · rw[ig D,ig (by dsimp only[p'] at D;omega),QD γ α j w]
   have G:HEq (Qh F W ψ₂) (H3 (I3 F γ) (Rr F W α p e)):=Zt (St H F W _ _ p' e' t ψ₂) (Ud H F W γ α p e e').symm;have I:=ih Y3 g
   have J:=Ri (Q8 F _ _) (Q8 F _ _) (ZE F γ α) (ZE F γ (Q5 α p e)) (ZE F γ β)
     I G
   have L:K.mcomp3 (H3 (I3 F γ) (Qh F W Y3)) (H3 (I3 F γ) (Rr F W α p e)) =
       H3 (I3 F γ) (K.mcomp3 (Qh F W Y3) (Rr F W α p e)):=by
     rw[← H.hcomp3_mcomp3,ZT H]
   dsimp only[aH,a3,H3,I3];rw[k,l];exact Zt (Ze (RM H F W ψ₁ ψ₂)) (Zt J (Ze L))
lemma Ua {K:Z3}(H:Zi K)(F:ZA K)(W:QN F){x y z:Zo}{m₁ n₁ m₂ n₂:Nat}(α:Zh y z m₁ n₁)(γ:Zh x y m₂ n₂)(p:Nat)(hc:QW α p)(hc':QW (adjHcomp2 α γ) p):HEq (H3 (Rr F W α p hc) (I3 F γ)) (Rr F W (adjHcomp2 α γ) p hc'):=by
 let L:=QR z p;let R:=QP y z m₁ p;let g:=Rg α p hc;have Y7:=Qy y z m₁ p hc.hp_lt hc.hp_bot hc.hp_top;have Y8:=Qv y z m₁ p hc.hp_lt hc.hp_bot hc.hp_top;let g':Zh y z (adjComp1 y .zero z L (adjComp1 y .zero .zero 2 R)) n₁:=Qq Y8.symm rfl g;let δ:=Qm F W;let b:=Ix F .zero z L;let c:=Ix F y .zero R;let S:=Q9 F b (Q9 F δ c);have hγ_id:adjVcomp2 γ (Zx x y m₂)=γ:=Q0 (fun _=>rfl);have Y9:K.vcomp2 (p2 F γ) (Px F x y m₂)=p2 F γ:=(by have h:=(ZF F γ (Zx x y m₂)).symm;exact h.trans (Zc (p2 F) hγ_id));have hγ_split:HEq (I3 F γ) (V3 (I3 F γ) (Ix F x y m₂)):=Zt (QB rfl rfl (Ze Y9.symm)) (Ze (ZW H (p2 F γ) (Px F x y m₂)).symm)
 have W6:HEq (p2 F α)
   (K.vcomp2 (p2 F g') (p2 F (adjHcomp2 (Zx .zero z L) (adjHcomp2 Q1 (Zx y .zero R))))):=by
  have d:=(ZF F g' (adjHcomp2 (Zx .zero z L) (adjHcomp2 Q1 (Zx y .zero R)))).symm
  have e:HEq (p2 F (adjVcomp2 g' (adjHcomp2 (Zx .zero z L) (adjHcomp2 Q1 (Zx y .zero R)))))
    (p2 F α):=by
   have f:=Qb F Y7 rfl (adjVcomp2 g' (adjHcomp2 (Zx .zero z L) (adjHcomp2 Q1 (Zx y .zero R))));have i:Qq Y7 rfl (adjVcomp2 g' (adjHcomp2 (Zx .zero z L) (adjHcomp2 Q1 (Zx y .zero R))))=α:=(by rw[← Rn α p hc];apply Q0;intro j;rw[Qi Y7 rfl _ j ⟨j.1,by rw[Y7];exact j.2⟩ rfl];dsimp only[adjVcomp2,g',QA];exact Qi Y8.symm rfl g _ _ (Qi Y7 Y8 _ j ⟨j.1,by rw[Y7];exact j.2⟩ rfl).symm);rw[i] at f;exact f.symm
  exact Zt e.symm (Ze d.symm)
 have hv_cod_α:HEq (p2 F (Q5 α p hc))
   (K.vcomp2 (p2 F g') (p2 F (adjHcomp2 (Zx .zero z L) (adjHcomp2 Q2 (Zx y .zero R))))):=by
  have d:=(ZF F g' (adjHcomp2 (Zx .zero z L) (adjHcomp2 Q2 (Zx y .zero R)))).symm
  have e:HEq (p2 F (adjVcomp2 g' (adjHcomp2 (Zx .zero z L) (adjHcomp2 Q2 (Zx y .zero R)))))
    (p2 F (Q5 α p hc)):=by
   have f:=Qb F Y7 rfl (adjVcomp2 g' (adjHcomp2 (Zx .zero z L) (adjHcomp2 Q2 (Zx y .zero R))));have i:Qq Y7 rfl (adjVcomp2 g' (adjHcomp2 (Zx .zero z L) (adjHcomp2 Q2 (Zx y .zero R))))=Q5 α p hc:=(by rw[← Rt α p hc];apply Q0;intro j;rw[Qi Y7 rfl _ j ⟨j.1,by rw[Y7];exact j.2⟩ rfl];dsimp only[adjVcomp2,g',QA];exact Qi Y8.symm rfl g _ _ (Qi Y7 Y8 _ j ⟨j.1,by rw[Y7];exact j.2⟩ rfl).symm);rw[i] at f;exact f.symm
  exact Zt e.symm (Ze d.symm)
 have k:HEq (H3 (Rr F W α p hc) (I3 F γ)) (V3 (H3 (I3 F g') (I3 F γ)) (H3 S (Ix F x y m₂))):=by
  have l:HEq (H3 (Rr F W α p hc) (I3 F γ)) (H3 (V3 (I3 F g') S) (V3 (I3 F γ) (Ix F x y m₂))):=Qw (Zc (p1 F) Y7.symm) rfl rfl rfl
    W6 hv_cod_α (Ze Y9.symm) (Ze Y9.symm) (RO F W α p hc) hγ_split
  exact Zt l (ZX H (I3 F g') S (I3 F γ) (Ix F x y m₂))
 let R':=QP x z (adjComp1 x y z m₁ m₂) p;have m:p<ordSize y z m₁:=hc.hp_lt;have n:adjComp1 x y .zero R m₂=R':=(by cases x<;>cases y<;>cases z<;>dsimp[adjComp1,R,R',QP,ordSize] at m ⊢<;>(try have:=hc.hp_top rfl;dsimp[ordSize] at this)<;>omega);have o:=Qv x z (adjComp1 x y z m₁ m₂) p hc'.hp_lt hc'.hp_bot hc'.hp_top;let g_big':Zh x z (adjComp1 x .zero z L (adjComp1 x .zero .zero 2 R')) (adjComp1 x y z n₁ n₂):=Qq o.symm rfl (Rg (adjHcomp2 α γ) p hc')
 have q:adjComp1 x y z (adjComp1 y .zero z L (adjComp1 y .zero .zero 2 R)) m₂ =
   adjComp1 x .zero z L (adjComp1 x .zero .zero 2 R'):=by
  have r:=n;cases x<;>cases y<;>cases z<;>dsimp[adjComp1,L,R,R',QR,QP,ordSize] at m r ⊢<;>(try have:=hc.hp_bot rfl)<;>(try have:=hc.hp_top rfl;dsimp[ordSize] at this)<;>omega
 have s:Qq q rfl (adjHcomp2 g' γ)=g_big':=by
  apply Q0;intro j;rw[Qi q rfl (adjHcomp2 g' γ) j ⟨j.1,by rw[q];exact j.2⟩ rfl];dsimp only[g_big']
  rw[Qi o.symm rfl (Rg (adjHcomp2 α γ) p hc') j
   ⟨j.1,by rw[← o];exact j.2⟩ rfl]
  dsimp only[Rg];have t:j.1<ordSize x z (adjComp1 x y z m₁ m₂+1):=by rw[← o];exact j.2
  have v:p+1<ordSize y z (m₁+1):=(by cases y<;>cases z<;>dsimp[ordSize] at m ⊢<;>omega);by_cases w:j.1<ordSize y z (adjComp1 y .zero z L (adjComp1 y .zero .zero 2 R))
  · rw[QJ g' γ _ w]
    dsimp only[g'];rw[Qi Y8.symm rfl g _ ⟨j.1,by rw[← Y8];exact w⟩ rfl];dsimp only[g,Rg];by_cases d:j.1<p
    · rw[dp d,dp d,QJ α γ _ (by dsimp only;omega)]
    · by_cases e:j.1=p
      · rw[ZG d,ZH e,ZG d,ZH e,QJ α γ _ hc.hp_lt]
      · by_cases f:j.1=p+1
        · rw[ZG d,ZG e,ZH f,ZG d,ZG e,ZH f];dsimp only;have A:=QJ α γ ⟨p,hc'.hp_lt⟩ hc.hp_lt;dsimp only at A;omega
        · rw[ZG d,ZG e,ZG f,ZG d,ZG e,ZG f];rw[QJ α γ _ (by have:=w;rw[Y8] at this;cases y<;>cases z<;>dsimp[ordSize] at this ⊢<;>omega)]
  · have B:Qt y z (adjComp1 y .zero z L (adjComp1 y .zero .zero 2 R))≤j.1:=by
     cases y<;>cases z<;>dsimp[ordSize,Qt] at w ⊢<;>omega
    rw[QD g' γ _ B];have C:p+1<j.1:=by rw[Y8] at w;omega
    rw[ZG (by omega),ZG (by omega),ZG (by omega)];have D:Qt y z m₁≤j.1-1:=by rw[Y8] at w;cases y<;>cases z<;>dsimp[ordSize,Qt] at w ⊢<;>omega
    have E:j.1-1<ordSize x z (adjComp1 x y z m₁ m₂):=(by cases x<;>cases y<;>cases z<;>dsimp[ordSize,adjComp1] at t ⊢<;>omega);rw[QD α γ ⟨j.1-1,E⟩ D];exact Zc (fun u=>Qt y z n₁+(γ.1 u).1) (Fx (by dsimp only;rw[Y8];cases y<;>cases z<;>dsimp[ordSize,Qt]<;>omega))
 have G:HEq (H3 (I3 F g') (I3 F γ)) (I3 F g_big'):=(by have d:=Ze (Z7 H (p2 F g') (p2 F γ));have e:HEq (K.id3 (K.hcomp2 (p2 F g') (p2 F γ))) (I3 F (adjHcomp2 g' γ)):=QB (Q8 F _ _).symm (Q8 F _ _).symm (ZE F g' γ).symm;have f:HEq (I3 F (adjHcomp2 g' γ)) (I3 F g_big'):=(by rw[← s];exact QB (Zc (p1 F) q) rfl (Qb F q rfl (adjHcomp2 g' γ)).symm);exact Zt d (Zt e f));let c':=Ix F x .zero R';let I:=Q9 F b (Q9 F δ c')
 have J:HEq (H3 S (Ix F x y m₂)) I:=by
  have M:p1 F (adjComp1 y .zero z L (adjComp1 y .zero .zero 1 R))=K.comp1 (Zy F .zero z L) (K.comp1 (Zy F .zero .zero 1) (Zy F y .zero R)):=(Q8 F _ _).trans (Zc (K.comp1 _) (Q8 F _ _));have N:p1 F (adjComp1 y .zero z L (adjComp1 y .zero .zero 2 R))=K.comp1 (Zy F .zero z L) (K.comp1 (Zy F .zero .zero 2) (Zy F y .zero R)):=(Q8 F _ _).trans (Zc (K.comp1 _) (Q8 F _ _))
  have d:HEq (H3 S (Ix F x y m₂)) (H3 (H3 b (H3 δ c)) (Ix F x y m₂)):=Qw M N rfl rfl (Zt (ZE F _ _) (Q4 rfl rfl (Q8 F _ _) (Q8 F _ _) Zr (ZE F _ _))) (Zt (ZE F _ _) (Q4 rfl rfl (Q8 F _ _) (Q8 F _ _) Zr (ZE F _ _)))
    Zr Zr (R5 F b δ c) Zr
  have e:=H.hcomp3_assoc b (H3 δ c) (Ix F x y m₂);have f:=H.hcomp3_assoc δ c (Ix F x y m₂)
  have O:HEq (K.hcomp2 (Px F y .zero R) (Px F x y m₂))
    (Px F x .zero R'):=by
   have l:HEq (K.hcomp2 (Px F y .zero R) (Px F x y m₂)) (p2 F (adjHcomp2 (Zx y .zero R) (Zx x y m₂))):=(ZE F (Zx y .zero R) (Zx x y m₂)).symm;rw[SP,n] at l;exact l
  have i:HEq (H3 c (Ix F x y m₂)) c':=Zt (Ze (Z7 H (Px F y .zero R) (Px F x y m₂))) (QB ((Q8 F _ _).symm.trans (Zc (p1 F) n)) ((Q8 F _ _).symm.trans (Zc (p1 F) n)) O)
  have P:HEq (H3 δ (H3 c (Ix F x y m₂))) (H3 δ c'):=Qw rfl rfl ((Q8 F _ _).symm.trans (Zc (p1 F) n)) ((Q8 F _ _).symm.trans (Zc (p1 F) n))
    Zr Zr O O Zr i
  have T:=Zt f P
  have U:HEq (H3 b (H3 (H3 δ c) (Ix F x y m₂))) (H3 b (H3 δ c')):=Qw rfl rfl ((ZD H _ _ _).trans (Zc (K.comp1 _) ((Q8 F _ _).symm.trans (Zc (p1 F) n)))) ((ZD H _ _ _).trans (Zc (K.comp1 _) ((Q8 F _ _).symm.trans (Zc (p1 F) n))))
    Zr Zr (Zt (ZN H _ _ _) (Q4 rfl rfl ((Q8 F _ _).symm.trans (Zc (p1 F) n)) ((Q8 F _ _).symm.trans (Zc (p1 F) n)) Zr O)) (Zt (ZN H _ _ _) (Q4 rfl rfl ((Q8 F _ _).symm.trans (Zc (p1 F) n)) ((Q8 F _ _).symm.trans (Zc (p1 F) n)) Zr O))
    Zr T
  exact Zt d (Zt e (Zt U (R5 F b δ c').symm))
 have V:adjComp1 x y z (adjComp1 y .zero z L (adjComp1 y .zero .zero 1 R)) m₂ =
   adjComp1 x .zero z L (adjComp1 x .zero .zero 1 R'):=by
  have r:=n;cases x<;>cases y<;>cases z<;>dsimp[adjComp1,L,R,R',QR,QP,ordSize] at m r ⊢<;>(try have:=hc.hp_bot rfl)<;>(try have:=hc.hp_top rfl;dsimp[ordSize] at this)<;>omega
 have X:HEq (K.hcomp2 (p2 F g') (p2 F γ)) (p2 F g_big'):=(by have d:=(ZE F g' γ).symm;have e:HEq (p2 F (adjHcomp2 g' γ)) (p2 F g_big'):=(by rw[← s];exact(Qb F q rfl (adjHcomp2 g' γ)).symm);exact Zt d e)
 have Y:∀(u:Zh .zero .zero 1 2),
   HEq (K.hcomp2 (p2 F (adjHcomp2 (Zx .zero z L) (adjHcomp2 u (Zx y .zero R)))) (Px F x y m₂))
     (p2 F (adjHcomp2 (Zx .zero z L) (adjHcomp2 u (Zx x .zero R')))):=by
  intro u;have d:=(ZE F (adjHcomp2 (Zx .zero z L) (adjHcomp2 u (Zx y .zero R))) (Zx x y m₂)).symm
  have e:Qq V q (adjHcomp2 (adjHcomp2 (Zx .zero z L) (adjHcomp2 u (Zx y .zero R))) (Zx x y m₂)) =
    adjHcomp2 (Zx .zero z L) (adjHcomp2 u (Zx x .zero R')):=by
   apply Q0;intro j;rw[Qi V q _ j ⟨j.1,by rw[V];exact j.2⟩ rfl];have v0:ordSize .zero z L=p:=by cases z<;>dsimp[ordSize,L,QR]<;>(try have:=hc.hp_bot rfl)<;>omega
   have v1:ordSize .zero .zero 1=1:=rfl;have v2:ordSize .zero .zero 2=2:=rfl;by_cases d:j.1<ordSize y z (adjComp1 y .zero z L (adjComp1 y .zero .zero 1 R))
   · rw[QJ _ _ _ d]
     by_cases e:j.1<p
     · rw[Rf _ _ _,Rf _ _ j]
     · rw[Rb _ _ _,Rb _ _ j]
       by_cases f:j.1=p
       · have v3:j.1-ordSize .zero z L<ordSize .zero .zero 1:=by rw[v0,v1];omega
         rw[Rf _ _ _ v3,Rf _ _ _ v3]
       · have v4:¬ (j.1-ordSize .zero z L<ordSize .zero .zero 1):=by rw[v0,v1];omega
         rw[Rb _ _ _ v4,Rb _ _ _ v4];dsimp only[Qo,adjLData,Zx]
   · have B:Qt y z (adjComp1 y .zero z L (adjComp1 y .zero .zero 1 R))≤j.1:=by
      cases y<;>cases z<;>dsimp[ordSize,Qt] at d ⊢<;>omega
     rw[QD _ _ _ B];have C:p<j.1:=by rw[Y7] at d;omega
     rw[Rb _ _ j (by rw[v0];omega)];have v4:¬ (j.1-ordSize .zero z L<ordSize .zero .zero 1):=by rw[v0,v1];omega
     rw[Rb _ _ _ v4];dsimp only[adjLData,Qo,Zx];have v5:Qt y z (adjComp1 y .zero z L (adjComp1 y .zero .zero 2 R))=Qt y z (m₁+1):=Zc (Qt y z) Y8;have v6:Qt y z (adjComp1 y .zero z L (adjComp1 y .zero .zero 1 R))=Qt y z m₁:=Zc (Qt y z) Y7;rw[v5,v6];rw[v6] at B;have v7:Qt y z (m₁+1)=Qt y z m₁+1:=by cases y<;>cases z<;>rfl
     rw[v0,v1] at v4;rw[v0,v1,v2,v7];omega
  exact Zt d (Zt (Qb F V q _).symm (Ze (Zc (p2 F) e)))
 exact Zt k (Zt (Qd ((Q8 F _ _).symm.trans (Zc (p1 F) V)) ((Q8 F _ _).symm.trans (Zc (p1 F) q)) (Q8 F _ _).symm X X (Y Q1) (Y Q2) G J) (RO F W (adjHcomp2 α γ) p hc').symm)
lemma T6 {K:Z3} (H:Zi K) (F:ZA K) (W:QN F) {x y z:Zo} {m₁ n₁ m₂ n₂:Nat} {α β:Zh y z m₁ n₁} (θ:ZC (A:=y) (B:=z) α β) (γ:Zh x y m₂ n₂) :
  HEq (Qh F W (aH (A:=x) (B:=y) (C:=z) θ (a3 (A:=x) (B:=y) γ)))
    (H3 (Qh F W θ) (I3 F γ)):=by
 suffices h:∀(d:Nat) {α:Zh y z m₁ n₁} (θ:ZC (A:=y) (B:=z) α β),
   QM α β=d →
   HEq (Qh F W (aH (A:=x) (B:=y) (C:=z) θ (a3 (A:=x) (B:=y) γ))) (H3 (Qh F W θ) (I3 F γ)) from h (QM α β) θ rfl
 intro d;induction d with
|zero=>
  intro α θ hd;have hαβ:α=β:=Q0 ((Rw θ.down).mp hd);cases hαβ;have a:Qh F W θ=I3 F β:=Rm F W β;have b:Qh F W (adjLData.hcomp3 (A:=x) (B:=y) (C:=z) θ (a3 (A:=x) (B:=y) γ))=I3 F (adjHcomp2 β γ):=Rm F W (adjHcomp2 β γ);rw[a,b];exact Zt (QB (Q8 F _ _) (Q8 F _ _) (ZE F β γ)) (Ze (Z7 H (p2 F β) (p2 F γ)).symm)
|succ d ih=>
  intro α θ hd;have c:0<QM α β:=by omega
  let p:=RI (ordSize y z m₁) (fun i=>(α.1 i).1) (fun i=>(β.1 i).1);have e:QW α p:=(QU θ c).elim (fun e _=>e);have f:∀ i,((Q5 α p e).1 i).1≤(β.1 i).1:=(QU θ c).elim (fun _ h=>h.1);have g:QM (Q5 α p e) β=d:=(by have h:QM (Q5 α p e) β+1=QM α β:=(QU θ c).elim (fun _ h=>h.2);omega);let Y3:ZC (A:=y) (B:=z) (Q5 α p e) β:=⟨f⟩;let Y5:ZC (A:=y) (B:=z) α (Q5 α p e):=⟨R7 α p e⟩;let ψ₁:ZC (A:=x) (B:=z) (adjHcomp2 (Q5 α p e) γ) (adjHcomp2 β γ):=adjLData.hcomp3 (A:=x) (B:=y) (C:=z) Y3 (adjLData.id3 (A:=x) (B:=y) γ);let ψ₂:ZC (A:=x) (B:=z) (adjHcomp2 α γ) (adjHcomp2 (Q5 α p e) γ):=adjLData.hcomp3 (A:=x) (B:=y) (C:=z) Y5 (adjLData.id3 (A:=x) (B:=y) γ);have k:adjLData.hcomp3 (A:=x) (B:=y) (C:=z) θ (adjLData.id3 (A:=x) (B:=y) γ)=adjLData.mcomp3 (A:=x) (B:=z) ψ₁ ψ₂:=rfl;have l:Qh F W θ=K.mcomp3 (Qh F W Y3) (Rr F W α p e):=(by unfold Qh;rw[RD F W θ rfl hd];dsimp only[S2];rw[RD F W Y3 _ rfl]);have m:ordSize x z (adjComp1 x y z m₁ m₂)=Qt y z m₁+ordSize x y m₂:=(by cases x<;>cases y<;>cases z<;>dsimp[ordSize,adjComp1,Qt]<;>omega);have n:ordSize x z (adjComp1 x y z n₁ n₂)=Qt y z n₁+ordSize x y n₂:=(by cases x<;>cases y<;>cases z<;>dsimp[ordSize,adjComp1,Qt]<;>omega);have o:p<Qt y z m₁:=(by have:=e.hp_lt;cases y<;>cases z<;>dsimp[ordSize,Qt] at this ⊢<;>(try have:=e.hp_top rfl;dsimp[ordSize] at this)<;>omega)
  have e':QW (adjHcomp2 α γ) p:=by
   refine ⟨by omega,e.hp_bot,?_,?_,?_⟩
   · intro hx;cases hx;cases y<;>cases z<;>dsimp[ordSize,adjComp1,Qt] at o ⊢<;>omega
   · rw[QJ α γ ⟨p,by omega⟩ e.hp_lt];have:=e.hp_val;cases x<;>cases y<;>cases z<;>dsimp[ordSize,adjComp1] at this ⊢<;>omega
   · intro j hj
     rw[QJ α γ ⟨p,by omega⟩ e.hp_lt];by_cases q:j.1<ordSize y z m₁
     · rw[QJ α γ j q];exact e.hp_mono ⟨j.1,q⟩ hj
     · have r:Qt y z m₁≤j.1:=by cases y<;>cases z<;>dsimp[ordSize,Qt] at q ⊢<;>omega
       rw[QD α γ j r];have s:=e.hp_val;cases y with
      |zero=>dsimp[Qt];omega
      |one=>
        have t:=e.hp_top rfl;have u:=e.hp_mono ⟨ordSize .one z m₁-1,by cases z<;>dsimp[ordSize]<;>omega⟩ (by dsimp only;omega)
        rw[α.presTop rfl] at u;dsimp only[Qt];omega
  have v:Q5 (adjHcomp2 α γ) p e'=adjHcomp2 (Q5 α p e) γ:=by
   apply Q0;intro j;by_cases q:j.1<ordSize y z m₁
   · rw[QJ (Q5 α p e) γ j q];dsimp only[Q5];by_cases w:j.1=p;{rw[ip w,ip w];dsimp only;have D:=QJ α γ ⟨p,by omega⟩ e.hp_lt;dsimp only at D;omega};{rw[ZI w,ZI w,QJ α γ j q]}
   · have r:Qt y z m₁≤j.1:=by cases y<;>cases z<;>dsimp[ordSize,Qt] at q ⊢<;>omega
     rw[QD (Q5 α p e) γ j r];dsimp only[Q5];rw[ZI (by omega),QD α γ j r]
  have E:HEq (Qh F W ψ₂) (H3 (Rr F W α p e) (I3 F γ)):=Zt (St H F W _ _ p e' v ψ₂) (Ua H F W α γ p e e').symm;have G:=ih Y3 g
  have I:=Ri (Q8 F _ _) (Q8 F _ _) (ZE F α γ) (ZE F (Q5 α p e) γ) (ZE F β γ)
   G E
  have J:K.mcomp3 (H3 (Qh F W Y3) (I3 F γ)) (H3 (Rr F W α p e) (I3 F γ)) =
    H3 (K.mcomp3 (Qh F W Y3) (Rr F W α p e)) (I3 F γ):=by
   rw[← H.hcomp3_mcomp3,ZT H]
  dsimp only[aH,a3,H3,I3];rw[k,l];exact Zt (Ze (RM H F W ψ₁ ψ₂)) (Zt I (Ze J))
lemma Ul {K:Z3} (H:Zi K) (F:ZA K) (W:QN F) {x y z:Zo} {m₁ n₁ m₂ n₂:Nat} {α₁ β₁:Zh y z m₁ n₁} {α₂ β₂:Zh x y m₂ n₂} (θ₁:ZC (A:=y) (B:=z) α₁ β₁) (θ₂:ZC (A:=x) (B:=y) α₂ β₂) :
  HEq (Qh F W (aH (A:=x) (B:=y) (C:=z) θ₁ θ₂))
    (H3 (Qh F W θ₁) (Qh F W θ₂)):=by
 let ψ₁:ZC (A:=x) (B:=z) (adjHcomp2 α₁ β₂) (adjHcomp2 β₁ β₂):=aH (A:=x) (B:=y) (C:=z) θ₁ (a3 (A:=x) (B:=y) β₂);let ψ₂:ZC (A:=x) (B:=z) (adjHcomp2 α₁ α₂) (adjHcomp2 α₁ β₂):=aH (A:=x) (B:=y) (C:=z) (a3 (A:=y) (B:=z) α₁) θ₂;have a:aH (A:=x) (B:=y) (C:=z) θ₁ θ₂=aM (A:=x) (B:=z) ψ₁ ψ₂:=rfl;have b:=T6 H F W θ₁ β₂;have c:=Tb H F W α₁ θ₂;have d:=Ri (Q8 F _ _) (Q8 F _ _) (ZE F α₁ α₂) (ZE F α₁ β₂) (ZE F β₁ β₂) b c
 have e:K.mcomp3 (H3 (Qh F W θ₁) (I3 F β₂)) (H3 (I3 F α₁) (Qh F W θ₂)) =
   H3 (Qh F W θ₁) (Qh F W θ₂):=by
  rw[← H.hcomp3_mcomp3,ZZ H,ZT H]
 rw[a];exact Zt (Ze (RM H F W ψ₁ ψ₂)) (Zt d (Ze e))
end OMA.S4
namespace OMA.S4b
open OMA.S_mo_425175
open OMA.S4
lemma Th (k:Fin (ordSize .zero .zero 2)):(Qe.1 k).1=0:=by have h:=(Qe.toFun k).2;dsimp only[ordSize] at h;omega
lemma S6 {b:Nat}(f:Zh .zero .zero 1 b)(k:Fin (ordSize .zero .zero 1)):(f.1 k).1=(f.1 ⟨0,by decide⟩).1:=
 Zc (fun i=>(f.toFun i).1) (Fx (by have h:=k.2;dsimp only[ordSize] at h;dsimp only;omega))
lemma RX {b:Nat}(f:Zh .zero .zero 2 b)(k:Fin (ordSize .zero .zero 2))(c:Nat)(hc:k.1=c := by dsimp only;omega)(a:c<2 := by decide):(f.1 k).1=(f.1 ⟨c,a⟩).1:=Zc (fun i=>(f.1 i).1) (Fx hc)
def T0 {x y:Zo}(m p:Nat)(a:p<ordSize x y m)(b:y=.one→0<p)(c:x=.one→p+1<ordSize x y m):ZC (A:=x) (B:=y) (QA m p a b c Q1) (QA m p a b c Q2):=
 PLift.up fun i=>by
  rw[Rc m p a b c Q1 i,Rc m p a b c Q2 i]
  by_cases h1:i.1<p
  · rw[ZJ h1,ZJ h1]
  · rw[ZI h1,ZI h1]
    by_cases h2:i.1=p
    · rw[ZJ h2,ZJ h2]
      have hte:(Q1.1 ⟨0,by decide⟩).1=0:=rfl
      have het:(Q2.1 ⟨0,by decide⟩).1=1:=rfl
      omega
    · rw[ZI h2,ZI h2]
def Sz {x y:Zo} {m n k:Nat} (g:Zh x y n k) {α β:Zh x y m n} (θ:ZC (A:=x) (B:=y) α β) :
  ZC (A:=x) (B:=y) (adjVcomp2 g α) (adjVcomp2 g β):=
 PLift.up fun i=>g.mono (α.1 i) (β.1 i) (θ.down i)
lemma T1 {K:Z3} (F:ZA K) (W:QN F) {x y:Zo} {m n:Nat} {α₁ α₂ β₁ β₂:Zh x y m n} (hα:α₁=α₂) (hβ:β₁=β₂) (θ₁:ZC (A:=x) (B:=y) α₁ β₁) (θ₂:ZC (A:=x) (B:=y) α₂ β₂) :
  HEq (Qh F W θ₁) (Qh F W θ₂):=by
 cases hα;cases hβ;cases θ₁;cases θ₂;exact Zr
lemma QY (x y:Zo)(m:Nat):ordSize x y (m+1)=ordSize x y m+1:=by cases x<;>cases y<;>rfl
lemma Sl {K:Z3}(H:Zi K)(F:ZA K){x y:Zo}{m n:Nat}{α β:Zh x y m n}(θ:M3 F α β):HEq (V3 (Ix F x y n) θ) θ:=by have a:Px F x y n=I2 (p1 F n):=F.map2_id n;have b:HEq (V3 (Ix F x y n) θ) (V3 (K.id3 (I2 (p1 F n))) θ):=Qd rfl rfl rfl (Ze a) (Ze a) Zr Zr (QB rfl rfl (Ze a)) Zr;exact Zt b (Z1 H θ)
lemma TS {K:Z3}(H:Zi K)(F:ZA K){x y:Zo}{m n:Nat}{α β:Zh x y m n}(θ:M3 F α β):HEq (V3 θ (Ix F x y m)) θ:=by
 have a:Px F x y m=I2 (p1 F m):=F.map2_id m
 have b:HEq (V3 θ (Ix F x y m)) (V3 θ (K.id3 (I2 (p1 F m)))):=Qd rfl rfl rfl Zr Zr (Ze a) (Ze a)
   Zr (QB rfl rfl (Ze a))
 exact Zt b (Z8 H θ)
lemma R2 {K:Z3}(H:Zi K)(F:ZA K){x y:Zo}{m n:Nat}(α:Zh x y m n):K.vcomp2 (Px F x y n) (p2 F α)=p2 F α:=by have a:Px F x y n=K.id2 (p1 F n):=F.map2_id n;rw[a,ZQ H]
lemma RP {x y:Zo}{a b:Nat}(L R:Nat)(f:Zh .zero .zero a b)(j:Fin (ordSize x y (adjComp1 x .zero y L (adjComp1 x .zero .zero a R)))):((adjHcomp2 (Zx .zero y L) (adjHcomp2 f (Zx x .zero R))).1 j).1=if j.1<ordSize .zero y L then j.1 else if h2:j.1-ordSize .zero y L<a then ordSize .zero y L+(f.1 ⟨j.1-ordSize .zero y L,h2⟩).1 else ordSize .zero y L+b+(j.1-ordSize .zero y L-a):=by by_cases c:j.1<ordSize .zero y L;{rw[ZJ c,Rf _ _ j c];rfl};{rw[ZI c,Rb _ _ j c];by_cases h2:j.1-ordSize .zero y L<a;{rw[ZH h2,Rf _ _ _ h2]};{rw[ZG h2,Rb _ _ _ h2];dsimp only[Qo,adjLData,ordSize,Zx];omega}}
lemma RT {x y:Zo}{a b m₁ m₂:Nat}(L R:Nat)(f:Zh .zero .zero a b)(h1:adjComp1 x .zero y L (adjComp1 x .zero .zero a R)=m₁)(h2:adjComp1 x .zero y L (adjComp1 x .zero .zero b R)=m₂)(j:Fin (ordSize x y m₁)):((Qq h1 h2 (adjHcomp2 (Zx .zero y L) (adjHcomp2 f (Zx x .zero R)))).1 j).1=if j.1<ordSize .zero y L then j.1 else if hj:j.1-ordSize .zero y L<a then ordSize .zero y L+(f.1 ⟨j.1-ordSize .zero y L,hj⟩).1 else ordSize .zero y L+b+(j.1-ordSize .zero y L-a):=by rw[Qi h1 h2 _ j ⟨j.1,by rw[h1];exact j.2⟩ rfl];exact RP L R f ⟨j.1,by rw[h1];exact j.2⟩
lemma TP (x y:Zo)(m p a:Nat)(b:p<ordSize x y m)(c:y=.one→0<p)(d:x=.one→p+1<ordSize x y m)(ha:1≤a := by omega):adjComp1 x .zero y (QR y p) (adjComp1 x .zero .zero a (QP x y m p))=m+a-1:=by cases x<;>cases y<;>dsimp[ordSize,adjComp1,QR,QP] at b c d ⊢<;>(try have:=c rfl)<;>(try have:=d rfl)<;>omega
lemma TQ {K:Z3}(H:Zi K)(F:ZA K)(W:QN F){x y:Zo}{m n:Nat}(p:Nat)(a:p<ordSize x y m)(b:y=.one→0<p)(c:x=.one→p+1<ordSize x y m)(g:Zh x y (m+1) n)(d:(g.1 ⟨p,by rw[QY];omega⟩).1=(g.1 ⟨p+1,by rw[QY];omega⟩).1):let L:=QR y p
   let R:=QP x y m p
   let Y4:=Q9 F (Ix F .zero y L) (Q9 F (Qm F W) (Ix F x .zero R))
   let W7:=Qv x y m p a b c
   let g':=Qq W7.symm rfl g
   let θ:=Sz g (T0 m p a b c)
   HEq (V3 (I3 F g') Y4) (Qh F W θ):=by
 intro L R Y4 W7 g' θ;let e:=QA m p a b c Q1;let f:=QA m p a b c Q2;have k:=Qy x y m p a b c;have l:p<ordSize x y (m+1):=by rw[QY];omega
 have o:p+1<ordSize x y (m+1):=(by rw[QY];omega)
 have q:adjVcomp2 g e=adjVcomp2 g f:=by
   apply Q0;intro j;dsimp only[adjVcomp2,adjLData,e,f];have r:=Rc m p a b c Q1 j;have s:=Rc m p a b c Q2 j;by_cases t:j.1<p
   · rw[ZJ t] at r s;exact Zc (fun u=>(g.1 u).1) (Fx (by omega))
   · rw[ZI t] at r s
     by_cases v:j.1=p
     · rw[ZJ v] at r s
       have w:(Q1.1 ⟨0,by decide⟩).1=0:=rfl;have z:(Q2.1 ⟨0,by decide⟩).1=1:=rfl;have A:(QA m p a b c Q1).toFun j=⟨p,l⟩:=Fx (by dsimp only;omega)
       have B:(QA m p a b c Q2).toFun j=⟨p+1,o⟩:=Fx (by dsimp only;omega)
       rw[A,B];exact d
     · rw[ZI v] at r s;exact Zc (fun u=>(g.1 u).1) (Fx (by omega))
 let C:Zh x y m n:=
   { toFun:=fun j=>
       if E:j.1≤p then g.1 ⟨j.1,by rw[QY];omega⟩
       else g.1 ⟨j.1+1,by rw[QY];omega⟩
     mono:=by intro i j hij;by_cases D:i.1≤p<;>by_cases E:j.1≤p;{rw[ZH D,ZH E];exact g.mono _ _ hij};{rw[dp D,dn E];exact g.mono _ _ (by dsimp only;omega)};{omega};{rw[dn D,dn E];exact g.mono _ _ (by dsimp only;omega)}
     presBot:=by intro hy;have G:0<p:=b hy;rw[dp (by dsimp only;omega)];exact g.presBot hy
     presTop:=by
       intro hx;have I:p+1<ordSize x y m:=c hx;rw[dn (by dsimp only;omega)]
       have J:(⟨ordSize x y m-1+1,by rw[QY];omega⟩:Fin (ordSize x y (m+1))) =
           ⟨ordSize x y (m+1)-1,by rw[QY];omega⟩:=
         Fx (by have M:=QY x y m;dsimp only;omega)
       rw[J];exact g.presTop hx }
 have N:C=adjVcomp2 g e:=(by apply Q0;intro j;dsimp only[C,adjVcomp2,adjLData,e];have r:=Rc m p a b c Q1 j;by_cases t:j.1<p;{rw[ZJ t] at r;rw[ZH (by omega)];exact Zc (fun u=>(g.toFun u).1) (Fx (by dsimp only;omega))};{rw[ZI t] at r;by_cases v:j.1=p;{rw[ZJ v] at r;rw[ZH (by omega)];have O:(Q1.1 ⟨0,by decide⟩).1=0:=rfl;exact Zc (fun u=>(g.toFun u).1) (Fx (by dsimp only;omega))};{rw[ZI v] at r;rw[ZG (by omega)];exact Zc (fun u=>(g.toFun u).1) (Fx (by dsimp only;omega))}})
 let P:=adjHcomp2 (Zx .zero y L) (adjHcomp2 Qe (Zx x .zero R));let C':=Qq k.symm rfl C
 have S:adjVcomp2 C' P=g':=by
   apply Q0;intro j;have T:ordSize .zero y L=p:=RC y p b;have U:=RP (x:=x) (y:=y) L R Qe j;dsimp only[adjVcomp2,adjLData,C',g'];rw[Qi k.symm rfl C _ ⟨(P.1 j).1,by rw[← k];exact(P.1 j).2⟩ rfl];rw[Qi W7.symm rfl g j ⟨j.1,by rw[← W7];exact j.2⟩ rfl];dsimp only[C,P];by_cases s:j.1<p
   · rw[ZJ (by rw[T];exact s)] at U;rw[ZH (by omega)];exact Zc (fun u=>(g.toFun u).1) (Fx (by dsimp only;omega))
   · rw[ZI (by rw[T];exact s)] at U
     by_cases V:j.1-p<2
     · rw[ZH (by rw[T];exact V)] at U
       rw[Th] at U;have X:((adjHcomp2 (Zx .zero y L) (adjHcomp2 Qe (Zx x .zero R))).1 j).1=p:=by omega
       rw[ZH (by omega)];by_cases Y:j.1=p
       · exact Zc (fun u=>(g.toFun u).1) (Fx (by dsimp only;omega))
       · have A:(⟨((adjHcomp2 (Zx .zero y L)
             (adjHcomp2 Qe (Zx x .zero R))).1 j).1,by rw[QY];omega⟩:Fin (ordSize x y (m+1)))=⟨p,l⟩:=
           Fx (by dsimp only;omega)
         have B:(⟨j.1,by rw[← W7];exact j.2⟩:Fin (ordSize x y (m+1)))=⟨p+1,o⟩:=
           Fx (by dsimp only;omega)
         rw[A,B];exact d
     · rw[ZG (by rw[T];exact V)] at U;rw[ZG (by omega)];exact Zc (fun u=>(g.toFun u).1) (Fx (by dsimp only;omega))
 have v0:HEq (V3 (I3 F P) Y4)
     (Ix F x y (adjComp1 x .zero y L (adjComp1 x .zero .zero 1 R))):=by
   let wL:=Ix F .zero y L;let wR:=Ix F x .zero R;let mM:=I3 F Qe;have v4:HEq (I3 F P) (H3 wL (H3 mM wR)):=(by have s:=QH H F (Zx .zero y L) (adjHcomp2 Qe (Zx x .zero R));have V:=QH H F Qe (Zx x .zero R);exact Zt s (Qw rfl rfl (Q8 F _ _) (Q8 F _ _) Zr Zr (ZE F _ _) (ZE F _ _) Zr V))
   have v5:HEq (V3 (I3 F P) Y4) (V3 (H3 wL (H3 mM wR)) (H3 wL (H3 (Qm F W) wR))):=Qd ((Q8 F _ _).trans (Zc (K.comp1 _) (Q8 F _ _))) ((Q8 F _ _).trans (Zc (K.comp1 _) (Q8 F _ _))) ((Q8 F _ _).trans (Zc (K.comp1 _) (Q8 F _ _))) (Zt (ZE F _ _) (Q4 rfl rfl (Q8 F _ _) (Q8 F _ _) Zr (ZE F _ _))) (Zt (ZE F _ _) (Q4 rfl rfl (Q8 F _ _) (Q8 F _ _) Zr (ZE F _ _))) (Zt (ZE F _ _) (Q4 rfl rfl (Q8 F _ _) (Q8 F _ _) Zr (ZE F _ _))) (Zt (ZE F _ _) (Q4 rfl rfl (Q8 F _ _) (Q8 F _ _) Zr (ZE F _ _)))
       v4 (R5 F wL (Qm F W) wR)
   have v6:=(ZX H wL wL (H3 mM wR) (H3 (Qm F W) wR)).symm;have v7:=(ZX H mM (Qm F W) wR wR).symm;have v8:=Sl H F wL;have v9:=Sl H F wR
   have va:K.vcomp2 (p2 F Qe) (p2 F Q1)=Px F .zero .zero 1:=(ZF F _ _).symm.trans (Zc (p2 F) (Q0 (by intro|⟨0,_⟩=>rfl)))
   have vb:K.vcomp2 (p2 F Qe) (p2 F Q2)=Px F .zero .zero 1:=(ZF F _ _).symm.trans (Zc (p2 F) (Q0 (by intro|⟨0,_⟩=>rfl)))
   have vc:HEq (H3 (V3 mM (Qm F W)) (V3 wR wR)) (H3 (Ix F .zero .zero 1) wR):=Qw rfl rfl rfl rfl (Ze va) (Ze vb) (Ze (R2 H F _)) (Ze (R2 H F _)) (Tj H F W) v9
   have vd:HEq (H3 (V3 wL wL) (V3 (H3 mM wR) (H3 (Qm F W) wR))) (H3 wL (H3 (Ix F .zero .zero 1) wR)):=Qw rfl rfl rfl rfl (Ze (R2 H F _)) (Ze (R2 H F _)) (Zt (Ze (ZO H _ _ _ _).symm) (Q4 rfl rfl rfl rfl (Ze va) (Ze (R2 H F _)))) (Zt (Ze (ZO H _ _ _ _).symm) (Q4 rfl rfl rfl rfl (Ze vb) (Ze (R2 H F _))))
       v8 (Zt v7 vc)
   have ve:HEq (H3 wL (H3 (Ix F .zero .zero 1) wR))
       (Ix F x y (adjComp1 x .zero y L (adjComp1 x .zero .zero 1 R))):=by
     have s:=(QH H F (Zx .zero y L) (adjHcomp2 (Zx .zero .zero 1) (Zx x .zero R))).symm;have V:=(QH H F (Zx .zero .zero 1) (Zx x .zero R)).symm
     have A:HEq (H3 wL (H3 (Ix F .zero .zero 1) wR)) (H3 wL (I3 F (adjHcomp2 (Zx .zero .zero 1) (Zx x .zero R)))):=Qw rfl rfl (Q8 F _ _).symm (Q8 F _ _).symm
         Zr Zr (ZE F _ _).symm (ZE F _ _).symm Zr V
     have vf:=Zt A s;rw[SP,SP] at vf;exact vf
   exact Zt v5 (Zt v6 (Zt vd ve))
 have vg:HEq (V3 (I3 F g') Y4)
     (V3 (V3 (I3 F C') (I3 F P)) Y4):=by
   have vh:HEq (I3 F g') (V3 (I3 F C') (I3 F P)):=(by rw[← S];exact QX H F C' P)
   exact Qd rfl rfl rfl (by rw[← S];exact Ze (ZF F C' P)) (by rw[← S];exact Ze (ZF F C' P))
     Zr Zr vh Zr
 have vi:=ZU H (I3 F C') (I3 F P) Y4
 have vj:adjVcomp2 P (adjHcomp2 (Zx .zero y L) (adjHcomp2 Q1 (Zx x .zero R))) =
     Zx x y (adjComp1 x .zero y L (adjComp1 x .zero .zero 1 R)):=by
   apply Q0;intro j;have vk:=RP (x:=x) (y:=y) L R Qe ((adjHcomp2 (Zx .zero y L) (adjHcomp2 Q1 (Zx x .zero R))).1 j);have vl:=RP (x:=x) (y:=y) L R Q1 j;dsimp only[adjVcomp2,adjLData,P];change ((adjHcomp2 (Zx .zero y L) (adjHcomp2 Qe (Zx x .zero R))).1 ((adjHcomp2 (Zx .zero y L) (adjHcomp2 Q1 (Zx x .zero R))).1 j)).1=j.1;by_cases s:j.1<ordSize .zero y L;{rw[ZJ s] at vl;rw[ZJ (by omega)] at vk;omega};{rw[ZI s] at vl;by_cases V:j.1-ordSize .zero y L<1;{rw[ZH V] at vl;rw[S6 Q1] at vl;have vm:(Q1.1 ⟨0,by decide⟩).1=0:=rfl;rw[ZI (by omega),ZH (by omega)] at vk;rw[Th] at vk;omega};{rw[ZG V] at vl;rw[ZI (by omega),ZG (by omega)] at vk;omega}}
 have vn:adjVcomp2 P (adjHcomp2 (Zx .zero y L) (adjHcomp2 Q2 (Zx x .zero R))) =
     Zx x y (adjComp1 x .zero y L (adjComp1 x .zero .zero 1 R)):=by
   apply Q0;intro j;have vk:=RP (x:=x) (y:=y) L R Qe ((adjHcomp2 (Zx .zero y L) (adjHcomp2 Q2 (Zx x .zero R))).1 j);have vl:=RP (x:=x) (y:=y) L R Q2 j;dsimp only[adjVcomp2,adjLData,P];change ((adjHcomp2 (Zx .zero y L) (adjHcomp2 Qe (Zx x .zero R))).1 ((adjHcomp2 (Zx .zero y L) (adjHcomp2 Q2 (Zx x .zero R))).1 j)).1=j.1;by_cases s:j.1<ordSize .zero y L;{rw[ZJ s] at vl;rw[ZJ (by omega)] at vk;omega};{rw[ZI s] at vl;by_cases V:j.1-ordSize .zero y L<1;{rw[ZH V] at vl;rw[S6 Q2] at vl;have vm:(Q2.1 ⟨0,by decide⟩).1=1:=rfl;rw[ZI (by omega),ZH (by omega)] at vk;rw[Th] at vk;omega};{rw[ZG V] at vl;rw[ZI (by omega),ZG (by omega)] at vk;omega}}
 have vo:HEq (V3 (I3 F C') (V3 (I3 F P) Y4)) (V3 (I3 F C') (Ix F x y (adjComp1 x .zero y L (adjComp1 x .zero .zero 1 R)))):=Qd rfl rfl rfl Zr Zr (Ze ((ZF F _ _).symm.trans (Zc (p2 F) vj))) (Ze ((ZF F _ _).symm.trans (Zc (p2 F) vn)))
     Zr v0
 have vp:=TS H F (I3 F C');have vq:HEq (I3 F C') (I3 F (adjVcomp2 g e)):=(by have vr:HEq (p2 F C') (p2 F (adjVcomp2 g e)):=(by rw[← N];exact Qb F k.symm rfl C);exact QB (Zc (p1 F) k) rfl vr);have vs:HEq (Qh F W θ) (I3 F (adjVcomp2 g e)):=(by have h:=T1 F W rfl q.symm θ (a3 (adjVcomp2 g e));rw[Rm] at h;exact h);exact Zt vg (Zt vi (Zt vo (Zt vp (Zt vq vs.symm))))
lemma TT {K:Z3}(H:Zi K)(F:ZA K)(W:QN F){x y:Zo}{m n:Nat}(p:Nat)(a:p<ordSize x y m)(b:y=.one→0<p)(c:x=.one→p+1<ordSize x y m)(g:Zh x y (m+1) n)(d:(g.1 ⟨p+1,by rw[QY];omega⟩).1=(g.1 ⟨p,by rw[QY];omega⟩).1+1):let L:=QR y p
   let R:=QP x y m p
   let Y4:=Q9 F (Ix F .zero y L) (Q9 F (Qm F W) (Ix F x .zero R))
   let W7:=Qv x y m p a b c
   let g':=Qq W7.symm rfl g
   let θ:=Sz g (T0 m p a b c)
   HEq (V3 (I3 F g') Y4) (Qh F W θ):=by
 intro L R Y4 W7 g' θ;let e:=QA m p a b c Q1;let f:=QA m p a b c Q2;have h:p<ordSize x y (m+1):=by rw[QY];omega
 have i:p+1<ordSize x y (m+1):=(by rw[QY];omega);let α:=adjVcomp2 g e;have hα_p:(α.1 ⟨p,a⟩).1=(g.1 ⟨p,h⟩).1:=(by dsimp only[α,adjVcomp2,adjLData,e];have k:=Rc m p a b c Q1 ⟨p,a⟩;rw[ig (by dsimp only;omega),ip rfl] at k;have l:(Q1.1 ⟨0,by decide⟩).1=0:=rfl;exact Zc (fun u=>(g.toFun u).1) (Fx (by dsimp only;omega)))
 have o:QW α p:=
   { hp_lt:=a
     hp_bot:=b
     hp_top:=c
     hp_val:=by rw[hα_p,← d];exact(g.1 ⟨p+1,i⟩).2
     hp_mono:=by
       intro j hj;rw[hα_p,← d];dsimp only[α,adjVcomp2,adjLData,e];have k:=Rc m p a b c Q1 j;rw[ZI (by omega),ZI (by omega)] at k
       exact g.mono ⟨p+1,i⟩ _ (by dsimp only;omega) }
 have q:Rg α p o=g:=by
   apply Q0;intro j;dsimp only[Rg];by_cases r:j.1<p
   · rw[dp r];dsimp only[α,adjVcomp2,adjLData,e];have k:=Rc m p a b c Q1 ⟨j.1,by omega⟩;rw[ZJ r] at k;exact Zc (fun u=>(g.toFun u).1) (Fx (by dsimp only at k ⊢;omega))
   · rw[ZG r];by_cases s:j.1=p;{rw[ZH s,hα_p];exact Zc (fun u=>(g.toFun u).1) (Fx (by dsimp only;omega))};{rw[ZG s];by_cases t:j.1=p+1;{rw[dp t];dsimp only;rw[hα_p,← d];exact Zc (fun u=>(g.toFun u).1) (Fx (by dsimp only;omega))};{rw[dn t];dsimp only[α,adjVcomp2,adjLData,e];have v:j.1-1<ordSize x y m:=(by have w:=QY x y m;omega);have k:=Rc m p a b c Q1 ⟨j.1-1,v⟩;rw[ig (by dsimp only;omega),ig (by dsimp only;omega)] at k;exact Zc (fun u=>(g.toFun u).1) (Fx (by dsimp only at k ⊢;omega))}}
 have z:Q5 α p o=adjVcomp2 g f:=(by apply Q0;intro j;dsimp only[Q5,adjVcomp2,adjLData,f];have r:=Rc m p a b c Q2 j;by_cases A:j.1=p;{rw[ip A];dsimp only;rw[ZI (by omega),ZJ A] at r;have l:(Q2.1 ⟨0,by decide⟩).1=1:=rfl;rw[hα_p,← d];exact Zc (fun u=>(g.toFun u).1) (Fx (by dsimp only;omega))};{rw[ig A];dsimp only[α,adjVcomp2,adjLData,e];have k:=Rc m p a b c Q1 j;by_cases B:j.1<p;{rw[ZJ B] at k r;exact Zc (fun u=>(g.1 u).1) (Fx (by omega))};{rw[ZI B,ZI A] at k r;exact Zc (fun u=>(g.1 u).1) (Fx (by omega))}})
 have C:HEq (V3 (I3 F g') Y4) (Rr F W α p o):=(by have w:=(RO F W α p o).symm;have D:Qq W7.symm rfl (Rg α p o)=g':=(by dsimp only[g'];rw[q]);rw[D] at w;exact w);exact Zt C (St H F W α (adjVcomp2 g f) p o z θ).symm
def Sm {x y:Zo}{m n:Nat}(p:Nat)(a:p<ordSize x y m)(b:y=.one→0<p)(c:x=.one→p+1<ordSize x y m)(g:Zh x y (m+1) n)(d:(g.1 ⟨p,by rw[QY];omega⟩).1+2≤(g.1 ⟨p+1,by rw[QY];omega⟩).1):Zh x y (m+2) n:=
 have hs1:ordSize x y (m+1)=ordSize x y m+1:=QY x y m
 have hs2:ordSize x y (m+2)=ordSize x y (m+1)+1:=QY x y (m+1)
 { toFun:=fun j=>
     if hj1:j.1≤p then g.1 ⟨j.1,by omega⟩
     else if hj2:j.1=p+1 then ⟨(g.1 ⟨p,by omega⟩).1+1,by
       have:=(g.1 ⟨p+1,by omega⟩).2;omega⟩
     else g.1 ⟨j.1-1,by omega⟩
   mono:=by
     intro i j hij;by_cases e:i.1≤p
     · rw[ZH e]
       by_cases hj1:j.1≤p
       · rw[ZH hj1];exact g.mono _ _ hij
       · rw[ZG hj1]
         by_cases hj2:j.1=p+1
         · rw[ZH hj2]
           have f:=g.mono ⟨i.1,by omega⟩ ⟨p,by omega⟩ (by dsimp only;omega)
           dsimp only;omega
         · rw[dn hj2];exact g.mono _ _ (by dsimp only;omega)
     · rw[ZG e]
       by_cases h:i.1=p+1
       · rw[ZH h,ZG (by omega)]
         by_cases hj2:j.1=p+1
         · rw[ZH hj2]
         · rw[ZG hj2]
           have f:=g.mono ⟨p+1,by omega⟩ ⟨j.1-1,by omega⟩ (by dsimp only;omega)
           dsimp only;omega
       · rw[ZG h,ZG (by omega),ZG (by omega)];exact g.mono _ _ (by dsimp only;omega)
   presBot:=by intro hy;have k:=b hy;rw[dp (by dsimp only;omega)];exact g.presBot hy
   presTop:=by
     intro hx;have l:=c hx;rw[dn (by dsimp only;omega),dn (by dsimp only;omega)]
     have o:(⟨ordSize x y (m+2)-1-1,by omega⟩:Fin (ordSize x y (m+1))) =
         ⟨ordSize x y (m+1)-1,by omega⟩:=Fx (by dsimp only;omega)
     rw[o];exact g.presTop hx }
lemma SJ {K:Z3}(H:Zi K)(F:ZA K)(W:QN F){x y:Zo}{m n:Nat}(p:Nat)(a:p<ordSize x y m)(b:y=.one→0<p)(c:x=.one→p+1<ordSize x y m)(g2:Zh x y (m+2) n)(u:Zh .zero .zero 2 3)(sA sB:Zh .zero .zero 1 3)(hA:adjVcomp2 u Q1=sA)(hB:adjVcomp2 u Q2=sB):let L:=QR y p
  let R:=QP x y m p
  let δ:=Qm F W
  let wL:=Ix F .zero y L
  let wR:=Ix F x .zero R
  let Y4:=Q9 F wL (Q9 F δ wR)
  let W7:=Qv x y m p a b c
  let hcod2:=TP x y m p 3 a b c
  let g2':=Qq hcod2.symm rfl g2
  let U_raw:=adjHcomp2 (Zx .zero y L) (adjHcomp2 u (Zx x .zero R))
  let gu':=Qq W7.symm rfl (adjVcomp2 g2 (Qq W7 hcod2 U_raw))
  HEq (V3 (I3 F g2') (Q9 F wL (Q9 F (RQ F hA hB (I3 F u) δ) wR)))
    (V3 (I3 F gu') Y4):=by
 intro L R δ wL wR Y4 W7 hcod2 g2' U_raw gu';have d:adjVcomp2 g2' U_raw=gu':=by apply Q0;intro j;dsimp only[adjVcomp2,adjLData,g2',gu'];rw[Qi W7.symm rfl _ j ⟨j.1,by rw[← W7];exact j.2⟩ rfl];dsimp only[adjVcomp2,adjLData];rw[Qi hcod2.symm rfl g2 _ ⟨(U_raw.1 j).1,by rw[← hcod2];exact(U_raw.1 j).2⟩ rfl];have e:=Qi W7 hcod2 U_raw ⟨j.1,by rw[← W7];exact j.2⟩ j rfl;exact Zc (fun k=>(g2.1 k).1) (Fx e.symm)
 have f:HEq (Q9 F wL (Q9 F (RQ F hA hB (I3 F u) δ) wR))
   (H3 wL (H3 (V3 (I3 F u) δ) wR)):=by
  have g:=R5 F wL (RQ F hA hB (I3 F u) δ) wR;have e:=Rp F hA hB (I3 F u) δ;have h:p2 F sA=K.vcomp2 (p2 F u) (p2 F Q1):=(by rw[← hA];exact ZF F _ _);have i:p2 F sB=K.vcomp2 (p2 F u) (p2 F Q2):=(by rw[← hB];exact ZF F _ _);exact Zt g (Qw rfl rfl rfl rfl Zr Zr (Q4 rfl rfl rfl rfl (Ze h) Zr) (Q4 rfl rfl rfl rfl (Ze i) Zr) Zr (Qw rfl rfl rfl rfl (Ze h) (Ze i) Zr Zr e Zr))
 have l:HEq (H3 wL (H3 (V3 (I3 F u) δ) wR))
   (V3 (H3 wL (H3 (I3 F u) wR)) (H3 wL (H3 δ wR))):=by
  have o:=ZX H wL wL (H3 (I3 F u) wR) (H3 δ wR);have q:=ZX H (I3 F u) δ wR wR;have r:HEq (V3 wL wL) wL:=Sl H F wL;have s:HEq (V3 wR wR) wR:=Sl H F wR;have t:HEq (H3 (V3 (I3 F u) δ) wR) (V3 (H3 (I3 F u) wR) (H3 δ wR)):=Zt (Qw rfl rfl rfl rfl Zr Zr (Ze (R2 H F _).symm) (Ze (R2 H F _).symm) Zr s.symm) q
  exact Zt (Qw rfl rfl rfl rfl (Ze (R2 H F _).symm) (Ze (R2 H F _).symm) (Ze (by rw[← ZO H,R2 H F])) (Ze (by rw[← ZO H,R2 H F]))
   r.symm t) o
 have v:HEq (V3 (H3 wL (H3 (I3 F u) wR)) (H3 wL (H3 δ wR)))
   (V3 (I3 F U_raw) Y4):=by
  have w:HEq (H3 wL (H3 (I3 F u) wR)) (I3 F U_raw):=(by have o:=(QH H F (Zx .zero y L) (adjHcomp2 u (Zx x .zero R))).symm;have q:=(QH H F u (Zx x .zero R)).symm;exact Zt (Qw rfl rfl (Q8 F _ _).symm (Q8 F _ _).symm Zr Zr (ZE F _ _).symm (ZE F _ _).symm Zr q) o)
  exact Qd ((Zc (K.comp1 _) (Q8 F _ _).symm).trans (Q8 F _ _).symm) ((Zc (K.comp1 _) (Q8 F _ _).symm).trans (Q8 F _ _).symm) ((Zc (K.comp1 _) (Q8 F _ _).symm).trans (Q8 F _ _).symm) (Zt (Q4 rfl rfl (Q8 F _ _).symm (Q8 F _ _).symm Zr (ZE F _ _).symm) (ZE F _ _).symm) (Zt (Q4 rfl rfl (Q8 F _ _).symm (Q8 F _ _).symm Zr (ZE F _ _).symm) (ZE F _ _).symm) (Zt (Q4 rfl rfl (Q8 F _ _).symm (Q8 F _ _).symm Zr (ZE F _ _).symm) (ZE F _ _).symm) (Zt (Q4 rfl rfl (Q8 F _ _).symm (Q8 F _ _).symm Zr (ZE F _ _).symm) (ZE F _ _).symm)
   w (R5 F wL δ wR).symm
 have A:=Zt f (Zt l v)
 have B:HEq (p2 F (adjHcomp2 (Zx .zero y L) (adjHcomp2 sA (Zx x .zero R))))
   (K.vcomp2 (p2 F U_raw) (p2 F (adjHcomp2 (Zx .zero y L) (adjHcomp2 Q1 (Zx x .zero R))))):=by
  have h:p2 F sA=K.vcomp2 (p2 F u) (p2 F Q1):=(by rw[← hA];exact ZF F _ _);have r:=R2 H F (Zx .zero y L);have s:=R2 H F (Zx x .zero R);have o:=Zt (ZE F (Zx .zero y L) (adjHcomp2 sA (Zx x .zero R))) (Q4 rfl rfl (Q8 F (x:=x) (y:=.zero) (z:=.zero) 1 R) (Q8 F (x:=x) (y:=.zero) (z:=.zero) 3 R) Zr (Zt (ZE F sA (Zx x .zero R)) (Q4 rfl rfl rfl rfl (Ze h) Zr)))
  have q:K.hcomp2 (Px F .zero y L) (K.hcomp2 (K.vcomp2 (p2 F u) (p2 F Q1)) (Px F x .zero R))=K.vcomp2 (K.hcomp2 (Px F .zero y L) (K.hcomp2 (p2 F u) (Px F x .zero R)))
        (K.hcomp2 (Px F .zero y L) (K.hcomp2 (p2 F Q1) (Px F x .zero R))):=by
   rw[← ZO H,← ZO H,r,s]
  have C:=QE ((Zc (K.comp1 (p1 F L)) (Q8 F (x:=x) (y:=.zero) (z:=.zero) 1 R).symm).trans (Q8 F (x:=x) (y:=.zero) (z:=y) L (adjComp1 (x:=x) (y:=.zero) (z:=.zero) 1 R)).symm) ((Zc (K.comp1 (p1 F L)) (Q8 F (x:=x) (y:=.zero) (z:=.zero) 2 R).symm).trans (Q8 F (x:=x) (y:=.zero) (z:=y) L (adjComp1 (x:=x) (y:=.zero) (z:=.zero) 2 R)).symm) ((Zc (K.comp1 (p1 F L)) (Q8 F (x:=x) (y:=.zero) (z:=.zero) 3 R).symm).trans (Q8 F (x:=x) (y:=.zero) (z:=y) L (adjComp1 (x:=x) (y:=.zero) (z:=.zero) 3 R)).symm) (Zt (Q4 rfl rfl (Q8 F (x:=x) (y:=.zero) (z:=.zero) 2 R).symm (Q8 F (x:=x) (y:=.zero) (z:=.zero) 3 R).symm Zr (ZE F u (Zx x .zero R)).symm) (ZE F (Zx .zero y L) (adjHcomp2 u (Zx x .zero R))).symm) (Zt (Q4 rfl rfl (Q8 F (x:=x) (y:=.zero) (z:=.zero) 1 R).symm (Q8 F (x:=x) (y:=.zero) (z:=.zero) 2 R).symm Zr (ZE F Q1 (Zx x .zero R)).symm) (ZE F (Zx .zero y L) (adjHcomp2 Q1 (Zx x .zero R))).symm);exact Zt o (Zt (Ze q) C)
 have D:HEq (p2 F (adjHcomp2 (Zx .zero y L) (adjHcomp2 sB (Zx x .zero R))))
   (K.vcomp2 (p2 F U_raw) (p2 F (adjHcomp2 (Zx .zero y L) (adjHcomp2 Q2 (Zx x .zero R))))):=by
  have i:p2 F sB=K.vcomp2 (p2 F u) (p2 F Q2):=(by rw[← hB];exact ZF F _ _);have r:=R2 H F (Zx .zero y L);have s:=R2 H F (Zx x .zero R);have o:=Zt (ZE F (Zx .zero y L) (adjHcomp2 sB (Zx x .zero R))) (Q4 rfl rfl (Q8 F (x:=x) (y:=.zero) (z:=.zero) 1 R) (Q8 F (x:=x) (y:=.zero) (z:=.zero) 3 R) Zr (Zt (ZE F sB (Zx x .zero R)) (Q4 rfl rfl rfl rfl (Ze i) Zr)))
  have q:K.hcomp2 (Px F .zero y L) (K.hcomp2 (K.vcomp2 (p2 F u) (p2 F Q2)) (Px F x .zero R))=K.vcomp2 (K.hcomp2 (Px F .zero y L) (K.hcomp2 (p2 F u) (Px F x .zero R)))
        (K.hcomp2 (Px F .zero y L) (K.hcomp2 (p2 F Q2) (Px F x .zero R))):=by
   rw[← ZO H,← ZO H,r,s]
  have C:=QE ((Zc (K.comp1 (p1 F L)) (Q8 F (x:=x) (y:=.zero) (z:=.zero) 1 R).symm).trans (Q8 F (x:=x) (y:=.zero) (z:=y) L (adjComp1 (x:=x) (y:=.zero) (z:=.zero) 1 R)).symm) ((Zc (K.comp1 (p1 F L)) (Q8 F (x:=x) (y:=.zero) (z:=.zero) 2 R).symm).trans (Q8 F (x:=x) (y:=.zero) (z:=y) L (adjComp1 (x:=x) (y:=.zero) (z:=.zero) 2 R)).symm) ((Zc (K.comp1 (p1 F L)) (Q8 F (x:=x) (y:=.zero) (z:=.zero) 3 R).symm).trans (Q8 F (x:=x) (y:=.zero) (z:=y) L (adjComp1 (x:=x) (y:=.zero) (z:=.zero) 3 R)).symm) (Zt (Q4 rfl rfl (Q8 F (x:=x) (y:=.zero) (z:=.zero) 2 R).symm (Q8 F (x:=x) (y:=.zero) (z:=.zero) 3 R).symm Zr (ZE F u (Zx x .zero R)).symm) (ZE F (Zx .zero y L) (adjHcomp2 u (Zx x .zero R))).symm) (Zt (Q4 rfl rfl (Q8 F (x:=x) (y:=.zero) (z:=.zero) 1 R).symm (Q8 F (x:=x) (y:=.zero) (z:=.zero) 2 R).symm Zr (ZE F Q2 (Zx x .zero R)).symm) (ZE F (Zx .zero y L) (adjHcomp2 Q2 (Zx x .zero R))).symm);exact Zt o (Zt (Ze q) C)
 have c:HEq (V3 (I3 F g2') (Q9 F wL (Q9 F (RQ F hA hB (I3 F u) δ) wR))) (V3 (I3 F g2') (V3 (I3 F U_raw) Y4)):=Qd rfl rfl rfl Zr Zr B D Zr A;have E:=(ZU H (I3 F g2') (I3 F U_raw) Y4).symm
 have G:HEq (V3 (V3 (I3 F g2') (I3 F U_raw)) Y4) (V3 (I3 F gu') Y4):=
  Qd rfl rfl rfl (by rw[← d];exact Ze (ZF F g2' U_raw).symm) (by rw[← d];exact Ze (ZF F g2' U_raw).symm)
   Zr Zr (by rw[← d];exact(QX H F g2' U_raw).symm) Zr
 exact Zt c (Zt E G)
lemma Sq {K:Z3}(H:Zi K)(F:ZA K)(W:QN F){x y:Zo}{m n:Nat}(p:Nat)(a:p<ordSize x y m)(b:y=.one→0<p)(c:x=.one→p+1<ordSize x y m)(d:Nat):∀(g:Zh x y (m+1) n),(g.1 ⟨p+1,by rw[QY];omega⟩).1-(g.1 ⟨p,by rw[QY];omega⟩).1≤d→let L:=QR y p
   let R:=QP x y m p
   let Y4:=Q9 F (Ix F .zero y L) (Q9 F (Qm F W) (Ix F x .zero R))
   let W7:=Qv x y m p a b c
   let g':=Qq W7.symm rfl g
   let θ:=Sz g (T0 m p a b c)
   HEq (V3 (I3 F g') Y4) (Qh F W θ):=by
 induction d with
|zero=>
  intro g hd;have e:p<ordSize x y (m+1):=by rw[QY];omega
  have f:p+1<ordSize x y (m+1):=(by rw[QY];omega);have h:=g.mono ⟨p,e⟩ ⟨p+1,f⟩ (by dsimp only;omega)
  exact TQ H F W p a b c g (by omega)
|succ d' ih=>
  intro g hd L R Y4 W7 g' θ;let l:=QA m p a b c Q1;let o:=QA m p a b c Q2;have e:p<ordSize x y (m+1):=by rw[QY];omega
  have f:p+1<ordSize x y (m+1):=(by rw[QY];omega);by_cases hle_d':(g.1 ⟨p+1,f⟩).1-(g.1 ⟨p,e⟩).1≤d'
  · exact ih g hle_d'
  · by_cases q:d'=0
    · have h:=g.mono ⟨p,e⟩ ⟨p+1,f⟩ (by dsimp only;omega);exact TT H F W p a b c g (by omega)
    · have r:(g.1 ⟨p,e⟩).1+2≤(g.1 ⟨p+1,f⟩).1:=by omega
      let t:=Sm p a b c g r;have v:=Qy x y m p a b c
      have w:adjComp1 x .zero y L (adjComp1 x .zero .zero 3 R)=m+2:=
       TP x y m p 3 a b c
      let t':=Qq w.symm rfl t;let z:=Qq W7 w (adjHcomp2 (Zx .zero y L) (adjHcomp2 QZ (Zx x .zero R)));let C:=Qq W7 w (adjHcomp2 (Zx .zero y L) (adjHcomp2 Rq (Zx x .zero R)));let D:=Qq W7 w (adjHcomp2 (Zx .zero y L) (adjHcomp2 R8 (Zx x .zero R)));let E:=adjVcomp2 t z;let G:=adjVcomp2 t D;have I:ordSize .zero y L=p:=RC y p b;have J:ordSize x y (m+1)=ordSize x y m+1:=QY x y m;have M:ordSize x y (m+2)=ordSize x y (m+1)+1:=QY x y (m+1)
      have N:(E.1 ⟨p,e⟩).1=(g.1 ⟨p,e⟩).1:=by
       dsimp only[E,adjVcomp2,adjLData,z];have O:=RT (x:=x) (y:=y) L R QZ W7 w ⟨p,e⟩;rw[ig (by dsimp only;omega),dp (by dsimp only;omega)] at O;rw[RX QZ _ 0] at O;have P:(QZ.1 ⟨0,by decide⟩).1=0:=rfl
       have S:(Qq W7 w (adjHcomp2 (Zx .zero y L) (adjHcomp2 QZ (Zx x .zero R)))).1 ⟨p,e⟩=⟨p,by omega⟩:=
        Fx (by dsimp only at O ⊢;omega)
       rw[S];dsimp only[t,Sm];rw[dp (by omega)]
      have T:(E.1 ⟨p+1,f⟩).1=(g.1 ⟨p,e⟩).1+1:=by
       dsimp only[E,adjVcomp2,adjLData,z];have O:=RT (x:=x) (y:=y) L R QZ W7 w ⟨p+1,f⟩;rw[ig (by dsimp only;omega),dp (by dsimp only;omega)] at O;rw[RX QZ _ 1] at O;have P:(QZ.1 ⟨1,by decide⟩).1=1:=rfl
       have S:(Qq W7 w (adjHcomp2 (Zx .zero y L) (adjHcomp2 QZ (Zx x .zero R)))).1 ⟨p+1,f⟩=⟨p+1,by omega⟩:=
        Fx (by dsimp only at O ⊢;omega)
       rw[S];dsimp only[t,Sm];rw[dn (by omega),dp rfl]
      have U:(G.1 ⟨p,e⟩).1=(g.1 ⟨p,e⟩).1+1:=by
       dsimp only[G,adjVcomp2,adjLData,D];have O:=RT (x:=x) (y:=y) L R R8 W7 w ⟨p,e⟩;rw[ig (by dsimp only;omega),dp (by dsimp only;omega)] at O;rw[RX R8 _ 0] at O;have P:(R8.1 ⟨0,by decide⟩).1=1:=rfl
       have S:(Qq W7 w (adjHcomp2 (Zx .zero y L) (adjHcomp2 R8 (Zx x .zero R)))).1 ⟨p,e⟩=⟨p+1,by omega⟩:=
        Fx (by dsimp only at O ⊢;omega)
       rw[S];dsimp only[t,Sm];rw[dn (by omega),dp rfl]
      have V:(G.1 ⟨p+1,f⟩).1=(g.1 ⟨p+1,f⟩).1:=by
       dsimp only[G,adjVcomp2,adjLData,D];have O:=RT (x:=x) (y:=y) L R R8 W7 w ⟨p+1,f⟩;rw[ig (by dsimp only;omega),dp (by dsimp only;omega)] at O;rw[RX R8 _ 1] at O;have P:(R8.1 ⟨1,by decide⟩).1=2:=rfl
       have S:(Qq W7 w (adjHcomp2 (Zx .zero y L) (adjHcomp2 R8 (Zx x .zero R)))).1 ⟨p+1,f⟩=⟨p+2,by omega⟩:=
        Fx (by dsimp only at O ⊢;omega)
       rw[S];dsimp only[t,Sm];rw[dn (by omega),dn (by omega)];exact Zc (fun u=>(g.toFun u).1) (Fx (by dsimp only;omega))
      have X:adjVcomp2 t C=g:=by
       apply Q0;intro j;dsimp only[adjVcomp2,adjLData,C];have O:=RT (x:=x) (y:=y) L R Rq W7 w j;by_cases Y:j.1<p
       · rw[ZJ (by omega)] at O
         have S:(Qq W7 w (adjHcomp2 (Zx .zero y L) (adjHcomp2 Rq (Zx x .zero R)))).1 j=⟨j.1,by omega⟩:=
          Fx (by dsimp only;omega)
         rw[S];dsimp only[t,Sm];rw[dp (by omega)]
       · rw[ZI (by omega)] at O
         by_cases h2:j.1=p
         · rw[ZH (by omega)] at O
           rw[RX Rq _ 0] at O;have P:(Rq.1 ⟨0,by decide⟩).1=0:=rfl
           have S:(Qq W7 w (adjHcomp2 (Zx .zero y L) (adjHcomp2 Rq (Zx x .zero R)))).1 j=⟨p,by omega⟩:=
            Fx (by dsimp only;omega)
           rw[S];dsimp only[t,Sm];rw[dp (by omega)];exact Zc (fun u=>(g.toFun u).1) (Fx (by dsimp only;omega))
         · by_cases h3:j.1=p+1
           · rw[ZH (by omega)] at O
             rw[RX Rq _ 1] at O;have P:(Rq.1 ⟨1,by decide⟩).1=2:=rfl
             have S:(Qq W7 w (adjHcomp2 (Zx .zero y L) (adjHcomp2 Rq (Zx x .zero R)))).1 j=⟨p+2,by omega⟩:=
              Fx (by dsimp only;omega)
             rw[S];dsimp only[t,Sm];rw[dn (by omega),dn (by omega)];exact Zc (fun u=>(g.toFun u).1) (Fx (by dsimp only;omega))
           · rw[ZG (by omega)] at O
             have S:(Qq W7 w (adjHcomp2 (Zx .zero y L) (adjHcomp2 Rq (Zx x .zero R)))).1 j=⟨j.1+1,by omega⟩:=
              Fx (by dsimp only;omega)
             rw[S];dsimp only[t,Sm];rw[dn (by omega),dn (by omega)];exact Zc (fun u=>(g.toFun u).1) (Fx (by dsimp only;omega))
      have v2:=ih E (by rw[N,T];omega);have v3:=ih G (by rw[U,V];omega)
      have v4:adjVcomp2 E l=adjVcomp2 g l:=by
       apply Q0;intro j;dsimp only[E,adjVcomp2,adjLData,z,l];have h0:=Rc m p a b c Q1 j;have O:=RT (x:=x) (y:=y) L R QZ W7 w ((QA m p a b c Q1).1 j);by_cases v6:j.1<p
       · rw[ZJ v6] at h0;rw[ZJ (by omega)] at O
         have S:(Qq W7 w (adjHcomp2 (Zx .zero y L) (adjHcomp2 QZ (Zx x .zero R)))).1 ((QA m p a b c Q1).toFun j)=⟨j.1,by omega⟩:=Fx (by dsimp only;omega)
         rw[S];dsimp only[t,Sm];rw[dp (by omega)];exact Zc (fun u=>(g.toFun u).1) (Fx (by dsimp only;omega))
       · rw[ZI v6] at h0
         by_cases v7:j.1=p
         · rw[ZJ v7] at h0
           have h0':((QA m p a b c Q1).1 j).1=p:=(by have:(Q1.1 ⟨0,by decide⟩).1=0:=rfl;omega);rw[ZI (by omega),ZH (by omega)] at O;rw[RX QZ _ 0] at O;have P:(QZ.1 ⟨0,by decide⟩).1=0:=rfl;have S:(Qq W7 w (adjHcomp2 (Zx .zero y L) (adjHcomp2 QZ (Zx x .zero R)))).1 ((QA m p a b c Q1).toFun j)=⟨p,by omega⟩:=Fx (by dsimp only;omega)
           rw[S];dsimp only[t,Sm];rw[dp (by omega)];exact Zc (fun u=>(g.toFun u).1) (Fx (by dsimp only;omega))
         · rw[ZI v7] at h0
           rw[ZI (by omega),ZG (by omega)] at O;have S:(Qq W7 w (adjHcomp2 (Zx .zero y L) (adjHcomp2 QZ (Zx x .zero R)))).1 ((QA m p a b c Q1).toFun j)=⟨j.1+2,by omega⟩:=Fx (by dsimp only;omega)
           rw[S];dsimp only[t,Sm];rw[dn (by omega),dn (by omega)];exact Zc (fun u=>(g.toFun u).1) (Fx (by dsimp only;omega))
      have v8:adjVcomp2 E o=adjVcomp2 G l:=by apply Q0;intro j;dsimp only[E,G,adjVcomp2,adjLData,z,D,l,o];have Y:=Rc m p a b c Q2 j;have h0:=Rc m p a b c Q1 j;have v9:=RT (x:=x) (y:=y) L R QZ W7 w ((QA m p a b c Q2).1 j);have va:=RT (x:=x) (y:=y) L R R8 W7 w ((QA m p a b c Q1).1 j);by_cases v6:j.1<p;{rw[ZJ v6] at h0 Y;rw[ZJ (by omega)] at v9 va;exact Zc (fun u=>(t.1 u).1) (Fx (by omega))};{rw[ZI v6] at h0 Y;by_cases v7:j.1=p;{rw[ZJ v7] at h0 Y;have h0':((QA m p a b c Q1).1 j).1=p:=(by have:(Q1.1 ⟨0,by decide⟩).1=0:=rfl;omega);have Y':((QA m p a b c Q2).1 j).1=p+1:=(by have:(Q2.1 ⟨0,by decide⟩).1=1:=rfl;omega);rw[ZI (by omega),ZH (by omega)] at v9 va;rw[RX QZ _ 1] at v9;rw[RX R8 _ 0] at va;have vb:(QZ.1 ⟨1,by decide⟩).1=1:=rfl;have vc:(R8.1 ⟨0,by decide⟩).1=1:=rfl;exact Zc (fun u=>(t.1 u).1) (Fx (by omega))};{rw[ZI v7] at h0 Y;rw[ZI (by omega),ZG (by omega)] at v9 va;exact Zc (fun u=>(t.1 u).1) (Fx (by omega))}}
      have vd:adjVcomp2 G o=adjVcomp2 g o:=by
       apply Q0;intro j;dsimp only[G,adjVcomp2,adjLData,D,o];have Y:=Rc m p a b c Q2 j;have O:=RT (x:=x) (y:=y) L R R8 W7 w ((QA m p a b c Q2).1 j);by_cases v6:j.1<p
       · rw[ZJ v6] at Y;rw[ZJ (by omega)] at O
         have S:(Qq W7 w (adjHcomp2 (Zx .zero y L) (adjHcomp2 R8 (Zx x .zero R)))).1 ((QA m p a b c Q2).toFun j)=⟨j.1,by omega⟩:=Fx (by dsimp only;omega)
         rw[S];dsimp only[t,Sm];rw[dp (by omega)];exact Zc (fun u=>(g.toFun u).1) (Fx (by dsimp only;omega))
       · rw[ZI v6] at Y
         by_cases v7:j.1=p
         · rw[ZJ v7] at Y
           have Y':((QA m p a b c Q2).1 j).1=p+1:=(by have:(Q2.1 ⟨0,by decide⟩).1=1:=rfl;omega);rw[ZI (by omega),ZH (by omega)] at O;rw[RX R8 _ 1] at O;have P:(R8.1 ⟨1,by decide⟩).1=2:=rfl;have S:(Qq W7 w (adjHcomp2 (Zx .zero y L) (adjHcomp2 R8 (Zx x .zero R)))).1 ((QA m p a b c Q2).toFun j)=⟨p+2,by omega⟩:=Fx (by dsimp only;omega)
           rw[S];dsimp only[t,Sm];rw[dn (by omega),dn (by omega)];exact Zc (fun u=>(g.toFun u).1) (Fx (by dsimp only;omega))
         · rw[ZI v7] at Y
           rw[ZI (by omega),ZG (by omega)] at O;have S:(Qq W7 w (adjHcomp2 (Zx .zero y L) (adjHcomp2 R8 (Zx x .zero R)))).1 ((QA m p a b c Q2).toFun j)=⟨j.1+2,by omega⟩:=Fx (by dsimp only;omega)
           rw[S];dsimp only[t,Sm];rw[dn (by omega),dn (by omega)];exact Zc (fun u=>(g.toFun u).1) (Fx (by dsimp only;omega))
      let δ:=Qm F W;let wL:=Ix F .zero y L;let wR:=Ix F x .zero R;let s0:Zh .zero .zero 1 3:=adjVcomp2 QZ Q1;let s1:Zh .zero .zero 1 3:=adjVcomp2 QZ Q2;let s2:Zh .zero .zero 1 3:=adjVcomp2 R8 Q2
      have vj:adjVcomp2 R8 Q1=s1:=Q0 (by intro i;fin_cases i<;>rfl)
      have vk:adjVcomp2 Rq Q1=s0:=Q0 (by intro i;fin_cases i<;>rfl)
      have vl:adjVcomp2 Rq Q2=s2:=Q0 (by intro i;fin_cases i<;>rfl)
      let vm:M3 F s0 s1:=RQ F rfl rfl (I3 F QZ) δ;let vn:M3 F s1 s2:=RQ F vj rfl (I3 F R8) δ;let vo:M3 F s0 s2:=RQ F vk vl (I3 F Rq) δ;have vp:K.mcomp3 vn vm=vo:=Ur H F W;have vq:=SJ H F W p a b c t QZ s0 s1 rfl rfl;have vr:=SJ H F W p a b c t R8 s1 s2 vj rfl;have vs:=SJ H F W p a b c t Rq s0 s2 vk vl;dsimp only[C] at X;dsimp only at vs;rw[X] at vs
      have vt:K.mcomp3 (V3 (I3 F t') (Q9 F wL (Q9 F vn wR))) (V3 (I3 F t') (Q9 F wL (Q9 F vm wR))) =
        V3 (I3 F t') (Q9 F wL (Q9 F vo wR)):=by
       rw[← Z0 H,ZT H];congr 1;apply Zq;have ha:=R5 F wL vn wR;have hb:=R5 F wL vm wR;have hc:=R5 F wL vo wR
       have v9:HEq (K.mcomp3 (Q9 F wL (Q9 F vn wR)) (Q9 F wL (Q9 F vm wR))) (K.mcomp3 (H3 wL (H3 vn wR)) (H3 wL (H3 vm wR))):=Ri ((Q8 F _ _).trans (Zc (K.comp1 _) (Q8 F _ _))) ((Q8 F _ _).trans (Zc (K.comp1 _) (Q8 F _ _))) (Zt (ZE F _ _) (Q4 rfl rfl (Q8 F _ _) (Q8 F _ _) Zr (ZE F _ _))) (Zt (ZE F _ _) (Q4 rfl rfl (Q8 F _ _) (Q8 F _ _) Zr (ZE F _ _))) (Zt (ZE F _ _) (Q4 rfl rfl (Q8 F _ _) (Q8 F _ _) Zr (ZE F _ _)))
         ha hb
       have va:K.mcomp3 (H3 wL (H3 vn wR)) (H3 wL (H3 vm wR)) =
         H3 wL (H3 vo wR):=by
        rw[← H.hcomp3_mcomp3,ZT H,← H.hcomp3_mcomp3,ZT H,vp]
       exact Zt v9 (Zt (Ze va) hc.symm)
      let θ01:=Sz E (T0 m p a b c);let θ12:=Sz G (T0 m p a b c)
      let θ01':ZC (A:=x) (B:=y) (adjVcomp2 g l) (adjVcomp2 E o):=
       PLift.up fun i=>by rw[← v4];exact θ01.down i
      let θ12':ZC (A:=x) (B:=y) (adjVcomp2 E o) (adjVcomp2 g o):=
       PLift.up fun i=>by rw[v8,← vd];exact θ12.down i
      have vx:=Zt vr (Zt v3 (T1 F W v8.symm vd θ12 θ12'));have vy:=Zt vq (Zt v2 (T1 F W v4 rfl θ01 θ01'))
      have vz:∀(s:Zh .zero .zero 1 3) (u:Zh .zero .zero 2 3) (h_u:Zh .zero .zero 1 2) (h_eq:adjVcomp2 u h_u=s),
        Qq v rfl (adjVcomp2 t' (adjHcomp2 (Zx .zero y L) (adjHcomp2 s (Zx x .zero R)))) =
        adjVcomp2 (adjVcomp2 t (Qq W7 w (adjHcomp2 (Zx .zero y L) (adjHcomp2 u (Zx x .zero R)))))
         (QA m p a b c h_u):=by
       intro s u h_u h_eq;apply Q0;intro j;rw[Qi v rfl _ j ⟨j.1,by rw[v];exact j.2⟩ rfl];dsimp only[adjVcomp2,adjLData,t'];rw[Qi w.symm rfl t _ ⟨_,by rw[← w];exact((adjHcomp2 _ _).1 _).2⟩ rfl];have hh:=Rc m p a b c h_u j;have v9:=RP (x:=x) (y:=y) L R s ⟨j.1,by rw[v];exact j.2⟩;have va:=RT (x:=x) (y:=y) L R u W7 w ((QA m p a b c h_u).1 j);apply Zc (fun k=>(t.1 k).1);apply Fx;rw[v9,va];by_cases v6:j.1<p
       · rw[ZJ v6] at hh;rw[ip (by dsimp only;omega),ip (by omega)];dsimp only;omega
       · rw[ZI v6] at hh
         by_cases v7:j.1=p
         · rw[ZJ v7] at hh
           have vB:(h_u.1 ⟨0,by decide⟩).1<2:=(h_u.1 ⟨0,by decide⟩).2;rw[ig (by dsimp only;omega),dp (by dsimp only;omega)];rw[ZI (by omega),ZH (by omega)];rw[S6 s]
           have vC:(s.1 ⟨0,by decide⟩).1 =
             (u.1 ⟨((QA m p a b c h_u).1 j).1-ordSize .zero y L,by omega⟩).1:=by
            rw[← h_eq];dsimp only[adjVcomp2,adjLData];exact Zc (fun k=>(u.toFun k).1) (Fx (by dsimp only;omega))
           omega
         · rw[ZI v7] at hh;rw[ig (by dsimp only;omega),dn (by dsimp only;omega)];rw[ZI (by omega),ZG (by omega)];dsimp only;omega
      have vD:HEq (V3 (I3 F t') (Q9 F wL (Q9 F vo wR)))
        (K.mcomp3 (Qh F W θ12') (Qh F W θ01')):=by
       rw[← vt]
       exact Ri (Zc (p1 F) v) rfl (Zt (Ze (ZF F _ _).symm) (Zt (Qb F v rfl _).symm (Ze (Zc (p2 F) ((vz s0 QZ Q1 rfl).trans v4))))) (Zt (Ze (ZF F _ _).symm) (Zt (Qb F v rfl _).symm (Ze (Zc (p2 F) (vz s1 QZ Q2 rfl))))) (Zt (Ze (ZF F _ _).symm) (Zt (Qb F v rfl _).symm (Ze (Zc (p2 F) ((vz s2 R8 Q2 rfl).trans vd)))))
        vx vy
      rw[← RM H F W θ12' θ01'] at vD;exact Zt vs.symm vD
lemma Sc {K:Z3} (H:Zi K) (F:ZA K) (W:QN F) {x y:Zo} {m n k:Nat} (γ:Zh x y n k) {α β:Zh x y m n} (θ:ZC (A:=x) (B:=y) α β) :
  HEq (V3 (I3 F γ) (Qh F W θ))
    (Qh F W (Sz γ θ)):=by
 have a:∀(d:Nat) (α:Zh x y m n) (θ:ZC (A:=x) (B:=y) α β),
   QM α β=d →
   HEq (V3 (I3 F γ) (Qh F W θ))
     (Qh F W (Sz γ θ)):=by
  intro d;induction d with
 |zero=>
   intro α θ hd
   have hαβ:α=β:=Q0 (fun i=>by
    have b:=(Rw θ.down).mp hd i;omega)
   subst hαβ;have c:Qh F W θ=I3 F α:=Rm F W α;have e:Qh F W (Sz γ θ)=I3 F (adjVcomp2 γ α):=Rm F W (adjVcomp2 γ α);rw[c,e];exact(QX H F γ α).symm
 |succ d' ih=>
   intro α θ hd;have f:0<QM α β:=by omega
   let p:=RI (ordSize x y m) (fun i=>(α.1 i).1) (fun i=>(β.1 i).1);have l:=QU θ f;let o:QW α p:=l.elim (fun o _=>o);let q:∀ i,((Q5 α p o).1 i).1≤(β.1 i).1:=l.elim (fun _ h=>h.1);have r:QM (Q5 α p o) β=d':=(by have h:QM (Q5 α p o) β+1=QM α β:=l.elim (fun _ h=>h.2);omega);let Y3:ZC (A:=x) (B:=y) (Q5 α p o) β:=⟨q⟩;have s:Qh F W θ=K.mcomp3 (Qh F W Y3) (Rr F W α p o):=Sg F W θ f
   have hstep:HEq (V3 (I3 F γ) (Rr F W α p o))
     (Qh F W (Sz γ (PLift.up (R7 α p o)))):=by
    let L:=QR y p;let R:=QP x y m p;let t:=Qy x y m p o.hp_lt o.hp_bot o.hp_top;let v:=Qv x y m p o.hp_lt o.hp_bot o.hp_top;let g':=Qq v.symm rfl (Rg α p o);let w:=Q9 F (Ix F .zero y L) (Q9 F (Qm F W) (Ix F x .zero R))
    have z:HEq (V3 (I3 F γ) (Rr F W α p o)) (V3 (I3 F γ) (V3 (I3 F g') w)):=Qd (Zc (p1 F) t.symm) rfl rfl
      Zr Zr (Zt (Ze ((Zc (p2 F) (Rn α p o).symm).trans (ZF F _ _))) (QE (Zc (p1 F) t.symm) (Zc (p1 F) v.symm) rfl (Qb F v.symm rfl (Rg α p o)).symm (Qb F t v (adjHcomp2 (Zx .zero y L) (adjHcomp2 Q1 (Zx x .zero R)))))) (Zt (Ze ((Zc (p2 F) (Rt α p o).symm).trans (ZF F _ _))) (QE (Zc (p1 F) t.symm) (Zc (p1 F) v.symm) rfl (Qb F v.symm rfl (Rg α p o)).symm (Qb F t v (adjHcomp2 (Zx .zero y L) (adjHcomp2 Q2 (Zx x .zero R))))))
      Zr (RO F W α p o)
    have C:=(ZU H (I3 F γ) (I3 F g') w).symm;let γg:=adjVcomp2 γ (Rg α p o);let γg':=Qq v.symm rfl γg;have hγg_eq:adjVcomp2 γ g'=γg':=(by apply Q0;intro j;have D:=Qi v.symm rfl (Rg α p o) j ⟨j.1,by rw[← v];exact j.2⟩ rfl;have E:=Qi v.symm rfl γg j ⟨j.1,by rw[← v];exact j.2⟩ rfl;dsimp only[adjVcomp2,adjLData,g',γg,γg'] at D E ⊢;rw[E];exact Zc (fun u=>(γ.1 u).1) (Fx D))
    have G:HEq (V3 (V3 (I3 F γ) (I3 F g')) w) (V3 (I3 F γg') w):=
     Qd rfl rfl rfl (by rw[← hγg_eq];exact Ze (ZF F γ g').symm) (by rw[← hγg_eq];exact Ze (ZF F γ g').symm)
      Zr Zr (by rw[← hγg_eq];exact(QX H F γ g').symm) Zr
    have I:=Sq H F W p o.hp_lt o.hp_bot o.hp_top ((γg.1 ⟨p+1,by have:=o.hp_lt;rw[QY];omega⟩).1-(γg.1 ⟨p,by have:=o.hp_lt;rw[QY];omega⟩).1)
     γg (nr _)
    have J:=Zc (adjVcomp2 γ) (Rn α p o);have M:=Zc (adjVcomp2 γ) (Rt α p o);exact Zt z (Zt C (Zt G (Zt I (T1 F W J M _ _))))
   have N:=ih (Q5 α p o) Y3 r;dsimp only[V3,I3];rw[s,← ZT H (K.id3 (p2 F γ)),Z0 H];have O:=Ri rfl rfl (Ze (ZF F γ α).symm) (Ze (ZF F γ (Q5 α p o)).symm) (Ze (ZF F γ β).symm) N hstep;exact Zt O (Ze (RM H F W (Sz γ Y3) (Sz γ (PLift.up (R7 α p o)))).symm)
 exact a (QM α β) α θ rfl
end OMA.S4b
namespace OMA.S4c
open OMA.S_mo_425175
open OMA.S4
open OMA.S4b
def T2 {x y:Zo} {m n k:Nat} (g:Zh x y n k) {α β:Zh x y m n} (θ:ZC (A:=x) (B:=y) α β) :
  ZC (A:=x) (B:=y) (adjVcomp2 g α) (adjVcomp2 g β):=
 PLift.up fun i=>g.mono _ _ (θ.down i)
def Rd {x y:Zo} {m n k:Nat} {α β:Zh x y n k} (θ:ZC (A:=x) (B:=y) α β) (γ:Zh x y m n) :
  ZC (A:=x) (B:=y) (adjVcomp2 α γ) (adjVcomp2 β γ):=
 PLift.up fun i=>θ.down (γ.1 i)
lemma TI (x y:Zo)(m:Nat)(hy:y=.one):0<ordSize x y m:=by subst hy;cases x<;>exact Nat.succ_pos m
lemma RN {x z:Zo}{m₁ n₁ m₂ n₂:Nat}(α:Zh .zero z m₁ n₁)(β:Zh x .zero m₂ n₂)(i:Fin (ordSize x z (adjComp1 x .zero z m₁ m₂))):((adjHcomp2 α β).1 i).1=if h:i.1<ordSize .zero z m₁ then (α.1 ⟨i.1,h⟩).1 else ordSize .zero z n₁+(β.1 ⟨i.1-ordSize .zero z m₁,by have hi:=i.2;have hsz:ordSize x z (adjComp1 x .zero z m₁ m₂)=ordSize .zero z m₁+ordSize x .zero m₂:=(by cases x<;>cases z<;>dsimp only[ordSize,adjComp1]<;>omega);omega⟩).1:=by
 by_cases h:i.1<ordSize .zero z m₁;{rw[ZH h];exact QJ α β i h};{rw[ZG h];have a:Qt .zero z m₁=ordSize .zero z m₁:=(by cases z<;>rfl);exact QD α β i (by omega)}
lemma R0 {x y:Zo}{a b:Nat}(L R:Nat)(f:Zh .zero .zero a b)(i:Fin (ordSize x y (adjComp1 x .zero y L (adjComp1 x .zero .zero a R)))):((adjHcomp2 (Zx .zero y L) (adjHcomp2 f (Zx x .zero R))).1 i).1=if h1:i.1<ordSize .zero y L then i.1 else if h2:i.1<ordSize .zero y L+ordSize .zero .zero a then ordSize .zero y L+(f.1 ⟨i.1-ordSize .zero y L,by omega⟩).1 else ordSize .zero y L+ordSize .zero .zero b+(i.1-(ordSize .zero y L+ordSize .zero .zero a)):=by
 have h1:=RN (Zx .zero y L) (adjHcomp2 f (Zx x .zero R)) i;rw[h1];by_cases c:i.1<ordSize .zero y L
 · rw[ZH c,ZH c];rfl
 · rw[ZG c,ZG c]
   have h2:=RN f (Zx x .zero R)
     ⟨i.1-ordSize .zero y L,by
       have d:=i.2
       have e:ordSize x y (adjComp1 x .zero y L (adjComp1 x .zero .zero a R)) =
           ordSize .zero y L+ordSize x .zero (adjComp1 x .zero .zero a R):=by
         cases x<;>cases y<;>dsimp only[ordSize,adjComp1]<;>omega
       omega⟩
   rw[h2];by_cases g:i.1<ordSize .zero y L+ordSize .zero .zero a;{rw[dp (by dsimp only;omega),dp g]};{rw[dn (by dsimp only;omega),dn g];dsimp only[Qo,adjLData,Zx];omega}
lemma RA {K:Z3} (F:ZA K) (W:QN F) {x y:Zo} {m n:Nat} {α₁ β₁ α₂ β₂:Zh x y m n} (hα:α₁=α₂) (hβ:β₁=β₂) (θ₁:ZC (A:=x) (B:=y) α₁ β₁) (θ₂:ZC (A:=x) (B:=y) α₂ β₂) :
  HEq (Qh F W θ₁) (Qh F W θ₂):=by
 subst hα;subst hβ;cases θ₁;cases θ₂;rfl
lemma TA {K:Z3} (F:ZA K) (W:QN F) {x y:Zo} {m₁ m₂ n₁ n₂:Nat} (hm:m₁=m₂) (hn:n₁=n₂) {α β:Zh x y m₁ n₁} (θ:ZC (A:=x) (B:=y) α β) :
  HEq (Qh F W (PLift.up (fun i=>by
     have:=θ.down ⟨i.1,by rw[hm];exact i.2⟩
     rw[Qi hm hn α i ⟨i.1,by rw[hm];exact i.2⟩ rfl,
       Qi hm hn β i ⟨i.1,by rw[hm];exact i.2⟩ rfl]
     exact this):ZC (A:=x) (B:=y) (Qq hm hn α) (Qq hm hn β)))
    (Qh F W θ):=by
 subst hm;subst hn;exact RA F W (Q0 (fun _=>rfl)) (Q0 (fun _=>rfl)) _ _
lemma ST {K:Z3}(H:Zi K)(F:ZA K)(W:QN F){x y:Zo}{m n:Nat}(α:Zh x y m n)(p:Nat)(hc:QW α p):Qh F W (PLift.up (R7 α p hc))=Rr F W α p hc:=by
 have a:QM α (Q5 α p hc)=1:=by
  have b:(α.1 ⟨p,hc.hp_lt⟩).1<((Q5 α p hc).1 ⟨p,hc.hp_lt⟩).1:=(by dsimp only[Q5];rw[ip rfl];dsimp only;omega);have c:=SD p hc.hp_lt (R7 α p hc) b;have d:QM (Q5 α p hc) (Q5 α p hc)=0:=(Rw (fun _=>nr _)).mpr (fun _=>rfl)
  have e:(fun i:Fin (ordSize x y m)=>if i.1=p then (α.1 ⟨p,hc.hp_lt⟩).1+1 else (α.1 i).1) =
    (fun i=>((Q5 α p hc).1 i).1):=by
   funext i;dsimp only[Q5];by_cases f:i.1=p;{rw[ZJ f,ZJ f]};{rw[ZI f,ZI f]}
  rw[e] at c;dsimp only[QM] at d ⊢;omega
 have g:=Sy H F W 0 (PLift.up (R7 α p hc)) a p hc (a3 (Q5 α p hc));rw[Rm F W (Q5 α p hc),ZT H] at g;exact g
lemma S7 {K:Z3}(H:Zi K){A B C D:K.Obj}{f₁ f₂ f₃:K.Hom1 C D}{g₁ g₂ g₃:K.Hom1 B C}{h₁ h₂ h₃:K.Hom1 A B}{α₁ α₂:K.Hom2 f₂ f₃}{α₃ α₄:K.Hom2 f₁ f₂}{β₁ β₂:K.Hom2 g₂ g₃}{β₃ β₄:K.Hom2 g₁ g₂}{γ₁ γ₂:K.Hom2 h₂ h₃}{γ₃ γ₄:K.Hom2 h₁ h₂}(θ₁:K.Hom3 α₁ α₂)(θ₂:K.Hom3 α₃ α₄)(φ₁:K.Hom3 β₁ β₂)(φ₂:K.Hom3 β₃ β₄)(ψ₁:K.Hom3 γ₁ γ₂)(ψ₂:K.Hom3 γ₃ γ₄):HEq (V3 (H3 θ₁ (H3 φ₁ ψ₁)) (H3 θ₂ (H3 φ₂ ψ₂))) (H3 (V3 θ₁ θ₂) (H3 (V3 φ₁ φ₂) (V3 ψ₁ ψ₂))):=Zt (ZX H θ₁ θ₂ (H3 φ₁ ψ₁) (H3 φ₂ ψ₂)).symm (Qw rfl rfl rfl rfl Zr Zr (Ze (ZO H β₁ β₃ γ₁ γ₃).symm) (Ze (ZO H β₂ β₄ γ₂ γ₄).symm) Zr (ZX H φ₁ φ₂ ψ₁ ψ₂).symm)
lemma Um (x y:Zo)(L R:Nat):ordSize x y (adjComp1 x .zero y L (adjComp1 x .zero .zero 0 R))=ordSize .zero y L+ordSize x .zero R:=by cases x<;>cases y<;>dsimp only[ordSize,adjComp1]<;>omega
lemma Rx (x y:Zo)(L R:Nat):ordSize x y (adjComp1 x .zero y L (adjComp1 x .zero .zero 1 R))=ordSize .zero y L+1+ordSize x .zero R:=by cases x<;>cases y<;>dsimp only[ordSize,adjComp1]<;>omega
lemma SA {K:Z3}(H:Zi K)(F:ZA K)(W:QN F){x y:Zo}{m n k:Nat}(α:Zh x y n k)(p:Nat)(hc:QW α p)(γ:Zh x y m n)(a:∀ j:Fin (ordSize x y m),(γ.1 j).1≠p):HEq (V3 (Rr F W α p hc) (I3 F γ)) (Qh F W (Rd (PLift.up (R7 α p hc)) γ)):=by
 let L:=QR y p;let R:=QP x y n p;have b:ordSize .zero y L=p:=RC y p hc.hp_bot;have c:adjComp1 x .zero y L (adjComp1 x .zero .zero 1 R)=n:=Qy x y n p hc.hp_lt hc.hp_bot hc.hp_top;have d:adjComp1 x .zero y L (adjComp1 x .zero .zero 2 R)=n+1:=Qv x y n p hc.hp_lt hc.hp_bot hc.hp_top;let e:=adjComp1 x .zero y L (adjComp1 x .zero .zero 0 R);have h:ordSize x y e+1=ordSize x y n:=(by have l:ordSize x y e=ordSize .zero y L+ordSize x .zero R:=Um x y L R;have o:=Rx x y L R;have o':ordSize x y (adjComp1 x .zero y L (adjComp1 x .zero .zero 1 R))=ordSize x y n:=Zc (ordSize x y) c;omega);let q:Zh x y e (adjComp1 x .zero y L (adjComp1 x .zero .zero 1 R)):=adjHcomp2 (Zx .zero y L) (adjHcomp2 adjEta (Zx x .zero R))
 let γ':Zh x y m e:=
   { toFun:=fun j=>
       if C:(γ.1 j).1<p then
         ⟨(γ.1 j).1,by have:=hc.hp_lt;omega⟩
       else
         ⟨(γ.1 j).1-1,by have:=(γ.1 j).2;have:=a j;omega⟩
     mono:=fun i j hij=>by
       have r:=γ.mono i j hij
       by_cases s:(γ.1 i).1<p;{rw[ZH s];by_cases t:(γ.1 j).1<p;{rw[ZH t];exact r};{rw[dn t];dsimp only;have:=a j;omega}};{rw[ZG s];have t:¬ ((γ.1 j).1<p):=(by omega);rw[dn t];dsimp only;omega}
     presBot:=fun hy=>by
       have v:=γ.presBot hy;have w:0<p:=hc.hp_bot hy;rw[ZH (by omega)];exact v
     presTop:=fun hx=>by
       have A:=γ.presTop hx;have B:p+1<ordSize x y n:=hc.hp_top hx
       rw[dn (by omega)];dsimp only;omega }
 have Y6:Qq rfl c (adjVcomp2 q γ')=γ:=by
   apply Q0;intro j;rw[Qi rfl c (adjVcomp2 q γ') j j rfl];have r:=R0 (x:=x) (y:=y) L R adjEta (γ'.1 j);change ((adjHcomp2 (Zx .zero y L) (adjHcomp2 adjEta (Zx x .zero R))).1 (γ'.1 j)).1=(γ.1 j).1;rw[r];have l:ordSize .zero .zero (adjLData.id1 .zero)=0:=rfl;have o:ordSize .zero .zero (adjLData.comp1 adjG adjF)=1:=rfl;by_cases C:(γ.1 j).1<p
   · have D:(γ'.toFun j).1=(γ.toFun j).1:=by dsimp only[γ'];rw[dp C]
     rw[ZH (by omega)];exact D
   · have E:=a j
     have D:(γ'.toFun j).1=(γ.toFun j).1-1:=(by dsimp only[γ'];rw[dn C])
     rw[ZG (by omega),ZG (by omega)];omega
 have G:adjVcomp2 α γ=adjVcomp2 (Q5 α p hc) γ:=(by apply Q0;intro j;dsimp only[adjVcomp2,adjLData];exact(R3 α p hc (γ.1 j) (a j)).symm)
 have I:HEq (Qh F W (Rd (PLift.up (R7 α p hc)) γ))
     (I3 F (adjVcomp2 α γ)):=by
   have r:=RA F W rfl G.symm (Rd (PLift.up (R7 α p hc)) γ) (a3 (adjVcomp2 α γ));rw[Rm F W (adjVcomp2 α γ)] at r;exact r
 let g':=Qq d.symm rfl (Rg α p hc);let J:=Ix F .zero y L;let M:=Ix F x .zero R;let N:=Q9 F J (Q9 F (Qm F W) M);let γ_cast:=Qq rfl c.symm γ;have hγ_cast_eq:γ_cast=adjVcomp2 q γ':=(by dsimp only[γ_cast];rw[← Y6];apply Q0;intro j;rw[Qi rfl c.symm _ j j rfl,Qi rfl c _ j j rfl]);have O:HEq (V3 (Rr F W α p hc) (I3 F γ)) (V3 (V3 (I3 F g') N) (I3 F γ_cast)):=Qd rfl (Zc (p1 F) c.symm) rfl (Zt (Ze ((Zc (p2 F) (Rn α p hc).symm).trans (ZF F _ _))) (QE (Zc (p1 F) c.symm) (Zc (p1 F) d.symm) rfl (Qb F d.symm rfl (Rg α p hc)).symm (Qb F c d (adjHcomp2 (Zx .zero y L) (adjHcomp2 Q1 (Zx x .zero R)))))) (Zt (Ze ((Zc (p2 F) (Rt α p hc).symm).trans (ZF F _ _))) (QE (Zc (p1 F) c.symm) (Zc (p1 F) d.symm) rfl (Qb F d.symm rfl (Rg α p hc)).symm (Qb F c d (adjHcomp2 (Zx .zero y L) (adjHcomp2 Q2 (Zx x .zero R)))))) (Qb F rfl c.symm γ).symm (Qb F rfl c.symm γ).symm (RO F W α p hc) (QB rfl (Zc (p1 F) c.symm) (Qb F rfl c.symm γ).symm);have P:=ZU H (I3 F g') N (I3 F γ_cast);have hγ_id:HEq (I3 F γ_cast) (V3 (I3 F q) (I3 F γ')):=(by rw[hγ_cast_eq];exact QX H F q γ')
 have S:HEq (V3 N (I3 F γ_cast)) (V3 (V3 N (I3 F q)) (I3 F γ')):=
   Zt (Qd rfl rfl rfl Zr Zr (by rw[hγ_cast_eq];exact Ze (ZF F q γ')) (by rw[hγ_cast_eq];exact Ze (ZF F q γ'))
       Zr hγ_id) (ZU H N (I3 F q) (I3 F γ')).symm
 have T:HEq (V3 N (I3 F q))
     (I3 F (adjVcomp2 (adjHcomp2 (Zx .zero y L) (adjHcomp2 Q1 (Zx x .zero R))) q)):=by
   have U:=R5 F J (Qm F W) M;have V:=R5 F J (I3 F adjEta) M
   have X:HEq (I3 F q)
       (H3 J (H3 (I3 F adjEta) M)):=by
     have Y:=QH H F adjEta (Zx x .zero R);have v0:=QH H F (Zx .zero y L) (adjHcomp2 adjEta (Zx x .zero R));exact Zt v0 (Qw rfl rfl (Q8 F 0 R) (Q8 F 1 R) Zr Zr (ZE F _ _) (ZE F _ _) Zr Y)
   have v1:=(Q8 F (x:=x) (y:=.zero) (z:=y) L (adjComp1 (x:=x) (y:=.zero) (z:=.zero) 0 R)).trans (Zc (K.comp1 (p1 F L)) (Q8 F (x:=x) (y:=.zero) (z:=.zero) 0 R));have v2:=(Q8 F (x:=x) (y:=.zero) (z:=y) L (adjComp1 (x:=x) (y:=.zero) (z:=.zero) 1 R)).trans (Zc (K.comp1 (p1 F L)) (Q8 F (x:=x) (y:=.zero) (z:=.zero) 1 R));have v3:=(Q8 F (x:=x) (y:=.zero) (z:=y) L (adjComp1 (x:=x) (y:=.zero) (z:=.zero) 2 R)).trans (Zc (K.comp1 (p1 F L)) (Q8 F (x:=x) (y:=.zero) (z:=.zero) 2 R))
   have v4:HEq (V3 N (I3 F q)) (V3 (H3 J (H3 (Qm F W) M)) (H3 J (H3 (I3 F adjEta) M))):=Qd v1 v2 v3 (Zt (ZE F _ _) (Q4 rfl rfl (Q8 F 1 R) (Q8 F 2 R) Zr (ZE F _ _))) (Zt (ZE F _ _) (Q4 rfl rfl (Q8 F 1 R) (Q8 F 2 R) Zr (ZE F _ _))) (Zt (ZE F _ _) (Q4 rfl rfl (Q8 F 0 R) (Q8 F 1 R) Zr (ZE F _ _))) (Zt (ZE F _ _) (Q4 rfl rfl (Q8 F 0 R) (Q8 F 1 R) Zr (ZE F _ _)))
       U X
   have v5:=S7 H J J (Qm F W) (I3 F adjEta) M M;have v6:K.vcomp2 (Px F .zero y L) (Px F .zero y L)=Px F .zero y L:=(ZF F _ _).symm.trans (Zc (p2 F) (Q0 fun _=>rfl));have v7:HEq (V3 J J) J:=Zt (QX H F (Zx .zero y L) (Zx .zero y L)).symm (QB rfl rfl (Ze (Zc (p2 F) (Q0 fun _=>rfl))));have v8:K.vcomp2 (Px F x .zero R) (Px F x .zero R)=Px F x .zero R:=(ZF F _ _).symm.trans (Zc (p2 F) (Q0 fun _=>rfl));have v9:HEq (V3 M M) M:=Zt (QX H F (Zx x .zero R) (Zx x .zero R)).symm (QB rfl rfl (Ze (Zc (p2 F) (Q0 fun _=>rfl))));have hδε:=Tc H F W;have va:adjVcomp2 Q1 adjEta=adjVcomp2 Q2 adjEta:=Q0 (fun i=>Fin.elim0 i);have vb:=Qw rfl rfl rfl rfl (Ze v6) (Ze v6) (Q4 rfl rfl rfl rfl (Ze (ZF F Q1 adjEta).symm) (Ze v8)) (Q4 rfl rfl rfl rfl (Ze ((ZF F Q2 adjEta).symm.trans (Zc (p2 F) va.symm))) (Ze v8)) v7 (Qw rfl rfl rfl rfl (Ze (ZF F Q1 adjEta).symm) (Ze ((ZF F Q2 adjEta).symm.trans (Zc (p2 F) va.symm))) (Ze v8) (Ze v8) hδε v9)
   have vc:HEq (H3 J (H3 (I3 F (adjVcomp2 Q1 adjEta)) M))
       (I3 F (adjHcomp2 (Zx .zero y L) (adjHcomp2 (adjVcomp2 Q1 adjEta) (Zx x .zero R)))):=by
     have Y:=(QH H F (adjVcomp2 Q1 adjEta) (Zx x .zero R)).symm;have v0:=(QH H F (Zx .zero y L) (adjHcomp2 (adjVcomp2 Q1 adjEta) (Zx x .zero R))).symm;exact Zt (Qw rfl rfl (Q8 F 0 R).symm (Q8 F 2 R).symm Zr Zr (ZE F _ _).symm (ZE F _ _).symm Zr Y) v0
   have vd:adjHcomp2 (Zx .zero y L) (adjHcomp2 (adjVcomp2 Q1 adjEta) (Zx x .zero R)) =
       adjVcomp2 (adjHcomp2 (Zx .zero y L) (adjHcomp2 Q1 (Zx x .zero R))) q:=by
     apply Q0;intro j;have ve:=R0 (x:=x) (y:=y) L R (adjVcomp2 Q1 adjEta) j;have vf:=R0 (x:=x) (y:=y) L R adjEta j;have vg:=R0 (x:=x) (y:=y) L R Q1 (q.1 j);change ((adjHcomp2 (Zx .zero y L) (adjHcomp2 (adjVcomp2 Q1 adjEta) (Zx x .zero R))).1 j).1=((adjHcomp2 (Zx .zero y L) (adjHcomp2 Q1 (Zx x .zero R))).1 (q.1 j)).1;rw[ve,vg];change (q.1 j).1=_ at vf;have l:ordSize .zero .zero (adjLData.id1 .zero)=0:=rfl;have o:ordSize .zero .zero 1=1:=rfl;have o':ordSize .zero .zero (adjLData.comp1 adjG adjF)=1:=rfl;have h2:ordSize .zero .zero 2=2:=rfl;by_cases t:j.1<ordSize .zero y L;{rw[ZH t] at vf ⊢;rw[ZH (by omega)];omega};{rw[ZG t,ZG (by omega)] at vf ⊢;rw[ZG (by omega),ZG (by omega)];omega}
   exact Zt v4 (Zt v5 (Zt vb (Zt vc (QB rfl rfl (Ze (Zc (p2 F) vd))))))
 let vi:=adjHcomp2 (Zx .zero y L) (adjHcomp2 Q1 (Zx x .zero R));let vj:=adjHcomp2 (Zx .zero y L) (adjHcomp2 Q2 (Zx x .zero R));have vk:adjVcomp2 vi q=adjVcomp2 vj q:=(by apply Q0;intro j;have vf:=R0 (x:=x) (y:=y) L R adjEta j;have vg:=R0 (x:=x) (y:=y) L R Q1 (q.1 j);have vl:=R0 (x:=x) (y:=y) L R Q2 (q.1 j);change ((adjHcomp2 (Zx .zero y L) (adjHcomp2 Q1 (Zx x .zero R))).1 (q.1 j)).1=((adjHcomp2 (Zx .zero y L) (adjHcomp2 Q2 (Zx x .zero R))).1 (q.1 j)).1;rw[vg,vl];change (q.1 j).1=_ at vf;have l:ordSize .zero .zero (adjLData.id1 .zero)=0:=rfl;have o:ordSize .zero .zero 1=1:=rfl;have o':ordSize .zero .zero (adjLData.comp1 adjG adjF)=1:=rfl;by_cases t:j.1<ordSize .zero y L;{rw[ZH t] at vf;rw[ZH (by omega),ZH (by omega)]};{rw[ZG t,ZG (by omega)] at vf;rw[ZG (by omega),ZG (by omega),ZG (by omega),ZG (by omega)]});have vm:HEq (V3 (V3 N (I3 F q)) (I3 F γ')) (I3 F (adjVcomp2 (adjVcomp2 vi q) γ')):=Zt (Qd rfl rfl rfl (Ze (ZF F vi q).symm) (Ze ((ZF F vj q).symm.trans (Zc (p2 F) vk.symm))) Zr Zr T Zr) (QX H F (adjVcomp2 vi q) γ').symm;have hS_γ:HEq (V3 N (I3 F γ_cast)) (I3 F (adjVcomp2 (adjVcomp2 vi q) γ')):=Zt S vm
 have vn:adjVcomp2 g' (adjVcomp2 (adjVcomp2 vi q) γ')=adjVcomp2 α γ:=by
   apply Q0;intro j;have h2:((adjVcomp2 α γ).1 j).1=((adjVcomp2 (Rg α p hc) (adjVcomp2 (QA n p hc.hp_lt hc.hp_bot hc.hp_top Q1) γ)).1 j).1:=Zc (fun f=>(f.1 (γ.1 j)).1) (Rn α p hc).symm;rw[h2];dsimp only[adjVcomp2,adjLData,g'];rw[Qi d.symm rfl (Rg α p hc) _ ⟨_,by rw[← d];exact((adjVcomp2 (adjVcomp2 vi q) γ').1 j).2⟩ rfl]
   apply Zc (fun u=>(Rg α p hc |>.1 u).1);apply Fx
   dsimp only[QA];rw[Qi c d vi (γ.1 j) ⟨(γ.1 j).1,by rw[c];exact(γ.1 j).2⟩ rfl];apply Zc (fun u=>(vi.1 u).1);apply Fx;rw[← Y6];exact(Qi rfl c (adjVcomp2 q γ') j j rfl).symm
 have vo:K.vcomp2 (p2 F vi) (p2 F γ_cast)=p2 F (adjVcomp2 (adjVcomp2 vi q) γ'):=(by rw[hγ_cast_eq];exact(ZF F vi (adjVcomp2 q γ')).symm);have vp:K.vcomp2 (p2 F vj) (p2 F γ_cast)=p2 F (adjVcomp2 (adjVcomp2 vi q) γ'):=(by rw[hγ_cast_eq];refine (ZF F vj (adjVcomp2 q γ')).symm.trans (Zc (p2 F) (Q0 fun j=>?_));exact(Zc (fun f=>(f.1 (γ'.1 j)).1) vk).symm);have vq:HEq (V3 (I3 F g') (V3 N (I3 F γ_cast))) (I3 F (adjVcomp2 α γ)):=Zt (Qd rfl rfl rfl Zr Zr (Ze vo) (Ze vp) Zr hS_γ) (Zt (QX H F g' (adjVcomp2 (adjVcomp2 vi q) γ')).symm (QB rfl rfl (Ze (Zc (p2 F) vn))));exact Zt O (Zt P (Zt vq I.symm))
lemma SE {x y:Zo}{L L' R R':Nat}(γL:Zh .zero y L' L)(γR:Zh x .zero R' R)(f:Zh .zero .zero 1 2):adjVcomp2 (adjHcomp2 (Zx .zero y L) (adjHcomp2 f (Zx x .zero R))) (adjHcomp2 γL (adjHcomp2 (Zx .zero .zero 1) γR))=adjVcomp2 (adjHcomp2 γL (adjHcomp2 (Zx .zero .zero 2) γR)) (adjHcomp2 (Zx .zero y L') (adjHcomp2 f (Zx x .zero R'))):=by
 apply Q0;intro j;have a:ordSize .zero .zero 1=1:=rfl;have b:ordSize .zero .zero 2=2:=rfl;have c:(f.1 ⟨0,by decide⟩).1<2:=(f.1 ⟨0,by decide⟩).2;change ((adjHcomp2 (Zx .zero y L) (adjHcomp2 f (Zx x .zero R))).1 ((adjHcomp2 γL (adjHcomp2 (Zx .zero .zero 1) γR)).1 j)).1=((adjHcomp2 γL (adjHcomp2 (Zx .zero .zero 2) γR)).1 ((adjHcomp2 (Zx .zero y L') (adjHcomp2 f (Zx x .zero R'))).1 j)).1;have d:=RN (x:=x) (z:=y) γL (adjHcomp2 (Zx .zero .zero 1) γR) j;have e:=R0 (x:=x) (y:=y) L' R' f j;have g:=R0 (x:=x) (y:=y) L R f ((adjHcomp2 γL (adjHcomp2 (Zx .zero .zero 1) γR)).1 j);have h:=RN (x:=x) (z:=y) γL (adjHcomp2 (Zx .zero .zero 2) γR) ((adjHcomp2 (Zx .zero y L') (adjHcomp2 f (Zx x .zero R'))).1 j);rw[g,h];by_cases i:j.1<ordSize .zero y L'
 · rw[ZH i] at d e;have k:(γL.1 ⟨j.1,i⟩).1<ordSize .zero y L:=(γL.1 ⟨j.1,i⟩).2;rw[ZH (by omega),ZH (by omega)];rw[d];exact Zc (fun u=>(γL.toFun u).1) (Fx (by dsimp only;omega))
 · rw[ZG i] at d e
   by_cases l:j.1<ordSize .zero y L'+1
   · rw[ZH (by omega)] at e
     have m:ordSize x .zero (adjComp1 x .zero .zero 1 R')=1+ordSize x .zero R':=(by cases x<;>dsimp only[ordSize,adjComp1]<;>omega)
     have n:=RN (x:=x) (z:=.zero) (Zx .zero .zero 1) γR
      ⟨j.1-ordSize .zero y L',by have:=j.2;have:=Rx x y L' R';omega⟩
     rw[dp (by dsimp only;omega)] at n;have o:((adjHcomp2 γL (adjHcomp2 (Zx .zero .zero 1) γR)).1 j).1=ordSize .zero y L:=by rw[d,n];dsimp only[Qo,adjLData,Zx];omega
     rw[S6 f] at e;rw[ZG (by omega),ZH (by omega),ZG (by omega)];rw[S6 f];have p:ordSize x .zero (adjComp1 x .zero .zero 2 R')=2+ordSize x .zero R':=by cases x<;>dsimp only[ordSize,adjComp1]<;>omega
     have q:=RN (x:=x) (z:=.zero) (Zx .zero .zero 2) γR
      ⟨((adjHcomp2 (Zx .zero y L') (adjHcomp2 f (Zx x .zero R'))).1 j).1-ordSize .zero y L',
       by omega⟩
     rw[dp (by dsimp only;omega)] at q
     have q':((adjHcomp2 (Zx .zero .zero 2) γR).1 ⟨((adjHcomp2 (Zx .zero y L') (adjHcomp2 f (Zx x .zero R'))).1 j).1-ordSize .zero y L',
        by omega⟩).1=((adjHcomp2 (Zx .zero y L') (adjHcomp2 f (Zx x .zero R'))).1 j).1-ordSize .zero y L':=
      q
     omega
   · rw[ZG (by omega)] at e
     have m:ordSize x .zero (adjComp1 x .zero .zero 1 R')=1+ordSize x .zero R':=(by cases x<;>dsimp only[ordSize,adjComp1]<;>omega)
     have n:=RN (x:=x) (z:=.zero) (Zx .zero .zero 1) γR
      ⟨j.1-ordSize .zero y L',by have:=j.2;have:=Rx x y L' R';omega⟩
     rw[dn (by dsimp only;omega)] at n
     have n':((adjHcomp2 (Zx .zero .zero 1) γR).1 ⟨j.1-ordSize .zero y L',by have:=j.2;have:=Rx x y L' R';omega⟩).1 =
       1+(γR.1 ⟨j.1-ordSize .zero y L'-1,by have:=j.2;have:=Rx x y L' R';omega⟩).1:=n
     have o:((adjHcomp2 γL (adjHcomp2 (Zx .zero .zero 1) γR)).1 j).1 =
       ordSize .zero y L+1+(γR.1 ⟨j.1-ordSize .zero y L'-1,by have:=j.2;have:=Rx x y L' R';omega⟩).1:=by
      omega
     rw[ZG (by omega),ZG (by omega),ZG (by omega)];have p:ordSize x .zero (adjComp1 x .zero .zero 2 R')=2+ordSize x .zero R':=by cases x<;>dsimp only[ordSize,adjComp1]<;>omega
     have q:=RN (x:=x) (z:=.zero) (Zx .zero .zero 2) γR
      ⟨((adjHcomp2 (Zx .zero y L') (adjHcomp2 f (Zx x .zero R'))).1 j).1-ordSize .zero y L',
       by have:=j.2;have:=Rx x y L' R';omega⟩
     rw[dn (by dsimp only;omega)] at q
     have q':((adjHcomp2 (Zx .zero .zero 2) γR).1 ⟨((adjHcomp2 (Zx .zero y L') (adjHcomp2 f (Zx x .zero R'))).1 j).1-ordSize .zero y L',
        by have:=j.2;have:=Rx x y L' R';omega⟩).1 =
       2+(γR.1 ⟨((adjHcomp2 (Zx .zero y L') (adjHcomp2 f (Zx x .zero R'))).1 j).1-ordSize .zero y L'-2,
        by have:=j.2;have:=Rx x y L' R';omega⟩).1:=q
     have r:((adjHcomp2 (Zx .zero y L') (adjHcomp2 f (Zx x .zero R'))).1 j).1-ordSize .zero y L'-2 =
       j.1-ordSize .zero y L'-1:=by omega
     have s:(γR.1 ⟨((adjHcomp2 (Zx .zero y L') (adjHcomp2 f (Zx x .zero R'))).1 j).1-ordSize .zero y L'-2,by have:=j.2;have:=Rx x y L' R';omega⟩).1=(γR.1 ⟨j.1-ordSize .zero y L'-1,by have:=j.2;have:=Rx x y L' R';omega⟩).1:=
      Zc (fun u=>(γR.1 u).1) (Fx r)
     omega
lemma SK {K:Z3}(H:Zi K)(F:ZA K)(W:QN F){x y:Zo}{m n k:Nat}(α:Zh x y n k)(p:Nat)(hc:QW α p)(γ:Zh x y m n)(q:Fin (ordSize x y m))(a:∀ j:Fin (ordSize x y m),(γ.1 j).1=p↔j=q):HEq (V3 (Rr F W α p hc) (I3 F γ)) (Qh F W (Rd (PLift.up (R7 α p hc)) γ)):=by
 have hγq:(γ.1 q).1=p:=(a q).mpr rfl;have b:y=.one→0<q.1:=(by intro hy;have c:=hc.hp_bot hy;have d:=γ.presBot hy;by_cases e:q.1=0;{have:q=⟨0,TI x y m hy⟩:=Fx e;rw[this] at hγq;omega};{omega});have l:x=.one→q.1+1<ordSize x y m:=(by intro hx;have o:=hc.hp_top hx;have r:=γ.presTop hx;by_cases s:q.1+1=ordSize x y m;{have:q=⟨ordSize x y m-1,by have:=q.2;omega⟩:=Fx (by dsimp only;omega);rw[this] at hγq;omega};{have:=q.2;omega});let L:=QR y p;let R:=QP x y n p;let L':=QR y q.1;let R':=QP x y m q.1;have t:ordSize .zero y L=p:=RC y p hc.hp_bot;have t':ordSize .zero y L'=q.1:=RC y q.1 b;have v:adjComp1 x .zero y L (adjComp1 x .zero .zero 1 R)=n:=Qy x y n p hc.hp_lt hc.hp_bot hc.hp_top;have w:adjComp1 x .zero y L (adjComp1 x .zero .zero 2 R)=n+1:=Qv x y n p hc.hp_lt hc.hp_bot hc.hp_top;have v':=Qy x y m q.1 q.2 b l;have w':=Qv x y m q.1 q.2 b l;have C:ordSize x .zero R=ordSize x y n-p-1:=(by have D:=Rx x y L R;have D':ordSize x y (adjComp1 x .zero y L (adjComp1 x .zero .zero 1 R))=ordSize x y n:=Zc (ordSize x y) v;omega);have E:ordSize x .zero R'=ordSize x y m-q.1-1:=(by have D:=Rx x y L' R';have D':ordSize x y (adjComp1 x .zero y L' (adjComp1 x .zero .zero 1 R'))=ordSize x y m:=Zc (ordSize x y) v';omega)
 let γL:Zh .zero y L' L:=
   { toFun:=fun i=>⟨(γ.toFun ⟨i.1,by have:=i.2;have:=q.2;omega⟩).1,by
       have G:i.1<q.1:=(by have:=i.2;omega);have I:=γ.mono ⟨i.1,by have:=q.2;omega⟩ q (by dsimp only;omega)
       have J:(γ.1 ⟨i.1,by have:=q.2;omega⟩).1≠p:=(by intro O;have:=(a ⟨i.1,by have:=q.2;omega⟩).mp O;have:i.1=q.1:=Zc Fin.val this;omega)
       omega⟩
     mono:=fun i j hij=>γ.mono ⟨i.1,by have:=i.2;have:=q.2;omega⟩ ⟨j.1,by have:=j.2;have:=q.2;omega⟩ hij
     presBot:=fun hy=>by dsimp only;exact γ.presBot hy
     presTop:=fun h=>nomatch h }
 let γR:Zh x .zero R' R:=
   { toFun:=fun i=>⟨(γ.toFun ⟨q.1+1+i.1,by have:=i.2;omega⟩).1-(p+1),by
       have G:=(γ.1 ⟨q.1+1+i.1,by have:=i.2;omega⟩).2
       have M:p<(γ.1 ⟨q.1+1+i.1,by have:=i.2;omega⟩).1:=by
         have I:=γ.mono q ⟨q.1+1+i.1,by have:=i.2;omega⟩ (by dsimp only;omega)
         have J:(γ.1 ⟨q.1+1+i.1,by have:=i.2;omega⟩).1≠p:=(by intro O;have:=(a ⟨q.1+1+i.1,by have:=i.2;omega⟩).mp O;have:q.1+1+i.1=q.1:=Zc Fin.val this;omega);omega
       omega⟩
     mono:=fun i j hij=>by
       have I:=γ.mono ⟨q.1+1+i.1,by have:=i.2;omega⟩ ⟨q.1+1+j.1,by have:=j.2;omega⟩ (by dsimp only;omega)
       dsimp only;omega
     presBot:=fun h=>nomatch h
     presTop:=fun hx=>by
       have N:q.1+1+(ordSize x .zero R'-1)=ordSize x y m-1:=(by have:=l hx;omega);have r:=γ.presTop hx
       have O:(γ.1 ⟨q.1+1+(ordSize x .zero R'-1),by have:=l hx;omega⟩).1 =
           ordSize x y n-1:=by
         have P:(⟨q.1+1+(ordSize x .zero R'-1),by have:=l hx;omega⟩:Fin (ordSize x y m)) =
             ⟨ordSize x y m-1,by have:=l hx;omega⟩:=Fx N
         have:=Zc (fun u=>(γ.1 u).1) P;omega
       dsimp only;have:=hc.hp_top hx;omega }
 have hγ_gt:∀(j:Fin (ordSize x y m)),q.1<j.1→p<(γ.1 j).1:=by
   intro j hj;have I:=γ.mono q j (by omega)
   have J:(γ.1 j).1≠p:=(by intro O;have:=(a j).mp O;have:j.1=q.1:=Zc Fin.val this;omega);omega
 let Hγ1:=adjHcomp2 γL (adjHcomp2 (Zx .zero .zero 1) γR);let Hγ2:=adjHcomp2 γL (adjHcomp2 (Zx .zero .zero 2) γR)
 have Y6:Qq v' v Hγ1=γ:=by
   apply Q0;intro j;rw[Qi v' v Hγ1 j ⟨j.1,by rw[v'];exact j.2⟩ rfl];dsimp only[Hγ1];have D:ordSize .zero .zero 1=1:=rfl;have S:=RN (x:=x) (z:=y) γL (adjHcomp2 (Zx .zero .zero 1) γR) ⟨j.1,by rw[v'];exact j.2⟩;rw[S];by_cases T:j.1<q.1
   · rw[dp (by dsimp only;omega)]
   · rw[dn (by dsimp only;omega)]
     have hsz_R':ordSize x .zero (adjComp1 x .zero .zero 1 R')=1+ordSize x .zero R':=(by cases x<;>dsimp only[ordSize,adjComp1]<;>omega)
     have U:=RN (x:=x) (z:=.zero) (Zx .zero .zero 1) γR
       ⟨j.1-ordSize .zero y L',by have:=Rx x y L' R';have:=j.2;have D':ordSize x y (adjComp1 x .zero y L' (adjComp1 x .zero .zero 1 R'))=ordSize x y m:=Zc (ordSize x y) v';omega⟩
     rw[U];by_cases V:j.1=q.1
     · rw[dp (by dsimp only;omega)];have X:j=q:=Fx V;rw[← X] at hγq;dsimp only[Qo,adjLData,Zx];omega
     · rw[dn (by dsimp only;omega)]
       have M:=hγ_gt j (by omega);have Y:q.1+1+(j.1-ordSize .zero y L'-ordSize .zero .zero 1)=j.1:=(by omega)
       have O:(γ.1 ⟨q.1+1+(j.1-ordSize .zero y L'-ordSize .zero .zero 1),by have:=j.2;omega⟩).1=(γ.1 j).1:=
         Zc (fun u=>(γ.1 u).1) (Fx Y)
       dsimp only[γR];omega
 let g':=Qq w.symm rfl (Rg α p hc);let wL:=Ix F .zero y L;let wR:=Ix F x .zero R;let v2:=Q9 F wL (Q9 F (Qm F W) wR);let wL':=Ix F .zero y L';let wR':=Ix F x .zero R';let v2':=Q9 F wL' (Q9 F (Qm F W) wR')
 have v3:HEq (V3 (Rr F W α p hc) (I3 F γ)) (V3 (V3 (I3 F g') v2) (I3 F Hγ1)):=
   Qd (Zc (p1 F) v'.symm) (Zc (p1 F) v.symm) rfl (Zt (Ze ((Zc (p2 F) (Rn α p hc).symm).trans (ZF F _ _))) (QE (Zc (p1 F) v.symm) (Zc (p1 F) w.symm) rfl (Qb F w.symm rfl (Rg α p hc)).symm (Qb F v w (adjHcomp2 (Zx .zero y L) (adjHcomp2 Q1 (Zx x .zero R)))))) (Zt (Ze ((Zc (p2 F) (Rt α p hc).symm).trans (ZF F _ _))) (QE (Zc (p1 F) v.symm) (Zc (p1 F) w.symm) rfl (Qb F w.symm rfl (Rg α p hc)).symm (Qb F v w (adjHcomp2 (Zx .zero y L) (adjHcomp2 Q2 (Zx x .zero R)))))) (by rw[← Y6];exact Qb F v' v Hγ1) (by rw[← Y6];exact Qb F v' v Hγ1) (RO F W α p hc) (QB (Zc (p1 F) v'.symm) (Zc (p1 F) v.symm) (by rw[← Y6];exact Qb F v' v Hγ1))
 have v4:=ZU H (I3 F g') v2 (I3 F Hγ1)
 have v5:HEq (V3 v2 (I3 F Hγ1))
     (V3 (I3 F Hγ2) v2'):=by
   have v6:=R5 F wL (Qm F W) wR;have v6':=R5 F wL' (Qm F W) wR';have v7:HEq (I3 F Hγ1) (H3 (I3 F γL) (H3 (Ix F .zero .zero 1) (I3 F γR))):=Zt (QH H F γL (adjHcomp2 (Zx .zero .zero 1) γR)) (Qw rfl rfl (Q8 F 1 R') (Q8 F 1 R) Zr Zr (ZE F _ _) (ZE F _ _) Zr (QH H F (Zx .zero .zero 1) γR));have v8:HEq (I3 F Hγ2) (H3 (I3 F γL) (H3 (Ix F .zero .zero 2) (I3 F γR))):=Zt (QH H F γL (adjHcomp2 (Zx .zero .zero 2) γR)) (Qw rfl rfl (Q8 F 2 R') (Q8 F 2 R) Zr Zr (ZE F _ _) (ZE F _ _) Zr (QH H F (Zx .zero .zero 2) γR));have v9':=(Q8 F (x:=x) (y:=.zero) (z:=y) L' (adjComp1 (x:=x) (y:=.zero) (z:=.zero) 1 R')).trans (Zc (K.comp1 (p1 F L')) (Q8 F (x:=x) (y:=.zero) (z:=.zero) 1 R'));have va':=(Q8 F (x:=x) (y:=.zero) (z:=y) L' (adjComp1 (x:=x) (y:=.zero) (z:=.zero) 2 R')).trans (Zc (K.comp1 (p1 F L')) (Q8 F (x:=x) (y:=.zero) (z:=.zero) 2 R'));have v9:=(Q8 F (x:=x) (y:=.zero) (z:=y) L (adjComp1 (x:=x) (y:=.zero) (z:=.zero) 1 R)).trans (Zc (K.comp1 (p1 F L)) (Q8 F (x:=x) (y:=.zero) (z:=.zero) 1 R));have va:=(Q8 F (x:=x) (y:=.zero) (z:=y) L (adjComp1 (x:=x) (y:=.zero) (z:=.zero) 2 R)).trans (Zc (K.comp1 (p1 F L)) (Q8 F (x:=x) (y:=.zero) (z:=.zero) 2 R))
   have vb:HEq (V3 v2 (I3 F Hγ1)) (V3 (H3 wL (H3 (Qm F W) wR)) (H3 (I3 F γL) (H3 (Ix F .zero .zero 1) (I3 F γR)))):=Qd v9' v9 va (Zt (ZE F _ _) (Q4 rfl rfl (Q8 F 1 R) (Q8 F 2 R) Zr (ZE F _ _))) (Zt (ZE F _ _) (Q4 rfl rfl (Q8 F 1 R) (Q8 F 2 R) Zr (ZE F _ _))) (Zt (ZE F _ _) (Q4 rfl rfl (Q8 F 1 R') (Q8 F 1 R) Zr (ZE F _ _))) (Zt (ZE F _ _) (Q4 rfl rfl (Q8 F 1 R') (Q8 F 1 R) Zr (ZE F _ _)))
       v6 v7
   have vc:HEq (V3 (I3 F Hγ2) v2') (V3 (H3 (I3 F γL) (H3 (Ix F .zero .zero 2) (I3 F γR))) (H3 wL' (H3 (Qm F W) wR'))):=Qd v9' va' va (Zt (ZE F _ _) (Q4 rfl rfl (Q8 F 2 R') (Q8 F 2 R) Zr (ZE F _ _))) (Zt (ZE F _ _) (Q4 rfl rfl (Q8 F 2 R') (Q8 F 2 R) Zr (ZE F _ _))) (Zt (ZE F _ _) (Q4 rfl rfl (Q8 F 1 R') (Q8 F 2 R') Zr (ZE F _ _))) (Zt (ZE F _ _) (Q4 rfl rfl (Q8 F 1 R') (Q8 F 2 R') Zr (ZE F _ _)))
       v8 v6'
   have vd:=S7 H wL (I3 F γL) (Qm F W) (Ix F .zero .zero 1) wR (I3 F γR);have ve:=S7 H (I3 F γL) wL' (Ix F .zero .zero 2) (Qm F W) (I3 F γR) wR';have hγL_l:HEq (V3 wL (I3 F γL)) (I3 F γL):=(by have vf:=F.map2_id (A:=.zero) (B:=y) L;exact Zt (Qd rfl rfl rfl (Ze vf) (Ze vf) Zr Zr (QB rfl rfl (Ze vf)) Zr) (Z1 H (I3 F γL)));have hγL_r:HEq (V3 (I3 F γL) wL') (I3 F γL):=(by have vf:=F.map2_id (A:=.zero) (B:=y) L';exact Zt (Qd rfl rfl rfl Zr Zr (Ze vf) (Ze vf) Zr (QB rfl rfl (Ze vf))) (Z8 H (I3 F γL)));have hγR_l:HEq (V3 wR (I3 F γR)) (I3 F γR):=(by have vf:=F.map2_id (A:=x) (B:=.zero) R;exact Zt (Qd rfl rfl rfl (Ze vf) (Ze vf) Zr Zr (QB rfl rfl (Ze vf)) Zr) (Z1 H (I3 F γR)));have hγR_r:HEq (V3 (I3 F γR) wR') (I3 F γR):=(by have vf:=F.map2_id (A:=x) (B:=.zero) R';exact Zt (Qd rfl rfl rfl Zr Zr (Ze vf) (Ze vf) Zr (QB rfl rfl (Ze vf))) (Z8 H (I3 F γR)));have hδ_r:HEq (V3 (Qm F W) (Ix F .zero .zero 1)) (Qm F W):=(by have vf:=F.map2_id (A:=.zero) (B:=.zero) (1:Nat);exact Zt (Qd rfl rfl rfl Zr Zr (Ze vf) (Ze vf) Zr (QB rfl rfl (Ze vf))) (Z8 H (Qm F W)));have hδ_l:HEq (V3 (Ix F .zero .zero 2) (Qm F W)) (Qm F W):=(by have vf:=F.map2_id (A:=.zero) (B:=.zero) (2:Nat);exact Zt (Qd rfl rfl rfl (Ze vf) (Ze vf) Zr Zr (QB rfl rfl (Ze vf)) Zr) (Z1 H (Qm F W)))
   have vg:HEq (H3 (V3 wL (I3 F γL)) (H3 (V3 (Qm F W) (Ix F .zero .zero 1)) (V3 wR (I3 F γR))))
       (H3 (I3 F γL) (H3 (Qm F W) (I3 F γR))):=by
     have vh:K.vcomp2 (Px F .zero y L) (p2 F γL)=p2 F γL:=(ZF F _ _).symm.trans (Zc (p2 F) (Q0 fun _=>rfl));have vi:K.vcomp2 (Px F x .zero R) (p2 F γR)=p2 F γR:=(ZF F _ _).symm.trans (Zc (p2 F) (Q0 fun _=>rfl));have vj:K.vcomp2 (p2 F Q1) (Px F .zero .zero 1)=p2 F Q1:=(ZF F _ _).symm.trans (Zc (p2 F) (Q0 fun _=>rfl));have vk:K.vcomp2 (p2 F Q2) (Px F .zero .zero 1)=p2 F Q2:=(ZF F _ _).symm.trans (Zc (p2 F) (Q0 fun _=>rfl))
     exact Qw rfl rfl rfl rfl (Ze vh) (Ze vh) (Q4 rfl rfl rfl rfl (Ze vj) (Ze vi)) (Q4 rfl rfl rfl rfl (Ze vk) (Ze vi))
       hγL_l (Qw rfl rfl rfl rfl (Ze vj) (Ze vk) (Ze vi) (Ze vi) hδ_r hγR_l)
   have vl:HEq (H3 (V3 (I3 F γL) wL') (H3 (V3 (Ix F .zero .zero 2) (Qm F W)) (V3 (I3 F γR) wR')))
       (H3 (I3 F γL) (H3 (Qm F W) (I3 F γR))):=by
     have t'_v2:K.vcomp2 (p2 F γL) (Px F .zero y L')=p2 F γL:=(ZF F _ _).symm.trans (Zc (p2 F) (Q0 fun _=>rfl));have vn:K.vcomp2 (p2 F γR) (Px F x .zero R')=p2 F γR:=(ZF F _ _).symm.trans (Zc (p2 F) (Q0 fun _=>rfl));have vo:K.vcomp2 (Px F .zero .zero 2) (p2 F Q1)=p2 F Q1:=(ZF F _ _).symm.trans (Zc (p2 F) (Q0 fun _=>rfl));have vp:K.vcomp2 (Px F .zero .zero 2) (p2 F Q2)=p2 F Q2:=(ZF F _ _).symm.trans (Zc (p2 F) (Q0 fun _=>rfl))
     exact Qw rfl rfl rfl rfl (Ze t'_v2) (Ze t'_v2) (Q4 rfl rfl rfl rfl (Ze vo) (Ze vn)) (Q4 rfl rfl rfl rfl (Ze vp) (Ze vn))
       hγL_r (Qw rfl rfl rfl rfl (Ze vo) (Ze vp) (Ze vn) (Ze vn) hδ_l hγR_r)
   exact Zt vb (Zt vd (Zt vg (Zt vl.symm (Zt ve.symm vc.symm))))
 let vq:=Qq w' rfl (adjVcomp2 g' Hγ2);let vq':=Qq w'.symm rfl vq
 have vr:adjVcomp2 g' Hγ2=vq':=by
   apply Q0;intro j;dsimp only[vq',vq]
   rw[Qi w'.symm rfl _ j ⟨j.1,by rw[← w'];exact j.2⟩ rfl,
       Qi w' rfl _ ⟨j.1,by rw[← w'];exact j.2⟩ j rfl]
 have vs:K.vcomp2 (p2 F (adjHcomp2 (Zx .zero y L) (adjHcomp2 Q1 (Zx x .zero R)))) (p2 F Hγ1)=K.vcomp2 (p2 F Hγ2) (p2 F (adjHcomp2 (Zx .zero y L') (adjHcomp2 Q1 (Zx x .zero R')))):=(ZF F _ Hγ1).symm.trans ((Zc (p2 F) (SE γL γR Q1)).trans (ZF F Hγ2 _));have vt:K.vcomp2 (p2 F (adjHcomp2 (Zx .zero y L) (adjHcomp2 Q2 (Zx x .zero R)))) (p2 F Hγ1)=K.vcomp2 (p2 F Hγ2) (p2 F (adjHcomp2 (Zx .zero y L') (adjHcomp2 Q2 (Zx x .zero R')))):=(ZF F _ Hγ1).symm.trans ((Zc (p2 F) (SE γL γR Q2)).trans (ZF F Hγ2 _));have vu:HEq (V3 (I3 F g') (V3 v2 (I3 F Hγ1))) (V3 (I3 F g') (V3 (I3 F Hγ2) v2')):=Qd rfl rfl rfl Zr Zr (Ze vs) (Ze vt) Zr v5;have vv:=(ZU H (I3 F g') (I3 F Hγ2) v2').symm
 have vw:HEq (V3 (V3 (I3 F g') (I3 F Hγ2)) v2') (V3 (I3 F vq') v2'):=
   Qd rfl rfl rfl (by rw[← vr];exact Ze (ZF F g' Hγ2).symm) (by rw[← vr];exact Ze (ZF F g' Hγ2).symm)
     Zr Zr (by rw[← vr];exact(QX H F g' Hγ2).symm) Zr
 have vx:=Sq H F W q.1 q.2 b l ((vq.1 ⟨q.1+1,by have:=q.2;rw[OMA.S4b.QY];omega⟩).1-(vq.1 ⟨q.1,by have:=q.2;rw[OMA.S4b.QY];omega⟩).1)
   vq (nr _)
 have vy:adjVcomp2 vq (QA m q.1 q.2 b l Q1)=adjVcomp2 α γ:=by
   apply Q0;intro j;have h2:((adjVcomp2 α γ).1 j).1=((adjVcomp2 (Rg α p hc) (adjVcomp2 (QA n p hc.hp_lt hc.hp_bot hc.hp_top Q1) γ)).1 j).1:=Zc (fun f=>(f.1 (γ.1 j)).1) (Rn α p hc).symm;rw[h2]
   have vA:=Qi v' w' (adjHcomp2 (Zx .zero y L') (adjHcomp2 Q1 (Zx x .zero R')))
     j ⟨j.1,by rw[v'];exact j.2⟩ rfl
   have vB:=Qi w' rfl (adjVcomp2 g' Hγ2) ((QA m q.1 q.2 b l Q1).1 j) ((adjHcomp2 (Zx .zero y L') (adjHcomp2 Q1 (Zx x .zero R'))).1 ⟨j.1,by rw[v'];exact j.2⟩)
     vA
   dsimp only[adjVcomp2,adjLData];rw[vB];dsimp only[adjVcomp2,adjLData,g',QA];rw[Qi w.symm rfl (Rg α p hc) _ ⟨_,by rw[← w];exact(Hγ2.1 _).2⟩ rfl]
   apply Zc (fun u=>(Rg α p hc |>.1 u).1);apply Fx
   rw[Qi v w (adjHcomp2 (Zx .zero y L) (adjHcomp2 Q1 (Zx x .zero R))) (γ.1 j) ⟨(γ.1 j).1,by rw[v];exact(γ.1 j).2⟩ rfl];have hγ_val:(γ.1 j).1=(Hγ1.1 ⟨j.1,by rw[v'];exact j.2⟩).1:=by rw[← Y6];exact Qi v' v Hγ1 j ⟨j.1,by rw[v'];exact j.2⟩ rfl
   have vC:(Hγ2.1 ((adjHcomp2 (Zx .zero y L') (adjHcomp2 Q1 (Zx x .zero R'))).1 ⟨j.1,by rw[v'];exact j.2⟩)).1=((adjHcomp2 (Zx .zero y L) (adjHcomp2 Q1 (Zx x .zero R))).1 (Hγ1.1 ⟨j.1,by rw[v'];exact j.2⟩)).1:=(Zc (fun f=>(f.1 ⟨j.1,by rw[v'];exact j.2⟩).1) (SE γL γR Q1)).symm
   have vD:((adjHcomp2 (Zx .zero y L) (adjHcomp2 Q1 (Zx x .zero R))).1 ⟨(γ.1 j).1,by rw[v];exact(γ.1 j).2⟩).1=((adjHcomp2 (Zx .zero y L) (adjHcomp2 Q1 (Zx x .zero R))).1 (Hγ1.1 ⟨j.1,by rw[v'];exact j.2⟩)).1:=
     Zc (fun u=>((adjHcomp2 (Zx .zero y L) (adjHcomp2 Q1 (Zx x .zero R))).1 u).1) (Fx hγ_val)
   exact vC.trans vD.symm
 have vE:adjVcomp2 vq (QA m q.1 q.2 b l Q2)=adjVcomp2 (Q5 α p hc) γ:=by
   apply Q0;intro j;have h2:((adjVcomp2 (Q5 α p hc) γ).1 j).1=((adjVcomp2 (Rg α p hc) (adjVcomp2 (QA n p hc.hp_lt hc.hp_bot hc.hp_top Q2) γ)).1 j).1:=Zc (fun f=>(f.1 (γ.1 j)).1) (Rt α p hc).symm;rw[h2]
   have vA:=Qi v' w' (adjHcomp2 (Zx .zero y L') (adjHcomp2 Q2 (Zx x .zero R')))
     j ⟨j.1,by rw[v'];exact j.2⟩ rfl
   have vB:=Qi w' rfl (adjVcomp2 g' Hγ2) ((QA m q.1 q.2 b l Q2).1 j) ((adjHcomp2 (Zx .zero y L') (adjHcomp2 Q2 (Zx x .zero R'))).1 ⟨j.1,by rw[v'];exact j.2⟩)
     vA
   dsimp only[adjVcomp2,adjLData];rw[vB];dsimp only[adjVcomp2,adjLData,g',QA];rw[Qi w.symm rfl (Rg α p hc) _ ⟨_,by rw[← w];exact(Hγ2.1 _).2⟩ rfl]
   apply Zc (fun u=>(Rg α p hc |>.1 u).1);apply Fx
   rw[Qi v w (adjHcomp2 (Zx .zero y L) (adjHcomp2 Q2 (Zx x .zero R))) (γ.1 j) ⟨(γ.1 j).1,by rw[v];exact(γ.1 j).2⟩ rfl];have hγ_val:(γ.1 j).1=(Hγ1.1 ⟨j.1,by rw[v'];exact j.2⟩).1:=by rw[← Y6];exact Qi v' v Hγ1 j ⟨j.1,by rw[v'];exact j.2⟩ rfl
   have vC:(Hγ2.1 ((adjHcomp2 (Zx .zero y L') (adjHcomp2 Q2 (Zx x .zero R'))).1 ⟨j.1,by rw[v'];exact j.2⟩)).1=((adjHcomp2 (Zx .zero y L) (adjHcomp2 Q2 (Zx x .zero R))).1 (Hγ1.1 ⟨j.1,by rw[v'];exact j.2⟩)).1:=(Zc (fun f=>(f.1 ⟨j.1,by rw[v'];exact j.2⟩).1) (SE γL γR Q2)).symm
   have vD:((adjHcomp2 (Zx .zero y L) (adjHcomp2 Q2 (Zx x .zero R))).1 ⟨(γ.1 j).1,by rw[v];exact(γ.1 j).2⟩).1=((adjHcomp2 (Zx .zero y L) (adjHcomp2 Q2 (Zx x .zero R))).1 (Hγ1.1 ⟨j.1,by rw[v'];exact j.2⟩)).1:=
     Zc (fun u=>((adjHcomp2 (Zx .zero y L) (adjHcomp2 Q2 (Zx x .zero R))).1 u).1) (Fx hγ_val)
   exact vC.trans vD.symm
 exact Zt v3 (Zt v4 (Zt vu (Zt vv (Zt vw (Zt vx (RA F W vy vE _ _))))))
lemma Us {K:Z3}(H:Zi K)(F:ZA K)(W:QN F):let θ_w:ZC (A:=.zero) (B:=.zero) (adjVcomp2 Q1 Qe) (Zx .zero .zero 2):=PLift.up fun arg => match arg with |⟨0,_⟩=>nr 0|⟨1,_⟩=>zl 1
   W.w=Qh F W θ_w:=by
 intro θ_w
 have a:QW (adjVcomp2 Q1 Qe) 1:=
   { hp_lt:=by decide
     hp_bot:=fun h=>nomatch h
     hp_top:=fun h=>nomatch h
     hp_val:=by decide
     hp_mono:=fun j e=>by have:=j.2;dsimp only[ordSize] at this;omega }
 have b:Q5 (adjVcomp2 Q1 Qe) 1 a=Zx .zero .zero 2:=by
   apply Q0;intro i
   match i with
  |⟨0,_⟩=>rfl
  |⟨1,_⟩=>rfl
 have c:HEq (Qh F W θ_w) (Rr F W (adjVcomp2 Q1 Qe) 1 a):=Zt (RA F W rfl b.symm θ_w (PLift.up (R7 _ 1 a))) (Ze (ST H F W (adjVcomp2 Q1 Qe) 1 a))
 let W':QN F:=
   { w:=Qh F W θ_w
     tri_bot:=by
       have d:=SA H F W (adjVcomp2 Q1 Qe) 1 a Q1 (fun j=>by
           have e:j=⟨0,by decide⟩:=Fx (by have:=j.2;dsimp only[ordSize] at this;dsimp only;omega)
           rw[e];decide)
       have f:adjVcomp2 (adjVcomp2 Q1 Qe) Q1=Q1:=Q0 (by intro i;fin_cases i<;>rfl)
       have g:adjVcomp2 (Zx .zero .zero 2) Q1=Q1:=Q0 (by intro i;fin_cases i<;>rfl)
       have k:adjVcomp2 (Q5 (adjVcomp2 Q1 Qe) 1 a) Q1=Q1:=(by rw[b];exact g);have l:HEq (V3 (Qh F W θ_w) (I3 F Q1)) (V3 (Rr F W (adjVcomp2 Q1 Qe) 1 a) (I3 F Q1)):=Qd rfl rfl rfl Zr (Ze (Zc (p2 F) b.symm)) Zr Zr c Zr;have m:=RA F W f k (Rd (PLift.up (R7 _ 1 a)) Q1) (a3 Q1);rw[Rm F W Q1] at m;exact Zt l (Zt d m)
     tri_top:=by
       have n:=Sc H F W Qe θ_w
       have o:adjVcomp2 Qe (adjVcomp2 Q1 Qe)=Qe:=Q0 (by intro i;fin_cases i<;>rfl)
       have p:adjVcomp2 Qe (Zx .zero .zero 2)=Qe:=Q0 (by intro i;fin_cases i<;>rfl)
       have m:=RA F W o p (T2 Qe θ_w) (a3 Qe);rw[Rm F W Qe] at m
       exact Zt n m }
 exact Ty H F W W'
lemma Ut {K:Z3}(H:Zi K)(F:ZA K)(W:QN F):let θ_u:ZC (A:=.zero) (B:=.zero) (Zx .zero .zero 2) (adjVcomp2 Q2 Qe):=PLift.up fun arg => match arg with |⟨0,_⟩=>zl 1|⟨1,_⟩=>nr 1
   (UE H F W).u=Qh F W θ_u:=by
 intro θ_u
 have a:QW (Zx .zero .zero 2) 0:=
   { hp_lt:=by decide
     hp_bot:=fun h=>nomatch h
     hp_top:=fun h=>nomatch h
     hp_val:=by decide
     hp_mono:=fun j l=>by
       have:j=⟨1,by decide⟩:=Fx (by have:=j.2;dsimp only[ordSize] at this;dsimp only;omega)
       rw[this];decide }
 have b:Q5 (Zx .zero .zero 2) 0 a=adjVcomp2 Q2 Qe:=by
   apply Q0;intro i
   match i with
  |⟨0,_⟩=>rfl
  |⟨1,_⟩=>rfl
 have c:HEq (Qh F W θ_u) (Rr F W (Zx .zero .zero 2) 0 a):=Zt (RA F W rfl b.symm θ_u (PLift.up (R7 _ 0 a))) (Ze (ST H F W (Zx .zero .zero 2) 0 a))
 let U':Ta F:=
   { u:=Qh F W θ_u
     tri_top:=by
       have d:=Sc H F W Qe θ_u
       have e:adjVcomp2 Qe (Zx .zero .zero 2)=Qe:=Q0 (by intro i;fin_cases i<;>rfl)
       have f:adjVcomp2 Qe (adjVcomp2 Q2 Qe)=Qe:=Q0 (by intro i;fin_cases i<;>rfl)
       have g:=RA F W e f (T2 Qe θ_u) (a3 Qe);rw[Rm F W Qe] at g;exact Zt d g
     tri_bot:=by
       have k:=SA H F W (Zx .zero .zero 2) 0 a Q2 (fun j=>by
           have l:j=⟨0,by decide⟩:=Fx (by have:=j.2;dsimp only[ordSize] at this;dsimp only;omega)
           rw[l];decide)
       have m:adjVcomp2 (Zx .zero .zero 2) Q2=Q2:=Q0 (by intro i;fin_cases i<;>rfl)
       have n:adjVcomp2 (adjVcomp2 Q2 Qe) Q2=Q2:=Q0 (by intro i;fin_cases i<;>rfl)
       have o:adjVcomp2 (Q5 (Zx .zero .zero 2) 0 a) Q2=Q2:=(by rw[b];exact n);have p:HEq (V3 (Qh F W θ_u) (I3 F Q2)) (V3 (Rr F W (Zx .zero .zero 2) 0 a) (I3 F Q2)):=Qd rfl rfl rfl Zr (Ze (Zc (p2 F) b.symm)) Zr Zr c Zr;have g:=RA F W m o (Rd (PLift.up (R7 _ 0 a)) Q2) (a3 Q2);rw[Rm F W Q2] at g
       exact Zt p (Zt k g) }
 exact TY H F (UE H F W) U'
lemma T5 {K:Z3}(H:Zi K)(F:ZA K)(W:QN F):let θ_dm:ZC (A:=.zero) (B:=.zero) (adjVcomp2 Q1 Qe) (adjVcomp2 Q2 Qe):=PLift.up fun arg => match arg with |⟨0,_⟩=>zl 1|⟨1,_⟩=>zl 1
  HEq (V3 (Qm F W) (I3 F Qe)) (Qh F W θ_dm):=by
 intro θ_dm
 let θ_w:ZC (A:=.zero) (B:=.zero) (adjVcomp2 Q1 Qe) (Zx .zero .zero 2):=PLift.up fun arg => match arg with |⟨0,_⟩=>nr 0|⟨1,_⟩=>zl 1
 let θ_u:ZC (A:=.zero) (B:=.zero) (Zx .zero .zero 2) (adjVcomp2 Q2 Qe):=PLift.up fun arg => match arg with |⟨0,_⟩=>zl 1|⟨1,_⟩=>nr 1
 have a:=(TK H F W).symm;have b:=Us H F W;have c:=Ut H F W;have d:K.mcomp3 (UE H F W).u W.w=Qh F W θ_dm:=(by rw[b,c,← RM H F W θ_u θ_w];rfl);exact Zt a (Ze d)
def SS {x y:Zo}(n q:Nat)(a:q<ordSize x y n)(b:y=.one→0<q)(c:x=.one→q+1<ordSize x y n):Zh x y (n+1) n:=
 let L:=QR y q
 let R:=QP x y n q
 Qq (Qv x y n q a b c) (Qy x y n q a b c) (adjHcomp2 (Zx .zero y L) (adjHcomp2 Qe (Zx x .zero R)))
lemma Tl {x y:Zo}(n q:Nat)(a:q<ordSize x y n)(b:y=.one→0<q)(c:x=.one→q+1<ordSize x y n)(j:Fin (ordSize x y (n+1))):((SS (x:=x) (y:=y) n q a b c).1 j).1 =
   if j.1<q then j.1 else if j.1<q+2 then q else j.1-1:=by
 let L:=QR y q;let R:=QP x y n q;have d:ordSize .zero y L=q:=RC y q b;have e:=Qy x y n q a b c;have f:=Qv x y n q a b c;dsimp only[SS];rw[Qi f e _ j ⟨j.1,by rw[f];exact j.2⟩ rfl];rw[R0 (x:=x) (y:=y) L R Qe ⟨j.1,by rw[f];exact j.2⟩];have g:ordSize .zero .zero 1=1:=rfl;have h:ordSize .zero .zero 2=2:=rfl;by_cases i:j.1<q;{rw[ip i,dp (by dsimp only;omega)]};{rw[ig i,dn (by dsimp only;omega)];by_cases k:j.1<q+2;{rw[ip k,dp (by dsimp only;omega)];have l:=Th ⟨j.1-ordSize .zero y L,by omega⟩;dsimp only;omega};{rw[ig k,dn (by dsimp only;omega)];dsimp only;omega}}
lemma TL {K:Z3}(H:Zi K)(F:ZA K)(W:QN F){x y:Zo}{n k:Nat}(α:Zh x y n k)(p:Nat)(hc:QW α p)(q:Nat)(a:q<ordSize x y n)(b:y=.one→0<q)(c:x=.one→q+1<ordSize x y n):HEq (V3 (Rr F W α p hc) (I3 F (SS (x:=x) (y:=y) n q a b c)))
    (Qh F W (Rd (PLift.up (R7 α p hc)) (SS (x:=x) (y:=y) n q a b c))):=by
 let M:=SS (x:=x) (y:=y) n q a b c;by_cases d:p=q
 ·
   subst d;let L:=QR y p;let R:=QP x y n p;have e:=Qy x y n p hc.hp_lt hc.hp_bot hc.hp_top;have i:=Qv x y n p hc.hp_lt hc.hp_bot hc.hp_top;let g':=Qq i.symm rfl (Rg α p hc);let l:=Ix F .zero y L;let m:=Ix F x .zero R;let o:=Q9 F l (Q9 F (Qm F W) m);let r:=adjHcomp2 (Zx .zero y L) (adjHcomp2 Qe (Zx x .zero R));have s:HEq (V3 (Rr F W α p hc) (I3 F M)) (V3 (V3 (I3 F g') o) (I3 F r)):=Qd (Zc (p1 F) i.symm) (Zc (p1 F) e.symm) rfl (Zt (Ze ((Zc (p2 F) (Rn α p hc).symm).trans (ZF F _ _))) (QE (Zc (p1 F) e.symm) (Zc (p1 F) i.symm) rfl (Qb F i.symm rfl (Rg α p hc)).symm (Qb F e i (adjHcomp2 (Zx .zero y L) (adjHcomp2 Q1 (Zx x .zero R)))))) (Zt (Ze ((Zc (p2 F) (Rt α p hc).symm).trans (ZF F _ _))) (QE (Zc (p1 F) e.symm) (Zc (p1 F) i.symm) rfl (Qb F i.symm rfl (Rg α p hc)).symm (Qb F e i (adjHcomp2 (Zx .zero y L) (adjHcomp2 Q2 (Zx x .zero R)))))) (Qb F i e r) (Qb F i e r) (RO F W α p hc) (QB (Zc (p1 F) i.symm) (Zc (p1 F) e.symm) (Qb F i e r));have t:=ZU H (I3 F g') o (I3 F r)
   let θ_dm:ZC (A:=.zero) (B:=.zero) (adjVcomp2 Q1 Qe) (adjVcomp2 Q2 Qe):=PLift.up fun arg => match arg with |⟨0,_⟩=>zl 1|⟨1,_⟩=>zl 1
   let θ_dm_w:=aH (A:=x) (B:=.zero) (C:=y) (a3 (A:=.zero) (B:=y) (Zx .zero y L)) (aH (A:=x) (B:=.zero) (C:=.zero) θ_dm (a3 (A:=x) (B:=.zero) (Zx x .zero R)))
   have v:HEq (V3 o (I3 F r)) (Qh F W θ_dm_w):=by
    have w:=R5 F l (Qm F W) m;have D:HEq (I3 F r) (H3 l (H3 (I3 F Qe) m)):=Zt (QH H F (Zx .zero y L) (adjHcomp2 Qe (Zx x .zero R))) (Qw rfl rfl (Q8 F 2 R) (Q8 F 1 R) Zr Zr (ZE F _ _) (ZE F _ _) Zr (QH H F Qe (Zx x .zero R)));have E:=(Q8 F (x:=x) (y:=.zero) (z:=y) L (adjComp1 (x:=x) (y:=.zero) (z:=.zero) 1 R)).trans (Zc (K.comp1 (p1 F L)) (Q8 F (x:=x) (y:=.zero) (z:=.zero) 1 R));have G:=(Q8 F (x:=x) (y:=.zero) (z:=y) L (adjComp1 (x:=x) (y:=.zero) (z:=.zero) 2 R)).trans (Zc (K.comp1 (p1 F L)) (Q8 F (x:=x) (y:=.zero) (z:=.zero) 2 R))
    have I:HEq (V3 o (I3 F r)) (V3 (H3 l (H3 (Qm F W) m)) (H3 l (H3 (I3 F Qe) m))):=Qd G E G (Zt (ZE F _ _) (Q4 rfl rfl (Q8 F 1 R) (Q8 F 2 R) Zr (ZE F _ _))) (Zt (ZE F _ _) (Q4 rfl rfl (Q8 F 1 R) (Q8 F 2 R) Zr (ZE F _ _))) (Zt (ZE F _ _) (Q4 rfl rfl (Q8 F 2 R) (Q8 F 1 R) Zr (ZE F _ _))) (Zt (ZE F _ _) (Q4 rfl rfl (Q8 F 2 R) (Q8 F 1 R) Zr (ZE F _ _)))
      w D
    have J:=S7 H l l (Qm F W) (I3 F Qe) m m;have N:K.vcomp2 (Px F .zero y L) (Px F .zero y L)=Px F .zero y L:=(ZF F _ _).symm.trans (Zc (p2 F) (Q0 fun _=>rfl));have O:HEq (V3 l l) l:=Zt (QX H F (Zx .zero y L) (Zx .zero y L)).symm (QB rfl rfl (Ze (Zc (p2 F) (Q0 fun _=>rfl))));have P:K.vcomp2 (Px F x .zero R) (Px F x .zero R)=Px F x .zero R:=(ZF F _ _).symm.trans (Zc (p2 F) (Q0 fun _=>rfl));have S:HEq (V3 m m) m:=Zt (QX H F (Zx x .zero R) (Zx x .zero R)).symm (QB rfl rfl (Ze (Zc (p2 F) (Q0 fun _=>rfl))));have T:=Qw rfl rfl rfl rfl (Ze N) (Ze N) (Q4 rfl rfl rfl rfl (Ze (ZF F Q1 Qe).symm) (Ze P)) (Q4 rfl rfl rfl rfl (Ze (ZF F Q2 Qe).symm) (Ze P)) O (Qw rfl rfl rfl rfl (Ze (ZF F Q1 Qe).symm) (Ze (ZF F Q2 Qe).symm) (Ze P) (Ze P) (T5 H F W) S);have U:=(T6 H F W θ_dm (Zx x .zero R)).symm;have V:=(Tb H F W (Zx .zero y L) (aH (A:=x) (B:=.zero) (C:=.zero) θ_dm (a3 (A:=x) (B:=.zero) (Zx x .zero R)))).symm;have X:HEq (H3 l (H3 (Qh F W θ_dm) m)) (Qh F W θ_dm_w):=Zt (Qw rfl rfl (Q8 F 2 R).symm (Q8 F 2 R).symm Zr Zr (ZE F _ _).symm (ZE F _ _).symm Zr U) V;exact Zt I (Zt J (Zt T X))
   have Y:adjVcomp2 (adjHcomp2 (Zx .zero y L) (adjHcomp2 Q1 (Zx x .zero R))) r =
     adjHcomp2 (Zx .zero y L) (adjHcomp2 (adjVcomp2 Q1 Qe) (Zx x .zero R)):=by
    apply Q0;intro j;have v0:=R0 (x:=x) (y:=y) L R Qe j;have v1:=R0 (x:=x) (y:=y) L R Q1 ((adjHcomp2 (Zx .zero y L) (adjHcomp2 Qe (Zx x .zero R))).1 j);have v2:=R0 (x:=x) (y:=y) L R (adjVcomp2 Q1 Qe) j;change ((adjHcomp2 (Zx .zero y L) (adjHcomp2 Q1 (Zx x .zero R))).1 ((adjHcomp2 (Zx .zero y L) (adjHcomp2 Qe (Zx x .zero R))).1 j)).1=((adjHcomp2 (Zx .zero y L) (adjHcomp2 (adjVcomp2 Q1 Qe) (Zx x .zero R))).1 j).1;rw[v1,v2];have v3:ordSize .zero .zero 1=1:=rfl;have v4:ordSize .zero .zero 2=2:=rfl;by_cases v5:j.1<ordSize .zero y L;{rw[ZH v5] at v0 ⊢;rw[ZH (by omega)];omega};{rw[ZG v5] at v0 ⊢;by_cases v6:j.1<ordSize .zero y L+2;{rw[ZH (by omega)] at v0;have v7:=Th ⟨j.1-ordSize .zero y L,by omega⟩;rw[ZG (by omega),ZH (by omega),ZH (by omega)];have v8:(Q1.1 ⟨0,by decide⟩).1=0:=rfl;rw[S6 Q1];have v9:((adjVcomp2 Q1 Qe).1 ⟨j.1-ordSize .zero y L,by omega⟩).1=0:=(by dsimp only[adjVcomp2,adjLData];rw[S6 Q1];exact v8);omega};{rw[ZG (by omega)] at v0;rw[ZG (by omega),ZG (by omega),ZG (by omega)];omega}}
   have va:adjVcomp2 (adjHcomp2 (Zx .zero y L) (adjHcomp2 Q2 (Zx x .zero R))) r =
     adjHcomp2 (Zx .zero y L) (adjHcomp2 (adjVcomp2 Q2 Qe) (Zx x .zero R)):=by
    apply Q0;intro j;have v0:=R0 (x:=x) (y:=y) L R Qe j;have v1:=R0 (x:=x) (y:=y) L R Q2 ((adjHcomp2 (Zx .zero y L) (adjHcomp2 Qe (Zx x .zero R))).1 j);have v2:=R0 (x:=x) (y:=y) L R (adjVcomp2 Q2 Qe) j;change ((adjHcomp2 (Zx .zero y L) (adjHcomp2 Q2 (Zx x .zero R))).1 ((adjHcomp2 (Zx .zero y L) (adjHcomp2 Qe (Zx x .zero R))).1 j)).1=((adjHcomp2 (Zx .zero y L) (adjHcomp2 (adjVcomp2 Q2 Qe) (Zx x .zero R))).1 j).1;rw[v1,v2];have v3:ordSize .zero .zero 1=1:=rfl;have v4:ordSize .zero .zero 2=2:=rfl;by_cases v5:j.1<ordSize .zero y L;{rw[ZH v5] at v0 ⊢;rw[ZH (by omega)];omega};{rw[ZG v5] at v0 ⊢;by_cases v6:j.1<ordSize .zero y L+2;{rw[ZH (by omega)] at v0;have v7:=Th ⟨j.1-ordSize .zero y L,by omega⟩;rw[ZG (by omega),ZH (by omega),ZH (by omega)];have vb:(Q2.1 ⟨0,by decide⟩).1=1:=rfl;rw[S6 Q2];have vc:((adjVcomp2 Q2 Qe).1 ⟨j.1-ordSize .zero y L,by omega⟩).1=1:=(by dsimp only[adjVcomp2,adjLData];rw[S6 Q2];exact vb);omega};{rw[ZG (by omega)] at v0;rw[ZG (by omega),ZG (by omega),ZG (by omega)];omega}}
   have vd:HEq (V3 (I3 F g') (V3 o (I3 F r))) (V3 (I3 F g') (Qh F W θ_dm_w)):=Qd rfl rfl rfl Zr Zr (Ze ((ZF F _ _).symm.trans (Zc (p2 F) Y))) (Ze ((ZF F _ _).symm.trans (Zc (p2 F) va)))
     Zr v
   have ve:=Sc H F W g' θ_dm_w
   have vf:Qq i rfl (adjVcomp2 g' (adjHcomp2 (Zx .zero y L) (adjHcomp2 (adjVcomp2 Q1 Qe) (Zx x .zero R)))) =
     adjVcomp2 α M:=by
    rw[← Y];apply Q0;intro j;have J:((adjVcomp2 α M).1 j).1=((adjVcomp2 (Rg α p hc) (adjVcomp2 (QA n p hc.hp_lt hc.hp_bot hc.hp_top Q1) M)).1 j).1:=Zc (fun f=>(f.1 (M.1 j)).1) (Rn α p hc).symm;rw[J,Qi i rfl _ j ⟨j.1,by rw[i];exact j.2⟩ rfl];have vg:=Qi i e r j ⟨j.1,by rw[i];exact j.2⟩ rfl;let w0:=(adjHcomp2 (Zx .zero y L) (adjHcomp2 Q1 (Zx x .zero R))).1 (r.1 ⟨j.1,by rw[i];exact j.2⟩);dsimp only[adjVcomp2,adjLData,g',QA];rw[Qi i.symm rfl (Rg α p hc) w0 ⟨w0.1,by rw[← i];exact w0.2⟩ rfl]
    apply Zc (fun u=>(Rg α p hc |>.1 u).1);apply Fx
    rw[Qi e i (adjHcomp2 (Zx .zero y L) (adjHcomp2 Q1 (Zx x .zero R))) (M.1 j) (r.1 ⟨j.1,by rw[i];exact j.2⟩) vg]
   have vi:Qq i rfl (adjVcomp2 g' (adjHcomp2 (Zx .zero y L) (adjHcomp2 (adjVcomp2 Q2 Qe) (Zx x .zero R)))) =
     adjVcomp2 (Q5 α p hc) M:=by
    rw[← va];apply Q0;intro j;have J:((adjVcomp2 (Q5 α p hc) M).1 j).1=((adjVcomp2 (Rg α p hc) (adjVcomp2 (QA n p hc.hp_lt hc.hp_bot hc.hp_top Q2) M)).1 j).1:=Zc (fun f=>(f.1 (M.1 j)).1) (Rt α p hc).symm;rw[J,Qi i rfl _ j ⟨j.1,by rw[i];exact j.2⟩ rfl];have vg:=Qi i e r j ⟨j.1,by rw[i];exact j.2⟩ rfl;let w1:=(adjHcomp2 (Zx .zero y L) (adjHcomp2 Q2 (Zx x .zero R))).1 (r.1 ⟨j.1,by rw[i];exact j.2⟩);dsimp only[adjVcomp2,adjLData,g',QA];rw[Qi i.symm rfl (Rg α p hc) w1 ⟨w1.1,by rw[← i];exact w1.2⟩ rfl]
    apply Zc (fun u=>(Rg α p hc |>.1 u).1);apply Fx
    rw[Qi e i (adjHcomp2 (Zx .zero y L) (adjHcomp2 Q2 (Zx x .zero R))) (M.1 j) (r.1 ⟨j.1,by rw[i];exact j.2⟩) vg]
   exact Zt s (Zt t (Zt vd (Zt ve (Zt (TA F W i rfl (T2 g' θ_dm_w)).symm (RA F W vf vi _ _)))))
 ·
   by_cases vk:p<q
   · have vl:p<ordSize x y (n+1):=by have:=hc.hp_lt;rw[OMA.S4b.QY];omega
     refine SK H F W α p hc M ⟨p,vl⟩ ?_;intro j;rw[Tl n q a b c j];constructor;{intro h;by_cases v5:j.1<q;{rw[ZJ v5] at h;exact Fx h};{rw[ZI v5] at h;by_cases v6:j.1<q+2;{rw[ZJ v6] at h;omega};{rw[ZI v6] at h;omega}}};{intro hj;subst hj;rw[ZJ vk]}
   · have vm:p+1<ordSize x y (n+1):=by have:=hc.hp_lt;rw[OMA.S4b.QY];omega
     refine SK H F W α p hc M ⟨p+1,vm⟩ ?_;intro j;rw[Tl n q a b c j];constructor;{intro h;by_cases v5:j.1<q;{rw[ZJ v5] at h;omega};{rw[ZI v5] at h;by_cases v6:j.1<q+2;{rw[ZJ v6] at h;omega};{rw[ig v6] at h;exact Fx (by dsimp only;omega)}}};{intro hj;subst hj;rw[ig (by dsimp only;omega),ig (by dsimp only;omega)];dsimp only;omega}
lemma Tm {K:Z3} (H:Zi K) (F:ZA K) (W:QN F) {x y:Zo} {n k:Nat} {α β:Zh x y n k} (θ:ZC (A:=x) (B:=y) α β) (q:Nat) (hlt:q<ordSize x y n) (hbot:y=.one→0<q) (htop:x=.one→q+1<ordSize x y n) :
  let M:=SS (x:=x) (y:=y) n q hlt hbot htop
  HEq (V3 (Qh F W θ) (I3 F M))
    (Qh F W (Rd θ M)):=by
 intro M
 have a:∀(d:Nat) (α:Zh x y n k) (θ:ZC (A:=x) (B:=y) α β),
   QM α β=d →
   HEq (V3 (Qh F W θ) (I3 F M))
     (Qh F W (Rd θ M)):=by
  intro d;induction d with
 |zero=>
   intro α θ hd;have hαβ:α=β:=Q0 (fun i=>by have b:=(Rw θ.down).mp hd i;omega);subst hαβ;have c:Qh F W θ=I3 F α:=Rm F W α;have e:Qh F W (Rd θ M)=I3 F (adjVcomp2 α M):=Rm F W (adjVcomp2 α M);rw[c,e];exact(QX H F α M).symm
 |succ d' ih=>
   intro α θ hd;have f:0<QM α β:=by omega
   let p:=RI (ordSize x y n) (fun i=>(α.1 i).1) (fun i=>(β.1 i).1);have g:=QU θ f;let j:QW α p:=g.elim (fun j _=>j);let l:∀ i,((Q5 α p j).1 i).1≤(β.1 i).1:=g.elim (fun _ h=>h.1);have m:QM (Q5 α p j) β=d':=(by have h:QM (Q5 α p j) β+1=QM α β:=g.elim (fun _ h=>h.2);omega);let Y3:ZC (A:=x) (B:=y) (Q5 α p j) β:=⟨l⟩;have o:Qh F W θ=K.mcomp3 (Qh F W Y3) (Rr F W α p j):=Sg F W θ f;have hstep:=TL H F W α p j q hlt hbot htop;have r:=ih (Q5 α p j) Y3 m;dsimp only[V3,I3];rw[o,← ZT H (K.id3 (p2 F M)),Z0 H];have s:=Ri rfl rfl (Ze (ZF F α M).symm) (Ze (ZF F (Q5 α p j) M).symm) (Ze (ZF F β M).symm) r hstep;exact Zt s (Ze (RM H F W (Rd Y3 M) (Rd (PLift.up (R7 α p j)) M)).symm)
 exact a (QM α β) α θ rfl
def R4 (N:Nat)(f:Fin N→Nat)(p:Nat):Nat:=
 match N with
|0=>0
|N'+1=>R4 N' (fun j=>f ⟨j.1,by omega⟩) p+if f ⟨N',by omega⟩=p then 1 else 0
lemma Te (N:Nat)(f:Fin N→Nat)(p:Nat):R4 N f p=0↔∀ j:Fin N,f j≠p:=by
 induction N with
|zero=>exact ⟨fun _ j=>Fin.elim0 j,fun _=>rfl⟩
|succ N' ih=>
  dsimp only[R4];constructor;{intro h j;have a:R4 N' (fun k=>f ⟨k.1,by omega⟩) p=0:=(by split at h<;>omega);have b:f ⟨N',by omega⟩≠p:=(by intro heq;rw[ZJ heq] at h;omega);by_cases c:j.1<N';{exact(ih (fun k=>f ⟨k.1,by omega⟩)).mp a ⟨j.1,c⟩};{have:j=⟨N',by omega⟩:=Fx (by have:=j.2;dsimp only;omega);rw[this];exact b}};{intro h;have a:R4 N' (fun k=>f ⟨k.1,by omega⟩) p=0:=(ih (fun k=>f ⟨k.1,by omega⟩)).mpr (fun k=>h ⟨k.1,by omega⟩);rw[a,ZI (h ⟨N',by omega⟩)]}
lemma T7 (N:Nat)(f:Fin N→Nat)(p:Nat)(h1:R4 N f p=1):∃ q:Fin N,∀ j:Fin N,f j=p↔j=q:=by
 induction N with
|zero=>dsimp only[R4] at h1;omega
|succ N' ih=>
  dsimp only[R4] at h1;by_cases a:f ⟨N',by omega⟩=p
  · rw[ZJ a] at h1;have b:R4 N' (fun k=>f ⟨k.1,by omega⟩) p=0:=(by omega);have c:=(Te N' (fun k=>f ⟨k.1,by omega⟩) p).mp b;refine ⟨⟨N',by omega⟩,fun j=>⟨fun hj=>?_,fun hj=>by rw[hj];exact a⟩⟩;by_cases d:j.1<N';{exact absurd hj (c ⟨j.1,d⟩)};{exact Fx (by have:=j.2;dsimp only;omega)}
  · rw[ZI a] at h1
    rcases ih (fun k=>f ⟨k.1,by omega⟩) (by omega) with ⟨q',hq'⟩;refine ⟨⟨q'.1,by omega⟩,fun j=>?_⟩;by_cases d:j.1<N'
    · constructor
      · intro hj;have:=(hq' ⟨j.1,d⟩).mp hj;exact Fx (by have h:=Zc Fin.val this;dsimp only at h ⊢;exact h)
      · intro hj;have:(⟨j.1,d⟩:Fin N')=q':=Fx (by have h:=Zc Fin.val hj;dsimp only at h ⊢;exact h);exact(hq' ⟨j.1,d⟩).mpr this
    · have e:j=⟨N',by omega⟩:=Fx (by have:=j.2;dsimp only;omega);constructor;{intro hj;rw[e] at hj;exact absurd hj a};{intro hj;have:j.1=q'.1:=Zc Fin.val hj;have:=q'.2;omega}
lemma TM (N:Nat)(f:Fin N→Nat)(a:∀ i j:Fin N,i.1≤j.1→f i≤f j)(p:Nat)(h2:2≤R4 N f p):∃ q:Nat,∃ hq:q+1<N,f ⟨q,by omega⟩=p∧f ⟨q+1,hq⟩=p:=by
 induction N with
|zero=>dsimp only[R4] at h2;omega
|succ N' ih=>
  dsimp only[R4] at h2;by_cases b:f ⟨N',by omega⟩=p
  · rw[ZJ b] at h2
    by_cases c:2≤R4 N' (fun k=>f ⟨k.1,by omega⟩) p
    · rcases ih (fun k=>f ⟨k.1,by omega⟩) (fun i j hij=>a ⟨i.1,by omega⟩ ⟨j.1,by omega⟩ hij) c with ⟨q,hq,hq1,hq2⟩;exact ⟨q,by omega,hq1,hq2⟩
    · have d:R4 N' (fun k=>f ⟨k.1,by omega⟩) p=1:=by omega
      rcases T7 N' (fun k=>f ⟨k.1,by omega⟩) p d with ⟨q',hq'⟩;have e:=(hq' q').mpr rfl;have g:0<N':=by have:=q'.2;omega
      have h:=a ⟨q'.1,by omega⟩ ⟨N'-1,by omega⟩ (by have:=q'.2;dsimp only;omega);have l:=a ⟨N'-1,by omega⟩ ⟨N',by omega⟩ (by dsimp only;omega);refine ⟨N'-1,by omega,by omega,?_⟩;have m:(⟨N'-1+1,by omega⟩:Fin (N'+1))=⟨N',by omega⟩:=Fx (by dsimp only;omega);rw[m];exact b
  · rw[ZI b] at h2;rcases ih (fun k=>f ⟨k.1,by omega⟩) (fun i j hij=>a ⟨i.1,by omega⟩ ⟨j.1,by omega⟩ hij) (by omega) with ⟨q,hq,hq1,hq2⟩;exact ⟨q,by omega,hq1,hq2⟩
lemma TZ (N q:Nat)(hq:q+1<N+1)(f:Fin (N+1)→Nat)(p:Nat)(a:f ⟨q,by omega⟩=p)(b:f ⟨q+1,hq⟩=p):let g:Fin N→Nat:=fun i=>if i.1≤q then f ⟨i.1,by omega⟩ else f ⟨i.1+1,by omega⟩
  R4 N g p+1=R4 (N+1) f p:=by
 intro g
 have c:∀(k:Nat) (hk:k≤q),
   R4 k (fun i:Fin k=>g ⟨i.1,by omega⟩) p =
   R4 k (fun i:Fin k=>f ⟨i.1,by omega⟩) p:=by
  intro k;induction k with
 |zero=>intro _;rfl
 |succ k' ih=>
   intro hk;dsimp only[R4];rw[ih (by omega)];have d:g ⟨k',by omega⟩=f ⟨k',by omega⟩:=by dsimp only[g];rw[ip (by omega)]
   have e:(if g ⟨k',by omega⟩=p then 1 else 0)=(if f ⟨k',by omega⟩=p then 1 else 0):=
    Zc (fun v=>if v=p then 1 else 0) d
   omega
 have h:∀(k:Nat) (hk1:q<k) (hk2:k≤N),
   R4 k (fun i:Fin k=>g ⟨i.1,by omega⟩) p+1 =
   R4 (k+1) (fun i:Fin (k+1)=>f ⟨i.1,by omega⟩) p:=by
  intro k;induction k with
 |zero=>intro hk1;omega
 |succ k' ih=>
   intro hk1 hk2;by_cases j:q<k'
   · have l:=ih j (by omega)
     have d:g ⟨k',by omega⟩=f ⟨k'+1,by omega⟩:=(by dsimp only[g];rw[ig (by omega)])
     have e:(if g ⟨k',by omega⟩=p then 1 else 0)=(if f ⟨k'+1,by omega⟩=p then 1 else 0):=
      Zc (fun v=>if v=p then 1 else 0) d
     change R4 k' (fun i:Fin k'=>g ⟨i.1,by omega⟩) p+(if g ⟨k',by omega⟩=p then 1 else 0)+1 =
      R4 (k'+1) (fun i:Fin (k'+1)=>f ⟨i.1,by omega⟩) p+(if f ⟨k'+1,by omega⟩=p then 1 else 0)
     omega
   · have m:k'=q:=by omega
     subst m;dsimp only[R4];have n:=c k' (nr k');have d:g ⟨k',by omega⟩=f ⟨k',by omega⟩:=by dsimp only[g];rw[ip (Nat.le_refl k')]
     have o:(if g ⟨k',by omega⟩=p then 1 else 0)=1:=(by rw[d,ZJ a])
     have r:(if f ⟨k',by omega⟩=p then 1 else 0)=1:=(by rw[ZJ a])
     have s:(if f ⟨k'+1,by omega⟩=p then 1 else 0)=1:=(by rw[ZJ b])
     omega
 exact h N (by omega) (nr N)
lemma Un {K:Z3}(H:Zi K)(F:ZA K)(W:QN F){x y:Zo}{n k:Nat}(α:Zh x y n k)(p:Nat)(hc:QW α p):∀(c:Nat) {m:Nat} (γ:Zh x y m n),R4 (ordSize x y m) (fun j=>(γ.1 j).1) p=c→HEq (V3 (Rr F W α p hc) (I3 F γ)) (Qh F W (Rd (PLift.up (R7 α p hc)) γ)):=by
 intro c;induction c with
|zero=>
   intro m γ hc0;exact SA H F W α p hc γ ((Te (ordSize x y m) (fun j=>(γ.1 j).1) p).mp hc0)
|succ c' ih=>
   intro m γ hcs;cases c' with
  |zero=>
     rcases T7 (ordSize x y m) (fun j=>(γ.1 j).1) p hcs with ⟨q,hq⟩;exact SK H F W α p hc γ q hq
  |succ c''=>
     have a:2≤R4 (ordSize x y m) (fun j=>(γ.1 j).1) p:=(by omega);rcases TM (ordSize x y m) (fun j=>(γ.1 j).1) (fun i j hij=>γ.mono i j hij) p a with ⟨q,hq,hγq,hγq1⟩
     have b:0<m:=by
       cases m with
      |zero=>
         cases x<;>cases y<;>dsimp only[ordSize] at hq;{omega};{omega};{omega}
         ·
           omega
      |succ _=>exact Nat.succ_pos _
     cases m with
    |zero=>omega
    |succ m'=>
       have d:q<ordSize x y m':=(by rw[OMA.S4b.QY] at hq;omega);have e:y=.one→0<q:=(by intro hy;have f:=hc.hp_bot hy;have g:=γ.presBot hy;by_cases l:q=0;{have:(⟨q,by omega⟩:Fin (ordSize x y (m'+1)))=⟨0,TI x y (m'+1) hy⟩:=Fx l;rw[this] at hγq;omega};{omega})
       have o:x=.one→q+1<ordSize x y m':=by
         intro hx;have r:=hc.hp_top hx;have s:=γ.presTop hx;by_cases t:q+1=ordSize x y m'
         · have:(⟨q+1,hq⟩:Fin (ordSize x y (m'+1)))=⟨ordSize x y (m'+1)-1,by rw[OMA.S4b.QY];omega⟩:=
             Fx (by have h:=OMA.S4b.QY x y m';dsimp only;omega)
           rw[this] at hγq1;omega
         · omega
       let M:=SS (x:=x) (y:=y) m' q d e o
       let γ1:Zh x y m' n:=
         { toFun:=fun i=>if i.1≤q then γ.toFun ⟨i.1,by have:=i.2;rw[OMA.S4b.QY];omega⟩
                             else γ.1 ⟨i.1+1,by have:=i.2;rw[OMA.S4b.QY];omega⟩
           mono:=fun i j hij=>by
             by_cases v:i.1≤q;{rw[ZJ v];by_cases w:j.1≤q;{rw[ZJ w];exact γ.mono ⟨i.1,_⟩ ⟨j.1,_⟩ hij};{rw[ig w];exact γ.mono ⟨i.1,_⟩ ⟨j.1+1,_⟩ (by dsimp only;omega)}};{rw[ZI v];have w:¬ (j.1≤q):=(by omega);rw[ig w];exact γ.mono ⟨i.1+1,_⟩ ⟨j.1+1,_⟩ (by dsimp only;omega)}
           presBot:=fun hy=>by
             have z:=e hy;dsimp only;rw[ip (by omega)];exact γ.presBot hy
           presTop:=fun hx=>by
             have t:=o hx;dsimp only;rw[ig (by omega)]
             have A:(⟨ordSize x y m'-1+1,by rw[OMA.S4b.QY];omega⟩:Fin (ordSize x y (m'+1))) =
                 ⟨ordSize x y (m'+1)-1,by rw[OMA.S4b.QY];omega⟩:=
               Fx (by have h:=OMA.S4b.QY x y m';dsimp only;omega)
             rw[A];exact γ.presTop hx }
       have Y6:adjVcomp2 γ1 M=γ:=by
         apply Q0;intro j;dsimp only[adjVcomp2,adjLData];have B:(M.1 j).1=if j.1<q then j.1 else if j.1<q+2 then q else j.1-1:=Tl m' q d e o j
         by_cases C:j.1<q
         · rw[ZJ C] at B;dsimp only[γ1];rw[ip (by omega)];exact Zc (fun u=>(γ.toFun u).1) (Fx (by dsimp only;omega))
         · rw[ZI C] at B
           by_cases D:j.1<q+2
           · rw[ZJ D] at B
             dsimp only[γ1];rw[ip (by omega)]
             have E:(γ.1 ⟨(M.1 j).1,by rw[OMA.S4b.QY];omega⟩).1=p:=by
               have A:(⟨(M.1 j).1,by rw[OMA.S4b.QY];omega⟩:Fin (ordSize x y (m'+1)))=⟨q,by omega⟩:=
                 Fx B
               rw[A];exact hγq
             by_cases G:j.1=q;{have A:j=⟨q,by omega⟩:=Fx G;rw[← A] at hγq;rw[hγq];exact E};{have A:j=⟨q+1,hq⟩:=Fx (by dsimp only;omega);rw[← A] at hγq1;rw[hγq1];exact E}
           · rw[ZI D] at B;dsimp only[γ1];rw[ig (by omega)];exact Zc (fun u=>(γ.toFun u).1) (Fx (by dsimp only;omega))
       have I:R4 (ordSize x y m') (fun j=>(γ1.1 j).1) p=c''+1:=by
         have J:=TZ (ordSize x y m') q (by rw[OMA.S4b.QY] at hq;exact hq) (fun j=>(γ.1 ⟨j.1,by rw[OMA.S4b.QY];exact j.2⟩).1) p hγq hγq1
         have hγ1_fun:(fun j:Fin (ordSize x y m')=>(γ1.1 j).1)=(fun i:Fin (ordSize x y m')=>if i.1≤q then (γ.1 ⟨i.1,by rw[OMA.S4b.QY];omega⟩).1
               else (γ.1 ⟨i.1+1,by rw[OMA.S4b.QY];omega⟩).1):=by
           funext i;dsimp only[γ1];split<;>rfl
         have hγ_cnt:R4 (ordSize x y m'+1) (fun j=>(γ.1 ⟨j.1,by rw[OMA.S4b.QY];exact j.2⟩).1) p =
             R4 (ordSize x y (m'+1)) (fun j=>(γ.1 j).1) p:=by
           have L:∀{N₁ N₂:Nat} (hN:N₁=N₂) (f₁:Fin N₁→Nat) (f₂:Fin N₂→Nat),
               (∀ i:Fin N₁,f₁ i=f₂ ⟨i.1,hN ▸ i.2⟩)→R4 N₁ f₁ p=R4 N₂ f₂ p:=by
             intro N₁ N₂ hN f₁ f₂ hf;subst hN;have:f₁=f₂:=funext hf;subst this;rfl
           exact L (OMA.S4b.QY x y m').symm _ _ (fun _=>rfl)
         rw[hγ1_fun];dsimp only at J;omega
       have N:=ih γ1 I
       have O:HEq (V3 (Rr F W α p hc) (I3 F γ)) (V3 (V3 (Rr F W α p hc) (I3 F γ1)) (I3 F M)):=
         Zt (Qd rfl rfl rfl Zr Zr (by rw[← Y6];exact Ze (ZF F γ1 M)) (by rw[← Y6];exact Ze (ZF F γ1 M))
             Zr (by rw[← Y6];exact QX H F γ1 M)) (ZU H (Rr F W α p hc) (I3 F γ1) (I3 F M)).symm
       have P:HEq (V3 (V3 (Rr F W α p hc) (I3 F γ1)) (I3 F M)) (V3 (Qh F W (Rd (PLift.up (R7 α p hc)) γ1)) (I3 F M)):=Qd rfl rfl rfl (Ze (ZF F α γ1).symm) (Ze (ZF F (Q5 α p hc) γ1).symm)
           Zr Zr N Zr
       have R:=Tm H F W (Rd (PLift.up (R7 α p hc)) γ1) q d e o;have S:adjVcomp2 (adjVcomp2 α γ1) M=adjVcomp2 α γ:=(by rw[← Y6];rfl);have T:adjVcomp2 (adjVcomp2 (Q5 α p hc) γ1) M=adjVcomp2 (Q5 α p hc) γ:=(by rw[← Y6];rfl);exact Zt O (Zt P (Zt R (RA F W S T _ _)))
lemma TU {K:Z3} (H:Zi K) (F:ZA K) (W:QN F) {x y:Zo} {m n k:Nat} {α β:Zh x y n k} (θ:ZC (A:=x) (B:=y) α β) (γ:Zh x y m n) :
  HEq (V3 (Qh F W θ) (I3 F γ))
    (Qh F W (Rd θ γ)):=by
 have a:∀(d:Nat) (α:Zh x y n k) (θ:ZC (A:=x) (B:=y) α β),
   QM α β=d →
   HEq (V3 (Qh F W θ) (I3 F γ))
     (Qh F W (Rd θ γ)):=by
  intro d;induction d with
 |zero=>
   intro α θ hd;have hαβ:α=β:=Q0 (fun i=>by have b:=(Rw θ.down).mp hd i;omega);subst hαβ;have c:Qh F W θ=I3 F α:=Rm F W α;have e:Qh F W (Rd θ γ)=I3 F (adjVcomp2 α γ):=Rm F W (adjVcomp2 α γ);rw[c,e];exact(QX H F α γ).symm
 |succ d' ih=>
   intro α θ hd;have f:0<QM α β:=by omega
   let p:=RI (ordSize x y n) (fun i=>(α.1 i).1) (fun i=>(β.1 i).1);have g:=QU θ f;let l:QW α p:=g.elim (fun l _=>l);let o:∀ i,((Q5 α p l).1 i).1≤(β.1 i).1:=g.elim (fun _ h=>h.1);have q:QM (Q5 α p l) β=d':=(by have h:QM (Q5 α p l) β+1=QM α β:=g.elim (fun _ h=>h.2);omega);let Y3:ZC (A:=x) (B:=y) (Q5 α p l) β:=⟨o⟩;have r:Qh F W θ=K.mcomp3 (Qh F W Y3) (Rr F W α p l):=Sg F W θ f;have hstep:=Un H F W α p l (R4 (ordSize x y m) (fun j=>(γ.1 j).1) p) γ rfl;have s:=ih (Q5 α p l) Y3 q;dsimp only[V3,I3];rw[r,← ZT H (K.id3 (p2 F γ)),Z0 H];have t:=Ri rfl rfl (Ze (ZF F α γ).symm) (Ze (ZF F (Q5 α p l) γ).symm) (Ze (ZF F β γ).symm) s hstep;exact Zt t (Ze (RM H F W (Rd Y3 γ) (Rd (PLift.up (R7 α p l)) γ)).symm)
 exact a (QM α β) α θ rfl
lemma Uo {K:Z3} (H:Zi K) (F:ZA K) (W:QN F) {x y:Zo} {m n k:Nat} {α₁ β₁:Zh x y n k} {α₂ β₂:Zh x y m n} (θ₁:ZC (A:=x) (B:=y) α₁ β₁) (θ₂:ZC (A:=x) (B:=y) α₂ β₂) :
  HEq (Qh F W (aV (A:=x) (B:=y) θ₁ θ₂))
    (V3 (Qh F W θ₁) (Qh F W θ₂)):=by
 have a:V3 (Qh F W θ₁) (Qh F W θ₂)=K.mcomp3 (V3 (I3 F β₁) (Qh F W θ₂))
       (V3 (Qh F W θ₁) (I3 F α₂)):=by
  rw[← Z0 H,ZT H,ZZ H]
 rw[a];have b:=Sc H F W β₁ θ₂;have c:=TU H F W θ₁ α₂;have d:=Ri rfl rfl (Ze (ZF F α₁ α₂).symm) (Ze (ZF F β₁ α₂).symm) (Ze (ZF F β₁ β₂).symm) b c;have e:Qh F W (adjLData.vcomp3 (A:=x) (B:=y) θ₁ θ₂)=K.mcomp3 (Qh F W (T2 β₁ θ₂)) (Qh F W (Rd θ₁ α₂)):=RM H F W (T2 β₁ θ₂) (Rd θ₁ α₂);rw[e];exact d.symm
def T3 {K:Z3}(H:Zi K)(F:ZA K)(W:QN F):ZB K where
 toStrict2Functor:=F
 map3:=fun θ=>Qh F W θ
 map3_id:=fun α=>Rm F W α
 map3_mcomp:=fun θ₁ θ₂=>RM H F W θ₁ θ₂
 map3_vcomp:=fun θ₁ θ₂=>Uo H F W θ₁ θ₂
 map3_hcomp:=fun θ₁ θ₂=>Ul H F W θ₁ θ₂
lemma Sn {K:Z3}(H:Zi K)(F:ZA K)(W:QN F):Extends2Functor F (T3 H F W):=rfl
end OMA.S4c
namespace OMA.S5
open OMA.S_mo_425175
open OMA.S4
open OMA.S4b
open OMA.S4c
lemma T4 {x y:Zo} {f₁ f₂ g₁ g₂:Nat} {α₁ β₁:Zh x y f₁ g₁} {α₂ β₂:Zh x y f₂ g₂} (hf:f₁=f₂) (hg:g₁=g₂) (hα:HEq α₁ α₂) (hβ:HEq β₁ β₂) (θ₁:ZC (A:=x) (B:=y) α₁ β₁)
  (θ₂:ZC (A:=x) (B:=y) α₂ β₂):HEq θ₁ θ₂:=by
 cases hf;cases hg;cases Zq hα;cases Zq hβ;exact Ze (by cases θ₁;cases θ₂;rfl)
lemma TR {f₁ f₂ g₁ g₂:Nat} {α₁ β₁:mD.Hom2 (A:=pu) (B:=pu) f₁ g₁}
  {α₂ β₂:mD.Hom2 (A:=pu) (B:=pu) f₂ g₂} (hf:f₁=f₂) (hg:g₁=g₂) (hα:HEq α₁ α₂) (hβ:HEq β₁ β₂) (θ₁:mD.Hom3 (A:=pu) (B:=pu) α₁ β₁)
  (θ₂:mD.Hom3 (A:=pu) (B:=pu) α₂ β₂):HEq θ₁ θ₂:=by
 cases hf;cases hg;cases Zq hα;cases Zq hβ;exact Ze (by cases θ₁;cases θ₂;rfl)
lemma TB {f₁ f₂ g₁ g₂:Nat} {α₁ β₁:mC.Hom2 (A:=pu) (B:=pu) f₁ g₁}
  {α₂ β₂:mC.Hom2 (A:=pu) (B:=pu) f₂ g₂} (hf:f₁=f₂) (hg:g₁=g₂) (hα:HEq α₁ α₂) (hβ:HEq β₁ β₂) (θ₁:mC.Hom3 (A:=pu) (B:=pu) α₁ β₁)
  (θ₂:mC.Hom3 (A:=pu) (B:=pu) α₂ β₂):HEq θ₁ θ₂:=by
 cases hf;cases hg;cases Zq hα;cases Zq hβ;exact Ze (by cases θ₁;cases θ₂;rfl)
lemma Sh {C D:Z3}(F:Zf C D){A B:C.Obj}{f₁ f₂ g₁ g₂:C.Hom1 A B}{α₁ β₁:C.Hom2 f₁ g₁}{α₂ β₂:C.Hom2 f₂ g₂}(hf:f₁=f₂)(hg:g₁=g₂)(hα:HEq α₁ α₂)(hβ:HEq β₁ β₂){θ₁:C.Hom3 α₁ β₁}{θ₂:C.Hom3 α₂ β₂}(hθ:HEq θ₁ θ₂):HEq (F.map3 θ₁) (F.map3 θ₂):=by cases hf;cases hg;cases Zq hα;cases Zq hβ;cases Zq hθ;exact Zr
lemma TN {K:Z3}(_hK:Zi K)(F:ZA K)(a:∃ Psi:ZB K,Extends2Functor F Psi):HasFEtaRetractAdjoint F:=by
 rcases a with ⟨Psi,hEq⟩;dsimp only[Extends2Functor] at hEq;cases hEq
 let b:ZC (A:=.zero) (B:=.one) (adjVcomp2 adjFEta adjEpsF) (Zx .zero .one 1):=⟨fun arg => match arg with |⟨0,_⟩=>zl _|⟨1,_⟩=>Nat.le_succ _⟩
 let e:K.Hom3 (K.vcomp2 (Psi.1.map2 adjFEta) (Psi.1.map2 adjEpsF)) (K.id2 (Psi.1.map1 (adjLData.comp1 adjF (adjLData.comp1 adjG adjF)))):=RY (Psi.1.map2_vcomp adjFEta adjEpsF) (Psi.1.map2_id (A:=.zero) (B:=.one) (1:Nat)) (Psi.map3 b);refine ⟨e,?_,?_⟩
 · have c:HEq (V3 e (K.id3 (Psi.1.map2 adjFEta)))
     (V3 (Psi.map3 b) (Psi.map3 (a3 adjFEta))):=
    Qd rfl rfl rfl (Ze (Psi.1.map2_vcomp adjFEta adjEpsF).symm) (Ze (Psi.1.map2_id (A:=.zero) (B:=.one) (1:Nat)).symm)
     Zr Zr (Ro _ _ _) (Ze (Psi.map3_id adjFEta).symm)
   have d:=(Psi.map3_vcomp b (a3 adjFEta)).symm
   have f:adjVcomp2 (adjVcomp2 adjFEta adjEpsF) adjFEta=adjFEta:=Q0 (by intro i;fin_cases i<;>rfl)
   have g:adjVcomp2 (Zx .zero .one 1) adjFEta=adjFEta:=Q0 (by intro i;fin_cases i<;>rfl)
   have h:HEq (Psi.map3 (aV b (a3 adjFEta))) (Psi.map3 (a3 adjFEta)):=Sh Psi rfl rfl (Ze f) (Ze g) (T4 rfl rfl (Ze f) (Ze g) _ _);exact Zt c (Zt d (Zt h (Ze (Psi.map3_id adjFEta))))
 · have c:HEq (V3 (K.id3 (Psi.1.map2 adjEpsF)) e)
     (V3 (Psi.map3 (a3 adjEpsF)) (Psi.map3 b)):=
    Qd rfl rfl rfl Zr Zr (Ze (Psi.1.map2_vcomp adjFEta adjEpsF).symm) (Ze (Psi.1.map2_id (A:=.zero) (B:=.one) (1:Nat)).symm) (Ze (Psi.map3_id adjEpsF).symm) (Ro _ _ _)
   have d:=(Psi.map3_vcomp (a3 adjEpsF) b).symm
   have f:adjVcomp2 adjEpsF (adjVcomp2 adjFEta adjEpsF)=adjEpsF:=Q0 (by intro i;fin_cases i<;>rfl)
   have g:adjVcomp2 adjEpsF (Zx .zero .one 1)=adjEpsF:=Q0 (by intro i;fin_cases i<;>rfl)
   have h:HEq (Psi.map3 (aV (a3 adjEpsF) b)) (Psi.map3 (a3 adjEpsF)):=Sh Psi rfl rfl (Ze f) (Ze g) (T4 rfl rfl (Ze f) (Ze g) _ _);exact Zt c (Zt d (Zt h (Ze (Psi.map3_id adjEpsF))))
lemma ext_iff_hasFEtaRetract {K:Z3}(H:Zi K)(F:ZA K):(∃ Psi:ZB K,Extends2Functor F Psi)↔HasFEtaRetractAdjoint F:=by constructor;{exact TN H F};{intro he;rcases UF H F he with ⟨W⟩;exact ⟨T3 H F W,Sn H F W⟩}
lemma TC {K:Z3}(_hK:Zi K)(F:ZA K)(a:∃ Psi:ZB K,Extends2Functor F Psi):HasGEpsCoretractAdjoint F:=by
 rcases a with ⟨Psi,hEq⟩;dsimp only[Extends2Functor] at hEq;cases hEq
 let b:ZC (A:=.one) (B:=.zero) (Zx .one .zero 1) (adjVcomp2 adjEtaG adjGEps):=⟨fun arg => match arg with |⟨0,_⟩=>zl _|⟨1,_⟩=>nr _⟩
 let h:K.Hom3 (K.id2 (Psi.1.map1 (adjLData.comp1 (adjLData.comp1 adjG adjF) adjG))) (K.vcomp2 (Psi.1.map2 adjEtaG) (Psi.1.map2 adjGEps)):=RY (Psi.1.map2_id (A:=.one) (B:=.zero) (1:Nat)) (Psi.1.map2_vcomp adjEtaG adjGEps) (Psi.map3 b);refine ⟨h,?_,?_⟩
 · have c:HEq (V3 (K.id3 (Psi.1.map2 adjGEps)) h)
     (V3 (Psi.map3 (a3 adjGEps)) (Psi.map3 b)):=
    Qd rfl rfl rfl Zr Zr (Ze (Psi.1.map2_id (A:=.one) (B:=.zero) (1:Nat)).symm) (Ze (Psi.1.map2_vcomp adjEtaG adjGEps).symm) (Ze (Psi.map3_id adjGEps).symm) (Ro _ _ _)
   have d:=(Psi.map3_vcomp (a3 adjGEps) b).symm
   have e:adjVcomp2 adjGEps (Zx .one .zero 1)=adjGEps:=Q0 (by intro i;fin_cases i<;>rfl)
   have f:adjVcomp2 adjGEps (adjVcomp2 adjEtaG adjGEps)=adjGEps:=Q0 (by intro i;fin_cases i<;>rfl)
   have g:HEq (Psi.map3 (aV (a3 adjGEps) b)) (Psi.map3 (a3 adjGEps)):=Sh Psi rfl rfl (Ze e) (Ze f) (T4 rfl rfl (Ze e) (Ze f) _ _);exact Zt c (Zt d (Zt g (Ze (Psi.map3_id adjGEps))))
 · have c:HEq (V3 h (K.id3 (Psi.1.map2 adjEtaG)))
     (V3 (Psi.map3 b) (Psi.map3 (a3 adjEtaG))):=
    Qd rfl rfl rfl (Ze (Psi.1.map2_id (A:=.one) (B:=.zero) (1:Nat)).symm) (Ze (Psi.1.map2_vcomp adjEtaG adjGEps).symm)
     Zr Zr (Ro _ _ _) (Ze (Psi.map3_id adjEtaG).symm)
   have d:=(Psi.map3_vcomp b (a3 adjEtaG)).symm
   have e:adjVcomp2 (Zx .one .zero 1) adjEtaG=adjEtaG:=Q0 (by intro i;fin_cases i<;>rfl)
   have f:adjVcomp2 (adjVcomp2 adjEtaG adjGEps) adjEtaG=adjEtaG:=Q0 (by intro i;fin_cases i<;>rfl)
   have g:HEq (Psi.map3 (aV b (a3 adjEtaG))) (Psi.map3 (a3 adjEtaG)):=Sh Psi rfl rfl (Ze e) (Ze f) (T4 rfl rfl (Ze e) (Ze f) _ _);exact Zt c (Zt d (Zt g (Ze (Psi.map3_id adjEtaG))))
lemma ext_iff_hasGEpsCoretract {K:Z3}(H:Zi K)(F:ZA K):(∃ Psi:ZB K,Extends2Functor F Psi)↔HasGEpsCoretractAdjoint F:=by constructor;{exact TC H F};{intro hh;rcases UG H F hh with ⟨U⟩;let W:=UH H F U;exact ⟨T3 H F W,Sn H F W⟩}
lemma ext_of_mndExt {K:Z3}(H:Zi K)(F:ZA K)(hM:∃ PsiM:Zf mndLData K,Extends2Functor (comp2Functor F mndEmbed2) PsiM):∃ Psi:ZB K,Extends2Functor F Psi:=by
 rcases hM with ⟨⟨F2,m3,m3id,m3mc,m3vc,m3hc⟩,hEq⟩;dsimp only[Extends2Functor] at hEq;cases hEq;let PsiM:Zf mndLData K:=⟨comp2Functor F mndEmbed2,m3,m3id,m3mc,m3vc,m3hc⟩
 let a:mndLData.Hom3 (A:=pu) (B:=pu) (adjVcomp2 Q1 Qe) (Zx .zero .zero 2):=⟨fun arg => match arg with |⟨0,_⟩=>zl _|⟨1,_⟩=>zl _⟩
 have b:Nonempty (QN F):=by
  refine ⟨⟨PsiM.map3 a,?_,?_⟩⟩
  · have c:HEq (V3 (PsiM.map3 a) (I3 F Q1))
      (V3 (PsiM.map3 a) (PsiM.map3 (mndLData.id3 (A:=pu) (B:=pu) Q1))):=
     Qd rfl rfl rfl Zr Zr Zr Zr Zr (Ze (PsiM.map3_id Q1).symm)
    have d:=(PsiM.map3_vcomp a (mndLData.id3 Q1)).symm
    have e:adjVcomp2 (adjVcomp2 Q1 Qe) Q1=Q1:=Q0 (by intro i;fin_cases i<;>rfl)
    have f:adjVcomp2 (Zx .zero .zero 2) Q1=Q1:=Q0 (by intro i;fin_cases i<;>rfl)
    have g:HEq (PsiM.map3 (mndLData.vcomp3 a (mndLData.id3 Q1))) (PsiM.map3 (mndLData.id3 Q1)):=Sh PsiM rfl rfl (Ze e) (Ze f) (TR rfl rfl (Ze e) (Ze f) _ _);exact Zt c (Zt d (Zt g (Ze (PsiM.map3_id Q1))))
  · have c:HEq (V3 (I3 F Qe) (PsiM.map3 a))
      (V3 (PsiM.map3 (mndLData.id3 (A:=pu) (B:=pu) Qe)) (PsiM.map3 a)):=
     Qd rfl rfl rfl Zr Zr Zr Zr (Ze (PsiM.map3_id Qe).symm) Zr
    have d:=(PsiM.map3_vcomp (mndLData.id3 Qe) a).symm
    have e:adjVcomp2 Qe (adjVcomp2 Q1 Qe)=Qe:=Q0 (by intro i;fin_cases i<;>rfl)
    have f:adjVcomp2 Qe (Zx .zero .zero 2)=Qe:=Q0 (by intro i;fin_cases i<;>rfl)
    have g:HEq (PsiM.map3 (mndLData.vcomp3 (mndLData.id3 Qe) a)) (PsiM.map3 (mndLData.id3 Qe)):=Sh PsiM rfl rfl (Ze e) (Ze f) (TR rfl rfl (Ze e) (Ze f) _ _);exact Zt c (Zt d (Zt g (Ze (PsiM.map3_id Qe))))
 rcases b with ⟨W⟩;exact ⟨T3 H F W,Sn H F W⟩
lemma hasGEpsCoretract_of_comndExt {K:Z3} (H:Zi K) (a:Z2 mndLCoData adjLData) (b:a.mapObj=fun _=>.one) (c:HEq (@Strict2Functor.map1 _ _ a) (fun {_A _B:mndLCoData.Obj} (n:Nat)=>(n:adjLData.Hom1 .one .one))) (d:∀{m n:Nat} (α:mndLCoData.Hom2 (A:=pu) (B:=pu) m n),
   HEq (a.map2 α) (comndMap2 α)) (F:ZA K) (hC:∃ PsiC:Zf mndLCoData K,
      Extends2Functor (comp2Functor F a) PsiC) :
  HasGEpsCoretractAdjoint F:=by
 rcases a with ⟨cObj,c1,c1id,c1comp,c2,c2id,c2vc,c2hc⟩;dsimp only at b c d;cases b;cases Zq c;rcases hC with ⟨⟨F2,m3,m3id,m3mc,m3vc,m3hc⟩,hEq⟩;dsimp only[Extends2Functor] at hEq;cases hEq;let a':Z2 mndLCoData adjLData:=⟨fun _=>.one,fun n=>n,c1id,c1comp,c2,c2id,c2vc,c2hc⟩;let PsiC:Zf mndLCoData K:=⟨comp2Functor F a',m3,m3id,m3mc,m3vc,m3hc⟩
 let e:mndLCoData.Hom3 (A:=pu) (B:=pu) (mndLCoData.id2 (A:=pu) (B:=pu) (2:Nat)) (mndLCoData.vcomp2 (A:=pu) (B:=pu) Qe Q1):=⟨fun arg => match arg with |⟨0,_⟩=>zl _|⟨1,_⟩=>zl _⟩
 have j:∀{m n:Nat} (α:mndLCoData.Hom2 (A:=pu) (B:=pu) m n),
   PsiC.1.map2 α=p2 F (comndMap2 α):=by
  intro m n α;exact Zc (F.map2 (A:=.one) (B:=.one)) (Zq (d α))
 let k:Zh .one .one 2 2:=Zx .one .one 2;let l:Zh .one .one 2 2:=comndMap2 (mndLCoData.vcomp2 (A:=pu) (B:=pu) Qe Q1)
 have o:comndMap2 (mndLCoData.id2 (A:=pu) (B:=pu) (2:Nat))=k:=Q0 (by intro i;fin_cases i<;>rfl)
 have p:PsiC.1.map2 (mndLCoData.id2 (A:=pu) (B:=pu) (2:Nat))=p2 F k:=(j _).trans (Zc (p2 F) o);have q:PsiC.1.map2 (mndLCoData.vcomp2 (A:=pu) (B:=pu) Qe Q1)=p2 F l:=j _;let r:M3 F k l:=RY p q (PsiC.map3 e);have s:HEq r (PsiC.map3 e):=Ro _ _ _;let t:Zh .one .one 2 1:=comndMap2 (m:=2) (n:=1) Q1;let u:Zh .one .one 1 2:=comndMap2 (m:=1) (n:=2) Qe
 have v:HEq (V3 (I3 F t) r) (I3 F t):=by
  have w:HEq (V3 (I3 F t) r) (V3 (PsiC.map3 (mndLCoData.id3 (A:=pu) (B:=pu) (f:=(2:Nat)) (g:=(1:Nat)) Q1)) (PsiC.map3 e)):=Qd rfl rfl rfl (Ze (j Q1).symm) (Ze (j Q1).symm) (Ze p.symm) (Ze q.symm) (Zt (QB rfl rfl (Ze (j Q1).symm)) (Ze (PsiC.map3_id (f:=(2:Nat)) (g:=(1:Nat)) Q1).symm))
    s
  have y:HEq (V3 (PsiC.map3 (mndLCoData.id3 (A:=pu) (B:=pu) (f:=(2:Nat)) (g:=(1:Nat)) Q1)) (PsiC.map3 e)) (PsiC.map3 (mndLCoData.vcomp3 (mndLCoData.id3 (A:=pu) (B:=pu) (f:=(2:Nat)) (g:=(1:Nat)) Q1) e)):=(PsiC.map3_vcomp (mndLCoData.id3 (A:=pu) (B:=pu) (f:=(2:Nat)) (g:=(1:Nat)) Q1) e).symm
  have z:mndLCoData.vcomp2 (A:=pu) (B:=pu) (f:=(2:Nat)) (g:=(2:Nat)) (h:=(1:Nat)) Q1 (mndLCoData.id2 (A:=pu) (B:=pu) (2:Nat))=Q1:=Q0 (by intro i;fin_cases i<;>rfl)
  have D:mndLCoData.vcomp2 (A:=pu) (B:=pu) (f:=(2:Nat)) (g:=(2:Nat)) (h:=(1:Nat)) Q1 (mndLCoData.vcomp2 Qe Q1)=Q1:=Q0 (by intro i;fin_cases i<;>rfl)
  have E:HEq (PsiC.map3 (mndLCoData.vcomp3 (mndLCoData.id3 (A:=pu) (B:=pu) (f:=(2:Nat)) (g:=(1:Nat)) Q1) e)) (PsiC.map3 (mndLCoData.id3 (A:=pu) (B:=pu) (f:=(2:Nat)) (g:=(1:Nat)) Q1)):=Sh PsiC rfl rfl (Ze z) (Ze D) (TB rfl rfl (Ze z) (Ze D) _ _);have G:HEq (PsiC.map3 (mndLCoData.id3 (A:=pu) (B:=pu) (f:=(2:Nat)) (g:=(1:Nat)) Q1)) (I3 F t):=Zt (Ze (PsiC.map3_id (f:=(2:Nat)) (g:=(1:Nat)) Q1)) (QB rfl rfl (Ze (j Q1)));exact Zt w (Zt y (Zt E G))
 have I:HEq (V3 r (I3 F u)) (I3 F u):=by
  have w:HEq (V3 r (I3 F u)) (V3 (PsiC.map3 e) (PsiC.map3 (mndLCoData.id3 (A:=pu) (B:=pu) (f:=(1:Nat)) (g:=(2:Nat)) Qe))):=Qd rfl rfl rfl (Ze p.symm) (Ze q.symm) (Ze (j Qe).symm) (Ze (j Qe).symm)
    s (Zt (QB rfl rfl (Ze (j Qe).symm)) (Ze (PsiC.map3_id (f:=(1:Nat)) (g:=(2:Nat)) Qe).symm))
  have y:HEq (V3 (PsiC.map3 e) (PsiC.map3 (mndLCoData.id3 (A:=pu) (B:=pu) (f:=(1:Nat)) (g:=(2:Nat)) Qe))) (PsiC.map3 (mndLCoData.vcomp3 e (mndLCoData.id3 (A:=pu) (B:=pu) (f:=(1:Nat)) (g:=(2:Nat)) Qe))):=(PsiC.map3_vcomp e (mndLCoData.id3 (A:=pu) (B:=pu) (f:=(1:Nat)) (g:=(2:Nat)) Qe)).symm
  have z:mndLCoData.vcomp2 (A:=pu) (B:=pu) (f:=(1:Nat)) (g:=(2:Nat)) (h:=(2:Nat)) (mndLCoData.id2 (A:=pu) (B:=pu) (2:Nat)) Qe=Qe:=Q0 (by intro i;fin_cases i<;>rfl)
  have D:mndLCoData.vcomp2 (A:=pu) (B:=pu) (f:=(1:Nat)) (g:=(2:Nat)) (h:=(2:Nat)) (mndLCoData.vcomp2 Qe Q1) Qe=Qe:=Q0 (by intro i;fin_cases i<;>rfl)
  have E:HEq (PsiC.map3 (mndLCoData.vcomp3 e (mndLCoData.id3 (A:=pu) (B:=pu) (f:=(1:Nat)) (g:=(2:Nat)) Qe))) (PsiC.map3 (mndLCoData.id3 (A:=pu) (B:=pu) (f:=(1:Nat)) (g:=(2:Nat)) Qe)):=Sh PsiC rfl rfl (Ze z) (Ze D) (TB rfl rfl (Ze z) (Ze D) _ _);have G:HEq (PsiC.map3 (mndLCoData.id3 (A:=pu) (B:=pu) (f:=(1:Nat)) (g:=(2:Nat)) Qe)) (I3 F u):=Zt (Ze (PsiC.map3_id (f:=(1:Nat)) (g:=(2:Nat)) Qe)) (QB rfl rfl (Ze (j Qe)));exact Zt w (Zt y (Zt E G))
 let J:Zh .one .zero 0 0:=Zx .one .zero 0;let L:Zh .one .zero 2 1:=adjHcomp2 J (comndMap2 (m:=2) (n:=1) Q2);let M:Zh .one .zero 1 2:=adjHcomp2 adjEta (Zx .one .zero 1);let N:M3 F (adjHcomp2 J k) (adjHcomp2 J l):=Q9 F (I3 F J) r
 have O:adjVcomp2 L (adjVcomp2 (adjHcomp2 J k) M)=Zx .one .zero 1:=Q0 (by intro i;fin_cases i<;>rfl)
 have P:adjVcomp2 L (adjVcomp2 (adjHcomp2 J l) M)=adjVcomp2 adjEtaG adjGEps:=Q0 (by intro i;fin_cases i<;>rfl)
 let R:=V3 (I3 F L) (V3 N (I3 F M));have S:K.vcomp2 (p2 F L) (K.vcomp2 (p2 F (adjHcomp2 J k)) (p2 F M))=K.id2 (F.map1 (adjLData.comp1 (adjLData.comp1 adjG adjF) adjG)):=(Zc (K.vcomp2 (p2 F L)) (ZF F (adjHcomp2 J k) M).symm).trans ((ZF F L (adjVcomp2 (adjHcomp2 J k) M)).symm.trans ((Zc (p2 F) O).trans (F.map2_id (A:=.one) (B:=.zero) (1:Nat))));have T:=(Zc (K.vcomp2 (p2 F L)) (ZF F (adjHcomp2 J l) M).symm).trans ((ZF F L (adjVcomp2 (adjHcomp2 J l) M)).symm.trans ((Zc (p2 F) P).trans (ZF F adjEtaG adjGEps)));let h:K.Hom3 (K.id2 (F.map1 (adjLData.comp1 (adjLData.comp1 adjG adjF) adjG))) (K.vcomp2 (F.map2 adjEtaG) (F.map2 adjGEps)):=RY S T R
 have U:HEq (V3 (I3 F (adjHcomp2 J t)) N)
   (I3 F (adjHcomp2 J t)):=by
  have V:HEq (V3 (I3 F (adjHcomp2 J t)) N) (V3 (H3 (I3 F J) (I3 F t)) (H3 (I3 F J) r)):=Qd (ZS F (A:=.one) (B:=.one) (C':=.zero) (0:Nat) (2:Nat)) (ZS F (A:=.one) (B:=.one) (C':=.zero) (0:Nat) (2:Nat)) (ZS F (A:=.one) (B:=.one) (C':=.zero) (0:Nat) (1:Nat)) (ZE F J t) (ZE F J t) (ZE F J k) (ZE F J l) (QH H F J t) (R6 F (I3 F J) r);have W:=(ZX H (I3 F J) (I3 F J) (I3 F t) r).symm
  have X:HEq (V3 (I3 F J) (I3 F J)) (I3 F J):=
   Zt (Ze (ZW H _ _)) (QB rfl rfl (Ze (Q6 F J J (Q0 (by intro|⟨0,_⟩=>rfl)))))
  have Y:HEq (H3 (V3 (I3 F J) (I3 F J)) (V3 (I3 F t) r)) (H3 (I3 F J) (I3 F t)):=
   Qw rfl rfl rfl rfl (Ze (Q6 F J J (Q0 (by intro|⟨0,_⟩=>rfl))))
    (Ze (Q6 F J J (Q0 (by intro|⟨0,_⟩=>rfl))))
    (Ze (Q6 F t k (Q0 (by intro|⟨0,_⟩=>rfl|⟨1,_⟩=>rfl|⟨2,_⟩=>rfl))))
    (Ze (Q6 F t l (Q0 (by intro|⟨0,_⟩=>rfl|⟨1,_⟩=>rfl|⟨2,_⟩=>rfl))))
    X v
  exact Zt V (Zt W (Zt Y (QH H F J t).symm))
 have v0:HEq (V3 N (I3 F (adjHcomp2 J u)))
   (I3 F (adjHcomp2 J u)):=by
  have V:HEq (V3 N (I3 F (adjHcomp2 J u))) (V3 (H3 (I3 F J) r) (H3 (I3 F J) (I3 F u))):=Qd (ZS F (A:=.one) (B:=.one) (C':=.zero) (0:Nat) (1:Nat)) (ZS F (A:=.one) (B:=.one) (C':=.zero) (0:Nat) (2:Nat)) (ZS F (A:=.one) (B:=.one) (C':=.zero) (0:Nat) (2:Nat)) (ZE F J k) (ZE F J l) (ZE F J u) (ZE F J u) (R6 F (I3 F J) r) (QH H F J u);have W:=(ZX H (I3 F J) (I3 F J) r (I3 F u)).symm
  have X:HEq (V3 (I3 F J) (I3 F J)) (I3 F J):=
   Zt (Ze (ZW H _ _)) (QB rfl rfl (Ze (Q6 F J J (Q0 (by intro|⟨0,_⟩=>rfl)))))
  have Y:HEq (H3 (V3 (I3 F J) (I3 F J)) (V3 r (I3 F u))) (H3 (I3 F J) (I3 F u)):=
   Qw rfl rfl rfl rfl (Ze (Q6 F J J (Q0 (by intro|⟨0,_⟩=>rfl))))
    (Ze (Q6 F J J (Q0 (by intro|⟨0,_⟩=>rfl))))
    (Ze (Q6 F k u (Q0 (by intro|⟨0,_⟩=>rfl|⟨1,_⟩=>rfl))))
    (Ze (Q6 F l u (Q0 (by intro|⟨0,_⟩=>rfl|⟨1,_⟩=>rfl))))
    X I
  exact Zt V (Zt W (Zt Y (QH H F J u).symm))
 refine ⟨h,?_,?_⟩
 ·
   have w:HEq (V3 (I3 F adjGEps) h) (V3 (I3 F adjGEps) R):=Qd rfl rfl rfl Zr Zr (Ze S.symm) (Ze T.symm)
     Zr (Ro _ _ _)
   have y:=(ZU H (I3 F adjGEps) (I3 F L) (V3 N (I3 F M))).symm
   have v1:adjVcomp2 adjGEps L=adjVcomp2 adjGEps (adjHcomp2 J t):=Q0 (by intro i;fin_cases i<;>rfl)
   have v2:HEq (V3 (I3 F adjGEps) (I3 F L)) (V3 (I3 F adjGEps) (I3 F (adjHcomp2 J t))):=Zt (Ze (ZW H _ _)) (Zt (QB rfl rfl (Ze ((ZF F adjGEps L).symm.trans ((Zc (p2 F) v1).trans (ZF F adjGEps (adjHcomp2 J t)))))) (Ze (ZW H _ _).symm))
   have E:HEq (V3 (V3 (I3 F adjGEps) (I3 F L)) (V3 N (I3 F M))) (V3 (V3 (I3 F adjGEps) (I3 F (adjHcomp2 J t))) (V3 N (I3 F M))):=Qd rfl rfl rfl (Ze ((ZF F adjGEps L).symm.trans ((Zc (p2 F) v1).trans (ZF F adjGEps (adjHcomp2 J t))))) (Ze ((ZF F adjGEps L).symm.trans ((Zc (p2 F) v1).trans (ZF F adjGEps (adjHcomp2 J t)))))
     Zr Zr v2 Zr
   have G:HEq (V3 (V3 (I3 F adjGEps) (I3 F (adjHcomp2 J t))) (V3 N (I3 F M))) (V3 (I3 F adjGEps) (V3 (I3 F (adjHcomp2 J t)) (V3 N (I3 F M)))):=ZU H _ _ _;have h5:HEq (V3 (I3 F (adjHcomp2 J t)) (V3 N (I3 F M))) (V3 (V3 (I3 F (adjHcomp2 J t)) N) (I3 F M)):=(ZU H _ _ _).symm
   have h6:HEq (V3 (V3 (I3 F (adjHcomp2 J t)) N) (I3 F M)) (V3 (I3 F (adjHcomp2 J t)) (I3 F M)):=
    Qd rfl rfl rfl (Ze (Q6 F (adjHcomp2 J t) (adjHcomp2 J k) (Q0 (by intro|⟨0,_⟩=>rfl|⟨1,_⟩=>rfl|⟨2,_⟩=>rfl))))
     (Ze (Q6 F (adjHcomp2 J t) (adjHcomp2 J l) (Q0 (by intro|⟨0,_⟩=>rfl|⟨1,_⟩=>rfl|⟨2,_⟩=>rfl))))
     Zr Zr U Zr
   have v5:HEq (V3 (I3 F adjGEps) (V3 (I3 F (adjHcomp2 J t)) (V3 N (I3 F M)))) (V3 (I3 F adjGEps) (V3 (I3 F (adjHcomp2 J t)) (I3 F M))):=
    Qd rfl rfl rfl Zr Zr (Ze ((Zc (K.vcomp2 (p2 F (adjHcomp2 J t))) (ZF F (adjHcomp2 J k) M).symm).trans ((ZF F (adjHcomp2 J t) (adjVcomp2 (adjHcomp2 J k) M)).symm.trans ((Zc (p2 F) (Q0 (by intro|⟨0,_⟩=>rfl|⟨1,_⟩=>rfl))).trans
        (ZF F (adjHcomp2 J t) M))))) (Ze ((Zc (K.vcomp2 (p2 F (adjHcomp2 J t))) (ZF F (adjHcomp2 J l) M).symm).trans ((ZF F (adjHcomp2 J t) (adjVcomp2 (adjHcomp2 J l) M)).symm.trans ((Zc (p2 F) (Q0 (by intro|⟨0,_⟩=>rfl|⟨1,_⟩=>rfl))).trans
        (ZF F (adjHcomp2 J t) M)))))
     Zr (Zt h5 h6)
   have v6:=ZW H (p2 F (adjHcomp2 J t)) (p2 F M);have v7:=ZW H (p2 F adjGEps) (K.vcomp2 (p2 F (adjHcomp2 J t)) (p2 F M))
   have h7:HEq (V3 (I3 F adjGEps) (V3 (I3 F (adjHcomp2 J t)) (I3 F M))) (I3 F adjGEps):=
    Zt (Ze ((Zc (V3 (I3 F adjGEps)) v6).trans v7)) (QB rfl rfl (Ze ( (Zc (K.vcomp2 (p2 F adjGEps)) (ZF F (adjHcomp2 J t) M).symm).trans ((ZF F adjGEps (adjVcomp2 (adjHcomp2 J t) M)).symm.trans (Zc (p2 F) (Q0 (by intro|⟨0,_⟩=>rfl|⟨1,_⟩=>rfl)))))))
   exact Zt w (Zt y (Zt E (Zt G (Zt v5 h7))))
 ·
   have w:HEq (V3 h (I3 F adjEtaG)) (V3 R (I3 F adjEtaG)):=Qd rfl rfl rfl (Ze S.symm) (Ze T.symm)
     Zr Zr (Ro _ _ _) Zr
   have y:HEq (V3 R (I3 F adjEtaG)) (V3 (I3 F L) (V3 (V3 N (I3 F M)) (I3 F adjEtaG))):=ZU H _ _ _;have E:HEq (V3 (V3 N (I3 F M)) (I3 F adjEtaG)) (V3 N (V3 (I3 F M) (I3 F adjEtaG))):=ZU H _ _ _
   have v9:adjVcomp2 M adjEtaG=adjVcomp2 (adjHcomp2 J u) adjEtaG:=Q0 (by intro i;fin_cases i<;>rfl)
   have va:HEq (V3 (I3 F M) (I3 F adjEtaG)) (V3 (I3 F (adjHcomp2 J u)) (I3 F adjEtaG)):=Zt (Ze (ZW H _ _)) (Zt (QB rfl rfl (Ze ((ZF F M adjEtaG).symm.trans ((Zc (p2 F) v9).trans (ZF F (adjHcomp2 J u) adjEtaG))))) (Ze (ZW H _ _).symm))
   have G:HEq (V3 N (V3 (I3 F M) (I3 F adjEtaG))) (V3 N (V3 (I3 F (adjHcomp2 J u)) (I3 F adjEtaG))):=Qd rfl rfl rfl Zr Zr (Ze ((ZF F M adjEtaG).symm.trans ((Zc (p2 F) v9).trans (ZF F (adjHcomp2 J u) adjEtaG)))) (Ze ((ZF F M adjEtaG).symm.trans ((Zc (p2 F) v9).trans (ZF F (adjHcomp2 J u) adjEtaG))))
     Zr va
   have h5:HEq (V3 N (V3 (I3 F (adjHcomp2 J u)) (I3 F adjEtaG))) (V3 (V3 N (I3 F (adjHcomp2 J u))) (I3 F adjEtaG)):=(ZU H _ _ _).symm
   have h6:HEq (V3 (V3 N (I3 F (adjHcomp2 J u))) (I3 F adjEtaG)) (V3 (I3 F (adjHcomp2 J u)) (I3 F adjEtaG)):=
    Qd rfl rfl rfl (Ze (Q6 F (adjHcomp2 J k) (adjHcomp2 J u) (Q0 (by intro|⟨0,_⟩=>rfl|⟨1,_⟩=>rfl))))
     (Ze (Q6 F (adjHcomp2 J l) (adjHcomp2 J u) (Q0 (by intro|⟨0,_⟩=>rfl|⟨1,_⟩=>rfl))))
     Zr Zr v0 Zr
   have vb:HEq (V3 (I3 F L) (V3 (V3 N (I3 F M)) (I3 F adjEtaG))) (V3 (I3 F L) (V3 (I3 F (adjHcomp2 J u)) (I3 F adjEtaG))):=
    Qd rfl rfl rfl Zr Zr (Ze ((Zc (fun x=>K.vcomp2 x (p2 F adjEtaG)) (ZF F (adjHcomp2 J k) M).symm).trans ((ZF F (adjVcomp2 (adjHcomp2 J k) M) adjEtaG).symm.trans ((Zc (p2 F) (Q0 (by intro|⟨0,_⟩=>rfl))).trans
        (ZF F (adjHcomp2 J u) adjEtaG))))) (Ze ((Zc (fun x=>K.vcomp2 x (p2 F adjEtaG)) (ZF F (adjHcomp2 J l) M).symm).trans ((ZF F (adjVcomp2 (adjHcomp2 J l) M) adjEtaG).symm.trans ((Zc (p2 F) (Q0 (by intro|⟨0,_⟩=>rfl))).trans
        (ZF F (adjHcomp2 J u) adjEtaG)))))
     Zr (Zt E (Zt G (Zt h5 h6)))
   have v6:=ZW H (p2 F (adjHcomp2 J u)) (p2 F adjEtaG);have v7:=ZW H (p2 F L) (K.vcomp2 (p2 F (adjHcomp2 J u)) (p2 F adjEtaG))
   have h7:HEq (V3 (I3 F L) (V3 (I3 F (adjHcomp2 J u)) (I3 F adjEtaG))) (I3 F adjEtaG):=
    Zt (Ze ((Zc (V3 (I3 F L)) v6).trans v7)) (QB rfl rfl (Ze ( (Zc (K.vcomp2 (p2 F L)) (ZF F (adjHcomp2 J u) adjEtaG).symm).trans ((ZF F L (adjVcomp2 (adjHcomp2 J u) adjEtaG)).symm.trans (Zc (p2 F) (Q0 (by intro|⟨0,_⟩=>rfl)))))))
   exact Zt w (Zt y (Zt vb h7))
end OMA.S5

-- The prescribed action on all three levels determines the embedding.
theorem OMA.solution : OMA.R_mo_425175_R1.H4 := by
  intro J hObj hMap hCell K H
  have canonical : J = OMA.P0.comndEmbed2 := by
    apply OMA.P0.TW
    · intro A
      cases A
      exact hObj
    · intro A B m
      cases A
      cases B
      exact heq_of_eq (hMap m)
    · intro A B m n u
      cases A
      cases B
      exact hCell u
  subst J
  intro F;refine ⟨OMA.S5.ext_iff_hasFEtaRetract H F,OMA.S5.ext_iff_hasGEpsCoretract H F,?_,?_⟩
  · constructor
    · rintro ⟨Psi,hEq⟩;dsimp only[Extends2Functor] at hEq;refine ⟨OMA.P0.comp3Functor Psi OMA.P0.mndEmbed3,?_⟩;dsimp only[Extends2Functor,OMA.P0.comp3Functor];rw[hEq];rfl
    · exact OMA.S5.ext_of_mndExt H F
  · constructor
    · rintro ⟨Psi,hEq⟩;dsimp only[Extends2Functor] at hEq;refine ⟨OMA.P0.comp3Functor Psi OMA.P0.comndEmbed3,?_⟩;dsimp only[Extends2Functor,OMA.P0.comp3Functor];rw[hEq];rfl
    · intro hC
      have b:=OMA.S5.hasGEpsCoretract_of_comndExt H
       OMA.P0.comndEmbed2 rfl Zr (fun _=>Zr) F hC
      exact(OMA.S5.ext_iff_hasGEpsCoretract H F).mpr b
