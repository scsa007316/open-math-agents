import OMAReductions.R_mo_417403_R1

namespace OMA.P_mo_417403

open OMA.S_mo_417403

-- ============================================================================
-- Basic Categorical Helpers for SSet
-- ============================================================================

private theorem sHom_ext {X Y : SSet} {f g : SSetHom X Y}
    (h : ∀ (n : Nat) (x : X.obj n), f.app n x = g.app n x) : f = g := by
  cases f; cases g
  congr
  funext n x
  exact h n x

private theorem sHom_app_eq {X Y : SSet} {f g : SSetHom X Y}
    (h : f = g) (n : Nat) (x : X.obj n) : f.app n x = g.app n x := by
  rw [h]

private theorem sComp_assoc {W X Y Z : SSet}
    (h : SSetHom Y Z) (g : SSetHom X Y) (f : SSetHom W X) :
    sComp h (sComp g f) = sComp (sComp h g) f := rfl

private theorem sComp_id {X Y : SSet} (f : SSetHom X Y) : sComp f (sId X) = f := rfl

-- ============================================================================
-- Part 1a: Pullback of a Cartesian Fibration is a Cartesian Fibration
-- ============================================================================

-- ============================================================================
-- Part 1b: Pullback Pasting Law
-- ============================================================================

-- ============================================================================
-- Part 1d: Concrete Levelwise Colimits & Universality of Colimits in SSet
-- ============================================================================

private inductive ColimRel {J : Type} (D : Diag J) (n : Nat) :
    (Σ j : J, (D.obj j).obj n) → (Σ j : J, (D.obj j).obj n) → Prop
  | step {j k : J} (u : D.Hom j k) (y : (D.obj j).obj n) :
      ColimRel D n ⟨j, y⟩ ⟨k, (D.map u).app n y⟩

private def sColimit {J : Type} (D : Diag J) : SSet where
  obj := fun n => Quot (ColimRel D n)
  map := fun {m n} φ =>
    Quot.lift (fun jy => Quot.mk (ColimRel D m) ⟨jy.1, (D.obj jy.1).map φ jy.2⟩) (by
      intro a b hab
      cases hab with
      | step u y =>
        dsimp only
        rw [← (D.map u).naturality φ y]
        exact Quot.sound (ColimRel.step u ((D.obj _).map φ y)))
  map_id := fun n q => by
    induction q using Quot.ind with
    | _ jy =>
      cases jy with
      | mk j y =>
        exact congrArg (fun z => Quot.mk (ColimRel D n) ⟨j, z⟩) ((D.obj j).map_id n y)
  map_comp := fun g f q => by
    induction q using Quot.ind with
    | _ jy =>
      cases jy with
      | mk j y =>
        exact congrArg (fun z => Quot.mk (ColimRel D _) ⟨j, z⟩) ((D.obj j).map_comp g f y)

private def sColimitCocone {J : Type} (D : Diag J) : Cocone D (sColimit D) where
  leg := fun j =>
    { app := fun n y => Quot.mk (ColimRel D n) ⟨j, y⟩
      naturality := fun _ _ => rfl }
  comm := fun u => by
    apply sHom_ext; intro n y
    exact (Quot.sound (ColimRel.step u y)).symm

private theorem sColimit_isColimit {J : Type} (D : Diag J) :
    IsColimit D (sColimitCocone D) := by
  intro Z d
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · exact
      { app := fun n =>
          Quot.lift (fun jy => (d.leg jy.1).app n jy.2) (by
            intro a b hab
            cases hab with
            | step u y => exact (sHom_app_eq (d.comm u) n y).symm)
        naturality := fun φ q => by
          induction q using Quot.ind with
          | _ jy => exact (d.leg jy.1).naturality φ jy.2 }
  · intro j; rfl
  · intro w₁ w₂ h₁ h₂
    apply sHom_ext; intro n q
    induction q using Quot.ind with
    | _ jy => exact (sHom_app_eq (h₁ jy.1) n jy.2).trans (sHom_app_eq (h₂ jy.1) n jy.2).symm

private noncomputable def isoOfIsColimit {J : Type} (D : Diag J) {S : SSet}
    (c : Cocone D S) (hc : IsColimit D c) : SSetIso (sColimit D) S :=
  let h1 := (sColimit_isColimit D S c).1
  let h2 := (hc (sColimit D) (sColimitCocone D)).1
  { toHom := Classical.choose h1
    invHom := Classical.choose h2
    left_inv :=
      (sColimit_isColimit D (sColimit D) (sColimitCocone D)).2
        (sComp (Classical.choose h2) (Classical.choose h1)) (sId (sColimit D))
        (fun j => by
          rw [← sComp_assoc, Classical.choose_spec h1 j, Classical.choose_spec h2 j])
        (fun _ => rfl)
    right_inv :=
      (hc S c).2
        (sComp (Classical.choose h1) (Classical.choose h2)) (sId S)
        (fun j => by
          rw [← sComp_assoc, Classical.choose_spec h2 j, Classical.choose_spec h1 j])
        (fun _ => rfl) }

private theorem isoOfIsColimit_leg {J : Type} (D : Diag J) {S : SSet}
    (c : Cocone D S) (hc : IsColimit D c) (j : J) :
    sComp (isoOfIsColimit D c hc).toHom ((sColimitCocone D).leg j) = c.leg j :=
  Classical.choose_spec (sColimit_isColimit D S c).1 j

private theorem isoOfIsColimit_inv_leg {J : Type} (D : Diag J) {S : SSet}
    (c : Cocone D S) (hc : IsColimit D c) (j : J) :
    sComp (isoOfIsColimit D c hc).invHom (c.leg j) = (sColimitCocone D).leg j :=
  Classical.choose_spec (hc (sColimit D) (sColimitCocone D)).1 j

private theorem ndrec_arrow {α : Type} {a b : α} (eq : a = b) (x : α) {β : Type}
    (f : x = a → β) (h : x = b) :
    (Eq.ndrec (motive := fun q => x = q → β) f eq) h = f (h.trans eq.symm) := by
  cases eq; rfl

private theorem isColimit_pullback {J : Type} (D : Diag J) {S X : SSet}
    (c : Cocone D S) (p : SSetHom X S) (hc : IsColimit D c) :
    IsColimit (pullbackDiag D c p) (pullbackCocone D c p) := by
  let e := isoOfIsColimit D c hc
  have he_leg : ∀ j, sComp e.toHom ((sColimitCocone D).leg j) = c.leg j :=
    isoOfIsColimit_leg D c hc
  have he_inv : ∀ j, sComp e.invHom (c.leg j) = (sColimitCocone D).leg j :=
    isoOfIsColimit_inv_leg D c hc
  intro Z d
  let qx : ∀ (n : Nat), X.obj n → Quot (ColimRel D n) := fun n x => e.invHom.app n (p.app n x)
  let appW : ∀ (n : Nat) (x : X.obj n) (q : Quot (ColimRel D n)),
      qx n x = q → Z.obj n := fun n x q =>
    Quot.rec (motive := fun q => qx n x = q → Z.obj n)
      (fun jy hq =>
        have hpx : p.app n x = (c.leg jy.1).app n jy.2 := by
          have h1 := congrArg (e.toHom.app n) hq
          have h2 := sHom_app_eq e.right_inv n (p.app n x)
          have h3 := sHom_app_eq (he_leg jy.1) n jy.2
          exact h2.symm.trans (h1.trans h3)
        (d.leg jy.1).app n ⟨⟨x, jy.2⟩, hpx⟩)
      (by
        intro a b hab
        cases hab with
        | step u y =>
          funext hq
          rw [ndrec_arrow (Quot.sound (ColimRel.step u y)) (qx n x)]
          exact (sHom_app_eq (d.comm u) n ⟨⟨x, y⟩, _⟩).symm)
      q
  have happW_eq : ∀ (n : Nat) (x : X.obj n) (q₁ q₂ : Quot (ColimRel D n))
      (h1 : qx n x = q₁) (h2 : qx n x = q₂),
      appW n x q₁ h1 = appW n x q₂ h2 := by
    intro n x q₁ q₂ h1 h2; subst h1; subst h2; rfl
  let w : SSetHom X Z :=
    { app := fun n x => appW n x (qx n x) rfl
      naturality := fun {m n} φ x => by
        obtain ⟨⟨j, y⟩, hqy⟩ := Quot.exists_rep (e.invHom.app n (p.app n x))
        have hqy' : e.invHom.app n (p.app n x) = Quot.mk (ColimRel D n) ⟨j, y⟩ := hqy.symm
        have hpx : p.app n x = (c.leg j).app n y := by
          have h1 := congrArg (e.toHom.app n) hqy'
          have h2 := sHom_app_eq e.right_inv n (p.app n x)
          have h3 := sHom_app_eq (he_leg j) n y
          exact h2.symm.trans (h1.trans h3)
        have hqm : e.invHom.app m (p.app m (X.map φ x)) =
            Quot.mk (ColimRel D m) ⟨j, (D.obj j).map φ y⟩ := by
          rw [p.naturality, e.invHom.naturality, hqy']
          rfl
        rw [happW_eq m (X.map φ x) _ _ rfl hqm, happW_eq n x _ _ rfl hqy']
        exact (d.leg j).naturality φ ⟨⟨x, y⟩, hpx⟩ }
  refine ⟨⟨w, ?_⟩, ?_⟩
  · intro j
    apply sHom_ext; intro n z
    have hq : e.invHom.app n (p.app n z.val.1) = Quot.mk (ColimRel D n) ⟨j, z.val.2⟩ := by
      rw [z.property]
      exact sHom_app_eq (he_inv j) n z.val.2
    change appW n z.val.1 (qx n z.val.1) rfl = (d.leg j).app n z
    rw [happW_eq n z.val.1 _ _ rfl hq]
    rfl
  · intro w₁ w₂ h₁ h₂
    apply sHom_ext; intro n x
    obtain ⟨⟨j, y⟩, hqy⟩ := Quot.exists_rep (e.invHom.app n (p.app n x))
    have hpx : p.app n x = (c.leg j).app n y := by
      have ha := congrArg (e.toHom.app n) hqy.symm
      have hb := sHom_app_eq e.right_inv n (p.app n x)
      have hc' := sHom_app_eq (he_leg j) n y
      exact hb.symm.trans (ha.trans hc')
    exact (sHom_app_eq (h₁ j) n ⟨⟨x, y⟩, hpx⟩).trans (sHom_app_eq (h₂ j) n ⟨⟨x, y⟩, hpx⟩).symm

-- ============================================================================
-- Part 1c: Universality of Pushouts in SSet (via Span Colimit)
-- ============================================================================

private inductive SpanObj : Type
  | tl | tr | bl

private inductive SpanHom : SpanObj → SpanObj → Type
  | id (x : SpanObj) : SpanHom x x
  | top : SpanHom SpanObj.tl SpanObj.tr
  | left : SpanHom SpanObj.tl SpanObj.bl

private def spanDiag {T S T' : SSet} (f : SSetHom T S) (g : SSetHom T T') : Diag SpanObj where
  Hom := SpanHom
  obj := fun
    | SpanObj.tl => T
    | SpanObj.tr => T'
    | SpanObj.bl => S
  map := fun
    | SpanHom.id SpanObj.tl => sId T
    | SpanHom.id SpanObj.tr => sId T'
    | SpanHom.id SpanObj.bl => sId S
    | SpanHom.top => g
    | SpanHom.left => f

private def spanCocone {T S T' S' : SSet}
    (f : SSetHom T S) (g : SSetHom T T') (h : SSetHom S S') (F : SSetHom T' S')
    (hcomm : sComp h f = sComp F g) : Cocone (spanDiag f g) S' where
  leg := fun
    | SpanObj.tl => sComp h f
    | SpanObj.tr => F
    | SpanObj.bl => h
  comm := fun
    | SpanHom.id SpanObj.tl => rfl
    | SpanHom.id SpanObj.tr => rfl
    | SpanHom.id SpanObj.bl => rfl
    | SpanHom.top => hcomm.symm
    | SpanHom.left => rfl

private theorem isColimit_of_isPushout {T S T' S' : SSet}
    {f : SSetHom T S} {g : SSetHom T T'} {h : SSetHom S S'} {F : SSetHom T' S'}
    (hpo : IsPushoutSquare f g h F) :
    IsColimit (spanDiag f g) (spanCocone f g h F hpo.1) := by
  intro Z d
  have hsq : sComp (d.leg SpanObj.bl) f = sComp (d.leg SpanObj.tr) g :=
    (d.comm SpanHom.left).trans (d.comm SpanHom.top).symm
  obtain ⟨⟨w, hwF, hwh⟩, huniq⟩ := hpo.2 Z (d.leg SpanObj.tr) (d.leg SpanObj.bl) hsq
  refine ⟨⟨w, fun j => ?_⟩, fun w₁ w₂ h₁ h₂ => ?_⟩
  · cases j with
    | tl =>
      change sComp w (sComp h f) = d.leg SpanObj.tl
      rw [sComp_assoc, hwh]
      exact d.comm SpanHom.left
    | tr => exact hwF
    | bl => exact hwh
  · exact huniq w₁ w₂ (h₁ SpanObj.tr) (h₁ SpanObj.bl) (h₂ SpanObj.tr) (h₂ SpanObj.bl)

private theorem isPushoutSquare_pullback {T S T' S' X : SSet}
    {f : SSetHom T S} {g : SSetHom T T'} {h : SSetHom S S'} {F : SSetHom T' S'}
    (p : SSetHom X S') (hpo : IsPushoutSquare f g h F) :
    ∃ gX : SSetHom (sPullback p (sComp h f)) (sPullback p F),
      IsPushoutSquare (sPullbackLift p h f) gX (sPullbackFst p h) (sPullbackFst p F) := by
  let D := spanDiag f g
  let c := spanCocone f g h F hpo.1
  have hcol : IsColimit (pullbackDiag D c p) (pullbackCocone D c p) :=
    isColimit_pullback D c p (isColimit_of_isPushout hpo)
  let gX : SSetHom (sPullback p (sComp h f)) (sPullback p F) :=
    (pullbackDiag D c p).map SpanHom.top
  refine ⟨gX, rfl, ?_⟩
  intro Z u v hsq
  let d : Cocone (pullbackDiag D c p) Z :=
    { leg := fun
        | SpanObj.tl => sComp v (sPullbackLift p h f)
        | SpanObj.tr => u
        | SpanObj.bl => v
      comm := fun
        | SpanHom.id SpanObj.tl => rfl
        | SpanHom.id SpanObj.tr => rfl
        | SpanHom.id SpanObj.bl => rfl
        | SpanHom.top => hsq.symm
        | SpanHom.left => rfl }
  obtain ⟨⟨w, hw⟩, huniq⟩ := hcol Z d
  refine ⟨⟨w, hw SpanObj.tr, hw SpanObj.bl⟩, ?_⟩
  intro w₁ w₂ h1F h1h h2F h2h
  apply huniq w₁ w₂
  · intro j; cases j with
    | tl =>
      change sComp w₁ (sPullbackFst p (sComp h f)) = sComp v (sPullbackLift p h f)
      have hl : sPullbackFst p (sComp h f) = sComp (sPullbackFst p h) (sPullbackLift p h f) := rfl
      rw [hl, sComp_assoc, h1h]
    | tr => exact h1F
    | bl => exact h1h
  · intro j; cases j with
    | tl =>
      change sComp w₂ (sPullbackFst p (sComp h f)) = sComp v (sPullbackLift p h f)
      have hl : sPullbackFst p (sComp h f) = sComp (sPullbackFst p h) (sPullbackLift p h f) := rfl
      rw [hl, sComp_assoc, h2h]
    | tr => exact h2F
    | bl => exact h2h

-- ============================================================================
-- Part 2: Weak Saturation of LLP Classes & Inner Anodyne Properties
-- ============================================================================

-- Characterize IsMono as an LLP class (against coskBool k → terminal) so it is weakly saturated!

-- ============================================================================
-- Part 3: Closure of CartBaseChange W under Transfinite Comp, Pushout, Retract
-- ============================================================================

-- ============================================================================
-- Part 4: Full Reduction from Inner Anodyne Morphisms to Inner Horn Inclusions
-- ============================================================================

-- ============================================================================
-- R1.H1 part C: base change of a colimit along d = h ∘ c (added for OMA R1.H1)
-- ============================================================================

private def bcCocone {J : Type} (D : Diag J) {A S X : SSet} (c : Cocone D A) (d : Cocone D S)
    (h : SSetHom A S) (p : SSetHom X S) (e : ∀ j, sComp h (c.leg j) = d.leg j) :
    Cocone (pullbackDiag D d p) (sPullback p h) :=
  { leg := fun j =>
      { app := fun n z => ⟨(z.val.1, (c.leg j).app n z.val.2), z.property.trans
          ((congrFun (congrArg (fun k => k.app n) (e j)) z.val.2).symm)⟩
        naturality := fun φ z => Subtype.ext (Prod.ext rfl ((c.leg j).naturality φ z.val.2)) }
    comm := fun {j k} u => by
      unfold sComp
      congr 1
      funext n z
      exact Subtype.ext (Prod.ext rfl (congrFun
        (congrArg (fun m => m.app n) (c.comm u)) z.val.2)) }

-- α_j : (x, a, t) ↦ (x, t), using p x = h a and a = c_j t
private def bcAlpha {J : Type} (D : Diag J) {A S X : SSet} (c : Cocone D A) (d : Cocone D S)
    (h : SSetHom A S) (p : SSetHom X S) (e : ∀ j, sComp h (c.leg j) = d.leg j) (j : J) :
    SSetHom ((pullbackDiag D c (sPullbackSnd p h)).obj j) ((pullbackDiag D d p).obj j) where
  app := fun n z => ⟨(z.val.1.val.1, z.val.2),
    (z.val.1.property.trans (congrArg (h.app n) z.property)).trans
      (congrFun (congrArg (fun k => k.app n) (e j)) z.val.2)⟩
  naturality := fun φ z => Subtype.ext (Prod.ext rfl rfl)

-- β_j : (x, t) ↦ ((x, c_j t), t), using p x = d_j t = h (c_j t)
private def bcBeta {J : Type} (D : Diag J) {A S X : SSet} (c : Cocone D A) (d : Cocone D S)
    (h : SSetHom A S) (p : SSetHom X S) (e : ∀ j, sComp h (c.leg j) = d.leg j) (j : J) :
    SSetHom ((pullbackDiag D d p).obj j) ((pullbackDiag D c (sPullbackSnd p h)).obj j) where
  app := fun n z =>
    ⟨(⟨(z.val.1, (c.leg j).app n z.val.2),
        z.property.trans ((congrFun (congrArg (fun k => k.app n) (e j)) z.val.2).symm)⟩,
      z.val.2),
    rfl⟩
  naturality := fun φ z => Subtype.ext (Prod.ext
    (Subtype.ext (Prod.ext rfl ((c.leg j).naturality φ z.val.2))) rfl)

private theorem bcAlpha_nat {J : Type} (D : Diag J) {A S X : SSet} (c : Cocone D A)
    (d : Cocone D S) (h : SSetHom A S) (p : SSetHom X S)
    (e : ∀ j, sComp h (c.leg j) = d.leg j) {j k : J} (u : D.Hom j k) :
    sComp (bcAlpha D c d h p e k) ((pullbackDiag D c (sPullbackSnd p h)).map u) =
      sComp ((pullbackDiag D d p).map u) (bcAlpha D c d h p e j) := by
  apply sHom_ext
  intro n z
  rfl

private theorem bcAlpha_beta {J : Type} (D : Diag J) {A S X : SSet} (c : Cocone D A)
    (d : Cocone D S) (h : SSetHom A S) (p : SSetHom X S)
    (e : ∀ j, sComp h (c.leg j) = d.leg j) (j : J) :
    sComp (bcAlpha D c d h p e j) (bcBeta D c d h p e j) = sId ((pullbackDiag D d p).obj j) := by
  apply sHom_ext
  intro n z
  apply Subtype.ext
  rfl

private theorem bc_leg_alpha {J : Type} (D : Diag J) {A S X : SSet} (c : Cocone D A)
    (d : Cocone D S) (h : SSetHom A S) (p : SSetHom X S)
    (e : ∀ j, sComp h (c.leg j) = d.leg j) (j : J) :
    sComp ((bcCocone D c d h p e).leg j) (bcAlpha D c d h p e j) =
      (pullbackCocone D c (sPullbackSnd p h)).leg j := by
  apply sHom_ext
  intro n z
  apply Subtype.ext
  exact Prod.ext rfl z.property.symm

private theorem bc_leg_beta {J : Type} (D : Diag J) {A S X : SSet} (c : Cocone D A)
    (d : Cocone D S) (h : SSetHom A S) (p : SSetHom X S)
    (e : ∀ j, sComp h (c.leg j) = d.leg j) (j : J) :
    sComp ((pullbackCocone D c (sPullbackSnd p h)).leg j) (bcBeta D c d h p e j) =
      (bcCocone D c d h p e).leg j := by
  apply sHom_ext
  intro n z
  rfl

private theorem isColimit_base_change {J : Type} (D : Diag J) {A S X : SSet}
    (c : Cocone D A) (d : Cocone D S) (h : SSetHom A S) (p : SSetHom X S)
    (e : ∀ j, sComp h (c.leg j) = d.leg j) (hc : IsColimit D c) :
    IsColimit (pullbackDiag D d p) (bcCocone D c d h p e) := by
  have hc1 := isColimit_pullback D c (sPullbackSnd p h) hc
  intro Y dd
  let ee : Cocone (pullbackDiag D c (sPullbackSnd p h)) Y :=
    { leg := fun j => sComp (dd.leg j) (bcAlpha D c d h p e j)
      comm := fun {j k} u => by
        show sComp (sComp (dd.leg k) (bcAlpha D c d h p e k))
            ((pullbackDiag D c (sPullbackSnd p h)).map u) =
          sComp (dd.leg j) (bcAlpha D c d h p e j)
        have hA : sComp (dd.leg k) (sComp (bcAlpha D c d h p e k)
              ((pullbackDiag D c (sPullbackSnd p h)).map u)) =
            sComp (sComp (dd.leg k) (bcAlpha D c d h p e k))
              ((pullbackDiag D c (sPullbackSnd p h)).map u) :=
          sComp_assoc _ _ _
        have hB : sComp (dd.leg k) (sComp (bcAlpha D c d h p e k)
              ((pullbackDiag D c (sPullbackSnd p h)).map u)) =
            sComp (dd.leg k) (sComp ((pullbackDiag D d p).map u)
              (bcAlpha D c d h p e j)) :=
          congrArg (sComp (dd.leg k)) (bcAlpha_nat D c d h p e u)
        have hC : sComp (dd.leg k) (sComp ((pullbackDiag D d p).map u)
              (bcAlpha D c d h p e j)) =
            sComp (sComp (dd.leg k) ((pullbackDiag D d p).map u))
              (bcAlpha D c d h p e j) :=
          sComp_assoc _ _ _
        have hD : sComp (sComp (dd.leg k) ((pullbackDiag D d p).map u))
              (bcAlpha D c d h p e j) =
            sComp (dd.leg j) (bcAlpha D c d h p e j) :=
          congrArg (fun q : SSetHom ((pullbackDiag D d p).obj j) Y =>
            sComp q (bcAlpha D c d h p e j)) (dd.comm u)
        exact hA.symm.trans (hB.trans (hC.trans hD)) }
  obtain ⟨⟨w, hw⟩, huniq⟩ := hc1 Y ee
  refine ⟨⟨w, ?_⟩, ?_⟩
  · intro j
    calc sComp w ((bcCocone D c d h p e).leg j)
        = sComp w (sComp ((pullbackCocone D c (sPullbackSnd p h)).leg j)
            (bcBeta D c d h p e j)) := by
          rw [bc_leg_beta]
      _ = sComp (sComp w ((pullbackCocone D c (sPullbackSnd p h)).leg j))
            (bcBeta D c d h p e j) := rfl
      _ = sComp (ee.leg j) (bcBeta D c d h p e j) := by
          rw [hw j]
      _ = sComp (sComp (dd.leg j) (bcAlpha D c d h p e j)) (bcBeta D c d h p e j) := rfl
      _ = sComp (dd.leg j) (sComp (bcAlpha D c d h p e j) (bcBeta D c d h p e j)) := rfl
      _ = dd.leg j :=
          (congrArg (sComp (dd.leg j)) (bcAlpha_beta D c d h p e j)).trans (sComp_id _)
  · intro w₁ w₂ h₁ h₂
    apply huniq w₁ w₂
    · intro j
      calc sComp w₁ ((pullbackCocone D c (sPullbackSnd p h)).leg j)
          = sComp w₁ (sComp ((bcCocone D c d h p e).leg j) (bcAlpha D c d h p e j)) := by
            rw [bc_leg_alpha]
        _ = sComp (sComp w₁ ((bcCocone D c d h p e).leg j)) (bcAlpha D c d h p e j) := rfl
        _ = sComp (dd.leg j) (bcAlpha D c d h p e j) := by
            rw [h₁ j]
        _ = ee.leg j := rfl
    · intro j
      calc sComp w₂ ((pullbackCocone D c (sPullbackSnd p h)).leg j)
          = sComp w₂ (sComp ((bcCocone D c d h p e).leg j) (bcAlpha D c d h p e j)) := by
            rw [bc_leg_alpha]
        _ = sComp (sComp w₂ ((bcCocone D c d h p e).leg j)) (bcAlpha D c d h p e j) := rfl
        _ = sComp (dd.leg j) (bcAlpha D c d h p e j) := by
            rw [h₂ j]
        _ = ee.leg j := rfl

end OMA.P_mo_417403

theorem OMA.solution : OMA.R_mo_417403_R1.H1 := by
  unfold OMA.R_mo_417403_R1.H1
  exact ⟨fun p hpo => OMA.P_mo_417403.isPushoutSquare_pullback p hpo,
    fun {_} D {_ _} c p hc => OMA.P_mo_417403.isColimit_pullback D c p hc,
    fun {_} D {_ _ _} c d h p e hc => OMA.P_mo_417403.isColimit_base_change D c d h p e hc⟩
