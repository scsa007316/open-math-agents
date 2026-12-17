import OMAStatements.S_mo_299064
open Finset

open Pointwise
open OMA.S_mo_299064

namespace Dot299064

def cand (T : Finset ℤ) (i j : ℤ) : Finset (Finset ℤ) :=
  ((T.filter fun x => 0 ≤ x ∧ x ≤ i ∧ x + j ∈ T).powerset).filter
    fun A => 2 ≤ A.card ∧ 0 ∈ A ∧ i ∈ A

def HasSplit (T : Finset ℤ) (d : ℤ) : Prop :=
  ∃ i ∈ T, ∃ j ∈ T, i ≤ j ∧ i+j=d ∧
    ∃ A ∈ cand T i j, ∃ B ∈ cand T j i, A+B=T

instance (T : Finset ℤ) (d : ℤ) : Decidable (HasSplit T d) :=
  inferInstanceAs (Decidable (∃ i ∈ T, ∃ j ∈ T, i ≤ j ∧ i+j=d ∧
    ∃ A ∈ cand T i j, ∃ B ∈ cand T j i, A+B=T))

private theorem normalized {A B T : Finset ℤ} (ha : 2 ≤ A.card) (hb : 2 ≤ B.card)
    (h : A+B=T) (ht : ∀ x ∈ T, 0 ≤ x) (h0 : 0 ∈ T) :
    ∃ A' B' : Finset ℤ, A'.card=A.card ∧ B'.card=B.card ∧
      (0 : ℤ) ∈ A' ∧ (0 : ℤ) ∈ B' ∧ A'+B'=T ∧
      (∀ x ∈ A', 0 ≤ x) ∧ (∀ x ∈ B', 0 ≤ x) ∧
      (Irred A → Irred A') ∧ (Irred B → Irred B') := by
  have hA := card_pos.mp (by omega : 0 < A.card)
  have hB := card_pos.mp (by omega : 0 < B.card)
  let a := A.min' hA
  let b := B.min' hB
  have ma : a ∈ A := min'_mem _ _
  have mb : b ∈ B := min'_mem _ _
  have hab : a+b=0 := by
    have hlo : 0 ≤ a+b := ht _ (h ▸ mem_add.mpr ⟨a,ma,b,mb,rfl⟩)
    rw [← h, mem_add] at h0
    obtain ⟨x,hx,y,hy,hxy⟩ := h0
    have hax := min'_le A x hx
    have hby := min'_le B y hy
    dsimp [a,b] at hlo ⊢
    omega
  let sh (c : ℤ) (S : Finset ℤ) := S.image fun x => x-c
  have ci (c : ℤ) (S : Finset ℤ) : (sh c S).card = S.card := by
    exact card_image_of_injective _ (fun x y he => by omega)
  have ir (c : ℤ) (S : Finset ℤ) (hi : Irred S) : Irred (sh c S) := by
    refine ⟨by rw [ci]; exact hi.1, ?_⟩
    rintro ⟨C,D,hC,hD,he⟩
    apply hi.2
    refine ⟨sh (-c) C, D, by rwa [ci], hD, ?_⟩
    ext s
    rw [mem_add]
    constructor
    · intro hs
      have hs' : s-c ∈ sh c S := mem_image.mpr ⟨s,hs,rfl⟩
      rw [he, mem_add] at hs'
      obtain ⟨x,hx,y,hy,hxy⟩ := hs'
      exact ⟨x-(-c), mem_image.mpr ⟨x,hx,rfl⟩, y, hy, by omega⟩
    · rintro ⟨x,hx,y,hy,hxy⟩
      obtain ⟨z,hz,hzx⟩ := mem_image.mp hx
      have hs' : s-c ∈ sh c S := by
        rw [he, mem_add]
        exact ⟨z,hz,y,hy,by omega⟩
      obtain ⟨t,ht,hte⟩ := mem_image.mp hs'
      have : t=s := by omega
      rwa [← this]
  refine ⟨sh a A, sh b B, ci .., ci .., mem_image.mpr ⟨a,ma,by omega⟩,
    mem_image.mpr ⟨b,mb,by omega⟩, ?_, ?_, ?_, ir a A, ir b B⟩
  · rw [← h]
    ext s
    simp only [mem_add]
    constructor
    · rintro ⟨x,hx,y,hy,he⟩
      obtain ⟨u,hu,rfl⟩ := mem_image.mp hx
      obtain ⟨v,hv,rfl⟩ := mem_image.mp hy
      exact ⟨u,hu,v,hv,by omega⟩
    · rintro ⟨x,hx,y,hy,he⟩
      exact ⟨x-a,mem_image.mpr ⟨x,hx,rfl⟩, y-b,
        mem_image.mpr ⟨y,hy,rfl⟩,by omega⟩
  · rintro s hs
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hs
    exact Int.sub_nonneg.mpr (min'_le A x hx)
  · rintro s hs
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hs
    exact Int.sub_nonneg.mpr (min'_le B x hx)

private theorem candidates {A B T : Finset ℤ} {d : ℤ}
    (ha : 2 ≤ A.card) (hb : 2 ≤ B.card) (h : A+B=T)
    (ht : ∀ x ∈ T, 0 ≤ x) (hm : ∀ x ∈ T, x ≤ d) (hd : d ∈ T)
    (h0a : 0 ∈ A) (h0b : 0 ∈ B)
    (hle : A.max' ⟨0,h0a⟩ ≤ B.max' ⟨0,h0b⟩) :
    ∃ i ∈ T, ∃ j ∈ T, i ≤ j ∧ i+j=d ∧ A ∈ cand T i j ∧ B ∈ cand T j i := by
  let i := A.max' ⟨0,h0a⟩
  let j := B.max' ⟨0,h0b⟩
  have hi : i ∈ A := max'_mem _ _
  have hj : j ∈ B := max'_mem _ _
  have mem (x) (hx : x ∈ A) (y) (hy : y ∈ B) : x+y ∈ T :=
    h ▸ mem_add.mpr ⟨x,hx,y,hy,rfl⟩
  have suba (x) (hx : x ∈ A) : x ∈ T := by simpa using mem x hx 0 h0b
  have subb (y) (hy : y ∈ B) : y ∈ T := by simpa using mem 0 h0a y hy
  have he : i+j=d := by
    have hu := hm _ (mem i hi j hj)
    have hd' : d ∈ A+B := h.symm ▸ hd
    obtain ⟨x,hx,y,hy,hxy⟩ := mem_add.mp hd'
    have hxi : x ≤ i := le_max' A x hx
    have hyj : y ≤ j := le_max' B y hy
    omega
  refine ⟨i,suba i hi,j,subb j hj,hle,he,?_,?_⟩
  · simp only [cand, mem_filter, mem_powerset]
    exact ⟨fun x hx => mem_filter.mpr ⟨suba x hx, ht _ (suba x hx), le_max' A x hx, mem x hx j hj⟩,
      ha,h0a,hi⟩
  · simp only [cand, mem_filter, mem_powerset]
    refine ⟨fun y hy => mem_filter.mpr ⟨subb y hy, ht _ (subb y hy), le_max' B y hy, ?_⟩,hb,h0b,hj⟩
    simpa [add_comm] using mem i hi y hy

private theorem irOf {T : Finset ℤ} {d : ℤ} (hc : 2 ≤ T.card := by decide)
    (ht : ∀ x ∈ T, 0 ≤ x := by decide) (hm : ∀ x ∈ T, x ≤ d := by decide)
    (h0 : 0 ∈ T := by decide) (hd : d ∈ T := by decide)
    (hn : ¬ HasSplit T d := by decide) : Irred T := by
  refine ⟨hc, ?_⟩
  rintro ⟨A,B,ha,hb,he⟩
  obtain ⟨U,V,hUc,hVc,hU0,hV0,hUV,_,_,_,_⟩ := normalized ha hb he.symm ht h0
  have hu : 2 ≤ U.card := by omega
  have hv : 2 ≤ V.card := by omega
  apply hn
  by_cases hle : U.max' ⟨0,hU0⟩ ≤ V.max' ⟨0,hV0⟩
  · obtain ⟨i,hi,j,hj,hle,he,hu,hv⟩ := candidates hu hv hUV ht hm hd hU0 hV0 hle
    exact ⟨i,hi,j,hj,hle,he,U,hu,V,hv,hUV⟩
  · have he' : V+U=T := by simpa [add_comm] using hUV
    obtain ⟨i,hi,j,hj,hle,he,hv,hu⟩ := candidates hv hu he' ht hm hd hV0 hU0 (le_of_not_ge hle)
    exact ⟨i,hi,j,hj,hle,he,V,hv,U,hu,he'⟩

private def X : Finset ℤ := {0,1,3,4,5,7,8,13,14,16,17,18,20,21}

set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private lemma allSplits :
    ∀ i ∈ X, ∀ j ∈ X, i ≤ j → i+j=21 →
      ∀ A ∈ cand X i j, ∀ B ∈ cand X j i, A+B=X → HasSplit A i ∨ HasSplit B j := by
  decide

private lemma forbid {A B : Finset ℤ} (hA : Irred A) (hB : Irred B) (he : A+B=X) :
    False := by
  have ht : ∀ x ∈ X, 0 ≤ x := by decide
  have hm : ∀ x ∈ X, x ≤ (21 : ℤ) := by decide
  obtain ⟨U,V,hUc,hVc,hU0,hV0,heUV,_,_,hiU,hiV⟩ :=
    normalized hA.1 hB.1 he ht (by decide)
  have zu := hiU hA
  have zv := hiV hB
  have step (P Q : Finset ℤ) (hp : Irred P) (hq : Irred Q) (e : P+Q=X)
      (p0 : 0∈P) (q0 : 0∈Q) (hle : P.max' ⟨0,p0⟩ ≤ Q.max' ⟨0,q0⟩) : False := by
    obtain ⟨i,hi,j,hj,hle,hs,hp',hq'⟩ := candidates hp.1 hq.1 e ht hm (by decide) p0 q0 hle
    rcases allSplits i hi j hj hle hs P hp' Q hq' e with h | h
    · obtain ⟨a,_,b,_,_,_,C,hC,D,hD,he⟩ := h
      exact hp.2 ⟨C,D,(mem_filter.mp hC).2.1,(mem_filter.mp hD).2.1,he.symm⟩
    · obtain ⟨a,_,b,_,_,_,C,hC,D,hD,he⟩ := h
      exact hq.2 ⟨C,D,(mem_filter.mp hC).2.1,(mem_filter.mp hD).2.1,he.symm⟩
  by_cases hle : U.max' ⟨0,hU0⟩ ≤ V.max' ⟨0,hV0⟩
  · exact step U V zu zv heUV hU0 hV0 hle
  · exact step V U zv zu (by simpa [add_comm] using heUV) hV0 hU0 (le_of_not_ge hle)

private lemma len3 : InL X 3 := by
  refine ⟨by decide, ![{0,3,4},{0,1,4},{0,13}], ?_, ?_⟩
  · intro i; fin_cases i <;> first | exact irOf (d:=4) | exact irOf (d:=13)
  · decide

private lemma len4 : InL X 4 := by
  refine ⟨by decide, ![{0,1},{0,3},{0,4},{0,13}], ?_, ?_⟩
  · intro i; fin_cases i <;> first | exact irOf (d:=1) | exact irOf (d:=3) | exact irOf (d:=4) | exact irOf (d:=13)
  · decide

end Dot299064

open Dot299064

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_299064.main) := by
  intro h
  obtain ⟨_,A,hA,he⟩ := h X ⟨3,4,by decide,len3,len4⟩
  exact forbid (hA 0) (hA 1) (by simpa [Fin.sum_univ_two] using he)

