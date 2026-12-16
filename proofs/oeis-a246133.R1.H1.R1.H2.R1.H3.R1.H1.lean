import OMAReductions.R_oeis_a246133_R1_H1_R1_H2_R1_H3_R1


/-!
For each prime we compute F(p²+t) modulo p⁸ for t = 0 and p⁴.
The balanced product tree starts with eight factors. Each block is reduced
by the kernel separately. The displayed residues need no trusted computation.
-/
open Finset

def f (p t k : ℕ) := Nat.add (Nat.add (Nat.mul k (Nat.sub p k)) (p^2)) t

def B (p t : ℕ) : ℕ → ℕ → ℕ :=
  let v := fun k => Nat.mul (f p t k) (f p t (Nat.add k 1))
  let w := fun k => Nat.mul (v k) (v (Nat.add k 2))
  Nat.rec (motive := fun _ => ℕ → ℕ)
    (fun k => Nat.mul (w k) (w (Nat.add k 4)))
    (fun j g k => Nat.mod (Nat.mul (g k) (g (Nat.add k (2^(j+3))))) (p^8))

lemma η (p t j k : ℕ) :
    ∏ i ∈ Ico k (k + 2^(j+3)), f p t i ≡ B p t j k [MOD p^8] := by
  induction j generalizing k with
  | zero =>
    rw [prod_Ico_eq_prod_range, Nat.add_sub_cancel_left, show 2^(0+3) = 8 by decide]
    simp only [prod_range_succ, prod_range_zero, one_mul, Nat.add_zero]
    change _ ≡ (f p t k * f p t (k+1) * (f p t (k+2) * f p t (k+3))) *
      (f p t (k+4) * f p t (k+5) * (f p t (k+6) * f p t (k+7))) [MOD p^8]
    simp only [mul_assoc]
    rfl
  | succ j ih =>
    rw [show k + 2^(j+1+3) = k + 2^(j+3) + 2^(j+3) by ring,
      ← prod_Ico_consecutive _ (Nat.le_add_right k (2^(j+3))) (Nat.le_add_right _ _)]
    exact ((ih k).mul (ih (k + 2^(j+3)))).trans (Nat.mod_modEq _ _).symm

lemma γ (p t : ℕ) : ∏ i ∈ Ico 1 1, f p t i ≡ 1 [MOD p^8] := by simp; rfl

lemma α {p t k x : ℕ} (h : ∏ i ∈ Ico 1 k, f p t i ≡ x [MOD p^8])
    (j y : ℕ) (e : B p t j k = y := by decide +kernel) (l : 1 ≤ k := by decide) :
    ∏ i ∈ Ico 1 (k + 2^(j+3)), f p t i ≡ x*y [MOD p^8] := by
  rw [← prod_Ico_consecutive _ l (Nat.le_add_right _ _), ← e]
  exact h.mul (η p t j k)

lemma β {p t k x : ℕ} (h : ∏ i ∈ Ico 1 k, f p t i ≡ x [MOD p^8])
    (l : 1 ≤ k := by decide) :
    ∏ i ∈ Ico 1 (k+1), f p t i ≡ x * f p t k [MOD p^8] := by
  rw [prod_Ico_succ_top l]
  exact h.mul_right _

lemma ε {p m x y : ℕ} (a : ∏ i ∈ Ico 1 m, f p 0 i ≡ x [MOD p^8])
    (b : ∏ i ∈ Ico 1 m, f p (p^4) i ≡ y [MOD p^8]) (e : p/2+1 = m := by decide)
    (n : ¬ y ≡ x [MOD p^8] := by decide) :
    ¬ (∏ k ∈ Ico 1 (p / 2 + 1), (k * (p-k) + p^2 + p^4)) ≡
      ∏ k ∈ Ico 1 (p / 2 + 1), (k * (p-k) + p^2) [MOD p^8] := by
  rw [e]
  exact fun h => n (b.symm.trans (h.trans a))

lemma θ : ∏ i ∈ Ico 1 8422, f 16843 0 i ≡
    5247897487829429399651360052387504 [MOD 16843^8] := by
  have h := γ 16843 0
  have h := α h 10 424281298734724406742313023514953
  have h := α h 4 2645874343953585468003203420101675
  have h := α h 3 4809321197157799722447507631883617
  have h := α h 2 5668979991856330070443951104128937
  have h := β h
  have h := β h
  have h := β h
  have h := β h
  have h := β h
  exact h.trans (by decide +kernel)

lemma κ : ∏ i ∈ Ico 1 8422, f 16843 (16843^4) i ≡
    4532431749903003270110159776526217 [MOD 16843^8] := by
  have h := γ 16843 (16843^4)
  have h := α h 10 945610424438830162724295516795488
  have h := α h 4 3314530831480061483247208080648296
  have h := α h 3 5819704069673693112198184493852840
  have h := α h 2 918441215901428417639449238139087
  have h := β h
  have h := β h
  have h := β h
  have h := β h
  have h := β h
  exact h.trans (by decide +kernel)

lemma ν : ∏ i ∈ Ico 1 1062340, f 2124679 0 i ≡
    391139354665524132343502499176477489354209803745804 [MOD 2124679^8] := by
  have h := γ 2124679 0
  have h := α h 13 85712699588427519213955918053506078499237508538372
  have h := α h 13 74860190984833694493716127274933727511301996928974
  have h := α h 13 185356060846552516383319379204525097451848495397757
  have h := α h 13 368666972825287514001758056326599544104676248486606
  have h := α h 13 255026730207880555653132329612970249549304090583342
  have h := α h 13 354886669752306647617417872106732303123134807641158
  have h := α h 13 42734263570516939492409565543793094846400627110205
  have h := α h 13 143989190194459543637948752355740037401769704982164
  have h := α h 13 173668252532269460248680016882848241943611290341609
  have h := α h 13 389054313280538579174880089090421441775896716699063
  have h := α h 13 202466659045973325428742950751825949679016594160602
  have h := α h 13 144664348968042358818171894853488619667554728654665
  have h := α h 13 325288364046484036042394057264972235773583622413970
  have h := α h 13 54479157856039921551962159618300918197412804881206
  have h := α h 13 262376082230434110194025802666353825095237958956895
  have h := α h 13 218936287536841532268312524762796126194543551734723
  have h := α h 10 105850774628396811197977612189911996488249473552383
  have h := α h 9 261524562972088308422813994413345774911410236157499
  have h := α h 7 123595061252895326901850981998170480207726000316608
  have h := α h 5 351605896884793925815176386997187949626370383008276
  have h := α h 4 4294489885621751209612887551874213466791116481216
  have h := α h 3 409947058002029198926209503418520880973009708544459
  have h := β h
  have h := β h
  have h := β h
  exact h.trans (by decide +kernel)

lemma ξ : ∏ i ∈ Ico 1 1062340, f 2124679 (2124679^4) i ≡
    213988337578489665948210765137980876774525532461235 [MOD 2124679^8] := by
  have h := γ 2124679 (2124679^4)
  have h := α h 13 71567654268819939740448849779235527528258587903086
  have h := α h 13 32481465444962689585319847287901227842059847453339
  have h := α h 13 388088657036791167904414758657699286589058297957246
  have h := α h 13 41979774102277234734478244680802729229672292351173
  have h := α h 13 386133344788255598089755765907105284306361977864287
  have h := α h 13 328310757003073952231953998492860708089616219247336
  have h := α h 13 253926655062834283733042414575331167983593746891519
  have h := α h 13 295110264961930485195394453235482458763272173254680
  have h := α h 13 54381354417473034154842365930003761166115799681195
  have h := α h 13 378292676649528001065772073309476253141647434093019
  have h := α h 13 133565649173582863104606668364884930117876517495061
  have h := α h 13 364045981133956601561159994543329932173726894560189
  have h := α h 13 163461232358728007450454129146508794912179674869629
  have h := α h 13 231260009863003775313076527248096217050302541210876
  have h := α h 13 189054293284428549559626802336596763929133832592831
  have h := α h 13 391095288250604074139851012650318794442626608859597
  have h := α h 10 389043909861655052722634327581063595704171463870293
  have h := α h 9 373326917089106643888095798057966793321157094880126
  have h := α h 7 387249169213005430388796394692001815715311581949191
  have h := α h 5 247096340553850090875879321335936071978358369063949
  have h := α h 4 84354993631840117894853735027757859867458937006658
  have h := α h 3 333499221333679859450993088988443081658450006997561
  have h := β h
  have h := β h
  have h := β h
  exact h.trans (by decide +kernel)

theorem OMA.solution : OMA.R_oeis_a246133_R1_H1_R1_H2_R1_H3_R1.H1 := by
  intro p h
  rcases h with rfl | rfl
  · exact ε θ κ
  · exact ε ν ξ
