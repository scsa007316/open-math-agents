import OMAStatements.S_mo_149633
import Mathlib
open Real
open Finset
open OMA.S_mo_149633
private noncomputable def tag {n} : (Fin n × Fin n) ↪ ℕ := (Fintype.equivFin _).toEmbedding.trans Fin.valEmbedding
private noncomputable def code {n} (A : Graph n) := (A.map tag).sum (fun j => 2 ^ j : ℕ → ℕ)
private lemma monoC {n} {A B : Graph n} (h : A ⊆ B) : code A ≤ code B := sum_le_sum_of_subset (map_subset_map.mpr h)
private lemma injC {n} : Function.Injective (@code n) := by
  intro A B h
  have hh := congrArg (fun j : ℕ => j.bitIndices.toFinset) h
  simp only [code, toFinset_bitIndices_sum_two_pow] at hh
  simpa using hh
private lemma bounds {n} (hn : 0<n) (A : Graph n) (f : (ℕ → Fin n) → ℝ) (c : ℝ) (upper : ∀ x, legal A x → f x ≤ c) (x : ℕ → Fin n) (hx : legal A x) (lower : ∀ t, f (fun j => x (t+j)) = c) : c ≤ pressure A f ∧ pressure A f ≤ c + log n := by
  classical
  unfold pressure
  generalize hS : (fun m : {k : ℕ // 0 < k} => _) = S
  have bd (m : {k : ℕ // 0 < k}) : c ≤ S m ∧ S m ≤ c + log n := by
    rw [← hS]; dsimp only
    generalize hT : {v : ℝ | _} = T
    have hm : (0:ℝ) < m.val := by exact_mod_cast m.property
    have lo : c ∈ T := by
      rw [← hT]; refine ⟨{fun i : Fin m.val => x i}, fun _ => x, by simp, ?_, ?_⟩
      · intro w hw; simp only [mem_singleton] at hw; subst w; exact ⟨hx, fun _ => rfl⟩
      · simp [lower, ne_of_gt hm]
    have hi : ∀ b ∈ T, b ≤ c + log n := by
      rw [← hT]; rintro b ⟨s,r,hs,hr,rfl⟩
      apply (div_le_iff₀ hm).mpr
      have hu (w) (hw : w ∈ s) : (∑ j : Fin m.val, f (fun l => r w (j.val+l))) ≤ m.val*c := by
        calc
          _ ≤ ∑ _j : Fin m.val, c := sum_le_sum fun j _ => upper _ (fun l => by simpa [Nat.add_assoc] using (hr w hw).1 (j.val+l))
          _ = _ := by simp
      have hsum := sum_le_card_nsmul s (fun w => exp (∑ j : Fin m.val, f (fun l => r w (j.val+l)))) (exp (m.val*c)) (fun w hw => exp_le_exp.mpr (hu w hw))
      rw [nsmul_eq_mul] at hsum
      have hc := card_le_univ s
      simp only [Fintype.card_fun,Fintype.card_fin] at hc
      have hc' : (s.card : ℝ) ≤ (n:ℝ)^m.val := mod_cast hc
      have hp := hsum.trans (mul_le_mul_of_nonneg_right hc' (exp_pos _).le)
      have hl := log_le_log (sum_pos (fun w hw => exp_pos _) hs) hp
      rw [log_mul (by positivity) (exp_pos _).ne', log_pow, log_exp] at hl
      linarith
    exact ⟨le_csSup ⟨_,hi⟩ lo, csSup_le ⟨_,lo⟩ hi⟩
  let m : {k : ℕ // 0 < k} := ⟨1,by decide⟩
  have mem : S m ∈ Set.range S := ⟨m,rfl⟩
  have lb : c ∈ lowerBounds (Set.range S) := by rintro _ ⟨i,rfl⟩; exact (bd i).1
  exact ⟨le_csInf ⟨_,mem⟩ lb, (csInf_le ⟨c,lb⟩ mem).trans (bd m).2⟩
theorem OMA.solution : type_of% @OMA.S_mo_149633.main := by
  classical
  intro n hn
  let I := {A : Graph n // irreducible A}
  let x (i : I) := i.property.choose
  let p (i : I) := i.property.choose_spec.choose
  obtain ⟨K,hK⟩ := Finite.exists_le p
  let D := log n + 1
  have hn' : (1:ℝ) ≤ n := mod_cast hn
  have hd : 0 < D := by dsimp [D]; linarith [log_nonneg hn']
  let f (z : ℕ → Fin n) := (code (seen z 0 K) : ℝ)*D
  refine ⟨K+1,f,?_,?_⟩
  · intro a b h; have e : seen a 0 K = seen b 0 K := by
      unfold seen
      apply image_congr; intro j hj; have hj' := mem_range.mp hj; simp [h j (by omega),h (j+1) (by omega)]
    simp [f,e]
  · have interval (i : I) : (code i.val : ℝ)*D ≤ pressure i.val f ∧ pressure i.val f ≤ (code i.val : ℝ)*D + log n := by
      obtain ⟨_,_,hx,_,hs⟩ := i.property.choose_spec.choose_spec
      refine bounds hn _ _ _ ?_ (x i) hx ?_
      · intro z hz; apply mul_le_mul_of_nonneg_right _ hd.le; exact_mod_cast monoC (show seen z 0 K ⊆ i.val by intro e he; obtain ⟨j,_,rfl⟩ := mem_image.mp he; exact hz _)
      · intro t; have eq : seen (fun j => x i (t+j)) 0 K = i.val := by
          apply Finset.Subset.antisymm
          · intro e he; obtain ⟨j,_,rfl⟩ := mem_image.mp he; simpa [Nat.add_assoc] using hx (t+j)
          · intro e he; rw [← hs t] at he; obtain ⟨j,hj,rfl⟩ := mem_image.mp he; apply mem_image.mpr; refine ⟨j,mem_range.mpr (lt_of_lt_of_le (mem_range.mp hj) (hK i)),?_⟩; simp [Nat.add_assoc,x]
        simp [f,eq]
    intro A hA B hB h
    have a := interval ⟨A,hA⟩; have b := interval ⟨B,hB⟩
    change pressure A f = pressure B f at h
    dsimp only at a b
    apply injC
    rcases lt_trichotomy (code A) (code B) with hab|hab|hab
    · have hh : (code A : ℝ)+1 ≤ code B := mod_cast hab
      have := mul_le_mul_of_nonneg_right hh hd.le; dsimp [D] at *; nlinarith [a.2,b.1]
    · exact hab
    · have hh : (code B : ℝ)+1 ≤ code A := mod_cast hab
      have := mul_le_mul_of_nonneg_right hh hd.le; dsimp [D] at *; nlinarith [b.2,a.1]
