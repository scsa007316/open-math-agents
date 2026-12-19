import OMAReductions.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R2_H1_R2_H2_R2

-- Step Erdos142.erdos_142.variants.lower.R2.H1.R1.H2.R2.H1.R2.H2.R2.H2
/-! The proper coloring is Event142.half_split_color from the registered
parent reduction by  (PR #37334). Twelve digits make its palette cost small enough here. -/

open Finset

private def radixDigit (b : ℕ) : ℕ → ℕ → ℕ
  | 0, x => x % b
  | i+1, x => radixDigit b i (x/b)

private theorem radixDigit_lt {b : ℕ} (hb : 0 < b) (i x : ℕ) : radixDigit b i x < b := by
  induction i generalizing x with
  | zero => exact Nat.mod_lt _ hb
  | succ i ih => exact ih (x/b)

private theorem radixValue {b : ℕ} (hb : 0 < b) (n x : ℕ) (hx : x < b^n) :
    (∑ i ∈ range n, b^i*radixDigit b i x) = x := by
  induction n generalizing x with
  | zero => simp at hx; simp [show x=0 by omega]
  | succ n ih =>
    have hq : x/b < b^n := (Nat.div_lt_iff_lt_mul hb).2 (by simpa [pow_succ] using hx)
    have hs : (∑ i ∈ range n, b^(i+1)*radixDigit b (i+1) x) =
        b*(∑ i ∈ range n, b^i*radixDigit b i (x/b)) := by
      rw [mul_sum]
      exact sum_congr rfl fun i _ => by simp only [radixDigit,pow_succ',mul_assoc]
    rw [sum_range_succ',hs,ih _ hq]
    simpa [radixDigit,add_comm] using Nat.mod_add_div x b

private theorem sparsePalette {N : ℕ} (hN : 0 < N) (A : Finset ℕ) (hA : A ⊆ Icc 1 N)
    (hm : A.card^3 ≤ (2*N)^2) :
    ∃ (q : ℕ) (c : ℕ → Fin q),
      (∀ a d : ℕ, 0<d → a∈A → a+d∈A → a+2*d∈A →
        c a=c (a+d) → c a≠c (a+2*d)) ∧
      q^2*A.card ≤ (26*53248^2)*N := by
  classical
  have hex : ∃ b : ℕ, N < b^12 :=
    ⟨N+1,(Nat.lt_succ_self N).trans_le (Nat.le_self_pow (by decide : 12 ≠ 0) _)⟩
  let b := Nat.find hex
  have htop : N < b^12 := Nat.find_spec hex
  have hb : 2 ≤ b := by
    by_contra! h
    have := Nat.pow_le_pow_left (show b ≤ 1 by omega) 12
    rw [one_pow] at this
    omega
  have hb0 : 0 < b := by omega
  have hp : (b-1)^12 ≤ N :=
    le_of_not_gt (Nat.find_min hex (show b-1 < b by omega))
  have hbN : b^12 ≤ 4096*N := calc
    _ ≤ (2*(b-1))^12 := Nat.pow_le_pow_left (by omega) 12
    _ = 4096*(b-1)^12 := by ring
    _ ≤ _ := Nat.mul_le_mul_left _ hp
  have hbudget : A.card*b^4 ≤ 26*N := by
    apply (Nat.pow_le_pow_iff_left (by decide : 3 ≠ 0)).1
    calc
      (A.card*b^4)^3 = A.card^3*b^12 := by ring
      _ ≤ (2*N)^2*(4096*N) := Nat.mul_le_mul hm hbN
      _ ≤ (26*N)^3 := by ring_nf; omega
  let v (x i : ℕ) := radixDigit b i x
  let m (i : ℕ) := if i∈range 12 then (b-1)/2 else b-1
  let q := 2^(range 12).card*((∑ i ∈ range 12, (m i)^2/4)+1)
  have hcolor : ∃ c : ℕ → Fin q, ∀ a d : ℕ, 0<d → a∈A → a+d∈A → a+2*d∈A →
      c a=c (a+d) → c a≠c (a+2*d) := by
    apply Event142.half_split_color A 12 (range 12) (fun _ => b) (fun _ => b-1) v 0 1
    · decide
    · intro i hi; omega
    · exact fun i hi hnot => (hnot (mem_range.2 hi)).elim
    · intro x _ i _
      have hh := radixDigit_lt hb0 i x
      dsimp [v]; omega
    · exact fun x hx => by simpa [v] using radixValue hb0 12 x ((mem_Icc.1 (hA hx)).2.trans_lt htop)
  obtain ⟨c,hc⟩ := hcolor
  refine ⟨q,c,hc,?_⟩
  have hsum : (∑ i ∈ range 12, (m i)^2/4) ≤ 12*b^2 := calc
    _ ≤ ∑ _i ∈ range 12, b^2 := sum_le_sum fun i _ =>
      (Nat.div_le_self _ _).trans (Nat.pow_le_pow_left (by dsimp [m]; split <;> omega) 2)
    _ = _ := by simp
  have hq : q ≤ 53248*b^2 := calc
    _ = 4096*((∑ i ∈ range 12, (m i)^2/4)+1) := by simp [q]
    _ ≤ _ := by have := pow_pos hb0 2; omega
  calc
    q^2*A.card ≤ (53248*b^2)^2*A.card := Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hq 2)
    _ = 53248^2*(A.card*b^4) := by ring
    _ ≤ 53248^2*(26*N) := Nat.mul_le_mul_left _ hbudget
    _ = _ := by ring

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R2_H1_R2_H2_R2.H2 := by
  classical
  refine ⟨26*53248^2,?_⟩
  intro N A hN hA _ _ _ hsize _ hs
  have hsum : ((A ×ˢ A).image (fun p => p.1+p.2)).card ≤ 2*N := by
    have hsub : (A ×ˢ A).image (fun p => p.1+p.2) ⊆ Icc 1 (2*N) := by
      intro x hx
      obtain ⟨⟨u,v⟩,hp,rfl⟩ := mem_image.1 hx
      obtain ⟨hu,hv⟩ := mem_product.1 hp
      have h₁ := mem_Icc.1 (hA hu)
      have h₂ := mem_Icc.1 (hA hv)
      exact mem_Icc.2 ⟨by omega,by omega⟩
    simpa using card_le_card hsub
  obtain ⟨q,c,hc,hcost⟩ := sparsePalette hN A hA (hs.le.trans (Nat.pow_le_pow_left hsum 2))
  have hne : A.Nonempty := by
    by_contra hh
    simp [not_nonempty_iff_eq_empty.1 hh] at hsize
  refine ⟨A,Finset.Subset.rfl,hne,q,c,∅,?_,?_⟩
  · exact fun a d hd ha hm he h₁ h₂ => (hc a d hd ha hm he h₁ (h₁.trans h₂)).elim
  · simp only [card_empty,add_zero]
    exact Eq.trans_le (by ring) (Nat.mul_le_mul_right _ hcost)
