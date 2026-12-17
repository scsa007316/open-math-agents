import OMAStatements.S_mo_95568
import Mathlib
open Finset

open OMA.S_mo_95568

private theorem smallBlock (n k b : ℕ) (hk : 0 < k) : (block n k b).card ≤ k := by
  have h := card_le_card_of_injOn (s := block n k b) (t := range k)
    (fun j => j.val % k) (fun j _ => mem_range.mpr (Nat.mod_lt _ hk))
  rw [card_range] at h
  apply h
  intro i hi j hj he
  have ei := Nat.mod_add_div i.val k
  have ej := Nat.mod_add_div j.val k
  apply Fin.ext
  change i.val % k = j.val % k at he
  rw [(mem_filter.mp hi).2, he] at ei
  rw [(mem_filter.mp hj).2] at ej
  omega

theorem OMA.solution : type_of% @OMA.S_mo_95568.main := by
  intro n k hn hk x rows
  let p := fun (i : Fin n) (b : ℕ) => (rows i).filter (fun j => j.val / k = b)
  have he (i : Fin n) (b : ℕ) : rows i ∩ block n k b = p i b := by
    ext j
    simp [block, p]
  refine ⟨fun i b => ∑ j ∈ p i b, x j, ?_, ?_, ?_⟩
  · intro i b _
    rw [he]
    apply mem_image.mpr
    refine ⟨p i b, mem_powerset.mpr ?_, rfl⟩
    rw [← he]
    exact inter_subset_right
  · intro i
    apply sum_fiberwise_of_maps_to (g := fun j : Fin n => j.val / k)
    intro j _
    apply mem_range.mpr
    have h := Nat.div_le_div_right (c := k) j.isLt.le
    omega
  · have hb (b : ℕ) : ∑ s ∈ (block n k b).powerset, s.card ≤ 2 ^ k * k := by
      calc
        _ ≤ ∑ _s ∈ (block n k b).powerset, k := sum_le_sum (fun s hs =>
          (card_le_card (mem_powerset.mp hs)).trans (smallBlock n k b hk))
        _ = 2 ^ (block n k b).card * k := by simp
        _ ≤ _ := Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) (smallBlock n k b hk))
    unfold additions
    refine (Nat.add_le_add_right (sum_le_sum fun b _ => hb b) _).trans_eq ?_
    simp [blocks]; ring

