import OMAReductions.R_mo_429783_R1_H1_R1
open Nat

open Finset

theorem OMA.solution : OMA.R_mo_429783_R1_H1_R1.H1 := by
  intro n k
  have inside : (Icc 1 n).filter (fun x => x.primeCounting = k + 1) ⊆
      Ico (nth Nat.Prime k) (nth Nat.Prime (k+1)) := by
    intro x hx
    have hc : count Nat.Prime (x+1) = k+1 := (mem_filter.mp hx).2
    have lower := (lt_nth_iff_count_lt infinite_setOfPred_prime).mp
      (show k < count Nat.Prime (x+1) by omega)
    have upper := (count_le_iff_le_nth infinite_setOfPred_prime).mp hc.le
    exact mem_Ico.mpr ⟨Nat.lt_succ_iff.mp lower, upper⟩
  simpa only [card_Ico] using card_le_card inside
