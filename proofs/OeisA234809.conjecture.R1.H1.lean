import OMAReductions.R_OeisA234809_conjecture_R1
open Finset

theorem oaw {n m d : ℕ} (hd : m - m.totient = d) (hq : (2 * d + 1).Prime) (h : m < n)
    (hp : (n - d).Prime := by norm_num) : 0 < OeisA234809.a n := by
  have := m.totient_le
  have : 0 < m := Nat.pos_of_ne_zero fun h0 => by subst h0; simp at hd; subst hd; norm_num at hq
  refine sum_pos' (fun _ _ => Nat.zero_le _) ⟨n - m, mem_Ico.2 ⟨by omega, by omega⟩, ?_⟩
  simp only [show n - (n - m) = m by omega, show n - m + m.totient = n - d by omega,
    show n - (n - d) = d by omega, hp, hq, and_self]
  decide

set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
theorem OMA.solution : OMA.R_OeisA234809_conjecture_R1.H1 := by
  intro n _ _
  have a := @oaw n 2 1 (by decide)
  have b := @oaw n 4 2 (by decide)
  have c := @oaw n 9 3 (by decide)
  have d := @oaw n 34 18 (by decide)
  have e := @oaw n 75 35 (by decide)
  have f := @oaw n 10 6 (by decide)
  have g := @oaw n 26 14 (by decide)
  have i := @oaw n 99 39 (by decide)
  have j := @oaw n 95 23 (by decide)
  have k := @oaw n 12 8 (by decide)
  have l := @oaw n 78 54 (by decide)
  have m := @oaw n 185 41 (by decide)
  have o := @oaw n 207 75 (by decide)
  have p := @oaw n 398 200 (by decide)
  have q := @oaw n 42 30 (by decide)
  have r := @oaw n 161 29 (by decide)
  have s := @oaw n 93 33 (by decide)
  have t := @oaw n 240 176 (by decide)
  have u := @oaw n 54 36 (by decide)
  have v := @oaw n 25 5 (by decide)
  have x := @oaw n 192 128 (by decide)
  have y := @oaw n 522 354 (by decide)
  have z := @oaw n 231 111 (by decide)
  have A := @oaw n 204 140 (by decide)
  have B := @oaw n 395 83 (by decide)
  have C := @oaw n 444 300 (by decide)
  have D := @oaw n 45 21 (by decide)
  have E := @oaw n 328 168 (by decide)
  have F := @oaw n 483 219 (by decide)
  have G := @oaw n 545 113 (by decide)
  have H := @oaw n 134 68 (by decide)
  have I := @oaw n 305 65 (by decide)
  have J := @oaw n 434 254 (by decide)
  have K := @oaw n 539 119 (by decide)
  interval_cases n <;> first
    | apply a <;> norm_num <;> done
    | apply b <;> norm_num <;> done
    | apply c <;> norm_num <;> done
    | apply d <;> norm_num <;> done
    | apply e <;> norm_num <;> done
    | apply f <;> norm_num <;> done
    | apply g <;> norm_num <;> done
    | apply i <;> norm_num <;> done
    | apply j <;> norm_num <;> done
    | apply k <;> norm_num <;> done
    | apply l <;> norm_num <;> done
    | apply m <;> norm_num <;> done
    | apply o <;> norm_num <;> done
    | apply p <;> norm_num <;> done
    | apply q <;> norm_num <;> done
    | apply r <;> norm_num <;> done
    | apply s <;> norm_num <;> done
    | apply t <;> norm_num <;> done
    | apply u <;> norm_num <;> done
    | apply v <;> norm_num <;> done
    | apply x <;> norm_num <;> done
    | apply y <;> norm_num <;> done
    | apply z <;> norm_num <;> done
    | apply A <;> norm_num <;> done
    | apply B <;> norm_num <;> done
    | apply C <;> norm_num <;> done
    | apply D <;> norm_num <;> done
    | apply E <;> norm_num <;> done
    | apply F <;> norm_num <;> done
    | apply G <;> norm_num <;> done
    | apply H <;> norm_num <;> done
    | apply I <;> norm_num <;> done
    | apply J <;> norm_num <;> done
    | apply K <;> norm_num <;> done
