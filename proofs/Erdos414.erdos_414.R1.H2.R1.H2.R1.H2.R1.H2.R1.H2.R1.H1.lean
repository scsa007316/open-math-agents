import OMAReductions.R_Erdos414_erdos_414_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
open Nat
open Finset
-- Step Erdos414.erdos_414.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H1: hypothesis H1 of reduction Erdos414.erdos_414.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1

theorem OMA.solution : OMA.R_Erdos414_erdos_414_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro n hn
  classical
  obtain ⟨s, hs⟩ : ∃ s, s = sqrt n := ⟨_, rfl⟩
  have hlt : n < (s + 1) * (s + 1) := by rw [hs]; exact lt_succ_sqrt n
  rw [← hs]
  have h1 : (n.divisors.filter (fun d => d ≤ s)).card ≤ s := by
    calc (n.divisors.filter (fun d => d ≤ s)).card ≤ (Finset.Icc 1 s).card :=
          card_le_card (fun d hd => by
            rw [mem_filter] at hd
            exact mem_Icc.mpr ⟨pos_of_mem_divisors hd.1, hd.2⟩)
      _ = s := by simp
  have h2 : (n.divisors.filter (fun d => ¬ d ≤ s)).card ≤ s := by
    calc (n.divisors.filter (fun d => ¬ d ≤ s)).card ≤ (Finset.Icc 1 s).card := by
          apply card_le_card_of_injOn (fun d => n / d)
          · intro d hd
            rw [mem_coe, mem_filter] at hd
            obtain ⟨hd1, hd2⟩ := hd
            have hdvd := dvd_of_mem_divisors hd1
            have hdpos := pos_of_mem_divisors hd1
            have hmul : d * (n / d) = n := Nat.mul_div_cancel' hdvd
            rw [mem_coe, mem_Icc]
            show 1 ≤ n / d ∧ n / d ≤ s
            constructor
            · exact Nat.div_pos (le_of_dvd hn hdvd) hdpos
            · by_contra hc
              have : (s + 1) * (s + 1) ≤ d * (n / d) := Nat.mul_le_mul (by omega) (by omega)
              omega
          · intro a ha b hb hab
            rw [mem_coe, mem_filter] at ha hb
            have ha' := Nat.mul_div_cancel' (dvd_of_mem_divisors ha.1)
            have hb' := Nat.mul_div_cancel' (dvd_of_mem_divisors hb.1)
            have hab' : n / a = n / b := hab
            have hpos : 0 < n / a :=
              Nat.div_pos (le_of_dvd hn (dvd_of_mem_divisors ha.1))
                (pos_of_mem_divisors ha.1)
            rw [← hab'] at hb'
            exact eq_of_mul_eq_mul_right hpos (ha'.trans hb'.symm)
      _ = s := by simp
  have h3 := card_filter_add_card_filter_not (s := n.divisors) (fun d => d ≤ s)
  omega
