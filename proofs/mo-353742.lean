import OMAStatements.S_mo_353742

open ArithmeticFunction in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_353742.main) := by
  intro H
  obtain ⟨n, hn⟩ := H 4 (fun _ => 1) (fun _ => Or.inr (Or.inr rfl))
  have h4 : 4 ∣ n + (4 - n % 4) % 4 := by omega
  have h := hn ⟨(4 - n % 4) % 4, Nat.mod_lt _ (by decide)⟩
  rw [moebius_eq_zero_of_not_squarefree (fun hs => by simpa using hs 2 h4)] at h
  norm_num at h
