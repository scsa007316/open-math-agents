import OMAStatements.S_mo_391275

open OMA.S_mo_391275

theorem OMA.solution : type_of% @OMA.S_mo_391275.main := by
  let f : Sphere → ℂ := fun x => x.val 0
  have hf : f ∈ V2 :=
    ⟨fun i => if i = 0 then 1 else 0, fun x => by simp [f]⟩
  refine ⟨f, hf, f, hf, ?_⟩
  rintro ⟨A, htr, hA⟩
  let e (j : Fin 3) : Sphere := ⟨fun i => if i = j then 1 else 0, by simp [ite_pow]⟩
  have h := congrArg (fun g : Fin 3 → ℂ => ∑ i, g i) (funext fun j => hA (e j))
  simp [e, f, Pi.mul_apply, Fin.sum_univ_three] at h htr
  exact one_ne_zero (h.trans htr)
