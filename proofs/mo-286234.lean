import OMAStatements.S_mo_286234

/-!
Shortening of @bigdegenenergy's orbit decomposition. Choose a representative
in each fiber, then enumerate the fiber by iterating from that point.
-/
open OMA.S_mo_286234 Function

theorem OMA.solution : type_of% @OMA.S_mo_286234.main := by
  intro f n hn
  let P := {x : ℕ+ // minimalPeriod f x = n}
  let g : P → InvariantOrbits f n := fun x => ⟨periodicOrbit f x.val, x, rfl⟩
  have per (x : P) : x.val ∈ periodicPts f :=
    minimalPeriod_pos_iff_mem_periodicPts.1 (by rw [x.2]; exact hn)
  have key (O : InvariantOrbits f n) : Nonempty ({x // g x = O} ≃ Fin n) := by
    obtain ⟨_, r, rfl⟩ := O
    have hr := per r
    let F : Fin n → {x // g x = g r} := fun i =>
      ⟨⟨f^[i.val] r.val, (minimalPeriod_apply_iterate hr _).trans r.2⟩,
        Subtype.ext (periodicOrbit_apply_iterate_eq hr _)⟩
    refine ⟨(Equiv.ofBijective F ⟨?_, ?_⟩).symm⟩
    · intro i j e
      have b (k : Fin n) : k.val ∈ Set.Iio (minimalPeriod f r.val) := by rw [r.2]; exact k.2
      exact Fin.ext (iterate_injOn_Iio_minimalPeriod (b i) (b j)
        (congrArg (fun z => z.val.val) e))
    · rintro ⟨x, hx⟩
      have h : periodicOrbit f x.val = periodicOrbit f r.val := congrArg Subtype.val hx
      have mem : x.val ∈ periodicOrbit f r.val := by
        rw [← h]; exact self_mem_periodicOrbit (per x)
      obtain ⟨m, hm⟩ := (mem_periodicOrbit_iff hr).1 mem
      refine ⟨⟨m % n, Nat.mod_lt _ hn⟩, Subtype.ext (Subtype.ext ?_)⟩
      show f^[m % n] r.val = x.val
      have t := iterate_mod_minimalPeriod_eq (f := f) (x := r.val) (n := m)
      rw [r.2] at t
      exact t.trans hm
  exact ⟨(Equiv.sigmaFiberEquiv g).symm.trans
    ((Equiv.sigmaCongrRight fun O => (key O).some).trans (Equiv.sigmaEquivProd _ _))⟩
