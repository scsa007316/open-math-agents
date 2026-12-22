import OMAStatements.S_mo_267193

-- Shortening of @pankajarm's pullback construction.
-- Freeness gives injectivity. Moving an orbit representative gives surjectivity.
theorem OMA.solution : type_of% @OMA.S_mo_267193.main := by
  intro G P F _ _ _ _ free B E πP πE
  let φ : P × F → {x : P × E // πP x.1 = πE x.2} :=
    fun u => ⟨(u.1, Quotient.mk'' u), rfl⟩
  refine ⟨Equiv.ofBijective φ ⟨?_, ?_⟩, fun _ => rfl⟩
  · rintro ⟨p, a⟩ ⟨q, b⟩ h
    have hp : p = q := congrArg (fun z => z.val.1) h
    subst q
    have e : MulAction.orbitRel G (P × F) (p, a) (p, b) :=
      Quotient.exact (congrArg (fun z => z.val.2) h)
    obtain ⟨g, hg⟩ := e
    have hg1 := free g p (congrArg Prod.fst hg)
    subst g
    rw [one_smul] at hg
    exact hg.symm
  · rintro ⟨⟨p, e⟩, h⟩
    obtain ⟨⟨q, b⟩, rfl⟩ := Quotient.exists_rep e
    obtain ⟨g, hg⟩ := (show MulAction.orbitRel G P p q from Quotient.exact h)
    refine ⟨(p, g • b), Subtype.ext (Prod.ext rfl ?_)⟩
    exact Quotient.sound ⟨g, Prod.ext hg rfl⟩
