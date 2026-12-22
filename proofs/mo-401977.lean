import OMAStatements.S_mo_401977

theorem OMA.solution : type_of% @OMA.S_mo_401977.main := by
  intro f h hf hh a b U hU hbU hba
  have hN : U ∩ {a}ᶜ ∈ nhds b :=
    Filter.inter_mem (hU.mem_nhds hbU) (isOpen_compl_singleton.mem_nhds hba)
  obtain ⟨r, hr, sub⟩ := Metric.nhds_basis_closedBall.mem_iff.mp hN
  let φ : ContDiffBump b := ⟨r/2, r, half_pos hr, half_lt_self hr⟩
  let g := fun x => f x + φ x * (h x - f x)
  have off (x) (hx : x ∉ Metric.closedBall b r) : g x = f x := by
    have hz : φ x = 0 := φ.zero_of_le_dist (le_of_not_ge (fun h => hx (Metric.mem_closedBall.mpr h)))
    simp [g, hz]
  refine ⟨g, hf.add (φ.contDiff.mul (hh.sub hf)), ?_, fun x hx =>
    off x (fun h => hx (sub h).1), ?_⟩
  · filter_upwards [φ.eventuallyEq_one] with x hx
    change φ x = 1 at hx
    simp [g, hx]
  · intro n
    apply Filter.EventuallyEq.iteratedDeriv_eq
    have ha : a ∉ Metric.closedBall b r := fun h => (sub h).2 rfl
    filter_upwards [Metric.isClosed_closedBall.isOpen_compl.mem_nhds ha] with x hx
    exact off x hx
