import OMAStatements.S_mo_168669
import Mathlib
open Set
open Real



theorem OMA.solution : type_of% @OMA.S_mo_168669.main := by
  have hpos : OMA.S_mo_168669.pos = range (fun y : ℝ => (sqrt (1 + y^2), y)) := by
    ext p
    constructor
    · rintro ⟨h1, h2⟩
      refine ⟨p.2, Prod.ext ?_ rfl⟩
      show sqrt (1 + p.2^2) = p.1
      rw [show 1 + p.2^2 = p.1^2 by linarith, sqrt_sq h2.le]
    · rintro ⟨y, rfl⟩
      refine ⟨?_, sqrt_pos.mpr (by positivity)⟩
      show sqrt (1 + y^2) ^ 2 - y^2 = 1
      rw [sq_sqrt (by positivity)]
      ring
  have hneg : OMA.S_mo_168669.neg = range (fun y : ℝ => (-sqrt (1 + y^2), y)) := by
    ext p
    constructor
    · rintro ⟨h1, h2⟩
      refine ⟨p.2, Prod.ext ?_ rfl⟩
      show -sqrt (1 + p.2^2) = p.1
      rw [show 1 + p.2^2 = (-p.1)^2 by nlinarith, sqrt_sq (by linarith), neg_neg]
    · rintro ⟨y, rfl⟩
      refine ⟨?_, ?_⟩
      · show (-sqrt (1 + y^2)) ^ 2 - y^2 = 1
        rw [neg_sq, sq_sqrt (by positivity)]
        ring
      · show -sqrt (1 + y^2) < 0
        linarith [sqrt_pos.mpr (by positivity : (0:ℝ) < 1 + y^2)]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hpos]
    exact isConnected_range (by fun_prop)
  · rw [hneg]
    exact isConnected_range (by fun_prop)
  · rw [disjoint_left]
    rintro p ⟨_, h1⟩ ⟨_, h2⟩
    linarith
  · ext p
    constructor
    · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
    · intro h
      have h' : p.1^2 - p.2^2 = 1 := h
      rcases lt_trichotomy p.1 0 with h0 | h0 | h0
      · exact Or.inr ⟨h', h0⟩
      · rw [h0] at h'
        nlinarith [sq_nonneg p.2]
      · exact Or.inl ⟨h', h0⟩
