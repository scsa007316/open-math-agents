import OMAStatements.S_mo_284846
open Module
open LinearMap

theorem OMA.solution : type_of% @OMA.S_mo_284846.main := by
  intro G _ f
  constructor
  · intro h
    let T := mulRight (MonoidAlgebra ℝ G)ᵐᵒᵖ (MulOpposite.op f)
    obtain ⟨n, hn : ∀ m, n ≤ m → ker (T ^ n) = ker (T ^ m)⟩ :=
      monotone_stabilizes_iff_noetherian.mpr h T.iterateKer
    refine ⟨n, fun m hm => Set.ext fun g => ?_⟩
    change f ^ m * g = 0 ↔ f ^ n * g = 0
    simpa only [T, mem_ker, LinearMap.pow_mulRight, mulRight_apply,
      ← MulOpposite.op_pow, ← MulOpposite.op_mul, MulOpposite.op_eq_zero_iff] using
      SetLike.ext_iff.mp (hn m hm).symm (MulOpposite.op g)
  · intro _ m hm
    let T := mulLeft ℝ f
    -- The dimension formula is adapted from `same_dimension` in mo-453901.lean.
    have hdim : finrank ℝ (MonoidAlgebra ℝ G) = Fintype.card G :=
      finrank_eq_card_basis (MonoidAlgebra.basis G ℝ)
    have hker : ker (T ^ m) = ker (T ^ Fintype.card G) := by
      rw [← hdim]
      exact Module.End.ker_pow_eq_ker_pow_finrank_of_le (hdim.trans_le hm)
    refine Set.ext fun g => ?_
    change f ^ m * g = 0 ↔ f ^ Fintype.card G * g = 0
    simpa only [T, mem_ker, LinearMap.pow_mulLeft, mulLeft_apply] using
      SetLike.ext_iff.mp hker g
