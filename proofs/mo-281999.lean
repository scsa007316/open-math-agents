import OMAStatements.S_mo_281999

open OMA.S_mo_281999

theorem OMA.solution : type_of% @OMA.S_mo_281999.main := by
  intro V _ _ U U' hvac hcomm1 hcomm2
  have act (W : UnitaryVirasoro V) :
      W.L 2 (conformalVector W) = (W.c / 2) • W.vac := by
    simpa [conformalVector, W.L2_vac, W.L0_vac] using W.vir_2_neg2 W.vac
  have vac : U'.L 2 U.vac = 0 := hvac ▸ U'.L2_vac
  have cross : U.L 2 (conformalVector U') = U'.L 2 (conformalVector U') := by
    apply sub_eq_zero.mp
    simpa only [conformalVector, hvac, LinearMap.sub_apply, U.L2_vac, vac,
      sub_self, map_zero] using hcomm2 U.vac
  have kill : U'.L 2 (conformalVector U - conformalVector U') = 0 := by
    simpa only [conformalVector, hvac, LinearMap.sub_apply, vac, map_zero] using hcomm1 U.vac
  have adj (v : V) : @inner ℝ V _ (conformalVector U - conformalVector U') v =
      @inner ℝ V _ U.vac (U.L 2 v - U'.L 2 v) := by
    unfold conformalVector
    rw [inner_sub_left, inner_sub_right,
      U.adjoint_2, U'.adjoint_2, hvac]
  have hd : conformalVector U = conformalVector U' ↔ conformalVector U - conformalVector U' = 0 :=
    sub_eq_zero.symm
  rw [hd, ← inner_self_eq_zero (𝕜 := ℝ), adj, kill, sub_zero, map_sub,
    cross, act, act, hvac, ← sub_smul, inner_smul_right, mul_eq_zero]
  have hn := (real_inner_self_pos.mpr U.vac_ne_zero).ne'
  simp only [hn, or_false, sub_eq_zero]
  constructor <;> intro h <;> linarith
