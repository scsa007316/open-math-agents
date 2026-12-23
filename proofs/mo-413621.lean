import OMAStatements.S_mo_413621

namespace OMA.S_mo_413621
open Filter Matrix
open scoped Topology

private noncomputable def step (n : ℕ) : ℂ := ((1 / ((n : ℝ)+1) : ℝ) : ℂ)

private theorem step_ne (n : ℕ) : step n ≠ 0 := by
  unfold step
  have h : (0:ℝ) < 1 / ((n : ℝ)+1) := by positivity
  exact_mod_cast h.ne'

private theorem step_lim : Tendsto step atTop (𝓝 0) := by
  unfold step
  simpa only [Complex.ofReal_zero, Function.comp_def] using
    (Complex.continuous_ofReal.tendsto 0).comp tendsto_one_div_add_atTop_nhds_zero_nat

private def delta (b : Bool) : ℂ := if b then Complex.I else 2
private def ratio (b : Bool) : ℂ := if b then Complex.I else 1
private def corner (b : Bool) : ℂ := if b then 1 + Complex.I else 0

private noncomputable def A (b : Bool) (n : ℕ) : M :=
  let t := step n
  !![0,t,0; 0,t^2,t; 0,0,delta b * t^2]
private noncomputable def B (b : Bool) (n : ℕ) : M :=
  let t := step n
  !![0,t,corner b; 0,t^2,ratio b*t; 0,0,star (delta b)*t^2]
private noncomputable def L (b : Bool) : M := !![0,0,corner b; 0,0,0; 0,0,0]

private theorem image (b : Bool) (n : ℕ) : ConjImage (A b n) (B b n) := by
  let t := step n
  let u := t^2
  let v := delta b * u
  let P : M := !![1,t,t^2; 0,u,t*v; 0,0,v*(v-u)]
  let d : Fin 3 → ℂ := ![0,u,v]
  have ht : t ≠ 0 := step_ne n
  have hu : u ≠ 0 := pow_ne_zero _ ht
  have hd : delta b ≠ 0 := by cases b <;> norm_num [delta, Complex.I_ne_zero]
  have hd' : delta b - 1 ≠ 0 := by
    cases b
    · norm_num [delta]
    · change Complex.I - 1 ≠ 0
      intro h
      have hh := congrArg Complex.im h
      norm_num at hh
  have hv : v ≠ 0 := mul_ne_zero hd hu
  have hvu : v - u ≠ 0 := by
    rw [show v-u = (delta b-1)*u by dsimp [v]; ring]
    exact mul_ne_zero hd' hu
  have hs : star t = t := by simp [t,step]
  have hsr : (starRingEnd ℂ) (step n) = step n := hs
  have htwo : (starRingEnd ℂ) (2 : ℂ) = 2 := map_ofNat _ _
  refine ⟨P,d,?_,?_,?_⟩
  · simpa [P, Matrix.det_fin_three] using mul_ne_zero hu (mul_ne_zero hv hvu)
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [A, P, d, t, u,v, Matrix.mul_apply, Matrix.diagonal, Fin.sum_univ_three] <;> ring
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [B, P, d, t, u, v, Matrix.mul_apply, Matrix.diagonal, Fin.sum_univ_three] <;>
      cases b <;> (try simp [delta, ratio, corner, hsr, htwo, Complex.conj_I]) <;>
      (try ring_nf) <;> (try simp [Complex.I_sq])

private theorem limits (b : Bool) :
    Tendsto (A b) atTop (𝓝 0) ∧ Tendsto (B b) atTop (𝓝 (L b)) := by
  have hp : Tendsto (fun n => step n ^ 2) atTop (𝓝 0) := by simpa using step_lim.pow 2
  have hp' (c : ℂ) : Tendsto (fun n => c * step n ^ 2) atTop (𝓝 0) := by
    simpa using hp.const_mul c
  have hq : Tendsto (fun n => ratio b * step n) atTop (𝓝 0) := by
    simpa using step_lim.const_mul (ratio b)
  constructor <;> refine tendsto_pi_nhds.mpr fun i => tendsto_pi_nhds.mpr fun j => ?_
  all_goals
    fin_cases i <;> fin_cases j <;> simp [A, B, L] <;>
      first | exact step_lim | exact hp | exact hp' _ | exact hq

end OMA.S_mo_413621

open OMA.S_mo_413621 in
theorem OMA.solution : type_of% @OMA.S_mo_413621.main := by
  refine ⟨A,B,L,?_,fun b => ⟨image b, limits b⟩⟩
  intro h
  have hh := congrArg (fun X : M => (X 0 2).re) h
  change (0:ℂ).re = (1 + Complex.I).re at hh
  norm_num [Complex.add_re] at hh
