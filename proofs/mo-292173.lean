import OMAStatements.S_mo_292173
import Mathlib
open Finset (sum_congr)
open LinearMap (coe_comp coe_proj coe_single proj single trace)
open Function

namespace OMA.P292173

lemma trace_pi_eq {ι F : Type*} [Field F] [Fintype ι] [DecidableEq ι] {V : ι → Type*}
    [∀ i, AddCommGroup (V i)] [∀ i, Module F (V i)] [∀ i, FiniteDimensional F (V i)]
    (T : Module.End F (∀ i, V i)) :
    trace F (∀ i, V i) T =
      ∑ i, trace F (V i) ((proj i) ∘ₗ T ∘ₗ (single F V i)) := by
  have hT' : T = ∑ i, (T ∘ₗ single F V i) ∘ₗ proj i := by
    apply LinearMap.ext
    intro x
    rw [LinearMap.sum_apply]
    simp only [LinearMap.comp_apply, coe_proj, Function.eval, coe_single]
    rw [← map_sum, Finset.univ_sum_single]
  conv_lhs => rw [hT']
  rw [map_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [LinearMap.trace_comp_comm']

lemma aux {X F : Type*} [Field F] [DecidableEq X] {V : X → Type*}
    [∀ x, AddCommGroup (V x)] [∀ x, Module F (V x)]
    (x y : X) (hy : y = x) (φ : V y →ₗ[F] V x) (v : V x) :
    φ (Pi.single x v y) =
      (φ.comp (cast (congrArg (fun y' => V x →ₗ[F] V y') hy.symm) LinearMap.id)) v := by
  subst hy
  simp

end OMA.P292173

open OMA.P292173 in
theorem OMA.solution : type_of% @OMA.S_mo_292173.main := by
  intro F G X _ _ _ _ _ V _ _ _ g stalk T hT
  rw [trace_pi_eq]
  refine sum_congr rfl fun x _ => ?_
  split_ifs with hx
  · congr 1
    ext v
    simp only [coe_comp, comp_apply, coe_single, coe_proj,
      Function.eval, hT]
    exact aux x (g⁻¹ • x) hx (stalk x) v
  · have h0 : (proj x) ∘ₗ T ∘ₗ (single F V x) = 0 := by
      ext v
      simp [hT, Pi.single_eq_of_ne hx]
    rw [h0, map_zero]
