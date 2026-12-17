import OMAStatements.S_mo_294644
open Polynomial

open OMA.S_mo_294644

theorem OMA.solution : type_of% @OMA.S_mo_294644.main := by
  constructor
  · intro r D a lam k
    simp [finset_sum_coeff, coeff_C_mul, coeff_X_add_one_pow]
  · intro h
    obtain ⟨b, hb⟩ := h (fun _ => 1)
    obtain ⟨N, hN⟩ := hb 0
    have e := hN (N + b 0 + 1) (by omega)
    simp [finset_sum_coeff, coeff_X_add_one_pow] at e
    omega
