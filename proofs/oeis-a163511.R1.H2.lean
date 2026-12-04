import OMAReductions.R_oeis_a163511_R1
import Mathlib.FieldTheory.Finite.Basic

/-!
# Modular obstructions to simultaneous perfect powers in A163511

The two binary moves preserve a shared orbit index modulo all the chosen prime
factors of a Mersenne number. Fermat's little theorem excludes every residue
in that orbit. The computation checks all indices for each listed exponent.

The project discussion in note #1208032 independently describes this same
obstruction. The certificate sets below were recomputed for this proof.
-/

-- uses note #1208032


open Relation

/-- A shared orbit index works for every modulus satisfying the same root-of-unity relation. -/
private lemma binary_orbit {p u : ℕ}
    (h : ReflTransGen (fun a b : ℕ => b = 2 * a + 1 ∨ b = 2 ^ p * a) (2 ^ (p - 1)) u) :
    ∃ j : ℕ, ∀ q : ℕ, (2 : ZMod q) ^ p = 1 →
      (u : ZMod q) + 1 = ((2 : ZMod q) ^ (p - 1) + 1) * 2 ^ j := by
  induction h with
  | refl => exact ⟨0, by simp⟩
  | @tail a b _ hab ih =>
    obtain ⟨j, hj⟩ := ih
    rcases hab with rfl | rfl
    · refine ⟨j+1, fun q hq => ?_⟩
      push_cast
      rw [pow_succ]
      linear_combination 2 * hj q hq
    · refine ⟨j, fun q hq => ?_⟩
      simpa [hq] using hj q hq

/-- Binary exponentiation uses only logarithmically many modular multiplications. -/
private def fastPower {q : ℕ} (x : ZMod q) (n : ℕ) : ZMod q :=
  if n = 0 then 1 else
    let y := fastPower x (n / 2)
    if n % 2 = 0 then y * y else y * y * x
termination_by n
decreasing_by omega

private theorem fastPower_eq {q : ℕ} (x : ZMod q) (n : ℕ) : fastPower x n = x ^ n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    rw [fastPower]
    split
    · subst n; simp
    · dsimp only
      rw [ih (n / 2) (by omega), ← pow_add]
      split
      · congr 1; omega
      · rw [← pow_succ]; congr 1; omega

private def obstructs (p j q : ℕ) : Prop :=
  let z := (fastPower (2 : ZMod q) (p - 1) + 1) * fastPower 2 j - 1
  fastPower (2 : ZMod q) p = 1 ∧ p * ((q-1)/p) = q-1 ∧ z ≠ 0 ∧ fastPower z ((q-1)/p) ≠ 1

private instance (p j q : ℕ) : Decidable (obstructs p j q) := by unfold obstructs; infer_instance

private theorem binary_obstruction (p : ℕ) (hp : 0 < p) (qs : List ℕ)
    (prime : ∀ q ∈ qs, Nat.Prime q)
    (cert : ∀ j : Fin p, qs.any (fun q => decide (obstructs p j q)) = true)
    (n : ℕ) : ¬ ReflTransGen (fun a b : ℕ => b = 2*a+1 ∨ b = 2^p*a) (2^(p-1)) (n^p) := by
  intro h
  obtain ⟨j, hj⟩ := binary_orbit h
  obtain ⟨q, hmem, hq⟩ := List.any_eq_true.mp (cert ⟨j % p, Nat.mod_lt _ hp⟩)
  have : Fact (Nat.Prime q) := ⟨prime q hmem⟩
  have obs := of_decide_eq_true hq
  simp only [obstructs, fastPower_eq] at obs
  obtain ⟨root, hexp, hnz, hnot⟩ := obs
  have periodic : (2 : ZMod q)^j = 2^(j%p) := calc
    _ = (2 : ZMod q) ^ (j % p + p * (j / p)) := by rw [Nat.mod_add_div]
    _ = _ := by rw [pow_add, pow_mul, root, one_pow, mul_one]
  have hj' := hj q root
  rw [Nat.cast_pow, periodic] at hj'
  have hz : ((2 : ZMod q)^(p-1)+1) * 2^(j%p) - 1 = (n : ZMod q)^p := by linear_combination -hj'
  change ((2 : ZMod q)^(p-1)+1) * 2^(j%p) - 1 ≠ 0 at hnz
  rw [hz] at hnz hnot
  have hnon : (n : ZMod q) ≠ 0 := fun he => hnz (by rw [he, zero_pow hp.ne'])
  exact hnot (by rw [← pow_mul, hexp]; exact ZMod.pow_card_sub_one_eq_one hnon)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
theorem OMA.solution : OMA.R_oeis_a163511_R1.H2 := by
  intro n p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · apply binary_obstruction 2 (by decide) [3]
    · intro q h
      simp only [List.mem_cons, List.not_mem_nil, or_false] at h
      subst q
      norm_num
    · decide +kernel
  · apply binary_obstruction 3 (by decide) [7]
    · intro q h
      simp only [List.mem_cons, List.not_mem_nil, or_false] at h
      subst q
      norm_num
    · decide +kernel
  · apply binary_obstruction 7 (by decide) [127]
    · intro q h
      simp only [List.mem_cons, List.not_mem_nil, or_false] at h
      subst q
      norm_num
    · decide +kernel
  · apply binary_obstruction 11 (by decide) [23, 89]
    · intro q h
      simp only [List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with rfl | rfl <;> norm_num
    · decide +kernel
  · apply binary_obstruction 19 (by decide) [524287]
    · intro q h
      simp only [List.mem_cons, List.not_mem_nil, or_false] at h
      subst q
      norm_num
    · decide +kernel
  · apply binary_obstruction 23 (by decide) [178481]
    · intro q h
      simp only [List.mem_cons, List.not_mem_nil, or_false] at h
      subst q
      norm_num
    · decide +kernel
  · apply binary_obstruction 29 (by decide) [2089]
    · intro q h
      simp only [List.mem_cons, List.not_mem_nil, or_false] at h
      subst q
      norm_num
    · decide +kernel
  · apply binary_obstruction 37 (by decide) [616318177]
    · intro q h
      simp only [List.mem_cons, List.not_mem_nil, or_false] at h
      subst q
      norm_num
    · decide +kernel
  · apply binary_obstruction 41 (by decide) [13367, 164511353]
    · intro q h
      simp only [List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with rfl | rfl <;> norm_num
    · decide +kernel
  · apply binary_obstruction 43 (by decide) [9719]
    · intro q h
      simp only [List.mem_cons, List.not_mem_nil, or_false] at h
      subst q
      norm_num
    · decide +kernel
