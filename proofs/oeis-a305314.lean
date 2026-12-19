import OMAStatements.S_oeis_a305314
open Nat (fib)

theorem OMA.solution : type_of% @OMA.S_oeis_a305314.main := by
  intro n
  refine ⟨?_, Nat.fib_mono (by omega), ?_⟩
  · simpa using (Nat.fib_mono (show 1 ≤ 2 * n + 1 by omega))
  · simp only [one_pow, mul_one]
    induction n with
    | zero => decide
    | succ n ih =>
      have hr (k : ℕ) : fib (k + 4) + fib k = 3 * fib (k + 2) := by
        have h₀ : fib (k + 2) = fib k + fib (k + 1) := Nat.fib_add_two
        have h₁ : fib (k + 3) = fib (k + 1) + fib (k + 2) :=
          @Nat.fib_add_two (k + 1)
        have h₂ : fib (k + 4) = fib (k + 2) + fib (k + 3) :=
          @Nat.fib_add_two (k + 2)
        omega
      have h := hr (2 * n + 1)
      rw [show 2 * (n + 1) + 1 = 2 * n + 3 by omega,
          show 2 * (n + 1) + 3 = 2 * n + 1 + 4 by omega]
      change fib (2 * n + 1 + 4) + fib (2 * n + 1) = 3 * fib (2 * n + 3) at h
      zify at h ih ⊢
      linear_combination ih +
        ((fib (2 * n + 1 + 4) : ℤ) - (fib (2 * n + 1) : ℤ)) * h
