import OMAReductions.R_oeis_a077028_R1
namespace OMA.Auto
def pl : ℕ → ℕ → ℕ → Bool
  | 0, x, d => Nat.blt x (d * d)
  | f + 1, x, d => Nat.blt x (d * d) || (Nat.blt 0 (x % d) && pl f x (d + 2))
theorem pl_sound : ∀ f x d, pl f x d = true → ∀ m, d ≤ m → m * m ≤ x → m % 2 = d % 2 → x % m ≠ 0 := by
  intro f
  induction f with
  | zero =>
    intro x d h m hm hmx _
    simp [pl] at h
    nlinarith [Nat.mul_le_mul hm hm]
  | succ f ih =>
    intro x d h m hm hmx hpar
    simp [pl] at h
    rcases h with h | ⟨h1, h2⟩
    · nlinarith [Nat.mul_le_mul hm hm]
    · obtain rfl | hlt := hm.eq_or_lt
      · omega
      · exact ih x (d + 2) h2 m (by omega) hmx (by omega)
def pr (x : ℕ) : Bool := Nat.beq x 2 || (Nat.blt 2 x && Nat.blt 0 (x % 2) && pl x x 3)
theorem pr_prime (x : ℕ) : pr x = true → x.Prime := by
  simp only [pr, Bool.or_eq_true, Nat.beq_eq, Bool.and_eq_true, Nat.blt_eq]
  rintro (rfl | ⟨⟨h1, h2⟩, h3⟩)
  · exact Nat.prime_two
  · by_contra hp
    have h4 := Nat.minFac_prime (show x ≠ 1 by omega)
    have hd := Nat.minFac_dvd x
    have hodd := h4.eq_two_or_odd.resolve_left fun h5 => by rw [h5] at hd; omega
    have := h4.two_le
    exact pl_sound _ _ _ h3 _ (by omega) (by nlinarith [Nat.minFac_sq_le_self (by omega) hp]) (by omega) (Nat.mod_eq_zero_of_dvd hd)
end OMA.Auto
open OMA.Auto in
theorem OMA.solution : OMA.R_oeis_a077028_R1.H1 := λ n a b c d e f => ((by decide +kernel : ∀ n ≤ 999, (n = 0 ∨ n = 1 ∨ n = 6 ∨ n = 30 ∨ n = 54) ∨ ∃ k ∈ [1, 2, 4, 6, 12, 15, 18, 20, 30, 42, 60, 66, 72, 78, 90, 126], k ≤ n ∧ pr (k * (n - k) + 1) = true) n f).elim (λ h => absurd h (by simp only [not_or]; exact ⟨a, b, c, d, e⟩)) (λ ⟨k, h⟩ => ⟨k, h.2.1, pr_prime _ h.2.2⟩)
