import OMAReductions.R_oeis_a230230_R1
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
theorem OMA.solution : OMA.R_oeis_a230230_R1.H1 := λ n a b => ((by decide +kernel : ∀ n ≤ 1003, 3 < n → ∃ p ∈ [5, 7, 13, 19, 23, 41, 47, 59, 67, 79, 83, 101, 107, 109, 131, 137, 151, 157, 163, 191, 199, 223, 313, 317, 331, 439, 487, 503, 599, 647, 937], p ≤ 2 * n ∧ pr p = true ∧ pr (2 * n - p) = true ∧ pr (3 * p - 10) = true ∧ pr (3 * (2 * n - p) + 10) = true) n b a).elim λ p h => ⟨p, 2 * n - p, by omega, pr_prime _ h.2.2.1, pr_prime _ h.2.2.2.1, pr_prime _ h.2.2.2.2.1, pr_prime _ h.2.2.2.2.2⟩
