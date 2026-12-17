import OMAReductions.R_oeis_a234361_R1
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
set_option maxHeartbeats 0 in
set_option maxRecDepth 9999 in
open OMA.Auto in
theorem OMA.solution : OMA.R_oeis_a234361_R1.H1 := λ n a b => ((by decide +kernel : ∀ n ≤ 121, 7 < n → ∃ k ∈ [3, 4, 6, 68, 5, 11, 8, 25, 39, 80, 7, 16], 0 < k ∧ k < n ∧ Nat.totient k % 2 = 0 ∧ Nat.totient (n - k) % 4 = 0 ∧ 2 ^ (Nat.totient k / 2) * 3 ^ (Nat.totient (n - k) / 4) ≤ 9000000 ∧ pr (2 ^ (Nat.totient k / 2) * 3 ^ (Nat.totient (n - k) / 4) + 1) = true) n b a).elim λ k h => ⟨k, Nat.totient k / 2, Nat.totient (n - k) / 4, h.2.1, h.2.2.1, by have := h.2.2.2.1; omega, by have := h.2.2.2.2.1; omega, pr_prime _ h.2.2.2.2.2.2⟩
