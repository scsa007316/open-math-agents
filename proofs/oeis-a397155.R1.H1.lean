import OMAReductions.R_oeis_a397155_R1
import Mathlib

namespace OMA.Auto

def pl (x : ℕ) : ℕ → ℕ → Bool
  | 0, _ => false
  | f + 1, d => x < d * d || x % d != 0 && pl x f (d + 1)
theorem pl_sound (x : ℕ) : ∀ f d, pl x f d → ∀ m, d ≤ m → m * m ≤ x → x % m ≠ 0 := by
  intro f
  induction f with
  | zero => simp [pl]
  | succ f ih =>
    intro d h m hm hmx
    simp only [pl, Bool.or_eq_true, decide_eq_true_eq, Bool.and_eq_true, bne_iff_ne] at h
    rcases h with h | ⟨h1, h2⟩
    · nlinarith [Nat.mul_le_mul hm hm]
    · rcases hm.eq_or_lt with rfl | hlt
      · exact h1
      · exact ih _ h2 m hlt hmx
instance (priority := high) decPrime : DecidablePred Nat.Prime := fun x =>
  if h : 1 < x ∧ pl x x 2 then isTrue (by
    by_contra hp
    exact pl_sound x _ _ h.2 _ (Nat.minFac_prime (by omega)).two_le
      (by nlinarith [Nat.minFac_sq_le_self (by omega) hp]) (Nat.mod_eq_zero_of_dvd x.minFac_dvd))
  else inferInstance

def goW (P : ℕ → ℕ → Bool) (B : ℕ) : ℕ → ℕ → ℕ → Bool
  | 0, _, _ => true
  | c + 1, N, n => P n (N % B) && goW P B c (N / B) (n + 1)

theorem goWS (P : ℕ → ℕ → Bool) (B : ℕ) : ∀ c N n, goW P B c N n = true → ∀ i < c, ∃ e, P (n + i) e = true := by
  intro c
  induction c with
  | zero => intro _ _ i hi; omega
  | succ c ih =>
    intro N n h i hi
    simp only [goW, Bool.and_eq_true] at h
    rcases i with _ | i
    · exact ⟨_, h.1⟩
    · rw [show n + (i + 1) = n + 1 + i by omega]; exact ih _ _ h.2 i (by omega)

def P (n e : ℕ) : Bool := decide (¬ ((1 < n) ∧ (n ≤ 250))) || decide (((e % 12 : ℕ)).Prime ∧ ((e / 12 % 158 : ℕ)).Prime ∧ (n ^ 3 - ((e % 12 : ℕ)) * ((e / 12 % 158 : ℕ))).Prime ∧ n ^ 3 = ((e % 12 : ℕ)) * ((e / 12 % 158 : ℕ)) + (n ^ 3 - ((e % 12 : ℕ)) * ((e / 12 % 158 : ℕ))))

set_option maxRecDepth 100000 in
theorem hgo : goW P 1896 249 69889113322715587130336475276962485540268498590880251537774546070317262870902201773066639788894332220538026250814996676950716074617549621782364509233132946097867579806090178630736783536973495463572797811203503145779154804676336642744136534246396827382451911867328575047663376006456104055901999199740666158532889660536972079064749504731351120524230375460880318209501475558927109655393396097931154624384547205080837542598422489119873306043116630007672154236806922050917323114124090390909487132698869561831350911059627434892144509656785464582282348234614829308869841916331664135095173759758243931328864712840597198207159904980101133593033187769171872474809151555382342238727597074062954011701236934360029446480798148545534532188002377897110566358289735492055240281187606182757206901561126226703265134325380351165494838 2 = true := by
  decide +kernel

end OMA.Auto

open OMA.Auto in
theorem OMA.solution : OMA.R_oeis_a397155_R1.H1 := by
  intro n h0_ h1_
  obtain ⟨e, he⟩ : ∃ e, P n e = true := by
    have := goWS _ _ _ _ _ hgo (n - 2) (by omega)
    rwa [show 2 + (n - 2) = n by omega] at this
  simp only [P, Bool.or_eq_true, decide_eq_true_eq] at he
  rcases he with he | he
  · exact absurd ⟨h0_, h1_⟩ he
  · exact ⟨_, _, _, he⟩
