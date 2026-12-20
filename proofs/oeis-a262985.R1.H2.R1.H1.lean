import OMAReductions.R_oeis_a262985_R1_H2_R1

/-! Recover the positive preimage of a square totient in decreasing order of its
prime factors. All arithmetic is exact, including at the prime two. -/

namespace SquareTotientInversion

open OMA.R_oeis_a262985_R1_H2_R1 OMA.S_oeis_a262985

private theorem divides_value (y : ℕ) : y ∣ (y ^ 2).totient := by
  rw [square_totient]
  exact dvd_mul_right _ _

private theorem no_large_prime {u p : ℕ} (hp : p.Prime) (hu : 0 < u)
    (small : ∀ q ∈ u.primeFactors, q < p) : ¬ p ∣ (u ^ 2).totient := by
  have absent : ¬ p ∣ u := fun h => (lt_irrefl p) (small p (Nat.mem_primeFactors.mpr ⟨hp, h, hu.ne'⟩))
  rw [square_totient]
  intro h
  have ht := (hp.dvd_mul.mp h).resolve_left absent
  have productDiv := dvd_mul_of_dvd_left ht (∏ q ∈ u.primeFactors, q)
  rw [Nat.totient_mul_prod_primeFactors] at productDiv
  obtain ⟨q, inU, div⟩ := (hp.prime.dvd_finsetProd_iff _).mp ((hp.dvd_mul.mp productDiv).resolve_left absent)
  have pos := (Nat.prime_of_mem_primeFactors inU).two_le
  have le := Nat.le_of_dvd (show 0 < q - 1 by omega) div
  have := small q inU
  omega

private theorem split_value {p b u : ℕ} (hp : p.Prime) (hb : 0 < b) (cop : p.Coprime u) :
    ((p ^ b * u) ^ 2).totient = p ^ (2 * b - 1) * ((p - 1) * (u ^ 2).totient) := by
  rw [mul_pow, Nat.totient_mul (((cop.pow_left b).pow_left 2).pow_right 2),
    ← pow_mul, Nat.totient_prime_pow hp (by positivity)]
  rw [Nat.mul_comm b 2, Nat.mul_assoc]

theorem strip_inverse : H1 := by
  intro t ht
  let p := t.primeFactors.sup id
  let e := t.factorization p
  let r := t / p ^ e
  change ∀ y : ℕ, 0 < y → ((y ^ 2).totient = t ↔ Odd e ∧ (p - 1) ∣ r ∧
    ∃ u : ℕ, 0 < u ∧ (u ^ 2).totient = r / (p - 1) ∧ y = p ^ ((e + 1) / 2) * u)
  have top : p ∈ t.primeFactors := largest_mem ht
  have hp := Nat.prime_of_mem_primeFactors top
  have p_ge_two := hp.two_le
  have cap {q : ℕ} (qprime : q.Prime) (div : q ∣ t) : q ≤ p :=
    Finset.le_sup (f := id) (Nat.mem_primeFactors.mpr ⟨qprime, div, by omega⟩)
  have splitT : p ^ e * r = t := Nat.ordProj_mul_ordCompl_eq_self t p
  intro y hy
  constructor
  · intro eq
    have yDiv : y ∣ t := eq ▸ divides_value y
    have py : p ∣ y := by
      by_contra notDividing
      have excluded := no_large_prime hp hy (fun q inY => by
        have le := cap (Nat.prime_of_mem_primeFactors inY) ((Nat.dvd_of_mem_primeFactors inY).trans yDiv)
        exact lt_of_le_of_ne le (fun same => notDividing (same ▸ Nat.dvd_of_mem_primeFactors inY)))
      exact excluded (eq ▸ Nat.dvd_of_mem_primeFactors top)
    let b := y.factorization p
    let u := y / p ^ b
    have splitY : p ^ b * u = y := Nat.ordProj_mul_ordCompl_eq_self y p
    have bpos : 0 < b := hp.factorization_pos_of_dvd hy.ne' py
    have upos : 0 < u := Nat.ordCompl_pos p hy.ne'
    have uDiv : u ∣ y := Nat.ordCompl_dvd y p
    have cop : p.Coprime u := Nat.coprime_ordCompl hp hy.ne'
    have maxU : ∀ q ∈ u.primeFactors, q < p := fun q hq =>
      lt_of_le_of_ne (cap (Nat.prime_of_mem_primeFactors hq) ((Nat.dvd_of_mem_primeFactors hq).trans (uDiv.trans yDiv)))
        (fun same => (hp.coprime_iff_not_dvd.mp cop) (same ▸ Nat.dvd_of_mem_primeFactors hq))
    have unit : ¬ p ∣ (p - 1) * (u ^ 2).totient := by
      intro h
      rcases hp.dvd_mul.mp h with h | h
      · have := Nat.le_of_dvd (show 0 < p - 1 by omega) h
        omega
      · exact no_large_prime hp upos maxU h
    have value : t = p ^ (2 * b - 1) * ((p - 1) * (u ^ 2).totient) := by
      simpa only [splitY, eq] using split_value hp bpos cop
    have exp : e = 2 * b - 1 := by
      change t.factorization p = _
      rw [value, Nat.factorization_mul (pow_ne_zero _ hp.ne_zero)
        (Nat.mul_pos (by omega) (Nat.totient_pos.mpr (Nat.pow_pos upos))).ne']
      rw [Finsupp.add_apply, Nat.factorization_pow_self hp, Nat.factorization_eq_zero_of_not_dvd unit, Nat.add_zero]
    have rest : r = (p - 1) * (u ^ 2).totient := by
      apply Nat.eq_of_mul_eq_mul_left (Nat.pow_pos hp.pos (n := e))
      rw [splitT, exp]
      exact value
    refine ⟨⟨b - 1, by omega⟩, rest ▸ dvd_mul_right _ _, u, upos, ?_, ?_⟩
    · rw [rest, Nat.mul_div_cancel_left _ (by omega : 0 < p - 1)]
    · rw [show (e + 1) / 2 = b by omega]
      exact splitY.symm
  · rintro ⟨⟨j, hj⟩, div, u, hu, hval, rfl⟩
    have rform : r = (p - 1) * (u ^ 2).totient := by
      rw [hval, Nat.mul_div_cancel' div]
    have cop : p.Coprime u := hp.coprime_iff_not_dvd.mpr fun h =>
      (Nat.not_dvd_ordCompl hp (by omega : t ≠ 0)) (show p ∣ r from
        rform ▸ dvd_mul_of_dvd_right (h.trans (divides_value u)) (p - 1))
    have positive : 0 < (e + 1) / 2 := by omega
    rw [split_value hp positive cop, show 2 * ((e + 1) / 2) - 1 = e by omega, ← rform, splitT]

end SquareTotientInversion

theorem OMA.solution : OMA.R_oeis_a262985_R1_H2_R1.H1 := SquareTotientInversion.strip_inverse
