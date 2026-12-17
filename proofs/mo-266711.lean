import OMAStatements.S_mo_266711
open Complex

open OMA.S_mo_266711

theorem OMA.solution : type_of% @OMA.S_mo_266711.main := by
  intro α β a c ha hc hnc
  have har := congrArg re ha
  have hai := congrArg im ha
  have hcr := congrArg re hc
  have hci := congrArg im hc
  simp only [add_re, add_im] at har hai
  simp only [mul_re, mul_im] at hcr hci
  constructor
  · intro h
    have hr := congrArg re h
    have hi := congrArg im h
    change β.re = α.re at hr
    change β.im = -α.im at hi
    rw [hr] at har
    rw [hi] at hai
    rw [hr, hi] at hcr hci
    have hnonneg : 0 ≤ c.re := by nlinarith [sq_nonneg α.re, sq_nonneg α.im]
    rcases hnc with hz | hn
    · left
      refine ⟨hz, ?_⟩
      rw [hz, zero_re] at hcr
      have hx : α.re = 0 := by nlinarith [sq_nonneg α.re, sq_nonneg α.im]
      have hy : α.im = 0 := by nlinarith [sq_nonneg α.re, sq_nonneg α.im]
      apply ext
      · simp only [zero_re]
        linarith
      · simp only [zero_im]
        linarith
    · right
      have hci0 : c.im = 0 := by linarith
      rw [normSq_apply, hci0] at hn
      have hc1 : c.re = 1 := by nlinarith
      refine ⟨?_, by linarith, ?_⟩
      · apply ext
        · simpa only [one_re] using hc1
        · simpa only [one_im] using hci0
      · rw [hc1] at hcr
        rw [← har]
        nlinarith [sq_nonneg α.im]
  · rintro (⟨hz, ha0⟩ | ⟨hz, hai0, hab⟩)
    · rw [hz] at hc
      rw [ha0] at ha
      rcases mul_eq_zero.mp hc with h | h
      · subst α
        simp_all
      · subst β
        simp_all
    · rw [hz, one_re] at hcr
      rw [hz, one_im] at hci
      have hi : β.im = -α.im := by linarith
      rw [hi] at hcr hci
      apply ext
      · change β.re = α.re
        have hprod : α.im * (β.re - α.re) = 0 := by nlinarith
        rcases mul_eq_zero.mp hprod with hy | hx
        · rw [hy] at hcr
          rw [← har] at hab
          have hd : (β.re - α.re) ^ 2 = 0 := by
            nlinarith [sq_nonneg (β.re - α.re)]
          have he := mul_self_eq_zero.mp (by simpa only [pow_two] using hd)
          linarith
        · linarith
      · exact hi
