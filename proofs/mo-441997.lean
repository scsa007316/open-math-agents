import OMAStatements.S_mo_441997
import Mathlib

namespace OMA.P_mo_441997

lemma relIndex_sup_normal {G : Type} [Group G] [Finite G] (M Q : Subgroup G) [Q.Normal] :
    M.relIndex (M ⊔ Q) = M.relIndex Q := by
  have h1 := Subgroup.relIndex_mul_relIndex (M ⊓ Q) M (M ⊔ Q) inf_le_left le_sup_left
  have h2 := Subgroup.relIndex_mul_relIndex (M ⊓ Q) Q (M ⊔ Q) inf_le_right le_sup_right
  rw [Subgroup.relIndex_sup_right, Subgroup.inf_relIndex_right] at h2
  have h3 : (M ⊓ Q).relIndex M = Q.relIndex M := by
    rw [inf_comm, Subgroup.inf_relIndex_right]
  rw [h3] at h1
  have hpos : 0 < Q.relIndex M :=
    Nat.pos_of_dvd_of_pos (Subgroup.relIndex_dvd_card Q M) Nat.card_pos
  rw [← h2] at h1
  rw [mul_comm (M.relIndex Q)] at h1
  exact Nat.eq_of_mul_eq_mul_left hpos h1

lemma comm_quot {G : Type} [Group G] (Q P R : Subgroup G) [Q.Normal]
    (hP : ∀ x ∈ P, ∀ y ∈ P, x * y = y * x)
    (hR : ∀ x ∈ R, ∀ y ∈ R, x * y = y * x)
    (hPR : ∀ x ∈ P, ∀ r ∈ R, x * r = r * x)
    (htop : Q ⊔ (P ⊔ R) = ⊤) (a b : G) :
    Commute (QuotientGroup.mk' Q a) (QuotientGroup.mk' Q b) := by
  set T : Set G := (Q : Set G) ∪ ((P : Set G) ∪ (R : Set G)) with hT
  have hcl : Subgroup.closure T = ⊤ := by
    rw [hT, Subgroup.closure_union, Subgroup.closure_union, Subgroup.closure_eq,
      Subgroup.closure_eq, Subgroup.closure_eq, htop]
  have gen : ∀ x ∈ T, ∀ y ∈ T,
      Commute (QuotientGroup.mk' Q x) (QuotientGroup.mk' Q y) := by
    intro x hx y hy
    have hq : ∀ z ∈ Q, QuotientGroup.mk' Q z = 1 := fun z hz =>
      (QuotientGroup.eq_one_iff z).mpr hz
    have hc : ∀ u v : G, u * v = v * u →
        Commute (QuotientGroup.mk' Q u) (QuotientGroup.mk' Q v) := by
      intro u v huv
      show _ * _ = _ * _
      rw [← map_mul, ← map_mul, huv]
    rcases hx with hx | hx | hx
    · rw [hq x hx]; exact Commute.one_left _
    · rcases hy with hy | hy | hy
      · rw [hq y hy]; exact Commute.one_right _
      · exact hc _ _ (hP x hx y hy)
      · exact hc _ _ (hPR x hx y hy)
    · rcases hy with hy | hy | hy
      · rw [hq y hy]; exact Commute.one_right _
      · exact hc _ _ (hPR y hy x hx).symm
      · exact hc _ _ (hR x hx y hy)
  have extend (x : G) (h : ∀ y ∈ T, Commute (QuotientGroup.mk' Q x) (QuotientGroup.mk' Q y))
      (y : G) : Commute (QuotientGroup.mk' Q x) (QuotientGroup.mk' Q y) := by
    have hy : y ∈ Subgroup.closure T := by rw [hcl]; trivial
    induction hy using Subgroup.closure_induction with
    | mem z hz => exact h z hz
    | one => simp
    | mul u v _ _ hu hv => simpa using hu.mul_right hv
    | inv u _ hu => simpa using hu.inv_right
  exact extend a (fun y hy => (extend y (gen y hy) a).symm) b

end OMA.P_mo_441997

theorem OMA.solution : type_of% @OMA.S_mo_441997.main := by
  intro G _ _ p q _ _ hpq _ _ _ P Q R hPcyc hQn _ _ hRcard _ htop hPR _ M₁ hlt hmax hdvd
  have hQM : (Q : Subgroup G) ≤ M₁ := by
    by_contra hn
    have hlt2 : M₁ < M₁ ⊔ (Q : Subgroup G) :=
      lt_of_le_of_ne le_sup_left (fun e => hn (e ▸ le_sup_right))
    have heq := hmax _ hlt2 (sup_le hlt.le le_sup_right)
    rw [← heq, OMA.P_mo_441997.relIndex_sup_normal] at hdvd
    have hd2 := dvd_trans hdvd (Subgroup.relIndex_dvd_card M₁ (Q : Subgroup G))
    obtain ⟨k, hk⟩ := IsPGroup.iff_card.mp Q.isPGroup'
    rw [hk] at hd2
    have := (Nat.prime_dvd_prime_iff_eq (Fact.out : p.Prime) (Fact.out : q.Prime)).mp
      ((Fact.out : p.Prime).dvd_of_dvd_pow hd2)
    exact hpq this
  have hPc : ∀ x ∈ (P : Subgroup G), ∀ y ∈ (P : Subgroup G), x * y = y * x := by
    intro x hx y hy
    have := (IsCyclic.commGroup (α := (P : Subgroup G))).mul_comm ⟨x, hx⟩ ⟨y, hy⟩
    simpa using congrArg Subtype.val this
  have hRc : ∀ x ∈ (R : Subgroup G), ∀ y ∈ (R : Subgroup G), x * y = y * x := by
    intro x hx y hy
    have hcyc : IsCyclic (R : Subgroup G) := isCyclic_of_prime_card (p := 2) hRcard
    have := (IsCyclic.commGroup (α := (R : Subgroup G))).mul_comm ⟨x, hx⟩ ⟨y, hy⟩
    simpa using congrArg Subtype.val this
  refine ⟨fun n hn g => ?_⟩
  have hc := OMA.P_mo_441997.comm_quot (Q : Subgroup G) P R hPc hRc hPR htop g n
  have hmem : g * n * g⁻¹ * n⁻¹ ∈ (Q : Subgroup G) := by
    rw [← QuotientGroup.eq_one_iff]
    change QuotientGroup.mk' (Q : Subgroup G) (g * n * g⁻¹ * n⁻¹) = 1
    rw [map_mul, map_mul, map_mul, map_inv, map_inv, hc.eq]
    group
  simpa using M₁.mul_mem (hQM hmem) hn
