import OMAReductions.R_Erdos1135_erdos_1135_R2_H1_R1_H1_R1_H1_R1_H4_R1

-- Step Erdos1135.erdos_1135.R2.H1.R1.H1.R1.H1.R1.H4.R1.H2: each subclass r (mod 16384) descends: T^[k] (2^k * x + r) = 3^t * x + T^[k] r.

open Function

def f (n : ℕ) : ℕ := if n % 2 = 0 then n / 2 else (3 * n + 1) / 2

open OMA.R_Erdos1135_erdos_1135_R2_H1_R1_H1_R1_H1_R1

theorem key {n : ℕ} (k r c v v1 : ℕ) (hn : n % 16384 = r) (hc : 2 ^ k * c = 16384 := by norm_num)
    (hTr : f^[k] r = v := by decide) (hT1 : f^[k] (2 ^ k * 1 + r) = v1 := by decide)
    (hv : v < r := by norm_num) (ha : v1 - v ≤ 2 ^ k := by norm_num) : ∃ k, f^[k] n < n := by
  obtain ⟨a, h⟩ := residue_affine f (fun _ => rfl) k r
  have hA : a = v1 - v := by have := h 1; omega
  refine ⟨k, ?_⟩
  have hn' : n = 2 ^ k * (c * (n / 16384)) + r := by rw [← mul_assoc, hc]; omega
  rw [hn', h, hA, hTr]
  exact Nat.add_lt_add_of_le_of_lt (Nat.mul_le_mul_right _ ha) hv

theorem OMA.solution : OMA.R_Erdos1135_erdos_1135_R2_H1_R1_H1_R1_H1_R1_H4_R1.H2 := by
  simp only [OMA.R_Erdos1135_erdos_1135_R2_H1_R1_H1_R1_H1_R1_H4_R1.H2]
  intro n hn hmem
  change ∃ k, f^[k] n < n
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
  rcases hmem with h | h | h | h | h | h | h | h
  exacts [key 12 1787 4 955 3142 h, key 13 3835 2 3073 9634 h, key 13 4859 2 3893 10454 h, key 12 5883 4 3142 5329 h, key 12 9979 4 5329 7516 h, key 13 12027 2 9634 16195 h, key 13 13051 2 10454 17015 h, key 12 14075 4 7516 9703 h]
