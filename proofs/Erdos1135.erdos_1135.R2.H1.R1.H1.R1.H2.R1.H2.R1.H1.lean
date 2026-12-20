import OMAReductions.R_Erdos1135_erdos_1135_R2_H1_R1_H1_R1_H2_R1_H2_R1

-- Step Erdos1135.erdos_1135.R2.H1.R1.H1.R1.H2.R1.H2.R1.H1: each subclass r (mod 16384) descends: T^[k] (2^k * x + r) = 3^t * x + T^[k] r.

open Function
def f (n : ℕ) : ℕ := if n % 2 = 0 then n / 2 else (3 * n + 1) / 2

theorem key {n : ℕ} (k r c v v1 : ℕ) (hn : n % 16384 = r) (hc : 2 ^ k * c = 16384 := by norm_num)
    (hTr : f^[k] r = v := by decide) (hT1 : f^[k] (2 ^ k * 1 + r) = v1 := by decide)
    (hv : v < r := by norm_num) (ha : v1 - v ≤ 2 ^ k := by norm_num) : ∃ k, f^[k] n < n := by
  obtain ⟨a, h⟩ := OMA.R_Erdos1135_erdos_1135_R2_H1_R1_H1_R1_H2_R1.residue_affine f (fun _ => rfl) k r
  have hA : a = v1 - v := by have := h 1; omega
  refine ⟨k, ?_⟩
  have hn' : n = 2 ^ k * (c * (n / 16384)) + r := by rw [← mul_assoc, hc]; omega
  rw [hn', h, hA, hTr]
  exact Nat.add_lt_add_of_le_of_lt (Nat.mul_le_mul_right _ ha) hv

theorem OMA.solution : OMA.R_Erdos1135_erdos_1135_R2_H1_R1_H1_R1_H2_R1_H2_R1.H1 := by
  simp only [OMA.R_Erdos1135_erdos_1135_R2_H1_R1_H1_R1_H2_R1_H2_R1.H1]
  intro n hn hmem
  change ∃ k, f^[k] n < n
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
  rcases hmem with h | h | h | h | h | h | h | h
  exacts [key 13 1071 2 859 7420 h, key 13 2095 2 1679 8240 h, key 12 3119 4 1666 3853 h, key 12 7215 4 3853 6040 h, key 13 9263 2 7420 13981 h, key 13 10287 2 8240 14801 h, key 12 11311 4 6040 8227 h, key 12 15407 4 8227 10414 h]
