/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.Complex.HadamardProduct.PositiveRealPart

/-!
# A finite circle average

Use a grid with more points than any frequency appearing in the product.
Averaging against the square of a reversed sum selects a shifted convolution.
The total absolute weight follows from orthogonality on the same grid.
-/

noncomputable section

namespace MathlibExt.Analysis.Complex.HadamardProduct

local notation "cj" => starRingEnd ℂ

private def revSum (c : ℕ → ℂ) (n : ℕ) (z : ℂ) : ℂ :=
  ∑ i ∈ Finset.range n, c i * z⁻¹ ^ i

variable {n N : ℕ} {u : ℕ → ℂ}

private lemma grid_square_sum (c : ℕ → ℂ) (hn : n ≤ N) (hu : ∀ j, ‖u j‖ = 1)
    (ho : ∀ k l : ℕ, k < N → l < N →
      ∑ j ∈ Finset.range N, u j ^ k * (u j)⁻¹ ^ l = if k = l then (N : ℂ) else 0) :
    ∑ j ∈ Finset.range N, ‖revSum c n (u j)‖ ^ 2 =
      N * ∑ i ∈ Finset.range n, ‖c i‖ ^ 2 := by
  apply Complex.ofReal_injective
  simp only [Complex.ofReal_sum, Complex.ofReal_mul, Complex.ofReal_natCast,
    ← Complex.normSq_eq_norm_sq, ← Complex.mul_conj]
  have hconj (j : ℕ) : cj (u j)⁻¹ = u j := by
    rw [Complex.inv_eq_conj (hu j), starRingEnd_self_apply]
  simp only [revSum, map_sum, map_mul, map_pow, hconj, Finset.sum_mul]
  rw [Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i hi => ?_
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  have hi' := lt_of_lt_of_le (Finset.mem_range.mp hi) hn
  have h (l : ℕ) (hl : l ∈ Finset.range n) :
      ∑ j ∈ Finset.range N, c i * (u j)⁻¹ ^ i * (cj (c l) * u j ^ l) =
        c i * cj (c l) * (if l = i then (N : ℂ) else 0) := by
    rw [← ho l i ((Finset.mem_range.mp hl).trans_le hn) hi', Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => by ring
  rw [Finset.sum_congr rfl h, Finset.sum_eq_single_of_mem i hi]
  · simp [mul_comm]
  · exact fun l _ hl => by simp [hl]

private lemma frequency (c : ℕ → ℂ) (hn : 2 * n < N)
    (ho : ∀ k l : ℕ, k < N → l < N →
      ∑ j ∈ Finset.range N, u j ^ k * (u j)⁻¹ ^ l = if k = l then (N : ℂ) else 0)
    (k : ℕ) (hk : k ≤ n) :
    ∑ j ∈ Finset.range N, u j ^ k * (u j)⁻¹ * revSum c n (u j) ^ 2 =
      ∑ i ∈ Finset.range n, ∑ l ∈ Finset.range n,
        if k = i + l + 1 then (N : ℂ) * (c i * c l) else 0 := by
  simp only [revSum, sq, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun l hl => ?_
  have hi' := Finset.mem_range.mp hi
  have hl' := Finset.mem_range.mp hl
  rw [← zero_mul (c i * c l), ← ite_mul, ← ho k (i + l + 1) (by omega) (by omega),
    Finset.sum_mul]
  refine Finset.sum_congr rfl fun _ _ => ?_
  rw [pow_succ, pow_add]
  ring

private lemma select_coeff {a c : ℕ → ℂ} (ha : a 0 = 0)
    (hs : ∀ k : ℕ, a (k + 1) = ∑ i ∈ Finset.range (k + 1), c i * c (k - i))
    (N k : ℕ) (hk : k ≤ n) :
    (∑ i ∈ Finset.range n, ∑ l ∈ Finset.range n,
      if k = i + l + 1 then (N : ℂ) * (c i * c l) else 0) = N * a k := by
  cases k with
  | zero => simp [ha]
  | succ k =>
    rw [hs k, Finset.mul_sum]
    refine (Finset.sum_subset (Finset.range_mono hk) ?_).symm.trans ?_
    · intro i hi hi'
      have hi₀ := Finset.mem_range.not.mp hi'
      refine Finset.sum_eq_zero fun l _ => ite_eq_right (by omega)
    · refine Finset.sum_congr rfl fun i hi => ?_
      have hi' := Finset.mem_range.mp hi
      rw [Finset.sum_eq_single_of_mem (k - i) (Finset.mem_range.mpr (by omega))]
      · exact ite_eq_left (by omega)
      · exact fun l _ h => ite_eq_right (by omega)

/-- Suppose that `a` starts with zero and the remaining sequence is the
self-convolution of `c`. If the first `n` squared norms of `c` sum to at most `n`,
then pairing `a` with coefficients through degree `n` has norm at most `n * M`
whenever the corresponding polynomial has norm at most `M` on the unit circle. -/
public theorem pairing_bound {a c : ℕ → ℂ} (ha : a 0 = 0)
    (hs : ∀ k : ℕ, a (k + 1) = ∑ i ∈ Finset.range (k + 1), c i * c (k - i))
    (hm : ∑ i ∈ Finset.range n, ‖c i‖ ^ 2 ≤ (n : ℝ))
    (p : ℕ → ℂ) {M : ℝ}
    (hp : ∀ z : ℂ, ‖z‖ = 1 → ‖∑ k ∈ Finset.range (n + 1), p k * z ^ k‖ ≤ M) :
    ‖∑ k ∈ Finset.range (n + 1), a k * p k‖ ≤ (n : ℝ) * M := by
  let N := 2 * n + 1
  have hN : 0 < N := Nat.succ_pos _
  obtain ⟨u, hu, ho⟩ := exists_circle_grid N hN
  let P (z : ℂ) := ∑ k ∈ Finset.range (n + 1), p k * z ^ k
  have he : ∑ j ∈ Finset.range N, P (u j) * (u j)⁻¹ * revSum c n (u j) ^ 2 =
      N * ∑ k ∈ Finset.range (n + 1), a k * p k := by
    simp only [P, Finset.sum_mul]
    rw [Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k hk => ?_
    have hk' := Nat.le_of_lt_succ (Finset.mem_range.mp hk)
    rw [← mul_assoc, ← select_coeff ha hs N k hk', ← frequency c (Nat.lt_succ_self _) ho k hk',
      Finset.sum_mul]
    exact Finset.sum_congr rfl fun _ _ => by ring
  have hM := (norm_nonneg _).trans (hp 1 norm_one)
  apply le_of_mul_le_mul_left _ (show 0 < (N : ℝ) by positivity)
  rw [← Complex.norm_natCast, ← norm_mul, ← he, Complex.norm_natCast]
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ j ∈ Finset.range N, M * ‖revSum c n (u j)‖ ^ 2 := by
      refine Finset.sum_le_sum fun j _ => ?_
      rw [norm_mul, norm_mul, norm_inv, hu j, inv_one, mul_one, norm_pow]
      exact mul_le_mul_of_nonneg_right (hp _ (hu j)) (sq_nonneg _)
    _ = M * (N * ∑ i ∈ Finset.range n, ‖c i‖ ^ 2) := by
      rw [← Finset.mul_sum, grid_square_sum c (show n ≤ N by unfold N; omega) hu ho]
    _ ≤ M * (N * (n : ℝ)) := by gcongr
    _ = _ := by ring

end MathlibExt.Analysis.Complex.HadamardProduct
