/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Order.Ring.Abs
public import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith

/-!
# Rudin–Shapiro sign blocks

The Rudin–Shapiro sign blocks `P_m, Q_m` of length `2 ^ m` (`signs`), built by concatenating
`(P_m, Q_m)` and `(P_m, -Q_m)`, and the correlation sums `blockSum` of a sequence with them.
Writing `P_m(i)` and `Q_m(i)` for the correlations of a real sequence with the two blocks,
started at `i`, the next pair is `P_{m+1}(i) = P_m(i) + Q_m(i + 2 ^ m)` and
`Q_{m+1}(i) = P_m(i) - Q_m(i + 2 ^ m)` (`blockSum_succ`). The parallelogram identity
`|a + b| ^ 2 + |a - b| ^ 2 = 2 |a| ^ 2 + 2 |b| ^ 2` therefore gives
`P_{m+1}(i) ^ 2 + Q_{m+1}(i) ^ 2 = 2 (P_m(i) ^ 2 + Q_m(i + 2 ^ m) ^ 2)`: the energy doubles for
these shifted inputs, not for the previous pair at the same start. Summing over the starts gives
the bound `sum_sq_blockSum_le`. The constructions in Mazur's Problems 8 and 88 of the Scottish
Book use these blocks.
-/

@[expose] public section

namespace MathlibExt.Analysis.RudinShapiro

open Finset

/-- **Rudin–Shapiro sign blocks.** `signs m false` and `signs m true` are the Rudin–Shapiro
sign sequences `P_m` and `Q_m` of length `2 ^ m` (read on `j < 2 ^ m`): `P_0 = Q_0 = (1)`, and
`P_{m+1}` is `P_m` followed by `Q_m`, while `Q_{m+1}` is `P_m` followed by `-Q_m`. -/
def signs : ℕ → Bool → ℕ → ℝ
  | 0, _, _ => 1
  | m + 1, b, j =>
    if j < 2 ^ m then signs m false j
    else if b then -signs m true (j - 2 ^ m) else signs m true (j - 2 ^ m)

/-- Every Rudin–Shapiro sign is `1` or `-1`. -/
theorem abs_signs (m : ℕ) (b : Bool) (j : ℕ) : |signs m b j| = 1 := by
  induction m generalizing b j with
  | zero => simp [signs]
  | succ m ih => cases b <;> simp [signs, apply_ite abs, ih]

/-- The correlation `∑_{j < 2 ^ m} s_j f (i + j)` of a sequence `f` with the Rudin–Shapiro sign
block `signs m b`, started at `i`. -/
noncomputable def blockSum (m : ℕ) (b : Bool) (f : ℕ → ℝ) (i : ℕ) : ℝ :=
  ∑ j ∈ range (2 ^ m), signs m b j * f (i + j)

/-- The block sums of length `2 ^ (m + 1)` split into two block sums of length `2 ^ m`, the
second one shifted by `2 ^ m`: writing `P_m(i) = blockSum m false f i` and
`Q_m(i) = blockSum m true f i`, we have `P_{m+1}(i) = P_m(i) + Q_m(i + 2 ^ m)` and
`Q_{m+1}(i) = P_m(i) - Q_m(i + 2 ^ m)`. -/
theorem blockSum_succ (m : ℕ) (b : Bool) (f : ℕ → ℝ) (i : ℕ) :
    blockSum (m + 1) b f i = blockSum m false f i +
      (if b then -blockSum m true f (i + 2 ^ m) else blockSum m true f (i + 2 ^ m)) := by
  unfold blockSum
  rw [pow_succ, Nat.mul_two, sum_range_add]
  congr 1
  · apply sum_congr rfl
    intro j hj
    simp [signs, mem_range.mp hj]
  · cases b <;> simp [signs, add_assoc, sum_neg_distrib]

/-- **Parallelogram bound for the block sums.** If `f i ^ 2 ≤ B` for every `i`, then the sum over
`i < R` of the squares of the two block sums of length `2 ^ m` is at most
`2 * 2 ^ m * (R + 2 ^ m) * B`. -/
theorem sum_sq_blockSum_le (f : ℕ → ℝ) {B : ℝ} (hf : ∀ i, f i ^ 2 ≤ B) (m R : ℕ) :
    (∑ i ∈ range R, (blockSum m false f i ^ 2 + blockSum m true f i ^ 2)) ≤
      2 * (2 : ℝ) ^ m * (R + (2 : ℝ) ^ m) * B := by
  have hB := (sq_nonneg (f 0)).trans (hf 0)
  induction m generalizing R with
  | zero =>
    simp only [blockSum, pow_zero, sum_range_one, signs, Nat.add_zero, one_mul]
    calc
      _ ≤ ∑ _ ∈ range R, (B + B) := sum_le_sum fun i _ => add_le_add (hf i) (hf i)
      _ ≤ _ := by simp; nlinarith
  | succ m ih =>
    let N := 2 ^ m
    let P := blockSum m false f
    let Q := blockSum m true f
    have hP : (∑ i ∈ range R, P i ^ 2) ≤ ∑ i ∈ range (R + N), P i ^ 2 :=
      sum_le_sum_of_subset_of_nonneg (range_mono (Nat.le_add_right R N)) (fun i _ _ => sq_nonneg _)
    have hQ : (∑ i ∈ range R, Q (i + N) ^ 2) ≤ ∑ i ∈ range (R + N), Q i ^ 2 := by
      rw [Nat.add_comm R N, sum_range_add]
      have h₀ : 0 ≤ ∑ i ∈ range N, Q i ^ 2 := sum_nonneg fun _ _ => sq_nonneg _
      simpa [Nat.add_comm] using le_add_of_nonneg_left
        (a := ∑ i ∈ range R, Q (N + i) ^ 2) h₀
    calc
      _ = 2 * ((∑ i ∈ range R, P i ^ 2) + ∑ i ∈ range R, Q (i + N) ^ 2) := by
        rw [← sum_add_distrib, mul_sum]
        apply sum_congr rfl
        intro i _
        simp [blockSum_succ, P, Q, N]
        ring
      _ ≤ 2 * ∑ i ∈ range (R + N), (P i ^ 2 + Q i ^ 2) := by
        rw [sum_add_distrib]
        linarith
      _ ≤ _ := by
        have h := ih (R + N)
        dsimp [N] at h ⊢
        push_cast at h
        rw [pow_succ]
        dsimp [P, Q]
        linarith

end MathlibExt.Analysis.RudinShapiro
