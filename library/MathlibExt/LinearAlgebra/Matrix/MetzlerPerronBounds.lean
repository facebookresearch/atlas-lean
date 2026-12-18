/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.Matrix.Mul
public import Mathlib.LinearAlgebra.Matrix.Diagonal
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-!
# Lower bounds for the Perron root of a Metzler matrix

A real square matrix `W` is Metzler when its off-diagonal entries are nonnegative. When it is also
irreducible, `MathlibExt.LinearAlgebra.Matrix.MetzlerPerron` gives its Perron root, an eigenvalue
`r` with left and right eigenvectors with positive entries. This file bounds such an eigenvalue
from below.

## Main results

* `diag_le_of_vecMul_eq_smul`: if `W` is Metzler and `uᵀ W = r uᵀ` for some `u` with positive
  entries, every diagonal entry of `W` is at most `r`.
* `sum_mul_le_mul_sum_of_mulVec_eq_smul`: let `Q` be Metzler with zero row sums (the generator of
  a continuous-time Markov chain) and let `s ≥ 0` satisfy `sᵀ Q = 0` (a stationary measure). If
  `(diag(d) + Q) v = r v` for some `v` with positive entries, then
  `∑ i, s i * d i ≤ r * ∑ i, s i`: the eigenvalue is at least the `s`-average of `d`.

## Implementation notes

* For the second bound, divide the `i`-th row of `(diag(d) + Q) v = r v` by `v i`, weight it by
  `s i` and bound each off-diagonal ratio by `v j / v i - 1 ≥ log v j - log v i`; the logarithms
  cancel because `sᵀ Q = 0` and the rows of `Q` sum to zero.
* Neither bound assumes irreducibility: they hold for any eigenvalue with a positive left
  (respectively right) eigenvector.
-/

@[expose] public section

open Finset
open scoped Matrix

namespace MetaMathlibExt.Matrix

variable {ι : Type*} [Fintype ι]

/-- **Diagonal entries are at most the Perron root.** Let $W$ be a real square matrix on a finite
index type whose off-diagonal entries are nonnegative, let $u$ be a vector with positive entries
and let $r$ be a real number with $u^{T} W = r\,u^{T}$. Then $W_{kk} \le r$ for every index $k$.

Source: derived here. -/
theorem diag_le_of_vecMul_eq_smul {W : Matrix ι ι ℝ} (hW : ∀ i j, i ≠ j → 0 ≤ W i j) {r : ℝ}
    {u : ι → ℝ} (hu : ∀ i, 0 < u i) (huW : u ᵥ* W = r • u) (k : ι) : W k k ≤ r := by
  -- Compare the `k`-th entry of `uᵀ W` with its diagonal term.
  classical
  have hk := congrFun huW k
  simp only [Matrix.vecMul, dotProduct, Pi.smul_apply, smul_eq_mul] at hk
  have hrest : u k * W k k ≤ ∑ i, u i * W i k := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ k), le_add_iff_nonneg_right]
    exact Finset.sum_nonneg fun i hi =>
      mul_nonneg (hu i).le (hW i k (Finset.ne_of_mem_erase hi))
  have hpos := hu k
  nlinarith

/-- **A stationary average bounds the Perron root below.** Let $Q$ be a real square matrix on a
finite index type whose off-diagonal entries are nonnegative and whose rows sum to zero, let
$s$ be a vector with nonnegative entries and $s^{T} Q = 0$, and let $d$ be a real vector. If
$(\mathrm{diag}(d) + Q)\,v = r\,v$ for some real number $r$ and some vector $v$ with positive
entries, then $\sum_i s_i d_i \le r \sum_i s_i$.

Source: derived here. -/
theorem sum_mul_le_mul_sum_of_mulVec_eq_smul [DecidableEq ι] {Q : Matrix ι ι ℝ}
    (hQ : ∀ i j, i ≠ j → 0 ≤ Q i j) (hrow : ∀ i, ∑ j, Q i j = 0) {s : ι → ℝ}
    (hs : ∀ i, 0 ≤ s i) (hsQ : s ᵥ* Q = 0) (d : ι → ℝ) {r : ℝ} {v : ι → ℝ}
    (hv : ∀ i, 0 < v i) (hdv : (Matrix.diagonal d + Q) *ᵥ v = r • v) :
    ∑ i, s i * d i ≤ r * ∑ i, s i := by
  -- Weight the rows of the eigenvalue equation by `s` and use `x - 1 ≥ log x`.
  -- each row of the eigenvalue equation, divided by `v i`
  have hrowEq : ∀ i, r = d i + ∑ j, Q i j * (v j / v i) := by
    intro i
    have h := congrFun hdv i
    simp only [Matrix.add_mulVec, Pi.add_apply, Matrix.mulVec_diagonal, Pi.smul_apply,
      smul_eq_mul] at h
    have hvi := (hv i).ne'
    have : ∑ j, Q i j * (v j / v i) = (Q *ᵥ v) i / v i := by
      simp only [Matrix.mulVec, dotProduct]
      rw [Finset.sum_div]
      exact Finset.sum_congr rfl fun j _ => by ring
    rw [this]
    field_simp
    linarith
  -- `x - 1 ≥ log x` on each off-diagonal term
  have hlog : ∀ i, ∑ j, Q i j * Real.log (v j) ≤ ∑ j, Q i j * (v j / v i) := by
    intro i
    have hsplit : ∑ j, Q i j * (v j / v i) - ∑ j, Q i j * Real.log (v j) =
        ∑ j, Q i j * (v j / v i - 1 - (Real.log (v j) - Real.log (v i))) +
          (∑ j, Q i j) * (1 - Real.log (v i)) := by
      rw [Finset.sum_mul, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun j _ => by ring
    have hnonneg : 0 ≤ ∑ j, Q i j * (v j / v i - 1 - (Real.log (v j) - Real.log (v i))) := by
      refine Finset.sum_nonneg fun j _ => ?_
      by_cases hj : j = i
      · subst hj
        simp [div_self (hv j).ne']
      · have hl := Real.log_le_sub_one_of_pos (div_pos (hv j) (hv i))
        rw [Real.log_div (hv j).ne' (hv i).ne'] at hl
        exact mul_nonneg (hQ i j (Ne.symm hj)) (by linarith)
    rw [hrow i, zero_mul, add_zero] at hsplit
    linarith
  -- the stationary weighting kills the logarithmic terms
  have hstat : ∑ i, s i * ∑ j, Q i j * Real.log (v j) = 0 := by
    calc ∑ i, s i * ∑ j, Q i j * Real.log (v j)
        = ∑ j, (∑ i, s i * Q i j) * Real.log (v j) := by
          simp only [Finset.mul_sum, Finset.sum_mul]
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => by ring
      _ = 0 := Finset.sum_eq_zero fun j _ => by
          have := congrFun hsQ j
          simp only [Matrix.vecMul, dotProduct, Pi.zero_apply] at this
          rw [this, zero_mul]
  calc ∑ i, s i * d i
      = ∑ i, s i * d i + ∑ i, s i * ∑ j, Q i j * Real.log (v j) := by rw [hstat, add_zero]
    _ ≤ ∑ i, s i * d i + ∑ i, s i * ∑ j, Q i j * (v j / v i) :=
        add_le_add le_rfl (Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hlog i) (hs i))
    _ = ∑ i, s i * r := by
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun i _ => by rw [hrowEq i]; ring
    _ = r * ∑ i, s i := by rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by ring

end MetaMathlibExt.Matrix
