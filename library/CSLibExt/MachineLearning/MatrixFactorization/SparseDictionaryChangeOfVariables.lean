/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Basic
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.Order.Filter.Extr

/-!
# Change of variables to coefficient coordinates in ER-SpUD

For an invertible real matrix $A$, a real matrix $X$ and $Y = AX$, the substitution $z = A^\top w$
maps the affine hyperplane $\{w : r^\top w = 1\}$ bijectively onto $\{z : b^\top z = 1\}$ with
$b = A^{-1} r$, satisfies $w^\top Y = z^\top X$, and so carries the minimizers of $\|w^\top Y\|_1$
on the first hyperplane to the minimizers of $\|z^\top X\|_1$ on the second
(`Cslib.MachineLearning.MatrixFactorization.bijOn_transpose_mulVec_and_isMinOn_iff`). This is the
change of variables to coefficient coordinates in the analysis of ER-SpUD.

## References

* [D. A. Spielman, H. Wang and J. Wright, *Exact Recovery of Sparsely-Used Dictionaries*
  (published proceedings version, Sections 5–5.1, equations (1)–(2), p. 37.5)][spielman2012exact]
  (not read; unverified).
-/

public section

namespace Cslib.MachineLearning.MatrixFactorization

open Matrix

/-- **Change of variables to coefficient coordinates in ER-SpUD.** Let $n$ and $p$ be positive
integers, let $A$ be an invertible real $n \times n$ matrix, let $X$ be a real $n \times p$ matrix,
and set $Y = AX$. For a nonzero $r \in \mathbb{R}^n$ put $b = A^{-1} r$, and write $\|u\|_1$ for
the sum of the absolute values of the entries of a vector $u$. Then:

1. the map $w \mapsto z = A^\top w$ is a bijection from $\{w \in \mathbb{R}^n : r^\top w = 1\}$ to
   $\{z \in \mathbb{R}^n : b^\top z = 1\}$;
2. $w^\top Y = z^\top X$ for every $w \in \mathbb{R}^n$ and $z = A^\top w$;
3. a vector $w$ minimizes $\|w^\top Y\|_1$ on the first set if and only if $z = A^\top w$ minimizes
   $\|z^\top X\|_1$ on the second, in the sense of `IsMinOn`: no point of the set gives a smaller
   value (the point itself need not lie in the set).

The hypotheses $n \ge 1$, $p \ge 1$ and $r \ne 0$ are the page's. The proof does not use them: the
three statements hold for all sizes, and for $r = 0$ both sets are empty.

Source: [D. A. Spielman, H. Wang and J. Wright, *Exact Recovery of Sparsely-Used Dictionaries*
(published proceedings version, Sections 5–5.1, equations (1)–(2), p. 37.5)][spielman2012exact]
(not read; unverified). -/
theorem bijOn_transpose_mulVec_and_isMinOn_iff {n p : ℕ} (_hn : 0 < n) (_hp : 0 < p)
    (A : Matrix (Fin n) (Fin n) ℝ) (hA : IsUnit A.det) (X : Matrix (Fin n) (Fin p) ℝ)
    (r : Fin n → ℝ) (_hr : r ≠ 0) :
    Set.BijOn (fun w => Aᵀ *ᵥ w) {w | r ⬝ᵥ w = 1} {z | (A⁻¹ *ᵥ r) ⬝ᵥ z = 1} ∧
      (∀ w : Fin n → ℝ, w ᵥ* (A * X) = (Aᵀ *ᵥ w) ᵥ* X) ∧
      ∀ w : Fin n → ℝ,
        IsMinOn (fun w => ∑ j, |(w ᵥ* (A * X)) j|) {w | r ⬝ᵥ w = 1} w ↔
          IsMinOn (fun z => ∑ j, |(z ᵥ* X) j|) {z | (A⁻¹ *ᵥ r) ⬝ᵥ z = 1} (Aᵀ *ᵥ w) := by
  -- `b ⬝ᵥ Aᵀ w = r ⬝ᵥ w` for every `w`, where `b = A⁻¹ r`
  have key : ∀ w : Fin n → ℝ, (A⁻¹ *ᵥ r) ⬝ᵥ (Aᵀ *ᵥ w) = r ⬝ᵥ w := fun w => by
    rw [dotProduct_mulVec, vecMul_transpose, mulVec_mulVec, mul_nonsing_inv A hA, one_mulVec]
  -- `(A⁻¹)ᵀ` inverts `Aᵀ` on both sides
  have hl : ∀ w : Fin n → ℝ, (A⁻¹)ᵀ *ᵥ (Aᵀ *ᵥ w) = w := fun w => by
    rw [mulVec_mulVec, ← transpose_mul, mul_nonsing_inv A hA, transpose_one, one_mulVec]
  have hr : ∀ z : Fin n → ℝ, Aᵀ *ᵥ ((A⁻¹)ᵀ *ᵥ z) = z := fun z => by
    rw [mulVec_mulVec, ← transpose_mul, nonsing_inv_mul A hA, transpose_one, one_mulVec]
  have hY : ∀ w : Fin n → ℝ, w ᵥ* (A * X) = (Aᵀ *ᵥ w) ᵥ* X := fun w => by
    rw [← vecMul_vecMul, mulVec_transpose]
  have hbij : Set.BijOn (fun w => Aᵀ *ᵥ w) {w | r ⬝ᵥ w = 1} {z | (A⁻¹ *ᵥ r) ⬝ᵥ z = 1} := by
    refine ⟨fun w hw => ?_, fun w₁ _ w₂ _ h => ?_, fun z hz => ⟨(A⁻¹)ᵀ *ᵥ z, ?_, hr z⟩⟩
    · simp only [Set.mem_ofPred_eq] at hw ⊢
      rw [key, hw]
    · simpa only [hl] using congrArg (fun v => (A⁻¹)ᵀ *ᵥ v) h
    · simp only [Set.mem_ofPred_eq] at hz ⊢
      rw [← key, hr, hz]
  refine ⟨hbij, hY, fun w => ?_⟩
  simp only [isMinOn_iff, hY]
  constructor
  · intro h z hz
    obtain ⟨w', hw', rfl⟩ := hbij.surjOn hz
    exact h w' hw'
  · intro h w' hw'
    exact h _ (hbij.mapsTo hw')

end Cslib.MachineLearning.MatrixFactorization
