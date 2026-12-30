/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # A uniform sign bound for the inverse of a perturbed scalar matrix -/

public section

open scoped Real

namespace Matrix.IsHermitian

/-- Let $A$ be a real symmetric $n$ by $n$ matrix with $n>0$ and let $m>0$.
Suppose every eigenvalue of $A$ is at least $0.9m$ and the Euclidean operator norm
of $A-mI$ is at most $m/(4\sqrt n)$. For every vector $y$ with entries in $\{-1,1\}$,
each coordinate satisfies $y_i(A^{-1}y)_i\ge 1/(2m)$.

Source: V. Muthukumar, A. Narang, V. Subramanian, M. Belkin, D. Hsu, and A. Sahai,
*Classification vs regression in overparameterized regimes: Does the loss function matter?*,
Journal of Machine Learning Research 22(222) (2021), published version
https://jmlr.org/papers/v22/20-603.html, Appendix C.1, pp. 36–37, equations (30)–(31) and the
subsequent coordinate estimate (not read; unverified). -/
theorem sign_mul_inv_mulVec_ge {n : ℕ} [NeZero n] {m : ℝ} (hm : 0 < m)
    {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.IsHermitian)
    (he : ∀ j, 9 / 10 * m ≤ hA.eigenvalues j)
    (hop : ‖toEuclideanCLM (𝕜 := ℝ) (n := Fin n) (A - m • 1)‖ ≤ m / (4 * √(n : ℝ)))
    (y : EuclideanSpace ℝ (Fin n)) (hy : ∀ j, y j = 1 ∨ y j = -1) (i : Fin n) :
    1 / (2 * m) ≤ y i * (A⁻¹ *ᵥ y.ofLp) i := by
  have hpos := hA.posDef_iff_eigenvalues_pos.mpr fun j => by linarith [he j]
  have hdet := (isUnit_iff_isUnit_det A).mp hpos.isUnit
  let x : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 (A⁻¹ *ᵥ y.ofLp)
  have hres : toEuclideanCLM (𝕜 := ℝ) (n := Fin n) (A - m • 1) x = y - m • x := by
    ext j
    change ((A - m • 1) *ᵥ A⁻¹ *ᵥ y.ofLp) j = y j - m * (A⁻¹ *ᵥ y.ofLp) j
    rw [sub_mulVec, smul_mulVec, one_mulVec, mulVec_mulVec, mul_nonsing_inv _ hdet, one_mulVec]
    rfl
  have hs : 1 ≤ √(n : ℝ) := Real.one_le_sqrt.mpr (by exact_mod_cast NeZero.pos n)
  have hnorm : ‖y‖ = √(n : ℝ) := by
    rw [EuclideanSpace.norm_eq]
    have hsq (j) : ‖y j‖ ^ 2 = 1 := by rcases hy j with h | h <;> simp [h]
    simp only [hsq, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
  have herr : ‖y - m • x‖ ≤ m / (4 * √(n : ℝ)) * ‖x‖ := by
    rw [← hres]
    exact (ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul_of_nonneg_right hop (norm_nonneg x))
  rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)] at herr
  have htri := norm_sub_norm_le (m • x) y
  rw [norm_sub_rev, norm_smul, Real.norm_eq_abs, abs_of_pos hm, hnorm] at htri
  have half : ‖y - m • x‖ ≤ 1 / 2 := by
    by_contra! h
    nlinarith only [herr, htri, hs, h, mul_nonneg (sub_nonneg.mpr hs) (sub_nonneg.mpr h.le)]
  have hi := (PiLp.norm_apply_le (y - m • x) i).trans half
  change ‖y i - m * (A⁻¹ *ᵥ y.ofLp) i‖ ≤ 1 / 2 at hi
  rw [Real.norm_eq_abs, abs_le] at hi
  rw [div_le_iff₀ (by positivity)]
  rcases hy i with h | h <;> rw [h] at hi ⊢ <;> nlinarith only [hi.1, hi.2]

end Matrix.IsHermitian
