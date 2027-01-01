/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.MachineLearning.LinearBandit.SelfNormalized
import MathlibExt.LinearAlgebra.Matrix.PosDef.DiagonalComparison
import Mathlib.Algebra.Order.Star.Real

/-!
# One step of the norm of a noise sum in the inverse Gram matrix

A learner that estimates a linear model by regularized least squares keeps the Gram matrix
$Z = \Lambda + \sum_{s < t} x_s x_s^{\mathsf T}$ of its actions and the sum
$u = \sum_{s < t} \eta_s x_s$ of its actions weighted by the noise terms. The error of its estimate
is controlled by the norm $\lVert u \rVert_{Z^{-1}}^2 = u^{\mathsf T} Z^{-1} u$. When the action
$x$ is played with noise $\eta$, the pair $(Z, u)$ becomes $(Z + xx^{\mathsf T}, u + \eta x)$. How
does the norm change?

With $\omega^2 = x^{\mathsf T} Z^{-1} x$ and $c = x^{\mathsf T} Z^{-1} u$, the formula of Sherman
and Morrison for quadratic forms (`quadratic_add_vecMulVec`, from the module of the self-normalized
bound) gives the exact change:

$$
\lVert u + \eta x \rVert_{(Z + xx^{\mathsf T})^{-1}}^2
  = \lVert u \rVert_{Z^{-1}}^2 + \frac{2\eta c + \eta^2 \omega^2 - c^2}{1 + \omega^2}.
$$

The module derives from it the bounds used in the analysis of Bernstein-type self-normalized
bounds (`quadratic_add_vecMulVec_le`): the change is at most
$2\eta c/(1 + \omega^2) + \eta^2 \min\{1, \omega^2\}$, and
$|c| \le \omega \lVert u \rVert_{Z^{-1}}$.

## Implementation notes

The bound drops $-c^2/(1 + \omega^2) \le 0$ and uses
$\omega^2/(1 + \omega^2) \le \min\{1, \omega^2\}$.
The inequality $|c| \le \omega \lVert u \rVert_{Z^{-1}}$ is the Cauchy–Schwarz inequality for the
positive semidefinite form of $Z^{-1}$ (`Matrix.PosSemidef.dotProduct_mulVec_sq_le`).

## References

* D. Zhou, Q. Gu and Cs. Szepesvári, *Nearly Minimax Optimal Reinforcement Learning for Linear
  Mixture Markov Decision Processes*, arXiv:2012.08507 (2020).
-/

public section

namespace Cslib.MachineLearning.LinearBandit

open scoped Matrix

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- **For a positive definite matrix $V$, vectors $X, S$ and a real $e$, with
$w = X^{\mathsf T} V^{-1} X$, $u = X^{\mathsf T} V^{-1} S$ and $q = S^{\mathsf T} V^{-1} S$, the
quadratic form of $S + eX$ in $(V + XX^{\mathsf T})^{-1}$ is at most
$q + 2eu/(1 + w) + e^2 \min\{1, w\}$, and $|u| \le \sqrt w \sqrt q$.** Let $V$ be a positive
definite real matrix indexed by a finite set $\iota$, let $X, S \in \mathbb{R}^\iota$ and
$e \in \mathbb{R}$, and write $w = X^{\mathsf T} V^{-1} X$, $u = X^{\mathsf T} V^{-1} S$ and
$q = S^{\mathsf T} V^{-1} S$. Then

$$
(S + eX)^{\mathsf T} (V + XX^{\mathsf T})^{-1} (S + eX)
  \le q + \frac{2eu}{1 + w} + e^2 \min\{1, w\}
  \qquad \text{and} \qquad |u| \le \sqrt w \, \sqrt q.
$$

In the notation of a regularized least-squares learner, with $Z = V$, the action $x = X$, the
noise sum $S$ and the noise $\eta = e$, these bound the one-step change of the norm of the noise
sum in the inverse Gram matrix, with $\omega^2 = w$ and $c = u$. The first is derived from the exact
formula of Sherman and Morrison for the same quadratic form.

Source: derived here; rank-one updates of the inverse Gram matrix are used in this way, in
substance, by D. Zhou, Q. Gu and Cs. Szepesvári, *Nearly Minimax Optimal Reinforcement Learning
for Linear Mixture Markov Decision Processes*, arXiv:2012.08507 (2020). -/
theorem quadratic_add_vecMulVec_le {V : Matrix ι ι ℝ} (hV : V.PosDef) (X S : ι → ℝ) (e : ℝ) :
    (S + e • X) ⬝ᵥ ((V + Matrix.vecMulVec X X)⁻¹ *ᵥ (S + e • X)) ≤
        S ⬝ᵥ (V⁻¹ *ᵥ S) + 2 * e * (X ⬝ᵥ (V⁻¹ *ᵥ S)) / (1 + X ⬝ᵥ (V⁻¹ *ᵥ X)) +
          e ^ 2 * min 1 (X ⬝ᵥ (V⁻¹ *ᵥ X)) ∧
      |X ⬝ᵥ (V⁻¹ *ᵥ S)| ≤ √(X ⬝ᵥ (V⁻¹ *ᵥ X)) * √(S ⬝ᵥ (V⁻¹ *ᵥ S)) := by
  have hid := quadratic_add_vecMulVec hV X S
  set w := X ⬝ᵥ (V⁻¹ *ᵥ X) with hw_def
  set u := X ⬝ᵥ (V⁻¹ *ᵥ S) with hu_def
  set q := S ⬝ᵥ (V⁻¹ *ᵥ S) with hq_def
  have hw : 0 ≤ w := by simpa using hV.inv.posSemidef.dotProduct_mulVec_nonneg X
  have hq : 0 ≤ q := by simpa using hV.inv.posSemidef.dotProduct_mulVec_nonneg S
  have hw1 : 0 < 1 + w := by linarith
  refine ⟨?_, ?_⟩
  · -- The exact change, minus `u² / (1 + w) ≥ 0`, with `w / (1 + w) ≤ min 1 w`.
    rw [hid e]
    have hmin : w / (1 + w) ≤ min 1 w :=
      le_min ((div_le_one hw1).mpr (by linarith)) ((div_le_iff₀ hw1).mpr (by nlinarith))
    have hsplit : (w * e ^ 2 + 2 * u * e - u ^ 2) / (1 + w) =
        2 * e * u / (1 + w) + e ^ 2 * (w / (1 + w)) - u ^ 2 / (1 + w) := by
      field_simp
      ring
    have hu2 : 0 ≤ u ^ 2 / (1 + w) := by positivity
    have he2 : e ^ 2 * (w / (1 + w)) ≤ e ^ 2 * min 1 w :=
      mul_le_mul_of_nonneg_left hmin (sq_nonneg e)
    rw [hsplit]
    linarith
  · -- The Cauchy–Schwarz inequality for the positive semidefinite form of `V⁻¹`.
    have hsq : u ^ 2 ≤ w * q := hV.inv.posSemidef.dotProduct_mulVec_sq_le X S
    calc |u| = √(u ^ 2) := (Real.sqrt_sq_eq_abs u).symm
      _ ≤ √(w * q) := Real.sqrt_le_sqrt hsq
      _ = √w * √q := Real.sqrt_mul hw q

end Cslib.MachineLearning.LinearBandit
