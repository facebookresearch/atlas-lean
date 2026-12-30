/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.LinearAlgebra.Matrix.Symmetric
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring

/-!
# One-sided Lipschitz bound for a quadratic propensity

We consider the contribution of one reaction to the drift, with the convention that
its state increment is the negative of its stoichiometric column.
-/

public section

open scoped RealInnerProductSpace

namespace StochasticReactionNetwork

/-- Let $N$ be an integer stoichiometric column of length $D$ and $S$ a real symmetric
$D × D$ matrix. Suppose $w(x) = x^{\mathsf T} S x$ is nonnegative on the nonnegative
integer lattice. For any two states $x,y$ there, the drift $F(x) = -N w(x)$ satisfies

$$
\langle x-y,F(x)-F(y)\rangle \le \|N\|_2\,\|S\|_{2\to 2}\,\|x+y\|_1\,\|x-y\|_2^2.
$$

Thus one may take $M = 0$ and $\mu = \|N\|_2\,\|S\|_{2\to 2}$, using the Euclidean
operator norm. Nonnegativity makes $w$ a propensity but is not needed for the inequality.

Source: Stefan Engblom, "On the Stability of Stochastic Jump Kinetics", Applied Mathematics 05
(2014), 3217–3239, <https://doi.org/10.4236/am.2014.519300>; numbering as in arXiv:1202.3892:
Proposition 3.6. -/
theorem quadraticPropensity_oneSidedLipschitz {D : ℕ} (N : Fin D → ℤ)
    (S : Matrix (Fin D) (Fin D) ℝ) (hS : S.IsSymm) :
    let state : (Fin D → ℕ) → EuclideanSpace ℝ (Fin D) := fun x =>
      WithLp.toLp 2 fun i => (x i : ℝ)
    let n : EuclideanSpace ℝ (Fin D) := WithLp.toLp 2 fun i => (N i : ℝ)
    let A := Matrix.toEuclideanCLM (𝕜 := ℝ) (n := Fin D) S
    let w := fun x => ⟪state x, A (state x)⟫
    let F := fun x => w x • (-n)
    (∀ x, 0 ≤ w x) → ∀ x y,
      ⟪state x - state y, F x - F y⟫ ≤
        ‖n‖ * ‖A‖ * (∑ i, |(state x + state y) i|) * ‖state x - state y‖ ^ 2 := by
  intro state n A w F _hw x y
  let u := state x
  let v := state y
  have hcross : ⟪u, A v⟫ = ⟪v, A u⟫ := by
    simp only [A, Matrix.inner_toEuclideanCLM]
    exact hS.dotProduct_mulVec_comm
  have hdiff : w x - w y = ⟪u - v, A (u + v)⟫ := by
    change ⟪u, A u⟫ - ⟪v, A v⟫ = _
    rw [map_add, inner_add_right, inner_sub_left, inner_sub_left, hcross]
    ring
  have hsum : ‖u + v‖ ≤ ∑ i, |(u + v) i| := by
    rw [EuclideanSpace.norm_eq]
    apply (Real.sqrt_le_left (Finset.sum_nonneg fun _ _ => abs_nonneg _)).mpr
    simp only [Real.norm_eq_abs]
    exact Finset.sum_sq_le_sq_sum_of_nonneg fun _ _ => abs_nonneg _
  change ⟪u - v, w x • (-n) - w y • (-n)⟫ ≤ _
  rw [← sub_smul, hdiff]
  refine (real_inner_le_norm _ _).trans ?_
  rw [norm_smul, norm_neg, Real.norm_eq_abs]
  calc
    _ ≤ ‖u - v‖ * (‖u - v‖ * (‖A‖ * ∑ i, |(u + v) i|) * ‖n‖) := by
      grw [abs_real_inner_le_norm, A.le_opNorm, hsum]
    _ = ‖n‖ * ‖A‖ * (∑ i, |(u + v) i|) * ‖u - v‖ ^ 2 := by ring

end StochasticReactionNetwork
