/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import MathlibExt.AlgebraicGeometry.AnalyticCyclePairings
public import MathlibExt.Analysis.Complex.ComplexHessian
public import MathlibExt.Analysis.Complex.SeveralVariables.CauchyGreenParam
public import MathlibExt.Geometry.Manifold.SmoothBoundary

/-!
# Complex lines on an indefinite hyperquadric in `ℂ³`

The coordinates are ordered as `(z₁, z₂, w)`. For the real defining function `r`, the
conjugate of `Complex.barDerivAlong` along `v` is the contraction of `∂r` with `v`, so
its vanishing tests complex tangency. The row of `complexHessian` indexes the unbarred
derivative, hence it pairs with the unconjugated vector in the Levi form.
-/

open MathlibExt.AlgebraicGeometry.AnalyticCyclePairings
open MathlibExt.AlgebraicGeometry.KahlerClassGeometry
open MetaMathlibExt
open scoped ComplexConjugate Manifold

namespace Complex

/-- **Complex lines on an indefinite hyperquadric.** In $\mathbb C^3$ put
$r(z_1,z_2,w)=|z_1|^2-|z_2|^2-\operatorname{Im} w$ and $M=\{r=0\}$. At each point of $M$,
$r$ is a smooth local defining function for the side $r<0$ with nonzero differential.
On the complex tangent space $\ker\partial r$ the Levi pairing is Hermitian, has trivial
radical and takes both signs on the diagonal.

For every real $\theta$, the line parametrised by $(e^{i\theta}s,s,0)$ for $s\in\mathbb C$
lies in $M$. Every analytic subset of $\mathbb C^3$ containing all these lines contains
the plane $w=0$. This plane is not a subset of $M$, and no analytic subset of $\mathbb C^3$
lying in $M$ contains all the lines. Analyticity here means being a common zero set of
finitely many holomorphic functions locally around each point of the ambient space.

Source: [Jiří Lebl, *Tasty Bits of Several Complex Variables* (Example 6.8.2, p. 197;
Definitions 2.3.5, p. 66, and 6.5.1, p. 182)][lebl2026scv] (not read; unverified). -/
theorem_wanted complex_lines_on_indefinite_hyperquadric :
    let r := fun z : Coordinates 3 => ‖z 0‖ ^ 2 - ‖z 1‖ ^ 2 - (z 2).im
    let M := {z | r z = 0}
    let T := fun p : Coordinates 3 => {v | barDerivAlong (fun z => (r z : ℂ)) v p = 0}
    let B := fun p u v : Coordinates 3 =>
      ∑ j, ∑ k, conj (u k) * complexHessian r p j k * v j
    let L := fun θ : ℝ => Set.range fun s : ℂ => !₂[exp (I * θ) * s, s, 0]
    let P := {z : Coordinates 3 | z 2 = 0}
    (∀ p ∈ M,
      (∃ U, Manifold.IsLocalDefiningFunction 𝓘(ℝ, Coordinates 3) {z | r z < 0} p U r) ∧
      (∀ u ∈ T p, ∀ v ∈ T p, B p u v = conj (B p v u)) ∧
      (∀ u ∈ T p, (∀ v ∈ T p, B p u v = 0) → u = 0) ∧
      (∃ v ∈ T p, 0 < (B p v v).re) ∧
      (∃ v ∈ T p, (B p v v).re < 0)) ∧
    (∀ θ, L θ ⊆ M) ∧
    (∀ X, IsAnalyticSet 3 (Coordinates 3) X → (∀ θ, L θ ⊆ X) → P ⊆ X) ∧
    ¬ (P ⊆ M) ∧
    ¬ ∃ X, IsAnalyticSet 3 (Coordinates 3) X ∧ X ⊆ M ∧ ∀ θ, L θ ⊆ X

end Complex
