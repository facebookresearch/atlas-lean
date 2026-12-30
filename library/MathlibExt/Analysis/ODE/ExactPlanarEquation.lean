/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Calculus.FDeriv.Defs
public import Mathlib.Topology.Sets.Opens
public import MathlibExt.Probability.Diffusion.FokkerPlanckGradient

/-!
# Exact first-order equations in the plane

An equation specified by two real coefficient functions on an open set in the plane is exact
when one potential has those coefficients as its coordinate partial derivatives throughout
that set. The predicate uses the Fréchet derivative in the two coordinate directions.

## References

- [J. Lebl, *Notes on Diffy Qs: Differential Equations for Engineers* (§1.8, pp. 63–64;
  §1.8.1, Example 1.8.4, pp. 66–67)][lebl2026diffyqs].
-/

namespace MathlibExt.Analysis.ODE

open MathlibExt.Probability.FokkerPlanck (pderiv)

/-- For an open set $D$ in the plane and real functions $M,N$ on $D$, the equation
$M\,dx+N\,dy=0$ (in graph notation, $M(x,y)+N(x,y)y'=0$) is exact on $D$ if there is a
Fréchet-differentiable potential $F:D\to\mathbb{R}$ with $F_x=M$ and $F_y=N$ at every point
of $D$. The partial derivatives are the Fréchet derivative applied to the $x$ and $y$ unit
vectors, respectively.

Derived here: the potential is represented by a function on the whole plane, with
Fréchet differentiability and both partial-derivative equalities required only on $D$.

Source: [J. Lebl, *Notes on Diffy Qs: Differential Equations for Engineers* (§1.8, p. 63,
unnumbered displays for the total differential and the two forms of the equation; p. 64,
unnumbered display for the components of the conservative field; §1.8.1, Example 1.8.4,
pp. 66–67, exactness on a region)][lebl2026diffyqs]. -/
@[expose] public def IsExactPlanarEquation (D : TopologicalSpace.Opens (Fin 2 → ℝ))
    (M N : D → ℝ) : Prop :=
  ∃ F : (Fin 2 → ℝ) → ℝ, ∀ z : D,
    (∃ L : (Fin 2 → ℝ) →L[ℝ] ℝ, HasFDerivAt F L (z : Fin 2 → ℝ)) ∧
      pderiv 0 F z = M z ∧ pderiv 1 F z = N z

end MathlibExt.Analysis.ODE
