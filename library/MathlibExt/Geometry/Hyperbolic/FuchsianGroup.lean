/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Complex.UpperHalfPlane.Metric
public import Mathlib.Analysis.Complex.UpperHalfPlane.MoebiusAction
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.FinTwo
public import Mathlib.LinearAlgebra.Matrix.ProjectiveSpecialLinearGroup
public import Mathlib.Topology.Algebra.Group.Matrix
public import Mathlib.Topology.Algebra.Group.Quotient

/-!
# Fuchsian groups and Dirichlet polygons

A Fuchsian group is a discrete subgroup of $\mathrm{PSL}_2(\mathbb R)$, which acts on the upper
half-plane $\mathbb H$ by Möbius transformations. This file defines Fuchsian groups, the elliptic,
parabolic and hyperbolic elements of $\mathrm{PSL}_2(\mathbb R)$, and the Dirichlet polygon of a
Fuchsian group centered at a point that no nontrivial element of the group fixes.

Here $\mathrm{PSL}_2(\mathbb R)$ is Mathlib's `PSL(2, ℝ)`, the quotient of
$\mathrm{SL}_2(\mathbb R)$ by its center $\{\pm I\}$, with the quotient topology of the matrix
topology on $\mathrm{SL}_2(\mathbb R)$. It acts on `ℍ` through its embedding
`Matrix.ProjectiveSpecialLinearGroup.toPGL` into `PGL(2, ℝ)` and Mathlib's action of `PGL(2, ℝ)`
on `ℍ`: the class of a matrix of $\mathrm{SL}_2(\mathbb R)$ with rows $(a, b)$ and $(c, d)$ acts by
$z \mapsto (az + b)/(cz + d)$. The distance on `ℍ` is Mathlib's hyperbolic distance.

## Main definitions

* `MathlibExt.Hyperbolic.FuchsianGroup`: the discrete subgroups of $\mathrm{PSL}_2(\mathbb R)$.
* `MathlibExt.Hyperbolic.IsElliptic`, `MathlibExt.Hyperbolic.IsParabolic`,
  `MathlibExt.Hyperbolic.IsHyperbolic`: the classes of elements of $\mathrm{PSL}_2(\mathbb R)$ by
  the trace of a determinant-one lift, through Mathlib's `Matrix.IsElliptic`,
  `Matrix.IsParabolic` and `Matrix.IsHyperbolic`.
* `MathlibExt.Hyperbolic.FuchsianGroup.dirichletPolygon`: the Dirichlet polygon $D_p(\Gamma)$.

## References

* [S. Katok, *Fuchsian groups, geodesic flows on surfaces of constant negative curvature and
  symbolic coding of geodesics*][katok2010fuchsian]
-/

@[expose] public section

open scoped MatrixGroups UpperHalfPlane

namespace MathlibExt.Hyperbolic

/-- **Fuchsian group.** A subgroup $\Gamma$ of $\mathrm{PSL}_2(\mathbb R)$ whose subspace topology
is discrete. Here $\mathrm{PSL}_2(\mathbb R)$ is the quotient of $\mathrm{SL}_2(\mathbb R)$ by its
center $\{\pm I\}$, with the quotient topology of the matrix topology on
$\mathrm{SL}_2(\mathbb R)$.

Source: [S. Katok, *Fuchsian groups, geodesic flows on surfaces of constant negative curvature and
symbolic coding of geodesics* (§8, Definition 8.1, and §7, Definition 7.3, p. 266; the quotient
topology, p. 268)][katok2010fuchsian]. -/
def FuchsianGroup : Type := {Γ : Subgroup PSL(2, ℝ) // DiscreteTopology Γ}

/-- **Elliptic element.** An element $\gamma$ of $\mathrm{PSL}_2(\mathbb R)$ is elliptic if it is
the class of a matrix $A \in \mathrm{SL}_2(\mathbb R)$ that is elliptic in Mathlib's sense
(`Matrix.IsElliptic`): its discriminant $\operatorname{tr}(A)^2 - 4 \det A$, which is
$\operatorname{tr}(A)^2 - 4$, is negative, that is $|\operatorname{tr}(A)| < 2$.

Source: [S. Katok, *Fuchsian groups, geodesic flows on surfaces of constant negative curvature and
symbolic coding of geodesics* (§4, p. 253)][katok2010fuchsian]. -/
def IsElliptic (γ : PSL(2, ℝ)) : Prop :=
  ∃ A : SL(2, ℝ), (A : PSL(2, ℝ)) = γ ∧ (A : Matrix (Fin 2) (Fin 2) ℝ).IsElliptic

/-- **Parabolic element.** An element $\gamma$ of $\mathrm{PSL}_2(\mathbb R)$ is parabolic if it is
the class of a matrix $A \in \mathrm{SL}_2(\mathbb R)$ that is parabolic in Mathlib's sense
(`Matrix.IsParabolic`): $A$ is not a scalar matrix, and its discriminant
$\operatorname{tr}(A)^2 - 4 \det A$, which is $\operatorname{tr}(A)^2 - 4$, is zero, that is
$|\operatorname{tr}(A)| = 2$. The scalar matrices of $\mathrm{SL}_2(\mathbb R)$ are $\pm I$, the
lifts of the identity, so the first condition says that $\gamma$ is nontrivial.

Source: [S. Katok, *Fuchsian groups, geodesic flows on surfaces of constant negative curvature and
symbolic coding of geodesics* (§4, p. 253)][katok2010fuchsian]. The source classifies every matrix
of $\mathrm{SL}_2(\mathbb R)$ by its trace, so its condition $|\operatorname{tr}(A)| = 2$ also
holds for $\pm I$; excluding them, as this definition does, is derived here. -/
def IsParabolic (γ : PSL(2, ℝ)) : Prop :=
  ∃ A : SL(2, ℝ), (A : PSL(2, ℝ)) = γ ∧ (A : Matrix (Fin 2) (Fin 2) ℝ).IsParabolic

/-- **Hyperbolic element.** An element $\gamma$ of $\mathrm{PSL}_2(\mathbb R)$ is hyperbolic if it
is the class of a matrix $A \in \mathrm{SL}_2(\mathbb R)$ that is hyperbolic in Mathlib's sense
(`Matrix.IsHyperbolic`): its discriminant $\operatorname{tr}(A)^2 - 4 \det A$, which is
$\operatorname{tr}(A)^2 - 4$, is positive, that is $|\operatorname{tr}(A)| > 2$.

Source: [S. Katok, *Fuchsian groups, geodesic flows on surfaces of constant negative curvature and
symbolic coding of geodesics* (§4, p. 253)][katok2010fuchsian]. -/
def IsHyperbolic (γ : PSL(2, ℝ)) : Prop :=
  ∃ A : SL(2, ℝ), (A : PSL(2, ℝ)) = γ ∧ (A : Matrix (Fin 2) (Fin 2) ℝ).IsHyperbolic

namespace FuchsianGroup

/-- **Dirichlet polygon.** Let $\Gamma$ be a Fuchsian group and let $p \in \mathbb H$ be a point
fixed by no element of $\Gamma$ other than the identity. The Dirichlet polygon of $\Gamma$ centered
at $p$ is

$$
D_p(\Gamma) = \{z \in \mathbb H : d(z, p) \le d(z, \gamma(p))
\text{ for all } \gamma \in \Gamma\}.
$$

Here $d$ is the hyperbolic distance on $\mathbb H$, with
$\cosh d(z, w) = 1 + |z - w|^2 / (2 \operatorname{Im} z \operatorname{Im} w)$, and $\gamma(p)$ is
the image of $p$ under $z \mapsto (az + b)/(cz + d)$, for a matrix of $\mathrm{SL}_2(\mathbb R)$
with rows $(a, b)$ and $(c, d)$ whose class is $\gamma$. The condition on $p$ is part of the
definition in the source; the set does not depend on it.

Source: [S. Katok, *Fuchsian groups, geodesic flows on surfaces of constant negative curvature and
symbolic coding of geodesics* (§10, (10.1), p. 271; the hyperbolic distance, §2, p. 249, and
Theorem 3.5(b), p. 252; the action, (2.4), p. 250)][katok2010fuchsian]. -/
def dirichletPolygon (Γ : FuchsianGroup) (p : ℍ)
    (_hp : ∀ γ ∈ Γ.val, Matrix.ProjectiveSpecialLinearGroup.toPGL γ • p = p → γ = 1) :
    Set ℍ :=
  {z | ∀ γ ∈ Γ.val, dist z p ≤ dist z (Matrix.ProjectiveSpecialLinearGroup.toPGL γ • p)}

end FuchsianGroup

end MathlibExt.Hyperbolic
