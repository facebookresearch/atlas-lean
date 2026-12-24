/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import MathlibExt.Analysis.Complex.InjectiveDiskMapExtremalDeriv

/-!
# Closed analytic discs and the disc compactness condition

A closed analytic disc in a set $U \subseteq \mathbb{C}^n$ is a continuous map
$\varphi \colon \overline{\mathbb{D}} \to U$ on the closed unit disc that is holomorphic and
nonconstant on the open unit disc $\mathbb{D}$; its boundary image is $\varphi(\partial\mathbb{D})$.
A set $S$ has compact closure in $U$ if its closure in $\mathbb{C}^n$ is compact and lies in $U$.
The disc compactness condition for $U$ requires, for every family of closed analytic discs in $U$,
that if the union of their boundary images has compact closure in $U$, so does the union of their
images of $\overline{\mathbb{D}}$.

## Main definitions

* `MathlibExt.SeveralComplexVariables.IsClosedAnalyticDisc`: closed analytic discs in $U$.
* `MathlibExt.SeveralComplexVariables.discBoundaryImage`: the boundary image
  $\varphi(\partial\mathbb{D})$.
* `MathlibExt.SeveralComplexVariables.HasCompactClosureIn`: compact closure in $U$.
* `MathlibExt.SeveralComplexVariables.DiscCompactnessCondition`: the disc compactness condition.

## Implementation notes

Points of $\mathbb{C}^n$ are those of `Fin n → ℂ`, the open unit disc is
`MathlibExt.Analysis.Complex.InjectiveDiskMapExtremalDerivWanted.unitDisk`, and the closed unit
disc and the unit circle are `Metric.closedBall 0 1` and `Metric.sphere 0 1` in $\mathbb{C}$. A disc
is a function $\varphi$ on all of $\mathbb{C}$, but the definitions read it only on the closed unit
disc: continuity on it, its values there and complex differentiability on the open unit disc, which
only involves values on that open set. So its values off the closed unit disc are never used, and
it stands for the page's map $\varphi \colon \overline{\mathbb{D}} \to U$. A family of discs is a
set of such functions.

## References

* [J. Lebl, *Tasty Bits of Several Complex Variables* (§1.4, Definition 1.4.5, p. 34; §2.5,
  Theorem 2.5.2 and the relative-compactness convention, p. 90, and condition (iv) in Theorem
  2.5.6, p. 92)][lebl2026scv] (not read; unverified)
-/

@[expose] public section

open Set Metric
open MathlibExt.Analysis.Complex.InjectiveDiskMapExtremalDerivWanted (unitDisk)

namespace MathlibExt.SeveralComplexVariables

variable {n : ℕ}

/-- **Closed analytic disc.** For a set $U \subseteq \mathbb{C}^n$, a closed analytic disc in $U$
is a map $\varphi$ from the closed unit disc $\overline{\mathbb{D}}$ to $U$ that is continuous on
$\overline{\mathbb{D}}$, holomorphic on the open unit disc $\mathbb{D}$, and not constant on
$\mathbb{D}$. Here $\varphi$ is a function on $\mathbb{C}$ whose values off $\overline{\mathbb{D}}$
are never used.

Source: [J. Lebl, *Tasty Bits of Several Complex Variables* (§1.4, Definition 1.4.5, p. 34;
§2.5, Theorem 2.5.2 and the relative-compactness convention, p. 90, and condition (iv) in Theorem
2.5.6, p. 92)][lebl2026scv] (not read; unverified). -/
noncomputable def IsClosedAnalyticDisc (U : Set (Fin n → ℂ)) (φ : ℂ → Fin n → ℂ) : Prop :=
  ContinuousOn φ (closedBall 0 1) ∧ MapsTo φ (closedBall 0 1) U ∧
    DifferentiableOn ℂ φ unitDisk ∧ ∃ z ∈ unitDisk, ∃ w ∈ unitDisk, φ z ≠ φ w

/-- **Boundary image of a closed analytic disc.** For a map $\varphi$ from the closed unit disc to
$\mathbb{C}^n$, its boundary image is $\varphi(\partial\mathbb{D})$, the image of the unit circle.
It need not be the topological boundary of the image of $\varphi$ in $\mathbb{C}^n$.

Source: [J. Lebl, *Tasty Bits of Several Complex Variables* (§1.4, Definition 1.4.5, p. 34;
§2.5, Theorem 2.5.2 and the relative-compactness convention, p. 90, and condition (iv) in Theorem
2.5.6, p. 92)][lebl2026scv] (not read; unverified). -/
noncomputable def discBoundaryImage (φ : ℂ → Fin n → ℂ) : Set (Fin n → ℂ) :=
  φ '' sphere 0 1

/-- **Compact closure in a set.** For sets $S, U \subseteq \mathbb{C}^n$, the set $S$ has compact
closure in $U$ if its closure in $\mathbb{C}^n$ is compact and lies in $U$.

Source: [J. Lebl, *Tasty Bits of Several Complex Variables* (§1.4, Definition 1.4.5, p. 34;
§2.5, Theorem 2.5.2 and the relative-compactness convention, p. 90, and condition (iv) in Theorem
2.5.6, p. 92)][lebl2026scv] (not read; unverified). -/
def HasCompactClosureIn (S U : Set (Fin n → ℂ)) : Prop :=
  IsCompact (closure S) ∧ closure S ⊆ U

/-- **Disc compactness condition.** A set $U \subseteq \mathbb{C}^n$ satisfies the disc
compactness condition if, for every family of closed analytic discs in $U$, whenever the union of
their boundary images has compact closure in $U$, so does the union of their images of the closed
unit disc.

Source: [J. Lebl, *Tasty Bits of Several Complex Variables* (§1.4, Definition 1.4.5, p. 34;
§2.5, Theorem 2.5.2 and the relative-compactness convention, p. 90, and condition (iv) in Theorem
2.5.6, p. 92)][lebl2026scv] (not read; unverified). -/
noncomputable def DiscCompactnessCondition (U : Set (Fin n → ℂ)) : Prop :=
  ∀ F : Set (ℂ → Fin n → ℂ), (∀ φ ∈ F, IsClosedAnalyticDisc U φ) →
    HasCompactClosureIn (⋃ φ ∈ F, discBoundaryImage φ) U →
      HasCompactClosureIn (⋃ φ ∈ F, φ '' closedBall 0 1) U

end MathlibExt.SeveralComplexVariables
