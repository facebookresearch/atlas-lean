/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Topology.MetricSpace.Bounded
public import Mathlib.Topology.MetricSpace.Infsep

@[expose] public section

namespace MathlibExt.Geometry.PointSetDensityWanted

-- The spread of a finite point set: its diameter divided by its minimum separation.
@[nolint docBlame]
noncomputable def spread (P : Finset (EuclideanSpace ℝ (Fin 2))) : ℝ :=
  Metric.diam (↑P : Set (EuclideanSpace ℝ (Fin 2))) /
    (↑P : Set (EuclideanSpace ℝ (Fin 2))).infsep

/-- **α-dense finite planar point set.** Let $P$ be a finite set of points in the Euclidean
plane and $\alpha$ a real number. Write $\Delta(P)$ for the diameter of $P$, the largest distance
between two of its points, $\delta(P)$ for its minimum separation, the smallest distance between
two distinct points of $P$, and $D(P) = \Delta(P)/\delta(P)$ for its spread. The set $P$ is
$\alpha$-dense if $D(P) \le \alpha \sqrt{|P|}$. A set with fewer than two points has diameter
$0$ and is given minimum separation $0$, so with the convention $x/0 = 0$ its spread is $0$.

Source: introduced here, for the $\alpha$-dense point sets of [A. Dumitrescu and J. Pach,
*Partitioning complete geometric graphs on dense point sets into plane subgraphs* (§1, p. 9:1 for
the spread and p. 9:2 for $\alpha$-dense sets)][dumitrescu2024partitioning], which take
$\alpha \ge 2^{1/2} 3^{1/4} \pi^{-1/2}$ and at least two points. -/
def IsAlphaDense (α : ℝ) (P : Finset (EuclideanSpace ℝ (Fin 2))) : Prop :=
  spread P ≤ α * Real.sqrt (P.card : ℝ)

-- The predicate of the wanted definition is `IsAlphaDense α` on sets of at least two points; the
-- bound on `α` is not needed to state it.
set_option linter.unusedVariables false in
/-- **Density of a finite planar point set.** For a real
$α ≥ α₀ = 2^{1/2} 3^{1/4} π^{-1/2}$, the predicate on finite sets $P$ of
$n = |P| ≥ 2$ distinct Euclidean plane points defined by
$P$ being $α$-dense if and only if $D(P) ≤ α\sqrt n$.
Here $δ(P)$ is the minimum distance between distinct points, represented by `Set.infsep`,
$Δ(P)$ is the diameter, represented by `Metric.diam`, and the spread is
$D(P) = Δ(P)/δ(P)$.

Source: A. Dumitrescu and J. Pach, *Partitioning Complete Geometric Graphs on Dense Point Sets
into Plane Subgraphs*, GD 2024, §1, pp. 9:1–9:2, equation (1) and the definition immediately
before Theorem 2, https://doi.org/10.4230/LIPIcs.GD.2024.9. -/
@[nolint unusedArguments]
public def alphaDense (α : ℝ)
    (hα : Real.sqrt 2 * Real.sqrt (Real.sqrt 3) / Real.sqrt Real.pi ≤ α) :
    { dense : { P : Finset (EuclideanSpace ℝ (Fin 2)) // 2 ≤ P.card } → Prop //
      ∀ P, dense P ↔ spread P.val ≤ α * Real.sqrt (P.val.card : ℝ) } :=
  ⟨fun P => IsAlphaDense α P.val, fun _ => Iff.rfl⟩

end MathlibExt.Geometry.PointSetDensityWanted
