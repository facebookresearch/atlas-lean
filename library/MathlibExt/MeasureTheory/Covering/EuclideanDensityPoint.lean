/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-!
# Density points of Euclidean sets

The density point of a set in Euclidean space,
`MathlibExt.MeasureTheory.EuclideanDensityPoint.IsDensityPoint`.

Euclidean space $\mathbb R^n$ is `EuclideanSpace ℝ (Fin n)`, with the Euclidean distance, and the
open ball $B(x, r)$ is `Metric.ball x r`; the sup-norm space `Fin n → ℝ`, whose balls are cubes, is
not used. Mathlib's `MeasureTheory.volume` on `EuclideanSpace ℝ (Fin n)` is Lebesgue measure, and
applied to an arbitrary set it is the Lebesgue outer measure $m^*$, so the set need not be
measurable. The ratio of the two outer measures is taken in `ℝ≥0∞`, and the limit $r \downarrow 0$
is along the filter `nhdsWithin 0 (Set.Ioi 0)`.
-/

@[expose] public section

namespace MathlibExt.MeasureTheory.EuclideanDensityPoint

open _root_.MeasureTheory Filter Topology Metric

/-- **Density point of a Euclidean set.** Let $A \subseteq \mathbb R^n$ be any set, where
$\mathbb R^n$ carries the Euclidean distance, and let $x \in \mathbb R^n$. Write $m^*$ for
Lebesgue outer measure. For $r > 0$, the fraction of the open ball $B(x, r)$ occupied by $A$,
measured using outer measure, is

$$
q_A(x, r) = \frac{m^*(A \cap B(x, r))}{m^*(B(x, r))}.
$$

The point $x$ is a density point of $A$ if $q_A(x, r) \to 1$ as $r \to 0$ with $r > 0$.

The set $A$ need not be measurable. For $r > 0$ the open ball $B(x, r)$ has positive and finite
measure, so $q_A(x, r)$ is a number in $[0, 1]$. The page assumes $n \ge 1$; the definition also
makes sense for $n = 0$, where $\mathbb R^0$ is a single point and $x$ is a density point of $A$
exactly when $x \in A$.

Source: [J. Kinnunen, *Real Analysis* (§2.5, Definition 2.36, p. 53, density one; §1.1,
Example 1.3, p. 2, outer-measure notation; §2.1, p. 33, open balls)][kinnunen2026real]
(not read; unverified). -/
def IsDensityPoint {n : ℕ} (A : Set (EuclideanSpace ℝ (Fin n))) (x : EuclideanSpace ℝ (Fin n)) :
    Prop :=
  Tendsto (fun r : ℝ => volume (A ∩ ball x r) / volume (ball x r)) (𝓝[>] 0) (𝓝 1)

end MathlibExt.MeasureTheory.EuclideanDensityPoint
