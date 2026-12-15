/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import MathlibExt.Topology.MetricSpace.GeodesicSpace
public import MathlibExt.Topology.MetricSpace.LengthSpace

/-!
# Metric Hopf–Rinow (Cohn–Vossen) theorem

A complete, locally compact metric space that is a length space has compact closed bounded
subsets and is a geodesic space. The statement uses the project's length spaces
(`Metric.IsLengthSpace`) and geodesic spaces (`Metric.IsGeodesicSpace`).

## References

* [D. Burago, Yu. Burago and S. Ivanov, *A Course in Metric Geometry*
  (§2.5.2, Proposition 2.5.22 and Theorem 2.5.23, p. 50)][burago2001course]
-/

@[expose] public section

namespace Metric

/-- **Metric Hopf–Rinow (Cohn–Vossen) theorem.** Let $X$ be a complete, locally compact metric
space that is a length space (`Metric.IsLengthSpace`): for all $x, y \in X$, the distance
$d(x, y)$ equals the infimum of the lengths (total variations) of all continuous paths from $x$
to $y$. As $X$ is a metric space, all its distances are finite. Then:

1. every closed bounded subset of $X$ is compact;
2. $X$ is a geodesic space (`Metric.IsGeodesicSpace`): for all $x, y \in X$ there is a map
   $\gamma : \mathbb{R} \to X$ with $\gamma(0) = x$, $\gamma(d(x, y)) = y$ and
   $d(\gamma(s), \gamma(t)) = |s - t|$ for all $s, t \in [0, d(x, y)]$; only the values of
   $\gamma$ on $[0, d(x, y)]$ matter.

Source: [D. Burago, Yu. Burago and S. Ivanov, *A Course in Metric Geometry*
(§2.5.2, Proposition 2.5.22, p. 50)][burago2001course] for item 1: every closed ball is compact,
which implies compactness of every closed bounded subset by containment in a closed ball
([D. Burago, Yu. Burago and S. Ivanov, *A Course in Metric Geometry*
(Definition 1.6.7, p. 14)][burago2001course]).
[D. Burago, Yu. Burago and S. Ivanov, *A Course in Metric Geometry*
(§2.5.2, Theorem 2.5.23, p. 50)][burago2001course] for item 2, as a shortest path
$\gamma : [a, b] \to X$ from $x$ to $y$ of length $d(x, y)$; that its parametrization by arc
length is a segment as in item 2 is derived here. Length spaces as in
[D. Burago, Yu. Burago and S. Ivanov, *A Course in Metric Geometry*
(§2.4.1, pp. 38–39)][burago2001course]. -/
theorem_wanted IsLengthSpace.hopf_rinow {X : Type*} [MetricSpace X] [CompleteSpace X]
    [LocallyCompactSpace X] (hX : IsLengthSpace X) :
    (∀ s : Set X, IsClosed s → Bornology.IsBounded s → IsCompact s) ∧ IsGeodesicSpace X

end Metric
