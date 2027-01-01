/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.CancerGenomics.TemporalProgressionDistance
public import Mathlib.Topology.UnitInterval

/-!
# The K-LPE anomaly score

Localized p-value estimation (K-LPE) scores a test point by comparing its `K`-th nearest-neighbour
distance to a nominal sample with the `K`-th nearest-neighbour distances within the sample. A small
score marks an anomaly.
-/

@[expose] public section

namespace Domains.MachineLearning.KLPEScore

open Domains.Biology.CancerGenomics.TemporalProgressionDistance

/-- **K-LPE anomaly score.** Fix a metric on the cube $[0,1]^d$, a nominal sample
$S = (x_1, \dots, x_n)$ in the cube and a test point $\eta$ there. Let $R_i$ be the $K$-th smallest
distance from $x_i$ to the other sample points, omitting only the index $i$, and let $R_S(\eta)$ be
the $K$-th smallest of all $n$ distances from $\eta$ to the sample. Distances count with
multiplicity, so equal sample points, or a test point equal to a sample point, are not merged. For
a uniform mixing density on the cube, the K-LPE score (localized p-value estimation) is the
fraction of sample radii at least as large as the test radius:
$$\widehat p_K(\eta) = \frac{1}{n} \sum_{i=1}^n \mathbf{1}\{R_S(\eta) \le R_i\}.$$

The score is meant for $d \ge 1$, $n \ge 2$ and $1 \le K \le n - 1$; the formula is total, and
outside this range it follows the conventions of `knnDistance`, and is $0$ for $n = 0$. In Lean,
$R_i$ is `knnDistance x K i`, and $R_S(\eta)$ is `knnDistance` at the index `none` of the family on
`Option (Fin n)` that adds $\eta$ to the sample.

Source: M. Zhao and V. Saligrama, *Anomaly Detection with Score functions based on Nearest Neighbor
Graphs*, Advances in Neural Information Processing Systems 22 (2009), §2, nearest-neighbor graph
and equation (1), pp. 2–3. -/
noncomputable def klpeScore {d n : ℕ} (metric : MetricSpace (Fin d → unitInterval))
    (x : Fin n → Fin d → unitInterval) (K : ℕ) (η : Fin d → unitInterval) : ℝ :=
  letI : PseudoMetricSpace (Fin d → unitInterval) := metric.toPseudoMetricSpace
  let sampleRadius : Fin n → ℝ := fun i => knnDistance x K i
  let testRadius : ℝ := knnDistance (fun j : Option (Fin n) => j.elim η x) K none
  1 / (n : ℝ) * ∑ i, if testRadius ≤ sampleRadius i then 1 else 0

end Domains.MachineLearning.KLPEScore
