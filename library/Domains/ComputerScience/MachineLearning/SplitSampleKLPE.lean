/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.MachineLearning.PACLearning.NearestNeighborDistance
public import Domains.Biology.CancerGenomics.TemporalProgressionDistance

/-!
# Split-sample K-LPE score

K-LPE (localized p-value estimation) scores a test point against a nominal sample by the share of
sample points whose `K`-th nearest-neighbour radius is at least the radius of the test point. Its
analysis splits the sample into two blocks: the sample radii are taken within the first block, and
the radius of the test point within the second.

## Main definitions

* `splitSampleKLPEScore`: the split-sample score of a test point.

## Implementation notes

* The nearest-neighbour radii are `knnDistance`, a definition of `Domains`, which `CSLibExt` may
  not import. So this module is in `Domains` too.

## References

* M. Zhao and V. Saligrama, *Anomaly Detection with Score functions based on Nearest Neighbor
  Graphs*, Advances in Neural Information Processing Systems 22 (2009), §2, pp. 2–3, and §3,
  split before Theorem 2 and uniform case after it, p. 5, Lemma 5 and metric after its proof, p. 7.
-/

@[expose] public section

namespace Domains.ComputerScience.MachineLearning

open Cslib.MachineLearning.PACLearning (NearestNeighborCube)
open Domains.Biology.CancerGenomics.TemporalProgressionDistance (knnDistance)

/-- **Split-sample K-LPE score.** Let $n = 2m + 1$ with $m \ge 1$ an integer. Divide the nominal
observations in $[0, 1]^d$, $d \ge 1$, into $S_1 = (x_0, \ldots, x_m)$ and
$S_2 = (x_{m+1}, \ldots, x_{2m})$. For an integer $1 \le K \le m$, take the Euclidean distance to
the $K$-th neighbor: $R_{S_1}(x_i)$ excludes index $i$ from the first block and $R_{S_2}(\eta)$ uses
the entire second block for the test point $\eta$ in the cube. Count distances with multiplicity. In
terms of the $K$-th nearest-neighbour distance (`knnDistance`), $R_{S_1}(x_i)$ is that distance at
index $i$ of the family $S_1$, and $R_{S_2}(\eta)$ is that distance at the index of $\eta$ in the
family $S_2$ with $\eta$ added.

For a uniform mixing density, the *split-sample score* in the K-LPE analysis uses the following sum
of indicators:

$$\widehat p_K^{\mathrm{split}}(\eta) = \frac{1}{m} \sum_{i=0}^m
  \mathbf{1}\{R_{S_2}(\eta) \le R_{S_1}(x_i)\}.$$

This uses the printed divisor $m$ for the $m + 1$ indices of $S_1$.

The definition takes arbitrary natural numbers $d$, $m$ and $K$. The rank $K = 0$ is read as $1$,
every radius is $0$ when $K > m$, and the quotient by $m = 0$ is $0$.

Source: M. Zhao and V. Saligrama, *Anomaly Detection with Score functions based on Nearest Neighbor
Graphs*, Advances in Neural Information Processing Systems 22 (2009), §2, pp. 2–3, and §3, split
before Theorem 2 and uniform case after it, p. 5, Lemma 5 and metric after its proof, p. 7. -/
noncomputable def splitSampleKLPEScore {d m : ℕ} (K : ℕ)
    (x : Fin (2 * m + 1) → NearestNeighborCube d) (η : NearestNeighborCube d) : ℝ :=
  let S₁ : Fin (m + 1) → NearestNeighborCube d := fun i => x ⟨i, by omega⟩
  let S₂ : Fin m → NearestNeighborCube d := fun j => x ⟨m + 1 + j, by omega⟩
  let ηS₂ : Fin (m + 1) → NearestNeighborCube d := Fin.cons η S₂
  (∑ i, if knnDistance ηS₂ K 0 ≤ knnDistance S₁ K i then (1 : ℝ) else 0) / m

end Domains.ComputerScience.MachineLearning
