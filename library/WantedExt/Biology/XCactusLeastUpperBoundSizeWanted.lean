/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import Mathlib
public import MathlibExt.Combinatorics.Graph.XCactus

@[expose] public section

namespace WantedExt.Biology.XCactusLeastUpperBoundSizeWanted

open Sym2

open MathlibExt.Combinatorics.Graph

/-- **Size bound for least upper bounds of $X$-cactuses.** Let $X$ be a finite
taxon set and let $\mathcal N_1,\ldots,\mathcal N_m$ be $X$-cactuses, with
$m \ge 1$. Suppose $\mathcal N_i \le \mathcal N$ for every $i$, and no upper
bound strictly below $\mathcal N$ in the contraction order is an upper bound
of this family. Then
$|\mathcal C(\mathcal N)| \le \left|\bigcup_{i=1}^{m}\mathcal C(\mathcal N_i)\right|$.

Andrew Francis, Katharina T. Huber, Vincent Moulton and Taoyang Wu,
“Encoding and ordering X-cactuses,” *Advances in Applied Mathematics* 142
(2023), 102414; arXiv:2109.03183, §6, Theorem 6.1. -/
theorem_wanted ncard_circularPartitions_le_ncard_iUnion
    {X : Type*} [_hX : Finite X] {m : ℕ} (_hm : 1 ≤ m)
    (family : Fin m → XCactus X) (N : XCactus X)
    (_hupper : ∀ i, ContractionLE (family i) N)
    (_hminimal : ∀ U : XCactus X, (∀ i, ContractionLE (family i) U) →
      ContractionLE U N → ContractionLE N U) :
    (circularPartitions N).ncard ≤ (⋃ i, circularPartitions (family i)).ncard

end WantedExt.Biology.XCactusLeastUpperBoundSizeWanted
