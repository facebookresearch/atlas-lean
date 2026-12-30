/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Domains.Biology.PopulationDynamics.MegastarMoranAmplifiers

/-!
# The extinction estimate for the amplifying family of megastars

The missing proof is the quantitative coupling and concentration argument of §6: it is not
an assumption in the model or a consequence of row stochasticity. The order, arcs, extinction
probability and the converse bound all use the same directed birth-death chain.
-/

@[expose] public section

namespace WantedExt.Biology.PopulationDynamics.Megastar

open Domains.Biology.PopulationDynamics.Megastar
open Domains.Biology.Ecology.MoranAmplifierBounds (moranExtinctionProb)

/-- **Upper bound on extinction for the strongly amplifying megastar family.**
For every mutant fitness `r > 1` there is a vertex-count threshold `N` depending on `r`.
Take any `ℓ ≥ 2` branches, reservoir size `m = ℓ` and clique size `k = ⌈(log ℓ)^23⌉`, where
`log` is natural. If the number of vertices `n = ℓ(m + k + 1) + 1` is at least `N`, extinction
from one uniformly placed mutant under fitness-proportional birth and uniform dispersal to
an out-neighbour has probability at most `(log n)^23 / √n`.

Sources: Galanis, Göbel, Goldberg, Lapinskas and Richerby, *Amplifiers for the Moran Process*,
J. ACM 64 (2017), doi:10.1145/3019609; arXiv:1512.05632v2, Definition 5 and Theorem 6;
§6, Theorem 75 and Lemma 77. -/
public theorem_wanted extinction_le_log_pow_div_sqrt :
    ∀ r : ℝ, 1 < r → ∃ N : ℕ, ∀ ℓ ≥ 2, let n := Fintype.card (Vertex (cliqueSize ℓ) ℓ ℓ)
      N ≤ n → moranExtinctionProb (Adj (k := cliqueSize ℓ) (ℓ := ℓ) (m := ℓ)) r ≤
        (Real.log n) ^ 23 / Real.sqrt n

end WantedExt.Biology.PopulationDynamics.Megastar
