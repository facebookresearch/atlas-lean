/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.LinearHypergraph.Reservoir.Graph
public import MathlibExt.Combinatorics.LinearHypergraph.Reservoir.Random
public import MathlibExt.Combinatorics.LinearHypergraph.Reservoir.Regularise
public import MathlibExt.Combinatorics.LinearHypergraph.Reservoir.Regularising

/-!
# Reservoirs (Section 10)

Section 10 of D. Y. Kang, T. Kelly, D. Kühn, A. Methuku and D. Osthus, *A proof of the
Erdős–Faber–Lovász conjecture*, Ann. of Math. 198 (2023), 537–618 (arXiv:2101.04698),
numbered as in arXiv v2.

## Main results

* `prop_10_3`: Proposition 10.3, a pseudorandom reservoir and an absorber exist
  (`Reservoir/Random.lean`).
* `lemma_10_4`: Lemma 10.4, an absorber extends to a regularising reservoir
  (`Reservoir/Regularising.lean`).
* `lemma_10_6`: Lemma 10.6, the regularising lemma (`Reservoir/Regularise.lean`).
-/
