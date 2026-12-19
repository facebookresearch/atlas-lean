/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.CookLevin
public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Complexity.NPComplete.MinBisectionDefs
import CSLibExt.Computability.Complexity.Basic
import CSLibExt.Computability.Complexity.Karp.CliqueComplete
import CSLibExt.Complexity.NPComplete.MinBisection.Internal.Reduction

/-!
# SAT reduces to MINIMUM BISECTION

A polynomial-time many-one reduction from SAT (`Cslib.CookLevin.satDec`) to MINIMUM BISECTION
(`minBisectionDec`), obtained by composing the repository's SAT-to-CLIQUE reduction
(`Cslib.Complexity.Karp.satDec_polyManyOneRed_cliqueDec`) with a polynomial-time many-one
reduction from CLIQUE to MINIMUM BISECTION.

Given a valid CLIQUE instance `(k, n, bits)` with `b = (pairs n).length` and `k ≤ n`, the
CLIQUE-to-MINIMUM-BISECTION map builds an undirected graph on `2 * M` vertices (where
`M = b + 2 * n + 2`) partitioned into the original vertex set `V = [0, n)` and two anchor cliques
`C = [n, n + M_C)` of size `M_C = b + n + k + 2` and `D = [n + M_C, 2 * M)` of size
`M_D = b + n + (n - k) + 2`. For each pair `i < j < n`, the graph contains edge `(i, j)` if
`{i, j}` is an edge of the input graph and otherwise the two balancing edges `(j, n + i)` and
`(i, n + j)` joining `V` to `C`. With cut bound `K = k * (n - k)`, neither anchor clique can be
split and both cannot lie on the same side; up to complementation, `D ⊆ S`, `C ∩ S = ∅`, and
`|S ∩ V| = k`, where the crossing count is `k * (n - k)` plus twice the number of non-edges inside
`S ∩ V`. Malformed encodings and instances with `k > n` map to the empty bitstring (a no-instance).

The TM2 implementation reuses the per-edge encoder and pair-order utilities from
`CSLibExt.Computability.Complexity.DensestKSubgraph.Internal.Hardness.EmitEdge` and `Walk`,
together with `CSLibExt.Computability.Complexity.PolynomialEncoding.UnaryNat`, `Copy`, and `Frame`.

For the underlying NP-hardness result: M. R. Garey and D. S. Johnson, *Computers and
Intractability* (1979), MINIMUM BISECTION (not read; unverified). The reduction from CLIQUE
through the two-clique balancing construction above is derived here.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.MinBisection

/-- **SAT reduces to MINIMUM BISECTION.** The reduction is polynomial-time and preserves the
decision on every bit string.

For the underlying NP-hardness result: M. R. Garey and D. S. Johnson, *Computers and
Intractability* (1979), MINIMUM BISECTION. -/
public theorem satDec_polyManyOneRed_minBisection :
    Cslib.Complexity.PolyManyOneRed
      Cslib.CookLevin.satDec minBisectionDec :=
  Cslib.Complexity.PolyManyOneRed.trans
    Cslib.Complexity.Karp.satDec_polyManyOneRed_cliqueDec
    Cslib.Complexity.MinBisection.Internal.Reduction.cliqueDec_polyManyOneRed_minBisection

end MetaMathlibExt.Complexity.NPComplete.MinBisection
