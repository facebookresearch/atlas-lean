/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import all CSLibExt.Complexity.NPComplete.IndependentDominatingSetBipartiteMemNP

/-!
# Tests for the NP verifier of INDEPENDENT DOMINATING SET on bipartite graphs

The instances are the path `0 - 1 - 2 - 3` with a bound. The verifier of NP membership runs on the
encoded instance and an encoded certificate. The certificate `good` colours the path `0, 1, 0, 1`
and lists the vertices `0` and `2` outside the set `{1, 3}`.
-/

namespace MetaMathlibExt.Complexity.NPComplete.IndependentDominatingSetBipartite

open MetaMathlibExt BitstringEncoding
open MetaMathlibExt.Complexity.NPComplete.IndependentDominatingSet

private abbrev path (K : ℕ) : IndependentDominatingSetInstance := (4, [(0, 1), (1, 2), (2, 3)], K)

private abbrev good : Witness := ([(0, 1), (1, 0), (0, 1)], 2, [0, 2], [0, 1])

-- With bound `2` the set `{1, 3}` meets the bound exactly, and the certificate is accepted.
private theorem accepted : verifier (bitEncode (path 2), bitEncode good) = true := by
  decide +kernel

-- The accepted certificate gives a well-formed instance with an independent dominating set.
example : DominatingSetBipartite.WellFormed (path 2) ∧
    IndependentDominatingSetFeasible (path 2) := by
  have hd : bitDecode (α := IndependentDominatingSetInstance × Witness)
      (delimit (bitEncode (path 2)) ++ bitEncode good) = some (path 2, good) :=
    bitDecode_bitEncode (path 2, good)
  have hc : checks (delimit (bitEncode (path 2)) ++ bitEncode good) = true := by
    simpa [verifier, hd] using accepted
  exact sound ((checks_iff hd).mp hc)

-- With bound `1` the same certificate is rejected.
example : verifier (bitEncode (path 1), bitEncode good) = false := by
  decide +kernel

-- Listing `0` twice, with the count recomputed to `3`, is rejected.
example : verifier (bitEncode (path 2),
    bitEncode (([(0, 1), (1, 0), (0, 1)], 3, [0, 0, 2], [0, 1, 2]) : Witness)) = false := by
  decide +kernel

-- With bound `3`, the set `{0, 1, 3}` meets the bound but contains the edge `(0, 1)`.
example : verifier (bitEncode (path 3),
    bitEncode (([(0, 1), (1, 0), (0, 1)], 1, [2], [0]) : Witness)) = false := by
  decide +kernel

-- A certificate that does not decode is rejected.
example : verifier (bitEncode (path 2), [true]) = false := by
  decide +kernel

example : independentDominatingSetBipartiteDec ∈ Cslib.Complexity.NP :=
  independentDominatingSetBipartite_mem_NP

end MetaMathlibExt.Complexity.NPComplete.IndependentDominatingSetBipartite
