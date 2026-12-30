/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.MaximumKPlexDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Complexity.NPComplete.MaximumKPlexHardness
import CSLibExt.Complexity.NPComplete.MaximumKPlexMemNP
import CSLibExt.Computability.Complexity.Basic
import CSLibExt.Computability.Complexity.SatVerifierTM

/-!
# MAXIMUM K-PLEX is NP-complete for every fixed k ≥ 1
-/

namespace MetaMathlibExt.Complexity.NPComplete.MaximumKPlex

/-- **MAXIMUM K-PLEX is NP-complete for every fixed `k ≥ 1`.** For every natural number `k ≥ 1`,
this decision problem over bitstrings belongs to NP, and every decision problem in NP has a
polynomial-time many-one reduction to it. An instance is a simple graph on the vertices
`0, …, n - 1`, given by `n` and an edge list without loops or repeated edges, and a positive integer
`c`, and the question is whether some set `S` of exactly `c` vertices is a `k`-plex, that is,
whether every vertex of `S` is adjacent to at least `|S| - k` vertices of `S`; bitstrings that
encode no such instance are rejected.

Source: B. Balasundaram, S. Butenko and I. V. Hicks, "Clique relaxations in social network analysis:
the maximum k-plex problem", Operations Research 59(1) (2011), 133-142, doi:10.1287/opre.1100.0851.
-/
public theorem maximumKPlex_npComplete (k : ℕ) (hk : 1 ≤ k) :
    Cslib.Complexity.NPComplete (maximumKPlexDec k) :=
  Cslib.Complexity.NPComplete.mk (maximumKPlex_mem_NP k hk)
    (Cslib.Complexity.NPHard.of_polyManyOneRed
      Cslib.Complexity.SatVerifier.Machine.cook_levin_SAT_np_complete.2
      (satDec_polyManyOneRed_maximumKPlex k hk))

end MetaMathlibExt.Complexity.NPComplete.MaximumKPlex
