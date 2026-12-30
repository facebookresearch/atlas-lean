/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.SClubDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Complexity.NPComplete.SClubMemNP
import CSLibExt.Complexity.NPComplete.SClubSatDecPolyManyOneRedSClub
import CSLibExt.Computability.Complexity.Basic
import CSLibExt.Computability.Complexity.SatVerifierTM

/-!
# s-CLUB is NP-complete for every fixed s ≥ 2
-/

namespace MetaMathlibExt.Complexity.NPComplete.SClub

/-- **s-CLUB is NP-complete for every fixed `s ≥ 2`.** For every natural number `s ≥ 2`, this
decision problem over bitstrings belongs to NP, and every decision problem in NP has a
polynomial-time many-one reduction to it. An instance is a simple graph on the vertices
`0, …, n - 1`, given by `n` and an edge list without loops or repeated edges, and a positive integer
`K`, and the question is whether some set of at least `K` vertices induces a subgraph of diameter at
most `s`, where a disconnected subgraph has infinite diameter; bitstrings that encode no such
instance are rejected.

Source: B. Balasundaram, S. Butenko and S. Trukhanov, "Novel approaches for analyzing biological
networks", Journal of Combinatorial Optimization 10(1) (2005), 23-39, doi:10.1007/s10878-005-1857-x;
S. Hartung, C. Komusiewicz and A. Nichterlein, "On structural parameterizations for the 2-club
problem", SOFSEM 2013, Lecture Notes in Computer Science 7741 (2013), 233-243,
doi:10.1007/978-3-642-35843-2_21 (Section 1). -/
public theorem sClub_npComplete (s : ℕ) (hs : 2 ≤ s) : Cslib.Complexity.NPComplete (sClubDec s) :=
  Cslib.Complexity.NPComplete.mk (sClub_mem_NP s hs)
    (Cslib.Complexity.NPHard.of_polyManyOneRed
      Cslib.Complexity.SatVerifier.Machine.cook_levin_SAT_np_complete.2
      (satDec_polyManyOneRed_sClub s hs))

end MetaMathlibExt.Complexity.NPComplete.SClub
