/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.TreeTSpannerDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Complexity.NPComplete.TreeTSpannerHardness
import CSLibExt.Complexity.NPComplete.TreeTSpannerMemNP
import CSLibExt.Computability.Complexity.Basic
import CSLibExt.Computability.Complexity.SatVerifierTM

/-!
# TREE t-SPANNER is NP-complete for every fixed t ≥ 4
-/

namespace MetaMathlibExt.Complexity.NPComplete.TreeTSpanner

/-- **TREE t-SPANNER is NP-complete for every fixed `t ≥ 4`.** For every natural number `t ≥ 4`,
this decision problem over bitstrings belongs to NP, and every decision problem in NP has a
polynomial-time many-one reduction to it. An instance is a simple graph `G` on the vertices
`0, …, n - 1`, given by `n` and an edge list without loops or repeated edges, and the question is
whether `G` has a tree `t`-spanner, that is, a spanning tree `T` with `d_T(u, v) ≤ t · d_G(u, v)`
for all vertices `u` and `v`; bitstrings that encode no such instance are rejected.

Source: [L. Cai and D. G. Corneil, *Tree spanners*, SIAM Journal on Discrete Mathematics 8 (1995),
359-387 (NP-completeness for fixed `t ≥ 4`)][cai1995treespanners]; [I. Papoutsakis, *Tree spanners
of bounded degree graphs*, arXiv:1503.06822v5 (Section 1, attribution of NP-completeness for each
`t ≥ 4`; Section 2, Definition 1, definition of a tree `t`-spanner)][papoutsakis2016bounded]. -/
public theorem treeTSpanner_npComplete (t : ℕ) (ht : 4 ≤ t) :
    Cslib.Complexity.NPComplete (treeTSpannerDec t) :=
  Cslib.Complexity.NPComplete.mk (treeTSpanner_mem_NP t ht)
    (Cslib.Complexity.NPHard.of_polyManyOneRed
      Cslib.Complexity.SatVerifier.Machine.cook_levin_SAT_np_complete.2
      (satDec_polyManyOneRed_treeTSpanner t ht))

end MetaMathlibExt.Complexity.NPComplete.TreeTSpanner
