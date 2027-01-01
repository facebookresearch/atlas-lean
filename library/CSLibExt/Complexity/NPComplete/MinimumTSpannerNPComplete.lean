/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.MinimumTSpannerDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Complexity.NPComplete.MinimumTSpannerHardness
import CSLibExt.Complexity.NPComplete.MinimumTSpannerMemNP
import CSLibExt.Computability.Complexity.Basic
import CSLibExt.Computability.Complexity.SatVerifierTM

/-!
# MINIMUM t-SPANNER is NP-complete for every fixed t ≥ 2
-/

namespace MetaMathlibExt.Complexity.NPComplete.MinimumTSpanner

/-- **MINIMUM t-SPANNER is NP-complete for every fixed `t ≥ 2`.** For every natural number `t ≥ 2`,
this decision problem over bitstrings belongs to NP, and every decision problem in NP has a
polynomial-time many-one reduction to it. An instance is a connected simple graph `G` on the
vertices `0, …, n - 1`, given by `n` and an edge list without loops or repeated edges, and a
positive integer `K`, and the question is whether `G` has a spanning subgraph `H` with at most `K`
edges such that `d_H(u, v) ≤ t · d_G(u, v)` for all vertices `u` and `v`; bitstrings that encode no
such instance are rejected.

Source: D. Peleg and A. A. Schäffer, "Graph spanners", Journal of Graph Theory 13(1) (1989), 99-116,
doi:10.1002/jgt.3190130114 (t = 2); L. Cai, "NP-completeness of minimum spanner problems", Discrete
Applied Mathematics 48(2) (1994), 187-194, doi:10.1016/0166-218X(94)90073-6 (every fixed t ≥ 2);
both restated in R. Ahmed, G. Bodwin, F. Darabi Sahneh, K. Hamm, M. J. Latifi Jebelli, S. Kobourov
and R. Spence, "Graph spanners: A tutorial review", Computer Science Review 37 (2020), 100253,
doi:10.1016/j.cosrev.2020.100253 (arXiv:1909.03152), Section 3.1. -/
public theorem minimumTSpanner_npComplete (t : ℕ) (ht : 2 ≤ t) :
    Cslib.Complexity.NPComplete (minimumTSpannerDec t) :=
  Cslib.Complexity.NPComplete.mk (minimumTSpanner_mem_NP t)
    (Cslib.Complexity.NPHard.of_polyManyOneRed
      Cslib.Complexity.SatVerifier.Machine.cook_levin_SAT_np_complete.2
      (satDec_polyManyOneRed_minimumTSpanner t ht))

end MetaMathlibExt.Complexity.NPComplete.MinimumTSpanner
