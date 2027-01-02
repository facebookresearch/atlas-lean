/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.TriangleFreeKColorabilityDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Complexity.NPComplete.SatDecPolyManyOneRedTriangleFreeKColorability
import CSLibExt.Complexity.NPComplete.TriangleFreeKColorabilityMemNP
import CSLibExt.Computability.Complexity.Basic
import CSLibExt.Computability.Complexity.SatVerifierTM

/-!
# k-COLORABILITY OF TRIANGLE-FREE GRAPHS is NP-complete for every fixed k ≥ 3
-/

namespace MetaMathlibExt.Complexity.NPComplete.TriangleFreeKColorability

/-- **k-COLORABILITY OF TRIANGLE-FREE GRAPHS is NP-complete for every fixed `k ≥ 3`.** For every
natural number `k ≥ 3`, this decision problem over bitstrings belongs to NP, and every decision
problem in NP has a polynomial-time many-one reduction to it. An instance is a simple graph on the
vertices `0, …, n - 1`, given by `n` and an edge list without loops or repeated edges, that contains
no triangle, together with the number `k`, and the question is whether the vertices can be colored
with `k` colors so that adjacent vertices receive different colors; bitstrings that encode no such
instance are rejected.

Source: M. R. Garey and D. S. Johnson, *Computers and Intractability: A Guide to the Theory of
NP-Completeness*, W. H. Freeman (1979), problem [GT4] GRAPH K-COLORABILITY; F. Maffray and
M. Preissmann, "On the NP-completeness of the k-colorability problem for triangle-free graphs",
Discrete Mathematics 162 (1996), 313-317, doi:10.1016/S0012-365X(97)89267-9; M. Kamiński and
V. V. Lozin, "Coloring edges and vertices of graphs without short or long cycles", Contributions to
Discrete Mathematics 2 (2007), 61-66, doi:10.55016/ojs/cdm.v2i1.61890, Theorem 2.3. -/
public theorem triangleFreeKColorability_npComplete (k : ℕ) (hk : 3 ≤ k) :
    Cslib.Complexity.NPComplete (triangleFreeKColorabilityDec k) :=
  Cslib.Complexity.NPComplete.mk (triangleFreeKColorability_mem_NP k)
    (Cslib.Complexity.NPHard.of_polyManyOneRed
      Cslib.Complexity.SatVerifier.Machine.cook_levin_SAT_np_complete.2
      (satDec_polyManyOneRed_triangleFreeKColorability k hk))

end MetaMathlibExt.Complexity.NPComplete.TriangleFreeKColorability
