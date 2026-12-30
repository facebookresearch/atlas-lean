/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.VertexKCutDefs
import CSLibExt.Complexity.NPComplete.VertexKCutMemNP
import CSLibExt.Complexity.NPComplete.VertexKCutSatDecPolyManyOneRedVertexKCut
import CSLibExt.Computability.Complexity.Basic
import CSLibExt.Computability.Complexity.SatVerifierTM

/-!
# VERTEX K-CUT is NP-complete
-/

namespace MetaMathlibExt.Complexity.NPComplete.VertexKCut

/-- **VERTEX K-CUT is NP-complete.** The following problem belongs to NP, and every decision problem
in NP reduces to it by a polynomial-time many-one reduction: given a graph with vertex weights in
`ℕ`, a list of pairs of vertices `(sᵢ, tᵢ)`, and a positive integer `K`, is there a set of vertices
of total weight at most `K` that contains no `sᵢ` or `tᵢ` and whose deletion disconnects each `sᵢ`
from `tᵢ`?

Source: P. Crescenzi and V. Kann (eds.), *A compendium of NP optimization problems* (web edition,
2000), problem MINIMUM VERTEX K-CUT, citing N. Garg, V. V. Vazirani and M. Yannakakis, "Multiway
cuts in directed and node weighted graphs", Proc. 21st ICALP, Lecture Notes in Computer Science 820
(1994), 487-498, doi:10.1007/3-540-58201-0_92; journal version: "Multiway cuts in node weighted
graphs", Journal of Algorithms 50 (2004), 49-61, doi:10.1016/S0196-6774(03)00111-1. M. Johnson, B.
Martin, S. Pandey, D. Paulusma, S. Smith and E. J. van Leeuwen, "Edge Multiway Cut and Node Multiway
Cut are hard for planar subcubic graphs", Algorithmica 88 (2026), article 66,
doi:10.1007/s00453-026-01412-5 (NODE MULTIWAY CUT, the special case in which the pairs are all pairs
of a terminal set `T`, every weight is `1` and `C ⊆ V \ T`, is NP-complete, even for planar graphs
of maximum degree 3; NP-completeness for `|T| = 3` is credited there to Garg, Vazirani and
Yannakakis). -/
public theorem vertexKCut_npComplete : Cslib.Complexity.NPComplete vertexKCutDec :=
  Cslib.Complexity.NPComplete.mk vertexKCut_mem_NP
    (Cslib.Complexity.NPHard.of_polyManyOneRed
      Cslib.Complexity.SatVerifier.Machine.cook_levin_SAT_np_complete.2
      satDec_polyManyOneRed_vertexKCut)

end MetaMathlibExt.Complexity.NPComplete.VertexKCut
