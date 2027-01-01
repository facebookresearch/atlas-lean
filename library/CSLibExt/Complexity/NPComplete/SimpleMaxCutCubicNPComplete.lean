/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.SimpleMaxCutCubicDefs
import CSLibExt.Complexity.NPComplete.SimpleMaxCutCubicHardness
import CSLibExt.Complexity.NPComplete.SimpleMaxCutCubicMemNP
import CSLibExt.Computability.Complexity.Basic
import CSLibExt.Computability.Complexity.SatVerifierTM

/-!
# MAXIMUM CUT ON CUBIC GRAPHS is NP-complete
-/

namespace MetaMathlibExt.Complexity.NPComplete.SimpleMaxCutCubic

/-- **MAXIMUM CUT ON CUBIC GRAPHS is NP-complete.** The following problem belongs to NP, and every
decision problem in NP reduces to it by a polynomial-time many-one reduction: given a graph in which
every vertex has degree 3 and a positive integer `K`, can the vertices be split into two sets with
at least `K` edges between them?

Source: P. Berman and M. Karpinski, "On some tighter inapproximability results (extended abstract)",
Automata, Languages and Programming (ICALP 1999), LNCS 1644 (1999), 200-209,
doi:10.1007/3-540-48523-6_17 (approximating MAX CUT on 3-regular graphs within some constant factor
below 1 is NP-hard). J. Díaz and G. B. Mertzios, "Minimum bisection is NP-hard on unit disk graphs",
Information and Computation 256 (2017), 83-92, doi:10.1016/j.ic.2017.04.010, proof of Lemma 1
(citing M. Yannakakis, "Node- and edge-deletion NP-complete problems", STOC 1978, 253-264,
doi:10.1145/800133.804355). -/
public theorem simpleMaxCutCubic_npComplete : Cslib.Complexity.NPComplete simpleMaxCutCubicDec :=
  Cslib.Complexity.NPComplete.mk simpleMaxCutCubic_mem_NP
    (Cslib.Complexity.NPHard.of_polyManyOneRed
      Cslib.Complexity.SatVerifier.Machine.cook_levin_SAT_np_complete.2
      satDec_polyManyOneRed_simpleMaxCutCubic)

end MetaMathlibExt.Complexity.NPComplete.SimpleMaxCutCubic
