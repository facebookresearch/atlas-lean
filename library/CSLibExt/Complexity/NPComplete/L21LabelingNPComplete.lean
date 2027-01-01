/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Complexity.NPComplete.L21LabelingDefs
import CSLibExt.Computability.Complexity.Basic
import CSLibExt.Computability.Complexity.SatVerifierTM
import CSLibExt.Complexity.NPComplete.L21LabelingMemNP
import CSLibExt.Complexity.NPComplete.L21LabelingSatDecPolyManyOneRedL21Labeling

/-!
# L(2,1)-LABELING is NP-complete
-/

namespace MetaMathlibExt.Complexity.NPComplete.L21Labeling

/-- **L(2,1)-LABELING is NP-complete.** The input consists of a nonempty simple graph and a
positive span bound `K`. Labels lie in `{0, …, K}`; they differ by at least two on edges and are
distinct at distance two. The decision problem on bitstrings belongs to NP, and every decision
problem in NP has a polynomial-time many-one reduction to it.

Source: J. R. Griggs and R. K. Yeh, "Labelling graphs with a condition at distance 2", SIAM
Journal on Discrete Mathematics 5 (1992), 586-595, doi:10.1137/0405048. J. Fiala, T. Kloks and
J. Kratochvíl, "Fixed-parameter complexity of λ-labelings", Discrete Applied Mathematics 113
(2001), 59-72, doi:10.1016/S0166-218X(00)00387-5. -/
public theorem l21Labeling_npComplete :
    Cslib.Complexity.NPComplete l21LabelingDec :=
  Cslib.Complexity.NPComplete.mk l21Labeling_mem_NP
    (Cslib.Complexity.NPHard.of_polyManyOneRed
      Cslib.Complexity.SatVerifier.Machine.cook_levin_SAT_np_complete.2
      satDec_polyManyOneRed_l21Labeling)

end MetaMathlibExt.Complexity.NPComplete.L21Labeling
