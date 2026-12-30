/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Complexity.NPComplete.L21LabelingFixedSpanDefs
import CSLibExt.Computability.Complexity.Basic
import CSLibExt.Computability.Complexity.SatVerifierTM
import CSLibExt.Complexity.NPComplete.L21LabelingFixedSpanHardness
import CSLibExt.Complexity.NPComplete.L21LabelingFixedSpanMemNP

/-!
# L(2,1)-LABELING WITH FIXED SPAN K is NP-complete for every fixed K ≥ 4
-/

namespace MetaMathlibExt.Complexity.NPComplete.L21LabelingFixedSpan

/-- **L(2,1)-LABELING WITH FIXED SPAN K is NP-complete for every fixed K ≥ 4.** For each fixed
natural number `K ≥ 4`, labels lie in `{0, …, K}`. Adjacent vertices need labels at least two
apart, and distinct vertices with a common neighbor need different labels. The decision problem
on bitstrings belongs to NP, and every decision problem in NP has a polynomial-time many-one
reduction to it.

Source: J. Fiala, T. Kloks and J. Kratochvíl, "Fixed-parameter complexity of λ-labelings",
Discrete Applied Mathematics 113 (2001), 59-72, doi:10.1016/S0166-218X(00)00387-5. -/
public theorem l21LabelingFixedSpan_npComplete (K : ℕ) (hK : 4 ≤ K) :
    Cslib.Complexity.NPComplete (l21LabelingFixedSpanDec K) :=
  Cslib.Complexity.NPComplete.mk (l21LabelingFixedSpan_mem_NP K)
    (Cslib.Complexity.NPHard.of_polyManyOneRed
      Cslib.Complexity.SatVerifier.Machine.cook_levin_SAT_np_complete.2
      (satDec_polyManyOneRed_l21LabelingFixedSpan K hK))

end MetaMathlibExt.Complexity.NPComplete.L21LabelingFixedSpan
