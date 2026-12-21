/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.BalancedMinimumEvolutionDefs
public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Computability.Complexity.Karp.Color
import CSLibExt.Complexity.NPComplete.BalancedMinimumEvolution.Reduction
import CSLibExt.Complexity.NPComplete.BalancedMinimumEvolution.Machine

/-!
# 3-COLOR reduces to BALANCED MINIMUM EVOLUTION

This module proves `col3Dec_polyManyOneRed_balancedMinimumEvolution`, combining the correctness of
the reduction map `reduceBME`
(`CSLibExt.Complexity.NPComplete.BalancedMinimumEvolution.Reduction`) with its polynomial-time
multi-stack Turing machine (`CSLibExt.Complexity.NPComplete.BalancedMinimumEvolution.Machine`).

Source: S. Fiorini and G. Joret, "Approximating the balanced minimum evolution problem",
arXiv:1104.1080, Section 3, Theorem 3.1 (published in Operations Research Letters 40 (2012),
31-35, doi:10.1016/j.orl.2011.10.003 (not read; unverified)).
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.BalancedMinimumEvolution

/-- **3-COLOR reduces to BALANCED MINIMUM EVOLUTION.** The reduction is polynomial-time and
preserves the decision on every bit string.

For the underlying NP-hardness result: Fiorini and Joret (2012), Theorem 3.1. -/
public theorem col3Dec_polyManyOneRed_balancedMinimumEvolution :
    Cslib.Complexity.PolyManyOneRed
      Cslib.Complexity.Karp.col3Dec balancedMinimumEvolutionDec :=
  ⟨reduceBME, isPolyTime_reduceBME, col3Dec_eq_balancedMinimumEvolutionDec_reduceBME⟩

end MetaMathlibExt.Complexity.NPComplete.BalancedMinimumEvolution
