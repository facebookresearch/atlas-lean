/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Complexity.NPComplete.IntervalGraphCompletionDefs
import CSLibExt.Computability.Complexity.Basic
import CSLibExt.Computability.Complexity.SatVerifierTM
import CSLibExt.Complexity.NPComplete.IntervalGraphCompletion
import CSLibExt.Complexity.NPComplete.IntervalGraphCompletionMemNP

/-!
# INTERVAL GRAPH COMPLETION is NP-complete
-/

namespace MetaMathlibExt.Complexity.NPComplete.IntervalGraphCompletion

/-- **INTERVAL GRAPH COMPLETION is NP-complete.** The decision problem on bitstrings belongs to
NP, and every decision problem in NP has a polynomial-time many-one reduction to it.

Source: M. R. Garey and D. S. Johnson, *Computers and Intractability: A Guide to the Theory of
NP-Completeness*, W. H. Freeman (1979), problem [GT35] INTERVAL GRAPH COMPLETION (credited there
to unpublished work of Garey, Gavril, and Johnson). K. Yamaguchi, T. Araki, and T. Kashiwabara,
"NP-completeness of interval graph completion from a path graph", Electronics and Communications
in Japan, Part III 78(6) (1995), 95-102, doi:10.1002/ecjc.4430780610. Y. Villanger, P. Heggernes,
C. Paul, and J. A. Telle, "Interval completion is fixed parameter tractable", SIAM Journal on
Computing 38(5) (2009), 2007-2020, doi:10.1137/070710913. -/
public theorem intervalGraphCompletion_npComplete :
    Cslib.Complexity.NPComplete intervalGraphCompletionDec :=
  Cslib.Complexity.NPComplete.mk intervalGraphCompletion_mem_NP
    (Cslib.Complexity.NPHard.of_polyManyOneRed
      Cslib.Complexity.SatVerifier.Machine.cook_levin_SAT_np_complete.2
      satDec_polyManyOneRed_intervalGraphCompletion)

end MetaMathlibExt.Complexity.NPComplete.IntervalGraphCompletion
