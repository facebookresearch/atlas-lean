/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.SymmetricLatinSquareCompletionDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Complexity.NPComplete.SymmetricLatinSquareCompletionHardness
import CSLibExt.Complexity.NPComplete.SymmetricLatinSquareCompletionMemNP
import CSLibExt.Computability.Complexity.Basic
import CSLibExt.Computability.Complexity.SatVerifierTM

/-! # SYMMETRIC LATIN SQUARE COMPLETION is NP-complete -/

namespace MetaMathlibExt.Complexity.NPComplete.SymmetricLatinSquareCompletion

/-- **SYMMETRIC LATIN SQUARE COMPLETION is NP-complete.** The decision problem over bitstrings
belongs to NP, and every decision problem in NP has a polynomial-time many-one reduction to it.

Source: C. J. Colbourn, "Embedding partial Steiner triple systems is NP-complete", Journal of
Combinatorial Theory, Series A 35 (1983), 100-105, doi:10.1016/0097-3165(83)90031-6. -/
public theorem symmetricLatinSquareCompletion_npComplete :
    Cslib.Complexity.NPComplete symmetricLatinSquareCompletionDec :=
  Cslib.Complexity.NPComplete.mk symmetricLatinSquareCompletion_mem_NP
    (Cslib.Complexity.NPHard.of_polyManyOneRed
      Cslib.Complexity.SatVerifier.Machine.cook_levin_SAT_np_complete.2
      satDec_polyManyOneRed_symmetricLatinSquareCompletion)

end MetaMathlibExt.Complexity.NPComplete.SymmetricLatinSquareCompletion
