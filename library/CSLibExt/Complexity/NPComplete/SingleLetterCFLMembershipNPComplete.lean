/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.SingleLetterCFLMembershipDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Complexity.NPComplete.SingleLetterCFLMembershipHardness
import CSLibExt.Complexity.NPComplete.SingleLetterCFLMembershipMemNP
import CSLibExt.Computability.Complexity.Basic
import CSLibExt.Computability.Complexity.Karp.SubsetSumComplete

/-!
# SINGLE-LETTER CONTEXT-FREE LANGUAGE MEMBERSHIP is NP-complete
-/

namespace MetaMathlibExt.Complexity.NPComplete.SingleLetterCFLMembership

/-- **SINGLE-LETTER CONTEXT-FREE LANGUAGE MEMBERSHIP is NP-complete.** This decision problem over
bitstrings belongs to NP, and every decision problem in NP has a polynomial-time many-one reduction
to it. An instance is a context-free grammar `G` over the one-letter alphabet `{0}` and a positive
integer `K`, and the question is whether `G` generates the word `0ᴷ`; `K` is given in binary, so the
word itself is not part of the instance, and bitstrings that encode no such instance are rejected.

Source: D. S. Johnson, "The NP-completeness column: an ongoing guide", J. Algorithms 4 (1983),
87-100, doi:10.1016/0196-6774(83)90038-X, problem [2] SINGLE-LETTER CONTEXT-FREE LANGUAGE MEMBERSHIP
(reference: Huynh at FOCS-82; transformation from SUBSET SUM); D. T. Huynh, "Deciding the
inequivalence of context-free grammars with 1-letter terminal alphabet is Σ₂ᵖ-complete", Proc. 23rd
Annual Symposium on Foundations of Computer Science (1982), 21-31, doi:10.1109/SFCS.1982.65, and
Theoretical Computer Science 33 (1984), 305-326, doi:10.1016/0304-3975(84)90092-6. -/
public theorem singleLetterCFLMembership_npComplete :
    Cslib.Complexity.NPComplete singleLetterCFLMembershipDec :=
  Cslib.Complexity.NPComplete.mk singleLetterCFLMembership_mem_NP
    (Cslib.Complexity.NPHard.of_polyManyOneRed Cslib.Complexity.Karp.subsetSumDec_npComplete.2
      subsetSumDec_polyManyOneRed_singleLetterCFLMembership)

end MetaMathlibExt.Complexity.NPComplete.SingleLetterCFLMembership
