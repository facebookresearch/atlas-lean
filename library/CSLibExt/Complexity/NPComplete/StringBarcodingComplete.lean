/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.StringBarcoding
import CSLibExt.Complexity.NPComplete.StringBarcodingMemNP
import CSLibExt.Computability.Complexity.Basic
import CSLibExt.Computability.Complexity.SatVerifierTM

/-! # STRING BARCODING is NP-complete -/

namespace MetaMathlibExt.Complexity.NPComplete.StringBarcoding

/-- **STRING BARCODING is NP-complete.** The decision problem over bitstrings belongs to NP, and
every decision problem in NP has a polynomial-time many-one reduction to it.

Source: G. Lancia and R. Rizzi, "The approximability of the String Barcoding problem",
Algorithms for Molecular Biology 1 (2006), article 12, doi:10.1186/1748-7188-1-12 (problem
introduced by S. Rash and D. Gusfield, "String barcoding: uncovering optimal virus signatures",
RECOMB 2002, doi:10.1145/565196.565229). -/
public theorem stringBarcoding_npComplete :
    Cslib.Complexity.NPComplete stringBarcodingDec :=
  Cslib.Complexity.NPComplete.mk stringBarcoding_mem_NP
    (Cslib.Complexity.NPHard.of_polyManyOneRed
      Cslib.Complexity.SatVerifier.Machine.cook_levin_SAT_np_complete.2
      satDec_polyManyOneRed_stringBarcoding)

end MetaMathlibExt.Complexity.NPComplete.StringBarcoding
