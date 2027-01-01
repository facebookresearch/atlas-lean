/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Complexity.NPComplete.CodeGenerationWithAddressExpressionsDefs
import CSLibExt.Computability.Complexity.Basic
import CSLibExt.Computability.Complexity.Karp.ThreeSatComplete
import CSLibExt.Complexity.NPComplete.CodeGenerationWithAddressExpressionsHardness
import CSLibExt.Complexity.NPComplete.CodeGenerationWithAddressExpressionsMemNP

/-!
# CODE GENERATION WITH ADDRESS EXPRESSIONS is NP-complete
-/

namespace MetaMathlibExt.Complexity.NPComplete.CodeGenerationWithAddressExpressions

/-- **CODE GENERATION WITH ADDRESS EXPRESSIONS is NP-complete.** The decision problem on
bitstrings belongs to NP, and every decision problem in NP has a polynomial-time many-one
reduction to it.

Source: M. R. Garey and D. S. Johnson, *Computers and Intractability: A Guide to the Theory of
NP-Completeness*, W. H. Freeman (1979), problem [PO7] CODE GENERATION WITH ADDRESS EXPRESSIONS,
pp. 273-274 (reference [Szymanski, 1978]; transformation from 3SAT).
T. G. Szymanski, "Assembling code for machines with span-dependent instructions",
Communications of the ACM 21 (1978), 300-308, doi:10.1145/359460.359474. -/
public theorem codeGenerationWithAddressExpressions_npComplete :
    Cslib.Complexity.NPComplete codeGenerationWithAddressExpressionsDec :=
  Cslib.Complexity.NPComplete.mk codeGenerationWithAddressExpressions_mem_NP
    (Cslib.Complexity.NPHard.of_polyManyOneRed
      Cslib.Complexity.Karp.sat3Dec_npComplete.2
      sat3Dec_polyManyOneRed_codeGenerationWithAddressExpressions)

end MetaMathlibExt.Complexity.NPComplete.CodeGenerationWithAddressExpressions
