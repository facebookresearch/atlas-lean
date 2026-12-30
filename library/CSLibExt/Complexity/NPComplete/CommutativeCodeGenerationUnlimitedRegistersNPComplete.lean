/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Complexity.NPComplete.CommutativeCodeGenerationUnlimitedRegistersDefs
import CSLibExt.Computability.Complexity.Basic
import CSLibExt.Computability.Complexity.SatVerifierTM
import CSLibExt.Complexity.NPComplete.CommutativeCodeGenerationUnlimitedRegistersMemNP
import CSLibExt.Complexity.NPComplete.CommutativeCodeGenerationUnlimitedRegistersSatDecPolyManyOneRedCommutativeCodeGenerationUnlimitedRegisters

/-!
# COMMUTATIVE CODE GENERATION WITH UNLIMITED REGISTERS is NP-complete
-/

namespace MetaMathlibExt.Complexity.NPComplete.CommutativeCodeGenerationUnlimitedRegisters

/-- **COMMUTATIVE CODE GENERATION WITH UNLIMITED REGISTERS is NP-complete.** The decision
problem on bitstrings belongs to NP, and every decision problem in NP has a polynomial-time
many-one reduction to it.

Source: M. R. Garey and D. S. Johnson, *Computers and Intractability: A Guide to the Theory of
NP-Completeness*, W. H. Freeman (1979), problem [PO5] CODE GENERATION WITH UNLIMITED REGISTERS,
p. 273, comment (reference [Aho, Johnson, and Ullman, 1977b], a private communication).
A. V. Aho, S. C. Johnson, and J. D. Ullman, "Code generation for expressions with common
subexpressions", Journal of the ACM 24 (1977), 146-160, doi:10.1145/321992.322001
(the non-commutative problem [PO5]). -/
public theorem commutativeCodeGenerationUnlimitedRegisters_npComplete :
    Cslib.Complexity.NPComplete commutativeCodeGenerationUnlimitedRegistersDec :=
  Cslib.Complexity.NPComplete.mk commutativeCodeGenerationUnlimitedRegisters_mem_NP
    (Cslib.Complexity.NPHard.of_polyManyOneRed
      Cslib.Complexity.SatVerifier.Machine.cook_levin_SAT_np_complete.2
      satDec_polyManyOneRed_commutativeCodeGenerationUnlimitedRegisters)

end MetaMathlibExt.Complexity.NPComplete.CommutativeCodeGenerationUnlimitedRegisters
