/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Complexity.NPComplete.CodeGenerationOnAOneRegisterMachineDefs
import CSLibExt.Computability.Complexity.Basic
import CSLibExt.Computability.Complexity.SatVerifierTM
import CSLibExt.Complexity.NPComplete.CodeGenerationOnAOneRegisterMachineHardness
import CSLibExt.Complexity.NPComplete.CodeGenerationOnAOneRegisterMachineMemNP

/-!
# CODE GENERATION ON A ONE-REGISTER MACHINE is NP-complete
-/

namespace MetaMathlibExt.Complexity.NPComplete.CodeGenerationOnAOneRegisterMachine

/-- **CODE GENERATION ON A ONE-REGISTER MACHINE is NP-complete.** The decision problem on bitstrings
belongs to NP, and every decision problem in NP has a polynomial-time many-one reduction to it.

Source: M. R. Garey and D. S. Johnson, *Computers and Intractability: A Guide to the Theory of
NP-Completeness*, W. H. Freeman (1979), pp. 272-273, problem [PO4] CODE GENERATION ON A ONE-REGISTER
MACHINE; J. Bruno and R. Sethi, "Code generation for a one-register machine", Journal of the ACM 23
(1976), 502-510, doi:10.1145/321958.321971. -/
public theorem codeGenerationOnAOneRegisterMachine_npComplete :
    Cslib.Complexity.NPComplete codeGenerationOnAOneRegisterMachineDec :=
  Cslib.Complexity.NPComplete.mk codeGenerationOnAOneRegisterMachine_mem_NP
    (Cslib.Complexity.NPHard.of_polyManyOneRed
      Cslib.Complexity.SatVerifier.Machine.cook_levin_SAT_np_complete.2
      satDec_polyManyOneRed_codeGenerationOnAOneRegisterMachine)

end MetaMathlibExt.Complexity.NPComplete.CodeGenerationOnAOneRegisterMachine
