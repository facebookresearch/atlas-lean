/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.KeyTheorems.SuccinctCircuitValueDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Complexity.KeyTheorems.SuccinctCircuitValue.Internal.Decider
import CSLibExt.Complexity.KeyTheorems.SuccinctCircuitValue.Internal.Hardness

/-!
# Succinct Circuit Value is EXP-complete

Succinct Circuit Value (`succinctCircuitValueDec`) asks for the last gate value of a circuit with
`2 ^ n` gates, given by a circuit that computes the descriptions of the gates. It is `EXP`-complete:
it is in `EXP`, and every problem in `EXP` has a polynomial-time many-one reduction to it.
-/

namespace MetaMathlibExt.Complexity.KeyTheorems.SuccinctCircuitValueEXPComplete

open Cslib.Complexity.Classes

/-- **Succinct Circuit Value is EXP-complete.** The decision problem Succinct Circuit Value
belongs to the class EXP, and every decision problem in EXP reduces to Succinct Circuit Value
by a polynomial-time many-one reduction.

Source: C. H. Papadimitriou, Computational
Complexity, Addison-Wesley, 1994, Theorem 20.2 (succinct versions of P-complete problems
are EXP-complete); S. A. Cook, "A hierarchy for nondeterministic time complexity",
Journal of Computer and System Sciences 7 (1973), 343-353; R. E. Ladner, "The circuit
value problem is log space complete for P", SIGACT News 7 (1975), 18-20. -/
public theorem succinct_circuit_value_exp_complete :
    succinctCircuitValueDec ∈ EXP ∧ ∀ L : MetaMathlibExt.ComplexityTheory.DecisionProblem,
      L ∈ EXP → Cslib.CookLevin.PolyManyOneRed L succinctCircuitValueDec :=
  ⟨Internal.succinctCircuitValueDec_mem_EXP, fun _ hL => Internal.polyManyOneRed_of_mem_EXP hL⟩

end MetaMathlibExt.Complexity.KeyTheorems.SuccinctCircuitValueEXPComplete
