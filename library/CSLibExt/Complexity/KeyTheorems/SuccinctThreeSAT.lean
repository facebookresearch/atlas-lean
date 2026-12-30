/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
# Succinct 3SAT is NEXP-complete

Source:
C. H. Papadimitriou, Computational Complexity, Addison-Wesley, 1994, Theorem 20.3 (succinct
3SAT is NEXP-complete); C. H. Papadimitriou and M. Yannakakis, "A note on succinct
representations of graphs", Information and Control 71 (1986), 181-185.
-/
module

public import MathlibExt.Computability.Complexity
public import MathlibExt.Computability.BinaryNatEncoding
public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Computability.Complexity.Classes
public import CSLibExt.Complexity.KeyTheorems.SuccinctThreeSATDefs
import CSLibExt.Complexity.KeyTheorems.SuccinctThreeSAT.Internal.Hardness
import CSLibExt.Complexity.KeyTheorems.SuccinctThreeSAT.Internal.Membership

@[expose] public section

namespace MetaMathlibExt.Complexity.KeyTheorems.SuccinctThreeSATNEXPComplete

open Cslib.Complexity.Classes
open MetaMathlibExt.ComplexityTheory

/-!
# Succinct 3SAT is NEXP-complete

Succinct 3SAT (`succinctThreeSatDec`, defined in
`CSLibExt.Complexity.KeyTheorems.SuccinctThreeSATDefs`) asks whether a 3CNF formula with `2 ^ n`
clauses over `2 ^ n` variables, given by a circuit that computes its literals, is satisfiable.
This file proves that it is `NEXP`-complete: it lies in `NEXP`, and every problem in `NEXP` has a
polynomial-time many-one reduction to it.
-/

/-- **Succinct 3SAT is NEXP-complete.** The succinct 3SAT decision problem lies in NEXP, and every
decision problem in NEXP has a polynomial-time many-one reduction to it.

Source: C. H. Papadimitriou, Computational
Complexity, Addison-Wesley, 1994, Theorem 20.3 (succinct 3SAT is NEXP-complete); C. H.
Papadimitriou and M. Yannakakis, "A note on succinct representations of graphs", Information
and Control 71 (1986), 181-185. -/
theorem succinct_three_sat_nexp_complete :
    succinctThreeSatDec ∈ NEXP ∧ ∀ L : MetaMathlibExt.ComplexityTheory.DecisionProblem,
      L ∈ NEXP → Cslib.CookLevin.PolyManyOneRed L succinctThreeSatDec :=
  ⟨Internal.succinctThreeSatDec_mem_NEXP, fun _ => Internal.polyManyOneRed_of_mem_NEXP⟩

end MetaMathlibExt.Complexity.KeyTheorems.SuccinctThreeSATNEXPComplete
