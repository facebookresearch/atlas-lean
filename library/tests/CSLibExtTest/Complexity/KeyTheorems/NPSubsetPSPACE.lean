/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.KeyTheorems.NPSubsetPSPACE
public import CSLibExt.Computability.Complexity.Basic
public import CSLibExt.Computability.Complexity.Consequences
public import CSLibExt.Computability.Complexity.DenseSATInNP

/-! Tests for `np_subset_pspace`: satisfiability in the dense clause encoding, a concrete problem
in `NP`, is decidable in polynomial space, also in the unfolded form of a multi-tape decider; and
two corollaries, the canonical class `P` is contained in `PSPACE` and every NP-complete problem
lies in `PSPACE`. -/

namespace CSLibExtTest.Complexity.KeyTheorems.NPSubsetPSPACE

open MetaMathlibExt.Complexity.KeyTheorems.NPSubsetPSPACE Cslib.Complexity.Classes

/-- Satisfiability of CNF formulas in the dense clause encoding is decidable in polynomial
space. -/
example : Cslib.Complexity.DenseSAT.denseSatDec ∈ PSPACE :=
  np_subset_pspace Cslib.Complexity.DenseSAT.denseSatDec_mem_NP

/-- The same, unfolded: the bitstrings accepted by dense SAT form a language decided by a
multi-tape machine in polynomial space. -/
example : langOf Cslib.Complexity.DenseSAT.denseSatDec ∈ Cslib.Turing.MultiTapeTM.Classes.PSPACE :=
  np_subset_pspace Cslib.Complexity.DenseSAT.denseSatDec_mem_NP

/-- Corollary: the canonical class `P` is contained in `PSPACE`. -/
example : MetaMathlibExt.ComplexityTheory.P ⊆ PSPACE :=
  Cslib.Complexity.P_subset_NP.trans np_subset_pspace

/-- Corollary: every NP-complete problem is decidable in polynomial space. -/
example {L : MetaMathlibExt.ComplexityTheory.DecisionProblem} (h : Cslib.Complexity.NPComplete L) :
    L ∈ PSPACE :=
  np_subset_pspace h.mem_NP

end CSLibExtTest.Complexity.KeyTheorems.NPSubsetPSPACE
