/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.MinTwoSatDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Complexity.NPComplete.MinTwoSatHardness
import CSLibExt.Complexity.NPComplete.MinTwoSatMemNP
import CSLibExt.Computability.Complexity.Basic
import CSLibExt.Computability.Complexity.SatVerifierTM

/-!
# MINIMUM 2-SATISFIABILITY is NP-complete
-/

namespace MetaMathlibExt.Complexity.NPComplete.MinTwoSat

/-- **MINIMUM 2-SATISFIABILITY is NP-complete.** Let MINIMUM 2-SATISFIABILITY be the decision
problem that accepts a bitstring $x$ exactly when $x$ decodes, under the canonical bitstring
encoding, to a triple $(n, \varphi, K)$ of a natural number $n$, a CNF formula $\varphi$ with
clauses $C_0, \dots, C_{m-1}$ and a natural number $K$ such that every clause has at most two
literals, all with variables less than $n$, and some assignment of truth values to the variables
$0, \dots, n-1$ satisfies $C_j$ for at most $K$ indices $j < m$. Then MINIMUM 2-SATISFIABILITY
belongs to NP, and every decision problem $L$ in NP reduces to it by a polynomial-time many-one
reduction: there is a polynomial-time computable map $f$ on bitstrings such that, for every
bitstring $x$, $L$ accepts $x$ exactly when MINIMUM 2-SATISFIABILITY accepts $f(x)$.

Source: Michael R. Garey and David S. Johnson, *Computers and Intractability: A Guide to the Theory
of NP-Completeness* (1979), MINIMUM 2-SATISFIABILITY; Rajeev Kohli, Ramesh Krishnamurti, and
Prakash Mirchandani, "The minimum satisfiability problem" (1994). -/
public theorem minTwoSat_npComplete : Cslib.Complexity.NPComplete minTwoSatDec :=
  Cslib.Complexity.NPComplete.mk minTwoSat_mem_NP
    (Cslib.Complexity.NPHard.of_polyManyOneRed
      Cslib.Complexity.SatVerifier.Machine.cook_levin_SAT_np_complete.2
      satDec_polyManyOneRed_minTwoSat)

end MetaMathlibExt.Complexity.NPComplete.MinTwoSat
