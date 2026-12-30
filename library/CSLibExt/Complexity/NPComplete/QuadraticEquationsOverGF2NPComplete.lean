/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.KeyTheorems.Mahaney
public import CSLibExt.Complexity.NPComplete.QuadraticEquationsOverGF2Defs
import CSLibExt.Complexity.NPComplete.QuadraticEquationsOverGF2MemNP
import CSLibExt.Complexity.NPComplete.QuadraticEquationsOverGF2SatDecPolyManyOneRedQuadraticEquationsOverGF2
import CSLibExt.Computability.Complexity.Basic
import CSLibExt.Computability.Complexity.SatVerifierTM

/-!
# QUADRATIC EQUATIONS OVER GF[2] is NP-complete

This module proves `quadraticEquationsOverGF2_npComplete`: QUADRATIC EQUATIONS OVER GF[2] is
NP-complete.
-/

namespace MetaMathlibExt.Complexity.NPComplete.QuadraticEquationsOverGF2

/-- **QUADRATIC EQUATIONS OVER GF[2] is NP-complete.** The decision problem QUADRATIC EQUATIONS
OVER GF[2] belongs to NP, and every decision problem $L$ in NP has a polynomial-time many-one
reduction to it.

Source: Derived here from the repository page
`graph/roadmap/TheoryOfComputation/np-completeness/satisfiability/`
`polynomial-equations-over-gf-2/quadratic-equations-over-gf2-np-complete.md`,
which records that the case with at most two variables per term is credited to a 1977 private
communication of L. G. Valiant, for which it gives no reference, and credits
[M. R. Garey and D. S. Johnson, *Computers and Intractability: A Guide to the Theory of
NP-Completeness* (problem [AN9] ALGEBRAIC EQUATIONS OVER GF[2], p. 251,
comment)][garey1979computers] (not read; unverified). -/
public theorem quadraticEquationsOverGF2_npComplete :
    MetaMathlibExt.Complexity.KeyTheorems.Mahaney.NPComplete quadraticEquationsOverGF2Dec :=
  ⟨quadraticEquationsOverGF2_mem_NP,
    Cslib.Complexity.NPHard.of_polyManyOneRed
      Cslib.Complexity.SatVerifier.Machine.cook_levin_SAT_np_complete.2
      satDec_polyManyOneRed_quadraticEquationsOverGF2⟩

end MetaMathlibExt.Complexity.NPComplete.QuadraticEquationsOverGF2
