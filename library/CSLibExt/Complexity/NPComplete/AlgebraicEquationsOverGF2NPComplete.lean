/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Complexity.NPComplete.AlgebraicEquationsOverGF2Defs
import CSLibExt.Computability.Complexity.Basic
import CSLibExt.Computability.Complexity.SatVerifierTM
import CSLibExt.Complexity.NPComplete.AlgebraicEquationsOverGF2MemNP
import CSLibExt.Complexity.NPComplete.AlgebraicEquationsOverGF2SatDecPolyManyOneRedAlgebraicEquationsOverGF2

/-!
# ALGEBRAIC EQUATIONS OVER GF[2] is NP-complete
-/

namespace MetaMathlibExt.Complexity.NPComplete.AlgebraicEquationsOverGF2

/-- **ALGEBRAIC EQUATIONS OVER GF[2] is NP-complete.** Deciding whether a list of multilinear
polynomials over the two-element field has a common zero in that field belongs to NP. Every
decision problem in NP has a polynomial-time many-one reduction to it.

Source: M. R. Garey and D. S. Johnson, *Computers and Intractability: A Guide to the Theory of
NP-Completeness*, W. H. Freeman (1979), problem [AN9] ALGEBRAIC EQUATIONS OVER GF[2]. A. S.
Fraenkel and Y. Yesha, "Complexity of problems in games, graphs and algebraic equations",
Discrete Applied Mathematics 1 (1979), 15-30, doi:10.1016/0166-218X(79)90012-X. -/
public theorem algebraicEquationsOverGF2_npComplete :
    Cslib.Complexity.NPComplete algebraicEquationsOverGF2Dec :=
  Cslib.Complexity.NPComplete.mk algebraicEquationsOverGF2_mem_NP
    (Cslib.Complexity.NPHard.of_polyManyOneRed
      Cslib.Complexity.SatVerifier.Machine.cook_levin_SAT_np_complete.2
      satDec_polyManyOneRed_algebraicEquationsOverGF2)

end MetaMathlibExt.Complexity.NPComplete.AlgebraicEquationsOverGF2
