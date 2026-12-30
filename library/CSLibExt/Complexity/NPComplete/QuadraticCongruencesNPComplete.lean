/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.QuadraticCongruencesDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Complexity.NPComplete.QuadraticCongruencesHardness
import CSLibExt.Complexity.NPComplete.QuadraticCongruencesMemNP
import CSLibExt.Computability.Complexity.Basic
import CSLibExt.Computability.Complexity.SatVerifierTM

/-!
# QUADRATIC CONGRUENCES is NP-complete
-/

namespace MetaMathlibExt.Complexity.NPComplete.QuadraticCongruences

/-- **QUADRATIC CONGRUENCES is NP-complete.** The decision problem QUADRATIC CONGRUENCES belongs to
NP, and every decision problem in NP reduces to it by a polynomial-time many-one reduction.

An instance gives positive integers `a`, `b` and `c`. The question is whether some positive integer
`x < c` satisfies `x² ≡ a (mod b)`. Numbers are written in binary, and bitstrings that decode to no
well-formed instance are no-instances.

Source: M. R. Garey and D. S. Johnson, *Computers and Intractability: A Guide to the Theory of
NP-Completeness*, W. H. Freeman (1979), problem [AN1] QUADRATIC CONGRUENCES. K. L. Manders and L. M.
Adleman, "NP-complete decision problems for binary quadratics", Journal of Computer and System
Sciences 16 (1978), 168-184, doi:10.1016/0022-0000(78)90044-2. -/
public theorem quadraticCongruences_npComplete :
    Cslib.Complexity.NPComplete quadraticCongruencesDec :=
  Cslib.Complexity.NPComplete.mk quadraticCongruences_mem_NP
    (Cslib.Complexity.NPHard.of_polyManyOneRed
      Cslib.Complexity.SatVerifier.Machine.cook_levin_SAT_np_complete.2
      satDec_polyManyOneRed_quadraticCongruences)

end MetaMathlibExt.Complexity.NPComplete.QuadraticCongruences
