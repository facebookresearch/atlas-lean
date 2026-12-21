/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
# MINIMUM WEIGHT SOLUTION TO LINEAR EQUATIONS is NP-complete

Source:
M. R. Garey and D. S. Johnson, *Computers and Intractability: A Guide to the
Theory of NP-Completeness*, W. H. Freeman (1979), problem [MP5] MINIMUM WEIGHT
SOLUTION TO LINEAR EQUATIONS (a result of Garey and Johnson, first published
there);
E. Amaldi and V. Kann, "On the approximability of minimizing nonzero variables
or unsatisfied relations in linear systems", Theoretical Computer Science 209
(1998), 237-260, doi:10.1016/S0304-3975(97)00115-1 (records the NP-hardness of
this problem, Min RVLS with equations, citing Garey and Johnson 1979).
-/
module

public import Batteries.Util.ProofWanted
public import CSLibExt.Computability.CookLevin
public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Complexity.NPComplete.MinimumWeightSolutionToLinearEquationsDefs

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.MinimumWeightSolutionToLinearEquations

/-!
# MINIMUM WEIGHT SOLUTION TO LINEAR EQUATIONS is NP-complete

INSTANCE: a finite set `X` of pairs `(x, b)`, where `x` is an `m`-tuple of integers and `b` is
an integer, and a positive integer `K ≤ m`. QUESTION: is there an `m`-tuple `y` with rational
entries such that `y` has at most `K` non-zero entries and such that `x · y = b` for all
`(x, b) ∈ X`?

Each integer is encoded as a pair of naturals `(positive part, negative part)` representing their
difference (`intOf`), as in `WantedExt.Complexity.NPComplete.ZeroOneILPWanted`; numbers use the
canonical binary encoding. `X` is a list of pairs; a repeated pair repeats an equation, which
does not change the question.

Encoding: the instance is decoded from a bitstring with the repository's
canonical `MetaMathlibExt.BitstringEncoding`. Undecodable bitstrings, and
bitstrings decoding to malformed instances, are no-instances.

The module states the two halves of NP-completeness described in `WantedExt/README.md`: membership
in `Cslib.Complexity.NP`, and a polynomial-time many-one reduction `Cslib.Complexity.PolyManyOneRed`
from SAT (`Cslib.CookLevin.satDec`).
-/

/-- **MINIMUM WEIGHT SOLUTION TO LINEAR EQUATIONS belongs to NP.** A yes-instance has a
polynomially bounded certificate checkable in polynomial time. -/
public theorem_wanted minimumWeightSolutionToLinearEquations_mem_NP :
    minimumWeightSolutionToLinearEquationsDec ∈ Cslib.Complexity.NP

/-- **SAT reduces to MINIMUM WEIGHT SOLUTION TO LINEAR EQUATIONS.** The reduction is
polynomial-time and preserves the decision on every bit string.

For the underlying NP-hardness result: Garey and Johnson (1979), [MP5]; Amaldi and Kann (1998). -/
public theorem_wanted satDec_polyManyOneRed_minimumWeightSolutionToLinearEquations :
    Cslib.Complexity.PolyManyOneRed
      Cslib.CookLevin.satDec minimumWeightSolutionToLinearEquationsDec

end MetaMathlibExt.Complexity.NPComplete.MinimumWeightSolutionToLinearEquations
