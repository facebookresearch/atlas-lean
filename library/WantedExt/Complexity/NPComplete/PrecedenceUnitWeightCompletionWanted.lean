/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
# SEQUENCING TO MINIMIZE WEIGHTED COMPLETION TIME with unit weights is NP-complete

Source:
M. R. Garey and D. S. Johnson, *Computers and Intractability: A Guide to the
Theory of NP-Completeness*, W. H. Freeman (1979), problem [SS4] SEQUENCING TO MINIMIZE
WEIGHTED COMPLETION TIME (comment: NP-complete in the strong sense and remains so even if all
task weights are 1);
J. K. Lenstra and A. H. G. Rinnooy Kan, "Complexity of scheduling under precedence
constraints", Operations Research 26 (1978), 22-35, doi:10.1287/opre.26.1.22;
E. L. Lawler, "Sequencing jobs to minimize total weighted completion time subject to
precedence constraints", Annals of Discrete Mathematics 2 (1978), 75-90,
doi:10.1016/S0167-5060(08)70323-6.
-/
module

public import Batteries.Util.ProofWanted
public import CSLibExt.Computability.CookLevin
public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Complexity.NPComplete.PrecedenceUnitWeightCompletionDefs

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.PrecedenceUnitWeightCompletion

/-!
# SEQUENCING TO MINIMIZE WEIGHTED COMPLETION TIME with unit weights is NP-complete

The restriction of SEQUENCING TO MINIMIZE WEIGHTED COMPLETION TIME (`1|prec|∑ wⱼCⱼ`) to
instances in which every task weight is `w(t) = 1` (`1|prec|∑ Cⱼ`): given tasks with lengths
`l(t) ∈ ℤ⁺`, a partial order `<` on them, and a positive integer `K`, is there a one-processor
schedule obeying the precedence constraints whose total completion time
`∑ₜ (σ(t) + l(t))` is `K` or less? The instance type, the base well-formedness and the question
are those of `PrecedenceWeightedCompletionDefs`, reused unchanged; this module adds to
`WellFormed` the restriction `w(t) = 1` together with Garey and Johnson's `l(t) ∈ ℤ⁺` and
`K ∈ ℤ⁺`, which the base module leaves unconstrained. Binary encoding of all numbers (the
problem is NP-complete in the strong sense).

Encoding: the instance is decoded from a bitstring with the repository's
canonical `MetaMathlibExt.BitstringEncoding`. Undecodable bitstrings, and
bitstrings decoding to malformed instances, are no-instances.

The module states the two halves of NP-completeness described in `WantedExt/README.md`: membership
in `Cslib.Complexity.NP`, and a polynomial-time many-one reduction `Cslib.Complexity.PolyManyOneRed`
from SAT (`Cslib.CookLevin.satDec`).
-/

/-- **SEQUENCING TO MINIMIZE WEIGHTED COMPLETION TIME with unit weights belongs to NP.** A
yes-instance has a polynomially bounded certificate checkable in polynomial time. -/
public theorem_wanted precedenceUnitWeightCompletion_mem_NP :
    precedenceUnitWeightCompletionDec ∈ Cslib.Complexity.NP

/-- **SAT reduces to SEQUENCING TO MINIMIZE WEIGHTED COMPLETION TIME with unit weights.** The
reduction is polynomial-time and preserves the decision on every bit string.

For the underlying NP-hardness result: Garey and Johnson (1979), [SS4]; Lenstra and Rinnooy Kan
(1978); Lawler (1978). -/
public theorem_wanted satDec_polyManyOneRed_precedenceUnitWeightCompletion :
    Cslib.Complexity.PolyManyOneRed
      Cslib.CookLevin.satDec precedenceUnitWeightCompletionDec

end MetaMathlibExt.Complexity.NPComplete.PrecedenceUnitWeightCompletion
