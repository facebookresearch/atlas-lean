/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import MathlibExt.Computability.Complexity
public import CSLibExt.Computability.Complexity.Classes

/-!
# A polynomial-time oracle adds nothing to P (wanted)

This module records Claim 3.8(2) of Arora and Barak for the repository's classes `P` and
`PWithOracle` as a wanted statement. It is not proved here. The module
`CSLibExt.Computability.Complexity.AdaptiveOracleElimination` proves an analogue for its own
two-stack instruction model; it does not relate that model's classes to `P` or `PWithOracle`.
-/

@[expose] public section

namespace Cslib.PolyTimeOracleCollapseWanted

open MetaMathlibExt.ComplexityTheory Cslib.Complexity.Classes

/-- **A polynomial-time oracle adds nothing to P.** Let $O$ be a Boolean oracle on bitstrings
that lies in $\mathsf{P}$. Then the class $\mathsf{P}^O$ of decision problems decided in
polynomial time with adaptive queries to $O$ (`PWithOracle O`) equals $\mathsf{P}$.
This is a wanted statement: it is not proved here.

Source: Sanjeev Arora and Boaz Barak, *Computational Complexity: A Modern Approach*,
8 January 2007 web draft, Definitions 3.6–3.7 and Claim 3.8(2), p. 70, proof p. 71,
<https://theory.cs.princeton.edu/complexity/book.pdf>. The draft states the claim for oracle
Turing machines; here it is stated for the repository's classes `P` and `PWithOracle`. -/
theorem_wanted pWithOracle_eq_P {O : List Bool → Bool} (hO : O ∈ P) : PWithOracle O = P

end Cslib.PolyTimeOracleCollapseWanted
