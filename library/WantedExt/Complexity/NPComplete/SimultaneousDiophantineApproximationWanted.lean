/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
# GOOD SIMULTANEOUS DIOPHANTINE APPROXIMATION belongs to NP

Source:
J. C. Lagarias, "The computational complexity of simultaneous Diophantine approximation
problems", SIAM Journal on Computing 14 (1985), 196-209, doi:10.1137/0214016;
F. Eisenbrand and T. Rothvoß, "Recent hardness results for periodic uni-processor scheduling",
Dagstuhl Seminar Proceedings 10071, Scheduling (2010), Section 2, problem (1).
-/
module

public import Batteries.Util.ProofWanted
public import CSLibExt.Computability.CookLevin
public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Complexity.NPComplete.SimultaneousDiophantineApproximationDefs

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.SimultaneousDiophantineApproximation

/-!
# GOOD SIMULTANEOUS DIOPHANTINE APPROXIMATION belongs to NP

INSTANCE: rational numbers `α₁, …, αₙ`, a bound `N ∈ ℕ`, and an error bound `ε ∈ ℚ⁺`.
QUESTION: is there an integer `Q ∈ {1, …, N}` with `max_{i} |⌊Q αᵢ⌉ − Q αᵢ| ≤ ε`, where
`⌊x⌉` is the integer closest to `x` (Eisenbrand and Rothvoß, problem (1))? That is, does
`(α₁, …, αₙ)` have a simultaneous approximation of accuracy `ε` in the sup norm with a
denominator `Q` in `1 ≤ Q ≤ N`?

The denominator `Q` is a certificate of size polynomial in the binary encoding of `N`.

`⌊x⌉` is Mathlib's `round` (a tie `x ∈ ℤ + 1/2` has distance `1/2` either way). A rational is
given as the positive and negative parts of its numerator and its denominator, which must be
positive; `ε = s₁/s₂` is given as two positive naturals. The dimension `n ≥ 1`. Binary
encoding.

Encoding: the instance is decoded from a bitstring with the repository's
canonical `MetaMathlibExt.BitstringEncoding`. Undecodable bitstrings, and
bitstrings decoding to malformed instances, are no-instances.

This module states only membership in `Cslib.Complexity.NP`. The decision problem is defined in
`CSLibExt.Complexity.NPComplete.SimultaneousDiophantineApproximationDefs`. The polynomial-time
many-one reduction from SAT is proved in
`CSLibExt.Complexity.NPComplete.SimultaneousDiophantineApproximation`.
-/

/-- **GOOD SIMULTANEOUS DIOPHANTINE APPROXIMATION belongs to NP.** A yes-instance has a
polynomially bounded certificate checkable in polynomial time. -/
public theorem_wanted simultaneousDiophantineApproximation_mem_NP :
    simultaneousDiophantineApproximationDec ∈ Cslib.Complexity.NP

end MetaMathlibExt.Complexity.NPComplete.SimultaneousDiophantineApproximation
