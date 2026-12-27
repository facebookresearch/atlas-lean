/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Complexity.Classes

/-!
# Exponential time with an oracle

The class $\mathrm{E}^O$ of decision problems decided in exponential time with an oracle $O$
(`Cslib.KortenHardTruthTableWanted.EWithOracle`).
-/

@[expose] public section

namespace Cslib.KortenHardTruthTableWanted

open Cslib.Complexity.Classes
open MetaMathlibExt MetaMathlibExt.ComplexityTheory

/-- **Exponential time with an oracle.** For a Boolean oracle $O$ on bitstrings, the class
$\mathrm{E}^O$ consists of the decision problems $L$ for which there are a natural number $c$
and polynomial-time next-query and final-decision functions such that, for every bitstring $x$,
$L(x)$ is true exactly when the `evalOracle` computation with query-length cap $2^{c|x|}$ and
$2^{c|x|}$ adaptive queries to $O$ from the empty history returns true. This is the analogue
of `PWithOracle` with exponents linear in $|x|$, as `EXPWithOracle` of
`Cslib.ConstructiveSeparationWanted` is with polynomial exponents. -/
def EWithOracle (O : List Bool → Bool) : DecisionComplexityClass :=
  {L | ∃ c : ℕ,
    ∃ nextQ : List Bool × List (List Bool × Bool) → List Bool,
    ∃ final : List Bool × List (List Bool × Bool) → Bool,
    IsPolyTime nextQ ∧ IsPolyTime final ∧
    ∀ x : List Bool, L x ↔
      evalOracle (2 ^ (c * x.length)) nextQ final O x (2 ^ (c * x.length)) [] = true}

end Cslib.KortenHardTruthTableWanted
