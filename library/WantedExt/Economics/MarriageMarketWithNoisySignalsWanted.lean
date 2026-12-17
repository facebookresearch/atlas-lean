/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Domains.Economics.MarriageMarketWithNoisySignals

@[expose] public section

namespace WantedExt.Economics.MarriageMarketWithNoisySignals

open Domains.Economics.MarriageMarketWithNoisySignals

noncomputable section

/-- The marriage market with noisy signals: the matching-equilibrium definition and the
optimal-value functional equations of H. Chade, *Matching with noise and the acceptance
curse*, Journal of Economic Theory 129(1):81–113 (2006), Sections 2 and 3.1, equations (1)
and (5), https://doi.org/10.1016/j.jet.2005.01.008 (typeset journal version).

`p.women` contains `f`, `m`, `M`, `x` and `θ`; `p.men` contains `g`, `n`, `N`, `y` and `ω`.
The generic formulas are instantiated in both directions in `menValues` and `womenValues`.
Fresh random meetings, conditionally independent private signals and same-type replacement
are represented by the identical period laws and the survival product. Policies may depend
on the entire private history and on private randomization; deviations are not restricted
to stationary strategies. All type-almost-everywhere clauses use the population densities.

Technical precisions: signal intervals are nondegenerate; densities are normalized;
profiles are jointly measurable and extended off support; CDF differentiation at type
endpoints uses the derivative within the type interval. Conditional marriage payoff is
zero when acceptance has probability zero. Integrability of the value equation and
summability of discounted utility are recorded explicitly. `IsTrivial` and `IsNontrivial`
apply only to reservation-signal equilibria, with thresholds inside their signal supports.

This asks for data specifying a definition and optimal values, not an equilibrium witness,
and states no equilibrium-existence or uniqueness theorem. -/
def_wanted matchingEquilibriumSpecification (p : Market) : MatchingEquilibriumSpecification p

end

end WantedExt.Economics.MarriageMarketWithNoisySignals
