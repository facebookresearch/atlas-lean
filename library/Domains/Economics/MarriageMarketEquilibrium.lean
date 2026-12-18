/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Economics.ReservationSignal

/-!
# The matching equilibrium of the marriage market with noisy signals

For the marriage market with noisy signals of H. Chade, "Matching with noise and the acceptance
curse", *Journal of Economic Theory* 129(1) (2006), 81–113, `matchingEquilibriumSpecification p`
gives the data `MatchingEquilibriumSpecification p` asks for: the matching-equilibrium predicate,
under which almost every type on each side does at least as well with its own stationary strategy
as with every admissible policy against the other side's profile; each side's optimal values
against every profile of the other, from `nonempty_bellmanValues`, the women's as the men's of the
market with the two sides exchanged; and, in a trivial equilibrium, no marriage between any pair
of types, as the men then accept only the top signal, a null set.
-/

@[expose] public section

namespace WantedExt.Economics.MarriageMarketWithNoisySignals

open MeasureTheory Domains.Economics.MarriageMarketWithNoisySignals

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

This gives data specifying a definition and optimal values, not an equilibrium witness,
and states no equilibrium-existence or uniqueness theorem. -/
def matchingEquilibriumSpecification (p : Market) : MatchingEquilibriumSpecification p where
  equilibrium W H :=
    (∀ᵐ x ∂p.women.typeMeasure, ∀ π : Policy, Admissible π →
      expectedUtility p.men p.women p.discount H x π ≤
        expectedUtility p.men p.women p.discount H x (stationaryPolicy W x)) ∧
    (∀ᵐ y ∂p.men.typeMeasure, ∀ π : Policy, Admissible π →
      expectedUtility p.women p.men p.discount W y π ≤
        expectedUtility p.women p.men p.discount W y (stationaryPolicy H y))
  equilibrium_iff _ _ := Iff.rfl
  menValues W := Classical.choice (nonempty_bellmanValues p W)
  womenValues H := Classical.choice (nonempty_bellmanValues
    { women := p.men, men := p.women, discount := p.discount, discount_pos := p.discount_pos,
      discount_lt_one := p.discount_lt_one } H)
  trivial_noMarriage := by
    rintro W H θhat ωhat ⟨-, hH, -, hθ, -⟩ x - y hy
    have hnull : volume (acceptanceSet p.women H y) = 0 := by
      refine measure_mono_null (fun s hs => ?_) (Real.volume_singleton (a := p.women.signalUpper))
      have h := ((hH y hy).2 s hs.1).1 hs.2
      rw [hθ y hy] at h
      exact le_antisymm hs.1.2 h
    rw [marriageProbability, setIntegral_measure_zero _ hnull, zero_mul]

end

end WantedExt.Economics.MarriageMarketWithNoisySignals
