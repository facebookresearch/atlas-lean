/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Probability.Causality.MediationFormula

/-!
# Natural direct effects at a single unit

The potential mediator, response under treatment alone, and response under joint
intervention are given as three functions. The unit supplies its own mediator value
under the reference treatment. Only the final characterization assumes composition.
-/

@[expose] public section

namespace MathlibExt.Probability.Causality

open MeasureTheory
open WantedExt.Probability.Statistics.MediationFormulaWanted (nestedMean)

variable {Ω X Z : Type*} (M : X → Ω → Z) (Y : X → Ω → ℝ) (YZ : X → Z → Ω → ℝ)

/-- The signed natural direct effect of changing treatment from `a` to `b` at unit `u`.
The joint response `YZ` uses level `b` and the mediator value of this unit under `a`.
Subtract the given response `Y a u` under the reference treatment alone.

Source: [J. Pearl, *Direct and Indirect Effects* (§2.2 and §§3.1, 3.3, Definition 4,
(4)–(5) and the variable-level criterion after (4))][pearl2001directindirect]
(not read; unverified). -/
def naturalDirectEffect (u : Ω) (a b : X) : ℝ :=
  YZ b (M a u) u - Y a u

/-- The change from `a` to `b` has a natural direct effect at unit `u` if the response
at `b` with the mediator set to this unit's value under `a` differs from its response
under `a` alone. The two levels may coincide. No composition law is assumed.

Source: [J. Pearl, *Direct and Indirect Effects* (§2.2 and §§3.1, 3.3, Definition 4,
(4)–(5) and the variable-level criterion after (4))][pearl2001directindirect]
(not read; unverified). -/
def HasNaturalDirectEffectFor (u : Ω) (a b : X) : Prop :=
  YZ b (M a u) u ≠ Y a u

/-- The treatment variable has a natural direct effect on the response at unit `u`
if some reference level `a` and destination level `b` give different responses at `u`
under the joint intervention `(b, M a u)` and the reference treatment `a` alone.

Source: [J. Pearl, *Direct and Indirect Effects* (§2.2 and §§3.1, 3.3, Definition 4,
(4)–(5) and the variable-level criterion after (4))][pearl2001directindirect]
(not read; unverified). -/
def HasNaturalDirectEffect (u : Ω) : Prop :=
  ∃ a b, HasNaturalDirectEffectFor M Y YZ u a b

/-- On a unit space with measurable singletons, the signed effect at `u` from `a` to `b`
is the nested mean for treatments `b` and `a` under the point mass at `u`, minus the given
response at `a`. This is the point-mass formula `MeasureTheory.integral_dirac` for
`nestedMean`. -/
theorem naturalDirectEffect_eq_nestedMean_dirac_sub [MeasurableSpace Ω]
    [MeasurableSingletonClass Ω] (u : Ω) (a b : X) :
    naturalDirectEffect M Y YZ u a b = nestedMean (Measure.dirac u) M YZ b a - Y a u := by
  rw [naturalDirectEffect, nestedMean, integral_dirac]

/-- With measurable singletons, the variable has a natural direct effect at `u` exactly
when some pair of levels gives a nonzero difference between the nested mean at the point
mass on `u` and the given reference response. This is the `sub_ne_zero` criterion for
`naturalDirectEffect_eq_nestedMean_dirac_sub`. -/
theorem hasNaturalDirectEffect_iff_nestedMean_dirac [MeasurableSpace Ω]
    [MeasurableSingletonClass Ω] (u : Ω) :
    HasNaturalDirectEffect M Y YZ u ↔
      ∃ a b, nestedMean (Measure.dirac u) M YZ b a - Y a u ≠ 0 := by
  simp only [HasNaturalDirectEffect, HasNaturalDirectEffectFor,
    ← naturalDirectEffect_eq_nestedMean_dirac_sub, naturalDirectEffect, sub_ne_zero]

/-- Assume composition at unit `u` for each reference level. Then the treatment variable
has no natural direct effect there exactly when the joint response is constant in the
treatment at each mediator value attained by this unit. -/
theorem not_hasNaturalDirectEffect_iff_of_composition (u : Ω)
    (h : ∀ a, YZ a (M a u) u = Y a u) :
    ¬ HasNaturalDirectEffect M Y YZ u ↔
      ∀ a b c, YZ b (M a u) u = YZ c (M a u) u := by
  simp only [HasNaturalDirectEffect, HasNaturalDirectEffectFor, not_exists, ne_eq, not_not]
  constructor
  · exact fun he a b c => (he a b).trans (he a c).symm
  · exact fun hc a b => (hc a b a).trans (h a)

end MathlibExt.Probability.Causality
