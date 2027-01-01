/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Basic.Sign.Defs
public import Mathlib.Order.Interval.Set.OrdConnected

/-!
# Phase lines of scalar autonomous equations

The phase line records a sign label at each point of an ordered real state interval. An
up arrow points toward larger states, a down arrow toward smaller states, and a zero
marks an equilibrium. The labels do not record the speed of motion.
-/

@[expose] public section

namespace MathlibExt.Analysis.ODE

/-- **Phase line of a scalar autonomous equation.** For a real state interval `I` and
continuous `f : I → ℝ`, the phase line of `x' = f(x)` is the state axis with its usual order
(larger values higher), labeled by `sign (f a)` at each state `a : I`. The label `0` marks
an equilibrium `f a = 0`; `1` is an up arrow for `0 < f a`; and `-1` is a down arrow for
`f a < 0`. Being an interval and continuity specify the setting, not the sign calculation.
The empty interval carries no labels.

Source: [Jiří Lebl, *Notes on Diffy Qs: Differential Equations for Engineers*
(§1.6, p. 51, the first displayed equation and the definition of equilibria;
p. 52, the phase-diagram construction)][lebl2026diffyqs]. The sign-label encoding,
including the empty interval, is derived here from the marking and arrow rules. -/
noncomputable def scalarPhaseLine {I : Set ℝ} (_hI : I.OrdConnected)
    (f : I → ℝ) (_hf : Continuous f) (a : I) : SignType :=
  SignType.sign (f a)

/-- For a real state interval `I` and continuous `f : I → ℝ`, suppose a real-time curve `x`
is at a state `x t ∈ I` and satisfies `x' = f(x)` at time `t`. The phase-line label at
that state is the sign of `x'(t)`. Here the Fréchet derivative is the linear map sending
`v : ℝ` to `v * f(x t)`.

After unfolding the label, this is a corollary of `HasDerivAt.deriv`, through
`hasDerivAt_iff_hasFDerivAt`.

Source: [Jiří Lebl, *Notes on Diffy Qs: Differential Equations for Engineers*
(§1.6, p. 51, the first displayed equation; p. 52, the arrow convention)][lebl2026diffyqs].
The equality between the two sign labels is derived here by substituting the derivative. -/
theorem scalarPhaseLine_apply_of_hasFDerivAt {I : Set ℝ} (hI : I.OrdConnected)
    {f : I → ℝ} (hf : Continuous f) {x : ℝ → ℝ} {t : ℝ} (ht : x t ∈ I)
    (h : HasFDerivAt x (ContinuousLinearMap.toSpanSingleton ℝ (f ⟨x t, ht⟩)) t) :
    scalarPhaseLine hI f hf ⟨x t, ht⟩ = SignType.sign (deriv x t) := by
  rw [(hasDerivAt_iff_hasFDerivAt.mpr h).deriv]
  rfl

end MathlibExt.Analysis.ODE
