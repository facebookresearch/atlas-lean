/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Basic.Real.Basic

/-!
# Width of an Atlantic overturning hysteresis loop

When the North Atlantic freshwater-equivalent forcing of a coupled climate model is varied slowly
enough for the circulation to stay near equilibrium, a full quasi-equilibrium sweep can trace a
hysteresis loop between an on branch, which produces North Atlantic Deep Water, and an off branch,
which does not. The width of the loop is the difference of its two equilibrium bifurcation
thresholds.
-/

public section

namespace Domains.EarthScience.OverturningHysteresis

/-- **Width of an Atlantic overturning hysteresis loop under freshwater forcing.** In a climate
model with ocean–atmosphere coupling, vary the North Atlantic freshwater-equivalent forcing slowly
enough for the circulation to adjust and stay near equilibrium along each branch, and suppose that
this quasi-equilibrium sweep traces a full loop, whose on branch produces North Atlantic Deep Water
and whose off branch does not. Let $F_{\mathrm{off}}$ (the argument `Foff`) be the equilibrium
bifurcation threshold at which the formation of this water mass shuts down as the forcing
increases, and $F_{\mathrm{on}}$ (the argument `Fon`) the equilibrium bifurcation threshold at
which the formation restarts as the forcing decreases, both real fluxes in sverdrups on the same
scale. The hysteresis width is $W = F_{\mathrm{off}} - F_{\mathrm{on}}$.

Source: introduced here, for all real thresholds, of S. Rahmstorf et al., *Thermohaline
circulation hysteresis: A model intercomparison*, Geophysical Research Letters 32 (2005), L23605,
abstract, §2, paragraphs 6–7, pp. 1–2, figure 1 and table 1, p. 2, §4, paragraphs 9–13, pp. 2–3,
figure 2, and §6, paragraph 23, p. 4, which is defined there for
$F_{\mathrm{on}} < F_{\mathrm{off}}$ (not read; unverified). -/
noncomputable def hysteresisWidth (Fon Foff : ℝ) : ℝ :=
  Foff - Fon

end Domains.EarthScience.OverturningHysteresis
