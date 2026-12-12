/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import MathlibExt.Analysis.Calculus.CaputoDeriv

/-!
# Reduction of the Caputo fractional SIS model to a fractional Riccati equation

In the Caputo fractional susceptible–infected–susceptible model of Hassouna, Ouhadan and
El Kinani, a constant population of size `N` has susceptible and infected classes `S` and `I`,
contact rate `β`, infected death rate `e` and recovery rate `γ`. Infected deaths are replaced by
susceptible newborns. Adding the two fractional equations conserves `S + I`; substituting
`S = N - I` then gives a scalar fractional Riccati equation for `I`.

## Reference

* M. Hassouna, A. Ouhadan and E. H. El Kinani, "On the solution of fractional order SIS
  epidemic model", *Chaos, Solitons & Fractals* 117 (2018), 168–174,
  https://doi.org/10.1016/j.chaos.2018.10.023, equations (14)–(17).
-/

@[expose] public section

open MetaMathlibExt

namespace WantedExt.Biology.Epidemiology.CaputoSISRiccatiWanted

/-- **The Caputo fractional SIS model reduces to a fractional Riccati equation.** The source takes
`0 < α < 1`, positive contact, infected-death and recovery rates `β`, `e`, `γ`, and positive
population size `N`. The reduction itself uses only `N ≠ 0` and holds for all real `α`, `β`, `e`
and `γ` whenever the derivative hypotheses below hold; in particular, `α = 1` is the ordinary
ODE case. Suppose continuous functions `S` and `I` on `[0, ∞)` start at
`S(0) = N - I₀`, `I(0) = I₀` and satisfy, for every `t > 0`,

`D^α S = -(β / N) S I + (e + γ) I`,
`D^α I = (β / N) S I - (e + γ) I`.

Here `D^α` is the Caputo derivative with lower terminal `0` in the sense of
`HasCaputoDerivAt`: when `0 < α < 1`, `f` is differentiable on `(0, t)`,
`ξ ↦ (t - ξ) ^ (-α) * f'(ξ)` is integrable on `[0, t]`, and
`D^α f(t) = Γ(1 - α)⁻¹ ∫₀ᵗ (t - ξ) ^ (-α) f'(ξ) dξ`; when `α = 1`, it is the ordinary
derivative.

Then `S(t) + I(t) = N` for every `t ≥ 0`, and for every `t > 0` the infected class satisfies

`D^α I = (β - (e + γ)) I - (β / N) I²`.

Source: Hassouna, Ouhadan and El Kinani (2018), equations (14)–(17),
https://doi.org/10.1016/j.chaos.2018.10.023. -/
theorem_wanted caputoSIS_reduces_to_riccati {α β e γ N I₀ : ℝ} (_hα0 : 0 < α)
    (_hα1 : α < 1) (_hβ : 0 < β) (_he : 0 < e) (_hγ : 0 < γ) (hN : 0 < N) {S I : ℝ → ℝ}
    (hScont : ContinuousOn S (Set.Ici 0)) (hIcont : ContinuousOn I (Set.Ici 0))
    (hS0 : S 0 = N - I₀) (hI0 : I 0 = I₀)
    (hS : ∀ t, 0 < t →
      HasCaputoDerivAt α S (-(β / N) * S t * I t + (e + γ) * I t) t)
    (hI : ∀ t, 0 < t →
      HasCaputoDerivAt α I (β / N * S t * I t - (e + γ) * I t) t) :
    (∀ t, 0 ≤ t → S t + I t = N) ∧
      ∀ t, 0 < t → HasCaputoDerivAt α I
        ((β - (e + γ)) * I t - β / N * I t ^ 2) t

end WantedExt.Biology.Epidemiology.CaputoSISRiccatiWanted
