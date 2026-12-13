/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import Domains.Biology.Epidemiology.Superspreading
public import MathlibExt.Probability.BranchingProcess.Binary
public import Mathlib.Analysis.Calculus.Deriv.Pow

@[expose] public section

namespace WantedExt.Biology.WhittleMinorOutbreakWanted

open MeasureTheory Set
open MathlibExt.Probability MathlibExt.Probability.GaltonWatson

/-- The real extension `γ / (β + γ) + β / (β + γ) * u ^ 2`, for arbitrary real `β`, `γ`, `u`, of
the offspring generating function of the early SIR branching approximation (Allen, Eq. 5, where
`β, γ > 0` and `u ∈ [0, 1]`). For arbitrary reals it need not be a probability generating
function. -/
noncomputable def binaryPgf (β γ u : ℝ) : ℝ :=
  γ / (β + γ) + β / (β + γ) * u ^ 2

/-- Minor-outbreak probability from `i` founders. For all real `β` and `γ`, this is the supremum
over generations `n` of the real-valued mass at `0` of the `i`-fold convolution power of the
generation-`n` law of the Galton–Watson process with offspring measure
`binaryOffspring (β / (β + γ))`. Positive infection and recovery rates `0 < β` and `0 < γ`
suffice for the probability interpretation used here: then that offspring measure is a
probability law, and the mass is the probability that `i` independent such processes have
total generation-`n` size `0`. -/
noncomputable def minorOutbreakProb (β γ : ℝ) (i : ℕ) : ℝ :=
  ⨆ n : ℕ, ((law (binaryOffspring (β / (β + γ))) n).convPow i).real {0}

/-- Major-outbreak probability from `i` founders. For all real `β` and `γ`, this is the infimum
over generations `n` of `1` minus the real-valued mass at `0` of the `i`-fold convolution power
of the generation-`n` law of the Galton–Watson process with offspring measure
`binaryOffspring (β / (β + γ))`. Positive infection and recovery rates `0 < β` and `0 < γ`
suffice for the probability interpretation used here: then that offspring measure is a
probability law, and the mass is the probability that `i` independent such processes have
total generation-`n` size `0`. -/
noncomputable def majorOutbreakProb (β γ : ℝ) (i : ℕ) : ℝ :=
  ⨅ n : ℕ, 1 - ((law (binaryOffspring (β / (β + γ))) n).convPow i).real {0}

/-- The vector field `(β + γ) * (binaryPgf β γ u - u)` of Allen's continuous-time
extinction-probability equation `u' = (β + γ) * (f u - u)` with `f = binaryPgf β γ`
(Appendix B, Eq. B.4), defined for all real `β`, `γ`, `u` and used on `[0, 1]`. -/
noncomputable def extinctionField (β γ u : ℝ) : ℝ :=
  (β + γ) * (binaryPgf β γ u - u)

/-- The relative inward sign condition at `q` for `u' = g u` on `[0, 1]`: `q ∈ [0, 1]`,
`g q = 0`, and for some `δ > 0`, `(u - q) * g u < 0` for every `u ∈ [0, 1]` with `u ≠ q` and
`|u - q| < δ`, so the field points strictly toward `q` at nearby distinct domain points.
Neighborhoods are relative to `[0, 1]`, including at its endpoints. If `g` is locally
Lipschitz near `q`, this condition makes `q` a stable, locally attracting equilibrium. -/
def IsStableEquilibrium (g : ℝ → ℝ) (q : ℝ) : Prop :=
  q ∈ Icc (0 : ℝ) 1 ∧ g q = 0 ∧
    ∃ δ : ℝ, 0 < δ ∧ ∀ u ∈ Icc (0 : ℝ) 1, u ≠ q → |u - q| < δ →
      (u - q) * g u < 0

/-- The relative outward sign condition at `q` for `u' = g u` on `[0, 1]`: `q ∈ [0, 1]`,
`g q = 0`, and for some `δ > 0`, `0 < (u - q) * g u` for every `u ∈ [0, 1]` with `u ≠ q` and
`|u - q| < δ`, so the field points strictly away from `q` at nearby distinct domain points.
Neighborhoods are relative to `[0, 1]`, including at its endpoints. If `g` is locally
Lipschitz near `q`, this condition makes `q` an unstable, locally repelling equilibrium. -/
def IsUnstableEquilibrium (g : ℝ → ℝ) (q : ℝ) : Prop :=
  q ∈ Icc (0 : ℝ) 1 ∧ g q = 0 ∧
    ∃ δ : ℝ, 0 < δ ∧ ∀ u ∈ Icc (0 : ℝ) 1, u ≠ q → |u - q| < δ →
      0 < (u - q) * g u

/-- Whittle's minor-outbreak formula for the independent-infective branching approximation
of the closed-population stochastic SIR model with positive infection and recovery rates.
Writing `R₀ = β / γ`, the zero-or-two offspring PGF has fixed points `1` and `1 / R₀`.
Both are in `[0, 1]` when `R₀ ≥ 1`, coinciding at equality; below threshold only `1` is
in that interval. Extinction from `i` independent initial infectives has probability
`(1 / R₀) ^ i` above threshold and `1` otherwise; major-outbreak probability is its complement.
Above threshold `1 / R₀` is locally attracting and stable, whereas `1` is unstable;
below threshold `1` is locally attracting and stable. Stability and instability use the
one-dimensional inward and outward sign criteria for the continuous-time equation
`u' = (β + γ) * (f u - u)` of Allen's Appendix B, Eq. B.4, with neighborhoods relative to
`[0, 1]`. Its vector field is a polynomial, so these criteria express stability with local
attraction and local repulsion, respectively. Allen's Section 3.3 and Appendix B show that `1`
(for `R₀ < 1`) and `1 / R₀` (for `R₀ > 1`) are the stable steady states of that equation; the
source does not prove that `1` is unstable for `R₀ > 1`. These are branching-approximation
probabilities, not finite-SIR extinction.

Sources: L. J. S. Allen, "A primer on stochastic epidemic models: Formulation, numerical
simulation, and analysis", Infectious Disease Modelling 2(2) (2017), 128–142, Sections 3.3–3.4,
Eq. 5 and Appendix B, Eq. B.4, https://doi.org/10.1016/j.idm.2017.03.001; P. Whittle,
"The outcome of a stochastic epidemic—a note on Bailey's paper", Biometrika 42 (1955), 116–122. -/
public theorem_wanted whittle_minor_outbreak (β γ : ℝ) (hβ : 0 < β) (hγ : 0 < γ) :
    let R₀ := β / γ
    let ν := binaryOffspring (β / (β + γ))
    let f := binaryPgf β γ
    let g := extinctionField β γ
    IsProbabilityMeasure ν ∧
    (∀ u ∈ Icc (0 : ℝ) 1, pgf id ν u = f u) ∧
    HasDerivAt f (2 * β / (β + γ)) 1 ∧
    (1 < deriv f 1 ↔ 1 < R₀) ∧
    (∀ u : ℝ, Function.IsFixedPt f u ↔ u = 1 ∨ u = 1 / R₀) ∧
    (1 ≤ R₀ → (1 : ℝ) ∈ Icc 0 1 ∧ 1 / R₀ ∈ Icc (0 : ℝ) 1) ∧
    (R₀ = 1 → 1 / R₀ = 1) ∧
    (R₀ < 1 → ∀ u ∈ Icc (0 : ℝ) 1, Function.IsFixedPt f u ↔ u = 1) ∧
    (∀ i : ℕ, minorOutbreakProb β γ i = extinctionProb ν ^ i ∧
      minorOutbreakProb β γ i = if 1 < R₀ then (1 / R₀) ^ i else 1) ∧
    (∀ i : ℕ, majorOutbreakProb β γ i = 1 - minorOutbreakProb β γ i) ∧
    (1 < R₀ → IsStableEquilibrium g (1 / R₀) ∧ IsUnstableEquilibrium g 1) ∧
    (R₀ < 1 → IsStableEquilibrium g 1)

end WantedExt.Biology.WhittleMinorOutbreakWanted
