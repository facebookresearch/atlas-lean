/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Domains.Biology.Neuroscience.ExcitableCTRNN.Field
public import Mathlib.Algebra.Group.EvenFunction
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.ODE.Basic
public import Mathlib.Data.PNat.Basic
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.Probability.Distributions.Gaussian.Real

@[expose] public section

namespace WantedExt.Biology.Neuroscience.SCSRateNetworkWanted

open Domains.Biology.Neuroscience.ExcitableCTRNN (networkField)
open MeasureTheory ProbabilityTheory
open scoped ContDiff NNReal

/-- The Sompolinsky–Crisanti–Sommers rate network for `N ≥ 1` cells, gain `g > 0`, and an odd,
smooth, strictly increasing activation `φ` valued in `(-1, 1)`, with `φ(0) = 0`, `φ'(0) = 1`, and
`0 < φ'(x) ≤ 1` for every real `x`. The canonical choice is `tanh`. The activation is
`1`-Lipschitz. The coupling law is the product of centered Gaussians of variance `g²/N`, with one
independent entry per ordered pair of cells. For each realization `J`, the autonomous field has
coordinates `F_J(x)_i = -x_i + ∑ j, J_ij * φ(x_j)`.

For every `J`, the field is globally Lipschitz and has the origin as an equilibrium. For each
initial time and state, there is a unique solution defined on all of `ℝ`. For each `J` there is
a compact closed ball of positive radius in the state space with the sup norm, such that every
solution in the ball at an initial time stays there at all later times.

Source: [H. Sompolinsky, A. Crisanti, and H. J. Sommers, *Chaos in random neural networks*
(Eq. (1))][sompolinsky1988chaos] (not read; unverified); [J. Kadmon and H. Sompolinsky,
*Transition to chaos in random neuronal networks*][kadmon2015transition] (not read; unverified).
-/
def_wanted scsRateNetwork (N : ℕ+) (g : {g : ℝ≥0 // 0 < g})
    (φ : {φ : ℝ → ℝ // Function.Odd φ ∧ ContDiff ℝ ∞ φ ∧ StrictMono φ ∧
      (∀ x, φ x ∈ Set.Ioo (-1) 1) ∧ φ 0 = 0 ∧ deriv φ 0 = 1 ∧
      ∀ x, deriv φ x ∈ Set.Ioc 0 1}) :
    let State := Fin (N : ℕ) → ℝ
    let Entries := Fin (N : ℕ) × Fin (N : ℕ) → ℝ
    { model : Measure Entries × (Entries → State → State) //
      model.1 = Measure.pi (fun _ : Fin (N : ℕ) × Fin (N : ℕ) ↦
        gaussianReal 0 (g.val ^ 2 / ((N : ℕ) : ℝ≥0))) ∧
      LipschitzWith 1 φ.val ∧
      ∀ J,
        let F := model.2 J
        let v := fun (_ : ℝ) ↦ F
        F = networkField (fun i j ↦ J (i, j)) φ.val 0 ∧
        (∃ L : ℝ≥0, LipschitzWith L F) ∧
        (∀ t₀ x₀, ∃! x, x t₀ = x₀ ∧ IsIntegralCurve x v) ∧
        (∃ (c : State) (r : ℝ), 0 < r ∧ IsCompact (Metric.closedBall c r) ∧
          ∀ x, IsIntegralCurve x v → ∀ t₀ t, t₀ ≤ t →
            x t₀ ∈ Metric.closedBall c r → x t ∈ Metric.closedBall c r) ∧
        F 0 = 0 }

end WantedExt.Biology.Neuroscience.SCSRateNetworkWanted
