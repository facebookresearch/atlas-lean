/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import MathlibExt.Analysis.ODE.MaximalSolution
public import MathlibExt.Probability.Process.ContinuousTimeMarkovChain.Semigroup

set_option autoImplicit false

public section

open Matrix ProbabilityTheory

namespace WantedExt.Probability.FiniteTypeBranchingRiccatiWanted

/-- **Global solution of the finite-type branching Riccati equation.** For a rate matrix `A`
on a nonempty finite state space, `γ > 0` and coordinatewise nonnegative `f`, the column-vector
IVP `u' = A *ᵥ u - (γ / 2) • u ^ 2`, `u 0 = f`, has a unique global `C¹` solution on
`[0, ∞)`, with coordinatewise squaring, and
`0 ≤ u t i ≤ (ctmcTransition A t *ᵥ f) i ≤ ‖f‖` for every `t ≥ 0` and `i`.
Here `‖f‖` is the finite function-space supremum norm. Solutions are represented on `ℝ`;
regularity, the derivative (including at zero), and uniqueness are required within `[0, ∞)`.

Source: K. Fleischmann and J. M. Swart, *Trimmed trees and embedded particle systems*,
Annals of Probability 32 (2004), §2.3.1, equation (2.43) and Lemmas 25–26,
https://arxiv.org/pdf/math/0410113, with `G = A`, `α = γ / 2` and `β = 0`. -/
theorem_wanted finiteTypeBranchingRiccati_global_solution
    {E : Type*} [Fintype E] [Nonempty E] [DecidableEq E]
    (A : Matrix E E ℝ) (hA : IsRateMatrix A)
    (γ : ℝ) (hγ : 0 < γ) (f : E → ℝ) (hf : ∀ i, 0 ≤ f i) :
    ∃ u : ℝ → E → ℝ,
      ContDiffOn ℝ 1 u (Set.Ici 0) ∧
      u 0 = f ∧
      (∀ t ∈ Set.Ici 0,
        HasDerivWithinAt u (A *ᵥ u t - (γ / 2) • (u t ^ 2)) (Set.Ici 0) t) ∧
      (∀ v : ℝ → E → ℝ,
        ContDiffOn ℝ 1 v (Set.Ici 0) → v 0 = f →
        (∀ t ∈ Set.Ici 0,
          HasDerivWithinAt v (A *ᵥ v t - (γ / 2) • (v t ^ 2)) (Set.Ici 0) t) →
        Set.EqOn v u (Set.Ici 0)) ∧
      ∀ t ∈ Set.Ici 0, ∀ i : E,
        0 ≤ u t i ∧
        u t i ≤ (ctmcTransition A t *ᵥ f) i ∧
        (ctmcTransition A t *ᵥ f) i ≤ ‖f‖

end WantedExt.Probability.FiniteTypeBranchingRiccatiWanted
