/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Domains.Biology.Dynamics.IncentiveDynamics

/-!
# Payoff-positive incentive dynamics: stability of an interior ESS

A deferred result on incentive dynamics, in the notation of
`Domains.Biology.Dynamics.IncentiveDynamics`. For a payoff matrix `A` (linear fitness
`f(x) = A x`), an interior evolutionarily stable state `p`
(`MathlibExt.Biology.Dynamics.Replicator.IsESS`) and a payoff-positive incentive `φ`
(`IsPayoffPositive`), the incentive dynamic `x' = field φ x` is considered near `p`. Distances are
in the sup norm, and the simplex is the set of `x` with `x_i ≥ 0` for all `i` and
`∑_i x_i = 1`.

## Main statements

* `isESS_asymptoticallyStable_of_isPayoffPositive`: if `φ` is continuously differentiable at
  every point of a neighbourhood of `p` and the derivative of `field φ` at `p` does not vanish on
  the vectors `v` with `∑_i v_i = 0`, then `p` is Lyapunov stable and locally attracting for the
  forward solutions starting in the simplex.

## References

* M. Harper and D. Fryer, *Lyapunov functions for time-scale dynamics on Riemannian geometries of
  the simplex*, Dyn. Games Appl. 5(3) (2015) 318–333; numbering of arXiv:1210.5539v4 (the version
  read): Section 4 and Theorem 2, which Harper and Fryer give as a paraphrase of a result of
  R. Cressman, *Local stability of smooth selection dynamics for normal form games*, Math. Social
  Sci. 34(1) (1997) 1–19.
-/

@[expose] public section

namespace WantedExt.Biology.Dynamics.IncentiveDynamicsWanted

open Filter Topology
open Domains.Biology.Dynamics.IncentiveDynamics
open MathlibExt.Biology.Dynamics.Replicator (IsESS)
open MathlibExt.Analysis.ODE (IsForwardSolution)

variable {ι : Type*} [Fintype ι]

/-- **Interior ESS under payoff-positive incentive dynamics.** Let `A` be a payoff matrix, `p` an
evolutionarily stable state of `A` with `p_i > 0` for all `i`, and `φ` a payoff-positive incentive
for `A` that is continuously differentiable at every point of a neighbourhood of `p`. Suppose the
derivative of `field φ` at `p` is nonzero at some `v` with `∑_i v_i = 0`. Then for every `ε > 0`
there is `δ > 0` such that every forward solution of `x' = field φ x` starting at a state of the
simplex within `δ` of `p` stays within `ε` of `p` at every `t ≥ 0`, and there is `δ > 0` such
that every such solution starting within `δ` of `p` converges to `p` (sup norm). Harper and Fryer
state it as: an interior ESS is asymptotically stable for any smooth payoff-positive dynamic with a
nontrivial linearization about it, for linear fitness.

Source: M. Harper and D. Fryer, Dyn. Games Appl. 5(3) (2015) 318–333, numbering of
arXiv:1210.5539v4 (the version read): Theorem 2 and Section 4, given there as a paraphrase of
a result of R. Cressman, Math. Social Sci. 34(1) (1997) 1–19. -/
theorem_wanted isESS_asymptoticallyStable_of_isPayoffPositive {A : Matrix ι ι ℝ}
    {φ : (ι → ℝ) → ι → ℝ} {p : ι → ℝ} (hA : IsESS A p) (hp : ∀ i, 0 < p i)
    (hφ : IsPayoffPositive A φ) (hd : ∀ᶠ y in 𝓝 p, ContDiffAt ℝ 1 φ y)
    (hlin : ∃ v : ι → ℝ, ∑ i, v i = 0 ∧ fderiv ℝ (field φ) p v ≠ 0) :
    (∀ ε > 0, ∃ δ > 0, ∀ x : ℝ → ι → ℝ, IsForwardSolution (field φ) x →
      (∀ i, 0 ≤ x 0 i) → ∑ i, x 0 i = 1 → ‖x 0 - p‖ < δ → ∀ t, 0 ≤ t → ‖x t - p‖ < ε) ∧
    ∃ δ > 0, ∀ x : ℝ → ι → ℝ, IsForwardSolution (field φ) x → (∀ i, 0 ≤ x 0 i) →
      ∑ i, x 0 i = 1 → ‖x 0 - p‖ < δ → Tendsto x atTop (𝓝 p)

end WantedExt.Biology.Dynamics.IncentiveDynamicsWanted
