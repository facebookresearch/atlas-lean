/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Probability.ProbabilityMassFunction.Basic
public import PhyslibExt.Chemistry.FiniteEnsembles

public section

open scoped ENNReal

namespace WantedExt.StatisticalMechanics

open Classical in
/-- For a finite state space $X$, an energy function $E : X \to \mathbb{R}$ and any
$u \in \mathbb{R}$, the exact shell is $\{x \in X : E(x) = u\}$. -/
noncomputable def energyShell {X : Type*} [Fintype X] (E : X → ℝ) (u : ℝ) : Finset X :=
  Finset.univ.filter (fun x => E x = u)

open Classical in
/-- For an attained energy `u`, the microcanonical law is a probability mass function on the
original finite microstate space `X`. Its exact shell `A = {x | E x = u}` has positive
multiplicity `g = A.card`; each shell member has mass `1 / g` and every other state has mass zero.
The attainment hypothesis excludes empty shells. Its Shannon entropy, using the finite-ensemble
prerequisite with real weights, is `log g` in nats.

Sources: David Tong, *Statistical Physics*, §§1.2, 1.2.1 and 1.3.3, equations (1.1), (1.2) and
(1.30), https://www.damtp.cam.ac.uk/user/tong/statphys/statmechhtml/S1.html;
Mathlib's `MeasureTheory.Measure.uniformOfFinset_apply_singleton`, for the uniform shell masses. -/
def_wanted microcanonicalLaw (X : Type*) [Fintype X] (E : X → ℝ) (u : ℝ)
    (hu : ∃ x : X, E x = u) :
    let A := energyShell E u
    let g := A.card
    { μ : PMF X //
      0 < g ∧
      (∀ x : X, μ x = if x ∈ A then 1 / (g : ℝ≥0∞) else 0) ∧
      Chemistry.FiniteEnsembles.shannonEntropy (fun x => (μ x).toReal) = Real.log (g : ℝ) }

end WantedExt.StatisticalMechanics
