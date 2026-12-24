/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.Physiology.UniformDistributionMomentApproximation

/-!
# Tests for the uniform distribution-moment approximation

With zero rates and zero velocity, the binding and loss moments vanish, so constant moment
trajectories with `M0 > 0` and `M0 M2 > M1²` solve the closed system:

* on the whole real line, which the wanted specification allows, for its specification;
* on the single time `0`, a set that is not open and so cannot be given to the wanted
  specification, for the general construction.

Trajectories whose zeroth moment vanishes solve neither.
-/

namespace DomainsTest.Biology.Physiology.UniformDistributionMomentApproximation

open MeasureTheory Domains.Biology.Physiology.HuxleyMoments
open WantedExt.Biology.UniformDistributionMomentApproximationWanted

private theorem bindingMoment_zero (k : ℕ) : bindingMoment (fun _ => (0 : ℝ)) k = 0 := by
  simp [bindingMoment]

private theorem uniformLoss_zero (k : ℕ) (M0 M1 M2 : ℝ) :
    uniformLoss (fun _ => 0) (fun _ => 0) k M0 M1 M2 = 0 := by
  simp [uniformLoss]

-- Constant moments `(1, 0, 1)` solve the system with zero rates and velocity on any time set.
private theorem const_solves (I : Set ℝ) :
    uniformMomentApproximation I (fun _ => 0) (fun _ => 0) (fun _ => 0)
      (fun _ => 1) (fun _ => 0) (fun _ => 1) := by
  intro t _
  refine ⟨one_pos, by norm_num, ?_, ?_, ?_⟩ <;>
    simpa [bindingMoment_zero, uniformLoss_zero] using hasDerivAt_const t _

-- The zero function is a finite piecewise polynomial.
private theorem zero_piecewisePolynomial : finitePiecewisePolynomial (fun _ => 0) :=
  ⟨1, fun _ => Set.univ, fun _ => 0, fun _ => ⟨Set.ordConnected_univ, MeasurableSet.univ⟩,
    fun _ => ⟨0, trivial⟩, fun _ _ _ => by simp⟩

/-- On the whole real line, constant moments solve the wanted specification's system. -/
example :
    (uniform_distribution_moment_approximation Set.univ isOpen_univ (fun _ => 0) (fun _ => 0)
      (fun _ => 0) zero_piecewisePolynomial zero_piecewisePolynomial
      (fun _ _ => by simp)).1
        (fun _ => 1) (fun _ => 0) (fun _ => 1) :=
  ((uniform_distribution_moment_approximation _ _ _ _ _ _ _ _).2 _ _ _).2 (const_solves _)

/-- On the single time `0`, which is not an open set, constant moments solve the general
construction's system. -/
example : uniformMomentApproximation {0} (fun _ => 0) (fun _ => 0) (fun _ => 0)
    (fun _ => 1) (fun _ => 0) (fun _ => 1) :=
  const_solves _

/-- Trajectories whose zeroth moment vanishes do not solve the system on a nonempty time set. -/
example (v f g M1 M2 : ℝ → ℝ) :
    ¬ uniformMomentApproximation {0} v f g (fun _ => 0) M1 M2 := fun h =>
  lt_irrefl _ (h 0 rfl).1

end DomainsTest.Biology.Physiology.UniformDistributionMomentApproximation
