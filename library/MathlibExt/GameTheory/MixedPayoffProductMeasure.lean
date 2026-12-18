/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GameTheory.MixedNashExistence
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.Probability.ProbabilityMassFunction.Constructions
public import Mathlib.Probability.ProbabilityMassFunction.Integrals
import Mathlib.Tactic

/-!
# Expected payoffs of independent mixtures as integrals against product measures

A mixed strategy of a player with finitely many actions is a probability vector
`p : StdSimplex ℝ X`. This file turns it into a probability mass function `StdSimplex.toPMF p`
and a probability measure `StdSimplex.toMeasure p` on any measurable structure on `X` in which
singletons are measurable. The measure is the finite weighted sum of Dirac masses
`∑ x, ENNReal.ofReal (p.weights x) • Measure.dirac x`, and the mass of the atom `{x}` is the
weight `p.weights x`.

For a mixed profile `σ`, the players randomize independently: the joint law of the pure profile is
the finite product measure `Measure.pi fun j => (σ j).toMeasure`. The atom of a pure profile `a`
has mass `∏ j, (σ j).weights (a j)`, and the main theorem
`MixedNashExistence.expectedPayoff_eq_integral_pi` identifies the expected payoff
`MixedNashExistence.expectedPayoff u σ i`, defined as a weighted finite sum, with the Bochner
integral of `u i` against this product measure. No continuous action space is involved.

## References

* M. J. Osborne and A. Rubinstein, *A Course in Game Theory*, MIT Press, 1994, Section 3.1
  (mixed strategies and the independence of the players' randomizations).
-/

@[expose] public section

open MeasureTheory
open scoped ENNReal

namespace Convexity.StdSimplex

variable {X : Type*} [Fintype X]

/-- The probability mass function with the weights of the probability vector `p`. -/
noncomputable def toPMF (p : StdSimplex ℝ X) : PMF X :=
  PMF.ofFintype (fun x => ENNReal.ofReal (p.weights x)) (by
    rw [← ENNReal.ofReal_sum_of_nonneg fun x _ => p.weights_nonneg x, p.total_of_fintype,
      ENNReal.ofReal_one])

@[simp]
theorem toPMF_apply (p : StdSimplex ℝ X) (x : X) : p.toPMF x = ENNReal.ofReal (p.weights x) :=
  rfl

theorem toReal_toPMF_apply (p : StdSimplex ℝ X) (x : X) : (p.toPMF x).toReal = p.weights x :=
  ENNReal.toReal_ofReal (p.weights_nonneg x)

variable [MeasurableSpace X]

/-- The probability measure with the weights of the probability vector `p`. -/
noncomputable def toMeasure (p : StdSimplex ℝ X) : Measure X :=
  p.toPMF.toMeasure

instance isProbabilityMeasure_toMeasure (p : StdSimplex ℝ X) :
    IsProbabilityMeasure p.toMeasure :=
  PMF.toMeasure.isProbabilityMeasure _

variable [MeasurableSingletonClass X]

/-- The atom `{x}` has mass `p.weights x`. -/
@[simp]
theorem toMeasure_singleton (p : StdSimplex ℝ X) (x : X) :
    p.toMeasure {x} = ENNReal.ofReal (p.weights x) :=
  p.toPMF.toMeasure_apply_singleton x (measurableSet_singleton x)

/-- The atom `{x}` has real mass `p.weights x`. -/
@[simp]
theorem toMeasure_real_singleton (p : StdSimplex ℝ X) (x : X) :
    p.toMeasure.real {x} = p.weights x := by
  rw [measureReal_def, toMeasure_singleton, ENNReal.toReal_ofReal (p.weights_nonneg x)]

/-- The measure of `p` is the finite sum of the Dirac masses weighted by `p`. -/
theorem toMeasure_eq_sum_dirac (p : StdSimplex ℝ X) :
    p.toMeasure = ∑ x, ENNReal.ofReal (p.weights x) • Measure.dirac x := by
  classical
  refine Measure.ext_of_singleton fun y => ?_
  rw [toMeasure_singleton, FunLike.coe_sum, Finset.sum_apply, Finset.sum_eq_single y]
  · simp
  · intro x _ hxy
    simp [hxy]
  · simp

/-- The point mass `single x` gives the Dirac measure at `x`. -/
@[simp]
theorem toMeasure_single (x : X) : (single x : StdSimplex ℝ X).toMeasure = Measure.dirac x := by
  classical
  refine Measure.ext_of_singleton fun y => ?_
  by_cases h : x = y
  · subst h; simp [weights_single]
  · simp [weights_single, h, Ne.symm h]

/-- Integrating against the measure of `p` is the `p`-weighted sum. -/
theorem integral_toMeasure (p : StdSimplex ℝ X) (f : X → ℝ) :
    ∫ x, f x ∂p.toMeasure = ∑ x, p.weights x * f x := by
  rw [integral_fintype Integrable.of_finite]
  simp

end Convexity.StdSimplex

namespace MathlibExt.GameTheory.MixedNashExistence

open Convexity

variable {ι : Type*} [Fintype ι] {A : ι → Type*} [∀ j, Fintype (A j)]
  [∀ j, MeasurableSpace (A j)]

/-- The joint law of the pure profile when each player `j` independently draws an action from
the mixed strategy `σ j`: the product of the players' probability measures. -/
noncomputable def profileMeasure (σ : ∀ j, StdSimplex ℝ (A j)) : Measure (∀ j, A j) :=
  Measure.pi fun j => (σ j).toMeasure

instance isProbabilityMeasure_profileMeasure (σ : ∀ j, StdSimplex ℝ (A j)) :
    IsProbabilityMeasure (profileMeasure σ) := by
  unfold profileMeasure
  infer_instance

variable [∀ j, MeasurableSingletonClass (A j)]

/-- The atom of the pure profile `a` has mass `∏ j, (σ j).weights (a j)` under the product of
the mixed strategies. -/
@[simp]
theorem profileMeasure_real_singleton (σ : ∀ j, StdSimplex ℝ (A j)) (a : ∀ j, A j) :
    (profileMeasure σ).real {a} = ∏ j, (σ j).weights (a j) := by
  rw [measureReal_def, profileMeasure, Measure.pi_singleton, ENNReal.toReal_prod]
  simp

omit [∀ j, MeasurableSingletonClass (A j)] in
/-- Each coordinate of the product law is the player's own mixed strategy. -/
theorem profileMeasure_map_eval (σ : ∀ j, StdSimplex ℝ (A j)) (j : ι) :
    (profileMeasure σ).map (fun a => a j) = (σ j).toMeasure :=
  (measurePreserving_eval (fun j => (σ j).toMeasure) j).map_eq

/-- **Expected payoff as a product-measure integral.** For finitely many players with finite
action sets carrying any measurable structure with measurable singletons, player `i`'s expected
payoff at the independent mixed profile `σ` is the integral of the payoff `u i` against the
product of the players' mixed-strategy measures. -/
theorem expectedPayoff_eq_integral_pi [DecidableEq ι] (u : ι → (∀ j, A j) → ℝ)
    (σ : ∀ j, StdSimplex ℝ (A j)) (i : ι) :
    expectedPayoff u σ i = ∫ a, u i a ∂(Measure.pi fun j => (σ j).toMeasure) := by
  change _ = ∫ a, u i a ∂(profileMeasure σ)
  rw [integral_fintype Integrable.of_finite, expectedPayoff]
  simp

end MathlibExt.GameTheory.MixedNashExistence
