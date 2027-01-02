/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.MachineLearning.Perceptron
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
public import Mathlib.MeasureTheory.Measure.Typeclasses.Probability

/-!
# Separability with a margin and a radius bound

One unit vector and one offset must work on a single event of probability one.
For homogeneous separation the offset is fixed to zero.
-/

@[expose] public section

set_option autoImplicit false

namespace Cslib.MachineLearning

open MeasureTheory Matrix
open scoped RealInnerProductSpace

variable {d : ℕ} (D : Measure (EuclideanSpace ℝ (Fin d) × Bool))

/-- A separator for `D` with positive margin `γ` and nonnegative radius bound `ρ` consists
of a unit vector `u` and a real offset `b`. With probability one the signed score is at
least `γ` and the input norm is at most `ρ`. The label `true` contributes `+1` and `false`
contributes `-1` via `Perceptron.sign`. Positive dimension and the probability law are
retained to specify the setting, even though the formula makes sense more generally.

Source: [S. Shalev-Shwartz and S. Ben-David, *Understanding Machine Learning: From Theory to
Algorithms* (author copy, §15.1.2, Definition 15.3, p. 206)][shalevshwartz2014understanding]
(not read; unverified). -/
def IsMarginSeparator [_hd : NeZero d] [_hD : IsProbabilityMeasure D]
    (γ ρ : ℝ) (u : EuclideanSpace ℝ (Fin d)) (b : ℝ) : Prop :=
  0 < γ ∧ 0 ≤ ρ ∧ ‖u‖ = 1 ∧
    D {p | γ ≤ Perceptron.sign p.2 * (⟪u, p.1⟫ + b) ∧ ‖p.1‖ ≤ ρ} = 1

variable [NeZero d] [IsProbabilityMeasure D]

/-- A probability law on labeled examples in positive dimension is separable with
positive margin `γ` and nonnegative radius bound `ρ` if some unit normal and some real
offset satisfy the joint margin and radius condition with probability one.

Source: [S. Shalev-Shwartz and S. Ben-David, *Understanding Machine Learning: From Theory to
Algorithms* (author copy, §15.1.2, Definition 15.3, p. 206)][shalevshwartz2014understanding]
(not read; unverified). -/
def SeparableWithMargin (γ ρ : ℝ) : Prop :=
  ∃ u b, IsMarginSeparator D γ ρ u b

/-- A probability law on labeled examples in positive dimension is homogeneously
separable with positive margin `γ` and nonnegative radius bound `ρ` if some unit normal
satisfies the joint condition with probability one at offset zero.

Source: [S. Shalev-Shwartz and S. Ben-David, *Understanding Machine Learning: From Theory to
Algorithms* (author copy, §15.1.2, Definition 15.3, p. 206)][shalevshwartz2014understanding]
(not read; unverified). -/
def HomogeneouslySeparableWithMargin (γ ρ : ℝ) : Prop :=
  ∃ u, IsMarginSeparator D γ ρ u 0

/-- For a probability law in positive dimension, a separator equivalently has positive
margin, nonnegative radius bound, unit norm, and satisfies the signed dot product and
squared radius inequalities almost everywhere. At offset zero these are the two example
conditions in `Perceptron.mistakes_le_div`. The equivalence is derived here
using `mem_ae_iff_prob_eq_one` and `EuclideanSpace.inner_eq_star_dotProduct`.

Source: [S. Shalev-Shwartz and S. Ben-David, *Understanding Machine Learning: From Theory to
Algorithms* (author copy, §15.1.2, Definition 15.3, p. 206)][shalevshwartz2014understanding]
(not read; unverified). -/
theorem isMarginSeparator_iff_ae (γ ρ : ℝ) (u : EuclideanSpace ℝ (Fin d)) (b : ℝ) :
    IsMarginSeparator D γ ρ u b ↔
      0 < γ ∧ 0 ≤ ρ ∧ ‖u‖ = 1 ∧
      ∀ᵐ p ∂D, γ ≤ Perceptron.sign p.2 * (u.ofLp ⬝ᵥ p.1.ofLp + b) ∧
        p.1.ofLp ⬝ᵥ p.1.ofLp ≤ ρ ^ 2 := by
  unfold IsMarginSeparator
  refine and_congr_right fun _ => and_congr_right fun hρ => and_congr_right fun _ => ?_
  have hm : MeasurableSet {p : EuclideanSpace ℝ (Fin d) × Bool |
      γ ≤ Perceptron.sign p.2 * (⟪u, p.1⟫ + b) ∧ ‖p.1‖ ≤ ρ} := by
    have hs : Measurable (Perceptron.sign : Bool → ℝ) := measurable_of_countable _
    exact (measurableSet_le measurable_const ((hs.comp measurable_snd).mul
      ((continuous_const.inner continuous_fst).add continuous_const).measurable)).inter
      (measurableSet_le continuous_fst.norm.measurable measurable_const)
  rw [← mem_ae_iff_prob_eq_one hm]
  apply Filter.eventually_congr
  filter_upwards with p
  have hdot (x y : EuclideanSpace ℝ (Fin d)) : x.ofLp ⬝ᵥ y.ofLp = ⟪x, y⟫ := by
    rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct_comm]
  rw [hdot, hdot, real_inner_self_eq_norm_sq, sq_le_sq₀ (norm_nonneg _) hρ]

end Cslib.MachineLearning
