/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Ecology.HarvestingHJB

/-! # Classical candidates for the bounded harvesting HJB

Only the time derivative and the first two stock derivatives are required. Time
at the left endpoint uses a within-interval derivative; stock is always positive
in the PDE. The terminal value is specified by continuity and its boundary data.

Source: Pramanik and Johora, <https://arxiv.org/abs/2606.08428v1>, Eqs. (7)–(10)
and Propositions 3–4 (classical candidate, terminal condition and bounded effort).
-/

@[expose] public section

open Set

namespace Domains.Biology.Ecology.StochasticHarvesting

/-- The time derivative of a candidate on its time horizon.

Derived here: the within-interval convention includes the right derivative at zero.

Source: Pramanik and Johora, <https://arxiv.org/abs/2606.08428v1>, Eq. (7). -/
noncomputable def timeDerivative (T : ℝ) (V : ℝ → ℝ → ℝ) (t x : ℝ) : ℝ :=
  derivWithin (fun s => V s x) (Icc 0 T) t

/-- The stock derivative on nonnegative stock; the stock zero derivative is one-sided.

Source: Pramanik and Johora, <https://arxiv.org/abs/2606.08428v1>, Eq. (7) and Proposition 4. -/
noncomputable def stockDerivative (V : ℝ → ℝ → ℝ) (t x : ℝ) : ℝ :=
  derivWithin (V t) (Ici 0) x

/-- The second stock derivative; only its values at positive stock enter the PDE.

Source: Pramanik and Johora, <https://arxiv.org/abs/2606.08428v1>, Eq. (7). -/
noncomputable def stockSecondDerivative (V : ℝ → ℝ → ℝ) (t x : ℝ) : ℝ :=
  derivWithin (stockDerivative V t) (Ici 0) x

/-- A joint polynomial bound on the absolute value of the candidate, uniform in time.

Source: Pramanik and Johora, <https://arxiv.org/abs/2606.08428v1>, Propositions 3–4. -/
def PolynomialGrowth (T : ℝ) (V : ℝ → ℝ → ℝ) : Prop :=
  ∃ m : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ t ∈ Icc 0 T, ∀ x > 0, |V t x| ≤ C * (1 + x ^ m)

/-- A classical solution of the constrained reduced HJB with zero terminal data.
The derivatives are partial derivatives, not a requirement of joint second
order differentiability in time and stock.

Derived here using the bounded Hamiltonian obtained from Eq. (7) and Proposition 4;
the preprint's Eq. (10) is the unrestricted nonlinearity.

Source: Pramanik and Johora, <https://arxiv.org/abs/2606.08428v1>, §2.4 and Propositions 3–4. -/
def IsClassicalHJB (p : Params) (f : ℝ → ℝ) (T : ℝ) (V : ℝ → ℝ → ℝ) : Prop :=
  let Q := Ico 0 T ×ˢ Ioi 0
  ContinuousOn (Function.uncurry V) (Icc 0 T ×ˢ Ioi 0) ∧
    ContinuousOn (Function.uncurry (timeDerivative T V)) Q ∧
    ContinuousOn (Function.uncurry (stockDerivative V)) Q ∧
    ContinuousOn (Function.uncurry (stockSecondDerivative V)) Q ∧
    (∀ t ∈ Ico 0 T, ∀ x > 0,
      DifferentiableWithinAt ℝ (fun s => V s x) (Icc 0 T) t ∧
      DifferentiableWithinAt ℝ (V t) (Ici 0) x ∧
      DifferentiableWithinAt ℝ (stockDerivative V t) (Ici 0) x ∧
      -timeDerivative T V t x = reducedRhs p f x (V t x) (stockDerivative V t x)
        (stockSecondDerivative V t x)) ∧
    (∀ x > 0, V T x = 0) ∧ PolynomialGrowth T V

/-- The projected Markov feedback determined by a candidate value function.

Source: Pramanik and Johora, <https://arxiv.org/abs/2606.08428v1>, Proposition 4. -/
noncomputable def valueFeedback (p : Params) (V : ℝ → ℝ → ℝ) (t x : ℝ) : ℝ :=
  feedback p x (stockDerivative V t x)

/-- The feedback determined by any candidate satisfies the effort bounds pointwise.

Derived here independently of whether the candidate satisfies the HJB.

Source: Pramanik and Johora, <https://arxiv.org/abs/2606.08428v1>, Proposition 4. -/
theorem valueFeedback_mem (p : Params) (V : ℝ → ℝ → ℝ) (t x : ℝ) :
    valueFeedback p V t x ∈ efforts p :=
  projected_mem _ _

/-- Uniform spatial bounds and Lipschitz constants on compact stock intervals,
for times before the terminal time. This is a regularity assumption, not a
consequence of a polynomial bound on the value alone.

Source: Pramanik and Johora, <https://arxiv.org/abs/2606.08428v1>, proof of Proposition 4
(local Lipschitz bound for the feedback).
-/
def UniformSlopeRegularity (T : ℝ) (V : ℝ → ℝ → ℝ) : Prop :=
  ∀ R > 0, ∃ C K : ℝ, 0 ≤ C ∧ 0 ≤ K ∧ ∀ t ∈ Ico 0 T,
    (∀ x ∈ Icc 0 R, |stockDerivative V t x| ≤ C) ∧
    ∀ x ∈ Icc 0 R, ∀ y ∈ Icc 0 R,
      |stockDerivative V t x - stockDerivative V t y| ≤ K * |x - y|

/-- Linear growth of the stock drift before harvesting. The bound is on `f(x)x`,
not a bound only on the per-capita rate `f(x)`.

Derived here as the linear-growth condition on the actual coefficient. A linear
bound on `f` alone would allow quadratic stock drift.

Source: Pramanik and Johora, <https://arxiv.org/abs/2606.08428v1>, Propositions 2 and 4
(linear-growth condition and controlled drift).
-/
def LinearGrowthDrift (f : ℝ → ℝ) : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ x > 0, |f x * x| ≤ C * (1 + x)

end Domains.Biology.Ecology.StochasticHarvesting
