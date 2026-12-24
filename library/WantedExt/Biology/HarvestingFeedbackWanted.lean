/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Domains.Biology.Ecology.HarvestingControlledStock
public import Mathlib.Topology.MetricSpace.Lipschitz

/-! # Verification and uniqueness for bounded stochastic harvesting

The bounded assertions below are the constrained variants of the preprint's
verification and optimal-feedback arguments. They are not a transcription of its
Proposition 3, which uses an unconstrained effort that need not be admissible.

Source: Pramanik and Johora, <https://arxiv.org/abs/2606.08428v1>, Eqs. (6)–(10)
and Propositions 3–4.
-/

@[expose] public section

open Set MeasureTheory ProbabilityTheory
open scoped NNReal

namespace WantedExt.Biology.HarvestingFeedbackWanted

open Domains.Biology.Ecology.StochasticHarvesting

/-- Local Lipschitz growth on the positive state space, equivalently Lipschitz
on every closed stock interval strictly inside that space.

Source: Pramanik and Johora, <https://arxiv.org/abs/2606.08428v1>, Propositions 3–4. -/
def IsLocallyLipschitzGrowth (f : ℝ → ℝ) : Prop :=
  ∀ a b : ℝ, 0 < a → a ≤ b → ∃ K : ℝ≥0, LipschitzOnWith K f (Icc a b)

/-- Each admissible control yields a positive non-explosive strong solution,
pathwise unique for the fixed Brownian driver.

Source: Pramanik and Johora, <https://arxiv.org/abs/2606.08428v1>, Proposition 2
and the well-posedness discussion in the proof of Proposition 4. -/
def OpenLoopWellPosed {Ω : Type*} {m : MeasurableSpace Ω} (p : Params) (f : ℝ → ℝ)
    (P : Measure Ω) (F : Filtration ℝ≥0 m) (W : Process Ω) (t T : ℝ≥0) (x : ℝ) : Prop :=
  ∀ E, IsAdmissible p P F t T E →
    StronglyWellPosed P t T (IsStrongSolution p f P F W t T x E)

/-- A common exponent witnessing polynomial growth of the candidate and giving
an integrable stock supremum for each controlled solution. Use at least the
first moment for the profit, which grows linearly in stock under bounded effort.
No uniform numerical bound across controls or moment of every order is imposed.

Derived here to make explicit the moment hypothesis used in the localization step.

Source: Pramanik and Johora, <https://arxiv.org/abs/2606.08428v1>, proof of Proposition 3. -/
def VerificationMoments {Ω : Type*} {m : MeasurableSpace Ω} (p : Params) (f : ℝ → ℝ)
    (P : Measure Ω) (F : Filtration ℝ≥0 m) (W : Process Ω) (t T : ℝ≥0) (x : ℝ)
    (V : ℝ → ℝ → ℝ) : Prop :=
  ∃ k : ℕ, ∃ C : ℝ, 0 ≤ C ∧
    (∀ s ∈ Icc 0 (T : ℝ), ∀ y > 0, |V s y| ≤ C * (1 + y ^ k)) ∧
    ∀ E X, IsAdmissible p P F t T E → IsStrongSolution p f P F W t T x E X →
      StockMomentBound P t T X (max 1 k)

/-- The controlled equation with the candidate's projected feedback in its drift.

Source: Pramanik and Johora, <https://arxiv.org/abs/2606.08428v1>, Proposition 4. -/
def IsClosedLoopSolution {Ω : Type*} {m : MeasurableSpace Ω} (p : Params) (f : ℝ → ℝ)
    (P : Measure Ω) (F : Filtration ℝ≥0 m) (W : Process Ω) (t T : ℝ≥0) (x : ℝ)
    (V : ℝ → ℝ → ℝ) (X : Process Ω) : Prop :=
  IsStrongSolution p f P F W t T x (feedbackProcess p V t T X) X

/-- Verification on the bounded effort interval: a classical zero-terminal HJB
candidate with the needed stock moments is the value, and its closed-loop
feedback attains that value whenever the closed-loop solution is well posed.

Derived here by combining the Itô verification argument of the preprint with its
bounded argmax; the preprint's Proposition 3 itself uses the unprojected selector.

Source: Pramanik and Johora, <https://arxiv.org/abs/2606.08428v1>, proof of Proposition 3
and Proposition 4 (projection onto the bounded interval).
-/
theorem_wanted bounded_verification {Ω : Type*} {m : MeasurableSpace Ω} (p : Params) (f : ℝ → ℝ)
    (P : Measure Ω) [IsProbabilityMeasure P] (F : Filtration ℝ≥0 m)
    [F.IsRightContinuous] [F.IsComplete P] (W : Process Ω) (hW : IsBrownianDriver P F W)
    (t T : ℝ≥0) (ht : t ≤ T) (x : ℝ) (hx : 0 < x) (V : ℝ → ℝ → ℝ)
    (hf : IsLocallyLipschitzGrowth f) (hV : IsClassicalHJB p f T V)
    (hOpen : OpenLoopWellPosed p f P F W t T x) (hm : VerificationMoments p f P F W t T x V)
    (hClosed : StronglyWellPosed P t T (IsClosedLoopSolution p f P F W t T x V)) :
    V t x = value p f P F W t T x ∧
    ∀ X, IsClosedLoopSolution p f P F W t T x V X →
      IsAdmissible p P F t T (feedbackProcess p V t T X) ∧
      payoff p P t T (feedbackProcess p V t T X) X = value p f P F W t T x

/-- Under actual drift linear growth and uniform local spatial regularity of the
candidate's stock derivative, the closed-loop equation is well posed and the
projected feedback attains the value. Every optimal admissible effort agrees with
it for Lebesgue time × probability almost every pair, not necessarily at every
time. This is the detailed conclusion of Proposition 4, rather than its opening
wording about indistinguishability.

Derived here with the positive-state open-loop and moment assumptions of the
verification setup retained. Linear growth alone does not guarantee positivity
if the per-capita rate is singular at the zero boundary.

Source: Pramanik and Johora, <https://arxiv.org/abs/2606.08428v1>, Proposition 4
(bounded projection and almost-everywhere uniqueness) and its proof
(local Lipschitz argument), with the drift-growth condition on the actual coefficient.
-/
theorem_wanted bounded_feedback_existence_unique {Ω : Type*} {m : MeasurableSpace Ω}
    (p : Params) (f : ℝ → ℝ) (P : Measure Ω) [IsProbabilityMeasure P] (F : Filtration ℝ≥0 m)
    [F.IsRightContinuous] [F.IsComplete P] (W : Process Ω) (hW : IsBrownianDriver P F W)
    (t T : ℝ≥0) (ht : t ≤ T) (x : ℝ) (hx : 0 < x) (V : ℝ → ℝ → ℝ)
    (hf : IsLocallyLipschitzGrowth f) (hgrowth : LinearGrowthDrift f)
    (hV : IsClassicalHJB p f T V) (hreg : UniformSlopeRegularity T V)
    (hOpen : OpenLoopWellPosed p f P F W t T x) (hm : VerificationMoments p f P F W t T x V) :
    StronglyWellPosed P t T (IsClosedLoopSolution p f P F W t T x V) ∧
    V t x = value p f P F W t T x ∧
    ∀ X, IsClosedLoopSolution p f P F W t T x V X →
      let E := feedbackProcess p V t T X
      IsAdmissible p P F t T E ∧ payoff p P t T E X = value p f P F W t T x ∧
      ∀ G Y, IsAdmissible p P F t T G → IsStrongSolution p f P F W t T x G Y →
        payoff p P t T G Y = value p f P F W t T x → EqualEffortAE P t T G E

end WantedExt.Biology.HarvestingFeedbackWanted
