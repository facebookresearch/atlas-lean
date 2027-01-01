/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Ecology.HarvestingCandidates
public import MathlibExt.Probability.ItoIntegral
public import MathlibExt.Probability.ItoDensity

/-! # The controlled stock process and payoff

The stock equation uses the existing real Itô integral. The expectation starts
from a deterministic state at time `t`, so it does not condition on the possibly
null event that an already-running diffusion happens to equal `x` at that time.

Source: Pramanik and Johora, <https://arxiv.org/abs/2606.08428v1>, §§2.2–2.3
and Proposition 4.
-/

@[expose] public section

open Set MeasureTheory ProbabilityTheory
open scoped NNReal

namespace Domains.Biology.Ecology.StochasticHarvesting

/-- Real stock and effort processes in the nonnegative-time Itô convention.

Source: Pramanik and Johora, <https://arxiv.org/abs/2606.08428v1>, §2 and Proposition 4. -/
abbrev Process (Ω : Type*) := ℝ≥0 → Ω → ℝ

/-- Brownian driving noise relative to the control filtration: the process is
adapted and almost surely continuous, and future increments are independent of
the past of that filtration, not merely the natural filtration of the process.

Source: Pramanik and Johora, <https://arxiv.org/abs/2606.08428v1>, Proposition 4. -/
def IsBrownianDriver {Ω : Type*} {m : MeasurableSpace Ω} (P : Measure Ω)
    (F : Filtration ℝ≥0 m) (W : Process Ω) : Prop :=
  IsBrownianReal W P ∧ Adapted F W ∧
    ∀ s u : ℝ≥0, s ≤ u → Indep
      (MeasurableSpace.comap (fun ω => W u ω - W s ω) inferInstance) (F s) P

/-- Progressively measurable efforts, bounded by the admissible interval almost
surely at each time. On the finite horizon the bound also gives square integrability.

Source: Pramanik and Johora, <https://arxiv.org/abs/2606.08428v1>, Proposition 4. -/
def IsAdmissible {Ω : Type*} {m : MeasurableSpace Ω} (p : Params) (P : Measure Ω)
    (F : Filtration ℝ≥0 m) (t T : ℝ≥0) (E : Process Ω) : Prop :=
  IsProgressive F E ∧ ∀ s ∈ Icc t T, ∀ᵐ ω ∂P, E s ω ∈ efforts p

/-- Diffusion integrand for the equation started at `t`: the masked integrand
turns the library integral from zero into the integral from `t`.

Derived here to reuse `ProbabilityTheory.itoIntegral`.

Source: Pramanik and Johora, <https://arxiv.org/abs/2606.08428v1>, Proposition 4. -/
noncomputable def noiseIntegrand {Ω : Type*} (p : Params) (t : ℝ≥0) (X : Process Ω) : Process Ω :=
  fun s ω => if t < s then diffusion p (X s ω) else 0

/-- A non-explosive positive strong solution on `[t,T]` driven by the given Brownian
motion, with deterministic initial stock. At each fixed time the integral equation
uses the actual Itô integral (the underlying integrand is Itô-approximable), not
an unevaluated stochastic integral supplied as model data. The state has almost surely continuous
paths on the whole horizon.

Source: Pramanik and Johora, <https://arxiv.org/abs/2606.08428v1>, §2
and the closed-loop equation of Proposition 4. -/
def IsStrongSolution {Ω : Type*} {m : MeasurableSpace Ω} (p : Params) (f : ℝ → ℝ)
    (P : Measure Ω) (F : Filtration ℝ≥0 m) (W : Process Ω) (t T : ℝ≥0) (x : ℝ)
    (E X : Process Ω) : Prop :=
  IsProgressive F X ∧
    (∀ᵐ ω ∂P, X t ω = x ∧ ContinuousOn (fun s => X s ω) (Icc t T) ∧
      ∀ s ∈ Icc t T, 0 < X s ω) ∧
    ∀ s ∈ Icc t T, IsItoApproximable P F (noiseIntegrand p t X) s ∧
      ∀ᵐ ω ∂P,
        IntervalIntegrable (fun r : ℝ => drift p f (X r.toNNReal ω) (E r.toNNReal ω))
          volume (t : ℝ) (s : ℝ) ∧
        X s ω = x + (∫ r in (t : ℝ)..(s : ℝ), drift p f (X r.toNNReal ω) (E r.toNNReal ω)) +
          itoIntegral P F W (noiseIntegrand p t X) s ω

/-- The discounted integral of instantaneous payoff along a sample path.

Source: Pramanik and Johora, <https://arxiv.org/abs/2606.08428v1>, §2.3, Eq. (6). -/
noncomputable def pathGain {Ω : Type*} (p : Params) (t T : ℝ≥0)
    (E X : Process Ω) (ω : Ω) : ℝ :=
  ∫ s in (t : ℝ)..(T : ℝ),
    Real.exp (-p.discount * (s - (t : ℝ))) * profit p (X s.toNNReal ω) (E s.toNNReal ω)

/-- The expected finite-horizon payoff of the given controlled trajectory.

Source: Pramanik and Johora, <https://arxiv.org/abs/2606.08428v1>, §2.3, Eq. (6). -/
noncomputable def payoff {Ω : Type*} [MeasurableSpace Ω] (p : Params) (P : Measure Ω)
    (t T : ℝ≥0) (E X : Process Ω) : ℝ := ∫ ω, pathGain p t T E X ω ∂P

/-- The supremum over admissible controls and their positive strong solutions.
On a well-posed problem the solution is unique up to indistinguishability;
`value` is the ordinary real supremum when the payoff set is nonempty and bounded.

Source: Pramanik and Johora, <https://arxiv.org/abs/2606.08428v1>, §2.3, Eq. (6). -/
noncomputable def value {Ω : Type*} {m : MeasurableSpace Ω} (p : Params) (f : ℝ → ℝ)
    (P : Measure Ω) (F : Filtration ℝ≥0 m) (W : Process Ω) (t T : ℝ≥0) (x : ℝ) : ℝ :=
  sSup {y | ∃ E X, IsAdmissible p P F t T E ∧ IsStrongSolution p f P F W t T x E X ∧
    y = payoff p P t T E X}

/-- An empty time horizon gives zero payoff for every trajectory and effort.

Derived here from the value's time-integral convention, independently of the SDE.

Source: Pramanik and Johora, <https://arxiv.org/abs/2606.08428v1>, §2.3, Eq. (6). -/
theorem payoff_terminal {Ω : Type*} [MeasurableSpace Ω] (p : Params) (P : Measure Ω)
    (T : ℝ≥0) (E X : Process Ω) : payoff p P T T E X = 0 := by
  simp [payoff, pathGain]

/-- Candidate feedback evaluated along a trajectory, with zero effort assigned
at and after the terminal time and before the starting time. The terminal choice
has no effect on the drift or payoff integral.

Derived here to extend a finite-horizon control to the library time index.

Source: Pramanik and Johora, <https://arxiv.org/abs/2606.08428v1>, Proposition 4. -/
noncomputable def feedbackProcess {Ω : Type*} (p : Params) (V : ℝ → ℝ → ℝ)
    (t T : ℝ≥0) (X : Process Ω) : Process Ω :=
  fun s ω => if s ∈ Ico t T then valueFeedback p V s (X s ω) else 0

/-- Existence of a strong solution of the indicated equation and pathwise
uniqueness for the same driving noise and initial stock on `[t,T]`.

Source: Pramanik and Johora, <https://arxiv.org/abs/2606.08428v1>, Propositions 2 and 4. -/
def StronglyWellPosed {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (t T : ℝ≥0)
    (solves : Process Ω → Prop) : Prop :=
  ∃ X, solves X ∧ ∀ Y, solves Y → (∀ᵐ ω ∂P, ∀ s ∈ Icc t T, X s ω = Y s ω)

/-- Integrability of the horizon supremum of the absolute stock to the given
power, used to dominate stopped payoffs and candidate values in verification.
The supremum is the real `sSup`, which is `0` on a path along which that power
is unbounded on `[t,T]`; no path continuous on `[t,T]` is of that kind.

Derived here as a precise moment bound for removing the localization.

Source: Pramanik and Johora, <https://arxiv.org/abs/2606.08428v1>, proof of Proposition 3. -/
def StockMomentBound {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (t T : ℝ≥0)
    (X : Process Ω) (k : ℕ) : Prop :=
  Integrable (fun ω => sSup ((fun s : ℝ≥0 => |X s ω| ^ k) '' Icc t T)) P

/-- Controls agree almost everywhere in time and probability on this horizon.
Values at the endpoints have no effect on this equivalence.

Source: Pramanik and Johora, <https://arxiv.org/abs/2606.08428v1>, Proposition 4. -/
def EqualEffortAE {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (t T : ℝ≥0)
    (E G : Process Ω) : Prop :=
  ∀ᵐ ω ∂P, ∀ᵐ s ∂(volume.restrict (Icc (t : ℝ) (T : ℝ))), E s.toNNReal ω = G s.toNNReal ω

end Domains.Biology.Ecology.StochasticHarvesting
