/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.BSDE
public import MathlibExt.Probability.ItoIntegral
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Convex.Strict

/-!
# A stochastic Stackelberg game between an insurer and a reinsurer

A reinsurer (the leader) sets the premium rate `p t` of a proportional reinsurance contract, and
an insurer (the follower) responds with the proportion `q t` of the insurance risk that it retains.
The claims follow a diffusion with random coefficients, `dC = a dt - σ dW`; the surpluses `X_L`
of the reinsurer and `X_F` of the insurer solve a two-dimensional stochastic differential equation
driven by the Brownian motion `W`. The leader and the follower maximize the expected utilities of
their terminal surpluses, the follower after observing the leader's strategy. A solution of the
game is a pair `(p*, α*(·, p*))` made of the leader's optimal strategy and the follower's best
response to it.

The filtration is the augmented Brownian filtration of
`MathlibExt.Probability.BSDE.IsAugmentedBrownianFiltration`, and stochastic integrals are
the repository's `L²` Itô integral `ProbabilityTheory.itoIntegral`, the same conventions as
`MathlibExt.Probability.BSDE.IsBSDESolution`. Processes are indexed by `ℝ≥0`. The bounds,
dynamics and payoffs concern `[0, T]`; progressivity, adaptation, continuity and measurability
of deterministic rates are imposed globally.

## Main definitions

* `Actuarial.StackelbergReinsurance.IsGameUtility`: the utilities of the game.
* `Actuarial.StackelbergReinsurance.Params`, `IsModel`: the coefficients and their assumptions.
* `Actuarial.StackelbergReinsurance.IsPremiumStrategy`, `IsRetentionStrategy`,
  `IsStrongSolution`, `HasUniqueStrongSolution`, `IsAdmissible`: Definition 2.1.
* `Actuarial.StackelbergReinsurance.insurerPayoff`, `reinsurerPayoff`: `J_F` and `J_L`.
* `Actuarial.StackelbergReinsurance.IsInsurerBestResponse`, `IsReinsurerOptimal`,
  `IsStackelbergSolution`: Definition 2.2.

## References

* [L. Chen and Y. Shen, *On a New Paradigm of Optimal Reinsurance: A Stochastic Stackelberg
  Differential Game Between an Insurer and a Reinsurer* (§2, (2.4)–(2.10), Definitions 2.1
  and 2.2)][chen2018reinsurance]
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Topology
open scoped NNReal ENNReal

namespace Actuarial.StackelbergReinsurance

/-- A **utility function of the game**: continuously differentiable, strictly increasing and
strictly concave on `ℝ`, with the Inada conditions `U'(-∞) = +∞` and `U'(+∞) = 0`.

Source: [L. Chen and Y. Shen, *On a New Paradigm of Optimal Reinsurance: A Stochastic Stackelberg
Differential Game Between an Insurer and a Reinsurer* (§2, the paragraph before (2.9), the
utility functions U_L and U_F)][chen2018reinsurance]. -/
structure IsGameUtility (U : ℝ → ℝ) : Prop where
  contDiff : ContDiff ℝ 1 U
  strictMono : StrictMono U
  strictConcave : StrictConcaveOn ℝ Set.univ U
  inada_atBot : Tendsto (deriv U) atBot atTop
  inada_atTop : Tendsto (deriv U) atTop (𝓝 0)

/-- The coefficients of the game on a probability space `Ω`, for a horizon `T`: the claim drift
`a` and volatility `σ`, the insurer's relative security loading `θ` and the upper bound `η` of the
reinsurer's loading, the deterministic interest rates `ρL` of the reinsurer and `ρF` of the
insurer, and the initial surpluses `x0L` and `x0F`. -/
structure Params (Ω : Type*) where
  /-- The drift `a` of the claim process `dC = a dt - σ dW`. -/
  a : ℝ≥0 → Ω → ℝ
  /-- The volatility `σ` of the claim process. -/
  σ : ℝ≥0 → Ω → ℝ
  /-- The insurer's relative security loading `θ`. -/
  θ : ℝ≥0 → Ω → ℝ
  /-- The upper bound `η` of the reinsurer's relative security loading. -/
  η : ℝ≥0 → Ω → ℝ
  /-- The deterministic interest rate `ρL` of the reinsurer's surplus. -/
  ρL : ℝ≥0 → ℝ
  /-- The deterministic interest rate `ρF` of the insurer's surplus. -/
  ρF : ℝ≥0 → ℝ
  /-- The reinsurer's initial surplus. -/
  x0L : ℝ
  /-- The insurer's initial surplus. -/
  x0F : ℝ
  /-- The time horizon. -/
  T : ℝ≥0

variable {Ω : Type*} {mΩ : MeasurableSpace Ω}

/-- The premium rate `c t = (1 + θ t) a t` that the insurer receives from its clients. -/
def Params.c (m : Params Ω) (t : ℝ≥0) (ω : Ω) : ℝ :=
  (1 + m.θ t ω) * m.a t ω

/-- The upper bound `g t = (1 + η t) a t` of the reinsurance premium rate. -/
def Params.g (m : Params Ω) (t : ℝ≥0) (ω : Ω) : ℝ :=
  (1 + m.η t ω) * m.a t ω

/-- The standing assumptions of the model: `F` is the augmented Brownian filtration of `B`; `a`,
`σ`, `θ` and `η` are `F`-progressive, positive and uniformly bounded on `[0, T]`, with `η ≥ θ`;
`ρL` and `ρF` are measurable, positive and bounded on `[0, T]`; and the initial surpluses are
positive. The source assumes the processes `F`-adapted; progressive measurability, which implies
it, is what the Itô integral and the time integrals below use. Measurability of `ρL` and `ρF`,
which are deterministic in the source, is added for the time integrals.

Source: [L. Chen and Y. Shen, *On a New Paradigm of Optimal Reinsurance: A Stochastic Stackelberg
Differential Game Between an Insurer and a Reinsurer* (§2, the paragraphs before and after
(2.4), and (2.5)–(2.7))][chen2018reinsurance]. -/
structure IsModel (P : Measure Ω) (F : Filtration ℝ≥0 mΩ) (B : ℝ≥0 → Ω → ℝ)
    (m : Params Ω) : Prop where
  brownian : IsBrownianReal B P
  filtration : MathlibExt.Probability.BSDE.IsAugmentedBrownianFiltration P F B
  progressive_a : IsProgressive F m.a
  progressive_σ : IsProgressive F m.σ
  progressive_θ : IsProgressive F m.θ
  progressive_η : IsProgressive F m.η
  pos_a : ∀ t ≤ m.T, ∀ ω, 0 < m.a t ω
  pos_σ : ∀ t ≤ m.T, ∀ ω, 0 < m.σ t ω
  pos_θ : ∀ t ≤ m.T, ∀ ω, 0 < m.θ t ω
  pos_η : ∀ t ≤ m.T, ∀ ω, 0 < m.η t ω
  bdd_a : ∃ K, ∀ t ≤ m.T, ∀ ω, m.a t ω ≤ K
  bdd_σ : ∃ K, ∀ t ≤ m.T, ∀ ω, m.σ t ω ≤ K
  bdd_θ : ∃ K, ∀ t ≤ m.T, ∀ ω, m.θ t ω ≤ K
  bdd_η : ∃ K, ∀ t ≤ m.T, ∀ ω, m.η t ω ≤ K
  θ_le_η : ∀ t ≤ m.T, ∀ ω, m.θ t ω ≤ m.η t ω
  measurable_ρL : Measurable m.ρL
  measurable_ρF : Measurable m.ρF
  pos_ρL : ∀ t ≤ m.T, 0 < m.ρL t
  pos_ρF : ∀ t ≤ m.T, 0 < m.ρF t
  bdd_ρL : ∃ K, ∀ t ≤ m.T, m.ρL t ≤ K
  bdd_ρF : ∃ K, ∀ t ≤ m.T, m.ρF t ≤ K
  pos_x0L : 0 < m.x0L
  pos_x0F : 0 < m.x0F

/-- A **reinsurance premium strategy**: a progressive process with `p t ∈ [c t, g t]` on
`[0, T]`, so that the reinsurance premium rate is at least the insurer's own rate `c` and at most
the upper bound `g`. When the two loadings agree, `η = θ`, the interval is the single point `c`.
The source asks for an `F`-adapted process; progressive measurability, which implies it, is what
the Itô integral and the time integrals use.

Source: [L. Chen and Y. Shen, *On a New Paradigm of Optimal Reinsurance: A Stochastic Stackelberg
Differential Game Between an Insurer and a Reinsurer* (Definition 2.1, conditions
i)][chen2018reinsurance]. -/
def IsPremiumStrategy (F : Filtration ℝ≥0 mΩ) (m : Params Ω) (p : ℝ≥0 → Ω → ℝ) : Prop :=
  IsProgressive F p ∧ ∀ t ≤ m.T, ∀ ω, m.c t ω ≤ p t ω ∧ p t ω ≤ m.g t ω

/-- A **reinsurance (retention) strategy**: a progressive process with values in `[0, 1]` on
`[0, T]`: the insurer can neither borrow nor short-sell the insurance risk. The source asks for
an `F`-adapted process; progressive measurability, which implies it, is what the Itô integral
and the time integrals use.

Source: [L. Chen and Y. Shen, *On a New Paradigm of Optimal Reinsurance: A Stochastic Stackelberg
Differential Game Between an Insurer and a Reinsurer* (Definition 2.1, conditions
ii)][chen2018reinsurance]. -/
def IsRetentionStrategy (F : Filtration ℝ≥0 mΩ) (m : Params Ω) (q : ℝ≥0 → Ω → ℝ) : Prop :=
  IsProgressive F q ∧ ∀ t ≤ m.T, ∀ ω, 0 ≤ q t ω ∧ q t ω ≤ 1

/-- The drift `ρL X_L + (1 - q)(p - a)` of the reinsurer's surplus. -/
def Params.driftL (m : Params Ω) (p q XL : ℝ≥0 → Ω → ℝ) (t : ℝ≥0) (ω : Ω) : ℝ :=
  m.ρL t * XL t ω + (1 - q t ω) * (p t ω - m.a t ω)

/-- The drift `ρF X_F + θ a - (1 - q)(p - a)` of the insurer's surplus. -/
def Params.driftF (m : Params Ω) (p q XF : ℝ≥0 → Ω → ℝ) (t : ℝ≥0) (ω : Ω) : ℝ :=
  m.ρF t * XF t ω + m.θ t ω * m.a t ω - (1 - q t ω) * (p t ω - m.a t ω)

/-- **Strong solution in `S²`** of the state equation of the game for the strategies `(p, q)`:
the pair `(XL, XF)` of surpluses is continuous and adapted, satisfies
`E sup_{t ≤ T} (XL t ^ 2 + XF t ^ 2) < ∞`, and for every `t ≤ T`, almost surely,
`XL t = x0L + ∫_0^t (ρL XL + (1 - q)(p - a)) du + ∫_0^t (1 - q) σ dW` and
`XF t = x0F + ∫_0^t (ρF XF + θ a - (1 - q)(p - a)) du + ∫_0^t q σ dW`, the system `(2.8)` of the
source, where the two drifts are almost surely integrable on `[0, T]` and the stochastic integrals
are `ProbabilityTheory.itoIntegral`.

Source: [L. Chen and Y. Shen, *On a New Paradigm of Optimal Reinsurance: A Stochastic Stackelberg
Differential Game Between an Insurer and a Reinsurer* (§2, the space S² and (2.8), (2.6),
(2.7))][chen2018reinsurance]. -/
def IsStrongSolution (P : Measure Ω) (F : Filtration ℝ≥0 mΩ) (B : ℝ≥0 → Ω → ℝ) (m : Params Ω)
    (p q XL XF : ℝ≥0 → Ω → ℝ) : Prop :=
  Adapted F XL ∧ Adapted F XF ∧ (∀ ω, Continuous fun t : ℝ≥0 => XL t ω) ∧
    (∀ ω, Continuous fun t : ℝ≥0 => XF t ω) ∧
    ∫⁻ ω, (⨆ t ∈ Set.Iic m.T, ENNReal.ofReal (XL t ω ^ 2 + XF t ω ^ 2)) ∂P ≠ ∞ ∧
    (∀ᵐ ω ∂P, IntervalIntegrable (fun u : ℝ => m.driftL p q XL u.toNNReal ω) volume 0 m.T) ∧
    (∀ᵐ ω ∂P, IntervalIntegrable (fun u : ℝ => m.driftF p q XF u.toNNReal ω) volume 0 m.T) ∧
    (∀ t ≤ m.T, ∀ᵐ ω ∂P, XL t ω = m.x0L + (∫ u in (0 : ℝ)..t, m.driftL p q XL u.toNNReal ω) +
      itoIntegral P F B (fun s ω => (1 - q s ω) * m.σ s ω) t ω) ∧
    (∀ t ≤ m.T, ∀ᵐ ω ∂P, XF t ω = m.x0F + (∫ u in (0 : ℝ)..t, m.driftF p q XF u.toNNReal ω) +
      itoIntegral P F B (fun s ω => q s ω * m.σ s ω) t ω)

/-- The state equation for `(p, q)` has a **unique strong solution** in `S²`: a strong solution
exists, and any other strong solution agrees with it almost surely at every time `t ≤ T`, so that
the two continuous processes are indistinguishable on `[0, T]`.

Source: [L. Chen and Y. Shen, *On a New Paradigm of Optimal Reinsurance: A Stochastic Stackelberg
Differential Game Between an Insurer and a Reinsurer* (Definition 2.1, condition
iii)][chen2018reinsurance]. -/
def HasUniqueStrongSolution (P : Measure Ω) (F : Filtration ℝ≥0 mΩ) (B : ℝ≥0 → Ω → ℝ)
    (m : Params Ω) (p q : ℝ≥0 → Ω → ℝ) : Prop :=
  ∃ X : (ℝ≥0 → Ω → ℝ) × (ℝ≥0 → Ω → ℝ), IsStrongSolution P F B m p q X.1 X.2 ∧
    ∀ Y : (ℝ≥0 → Ω → ℝ) × (ℝ≥0 → Ω → ℝ), IsStrongSolution P F B m p q Y.1 Y.2 →
      ∀ t ≤ m.T, Y.1 t =ᵐ[P] X.1 t ∧ Y.2 t =ᵐ[P] X.2 t

/-- A pair of strategies `(p, q)` is **admissible** when `p` is a premium strategy, `q` is a
retention strategy and the state equation has a unique strong solution in `S²`.

Source: [L. Chen and Y. Shen, *On a New Paradigm of Optimal Reinsurance: A Stochastic Stackelberg
Differential Game Between an Insurer and a Reinsurer* (Definition 2.1)][chen2018reinsurance]. -/
def IsAdmissible (P : Measure Ω) (F : Filtration ℝ≥0 mΩ) (B : ℝ≥0 → Ω → ℝ) (m : Params Ω)
    (p q : ℝ≥0 → Ω → ℝ) : Prop :=
  IsPremiumStrategy F m p ∧ IsRetentionStrategy F m q ∧ HasUniqueStrongSolution P F B m p q

/-- The set `𝒜_L` of admissible premium strategies: the premium strategies that are the first
component of an admissible pair. The source writes `𝒜 = 𝒜_L × 𝒜_F`, which is this when every pair
of a premium and a retention strategy is admissible; the game below requires admissibility of
the pairs it evaluates. -/
def admissiblePremiums (P : Measure Ω) (F : Filtration ℝ≥0 mΩ) (B : ℝ≥0 → Ω → ℝ)
    (m : Params Ω) : Set (ℝ≥0 → Ω → ℝ) :=
  {p | ∃ q, IsAdmissible P F B m p q}

/-- The set `𝒜_F` of admissible retention strategies: the retention strategies that are the
second component of an admissible pair. -/
def admissibleRetentions (P : Measure Ω) (F : Filtration ℝ≥0 mΩ) (B : ℝ≥0 → Ω → ℝ)
    (m : Params Ω) : Set (ℝ≥0 → Ω → ℝ) :=
  {q | ∃ p, IsAdmissible P F B m p q}

open Classical in
/-- The surplus process `(X_L, X_F)` that solves the state equation for `(p, q)`: the chosen
strong solution when there is a unique one, and `(0, 0)` otherwise. -/
noncomputable def stateOf (P : Measure Ω) (F : Filtration ℝ≥0 mΩ) (B : ℝ≥0 → Ω → ℝ)
    (m : Params Ω) (p q : ℝ≥0 → Ω → ℝ) : (ℝ≥0 → Ω → ℝ) × (ℝ≥0 → Ω → ℝ) :=
  if h : HasUniqueStrongSolution P F B m p q then h.choose else (0, 0)

open Classical in
/-- The reinsurer's cost functional `J_L(p, q) = E[U_L(X_L(T))]`, with the surplus of `stateOf`,
as an extended real number: `⊥` when `U_L(X_L(T))` is not integrable. For a utility of the game
under a probability measure `P`, `U(X(T))⁺` is integrable, since `U` lies below its tangent line
at `0` and `X(T)` is square integrable. Thus a non-integrable `U(X(T))` has expectation `-∞`,
which is `⊥` here.

Source: [L. Chen and Y. Shen, *On a New Paradigm of Optimal Reinsurance: A Stochastic Stackelberg
Differential Game Between an Insurer and a Reinsurer* (§2, (2.9))][chen2018reinsurance]. -/
noncomputable def reinsurerPayoff (P : Measure Ω) (F : Filtration ℝ≥0 mΩ) (B : ℝ≥0 → Ω → ℝ)
    (m : Params Ω) (UL : ℝ → ℝ) (p q : ℝ≥0 → Ω → ℝ) : EReal :=
  if Integrable (fun ω => UL ((stateOf P F B m p q).1 m.T ω)) P then
    ((∫ ω, UL ((stateOf P F B m p q).1 m.T ω) ∂P : ℝ) : EReal)
  else ⊥

open Classical in
/-- The insurer's cost functional `J_F(p, q) = E[U_F(X_F(T))]`, with the surplus of `stateOf`,
as an extended real number: `⊥` when `U_F(X_F(T))` is not integrable, as in `reinsurerPayoff`.

Source: [L. Chen and Y. Shen, *On a New Paradigm of Optimal Reinsurance: A Stochastic Stackelberg
Differential Game Between an Insurer and a Reinsurer* (§2, (2.10))][chen2018reinsurance]. -/
noncomputable def insurerPayoff (P : Measure Ω) (F : Filtration ℝ≥0 mΩ) (B : ℝ≥0 → Ω → ℝ)
    (m : Params Ω) (UF : ℝ → ℝ) (p q : ℝ≥0 → Ω → ℝ) : EReal :=
  if Integrable (fun ω => UF ((stateOf P F B m p q).2 m.T ω)) P then
    ((∫ ω, UF ((stateOf P F B m p q).2 m.T ω) ∂P : ℝ) : EReal)
  else ⊥

/-- The **insurer's problem**: `α` maps each admissible premium strategy `p` to an admissible
retention strategy `α p` such that `(p, α p)` is admissible and `α p` maximizes the insurer's
payoff `J_F(p, ·)` among the admissible retention strategies that form an admissible pair with
`p`.

Source: [L. Chen and Y. Shen, *On a New Paradigm of Optimal Reinsurance: A Stochastic Stackelberg
Differential Game Between an Insurer and a Reinsurer* (Definition 2.2,
(2.11))][chen2018reinsurance]. -/
def IsInsurerBestResponse (P : Measure Ω) (F : Filtration ℝ≥0 mΩ) (B : ℝ≥0 → Ω → ℝ)
    (m : Params Ω) (UF : ℝ → ℝ) (α : (ℝ≥0 → Ω → ℝ) → ℝ≥0 → Ω → ℝ) : Prop :=
  ∀ p ∈ admissiblePremiums P F B m,
    α p ∈ admissibleRetentions P F B m ∧ IsAdmissible P F B m p (α p) ∧
      ∀ q ∈ admissibleRetentions P F B m, IsAdmissible P F B m p q →
        insurerPayoff P F B m UF p q ≤ insurerPayoff P F B m UF p (α p)

/-- The **reinsurer's problem**: `pStar` is an admissible premium strategy that maximizes
`J_L(p, α p)` among the admissible premium strategies, where `α` is the insurer's response.

Source: [L. Chen and Y. Shen, *On a New Paradigm of Optimal Reinsurance: A Stochastic Stackelberg
Differential Game Between an Insurer and a Reinsurer* (Definition 2.2,
(2.12))][chen2018reinsurance]. -/
def IsReinsurerOptimal (P : Measure Ω) (F : Filtration ℝ≥0 mΩ) (B : ℝ≥0 → Ω → ℝ)
    (m : Params Ω) (UL : ℝ → ℝ) (α : (ℝ≥0 → Ω → ℝ) → ℝ≥0 → Ω → ℝ)
    (pStar : ℝ≥0 → Ω → ℝ) : Prop :=
  pStar ∈ admissiblePremiums P F B m ∧
    ∀ p ∈ admissiblePremiums P F B m,
      reinsurerPayoff P F B m UL p (α p) ≤ reinsurerPayoff P F B m UL pStar (α pStar)

/-- A **solution of the stochastic Stackelberg game**: the pair `(pStar, α pStar)`, where `α`
solves the insurer's problem and `pStar` the reinsurer's problem given `α`.

Source: [L. Chen and Y. Shen, *On a New Paradigm of Optimal Reinsurance: A Stochastic Stackelberg
Differential Game Between an Insurer and a Reinsurer* (Definition 2.2)][chen2018reinsurance]. -/
def IsStackelbergSolution (P : Measure Ω) (F : Filtration ℝ≥0 mΩ) (B : ℝ≥0 → Ω → ℝ)
    (m : Params Ω) (UL UF : ℝ → ℝ) (α : (ℝ≥0 → Ω → ℝ) → ℝ≥0 → Ω → ℝ)
    (pStar : ℝ≥0 → Ω → ℝ) : Prop :=
  IsInsurerBestResponse P F B m UF α ∧ IsReinsurerOptimal P F B m UL α pStar

end Actuarial.StackelbergReinsurance
