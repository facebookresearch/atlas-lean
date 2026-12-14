/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Data.EReal.Operations
public import Mathlib.LinearAlgebra.Matrix.Notation
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Measure.WithDensity
public import Mathlib.Probability.Martingale.Basic
public import Mathlib.Probability.Process.LocalProperty
public import Mathlib.Probability.Process.Predictable
public import Mathlib.Topology.EMetricSpace.BoundedVariation
public import Mathlib.Topology.Order.Cadlag
public import CSLibExt.Probability.WordValues

/-!
# Marginal utility-based prices and risk-tolerance wealth processes

A market of `d` stocks has discounted prices `S`, an `ℝ^d`-valued semimartingale on a filtered
probability space with horizon `T`. Wealth processes are `x + ∫ H dS`, and `𝒳(x)` is the set of
the nonnegative ones started at `x`. For `m` contingent claims `f` and quantities `q`, `𝒳(x, q)`
is the set of acceptable wealth processes started at `x` whose terminal values dominate
`-⟨q, f⟩`, and `𝒦` is the interior of the set of `(x, q)` where it is nonempty. An agent with
utility `U` has value function `u(x, q) = sup_{X ∈ 𝒳(x, q)} E[U(X_T + ⟨q, f⟩)]`. A marginal
utility-based price at `(x, q)` is a price `p` at which the holdings `q` are optimal. In the
source's model, with its full stochastic integral and under its assumptions, `p(x)` is the unique
one at `(x, 0)`, and the sensitivity parameters `p'(x)` and `D(x)` give its first-order
expansion. The risk-tolerance wealth process `R(x)` replicates the absolute risk tolerance
`-U'(X_T(x)) / U''(X_T(x))` of the optimal terminal wealth.

## Conventions

* The stochastic integral is supplied here; its construction is not formalized. It is a pair of
  parameters: `integrable n H Z`, read "the `ℝ^n`-valued integrand `H` is predictable and
  `Z`-integrable", and `stochInt n H Z`, read "`∫ H dZ`", for `ℝ^n`-valued processes `Z`. The
  market condition `IsSemimartingaleMarket` asks it to integrate constant integrands to
  `⟨c, Z_t - Z_0⟩`, to integrate only predictable integrands, to be adapted for an adapted `Z`,
  to start at `0` and to stop at `T` when `Z` does.
* Times are `ℝ≥0`. The filtration is constant from `T` on and the prices stop at `T`, so that
  martingale and supermartingale properties on `ℝ≥0` are those on `[0, T]`. The dual processes in
  `𝒴(y)` are taken stopped at `T`; this does not change `v(y)`, which only sees `Y_T`.
* Expected utilities are in `EReal`, computed by `Cslib.Automata.WordProbability.signedMean`: the
  lower integral of the positive part minus that of the negative part. For an integrand that is
  measurable up to a null set, that is the expectation whenever one of the two is finite, and in
  particular the source's `-∞` when only the negative part is infinite; when both are infinite,
  `⊤ - ⊤ = ⊥` in `EReal`, a convention rather than an expectation. The utility is extended by
  `U(0) = lim_{x → 0} U(x)`, possibly `-∞`, and `U(x) = -∞` for `x < 0`, as in the source.
* The derivative `u'(x)` is the derivative of `x ↦ u(x, 0)` read in `ℝ`; under the standing
  assumptions the source notes that `u(x, 0)` is finite and continuously differentiable on
  `(0, ∞)`. This, like the uniqueness of `p(x)`, is about the source's full stochastic integral. The
  properties asked of the supplied one do not give it: if `S = 0` and, besides constants, it
  integrates just one nonconstant integrand, whose gain is zero before `T` and constant from `T`
  onwards, with terminal gain `1` or `-1` with probabilities `3/4` and `1/4`, the value function of
  log utility without claims has a kink.
* Norms on `ℝ^m` are Euclidean, `‖a‖ = (∑ a_i²)^{1/2}`, as in the source.

## Main definitions

* `IsSemimartingaleMarket`, `IsWealthProcess`, `nonnegativeWealth`, `IsMaximalNonnegative`,
  `IsMaximalWealth`, `IsAcceptableWealth`, `IsEquivalentLocalMartingaleMeasure`: the market.
* `claimWealth`, `claimCone`, `IsDominatedClaims`, `IsNonredundant`: the claims, `𝒳(x, q)` and
  `𝒦`.
* `IsUtility`, `extendedWealthUtility`, `utilityValue`, `conjugateUtility`, `dualDomain`,
  `dualUtilityValue`, `SatisfiesStandingAssumptions`, `IsOptimalWealth`, `IsOptimalDual`: the
  optimization problems.
* `HasBoundedRiskAversion`: Assumption 2.
* `IsMarginalUtilityPrice`, `marginalUtilityPrices`, `IsUniqueMarginalPrice`,
  `AreSensitivityParameters`: marginal utility-based prices, `p(x)`, `p'(x)` and `D(x)`.
* `IsRiskToleranceWealth`: the risk-tolerance wealth process.
* `IsSigmaBounded`, `numeraireChangedPrices`, `SatisfiesSigmaBoundedness`,
  `numeraireMeasure`, `numeraireGains`, `SatisfiesClaimIntegrability`: Assumptions 3 and 4.
* `SecondOrderDominates`: second-order stochastic dominance.

## References

* [D. Kramkov and M. Sîrbu, *Sensitivity analysis of utility-based prices and risk-tolerance
  wealth processes* (§2 and §5, pp. 5–12, 28 and 39)][kramkov2006sensitivity]
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped NNReal ENNReal Matrix
open Cslib.Automata.WordProbability (signedMean)

namespace Domains.Economics.Finance.MarginalUtilityPrices

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {d m : ℕ}

variable (P : Measure Ω) (F : Filtration ℝ≥0 mΩ) (T : ℝ≥0) (S : ℝ≥0 → Ω → Fin d → ℝ)
  (integrable : (n : ℕ) → (ℝ≥0 → Ω → Fin n → ℝ) → (ℝ≥0 → Ω → Fin n → ℝ) → Prop)
  (stochInt : (n : ℕ) → (ℝ≥0 → Ω → Fin n → ℝ) → (ℝ≥0 → Ω → Fin n → ℝ) → ℝ≥0 → Ω → ℝ)

/-- **Semimartingale market.** `P` is a probability measure, the σ-algebra of the space is
`F_T` and the filtration is constant from `T` on; the discounted prices `S` of the `d` stocks stop
at `T`, and each component is an adapted càdlàg process that is, up to indistinguishability, its
initial value plus a local martingale and an adapted càdlàg process of bounded variation on
`[0, T]`, both started at `0`. The supplied stochastic integral integrates a constant integrand
`c` against `Z` to `⟨c, Z_t - Z_0⟩`, integrates only predictable integrands, gives an adapted
process for an adapted integrator, starts at `0` and stops at `T` when the integrator does.
These are properties of the supplied trading operations `integrable` and `stochInt`; they do not yet
characterize the source's stochastic integral.

Source: [D. Kramkov and M. Sîrbu, *Sensitivity analysis of utility-based prices and risk-tolerance
wealth processes* (§2, pp. 5–6)][kramkov2006sensitivity], the semimartingale `S` on
`(Ω, F, (F_t)_{0 ≤ t ≤ T}, P)` with `F = F_T`. The semimartingale decomposition is the standard
definition, and the laws of the stochastic integral are the properties used here. -/
def IsSemimartingaleMarket : Prop :=
  IsProbabilityMeasure P ∧ F T = mΩ ∧ (∀ t, T ≤ t → F t = F T) ∧
    (∀ t ω, S t ω = S (min t T) ω) ∧
    (∀ i : Fin d, StronglyAdapted F (fun t ω ↦ S t ω i) ∧ (∀ ω, IsCadlag fun t ↦ S t ω i) ∧
      ∃ M A : ℝ≥0 → Ω → ℝ, (∀ ω, M 0 ω = 0) ∧ (∀ ω, IsCadlag fun t ↦ M t ω) ∧
        Locally (fun Y ↦ Martingale Y F P) F M P ∧ StronglyAdapted F A ∧
        (∀ ω, IsCadlag fun t ↦ A t ω) ∧ (∀ ω, A 0 ω = 0) ∧
        (∀ ω, BoundedVariationOn (fun t ↦ A t ω) (Icc 0 T)) ∧
        ∀ᵐ ω ∂P, ∀ t, S t ω i = S 0 ω i + M t ω + A t ω) ∧
    (∀ n Z (c : Fin n → ℝ), integrable n (fun _ _ ↦ c) Z ∧
      ∀ᵐ ω ∂P, ∀ t, stochInt n (fun _ _ ↦ c) Z t ω = c ⬝ᵥ (Z t ω - Z 0 ω)) ∧
    (∀ n H Z, integrable n H Z → IsStronglyPredictable F H) ∧
    (∀ n H Z, integrable n H Z → StronglyAdapted F Z → StronglyAdapted F (stochInt n H Z)) ∧
    (∀ n H Z, integrable n H Z → ∀ᵐ ω ∂P, stochInt n H Z 0 ω = 0) ∧
    (∀ n H Z, integrable n H Z → (∀ t ω, Z t ω = Z (min t T) ω) →
      ∀ᵐ ω ∂P, ∀ t, stochInt n H Z t ω = stochInt n H Z (min t T) ω)

/-- **Wealth process.** A process `X` with `X_t = x + ∫_0^t H_u dS_u` for a predictable
`S`-integrable `H`, up to indistinguishability.
This is relative to the supplied trading operations `integrable` and `stochInt`, which do not yet
characterize the source's stochastic integral.

Source: [D. Kramkov and M. Sîrbu, *Sensitivity analysis of utility-based prices and risk-tolerance
wealth processes* (§2, (9), p. 6)][kramkov2006sensitivity]. -/
def IsWealthProcess (x : ℝ) (X : ℝ≥0 → Ω → ℝ) : Prop :=
  ∃ H, integrable d H S ∧ ∀ᵐ ω ∂P, ∀ t, X t ω = x + stochInt d H S t ω

/-- **Nonnegative wealth processes `𝒳(x)`.** The wealth processes with initial capital `x` that
are nonnegative at every time up to `T`.
This is relative to the supplied trading operations `integrable` and `stochInt`, which do not yet
characterize the source's stochastic integral.

Source: [D. Kramkov and M. Sîrbu, *Sensitivity analysis of utility-based prices and risk-tolerance
wealth processes* (§2, (10), p. 6)][kramkov2006sensitivity]. -/
def nonnegativeWealth (x : ℝ) : Set (ℝ≥0 → Ω → ℝ) :=
  {X | IsWealthProcess P S integrable stochInt x X ∧ ∀ᵐ ω ∂P, ∀ t ≤ T, 0 ≤ X t ω}

/-- **Maximal nonnegative wealth process.** A process `X ∈ 𝒳(x)` whose terminal value is not
dominated by that of any other process in `𝒳(x)`: every `X' ∈ 𝒳(x)` with `X'_T ≥ X_T` has
`X'_T = X_T`, almost surely.
This is relative to the supplied trading operations `integrable` and `stochInt`, which do not yet
characterize the source's stochastic integral.

Source: [D. Kramkov and M. Sîrbu, *Sensitivity analysis of utility-based prices and risk-tolerance
wealth processes* (§2, p. 6)][kramkov2006sensitivity]. -/
def IsMaximalNonnegative (x : ℝ) (X : ℝ≥0 → Ω → ℝ) : Prop :=
  X ∈ nonnegativeWealth P T S integrable stochInt x ∧
    ∀ X' ∈ nonnegativeWealth P T S integrable stochInt x,
      (∀ᵐ ω ∂P, X T ω ≤ X' T ω) → ∀ᵐ ω ∂P, X' T ω = X T ω

/-- **Maximal wealth process.** A wealth process `X = X' - X''` with `X'` and `X''` nonnegative
maximal wealth processes.
This is relative to the supplied trading operations `integrable` and `stochInt`, which do not yet
characterize the source's stochastic integral.

Source: [D. Kramkov and M. Sîrbu, *Sensitivity analysis of utility-based prices and risk-tolerance
wealth processes* (§2, p. 6)][kramkov2006sensitivity]. -/
def IsMaximalWealth (X : ℝ≥0 → Ω → ℝ) : Prop :=
  (∃ x, IsWealthProcess P S integrable stochInt x X) ∧
    ∃ x' x'' X' X'', IsMaximalNonnegative P T S integrable stochInt x' X' ∧
      IsMaximalNonnegative P T S integrable stochInt x'' X'' ∧
      ∀ᵐ ω ∂P, ∀ t, X t ω = X' t ω - X'' t ω

/-- **Acceptable wealth process.** A wealth process `X = X' - X''` with `X'` a nonnegative
wealth process and `X''` a nonnegative maximal wealth process.
This is relative to the supplied trading operations `integrable` and `stochInt`, which do not yet
characterize the source's stochastic integral.

Source: [D. Kramkov and M. Sîrbu, *Sensitivity analysis of utility-based prices and risk-tolerance
wealth processes* (§2, p. 6)][kramkov2006sensitivity]. -/
def IsAcceptableWealth (X : ℝ≥0 → Ω → ℝ) : Prop :=
  (∃ x, IsWealthProcess P S integrable stochInt x X) ∧
    ∃ x' x'' X' X'', X' ∈ nonnegativeWealth P T S integrable stochInt x' ∧
      IsMaximalNonnegative P T S integrable stochInt x'' X'' ∧
      ∀ᵐ ω ∂P, ∀ t, X t ω = X' t ω - X'' t ω

/-- **Equivalent local martingale measure.** A probability measure `Q` equivalent to `P` under
which every `X ∈ 𝒳(1)` is a local martingale; the set of them is `𝒬`.
This is relative to the supplied trading operations `integrable` and `stochInt`, which do not yet
characterize the source's stochastic integral.

Source: [D. Kramkov and M. Sîrbu, *Sensitivity analysis of utility-based prices and risk-tolerance
wealth processes* (§2, p. 6)][kramkov2006sensitivity]. -/
def IsEquivalentLocalMartingaleMeasure (Q : Measure Ω) : Prop :=
  IsProbabilityMeasure Q ∧ Q ≪ P ∧ P ≪ Q ∧
    ∀ X ∈ nonnegativeWealth P T S integrable stochInt 1, Locally (fun Y ↦ Martingale Y F Q) F X Q

/-- **Wealth processes with claims `𝒳(x, q)`.** For claims `f = (f_i)` and quantities `q`, the
acceptable wealth processes `X` with `X_0 = x` and `X_T + ⟨q, f⟩ ≥ 0`, almost surely.
This is relative to the supplied trading operations `integrable` and `stochInt`, which do not yet
characterize the source's stochastic integral.

Source: [D. Kramkov and M. Sîrbu, *Sensitivity analysis of utility-based prices and risk-tolerance
wealth processes* (§2, p. 7)][kramkov2006sensitivity]. -/
def claimWealth (f : Ω → Fin m → ℝ) (x : ℝ) (q : Fin m → ℝ) : Set (ℝ≥0 → Ω → ℝ) :=
  {X | IsAcceptableWealth P T S integrable stochInt X ∧ (∀ᵐ ω ∂P, X 0 ω = x) ∧
    ∀ᵐ ω ∂P, 0 ≤ X T ω + q ⬝ᵥ f ω}

/-- **The set `𝒦`.** The interior of the set of `(x, q) ∈ ℝ^{m+1}` for which `𝒳(x, q)` is
nonempty. It is a cone for the source's integral, but need not be one here: if the supplied
operations allow only constants and one risky gain, the gains are not closed under scaling.
This is relative to the supplied trading operations `integrable` and `stochInt`, which do not yet
characterize the source's stochastic integral.

Source: [D. Kramkov and M. Sîrbu, *Sensitivity analysis of utility-based prices and risk-tolerance
wealth processes* (§2, p. 7)][kramkov2006sensitivity]. -/
def claimCone (f : Ω → Fin m → ℝ) : Set (ℝ × (Fin m → ℝ)) :=
  interior {z | (claimWealth P T S integrable stochInt f z.1 z.2).Nonempty}

/-- **Dominated claims.** The Euclidean norm `‖f‖ = (∑ f_i²)^{1/2}` of the claims is dominated by
the terminal value of some nonnegative wealth process: `‖f‖ ≤ X_T` for some `X ∈ 𝒳(x_0)`.
This is relative to the supplied trading operations `integrable` and `stochInt`, which do not yet
characterize the source's stochastic integral.

Source: [D. Kramkov and M. Sîrbu, *Sensitivity analysis of utility-based prices and risk-tolerance
wealth processes* (§2, (12), p. 6)][kramkov2006sensitivity]. -/
def IsDominatedClaims (f : Ω → Fin m → ℝ) : Prop :=
  ∃ x₀, ∃ X ∈ nonnegativeWealth P T S integrable stochInt x₀,
    ∀ᵐ ω ∂P, Real.sqrt (∑ i, f ω i ^ 2) ≤ X T ω

/-- **Nonredundant claims.** For every `q ≠ 0`, `⟨q, f⟩` is not replicable, that is, not the
terminal value of a maximal wealth process.
This is relative to the supplied trading operations `integrable` and `stochInt`, which do not yet
characterize the source's stochastic integral.

Source: [D. Kramkov and M. Sîrbu, *Sensitivity analysis of utility-based prices and risk-tolerance
wealth processes* (§2, Assumption 1, p. 7)][kramkov2006sensitivity]. -/
def IsNonredundant (f : Ω → Fin m → ℝ) : Prop :=
  ∀ q : Fin m → ℝ, q ≠ 0 → ¬ ∃ X, IsMaximalWealth P T S integrable stochInt X ∧
    ∀ᵐ ω ∂P, X T ω = q ⬝ᵥ f ω

/-- **Utility function.** `U : (0, ∞) → ℝ` is strictly concave, strictly increasing and
continuously differentiable, with `U'(0) = ∞` and `U'(∞) = 0` as limits, and asymptotic elasticity
`limsup_{x → ∞} x U'(x) / U(x) < 1`, written as: some `c < 1` bounds `x U'(x) / U(x)` for all
large `x`.

Source: [D. Kramkov and M. Sîrbu, *Sensitivity analysis of utility-based prices and risk-tolerance
wealth processes* (§2, (15)–(16), p. 7)][kramkov2006sensitivity]. -/
def IsUtility (U : ℝ → ℝ) : Prop :=
  StrictConcaveOn ℝ (Ioi 0) U ∧ StrictMonoOn U (Ioi 0) ∧ ContDiffOn ℝ 1 U (Ioi 0) ∧
    Tendsto (deriv U) (𝓝[>] 0) atTop ∧ Tendsto (deriv U) atTop (𝓝 0) ∧
    ∃ c < 1, ∀ᶠ x in atTop, x * deriv U x / U x ≤ c

/-- **Extended utility.** `U(z)` for `z > 0`, `U(0) = lim_{x → 0} U(x)`, the infimum over
`x > 0` for an increasing `U`, possibly `-∞`, and `U(z) = -∞` for `z < 0`.

Source: [D. Kramkov and M. Sîrbu, *Sensitivity analysis of utility-based prices and risk-tolerance
wealth processes* (§2, p. 7)][kramkov2006sensitivity]. -/
noncomputable def extendedWealthUtility (U : ℝ → ℝ) (z : ℝ) : EReal :=
  if 0 < z then (U z : EReal) else if z = 0 then ⨅ x ∈ Ioi (0 : ℝ), (U x : EReal) else ⊥

/-- **Value function `u(x, q)`.** The supremum of `E[U(X_T + ⟨q, f⟩)]` over `X ∈ 𝒳(x, q)`; the
value function without claims is `u(x) = u(x, 0)`. Each expectation is in `EReal`: the lower
integral of the positive part minus that of the negative part, so `-∞` when only the negative part
is infinite, and `⊥` by the convention `⊤ - ⊤ = ⊥` when both are.
This is relative to the supplied trading operations `integrable` and `stochInt`, which do not yet
characterize the source's stochastic integral.

Source: [D. Kramkov and M. Sîrbu, *Sensitivity analysis of utility-based prices and risk-tolerance
wealth processes* (§2, (17)–(18), p. 8)][kramkov2006sensitivity]. The source considers
`(x, q) ∈ 𝒦`; the supremum is defined here for every `(x, q)`. -/
noncomputable def utilityValue (f : Ω → Fin m → ℝ) (U : ℝ → ℝ) (x : ℝ) (q : Fin m → ℝ) : EReal :=
  ⨆ X ∈ claimWealth P T S integrable stochInt f x q,
    signedMean P fun ω ↦ extendedWealthUtility U (X T ω + q ⬝ᵥ f ω)

/-- **Convex conjugate `V`.** `V(y) = sup_{x > 0} (U(x) - xy)`, in `EReal`.

Source: [D. Kramkov and M. Sîrbu, *Sensitivity analysis of utility-based prices and risk-tolerance
wealth processes* (§2, p. 8)][kramkov2006sensitivity]. -/
noncomputable def conjugateUtility (U : ℝ → ℝ) (y : ℝ) : EReal :=
  ⨆ x ∈ Ioi (0 : ℝ), ((U x - x * y : ℝ) : EReal)

/-- **Dual domain `𝒴(y)`.** The nonnegative supermartingales `Y`, stopped at `T`, with `Y_0 = y`
such that `XY` is a supermartingale for every `X ∈ 𝒳(1)`.
This is relative to the supplied trading operations `integrable` and `stochInt`, which do not yet
characterize the source's stochastic integral.

Source: [D. Kramkov and M. Sîrbu, *Sensitivity analysis of utility-based prices and risk-tolerance
wealth processes* (§2, p. 8)][kramkov2006sensitivity]. Stopping at `T` is the convention here. -/
def dualDomain (y : ℝ) : Set (ℝ≥0 → Ω → ℝ) :=
  {Y | Supermartingale Y F P ∧ (∀ t ω, Y t ω = Y (min t T) ω) ∧ (∀ᵐ ω ∂P, ∀ t, 0 ≤ Y t ω) ∧
    (∀ᵐ ω ∂P, Y 0 ω = y) ∧
    ∀ X ∈ nonnegativeWealth P T S integrable stochInt 1,
      Supermartingale (fun t ω ↦ X t ω * Y t ω) F P}

/-- **Dual value function `v(y)`.** The infimum of `E[V(Y_T)]` over `Y ∈ 𝒴(y)`. Each expectation
is in `EReal`: the lower integral of the positive part minus that of the negative part, so `+∞` when
only the positive part is infinite, and `⊥` by the convention `⊤ - ⊤ = ⊥` when both are.
This is relative to the supplied trading operations `integrable` and `stochInt`, which do not yet
characterize the source's stochastic integral.

Source: [D. Kramkov and M. Sîrbu, *Sensitivity analysis of utility-based prices and risk-tolerance
wealth processes* (§2, (22), p. 8)][kramkov2006sensitivity]. -/
noncomputable def dualUtilityValue (U : ℝ → ℝ) (y : ℝ) : EReal :=
  ⨅ Y ∈ dualDomain P F T S integrable stochInt y,
    signedMean P fun ω ↦ conjugateUtility U (Y T ω)

/-- **Standing assumptions.** The market is a semimartingale market with an equivalent local
martingale measure, the claims are measurable and dominated by the terminal value of a nonnegative
wealth process, `U` is a utility function, and `u(x) = u(x, 0)` is finite for some `x > 0`.
This is relative to the supplied trading operations `integrable` and `stochInt`, which do not yet
characterize the source's stochastic integral.

Source: [D. Kramkov and M. Sîrbu, *Sensitivity analysis of utility-based prices and risk-tolerance
wealth processes* (§2, (11), (12), (15), (16) and (19), pp. 6–8)][kramkov2006sensitivity]. -/
def SatisfiesStandingAssumptions (f : Ω → Fin m → ℝ) (U : ℝ → ℝ) : Prop :=
  IsSemimartingaleMarket P F T S integrable stochInt ∧
    (∃ Q, IsEquivalentLocalMartingaleMeasure P F T S integrable stochInt Q) ∧
    (∀ i, Measurable fun ω ↦ f ω i) ∧ IsDominatedClaims P T S integrable stochInt f ∧
    IsUtility U ∧ ∃ x > 0, utilityValue P T S integrable stochInt f U x 0 < ⊤

/-- **Optimal wealth `X(x)`.** A process `X ∈ 𝒳(x)` attaining `u(x) = u(x, 0)`.
This is relative to the supplied trading operations `integrable` and `stochInt`, which do not yet
characterize the source's stochastic integral.

Source: [D. Kramkov and M. Sîrbu, *Sensitivity analysis of utility-based prices and risk-tolerance
wealth processes* (§2, (18), p. 8)][kramkov2006sensitivity]. -/
def IsOptimalWealth (f : Ω → Fin m → ℝ) (U : ℝ → ℝ) (x : ℝ) (X : ℝ≥0 → Ω → ℝ) : Prop :=
  X ∈ nonnegativeWealth P T S integrable stochInt x ∧
    signedMean P (fun ω ↦ extendedWealthUtility U (X T ω)) =
      utilityValue P T S integrable stochInt f U x 0

/-- **Optimal dual process `Y(y)`.** A process `Y ∈ 𝒴(y)` attaining `v(y)`.
This is relative to the supplied trading operations `integrable` and `stochInt`, which do not yet
characterize the source's stochastic integral.

Source: [D. Kramkov and M. Sîrbu, *Sensitivity analysis of utility-based prices and risk-tolerance
wealth processes* (§2, (22), p. 8)][kramkov2006sensitivity]. -/
def IsOptimalDual (U : ℝ → ℝ) (y : ℝ) (Y : ℝ≥0 → Ω → ℝ) : Prop :=
  Y ∈ dualDomain P F T S integrable stochInt y ∧
    signedMean P (fun ω ↦ conjugateUtility U (Y T ω)) =
      dualUtilityValue P F T S integrable stochInt U y

/-- **Bounded relative risk aversion.** `U` is twice continuously differentiable on `(0, ∞)` and
its relative risk aversion `A(x) = -x U''(x) / U'(x)` satisfies `c₁ < A(x) < c₂` for constants
`0 < c₁ < c₂ < ∞`.

Source: [D. Kramkov and M. Sîrbu, *Sensitivity analysis of utility-based prices and risk-tolerance
wealth processes* (§3, Assumption 2, (32)–(33), pp. 10–11)][kramkov2006sensitivity]. -/
def HasBoundedRiskAversion (U : ℝ → ℝ) : Prop :=
  ContDiffOn ℝ 2 U (Ioi 0) ∧ ∃ c₁ c₂ : ℝ, 0 < c₁ ∧ c₁ < c₂ ∧
    ∀ x > 0, c₁ < -x * deriv (deriv U) x / deriv U x ∧ -x * deriv (deriv U) x / deriv U x < c₂

/-- **Marginal utility-based price.** For `(x, q) ∈ 𝒦`, a vector `p ∈ ℝ^m` such that
`u(x, q) ≥ u(x', q')` for every `(x', q') ∈ 𝒦` with `x + ⟨q, p⟩ = x' + ⟨q', p⟩`.
This is relative to the supplied trading operations `integrable` and `stochInt`, which do not yet
characterize the source's stochastic integral.

Source: [D. Kramkov and M. Sîrbu, *Sensitivity analysis of utility-based prices and risk-tolerance
wealth processes* (§2, Definition 1, p. 9)][kramkov2006sensitivity]. -/
def IsMarginalUtilityPrice (f : Ω → Fin m → ℝ) (U : ℝ → ℝ) (x : ℝ) (q p : Fin m → ℝ) : Prop :=
  (x, q) ∈ claimCone P T S integrable stochInt f ∧
    ∀ z ∈ claimCone P T S integrable stochInt f, x + q ⬝ᵥ p = z.1 + z.2 ⬝ᵥ p →
      utilityValue P T S integrable stochInt f U z.1 z.2 ≤
        utilityValue P T S integrable stochInt f U x q

/-- **The set `𝒫(x, q)`** of marginal utility-based prices at `(x, q)`.
This is relative to the supplied trading operations `integrable` and `stochInt`, which do not yet
characterize the source's stochastic integral.

Source: [D. Kramkov and M. Sîrbu, *Sensitivity analysis of utility-based prices and risk-tolerance
wealth processes* (§2, p. 9)][kramkov2006sensitivity]. -/
def marginalUtilityPrices (f : Ω → Fin m → ℝ) (U : ℝ → ℝ) (x : ℝ) (q : Fin m → ℝ) :
    Set (Fin m → ℝ) :=
  {p | IsMarginalUtilityPrice P T S integrable stochInt f U x q p}

/-- **The price `p(x)`.** `p` is the unique marginal utility-based price at `(x, 0)`.
This is relative to the supplied trading operations `integrable` and `stochInt`, which do not yet
characterize the source's stochastic integral.

Source: [D. Kramkov and M. Sîrbu, *Sensitivity analysis of utility-based prices and risk-tolerance
wealth processes* (§2, (25), p. 9)][kramkov2006sensitivity], the unique element `p(x)` of
`𝒫(x, 0)`. -/
def IsUniqueMarginalPrice (f : Ω → Fin m → ℝ) (U : ℝ → ℝ) (x : ℝ) (p : Fin m → ℝ) : Prop :=
  marginalUtilityPrices P T S integrable stochInt f U x 0 = {p}

/-- **Sensitivity parameters.** A vector `p'` and a matrix `D` such that, with `p = p(x)`, the
supremum over `p₁ ∈ 𝒫(x + Δx, q)` of `‖p₁ - (p + p' Δx + D q)‖ / (|Δx| + ‖q‖)` tends to `0` as
`(Δx, q) → 0`, with Euclidean norms; a supremum over an empty set is `0`. That convention is
inert where the source states (28): there `𝒫(x + Δx, q)` is nonempty.
This is relative to the supplied trading operations `integrable` and `stochInt`, which do not yet
characterize the source's stochastic integral.

Source: [D. Kramkov and M. Sîrbu, *Sensitivity analysis of utility-based prices and risk-tolerance
wealth processes* (§2, (27)–(28), pp. 9–10)][kramkov2006sensitivity]. -/
def AreSensitivityParameters (f : Ω → Fin m → ℝ) (U : ℝ → ℝ) (x : ℝ) (p p' : Fin m → ℝ)
    (D : Matrix (Fin m) (Fin m) ℝ) : Prop :=
  IsUniqueMarginalPrice P T S integrable stochInt f U x p ∧
    Tendsto (fun z : ℝ × (Fin m → ℝ) ↦
        ⨆ p₁ ∈ marginalUtilityPrices P T S integrable stochInt f U (x + z.1) z.2,
          ENNReal.ofReal (Real.sqrt (∑ i, (p₁ - (p + z.1 • p' + D *ᵥ z.2)) i ^ 2) /
            (|z.1| + Real.sqrt (∑ i, z.2 i ^ 2))))
      (𝓝[≠] 0) (𝓝 0)

/-- **Risk-tolerance wealth process.** For `x > 0` and an optimal wealth process `X = X(x)`, a
maximal wealth process `R` with `R_T = -U'(X_T) / U''(X_T)`, almost surely. The quotient is the
absolute risk tolerance where `U''(X_T) ≠ 0`; Lean gives it the value `0` elsewhere.
This is relative to the supplied trading operations `integrable` and `stochInt`, which do not yet
characterize the source's stochastic integral.

Source: [D. Kramkov and M. Sîrbu, *Sensitivity analysis of utility-based prices and risk-tolerance
wealth processes* (§5, Definition 2, (88), p. 28)][kramkov2006sensitivity]. -/
def IsRiskToleranceWealth (f : Ω → Fin m → ℝ) (U : ℝ → ℝ) (x : ℝ) (X R : ℝ≥0 → Ω → ℝ) : Prop :=
  0 < x ∧ IsOptimalWealth P T S integrable stochInt f U x X ∧
    IsMaximalWealth P T S integrable stochInt R ∧
    ∀ᵐ ω ∂P, R T ω = -deriv U (X T ω) / deriv (deriv U) (X T ω)

/-- **Sigma-bounded semimartingale.** An `ℝ^n`-valued `Z` for which there is a strictly positive
predictable real process `h` such that `∫ h dZ` is well defined and locally bounded: each component
`∫ h dZ^i`, the integral of `h e_i`, is defined and locally bounded, the bound holding almost
surely.
This is relative to the supplied trading operations `integrable` and `stochInt`, which do not yet
characterize the source's stochastic integral.

Source: [D. Kramkov and M. Sîrbu, *Sensitivity analysis of utility-based prices and risk-tolerance
wealth processes* (§3, p. 11)][kramkov2006sensitivity]. -/
def IsSigmaBounded (n : ℕ) (Z : ℝ≥0 → Ω → Fin n → ℝ) : Prop :=
  ∃ h : ℝ≥0 → Ω → ℝ, (∀ t ω, 0 < h t ω) ∧ IsStronglyPredictable F h ∧
    ∀ i : Fin n, integrable n (fun t ω ↦ Pi.single i (h t ω)) Z ∧
      Locally (fun Y ↦ ∃ C, ∀ᵐ ω ∂P, ∀ t, |Y t ω| ≤ C) F
        (stochInt n (fun t ω ↦ Pi.single i (h t ω)) Z) P

/-- **Prices in the numéraire `X`.** The `ℝ^{d+1}`-valued process `(1 / X, S / X)`, for a positive
`X`; where `X` is `0`, Lean gives both quotients the value `0`.

Source: [D. Kramkov and M. Sîrbu, *Sensitivity analysis of utility-based prices and risk-tolerance
wealth processes* (§3, (37), p. 11)][kramkov2006sensitivity]. -/
noncomputable def numeraireChangedPrices (X : ℝ≥0 → Ω → ℝ) : ℝ≥0 → Ω → Fin (d + 1) → ℝ :=
  fun t ω ↦ Fin.cons (1 / X t ω) fun i ↦ S t ω i / X t ω

/-- **Sigma-boundedness at `x`.** The prices `(1 / X(x), S / X(x))` in the numéraire of the
optimal wealth process `X(x)` are sigma-bounded.
This is relative to the supplied trading operations `integrable` and `stochInt`, which do not yet
characterize the source's stochastic integral.

Source: [D. Kramkov and M. Sîrbu, *Sensitivity analysis of utility-based prices and risk-tolerance
wealth processes* (§3, Assumption 3, p. 11)][kramkov2006sensitivity]. -/
def SatisfiesSigmaBoundedness (f : Ω → Fin m → ℝ) (U : ℝ → ℝ) (x : ℝ) : Prop :=
  ∃ X, IsOptimalWealth P T S integrable stochInt f U x X ∧
    IsSigmaBounded P F integrable stochInt (d + 1) (numeraireChangedPrices S X)

/-- **The measure `R(x)`.** The measure with density `X_T Y_T / (x y)` with respect to `P`, for
`x, y > 0` and the optimal processes `X = X(x)` and `Y = Y(y)`, `y = u'(x)`. For `x y = 0` Lean's
quotient is `0`, and so is the measure.

Source: [D. Kramkov and M. Sîrbu, *Sensitivity analysis of utility-based prices and risk-tolerance
wealth processes* (§3, (40), p. 12)][kramkov2006sensitivity]. -/
noncomputable def numeraireMeasure (x y : ℝ) (X Y : ℝ≥0 → Ω → ℝ) : Measure Ω :=
  P.withDensity fun ω ↦ ENNReal.ofReal (X T ω * Y T ω / (x * y))

/-- **The space `𝓜²(x)`.** The processes `M = ∫ H d(1 / X, S / X)` that are martingales under the
measure `R` started at `0`, with `E_R[(sup_{t ≤ T} |M_t|)²] < ∞`.
This is relative to the supplied trading operations `integrable` and `stochInt`, which do not yet
characterize the source's stochastic integral.

Source: [D. Kramkov and M. Sîrbu, *Sensitivity analysis of utility-based prices and risk-tolerance
wealth processes* (§3, (41), p. 12, and §1, p. 5)][kramkov2006sensitivity], the square-integrable
martingales `H²₀(R(x))` that are stochastic integrals with respect to `(1 / X(x), S / X(x))`. -/
def numeraireGains (R : Measure Ω) (X : ℝ≥0 → Ω → ℝ) : Set (ℝ≥0 → Ω → ℝ) :=
  {M | Martingale M F R ∧ (∀ ω, M 0 ω = 0) ∧
    ∫⁻ ω, (⨆ t ∈ Iic T, ‖M t ω‖ₑ) ^ 2 ∂R < ∞ ∧
    ∃ H, integrable (d + 1) H (numeraireChangedPrices S X) ∧
      ∀ᵐ ω ∂P, ∀ t, M t ω = stochInt (d + 1) H (numeraireChangedPrices S X) t ω}

/-- **Integrability of the claims at `x`.** With `X = X(x)`, `y = u'(x)` and `Y = Y(y)`, there
are `c > 0` and `M ∈ 𝓜²(x)` with `∑_i x |f_i| / X_T ≤ c + M_T`, almost surely.
This is relative to the supplied trading operations `integrable` and `stochInt`, which do not yet
characterize the source's stochastic integral.

Source: [D. Kramkov and M. Sîrbu, *Sensitivity analysis of utility-based prices and risk-tolerance
wealth processes* (§3, Assumption 4, (38) and (42), pp. 11–12)][kramkov2006sensitivity]. -/
def SatisfiesClaimIntegrability (f : Ω → Fin m → ℝ) (U : ℝ → ℝ) (x : ℝ) : Prop :=
  ∃ X Y, IsOptimalWealth P T S integrable stochInt f U x X ∧
    IsOptimalDual P F T S integrable stochInt U
      (deriv (fun x' ↦ (utilityValue P T S integrable stochInt f U x' 0).toReal) x) Y ∧
    ∃ c > 0, ∃ M ∈ numeraireGains P F T S integrable stochInt
        (numeraireMeasure P T x
          (deriv (fun x' ↦ (utilityValue P T S integrable stochInt f U x' 0).toReal) x) X Y) X,
      ∀ᵐ ω ∂P, ∑ i, x * |f ω i| / X T ω ≤ c + M T ω

/-- **Second-order stochastic dominance.** `g ⪰₂ h` when
`∫_0^t P(g ≥ s) ds ≥ ∫_0^t P(h ≥ s) ds` for every `t ≥ 0`; the source states it for nonnegative
random variables.

Source: [D. Kramkov and M. Sîrbu, *Sensitivity analysis of utility-based prices and risk-tolerance
wealth processes* (§5, before Theorem 6, p. 39)][kramkov2006sensitivity]. -/
def SecondOrderDominates (g h : Ω → ℝ) : Prop :=
  ∀ t : ℝ, 0 ≤ t →
    ∫⁻ s in Icc 0 t, P {ω | s ≤ h ω} ≤ ∫⁻ s in Icc 0 t, P {ω | s ≤ g ω}

end Domains.Economics.Finance.MarginalUtilityPrices
