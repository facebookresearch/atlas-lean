/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Data.Fin.Tuple.Basic
public import Mathlib.Data.Matrix.Mul
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic
public import Mathlib.Probability.Process.Adapted

/-!
# Linear rational expectations systems

A linear rational expectations system couples predetermined state variables `X` with
non-predetermined jump variables `P`, driven by an exogenous process `z`: the next state and the
conditional expectation of the next jump vector are a fixed linear map of the current state and
jump vectors plus a linear map of the current shock. This file defines, for any data, the
solution predicate and the non-explosive solution predicate of such a system, and realizes the
wanted specification `linearRationalExpectationsSystem` from them.

## Main definitions

* `rationalExpectationsPredicates Ω μ ℱ n₁ n₂ k A B z x₀`: the solution predicate and the
  non-explosive solution predicate, for arbitrary dimensions, matrices, shocks and initial state.
* `linearRationalExpectationsSystem`: the wanted specification, under the page's assumptions.

## Implementation notes

The declarations keep the namespace `WantedExt.Economics.LinearRationalExpectationsSystemWanted`
in which they were stated, so their full names match the page. The construction uses none of the
dimension, adaptedness, integrability and boundedness assumptions of
`linearRationalExpectationsSystem`. Those binders are kept verbatim from the wanted statement, and
the linters for unused arguments are silenced on that declaration only.

## References

* [R. Kollmann and S. Zeugner, *Blanchard and Kahn's (1980) Solution for a Linear Rational
  Expectations Model with One State Variable and One Jump Variable: The Correct Formula* (Appendix,
  equation (A1), p. 51)][kollmann2018blanchard]: the general state–jump model.
-/

@[expose] public section

open MeasureTheory
open scoped MeasureTheory

namespace WantedExt.Economics.LinearRationalExpectationsSystemWanted

-- The Borel σ-algebra on Euclidean space, used locally; its name is generated.
@[nolint docBlame defsWithUnderscore]
local instance (d : ℕ) : MeasurableSpace (EuclideanSpace ℝ (Fin d)) :=
  borel _

-- Processes in discrete time with values in `d`-dimensional Euclidean space.
@[nolint docBlame]
abbrev Process (Ω : Type*) (d : ℕ) :=
  ℕ → Ω → EuclideanSpace ℝ (Fin d)

-- Predicates on a pair of a state process and a jump process.
@[nolint docBlame]
abbrev SolutionPredicate (Ω : Type*) (n₁ n₂ : ℕ) :=
  Process Ω n₁ → Process Ω n₂ → Prop

-- The conditions for a state process `X` and a jump process `P` to solve the system.
@[nolint docBlame]
noncomputable def solutionConditions (Ω : Type*) [mΩ : MeasurableSpace Ω]
    (μ : Measure Ω) (ℱ : Filtration ℕ mΩ) (n₁ n₂ k : ℕ)
    (A : Matrix (Fin (n₁ + n₂)) (Fin (n₁ + n₂)) ℝ)
    (B : Matrix (Fin (n₁ + n₂)) (Fin k) ℝ)
    (z : Process Ω k) (x₀ : Ω → EuclideanSpace ℝ (Fin n₁))
    (X : Process Ω n₁) (P : Process Ω n₂) : Prop :=
  Adapted ℱ X ∧
  Adapted ℱ P ∧
  (∀ t, Integrable (X t) μ) ∧
  (∀ t, Integrable (P t) μ) ∧
  (∀ t, Integrable (fun ω => ‖X t ω‖ + ‖P t ω‖) μ) ∧
  (∀ᵐ ω ∂μ, X 0 ω = x₀ ω) ∧
  (∀ᵐ ω ∂μ, ∀ t : ℕ, (μ[X (t + 1) | ℱ t]) ω = X (t + 1) ω) ∧
  (∀ᵐ ω ∂μ, ∀ t : ℕ,
    Fin.append (X (t + 1) ω) ((μ[P (t + 1) | ℱ t]) ω) =
      A.mulVec (Fin.append (X t ω) (P t ω)) + B.mulVec (z t ω))

/-- **The solution predicates of a linear rational expectations system with arbitrary data.**
Take a filtered measurable space with a measure, natural numbers $n_1$, $n_2$ and $k$, a real
$(n_1 + n_2) \times (n_1 + n_2)$ matrix $A$, a real $(n_1 + n_2) \times k$ matrix $B$, a process
$z$ of shocks in $\mathbb{R}^k$ and a random initial state $x_0$ with values in
$\mathbb{R}^{n_1}$, with no condition on any of them. For a state process $X$ in
$\mathbb{R}^{n_1}$ and a jump process $P$ in $\mathbb{R}^{n_2}$, the solution predicate holds
exactly when $X$ and $P$ are adapted, $X_t$, $P_t$ and $\lVert X_t \rVert + \lVert P_t \rVert$
are integrable at every time $t$, $X_0 = x_0$, $E_t[X_{t+1}] = X_{t+1}$, and
$$(X_{t+1}, E_t[P_{t+1}]) = A (X_t, P_t) + B z_t$$
for every time $t$, where $E_t$ is the conditional expectation given the time-$t$
$\sigma$-algebra and the state coordinates come before the jump coordinates. The non-explosive
solution predicate holds exactly when, in addition, there is for almost every sample point a
finite bound $C \ge 0$ with $E_0[\lVert X_t \rVert + \lVert P_t \rVert] \le C$ for every time
$t$.

Equalities and bounds between random quantities hold almost everywhere, norms are Euclidean, and
the Euclidean spaces carry their Borel $\sigma$-algebras. A conditional expectation of a
function that is not integrable is zero, and so is a conditional expectation given a
$\sigma$-algebra on which the measure is not $\sigma$-finite.

Source: [R. Kollmann and S. Zeugner, *Blanchard and Kahn's (1980) Solution for a Linear Rational
Expectations Model with One State Variable and One Jump Variable: The Correct Formula* (Appendix,
equation (A1), p. 51)][kollmann2018blanchard], for the general model; the remaining conditions
restate those of the page "Linear rational expectations difference system" without its
assumptions on the data. -/
noncomputable def rationalExpectationsPredicates (Ω : Type*) [mΩ : MeasurableSpace Ω]
    (μ : Measure Ω) (ℱ : Filtration ℕ mΩ) (n₁ n₂ k : ℕ)
    (A : Matrix (Fin (n₁ + n₂)) (Fin (n₁ + n₂)) ℝ)
    (B : Matrix (Fin (n₁ + n₂)) (Fin k) ℝ)
    (z : Process Ω k) (x₀ : Ω → EuclideanSpace ℝ (Fin n₁)) :
    SolutionPredicate Ω n₁ n₂ × SolutionPredicate Ω n₁ n₂ :=
  (solutionConditions Ω μ ℱ n₁ n₂ k A B z x₀,
    fun X P => solutionConditions Ω μ ℱ n₁ n₂ k A B z x₀ X P ∧
      ∀ᵐ ω ∂μ, ∃ C : ℝ, 0 ≤ C ∧
        ∀ t : ℕ, (μ[fun η => ‖X t η‖ + ‖P t η‖ | ℱ 0]) ω ≤ C)

-- The construction is `rationalExpectationsPredicates`, which uses none of the assumptions
-- `[IsProbabilityMeasure μ]`, `hn`, `hz`, `hz_integrable`, `hz_norm_integrable`, `hz_bound`, `hx₀`
-- and `hx₀_integrable`; they are kept verbatim from the wanted statement.
set_option linter.unusedVariables false in
/-- **Linear rational expectations system.** Let natural dimensions satisfy
`1 ≤ n₁ + n₂`; either endogenous block and the shock block may be empty. On a
filtered probability space, let `A` and `B` be real matrices of sizes
`(n₁ + n₂) × (n₁ + n₂)` and `(n₁ + n₂) × k`. The shock process `z` is adapted
and integrable at every time, and one deterministic real `M ≥ 0` satisfies
`Eₜ[‖zₜ₊ⱼ‖] ≤ M` almost surely simultaneously for all natural `t, j`.

The system is specified by its solution predicate and its non-explosive solution
predicate. The first holds exactly when `X` and `P` are adapted and integrable,
`X₀ = x₀`, `Eₜ[Xₜ₊₁] = Xₜ₊₁`, and
`(Xₜ₊₁, Eₜ[Pₜ₊₁]) = A(Xₜ, Pₜ) + Bzₜ` almost surely for every time.
The supplied initial state `x₀` is an integrable, time-zero measurable random
vector, including a deterministic vector as a constant function; `P₀` is not
prescribed. Concatenation orders the state coordinates before the jump coordinates.

The second predicate holds exactly for solutions with
`supₜ E₀[‖Xₜ‖ + ‖Pₜ‖] < ∞` almost surely: a finite nonnegative bound may depend
on the sample point but is uniform in time. All vector norms are Euclidean,
and vector spaces carry their Borel σ-algebras.
Integrability of the shocks, both endogenous blocks, and the sum of their norms
is explicit so conditional expectations cannot use their non-integrable default.
Stochastic equalities and bounds are almost everywhere. Neither predicate is
required to hold for any process.

Source: O. J. Blanchard and C. M. Kahn, “The Solution of Linear Difference Models
under Rational Expectations”, Econometrica 48 (1980), 1305–1311,
https://doi.org/10.2307/1912186, for the state–jump model. The two conditional
first-moment bounds above are the conventions adopted here.

Source: R. Kollmann and S. Zeugner, “Blanchard and Kahn’s (1980) Solution for a
Linear Rational Expectations Model with One State Variable and One Jump Variable:
The Correct Formula”, The Manchester School 86 (2018), 49–51, Appendix (A1),
https://doi.org/10.1111/manc.12180, for the general block equation. -/
@[nolint unusedArguments]
noncomputable def linearRationalExpectationsSystem (Ω : Type*) [mΩ : MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (ℱ : Filtration ℕ mΩ)
    (n₁ n₂ k : ℕ) (hn : 1 ≤ n₁ + n₂)
    (A : Matrix (Fin (n₁ + n₂)) (Fin (n₁ + n₂)) ℝ)
    (B : Matrix (Fin (n₁ + n₂)) (Fin k) ℝ)
    (z : Process Ω k) (hz : Adapted ℱ z)
    (hz_integrable : ∀ t, Integrable (z t) μ)
    (hz_norm_integrable : ∀ t, Integrable (fun ω => ‖z t ω‖) μ)
    (hz_bound : ∃ M : ℝ, 0 ≤ M ∧
      ∀ᵐ ω ∂μ, ∀ t j : ℕ, (μ[fun η => ‖z (t + j) η‖ | ℱ t]) ω ≤ M)
    (x₀ : Ω → EuclideanSpace ℝ (Fin n₁))
    (hx₀ : Measurable[ℱ 0] x₀) (hx₀_integrable : Integrable x₀ μ) :
    { predicates : SolutionPredicate Ω n₁ n₂ × SolutionPredicate Ω n₁ n₂ //
      (∀ (X : Process Ω n₁) (P : Process Ω n₂),
        predicates.1 X P ↔ solutionConditions Ω μ ℱ n₁ n₂ k A B z x₀ X P) ∧
      (∀ (X : Process Ω n₁) (P : Process Ω n₂),
        predicates.2 X P ↔ predicates.1 X P ∧
          ∀ᵐ ω ∂μ, ∃ C : ℝ, 0 ≤ C ∧
            ∀ t : ℕ, (μ[fun η => ‖X t η‖ + ‖P t η‖ | ℱ 0]) ω ≤ C) } :=
  ⟨rationalExpectationsPredicates Ω μ ℱ n₁ n₂ k A B z x₀, fun _ _ => Iff.rfl, fun _ _ => Iff.rfl⟩

end WantedExt.Economics.LinearRationalExpectationsSystemWanted
