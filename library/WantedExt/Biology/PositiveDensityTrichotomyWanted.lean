/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import Domains.Biology.Dynamics.StochasticMatrixModel
public import MathlibExt.Analysis.Matrix.Conorm
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.Analysis.SpecialFunctions.Log.ENNRealLog
public import Mathlib.Analysis.SpecialFunctions.Log.PosLog
public import Mathlib.Data.Matrix.Mul
public import Mathlib.Probability.IdentDistrib
public import Mathlib.Probability.Independence.Basic
public import Mathlib.Topology.Instances.EReal.Lemmas
public import Mathlib.Topology.MetricSpace.Basic
public import Mathlib.Topology.Bases

/-!
# Dynamical trichotomy for positively density-dependent stochastic matrix models

Consider the stochastic structured population model `X_{t+1} = A(X_t, ξ_{t+1}) X_t` on the
nonnegative cone `[0, ∞)^n`, where the environments `ξ_t` are i.i.d. in a separable metric
space, the matrix entries are continuous and nondecreasing in the population state (positive
feedback), for some `τ ≥ 1` the `τ`-th power of every matrix at a strictly positive state is
strictly positive (primitivity), and logarithmic moments are finite (assumptions A1–A5 of
Schreiber). The low-density growth rate `r₀` is the almost sure limit of
`(1/t) log ‖A(0,ξ_t) ⋯ A(0,ξ_1)‖`. For `c ≥ 0` let `r c` be the almost sure limit of
`(1/t) log ‖A(c1,ξ_t) ⋯ A(c1,ξ_1)‖`; it is nondecreasing in `c`, and the high-density growth rate
`rInfty` is its limit as `c → ∞` (the almost sure limits are deterministic by the subadditive
ergodic theorem). Then: if `r₀ > 0` every strictly positive trajectory has `‖X_t‖ → ∞` almost
surely; if `rInfty < 0` every trajectory tends to `0` almost surely; if `r₀ < 0 < rInfty` then
trajectories started small tend to `0` with probability arbitrarily close to `1` and trajectories
started large have `‖X_t‖ → ∞` with probability arbitrarily close to `1`.

## Main definitions

The model's matrix products, their log-norms and its trajectories are
`Domains.Biology.Dynamics.StochasticMatrixModel.matProduct`, `logNormMatProduct` and `traj`,
and the co-norm `co(M) = inf_{‖x‖=1} ‖Mx‖` is `MathlibExt.Matrix.conorm`.

## Main statements

* `positiveDensity_trichotomy`: **Theorem 3.1 of Schreiber** (arXiv:1701.08443v1): the
  unconditional-persistence, unconditional-extinction, and conditional
  persistence-and-extinction trichotomy for the growth rates `r₀` and `rInfty`.
* `positiveDensity_dichotomy_of_accessible`: **Theorem 3.2 of Schreiber**: when `r₀ < 0 < rInfty`
  and `{0, ∞}` is accessible, every trajectory from a strictly positive state either tends to `0`
  or has `‖X_t‖ → ∞`, almost surely.

## References

* S. J. Schreiber, *A dynamical trichotomy for structured populations experiencing positive
  density-dependence in stochastic environments*, Springer Proceedings in Mathematics &
  Statistics (2017), 55–66, https://doi.org/10.1007/978-981-10-6409-8_3; arXiv:1701.08443v1,
  Section 2 (assumptions A1–A5) and Section 3, Theorems 3.1 and 3.2, and Section 5,
  Proposition 5.1, https://doi.org/10.48550/arXiv.1701.08443.
-/

@[expose] public section

namespace WantedExt.Biology.PositiveDensityTrichotomyWanted

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped Matrix ENNReal
open MathlibExt.Matrix Domains.Biology.Dynamics.StochasticMatrixModel

attribute [local instance] Matrix.linftyOpNormedAddCommGroup

/-- **Dynamical trichotomy for positively density-dependent stochastic matrix models**
(Schreiber 2017, Theorem 3.1). For `n ≥ 1` and the model `X_{t+1} = A(X_t, ξ_{t+1}) X_t` on
`[0,∞)^n`, assume: (A1) the environments `ξ_0, ξ_1, …` are measurable, independent and
identically distributed random variables in a separable metric space `E` with its Borel
σ-algebra; (A2) the entries `A_ij(x, ξ)` are nonnegative for `x ≥ 0` and jointly continuous in
`(x, ξ)` on `[0,∞)^n × E`; (A3) `A_ij(x, ξ) ≥ A_ij(y, ξ)` whenever `x ≥ y ≥ 0`; (A4)
`A(x, ξ)^τ ≫ 0` for some `τ ≥ 1` and all `x ≫ 0` and `ξ ∈ E`; (A5) `𝔼 log⁺ ‖A(c 1, ξ_0)‖ < ∞`
for every `c ≥ 0`, and there is `c₀ > 0` such that for every `c ≥ c₀` the co-norm of
`A(c 1, ξ_τ) ⋯ A(c 1, ξ_1)` is positive almost surely and `log⁺` of its reciprocal is
integrable. Vectors carry the sup norm and matrices the induced operator norm. Then there are
deterministic growth rates `r₀ : EReal` (possibly `-∞`) and `rInfty : EReal` (possibly `+∞`),
with finite-density rates `r c` nondecreasing in `c` and tending to `rInfty`, such that the
`(1/t) log ‖·‖` limits hold almost surely, and: if `r₀ > 0` then `‖X_t‖ → ∞` almost surely for
every `X_0 ≫ 0`; if `rInfty < 0` then `X_t → 0` almost surely from every nonnegative `X_0`; if
`r₀ < 0 < rInfty` then for every `ε > 0` there are `cstar > c_ > 0` with extinction with
probability at least `1 - ε` from `x ≤ c_ 1` and `‖X_t‖ → ∞` with probability at least `1 - ε`
from `x ≥ cstar 1` (conditional probabilities given `X_0 = x` are probabilities over the
environments for the trajectory from `x`).

The source prints (A4) with `τ ≥ 0`. For `n = 1` and `τ = 0` the matrix `A(x, ξ)^τ` and the empty
product in (A5) are the number `1`, so (A4) and the co-norm condition would hold for every `A`;
`τ ≥ 1` is therefore required here.

Sources: S. J. Schreiber, "A Dynamical Trichotomy for Structured Populations Experiencing
Positive Density-Dependence in Stochastic Environments", Springer Proceedings in Mathematics
& Statistics (2017), 55–66, https://doi.org/10.1007/978-981-10-6409-8_3; arXiv:1701.08443v1,
Section 2 (A1–A5) and Section 3, Theorem 3.1, https://doi.org/10.48550/arXiv.1701.08443. -/
public theorem_wanted positiveDensity_trichotomy {n : ℕ} (hn : 0 < n)
    {E : Type*} [MetricSpace E] [TopologicalSpace.SeparableSpace E] [MeasurableSpace E]
    [BorelSpace E]
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (ξ : ℕ → Ω → E) (hξmeas : ∀ t, Measurable (ξ t))
    (hξindep : iIndepFun ξ P) (hξident : ∀ t, IdentDistrib (ξ t) (ξ 0) P P)
    (A : (Fin n → ℝ) → E → Matrix (Fin n) (Fin n) ℝ)
    (hnonneg : ∀ x : Fin n → ℝ, 0 ≤ x → ∀ e : E, ∀ i j, 0 ≤ A x e i j)
    (hcont : ∀ i j, ContinuousOn (fun p : (Fin n → ℝ) × E => A p.1 p.2 i j)
      ({x : Fin n → ℝ | 0 ≤ x} ×ˢ univ))
    (hmono : ∀ x y : Fin n → ℝ, 0 ≤ x → 0 ≤ y → y ≤ x →
      ∀ e : E, ∀ i j, A y e i j ≤ A x e i j)
    (hprim : ∃ τ : ℕ, 0 < τ ∧ (∀ x : Fin n → ℝ, (∀ i, 0 < x i) → ∀ e : E, ∀ i j,
        0 < (A x e ^ τ) i j) ∧
      ∃ c₀ : ℝ, 0 < c₀ ∧ ∀ c : ℝ, c₀ ≤ c →
        (∀ᵐ ω ∂P, 0 < conorm (matProduct A ξ (c • 1) τ ω)) ∧
        Integrable (fun ω => Real.posLog (conorm (matProduct A ξ (c • 1) τ ω))⁻¹) P)
    (hmom : ∀ c : ℝ, 0 ≤ c →
      Integrable (fun ω => Real.posLog ‖A (c • 1) (ξ 0 ω)‖) P) :
    ∃ r₀ : EReal, ∃ r : ℝ → EReal, ∃ rInfty : EReal,
      (∀ᵐ ω ∂P, Tendsto (fun t : ℕ => (((t : ℝ)⁻¹ : ℝ) : EReal) *
        logNormMatProduct A ξ 0 t ω) atTop (𝓝 r₀)) ∧
      (∀ c : ℝ, 0 ≤ c → ∀ᵐ ω ∂P, Tendsto (fun t : ℕ => (((t : ℝ)⁻¹ : ℝ) : EReal) *
        logNormMatProduct A ξ (c • 1) t ω) atTop (𝓝 (r c))) ∧
      MonotoneOn r (Ici 0) ∧
      Tendsto r atTop (𝓝 rInfty) ∧
      (0 < r₀ → ∀ x : Fin n → ℝ, (∀ i, 0 < x i) → ∀ᵐ ω ∂P,
        Tendsto (fun t : ℕ => ‖traj A ξ x t ω‖) atTop atTop) ∧
      (rInfty < 0 → ∀ x : Fin n → ℝ, 0 ≤ x → ∀ᵐ ω ∂P,
        Tendsto (fun t : ℕ => traj A ξ x t ω) atTop (𝓝 0)) ∧
      (r₀ < 0 ∧ 0 < rInfty → ∀ ε : ℝ, 0 < ε → ∃ cstar c_ : ℝ, cstar > c_ ∧ c_ > 0 ∧
        (∀ x : Fin n → ℝ, 0 ≤ x → x ≤ c_ • 1 →
          ENNReal.ofReal (1 - ε) ≤ P {ω | Tendsto (fun t : ℕ => traj A ξ x t ω) atTop (𝓝 0)}) ∧
        (∀ x : Fin n → ℝ, cstar • 1 ≤ x →
          ENNReal.ofReal (1 - ε) ≤ P {ω | Tendsto (fun t : ℕ => ‖traj A ξ x t ω‖) atTop atTop}))

/-- **Persistence–extinction dichotomy under accessibility** (Schreiber 2017, Theorem 3.2).
For `n ≥ 1` and the model `X_{t+1} = A(X_t, ξ_{t+1}) X_t` on `[0,∞)^n` under the assumptions
(A1)–(A5) of `positiveDensity_trichotomy`, let `r₀` be the almost sure limit of
`(1/t) log ‖A(0,ξ_t) ⋯ A(0,ξ_1)‖`, let `r c` be that of `(1/t) log ‖A(c 1,ξ_t) ⋯ A(c 1,ξ_1)‖`
for every `c ≥ 0`, and let `rInfty` be the limit of `r c` as `c → ∞`. Call `{0, ∞}` accessible
if for every `c > 0` there is `γ > 0` such that, from every `x ≫ 0`, with probability at least
`γ` some `X_t` satisfies `X_t ≫ c 1` (every coordinate above `c`) or `X_t ≪ (1/c) 1` (every
coordinate below `1/c`). If `r₀ < 0 < rInfty` and `{0, ∞}` is accessible, then for every
`x ≫ 0`, almost surely the trajectory from `x` either has `‖X_t‖ → ∞` or tends to `0`.
Vectors carry the sup norm and matrices the induced operator norm; probabilities given
`X_0 = x` are probabilities over the environments for the trajectory from `x`.

The source's Theorem 3.2 prints the conclusion with no quantifier on the initial state; its
Proposition 5.1, from which Theorem 3.2 follows with Theorem 3.1, proves it whenever `x ≫ 0`,
and that is the range stated here. The rates are supplied as the almost sure limits that
`positiveDensity_trichotomy` asserts to exist.

Sources: S. J. Schreiber, "A Dynamical Trichotomy for Structured Populations Experiencing
Positive Density-Dependence in Stochastic Environments", Springer Proceedings in Mathematics
& Statistics (2017), 55–66, https://doi.org/10.1007/978-981-10-6409-8_3; arXiv:1701.08443v1,
Section 3 (the definition of accessibility and Theorem 3.2) and Section 5, Proposition 5.1,
https://doi.org/10.48550/arXiv.1701.08443. -/
public theorem_wanted positiveDensity_dichotomy_of_accessible {n : ℕ} (hn : 0 < n)
    {E : Type*} [MetricSpace E] [TopologicalSpace.SeparableSpace E] [MeasurableSpace E]
    [BorelSpace E]
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (ξ : ℕ → Ω → E) (hξmeas : ∀ t, Measurable (ξ t))
    (hξindep : iIndepFun ξ P) (hξident : ∀ t, IdentDistrib (ξ t) (ξ 0) P P)
    (A : (Fin n → ℝ) → E → Matrix (Fin n) (Fin n) ℝ)
    (hnonneg : ∀ x : Fin n → ℝ, 0 ≤ x → ∀ e : E, ∀ i j, 0 ≤ A x e i j)
    (hcont : ∀ i j, ContinuousOn (fun p : (Fin n → ℝ) × E => A p.1 p.2 i j)
      ({x : Fin n → ℝ | 0 ≤ x} ×ˢ univ))
    (hmono : ∀ x y : Fin n → ℝ, 0 ≤ x → 0 ≤ y → y ≤ x →
      ∀ e : E, ∀ i j, A y e i j ≤ A x e i j)
    (hprim : ∃ τ : ℕ, 0 < τ ∧ (∀ x : Fin n → ℝ, (∀ i, 0 < x i) → ∀ e : E, ∀ i j,
        0 < (A x e ^ τ) i j) ∧
      ∃ c₀ : ℝ, 0 < c₀ ∧ ∀ c : ℝ, c₀ ≤ c →
        (∀ᵐ ω ∂P, 0 < conorm (matProduct A ξ (c • 1) τ ω)) ∧
        Integrable (fun ω => Real.posLog (conorm (matProduct A ξ (c • 1) τ ω))⁻¹) P)
    (hmom : ∀ c : ℝ, 0 ≤ c →
      Integrable (fun ω => Real.posLog ‖A (c • 1) (ξ 0 ω)‖) P)
    (r₀ : EReal) (r : ℝ → EReal) (rInfty : EReal)
    (hr₀ : ∀ᵐ ω ∂P, Tendsto (fun t : ℕ => (((t : ℝ)⁻¹ : ℝ) : EReal) *
      logNormMatProduct A ξ 0 t ω) atTop (𝓝 r₀))
    (hr : ∀ c : ℝ, 0 ≤ c → ∀ᵐ ω ∂P, Tendsto (fun t : ℕ => (((t : ℝ)⁻¹ : ℝ) : EReal) *
      logNormMatProduct A ξ (c • 1) t ω) atTop (𝓝 (r c)))
    (hrInfty : Tendsto r atTop (𝓝 rInfty))
    (hrates : r₀ < 0 ∧ 0 < rInfty)
    (haccessible : ∀ c : ℝ, 0 < c → ∃ γ : ℝ, 0 < γ ∧ ∀ x : Fin n → ℝ, (∀ i, 0 < x i) →
      ENNReal.ofReal γ ≤ P {ω | ∃ t : ℕ,
        (∀ i, c < traj A ξ x t ω i) ∨ (∀ i, traj A ξ x t ω i < c⁻¹)}) :
    ∀ x : Fin n → ℝ, (∀ i, 0 < x i) → ∀ᵐ ω ∂P,
      Tendsto (fun t : ℕ => ‖traj A ξ x t ω‖) atTop atTop ∨
        Tendsto (fun t : ℕ => traj A ξ x t ω) atTop (𝓝 0)

end WantedExt.Biology.PositiveDensityTrichotomyWanted
