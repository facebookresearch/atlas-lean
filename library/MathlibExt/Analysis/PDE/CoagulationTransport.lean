/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure

/-!
# Weak solutions of the Smoluchowski coagulation–transport equation

For a depletion term `ψ` and an inverse population size `δ ≥ 0`, Lambert and Schertzer (2020,
§1.2 and §1.4) study the **Smoluchowski coagulation–transport equation** for a density
`d(t, x)`, `t, x ≥ 0`,

`∂_t d(t, x) = ∂_x (ψ d)(t, x) + (1 / (t + δ)) (d ⋆ d (t, x) - d (t, x))`,
`d ⋆ d (t, x) = ∫_0^x d(t, x - y) d(t, y) dy`.

It describes the density of clusters of mass `x` at time `t` when pairs of clusters coalesce
(coagulation) and the mass of each cluster decreases like `ẋ = -ψ(x)` (transport). Integrating
the equation against a **test function** `f`, a `C¹` function such that `f` and `ψ f'` are
bounded, and integrating by parts gives its weak form in the sense of measures (Definition 1.6
of the source), with `⟨μ, f⟩ = ∫ f dμ` and `⟨μ ⋆ μ, f⟩ = ∫∫ f(x + y) μ(dx) μ(dy)`:

* for `δ > 0` and a probability measure `ν` on `[0, ∞)`, a probability-valued process
  `(μ_t)_{t ≥ 0}` is a **weak solution** with initial condition `ν` if for every test function
  `f` and every `t ≥ 0`
  `⟨μ_t, f⟩ = ⟨ν, f⟩ - ∫_0^t ⟨μ_s, ψ f'⟩ ds + ∫_0^t (1 / (s + δ)) (⟨μ_s ⋆ μ_s, f⟩ - ⟨μ_s, f⟩) ds`;
* for `δ = 0` (an infinite initial population), a probability-valued process `(μ_t)_{t > 0}` is a
  weak solution if for every test function `f` and all `s, t > 0`
  `⟨μ_t, f⟩ = ⟨μ_s, f⟩ - ∫_s^t ⟨μ_u, ψ f'⟩ du + ∫_s^t (1 / u) (⟨μ_u ⋆ μ_u, f⟩ - ⟨μ_u, f⟩) du`.
  It is a **dust solution** if `μ_t → δ₀` weakly as `t ↓ 0`, and a **proper** solution
  otherwise.

The display of Definition 1.6 for `δ > 0` prints the coagulation term as
`(1 / (s + δ)) ⟨μ_s ⋆ μ_s, f⟩ - ⟨μ_s, f⟩`; the equation it integrates, the case `δ = 0` of the
same definition, the equation of the Laplace transforms of a weak solution (§1.5 and §2.2) and
the McKean–Vlasov computation (§1.6) all put the factor `1 / (s + δ)` on the whole difference,
as here.

## Conventions

* Measures live on `ℝ≥0`, and processes are indexed by `t : ℝ`: only `t ≥ 0` (for `δ > 0`) or
  `t > 0` (for `δ = 0`) are read.
* Test functions are functions `ℝ → ℝ` of class `C¹`, read on `[0, ∞)`, with `f` and `ψ f'`
  bounded there. A `C¹` function on `[0, ∞)` (one-sided derivative at `0`) extends to a `C¹`
  function on `ℝ`, by `f(x) = f(0) + f'(0) x` for `x < 0`, and only values on `[0, ∞)` enter the
  equations, so this is the source's class.
* The time integrals are those of the source, which presuppose that they exist: the definitions
  ask the integrands to be interval integrable, as Lean reads the integral of a non-integrable
  function as `0`.

## Main definitions

* `CoagulationTransport.IsTestFunction ψ f`: `f` is a test function.
* `CoagulationTransport.transportTerm ψ μ f = ⟨μ, ψ f'⟩` and
  `CoagulationTransport.coagulationTerm μ f = ⟨μ ⋆ μ, f⟩ - ⟨μ, f⟩`.
* `CoagulationTransport.IsWeakSolution ψ δ ν μ`: weak solution with initial condition `ν`.
* `CoagulationTransport.IsInfinitePopulationWeakSolution ψ μ`: weak solution for `δ = 0`.
* `CoagulationTransport.IsDustSolution ψ μ`, `CoagulationTransport.IsProperSolution ψ μ`.

## Main results

* `CoagulationTransport.coagulationTerm_dirac`: `⟨δ_a ⋆ δ_a, f⟩ - ⟨δ_a, f⟩ = f (2a) - f a`.
* `CoagulationTransport.isWeakSolution_dirac_zero`,
  `CoagulationTransport.isDustSolution_dirac_zero`: if `ψ 0 = 0`, the constant process `δ₀`
  (all clusters of mass `0`) is a weak solution with initial condition `δ₀`, and for `δ = 0` a
  dust solution.

## References

* A. Lambert and E. Schertzer, *Coagulation-transport equations and the nested coalescents*,
  Probab. Theory Related Fields 176 (2020), 77–147, doi:10.1007/s00440-019-00914-4; preprint
  arXiv:1807.09153, §1.2, §1.4 and §1.5 (Definition 1.6).
* J. R. Norris, *Smoluchowski's coagulation equation: uniqueness, nonuniqueness and a
  hydrodynamic limit for the stochastic coalescent*, Ann. Appl. Probab. 9 (1999), 78–109.
-/

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal

namespace MathlibExt.Analysis.PDE.CoagulationTransport

/-- A **test function** for the coagulation–transport equation with depletion term `ψ`
(Lambert and Schertzer 2020, §1.5): a `C¹` function `f` such that `f` and `ψ f'` are bounded on
`[0, ∞)`. -/
def IsTestFunction (ψ : ℝ → ℝ) (f : ℝ → ℝ) : Prop :=
  ContDiff ℝ 1 f ∧ (∃ C, ∀ x, 0 ≤ x → |f x| ≤ C) ∧ ∃ C, ∀ x, 0 ≤ x → |ψ x * deriv f x| ≤ C

/-- The **transport term** `⟨μ, ψ f'⟩ = ∫ ψ(x) f'(x) μ(dx)` of the weak form. -/
noncomputable def transportTerm (ψ : ℝ → ℝ) (μ : Measure ℝ≥0) (f : ℝ → ℝ) : ℝ :=
  ∫ x, ψ x * deriv f x ∂μ

/-- The **coagulation term** `⟨μ ⋆ μ, f⟩ - ⟨μ, f⟩ = ∫∫ f(x + y) μ(dx) μ(dy) - ∫ f dμ` of the
weak form. -/
noncomputable def coagulationTerm (μ : Measure ℝ≥0) (f : ℝ → ℝ) : ℝ :=
  (∫ x, ∫ y, f (x + y) ∂μ ∂μ) - ∫ x, f x ∂μ

/-- A **weak solution** of the Smoluchowski coagulation–transport equation with depletion term
`ψ`, inverse population size `δ` (the source takes `δ > 0`) and initial condition `ν`
(Lambert and Schertzer 2020, Definition 1.6): a probability-valued process `μ_t`, `t ≥ 0`, such
that for every test function `f` and every `t ≥ 0`
`⟨μ_t, f⟩ = ⟨ν, f⟩ - ∫_0^t ⟨μ_s, ψ f'⟩ ds + ∫_0^t (1 / (s + δ)) (⟨μ_s ⋆ μ_s, f⟩ - ⟨μ_s, f⟩) ds`,
both time integrands being interval integrable on `[0, t]`. Values `μ t` for `t < 0` are not
read. -/
def IsWeakSolution (ψ : ℝ → ℝ) (δ : ℝ) (ν : ProbabilityMeasure ℝ≥0)
    (μ : ℝ → ProbabilityMeasure ℝ≥0) : Prop :=
  ∀ f, IsTestFunction ψ f → ∀ t, 0 ≤ t →
    IntervalIntegrable (fun s => transportTerm ψ (μ s) f) volume 0 t ∧
      IntervalIntegrable (fun s => coagulationTerm (μ s) f / (s + δ)) volume 0 t ∧
      ∫ x, f x ∂(μ t : Measure ℝ≥0) =
        (∫ x, f x ∂(ν : Measure ℝ≥0)) - (∫ s in 0..t, transportTerm ψ (μ s) f) +
          ∫ s in 0..t, coagulationTerm (μ s) f / (s + δ)

/-- A **weak solution in infinite population** (`δ = 0`) of the Smoluchowski
coagulation–transport equation with depletion term `ψ` (Lambert and Schertzer 2020,
Definition 1.6): a probability-valued process `μ_t`, `t > 0`, with no initial condition, such
that for every test function `f` and all `s, t > 0`
`⟨μ_t, f⟩ = ⟨μ_s, f⟩ - ∫_s^t ⟨μ_u, ψ f'⟩ du + ∫_s^t (1 / u) (⟨μ_u ⋆ μ_u, f⟩ - ⟨μ_u, f⟩) du`,
both time integrands being interval integrable between `s` and `t`. Values `μ t` for `t ≤ 0` are
not read. -/
def IsInfinitePopulationWeakSolution (ψ : ℝ → ℝ) (μ : ℝ → ProbabilityMeasure ℝ≥0) : Prop :=
  ∀ f, IsTestFunction ψ f → ∀ s t, 0 < s → 0 < t →
    IntervalIntegrable (fun u => transportTerm ψ (μ u) f) volume s t ∧
      IntervalIntegrable (fun u => coagulationTerm (μ u) f / u) volume s t ∧
      ∫ x, f x ∂(μ t : Measure ℝ≥0) =
        (∫ x, f x ∂(μ s : Measure ℝ≥0)) - (∫ u in s..t, transportTerm ψ (μ u) f) +
          ∫ u in s..t, coagulationTerm (μ u) f / u

/-- The Dirac mass at `0`, as a probability measure on `ℝ≥0`. -/
noncomputable def diracZero : ProbabilityMeasure ℝ≥0 :=
  ⟨Measure.dirac 0, inferInstance⟩

/-- A **dust solution** (Lambert and Schertzer 2020, Definition 1.6): a weak solution in
infinite population such that `μ_t → δ₀` in the weak topology as `t ↓ 0`. -/
def IsDustSolution (ψ : ℝ → ℝ) (μ : ℝ → ProbabilityMeasure ℝ≥0) : Prop :=
  IsInfinitePopulationWeakSolution ψ μ ∧ Tendsto μ (𝓝[>] 0) (𝓝 diracZero)

/-- A **proper solution** (Lambert and Schertzer 2020, Definition 1.6): a weak solution in
infinite population that is not a dust solution, that is, `μ_t` does not tend to `δ₀` in the
weak topology as `t ↓ 0`. -/
def IsProperSolution (ψ : ℝ → ℝ) (μ : ℝ → ProbabilityMeasure ℝ≥0) : Prop :=
  IsInfinitePopulationWeakSolution ψ μ ∧ ¬Tendsto μ (𝓝[>] 0) (𝓝 diracZero)

/-- The coagulation term of a Dirac mass: `⟨δ_a ⋆ δ_a, f⟩ - ⟨δ_a, f⟩ = f (2a) - f a`. -/
theorem coagulationTerm_dirac (a : ℝ≥0) (f : ℝ → ℝ) :
    coagulationTerm (Measure.dirac a) f = f (a + a) - f a := by
  simp [coagulationTerm]

/-- The transport term of a Dirac mass: `⟨δ_a, ψ f'⟩ = ψ(a) f'(a)`. -/
theorem transportTerm_dirac (ψ : ℝ → ℝ) (a : ℝ≥0) (f : ℝ → ℝ) :
    transportTerm ψ (Measure.dirac a) f = ψ a * deriv f a := by
  simp [transportTerm]

/-- If `ψ 0 = 0`, the constant process `δ₀` (every cluster of mass `0`) is a weak solution with
initial condition `δ₀`, for every `δ`: clusters of mass `0` neither lose mass nor gain any by
coagulation. -/
theorem isWeakSolution_dirac_zero {ψ : ℝ → ℝ} (hψ : ψ 0 = 0) (δ : ℝ) :
    IsWeakSolution ψ δ diracZero fun _ => diracZero := by
  intro f _ t _
  have hT : transportTerm ψ (diracZero : Measure ℝ≥0) f = 0 := by
    simp [diracZero, transportTerm_dirac, hψ]
  have hC : coagulationTerm (diracZero : Measure ℝ≥0) f = 0 := by
    simp [diracZero, coagulationTerm_dirac]
  simp only [hT, hC, zero_div]
  exact ⟨intervalIntegrable_const, intervalIntegrable_const, by simp⟩

/-- If `ψ 0 = 0`, the constant process `δ₀` is a weak solution in infinite population. -/
theorem isInfinitePopulationWeakSolution_dirac_zero {ψ : ℝ → ℝ} (hψ : ψ 0 = 0) :
    IsInfinitePopulationWeakSolution ψ fun _ => diracZero := by
  intro f _ s t _ _
  have hT : transportTerm ψ (diracZero : Measure ℝ≥0) f = 0 := by
    simp [diracZero, transportTerm_dirac, hψ]
  have hC : coagulationTerm (diracZero : Measure ℝ≥0) f = 0 := by
    simp [diracZero, coagulationTerm_dirac]
  simp only [hT, hC, zero_div]
  exact ⟨intervalIntegrable_const, intervalIntegrable_const, by simp⟩

/-- If `ψ 0 = 0`, the constant process `δ₀` is a dust solution: dust solutions exist for every
such depletion term, so properness is a genuine condition. -/
theorem isDustSolution_dirac_zero {ψ : ℝ → ℝ} (hψ : ψ 0 = 0) :
    IsDustSolution ψ fun _ => diracZero :=
  ⟨isInfinitePopulationWeakSolution_dirac_zero hψ, tendsto_const_nhds⟩

end MathlibExt.Analysis.PDE.CoagulationTransport
